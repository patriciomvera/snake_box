import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2466246 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3252619) (lf 286739) (lf 286739)) (lf 8560118009301034123400) (lf 128107132035269) (lf 62129454227497)) (node (node (lf 1695903) (lf 14227767303) (lf 1695903) (lf 1695903)) (lf 8855234388183685070992) (lf 132506252353743) (lf 7584194665)) (node (node (lf 119307280490633) (lf 138548666662936) (lf 119307280490633) (lf 119307280490633)) (lf 105016045559963) (lf 123159866671304) (lf 3416479)) (node (node (lf 123705863954585) (lf 123158724870216) (lf 123705863954585) (lf 123705863954585)) (lf 106115691389089) (lf 15101321423) (lf 3440955))) (node (node (node (lf 303109) (lf 1089543) (lf 303109) (lf 303109)) (lf 4094042157) (lf 14698520779) (lf 16040960171)) (node (node (lf 1812127763) (lf 16912449543) (lf 1812127763) (lf 1812127763)) (lf 101716973625493) (lf 6107586579) (lf 1007715)) (node (node (lf 102815008792731) (lf 102266661453876) (lf 102815008792731) (lf 102815008792731)) (lf 35738221977645) (lf 999920078253801626) (lf 3211535)) (node (node (lf 11476967587) (lf 15301640278) (lf 11476967587) (lf 11476967587)) (lf 13624729795) (lf 8302034753247350751392) (lf 3490121))) (node (node (node (lf 40134926082057) (lf 14630469637) (lf 40134926082057) (lf 40134926082057)) (lf 1433647) (lf 14027432133) (lf 16175177957)) (node (node (lf 83418980732527781374738436) (lf 14227767313) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 35737953558581) (lf 120960574849172) (lf 8389369917)) (node (node (lf 6241361941) (lf 704566) (lf 6241361941) (lf 6241361941)) (lf 106115557138589) (lf 105180088500219139439820828) (lf 3244315)) (node (node (lf 125906229436579) (lf 15301656676) (lf 125906229436579) (lf 125906229436579)) (lf 125907840311491) (lf 13134568226422340206628) (lf 3539287))) (node (node (node (lf 1679493) (lf 1105937) (lf 1679493) (lf 1679493)) (lf 16040452263) (lf 16040730831) (lf 9298240007367613317292)) (node (node (lf 47832446984211) (lf 16912449553) (lf 47832446984211) (lf 47832446984211)) (lf 66524816023593) (lf 53332287348761) (lf 8389599297)) (node (node (lf 6375596055) (lf 131953878499386) (lf 6375596055) (lf 6375596055)) (lf 11732417495893935505438) (lf 139103053717661) (lf 3178801)) (node (lf 88858040197222780681601030) (lf 56630687948871) (lf 13208364209916567371814) (lf 3457383)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (lf 1342097980676988962) (lf 128107668971721) (lf 66528037642313)) (node (node (lf 139273) (lf 14630469639) (lf 139273) (lf 139273)) (lf 3959857203) (lf 132506252353737) (lf 132507192107185)) (node (node (lf 7969822190145161576596) (lf 105564391079976) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 104466222637210) (lf 1794139) (lf 3547567)) (node (node (lf 123708011454621) (lf 13422755912) (lf 123708011454621) (lf 123708011454621)) (lf 106115288670369) (lf 1008928926708908190) (lf 3244351))) (node (node (node (lf 1351813) (lf 1089553) (lf 1351813) (lf 1351813)) (lf 7315365933) (lf 981897982156300482) (lf 15973843114)) (node (node (lf 10403111059) (lf 11274616849) (lf 10403111059) (lf 10403111059)) (lf 101167217803412) (lf 48933972254741) (lf 811059)) (node (node (lf 120409073885339) (lf 12080300084) (lf 120409073885339) (lf 120409073885339)) (lf 68723570810909) (lf 53332555817045) (lf 3326223)) (node (node (lf 29139809902627) (lf 16912449622) (lf 29139809902627) (lf 29139809902627)) (lf 55530236715075) (lf 1013430876934635680) (lf 3342673))) (node (node (node (lf 110512261243017) (lf 15301640197) (lf 110512261243017) (lf 110512261243017)) (lf 4228243499) (lf 15906480325) (lf 16980484325)) (node (node (lf 117108525670547) (lf 14630469649) (lf 117108525670547) (lf 117108525670547)) (lf 35737953558569) (lf 12617996333166656897094) (lf 16980476092)) (node (node (lf 14832345243) (lf 835638) (lf 14832345243) (lf 14832345243)) (lf 139100905971885) (lf 123709890977949) (lf 3359011)) (node (node (lf 125906229502117) (lf 16107044966) (lf 125906229502117) (lf 125906229502117)) (lf 125908377215173) (lf 130307766132901) (lf 3277149))) (node (node (node (lf 918828892453732484) (lf 11274616839) (lf 918828892453732484) (lf 918828892453732484)) (lf 62125695688745) (lf 14966972615) (lf 1648379043718479918)) (node (node (lf 83573018345606) (lf 10200989720) (lf 83573018345606) (lf 83573018345606)) (lf 106115288703129) (lf 53332287332425) (lf 8121098337)) (node (node (lf 10671579287) (lf 116561118134336) (lf 10671579287) (lf 10671579287)) (lf 12953575599) (lf 9298167940976811278492) (lf 3424565)) (node (lf 95668720124038) (lf 113263121064070) (lf 62129454243941) (lf 3244399)))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (lf 11745452195) (lf 8560262138234951729288) (lf 132506789388457)) (node (node (lf 1187977) (lf 15301640199) (lf 1187977) (lf 1187977)) (lf 3691405347) (lf 8855446076609772716176) (lf 132507057660081)) (node (node (lf 1269787) (lf 119858042454056) (lf 1269787) (lf 1269787)) (lf 1548349) (lf 104576584825608357357961242) (lf 3227913)) (node (node (lf 8265006124671624773776) (lf 123159530176596) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 869299194305052832) (lf 123710025212121) (lf 3522881))) (node (node (node (lf 188423) (lf 12080685108) (lf 188423) (lf 188423)) (lf 15906218155) (lf 6241787981) (lf 1941613)) (node (node (lf 46730922074131) (lf 442385) (lf 46730922074131) (lf 46730922074131)) (lf 30239992635415) (lf 12544182333624451366932) (lf 8120901689)) (node (node (lf 120409073868947) (lf 12080431156) (lf 120409073868947) (lf 120409073868947)) (lf 106115557187741) (lf 51133398294557) (lf 3178773)) (node (node (lf 29140078370853) (lf 131956025983066) (lf 29140078370853) (lf 29140078370853)) (lf 55531042054213) (lf 6913024067) (lf 3473749))) (node (node (node (lf 237585) (lf 16107044869) (lf 237585) (lf 237585)) (lf 11879702699) (lf 5436465223) (lf 16980484269)) (node (node (lf 117110136316053) (lf 15301640209) (lf 117110136316053) (lf 117110136316053)) (lf 66524279136297) (lf 12617996332616565440534) (lf 139104060407996)) (node (node (lf 12684861589) (lf 105565599039546) (lf 12684861589) (lf 12684861589)) (lf 9298010295745849426076) (lf 139103053766861) (lf 3227943)) (node (node (lf 1368103) (lf 138554572243056) (lf 1368103) (lf 1368103)) (lf 8412670170696942895236) (lf 129757943210148) (lf 3440993))) (node (node (node (lf 9961593105864873607174) (lf 442375) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 106114751783081) (lf 62127843434569) (lf 16175194319)) (node (node (lf 84628054144109948558278664) (lf 116558433779736) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 105565532881048) (lf 66526426865689) (lf 3162371)) (node (node (lf 14966579351) (lf 125357211287616) (lf 14966579351) (lf 14966579351)) (lf 864796144299262110) (lf 53332690034775) (lf 3359031)) (node (lf 89464347826474012186542088) (lf 99135754527523827993837576) (lf 66528037642343) (lf 3457393)))) (node (node (node (node (lf 873787397950718084) (lf 3416479) (lf 873787397950718084) (lf 873787397950718084)) (lf 1417261) (lf 50033081294923) (lf 131957033566376)) (node (node (lf 1204243) (lf 16107044871) (lf 1204243) (lf 1204243)) (lf 11363464596172608782356) (lf 6107619411) (lf 8892402629997261095088)) (node (node (lf 50031738740763) (lf 131952670539816) (lf 50031738740763) (lf 50031738740763)) (lf 33539064504349) (lf 121510733373595) (lf 3244301)) (node (node (lf 3422871587) (lf 14228062292) (lf 3422871587) (lf 3422871587)) (lf 4765294659) (lf 123709890961569) (lf 3227975))) (node (node (node (lf 1237127) (lf 13422862408) (lf 1237127) (lf 1237127)) (lf 12684992677) (lf 14027432139) (lf 68727060930637)) (node (node (lf 46731190542357) (lf 12885426193) (lf 46731190542357) (lf 46731190542357)) (lf 11437233557518980268054) (lf 120960776315076) (lf 8255135803)) (node (node (lf 981886983952621714) (lf 12482723894) (lf 981886983952621714) (lf 981886983952621714)) (lf 139100906021045) (lf 68725987057749) (lf 3375385)) (node (node (lf 88253503491431971867082756) (lf 15033221216) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 97926681115943859833552900) (lf 59930162520101) (lf 3408215))) (node (node (node (lf 1286289) (lf 16912449541) (lf 1286289) (lf 1286289)) (lf 11745452199) (lf 7449862223) (lf 139104396091597)) (node (node (lf 30238247673875) (lf 16107044881) (lf 30238247673875) (lf 30238247673875)) (lf 66524816023605) (lf 66526426882133) (lf 16040845503)) (node (node (lf 1302559) (lf 119859250413626) (lf 1302559) (lf 1302559)) (lf 35738356211759) (lf 123709890928797) (lf 3522857)) (node (lf 56628540153895) (lf 47833655337027) (lf 57731273482311) (lf 3457381))) (node (node (node (lf 1302663) (lf 12885426183) (lf 1302663) (lf 1302663)) (lf 132503030833321) (lf 114912858317001) (lf 1974385)) (node (node (lf 88520954929301) (lf 125354526933016) (lf 88520954929301) (lf 88520954929301)) (lf 67624193450027) (lf 123709622493385) (lf 3227907)) (node (node (lf 87045020344130017658339344) (lf 138551351017536) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 96716463925156082222497824) (lf 52232909938719) (lf 3506487)) (node (lf 128105521160357) (lf 119311039013063) (lf 66527500754985) (lf 3424627))))) (node (node (node (node (node (lf 548883) (lf 3375481) (lf 548883) (lf 548883)) (lf 8560118009301034107016) (lf 114912455598217) (lf 66527500738633)) (node (node (lf 1695919) (lf 14228185172) (lf 1695919) (lf 1695919)) (lf 8855301943827497320592) (lf 123709085556937) (lf 7584194641)) (node (node (lf 119309428007061) (lf 98967321215016) (lf 119309428007061) (lf 119309428007061)) (lf 103916399583387) (lf 123159866671256) (lf 3449251)) (node (node (lf 123708011454623) (lf 125357748158536) (lf 123708011454623) (lf 123708011454623)) (lf 106115691323553) (lf 15101321375) (lf 3522875))) (node (node (node (lf 565253) (lf 1106053) (lf 565253) (lf 565253)) (lf 7315267629) (lf 13893198019) (lf 15906463915)) (node (node (lf 82814444134824463330082835) (lf 16912539772) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 103915996881045) (lf 1744981) (lf 1007699)) (node (node (lf 120407194837147) (lf 105565196386356) (lf 120407194837147) (lf 120407194837147)) (lf 35738221977629) (lf 120960977551514) (lf 3244303)) (node (node (lf 11476983971) (lf 835670) (lf 11476983971) (lf 11476983971)) (lf 111063963566275) (lf 1013431976714764448) (lf 3195211))) (node (node (node (lf 79790579942186610048679940) (lf 14630821978) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3288719399) (lf 14832771277) (lf 16980517101)) (node (node (lf 86321931657363) (lf 14228267092) (lf 86321931657363) (lf 86321931657363)) (lf 31339772813353) (lf 990910679573102740) (lf 14020088513050138345532)) (node (node (lf 10805813403) (lf 14630469686) (lf 10805813403) (lf 10805813403)) (lf 139101174472885) (lf 123709890978005) (lf 3277083)) (node (node (lf 99517413531813) (lf 131956697071716) (lf 99517413531813) (lf 99517413531813)) (lf 125908377182403) (lf 13134550210374361710628) (lf 3359067))) (node (node (node (lf 1417373) (lf 1187975) (lf 1417373) (lf 1417373)) (lf 16040583343) (lf 13893198023) (lf 1957999)) (node (node (lf 47832447049751) (lf 16912621692) (lf 47832447049751) (lf 47832447049751)) (lf 66524816023577) (lf 66526426882121) (lf 8389533793)) (node (node (lf 10805829787) (lf 12483231802) (lf 10805829787) (lf 10805829787)) (lf 106115691405487) (lf 9298167940976811344076) (lf 3260721)) (node (lf 96218610196643) (lf 98530627489893313900199942) (lf 13208337187768711561254) (lf 3506535)))) (node (node (node (node (lf 1597573) (lf 3473785) (lf 1597573) (lf 1597573)) (lf 11745468587) (lf 8560262142083443769540) (lf 66528037642281)) (node (node (lf 270353) (lf 14630838362) (lf 270353) (lf 270353)) (lf 3557187619) (lf 8265082710607389065360) (lf 132507192074449)) (node (node (lf 7969822186296669536392) (lf 109962437656616) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 855787295844155546) (lf 67626341212251) (lf 3383707)) (node (node (lf 123708011454617) (lf 138551887888456) (lf 123708011454617) (lf 123708011454617)) (lf 7121298999747529801888) (lf 1843297) (lf 3277119))) (node (node (node (lf 1613957) (lf 1187973) (lf 1613957) (lf 1613957)) (lf 11879686315) (lf 1679437) (lf 130857723052202)) (node (node (lf 84672462880915) (lf 11275477032) (lf 84672462880915) (lf 84672462880915)) (lf 103366241058964) (lf 51132995510293) (lf 679987)) (node (node (lf 102815008776339) (lf 119858847760436) (lf 102815008776339) (lf 102815008776339)) (lf 95509714830349899919622172) (lf 68725987057755) (lf 3391763)) (node (node (lf 55528088969251) (lf 123159932829786) (lf 55528088969251) (lf 55528088969251)) (lf 55531042021443) (lf 6913040483) (lf 3375445))) (node (node (node (lf 6198790635083801870468) (lf 15301910628) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4228243495) (lf 15906611405) (lf 15906676941)) (node (node (lf 117110136283283) (lf 14630920282) (lf 117110136283283) (lf 117110136283283)) (lf 35737953558553) (lf 12617996333166656897046) (lf 16980345020)) (node (node (lf 10805813397) (lf 16107044918) (lf 10805813397) (lf 10805813397)) (lf 139100905971869) (lf 121510733455565) (lf 3178789)) (node (node (lf 6641602578041397330052) (lf 983142) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 125908377247941) (lf 128108474179749) (lf 3318163))) (node (node (node (lf 253969) (lf 11275395112) (lf 253969) (lf 253969)) (lf 91882494582086001678942224) (lf 16040845519) (lf 1974511)) (node (node (lf 86871620378758) (lf 102264782405656) (lf 86871620378758) (lf 86871620378758)) (lf 101716973658265) (lf 66526963769429) (lf 8121098305)) (node (node (lf 12819095707) (lf 12885606464) (lf 12819095707) (lf 12819095707)) (lf 12953575583) (lf 9298154428528259072156) (lf 3473717)) (node (lf 1384489) (lf 113263053914246) (lf 66527500755045) (lf 3285391)))) (node (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (lf 12550791339) (lf 8560262142083443769480) (lf 128108474212521)) (node (node (lf 1319057) (lf 15301927012) (lf 1319057) (lf 1319057)) (lf 3691405331) (lf 5839167571) (lf 132506789224625)) (node (node (lf 32437539397651) (lf 123156577386536) (lf 32437539397651) (lf 32437539397651)) (lf 35738222026805) (lf 104576584816600607743361050) (lf 3260681)) (node (node (lf 1335331) (lf 125358553464916) (lf 1335331) (lf 1335331)) (lf 869299194036617376) (lf 123710025212113) (lf 3547567))) (node (node (node (lf 319495) (lf 1089590) (lf 319495) (lf 319495)) (lf 11879686309) (lf 6241755205) (lf 68727060930661)) (node (node (lf 46731190509587) (lf 1187894) (lf 46731190509587) (lf 46731190509587)) (lf 34638307581975) (lf 121510599237829) (lf 1693419987324829752)) (node (node (lf 837756402579759250) (lf 131953475846196) (lf 837756402579759250) (lf 837756402579759250)) (lf 139101174472891) (lf 68725718605901) (lf 3227925)) (node (node (lf 55528357437477) (lf 14630715482) (lf 55528357437477) (lf 55528357437477)) (lf 55531042086981) (lf 6913024035) (lf 3490133))) (node (node (node (lf 368657) (lf 16107217008) (lf 368657) (lf 368657)) (lf 11879702695) (lf 6376005711) (lf 139104396091621)) (node (node (lf 117110136348821) (lf 15302008932) (lf 117110136348821) (lf 117110136348821)) (lf 66524279136281) (lf 1777753) (lf 1958111)) (node (node (lf 14832345237) (lf 109963645616186) (lf 14832345237) (lf 14832345237)) (lf 9298023808193998979228) (lf 139103053766813) (lf 3375401)) (node (node (lf 56627600613411) (lf 16912449656) (lf 56627600613411) (lf 56627600613411)) (lf 8412670172895966150788) (lf 1062977070777794724) (lf 3514795))) (node (node (node (lf 1302673) (lf 1105974) (lf 1302673) (lf 1302673)) (lf 132503030849705) (lf 62128917192777) (lf 16175194287)) (node (node (lf 84628054252200188107210772) (lf 10201251864) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 101716906541208) (lf 66526963769417) (lf 3187075)) (node (node (lf 14966841503) (lf 12885737536) (lf 14966841503) (lf 14966841503)) (lf 1581121) (lf 53332690001999) (lf 3408183)) (node (lf 89464347826477860678582280) (lf 99135754527527676485877768) (lf 62129454243913) (lf 3482023)))) (node (node (node (node (lf 1089541) (lf 3441021) (lf 1089541) (lf 1089541)) (lf 3288703019) (lf 1486230763086635074) (lf 128108407095464)) (node (node (lf 1543675923) (lf 16107233392) (lf 1543675923) (lf 1543675923)) (lf 11363446580124630417428) (lf 5839151171) (lf 1085498367919390896)) (node (node (lf 50031738707987) (lf 11275272232) (lf 50031738707987) (lf 50031738707987)) (lf 68723570860085) (lf 122610245001371) (lf 3260685)) (node (node (lf 6644129827) (lf 138552693194836) (lf 6644129827) (lf 6644129827)) (lf 5033730115) (lf 123709890896033) (lf 3375433))) (node (node (node (lf 1368199) (lf 14227767301) (lf 1368199) (lf 1368199)) (lf 15906218149) (lf 13758980293) (lf 68726792429645)) (node (node (lf 46732801155093) (lf 12886089792) (lf 46732801155093) (lf 46732801155093)) (lf 11437260579666835849238) (lf 990910679573102740) (lf 2072701)) (node (node (lf 1286173) (lf 12885426230) (lf 1286173) (lf 1286173)) (lf 139100906021037) (lf 53332555767837) (lf 3424537)) (node (node (lf 88255274378863047984037892) (lf 131956428636256) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 112713432342723) (lf 57731139018789) (lf 3424599))) (node (node (node (lf 1679505) (lf 16912523388) (lf 1679505) (lf 1679505)) (lf 12819226795) (lf 14027448523) (lf 139104396091565)) (node (node (lf 47830433718291) (lf 16107315312) (lf 47830433718291) (lf 47830433718291)) (lf 31339638497305) (lf 48934106603545) (lf 15973728446)) (node (node (lf 2080595991) (lf 123157785346106) (lf 2080595991) (lf 2080595991)) (lf 35738356211743) (lf 139103322218701) (lf 3162411)) (node (lf 56628003266595) (lf 47834058006599) (lf 57731273252903) (lf 3539301))) (node (node (node (lf 1433735) (lf 12886007872) (lf 1433735) (lf 1433735)) (lf 132504104607917) (lf 132505178595533) (lf 7584211053)) (node (node (lf 119307280507029) (lf 10201382936) (lf 119307280507029) (lf 119307280507029)) (lf 94905178124558541550665770) (lf 123709622493337) (lf 3260675)) (node (node (lf 87046200935750735069642768) (lf 116561655005256) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115691421881) (lf 12913153249393756454942) (lf 3522871)) (node (lf 6789194545579406164104) (lf 128107132035271) (lf 57731273269289) (lf 3473779))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3408249) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1400875) (lf 128107668906181) (lf 66527500738601)) (node (node (lf 927837191354318982) (lf 704519) (lf 927837191354318982) (lf 927837191354318982)) (lf 8855301943827497287824) (lf 132505178579145) (lf 111225344864161882050265136)) (node (node (lf 6789122479188201341064) (lf 11274731560) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105015911211163) (lf 119311240331416) (lf 3482023)) (node (node (lf 106113677893785) (lf 13422608456) (lf 106113677893785) (lf 106113677893785)) (lf 106115557171377) (lf 14967070927) (lf 3178813))) (node (node (node (lf 1122437) (lf 139269) (lf 1122437) (lf 1122437)) (lf 4094009381) (lf 14698537163) (lf 16040681643)) (node (node (lf 10134659219) (lf 10200743953) (lf 10134659219) (lf 10134659219)) (lf 103366442524836) (lf 46734814781461) (lf 1007667)) (node (node (lf 102814874558611) (lf 109963242962996) (lf 102814874558611) (lf 102814874558611)) (lf 68723839311925) (lf 122060489179290) (lf 3260687)) (node (node (lf 93469629776035) (lf 16107044950) (lf 93469629776035) (lf 93469629776035)) (lf 1613893) (lf 1013431976714698912) (lf 3244363))) (node (node (node (lf 79791760533807327459983364) (lf 15033171973) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4228259887) (lf 15906513101) (lf 16175177933)) (node (node (lf 99516071190675) (lf 704529) (lf 99516071190675) (lf 99516071190675)) (lf 31339772813337) (lf 48934106488855) (lf 139104127525053)) (node (node (lf 10537361557) (lf 15033172022) (lf 10537361557) (lf 10537361557)) (lf 139101174472877) (lf 123709890977997) (lf 3178785)) (node (node (lf 125905692598437) (lf 15301804132) (lf 125905692598437) (lf 125905692598437)) (lf 117111747322053) (lf 13134568226422339960868) (lf 3391835))) (node (node (node (lf 1679517) (lf 10200743943) (lf 1679517) (lf 1679517)) (lf 8781505959783715651750) (lf 14966972619) (lf 62129856897103)) (node (node (lf 84022336846697872777953286) (lf 92369177608216) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 66524279021593) (lf 48934106505241) (lf 8389533761)) (node (node (lf 10805829783) (lf 138550948364346) (lf 10805829783) (lf 10805829783)) (lf 106115691405471) (lf 8265136760400524181660) (lf 3375413)) (node (lf 92370185240710) (lf 113812943986883) (lf 13208364209916567142438) (lf 3539303)))) (node (node (node (node (lf 1204359) (lf 3506553) (lf 1204359) (lf 1204359)) (lf 11611234467) (lf 7969930299079227113608) (lf 66527500509225)) (node (node (lf 401425) (lf 15033171975) (lf 401425) (lf 401425)) (lf 3557187603) (lf 8855378520966094717072) (lf 132507191877809)) (node (node (lf 7969822190145161576584) (lf 116559507521576) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103366643761306) (lf 51133398278171) (lf 3178761)) (node (node (lf 7084274890716363292816) (lf 14227783764) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 869299194305118384) (lf 6510338141) (lf 3350935))) (node (node (node (lf 1105927) (lf 10201636888) (lf 1105927) (lf 1105927)) (lf 11611234469) (lf 5167996997) (lf 15839346858)) (node (node (lf 1220629) (lf 12080021521) (lf 1220629) (lf 1220629)) (lf 846777897163456660) (lf 12544200349672429731908) (lf 1666398938913718322)) (node (node (lf 120407194820755) (lf 123157382692916) (lf 120407194820755) (lf 120407194820755)) (lf 106115557187765) (lf 51133398294605) (lf 3490067)) (node (node (lf 29140078338083) (lf 125358956118106) (lf 29140078338083) (lf 29140078338083)) (lf 46734412161093) (lf 6778806339) (lf 3391829))) (node (node (node (lf 7379382255801213173892) (lf 835589) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7449468967) (lf 8707854109071898132676) (lf 15906676909)) (node (node (lf 99516339658901) (lf 15033171985) (lf 99516339658901) (lf 99516339658901)) (lf 66524816023607) (lf 12617969311018801217558) (lf 139104060407996)) (node (node (lf 12684894365) (lf 983094) (lf 12684894365) (lf 12684894365)) (lf 7084401006900703232156) (lf 139103053766869) (lf 3227941)) (node (node (lf 8412490009117514285188) (lf 16912449638) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 7822338331541218279556) (lf 130307497435301) (lf 3342687))) (node (node (node (lf 385041) (lf 12080021511) (lf 385041) (lf 385041)) (lf 91882494649641645491191824) (lf 8781650092566125297862) (lf 16175194319)) (node (node (lf 86871553228934) (lf 105563317338136) (lf 86871553228934) (lf 86871553228934)) (lf 106115288604825) (lf 53332287332377) (lf 8120967233)) (node (node (lf 14966579355) (lf 119859653066816) (lf 14966579355) (lf 14966579355)) (lf 12819325103) (lf 9298167940976408625308) (lf 3506485)) (node (lf 57727112241189) (lf 1646665) (lf 57731273498697) (lf 3309935)))) (node (node (node (node (lf 1597587) (lf 3375485) (lf 1597587) (lf 1597587)) (lf 12550758563) (lf 8560262142083443753096) (lf 132506789159081)) (node (node (lf 1450129) (lf 835591) (lf 1450129) (lf 1450129)) (lf 1482805) (lf 6107603027) (lf 1085498367919587536)) (node (node (lf 50031738724379) (lf 125355600674856) (lf 50031738724379) (lf 50031738724379)) (lf 68723839311931) (lf 122610379350219) (lf 3178765)) (node (node (lf 2885984291) (lf 14227914836) (lf 2885984291) (lf 2885984291)) (lf 869298094524989600) (lf 123710025179345) (lf 3195205))) (node (node (node (lf 581639) (lf 12483338298) (lf 581639) (lf 581639)) (lf 12685025453) (lf 7315497029) (lf 62129722662989)) (node (node (lf 46732801122323) (lf 12482723857) (lf 46732801122323) (lf 46732801122323)) (lf 11437260579666835947558) (lf 119311307415701) (lf 8389615707)) (node (node (lf 981871590655615122) (lf 12080578612) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916399665325) (lf 68725718605853) (lf 3277077)) (node (node (lf 55528894308389) (lf 138553095848026) (lf 55528894308389) (lf 55528894308389)) (lf 97926090784102505085681668) (lf 1876069) (lf 3539285))) (node (node (node (lf 630801) (lf 983045) (lf 630801) (lf 630801)) (lf 12819243183) (lf 6375989319) (lf 132507057823949)) (node (node (lf 7822122132367603810436) (lf 835601) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 35737953542185) (lf 53332287348821) (lf 1958079)) (node (node (lf 14832607389) (lf 116560715481146) (lf 14832607389) (lf 14832607389)) (lf 1564735) (lf 123709890928845) (lf 3408169)) (node (lf 30239724216359) (lf 8412670172896167501956) (lf 127558718357668) (lf 3375461))) (node (node (node (lf 1433745) (lf 12482723847) (lf 1433745) (lf 1433745)) (lf 132504104607919) (lf 101553901283135817486237712) (lf 1958095)) (node (node (lf 84628054252196339615170568) (lf 119856968712216) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 105565532782744) (lf 66526963769369) (lf 3195139)) (node (node (lf 8191210140627843104918) (lf 131954281152576) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738356260913) (lf 53332690001951) (lf 3424567)) (node (lf 89464347826477860678565896) (lf 99135754527527676485861384) (lf 62129454243881) (lf 3359091)))) (node (node (node (node (lf 73733) (lf 3383707) (lf 73733) (lf 73733)) (lf 3020251173) (lf 13893214411) (lf 131957033337000)) (node (node (lf 1812111379) (lf 983047) (lf 1812111379) (lf 1812111379)) (lf 11363464594523139899412) (lf 5839151123) (lf 1085498367650955440)) (node (node (lf 10404224882845128286226) (lf 138549740404776) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 68723570860077) (lf 122060556427466) (lf 3293453)) (node (node (lf 87650737709102135901454371) (lf 14630469718) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 13356277955) (lf 123709622460577) (lf 3408201))) (node (node (node (lf 1630343) (lf 14228168788) (lf 1630343) (lf 1630343)) (lf 15906349229) (lf 14832738507) (lf 68726792429613)) (node (node (lf 46732801187861) (lf 13422362641) (lf 46732801187861) (lf 46732801187861)) (lf 11437260579116744491030) (lf 120960776315028) (lf 8389501021)) (node (node (lf 1946378261) (lf 13422362678) (lf 1946378261) (lf 1946378261)) (lf 139100906021021) (lf 68725718556749) (lf 3473689)) (node (node (lf 99517145063587) (lf 15033368672) (lf 99517145063587) (lf 99517145063587)) (lf 117111478853827) (lf 59930162274341) (lf 3473751))) (node (node (node (lf 1286277) (lf 139271) (lf 1286277) (lf 1286277)) (lf 16040452267) (lf 14027448519) (lf 139104127590605)) (node (node (lf 47830836387863) (lf 983057) (lf 47830836387863) (lf 47830836387863)) (lf 66524279119913) (lf 53332287348809) (lf 8389599345)) (node (node (lf 6375596059) (lf 125356808634426) (lf 6375596059) (lf 6375596059)) (lf 34638576148527) (lf 139103322218653) (lf 3195179)) (node (lf 56628540137507) (lf 56630687899719) (lf 56631493189671) (lf 3359079))) (node (node (node (lf 1695879) (lf 13422362631) (lf 1695879) (lf 1695879)) (lf 132504104607913) (lf 123709085573321) (lf 7584211025)) (node (node (lf 119307817394327) (lf 131951596797976) (lf 119307817394327) (lf 119307817394327)) (lf 94905178124558541550665754) (lf 119311307448473) (lf 3326211)) (node (node (lf 88521357631641) (lf 13422477384) (lf 88521357631641) (lf 88521357631641)) (lf 106115691421873) (lf 15101321435) (lf 3359035)) (node (lf 8560081976655523119240) (lf 128107668906183) (lf 66528037642341) (lf 3506547))))) (node (node (node (node (node (lf 1204357) (lf 3424633) (lf 1204357) (lf 1204357)) (lf 32438747504683) (lf 128106595131529) (lf 57731139051561)) (node (node (lf 1187857) (lf 1106006) (lf 1187857) (lf 1187857)) (lf 3691421747) (lf 132506252353741) (lf 132507192107217)) (node (node (lf 7969714099905612644488) (lf 102265856147496) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 104466222637226) (lf 123159866572952) (lf 3514795)) (node (node (lf 123705863938201) (lf 131954818023496) (lf 123705863938201) (lf 123705863938201)) (lf 106115557105825) (lf 14967070879) (lf 3211583))) (node (node (node (lf 1220741) (lf 1187845) (lf 1220741) (lf 1220741)) (lf 7315234853) (lf 14698504387) (lf 15973843146)) (node (node (lf 10403094675) (lf 10201735192) (lf 10403094675) (lf 10403094675)) (lf 103366442524820) (lf 51133264076869) (lf 811091)) (node (node (lf 120407060603027) (lf 116560312827956) (lf 120407060603027) (lf 120407060603027)) (lf 68723570810925) (lf 1810525) (lf 3293455)) (node (node (lf 1351717) (lf 983126) (lf 1351717) (lf 1351717)) (lf 46734143692867) (lf 1013431976446263456) (lf 3178833))) (node (node (node (lf 79791760605864921497911300) (lf 15033475168) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7449485359) (lf 14832738501) (lf 16175177901)) (node (node (lf 117108257235091) (lf 1187926) (lf 117108257235091) (lf 117108257235091)) (lf 66524279136309) (lf 47834326425623) (lf 16980476124)) (node (node (lf 12684861595) (lf 15301640246) (lf 12684861595) (lf 12684861595)) (lf 139101174472861) (lf 139103322218715) (lf 3277089)) (node (node (lf 125906229469349) (lf 138553766936676) (lf 125906229469349) (lf 125906229469349)) (lf 125907840344261) (lf 130307766132933) (lf 3490139))) (node (node (node (lf 1679533) (lf 10201653272) (lf 1679533) (lf 1679533)) (lf 1450033) (lf 16040714443) (lf 62129856897071)) (node (node (lf 87421443301523) (lf 98966247473176) (lf 87421443301523) (lf 87421443301523)) (lf 106115288703145) (lf 66526426882073) (lf 8389402689)) (node (node (lf 12819112095) (lf 109964048269376) (lf 12819112095) (lf 12819112095)) (lf 12953575611) (lf 9298167940976811344028) (lf 3391797)) (node (lf 95668787273862) (lf 109964519030918) (lf 1908841) (lf 3244397)))) (node (node (node (node (lf 1335431) (lf 3539321) (lf 1335431) (lf 1335431)) (lf 12550774955) (lf 8560226109437932765320) (lf 132506789388489)) (node (node (lf 663569) (lf 15033491552) (lf 663569) (lf 663569)) (lf 3959873587) (lf 8855446076609906966672) (lf 132507057856721)) (node (node (lf 7969822190145161560200) (lf 11274993704) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 104466155389082) (lf 104576584825608357357961290) (lf 3211529)) (node (node (lf 8264866511433774596240) (lf 119860995244116) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 869299194305118368) (lf 106389051217826615441096736) (lf 3408193))) (node (node (node (lf 73735) (lf 11275378728) (lf 73735) (lf 73735)) (lf 12684992683) (lf 5436448837) (lf 15973564586)) (node (node (lf 29138736029715) (lf 12080783412) (lf 29138736029715) (lf 29138736029715)) (lf 31339772698647) (lf 12544200349672429731860) (lf 8121032761)) (node (node (lf 120409073901723) (lf 125356405981236) (lf 120409073901723) (lf 120409073901723)) (lf 106115557187757) (lf 68725718605909) (lf 3522835)) (node (node (lf 55528894275619) (lf 14630568026) (lf 55528894275619) (lf 55528894275619)) (lf 55530505183301) (lf 6778806307) (lf 3424597))) (node (node (node (lf 7379454313395251101828) (lf 1089638) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7449600047) (lf 1695823) (lf 16980484301)) (node (node (lf 117108525703317) (lf 15033573472) (lf 117108525703317) (lf 117108525703317)) (lf 31339772715033) (lf 12617996333166656798742) (lf 139104060407996)) (node (node (lf 14832378013) (lf 16912449590) (lf 14832378013) (lf 14832378013)) (lf 9298023808194401632412) (lf 121510733455517) (lf 3260709)) (node (node (lf 8412526040113556504708) (lf 16107110512) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 8412634141899923931268) (lf 129757943210180) (lf 3408225))) (node (node (node (lf 647185) (lf 12080701492) (lf 647185) (lf 647185)) (lf 132503030849709) (lf 1712209) (lf 16175194287)) (node (node (lf 1253401) (lf 109961363914776) (lf 1253401) (lf 1253401)) (lf 105565532881064) (lf 66526426865737) (lf 7584096321)) (node (node (lf 12819095703) (lf 123158187999296) (lf 12819095703) (lf 12819095703)) (lf 12819325087) (lf 1826911) (lf 3522869)) (node (lf 89464347826477860678582308) (lf 99135754527527676485877828) (lf 57731273498665) (lf 3342703)))) (node (node (node (node (lf 1597603) (lf 3391869) (lf 1597603) (lf 1597603)) (lf 837765199746654370) (lf 1663051) (lf 131957033566408)) (node (node (lf 1712273) (lf 1106022) (lf 1712273) (lf 1712273)) (lf 11363464596172608782372) (lf 5704933395) (lf 1085498367919587504)) (node (node (lf 32437673615379) (lf 11275124776) (lf 32437673615379) (lf 32437673615379)) (lf 33539064504365) (lf 122610379350171) (lf 3195149)) (node (node (lf 6644080675) (lf 131955623329876) (lf 6644080675) (lf 6644080675)) (lf 1597507) (lf 123710025113761) (lf 3342661))) (node (node (node (lf 1122439) (lf 12885991488) (lf 1122439) (lf 1122439)) (lf 15906250925) (lf 7315628109) (lf 62129722662957)) (node (node (lf 29139004497941) (lf 12483436602) (lf 29139004497941) (lf 29139004497941)) (lf 11437260579666835947542) (lf 121510330671253) (lf 8389615675)) (node (node (lf 981886983818403986) (lf 138550545711156) (lf 981886983818403986) (lf 981886983818403986)) (lf 103916399665309) (lf 53332555767885) (lf 3277079)) (node (node (lf 55528894341157) (lf 125359358771296) (lf 55528894341157) (lf 55528894341157)) (lf 97926681079912863791333380) (lf 59930162520133) (lf 3359063))) (node (node (node (lf 9887797121271134814212) (lf 1089656) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 16040468655) (lf 7449731143) (lf 132507057823917)) (node (node (lf 1237015) (lf 1187942) (lf 1237015) (lf 1237015)) (lf 35737953542169) (lf 48934106603593) (lf 1827007)) (node (node (lf 8117414157133615939732) (lf 12482953274) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738356244535) (lf 139103322218709) (lf 3457321)) (node (lf 56628003282983) (lf 1630279) (lf 129757741613220) (lf 3391845))) (node (node (node (lf 1695889) (lf 12483354682) (lf 1695889) (lf 1695889)) (lf 106114751766697) (lf 101553901350691461298487312) (lf 1958063)) (node (node (lf 84628054252200188107210760) (lf 123155503644696) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1531963) (lf 66526426767385) (lf 3219847)) (node (node (lf 1318945) (lf 12885884992) (lf 1318945) (lf 1318945)) (lf 4362592317) (lf 52232909938767) (lf 3473719)) (node (lf 128104984289445) (lf 128106595147973) (lf 66527500755017) (lf 3391859)))) (node (node (node (node (lf 172037) (lf 1105925) (lf 172037) (lf 172037)) (lf 3288703013) (lf 13758980291) (lf 16040960203)) (node (node (lf 3422724115) (lf 1106040) (lf 3422724115) (lf 3422724115)) (lf 11363464596172608667668) (lf 6107586627) (lf 1085497268139327664)) (node (node (lf 10404368998033204142098) (lf 12080037940) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 68723570860061) (lf 122060556427418) (lf 3162383)) (node (node (lf 11208532131) (lf 15033172054) (lf 11208532131) (lf 11208532131)) (lf 13624713411) (lf 1013431976714764496) (lf 3457353))) (node (node (node (lf 1122313) (lf 1089622) (lf 1122313) (lf 1122313)) (lf 8707709976289488486564) (lf 15906480331) (lf 13429734148748914294828)) (node (node (lf 83417800140907063963435012) (lf 13422960712) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1515577) (lf 118761551593620) (lf 8389500989)) (node (node (lf 4093878293) (lf 14227767350) (lf 4093878293) (lf 4093878293)) (lf 106115557138605) (lf 68725718556701) (lf 3490073)) (node (node (lf 125905424130211) (lf 138553498501216) (lf 125905424130211) (lf 125905424130211)) (lf 125907571876035) (lf 13134568226422340206660) (lf 3490135))) (node (node (node (lf 1417349) (lf 1187847) (lf 1417349) (lf 1417349)) (lf 12819226791) (lf 14966989007) (lf 139104127590573)) (node (node (lf 47832447000599) (lf 1187960) (lf 47832447000599) (lf 47832447000599)) (lf 66524279119897) (lf 66526963769431) (lf 8389599329)) (node (node (lf 4228112407) (lf 12483084346) (lf 4228112407) (lf 4228112407)) (lf 34638576148511) (lf 139103053717709) (lf 3309867)) (node (lf 56628540203047) (lf 56630687883331) (lf 13208364209916567371846) (lf 3408231))) (node (node (node (lf 1433759) (lf 13422878792) (lf 1433759) (lf 1433759)) (lf 7084346957107568115856) (lf 132505178595529) (lf 7584210993)) (node (node (lf 119307817394325) (lf 10201530392) (lf 119307817394325) (lf 119307817394325)) (lf 94905178115550791936065562) (lf 123709622395033) (lf 3350935)) (node (node (lf 106113677910169) (lf 119860189937736) (lf 106113677910169) (lf 106113677910169)) (lf 106115691389105) (lf 123710025195679) (lf 3391803)) (node (lf 8560118005452542083208) (lf 119311039013061) (lf 62129454227529) (lf 3539315))))))
set_option maxRecDepth 524288 in
private def p2466246 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3ac08782bf05d62c32587c2e516092c3635988ab0bce183420a88be961701cc43180a501d928462498a1096131acc2658b079552200a582c60d0d652c0e30588da9603037c2654aff882622fa57ec0df0e161edc2654af595ea0a6257dc097012a19ac321869a95f315f42d24af7892612b257acaa90ec92bce24984ae93d71ab44f586b28f23151c36547098e121e42542ca850d852bc606f8aef851e0ada576c6630bc12bae1d785be95d3126c5024ae786ae0ada05cc85f104e021c05880b914011bd640986f48e2f1c5c0384ae5850e0ada571c2c711651d5e05d875695c30b641448313052d2b7e3188a308e2b1c5402b4add8ade169256dc49315b302ec2574ad78c060ec42df4a058de6281256ac3dd09912b4e4068707095d2b4604a80930dc222ec361831106360e441b388b6959f02ec14c4acd876216fc3d884ac95970e7c21d83d294d32b243ec865914d12b2636586c90ac22a1a3ecc3470fb12b1e563855b0cba1b1a563ca6b0d8e1b242ae87d8958b28a42144ac3888e0f3255ec44707a52aee55d865d0cbe2af2560c5d510952afe55d865b0cb22af650a8069068e1b2a55dc6c70d920d1450a4607957626143038916957717b42f7890a942b154c50a4ab98ce211fc34e4ab785da062c0864ab589fe169a559c343054d2ac63598aaf156129ee0a7844b14f52ac626c8a6e8f3f1fcc3cf4aaf94ae2012556c23900d11eee40487ba9557283c2644aa9903a1eda553c84d14a62122552c7250fd61e2a551c6430d8d2a8632d83490d912a5e1a58349152d2a7e1ee85de953b190c2a386cc95370b9c5314a6185ce298254cc5270d952a5e32c8068952b0cb4152472985ce09f41c546ff80e21bfc3944a9386360bf23eec7dd103a1e6a548c3390d9d2a3e19986ca951b19540344a8b86861b2a3acc7090eb1294e011802114a52a261e485ce950f196453d49ed93da1da2542c9ed0f5d2a0e2d585de950316ac2f147858fae1d5212fc25f01090cae3c2832a8ecf20643b34a7f8bee1aca53ec4890c2a09f434e47d790321f5a53dc65b00d129e64fd87528e7f1f4c39f4a778aaa0f1425c4a758e06201a539c6330bd228c2538c339061129be011801f0ead29b61e580688eaf124c25847058e0a1d5a535c65f00d129a62af86c694cf206440b4a6586ce27da531c27d0725291e52381f094c309f41ca4a5f8a86147a3b7c7090edd1f661a280688e0f1c1c3d947b18fb21fcc3d84a5d8536296e3d98a598fa61db252bc8190f592956510876a94a716ac2e14a518f3e1fcc405475190021d42527c70b0ef9293640186b29497008400f829a948f291c3ab47a18e0e1e82524c79f148f1c1440586b2948b19243644a4387c2132422c85de8f331c8c4008798948312642bb83e1099128965128766947f0d0c1ca4a3d86861b2251dc28906360a5a51cc5b109361ab251bc81d0fb928d6223806894670ec42e14a318b561702517c33f00d128a621e8a28945b17542e884490cae01a2515c2150c5d28a621f86c6944f12b41eb83a50745289640c88049437038c07089f294131ddc3f0c7f30fc11c8650d89bf0e422824311820f119e211c512833d00d210f43634a25943626fc3908a090c461b2250dca090e42084c10a820f119e223c42386b51356109c2128421003202140348a1b02620dbc0aa8308943728243908213042a233c44788470d6a26ac2138a1b0032288e098851e94431c143ec4a1f81be0ada50cc1d90569284626584af141f28643db4a09941e1c84109820f119e223c4238a11137e1ad44d5812f0252286c50480690a3a112c3134a1194221b2c5078a11119e211c0a48a1d8c9e1b22507ca1f143a14944d586b5137e288432186db13760d9c507896e9443284450e852513561ad436489be943f223c4678a1114120dbc1844a1d94221b5c1844a118e42084c467888f060628444df86b51356149450dc5870b0a0212508c8cf108e0ccc503896f142219ac3134a198e161eaa4ffc005036e27fa50ac55100d11c86390830d111e233c50a8a090c5e18a43908847140e26fc35a89ab084a021450bc36d061d2856390836f061d281e19e864e8e43233c44788470e42051c503812f1412284e314862f047a10fc0344a078e42051c46788471356284c35a8a068e43233c4238a15026204944d583070d6a1c844df864f0c512856423888f119e0c1c0b587210c5218bc21f8a150032285c094842500d2021411d825f0349285e4d581350d6a052436589be942b233c447842306da0212390c16b119e223c1318720942726ac35a89bf066625bc314866b142326ec507c6eb137928360d381a4941719dc3144a098cee1c8633a80848e2f1c8437bc0570dee1c5a503c64f137d281637880049407109c3164a01800a27fe02b86f110221c524fec80313f720743b8464f8ca2193c03449f9884a161428e49f7865a0c224fac3b1130127ce0ee81df13e3001403886f510261c824f7c72100e127b6381881a93d71fd440e880293d30e7c31349e781a212fa4f2c2d91275278e49d82e1120927864f0899f09e625f24f0c4df09c626024efc93d09c625024eec9db12760b6448f49db858e0b3449149d993b227144e585e9139d27664ec89c10be2270a4ecc5eb0bfa27224eac9d513ae263426f899093af13ac26c899e93ab26644d384d51379) (q (ReplayFast.packedGroup 6 0x147421f869e96671a5c222869c966306241c84b2f8b56264a37ac6f500091e564098794965b01240824b2b845a0c1a594c1dd0b661782552c6650cce01c45528360964f08541834b25834e0a5a590c1c71529063e0b18143031d2c4e58985de963f12644c74b138d4e1332588c4890d392bfe1e385ce951b0c3c18381471425195e32b8a8c95f7147c28e823d028e28a40344ae381be13942664ad38ac2157c0344ad18ab615740344acd80ca019c1a64a97888a122a52cc5ab15992956164828f06ae0ad23fbc7f70d59097e01d825e84e709cc339869c9473009c01584be941b0a241438938900f06d44038a109177227c04248b78f0a07c242fca0d14611c7e408871e900f295414b47f18d5a2c8426447af90962a5c4974737804e00ac26040e580e2039439287eb0e6d1eb614482968ef717a42df473b90121eba23ac8090e75021e2d585ef100d016e3c9877a80b3064c04b809300b2016c04387ad0fe2155c23a48278fc21ef23f9c4290c4d1fc60438193012e024c02c805b0b4e15a23e1c7f30fe11ece37488ce8f5b169c2b24087810e231a3bec7b314b20a623b8c3a509591c2e3d688190e032014359408791be232c23a819300b2016c293870b0aee1df4043856a83f30acc2f2408783f21b6c45988d7010e114638085f111b5021e228835509a6217c043882715f6236c37588bb06ce22dc35c828f0d6620144018819103a1fdc3b88a390f6f0adc50d82b488a32b8c22888ae83f3230c24c84d315a213fc0fc8ae30f8622ba0fcc8bf161a1acc4028803103220743d687b715e612b405683a50762234c33581f88e471c8c03841f9917e024c04888d707ba192426685cf0bae035c30e81f902092b464618499114e2b4445d86eb16152b462698afb11b62b4458a809501261bcc35988af10060d0c40e83910ee22b4a3bec47509a6064c27c84fb0aae22fc45388e30efa1b7437088db11762c343598803103a1dc45698af18cd61b6a569c35506ce22cc57888b6902f0f74266470b88ea016402d88170e162b4c2b584f916212b4e38088db15a317c446b481795c622bc3be87c388a222ca3bec47500b2016c2b584fb162a229a385c4751196126426986b3100620743db84c90e1622fc27f8b1e88eb016402d88cf08ea15a2385c3dd11ad1c0604b80950bce2bfa2c8c215061d064e58988e3118e064c2b7852711be1b8436f86dd1176233c46d85430b22232c24c86b50efa205c38588b30d6a126438087c2902f025c04a8803102a205c4578ad1149b18c4335869a902f0afc17482e7114e22ac27386b30c1a2b4c45f47c38f861fd428886ad02220a1c14788af14ca22da380c2bf012e0254335869d0e02179c58d87b7117e1c2c2718a4c8e030afc04b80950d3a1a6c2f38631163622fc27186b316022014453870105d2205c56888ae9637183c46b85ab11a51df635a856f012e02540498393072a0d5436c836706221a6c45b88b30c620a3c36188150e161df43e182fb0a1e081420b862e9627064c03b80730a9a155c2c44b038ede0a5a569c0970122179c30284150792234a51fc287052d289e18886310d9128460da8a30900f06d42e147998f3201c23d3c0bb05351dd60ec85e08e0720243ba46f389e202ec56986b28a030d0c32186c888a3025404982bf059a28fc45d419380b601640c9856d0afa15aa0c9c8c3118e124c2b7852700ee01cc50888cf0b122c6c26a85150a2e1b5c46f85010a0622cc0c986f310061c2c3db84cb01ae1142379c09501261bcc1c988bb059a2c0a379c2bf05d22c0c45d445189aa024c04888050e021eb457980ad020a0ba4592419381de237c45984d5092615bc2938863105622bc1638b1310062014379870b0e021edc3d684cb15e6035c05680ab0032064c22846f38926200c402870b0e021edc3d68a27099111d646f86e91615114645988af07da237c26a849310be209c0438803100a201c38587010e061edc3d687d1099613242568af30136038c1cc80bd000a1bc437987450f4e2c9c1b981790b1e1ba4217845108e92c9e46f8b258dda22ea589c6ed162622ea591c7bf0fa61de2590c7b910321fda58ec49307ba0ec42648a0f09592c2e57d88da9423230c46384930ade149c04980910b222c2c50888df1176136458e8b031006201438587010f6e1eb457980ad020e2c7e58b88a696071b8458188e2963b024c04882bf05c604344534b03812e025435985e70dd6236c57fc69f0ca6235c2f588d294232c6c46188c711be1364585856f0a4e016c02c8aff114e2c742be8b150ad61acc58188af0176284406f88b29607179c04b809501260d0c1ca839105ce1b64455869d16052c7626c849316312c6e46188c711be136458584930ade149c02d8059119e15b437688bb15fe229c58a8b131633200c38587b7162f2c044594b1585a622ca589c097012a024c35985e70dd2236c34e869f0db21b141c84aff89b2124c04b80930122043408382ed057e02b44558af30f561eb438587010f6e201426486b307ae179c3068afe95572aac5794b0b81ae230c46384930ade149c04b809301222c2c45788df09b2132c50887b7015a02ec38588a70f56200c08784ad057e0e9435985e7082a2c4645f8b0d8bee235a585cb0b11be035c4638493012e024c048807310c6136426587b70e161eac40184ad074a) (ReplayFast.packedGroup 6 0x170a104c249041115062a086fd0f912ede00787f4976b003c4004195832a0874104409b813612742654bb38842122a5d8c3c909712dfe3d68b7f175f06a45004bad878612e224bc497016a12ba5d5c7e10e4d2ea622b84c8974f183c34b41a38346085a5d2c01d03e12e8e39587d50b812e8651085c0973f022404681f4848f091c12681ee973b12b41d285d6973719243634b99841a18a25cbc49309952e56249872c97270a2418c8b91817a0a625c7c011001a00ea5c6c64d0bad2e2e32488d295f71b2c57d86c696ef2dc42a8855316ed2e262d989f0970f19242eb4b7f85122dfa252c29b0d4e12942e1473d8f3e1cf252ec0bb14ba2b662768ad88943128437c4b8591aa225438b4b83893e1f125c0c1d703a627c25bfc31703620a5a5bec64916fa2b4c3634b7d8cbe1b2411c822f0bae18a431683c308ce2b125bdc11b14012de65b885610abe2dde32787d90d912dd64db89a10ae226b25b9c44f0e3d232e4658011001a003c3e943b7876e00143cb4b718d8e1b2c1a3864e8a6f14dc1d984ac96df20145b6c5ab0f892dae49585711251240e5b582e105b2240a5b5c90905ba248a5b4cb6905a20b7448f4b6992060b1c48242d586260b525b3c28f05692d96105862a96c726f429589b296c308545464b2181a60d0415344cf81be133a472c8e5120a0b9447448e585a60b444724b1d842a2d0c31448a39686189a44fc08308ca18bc4308216913711a423283a2910711a41f5487b8052009c154460b910621ea300c17101d90246300860b1389013e048804e912f251c435891e912723d406f89429107220c4cf84e711ed223e25f81530971219e0c9854b10cd222e35a86b712b1221e11586289107137c27a88f290ff202426f881e90f726f44d384e111fd21de496892909be24d2439c0650265131e3e285e3098e0ae2437c5d710b7068442d486b836a28ea433c5150a9e218403442d585120b540da829690c7109c1d148618c4e08c4317485b845a072a3f9c9e907961fca421c1b31461201e2f788069047135c58e401990a6006240fc83f103d207641e881c903320dc40c48139066204a408c85b1021202642388089003215c40047ff90721ffa3fec8310ff91fee41687fa8ff3213c3fc47f790961fda3fac82f0fe91fae41a87ea8fa7210c3e94085905602123e5c82b0f951f1e41487c6806f009401b402d904200b23c6c01b0f19013e012804e80970094025404d804a013200ec0890039010e0448042808f0224023401d805e0072021c02f0085011e0178046810b208c042401180220212007c00f0109003600680848033226c00c481f910e006240ec8830031206643d8018902721cc00c481191460062404c88f0031200644f80188fff21fc00c47fd90de00623fdc86700311fe644b80188fef224c00c47f590d600623f5c87700311f4e44580188f97218c00c47c790c2006203dc07b003101e603c8018807b00f400c403b8076006201bc037003100b601680188f1b207c00c407d80fa006201cc039003100163c6800480e31f2c03847198fd61c6237ec7eb0df91bee3f586fa8ec71fac3b1474f8fd61d3a389c7eb0e251be640086f88e9b20043a6473390021cca388c8010e211e8e40987a28ebb204c3ae475b90221d6a396c8090e591f1640c87f681472064051479390321f123bfc8190efd1cae40e872a833b20740ce47258f261c923c1c7930f051c6e3e9871a8f7f1f4c3e347498fa61efa356c7ff0d591cbe3fe86ac8e5b1fe4356472b8fea1ab2393c7fb0d5906763a4819c81471cac05147258e5e028a38dc72d014501c639380708e331c9403840578e32015a37ec71b00ad001637e80048df71bec00246f98df20012558c5f10bce17e448c81c70bee261c1e485d494b317b452c4a1b8062286a4f9c03313e529ee0498a7a8de70b7c37946f180421bc23d7c6530f5d28462f78a1087c71364558426d811a09b2135c08d04d505e6045817882f7022c0bd40c1803e03020dcc021037106ee01081ba83c300cc0f043b9806a0f8a1dbc023076d0ed601183b4808b008c1dc401d803a0112021c01d008511de0478476808f007402340bf803e02fa565c2e716412a5e04b8a96958700ac5614abd80562af21f5c03d07d50f9e01e83e687d300f41f443d180560f42027c037009d124604b84908917025c245448f812e123a246c0970919035601380d485030254140427f812a09fa142c09505090636049818c809700dc025404d806e0132075c03901d503a601c80e883cf00ec0f340ed807203b21e6c02b07990a0e04a82828323024c0c841e5807607920f4c03b03d10f4e01583d2879f00ac1e743d580560f520e7c029039d073601481cc839700a40e5418f8126063a3a5c02b15951bc62d585b10b6600140dd86f110221d2a5afc4e716012d76024810c96b7109428e4b59884a18b25abc5a50b3e062c2824b55884a189a5a9c18507292d46235845f0d39118634b84610d3d2d3e212846c969b0b1450f4b4b8092043a3b4c8090ed12d260a1838e968f05b41844b458932263253dc6c914f61b2a5a1c6450c8e01a25a0c20f060d1c7e38f8070967f10743134b1387ba2c4a194c56f0db5093e127824d056902de05b832905312cf6107823e8283050414c4b3b8d560ae238ec0570f961c7259cc49909912cde295898e966b))) (q (ReplayFast.packedGroup 6 0x1fd427e85650d960c441998297106a06a45e64c598ade0174015802500160024030800708be16142c087d309322b543ff840d09fa15943658333113d31360048007001631543fe82870ade20a441080250016002400d8007005204dc3fc883f188a1acc40189fb15520ad415b81d103be07640ee80e301c2309441784c905da07ec628849b04e2021422789f29857011c4198027004a002c0048007005230ac3fe82870db60d541b4836b100220fc0768c53026e1fe40f48c450d66200c4fd82b5056e076406f882f105a0bb40fd83830209296e24a8a5a9867038c2654c2b804e00a415482ab06f61b6a023c833004e002c0048007005220040238831107e04dc62982a9055631143fc82e705d20cb43fa87fb106a076406f828f0d66200c074c9fb0571011e0058009000e207c0058009000e20cc6158c33100201fc012802901d2011c2f38ac110a61fe40f485f9105e09f40fe4ac18bce00ac01485fd158104de0058009000e31643fc40478012002c003880110fe0b1c143836b02b2198c414882100ba006c03086b3100a202c4018a570fc227ec5548047107a04dc29385650de6125c2c3882d02fe1fe45948c4d18b605d2626cb2902fe05644148821004e009400580090036001c0b4812f020a20d417687f503b217945b38bcd86ba309209bc0090016001c43f86b310062aa44028767108e0dac02e8c3110221b1c365831106660a6405d882d02fe187c3a387d3026e15c426580d70da605d2023c159008d03d63748018808f198c51c884f001600240038801058e21fc35988031552202c3f088471052006c5948047105a13f441c8bcd07ba15cc26685df0bca16c450d4047901a1cfc4018aa913f600240058007100221fc42382c7050e20a4410801b01de037c580850704960ae4266857307da0764612871f015e1c3402380f481d320cc6158c33001600240038801058e0dac33185830ff2316462286b310062aa4074881d147213ec27c87fb10720f7457140e990660b1c359880b0fc22ca44018aa913f620340c1828702b220a4410800b0012006c0038c5d189a1fec07480df017605d412584cd02221c6c6124c4d804e009427f883907ba13342f280d703b231340824c5d858e1acc4018aa913f6201452b82871052208401380250036168c29386f3092e20b40838c5b81ae092c61284cc988b00ac013800b0012001c26984d91889316601580290bce17ac5604a5b8176296a619c02b004e002c0048007100220fc2498c3298a3002c00480070b0e3142615c6771855315e395880298ab009c01483430555314e15f82c710f620c2628c7d3093220fa627c32d060d095e12b8280989b0bb44174c4b804e00940c584ff020d312626c8af2988f10bc2188af697cb062c2d185a509fe2f92622c4bf1039310e24c849318831f4c40e854d098130fe37088108b6f295c3e285b7095930f624c850e9877062c1c94c398912105261bc6ed100130d63398671010930ce24c881d0fa613042a68543102230c636f8846985f16b42d78a0495eb124c26d80bb15ea2c02616c6430c4d1176208845d082930ae33a808495b31b8c00c4a0f89aa124c5808a0f15b130a6326864b00d1309e0ec85b10572038437c4827899a209c2f147dd8fba0fca5dec3dd09ca01045718bbd07e530961ef83e113e1308e1a4834b00d128d636486c706920d2c51a4aad8d921b1c2e881551559307e19d833d183d308602d86ac983f2b4c03484490d8d2f4624984db17a13076320869498370e741f54c19891216a260bc4db15b50d4e184830f045e0d4a60ac309045e0c3a403c2870bd216ac508880703b21f541928a3713f6178415c82b502be2a92609c1c70ba130462e08c0f8d520a5a606c7210d72256a605c3b1092a29ae53585be9813071c326864b054a0aa40a88068980f1adc390895a980b233c007800d101127fe0d789fe980716bc14587c494b70c6c297829914b612ba600c2e91529092e15b824b05712ffe057828d053129b625e84bf02aa29b2517cb21145d2ff602484108b9317242e5844c97f7003c008803897f313dc27289a697ef121c2d44bf5892a14425f9c5c1086a170a5f8c27b0d352fbe0c5838e8d9b190c3664a25944a0a625f6c4d9172d2fae2fe891497d31c1c3974acf8316168a16bc2d7159d2f9e249890c97cb116c2464be38b621f125f0c3f7073a0f3a5edc54309792f662d185a908be12325ebcb710aba2f6a535ca210e4d197632e8a6a973f2e7c0da88d0958f2f64563419383262f5a261c027005620f42ab84c28327024c04b81930b512f7e2ab84bc97bb0f2c2464bdb96e228741a28ad097b300a40158b8697af024c04b85a697ab155c365426d806a00c426642438e1a00720fac1f503e2090c1364ac7948a0d1c5634bd38a5a12b25e8c0bb09612f3e27c854317612f3626e83dd0bbe1a9c2644bcb83b22d9a0e9c5b303a617825e4c39f178f10ec1e74bc5977a0fba5e1c4950959091612281f285b70b6c5674bc1879212fa5dfc49b09912ef6554879a9777124c264445d88ba123a3a3c7470a392ee632085ce93fb216c316474782da148a0bcc1790e321d1a18cc9fd16cd0506144831902812cde0d4829a915f18f442147c98872122a1fac3ad07e9056e457800d0022003c3fe411f8a722cda050c15b0142047a124c5ab0bde) (q (ReplayFast.packedGroup 6 0xc86116821685e3052c1c842ef86861b24400864300320bbc003864300321f2c3288ad10dd22022135c00717ad088e1d983ab13fd06ce2d581b304d6091c11142ef8dba1bac4088a8b10310ace2668455099509ae518884304d5088e5c089ef03de088c37b424783ae091c2f040f389960c8407941b3836609ae0d58a00843f0a1c4094137955e12c2023c6870b49010e06e8579172d00ae1d485ad0b8500a63868042804f12642b884ca804b124c266401b8dba0062005c51d001311ac31340078016002400388010036212c1918853008e20dc01580290dc2204432985d680370acc419800b0012001c400821f09a609ac00d8831008e20dc01380290dc21bb41548811108e0bc441a8025105a0bac27f87f5026e1acc40189fb17961fe2012c833003620c400380090016200402388370dc220441788835051e0acc10f84d304d6009441c86030d66200c4fd82ef056d00960138029003620c4154804701de0bd441980070012002c40088370dc220441788835051e1bb4423832310a60acc10f84d304d600ac012848909f2185441f840f107a037c1eb8493056e2c8c2664323801600240038801008e1bac41b42b38016002400382b2864305dc56e421f803620c402388371066002c0048007043e0a3c3f582f110221b8442b42f1804e00a419c82aa843f002c0048007043e0ace4008833008e20dc1ab87eb003620c4013802905560ce461f421f90ae006c4188027005209ac1558047106e20ac015800b0012001c37686e10dd6211c408885309860acc17886b30bce087c41787b510961ebc2e942f184d6001c004800b004e00a400d8831055220cc40189fb056e0ad43fc81d9105e0bac3fd82ef81be207a159c00b0012001c26c881e84d7006c41882bf10f5087e302837b109507b624a852f095d017e06b805e8037006c441884683631d340dd401b800e002c004801b103d06b6375801880bb084c50b401b85e220f441981ed105a0a1c02388370582002c00480071002136402e84ff026e1acc40189fb010a006c1ac82b503be213a042c28705820d6c07182b68037011c41b883305820a1c178883d00160024003880109b207b4416805d09fe04dc35988050ece06a44018aa910161e7c41c8493052a20a44108027004a021438789ef07b61324266845301ae03841f783f3075a0e9c02181eb05de04142cc801b0fda0a5a00dc8291042006c0d88bae810b011c41b883305820a1c178883d00160024003880109b207b4416805d09fe04dc35988050ece06a44018aa910161e7c41c84931052208400d80850e1a1c4438f83db0992133422980e107de0eb41d380570dea0c840d6829683530c8c5c8408589b21acc4028a571052002c004801b000e021418883250642204437b83ad15322bda09bc8390bee213a042c4d90d66201440587670f3e0a6414b80b51052208400d81370dea06a40d68043010904de414801b074e0f6457b83ef07e210c439b8042810b1bdc62383f480bf05dc083405d852a011c0f6882d05660bbc0f582f1107a002c0048007100213642498833050e20dc16086eb0dc2214c4088377107218040bb8181186a28941aa87f9026e1acc4028803101e1d9c4fd8709056e0ad407181df00ba1b2c36485270c62194c52c884a80bb0d5414a88371052208402f805d06220d3414b837906da087c135808516e61d82512c00b0012001c36d81370ade1fe43e9c6b3160e2b52300c027004a00240038029020e03b4300807f02de169c36d81e90d161a340fe47b5801600240038ac10c06214c3ff83778056009430a8c3885e307b441684fb14710ace0138025000e042c087816501d907b6023883710660b04143800b0012001c40081ed0a4e20dc01580270016002400386eb0dc2214c40882b3026e130441f883d09b202ec51286b285670c4436641ed80160024003880110660a5402380ef05e20a1c41b82c1004a00a4159883d017613c454e87d3092a1bcc25785e70f561ed44fd876f05320a6c1bb82b503a207b40ff882e953b001c004800b008e20dc41982c1050e2004159883d0dc2204444188470dd6214c54e83110efa207a159c883108e002c00480071002011c41b82b3187d220e0058009000e200402386ed106d1ff62b88b5e8efb02ec26d877d15b51fb618883250d96204239bc1b10ded0dee01580290bce175217cc09d02390ace2ab8736833b16ac3f8407185520dec1554047800e00240058047102220cc615880118a604dc3fc883f0c0231143598803155230c42b7800b0012001c2be87d309322c0456a882d18961ffa030c05b0571011e419804718a6215a023c007001600244008009000e002c615883f0ade20cc02387fb188a01843a4880d026e1aca030c0df0056009c0058009000e2c045f68070808f0024003800b18aa1ff44198c2b0ade011c0158027189a04dc3fc8883107e180462286b3100a202c40187670fc22aa462c8bcd010a0904621806080e31264620406195520a1c1b98829104200ac012800b0012006c03080070996132456a80e301c20acc1f087ff184a1c640388c4b165216cc3c587ed0f8a0d8417c8669033a19e40d481af091e20bc4258613081d2f360048007001631543fe82870ade20a4410805d004e009400d806102b205fc2c1858718a2041c08284cb09922b5417680e10ffe) (ReplayFast.packedGroup 6 0x19ac3778b90975f0164007800d00221faa5d2c0590696154c35c8ba506860d24425815512da1ed421e8baf13552efe36a8626975f016437789b10cd61fd25d4c25b042d2e9602c86b90696154c17b86c9107a190c2ae8b9113561ba44d94b9192c21ae44d8455380b215442a9884b10790d2e02c834b0d8d2e3e02c8339107a1b2c5c5c153054d2e1602c865315fe20d25c0c05907922ec42e785d5111e112c11d80688e4b07642fd85e288c7118c1d084288227016421080690a92048c28f40b38dee1bd405981130e492df60a5818c96f3098c12d862896ef13bc30183b107dd2dce0a185a491c718544714b7180922aea5b0c439088a189a5a6c2d3123d2d0e0c585a685f3144c287815d05f12cde30a869e963b0dac1b4815a963709ec1ca4b1980b21a5c34a827b090e1ed432786d0962f18c423786948f93116c3e44b1581ce01e2586c22b04fd2c2e02c859703121d8434d446988d2097a57dc239060d2be61d884d7092616ac56a87b90fae295c2df86bd09592bd61ce8abc87030e042d34a598926135c52c492192420a3c48f4ae785822b9a44bc89712092bbe0b7837095d7149428e81490265211e02c800d108d2b4e2d5877a823f047c4c8852f13551ede3a585250a3a0524223856c810f0e94043473f892613543f886ad07c20f7c02d87b688e7135424985e907ba0ec42398bc515a903ce143849301be02ec26d82c5143e1dcc3bc8a570e7e1d24257852701e5296e02c800f002200344084a4d87d61044209844107a528fe024820291c7012410048af84c220b602c882c86f718cc1bd4567850e22ba2b1c059028a01a2111c56300ca159a010c0210445237e01a8c2491b70a2452d48af858a2bd20bcc08b02f121364268b848087136c021489f88d6227a190c5ef115d068e12c81a28343068419047f980b2003c00680110ff1206602c800f001a004440c425f80b2097a416c00f1059235e0d383a50ba5234e40287670f59233e1e484c0918f0a3c15c48c3858228fa45fc0af053522ae05d82c50531229e068884385d60aa23f2c0610fc91ece0d081cc8a7b0854314445186ae2bba1ecc2eb09fa03445a540978fae1d9c6084059812e238c02c83d9119d025e04b8b0a87b31b7c46f4097812e237a1d6c01707a5064e14382b8812f01643d94095850e2d32049c5ab0bc101de31b871480eb080c100819f039d01ce12689ee80b3016404a88c3012e024c03a807300ee064c26984fb09f2237c45388c7117e2c5458686b310062aa41ec85a5119615bc24c8b1680b30254461854300b102e629e83ad0959025622888e311be025436e88da812b235c42180b9032613fc45f88c709a619ac04a484388a2238c04b80930a4e2b4c2d24095812a025c34d86310926296432088d28173235c453845111c6237c58a86dd11b6231c25181930a0a136c03a807300ee2bac2f3860f1636185435988d31156201452687d714ae28c42df884303560eac1d980b903da2bcc465852707b12bae22888e311be1b7446d84a30326141404a866b16211f3633e85e48af71bfc3e6857a95bb11645d44adb81aa0aaa564c1a714611f4e213851c88a32b745c588df11ae1144463807300ea01dc56d83d91196126404b80930b4a15bc0c984d3159213ec27c88a7117e2c543e94ac991ae16ac463807300ea01dc56d83d91196126446f8add0c62025c04985a50ade064c26988c315d613fc45f8ad515922b5a575c8d711be1144463807300ea01dc56d83d91196126404b80930b4a15bc0c984d3114e2c5458c86b295bb1b1c56dc54700b12b4e03a807300ee14e429788cf0afa232a568c1310a45293604b809514992b263eb87b895831f143b98a1e957f0a2c59b4abb821e043405280ec955f034425e4aad8826306c20a4a9d84fa1a5a54cc34708612a3640189fb0d4a0ae407080df056a057c350880b0fc21c142f083dd049e309438f81ab0e1a2e92543c9e9178d29ee10a862c94d30aa4152815114d10cde19a833700d129b615482a50ba217540a8844914d308f40344a3986120c3c0aa822f00d11286225815500d1127e24f84a0946b050c09a4a2f945a15743da871106761b22516c6cb0d8e0cf4388434b88620d2c3654a25898217341554a1d891213e42cf4a178c762baa459c8b3001e00340088812942b09f434f4a1381a20a9a2dcc5b9181d281e06580d302691fee453800f002200343fd419d850e06724ffc28705820ad2451c883056a0adc0ec80df11f5220e4d18bcb12ad21ee2028ac290cf1ae43e2485787322efa003c0071469214e0038c1e909f001c517484b800e308a423c00717f51976003865c907f001c614483d800e287241cc00716f120de0038c08906b001c5564833800e29b2418c00715f520be0038b76905b001c5c7482b800e2dc2414c00716f920860038b1c900f001c5b0407b800e01ea3fac00711451fb6003886680f3001c03c4039800e00e203ec00700f900ee003803a807b001c01e47d9800e29ea3e5c00715a5195e00386568f6b001c56847af800e2a323b0c00716851cde0038ac88e23001c543470f800e29a2343c0071575193e00387d88c03001c55f44c3800e285222ac007145901a6003806888a7001c5094431800e193a1fac007140d0f6604b809315f10dee161880686ef13f4083435b887610a2191c22f0c59)))) (q (q (ReplayFast.packedGroup 6 0x5c44f801096b308345ac800e97531b8c63b8ba919912b6652d800d15b23012664c54d0a86328263bc74b157a005463a4ba98dc62ea420084470cd627a41e984b718122e645f88c7706e22bbc0b580ab00f131de3358c76998f296c0068c050dbe2ed25d4c44707aa2f241e7854f0a4a00545d44cc398b20a9a656c9bf09be26a263ac52502922ea60b581328dc71b8c36b8c5516b7083c36a862890e70cdc15546e38d8e21cc65683c318ea0f246578b7907961b8c44f800d102232b4657887316f231d41e183c907961b8c44f800d0db215f43148cb3180a085c115869b15b11b8e5bc851f16b604cc031814702862ea4367862910222d6c28e84250cd6123400c85a50dc63012656c87316f231d46568173113e00440068cbd0c1e006466186c714b5330e0b9800d0dba2ed2656c87316f231d43e98cbd0c1e32b45ad86c719852d6e5ad800c9987330c4084cbd997632f41e64cc58fa6147465d860f1987006c40048738d8e2de465789f914b631d44398caf16f227e4008800d195615f4660c801002232fe36f8c04950f2a1c3134cab8a3a147c5e48a93080a12f2439c74b1956098c439889f0a3921ce3a588730a4532f60338bc692f7138c26c897a997710ec1cf83cc91072504441890e9973165434d4cb799661a6a65ac2eb054d32ce200844109152796006801893b7276c4a682c112ed276e4ed89e490e70044006887307a52a4e0538a929963100422083d498eb31d46578b79001d32be0b98cad82d6147a131c2630c4d32ae0b9816b0a4131d6212862718ea1472549c14502650026232800883cf0a2454941a583ce0692654c99709262692653c37f0d35284e1748a128443271c45088e1139a24744a78937050e0882652c2a505560bac06a4ca3887629ea650c8b713a2274c37489be993f0ffc22083cc993b27cc15a4c9b80d210843fa4c9982de05a418740a982d202a40764c97939a14bc4d747a187ba124c1f787a10e5d3256032806706a1324e3078a8899230d741af89ee951b071c17382ac94ff0b7c53f47998882111c2d443b983b2202c3f0809308ae200c4fd86a5151a0ae415a824f0772057c3cc4b9b8a9a2e6a13fc69b0d2a0944115861104fd323e57b84ad092a267262ec06918b2317255ac4891569323624c857109be1322645c03f07e532260e182ac990f1b744a74c858dd2252a641c6dd12953206375893a96f704545bd4c7f8d8e1b2c1a3865c98f731ec4e64c7d84e207ea63dc6df137131e632786d098ef095434d4c7588d605cc131800e8e9b1d3402b4c738dba269240fc011001a003c40f4c718dda2062630cc6112d531be37089cc98db1bac4b94c6b8dba2732634c069079612e2633c6e113513196119828098c713ec5c884bc98c31bb44cf457f8dd62692089c57f0225317e176818b0211316e2f582c70d6508c611883068d8b1b1462d4c5d819a0a9a62dc2a7019a1c4262cc341067e01a262ac51f0a3a04a4210806898a70cec5a04c5185c623b416688e885c70b8c169893a987f1cdc61f8c4d8d921b1c625c55f1095311e2ac8760985708146154c45840a18a2621c1bd0549310636586c7187f19644254c3993521b844b54c358422003a618c5570d8d30ae3c082fa98530cc41978068984b0cf419d80689847281c1554c1f842a0692609cc13122a17e44e04c138bd6181448b4c11938e181448e4a99937a14a44d9405980b22a62250c059094128e602c8a38945f01645174a2d80b228b2536c05914d909ae02c826a800f0164003485380b2214a425c0591095197602c865c907f016441f483d80b220f241cc05910712b1e02c8ac6906f016441b483580b220d2419c059106520c602c8830905f0164417482b80b220aa414c0591051208602c8820900f016440347f580b21fd2007c059001d003602c800c8023016400847cb80b21f2a32bc0590cad1ed602c87b48f5f01643d7476180b21d8239bc0590e6d1c4602c87108e1f0164387468780b21a1a327c0590c9d180602c860089870164261445580b21152025c0590095013602c804c80d30164034445380b2114a218c05908610fd602c83f4845317ac0db8a3104520a5a607c5ab0bd616fa604c0590a9e152c0344bfb893215c456a481789c6205a1a7c0d1069d2ed602c8011176922ee02c85850b0e22ea5ebc571134d29a602c81c7182617542248a68909f28dc4fd87250d520ae219bc059066d0d3e02c8a130552213c11c8155069d2f3611e823b05592f2e06682e9054d2ede02c84310c510c0602c833d06760c0403484c3084214825a3c05900222eda45bc8b70dba1b7c4dd48b7937a1b8c4e747598dba1b844ba437582e62d1a195c8b70491088616181d90bde16ac0da85c30faa1f6c51b89fb0eb21dbc04985e3056a0ae412381ef052e0a6c22b815f04420dd409f871f06552f165e284cc974b12f426084f9079d2e4602c85550ab201a25c7c4dd15a90d2602c834b0692192436284310ca205240a985610aba2e445c78309061a0aac15f8215034e073417382eb06aa1c8432186490c6227643508ba50b8227143768970974b288440587d513f61a944ea86b3129a269c50f88fe972301641a58349086215743218ba50aa62e444ad86e912c52f1e316862704ba085a1a4c059174a1b2419c834b06921ed44ad834312a2154c425843d0c4e) (q (ReplayFast.packedGroup 6 0x146e593851b15a2200440886df0afa202228dc51b0611148e3ab85228a43002c052866b0afa18a4659820f19360cc45b943e38ce62d3a1e8c0a518aa0cde19d86ce85072d6c48e423f87c620ea096ccbd1281040605280f3020204b422384b718120cdc5958872825b02945488101025a101425a823f17922b441418c0085d70cb45094283820202940968405096a0a0c11fc5cb079621ca096c23f020212f406580a515222ea4052810101e612f40698ca3025908fe08080a501e612f411f82eb05072f2414142eb897a034c1e2812c847f034c1e5812d866e2d040344101814a03cc0808abd025a2b0a080c0f3014a08fc290840507a20f3403285cb00ce240c08041038556040c15242838afa1472080c50515a22b6c30e82eb1086040453d825d00760a0c0fd4521814a2a44079823f15a21484600ca7b17512bf657e88029753200440886df101114862908cb114a9148605280f3047e2a442908ad10b96183c1e6806515b62ea25fcc98509c6268a5d4c60f079a110452a840695b70cb46008ada94ab15f42cf49038cd6326a290c0a501e62a4409683cd00ca3284079823f15a218742e58ca50afa14843abc3030c5904b62e583c7066e04b211fc43b0e960cdc2e5812d860e0c24439820f0ac50296052812d047e1534561860f0c26151c29385e70d0e240a1c4ca5715ed08fe09680a501e608fc1c48c0919421d5c203475983b229523abc66b17e21b6c22f8cb287132b0c3078ca0847f04b41c08527014a172c07983a50bce150c2be8ac30802184c307823f12c6274c4e5891b1332269c3728b43129a0bc447f81d9051e2bdc06f82cf01d21eaa11fc4470a9201a42a1857d0a4e0e942d386db0dc62d0c0c182f111ca1acc4028a570eae316415582a515260e242928625047d1d5e5d487568dc71d6437148f391e62fe4273897c870b0aa41c282aa9997165c1c84b7384fe18a2005c425001504b6363812c89b7268c58088fa85e30bc44d3899909b623fa178cccb131a139c478420985fe082417e412d85e2161c0528b7300fe02042e587470a3e10ec0b1812d024601e431281a50c261234670c5a519412dce2c387470a3e10ec335812285e3029407982f107960f24670857d0a3e338c4fc848d19ca2dcc0994ce5801a049c66cccd900d1338e2be8af099c332844fc8cb3014a19ac66fcb1d0c521a6c13f827b04ea085a5a4c147169133164ab894112d60d5c4414cbd927a2b544a442f185e215f466280a485e302944fc8cbd194105460a882f0998b27e407986db0cee00340078cc514b532f6307866b163a32f23a6c38d07220bb40c741b98e9a06e266ec97506ae252a66dc28f12992d660ef83cf81c2237a052c3cf16b21b1a01cc0a500711b9e17382a8879f1b9c1e7425d8c4e09743164cab858e0b7c47446e78dce15f461b851d0a3e1014200874b0b42058c65543cf879e32823abc9a9133624dc3ab890086ef0afc1c9419186ee042c176819099b319dc66bc20b0c51331e0e182a4879f0f3c5ac8aa2963b30d4314420d841a18b2091c123025a335c0344a878a3a331c29143cf8cd62a1c2238abd18120f3c2008bf1150e1b9c2034a878cd603cc4fc8a8708022c7436d8bf10d36161c13a8629001e085a58eca87080a100458e840699af2e6403c4a878cd62a1a669c9a9139a2b544c54921941a2482663c16d152523ce47984e311dd13b64de88ff09da266265bc4050802167a61bcbc9079e111c28e4b5b836a24da5acc54d15792d3e13a869a967b00340994b1d8afa167c373c5431579098e1ab897081e703cc373826295b3096c12a823e8dcf0e7c3168b7913d20c14292817315b11b8e4e886eb12f11b664a382c7125d0bd6107862c84c71b8c1318c090a8603cc223836d06ce0dbc17a83c90dce184424883e716b221ec36c46e784c60bd41e4861d0dc6098c07984b31811101e14289bf13a61bb44bc42f58dc6098c2a180f306ce153c1b781911812153425b8447074a0f3c2038b1d047208b465086150dce0a9c18682f501520dda58ec36710e61b9c650487b8b0a19d45a746e785ee185414282208db3003440c8c37180912ce10783018cd618a2142c28512ee1b9c4de42858dbe1b844b742638dc62af4561860f0c26172c079844704c615245ad806884c70db41b3828504c63284261830116790e06259887a81e71b8c07982638a2a1b6431340f384c6172c371844718ea32dc2a48543158621ec200806916f20e046638b7906aa0dc45ac8b43177e109458e88b3103e00343fd80f310390e06663837118b20e041524cc782ce169a65bc6e318ea098c66383c90a9a302465b8611194132de30e866b0c4e18a4212822b196d331e13186e30bce2b0c309860f16f2111c2938cd306d61a1c2b681490a4a10946634cd58dbe296a669c903194131d600a842718e933462a48068999f054c0aa82aa91d7255c06f88ea999b31645464ccb89e21364479490393aa0e940038ccb120631de4de89cf0dde25da481cc61120631da665c99713221bbc4b44c778e162bda44fc89f0dcb1d644e786e512ed2ea636e899711fa32a43798932913f25e44e986eb13a1098e3718ba902e61454131889f13d22b662358010913f1b8c5d4851504c605cc44f8c0916b2111c1e7840118ee15342a181730b0a2b6263bc1730db22fc41b8489f957a) (ReplayFast.packedGroup 6 0xa3c39586bd0f562bda091c66b13c618541f486110db6048c20387b719be33e46918863197d048e33589e30c2a0fa430886db0bce2d3c18283d50c522de443181a10f360dc4577812319ee044c293822f173201e405580ad163a2ddc61c870b89b21c2c6244b77857e0a944ee4b1d93361b844b4479b8cd609f467c869b1a462c7468f87f9001a207c237879b0ffe1fdc40e83dd16ed20c62a688309a731bac37689ba8a2b14544b74d3793521b7c4cf4d35929e1b7c4a24cff92ca1b7c4ad468b8a8614745e48cff1a0e34cc339868b1a3934ce5e786da99ff150c66f8cff0d1619c468e4d3192c21b744b24b71934a252c688899709b2201435982bf05a623f427f818b16e131ae63589c89a5f0b0c49a4d2d89260ec466d8a6a9a5723fc68cc0df059e0ae21f3c3e71a5204ca010c0bd004133961b4836b0a352e565ca89a698a707242eb4ae182b620645708bae98130d5c50f4bcf8a8634625aac675084a34a4099851c90f719d45aa41138266044c28e480182661474210848d18a601a22b1c809179e18746928c091002130428e84210ac5124658e8ce500f50f9e04184251a5218bc31382170c96005c24883e710f534a621288609a4f20fc68b4d25838a2e3268fcbaf0ff20044007881f001a22cc35b881d0fee0a3c24985ab0e5532de2a18a5f196e072c0b18d1e99870b9c6614d11995234444a54d2386d20dac52d4d2184ee0e2a68fc54314be13e454984ba9a27266c4d48c17126d33f668989ca99bf19cc1b486da88130dbc2048078976719ac3208cfd1766337a68ec51f0b4a2cf60b181431679172e4aa85cb16ce24fa68dc66b0c82345a122c6b70489346628f84c102d62a4a68bcb790c5234560d085d693c7109468a89e313f131f62128c7c8987190c2614d158ec203ca689c7591299344614787c4898f200c4fd880b0fc2201416881d9051e131a687c6630db533fe67c8cfe9a1b0b744354d0b933613644d44c5d91aa317445e4d098bc60ac43954d078102020c33883710db534160c485a4880b054426084bd080a141c30d81851a070bb41c94d0186da201c03d4cff8a3e2a4c2604bb3976616142454cfd80ca019c4814bb38cd61b6c5df80f31765130e67e84c30d8d33f6031866b0a462eda67dc66b0912221c34d426586d2099267cc36b0b0e1b6a67bc6d70246147a347c1cd199d0c1634787610c8e314a091c123060a0dc2010c0b5004133d62a3883099e716ac51880210b7d13d627a84f1132133c6098807c99df0b1c4a54ced89fa12e22a9c553069531f64308b7e83c7078c63e4ceb858e2b920a5c14b029a0a9a674c4fd155d339e144872a99c708bc2294b0b84ea19bc5854cd1815a2bca664c54d15452b3e27d8ace9967124c49f4cb18cb60d143684ca38cb61b1a602c01118092d963b0866f16c912963eb8767094a1f1264dc2e7038607ea62ec08f011223141ee83f2825330a40944c5584fa0b9c62c838c969f121c5a74335866a331a629c1330b4a050c28f4c0185da2f8e0c58394976b109c4304ba9826631525bfcc0918a9152e3228421090a0f142a5844c968f00345a34b5b8cde09d41b18b0b072104a6184830702522d5a5a7c64500122d3a5abc20f00d12d3e32284210a8a11323d9c0350066178a116c22d0f652cae1d9863b0b7d2c4e0c58ab48f2f058c0a1818c876b1e5c1da4afb8a86287256dc56f16ad2b465f18b7e9523071c41b85d6944716c42ef49e3829214920fcc4e307ba07e4589483b924a0b1c49e47a9924e0b1c49f44778dfe1ea423b424586360a2417d41d783ae091223bc3f107e610bc23b48098b8e0022118c32f04612006604851e84cb19cc13a82648eaf262c1ee89a88e9719c434d447b88f61a6a204c131144630541848525181204cc0aa843d0ad9072e2d284090b45029642d80a503951d1e1748c5c8a3700345da43d38926205a185c00f0022003440f84e30ffd04ce2a28cd082032bec0e540f3884a19b431340a584720c2a005c011025e1492004c51b014a002c22383d30e8e002c223851b014a0f4c00487b70a921d2c292801507aa101465880f30266058c2d340f38016111c28d80a500121edc2a480690e960bd2052c00b01e6040405287478986280c291c22f0d9103ce08080a5073e0054004800b088e03cc2928149026601a40b18523140608bc1158391113d148e08085230149040600580f30202314c26141018eae146c004800b088e03cc3a3840508020efc3098101100215b40948a389003227c614854900d22d0c18382f304560e323a3c51b0012002c2238cbb0e8d166e2cd83908eaf146c00584470c1e32ec00487478a4a052417a80688b9724340ec893e8acf16ac54f451b8016332428d85238cd627a228dc0f30016111c60480a51472146417a451792a6242c4c2893d0eb2259a28ac6e912e9002628b800b0a2a002412e85870021145e005844701e6145c51c80a487a3265c4d2894b0ace23f2005c3d1073e002a131c26312b912ce2498ad488d7278c16682d11211117e22f846b0d35002e3a3800b04ba00421e8c0a501e612cc28d852318aa0f44197889e8a471b1c290c57d1941146e368851b0db6147431283068967029407984b30a42147c18183008a4303cc05284b30a42148c21d874b10a630a42be84068a4303cc052852109671b4428d84b318a9))) (q (q (ReplayFast.packedGroup 6 0x31d405080730b56271456389d3063603c44a6829d0316045c2d185a50fa6327c2e7864b17ca147214ec9a71332124c47f82f11156037c162876513f62aa40dfc1930bba133208bc549026620fc43d8ce507ce1742078c5ab138a266414a8641022e1db438380f1134e23fc5e883a50b9d045e4e2864112c62b1c4e9831b0512266414a80f111fe02ec16d8299053a246c15f81a704fa174c101869f08060132039c0a118ea01cc4e28ac700e627140508c75134e26644e580b313a6045c4e789630512124c35b87c50f721c9c3f0872b0eca205418d858b113a2374284894d115623fc0c581bf0b46134c27f8989096617cc2bd41bf8a4e04cc361867b0d0220243ba8989123609dc0e28a3e822f26644b18289134e124c35b872b0eca1eac18d8073138a028463a80b3052a190408b80bb17a2235c14e411791fe03c658981be80e7028463a89630166151c2da8289134e266424989cb113a237442a89d30d6e0c6c39586ad0e4e1f143ea881500b61e0c3f087b900e6273c4ec86331656309c2df86c30a7e129c4a686f719e6290c64880e1057a077c0f3811713dd01ce4cc89a709261f143dc87270fc21cac39c87650f5603544c48b13091223fc17880bb05b62f4460b8299053a246c1d985270a7e0afc0d385bb00e609f42d280db040605dc01f80f0814331d45d580a0830313fc0c085a2814331d44e580b3014216ac4e2889f0377190433586db0d2a189c68b8489197502864b18c75134e02cc4cc828913a61adc24986ad0f06016c395876512ee0c4c4e58509113e0b5c4a689db19fa0d5c4618ae713fe077412281e7043a06ec3a78b930e86028216bc99905120c4c16b88ff0b6a0b5406a891b1312012424484ff14aa104c57a84148af71f143dc83dd099a058439387e1148620242f1824d0af5295624484ff14a931d64e58c750b5627145bb8c9d0d0e328264ec6010b562714079866b0f3531d64ea899912c602cc5bb8c750cf2326e0918ca098eb269c4e78c750c02273a29dc0bd0a7612ba63ac9bd0512124c4e986b7063614e466f872b121e1eac40a8765074a253460b86c311fe18c463a8a3b034e16f42e989c498eb0afc161891b04fa118428d8ce502fe0e4a620c0bd095d309e31b81b714610ee62f783b8979716cc61341f98bee07e20c8c04903212be62f68af8970b183c5c24b9b86822f2a2b3c5ed0acd20a65cd882895432a843da8c4098930adc07180e1193906ce2f781b2898f17e42634bb381e62eca0c8c4fd03210cae2f7832a909f07644274bbd8bf62ef24f1c58513c5006e00d86e2960b13bc5824a7f89ee29fa573c28715cd2d960318b648967135c2594c098cee34025fdc27719352fa632d8bf097cf31d43e941e78d6e079a5e7c5eb0d65137626e8bfa957f0b7455f4bab8afa33d25ccc54d0971145669c851493b70a544ed4a3582c628d21adc39f06b5128611e84a083b71bdc38a89ef03b62812039ca4311ba227442a81a7035e06d40db891b0dee1c5413e8a05147e0f7c47f85e30bbe133406e8072947f0bb451f4b8d817a14ec6244b7796ee31da0edc66703b617825c5c66513dd2dde261840696e3194c36340f38c8203ca5aac09d04112d3e26d894895d327f40e3820303fe09c40f44a6d893a2ba24fec1c114d906fe0df86410b9e174465d89fc837f19042e785d1197607140df8bc6963b097458e40d589ae124c2d580d4962f0a3c1658c0881ab2eac06a47a1851e30843ac40d5892616ac3938a21076217b42b387a10b7e198c58b40a7814e051406a4b1d834218b2577c5ab0762243a2b6c56d02aa053c1ca456d8ec215b4221869e93cb0d045c549258bf624523c8c931124e24bc4948a591249151e3c885470c9e28a428e490f97d212b2431c23b054920265d58a9e9003344c48047dd889619823dbc1c917191bbe00789e48d7b1f742ef45638842151428e43778e921cba182cbe7121d02ce0598cf50247130c09189cf137a1bbc41789768247130c69c882f0a2902ce0918ca10166158c65b86168167048c44f8ca10bce02cc40483050c262d541bb8ce50db619dc35e851a86ef328444f8c6b1a62006c36d86630cee1af440f837714b51af60898183171a0f9e119823907210dde35b86dd10a2226446c89971232252c26c81d905a20a3c359880b1006131c3f089fb0b6216cc2f28b6705720f8464880e10de90c1605988090246328430e83051a4a2002182c675084a0f9c28e40b38246328444f85e716aa0c1442a889d11ba258c4e589d3133227144e7894d0d6e18cc67286db0cc619dc28d8159022608644d3828f0b56124c39386ad14d61f841d983ab0bbe178459483e103be286c05989ee860b048c650861716aa186444f8c6b1a62006c36d8677060a269436e89a8860b179c1bb86dd060a1a2e26c899686ef179c52d899b0226060c13b81cb0726149c15f82ed05ce1c2c48080bb126d0c1635b86dd1952252c4e1828f0b561f145b888050226060c359827706ed006e1b4836b1a46003c00680110035048e33586db13c61e6c0918cb70d1620245e741238cd6278c3cd86db02460c1435e80091a2e186a3cdc6db080e337c67c8d23001e00340088cc08d7b19ac4f186db060a122467d8b7902663472091c5e70c2a184409189631396274c4cc8989134e27144a686b70926135c2d583b11a5a) (ReplayFast.packedGroup 6 0x48c33c812f0dba227c00d8c6b1a62266c4708859114226a4685894f09221b6c2f88493051e296c33181590306044c2b18219034a24dc16386b3100a202c40187d70ece1f844fd8aa9172614e459482b304660f9c29f89c70c6a0ecc6074233846e08f41c841a581e615f408981830922002462c8391071e09dc119822b046e0e1417481a5140600e40538174884f07242e8412f824604c409784258dba296a16bc4250cea03cc2be8a2b175214945da8cf0850b0044377414b98a22f3a097c0f30afa0dbc09787030a8a147a091cbab01e703cc0918ca10b0a19ac3f240f380122754041807f048204c433b812314aa3284203879b04ea0b5c1b480f30ade20c467f8d3518f617ac147828514a61b7c249842711c22284114893702960afc1748bcf15fa24020a5c393071a052c19f89028453124c1638c5b100a200c3eb8a570ece2aa41148b8d0a6e15cc2ba8716850b264442288cd137e301c1428af918b62f3c4c0892d057e0b441c98913029618543b08a9c8b0f05fc68145858b0a161c45d4a559a6e269a529c9990dbe266a49fc51b18e23012478c74909990b06160893e89eb13d447884eb11ed27762128d290c5e27740098216912f199c44b4a3983b207ca4ffca3f033e07a2494c941058e24a24fac94b058e24ca159c0570e2a1be415980e1049515ce1f08572912f077c0494025806a00c4012888485671c7c50280e1056515ce2b98bba8fd302444e78a39138502460488beb123517fe2ff89cf1386180c4c345ff8fd217fc4c447ed932227d44db47e98bfa225a304c9b90be226ea2bac5751865153e3358c1c81cb00c407242858926201440187c5155216cc5dd828517d9152e37c87e8880b0e341c98c2918b208f40a6835087ff26e42fb898084df0a3c3f8412993fe261430489c880130024094826f0afa2bea137c129199219ac1378a530fc909be094866b1992101c67c80090a9604c466f827506d209bc16b87ed080a2952137c1290012152c335827506d209bc34e854f02a213041ff84bc84df1d84034826f0d2d29563b08cd894a7161c2c28129199222ea418c9b70dbe271a2a1c4fd17f9147632b8c92884322b45cf88a88253002452985430afa13e452f88310a3a108444f85a3030604a45498bda82530d9c0944a53994220e44554a4380922ab251cc605123121ee490880510061d9c4fd82b910f6253a4fcc2bd125d278e4e38a8313992776040842515d5239e4ed89dd12691eee6558b4d11cd130e1768b5c866f07042eb42bd928e098c3dd400980120af433584c3066d1f964f1879a857b0af40048c9b0ac6150c41889f9091a227c68e849186d219dc36d42bd892200245bf81310fca0af4290c3cf0a3512460048831092219ac19bc6db13c614843cd80b30ac634cc5f3854314be30dc6578336892300244188ca1113e150c52f89f90a3a006c21086db091a19dc2d2812916790cde3208491066d14863d88b7e866f17440d08628857b15343288336801316142c3857d147220e445d8a3910721484335857d0b0e1614098836905ae0af413a87ed001210143b040a18b62028251cc57d080e153455188aa944731bc4b949ff8be217dc4c3492784f2070c10149258bd6235e2fb8982917722ec461ccd518090af63398275057922ae28a8c76912f18244c145ff8bfe271243dc897127120be60d848e80bf02b402f47e58b0a19d463e4009857a1a6c004848b098210e454347d38fa60f743538ae28fa70f740ec82cf01be1f9439247cf925e1eee4d08947012a23e23d8c20f0c8e18a23d3c3dd03391dee2d587b10ef5181e30387a713051ebe59886568f4f24944e0474f84261eba39cc23b039d1c0e51c851e8d0f32cc4a04681850e22aa33dc06500c619822ddc2610c5d15ee424889111a21c5a2b6c2c50f4d123e20984110882123a160c969124e0b0457243d588920f522a9c4931555152632a8afe8a8f018c0e484548a7f175c00485d08a730f7c51144c9874a2ee2213ca6f0f62294a204c035006200cc41343cf86de1022098c3cf02620172204c12f0b2201fc2c38409084e002a1e7c67704263024213862e810b0b0438187bb010a27fc15b8b5909910a1607183ce82ef1d8434d40f3850a27540398935134e258c0bb868701e63282253c61314d103ce33580f319f20b5c28d4177929a272c417828f138a16ac4cc8493137a274c35b85390f8a1cac48787730fbe1eac1d884af131202b46508177123617bc0ec85e10cc634ac1748b9b05520a9c116845282ef26644de89d30a72124c14786b70e561eac25780ad05ce185413e8cc302ee15b4242856f166905de249828f0e561eac25780ad121e0e943e287cf0f721fc40bc8b9707ae23fc06b8049165a103c0bb846f0b1d094e10181ff04a607a2142c073126a0a142a989d288070a3c06a42db91f2251c5808b23162d05e61478377160101ce039857d139601cc0bc85ab16ee27142c388bb0d0e328416bc67704ea19045d38bb282f327544de8963133201cc5bb882f117609041b98289134e124c4e5889d0ade274c18d86b70a722e5439787f10a421f4440d87070e920f84361853b182e2e5c318894d07c6038c23781790b1d0af634e8a970d2d045e0068011022d0a760068011001e1ffa08bc00f103903c63208b788143126c1ef87f080e702cc4e589630512)) (q (ReplayFast.packedGroup 6 0xf742f3827d0012232c24c88b30616087c16386b3100a200c3e28aa90d721ad457187eb10221fec1998c00807b09f400488cb093220b4459851b001e0044006803d006e08040fe82e705da056c3fd80df08fe0a7423c87f888ff1224207869f0b9a1ce223cc817160e29fa0f7ca11144e0a5a091c7550fbe07bc33f809281b70fd409140af8512126408d80db015e2ffc38d876c889b0764161828701be1f4c5918192881b12a414d440197aa155c11e86c68617003c00680110616006428d84d30dba1ba43758811180a206440f84d909ce20743fd8bd50aae062c327879909710c2e28d800f00220034185881d09b2207a185c44d0a360044007800d10fe134c0078011001a00f401b840106161224206440188021fec273881e88031fe420084d3001e00440068037108e155c25b8a5b020e062c370881888030e942698011001e0034557815b0616183c20086150fee2d1c16e81b504921f6c3b785a90316087c40c8ae1052e0c945168810889b146c185851b09a6003c008800d007a00dc209848910fd11063708b71102110465628626880709ac40843fd93ee0cb409a8a3500ca0514394842910e608b4320862687f7038450d85e50bc6199c5c443f9926e1b7449943f78882111c2d243eb83162d0c087846f1915078e0f18bc313690f661738a68879f034c5124323894205542eb8447073e0c8c034433585ce0cd21d0c00911910b5e35a8260857715c4130c009128509660318568838300240e084031319094e5b388eb0575088e449899c83d307b425881e393160ec44e341c188062c7a0ddc9790a5e25a20d2ccc700d1068e06f84e1004d04ce36486cb0ca21f2a03bc63500ed048e36586510f69042e36486c706761ed2081c1a30b7502ce0b880fa8077266454c8403095d002e059803b00160bb455980ff0686040c1a182ed03ee0e52005c03b0686002c05984fd05da0124091827704e201a40e080c501fe06ec177810b06d60e3a091c03b05da2acc51f81bd05da0124100803b068602cc07f81a503d1042e1dd801107ca0b5a01dc0b309fe00ec1fe83f9194209f413980f8807702cc00581230076020c085400b80160bb406681851659048e03f80b3021713fc10c826101f30bb402489ff040100ee05984ff05da012401d80c5001a04cc1388219040222bc65084850d321124207403b816613fc10c804905da048c05984ff19420bb4024892700d20bb4024827d090a238c20783bb007502ce00582ed00922adc05980f903c6042c10c8aad0822123c220892700d1042e005804901f22adc10c800b09860124176810b018a02cc0f1817f024600f41d0801104e22ab41298201038622bc12c8069088a18aa0f1c0f900160124176810b018a2adc10c8ca105da012413e847f040228fc209819f07ca00ea091c1bd03c6003a07dc0090b1103e605983431079039e225856481670bb40668185169502a65fd806880731b744cb400b81f6002c06884bf19d2111c661400b8246185407d82ed0092002c55d818b01f22acc650400b824602a430a80fb05da0124040807f01ce05bc0bf81711696033401c83f707f60fac1d083cf168602cc0058a71044502ce059822306860e3a1e7c16f079e05c42d0844d0862328201cc16f079e18541ec8039077610342418443088a32841a186ce87b305bc1e781710c26185400b81bb07b2328208fc403023e12ba201c495092626721ecc483081a2af42d041bb837a0d0c652412381f60bb40248123010205fc57483d90376005c52641bb81f60bb4091817f169603340248081155a05a40b780390376094c20881c305460e84034844506122c72091c123018a03b20ddc03907763164034827703750f3e62c8d2100d10b5e23c840e84c309f465040fb85da03ec13082a685970ff4034841d08d9098617680fd09fe0d0c10c8ca104fa2ae44718a9b06d6097a10cc615194107061768ab2823f047c29489b4837706940f48200834b020c03f82710402097c1c5413398b23224034412380920bb4153812304020e1c559827d169613fc650412385da0aa40de8122825f00242c486da824f0054076412385da0a9c19f832d03460d040f4826108a5045e16f828d117d027e04f813f1401044e2ad884a81e712643fe40d5907e175c0e481c1178e10f4034407392d613644b4400981e615f40938009022e2664079857d1396269c091894d13a604bc4b180b30d6e0a3c039889f0cd606ec1c286db138a044c06a851b131209545884073822e03cc2be8009024604bc03989350ac6339424881a50a3504c616588fe825f045c0988520822f03cc2be8117024f020c33a82d713b9045e079857d0012048c09781270922149410c866b15e233e41b3801111662ebc006800f0ff2207c08b80b303761adc14787f7070a035409987ff0912347210cc0f30afa048c29284910012265c4d289c912960a1400d84d9079e060c4b086b70226158c11983e7034a14fc49989c318b616ac6888804824f03cc2be80090246288c44f866b0db608640598be703760e1408981331206147c0a181270a6e1694370848912d625444b4893b12e2259c35b84028a6f097c6858979129e0b344e385eb179e296c402825b16f21f5c318885f1021086633580f30afa0862292c9d11a462bc21c2c647110e1a5a10cc7b1175104be079857d0012) (ReplayFast.packedGroup 6 0x7be06884fb17bd075e35c800912d9074e0188033032621c20d6c2ed14c506ae3ae86f5023608220c8c6131511056e24c88088273042c32e855d067a1b2a079c6490d8e173c2238834813f1b2c2ae883c805b26844b882db12b9009e22484b880330ce45224011801a1fe2007c04108ed003600488cb0a3600645a385f9061600343598805004e126440f400d80322d1c28d8011001e003409c40278a360044007800d00322d1c2fc830b004e202c09c86b2804f0044007800d0a3600dc3fb85ab0012232c0c88a5b0d6a1f143eb8019168e1e3401687050fc2009c1248a73102616ac2fc82d103b21dd41498291048e2a0422b83990a9619a2013c011001e003428d80370fee16ac00488cb0322296c35a87c5043e056c3eb8019168e0c845338a570bf20c2c3e3878d005a069c0d5809f103a22cc0798011001a003c14787eb043e056c0048027065a308a04fc6b50a5e07b459584ad075616f404f86c283231d9c3eb8011001e003401b87f70a3600645a3819102b60b7410f81b503dd0646008800f001a0bbc079415f85a2200c4fd81d916ce0d741af828f155229042638bcb0e4503e640189fb03b20b4440587e10bf2178435482b9056a057c2d885e503a62aa438281f901be038446f8a050486075a01bc019168e146c2fc8011001e003407c8819027200dc0c888391021064600c8b470a3617e407c8819001a003c0088139006e22cc0ec830b0d66202c3f080090d76230c40f819102b606b435480270bc604d450383dd0ab2233c14e41ad8322056c004800d001e004428d8019168e17e407c8819027200dc36e8285035a190433587f283230c2c00488cb0a3600645a385f9001a003c00881390d66200c5548037103e290424c86dd050a1ad445981d913f6202c3f088050f8e1e34016821f03260ad43e2815f17961c8c320824f192607e414e413985a2204a01bc51b001e0044006881d0322296c36e82850012232c29786b51186125400c8b470bf203e440c830b0d6620144058a570f261f8425683a5006e056c45981ad0d52009c3ba81110272198c5fa8367065106b600c8b471166076428d85f906161acc40189fb0012004400682b506aa190433585d70c520ff40d04037801e0044006881d0012232c1858a5703da02b43c9852f0d6a125400c8b470a3617e401b88470de61fec0c586410cd6041c31384ff082e10a421c843d15b6143a0c8c0091196125400c8b470a3617e407c881906160044007800d0f8e1e3401682ef158e056c60282dd043e1acc3748529100a0a1452b87670ca6125c29d86c906220ccc32787eb08561ae456840f98012232c00c8b470a360c2c008800f001a0dcc17086e10dd624fc40882850882194c29387b50aae1b2440e82390d66125440280f594ae2e72079c8190a360044007800d0dc224fc375881115420a1200cc51b0032206407980191032146c008800f001a06b400486430cd61042079c6e114b5036e06d810a807b2aa44fd8a1f01be1aac149829111be133200cc03d180a146c0078011001a00dc4168009119600642f3847f050a09f410081fd057e0b9c17681a702b61fec10f80f3103a1c3c46140f38a52125452e4019916600f428d830b0022003c00680190d660b1c242401980321fe2013c011001e003410f828f02b629943f540198032100c14e8803155222cc00488cb007a301428d80f9108e22cc00488cb007a301428d8011001e003401b800b09860bb4082815b09fa02b4163881f103a14a4385401988060a744018aa910161f844028767105a22cc00488cb007a30140f5851b06160044007800d0f8e00dc3c6802d01e61fec00582ed02b6087c1638019015a0a6c14c81a7044a207c07d81fb191a009c520838307be038450d86db0de22bb200cc011001e0034201829d0016056c10f818510161f8442388b3007a301428d830b0f8e1e3401684250fee064407a881d0c2a207c1148897003103ce4018aa9116600244658c0501e6146a242c15b05de230a212c803155222cc00488cb007a301428d861301ea03e63fd80f381e6207a07ac03d180a146c008800f001a03e413e80f48807200c5548009119600f460284dd103d06fe0e386e6807b00f440f413794fe02ec09b411789121854209403d8a360c2c008800f001a1f1c01b878d005a211c00488cb1166126401e8019084a056c10f82c7080611fc35988051016200c3b387c50fc227ec55487f90b6216cc0df83fb034e0a7424287fb01be2d7c08b84cd049615e446f448589fe2ada0dfc4030022003c006803d084a056c10f80091196126428d88b3058e0c2c00c847f0d6620143e281bf0b561fda23fc51b0be21fe2201c00911960044007800d0d6a100a0dfc03d084a056c28d88b3058e0c2c007800d002200642f886b3100a087c00488cb093206fc3e286b5158e20420dfc51b058e0c2c2f886b310062aa44fd880b0fc21264008800f001a1f1c01b878d005a20b42d883fb053a184c0ff82ed0ff6037c0df43fb948217c424c8ad507ba205c2bc83fa884b003c00680110032146c1778424807b00244658499108e20b4459851b06160044007800d006e09f401e86150c220a743fc87f707ba11fc0ad82e703f612143fd82d315c62c1c5e7448585ce062c60082a3020911fe01e87f90022003c00686110fee16ac28d8615053a))))) (q (q (q (ReplayFast.packedGroup 6 0x60c00847c7926226bc4ca88db11f502ee47a80bb131d15b60ec856c81bb12642bc80dd099509362f1824d0bbd1e9e13e87a68f672e4450e47a789122cda3cdcb91159d1e6624c84e313d51e361f186730912186c34b477589021d2a346c1830d1a121c14e447b98b20df423d476d89fe30623aec51b0db51ca60c185448ddf2d0c1f1851a835b062c0d646ab8dc22542330c13318960d2a2f4c6a90bba0ae21f5c1af07d6300a2aec48904e7185413944a5894a142e4b28009111512964b1826b013e25843758950813f19ac551855d0f6a338c04f43fb851a02d414d43eb8d461a9c35584a483b71ecc0ed439b803e0e6a114c4d90451099e27183fa823f128c08f41238bd2048a0ddc6a9179500ee4ea803a826f13c409b415f8bd2309a09ac5571439032e2f4889680f3032c03c4125824a01e2095c12b00f1030e0618078818f031c03c40c5818a01e204cc09900f1005600a81348027004c09a40ed802603b2074c1bb12d900f63758996806f192432089d113a627342f88009136a23844508859107e18c44d4849901d2240427383eb0dc606244a782d301be057c4cd86b3100a202c4018a570ece1f0c5548b5f102e010c2b7898b007a124407c891d0a16184c37189d10be211bc23e8685006e099c2a283d906221a0449b415f81be0b4c320864909ce00244da849913a217c441f864b02be15bc584415f8ab2037c37181890b46169427c846f13162ef423c891d02be0fe201ec6630cce1b6c1aa803c8a17169429384a102a62a3440043eb8c921904650415f81a63332074c6490c82328432489a9001226d44e689d30c8220fc32586e30e5203a40af84fb09fe253c4cd89d1139a17c428583eb0d65142e4d489cd13160f7424c85f111c2228442c88051016200c52b87e115520fec66985b1074e342428584ac82bf035c1b9818713a217c447088a110b216d433087250526266c48e86ef02120afc17486b3129e24dc40180e303b20a1c07c89fb056a2a9435c815e8ddf035c149891d07da061c24c89d10be2228442c80ad02a6033449b82dd0d661c2c40288030a5a295c3b38aa909622afc2d1856f10ae253c07083b68cc3061c4e885f10cc2317c0a986ee8cc3262c1ee88e11142216448e804f021a0afc3598661129d1ca64d484d31a16138c392898a81d319244d4864113a2274c2f8883f01d213ec27f899b13160f4c3a4880d0d66253c1f5c2c705a20fe40d2891c81d320fc0c386490c8200244da864d0c960fac39280e913a51c960678559079212ea074c9a913a217c44cd80e90e4a15bc2c18bed15761d24024880d0e8e2da435947259686168c23e84a100360e3a074c2bf05d20bb4359894f126e2474401828703b203a21f5c187135212644e889d30be2262c1ee88170f7a1d243cf880d0dde12840a986b3057e0fac28f839504e2146a38dc57901c62fb238bc99b0d6a263a381c9b5137e15c44d44143829a050c20846ef83122f62373cb4f197a132c56a80df11dd1b3e64b89948cdf0e54337838e8d7f112c1c7838d029e08dc03445bd8ae216f234fca8b08961b22337c25518c919b60688a8b05d231345e687ca8cc30b44405880301f21f844fd8aa9109e1c9407186a70d522f2c56e824f0e4517364e886b50b7b00244d845bb89321e9a1fac5a10d5a1afc581439b8a22143c09e839b14010cee099833b07ea1f2c36345a1850e06d45d1459986ce0e3a15dc945057625022c4c6750cee00422c2c5990a6d15f62ad864e8ae728a4313456d86ae124a2b1c06700c61594658454b97c211b22a4c9410932250a055c0ab00f115161b583908a73183c2a4430591ca2da429c8913060a242437086eb123a2a8448c430596d214e4489818b0d620afc482830512321b7448e834315161b241ca853f846e1ed2182c18b088e146c29f836b0022120433885a5060a1a6c2508394860b0df4182453f8316111c28d8af0888f09d41b48392860b00244888aa1123a1ad40c5838f072a0da41b5836704f6004448384810b0219c414785a5156a149c5c8891712162794182890d15de1d1c48a84471a4d14e637686df0dd2242448e891906861b245cd87108463112c25082308a6f1ed41a28b1a8a4b062c27f85a8833316cc3e281990bc5039e36580e70d9103560048b6a80331ed43634007803219241a58a45000e055406a45218cbe1ed228dc5810a35147e1c7839504aa0a0228dc583002113d6478872e89db19b4337801089c328a4261c447096f2c742eb44a989f20702249c28f18422d9a247c62908ce18b221fc6290c5e10fc2144485888e12fa23fc0cf02aa12f2089c34b0226027a22bc36f06da0042118c3090462052403440c9819201e2220cc2906111096143856c8823085418644038b622e0a1fec36b06d200321ccc8fd09ce26921b2c8f3134e23fc2728988867b2e44634433981a6156425e432991fa13c44cb432189ea13b2185c23b03990bbe0f6852f15090b860b88aba85b70d9400841a580ca018c1a080cd151a198203dc94b05a623f203cc07900f501f61738b2118b2069203dc07d00f6004214ecc2906ca0e42149c18b09fe130a148c343013d0a164cc852f13650926327838e848f257c4b98949162e23ea115c22b0501090e4ab828f1281087e27c8bb0841315dc648411789fe012408b42018a661b0a0fdc60f1701) (q (ReplayFast.packedGroup 6 0x28ec0d3849f05ee149c14288191312080404183690cee1304254835b0fe623fc02688610c5e040c2e3844d04a207f448d420183ce269c18d86b7001226cc24c82890f8a16ac4e287671476127c14c80ad050a20644c483dd0176273c2f985270806065c4a68855113a16dc3bf851b159e23fc1b284c117fe037c22683a50dea2f143788471043a20020f3c49f017600242db87930efe1d9c53386b706360a242248a4b14760a64056839b0a361b7444c89b1129627244d2840309321f140cb85ab13860bfc33a86db06aa1c7412281e70c6208741008b7a85ff26c424c8899034e1adc008818307a21b0c31882270bae06ac1ad862d040a0bec17f8c9116f615dc20c850e87a3149c29785a50b46265c27c8bdd09810e6e1b480830ece0c6c14486b7093e02ec2248299147600242db8677092215bc1e880ad0f26299c52b86bb0dba31ac44c89b1134a12643e281970b56270c25489970a5e136424b84ad0d8610cc113839a8953062c27d8c63097e08cc3f943d18ece0c6c1448299015a02ec24f80090d6e1aec25486dd18d626c44a589a507320f4406f849902f211e42d589871032270a254c6dd11f911261638c828703111c28d40bb8012152c05d853309320e043c643718a56227205dc7e70a96299c18d86b7017618c43618527093e002435d8289052a0bdc1b8851b0ce60da413a84490d3a143415f84a9136612644d3450d871a325420244a98bce1a9c31887670fae0a6405684bd098212a41d285c70b7e260c4d0879913590dc63f3854b14ce0c6c35b80bb0c621b0c293849f00121dfc3b3828905ee337c3e986db06aa0dac0f3850d06e226ca3e9ccdf0ce21f4c02347e78382152e35b828901761f14533831b0c621b0c00486bb0a961b3c2d58641132614bc4d6454b8d6e0a2405d87e70f8a1b8417b849f14ce0c6c31886c30cd6149c3b3854b103e337c36d836b06e1207e35d82950ade146c1b4844904ea1a742f38b0b0b520e44119844709a613ec27c8c9500d20afc0a886b310062aa426085c7103b1b9c5a787f78b562682224c51b06d2111434885950b2e11222a5c9730b5619044b84449846601a40a884bc86e30044240859f09f6169450e8371195634141c182990cae1a7405684c1179211242a547e785121adc4e587c50c8216ac4e2478d8a6612644b5475f913a21544f8453393661b844b6452b8dc221e21c0c6e1134d03a636d83fd0eea120413d83831722169205dc49f06360a2405d866b01d225dc3bf894d06ae14ca074c66b0d6e1dfc313841700121e4c35d86e112da25ac24c8629040a0bec1aa86db0eba15bc2c082510a1e0d6c65c8527097203a205dc381093e00243c9877f0ece1adc18d8289052a19ac31384170e3a2bc43ae852b0ade16041f18275057e0d6c24485930b2a1e3414c84b905da07041b280bb0f8e1f1428785ab0a5e264a38ec3550a673114122452b8cd62bc43ae8b0b088d0e0614a871d093e14ac1b583690022146c3ba84810ce209ec1c186950b4a169c5c8860f0bae0e0465d839d873a11b2295caf1093e160428d86730bae00241ad8626893f00243bf87670d6e0c6c144849f116e14ac4de89b70a661d7c33586270c52081417d83550c7e2bc23afc52b093e26dc32088b68a670c6c35d81a70f5a0b1c69a452b801214d435d8407116e127c53386b706360a5436f852b138a1b0c31885330e3b19ac314885b0d5f184454e453394ce0c6c35b80090a6a14ac3618631093e1b7c4e286bb080e22dc299866b15e2189c31fc46506b6175a24fc009093e14d64d986df1355127e45b879314ce1adc18d849f0dbe14ac36186310cd6189c20b8bd7187a269a299c77f0cd6189c004835519ca0914211841d040a119a24fc6bb0ece1f5c18d89bd0fce127c0db87ad0d5e28c463d449f908a299c18d86b70fce1b0c29985350b6e015c399871d0ebe1c5429789bd111a1aec3bf8767051234d41638a3b053206bc3fb849f17fe18fa3f3c6bb080e22dc3b389bd1a1a244c13e8845111a16dc3bf86b706360a24318863d0c7619ac54e869b1a6a18543e482c7137218ac51d8403040a06bc5bd82fe8c7f30bc3e2412f87220a0412b808300fe04ba2dbc8dd0fce232402a805100da01bc029806b0b6e15ec35b8289103a18fc3e2481d8b5623523f3c50907411ac637088b88c7f126446245b78b6e23043b3831b05121b7c36e88cd11b216e451d8299034e02b440c8641117a231427185d10bce1acc5288c5c8b730b1c45845b794ce1adc18d8289103e1b0c46e86dd074212543e285b711a2207446884950f8a236442e806f00da01ac02a882500a2014c52b860f117a213427784030b66125c31f86f90fcd16de3b385b70d6216e240ec8dd0d6e299c40f831b0d8618c43b385d10b9e069c1d287ad0d62207240fc52f0741207652b84ad092a0e8240cc3c909f212fa219c43508661b0a409c06700c615aa408c3a30155200664882fa8fff192452280f3170e1b1c191861315851ff600b84668ff723f44ba894b162e26923fcc1a101060d6a0e4c0d1039105ae0b5801288cf18a4316846708510e265dd83890f710aa61a1866f0549072615481c910660a9a3fbc0c100022d52290c6cb0a421b223f5c3dd09ca133a384c6eb1265017e189876f00b61c2414c845100be0de2333c66717151f9624c8ac08fa7) (ReplayFast.packedGroup 6 0x2d0c1b888a083e3136444084e710ca138c43e84d30792279a003c009111212642f38033006200d441380d50b56224400388a10dba2264308886905a221c20e9c8990012222424c85e7006600bc018803503a6184c43e881709c61ef43cf87e10f9a0fca0e9c009111212642f388690c3a0b741e480d509a6137c273888d10ca1c9441f85d681ab1acc583826c8177179c0d380bb13ce21b205dc869006600bc16e81f10ea627ec0e9408f91161ae44da408d92f625f4277898c811703544964089842a083c0958121083e01a2037c6271452193a036c6430d92193c321866b0ae501ae30a8a9c80a3014446e405f8aaa2fda02ac27d0115014e0e382a480a3022402f88bd118a01ac036805300de014402a884d09c6106202fc06b00da014c037805100aa213445888b5051e103405d88a9011a0e8435c88c5011e126426984df09ce136446688a5118201242c781c30af622b42d586ad08c222e41ab805e88c30124176818b05262aec0b8816f0f3609dc2c344218cb2193a047c08f11721bb437086eb119a238404f88d8811f22d4035806d00a601bc0288055109a108404788d888431b74374852b11c1023e1d086b9093222c414780bb1152023c47086df119a042e3358a7c811f22c405d88a900de01b4035805500a2014c2308b85115a15ec5b78c5a8113022404783671171023e37686e10dd6152a045c2ed11c502262db806b00da014c037805100aa2134085808911b21b7437588e10a6e22e2044c8c5074202243e8808b11c228bc51688cd0a4e023a045c0bb11521b8436f88b9119a29f43d386d304621f4a044c499081a1cec23a8a7501122f3c45288d101162e1424f88e08217042c46684210216233436f88e10a6f0ccc54782310d91042e2db85371172042c47088bd017622a4037806d00d6015402880530dba23640d6884d114a23142fb80890e7a317229bc6e10dd614da2dbc0bb1152231426f84e709b2138c46688a5118222f417f85b711c21b7446c81ad0d6116de6128bd48b1f184c5c0454b919a14de4708a2f11b114360928068893f02ec45481910c2623042e7852f0ee103de5148c24811702ec454849f11b2194c47086df0dc223340d688b8811322c42068089011603da19ec4fb18c6033c19e444d85da2fba085c333021608c436544218dda22e2047c08b011e163c2b883a0883310342fb83dd0831103622688b9081a1082226c40d119a113437488d8889b11342dc88ac889b103446680bb11521134230c3430fb22982226c6df11c1103615f80bb115222c416382d3059a22b445288b903161034224c27d035a0f4462c8487088e0dac28d80110b4a112c3a5440d91b21b7414888e08387034445381c318c50cae29b8c188177237420688ad065622e422488d901762384035806d00a601bc0288055109a17e437688cd145e22c445a850d14f21d62210c6ed1199103646e832b08c222e2195c44911b202ec47088dd06560afc16e82e5115a229454583430d8a1b22195c0bb11c2112446c870f11820cac46688dd09d601ac036805300de014402a884d0bf2023404486b310161c140f981d911610cae05d88e10892236438788c100d601b4029806f00a2015442688dd0bf207ac0448aa1158e22b44588b690af610840ec8287036a1d54523832b0ece103205dc06b00da014c037805100aa213446e85f9089a22b416e854b01761aca2a5c44d115a2374035806d00a601bc0288055109a17e440587050a1a22c205dc8dd089a22b416e86e108922364035806d00a601bc0288055109a17e442e882511620764143850d0eaa1d4c05d8a3713f6064c15a83610f1223140dd84c50bc5113646e86e1117201ac036805300de014402a884d0bf2023404488b105a207640f9870510161acc2a588a505d211322a5c8dd09ce2312226c8dd03d6112446c86e111721b7c46688b105a201ac036805300de014402a884d0bf202340ec808903e61c1440586b309a6062c223851b162622f4027844d021d112646e844911ba152c37588b88a9716dc148854a8b6f01ac036805300de014402a884d11ba17e40f588ad05ba1bac24f88b908421c1441c880b1182231426c86b28a97237437488cc8a5709ac466450d80d601b4029806f00a20154426808d01120b0c51c44a9877a12e224fc6dd0dd61ba447088b9158e2332238c6050d651186370846111c1113627784f70899118637686eb119a2a8446c40f781be03da226c8c101a22292224c6dd11c11066044808f14920fca1e8c2e917c50e6e1738a9486a309dc03442ff89f229da122c52f0c66296211ac45b06b5087640786b2841313e460c4109820a042427f804e84031204230869d16a2128402341ab852a2da41638945127606b465541978d7602ec44f80bb03ce00244d9849f0efe299c35b831b0d760a2417b8197134e12644e587c50b5627144a682c511fe06ac1aa836919ca091428d8675040a1c7431786310c961b0c2938be483570afc14a818b07260e3c64a823506a205540d5851b0eba16942d1867509fe12320d5c271129a0b0c48d419783ce272c3b38a3b0012079c4d989a709321adc14487c5032e253405d89cf10aa22742db87930efe299c18d840304021b0c113863903562dec17e82090a2108060f380091366269c24c86b705121f142d589c5129a1d9c18d8299015a))) (q (q (ReplayFast.packedGroup 6 0x96665188aa8477182c4f0823b05da096420388ab0c2a09e432d866b0d2d0966305823b05da18aa11dc60b13c201244ea84d30c0208ec3e58069078a110c10c8414847708ec4ea80091072096211dc9e10c1601242e984df12de18ac28a8639047608e437086c9195918e630a8279040518ae4ea87cb080d1806067814f169517ee2e984df0c162784019896f13aa1b846568c3f1155174e4ea85d31a6e1c3c63045d3933e1ba44d245bf8b7e171e3a7875c8203216c08045bf91161ad41b3853280ff020c03f80fa825f1b2c29386c90c6220e41358a45107a271409d8149025e24d44ec85bf06ce0c222dfc9cb0b5600244d98999092a258c35c854b13aa1f543d58497099104be365883d02a6052453281d5129a0d240a78a45138a09ac4de883913321b24328844b10aa0a9c4d38cc313960afc09785470b560d5424f45bd9236253447f89a700c226221a5c34b115619ac32186c902aa212c1dcc43d0fe907861dc875103c116762ce866e8b730b3c50c45b78f261ee2234c8f50ae223da0b9c17308d10fc61f8841a84b3019c12c459980f212f22bdc5bd13490fc63d183f08ac71ccc02b43cb80fa0b9c1e58a908aa7034c629806887371b1c364855f0c9d06f60de839a85cb07441728c1f0131152e0ea872a8a8f26f44d38571001226ca2a0cb69123634bc4a6453786ce14da127cb2908fe2a0a0ddc6a9100627ec16880f90376093c1dc448590062aa440587e11a1213321a7c5ab15810bae55782eb01a212141a74247848e268a22ac4550e8514e659789948a5731fc2af87cb0c9e197c36444e58fee268a113c409067d01862fd806083730ec451985bf044e06e2030c3dd03b2037c27282cf15c6209c3e086a900c1009e5c8802700d10146028875e800f001c028866680ef014403b40f9800e014407c426780a2001c133400f800e014400741b980a206e2159c00700a20aca114c00700a208a2285c0511891039602880e489a3001c536408580a202120edc05103b50ede00383b6804301440038020899301440038cf288ef01440038476898f001c617449f80a2001c39f41b380a2001c0d941bb800e06ea23fc05111bd0dee003805106f511d60288540800b001c0024455800e1bea20cc0070de9103600386f88813001c50243f1800e01444f743b9800e014439143ad80a2001c38f43a1800e014437f4395800e014438c438180a21bf202bc05100ad0dc602886f6867f014438a42e580a227ca12bc3dd09ae154a115ca7b087a1ff20f7c9cb12c625dc48d87a11299075666d896281cf18bc232843e811f023c2854053875a0732019c009006600bc1a1805301cd074e0ea81df122d04d600482e9065a29941b3823f169205fc00a8013018a0a9a06ac251045500be09a81ef0066002c174802f031613fc0e980d518b20cfc2418b430a4a1604250843d00360e4c12b862681ab002428f866f01aa0e3c4098ad90a36168a11fc32d0b3100be019800b05d20fb469b802f046e0dc44188605047e31ec0288007046e20c4302880b0fc216ac0ec85e307be0ee42638cff065a0d9c183822d054900be650800b05d200bc1724371994200be307802e846f08dc48e42e585ca074c0488d0b0dba0cae34589a481231acc048891908e2270a172c9d510621acc2388c11046f1b7c48940e79736039a019c4fd01a200ca0f8c017178d07be17481f1129e07bc69a41f18686014c4a286e912961c3c34f87470c02158a029c4ff00a504d609a82d1046e098409a82d103e225146428509142604d416881f105d234d45598563019a1a7c034426d8dd2251211bc13505a20d0c69a81f1826a0b4427f8053129e0ba40f741d38316074a0f7c18b0dba252c0e9c381162504d6005830481ab0e5411b851e817718c420b862a80a7062c00582e906560aa201ac18b0ed900ce5098c59078a12fa018c4fb0802155c5ea81ef097211fc429834c805f14e42a38746800f22540038884804b0b9c0298611038e0d0422a4007805e22742f588910be222643208031114200bc2f588910bf221a42fb887d0be222640048889000e00945448880804b1364012852f0f72295c57b83a50ba6071c43686e1182e065c43c886510ea2a7413e836700aa19c42c388ae806300bc2f588910bee21f42f88b85113100be44e800911121264003802f1102136401284090f7216ac52b8891006203cc450403189b21b74297889909922bda017c02f111a1b7c37486ed114222643878878805f00bc450855700622a8c44c4031805e2284375883910f100be004888909321b741b88899005e21f4085803310d2219427382e501a900be36e88990012222424c8007005e00c401a84e3102e10243de85ab0f3e224426483f08067062c27d8b130912082428d86ef17220da41194007913a179c0198031006a0024444849903e2134c27184d909be139c43e8881111a2194003889115021f8c3a484d10ade04d444c86190dd6118443c400783e2139c43284d91102138c43e84d3000e21b43078613079202ec0e941f1800e21b400488890932179c019802f006200d4136882701aa1ef42d582dd0f3e1f8444888690bca1844309889910fa19f41f94007800e002444484990bce00cc018803509a6138c26c84df09ce21f4440888d10ca07c44488a810fc61d24268856f0386186409ac489026a) (ReplayFast.packedGroup 6 0x151c35c8085137a215418f831b063a1f1439789350f721c1c3df81a30a1e144447f811b142626644ea803b191e02fc2168562810b101c4558085046a2a8c3e5822f0ac219ac5db40859156021420380f78c8619ac36480f7185902164b18977129a0d5c0ea800913661ae44cc84951156101c4de885517ae272c1a588e7126a0c4c4d389d5093e16ac2d989c5010a192461583008363077c1ac82b482cf19ac2df40578362015a054c481090e315462c8a6102ce062412f80a885970dac57842338ec213b434a8bf1059508264a688ff12c626644d98935058a236a023c21d064a0e442108009135e087419283910942011c33989a30932337c2b78393057e08cc31889cb139a0c9c17c87610e9e25240a88341060a257c498820918c6065c5fc87b909b50c9e4e689a30ade0e4c15f8391094208cc318865702a20cc41a0895f1262065c40283270bce1a745888595130a2fe425e860d0f8e06b448b4327860a1acc2698832808f146c023875c864b09d4344875c860b265426c87010f26299c4d789cd0d6a2654367870b17ea1b0c05681110622055a17cc9c11396304c301810b130908761b4836b043a00440c4838309021d843a5421d86d20dac00884810ce2146c2d2829d043a2e442ac876117e10a761b4836b00220df4250874a843b0da41b580110ce2120428d85a504f227342d384d306ce257c4e58009043a245c530827d180224c465587c6843b00241b4836b0022120428d85a50ce209e42d3894906ce272c17c844b05a2134c4af828f06aa27342b5829d02a624c415382e906fe228c34e805b0bce087217cc9cb12920b444ca836906d60044240851b0b4e134c2d2867106ce257c00489af0d361a54653837d0bce161435989cd100a0a7452b893103da02b4153429d89a6265414a81970f8e201427f8b05130909ee1b3875d0ce200440c1868d0b4a2e442aa827b05390b0e143824a853f122427c83e30a361ecc2d3827b03061dd4008428d89f22e445d8428b85da2d4a13ccbe90f69096613e8c008477184413e87af153908de3148b0d0d3506ce20d82f8827b13541618287014216ac0ce81b50f8a1c9c356872b121e0f843aa87b90fbe28843b787ab076615d41fd853b0365027604e813d0239089e0958308810f134404341f5873e173a09fc57b137502f605a80bd044d030635d856f0a8e22dc52a8407000a1b7c00489ab180e0304234856f1a6a00244d5849919be001463d813f03ea0b1c168892d060a00bc012827d13022dd40c783dd0b56004433886db06ce33fc147821903f713d43ef82af150107d62b78cdf027e31ec69a8009135615dc42286b315e20d541b380cf051e33fa0c7c36b0b0d04fe63d85f9027e08dc1fe801104fa161a09fcc7b0bce0ffc2fc8ab904fa08da067c8051006100c4fd850a8183126436f8c0d0d7634d4077884505a60304147828719fe24b45328367065a063c36d8c7b14c2198c11b80c78bf203e435940c181be0b4c0608af106aa287c3bc805b0e92203c26686b30bb226e2060c0df05a61f1427a8773100a0ae435985db18f5021e1d7833e800b00144ea8ca110721452002c5fb10ee031c16e85d309be27844ea84d3010e0ef40608c93136e06d406784bf015a00143ed876f053e0c4439b4005818e17ec43b85d309be27844ea80c1192626dc0da8605010e0e5c42283ed13ae04fc3548bf3000904fe4f085d309be17ec43b80c7010e134c4ea80c1192626dc1de80cf097e02b45cc89ab181a12640da82dd05361d94209872a800b1aa4145828d0b8600141da40cf819e134c4f089d50182021c1de80090cd6189c20f85690971033e26989e113aa021c1de888e8183275404389e1077a134c4478760810f031c2fd88770ba6137c30589e113ae27542698087027e07d465681fb0ec2301c25086310a4e0b7406781490182256c18d86c310361da414b886b034e26dc1e4860f0ba903065e089b7082203020fdc5fb10ee174c26f827883eb1584388413f8bf621dc2e984df04f2021c4ea813f0abe1f2c2a6852308cd04fe04380c70bf621dc2e984df0c16275c4ea89e109a632b412c80c103f626da060c099180e19e442280ef07da08ec0da860505ba0a6c14b813f064e0c9406087310e6a131c3b187130702007431d81f50f0a170212ccc0705ba324c4db81b504760a5c435831112b610445938a7b029214640b5423b8eca26e400485ab0475021e2fd88770ba6137c13c80c70bf621dc2e984df13c227543058259019e14744db81b5015a0b74269829b0ed628844dc8bb10972021c4db42598ba6137c4ea89e109a612ec1e489b704b2104e2d589b884b317ec43b85d309be096413cc2871289096606385fb10ee0b742e984df13aa278426984bb079226dc1d281b50c0a170c3ed876f0faa0a5c18882350e1e32b4603800904771cac24c89aa846b1cdc2034219893230343e240c78ba6137c26989d5122608ec25c860b13aa031c4f083c500d2033c2e984df09a61054489420d8572131454040c78ba6137c489825913c2086400480670c16278402489d509a6031c2318543046a104a063c06709a627844ea860b0092031c1de845d0cd62182063c4d313c2182c02489d504f208340638600841b018c033820d0ec220bc22e460189a6275420ac23b097909e633a886084b308ec12c83450d95)) (q (ReplayFast.packedGroup 6 0x9ee270864e84931924522864f14520f1c25b423b804a14d20e6c32d05560a9c17381cc82cf00944d589b30a6a1ba44da85011361032601289ab136614d437689b5107225b205bc0250dda26aa012c9b3004a25b437589b3004a25b44d886e1013e26d2014c3ad005211da054c4a90191025e2548598804b009412489b080bf2d5c23340258cd6009449589b300be09244d880a9136a025c05b823b122219044d785f904aa25fc0b38805032e256459383070c4e022418442558912183c34a40b7935a0094495805f049226c405489b5016e09544bf8167100a025c13d4255812e09244d880a9136a017c012892b14fa244412a880504f7065c4ac82798db62d6c3ae4255812e02a44da82d7049226c402f89b308e21d744ce827509ce09e41c840b7849226c44d986030c0a25fc53e8910812f02a44da82491362009449580970912121c4bf8c2912b2065c40280b702cf0b5c4d986b309c6267205bc2491362025c244897f136617dc4d74097862202a44da82d7049226c402f89b3004a24ac12a86310942025c4d6865703120cc42d4895909a6065c40286b30bce0c9434e4097849226c405489b502ce0b5c02f89b3004a24ac2c5884104f624440d6827d14fa23d434e897f09ee179c35989af100a16ac3eb8a670ece025c50b8ad70d8606dc4a18475050e02da13dc0a9136a0b5c4d98025125618140da899d012e201435984d309ce16a413cc18b11e9095612489b100be1a6c13a875c815302a456389ac8153017c12489b104aa09ec05482790b2e1a441c840a984f6092405489b084f709244d889b3004a24ac18883330c9e25642ad84870cb21a5434d85e704fa0e1c48885a905ba06d426988d30d65095612a864f0ab6121c32c85a5070e1a6a12ac25504f21c443488b3084f3121c58c8c790d26166a12ac2790da23414388424985f209ac4da40898426083c0448011083a108c28642238c9e09241c6818906a1017e4d9802512560b5402f41e786c60b6a02fc05f06aa0d9c1b583690a362564008826b128626cc012892b136a079c3b9880519d6095413d869d0bce1acc2698b43044509564d984810dba26c202fc9b304aa0df402f836b00221204148405f86fa26cc02f829193620a4436e89b485231b2c29f86c884f70be44d8405f80be095428d40a984f21b3202fc27d12220e0c1bf80251256169c2d28585136a0d541b3894312b228340cb8773143226ba012c9af060a26c43358305136226cc148894305ae0c9c1b58369063a146c012831f00b6203c02f827d070624442d385f909a61aca02fc9b305220da428d830513620dac18e82d701521a6c35984d304f6167c623898e804b0c144d889b305220c9c1b5831d12860b5c0ec891104fa042c01280a90d3625fc4d686310b560d643b9805b0fae203c56b86b3131e13dc02f88f486b30c144d889b30522250c0ec8911004a26b42d5810b12fe0d9c4ac828f07fa113c1aa816705ae21044ce850b09c60f7424d834b890a1aca193c305136226cc148894305ae1b6c3ae856f04ea2674054834b11ea139c359880313f62aa419387eb03b225fc085891086970ba40c58446864f26744a189b311ea088c59d8b5e863f0d541b38b6712b10c7624084870022316466f836904ea332a054c5e7060a26c44d9869d16662c4462c897f07a2183402680a912210c1614882f98dba26ca148c29113690b8e241852480bf062c27d805f18b2284a16bc53505ae0afc4d986dd0a6626c44a182d305a223d4488818b08910b5e49589b305ab0b1c4a142b581c211fa0b3c167111509ee4d984ef09e225fc01988f4846b1ee452b8767182e1b0434041a386c20e543c540c9897212f41e280c900d105de05d894c801f003c27d8040801f003c020c945129a1bb469a88391275003e4a684f9127a003c2fb8948801f2524474894d09a6003c27c804105c6250449e8009128605dc4a78c3101b6192433089391242251c35c81998b561e620bbc4f9129a134c007804101771b8449d4041809a24f44748905129a20e44a789490bee01043a4880d14fe1acc48f82bf0dba2c844a5866b04fa02a40bb40419072253c4a6893d129217dc0048549128223a44a186e701ba29042b7804114fe1acc48f82bf0dba2c844a5866b0ec203a2020c4911072253c4a483dd129a17dc16b8905100a202c3f0819900820f2c4a385ab150209340f04041929a201448f8197127209ec641400f89a625340078947046a19ac3208629192624f4306894912820f740d188e90a0e0104587880b10061e7c55483f3017611bc2b780e904fd068e4a0800f128e08d40f5864112922534649893d0c1a00244a184d309f6251426e8749101a068a11ac00f128e25344a582350c92321a11ac94b129a08d46188c86846b252c136894c801f2534007894b046a20e46404235801e252c096cc871299003e0f584d3129a003c27e84f911ca11c44028767025a1c3c61f833b1276247c16a8938825b34d44a6400f801215244a6860503d6134c00788e909f60aec0d18803155204b20d1c94d0d6634d45b4866d08d5003e49e89410cf2253430280091286134c0778b0f0a0e202c401858b0f3e1f8455480dd017615dc4a485ab07ba093400740bb8012152409640858d721ab4397872d0f061efc40d82fb0a1e1b0c10280ba80772d8c4d989a70932) (ReplayFast.packedGroup 6 0x9435a89cd13a619ac2e685f102b2198c42c86a50d4226a44a7809b0126035c58a890109ce1acc40588030fc227ec2ef8b29049611fa049c009011e009435a800d0b120dbc02f83090da619ac0ba814d012624dc532889e81270a541a981831941017e004808f004a1ad400685890006271c01b866b02da04840b1812b060a08541158a7b08723382001c5b50012009435a800d139a274c33585cd0be2023c2c4836f02b2198c42c805f0c62188433d8307061e128411e816d02c601a4222894f013602cc4d4824f0186000c1f080930d66134c2d4800481271a84402880b0fae1f842e08093034e0b92059c009011e009435a800d0b120dbc02f8621060e0c3c0b6894f013619ac2da867b047a01a40b1861f0166039a02fc009011e00342c4836f00be2c9c113805f00120034059808f0b120dbc183820f0c4a047a02fc009001a19ac05980250d6a274c047858900be05c40b28c9902d21894193405f8166017c006866b113e002401286b51352003436980fb062219ac2da86190c2e162404786a518520cb449b8ca103060a4c17f81cb12021c5c293877c81f7002404780250d6a253c04dc09b13a502ce00480250d6a274c04780b30222002401286b5001a274c33583d70166023c2c48ca10dc6160c6148183018502ce004808f001a16241b780250d6a0f5c18383750612083c090816300d2253c06180fb13a5017e004808f001a16241b780b300be2c9c113405f8012023c01286b513a6017c088c94f01370b341638979065a24da02fc0b30012023c01286b5001a273433a85890cc6274c42c86a50d460c2c13c811102da04ac090816314f6017c1ad8067087226a412780c301c21d5c205840f09a6031c5e7891d100a200c02480a31552240404d80b10e0613e44cd42798012023c006858906de164460a8099049f002401286b5001a27344e9866b0b9a17c42c481590cc621644d4824f0fc2202c3598cad1a16139c37185830f3624020b4c009011e009435a800d139a274c33585cd0be216240ac866310b232640b4821504f2026458a830b120226a42738bcf10161f84127c0cb049d02ce00480250d6a00344e9866b011e1624059862d05ea047c18182ab02e20594193cca10dc630a41fb83a285570024047800d0b120dbc33580250d6a274c15581751942060c37142ab801a19ac15585888617002401286b5129d0aae2c18ca084f3002401286b5011e253c18589d2823f002401286b5001a023c2c4836f13a60c241ba812102c601a44a780e701f70afc166838f12f1039e00480250d6a2734061875707760e8a061c009004a1ad44d485b5001a27344e9866b0b9a17c433189e30fc61f843a4880b191a1acc60684d31a1615542d140b380120034047858906de1894183841f001a0024335808f00bb30a444f400d8012023c061800d00ba18a4109851b0c4e119407d836f083e0c9c220840680bb00343138009011e030c19380250d6a017428d856f04f2271c073846506b610a4059843d004a1ad44e98005011e253c4e680ab015a047c62d82ab080d047e01286b51352274c002808f0e421a8c402880314ae2aa408f8cd316be266c6768900864f002404780e7001a0c9631480890c4d0c2e16682c712f20aae532893681871b6c00686290012023c07386270112084c01286b5129e09e44e389d306aa0dbc1b3801112f2108c22d841d059a017c4d489cd0bd6030c02d880f0d66101c2698d0b0ab2167a061c6a5056e287c06b80c3120109e6004800d0c4e023c314821305560dbc008845b04f209fc44f40c3818602aa155c6db0012023c00686290426146c203827984f2002404783670db509e6004808f001a18a4073862701122994109851b08ca0d6c65086af10dd003600480250d6a00dc0064125858e24da006c00d024a0884004800d024a1d3c04742218eba3282092c009011e0d9c44f400d8012009435a89c70c62039c4e988590d72023c35286471352253c4e685eb001a25e420382cd0b8e0d541b6836f0dae0044227812513161ecc38b8d0b0d66201440187d713f6303c1d5850a824b17ac35284e30d66201440187d713f6303c1d4850a801b27343b0836706622bc40b5874f06120dd4185800d024a051444d82ab074a08820e9c66907421fba0b5c367066209f413c874d0611039e004808f002e0854515880701ce10fc22d836702d610440e98453029a0c920b5c009011e201c1b38a2b002e085421f845b01ce05ac0a48143064b1694203431f92ee23b462884e7179d0c6627e8b80860b20fc02f42f9851e308422840a1814214a42d5823b0f8a1cbc48780e30fbe1efc1d980cb07e2143a16dc00900490b5e2d587e485ab12342d242918c4e27a420f888f00d108ee24c83770995074e10a84a10455059e07580aa81531f2c05440b78f9209fa012c9b3004a02dc4b640c98bd21332035c66b0db61a6c22f8b61091500964d7823b136a14dc11d89b5004a20e44c74025804a26ac4d9806b09e60a444d681671256032462d826081930a444d6806b0762200c554880514ae00944d589b309e62674647858d096501ae4d9802513561ba411d89b51366059c495895905120a444d68025135603244c784eb133a25fc42089b104c2190c33582c70452316c035835d03a60c62148c23b136a26cc01289ab0dd226c463f86530d92)))) (q (q (ReplayFast.packedGroup 6 0x160401a8d07030e03f407f88210ec21fd419284230155017e04084ff01d606343cb8b7d028602ac21183e508d9011e33580350b02341c3d88a2f0902113c040800d001200945c881c1008e054c0a7814902aa169c208806b0c4e11b4318805f156a0f940b3405f89a605540a985270a0a017c65a868e80bf017c492800311ce1e4435988050fae2a9c038807f8176253a038c805050e033c27287c480d712042c080351a0e28bc33587b11722011c0a785a709a605240aa830d0822054c09d81c10a4e000c17b844f010602040068009004a105c2118623013202ac34d8695046e035c07585e70c2a07dc42180ef00d625344c48999138a24d41438aee80d7239c00186b3100a200c52b879313f6143c28982c102ba04740f481e30e821d0c39983950dc202fc161893a808f19ac00483b90ad500d601a821d06d61b5c1fe806b011e011c623829e808f00d41b5866b0dae08741fe806b011e149c589804709020d9c1aa800d04d6000c0e082f10112304c47286b300fe022c038408f8902167c6828232811711ec1a08760811325340ea89a71236271447f82cf069d01c6178835518262394359880510061f5c52b89fb0b9612bc056807f011201c415381a715be329a044c95d11f2251c48a828f0b7101fe40189fb100a24845b687ce80d7011c01a821d07fa120433586d706ce003413580030c0e186c34a869d070a18c43b0837f070634144f285a70a4e2e440a989210a82134c0e085050212035c02f86b3100a200c43d87c51552177426684e480bf269c4c480891331011e01a821d07fa120436b810b04fa1dd43b08647031234142d3829d172209642824035801a09ac001866b0012009457885c70eba15bc58585810b0609d42238391057e017c5b2862f0c4e1fd408182110c621284023834102a2051c0e7892100d60e9401a82f302160f541b2804d097a003c0fe85e700fe1acc40287d7181e271c4ae8197125d01fe4d38989126a16ec4e24035806a318c1ea406b857e000c00484c1038201ac179803507d2181c1d180ab01ae01fc4d3898913a62664142808994b2271203fc08d0d66201440187c51552132c272406b85da042c07583e91021017e335875d15e22c2c22382bf04ea0e442c0856f0b8e0034135800300120d6c03f87610c8a188c25080470682054421482651242130400b81e503820bb4085836500be2494035407f857e09d42c1856f000600241f186971972122418e85930bce186c49084b905da07041b2805f00d71acc40288030f8a2aa440e405f8412274a006c66b00121904006862700be01fc357806b15e21d74232858307c60d6c18e886e80d719ac02f807f00d619043138255043a346c36b80e9197501fe02f866b0c82189c006800904fe12041ad807f01e200441b78d1a80ff017c3358641001a09fc24086270012121c2148255082e171c36d875d013e15bc2cb85950b06082c0498291024e179c30881c1009e01fc4d389891396274c4cc828504ae16f4056810680ff07040018009004a023423586b3100a200c3c989fb1552143c28b8cc515aa1b3a02fc05f01ee101c035c00d0cd6190429e8627011200241b386af14ca2bc4052863e80bf023c03f805f000a19ac3208627001a002401280930bce183c30887c900d606842eb843b1976026c5788bf1194e0d54472806916421acc40189fb1552220c24c86e708d20aec04a808a813719ac320862700120034049860f016d01ae33586410c4e002400680930c1e096c128806a81271904049408f8cd61904313800d0012023c30780938ba21fe45dc408f8cd61904313800d0f92023c34c825103421742047c66b0c82189c3e4807f001a1844027808f15e20f8c1658bf1194e1a6c0d082170706175c076810d197612d4082408f8cd6190431387c916e501fe33586410c4e0034004846500fe0d6c68a405f80be183c2a7866b0c82189c02f860f001210e422d81f50851017e33586410c4e1f2402f8989137a105c0048025134e151c24c89cb171e16dc02e405f801a1904335806d04fd01760048025134e12642a3800313a62d8c287400d8c820c02001c05f0012009435a800d011e16241b78003138e00dc335867713a601740498309060e04840b1820f00d20f042eb81c705020e44371409380ba002401286b5129e017c006808f0b12000c4e38037139a274c33585cd0be219d43518937058e024c1d2835b077e0f0c1e082f513161c5c034813709de048448086b302fa201452b84ad0962149c05681568127002401286b5129e000c4e380370bae002401286b5126e017c00b800d011e16241b78101034e002401286b50006271c0e28009004a1ad44e982c700be003400189c7139a19ac2e685f101261acc2698d0b000a2e445d640938012009435a89a913a60b1c00685890006271c01b89cd0cd617342f881590cc6216435286a1100a202c3b387e10536177c0498757016a06444cd405d8012009435a894f0166023c04d831100be002401286b5011e003400189c70cd6030c1e0805c8187002401286b5135224dc02f8017001a023c2c4836f0006271c01b89cd13a619ac2e685f10cc61a9435085d70b9e069c0808613052e262c3b587e1153d02ce004808f001a19ac196889e81271a842f085df1652077c23f405f8012023c006858906de017c2c880990612) (q (ReplayFast.packedGroup 6 0x1eec27f87bb11ce030428d8b42820f13fc15f85410092239c0c58ab702de2aea076c7bb0a82239c0768b13022e05cc02a410584fa285432c87110c9e0a2a081c0f70dd233ba080c5f50be2246a015c29505ba00aa07fc613063103f616288fe80bb0b6c4de89a700ba16dc26e40c583b23462009c0150026031207dc3df07560e2207bc009010503c627c858e81cf08bc31440c78b9e175c309885a810724d404187091245020e04180c701cd03b63dd81ad0a8103ae40185b1155228dc13340e988fa13fc5a140838012020a073c009126503062a0836904e20302072c5370491031e49686e91269030e07181ba810709ac04140c1857e30ec3dd400182c2178c12681e10002039205fc1d719cd011e3538046817b14f419240bb8a1215aa05bc5090ac9004e2848012802b142400a40b38a1210a2012c5510049011e354804680cb17b403240ab85a2031a052c4fd08c1027e07182b4813708f4431409985d20baa00fc01f0179025616c81aa8047008c1db409386861a7a047c4a10d7d022e27e87248113193421340858652273a041c3f9126901fe30489bc80e724a44d3407180e625da037cd0b13a501ae6988962808331ac4e5403b9076262201ac6d9138900be3d48998805b277c4a6402b96d2246a006c34900050026015802f00120dcc2034009801a00bc001802b0cd60024012802d12ee274c4e2894d134e272c24c85ab008218c43b0803b006a05ac49a891b0bde168201dc94d16c607544b1854b102a1b0c188803a80830104006802f005a27144bb89cb0b56002401289a7093200ac2a3866b129a274c5b18003006a24d43138287082e1cbc3df850e80830034017802d138a272c2d58009004a269c24c866b000600ac0ea872f0f7e017420b8626805f19ac32186c900de2a8c01780f70cd605541a6822f176d00be321866b0d9215cc425402d8056101c017802d001a00ac01a80410dbe24da020c009004a00140018d3718f634d441884990b56316c1438c56805f00b4006802b001200944db896f06ce25144dc8af10ade00d44968287005d00d633587b106ce201c0068a65039a0c940a28760805f17ac2d5899f093200144a280030f8a019411d88051302037c017402d801a000c0158009004a00b40028035137e26e44a2899f136e256c2d585eb051e126410c80650f7220144c080c116be00be62d88f7005e24b201ac02d005633fc0158005001a000c0048025006a010469b8c7b0dbe20c414784990ae216ac0bc826f0f8a24043ab8805005e316c49b4035805600340048025038201ac57883551a6e15c401a406b838200ac002800d000615bc69b8c7b1a6a1b7c41880350b560a3c0bc885913360d74137890104521d5c0198936806b00140018d3718f634d436f88310b560a3c0bc8859133609bc480849f0eae00cc092402d880e00ae006866b0012009401a809f000600b42e3875d00d600ac4bb895112e224ec4b5828f0b5617ac24c87c500ca1dcc3ef880512ce1224139846b12122f3c0ec820c805719ac0068035013e00b42e3806b0eba000c004802500e201fc4b289a9129e271c1ab8499059a16ac015856d091209cc48e407f8dc201c6335800d006a027c01685c700d61d740018009004a25344d38963138a12641ab85ab005615740f7402d805a00d4035ca231395011e2d685af056500b61aa80350cd600340048025008e115c04f800300561224035894d03aa269c4bb8963138a12642d587c503de1dcc58b802d11fd01ae01a8355008e115c04f806b0d562592035c035013e30e4335800d006a0d540238457013e00ac004802509321224001807f051e01ac4b885ab0f8a1dcc402831f09fe01c42358a19121101c630a8a4280d70a3c2448003059a1b844e385ab0ada2b0448e8901005b185402484ff155900ae00480250056149c016807f124a01ac4ab8951093201c2035c92518721264035897100e30b34044808280d70a3c001806513161b844b340658b5612643cc84e307ba01c2016c00310aa07544d3898912ee258c4e989c5093217b41ee83150b561f14395872d010a1f7c3ea88150f0215dc2bc824d142e1b0c17e83ad0c7a045419f402b8012009401680ef0006162c0358065011621540ea89a7131225dc4b189d3138a12642f683150b56124c17c87c50e561cb40ef81dd01c603843c787d50f02285c17d82fd022a00ac3a2833f02f6086c1bc402b8eb610240ca802a811701940018925011625444b8896712d60a3c0cc408b924a0224041849918cd02262d586e1138d020e0018c6701021b844c5408189c60f741a5406b80ca000c004802500d62494166895112e2259c4b5828f0b560f7424c84e300e31f140fd406b93b6239c0048025005a000c42a81d5134e26244bb896313a6271424c83dd0bda0c5416485ab0f8a1cac39687df0faa1e045408a1705fa0abc0ee811509ea06e42698aaf133100b60168c51129a04c44bb402d80d6000c016806582ee253a016c065005a235c4e2406b893230e44d3402d86ca01944e28849005a25744d086b30aee0a3c067406586ca16ac0328803029607544d38ac111fd01964fd8aa90e56152c1298243051e0ac440b895280bf25344d3896302f223fa023c0350cd6003404085810902341c023859f0b4a017c035818d0a0a2df403284c1174a2f241ce406b8cd6) (ReplayFast.packedGroup 6 0x3c29580f7148a14dc3ff831112422c9203fc6b30dd201fa00bc0f70002005c4e1894b050e27644e485ab001e0b6c41c80310382001429b86b312c2219c4024017803200c4374800101ee0b6c4c88495000a26dc4a28845132230344cf85fd002d01c6038800e80ef265c277898680e30ba4154405d89c6261a024c28f092a046c06c80b10145011e4a5893313920a1c5b640178d66200c554871b100a295c039801713f61e4c3b387d7050e1f141f585ad008e06dc31b829705360fec2e283170956103404387410f4a15dc0d9403d892a2d12018c26b001d006641c800f801222ac04e800f05b604e42908acd0c9201d436380190cea08bc01840358c6a0ecc3bd8016801f025416d800f006a266424a89c512ee215404e80f7129a0004143800901b6273c4ec89cb12c6012402e85ab0e561cb41ab83130faa1d943c082990f5a0bec0d480b5032a13243ad8076806b003c01a800900e200f426c857e806b027447382db001e002406d89210092276435988050fae2a9c4018aa913f6070401a8803155220143e284e50152251c4e082631482033a054c5ab18d9028629c886712a902760898095801222aa043ca57092e295c24a84ad0756300c22a8086811f11640e94087892a295c3c984af013a2fd203ac6490d8e29140aa86290c4e08bc514806880e712542988c40806318b405982390645009e21a843715ed005e24a83b317a5003e330833b02662b3416d80091156155c200834d029a003c27c85a3015216042c18017186a02cc2c4862e801f04cc19d8661001222ac200834d029a04ec2ab86c70c62248400080f705b60c44566882900622f64007802712ee27144b189a711fe272c1ab86b905ad009e1b285ff1242000403986b30fae1d9c4018aa7052e27ec123802713f216ac3758ad302be06bc4b3895112d6021c05f40738ee6201415e8bcf048d00d64b089a51392252c01a86b91482100c285405d819628240d840498d72129201dc3db0aee2ce201accdd12c100be4c189a109ba2702013c7fb12c100966218078802302f44fb40018012009c2a088e7057e017400080111942007e16d8049031613fc5a580ed1576054c05d858309062d0a008c05d004e150447380a51942000600088e7003e193c097400180e6157c0178025092a007c4738541004e004402e803b137a273c0008935050e272c03a89630d72092401a89a70a8e27540ce83e1014101d629b88e680e720ac473403b807615f429284830c9d017602e801f11ce272c29b82db003e258c35c805d0022239c1cd802f00e626f4294898909d212540008935050e2bbc4e28c7f04f604ba039c01111ce009c2a0803b068a006202ec02711ce007c4e988b703160b6c0018989139e000449a82870022150415f89cb134e17cc24c803f00aa33945df86d70daa116c211841d17ca169c29384d309f600bc1e68aef1a2e271202ac38f0726325413b827100d2088428d81550cea0b5201fc9a713960b6c0018367007e01541c783930a36198c614815b07ee16ac4e2805d03ee175a02ec03f06ce146c1c78c2900b30fdc2e74055807e0d9c31384170eba017201fc213141500ee60086d104ee1ed2008c02700120042013c0010f7603f449a4011803e00fc4c489cf002200d42a088e705b6269c02a89d30cf6328401d802713960914017402789f6009a02ac8e7003e0164097403f803e0afc4738541002200fc4de82db000224d414389cf006a015441c843100b200bc0c2838f092a272c6728367089e258c4d3854713aa1ae40504055857e239c2a08011194200fe024818b09fe00ec13587dd01d9007e00f800080230004008801f858e03da008c8e70022194c016401191ce007c6728541057e004413e865508090046473801f19ca000449a82c511fe150415f8ca103160e4c04782710022146c0c085a5088a123200fc63100021504473844f0c820b6c07b82c7050e0b1447f802d0006274c650858101d2262401d879b005e125429786750db60d541b3896306361b0c40d88150e76293c17e82fb02360464102803f1686134c4d38af3095a02e439683a70336007c1038050807f116c317403b84ee08f4600402d8cba0d1c0974001800200244a540018002239c0968ac7129a19e40814001929a00244fa826d11ce00fc4a7894d001227d4016803500aa00ec3dd82bf03162f541c7802f06ce13bc4908001127100fe4a6800913ea1aec096402d929a00d448f802d1296252401f8945012a1eec473818b0182146c1fe8481053a169201fc94900aa00ec473858b020e0b6c387802f00e60aec2948822805b00b402a86790c2d00b64a68035007e27d464388e70666248449c8055005a000603a89490b56015401d894d0c0601cc4a480550076253448f82df0a8207ac1ee81050f8a20243f884f50fbe1994000410591ce20e434340758d72098201fc035129216ac02a803b129a180c3dd88e70a820afc13e810b020a193c1a2846f090e2ccc03a89450cc600fc27986bd07ba01ca085c54111ce09f44a6891f0f76041c4a28095031608041fe4107929e1b7c4a640ed821a0b842d14055929a1eec2a0804911ce0afc076827d0c2a01540c78ab9040622bc599825f033e2a7420286530e7103b64a687bb01da040e081894481db1504473894d02160afc07681070906088c64389f48217))) (q (q (ReplayFast.packedGroup 6 0xbb44c4800509ae0d54520850b0b620e9c0584035802e01544a6807f126a065c3dc877306360a2416d89cb0032269c24c8855001200845c8803511fe037c0578a1f01c20b0c0c9835f12360774078847f15c6262201ac64d129a272c0c5802f123628641aa83e70ba2175c1e4861c805f09dc0c78c010b12039a010c94d05b6126410f898907ba2b8c47f818b09f60cf40338bd88033005c4e58009004201544e289d90012005c4e78935005e258c4a685ab05b6269c24c828701261f7c065807f0c66028c1d2837b12360d9c1b9801911fe036407686630b12177c0ac83e10345006627d844d06220062017c07f0c6616ac16d88550512065c18d87b90fbe269c24c80a1013a028c04d81b710360e9405f876f008e0a642938141015a0dc425d84f909f6262401780070acd00be4d388ff06ca0372015c09f0bc9005e004805500ba0244039805f00c617c401a82db00a6126400b802b007200bc043806b00ae00dc04186b300de0f2406385d70c52123c33b801b0a3602e427380708173062c1f3879a81070764402880301f2024c4fd866501860ae200bc00905b60174029849900aa01cc01a806300be17c404881eb0002021c01785b500d6015c00f80f100e201bc03686b3002e20142d9809280d717c427180b901d61aca02ec05500121b74041804100ba23f403589190bf2033c40189fb129603844d240cf801223f416f808b87321aca035c00901061b7447e82df005e0b6c072894b134a0a1c06f849908f2261c07889970a5e08d460b86f3099a1eac2ec809480bb002436e88510082020c02a89a5019e00ac48c802f1296022c0cb806b06ce03b433185890da602ac195805d031606041188b910792038a076c74f01b5022e0ec800901060a1c2fc802f0dba26943b987df100a28640c986b306aa131419584e30bca261c331808b01b620fc66b833c819f002416d86dd134a126402a88510082020c000894b005e0a1c076801f0252261c35988051016200c0cb87e1155201ac5208ad506ce033c2b78d0f03f1007e17680f1003d03b607289a50656138c07f898681cb134c47e808509ee163c4c340818bee020205cc5f70171038e1f385d681c30a1c06240bb8bee13bc35940a19742028202ac009014900160028054807f001401f401f800a007a032c0050175000e00180648103000c04040db800a088206cc0030fc902660028098819f000c06740c18006152a05fc003086502e60018798816f000c20140b5800a0692059c00315dd02c6001890e80df0014037406b800a01aa020c0050081006e002801a8153001444f40a5800a3282051c00314d502860018726813b000c396409b80061ab204ac0030e55024e00187c48123001442c4087800a253a03fc00513a501d6002897880e7001449b4071800a2402036c0051335018e00289d080bf00144e64057800a262a029c0051351012e00289c6808f000c3614039800a2472018c00512c900be002802f138e002436e89c2805f001401780091941006625c84bf0a4e02b400c402f800a002444f804700620024010802f007220145e786dd134a0e6427180a5130d011e0018031001203dc01785ab0bd60b6c36e8919134a06d424c894b050e0fd201cc03100120b6c01c849918e500e600186dd008d00c6004802101ee00bc01a8031000600142d585eb05b626a424c87990f8a262c4028bcf09ce02944804031800a03dc01a89d105b624741418031093226a201ac005050e253a018c003000a16ac3e2894f03b2048a017c00500120102016c75d05021ca42c4400d83120032010c009005a27144ec8003000a274c4cc82db092a272c2d589cf0c6624d445b86e5129a0a1c2d08c0b0e5e1c9c535891b13121c1c5108a73004207b417882ed003d00b60028009005a00e44cd402d801200b44e180050dba271a016c0010006002416d849501ee00b436e89c9008e20141958bce805b000c00282db092a27342d5894f050e1cac401806f179d0066001829913da1b0a007c00305dd0036198802e8007000c002c00f04d600340078005068601b4097400d801e0014280800c800b0064016800f000a00c403680f304921872018c537001d00160028999126a26f4016891b129a215400789c505b614a424a85371396269c2a389630d7204f2002c009000900b6004800f001a00c463f802d025e193c199843d098500c6006894d138a272c2d589d9134e21544e7800f00960b6c01888390a6e12644de854713aa26644b181d5006a14a435c826f01f6017c2a587c504760f8400587d50f561f7c07180e1126a057c03981da809700344e589a7139e003c4c48839133200c44de854708e500be0f38390802f125435986f3100a14c42968767084a1a041128056801b00140898005002e003c545809305b6006405b814f00e2140c0e0832100960d0c031851f057e05245328a3d0c62149c324800d0fd2024430c880510061f5c55480750d52333c0d3805308ba170401789b680eb295c281832101421f1425684e5074a117437385710fd9005e0078005012628f41738017013601a200bc00f000a2a2c17389e4800b005c002800f01e6039430e4005801e005c63f8527158e14ac07b8005129626ec4d28997027e283c47e800f0a5603cc03a85890ffe07dc0c74005802e003c5638005000201fc40287670002) (ReplayFast.packedGroup 6 0x16f2005c00305b612644a684f905fe021404a806911fe0b3c06f801106ce0072000c003000a006c16d89cb005e002c0188017006626644c484950a5e17cc4d384d707ba01cc000807700ca0c4405683a501ea003c3ce868307dd002e004801b000a000c017894d05b6272c4e289d90c6616ac05289a70932002c4c486170071002e001800505b6269c24c802f001600dc4cc82f10a5e006401d803c8033006c0018005139616ac31981d50182006440a8311008d00e612283dd1332016447f8365009a037c57188270f7207443eb8ac903fd00de17f807c806700bc03c4021801203c41e484f90042024c41f8b91007e12ea00dc0090006273a008c003129a258c0ea88c700b6026a006c00310a9001603f80038082002403180330082006c038800d00da13c402f809100060014045804f0072021c01b80bd0cc602ac029400d80220032020c00d000a000c027804080230014001804f06ce023c00480d506ce022c01d804b002216240b18544809700ec41f823100f5001600280090152006c00180158116029c1b3803b164e007404c4005802a0024002806300671bac03a400585b6000c01d80150096006c02f85ab06ce0154043803300a612640408057003a2c9c5c88004802b0054020c6dd0036000c00486e5014a010448c885106ce00944a5875d0732269433180aa802b00540068003003600ec017803d8116029c01e402586c6084c0474015801a000c01d802f012e020c012805d05b6022c00a81630119020e04180988037006c0064001837e0002008c011000100960128000813307340004097837a000204ac0990001024e3db8000811f313c000408d847e0002044c0890001022e5328000810b0ce4000407d80fa0002041c3350001002e005800080f70f3c0004079894e000203bca91000101ce152800080df3164000406b8e8e0002033c9fd0001019641b800080bb2c84000404f95960002022c341000100fe0698000807b0a9c000403b865a0002018c1c7000100be173800080530ba4000401b800204d4001401380020ba419682db14ca0d9c627822d01aa0ab41c580cd02fe004a00cc001014202540d387ab19a20ab2001c003001b002405440038006003401f8003001a002436e805c8007003400180330dba002403d400380ca0024001801b014a00040c581c7001600dc2eb802f1976006412e851b07ed006e000806505b600240058003001a0afc0e3803100aa00f4046858b01de07ac02086dd132e252c4c389a50a5e0f74022879d0f721f7c38d83d3007600a415782410bca198c06d82a5003620dc59f8c58808b00040e3804f01e900c600085e707b1000e000800b05b60114018804b010e015c14780530006017a022c00100160024032804505b50196006800900ca00cc36e807a80cb002402c80a480bb252c168891880b3070c000404f816a20fa01fc03905a2021a019c08705a601c2010c001066e173c2eb87b71722130425c80790aa60a84151841f004100ae00082e909f60722010c59d0b910036006802100a60024018807109ce0b6c24c806300be17c404380df051e1acc402880300b2024a010c009001a017c01880a900c6024416d803300ae021c01f8052801b002437286dd000200240158021009e0b6c4e4896110a2265c04288fd092a252c4d2800d0bce17e41ec8918801b037c359800d100601664fd8aa90191013e36e800100120154019818b05d2008401582db1392265c4c38077017620144018a57155207b44d280ad07a606fc06b81088043002401086e4808b1b744e189c912c2265c4a5898700ee14bc24a828f016500ce01980008057002401586e4807f0a3c035402b80020154004802100821b74558803f006a261c47e84f70d66200c4fd8035002e00aa01fc055004200041e487b7051900ae4e48961129623f448c828f018a2692010c0010012276436e802b006600840454035800213ec06882e90316043c0e1804e80570b6c4e189c912c2252c4c3828f00062692010c001006600244ec88050fae2a9c4e189c912c2252c47e85ab001a269200fcbc70b9e10ec00cccbb03e20f3200bc3cb0001003614784e701be1acc402880b1006024c3f089fb1552127450f88c704960d7c0ee847f0bbe023c2674005800213e404b4001801202a4000801700aa00144a6836705b6272c00c89a7093224d403f8009003a00844cc852f0056062c00f80350a360a0400683910c3a0cc4614883f00b100d633b874e801b13fc0c582db0a360a0407485a31686003422180648057266414389a711fe0bc460b80df0f5627ec55480c90129007e00b8935129a0a1c1b38009139e062c176844d003e0cc44c4883f0be600fa010c00506ce005c02a801d126a253414382f705b6272c00c89a7093216d400489cf06e6128c5c8833d0042087c47f83650f721f044c480df016e016c2f983dd01da0b0c15b85890cea1b4c0ac81830b4a0d84237848d0f0e2f142158795008900761978b40800b005c03f893512c6065c3ef87b90ee61d5418d82891396006402a89a705b600244e78855129a00d44cc852f0efa001448d810103b22864463835506ba0d7c01586630cca19fc36d83ad03e615bc38684b3003900ae594802a800b005c4b18935051201fc18d89a705b614bc3be88ff031625340cb87b90ee6126442a8009003e)) (q (ReplayFast.packedGroup 3 0x16d448d810105b60fb4007899900aa004c47f82f1000a00ec1b38025003a00b2002c005001a000c00d894d01be0b3c297849903b2258c00888c70b6616c43b987770ef2295c02487c30e922bdc20c80431482008c0038051004e10bc1348684802700a40c5808d0026011403783c705c610f441f84b6802700243378072801f002401080a48017000c4e5894d0002246c0ec82db138a16ac4d3849900aa002c00788ff059e037c00a8010801f006c0048003000a0b6c4e58001138a16ac4d380550016266429784990c660404009802903aa03040508815034e011c18880728017000c16d8499129a246c0ec800b006a) (ReplayFast.packedGroup 1 0x24054800900060b6c4e5894d0002246c00589a7093200144c4861d00c2022447f802900ce0154015818b011a01ac325801e800b006c0018009134e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466246 : (runProg 6 (evenMask 217) (s2466246,get4 s2466246 0) p2466246).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h58 h64 h117 h123 h127
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u127 (R u123 (R u121 Z3026 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3036 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3037 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3038 121) 123) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466246 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3854,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1002,Z1837,Z2660⟩,⟨⟨(R u71 Z312 71),Z3957,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1212,Z2045,(R u64 Z2870 64)⟩,⟨⟨Z568,Z4030,Z568,Z568⟩,Z1457,(R (R Z2270 u107 107) u124 124),Z3331⟩,⟨⟨Z772,Z4105,Z772,Z772⟩,Z1619,(R u127 Z2416 127),Z3593⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3897,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1071 6),(R u117 Z1886 117),(R u117 Z2730 117)⟩,⟨⟨(R u1 Z379 1),Z3975,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1309,(R u57 Z2083 57),(R u57 Z2923 57)⟩,⟨⟨Z609,Z4049,Z609,Z609⟩,Z1492,(R Z2326 u125 125),Z3384⟩,⟨⟨(R u65 Z824 65),(R Z4125 u107 107),(R u65 Z824 65),(R u65 Z824 65)⟩,(R u65 Z1679 65),Z2483,Z3658⟩⟩,⟨⟨⟨Z161,Z3921,Z161,Z161⟩,Z1110,(R u70 Z1944 70),(R u117 Z2780 117)⟩,⟨⟨Z443,Z3993,Z443,Z443⟩,Z1376,(R (R Z2168 u105 105) u122 122),(R u64 Z3174 64)⟩,⟨⟨(R u6 Z651 6),(R (R Z4067 u91 91) u107 107),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1519,Z2351,Z3445⟩,⟨⟨Z880,(R Z4147 u115 115),Z880,Z880⟩,Z1725,(R Z2563 u58 58),Z3724⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3941,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1155 71),(R u71 Z1994 71),Z2805⟩,⟨⟨Z490,Z4011,Z490,Z490⟩,Z1393,Z2230,(R u64 Z3277 64)⟩,⟨⟨(R u7 Z704 7),Z4086,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1558 u63 63),Z2374,Z3545⟩,⟨Z919,Z1763,(R Z2616 u59 59),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1027 u5 5) u53 53),Z1842,Z2664⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3961,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u57 Z1223 57),Z2054,Z2889⟩,⟨⟨Z576,Z4035,Z576,Z576⟩,(R (R Z1477 u89 89) u125 125),Z2276,Z3339⟩,⟨⟨Z781,(R Z4110 u124 124),Z781,Z781⟩,Z1630,(R Z2430 u107 107),Z3609⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3901,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1077 6),(R Z1900 u69 69),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨(R u65 Z405 65),Z3981,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1319 u89 89) u122 122),Z2132,(R u57 Z2927 57)⟩,⟨⟨Z616,(R Z4053 u107 107),Z616,Z616⟩,Z1500,Z2330,Z3390⟩,⟨⟨Z847,(R Z4130 u107 107),Z847,Z847⟩,Z1696,(R Z2487 u128 128),Z3696⟩⟩,⟨⟨⟨Z187,Z3925,Z187,Z187⟩,(R u7 Z1124 7),(R u70 Z1950 70),(R u117 Z2784 117)⟩,⟨⟨Z454,Z3997,Z454,Z454⟩,Z1380,(R Z2191 u59 59),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R u70 Z668 70),(R (R Z4071 u91 91) u115 115),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1525,Z2359,Z3477⟩,⟨⟨Z889,(R Z4154 u115 115),Z889,Z889⟩,Z1733,Z2580,Z3746⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3945,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1170,(R u71 Z2002 71),(R (R Z2830 u53 53) u63 63)⟩,⟨⟨(R (R Z524 u91 91) u107 107),(R Z4017 u91 91),(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,Z1413,Z2234,(R u64 Z3281 64)⟩,⟨⟨(R u71 Z723 71),Z4091,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u127 Z1569 127),Z2379,Z3566⟩,⟨(R (R Z950 u91 91) u115 115),(R (R Z1797 u107 107) u115 115),Z2648,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3866,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u117 Z1043 117),Z1849,Z2686⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3965,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 Z1231 57),Z2063,Z2901⟩,⟨⟨Z580,Z4039,Z580,Z580⟩,Z1481,Z2299,Z3353⟩,⟨⟨Z789,Z4115,Z789,Z789⟩,(R Z1637 u128 128),Z2462,Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3908,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1093 70),(R u6 Z1920 6),Z2753⟩,⟨⟨Z425,(R Z3985 u91 91),Z425,Z425⟩,Z1336,(R Z2141 u58 58),(R u64 Z3071 64)⟩,⟨⟨Z625,(R Z4057 u115 115),Z625,Z625⟩,Z1510,Z2336,Z3412⟩,⟨⟨Z856,Z4136,Z856,Z856⟩,Z1707,(R u57 Z2502 57),Z3712⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3931,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1139 71),(R u7 Z1965 7),(R u117 Z2788 117)⟩,⟨⟨Z463,Z4001,Z463,Z463⟩,Z1384,(R Z2196 u59 59),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u70 Z676 70),Z4077,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1532,Z2363,Z3501⟩,⟨⟨Z898,Z4163,Z898,Z898⟩,Z1743,(R (R Z2589 u113 113) u122 122),Z3760⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3949 u91 91),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1194,Z2017,(R u127 Z2840 127)⟩,⟨⟨Z549,Z4021,Z549,Z549⟩,(R (R Z1424 u91 91) u124 124),Z2239,Z3317⟩,⟨⟨(R u71 Z730 71),Z4095,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1581 u91 91),Z2383,Z3572⟩,⟨Z975,Z1823,Z2652,Z3829⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3875,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1057,Z1854,(R (R Z2695 u115 115) u124 124)⟩,⟨⟨Z368,Z3971,Z368,Z368⟩,(R Z1292 u58 58),(R u57 Z2076 57),Z2908⟩,⟨⟨Z596,Z4044,Z596,Z596⟩,Z1487,Z2311,Z3375⟩,⟨⟨(R u1 Z806 1),(R Z4120 u124 124),(R u1 Z806 1),(R u1 Z806 1)⟩,(R u1 Z1644 1),Z2474,Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3916,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1100 70),(R u70 Z1935 70),Z2767⟩,⟨⟨Z434,Z3989,Z434,Z434⟩,(R Z1346 u59 59),(R (R Z2164 u105 105) u122 122),(R u57 Z3124 57)⟩,⟨⟨(R Z632 u69 69),(R Z4063 u91 91),(R Z632 u69 69),(R Z632 u69 69)⟩,Z1514,Z2341,Z3432⟩,⟨⟨Z866,(R Z4141 u115 115),Z866,Z866⟩,Z1718,Z2548,Z3718⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3935,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1148 71),(R u7 Z1978 7),Z2793⟩,⟨⟨Z477,Z4007,Z477,Z477⟩,Z1388,Z2226,(R u127 Z3257 127)⟩,⟨⟨Z686,Z4081,Z686,Z686⟩,Z1539,Z2368,Z3515⟩,⟨Z907,Z1748,Z2597,Z3780⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3953,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1202,Z2038,Z2859⟩,⟨⟨Z554,Z4025,Z554,Z554⟩,Z1443,Z2260,Z3321⟩,⟨⟨Z760,Z4100,Z760,Z760⟩,Z1608,Z2395,Z3578⟩,⟨Z992,Z1830,Z2656,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3858,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1003,Z1838,Z2661⟩,⟨⟨(R u71 Z313 71),Z3958,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1213,Z2048,(R u64 Z2873 64)⟩,⟨⟨Z569,Z4032,Z569,Z569⟩,Z1462,(R (R Z2272 u107 107) u124 124),Z3333⟩,⟨⟨Z775,Z4106,Z775,Z775⟩,Z1621,(R u127 Z2418 127),Z3596⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3898,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1073 6),(R u117 Z1890 117),(R u117 Z2736 117)⟩,⟨⟨Z391,Z3976,Z391,Z391⟩,Z1312,Z2117,(R u57 Z2924 57)⟩,⟨⟨Z610,Z4050,Z610,Z610⟩,Z1493,(R (R Z2327 u105 105) u125 125),Z3385⟩,⟨⟨(R u65 Z830 65),(R (R Z4126 u107 107) u115 115),(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R Z1687 u105 105) u113 113),(R Z2484 u128 128),Z3663⟩⟩,⟨⟨⟨Z162,Z3922,Z162,Z162⟩,(R u7 Z1116 7),(R u70 Z1946 70),(R u117 Z2781 117)⟩,⟨⟨Z448,Z3994,Z448,Z448⟩,Z1377,(R Z2169 u122 122),(R Z3183 u58 58)⟩,⟨⟨(R u70 Z661 70),(R Z4068 u91 91),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1520,Z2356,Z3446⟩,⟨⟨Z882,Z4149,Z882,Z882⟩,Z1727,(R Z2565 u58 58),Z3733⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3942,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1156 71),(R u71 Z1997 71),Z2806⟩,⟨⟨Z493,Z4012,Z493,Z493⟩,Z1394,Z2231,(R u64 Z3278 64)⟩,⟨⟨(R u71 Z714 71),(R Z4087 u124 124),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1562,Z2376,Z3548⟩,⟨Z925,Z1768,(R Z2618 u59 59),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3862,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u117 Z1034 117),Z1846,Z2665⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3962,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u57 Z1225 57),Z2059,Z2891⟩,⟨⟨Z577,Z4036,Z577,Z577⟩,(R Z1478 u125 125),Z2279,Z3341⟩,⟨⟨Z784,Z4111,Z784,Z784⟩,Z1634,Z2435,Z3610⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3902,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1086 70),Z1905,(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3982,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R (R Z1320 u89 89) u122 122),Z2135,(R u57 Z2928 57)⟩,⟨⟨Z618,Z4054,Z618,Z618⟩,Z1505,Z2332,Z3403⟩,⟨⟨Z849,Z4132,Z849,Z849⟩,Z1701,(R u57 Z2490 57),Z3707⟩⟩,⟨⟨⟨Z188,Z3926,Z188,Z188⟩,(R u7 Z1127 7),(R u70 Z1951 70),(R u117 Z2785 117)⟩,⟨⟨Z457,Z3998,Z457,Z457⟩,Z1381,(R Z2193 u59 59),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R u70 Z670 70),(R Z4073 u91 91),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1526,Z2360,Z3488⟩,⟨⟨Z892,(R (R Z4155 u115 115) u124 124),Z892,Z892⟩,Z1736,Z2583,Z3756⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3946,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1186,(R u71 Z2004 71),(R u127 (R u117 Z2834 117) 127)⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z4018,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,Z1415,Z2235,(R u64 Z3282 64)⟩,⟨⟨(R u71 Z726 71),(R Z4092 u107 107),(R u71 Z726 71),(R u71 Z726 71)⟩,(R u127 Z1570 127),Z2380,Z3568⟩,⟨Z951,(R (R Z1798 u107 107) u115 115),Z2649,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u117 Z1045 117),Z1850,Z2689⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3966,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 Z1232 57),(R u57 Z2067 57),Z2904⟩,⟨⟨Z586,Z4040,Z586,Z586⟩,Z1482,Z2301,Z3355⟩,⟨⟨Z792,Z4116,Z792,Z792⟩,(R Z1638 u128 128),Z2463,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3910 u91 91),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1095 70),(R u6 Z1923 6),Z2764⟩,⟨⟨Z428,(R Z3986 u91 91),Z428,Z428⟩,Z1339,Z2154,(R (R Z3076 u58 58) u59 59)⟩,⟨⟨(R Z627 u69 69),Z4059,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1511,Z2337,Z3415⟩,⟨⟨Z858,(R Z4137 u124 124),Z858,Z858⟩,Z1710,(R u57 Z2503 57),Z3713⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3932,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1142 71),(R u7 Z1967 7),Z2790⟩,⟨⟨Z466,Z4002,Z466,Z466⟩,Z1385,Z2223,(R u127 (R u123 Z3254 123) 127)⟩,⟨⟨(R u70 Z677 70),Z4078,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1533,Z2365,Z3508⟩,⟨⟨Z902,(R Z4165 u124 124),Z902,Z902⟩,Z1744,(R Z2590 u113 113),Z3763⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3950 u91 91),(R u71 Z301 71),(R u71 Z301 71)⟩,Z1196,Z2028,(R u127 Z2841 127)⟩,⟨⟨Z550,(R Z4022 u107 107),Z550,Z550⟩,(R (R Z1425 u91 91) u124 124),Z2240,Z3318⟩,⟨⟨(R u71 Z732 71),(R Z4096 u115 115),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1587,Z2387,Z3574⟩,⟨Z976,Z1824,Z2653,Z3830⟩⟩⟩,⟨⟨⟨⟨Z35,Z3876,Z35,Z35⟩,(R u6 Z1060 6),(R (R Z1875 u5 5) u53 53),(R (R Z2697 u115 115) u124 124)⟩,⟨⟨(R u1 Z370 1),Z3972,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1293 u58 58),(R u57 Z2078 57),(R Z2909 u128 128)⟩,⟨⟨Z599,(R Z4045 u124 124),Z599,Z599⟩,Z1488,Z2317,Z3376⟩,⟨⟨(R u1 Z811 1),Z4121,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u1 Z1647 1),Z2476,Z3652⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3917,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1102 70),(R u70 Z1938 70),Z2770⟩,⟨⟨Z437,Z3990,Z437,Z437⟩,(R Z1347 u59 59),(R Z2165 u105 105),Z3158⟩,⟨⟨Z633,(R Z4064 u91 91),Z633,Z633⟩,Z1516,Z2342,Z3434⟩,⟨⟨Z868,Z4143,Z868,Z868⟩,Z1720,Z2557,Z3719⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3936,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1150 71),(R u71 Z1988 71),Z2794⟩,⟨⟨Z478,Z4008,Z478,Z478⟩,Z1389,Z2227,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R u7 Z697 7),Z4082,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1540,Z2369,Z3517⟩,⟨Z911,Z1751,Z2604,Z3783⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3954,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1204,Z2040,(R u64 Z2861 64)⟩,⟨⟨Z557,(R Z4026 u115 115),Z557,Z557⟩,Z1450,Z2262,Z3323⟩,⟨⟨Z761,Z4102,Z761,Z761⟩,Z1614,(R Z2406 u63 63),Z3579⟩,⟨Z998,Z1831,Z2657,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3859,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1004,Z1839,Z2662⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3959 u107 107),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1214,Z2049,Z2882⟩,⟨⟨Z574,(R Z4033 u91 91),Z574,Z574⟩,Z1468,(R (R Z2273 u107 107) u124 124),Z3335⟩,⟨⟨Z777,(R Z4107 u115 115),Z777,Z777⟩,Z1624,(R u127 Z2422 127),Z3598⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3899,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1074 6),(R u117 Z1892 117),(R u117 Z2742 117)⟩,⟨⟨(R u65 Z396 65),Z3979,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1317 u89 89) u122 122),Z2126,(R u57 Z2925 57)⟩,⟨⟨Z612,Z4051,Z612,Z612⟩,Z1494,(R (R Z2328 u105 105) u125 125),Z3386⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4128 u107 107),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1693,(R Z2485 u128 128),Z3665⟩⟩,⟨⟨⟨Z163,Z3923,Z163,Z163⟩,(R u7 Z1118 7),(R u70 Z1947 70),(R u117 Z2782 117)⟩,⟨⟨Z450,(R Z3995 u107 107),Z450,Z450⟩,Z1378,Z2179,Z3204⟩,⟨⟨(R u70 Z664 70),(R Z4069 u91 91),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1522,Z2357,Z3469⟩,⟨⟨Z884,(R Z4150 u124 124),Z884,Z884⟩,Z1730,(R Z2567 u58 58),Z3735⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3943,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1158,(R u71 Z1999 71),Z2812⟩,⟨⟨Z495,Z4015,Z495,Z495⟩,Z1395,Z2232,(R u64 Z3279 64)⟩,⟨⟨(R u71 Z717 71),Z4088,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1563,Z2377,Z3563⟩,⟨(R (R Z948 u91 91) u115 115),Z1773,(R Z2619 u59 59),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3863,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u117 Z1037 117),Z1847,Z2667⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3963,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u57 Z1226 57),Z2060,Z2895⟩,⟨⟨Z578,Z4037,Z578,Z578⟩,(R (R Z1479 u89 89) u125 125),Z2283,Z3351⟩,⟨⟨Z786,(R Z4113 u107 107),Z786,Z786⟩,(R Z1635 u128 128),(R u64 Z2438 64),Z3613⟩⟩,⟨⟨⟨Z88,Z3904,Z88,Z88⟩,(R u70 Z1089 70),(R u6 Z1912 6),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨Z421,Z3983,Z421,Z421⟩,(R Z1321 u122 122),(R Z2138 u58 58),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z619,Z4055,Z619,Z619⟩,Z1508,Z2334,Z3408⟩,⟨⟨Z850,Z4133,Z850,Z850⟩,Z1704,(R u57 Z2496 57),Z3708⟩⟩,⟨⟨⟨Z189,(R Z3927 u115 115),Z189,Z189⟩,(R u7 Z1129 7),Z1952,(R u117 Z2786 117)⟩,⟨⟨Z459,Z3999,Z459,Z459⟩,Z1382,(R Z2194 u59 59),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u70 Z673 70),(R (R Z4074 u91 91) u124 124),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1528,Z2361,Z3491⟩,⟨⟨Z894,(R Z4156 u115 115),Z894,Z894⟩,Z1741,Z2586,Z3757⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3947,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1187,Z2005,(R u117 Z2835 117)⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z4019,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,Z1418,Z2236,(R u64 Z3283 64)⟩,⟨⟨(R u71 Z727 71),Z4093,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u127 Z1575 127),Z2381,Z3569⟩,⟨Z955,Z1799,Z2650,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3873,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u117 Z1048 117),Z1851,Z2692⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3967 u115 115),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1269,(R u57 Z2070 57),(R Z2906 u128 128)⟩,⟨⟨Z590,Z4041,Z590,Z590⟩,Z1485,Z2304,Z3372⟩,⟨⟨(R u1 Z798 1),(R Z4117 u115 115),(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1639 u128 128),Z2466,Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3912,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1097 70),(R u6 Z1924 6),Z2765⟩,⟨⟨Z431,Z3987,Z431,Z431⟩,(R Z1344 u59 59),Z2158,(R u57 Z3111 57)⟩,⟨⟨(R Z628 u69 69),(R Z4060 u124 124),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1512,Z2339,Z3417⟩,⟨⟨Z860,Z4138,Z860,Z860⟩,Z1715,Z2541,Z3715⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3933 u124 124),(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1144 71),(R u7 Z1976 7),Z2791⟩,⟨⟨Z469,(R Z4003 u115 115),Z469,Z469⟩,Z1386,Z2224,(R u127 (R u123 Z3255 123) 127)⟩,⟨⟨(R u70 Z679 70),Z4079,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1534,Z2366,Z3509⟩,⟨Z903,Z1745,(R (R Z2591 u113 113) u122 122),Z3775⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3951,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1198,Z2034,(R u127 (R u117 Z2846 117) 127)⟩,⟨⟨Z551,Z4023,Z551,Z551⟩,(R (R Z1426 u91 91) u124 124),Z2242,Z3319⟩,⟨⟨Z735,Z4098,Z735,Z735⟩,Z1589,Z2389,Z3575⟩,⟨Z977,Z1825,Z2654,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3881,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1063 6),(R u117 Z1881 117),(R (R Z2698 u115 115) u124 124)⟩,⟨⟨(R u1 Z373 1),(R Z3973 u124 124),(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1294 u58 58),(R u57 Z2080 57),(R Z2910 u128 128)⟩,⟨⟨(R Z601 u5 5),Z4046,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1490,(R (R Z2323 u105 105) u125 125),Z3378⟩,⟨⟨Z814,(R Z4123 u107 107),Z814,Z814⟩,(R u65 Z1670 65),Z2479,Z3653⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3918,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1103 70),(R u70 Z1940 70),Z2771⟩,⟨⟨Z440,Z3991,Z440,Z440⟩,(R Z1348 u59 59),(R (R Z2166 u105 105) u122 122),(R u64 Z3172 64)⟩,⟨⟨(R u6 Z638 6),(R Z4065 u91 91),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1517,Z2346,Z3436⟩,⟨⟨Z873,(R Z4144 u124 124),Z873,Z873⟩,Z1721,Z2560,Z3721⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3939,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1152 71),(R u71 Z1991 71),Z2796⟩,⟨⟨Z481,(R Z4009 u124 124),Z481,Z481⟩,Z1390,Z2228,(R u64 Z3275 64)⟩,⟨⟨(R u7 Z701 7),Z4083,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1545,Z2371,Z3519⟩,⟨Z913,Z1754,Z2610,Z3784⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3955,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1207,Z2042,(R u64 Z2867 64)⟩,⟨⟨Z560,Z4028,Z560,Z560⟩,Z1451,Z2264,Z3327⟩,⟨⟨Z766,(R Z4103 u107 107),Z766,Z766⟩,Z1615,(R u127 Z2411 127),Z3589⟩,⟨Z1000,Z1833,Z2658,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1006,Z1841,Z2663⟩,⟨⟨Z315,(R Z3960 u107 107),Z315,Z315⟩,(R u57 Z1220 57),Z2051,Z2888⟩,⟨⟨Z575,Z4034,Z575,Z575⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2274 u107 107) u124 124),Z3337⟩,⟨⟨Z778,Z4109,Z778,Z778⟩,Z1627,(R u127 Z2424 127),Z3608⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3900,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1076 6),(R u117 Z1895 117),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨(R u65 Z399 65),Z3980,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1318 u89 89) u122 122),Z2128,(R u57 Z2926 57)⟩,⟨⟨Z613,Z4052,Z613,Z613⟩,Z1499,Z2329,Z3388⟩,⟨⟨Z845,(R (R Z4129 u107 107) u124 124),Z845,Z845⟩,Z1695,(R Z2486 u128 128),Z3689⟩⟩,⟨⟨⟨Z164,Z3924,Z164,Z164⟩,(R u7 Z1120 7),(R u70 Z1949 70),(R u117 Z2783 117)⟩,⟨⟨Z451,(R Z3996 u107 107),Z451,Z451⟩,Z1379,Z2185,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨(R u70 Z667 70),(R Z4070 u91 91),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1523,Z2358,Z3472⟩,⟨⟨Z886,Z4151,Z886,Z886⟩,Z1731,Z2579,Z3739⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3944,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1163,(R u71 Z2000 71),Z2813⟩,⟨⟨Z501,Z4016,Z501,Z501⟩,Z1412,Z2233,(R u64 Z3280 64)⟩,⟨⟨(R u71 Z720 71),Z4090,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u127 Z1564 127),Z2378,Z3564⟩,⟨(R (R Z949 u91 91) u115 115),(R (R Z1796 u107 107) u115 115),Z2647,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3864,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u117 Z1039 117),Z1848,Z2685⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3964,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 Z1229 57),Z2061,Z2897⟩,⟨⟨Z579,(R Z4038 u107 107),Z579,Z579⟩,(R (R Z1480 u89 89) u125 125),Z2297,Z3352⟩,⟨⟨Z787,Z4114,Z787,Z787⟩,(R Z1636 u128 128),Z2457,Z3615⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3906,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1091 70),(R u6 Z1918 6),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨Z424,Z3984,Z424,Z424⟩,Z1330,(R Z2140 u58 58),(R u64 Z3070 64)⟩,⟨⟨Z622,Z4056,Z622,Z622⟩,Z1509,Z2335,Z3410⟩,⟨⟨Z854,(R Z4134 u115 115),Z854,Z854⟩,Z1705,(R u57 Z2497 57),Z3710⟩⟩,⟨⟨⟨Z190,(R Z3928 u115 115),Z190,Z190⟩,(R u7 Z1130 7),Z1958,(R u117 Z2787 117)⟩,⟨⟨Z460,Z4000,Z460,Z460⟩,Z1383,(R Z2195 u59 59),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u70 Z674 70),(R Z4075 u91 91),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1531,Z2362,Z3493⟩,⟨⟨Z896,(R Z4162 u124 124),Z896,Z896⟩,Z1742,(R (R Z2588 u113 113) u122 122),Z3759⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3948,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1193,Z2011,(R u117 Z2836 117)⟩,⟨⟨Z527,Z4020,Z527,Z527⟩,(R (R Z1423 u91 91) u124 124),Z2237,(R u64 Z3284 64)⟩,⟨⟨(R u71 Z729 71),Z4094,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u127 Z1576 127),Z2382,Z3570⟩,⟨Z973,Z1820,Z2651,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3874,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1051 u69 69),Z1852,(R (R Z2694 u115 115) u124 124)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3968 u115 115),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1291 u58 58),(R u57 Z2074 57),(R Z2907 u128 128)⟩,⟨⟨Z592,(R Z4042 u115 115),Z592,Z592⟩,Z1486,Z2306,Z3373⟩,⟨⟨(R u1 Z802 1),Z4119,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1640,Z2470,Z3641⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3914,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1099 70),(R u6 Z1925 6),Z2766⟩,⟨⟨Z433,Z3988,Z433,Z433⟩,(R Z1345 u59 59),Z2161,(R u57 Z3112 57)⟩,⟨⟨(R Z631 u69 69),Z4061,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1513,Z2340,Z3427⟩,⟨⟨Z863,Z4140,Z863,Z863⟩,Z1716,Z2547,Z3716⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3934 u124 124),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1146 71),(R u7 Z1977 7),Z2792⟩,⟨⟨Z474,(R Z4004 u115 115),Z474,Z474⟩,Z1387,Z2225,(R u127 (R u123 Z3256 123) 127)⟩,⟨⟨Z682,(R Z4080 u107 107),Z682,Z682⟩,Z1535,Z2367,Z3512⟩,⟨Z905,Z1746,(R (R Z2592 u113 113) u122 122),Z3776⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3952,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1200,Z2035,(R u127 (R u117 Z2847 117) 127)⟩,⟨⟨Z552,Z4024,Z552,Z552⟩,Z1428,Z2243,Z3320⟩,⟨⟨Z739,(R Z4099 u124 124),Z739,Z739⟩,(R u64 Z1591 64),Z2393,Z3577⟩,⟨Z990,Z1828,Z2655,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3896,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1069 6),(R u117 Z1884 117),(R u117 Z2729 117)⟩,⟨⟨(R u1 Z376 1),(R Z3974 u124 124),(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1295 u58 58),(R u57 Z2081 57),(R Z2911 u128 128)⟩,⟨⟨(R Z602 u5 5),(R Z4048 u91 91),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1491,(R (R Z2325 u105 105) u125 125),Z3382⟩,⟨⟨(R u65 Z821 65),(R Z4124 u107 107),(R u65 Z821 65),(R u65 Z821 65)⟩,(R u65 Z1673 65),(R Z2482 u128 128),Z3656⟩⟩,⟨⟨⟨Z141,(R Z3920 u107 107),Z141,Z141⟩,Z1105,(R u70 Z1941 70),(R Z2776 u53 53)⟩,⟨⟨Z442,Z3992,Z442,Z442⟩,Z1375,(R (R Z2167 u105 105) u122 122),(R u64 Z3173 64)⟩,⟨⟨(R u6 Z650 6),(R Z4066 u91 91),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1518,Z2348,Z3437⟩,⟨⟨Z875,Z4145,Z875,Z875⟩,Z1722,(R Z2562 u58 58),Z3722⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3940,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1153 71),(R u71 Z1993 71),Z2797⟩,⟨⟨Z484,(R Z4010 u124 124),Z484,Z484⟩,Z1391,Z2229,(R u64 Z3276 64)⟩,⟨⟨(R u7 Z703 7),(R Z4084 u115 115),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1546,Z2372,Z3524⟩,⟨Z916,Z1760,(R Z2615 u59 59),Z3786⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3956,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1210,Z2043,(R u64 Z2868 64)⟩,⟨⟨Z566,(R Z4029 u124 124),Z566,Z566⟩,Z1453,Z2267,Z3328⟩,⟨⟨Z771,Z4104,Z771,Z771⟩,Z1618,Z2412,Z3591⟩,⟨Z1001,Z1836,Z2659,Z3841⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466246 ok2466246)
