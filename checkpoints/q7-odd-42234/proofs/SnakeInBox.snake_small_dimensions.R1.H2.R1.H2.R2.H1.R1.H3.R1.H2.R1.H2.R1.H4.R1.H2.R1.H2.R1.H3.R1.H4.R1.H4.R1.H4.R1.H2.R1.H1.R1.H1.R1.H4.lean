import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s2438095 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7047028777) (lf 155653) (lf 155653)) (node (lf 2885984291) (lf 3309861) (lf 2885984291) (lf 2885984291)) (node (lf 34638576115739) (lf 117657945423896) (lf 34638576115739) (lf 34638576115739)) (lf 132506252353743)) (node (node (lf 647215) (lf 9298240007368015970476) (lf 647215) (lf 647215)) (node (lf 31339370061863) (lf 3178833) (lf 31339370061863) (lf 31339370061863)) (node (lf 105015911309487) (lf 116561118134336) (lf 105015911309487) (lf 105015911309487)) (lf 5973401673)) (node (node (lf 47830836387863) (lf 974903) (lf 47830836387863) (lf 47830836387863)) (node (lf 1433647) (lf 3359103) (lf 1433647) (lf 1433647)) (node (lf 125908377247941) (lf 139654889193596) (lf 125908377247941) (lf 125908377247941)) (lf 123709890977949)) (node (node (lf 102814874558611) (lf 3187075) (lf 102814874558611) (lf 102814874558611)) (node (lf 1499191) (lf 12886007872) (lf 1499191) (lf 1499191)) (lf 1663051) (lf 7181475939))) (node (node (node (lf 73733) (lf 1925227) (lf 73733) (lf 73733)) (node (lf 55528357437477) (lf 3506477) (lf 55528357437477) (lf 55528357437477)) (node (lf 68723570860077) (lf 119858042454056) (lf 68723570860077) (lf 68723570860077)) (lf 6107586627)) (node (node (lf 663569) (lf 132507192090855) (lf 663569) (lf 663569)) (node (lf 128104984289447) (lf 3391835) (lf 128104984289447) (lf 128104984289447)) (node (lf 106115691421881) (lf 128656283091016) (lf 106115691421881) (lf 106115691421881)) (lf 123709622509721)) (node (node (lf 118209782145171) (lf 2072795) (lf 118209782145171) (lf 118209782145171)) (node (lf 16040452267) (lf 10200743941) (lf 16040452267) (lf 16040452267)) (lf 98531217821735768159698950) (lf 9298167940976408625308)) (node (node (lf 10805813403) (lf 3178761) (lf 10805813403) (lf 10805813403)) (node (lf 101717107859607) (lf 15704580202) (lf 101717107859607) (lf 101717107859607)) (lf 1053962173398212802) (lf 13134568224772871192612))) (node (node (node (lf 1122313) (lf 1941613) (lf 1122313) (lf 1122313)) (node (lf 8412490009117514285188) (lf 3473719) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 139101174472877) (lf 125356405981236) (lf 139101174472877) (lf 139101174472877)) (lf 120960776315076)) (node (node (lf 10403111059) (lf 8855513644349823500462) (lf 10403111059) (lf 10403111059)) (node (lf 10994736874783114616866) (lf 3408231) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 1597507) (lf 126458199326806) (lf 1597507) (lf 1597507)) (lf 52232909905947)) (node (node (lf 84628054252196339615170568) (lf 16980353213) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 132504104607913) (lf 14362001413) (lf 132504104607913) (lf 132504104607913)) (lf 1646665) (lf 123710025162959)) (node (node (lf 4228112407) (lf 3293455) (lf 4228112407) (lf 4228112407)) (node (lf 3825655849) (lf 12483436602) (lf 3825655849) (lf 3825655849)) (lf 14832771277) (lf 57731273252903))) (node (node (node (lf 9887797121271134814212) (lf 132507057873069) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 100616656707747) (lf 3490115) (lf 100616656707747) (lf 100616656707747)) (node (lf 69823216705591) (lf 131953610063926) (lf 69823216705591) (lf 69823216705591)) (lf 122610110881991)) (node (node (lf 99516339626131) (lf 1085498367919587536) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094042157) (lf 3359091) (lf 4094042157) (lf 4094042157)) (node (lf 55531042021443) (lf 138553498501216) (lf 55531042021443) (lf 55531042021443)) (lf 51133398294605)) (node (node (lf 101715631349897) (lf 1040497) (lf 101715631349897) (lf 101715631349897)) (node (lf 29140480991253) (lf 17046683653) (lf 29140480991253) (lf 29140480991253)) (lf 119311039013063) (lf 123710025212113)) (node (node (lf 87046201075363972919820304) (lf 3162395) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115288719513) (lf 15436226662) (lf 106115288719513) (lf 106115288719513)) (lf 14966989007) (lf 1908841)))) (node (node (node (node (lf 9518817198302440767492) (lf 132506789404873) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6644129827) (lf 3260711) (lf 6644129827) (lf 6644129827)) (node (lf 11584825526706189451290) (lf 126454038577176) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 132506252353737)) (node (node (lf 1695889) (lf 62129856929895) (lf 1695889) (lf 1695889)) (node (lf 57727112224777) (lf 3391829) (lf 57727112224777) (lf 57727112224777)) (node (lf 140200551833775) (lf 125357211287616) (lf 140200551833775) (lf 140200551833775)) (lf 6510288981)) (node (node (lf 47832447049751) (lf 7986798679) (lf 47832447049751) (lf 47832447049751)) (node (lf 3154468903) (lf 3473791) (lf 3154468903) (lf 3154468903)) (lf 8412670172895966150788) (lf 123709890928845)) (node (node (lf 837756402579759250) (lf 3252619) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 34638307680279) (lf 14228185172) (lf 34638307680279) (lf 34638307680279)) (lf 12175256455500821782594) (lf 6913024067))) (node (node (node (lf 1122437) (lf 59930565173291) (lf 1122437) (lf 1122437)) (node (lf 88255274378863047984037892) (lf 3260721) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 68723570810909) (lf 128654135607336) (lf 68723570810909) (lf 68723570810909)) (lf 48933972369429)) (node (node (lf 1712273) (lf 140203907735783) (lf 1712273) (lf 1712273)) (node (lf 128104447385737) (lf 3277149) (lf 128104447385737) (lf 128104447385737)) (node (lf 106115691389089) (lf 117661971955796) (lf 106115691389089) (lf 106115691389089)) (lf 119311307448473)) (node (node (lf 7896026202252887867526) (lf 2089147) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8781505959783715651750) (lf 12080021509) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 118211393167559) (lf 52232909938767)) (node (node (lf 10805813397) (lf 3293449) (lf 10805813397) (lf 10805813397)) (node (lf 101167352037526) (lf 16912539772) (lf 101167352037526) (lf 101167352037526)) (lf 7315497035) (lf 128108474179749))) (node (node (node (lf 79791760605864921497911300) (lf 59930565189709) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 30239321546787) (lf 3391803) (lf 30239321546787) (lf 30239321546787)) (node (lf 7084401006900703232156) (lf 138550545711156) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 120960574849172)) (node (node (lf 46730922074131) (lf 7584211025) (lf 46730922074131) (lf 46730922074131)) (node (lf 129204227498147) (lf 3539303) (lf 129204227498147) (lf 129204227498147)) (node (lf 6644342851) (lf 139652339056726) (lf 6644342851) (lf 6644342851)) (lf 12765570287955625000986)) (node (node (lf 84122774184073) (lf 8523735135) (lf 84122774184073) (lf 84122774184073)) (node (lf 3959857203) (lf 15033171973) (lf 3959857203) (lf 3959857203)) (lf 57729259986953) (lf 140202833862815)) (node (node (lf 10805829783) (lf 3178773) (lf 10805829783) (lf 10805829783)) (node (lf 4362543157) (lf 13422960712) (lf 4362543157) (lf 4362543157)) (lf 15906611405) (lf 108203214782563847118569510))) (node (node (node (lf 1286277) (lf 139104127639757) (lf 1286277) (lf 1286277)) (node (lf 127005875314855) (lf 3211591) (lf 127005875314855) (lf 127005875314855)) (node (lf 69823216672799) (lf 109963645616186) (lf 69823216672799) (lf 69823216672799)) (lf 122060287959238)) (node (node (lf 117108525703317) (lf 1085498367650955440) (lf 117108525703317) (lf 117108525703317)) (node (lf 90673421238059478307651620) (lf 3506547) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 55531042086981) (lf 131956697071716) (lf 55531042086981) (lf 55531042086981)) (lf 68725718605853)) (node (node (lf 7969822186296669536392) (lf 1024113) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11363446580124630417428) (lf 1187975) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 128106595147913) (lf 123710025113761)) (node (node (lf 123705863954585) (lf 3490077) (lf 123705863954585) (lf 123705863954585)) (node (lf 101716973658265) (lf 16107315312) (lf 101716973658265) (lf 101716973658265)) (lf 16040714443) (lf 7584161895)))) (node (node (node (node (lf 1204359) (lf 132506789388457) (lf 1204359) (lf 1204359)) (node (lf 11476983971) (lf 3424553) (lf 11476983971) (lf 11476983971)) (node (lf 12819325083) (lf 139648178307096) (lf 12819325083) (lf 12819325083)) (lf 8855446076609772716176)) (node (node (lf 1433759) (lf 69826438324327) (lf 1433759) (lf 1433759)) (node (lf 89464347826474012186542088) (lf 3539285) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 9371810785588751548574) (lf 138551351017536) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 5973385241)) (node (node (lf 87421443301523) (lf 974937) (lf 87421443301523) (lf 87421443301523)) (node (lf 7449468967) (lf 3309953) (lf 7449468967) (lf 7449468967)) (lf 56629748359235) (lf 139103322218653)) (node (node (lf 981886983952621714) (lf 3326211) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 65424633159703) (lf 14630838362) (lf 65424633159703) (lf 65424633159703)) (lf 129206375243971) (lf 1876069))) (node (node (node (lf 73735) (lf 13355938164705535475786) (lf 73735) (lf 73735)) (node (lf 99517413499043) (lf 3391797) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115557187741) (lf 100067638165556) (lf 106115557187741) (lf 106115557187741)) (lf 12544200349672429731908)) (node (node (lf 3422724115) (lf 140203907735727) (lf 3422724115) (lf 3422724115)) (node (lf 8560118005452542083208) (lf 3514795) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 106115557105825) (lf 126458065109076) (lf 106115557105825) (lf 106115557105825)) (lf 977398781112287384)) (node (node (lf 31338296188951) (lf 1144052859522465978) (lf 31338296188951) (lf 31338296188951)) (node (lf 106114751783085) (lf 12482723845) (lf 106114751783085) (lf 106114751783085)) (lf 127007486173379) (lf 69825364451359)) (node (node (lf 14832345237) (lf 3244301) (lf 14832345237) (lf 14832345237)) (node (lf 35737953558581) (lf 10201735192) (lf 35737953558581) (lf 35737953558581)) (lf 6241755205) (lf 1062977070777794724))) (node (node (node (lf 7379454313395251101828) (lf 68727060930661) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 56628540153895) (lf 3195197) (lf 56628540153895) (lf 56628540153895)) (node (lf 9298010295745849426076) (lf 109963377180726) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 48934106488855)) (node (node (lf 46731190542357) (lf 132507192107185) (lf 46731190542357) (lf 46731190542357)) (node (lf 1053937981860438178) (lf 3457387) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 13356277955) (lf 128657491050586) (lf 13356277955) (lf 13356277955)) (lf 14967087323)) (node (node (lf 119307817394327) (lf 17114718399) (lf 119307817394327) (lf 119307817394327)) (node (lf 3691405347) (lf 15435874309) (lf 3691405347) (lf 3691405347)) (lf 99135164195684672269221896) (lf 140202699579599)) (node (node (lf 12819095707) (lf 3211543) (lf 12819095707) (lf 12819095707)) (node (lf 35737953443865) (lf 14362484822) (lf 35737953443865) (lf 35737953443865)) (lf 5302214727) (lf 128108608413863))) (node (node (node (lf 1679517) (lf 132507057823917) (lf 1679517) (lf 1679517)) (node (lf 127005875364007) (lf 3375433) (lf 127005875364007) (lf 127005875364007)) (node (lf 106115691405487) (lf 123157785346106) (lf 106115691405487) (lf 106115691405487)) (lf 122060220711062)) (node (node (lf 7822122132367603810436) (lf 974899) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 15906218155) (lf 3187075) (lf 15906218155) (lf 15906218155)) (node (lf 117111478853827) (lf 131956831289446) (lf 117111478853827) (lf 117111478853827)) (lf 68725718556749)) (node (node (lf 50031738724379) (lf 8389533761) (lf 50031738724379) (lf 50031738724379)) (node (lf 103916265447573) (lf 11275395112) (lf 103916265447573) (lf 103916265447573)) (lf 128106595131529) (lf 123709622460577)) (node (node (lf 123708011454621) (lf 3277089) (lf 123708011454621) (lf 123708011454621)) (node (lf 833265998702641304) (lf 17046839422) (lf 833265998702641304) (lf 833265998702641304)) (lf 8781650092566125297862) (lf 57731273269289)))) (node (node (node (node (lf 1597587) (lf 1080992019110461608) (lf 1597587) (lf 1597587)) (node (lf 55528088969251) (lf 3162411) (lf 55528088969251) (lf 55528088969251)) (node (lf 68723839311931) (lf 105564391079976) (lf 68723839311931) (lf 68723839311931)) (lf 5704933395)) (node (node (lf 1187857) (lf 69826438324271) (lf 1187857) (lf 1187857)) (node (lf 101716168335525) (lf 3473751) (lf 101716168335525) (lf 101716168335525)) (node (lf 4362592317) (lf 119860189937736) (lf 4362592317) (lf 4362592317)) (lf 123709622509781)) (node (node (lf 118208171548823) (lf 729145) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819243183) (lf 1106053) (lf 12819243183) (lf 12819243183)) (lf 56630687883331) (lf 8265136760400524181660)) (node (node (lf 2214830101) (lf 3482023) (lf 2214830101) (lf 2214830101)) (node (lf 93696104730989123407757334) (lf 15301927012) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 981897982156300482) (lf 57731139018789))) (node (node (node (lf 1122439) (lf 13355938164155175485482) (lf 1122439) (lf 1122439)) (node (lf 125905692598437) (lf 3522869) (lf 125905692598437) (lf 125905692598437)) (node (lf 139100906021045) (lf 116560312827956) (lf 139100906021045) (lf 139100906021045)) (lf 121510599237829)) (node (node (lf 5570256915) (lf 140203773452495) (lf 5570256915) (lf 5570256915)) (node (lf 58827831877675) (lf 3457381) (lf 58827831877675) (lf 58827831877675)) (node (lf 869299194305118368) (lf 139652204838996) (lf 869299194305118368) (lf 869299194305118368)) (lf 52233044189211)) (node (node (lf 48932092846103) (lf 8389369917) (lf 48932092846103) (lf 48932092846103)) (node (lf 132504104607919) (lf 13422362629) (lf 132504104607919) (lf 132504104607919)) (lf 8486430125394151096454) (lf 123710025195735)) (node (node (lf 2214846487) (lf 3162383) (lf 2214846487) (lf 2214846487)) (node (lf 35737953558569) (lf 12080783412) (lf 35737953558569) (lf 35737953558569)) (lf 13758980293) (lf 57731273482311))) (node (node (node (lf 237573) (lf 110016824881924623630434348) (lf 237573) (lf 237573)) (node (lf 88859811084653856798556166) (lf 3350935) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823350956091) (lf 123157516910646) (lf 69823350956091) (lf 69823350956091)) (lf 103367511432038939215151126)) (node (node (lf 83418980732527781374738436) (lf 132507057856721) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1417261) (lf 3285391) (lf 1417261) (lf 1417261)) (node (lf 1613893) (lf 125359358771296) (lf 1613893) (lf 1613893)) (lf 1810525)) (node (node (lf 101715631349909) (lf 1040509) (lf 101715631349909) (lf 101715631349909)) (node (lf 1482805) (lf 16107044869) (lf 1482805) (lf 1482805)) (lf 114912455614661) (lf 9371954918370892693662)) (node (node (lf 14966841503) (lf 3408153) (lf 14966841503) (lf 14966841503)) (node (lf 106115288719541) (lf 15033573472) (lf 106115288719541) (lf 106115288719541)) (lf 7449862223) (lf 1071984270166769830))) (node (node (node (lf 385041) (lf 139104127590573) (lf 385041) (lf 385041)) (node (lf 8486322024707295297670) (lf 3539273) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 106115691372703) (lf 131953878499386) (lf 106115691372703) (lf 106115691372703)) (lf 5973401685)) (node (node (lf 1237015) (lf 1666396739890462770) (lf 1237015) (lf 1237015)) (node (lf 12684992677) (lf 3416479) (lf 12684992677) (lf 12684992677)) (node (lf 125908377182403) (lf 138554169589866) (lf 125908377182403) (lf 125908377182403)) (lf 105181121531399715324264476)) (node (node (lf 10404368998033204142098) (lf 794689) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103366442524820) (lf 12214919222) (lf 103366442524820) (lf 103366442524820)) (lf 8560226109437932765320) (lf 1013431976714698912)) (node (node (lf 8265006124671624773776) (lf 3522851) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 34638710399003) (lf 102264782405656) (lf 34638710399003) (lf 34638710399003)) (lf 123709085573325) (lf 7047258153))))) (node (node (node (node (node (lf 286725) (lf 132506789404901) (lf 286725) (lf 286725)) (node (lf 6644080675) (lf 3162407) (lf 6644080675) (lf 6644080675)) (node (lf 11584834534455804051498) (lf 119856968712216) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 123709085556937)) (node (node (lf 9961593105864873607174) (lf 9298226494919463764140) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 31338833174537) (lf 3211601) (lf 31338833174537) (lf 31338833174537)) (node (lf 105015911309471) (lf 117660629778496) (lf 105015911309471) (lf 105015911309471)) (lf 48934106505241)) (node (node (lf 47832447000599) (lf 8523800679) (lf 47832447000599) (lf 47832447000599)) (node (lf 3288719399) (lf 3383707) (lf 3288719399) (lf 3288719399)) (lf 7822338331541218279556) (lf 121510733455565)) (node (node (lf 120407060603027) (lf 3195139) (lf 120407060603027) (lf 120407060603027)) (node (lf 31339772796951) (lf 13422362631) (lf 31339772796951) (lf 31339772796951)) (lf 58829979623499) (lf 6778806339))) (node (node (node (lf 172037) (lf 61030211084363) (lf 172037) (lf 172037)) (node (lf 55528894308389) (lf 3178801) (lf 55528894308389) (lf 55528894308389)) (node (lf 68723570860061) (lf 123156577386536) (lf 68723570860061) (lf 68723570860061)) (lf 6107586579)) (node (node (lf 1187977) (lf 140203907735787) (lf 1187977) (lf 1187977)) (node (lf 101716168335497) (lf 3440987) (lf 101716168335497) (lf 101716168335497)) (node (lf 106115691421873) (lf 131954818023496) (lf 106115691421873) (lf 106115691421873)) (lf 119311441666201)) (node (node (lf 118209782210711) (lf 2072763) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819226791) (lf 10201636888) (lf 12819226791) (lf 12819226791)) (lf 113812943986883) (lf 1826911)) (node (node (lf 10537361557) (lf 3211529) (lf 10537361557) (lf 10537361557)) (node (lf 105015642742935) (lf 16107044871) (lf 105015642742935) (lf 105015642742935)) (lf 1679437) (lf 13134568226422339960868))) (node (node (node (lf 40134926082057) (lf 62129722712165) (lf 40134926082057) (lf 40134926082057)) (node (lf 8412526040113556504708) (lf 3506487) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 139101174472861) (lf 126455917625396) (lf 139101174472861) (lf 139101174472861)) (lf 990910679573102740)) (node (node (lf 84672462880915) (lf 9372026984762365821102) (lf 84672462880915) (lf 84672462880915)) (node (lf 96218878664867) (lf 3424615) (lf 96218878664867) (lf 96218878664867)) (node (lf 4765294659) (lf 128657222615126) (lf 4765294659) (lf 4765294659)) (lf 52232909840411)) (node (node (lf 84628054252200188107210760) (lf 139104127525053) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 7084346957107568115856) (lf 14362386518) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 48933166964805) (lf 140202833862871)) (node (node (lf 6375596055) (lf 3326223) (lf 6375596055) (lf 6375596055)) (node (lf 3825655833) (lf 12885426193) (lf 3825655833) (lf 3825655833)) (lf 15906513101) (lf 108203214782563847118798918))) (node (node (node (lf 1286289) (lf 139104127639781) (lf 1286289) (lf 1286289)) (node (lf 127004935774371) (lf 3178821) (lf 127004935774371) (lf 127004935774371)) (node (lf 69823216705583) (lf 138550679928886) (lf 69823216705583) (lf 69823216705583)) (lf 122610110881943)) (node (node (lf 117108525670547) (lf 1085498367919587504) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094009381) (lf 3391859) (lf 4094009381) (lf 4094009381)) (node (lf 46734412161093) (lf 139653010145376) (lf 46734412161093) (lf 46734412161093)) (lf 68725718605909)) (node (node (lf 6789122479188201341064) (lf 1040481) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 31339638464533) (lf 17046741118) (lf 31339638464533) (lf 31339638464533)) (lf 128107132035271) (lf 123710025212065)) (node (node (lf 106113677910173) (lf 3195163) (lf 106113677910173) (lf 106113677910173)) (node (lf 101717107875993) (lf 15704342545) (lf 101717107875993) (lf 101717107875993)) (lf 16040730831) (lf 7047274597)))) (node (node (node (node (lf 1204357) (lf 132506789404841) (lf 1204357) (lf 1204357)) (node (lf 87650737709102135901454371) (lf 3309863) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 11584834533905444192282) (lf 128653061865496) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 8265082710607389065360)) (node (node (lf 1302663) (lf 69826572574827) (lf 1302663) (lf 1302663)) (node (lf 89462576903014139050622984) (lf 3424597) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 140200551833759) (lf 126456722931776) (lf 140200551833759) (lf 140200551833759)) (lf 53332287332377)) (node (node (lf 84022336846697872777953286) (lf 7986798647) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228243499) (lf 3178881) (lf 4228243499) (lf 4228243499)) (lf 8412670172896167501956) (lf 139103322218709)) (node (node (lf 981871590655615122) (lf 3260675) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 30239992635415) (lf 14362001415) (lf 30239992635415) (lf 30239992635415)) (lf 113813212455107) (lf 6913024035))) (node (node (node (lf 1220741) (lf 59930564976683) (lf 1220741) (lf 1220741)) (node (lf 95119098552483) (lf 3326257) (lf 95119098552483) (lf 95119098552483)) (node (lf 95509714830349899919622172) (lf 131952670539816) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 51132995624981)) (node (node (lf 1204243) (lf 132507192058063) (lf 1204243) (lf 1204243)) (node (lf 6789194545579406164104) (lf 3342685) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 106115691323553) (lf 119860995244116) (lf 106115691323553) (lf 106115691323553)) (lf 123709622395033)) (node (node (lf 7896026205551422750854) (lf 1925339) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1450033) (lf 12080685108) (lf 1450033) (lf 1450033)) (lf 127007486189767) (lf 69825364451415)) (node (node (lf 12684894365) (lf 3326217) (lf 12684894365) (lf 12684894365)) (node (lf 855785096552431766) (lf 17046683655) (lf 855785096552431766) (lf 855785096552431766)) (lf 5436448837) (lf 130307497435301))) (node (node (node (lf 110512261243017) (lf 59930565189677) (lf 110512261243017) (lf 110512261243017)) (node (lf 56627600613411) (lf 3440955) (lf 56627600613411) (lf 56627600613411)) (node (lf 9298023808194401697964) (lf 139650057355316) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 990910679573102740)) (node (node (lf 29139004465171) (lf 111225344864161882050265136) (lf 29139004465171) (lf 29139004465171)) (node (lf 102816082649251) (lf 3359083) (lf 102816082649251) (lf 102816082649251)) (node (lf 5033746499) (lf 123159932829786) (lf 5033746499) (lf 5033746499)) (lf 12765570287955624935450)) (node (node (lf 101715094462613) (lf 8523604031) (lf 101715094462613) (lf 101715094462613)) (node (lf 3557187619) (lf 15033475168) (lf 3557187619) (lf 3557187619)) (lf 48933166948361) (lf 122610245099727)) (node (node (lf 12819112095) (lf 3227925) (lf 12819112095) (lf 12819112095)) (node (lf 31339638497305) (lf 14227767313) (lf 31339638497305) (lf 31339638497305)) (lf 8707854109071898132676) (lf 108203214782563297027211302))) (node (node (node (lf 1417349) (lf 139104127639725) (lf 1417349) (lf 1417349)) (node (lf 100617059360931) (lf 3227975) (lf 100617059360931) (lf 100617059360931)) (node (lf 96114251527134608856825886) (lf 116560715481146) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 122060287959190)) (node (node (lf 117110136316053) (lf 1085497268139327664) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879686315) (lf 3539315) (lf 11879686315) (lf 11879686315)) (node (lf 97926090784102505085681668) (lf 138553766936676) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 53332555767885)) (node (node (lf 7969822190145161576584) (lf 1024097) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11363464594523139899412) (lf 10200743943) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 119311039013061) (lf 123709890961617)) (node (node (lf 123708011454623) (lf 3178785) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115288604825) (lf 16912449553) (lf 106115288604825) (lf 106115288604825)) (lf 14966972615) (lf 62129454243881)))) (node (node (node (node (lf 1335431) (lf 128108474212521) (lf 1335431) (lf 1335431)) (node (lf 93469629776035) (lf 3457321) (lf 93469629776035) (lf 93469629776035)) (node (lf 855787295844155546) (lf 98967321215016) (lf 855787295844155546) (lf 855787295844155546)) (lf 5839167571)) (node (node (lf 1695903) (lf 61030076833871) (lf 1695903) (lf 1695903)) (node (lf 89464347826477860678582280) (lf 3359063) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 9371810785588751483038) (lf 139650862661696) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 6510288969)) (node (node (lf 100615582834835) (lf 974905) (lf 100615582834835) (lf 100615582834835)) (node (lf 7449600047) (lf 3342721) (lf 7449600047) (lf 7449600047)) (lf 47834058006599) (lf 139103053717709)) (node (node (lf 1286173) (lf 3350935) (lf 1286173) (lf 1286173)) (node (lf 93696104730989123407855654) (lf 15033171975) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 129207314784459) (lf 57731139264549))) (node (node (node (lf 188423) (lf 13355938164705535475754) (lf 188423) (lf 188423)) (node (lf 125905692565667) (lf 3424565) (lf 125905692565667) (lf 125905692565667)) (node (lf 139101174472891) (lf 102266661453876) (lf 139101174472891) (lf 139101174472891)) (lf 12544200349672429731860)) (node (node (lf 5570207763) (lf 140203773485287) (lf 5570207763) (lf 5570207763)) (node (lf 8560118009301034123400) (lf 3375461) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 106115288670369) (lf 128657088397396) (lf 106115288670369) (lf 106115288670369)) (lf 1008925627905540248)) (node (node (lf 48930482233367) (lf 2072701) (lf 48930482233367) (lf 48930482233367)) (node (lf 132503030849709) (lf 12483338298) (lf 132503030849709) (lf 132503030849709)) (lf 127008023044291) (lf 69825364418639)) (node (node (lf 14832607389) (lf 3260685) (lf 14832607389) (lf 14832607389)) (node (lf 31339772813353) (lf 11274616849) (lf 31339772813353) (lf 31339772813353)) (lf 7315497029) (lf 127558718357668))) (node (node (node (lf 237585) (lf 68726792429645) (lf 237585) (lf 237585)) (node (lf 56628540137507) (lf 3277117) (lf 56628540137507) (lf 56628540137507)) (node (lf 1564735) (lf 116560447045686) (lf 1564735) (lf 1564735)) (lf 52232641470487)) (node (node (lf 46732801155093) (lf 132507192074449) (lf 46732801155093) (lf 46732801155093)) (node (lf 1053944579064430763) (lf 3178861) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 13624713411) (lf 131956025983066) (lf 13624713411) (lf 13624713411)) (lf 14832853147)) (node (node (lf 119307280507017) (lf 17114587327) (lf 119307280507017) (lf 119307280507017)) (node (lf 3959840803) (lf 15436128358) (lf 3959840803) (lf 3959840803)) (lf 99135754527523827993837576) (lf 140202699579551)) (node (node (lf 14966579355) (lf 3227927) (lf 14966579355) (lf 14966579355)) (node (lf 4362543145) (lf 14630469649) (lf 4362543145) (lf 4362543145)) (lf 6375989323) (lf 131407143297191))) (node (node (node (lf 1679533) (lf 139104396091597) (lf 1679533) (lf 1679533)) (node (lf 6715398561535624495238) (lf 3408201) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 106115691405471) (lf 125356808634426) (lf 106115691405471) (lf 106115691405471)) (lf 1777753)) (node (node (lf 7822230218758660702340) (lf 811091) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879686309) (lf 3219847) (lf 11879686309) (lf 11879686309)) (node (lf 125907571876035) (lf 138553901154406) (lf 125907571876035) (lf 125907571876035)) (lf 68725718556701)) (node (node (lf 50031738740763) (lf 8389402689) (lf 50031738740763) (lf 50031738740763)) (node (lf 101716973625493) (lf 12080021511) (lf 101716973625493) (lf 101716973625493)) (lf 128107668971721) (lf 1013431976714764496)) (node (node (lf 123708011454617) (lf 3293473) (lf 123708011454617) (lf 123708011454617)) (node (lf 864792845495894168) (lf 92369177608216) (lf 864792845495894168) (lf 864792845495894168)) (lf 1712209) (lf 7584161893)))) (node (node (node (node (lf 1597603) (lf 1049465172316979368) (lf 1597603) (lf 1597603)) (node (lf 29140078338083) (lf 3244331) (lf 29140078338083) (lf 29140078338083)) (node (lf 33539064504365) (lf 109962437656616) (lf 33539064504365) (lf 33539064504365)) (lf 6107619411)) (node (node (lf 139273) (lf 69826438291535) (lf 139273) (lf 139273)) (node (lf 92919941079177) (lf 3490135) (lf 92919941079177) (lf 92919941079177)) (node (lf 4362592289) (lf 123158724870216) (lf 4362592289) (lf 4362592289)) (lf 119311441764553)) (node (node (lf 118209782161559) (lf 64878166081592) (lf 118209782161559) (lf 118209782161559)) (node (lf 16040468655) (lf 139269) (lf 16040468655) (lf 16040468655)) (lf 56630687948871) (lf 9298167940976811344028)) (node (node (lf 4093878293) (lf 3514795) (lf 4093878293) (lf 4093878293)) (node (lf 93696104730988573316399126) (lf 15435874311) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1053955576194228418) (lf 13134568226422340206660))) (node (node (node (lf 1237127) (lf 16040960235) (lf 1237127) (lf 1237127)) (node (lf 125906229469349) (lf 3359031) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115557138605) (lf 117659824472116) (lf 106115557138605) (lf 106115557138605)) (lf 121510599237781)) (node (node (lf 82814444134824463330082835) (lf 140203773452463) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 58827831894059) (lf 3506533) (lf 58827831894059) (lf 58827831894059)) (node (lf 869299194305052832) (lf 119861129461846) (lf 869299194305052832) (lf 869299194305052832)) (lf 51133398278219)) (node (node (lf 48929945329673) (lf 1711436585126035516) (lf 48929945329673) (lf 48929945329673)) (node (lf 106114751766697) (lf 13422862408) (lf 106114751766697) (lf 106114751766697)) (lf 8486466154191170060422) (lf 123710025195727)) (node (node (lf 6375612447) (lf 3211535) (lf 6375612447) (lf 6375612447)) (node (lf 35737953558553) (lf 12214255633) (lf 35737953558553) (lf 35737953558553)) (lf 14832738507) (lf 57731273482279))) (node (node (node (lf 368645) (lf 132507057873125) (lf 368645) (lf 368645)) (node (lf 88859811120682653817520134) (lf 3547567) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 69823350956087) (lf 125356540198966) (lf 69823350956087) (lf 69823350956087)) (lf 103367511405016791359471638)) (node (node (lf 86321931657363) (lf 132507057856689) (lf 86321931657363) (lf 86321931657363)) (node (lf 3020251173) (lf 3309935) (lf 3020251173) (lf 3020251173)) (node (lf 46734143692867) (lf 126458870415456) (lf 46734143692867) (lf 46734143692867)) (lf 53332555817045)) (node (node (lf 119307817394325) (lf 8523849841) (lf 119307817394325) (lf 119307817394325)) (node (lf 31339638579237) (lf 16107217008) (lf 31339638579237) (lf 31339638579237)) (lf 119310502125765) (lf 9371950412022486253726)) (node (node (lf 8191210140627843104918) (lf 3473689) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 101717107974313) (lf 15301640209) (lf 101717107974313) (lf 101717107974313)) (lf 100949364644900102929465414) (lf 127558852591782))) (node (node (node (lf 647185) (lf 9298240007368016167116) (lf 647185) (lf 647185)) (node (lf 1384489) (lf 3244363) (lf 1384489) (lf 1384489)) (node (lf 140200686117047) (lf 138550948364346) (lf 140200686117047) (lf 140200686117047)) (lf 48934106603545)) (node (node (lf 30238247673875) (lf 1040503) (lf 30238247673875) (lf 30238247673875)) (node (lf 15906218149) (lf 3441021) (lf 15906218149) (lf 15906218149)) (node (lf 117111747322053) (lf 139653681234026) (lf 117111747322053) (lf 117111747322053)) (lf 123709890978005)) (node (node (lf 87421711769747) (lf 7584096321) (lf 87421711769747) (lf 87421711769747)) (node (lf 101167217803412) (lf 12482723847) (lf 101167217803412) (lf 101167217803412)) (lf 8560262138234951729288) (lf 1013431976446263456)) (node (node (lf 8265006124671624741008) (lf 3178789) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 33539064487979) (lf 105563317338136) (lf 33539064487979) (lf 33539064487979)) (lf 132505178595533) (lf 57731139051561))))) (node (node (node (node (node (lf 548869) (lf 128108608659657) (lf 548869) (lf 548869)) (node (lf 3422871587) (lf 3211559) (lf 3422871587) (lf 3422871587)) (node (lf 11584834534455804051482) (lf 123155503644696) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 132505178579145)) (node (node (lf 1302673) (lf 9298240007367613317292) (lf 1302673) (lf 1302673)) (node (lf 57727112241161) (lf 3342673) (lf 57727112241161) (lf 57727112241161)) (node (lf 140200551866551) (lf 119859653066816) (lf 140200551866551) (lf 140200551866551)) (lf 5973401625)) (node (node (lf 30238650327059) (lf 8523800663) (lf 30238650327059) (lf 30238650327059)) (node (lf 4228259887) (lf 3408255) (lf 4228259887) (lf 4228259887)) (lf 8412634141899923931268) (lf 139103053766869)) (node (node (lf 102815008776339) (lf 3219847) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638441930775) (lf 13422878792) (lf 34638441930775) (lf 34638441930775)) (lf 58829979639883) (lf 6778806307))) (node (node (node (lf 303109) (lf 61030211084331) (lf 303109) (lf 303109)) (node (lf 55528894341157) (lf 3211569) (lf 55528894341157) (lf 55528894341157)) (node (lf 68723839311925) (lf 125355600674856) (lf 68723839311925) (lf 68723839311925)) (lf 1744981)) (node (node (lf 1319057) (lf 132507192090831) (lf 1319057) (lf 1319057)) (node (lf 128105521160359) (lf 3490139) (lf 128105521160359) (lf 128105521160359)) (node (lf 106115691421857) (lf 138551887888456) (lf 106115691421857) (lf 106115691421857)) (lf 123709622493385)) (node (node (lf 6715326495144419672198) (lf 2089195) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16040452263) (lf 11274616837) (lf 16040452263) (lf 16040452263)) (lf 118210990497987) (lf 53332690034775)) (node (node (lf 12684861595) (lf 3227913) (lf 12684861595) (lf 12684861595)) (node (lf 104465954168998) (lf 16107233392) (lf 104465954168998) (lf 104465954168998)) (lf 5167996997) (lf 130307766132933))) (node (node (node (lf 79790579942186610048679940) (lf 68727060930667) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8412526040113757855876) (lf 3522871) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 139100905971885) (lf 128654940913716) (lf 139100905971885) (lf 139100905971885)) (lf 120960776315028)) (node (node (lf 1220629) (lf 9372022478413690945710) (lf 1220629) (lf 1220629)) (node (lf 102816082665643) (lf 3457383) (lf 102816082665643) (lf 102816082665643)) (node (lf 5033730115) (lf 131955757547606) (lf 5033730115) (lf 5033730115)) (lf 50033349713947)) (node (node (lf 84628054252200188107194376) (lf 139104060407996) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8855234388183685070992) (lf 14630469637) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 40136939708425) (lf 123710025162911)) (node (node (lf 6375858207) (lf 3391763) (lf 6375858207) (lf 6375858207)) (node (lf 35737953542185) (lf 12886089792) (lf 35737953542185) (lf 35737953542185)) (lf 14832738501) (lf 108203214782563847118798886))) (node (node (node (lf 1417361) (lf 130307900350669) (lf 1417361) (lf 1417361)) (node (lf 100617059377319) (lf 3227973) (lf 100617059377319) (lf 100617059377319)) (node (lf 69823216705567) (lf 139650191573046) (lf 69823216705567) (lf 69823216705567)) (lf 119311441649815)) (node (node (lf 117110136283283) (lf 8892402629997261095088) (lf 117110136283283) (lf 117110136283283)) (node (lf 7315234853) (lf 3424627) (lf 7315234853) (lf 7315234853)) (node (lf 55530505183301) (lf 126459138850916) (lf 55530505183301) (lf 55530505183301)) (lf 51133398294557)) (node (node (lf 7969714099905612644488) (lf 1040449) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11363464596172608782372) (lf 139271) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 128107668906183) (lf 123710025179345)) (node (node (lf 123705863954589) (lf 3244315) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115288703145) (lf 15704662122) (lf 106115288703145) (lf 106115288703145)) (lf 13893198023) (lf 57731273498697)))) (node (node (node (node (lf 1335429) (lf 128108608430249) (lf 1335429) (lf 1335429)) (node (lf 11208532131) (lf 3375401) (lf 11208532131) (lf 11208532131)) (node (lf 12819341499) (lf 131951596797976) (lf 12819341499) (lf 12819341499)) (lf 8855378520966094717072)) (node (node (lf 1433735) (lf 69826572574823) (lf 1433735) (lf 1433735)) (node (lf 89464347826477860678582308) (lf 3473749) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 7084410014100092207262) (lf 128655746220096) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 5973385289)) (node (node (lf 84023517438318590189256710) (lf 7986667575) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7449468971) (lf 3211649) (lf 7449468971) (lf 7449468971)) (lf 1630279) (lf 123709890928797)) (node (node (lf 981886983952629915) (lf 3285391) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 34638307581975) (lf 14362402902) (lf 34638307581975) (lf 34638307581975)) (lf 120410416455883) (lf 7181459523))) (node (node (node (lf 1351813) (lf 61030076801067) (lf 1351813) (lf 1351813)) (node (lf 99517145063587) (lf 3309875) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115557187765) (lf 138549740404776) (lf 106115557187765) (lf 106115557187765)) (lf 46734814781461)) (node (node (lf 1543675923) (lf 132507192058031) (lf 1543675923) (lf 1543675923)) (node (lf 8560118009301034123428) (lf 3277151) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 106115557171377) (lf 123159530176596) (lf 106115557171377) (lf 106115557171377)) (lf 1008925627905638600)) (node (node (lf 1253401) (lf 1925307) (lf 1253401) (lf 1253401)) (node (lf 62126769446953) (lf 12214255621) (lf 62126769446953) (lf 62126769446953)) (lf 127008023060679) (lf 52232909938719)) (node (node (lf 14832378013) (lf 3178765) (lf 14832378013) (lf 14832378013)) (node (lf 104465886920854) (lf 17046757502) (lf 104465886920854) (lf 104465886920854)) (lf 6241787981) (lf 129757943210180))) (node (node (node (lf 6198790635083801870468) (lf 68726792478797) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 30239724216359) (lf 3522875) (lf 30239724216359) (lf 30239724216359)) (node (lf 9298023808194401697948) (lf 102266795671606) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 1761367)) (node (node (lf 46732801122323) (lf 132507192107241) (lf 46732801122323) (lf 46732801122323)) (node (lf 129204361715875) (lf 3391851) (lf 129204361715875) (lf 129204361715875)) (node (lf 6644359235) (lf 125358956118106) (lf 6644359235) (lf 6644359235)) (lf 12765561280206010400794)) (node (node (lf 119307280507029) (lf 14093884494345342271550) (lf 119307280507029) (lf 119307280507029)) (node (lf 3557187603) (lf 15301640197) (lf 3557187603) (lf 3557187603)) (lf 57729259970569) (lf 140202699612375)) (node (node (lf 14966595743) (lf 3277077) (lf 14966595743) (lf 14966595743)) (node (lf 3825639465) (lf 14228267092) (lf 3825639465) (lf 3825639465)) (lf 1695823) (lf 131407277777095))) (node (node (node (lf 1679493) (lf 139104396091621) (lf 1679493) (lf 1679493)) (node (lf 127005338427555) (lf 3260743) (lf 127005338427555) (lf 127005338427555)) (node (lf 96114251527134608588390430) (lf 117660227125306) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 118761685827734)) (node (node (lf 117110136348821) (lf 974947) (lf 117110136348821) (lf 117110136348821)) (node (lf 11611234469) (lf 3252619) (lf 11611234469) (lf 11611234469)) (node (lf 97926681079912863791333380) (lf 139653278580836) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 68725987057749)) (node (node (lf 7969822190145161560200) (lf 1024065) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11363464596172608667668) (lf 10201653272) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 128107132035269) (lf 123709890961569)) (node (node (lf 106113677893785) (lf 3211553) (lf 106113677893785) (lf 106113677893785)) (node (lf 864792845495992488) (lf 16912621692) (lf 864792845495992488) (lf 864792845495992488)) (lf 16040714439) (lf 7047274569)))) (node (node (node (node (lf 1597575) (lf 132506789159081) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 3506473) (lf 1351717) (lf 1351717)) (node (lf 1548349) (lf 100066832859176) (lf 1548349) (lf 1548349)) (lf 6107603027)) (node (node (lf 1695919) (lf 61030076833839) (lf 1695919) (lf 1695919)) (node (lf 89464347826477860678565896) (lf 3408215) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 9371806279240076607646) (lf 116561655005256) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 6510288921)) (node (node (lf 118207768879251) (lf 860249) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879702699) (lf 57349) (lf 11879702699) (lf 11879702699)) (lf 56630151028807) (lf 139103053717661)) (node (node (lf 1946378261) (lf 3416479) (lf 1946378261) (lf 1946378261)) (node (lf 93696104730989123407855638) (lf 15033491552) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 120410416439491) (lf 59930162520133))) (node (node (node (lf 319495) (lf 13355938164705535279146) (lf 319495) (lf 319495)) (node (lf 125906229436579) (lf 3473717) (lf 125906229436579) (lf 125906229436579)) (node (lf 103916399665325) (lf 105565196386356) (lf 103916399665325) (lf 103916399665325)) (lf 12544182333624451366932)) (node (node (lf 1812127763) (lf 131407411994831) (lf 1812127763) (lf 1812127763)) (node (lf 8560118009301034107016) (lf 3391845) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 7121298999747529801888) (lf 131955623329876) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1008925627771322520)) (node (node (lf 31337759301641) (lf 8389501021) (lf 31337759301641) (lf 31337759301641)) (node (lf 106114751783081) (lf 12885426181) (lf 106114751783081) (lf 106114751783081)) (lf 127008023109831) (lf 69825364418591)) (node (node (lf 8117414157133615939732) (lf 3293453) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 31339772813337) (lf 11275477032) (lf 31339772813337) (lf 31339772813337)) (lf 7315628109) (lf 129757741613220))) (node (node (node (lf 368657) (lf 68726792429613) (lf 368657) (lf 368657)) (node (lf 56628540203047) (lf 3162431) (lf 56628540203047) (lf 56628540203047)) (node (lf 35738356244535) (lf 117659958689846) (lf 35738356244535) (lf 35738356244535)) (lf 47834326425623)) (node (node (lf 46732801187861) (lf 132507192074417) (lf 46732801187861) (lf 46732801187861)) (node (lf 1053944578930204834) (lf 3244397) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 13624729795) (lf 138553095848026) (lf 13624729795) (lf 13624729795)) (lf 14967070875)) (node (node (lf 119309428007063) (lf 140203773386943) (lf 119309428007063) (lf 119309428007063)) (node (lf 3959840787) (lf 15704342533) (lf 3959840787) (lf 3959840787)) (lf 99135754527527676485877768) (lf 8265145767599913156766)) (node (node (lf 12819095703) (lf 3277079) (lf 12819095703) (lf 12819095703)) (node (lf 4362543129) (lf 14630920282) (lf 4362543129) (lf 4362543129)) (lf 6375989319) (lf 130857454854342))) (node (node (node (lf 918828892453732484) (lf 139104396091565) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8486285992611741450374) (lf 3457353) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 140200686117051) (lf 126456320278586) (lf 140200686117051) (lf 140200686117051)) (lf 53332287348821)) (node (node (lf 7822230220957683957892) (lf 811059) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12685025453) (lf 3375485) (lf 12685025453) (lf 12685025453)) (node (lf 117111747289283) (lf 139653412798566) (lf 117111747289283) (lf 117111747289283)) (lf 105180088500219139439820828)) (node (node (lf 50031738707987) (lf 925793) (lf 50031738707987) (lf 50031738707987)) (node (lf 103915996881045) (lf 12080701492) (lf 103915996881045) (lf 103915996881045)) (lf 8560262142083443769540) (lf 8302034753247350751392)) (node (node (lf 7084274890716363292816) (lf 3359011) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 864792845361676440) (lf 98966247473176) (lf 864792845361676440) (lf 864792845361676440)) (lf 101553901350691461298487312) (lf 62129454227497)))) (node (node (node (node (lf 873787397950718084) (lf 1080992019110232232) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894275619) (lf 3309867) (lf 55528894275619) (lf 55528894275619)) (node (lf 33539064504349) (lf 116559507521576) (lf 33539064504349) (lf 33539064504349)) (lf 5839151171)) (node (node (lf 270353) (lf 69826438291503) (lf 270353) (lf 270353)) (node (lf 128104447402149) (lf 3539287) (lf 128104447402149) (lf 128104447402149)) (node (lf 4362575905) (lf 125357748158536) (lf 4362575905) (lf 4362575905)) (lf 119311441764505)) (node (node (lf 100615985488019) (lf 2089213) (lf 100615985488019) (lf 100615985488019)) (node (lf 11745452199) (lf 1187845) (lf 11745452199) (lf 11745452199)) (lf 98530627489893313900199942) (lf 9298167940976811278492)) (node (node (lf 6241361941) (lf 3547567) (lf 6241361941) (lf 6241361941)) (node (lf 105015777091751) (lf 15436144742) (lf 105015777091751) (lf 105015777091751)) (lf 1053962173398221003) (lf 13134568226422340206628))) (node (node (node (lf 1368199) (lf 15906726059) (lf 1368199) (lf 1368199)) (node (lf 125906229502117) (lf 3408183) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115557138589) (lf 119858847760436) (lf 106115557138589) (lf 106115557138589)) (lf 119311307415701)) (node (node (lf 10134659219) (lf 9372026984762366017742) (lf 10134659219) (lf 10134659219)) (node (lf 58827831861283) (lf 3539301) (lf 58827831861283) (lf 58827831861283)) (node (lf 869299194036617376) (lf 123159664394326) (lf 869299194036617376) (lf 869299194036617376)) (lf 51133398278171)) (node (node (lf 84626873552489231146975240) (lf 16980484317) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 132503030833321) (lf 14227767301) (lf 132503030833321) (lf 132503030833321)) (lf 8486466157489772093574) (lf 140202833862875)) (node (node (lf 2080595991) (lf 3244303) (lf 2080595991) (lf 2080595991)) (node (lf 4362543159) (lf 12215001142) (lf 4362543159) (lf 4362543159)) (lf 15906480331) (lf 61029942616135))) (node (node (node (lf 630789) (lf 139104396091627) (lf 630789) (lf 630789)) (node (lf 88859811120685952352403462) (lf 3391811) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 34638576148527) (lf 126456051843126) (lf 34638576148527) (lf 34638576148527)) (lf 103367511432038939215052822)) (node (node (lf 99516071190675) (lf 132507057660081) (lf 99516071190675) (lf 99516071190675)) (node (lf 7315234859) (lf 3408241) (lf 7315234859) (lf 7315234859)) (node (lf 55530236715075) (lf 128657893703776) (lf 55530236715075) (lf 55530236715075)) (lf 68725987057755)) (node (node (lf 101715094446217) (lf 8523849825) (lf 101715094446217) (lf 101715094446217)) (node (lf 31339638579221) (lf 16912449541) (lf 31339638579221) (lf 31339638579221)) (lf 128106595147973) (lf 1843297)) (node (node (lf 1318945) (lf 3490073) (lf 1318945) (lf 1318945)) (node (lf 101717107974297) (lf 15302008932) (lf 101717107974297) (lf 101717107974297)) (lf 14027448523) (lf 1071984270166769830))) (node (node (node (lf 253959) (lf 9298240007368016167084) (lf 253959) (lf 253959)) (node (lf 31338833174565) (lf 3293515) (lf 31338833174565) (lf 31338833174565)) (node (lf 140200686117039) (lf 139650460008506) (lf 140200686117039) (lf 140200686117039)) (lf 6510288983)) (node (node (lf 47830433718291) (lf 974951) (lf 47830433718291) (lf 47830433718291)) (node (lf 15906349229) (lf 3473789) (lf 15906349229) (lf 15906349229)) (node (lf 125907840344261) (lf 138554572243056) (lf 125907840344261) (lf 125907840344261)) (lf 123709890977997)) (node (node (lf 102815008792731) (lf 14167666970339222224960) (lf 102815008792731) (lf 102815008792731)) (node (lf 103366241058964) (lf 12483354682) (lf 103366241058964) (lf 103366241058964)) (lf 8560262142083443769480) (lf 1013430876934635680)) (node (node (lf 1335331) (lf 3195173) (lf 1335331) (lf 1335331)) (node (lf 33539064487963) (lf 109961363914776) (lf 33539064487963) (lf 33539064487963)) (lf 123709085573321) (lf 7584161865))))) (node (node (node (node (node (lf 286739) (lf 128108608659625) (lf 286739) (lf 286739)) (node (lf 3422904355) (lf 3227943) (lf 3422904355) (lf 3422904355)) (node (lf 11584834534455803985946) (lf 125354526933016) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 132506252353741)) (node (node (lf 1433745) (lf 1957999) (lf 1433745) (lf 1433745)) (node (lf 31338833158153) (lf 3375445) (lf 31338833158153) (lf 31338833158153)) (node (lf 140200551866527) (lf 123158187999296) (lf 140200551866527) (lf 140200551866527)) (lf 53332287332425)) (node (node (lf 47832446984211) (lf 8523800631) (lf 47832446984211) (lf 47832446984211)) (node (lf 7449485359) (lf 3441023) (lf 7449485359) (lf 7449485359)) (lf 8412670170696942895236) (lf 121510733455517)) (node (node (lf 120407194820755) (lf 3227907) (lf 120407194820755) (lf 120407194820755)) (node (lf 31339772698647) (lf 14227767303) (lf 31339772698647) (lf 31339772698647)) (lf 58829979607107) (lf 7181492323))) (node (node (node (lf 565253) (lf 59930565173323) (lf 565253) (lf 565253)) (node (lf 88253503491431971867082756) (lf 3244337) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 68723570810925) (lf 126455112319016) (lf 68723570810925) (lf 68723570810925)) (lf 48933972369477)) (node (node (lf 1450129) (lf 132507192090799) (lf 1450129) (lf 1450129)) (node (lf 128104984289445) (lf 3195229) (lf 128104984289445) (lf 128104984289445)) (node (lf 106115691389105) (lf 139651399532616) (lf 106115691389105) (lf 106115691389105)) (lf 123709622493337)) (node (node (lf 7895918115861830975622) (lf 2089179) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16040583343) (lf 11275378728) (lf 16040583343) (lf 16040583343)) (lf 127007083520195) (lf 69825498701915)) (node (node (lf 14832345243) (lf 3260681) (lf 14832345243) (lf 14832345243)) (node (lf 104465954168982) (lf 16912449543) (lf 104465954168982) (lf 104465954168982)) (lf 6241755211) (lf 130307766132901))) (node (node (node (lf 79791760533807327459983364) (lf 68726792478821) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1368103) (lf 3359035) (lf 1368103) (lf 1368103)) (node (lf 139100905971869) (lf 131953475846196) (lf 139100905971869) (lf 139100905971869)) (lf 118761551593620)) (node (node (lf 29138736029715) (lf 1974385) (lf 29138736029715) (lf 29138736029715)) (node (lf 102815948431523) (lf 3506535) (lf 102815948431523) (lf 102815948431523)) (node (lf 5570601027) (lf 138552827412566) (lf 5570601027) (lf 5570601027)) (lf 12765570287955625001034)) (node (node (lf 88520954929301) (lf 2089087) (lf 88520954929301) (lf 88520954929301)) (node (lf 3691421747) (lf 14630821978) (lf 3691421747) (lf 3691421747)) (lf 48933166964745) (lf 140202833862863)) (node (node (lf 10805829787) (lf 3490067) (lf 10805829787) (lf 10805829787)) (node (lf 35737953542169) (lf 13422362641) (lf 35737953542169) (lf 35737953542169)) (lf 15906480325) (lf 108203214755541699262988326))) (node (node (node (lf 1679505) (lf 130307900350637) (lf 1679505) (lf 1679505)) (node (lf 127005338443943) (lf 3342661) (lf 127005338443943) (lf 127005338443943)) (node (lf 69823216672815) (lf 105565599039546) (lf 69823216672815) (lf 69823216672815)) (lf 122609976533143)) (node (node (lf 99516339658901) (lf 1085498367919390896) (lf 99516339658901) (lf 99516339658901)) (node (lf 7315365933) (lf 3473779) (lf 7315365933) (lf 7315365933)) (node (lf 55531042054213) (lf 128658162139236) (lf 55531042054213) (lf 55531042054213)) (lf 68725718605901)) (node (node (lf 7969822190145161576596) (lf 8523751521) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11363464596172608782356) (lf 1187847) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 119310502125705) (lf 123710025179297)) (node (node (lf 106113677910169) (lf 3277083) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115288703129) (lf 16107044881) (lf 106115288703129) (lf 106115288703129)) (lf 14966972619) (lf 57731273498665)))) (node (node (node (node (lf 1597573) (lf 132506789388489) (lf 1597573) (lf 1597573)) (node (lf 11476967587) (lf 3408169) (lf 11476967587) (lf 11476967587)) (node (lf 12819325099) (lf 138548666662936) (lf 12819325099) (lf 12819325099)) (lf 8855446076609906966672)) (node (node (lf 1695879) (lf 62129856897103) (lf 1695879) (lf 1695879)) (node (lf 89464347790445215167578120) (lf 3490133) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 9371810785588751548590) (lf 131954281152576) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 48933972287513)) (node (node (lf 84023517546408279781031942) (lf 974953) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228243495) (lf 3244417) (lf 4228243495) (lf 4228243495)) (lf 47833655337027) (lf 139103322218701)) (node (node (lf 981886983818403986) (lf 3293443) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 65425170161687) (lf 14630469639) (lf 65425170161687) (lf 65425170161687)) (lf 120410282221763) (lf 7181459491))) (node (node (node (lf 1613957) (lf 58830516477995) (lf 1613957) (lf 1613957)) (node (lf 125905424130211) (lf 3375413) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115557187757) (lf 139649252048936) (lf 106115557187757) (lf 106115557187757)) (lf 48933972254741)) (node (node (lf 1812111379) (lf 140203907735759) (lf 1812111379) (lf 1812111379)) (node (lf 8560081976655523119240) (lf 3318163) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 106115557171361) (lf 125358553464916) (lf 106115557171361) (lf 106115557171361)) (lf 1008925627905638552)) (node (node (lf 31337759301653) (lf 1794235) (lf 31337759301653) (lf 31337759301653)) (node (lf 91882494649641645491191824) (lf 12214902838) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 118211393151171) (lf 69825364451407)) (node (node (lf 12684861589) (lf 3195149) (lf 12684861589) (lf 12684861589)) (node (lf 1515577) (lf 10200743953) (lf 1515577) (lf 1515577)) (lf 7315529805) (lf 129757943210148))) (node (node (node (lf 7379382255801213173892) (lf 68726792478765) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 56628003282983) (lf 3178813) (lf 56628003282983) (lf 56628003282983)) (node (lf 9298023808194401632412) (lf 105565330604086) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 52232775721031)) (node (node (lf 29139004497941) (lf 132507192107217) (lf 29139004497941) (lf 29139004497941)) (node (lf 837765199746654370) (lf 3441003) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 97322144410151951708749891) (lf 126458467762266) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 12765570287405265141786)) (node (node (lf 88520954929289) (lf 17114718431) (lf 88520954929289) (lf 88520954929289)) (node (lf 3959873587) (lf 15301910628) (lf 3959873587) (lf 3959873587)) (lf 99135754527527676485877828) (lf 122610245099679)) (node (node (lf 10671579287) (lf 3162391) (lf 10671579287) (lf 10671579287)) (node (lf 3825639449) (lf 14362001425) (lf 3825639449) (lf 3825639449)) (lf 5436465223) (lf 131407277777063))) (node (node (node (lf 1417373) (lf 132507057823949) (lf 1417373) (lf 1417373)) (node (lf 127005875298467) (lf 3342663) (lf 127005875298467) (lf 127005875298467)) (node (lf 106115691405495) (lf 119859250413626) (lf 106115691405495) (lf 106115691405495)) (lf 999917878962077846)) (node (node (lf 6641530511650192507012) (lf 974931) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12684992683) (lf 3449251) (lf 12684992683) (lf 12684992683)) (node (lf 112713432342723) (lf 128658296356966) (lf 112713432342723) (lf 112713432342723)) (lf 53332555767837)) (node (node (lf 1269787) (lf 8389533793) (lf 1269787) (lf 1269787)) (node (lf 103916265447589) (lf 11274616839) (lf 103916265447589) (lf 103916265447589)) (lf 128107668906181) (lf 123709890896033)) (node (node (lf 123705863938201) (lf 3244321) (lf 123705863938201) (lf 123705863938201)) (node (lf 864792845495992472) (lf 17046683665) (lf 864792845495992472) (lf 864792845495992472)) (lf 16040845519) (lf 7047274537)))) (node (node (node (node (lf 1335443) (lf 1080992019110461640) (lf 1335443) (lf 1335443)) (node (lf 29139809902627) (lf 3522857) (lf 29139809902627) (lf 29139809902627)) (node (lf 35738222026805) (lf 102265856147496) (lf 35738222026805) (lf 35738222026805)) (lf 5704933443)) (node (node (lf 927837191354318982) (lf 69826438324303) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 97318121824421) (lf 3424599) (lf 97318121824421) (lf 97318121824421)) (node (lf 1581121) (lf 117661166649416) (lf 1581121) (lf 1581121)) (lf 5973286937)) (node (node (lf 100615985504407) (lf 860217) (lf 100615985504407) (lf 100615985504407)) (node (lf 11879702695) (lf 1105925) (lf 11879702695) (lf 11879702695)) (lf 56630687899719) (lf 9298167940976811344076)) (node (node (lf 6241361947) (lf 3449251) (lf 6241361947) (lf 6241361947)) (node (lf 93696104703966975552176150) (lf 15301640199) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 129206509461699) (lf 59930162520101))) (node (node (node (lf 581639) (lf 13355929156955920744490) (lf 581639) (lf 581639)) (node (lf 99517413531813) (lf 3506485) (lf 99517413531813) (lf 99517413531813)) (node (lf 103916399665309) (lf 109963242962996) (lf 103916399665309) (lf 103916399665309)) (lf 12544200349672429617172)) (node (node (lf 3422740499) (lf 131407411994799) (lf 3422740499) (lf 3422740499)) (node (lf 1400875) (lf 3424613) (lf 1400875) (lf 1400875)) (node (lf 869299194305118384) (lf 138552693194836) (lf 869299194305118384) (lf 869299194305118384)) (lf 1794139)) (node (node (lf 48929945346057) (lf 8389500989) (lf 48929945346057) (lf 48929945346057)) (node (lf 132503030849705) (lf 12885991488) (lf 132503030849705) (lf 132503030849705)) (lf 7896134315035445444742) (lf 105785658228184424395685918)) (node (node (lf 1302559) (lf 3326221) (lf 1302559) (lf 1302559)) (node (lf 3825655861) (lf 12080021521) (lf 3825655861) (lf 3825655861)) (lf 14027432139) (lf 1892455))) (node (node (node (lf 630801) (lf 110016382146554406048989228) (lf 630801) (lf 630801)) (node (lf 88858040197222780681601030) (lf 3277119) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 35738356244511) (lf 119858981978166) (lf 35738356244511) (lf 35738356244511)) (lf 103367511432038939215151174)) (node (node (lf 83417800140907063963435012) (lf 132507191877809) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1053944579064422562) (lf 3342701) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 111063963566275) (lf 139652607492186) (lf 111063963566275) (lf 111063963566275)) (lf 999920078253801626)) (node (node (lf 88520954912905) (lf 140203706269886) (lf 88520954912905) (lf 88520954912905)) (node (lf 92484965266054652776169490) (lf 15704563818) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 99135754527527676485861384) (lf 9371954918371161129118)) (node (node (lf 14966579351) (lf 3375385) (lf 14966579351) (lf 14966579351)) (node (lf 3825541145) (lf 15033171985) (lf 3825541145) (lf 3825541145)) (lf 7449731143) (lf 130857454854310))) (node (node (node (lf 253969) (lf 139104127590605) (lf 253969) (lf 253969)) (node (lf 8486322024707362447494) (lf 3490121) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 106115691372719) (lf 128655343566906) (lf 106115691372719) (lf 106115691372719)) (lf 48934106603593)) (node (node (lf 7822230220957885309060) (lf 679987) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 15906250925) (lf 3391869) (lf 15906250925) (lf 15906250925)) (node (lf 125907840311491) (lf 131957099724906) (lf 125907840311491) (lf 125907840311491)) (lf 105181121531399715726917660)) (node (node (lf 10404224882845128286226) (lf 925761) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103366442524836) (lf 12214255623) (lf 103366442524836) (lf 103366442524836)) (lf 7969930299079227113608) (lf 1013431976714764448)) (node (node (lf 8264866511433774596240) (lf 3391779) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1531963) (lf 100065759117336) (lf 1531963) (lf 1531963)) (lf 114912858317001) (lf 7047258185)))) (node (node (node (node (lf 1089541) (lf 1080992018976014504) (lf 1089541) (lf 1089541)) (node (lf 29140078370853) (lf 3391789) (lf 29140078370853) (lf 29140078370853)) (node (lf 68723570860085) (lf 117659019165736) (lf 68723570860085) (lf 68723570860085)) (lf 5839151123)) (node (node (lf 401425) (lf 110621361578709332299202606) (lf 401425) (lf 401425)) (node (lf 101716705222823) (lf 3359067) (lf 101716705222823) (lf 101716705222823)) (node (lf 4362477601) (lf 126457259802696) (lf 4362477601) (lf 4362477601)) (lf 123709622509769)) (node (node (lf 118208171532435) (lf 2072811) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819226795) (lf 1187973) (lf 12819226795) (lf 12819226795)) (lf 98531217785703672605851654) (lf 9298154428528259072156)) (node (node (lf 85837127663781805736280084) (lf 3383707) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 105015777091735) (lf 15704342535) (lf 105015777091735) (lf 105015777091735)) (lf 1053962173263995074) (lf 13134550210374361710628))) (node (node (node (lf 1630343) (lf 1071986469458493610) (lf 1630343) (lf 1630343)) (node (lf 6641602578041397330052) (lf 3424567) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139101174472885) (lf 123157382692916) (lf 139101174472885) (lf 139101174472885)) (lf 121510330671253)) (node (node (lf 10403094675) (lf 9372026984762366017710) (lf 10403094675) (lf 10403094675)) (node (lf 10994520702001000833058) (lf 3359079) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 869298094524989600) (lf 125358687682646) (lf 869298094524989600) (lf 869298094524989600)) (lf 51133398212635)) (node (node (lf 84628054252200188107210772) (lf 16980484285) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 132504104607917) (lf 14228168788) (lf 132504104607917) (lf 132504104607917)) (lf 8486466157489704943750) (lf 123710025195679)) (node (node (lf 6375596059) (lf 3260687) (lf 6375596059) (lf 6375596059)) (node (lf 31339772715033) (lf 12482723857) (lf 31339772715033) (lf 31339772715033)) (lf 14027432133) (lf 61029942616103))) (node (node (node (lf 630829) (lf 132507057873101) (lf 630829) (lf 630829)) (node (lf 96218610196643) (lf 3457347) (lf 96218610196643) (lf 96218610196643)) (node (lf 34638576148511) (lf 128655075131446) (lf 34638576148511) (lf 34638576148511)) (lf 103367511432038389123694614)) (node (node (lf 117108257235091) (lf 132506789224625) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288703013) (lf 3482023) (lf 3288703013) (lf 3288703013)) (node (lf 46734412128323) (lf 131956428636256) (lf 46734412128323) (lf 46734412128323)) (lf 53332555816989)) (node (node (lf 119309428007061) (lf 8523849793) (lf 119309428007061) (lf 119309428007061)) (node (lf 33538661834773) (lf 16912523388) (lf 33538661834773) (lf 33538661834773)) (lf 110514274869385) (lf 123710025212121)) (node (node (lf 53330676293657) (lf 3522841) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115288719529) (lf 15435874321) (lf 106115288719529) (lf 106115288719529)) (lf 14027448519) (lf 130857387475110))) (node (node (node (lf 385031) (lf 8855504637150434525356) (lf 385031) (lf 385031)) (node (lf 57727112241189) (lf 3408207) (lf 57727112241189) (lf 57727112241189)) (node (lf 140200686117023) (lf 109964048269376) (lf 140200686117023) (lf 140200686117023)) (lf 53332287348761)) (node (node (lf 30238650343447) (lf 974935) (lf 30238650343447) (lf 30238650343447)) (node (lf 8707709976289488486564) (lf 3506557) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 125908377215173) (lf 139654083887216) (lf 125908377215173) (lf 125908377215173)) (lf 139103322218715)) (node (node (lf 120407194837147) (lf 3162371) (lf 120407194837147) (lf 120407194837147)) (node (lf 846777897163456660) (lf 12885426183) (lf 846777897163456660) (lf 846777897163456660)) (lf 8560262142083443753096) (lf 6913040483)) (node (node (lf 2617548835) (lf 3227941) (lf 2617548835) (lf 2617548835)) (node (lf 34638576115755) (lf 116558433779736) (lf 34638576115755) (lf 34638576115755)) (lf 132505178595529) (lf 7584161833))))))
set_option maxRecDepth 524288 in
private def p2438095 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xcb61ec83a683bf07740138025004600840ef8b490e86377459e863515122654507828b05220cb44008b5916721a7c304877a9b0b36144cf8b0112361f843ff880116b22ce429687d50ce2221c4548723129a2d826eec6990e8619aa6d1c26900b22c6c3298b3503c20f7c4b18da3075536c65a088fd1b6236745924db183ba016458d8db1166a07841ef896316c211ec6ec87e91bb72d646dfc341097936c60ee81df169237643f487ed16b2377459c4d9d8fde246a12dc25b164a240402c8b1b000236144cf8a3b07260d3c0bb89e1130227ac48d87e10ffe1fbc4008b5916a22ce4329852d03c21f544548d9792c62d826c2cb1d162e009c01280230042283454382910fc21ffc3f7880116b22d4459c852d1b221f5459e88ad115618d430a8097168a1d3c338425b83ba016458d800104b60d1c1a78b29166205dc4f0898113d6194c59a81e107ca10b44ba8df5097d28e66dc8b4c87231f8c48d425b920207741c98a3b133e28bc1c8825b16a2194c59a8267004a008c1b48b2907ca1efc5b0895912c22d745ac843f14070d0425f47bf963a2c5c3df87510ea6025a3dfcb1d162e19c429a87d3012e11fc4ab425b92361f840ee87e90fc61fb412d8b59169a2ce459a83411bc22d24012802306d22ca44b583e51b090e4648d87e107222d446ce86538ca6376a3ddc6990cd5194e4b68de48723246c3f0802500461fa43f18b59169a096c59a83411b7d096e3f68b390fd2377c5ac400581f200141c8810304b62cb4592824708a60eac1ef849b1669096e07c80050722040c5968b2504b6091c6eb83ad07522ca41ef8349166a2cc42428dda84b704c409980050722040c12d85208613105425f425b91fe1f845968b25048e06f407c805916360094011800300022c546eb8b2906d228bc4cf8a4715262b84580865304b62d445018a05130226144f589e302ee05e430d8d970e521c946d881e10612105c201465391fe1eec3df88f90c36194c5a2894d124e2d82504c99d14710e460028b25037a000c0008b1516820e446f7810f13aa26345048ded04b537be1c88b41000a04cc098838b1bdd37d61a08b589bdf1f8459282471bda2d446f78d9d966a37cc5a687f71b3937ce3f08027004a008c01087db0fae14342968b390ffa2d641a088a91b7a2d8459483691462265453989590aa22d742f98df190da23aa6f7cb510fc2091c3ed87d70a5a2ce43fe8b591152376a6f6c7e103ba1fa43f187ed16b22d3459c8ddf166a37ae1a08de11bd32d246f3c96312d62d846f2c91d16b9378e22080749bc32c7458b801f0d3e1824474877b0efa23ac3a0874510de21c404b8075064e06cc25d4ddf83ba077c5a48ddd8d3e18243bd87431bb725945b04391800a04cc09881bd0006000458a8391021e27544c68a0904b6376647e891a9baf0f6c1d44dd58c6a374e4cd8a8e9ba314343364dcf8f3e373631a8dcb95722b7c5464dc986d2371e5478dc5956228da6e1caf9151137066a68a349b7f0da45948dbd87ca08ec1564dbb96062c026dcc23b06ed36de3a686709b6b14543e14d9f8efe1e7a002c0f9000a367c0818b2d0fc2091c58e8b170ffe1fbc4008b5916a22ce43ed87d70a5622a4456809716c20eb423c8db392ca2cd26d8cb1b00062c54041825d137a281e5768a069b3f00141238b4114ef1fbc6cf8b5094db267c5234005800a04cc098852191fe246a040c3d9075100160998131037a03e40008b150722043c4ea898d141229b45a08027004a008c010800500062c5448d88ef11fa2d4412e80810606148414a8a0f142a26544cd8a8914ee18d42a98daf967a36b659c8dab8a5a36426d4c50d1b21369e40784ff0afd36964cd8a7687230e4409981311235368e23d8b609b43146c32b85d90f85367e3f088011b3b2ce46cdc52d0fb529ae5768a6a9b33242430d87290a36195a6c3c3d91b0d365e32b8d958a1a1f6a6c9c6150c69364634d866c9b1f20143ed4d8d915223a26c5c69f0e861dea6c4c6151679361e21f84be9b0b12fc6c1c43f16b9360644987c29aff0d2420f83649afb2c0c55f4d7b89ce1e7a6bcc77f0f3935de07286449aeb140431e837d087a35ce21d80749ae3185447c4d6f8f661ebc2e3887100e935b63d987af0b8e140a6b1c5ed1ac535ae45d85ed012d35a63c088431065359e19388ab012d35963c0884710612b2e5818aca9ac70c9c04b4d618f0220e26afc88919b5357608481071a51356e60280d3187d35661c987c51aaf2904562cadf1589355606286329aa708543da4d51818a0da26a7c4e10f3535364cc8ab89a97040c1ca4d4984a20e4a6a2cd451525351e33986691a0935164cf8a869a871a8c3364d4195e627b269fc9bb135f01844c289ae9a7b22243e24d3b92fe002269cc0d51a6f0024030897f15e226b269ac00915022bc44bf4d33960628ea698c7f30f3934be435886900e934b629686689a5724243e14d2984a60954693c0090106260c57989ba9a4b26ec0414d23932e2bea690c11b0cd9347e13487da9a3b03ac3234d1b81d60dea68cc23b0f65345e62187e9188d34561e48c4e9a27313c688c3d31829343e6878cbd0d26325a687c67d0d02326a686cc510d023152685cd09189e0f246184d09876e0ef461a4d079a0e33943f48ce89a0f1f8c3f98cf09a0b340c654867d1959340e34486791979) (ReplayFast.packedGroup 6 0x9a43eb449b8f3e0b2e70d8a0e827300140de80f900b2000458a8b4105960e0408789cf13a226044c28a8113c605dc09c8b1d162e126c1d783d7079e0f545928b29166a375c132832d08f611e45b0809712b2258c4b08b5d16922d6421f87410c020d041bb8671053a28e62f688e88937008c010814513b2276c4ca8999146229d44c48b290ca62cd4196847b16c2258c4b0849a931300940118db089372d2458e8b1700ba2c6c0138021065a11dc23c80970b9a1d042fa86710a1a14a42a88b3888cf14b43ea44018fc628e209cc00100b206f458a82cb0702043c4e8898513c605dc4e98989137a2d0407c8b1d162e2c6c01280210ce604e434886950d2e077c59e8b4916722d846c8852d0cd617ac5a88745012e0c04041889b08ce114c20083f909360e9c1d68b3507b20f7c1238b29164a0d943f78dfe88cf2c7458b86730d222cf43358697167236442f5869516921d1404b872303be2d8447d802500462534580899f145e119c23b832d1b622ca2233c1df1b662d821c7c025004600840a2836d1b5e27621c6c323012d0e26397889712990b2e5a08005037a03e40118021165a194c59a8a77070a0e341c78389059605144ec89951512119c4ddcdf916c1119e2308e168597114c0b780591636000458a86910d2a1a5c0ef8b3d16922ce45b0846708c22cc40bb89e3130a26ec04185cd0ce62c7458b802500463644335850d0a5a14943a28b51012e226c1658b2906d228bc4cf8abf122a1f22165cb17003e10b420982cb003a039406149e180b60164000817713c22604527842a9b5f2be45184a77800a03e40118021120236bc12383870716384c0a289d9132a2a246f98b611bee1d0c53b8b391c471a7c3354e198fda246a6f9c2471c322ce453bc91b14ee1fb43fb8b2516a237cc5a64e1992c62d2434f8e19167a364c5a28e218e7219aa709ce130ce61a4434a8697167a2d2470c8b389c3f182440a834111d1386658e8b17003e364433585eb0a5a1d145a8809704a22c9419a895912c22d745ac870b0c1220543be864111d607c427d8e149b5f00146d783c31c3138765398e1b95f22ad270cc023004205144eb899f14760e4c1a78b311c3224a45b04e198042008c0a289d7133e28ec1c9834f1c2f2cc44ac892316b936be07c81390d221a5434b8b3d16922ce47098673163a007c4ac896116ba2d646d7870b0c122ca43be8641087e07c427d89451c2b21d403a49dd956227726edcddb1681384e0ef8b609c2322443e54de989f619026edcddb16ba077c4af8b609bb7125c339812d163a1a4434a8697167a2d2459c870b0c8219146c8866b0ab21d143be81a903e9077e3488695167a37745a4413392422d12002c1bd01f204c4099800503be040c3298ddb1bd1382e2c584d69bb72cd459681dd00b22c6c000875d03c227ac4f689f1130226144c689b913c229545538a2902ee05e430d8ddb08f62d84395847b16c2382c4ac8b5c9c17077423d8b61120a114c01280231c1637be58e8b1708ee11e404b801f087e0f6425f837707520bcc106829704820d1413a886d0c02200c6b388e09bb72cb46f78b5d1c222564236cb35165a0094010846d060a0cb45948d7f14622654507828b164a25a46ed4e1191fe291c706c95916c1291e59a805b16360094010832d124a2ca41d38b55083e35fc1a483df123628bc5188b25133e26543ff8a47141e100c14582bb065d37be47f861b0eba2cd4596805d00b22c6c0128023162a24cc7078b29069238341b48a2f146e267c4cd8a93153e2a3c70386f91bde1cac23186c70cae17440414e0f887e0f6425c4e0d8c3624745b0872b1c19376e1ef8dda9c1b23fc0128023065a382e594834906d228bc4cf8a9315c22c0432b88f9129a246c28687b9110e1f843ea8b509c132b143e34e07804e008c7004e05915e18044734e038a0201d2700c6130c6937fe51a82911bfb26645094dfb91f228bc5818ae09bd724a459844f589ea19026efc87900e9365e10782d0893706f402c8001162a116422d8177021e278c57989d083bf077c2298b41026604c40de80f900b22c6c012802300022c546f58b5109362cd46ef8b2d021e0cb44e789d1165226044c289eb13c607840bb840106d228dc4cd8a8f1bf2365a6efc45303ba06f40b780f9163a2c5c48083891bbe2c9448d87e10ffe20045ac8b390a5a1f5445688ab1152025c5b081db0e8a258c5a44ddf966a114c0ee80250046377c5948369146e266c5478df916c211844b0895916622d645ae8433068212ea6fcc927168a364c59e8ddd1bef2d244b58de49bbf2cd40ee83e51bbe114c1f284bd09720d0421f8b5912de2d726fac5330ce137ae09881331b3a2c9424d8dea9b3b23f46ce4deb966a07746ec87e10fd21f8c3f68b59169a37ac59c4def923a2d826f6caf915ed377e59a845303ba05bc58e8b1700b22c6c0008b15169207844f58981137227840bb846108ba2d8404187430b9a076c25e8335012d364e01380231b2536c61a483689b5f0094011834706d20e4c6d1cd33145d096e4ca8ac083bf2d040028133026206f407c8001162a096c596810f139e26044f58db103be2d426c2c7230cd5077e01280231b462c946c288ef11f62d840ef8b3508f60cb45948daf11e20da26d7c027004a008c0108a31146e26544cd8a0f151e0a4431a88011b5d)) (q (ReplayFast.packedGroup 6 0x2a40538d8c9ceb26b40304e738152029c3f087f31cb539c639187789cdf1c8c4a64e6d8c2639ae06986329cd325ac5ec4e678fee139c3cd4e659b9a1e6a731c6570c6a143426c85789cc30f3c48d4d3b930234ea72fc5170cad397672a8bbc9cb723ac5f44de58fc2029c5ee8de50fe62fa272cc95917e1395e5de8bf11cab11ec25e4e53814e02944b68bc51276256420a841f17e212ec23a8bc09ca323f4727c3cd1235393606983669c97246c1d784be9c93139c723c79b1c8b372c3184e4385720af436486c702e205d42c385831a6d350e08d8d429c7f23b41118e3f1c8337043ce4e3f91e2034c11183cb06d1113626985b90a11112e226806f089538f610683a106f5359e3038d669c770f7c71cc2690565378e2218de29c6f170c2df87ac9c6b22b413687d69c670f7c1d24e2f83e21c443bb446d8a6a11b2715c5c900ea1c444414e1582fe1b5a703c5c50a0537e62998df90faa19c445688ab0246025a6fcc01b0a661f543ed88ad04e537be2e285089bd722b44744de791522f826f2c06500ce02a444188ea9bc31f84016802f16761fec3d98b4e9b5b0f2c02181449b3f0d1c1a48c4d125231926a0cd41193e1fec6134d418fca1f9c60d4b458cd615843384b318392075425d4b1788fa22c44ab4b15915e17fc4744aa787d607cc0b54a518d561dea523c43f06f128c629587d4942723ec48d4a039202246a4f6cdff06d1273e34e866c93871d043b949bb90121f5a4c6c1f31405262607586a702cd26161a084b68f7f097c15846f984c20ea2329cadf14e915463a085290cdd11b645587d48803200448d438f9b8618da145c2470751077e5818ab282672bbc54b405d9a8a195a02dcb03152501666be8ab2800b01645a8400181f200040818b2d000a0f5c1e783d5164a2ca459a83af1c2901666cf8b4c800b00040818b2d0202077c00280f90ca6016c5b08de5165a2cd45b0847b065a2ca46f38059163601741c781dd03c227ac4f88981131a29545148b2d166a2d8423d88ff12520eb4598824708da291a02ec41f1bd5016e59a805b00b22c6c01280230042258c4ac8b4916ba04cc594805d167a381c5448a8f132a266c4ec8a37028a0db44c481e1085627b45798a5080bb2d7402e80591636008c01086251242248c5a28b310c361cac4c48a2f1462267c4ca8a9f13b21b240a286f903c235045534133804600841968def03ba05144ed840113322c94509828a821f23fc3c387e9003f145c3e140019682077c07c801f079e00045b08df9151e266c51b89891bd5000607c81df1682007c0998b2d0ca62cd41e780591636008c0108001162a23ec2a8899513b205140dc8963021d15460138025004628c4544898906d22cc447b8a4f0c6a0f7c59e8b250f7e246a099c3cf03be0094011802112020d1c1b48a31146e26544cd89d914e62a3c0a2891b03be03fc07c865313762cd40ee805d00b22c6c013802312c225644b18b5916ba2d240f089ed130a2a9c0998b510aa2270c59e4551804e008434c870b1b5619b43be8551167104ce3f08d9d0fc61fb45928b4d16720d046f0401f803e2cb43298b3501f22ca45a0832d08f62d8458e8b1708f211dc04b83d9075204cc1eb8b2512c225644b18b5916ba2d243008341087e1d041bb8671053a358c4744133803e2cb43298b3501f22ca45a0832d08f62d840ef8023004225644b1813316ba2d240a281dd1bdd043e08781e1139e2bc44f547bf8fde20046d6401f81f2077c00f8b611bca194c59a83c312022d0401180211c5605144b58b490e86246c4b487e116b21efc7178b509c630f946df47bf9152255c23e87bf0fad38be0ee83c31202246c4b487ed16b22ce4716c6091b1538ae4ec8995151237e200fc1df1652194c59a83c312022d040968b1d162e008c010801f026605140ee896112b2258c5ac8b5d169210fc6c98b25009a36745a8891b0fc2200459c869f0c1238a6296857c9b270f94501413393b22654544896112b2258c5ac8b5d169210fc7148b3d1b2604ca714cb1d003e1a643858645128a03b46c145518a1a17cc2a84dad9b5a2d42713c42d06ed270e31b8d930ded264e04189931385389620f8404957f2afc5818a70942f134429c41df8d0a2d0450b81df1669376e437807483bf03e40ef8b610d2a2d2434b8b390d222cf43398b1d162e007c6c8866b0bd61d1404b896112b22d645ae860906721c2c3be864103e213ec2ae807510ea23aa50bc0f91bb526764ce8a1694232bbc50849e195661e7a09ccdcd1af5001600281bd01f204e40818b2d0d0a27826cfc027004a367a70bc4ff0f5927863298b3513c20ebc1eb83cf164a2ca470acb1d162e007c1968dd708ee11ec23c8b61012e25844ac896316b22d745a48341087e37bc300837703e20a7411b80751c1b21cc4754d6790de23aa4f0c653166a008c010814513b2276c4ca89991462284c2008b2505162ca44c4838f166227844948e0c85170f6458e8b17004a008419683a908ee11ec23c824716c2025c148828b12c61f843f787ff06562d245a88b590c02359c47444018042008c0a289d9132a28c41ef8401165226245278b309b0721cc70a440187be23fc1968dd7123611ec1348b6116a225646c184009c2711ec1964df79a4628ca6f9cd23151536ce3bf87c29b63145c53bc77f0f8d293e23783a693c7) (ReplayFast.packedGroup 6 0x26644908bd4933302a40528089010a1adc4cc863b0d321d6c3bc49998d6e2fc406288fb0f2219cc05480a501460224042806700c62c7c5e680f10c2a0064754850917921a7c5e8875b0e561de436c8633150e2a344cf899915262ae432b879d0a1a1f842bc4d8d935a21045f2884717da210c5f4891d025a02a40538089010e019c0318b1f1cb6239c4a288c5124218ec40487cd0e3203c4358875f017a19c24d6cbe50ce626b44238bed1b1a0dd41b88ead1d5d36365f289ad108e2fb43398bb9079e3a945f2884317d21f8474849ad882a04b406286af17ca1e043398063163e26b45dc80f7079e0db451a899915721e743f087e30fe61fdc5f08be9179236343528eb397e23ac64b18bd8935b10545f2878106ea0dc4756879d156e265c57d8eaf135a2fb436c893a9d5f10fc5e283d51d4b3a9448d4ead814e028c3f087f9056a2ed2754ce6709ce373273bc8910f85395e6f9893a9a470d3c1ca49959a462ada357c6af132a2b0451e86731cae2f1473b896d17d93a9e3fc8bb49cef19cc3578995147a2b0472b8bc5042a2f943c080a701463a9473b8be10fc6246c1d783d507a625e45d88bb517b20aac35086ab048e2f445e48e7d8a2e1f1a73bce7712360ebc1de83d31cfa2ef2752c8fb1d1139f65da80a7014609a41554e57842a2f9405380a51cae39f45da8ea511f624045f88bbd07be3952752c781014e02940518ea5075e0f941ef891b17722ef43f087e30fe60d1c1578be117d2091c6c6839317e2114c23084bb08662f02752c0a7014a028c15582b5048e1f8448d84bf087e2ee41db8e83177a2fc41348be11d3b22443e24e7d814e029411187f9177210fc725843f014e02944808bbd1ce70f6425f4e57842a2f943c08791014e0294033806517da220c7398bb50446395c5dc88fb12022fc45de847b07b212f2739c0a7014639cc47e890117c22ef413483df055539ce73980a9014e028c48d83af12d20aac15a8be9048e202c4738be1110e1f1272bc0a7014a1fe448d83af0782256472b4af78db21922357c67315ee23fc73e8bb50ff21abc746c3af1235346e272879a8d5f1abc57b88ff1cfa2ed43fc8223177208543398d1b1d193a66423893a9d2b11541ca4ab58152029404480850ef22474544c9210eb526b63c880a9014e0294033806517da220c4b5896d12b225a45ec8bc517e22fa43bc84bd12aa239a357caf711fe39f45da87f904462ee410c822115c62ad4544821517ca19cc5e68e9b0d5e2f644d68e9509ce2f243558e8d97623a2e1eb891a935b39f45da87f915ee0ebc37749818ce6246a377c6730a411abe5e6861311fe193410a86730eba1abc3778633018a0dec1f38e9c8ddf1e04309867316ce2c7404c86ed0dde2fb403089ad130225fc7458e9506ee138421c800917820d5447c4e8b82be0f741be8e8b17792bde73e8bb50ff2088c5dc867317a22bdc74686a11d493a365e88af71cfa2ed41118ab517ca1e047538bcd1d1a2fb44238e6717921a7c7344e8d956a39f45da8223044208645e88af71d4e2f345d887f917722a245f287810ce63aa41b88e9917b21a7c5e48e6709ce21047468eab8db22512754cab51cfa2ed410a8223044208645e88af71d4e2f345dc8a891d563aa45ec4eab97622ed43fc8be50f021e4433980a9014e029404380850d3e2f2473384e71082210c7468be90db21de41be8e5b11ce198c3a1843f0872206c24983f30f9e0eb2754ce7d176a1fe41118bd115ee2ee43398e989d4f2f445da87f9177219cc34c8ea597b23a661d7891b12f2240474c4ea384a21f1a750c9631d113a665e283d917792bde73e8bb504462ee457b8ab5042a2f943c08e9917da211c75086991cd13a865e683771cce10545e4893b0d3e1bb45ec4e9f8782280a74cce7d176a088c5dc8a89042a3a6434c8bd906ee10fc74ec97917893a661118bb9042a2f341bb843f178a3a4c74c4e9b8f022124274879a9d3319cc05480a512f22f6434f8bc909ce18dc31a86d90c2a1de439c8bd49d1b1e043cd86370c62212430b8e8c9d2f28ec58189d69d2b184c31a8e93818a0dea72dc0a9014e21044218e5a9d1b2d9c58e80990192034469b4e8b88722f04742c34f11f139f673e8be115c62ad410a8be50f02029c0518e8b1d1a0abc1348bbd12023a3c15a8be91b1a2fc44b28963178a2f641f28e9117721e6c1a387f711f22f2434f86a51d093a4605480a7108223aa747c78110861fcc3cd4e8d8f021f84405879b10862fa2745ce7d17c208543cc8e8a8a8b196c2a28140940b0024502898395e6260a69fcd3f01053a2e33980a701463a2c5f4880b056a36341d78a1317e139f673e8be91d1725a44b08bed1d1324745f84e87868e0e5241cc839106616a42c44e7d8f6e2f9405480a70112021c3f18e7d1082211c4738bed123a2312742cbcd0c262f42741c0a7014a0f241db8e5d17893a063f186731cf539fe06783669c03034c7004e7d956a08545f28781014e02943cd8e7d1792139c5e68e7f075e3a047418bb9079e0f245d88bc50d4e12f45ec847b12c62fc2741c3af014e02941bd837701d62ec41ea8bc5097a10fc23d8e5917d93a061d78bbd076e0f0c5dc8d1b176139fe3398dd89cfb19cc05380a3102a0ad473dc3af1bb10e4647e83909cf30f241a4841706c939de3f087f317d236344b28bf09b1b))) (q (q (ReplayFast.packedGroup 6 0xf41c64f13866e22c44744f11805600bc3234e638d0e18547314f0f85ea1122786c349068e31326b8c4e71ae21e6c6a68ae69e13088c7848a3a9e1707543384ebb8efe1e046774e85921a3a1475d8ea893732bc44dc4f099b820d92783c4d30b353c163e180590f353c0e47c8ebb0cad3c06015802f0c913bfe2868ef893ab020c08589bf15b2275277ec34906c93bee3188dcb0f3d3be607c865a9def12141d64eeb92123baa778c3471a952a2e5778a8a956f2bbc55b4eb59dde2fc47788eb49deb1a6c6964ef386fa2ee2778ceef17e2018c37f8eb0948b296c5224eef924e018a776c96b17d93a9611d82aa933f006429981250ce11bbe1f584b480c71c8405480a500c6019c377899f1d493bae32b87c31d972b1454c499f9d961c2c4cf4ecb8e4202a437780a500c6019c7654edd84c61f5a765c77b0e3929d656f8a750aa53a963bd87188ddf018c033899f0dde2f4434c871f0ce61a7c5e486a117623b8c7528bdd123a3b2a6e2c23b100e1eca547ca8f1b8a0d9a765cbf11d963b464b08be89d9723ec77180a9014e21b44cb88ea9d7f3b443da4ea58ce61fdc7524a979086361a377cbd500c6019c377872b17e22a5c48e871e9bcf203c4754d878f021e726aec3951aba0e4a4dec9bd01052a5e5ea86ef0e562fc44cf86730152029c352870b17922fb476e896917d214844cdc7e11bcd250e28b865a8ddf267c5ea861b0dde2fc475f88ff0ce625844b2895917d22f145f6870b179a266c3558bb11286265e3f0891a928702a405380a511d63b2c4a188870976114c4a68b07132e2bbc0698a9717723aa46c38bbc93371934339899b0d613b9640187ac9d7f1bbc5f8899f0ce602a405380a50db20ebc75a870b179a3b8c5d886ab179225844b28be9178a12fc4a1843f11d62ee41e68bb51022202c75f4ee387aa0f0c1e78bc5177a361c5dc4ee181f2058a377c99f0152029c03180671dc21bbc3f0891d17da1c7c4b486a517d22f246f3c8e90fda379a770c91d1dbb267c031806717da1c7c4b686a7178a39745d84edb9152394e23d8956933f018c033871d1d623a223a6c61b1d511c867708bed1db61d345e887210db2029c052806500c625b44b58969178a2f645f486fb0ebe2f547718e53133e3b745de847b097624a41ec84509dbb186c47f8ee51dd5394e1d788ff0152029c57a8edd1772394c42088eb11ce1f84451891b17ca1a044238bc9101e2f7276ec3af11fe0f9c1f28bb1176a1a1448d88011dba2f22775cae111f20d3c5e0c92917813b967728ee99152228c5f0878717c93b961d788ff0152029c47487e11dca2f24773c68112353b96404880f17c21dfc5ee4ee3814e02944a984bc9dc31d343908089010a1c1438587548e9b1d3476dcbf11db63ad276fc8871082239a76ec0a901461f843fc857f09fe2f7276dc72101120214382870b0ead3b664448ed78f0e1f0a6e8c0f91ba13b561a38364935b14344d64eb3818a3aca769c0e506f93b4611d881c9d9f046c4e74eb787da03ac1f94eb389b2191a51dc2231af11d36033874d00c61d0c48e871c83bf077c51d472180ce018c75b87210e861d3438c47218e423aca766c2230f3d3b2e05480a711d13b16420879a9d4f034c1b44df184a21f1212dc25111f21f1412d8ae296032c1c51fcaef147d2b0e583879395de2b0a390c6d9179a1c845f88eb70e722f5430a8ec517721c8c3af8965178a2c045de83b7068e1e4c5d888fb13361a345e48df112c22fa47538809102a203c5f08bb517ba1dfc1118ec391f22b844cf8a2f15660da4317879e9d4f02a405380a30112021c2be88eb11d214b442e88c49be302a405187e10afa14b43338be1154e1fbc5da499b91f602a405380a512361f844b08be911d6250c43684bf17ba0fac753479391f602a4053869101a63b1c31987e1150e2a3c4cf899b15c228dc47c836912c21e4c5f48df117b92c0647d86d90152029c0528ec31d962ec434880d31d8e18cc3f08a87133e2c044b08be911d623a44a188870976114c4a64ecb814a028c764c11b07c205aa761c0a501460ebc1e78ec29d8b2fc4390894112463b1405380a5010e02146c3849509753b1e348891a9d8b25945e24ec397623b0608d816a9b0f029c0528d868e433adc03380630e421ce438f4e83875e3a0a75fcbdd1d722f8275eca9b1562290a75dca9515f22b8a75cc9090c26145c27386571a8a18c275bc089010a019c03186d10e3e24743ad4eb592b22fb272ec0a7014a0ebc1e18e5c9d5f10b424a405d80ba3a42756c3d708013aa647f81030cb13a863fb891a9cd32a1c48681031527267c5498658933326641b34e6389ce18c26f2c6130c6126b644387c29333016c51749978c2602a40518b01160e267c4cb8a87152e398a0afcbe50d5e26645d8815f179a03143c08673135a2f6435086ab17a22f2430987f709ce04e24d6cbe513322ec406289ad1d422fb20afc15f0ce61a7435380eb0d522f445ec8bb9179223fc3fb891b12c63a0c5f849ad8f02211c4d68bcd0d4e39a24d6c67312d62f6435086ab17a22f243098ea8933319cc4d689991bc93a4630986329bcb2fb403380650f22220c05480a7014a25b44ac89691bca2f145f88be9097e239c1d788a91bb22f824ccc91d1331396e1e183909b1b09bc3ef4ab984de1f6a4cccbe50f021abc0968d8d1d66) (ReplayFast.packedGroup 6 0xbe41204b0386920f14111836495f30bb411f4af3844235e2578c7e71e112bbe33b8eb895db240c708401d96b60072575cb4315d52ba659f8ae895cf2cdc5734ae5965e2b92571cb5f15c52b865a58ae095bf2d8c56f4ad996ae2b62558cb3b15612abe5958aae954b2c8c5524aa196a62a8254fcb4f153d2a6e5938a9a94ff2ccc53f4a7d968e29f204bcb1f012d296658f8a58807300a401c405180520142026c0290099013e014804e8043026c010404581360112024c09b009100860188020808b00c402240498062012204bcb19012d005600a80968027004c04b40118022025a00ecba500392bae5c6801c95d32e2400e4ae797020072572cb7900392b8e5d4801c95c32e5400e4adf975a007256ccba100392ac65c2801c955f2dd400e4aa596da0072550cb9d00392a7e5cc801c95372dc400e4a7f96fa007253ecb91003929665b4801c811b023400e408b8116007201fc03f003900f601e801c807300e400e408f811e007201dc03b0039018652c8060801329640044a2b94b228aa4d5ca591355020e5578082931f2abc4c74a61955e29f24f9caaf13e526a655789a893672b644d9499195b226424c5cad9131528a656c8a28934f2b644d3498795da261a4ffcaed13fd274e57689d293972bb44e549a595da26924fecaf313f929565788a5494332bc450c49f995de27e252fcaf915c527a657c89e8938b2be44e2420b95f2082a05dcaf90175297657c8aa094932be452449f7960627da4dfcb03137d296e5818a9e9383296c4e04a4d94b629324efca5b13bd271e55889c6833f2ac40cf49b7956226da516cab1154928865588a9a899f2b7c26748f995d623e250fcae911f127e657288f893ef2b8447c49f595ce23e22edca7f0bb5133e52f84ce93d3297426749c794c2133a1abca2d06ad0ba651082e8938b287c174420b93ee082a4e0c9f9041526fe4fa820a833f27a40cf40bb938a02ea4dbc9c70175020e4e08082936726fc0414061936e01824d8c9b100c126464d9806080132644004498f931e00224c5c98b0011261e4c380089f671fa43f087ef185608ec3f68ca309fe1eca6aec90b1ab93ec63c08d709aeb00bc6ba4f058efe3c12724c7e51c9137e600a8df89b4324246d04d29806a34a2797c3cf1d8d267e00a899e92ff00944bf4f2d921a3cba087c889021d38463c38e109e3f00fc7964d6b87c23c7a51dc7e71475148633c85208a3f00fc6b5410d80660432197c09f065d078604e81e081b3008c06c4227804a089a114c0250451042e019810a84b300d412c4257806a095a12ec03504b9147601b851c89db00dc28f44eb804e13b2023c02709d500860108046808b008402245f5814217d2024c0210091035e01180d69e930f947a44f1981523c6250bc03f142d381e0178e069bdf00bc6f7453f807e14fa29bc03f0a6d14ee01f853a8a7b00fc29e4539807e14e2283c02f0a0d014601c80508c2302a4308460b8152182a307c0a90c1d1836054860c81df00ac07740f3805603ca078c02b01e103d601580f4868b029c1a24343814e0d0a0fac0a503e907ee05281fa809b00e4026404f8072013a0fbc0a503ed358e01f8d62824b00ec09241278076049a094c03b025109de01e827684e700f4139412b807604aa281c02f0a0503de01580f6848b00b412241f9814a07e213cc03d04f109d601e82748a1300bc2844505805e1412285c02f0a15090e0168242848300b4120423f805a08fa7a2c0a51e893c1e2dc8f069e373c7478d444d805e11324bfc77f0f121e2c004822912fe2bc44fd4faf8d0a3aa27d6c04b02d53eae2fb85769f53258c6564fa78a6a1f7a7d2c1f30ef93e8e3bc877303e61ac27d0c1ed097d3e7e2f785e111d13e7647185e311d53e6e4b08cb49f331fdc64a4f97809615f27cac929197225644918cb695a32b7c5684f938a5a1a7c2ba4f91853615e27c7c4f30f653e36025816c9b2b091c6ca4a3395de28ca566caf915993e2e0d084b89f1313f43d84f878d2e246a7c2c61b19513e0e30387789f03217c4308074937326e40414f7f8e8e255a76bc5171dad3df6189831107253dee05f83789ef3033c21483669eef06741b349b580c22abc4da4f758e563dce30d86569ee323cc3cd4f6f83621dd27b6c6dd19553dae47185c311d13da64ac8cb69ecf07c425d4f658efe32ba4c1c983001129965768a649ec710547b0c0c506cd3d7e1db891a9ebb0f0c48d4f5b8d0a246a7acccb71eaf25ac6564f558096058a7a9c10317fd3d4610a824705593d3e025857e9e9b242c129878b0f893d2e2e185769e9308ec7134f478a4a19a27a2c1c7034207da7a1c59709ad3d0630d8caa9e7f18244744f3d89fa1eb26edc24701f20eaa43ec8711bb521ee43d807310f93cee13483a49e730d3c23084049e6f3cdc483890d19913cde62a890518c93cd647f890118a93cce67a890519813cc613783ac892301c4037887e891f1244048848e9e5f040c341865a9e5b120c6b14f2b882624b419082d09e531c5438980749e4f1c3c38880749e4b01c403984489e4707642494f2186f60ddc0d780f09e3f11e408b83a69e3b249c4978c7c9e37335c4948c6e9adb35b401787b29e33170c3054e498efe392278bc3b9069e391e22a83928d0f18543438e4695c72b8c47c4d598f0e356278ac22f0f5d387670e8552871b)) (q (ReplayFast.packedGroup 6 0xc3e1ca830f072d44ee30e850f0cb544e6063834d06cd380e32286470366380a6b9cfd11ae544de4099135809615ea69ec7871a7944ce3d387a90b9544c63918772a25f004c00a803a9b4f07cc0b6464b901e369c27f80290c961ec4386887ca25b22843eb512b8c3627da894c2151afd449e30089c2a24b17b450b512389b21902890c369223f3704554511d8a023b9288dc6070ef944660f983e102d9445e19f84baa22b18543645113817a03ba888c33f11cd369e3048da6a21f1c2c37d8cd4a21b19e4825510b8fe63092884c0d30281441e4ef8a9ca20b12e418b910385ea0d12815c1f3205544060ba817101b140ae1f0902aa1ff374c50f50fd83e61dda726c3c71c9943ee3098c1ca1f315742688504a1ef1bec32250f58fea2a5a879c77721e31df42f0860c952f088c54b50ef9b8e18d2876c7450e824112875cd4d13e943a60188035172e439e11182909d6b02940548eb50ef1377e43b8ddea1cb139c74750e3a0aa088c5ed50e183e60f8425c50df923e248466841b98372078286ec1a90ef94356271854e8e431c8486a50db805600bc59f870b0c951c8605280a90e421df286cc1f30d423b2286bc615069203340ba89b6a1ab0294054877aa1a71c2c32250d1806e00cc32d4303852a0a44181832ea19f1e1c52f50cd8d9e1b1c0ba81710dc234da865c6e10c61432634f90c78e16420a696c69f1a5943163e188f30cad430e1288fd6a1831e2c12587c4a17f134c2dc8504a17b201470b50bb8f1a261a85cc0c50c9142de34d8640821b02b4086508b8d3a1912182c30505250826104908aa16b0f2c72650b389fe191a858c61d0cad42be309865689db29a428e44cd899a13b2856c5df0c1d42ae42d87aca153200c43687ae8dbf1b7c0b886c8a14f1b242d386cea14b074c06150a384e21f7a850c0f90281427e13583a49eef0d247bb509d900a119a7bbc41d1eed426e10b83689cff0d2420e8e7e88cb11942318d24a13321545794ffd869e3ff284bc5b70c152ee65dc8011002a004c55750958cfa33227b6c6ed1ed9424e0d6816ca1230f848064aa98efe1f9c3cf46f58dea2644554508f80262a6a7f8cff101b1423619f88eaa11720a4160508989fe1ec2843c11b02d1421651b89dd0281420e27f8640a1033bf4805907f842e34da05ac61f016a196283ec4f90c81186630c80cd0c6541ee56289f4a0f3175c32b50778f02311283ac4e70aa541ce4048466a0e3224466e506f89b21eca836c211059d361607c8d84a0d7140c3da50698c263322833cc9308aa3192832ca8f1d21418e3c0906193ee2acc3ce505f8236416282ec3631af5416e82b826f0ce21d2c82250598d4614b4336505784de14d482250558136027c14a4f7d860e0c4414644c98992297a26fc61709be18c24e9c3951efa274c08650538c6213643da505189ce1e8a827c4e70c6d413630b878d13f1412e3098658a0930d2420e80d506cd411e0e684baa08b0054008803ca087010c149504190b640ea81fc8670f6940f60218556a077200c3d7503984461e8a81bc8a10fa940d61e6900b8692402a316c36911e618b43cf5033899213aa818c65313b540be54586309b93034c6e48e6aa05b185c30c8d3aa057046c0b34e6b8d1639aa814c623130d216642c806115ad409e15e820aa04b2f7c5cd8d3ea047200464e4eb39c3636bc3cf8eb306d140860628646a03f1a7480ec11b0cd5406e3c690198c42297a80bc5f311cd405634e8640a0271ecc3d682fb047d404643688e0a01f38dc305500d82360e9a805c41b043e0d92804c2511d39401e311862102e6349a802c63506d2136410a87b2a00709cc00d820d1ad9400636d86329fff145c7754ffd88c20e527fdc5ed0a6d3fe627c84d69fef11942318d3e9feb1e0452f4ff382ea34da7f8c9cb13613fbe48f8cfa9fdb336465f872519992f565ea80150022004c53e4feb89d600245334fe9948a0e4a7f3c34914bd390e52d8acb1c8620ca4e9c9d313793f9601b85d109da002453746eb8dd613a43184fe38efe297a7f0c91d198d3f7e3198a8b15453f7630d86589fb73f6c1e983c918253f6e60c83cd18693f667ec83c1079a30c27eccc13076e3052581c41716053f5e1a783929fab1d443a980149fa717842f5857c9fa303b421e83789f9f040c32e4fcd9f9a30541eb8bf69f9b0f0c1e08bf29f97317c4238c5a9f93308c3498c1a9f8f0f5c02182949f8b33b43fc8c2e9f8707340fb4fc190fa01d428087b49f7f0c8419282129f7b09b43ef4fbb90121f527dcc5eb0bce135a7dbc03f007619b27dac5e70b413c262f5853e9d3b1e1c4818e9c9d73337436e8cd09c2311642308c4e975b2eb46afccfb108e33b25d6ccfb174a33b20afc15f17b92ea675d88470f352e963c0879a908b211467b884719d12e866768c2f19ea31943bf890b1d452e76016802b06f52e660eb8126972b3af41cb4b9197221a4c34b8c049723326c34a8bfc971b13ec2bb4b8989e215da428cd5f19b90146051805087a30f4460a83bb17e50f461e883b917ed2116422885119cd2e16601810318ad2de65bc8cbd0d0a30125c0c647036219025bec121074d2de633e869518012dd6570867d15d52d1e00b8b4696e330fc33e8c3a96db01c40c44b69807e00f43ef46558caa0e5a57cc20f15f12d7e1118d7e968f039458cc37b06f2) (q (ReplayFast.packedGroup 6 0x203c5508b3b11fa46fc48d51e192c2477e48e8b62a3bb07d43bd4f11864609d25a1c32504e92c7e13a83ac8c972c7c015800f001a002c01686731e222d0c5ba86810cf22ac43258ae89e2319cc0368f11167e1a4459183e1210d476e3318b98a3b301b4015802d07b20dea5cec3af079a2e728ebc1eb0ee9475603683df1022466a597c86d165d474e10281ff06c9474640187b2a39f3af432d45cf8b9e17d28cad19512ad39c60ee8e70a32b1d1c8ca51cd8cf63aa28e5c6150dc618ca8e4c02f005646f634e8646a353202c3eb4fe984a23fa28d1c977003941fe36c8776843f087c83f519f8e66144c32b5183a3062cda8ccc96d166d463e007800d0016460e4b2896d238e2d8a8bdc92115c501b60368b37232e003c006800b00da2cdc48e91a8a1b71c947d745458c2619ec069916106ce28bc51b805b13ba1512547c0d30cf62a3c736504f8d1e413a734c6150cf639b43958e689feb088c72083689bc3050474b83969b4f088c3fd9182952f00bc01687e10f6505de057817680db01b45b18959152d2cce483846901fe0e52597c02f005a20443d84a97952e003c006800b14a7248c5714799943e23e46e98a090c6a0da43cc891a885710ac4c88a52952f2cbc0368b331b4e2a5c5918b63001e00340058ae323862abc1db8ff512c62d2c0f98907005600a486d8aeb0d4205b40b283eb153646cc0178029001e00340058de1123646fc5588609234615da6f0c02f00521f848cc8de0a1b700bc0168679123625843f08b5b0f662d3c3fc8b2707d6466a7facb63233e3c06005800f001a2ba435390da952f003c006800b15c62a5c574918f16961c2c7804a9796c6002c006800f15c60f0c8e18aaf08c20d3c483802f005a1a440698ff5072646f454b8b4f10da40ec3d88aa1102245ea8dec00f001a002c5b191b392c200727fac00f001a002c51e8dc31b5e0d9c20a896312c22d2c5ad91b31242251453e891f10da18545ab8ff5169d2a5e014802d048e246c3f087f9152d463e4b18b629b4f01b45cac95916c526661ca81299b460d9a04bc02b0052369a036c06d123a04a423e847f012e1d1c4cc4b2b86f612841be475f8016003400791b885ab13142c44129965e003c006800b025201b448e91bd12021c8c035802b005a24a4492892716660b5453e834f0ebe2cac1bd837d07ce12b455289990e8e1d0c3a4809716860ca430d81031f5e091c5ca518d948a0e5a4ccc00b001a003c8c7475f801e0034005891d15c64634494806b00d224741ac84511666002c006800f15c6107c597834f00da46f439187470e861d2404b8b430ebe2cfc4cc8b2303e612ec19c91ac8ebf00bc01586490ebe3c42036c129165e003c006800b00da471e48e8ae280db0034005800f23922abc1db896b169624cc4ab847d08fe025c23a8b3308a60034005800f23922abc034806d124a249c2cf8a7d23962c8c0f991c7001e003400587790c0246b28e5c901068e472c59f869102a9472e017802b0c923c4434c86a516861dac59d861b020617c41ca850d2303460452141558c2a05528e4c02b005a0dec1be84a112ad47166ec8aa0a37325ac5714a97964e0d041574a03876e280a0c7c7f5152d04a6007800d0016247457181292319055606991428253249c034800b1252063c4a7891d237211fc0498b2f00da07ac0ed91c5025205548e3c71f0d4e3c420aac7790eee1aac0aa860d11ae12f28e2c92916660d3c005800f001a249c53e892516ae2474571894f00d200bc036802d23762cfc38f87790eee1a7c59d860d120222a44678aa10f6a1e1c3f68b4f108e35c28ddc6991e2146e68dd800f00160034458801d0016003400791b8a38700ac01691c1887e0df28dfc6730d1a1a4c86d8b4aa37b0ebc1db8b9d973a2caa8ddc097001e003400588af003a46e648e896915c546de444878704b546d618d8344a367003c006800b0db21bfc53e91b18c2a18ca2d6c5ab0b5a37928d7c6a30cd546b64b4801ca357099423b83aaa35325b457151a78af22ac28d2c7f9123518a63fc8628a347199c3bd51a1914241ca3cacdc314be1e54318519f92c62d2a314c3cd04461e043ce8ab3157a27dc50483690c52246a8cec1f30979466e014802d23254666304857ea32f25945b151958e92025a8c9c3410569464645888af012d463e571918d92d62d2a8c5c7d523131f6c4568272a30f1e0c3c28d3aa30b088c890438f871e2b028c1c4e71af60da447990eea10f00ac0149086a20f441c0a05085a10a0da28c0ca211e5934ae3c38d2a9333184c33d80d313323aa28bfc90d1a9545f60b68169039207e2856c57b215a15fa8bdc251153545e630c8225043a03548bbc4e909c234da8bac6750c263aa46a28e6aa2e71e1c7754e5f9212397a695c8891a55361e34c864490cf08946c3486590ce219403a517180e201bc441516f9212196c8b6cecb0f8d45ae48485170fe2010c3e38abf957e15528b4c5190a36349a8b3c445088e01d28b2ca4511f1458e0628644a2c3184c33d80d322bf2a3c31a515d8c1215f28adc4d10a7d4566304877ca2af186c4fc5155844630ba8a9c6471971454611d87ae952f1e048758a96a29f23d41b2514d839a07d28a5c3dd16f145262d28046a28f43ac3cd514597b2004c0088ae0a287107c371914186ce371c319513f87ce389a89ec1cf0249) (ReplayFast.packedGroup 6 0x18243528772a1c31a6433450c3901642c613387d69a37214c68d5087977a004c008801515c9416e0eb8124a0af0d0447550458df6361a7e0cfb7192225946804fb792b225b46494e47992231ec7238c629f0303ac1bc4f7d804e00943d14ad780c22b5c42b47978f2e453a794c1d502492a965d88013002a00445524f27835e03ba790c88918893c066608c6d1216430a77bc56f1c0d3b6e30a8ea589ce39926b9c4c32161002e0058d729ce3002c8b34e61801643b2728c00b225d377e0058dde90cb002c4324e038016380a715c00b20ad378e00590449b07002c82d4d6f80163f02046c00b0119022e005808a8077002c01d408f8016023a01ec00b007934be0058fb6807f002c01f4b6980162da25cac00b1e5121f6005887c96c7002c7934b5b80163e025abc00b1e412d4e0058e2a969f002c6c14b4b8016378a59fc00b1add01d600580749677002c6974b37a2f23a42591c5c70a092abe4ba801c953716e42cc4a7d85da0b3a52cc43f09522c9a0c8c1912366247456f4191801610fc045808d12422c8c0c88a7d07ce0f645528a5900de21d448f894514262b6449186d909760b5c0fb82ff0ede1c2c10a823d11d62ba454f87e10c2a1a4455787811df529660058b2307b20f940c8843f0116023452c8a9b128a360c436891d1246090424a837d15c306a425d4a9b80162c8c1ec83e714b2064421f808b011a3c9c25984bb142724744918494896706b40fb419196460f6457283e5124210fc19f84b31246002c4808a9b14fa022c01f803914b229fc0c8834f15c221045098d8310da21cc46d88dd15b22a7c3fc893d036a03b457485091f62469a570c00b14b22b82591c00b14b210fc045803d007602345918341067e2cdc570c91d128a2b7c7938ae0966f21b41208376964710fc4918b23096d2c9e0d48378964724741d48494963f0f947524ae192c62b82509c85d14260072557c00b153e00fc01c84d909ce2ac430485770af22abc40a8a9a955f2a7c34f8aeb11fe1aac552867307ae4692509c96112d2471c56f464b8c1220242bc45d58cb6175432c40699af22bcc03441bb849e3df43e24097820219640dd813e80db1964738813e80d70884034c2191a6d00be3f9891a805b002c01e803b068e0d245728ef714fd00ae10e834b06d100a623d800f87be0eaa006c103027d002e005800d001e01b4034802b005a2d8c8f0896516b62b9c01483df23d100a6006800b001e01a40168b6312ca2b9c8e18aaf0c962d3c0148aa10fc6025c7288a9a8053284c0168b63120a00ac03480970c962d3c0178029001e003400591e112ca258c5ad8ae71696182440491c30afe2abc35286ab167e2a9430983cf01a601ac4508b570f021e641a4892314fd01ae006800b001e01a40168b6312ca2b9c8e18aaf12c62d2c0158029005e47845ad86090afe1aac55283cf0c962d3c5098905012e3cfc1a0806a805b2474034402b9676192c5a787f7142623fc04b8e8d00d200ac5918b368057003c006800b163e192c5a787f7142623fc034809723862abc0158e61154900ae006800b001e01a48e18aaf169647845ad802b005207cc0b1802d164e2a6a016c06d005200b41a082ab074612f2593c64b169e1fdc50988ff012e393a58fcb1f00d3003c006800b15c601a48cc475f81a647d2034c00b001a003c5718b9500da002c006800f1426025c3258b4f23b223fc03483af07be01ae8d28a9a80d31d7c5a5806d08f6284c326806b00d2002c1d3892908a212e487081c9024d284e007800d00162bac5098b4b2372002c007800d15d6284c5a58b1f92c6477a509c00f001a002c509801d001e0034005896923c22b8a509c09700da00a4007800d0016463c57390d9154a284c59383df23361f845a98b1f08f62d8c4ac8edb15c52c7e006800f0016463c573806d14262c9c1ef8b1f005200b41a082ab04ca3c04571895916c646448ca4f01801a003c005918f15ce01b45098b2707be00a45a9919b0fc2436455280971db7470c7308aae963f01b423c8123074d284e8c7827b163e284c5b14b1f801a003c005918f15ce01b43a1847b1db62c7c8c889569427003c005800d005201b457390d9154a0f5c3258b4f0ff2025c5094edb801a003c005918f15ce01b43a18eda964724748cb409780da003c006800b0ce646ec591809715d6421c1f09182812f003c006800b23762c8c326867916ea2ba47808ae312da025c57351bba3761a4459f51bb8016003400791c90d0a46ec5754097a39201b43428b2307c2025a8e4c00f001a002c5a58b750d2a472459151fd808640f42e78552a3f7073c09351f9919e1de28fbc80b13c547d63fd84e71b9a369a8f9c61b0e4a195a8f8c1010e5a412a8f7c41706922bc258fc06d001a02440918b1ea3db048c1d651eb8852033c1b651e9902a466a8f3c1eb0979025e3538096a3c7186c8f14da78446369c47a8d7aa3cb072425e478389ba1e0c3cf51e38e5619628eac60111c126864d08044a3a303e422983a6a38b186c392865896a701b447e88fb16a62d8c8dfc47b1e752e76309865a965f0f8408d8a4e952f046c3508e208c9700bc007800d001600b45978ae312d22d6c8e8800f001a002c5978ae312d22d6c4b68ae723aa2a6c5ce8a970c964712597c00f001a002c017802d23c22d6c597886d15361ec481d8a97173a))))) (q (q (q (ReplayFast.packedGroup 6 0xd1c309810301a619ec1da917f147a290c6e189dd144218cc36c806c825304a48bf51ab80c6004c00a801115c5467e29f916b8af615f42df8508a2d307546b1514980960ad28a1c04b056544f61928de2a21b048c3354de380c6378a778c7eb227939de30a910c975320845d448bf876a3bc2433c84b10cd22f64818e768e3722f404a88be8e2f1c5c038871aa19b1854866513d921646da6d3c7fb1b4d01ae012806aa23b00dc8b4510d8692450a862c7ed2405430e48490c482ab0d240aa50258d0645aa5a8cb5120493bc64868ef0878b0f148f75099920a467a83cc67b23e13f96437911c95e71f9c57944cb89963f927e3c8011f8d3f3e4868fce9cef1e1c73b506d8fce42627b8c8ad21853bce33c8e909ddf24148f14eed91fe4432774c3df23553b8e34c90d285bb13148a4420985ba082276ac31d20d929f61078a7c9da3030489e4eb589b215d2758c57b0bbe15fa750c0630026004400a8aa09d13018c0098011002a2b9a518ca311cb93a0e06091fa9cbb018c008801500262da21c6c0630719378e0098de29cb308fc3da4e4393be2a426ffc21509b21ec2691c4ff0c912fc61a7839697db0f645f4c47b07492f962308fd697c3005c11a8b5697bb0ec476a4bd9902245425e8cda50a9d2f3608d83dd07512f2600b80ee978b010c6ff8ea697832d5c904801723712ef6351857e976b034c1da8366976303ac1f4837a96cf08ec171c3e506ed0b8617182e105192c764ee8144956b46345644a618cfa4712103c11b1c25018e0318bd9040e3bb2376cdc31c361bb24ddc2610749266e00b80f4932f1154691495587d21aa40758f8c840f081c7444721802e08345ab46ed9ee218c2357c01b0a1116261a3839687f71e140ff879c8707006c29b435f88f638ca1abc8a91375081e0318eb082bf006407740a9824e46e2053c121018502963bf87c4814708341204099856a0acc10682428113186c3958e5e80c7018c5e6815f17da1c8433986a70d321a945d88bd1179225644b688ff12d22fc45e28be91cba246c05480a71335018e0af8bed00c63962043c1c10cb1021637884e30c61019e062806581f20592031c15f17da47a40af80a9014e01940338063010a2f84454880311ce2494441408580c6026404287210d562f2475a86130ce6057c5f680a9014e021c47388411c9202245ee878710b62f9204cc15f17da02a405286d90dda1de2044c0a70152239c42085170fc223fc3098e4917ba216c40887a717ca2ed40448a951582397c3e38dd90e4609441e98957177a11ec5e240899b8637b48678633127603141af84151de5021e04287210d562f2475a851700c61f8447f86130ce602a405280a3110e3ba477587c30e462b0456387791b86288436c865b1bb218cc07c83af018a058a031ceb5010a1c8447f86ab1792184c339815f17da02a405380a511d623a442088871152228c7748be117ca145c3f68eeb0f861c8c5608ac70ef2370c6f68acd219e288436c80630c6220cc418865b1bb218cc49d86b709c6136c10383fb0ba616240568e83070629841ab40859762057c5f6895917e225b45e28e5d0d5e23fc33d899702be2fb44ac8bf1015202940428eef0ef102160af8bed12d22fa44ac8bf1014e189439086af0c9a1ac44b68bc51e7e228c5f280a911d6210477488870c262d9c0528099010e021458e80890e461cf4376895517aa12ec20a893b15ea390c5e04a9393be0502544c3df1e7517662ec90788f4708d41be46af82be2fb475a8e5882bf482c05480a501461c843bc86730e462ad4420891d17e223ec54483af1dc62ec435086ab0d4e2f445e48bcd0c2625845f4886d10ba2f74357815f09ce1fdc0b187a301f22a4c5594a89923a2fc447d87210ce63b445ee8a8917a21a7c7504ed1923a2fc455a886d1da12a2605480a524161de448e8089010a19345444ea19d422f2268fc8071a3d2ad6905891d17e2029c054896117d223ac3f08721156a248434c8bcd17e223ec05480a524161de4390808501121d6c350869f17622f24771914ea4171bfc031520986f602f45ab5207875a0a941d35205908e1e72376c087010a022437686e317b21cf45ea52038d023ffa900c3b315e147fe70d8a94a3d325a45f44eb597a21d0c75a4d4b94be28f46a551e191fa386284dc34b2135477e0b6816b017a04aa8ecc0eb0c89365e2be915b0afd0c5623783d900de47240d181a9082612d449683151b2e0dda8e4c3d906f1470e20c8c4ca3770d044714e418ff6088c7208b028cab243447b8654a3730ea478883a6a34f06c470391a5803203c28cac37b06ee06bc8ca519b86ee466621a843700e9465e1bd83770f5e1ecc0d785c7232b0bf403a50c59afa016c8624e6d8cf639b28c7c327092a024c46151838d063ffa8bcc5c9036601d2814c6212051459e36b892f038e06840c447dd8c1220245de852d0d3e3e4c8bc918322ce463c284844d0b8e1f748c890870e8a1dd40e4866ea32322ac3a085f08fbb22b43ee831711c9463e6d58ef503ae1d0484388ad20e5460e8bc8bbd101214b434f86091f26459c2e28def0e1a36ac77a807503ae1d0484383331bd545e65de88090a5a1a7c30491670afa427423687db115a421c3a2866f0232047c02682630071459e00d87d50cd21f6c4568e60a29f1a3448d512f928a19243d5837ca1db) (ReplayFast.packedGroup 6 0x23fc97b92fb07ba0ea4138829b04de00f41d3848b071a14c497f8e13190607e43a3930192f232f20fcc8ff01d64bdc97d83dd075209c414d826f007a0e9c245838d0a624bfc0738e13190622e40fc815b26061ab498085dd0b2a162c48e871f0ef14c0647f930083f34bdc97d83dd25c60ea413883a709160a6c137803d071a14c497f88ff1c26320c075930501ce22e40b581f9260e4c062f8860126014c1e2ee85950b164c1a984c23d232a1ed2983c91d0e3e1dca982c8ff117214c402893039f764c064bb8cc4a5ff3f5433852fda5f2322a97dc8fd11fe330497b83dd201a122c2448ea10ea211ec645901d0d424be64bc8cda85374bdc97983dd002e044c06e83a9074e122c97d91b901864be414d837aa5f74bdc97983dd02260ea41d3848b071a09a406e80c325f24bec2958050a5f7037408980c307ba0ea41d3848b071a22e4134801725f201443ea880516314be60b181a1124e063297bd2f307ba23f447d88ff199233d463e900d179a046c138826904de4bd401e80dd20be030c02881d102c6360c24981ed03194bd647d88fd19ea09a4617827111fe332408d8bab17de23bc47684c10a66273c82f866d0ce232e465386730d421c8c0ec880119c60e346c185ef1f72335c3ea84d90db618c45438a8d14b6353488a86df12ea05d467f880319da142c3cf85a300d54bce1ee88fd11f623fc4948cc919ea40345e6811b04e211bc2418e2b192619b435092f192f2338a977c3eb03e6059a7afc7e31ebd4bb630989051e05435618b83448b5b16b486a52eb87c2293a974c80b20ad2c9e70783d9164d4b9e448878721894b960738378a5c709a41d452e18d562f3408d900d1ad615441c652df8dc61b3296ec43d087601d296dc0e900e941fe0ee907ea5b323f44808c5ca5af0f6c8ca52d5a5aa2fec1de8bf6a5ab0f541e18c4ea5a7302c1ea8c8ca29b1df48a68772a5a307a4245811703b5101e205840706a60d5421184211a6d4b3e11787b2a59b1c345ad52cb845a0dda964cb030efe37ea7fdc7d71ff61f6a963c04d0aed0b361668012a58b09bc130881ca58710c42178074a583201451852bf8b0634fa75bc3771d6e0df295ec46f07494aee60f83d319054ae61d7837b1fb14ade304869f0cda15f408a804ca56b4ad461287ef19c94ad63f187f9184d45e667587f91859018e0319178a32b018c8ca519b80c6466a8cbc063232d39c60318e709cc3018c7304e5180c639426efc0631bbd219603188649c07018c7014e2b80c638aa6c1c0631b0535be0318d6e8027018c009401180c6004200ac06300293f560318fd4972b018c5ca487d80c621f278fc0631e3d2d8e0318b6296b7018c5ad4df980c637e25a9c06316a52d3e0318b4e9697018c5a54d7580c635d228fc0630a3d2cfe0318b3e809b018c026404f80c6013a6b1c0631ac501d603180749677018c59d52b38fc608946bc82e706c94ac640488ab255f14ac3ec52ad91520d5c3ea852b07194aae3bf87e30f353b061f18ec0a553018c383870300e94a9e03186ab07d22554075864703de0dec32285c5046e01d24a1c6811285002e075800aa54b24744908cd684bb23f4480825ca40b1e0490252a385f2090a94fc0bd024e4a7c01d52a1887e0de405e812703224a7e33484d70c7a142c03880f0a53b018c1558d9b009d4a6e1f1900ca5330bec1be52978bd617bc6c6529580c62e54440529380c608ec8a887b30b8e4652948cc5904a2336a947c7770ef61704306519980c64662005c0631f020dec005928d85f24a2e0d9844ea5130bf417d837ea50f039c1f38378a50b19a433886a30249423e0318015211d4a0e0318e7110da3cf28b4c06307521f6c8b487d6a50325a44b58cdea4ff25a44b68c8ea4fb19ac93dc0bd024949e61928272a4ef191432486a50a0949d603187090e1a01d253fc0630026004400a8a7ea4e70c7c167527192ca3232937c959123e3122936c06309fe420c3d687b31702172417d8074a4d709443f887c68cbb3b2c32e52698bca13542cc4d9b901a366a933c121075949961178fbea4c7024404a853724c30064093520f839e483a8c8c5350c02464292fc1a903e9497640187d6a4b720143eb52598ce61a543428697187e30ec61b92578e8249562948668a4a722446225143902a450a928c6270f3d493e1e18c30a49b0d047cf41bf83e61dea0bbc6cd0d8e06fc0bb524b93021dda924c81511d5491e74684b6a48b0ccc473524388fe11f45dc52418d22376291fc33f097d48f60ec8778a477018c47188e1067e181c5b18b4b128948e608f808aa46f2a2c6f25235908248ce2f988e0a12f177484b523188c20d3c1cd522f8222022a916c1eb0eed48ae0eb81d9074d48a6031876903e22d6c473522784ca38ca912c2630561485e2739216a44709c43eb522194be2c144a6521f8bd60e3290ec4e70cee184c3bf8e5f152a486e70d8dc30f3624d4318521989ce145c90bc7e51e09485630986771c91484e619834f18613a561d88e94a4230754246520f81820622906c06300223942790cc471e42310a7b6cf6d195a1b8c665520b822a03d40b652038a0e172a69cc617043a34e28fdc5dd0b6e183a8f8c1190cd547be83d8ed8a3d309941d241fb83f207ec0d4804b02d1357630986751e0623e428d8519148a35728f1c47f090e324420b8c7aa36f)) (q (ReplayFast.packedGroup 6 0x3324137915326024bdc333933fa68a1f7a8a9c8fb11fa2abc67a826f010223fc66481f9182230bc99f9347194e1a5c02193490a1a14d43308667075a0ea40ec8013063e084c10a823506e633b49a58abb1b4a154c26c84e722a54d2e476879f1af613648a9534984de2ae43ef85ef268a3cc40eb920d26523efc11a881ea68f23ec55788ff199223f467a826f010214b455c87df101233fc9a283a507b225dc64953458bde07641938012a67f1f844008ab90a5a329a950c1210ce1276e19d82d28103276c47d88fd155e33d447f8cc903f24cfc0408c2f07b609a498081d51b3645a4403880b19fe25dc649843f13d20ddc29a822d0fbe17a4950408191f62abc47f8cc911fa33d44ed933f1226244448781f9182202049a2850d0a6a14cc2968ca7008627a4649897912ee338c67f880310da1eb43d784d9042a08d411e855315be2d8c53c8121128a26741b7828b05214d1699f86710cd2248c0ea8121073e0e8c94f91690fbe33fc1938975241a124c67185e9087e1a641bb8be10f52135c56f408184f623ec55788ff199223f467a89db010219c433481d5073e0e8c94f916919fe207c4ba869f19c5020655788fb19da23fc66488fd19ea276c99f8911121e07e460885350b6a32e4040870b19c625e464989e988f24d12040c8ff155e23ec0fc8c11121e244466488fd19ea276c99f8ced0b6a32e42968ca7008614cc286845317562fbc4908cd7010213645918553128a29cc206891f18fa27a467d40818a66190432486650d3203946718adf12f209bc0408c9293d3292470d88f111de23b43cf879b108221244a28415080a100c0b88175105627a403545b591f623f467a88ff199214b465380430a1a2eac5f788ef11da139c2a98a731c36370c7338d7b0c6218d40ce85b5019201ac952891f13d2161c67d5345871a0f6423b920d07514cfe6808fc112d211e423b8cff267e4d0e29a801326754cfe94f8670a67b09bc56f529f87464ca43ef4b27874a1f7c1ec932920fd276e47d81f9155e23f467a88ff19922c9c4ed48b5916e22d49064b27a67a4a7c338866902424ca467f897712d225d46498d0119c60f645935329915622b4906529f8a6a1f4c1d683a5241a0f64456907f992625dc67f49db91f62abc0fc8c1111fe332447e8cf5267a4bdc61783d713b60eb41d287df0fae03e41ec850d0cca14b43f08c93194e1a5c0218fc112f225dc6718cff100633b483f8cb91dc61c2c92f8776a0ff23bc273855314e629e46e189df0c6241fc0a149db98224cf49978271241a38ac137812115be4ca433483a1048e4bdc61783d713b633fc4bb896912ea324c6808ce3164f10fc5238699164e03c24edc6690ce61f543f080f9185e30448398803194e2c6402180c5253e05042ee89db1bfa0a4c148832b042a4654473533da5ee0244091832d075a3cc43358671192614cc3e887d315be3f044bc897719c633fc999876b0ee2181c0ed8e7102f62d3c4a2533391d2238417b8342955f23f4557848b2666048c3a98e13075a4cf4645934112ad4cf699e933e93ff27fc4d853418ea6048c3e98670a67f25dc4b6891d19f94cf655793330ea6122c47e891d12da255c4548cf2a66723fc7f08aaf091623fc47e8cc112da320c19681d726064c564b48cc4a60722a44ab52f787b63cea557c8ff25ee384c98a8aaf2606122497b8e130e864ccc7d38671267714cc29a8011007d3e9e137801311723e9a999c8fd2666322a99cc1ab03e94cce47e9332955f4bdc70988fd25fa4c0c24492f71c2623fc5574aeb802a00440098aeaa6030f6c9714aafa6022abc99b87511faa45144bc8e88955f358c45c88a925fe45140088013155d4cde33885351cb94c069808c82a6074bdc70988fd11fe0eb499b932d04e2378c45c89570ea24c0a99bcf7f266b322c999c91d266325b46794f7f84e2378c45c8f7ea65f09c47158670a61b22bc89e52f791fa4c3497b932d99b625ac995c91d19e54ca62c585f10b7e135a993d32112ad4c8e21e81f6a63f25e464552f7a5ee04840fc8743263e4c844948957091211ec1cf8e510c024c8c48e932706f20be422781ab03661de2993d25f0ef61de434c9325836203c2991d20906f61a6407691dca64322c44578e508b9f154c2e785569e8f4834090826b1e8e00ea98fd30d11fa33c447e891d263b25a467951e987b647a2986d2f7260e4c343ef85350cce48342448956a6374c6c0d8927501e14c6e98880f1263301d42808640a62301c40d4860d0ee94c3698392f702420e8c1388e510ea2255a5abcb5701e201bc12053058fae09c451852f791fe4c5497b88ff11fa33041ec930b260a483297dc2f306894bde47f88fd19824c1c97b8e5319054bde47f93108537177c29b41f991fe0f7497b829b25f607e408b811b26163944986808f04de0e9498bc47b262b4c4464153138d4e49d4322531192da3f82987c23506f54c360fc811705360f7497b92fb26163944983811b0a621f7c1d1895711fe4c12985c27109120e92983c8b911764832982c747260732f4979c96b1fc107e697d829b25ee4bcc1ee88ff1c260ea41d392e304e209bc245803d071a14c445c87d525fe07e49818f8106f62c6417c891d0f52113c0d98648a6074c0c98292c116314c1602886ad02d14c0e641930300a224740b181ef06f60de417c844e83f3) (ReplayFast.packedGroup 6 0x3bc13884771b361f6c3ef806f035212ec40491b4834323ec47e8cf511fe33240d08c2f04d2127424f8a051a0225ac4b48ce319fe1a6440583411c7640ac6cd804e940b127c1ef82691dc6338c4ba8cff0b2b202c8b48a88893f324c7e089791dc6338a24ec8fb11fa33d40d08c2f04d223fc6648cb9041604fc56f81210186499c97181d107be324c4bb8cff10163dc42368010827f23ec65c88fd19ea09a447f8cc91b3604fc676849b900e07e61178d6c827f23ec47e8cf511fe33241348d9b194e244c4888081189623c447784e7093603e408d81231822034c31a8a9113be282409f836703ba105424e8c9307be2a2425f84770682483467f853503f21f7a24dc8fb11fa33d448989110102312c47888ef25c63cc41f183df1822324c06989770c6a33fc548880b14122ae44f183671e3e105c63e420b91f623f467a82691222020462588ff1992006c2998d9b0fbe1f6c6538807101633b467f8977192607e43389349001d07e627388ef0236048c45a8c1119f6034c6e690e48343244c488890f010223ec62588fd19ea23fc664827b034203e408d81230242304402681f9048e0e8c1d0827104de378c7158adf041633b424f8cb901a6165424d493792d233fa2cac8ef09b213cc31a8ca71522010c549449b84f623ec5d58bef0102312c47e8cf516c2404c26b8805100616546538cff19ae25a424d8d01124631f224fc4f92026191c401869904bb33fc4ba8ce2841713045d58bef16c223c4476822304ba386c6d7879f0f3a0d941b484d90b6624dc173819b018e135c73a8d010b2e34ec67d820b12460af463e425d93b2283c148828d00860cac653825d1972034c09f81dd093e12f4649425d9dea1a6c2f08b8883f323ec47f8cc90342046c608812111fa33d409180f9122624444878bab0102312c5b088ef03f233fc99487df0fae41cc28685350a6619944018ca7241a2b7c6768043060207f4111875f197216d406387bb141e29cc148855304ba137450247bb91e223b475945b591e242120fcc8fb11fe33240d0811b182223f467a812301f2244c488890f0102312c477897512d2338c6808ee31972034c2da8ced23ea07e46538cfb0a5a22d43ef45b591f62eac5f78081189623f467a8b6111fe3324490892319ae31f424d8ca70a5a363a24dc0d31226244447888ef008605044ec8dc31b5e18cc31a8e7f2016426c37084db1cea34ec0ba80ba83f3210c71f41a184f623ec47e8cf511fe332404081a103f2126c64983f512f20ea4671827104de39846fa8ade893723ec47e8cf511fe332424d826f1e6211e423b80130a6a4cfc338449b91f609ec0d081f91822244c0408c4b11fa33d447f8cc911e223bc56f85330ce219b424d83ad048e09c47308ce312ea33fc2da8dab101232e423680150e9e335c36d8dc9042a088c7c78cec8b6b23ec671896b1a0223fc66488fd19ea14cc6088913121e329c35a8043123e24842408fb909ae19242dd859c890323b426c84f90901126e47f88fb199223f467a85331822244c4878081189623b423c8477269200543ea87df1f721d042f3824709b215bc35a8ca71ff2010c240cced0446126c14841f991f623f467a88ff1992417c02881f925d60f8463e83a707524bd499e41f999263f044bb897919fe338c350866b0cda05943a087450a6607bc3b48adf169e3cc400993450632239a0d0c27b11f623f467a88ff1992005c06181f920be01440d08c9312f2338c3508a970cd619b40b281d3267607bc138818d0902499a0d0c3e103420ea20fcc01704f623ec47e8cf511fe332404081f90b6a499c0e8847726764a849a487de8b6b23ec04088ff199223f467a827b002e07e46088019122624444878c4b11e223bc12381a1073a16d4338866b265e14b43e987d102f6329c55787bb1972034c5e291f5042a35b46764aaf99c61ad44ba896b19fe34045a788e3067e12b45ca89448b6b09c400b81d31cc2360c0088e2b19c63d142f7897512d633fc68085b5124606322dac1a7034a25142da84ba834309c41d38a4f03a20e346c1932f1c5617bc0c68e6100de069c0d281a119c612fc4b590d51a0225142dac8db0fa907e664983f512f20e9c1d48ce303a209c4730932e810323f447d88ff03f22abc6088cc919ea02048a98b270a6a198433385330a5a34bc9808ca7185e1a5c4008b4703b227a41c6933b19260ea4240897919c61ce44bb8fc119fe4d2c0618ee3031a32e40d381a50b6a25144368ceca69723ec47e8cf511fe33242968ca710021a5c072837301c232e45a785b5207633b25a3c66726992c9e47d8aaf11fe33248a9808111fa33d45a38b2715be04849a59266a5e34bc46494b27955e23ec47e8cf511fe33248a98b4725ee02040fc934f03ae2c9c90687410bce17bc7dc87df0faa0e849a8935316314d564b58d00a6a7338c4bc896b1926340470781a903ed4d467fc87a924112c9e67a8271164d4d3e47d88fd155e33d447f8cc922a62d1c040934d875a4d2e1968271192639849784b4791f607e455788ff199202040ec934b071a0e8c47e8cf504d20e748a993490cda1f5447d88ff19921d0467188fd19ea2d1c4ba8cfe968f200c40486b5168e2c6456f863d1f714d2e47d8aaf0102454c9a488fd0fbe33d29a4c1d90bde0c9c9a3c011002a2b7a8a9c08111f623f45578cf511fe))) (q (q (ReplayFast.packedGroup 6 0x1a6c92a5085991619a434c92f89fab3f5447e88ef178a32c447f8cc10086247467990850cd21a647665085978a405e47e8043123a33cc47f8cc10e863b32800c04f05553f5604088fd178a010c47f8cc111de32c42978ff51faa134400c80ef123a1a647fccecd19e53fd6244848b002903be3238b8101dd3f5608d901f07c63f5413283aa9fc319240a68640968f0f8c5a34fc7901a363a7c7cc4712d231226fec5b511da12244a88f8e91df010c04088ef11fa310c13489131bfa30d27c7d33b0fbd37f65578977188d244e134835e91df244c47e8043178a23fc66088ef023630243488e3f1bf93d164b68c8a9b6f24a46db4f27866a0aaa71fc91d008523be47e8bc500864cac47e8bc5008623fc66088ef193e1a3471f8ecd92d6336a71fc7430cd61a84604891d1bfb24a46798db798ea05544938cce95434cc4645490f802a14bc97f48ef91fe23f45e28cc1008623c44778dfd121e2a8413080290b6a0eb41d48c8b090a12241f18c750026302420b87510a521a4406983670cde36dc51b869f199e374c8008cda921f23fc47e8bc51982010c71f890f0ea619ac34f8cdb091623fc47e8bc519822df41ef931e921f0044294890e9c7f122413292669bfb23fc47e8cc10086149433692ff0d3e3ba497e4dada0de18d26c7c8b9255d360e1348d9a978b09a402188ff178a360c6c789570fbe199c1d64d8f84d227b41d64d8384d2122423d848b1f4e4cec4878aaf0fbe22e400a91a31d112f161348bc5155e33125e2c9691fc12d1e2458b27822e0eaa557c8a923512a4e0698c671cee32424f9c533007d27b60919306921f4a843a8801091db16d41d69267260e03cc01d47bb8d221a345fe45b5891647b224ec3e300a20592240d345269106e689e87da83431f7c45588ad002504fe0918479075903ce29987de808723ec47e8cf511fe332404081a1008604fc67f897512ee338c64980f3002e04840dc820b01ee01bc0d481af09020d1425d847900224cec3a092a0890309c423b926681e703cc07a811b20be1a840f98071036219ac0aec77d0e82183209fc0430342244c48888fb11fa33d447f8cc9010204fc6808fc112d6338c0ae80f301ea417c1f081f321b206bc25f834100a1057606288ef002e006409081b901ee01bc105815d0a5a202495b420b87be4b8a0aecca71972312c617823f23ea057467641b98242127209fc8fb008632e40d080c5122624440408c4b11fa33d447f8cc911e223bc09f86d9036218cc07a80f715220064090905f14120da410a815d19da088c61783e325c505764018d6c827f23ec0218cb9034203144898911121e020462588fd19ea23fc66488f111de04fc61789ed128a10540d7836701ea03dc51a8a37002e417c6a68dd3194e369c31a8ced09b2200c809413f91f6010c65c81a111fa33d447f8cc9010209a4405820b027e2b7c2da926707c60f7c07b8c93035206bc4bc894519c61f5c9a491f8808706840628913121e020447d8c4b11fa33d447f8cc911e223b40218c931f8225dc4bc8cff19c61a6438589230c8231f426c841706ce28d46a681b9185e09a40ae8945108221b43cd8cec82bb202c0d7844905ea0be415782ad1b36057402741b9989623c40628c9318fa105c1b38a351a9a23b44f68945035e112417c903b1d9a33b2021c1a1018a244c487808111f6312c47e8cf511fe33240dc8ce312ea25ac67f8d010b2a30bc3dd83e1008612044f689451e4e128493349ed91e223b4420886d1fea33b2240c1b10c7603bc00b812124ce19b423c84772675010e3dd83e1182216546178921123e0314625824704de27b41d08dab194e010c24080e3169e27cc4a2863b172a19ac19f8fc3097527ce478841516960d9c7f28a3519da37f48734481982236ac6538043189603bc56f80710a66120433884d71f7216723ddc595185e031462587bb13da40345be8f2701de06a425c49ed84e2091c47883a308f236ac6f18e2b194e11b44e78803182233b4021822313d91eee1d483a5024611dc94f85352419165613483df0b2906e647d88fd19ea23fc66481b90236127682f83e121b24b8c02841b991fe23ec6648699034223f467a8081093a06e413483df0f7616d454483a9002e075423b80ef002606a40d887410eed1eee00c853301de19a43ed8071035206c43a0880b0c1a1df22dac3a902422b7a0dcc8fb1822020447f8cc911fa33d40d0849d194e30bc0218699018a244c488890f189623c44768a930372200c676822306d216d43dd8a3501f2283c5398d4d0cda3f1c3ce850d0f9a0cac42090170aa906e64638c2f093a329c6088699018a312c2368aaf0fb61f5c28681b9114234044f98b270c82404c3d9823324e92c9e47888ed19da357c7fa49f39142010c06288f109b218fc2a98a7314f2386c6d789df175a0da46d6821503ba40ec467877c8373010c3ae849712661c2c491897d0c8231f458884d913e6154c5398a791b5e277c73f8dad03720502557c27104de378c730910c952723ec608808111fe332447e8cf5034212746538c2f00861a6406289131222243c6258cff12d2340448f870b0c8213645498aaf048e09c413784811cc22b7c090866a955f1f6c3eb850d0a6a154c4618a7908ee277c85083ac9527207c3d28a058a02127e5a58944893b14b46d58ef5024604843a0920d1e4e) (ReplayFast.packedGroup 6 0x14dc39c93a0a71321149c48ceaa74324849b4939f86320c9c473471b925e1c6a9c4ccf9108633f2790cd0119da32e46af8e648e37054c79087a90e364b6e4958f068e7b1cf49b44f2182a64b6c2b6855d00361364284844d13b601c438d801703121b5c495892700260c64193845312424e2479053999206241c62e4f2180263ef44b782150fc24e644738819045a3c849cecceb1e6725646764f219e661c8c3cf8ab31b764e744a68f211e1a27dc4b0938aa73b24dc68053998e72239c9b45351a6a232e29c4c92108ee3f0296dc01b0a0e140c3d485b90e371c6c4edc1d903a21b5a38dc013071a0c7c1094571891612240094153925e1c6c49381530ade15c42ae84ff09f624ac0498095092a124c04a8093002e19149b893992712191433489db273a20624edc01704c20f7c1d489db04564b6c093539da1da4e1a9cdd39501da08c403a53999b1a4a5c2f486d6a6e3068c0c44153925e249c38d93710f5224849c2892b0126025424a93990926005c9ce881d258a4e6c1ef83a9009e05240a98644a73b0254049849326f618043bc9167095617a4473539b903a4b141ef89db8426276c1555399812a024c00b892b04de084c94b82d300de062436b85e50bd236329b8c093125e249c00d80170a0a01c42dc9370a71324849c24e7d9e66332467a8e7d194d4dae675936b19f938961a48e24a6d73a3c67c471b80364e2438d858d0bba179c281856f101e24849b553978f0e1f129c5ccb50c263312948d29118451c6e497938901260254493849527161c6c39d892126d14e5696e938d87b20dda38dd38d0e354e4e4b08cfc8e37024c00d801712561b5c38d818900e2140c2ae856d0be14e4600d80170dae06240388503271f15bc2ae8668a71b1ea404a801b125620141378503042601cc169538b925e249c9c4801b101e140c049801700e24dc60c49370a71324bc049844d002e006c28480710312249c9b8538792424dea9b8c921270a1b5a799d3711e6633229c2c73b26f54e0e25388e6a7030f9c7c0537f99ce2244672537d99c225e4648537ba6aa4de64ac896319c14d569aa8ce2a6af25649ab53778686239a9bac96319b545ce6628cff19e233dc9b9889122e54dce678851719453cce4818f3292df3aec673878719c925764b78cff12ba337a4b7c95b12de338a9b8c9091e65425684a8ce292e30ddc1be83e901e11a2e67e89611a0119fe4b8896f190d19d6345867517fe19fc65646758cea19ec602468b997a32a43458c00a6df4dbc486890b19814dbe62a890918b94db693f8cfd12ee32429b5c77326d34a0467e897519c14d9e2b593658b7e140a9b1c5a70de94d866948392a6bf073c060812aa463241c918535d99e61b8c667535b8a2e184c2a78da5143d4d66038807308a14d5e4b58ce2a6a7203c70b53518d1219e4671873919914d3e1d7804312363f0434883e718214d3622e845f1a494d2e11d83e506fd386602183cf1c314d2612788950f8912060f986a107ce120425f8d9306720cfc9a387770ef62944303805100ea06c40b653478e8a1d049a2448187ce1a840f992dd0876181c88d877b00c61d143a09345067212f424088e6a68b004c9a3533f8b7e17143be51ef8f0e47ba99ec335266b11dc25e53318682202c1594d3989ce386c6e18e9b1af6186431b8d390c614cb645288a724194cae6f286310c2a32ea98fc4ef0af24c5e2db84d6a62b01d496e92e4a5ff08b491252fd8b8a4b72528c60914a14be65fb868518a94bd64089292a5e7186c392867d0cad4bae02586ab02d94b663528080a56f0d544fb52af8faa1f7c4038272a53f1a748ec51f5846e0dfa79ac6690cd614d408c920c920325d462c48fb8e86255a021c90100863cd463088fb18ca46d648e91a992d2318a8a9c0eb2379428640387d69fe705c47f94f359202010c79a88fb18ca4b648508c4f123a318c454915326062c5c23f9087266e14d423687df0cd2202c1398017024a1a848d1c96b18b1454e48080431e6a23ec632874318b2010c48088fb18ca2474872c96b18c5428647d8901008627b46325017864609ca6dbc7531b6d3e9e77a8dab0ea61d449064e3f828e49ea6dbc7511bc527b64b688ff923a318a040c80524d9010e4f68081008623fc48e8cc71b6e254c4a792f312d225b465e8cc519061d1c3a48aeb1efe4c2c3ef83ad06ae0f849314db793da23fc021891d198e02046db88a9262936de6db8957008536de47f89ed262e010a4f6c0810086244647688ef0912122c4a888fda66e3e9c1d18dfc91df255c4f683ad26824cba476c7530ea2254c4a78e5d04e20eb447686671f79020680b808111fa310c4778c27079a23fc66080431c7e336c488908518122474679896d12d2322c678847b162e255c6db88af19623a840918ddca10b046c7eac6a10cd538fe47e8e3f12d633ca7a3c6db1cd52f1608d83e1075523be02188fd11fe2f1466088ef0e861d4c3a88cdb1d4209941af931e91df23fc47e88ef178a32c466080431faa327c34d909b0cd6048c7a3835f26693f567ea88ff11fa2f146608541210a024c09185390ce1421647e8bc50a823f5402190a10a723a84132835f178a23f447f8cc111de421465850a1a14223f45e288ff198223bc658804321ca1a6433485ed12ad43965e2804311fa4cb2850cbc511fa010c23d9334a137)) (q (ReplayFast.packedGroup 6 0x744061808a8833107c20c8c34a7434b741bc53858e0a1bec9bd40a982a602a437d89270e0a4dea861c0950929276e4ed91aa902f338433e8cc681532484054444d92c2259464740a982a637bc9d489270152076440b93848153054c2e2844d27464ea46f7850b0ade4ebc33489270d16006c00c8809102a430c4628093092612549bd877b037e12a405450c38be200540e5877b26f5054e4958152a04b46641be4b1f92b24d124edc01527b5205e18c83272741062662d83c3180d054e4978921124e1a2c0c48b1f0a0213fc27c892727c2276c3d481530fc220444018817092a02541938319011a14e481287231da64dec39c8e4b11ce19143b480c501be0fc425f84152186329c664868125413b4e96e8ed2a04b276c24a80951e0e0c6419390450dae19cc31e80c1165619c49bd86a711ce4a842f9895919f2318c6638cf3185a32948128c0e902f249c9f089db08ee4ef4493818910062c7c27f93e113b61ea49e1937b102e19cc35393d725414e0e70c8c0ea543329c6258cf51c323042768ccf918c633cc8048c2c963f249c95089db092a0c6419393e1031213647688b1f0d161c8c02187e1101e200c9bd873911ce17cc9c193a792b24fd467c5383a7be4fca58fc15303124f8449392a11da2276c24a80950f524fb49c18b1f0ade15b427e93a725ba1d644b38376963f0c6419187a9103a0f9458f8377009e4b7427b808d01ba2caa9d3c7a90ade15742798d2f0cda02f459553838e46249c4ed92a1092a025419393e103121ea43f0880f274e0ddc9c193b70e724fc467c8d0127eb32dc6638cf3194a184c97350258f0e40929f8c959269e32e2768c9db092a025478387a90dae4dc459593ed0d163c1c36b804309b21f844078a171da24dec7d185f30b7e140c00c91670eee19cc9f9895918f633e465b8cc719e632949f88c48a7e731f467d8cb9194e312c67a8cc927e30d243c3935a9da319c43348ed10d424dea950c92725421a2a9dfc8c31cb94a860c493e1124e4a840a98477101e2044401827513b64efa9c2d38500294efe23b937b0e7600549b293bea7df1ce49bd52a1a7c211dc49389db03124a84345880f26f63e8c2df8601002a140a9f6c8030d154fa6340867919294f7e9ef8cb8a54306249f0815308ee249c95093e90d154fae2dc84d30a054f1633593c50cd14fa60c489db27c2054c23b8927101e20449f4937b0c021de425581f10952239c8dc85e9241e1b5a9f4d20d142e19c2950c80525414f0e9ca83d90b720dec9b886d6a543276c99d92a10ce219a49e1920d0746046c8b387df0d6a4f9e2f187789e0331547808c1ea7cb4b741be53e3a1fe37929f0c92127614f7e653867719914f7690483a8a7b725ac8a249db81263c1c4ed53d98692105c20253cf812a12320c4c92f031140961289024a7873c1c269808e8313248449381890d15205e40b90451e0e17743b953bb8d324f22929c96118f141169dd86d68dab494c62141898daa205c4939045092a0254193832303124f2c18c8e4b0e724ec4473856d27861da439184530fc2206c87b80c527b212fc20a93a7279e430e4ac8c7b19f2318c6248cc719e632941a783b711221a0428b90c306cd4f3e79b93d1279d4f6679b83af07ca0fac9e78959160333e46318c49198e33cc6078891117e2c044a653d198ca0edc62553cf99923b9c65353c3a7861f7a9ddd3710c8941169e593b1124e205c23b90450e764eea822c6d527624f2c23b8927102e13643f090ed217e1b5c9b890f7208a19cc3538043279e206c1a083df27a21de447384a5110e0de49ea93d792b231246798c0f1c3232929eacced1a0233246538d5f19ea4f4e28b8f04a7a316fc30080150a094f3e9e7877922ce12ac00888ab11cd4f3e46986011cb94f361ec8b18a797249c9bd53c98cd64f1e334920d278b0484297803ea78715744b952db8f0231da861d0c3145d392e3b288e692bb20244ae481781264b6a0c4c9270daa0254048832706463c1c36b93710c8a062440b495d92e61f7a40bc56f102e25743ef869912e7134429b41898daa02449b886450ade19cc18c8327012a1f849d8897311ce010c2df87710a0a00640c481a51c954f0667c889119e525ce9db88e68cff19fc647897319bd4ede2b685bf0c154ece008801c9a7b094469e46d5925e1b5268acd091a29043e5598d7d021d097612e8b6d92c2258c66f46d592424ea49d981d116da15bc36a8773276d4efe90688c527060ea29d9d3b3089a1b5c49381d9277b4e149ddd345277325648d553b7924e4e1a9dacced19f63a3c67f473d8e7a1a2a9b8c0bf26e125ee67e8c9112f633824b3c4a90ef925764ae8d0119fa259c67053b392424ebe49393af0d154ec64938fc0a75f0c9c18c93a911cd4eb6650868d19654eae5d68d0096db141c285801916d94ea62b685bf0a154e9e18c832725ba16fc47353a580e201cc22753a38aba13442834153925e054a9ccd39918ca242c67a471b84620bfa0a9c15325b6004c18f838d0e361ea410953a191ce1a2e345893792b224da96dc1d903a24b6c36b471b92561c6c191831f274615bc10984fb0ada4e844938319064e24847e088e710324da4115877d03e201d29d1d3a1003614142df8319064e239c40b53a1864e4e842ae8fbca743054c78383270122006c00b850500e216fc0c486d71f7a) (q (ReplayFast.packedGroup 6 0xef41e08c18a8fb1a04641547b984e224461454799a661622a3bc5e10bde239aa3ac5eb0bde1f7aa0dd41b185951b64978186a7f310b49c053919912211c646511f92c2509a834cc9f0d02330278bc271074925ee7598a3c8cff088c88f8b02854b19fc4bd41879242061c152892726f61a2c37d880f1c0d3b9e1288f169c43045c90641879242249c15287e11256061ca21880f100620448348e2127f24ae49bc80431dce51cca089428a57333d46178ca718ca33241e086811bb1388683482a5288620444078187124e1ea43f0939127d6140c038937b00861ce436b9371241e388433992b912354e46493937b0fc2249c49582a52886203c4018811008641a473e85030b7e51b273ecc7d19f633d46178c651c2a0d3c12887871cfa27d2834c92712560a94a21880f1006204483480a9030e4e449fccf0726f54fbe64883d318594e469f7850300e24fac9c886d7241e19c41d68539012a09d2834c927054a510c83485011022203c3d487e127f23b9e021947512b2331c6168ca51dce3122a3ac043185e329c6648c4b1dcf0f347735411a8221a5c3428c9688b331a422c8c7ea8e71a9c8ec5069924e4dec1529443101e140c2df93eb124e200c408818712561ea40549069287251b67e08fa30e464e9aa1cc043185e329c9ef8c4b079a1002834d06926e21b5c39d8fc107b2492c19c88e7227a3efca2b83aaa497378c90683aaa0d34edc3589438a08b17ac29c4f078e721a648228f070bca19a20e3c37b095a0df2060c0c10075061e4958927054a1ea4054809301223c1ca21880f10062044a36850120d209dc9d8937b0e7e07ac0e381870eee237c96e86a707e212f2833d06718f941a60498f0720d202a43f083a7075e3f049bd80430e7e07ac9254e7d958a39f2a36c0931e0e140c2df81c726f541a60eb81cf0dad38568348cb8838f1cfca3686d6830f1b5c70a8187038e01d404584bb05d6084aa38c769097551be0da8074a8db071c3bc546b81d24c4a007c03b007a003aa34cc4b0792324aa33c3db06ed519617a8450a8c70f7c00882651dd20cd40899000a8c333047548c089c0332b465e8c3f1c023012a2fd3d719521a145ff42c18812101418582c0a8bb228c4ab4f8b834a3e2aa2dc96d1d1151666288e5f18b92b860d78ae09f7b28fc52549ff93fe089a152c92105492da672e8fbd16d13ebe3098faea8af02f401d54559d1e3372a29c3e506f551461db83cf17ed513e11582aaa89b318462383b706cd512e6638cb71892380460754498456084aa23c3af097951160c3808a854b0a94a21c9270d15510611b837692b7256c630543f85a6084aa1ed20707b60e9414e8261007a02f49fa543b8462084c177837ca8730dec1be93a5095e1df2a1bcc6708b63132152c92b054950d60f59158a867107c20454218cda02f46975415998e33cc72f8ca4a77b115463152139e1a484a135c3a7074a00ec135920c854b248415253ab88c2314a152c9270fc20a949e593bd0ade15b440488152829195632a8043286519564b7804319da31f46648d012756357c67a8c2f18ca0d3c55982510782451c6be8d330caa1f1aa0ac73900865054a1094339f821df40f98959185a331ca18cc0f07ae3d6aa10ccc919ea30bc7e0877d03e630441eb86851bb14ef649382a527961ce4021873b0e7e1c8c05484d90fc214142df9421277a202c4b793d51f820d04473888712b250be6528cf3198e507c00f8ac395862532a08cc010d022ff29eac04327aa4d144439410a77b1cfc40d8fc1277a505e4569416a85b010c6538cc9185e319434083c11235508639c873b0e7e394440d9207241a09947198fc09ca350840088e511bc60eb2a10c8ad04e22572a0fcc7b08c2318a152c927054a50549bd42a5a762249c05487e126f6509485f85050a0e0a9436b80710b7e010c9079421283e19cc35394272852202c1a0896f11ce221c4ac942b98f632946798c63198e303c1a78461003e0f0c6ab917ea8533f3448d5427808631947ae8c10a84b15bc2b68772a847316c62f8fcb1749508636b8775038e4112a0fc6991c410a9685f85050dae01c42df920f075a0e9c152881b1e621f443e78271007a17c40c38010a83b0fcc1bc541b84463122a0cc8b1282f0ce447354158df637baa09c0170481504619b88e6911b5044446888b19dd5046678889119ed503e39d85f0a81b0c7c18c82fea817316c1db8c40a81350149be5407998e312463188bf181d50164b593fd92da321a9f8c1d5241902a6497892b01513bde31c8ef6a16b30bc62590b51821054e3808074815302a436881529e5332dc3098cc6815302a49f6448f86fa0ddc1ee80f081534fc40a980191242249c05484f909e613443d485c50fc220449bd870127fa123ca0294070cd219c43508f28a80f010c7ec9403196e329466386771235500ea01895927bd501659592dd01e250061f38376a7fb4dec380807500864fe49fe86732802500e4ac8c4b1c9e30baa00cc2d27ff393c62452a192b24a829fec01b1f820cfc23b847905ae005417f860127f712943bd53f9a72a3f029fbc1b103660df2861c09321854fd61ed837aa7e3249c0a9938527e14fce0818bf8a7e302a40a98e07101e4fb649393e192421a2a9edc4a90ef54f5e348867918014f0e1a78ef0a76f0f741bd40a9925602a29d7c1d52747) (ReplayFast.packedGroup 6 0x145c2aa436186c218d2a74c453292f0d041f292dd096d164e30385928b9f19cca4b94e8886b10d4a20404593462a0c02285cea9db1dcca75c77903de1ac2a74c6731a3a2e42a73c3eb29cb07cc25f54e383d6364aa70ccf3194a32dc27392aaa9b706ac3bc54bd84ea0eaa38dc2c90e3552de34a8baea11f004484754b58c0a172aa59c2190529164e42f80a90b2509ae1ec85290a4a27a45be826aa94b093c44e80a4a9331824a4c88612221526603a81f12949164e42f85930dfa172aa1cc037006a1f1a95cc7e109b23b140544fe98b8e02a278dc1f314a13ab6304869f0ee534d6533804695bf1bec876448184464812085c9210d1624ac7f48cfb1242340435b8f1b296e1f84408880f26f63f044b5943925720f64a6d930902a6042ca698fd110fa01d46b785cb046a163c56f410b87020f640288ca7185e231c67a8bab16c2010c65c84811992042c70a8fa311261cec69a89e901f20cb2240ccb90d1a30bc2408ead182150e64908fc126f63fa44088c2f101e3404497892b296e010c3f08c4b29660f34a5a94392932246aa5ad4b5194d3fa6490892f1256010c3f0937b0d163f04408880f1fd2203c40894b70fc2256463d938507b2536c9848153297a3f44a69887d00ea35bc2e5823529c152f60a983d9070230b402894b70fc252f439c8a970ef22f045f081f10f4e46e403a85cb024253862c78ae29fd34dec0218fe8a9bf149401f47bb8f762ffc34b8c94a9bb33c474e8cf6a9b70f6430388df0c024b744f484b6a9b327a41d3530980e64c22a54c67329521ddc3b981f10c0e01d2a6bcc690d1a31aaa6ac3d307aa2fcaa69c0e50c9153461e98c8ca99f1c8c77654cd822600eaa65c7890f85532661b83b718a1531e61c83b718a553160df8c10a95703b4a5545ab93262a142d554c38d2e1a043468c0f198e32dc39c86fb20fd530620f8349080552063409480a97f0f341eb8bf4860b093c1824d358d02145c3c3894322de2a5454c824b1b86433c329808506aa376414185530aaa136c69a85f48b57154c2aa85ab0be9042e66486810a2e1e1c5d58b611dae2b045638dc3144237641eb8c1103e652ec65c8e15219e250c775835306aa03e40e1810aa573329c61780432572319424083c11f0e3042a5ecca519e633e44488cc71dae2b1c5108ac11b861a043c38ba716ba246c1eb8c0f03e652ec65b93a70c261cd44a194bd14bd042e0858162a70b30b463d8cf3270a318ca0f8ac9078209445228fd6a97b0d4c07c816306aa042e062810b0c6a274426d8982a9771beca394ddb88a6376aa5ccc1707823132a5bc7a5015152d639c907f18221a5c9504fe99fd225646168ca518920f3448d86970d02303c54b8cc6a967010ca59937b0df652d46808ca7197250e43468a97254152d64ac8c2d194a312465b83cd080152ce021937b0df63fa46178ca727a2100465c4fe9a4263f649c28959159233cc6168c63283e3fa2a58c8b106720ca2a57cca50a2e331aa56c8af11cd17ee2fd88e6a9574aa432454a9a552054c9c754a799f23b6467e54a582a615ce3bc85730eed528e1f3931488031a3420054a18c26250aa4fc013002a004457586811561054e37e8152a93b1a840df549b88e22f42a4cc6731a1e525e37d86409fff19dc7ff5495985a0f5c607548b8c82192407586b2a90726e4511832ea8073a2c60853b191223baa4dfc2170696092c4df538fa9161a24a41538592b23b4283fc6a121f93a364ac8c48933f18049ed46558cd21a844cf40a9924202a20c3d487195d02a6493868b124e010c32a85c5270a061c284907f0a164e3c00d80190ade4ea405487e1102a4ec49bd877b0e0206fc0f5945f01e2049c74693cd28513a364ae83af074e3f620c3c921030d38467089066830f249c0c3868a9c9f35ac9254187924e010c4959385125e061c279801b0f5241fc32a85c501521f844088e8d1f824dec3808075292a4b74a018cb7194a30b4624868d1c9d525619f84bb05fe1dbc16b832122213a3602184d10b8a19a43398fc126f61c043b6911700ea0bd474651178e021db488b8074a9271dbc25d5491a72e1f2428b8ca0a81f1804a07548f8efe007a9ded3bd18f53a3674684bca8db22bc4ab5385924e4e12a17c7870f8d50b6650869319b94f5601f803b0cdd19764848ed70a2e19729c2d3850ca941fe36886549cfb17bc4614e5183e630425e8c339097519569f6946d09a6195449089270032459c05487e126f63f043bc877711be19cc25e897b875e2576021891a8e7b0f6c1bc4655924224bc391946d003202a426c87e10e7a249c495937b1f821cec39c873f002a0ce473e895d0ade15b4404881522b2239c0f9913d17320eb432a495d8e461cf4493892b26f61ce473e8fc10e7e1cec00a8339008602a426c87e117a2202ca0b8e51115a16fc9d487650ed250b44ae907f097a091c96e83af12b2484c67c941f18c633aca0d8c490f0225ec1c94bd180863f043f0881b244e50bc6808ca7199233d45d693d50a2e1a0455d85f317a150be4b7895919f233cc448942e9cfb010c7e087e10f5213cc27c84f7100620449d39439272a39f2a46c3c118a5522e64a8693195952266a68ba4a0ff1cec25d833900291136226907ea5e34bc44b28963190d521e61c8223183952160818588a9071a3464d54818c26397a689cd1328ff)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34040a98723021633b467a80430fc21ce439d873f19924d14340921d19723f0448d83af1ef6312c9e88a971ca24cf27bdc6fb0e761cfc9a2947318220f0c6328f5b88ee489a783c38502a6042c021881b185e3f049bd87e10e721cec39f860919924d1419c8f5b1ef61a9437d877d03e63c1a7bdd35112353d6e1eb83c1182231940f98477288d3c1e7ad8c1082a724840a94adf928a12fc0f68b4e82a7054c9bd45738d5247620a9c153070a24bc928810b00861bec56f881b194e15cc6258a9721fa304254bc7e1079e3e1a2b9cadf194e1bec3f094bb18221a5c2b992dd1256181c783877903d6129448d83c318ca485c00c943c8ae72b7c65394bb18221a5c1f283410df61f84a718d93096e07c448d83c318ca11dca208379268a01d49b8858d0dad054e9bd8153070a32e44978c7d1a0249440858ced19ea1dfc02187e10ae62054653868d09ce2a5c62583491ef641fc9208cc89ef732e4653868d25412a5e1c28cb9021649440a98573102a329c34680430fc20f9448d8a9725ba181c3bc8fa303e607ac252942716fa459c71991e90b1a378a54bd25106820e146c994e703e230441e18c6512563dec368c075046e4e522b9c5731971054e1c28cb9125e31f4680810b19da33d43bf80430fc21b640a98c4b083e0d243688c2f102a329c34684e71c323044937937b19da33d454b8f5f18c949be65c8cc91c2a4f8a0a9c15326f53c8681692b71a75054e1c28cb924a2042c6768cf50efe1f8438086fd02a64b7419f926f102a538c1f28d93046e539c653876d06fe1eec27380c501e224aca138f21002e518c9e28e14a4df49440a9833f0dfa4b741c28cb90216010c3f0881b185e182493792b903e6500a95cccb9269e12fa2b9c0430fc2206c61785730c1207cca01926f8ce61a44a62525192423f024c0c9810ee5491e3cf8dc117b9411e0ec9046a4530d244fb4fe9959620c2745c339114e48a26ecc0bd046246e232ec0c51d210e3e51e8392870b24841c789590216010c3f0937b1f8233cc745881b194a530c6ec87230e721cec39f8cc7235624ac67c93c11dae197456280f916123ba448d894d070a318a6eccdd91f8225649bd8043071e042c6758e8b194a530c40d86fb19e624ac67c93c11fd2491c6248e19181e43f635390fc9e0f1bec34c866b0eee07247835247994a33cc3bf86fb0fc252ec96e86070ef21dcc0f584a50d32331ca158ed71582386c95c94d3242f049c9034fe9994a1bec67992c3085a181c624877903e64e0a6ecc9591f824dec0858043071e33ac745881b0682539c6078ca5298633cc495892f1bb24f0467c834129ce3294679877f0df61f841f28d9329c612dc0f88f07198e50ac76b946708ee2b0410a82372356386c6bc80750c024ae4420858d0b953c1e37d86991e0e1902745c6fb0fc2205456f86090d4a30b439c877d198e07cca18438f92420e3a368c223079a0d9451a8a2f1a9a27dc928891a8b271d9c0f992c6871f1b44391810b12b2010c3f0937b1f8233cc6758cb70e721cec39f877f198e46ac33c861306720e3c9e093a71dd62054304850d185a3a2c2c99217270a4ffc1ec92dd097a1d9c0f9804d1fd215da90bc679085a4ffa745c95908ee11c49c245938fc2491a1c7cfc10da24dec39d89590e7e46ac19c8cb70e72331c3098679021633ac679877f0e460e3c0218593114e48a469c8c7b1d16206c65285171e060d2493792dd1b253a2e4ac87e1102a456461686ab1d16303a368c9210da145165658ab29ebb21d473dc44112891b461c7810b12b2010c9bd8fc119e633ac65b892f18f6451449593c10da2205465294a91cf650a403893590c0e3e8c3bc907f03d612940278c0f1eba21042de92170dae143490786709ebb0f9430383410fc202a42e588e70b1a163c89e82ab045a2b8c5be8f5d18c550a6273877f0fc201d496e81f118921de41a48e190be64d6c607907f198d39ee40a94a9194a0d0467987e129ce303c73d81f100ea37647bdc34107ca12dca1485bd0dae3dec8b354298c0e02a42e588e7273e16344624e7b868239ec25f514592b224bc63d810b19d633cc3bf8cb71f824dec1c780430fc201cc49586d1102a3294a6184e7228a4b7462483491c32303c83f8cc724833e8c2f9935aa28b329467c833f19e6539c0278c0f1c323124a7194f7228a091c4208e9d00b253828a2c33f00e6525c11b94f7281a125417f826105ad376670c8c488da325640858cf31f824dec1c787e1103630b430485730ee607cc3398dd8871f1b441c75117802a451269cd2c308e212ea1c7c9210216445c40d86d912b2010c3f0937b1f822d745d38beb19e633ac6528cb70dfa054c1a094c30efe139c16c892b19f24f041c792dd189238646078d391582007c7af8cc7152e318a1c7cca529ce013c6078e1918920f9411b94f706fe091c062838f1d39445e49091168c5b386c6d7862d14bd445e40a892f12b2010c3f0937b1f8232dc37e8153067e445c9c292410d561db46078f2f18924b7473951178dfa182440a89590fc2526445288a7235607ac528877b181e19cca148479222e3cbc96e926ea9f3005c07854f787ca08dc1554dd9981e0f5c6ec52418c1233cc40a8c2d0fc206fc60783d7248153d63398640801f0f7c4dd8b7d001d53ce6368349187553c66388349187d53be050809b179e) (ReplayFast.packedGroup 6 0x3d9c43e5523aa463392ad3ccc7196e33ac6528c49185a303c30983caab4b0bd447555a385f6090aad0c01b2025567e1988d38ab3b06a425f559bab321eb42de8074976b0d1c5da55998f660bec3d650ff867211dc87f5501aa0232c269fcb55173e2f8c69f5597969a2e5c5ed8d3eab2b00fc01d8670ab27312463183471892318c60783b5876a3a9aac8c3372b1f0994159558d98f632446168ee718c556166798ceb0efe5612ac5c8eb11c20c6c1a15589908e3112ac3c123241956163f28d7aab070cdc159558190fa1eb2abfc57d0af616fc307557d93f608a207bc1b101ed55ee11c87ae8df3046c37c450b8b8e142aabcc03b007a0ea287fc4bd096e06ac0fb4e6ba1fe39aa02ec61300b955de30288eaaaeb21bc79e557380e201bc440557180de08f459f54cba332466c1bc823d01ce01d24d5c7b501521eba275c9090a32532a024c049135613aa6b9c7231ae555be65087f1185155b66538ed719f555ae01b8033006a45baab4c4bf063212e24adc95b18c5559e5ad88e6aacb28f41cb5563847654c4ab0c2b505620c5c13c555f882a54a2aaec9c901ad4e0e9c18cc6aab708ec90455598672216c45388e2aaaf324c7268c10aaab32247268c06aaa723a478ccf1911c555467368c10aa9f30447548c649563004400a8013156155366d78e4caa97105c1a48e4d16062fcaaa4c5c30c1d547619d823922914f6635581e90eed3e5e35586091f2d115e22b93d89c1b181470654a581aa18ca034c7e700d12cde33c8b369c331a3470c5207a3d2481a700c7e51c0148763f2921c82530d1c0945283901e4a0a943c43d250d523e3f2948e9a7b240ca5247eb8fd634f2200c04308014b7e30a92deaa2b231ca8a4315886e0c529b0c909072a042408393609abb24346ae40699efa01a2580d36f16012cde0138b368f33010c3cc53d3921254729c1c909270526664868998a36f24348db514f8086453a903c3e9240d380648493d28ceb19d470045ad8cee16b2314c0430c51164e3b48592a907027ca4154919212524232ac5330ca93d7e4858f5ea62306c49884ed792123b5aa47c909291d37c64858df0a9432424a5054a58fce529269ec90b1a790f2e34783ca8937006c24d53498f0e4d2200fc909003d551e34b8e18a5c30f74970449d893a059a935c90b24d54ab640492ac9287010c4a14e95868e3a52797c0431e5d39460218e50a9ef0ceca7b55158f6e54524dfc78b137d551643a9110a8670d24a194ee792163b9a979c04325e54b463a492d09e8f18547a3533d87be4cf2815c6a12055550e3a19084a52b172494a4ffd920e3ff2715c2711c5538461fb8e108777125c1dd4d1586b234529a3c3d9148d16963a1934685ab169416a51a78c7e469a54dc4d31535018e17e8062a2930fac8a45541912a09549cb5461a8c23172a9fcca919022ffc3af8c52aa7b23ac7ce860aaa770d9ca9cd229145d54de20b9229145e39327a9cf53195154d6a98823b056a0ac419a8278aa6708eca335531846a465a75ac50d1d6954be2e287ac8253034c1da8128a8631e1c4fb43bb87620eec5fa535b85e623aa83dc2351ad9068e33b861312121dfc0d1475f869e0eeca1843cb87961d7a0d1d07b03450ec61d883b517f53a666338c89191a106474c5235995e359465941a38c261dfc4fa8d4d09ce1f94a47935b0f36221c91a40bf817e068c078552d8fce4812a95cc2f1ffa3052a94c8f71aaa0de2a93c77f09ce5482a92c5c90b8223aaa91c7f11849548687f86309df7139c77d551f85f60ddaa8ed07b003d546e20f893aa433242490c551995ea24eaa8bc32304f14e9e9d38c0eaa2b22344448cfaa767004c9d94abf957e1f0aa89d457163154462738ca6aa1f0bcc17a837c9d270854749550d87964582a85ca21143d04e6273837906ee031410a8138aa13083401e50fba1f6307aa83c01902494eae9d58c6aaa0b33244488cc2aa0732844488ca6a6ff4dfc67655019966224465c538398f632946168c912706318a085c927021553fe17982f9097553f633c8cb4a9f725b464054ef998e25ac65e51a3a346318aa70c96b19b9531663d896b18e1530e30392dca97731e44b48c7aa96333dc4b48cf8a63b4c7467854ab869e2ad2a54c103077e0e5a4ccc107019a2662a4cc23d0f69518e6408c351d4e2feaa23c23b27e950f664683bd18bd4f3e04993ce94ff2ee47448e7914fd50c622a917ea85750342465429846e519aa01c5ed0bd2135c04753ff81260244460524b85e20b4a903d24b022e481a9d0c3e527414f8e23e847f23554f1619d84b4a74f32dc6638e6d18914e1623e8956a707145c7738d5724d53c067808c1f07823152900c34f083e48029a8c3cd16bd4d3e65b8679198d4bf65ef94ef178d2bce4258af2a553192458c837b04624aa2963c093012a22bc2468956a57307c43bc52b787d612f2950c06f295549be23e94b0a4a3045401d410b9242042a4d5c9ab14cd490620a8944a44f1a543488caca42f2ffc3448c04a2cf30cc1e78bf8a0ff0c7410882789f0f0edc6304f7b85f20bd41554f27864612da783c6ab07d2039c0f78f8c8217042c3454e8799c21a546074aaba2a615cc97e938084bf097c79346f780c22aac37b4e51876e3a1a54bc3c917e90e160d481ab06f1042e490810b26f5054e05980d882170e147838815194e)) (q (ReplayFast.packedGroup 6 0x1d1c903448f887e14fc2479457046e0a9c03a84b509de27a42918faaad375ac409555958a4615daac7c11102562054b5683eb1f1a4d1ca9ac1f326d12556b56895482235ab4088895581d6191c2b985c52741044609588152d5a0fac025811123be07cc0a3969a822304ac40a96bd2d5a0fac025811103aa079c0eb8f8d01ce25542b19535037e042c98b8716aa6b07540eb877526d24c5e21f84b892ab07549e2895528ae13bc98b857692ab07549e281d71026205400d853f12aa4da28cfc9712d5218ca4b8c6150c2632ea4aac6030aee37bc3ba453f845a10fc4b8412bad7a5ab41f5804b0256024c08c811703ce54d44aa853f0036467a29fc12b2d5a0fac0f38f8d00965af408b956103aa0dd425c412bad7a5ab41f5804b02563e34b5181f30a7e48342948fd30a4617b4b4f80170226291c13c82b30956255c9bd453fad5a5a8cb5e83eb00960cd48a482b3045a099429f81150a4a199caca412bad7a5ab41f5804b01d6037407381472d7e515cb53857b0a461494906812b066a563ab5fc01b045a54c43df80132d3e14a48b556a7a8ae13bc96e807506765a9ab5ed6ad07d6012c40696bb2d7a483429596a30afa03742f189e308ce04aab5ec80d07d6012c97f96ad022207540f3808b1f1a149c073857d0af616fc9e2d2dd278a01d2b5dc267066a0acab5cc60526d15ade29596b58bee15e2b59c34126d15ab61f586ab029a0544b568d932d355ab6b5683eb02a21aac21f96b126d20d0458a91431c6211fc1c656b1902a4da2b57c3eb148d5ab60a686ab07d65aae523937aad533db436d8cd4ad4f5a9415984b5074609e2b52c09501220cd4159838d09695a8e1f5804b1f1a15f42bd81ed0b7e5a8696e91f500e914fe13c8095012214fab4fc03b02565a76116826105615a6e5239368ad33171c47593688a7f14fc00c812aad2f11f425e56958d564da298fc527263d5a4e79d826922d15a462d293baad1f0f3c1a680c706d15a3640287acad171aac3539510ad13178c2f7877aad0f185466b56858cd60464adb519b86f2466c076968385f601d286dc61b21b54ade22981f3256d5a063f9895cacff0afc41b567d900e578ab3dcc830cf23202a88ccb92a2233b2b3cc2f705fa12eab3bc23d0f5d3d3e2fe8f4ea76700549d95633a41a378cb195675900e45421c7d0cf071d59ce08183970f82196ab38c84d109e26c256cc0150022004c56c566f92da3232b36c1f3181959ae8f08ca4acd311f425b566787823672b32c1e7256d598e3f0895cac47588c66256618fc21f62b2fc4d50a6d54fe6418c8d121a45fc3c091649ea732a46358c531ea654fc48691ceacbb288432d565b90e22392913c8030fa9485e9139216acb3098c55751af823246baadbc0112b6d595e1088272acab09441495653808633e467e87e9272d59468a4820d04f1593e62a83b71875593663083b7188d592e69d89871cea279415c841b02f21022abcc0dd288d3fd62458ff5002255e2b24cc8d0f0e58aab23c2ed05a1591611d83e906ed1bae3758dcb1d352d1e68f82692c862d1c28f564384d242825cec03700662e745c54fc784d23f1ab20c7fd0ffe306ab03d10b2c0e33a2885c7ff22155786af08ce90fee328ab1ec0192c7958fe635868918e157863f995e0ac7b149494255638096558ab1dc3bd191158e666d87e919bd58de59f823900e934461de8d10ac6b1e0478156339772375c847563180662752b17c4b7097a4b0c96e82fd2c5b06ac228562b98ce48a461a562999b61fb464d5627abce327cb12c7f719c958861a79620ac4724346305621921a3c0ab0fc7812451587640695d6ac3725cc8095619abde327c3fe8cf0ac2f0ad41d78390ac2b33644b58cea82b312ec0ac84b6ac2712cc25d4d8f84d2363a89ac6a9226958461388356ac1f22a440487d8ac1b21f49a9559187c6012cac8560b976e438c5d956098096365ab03c7f9185558161c695bd21f21f7ab01cceb155230b2b00c22b055e0ac419d83eea533018c94c55ff99d636cc6795485998e303c6248c63079e5212967c813259d493ea28924f17e957f640295989f5b0fac7d655fb846a1ed2afcccfd188e107c63c55f799f21e0467555f58a4e135aaf9cc470fe63102af8c04d0af136c66528cc71b6233aaaf7c7e90fda328aaf6d547181d57ae64f869319b557a619e8237056908ce11987aeabcf1f8c3f68c9cabcb0cf415a82fb11c9578e1f49292abc31ff464e55df99fa1fcc67555dd92d246aa377c1e70ddd576e3fb87f91835576613390a0abaf099c3ec53f398da4fcc6264ab599162fec6418c7f18322ad46275383a70633ca55ac517121209441df8103156a49aaaeac8b72161574e29b95b296af2d5c58c55d190821eb49c455cf98f23f5c63055cd8b82183aae5c8b90a621f52ae4ce3500250f2e70a83caab8f17ac2f787d4ab8b0c6c18b87d6ab870c7419087d6ab8333246258c65117e30420b0c1610099554665c9551199156fe3e988e4ab7b56cc1c68d630fad56ee19388c2ab7300f401f87daab6f00540099594ab6b31041a38c5a879732e46538c4b185e30441e58cec96d31f6c3ea8325118506e60dc8b68ab671f6c89e87d4ab6317a42f287d4ab5f1f5c2f687daab5b177c3bd55aba58612e2a81d503193d4cb69968b5b107d548e3c388329a833504a918c9cab53) (ReplayFast.packedGroup 6 0x22b478c56c18cce075cad956bdab8e56cc0eb866cad7303443195279a4f21f6a994d05920e6046499456b791ee0f3c1b355b9873a29246d784531cf2105c1a4821508060d9c15b9267818a084c9d752659a3e14cc13488072b5e590c93395b91e624994ac356b5960e2532b59cd9701263f4cb57c7730ef65ab60d681f4ad530314075863319713606aa0810926c244746c056a78b0a224c418569f8ff2257221ac3e508695a665e9892717dd55fe037871ca86f0aec2014b57963202f45ab518b89a2462a8e1ccbd0c2632b270ace15124e25c2833cc4f2386318a7a0c53705360254abf49719e8225c46544e11a0ce3844a1b4fcb9f96318a6afcd5f1a015a566668cd5108e33425c2cb85197559468e586352b7f32942738ceaab1f181cac5557f91564cca7a0c9711e81429627985271b8a4292ab0cc910dc632028c4ce111fad37aeae28deaa14b46249134437886e104a08fc11f214a19aaa84c7430ee553de132835ea78b19b433481d72789537ea208074a78b49ec092864500324ea63898504a2af455c66b52ff8a661412942cc6519ea4e641288588a40f08f403a51fb803645ae1068ffa9edb21b49a945158a22145469344c3898614727aacf6d19aa338436d8cb69e7b0edc793c7f7229d3a4e3c78a5e93c73a4c31a47598ab6140c29b863d1b0d135626a859bab62166a2b5c1d7091d159615982b10676090a29fc9e31a3e11e46b144ef8a4e13cc2bc412b80ea377c79e411180960facb5d8341266245246f181e702220be425f4111809600f41a083eb26624524131811103ce01d4b3284bf03aa06bc0b1411180e201cc302824309fa21f4adf8578807b0fac02581111eaa14fc40696bb25fe159403a812b06824cc48a484ef1bc6079c0b180dd007a149ca8444ef8c0a5adc45585c711c904ae09596951eaa159403a853f07d6012c40692ff025645ac2b596af01ba064429384ef0af1159629f880d250914fe09585650a7e0fac523815b087e0fac1bb857b854e12fa29fc56522d610fc7aa812b0d521aac1f5804b0eb20cec19a80752d5e03740ad853f032215ec12e847f09711d662b2843f07d6012c1598759268e3c9c3aa47599eaa452411b8075045a0fac02582b30aca10fc09580dd02b65424b5287590af515ae21f86ab0ad615848fd837909ae03740c8516b887e3d5409586a90d560fac1a0881512422d3c56f90570b821c622bdc4ef002a148cb5a456582561aac088857b0aca15849b4834126f6384c78987548eb30a5c3ac82788af704ac903815b1eaa45ac2bd80950d565ac4b59875522920dd473952079eaa45ac2bd812b0d560fac02596a12d625acc2fb96990af13d5608883eb01ce07b47aa516b8222012c1f581e702c6024409586ab2d625acc8a4875506ea1d6623c86ee8eab0fac0259651056515ee09586ab07d6012c2bd80dd00225a8419a96b1056644f49b4860511ca171c2bc457b82561aacb58804b07d61d6409586ab26d200f61f5804b2bd201d41f5804b068218148a1857909de00f2095c11107d6012c0b48aa72b1e3eb406e81e702561d54903875927524f142bd93c5240e04447d681e700960fac0b480eb101a59f4b5d801522d515eeb588d970af655fc2df95e900e94f16088804b02562a9cb5881111f5a012c1f5816901ba2a9cac7812b0eaa481c0f38759275200fc29380151dd2365cab082372d7201d29d4c66f0a4a4f52942c23706764522903c12b0222012c1f5816901ba2a9cb58936907d6012c1a085ff056645242be820d0a4600f23aac12b0222012c55387552d623f4a3aac1111f5a079c02583eb02d20374553848f0eb2537c02581111f5a079c55387548eb308b412f80128eab19b4247c755124e1d62095c04b07d604440b480dd01d6563c29f8191087e3eb40f3812b0a46005419a848f22860c8c4c2448f8222012c1f5816901ba03acac7853f03223eb40f38523002a2a9c247847d04b9123e0888fad00960fac0b480dd01d6563c29f819103ce148c00a8335087e0562095c04b07d604440b480dd01d6563c29f8191087e2a9c0958075046e53dc19d93952292203413c832302b104ae277857b0aee20548fd84d682235ab40888aab022a046c08c958f091e14fc01d8525250a5ab4b5e812b02160444555958f091e045429f803b0a4a247421f81190236012c903920d0eae0cd4a735207812a178413c857729ee13bc03a448f8222046408a8aab0256205440996ad07d6012c247969f10f64f149b4868b240e1d0c9d481bead3f044408c81152d5a563c08d83eb00962494b4f833506460aaca7b822d00ea00ec27785912d47149426b569f925a1252b4dc7510cd14f16b56958f0222046c55596bd0256042c409804b003614949e2857709de4b7403a823729ee503413c558f87d6039ca9ac1ed1f194f169d484d70b6e17742ce448f8256044408c8115102a5ab41f5804b091e481c2928577278a180c9b453c5ad5a0fac9e28f8d03da5a829e2c3eb01ce051c9e25207807608b412f920d0a5215dc2fb8faba5ba0dda247c12b102a54d42474955a9ee01d2247c111155604ac40993a9102a1a2c6c59368822304acb5683eb0096044408b811312aa563c0738147091e5a6c7d585fd0c06483423b93c49f57012c1f596ad0256044408989552b1e039c0a3848f2d36205434581bf08f6))) (q (q (ReplayFast.packedGroup 6 0x212442584152a42353452584030dca35ec10089fea77332146478c93189e51fc68592d5075e010c02593b91922247c4918c8d18ce38449d9834f089a4bc440a86ab254e3c1c30495e919022d3c5b1861511c21dcc4fc88870e465ad29dccfb7191f245c96a8d0b189e51fc4928c8d276624a4633834f123a32441d79409191e4d129d9c7870f02322cb3e8c88991f4b543508c8ea68b24946468927190a010c641861b13ee2acc543934506f62ec40628c812cf6472a9a2c215047648146444c8f989e51fc68592d5075e3244633834f0086002c6408fc1124e1d0c4928c850cd219ac64695610c2a143408a8119268a322cab18787219e47bc5608c8f0f8e4c84123895724220cdc8a18c7f0d1a549c9d8cc891022578a9a2c7432d8e25a464753178a4a5afa005d1d922a6171400551f381f219aa804cc932012323448f91f2a013324c80491f392b23242804c7ed1926313c4918c6712c2323c4368d5718322f64aa38c349aaf40246ab9086a38f1a5c1c851ad954a32228bdcc911902320cb3d8de50dc645ec7e04ff1843a001c015836503363fc28bdc9271909448630d861519061a6c6404d8f8912122c6c7801c9d83204caf141fb8096407408d8ec1039a07ea6b1d64324ca09a468f8d6303aa0ea2847c90923e53ffe01980350b122dda750c3e7262d36fe1f58dbe9d1305d41604de39026385a5dcc61b27a52b8e111870b21a6190406284d922412ac630a872b1ffd2a7e39593b093b7122c00e419186b2105c1b281912a96521a0c8d555195d00562e386408027139c5fe4011802a0044009803f235900760c893450026004400a803f003a57741d5802d12b900fe0c8934500260054008803f22f63a846f183ab13b6423c016960f156206e6400895c8323276c847802d00260054008894712b225945718e8903222ee41e696d503725a7c54f41b9a2f63a840098015002200fc0dc8803277d10ae3fc848085cf0da41b2819b05ce10aa8bdcb1f1d122b944b29344963f276c84787ef005a00540098011163e2b8c0c88bb922bb0f344ae4b1f95ca2c7a843c043078209445f250538d4a45721d5c9db211e483400a80131bc600441e983ab1d112b964ed908f0fde00b490680150026378c00890531d1225741d5c3af07820eac572505393b6423c0168eaf87a6257272dcdc320a52bae40387da954b1fdc4ae49db93b64d1400a80130022471c014945a93b700a44b28e8885d70bac15740298052445cb698029123a276a501c6db0c2a372201cc23b28a500a6016920d002a004c6f1801114062bac72d8ab122f63a843f6802914062bac72d8ab122f63a843f6827b005a0054009801100724f543508aa512ba551c1e1963315c900e65018aeb128e45ec75090872766396c558827b00721a843b38aa52a8e2ee4b198d931d5e38c201cd17b1d42280c5758e5b156200540098011007248345538aa52a8e2ee40c893b8a2f7421c9d98013002a004401f8de322f5421e5018aeb1cb62ac43fe802d002a004c008920d1bc62584014d3450b4a00a49ea90870d422a948d9c3c312b9396e0098015002200fc01c920d0d3e19bc2d291b317ab182440a857c940700b400a8013002248346f18bd5268a00a48438a03003a396c5dc83b712ba57760098015002200fc6f187e10fd21f6c7504e5b8026004400a801d03225772501cbd5268a48346f18029210e00b400a8013002200e41a096d7101620447508a9f14062ee41f282ab2db2396c55256d987ca07cca73837502c5280eb6b87e117aa4d149068de30052421c0168a02adaf0d045ea93451bc6004c00a8011007e00e415982af07ca0fac5dc8aa52dae2ac4aa38ea111521f62b6bc6090af223ac3d595a297ab251c00a801300222f544ac8ae3123e5b5c4628e1f23652f565ea96d780260054008803f1bc625849d9917b90161f6a5eacab11d4245ec5ea861b0e564b9c56c96d5923e4ee28bdc015002600444ac917a936f0d2430d817501fa031c89c89b7146d4b261a492c8a93f088c75943ab88f60eaa697c61b031d2dd607481ef02c92ba63018b8c805b004c0088015005a00744b089692da929fe99f8640805b19cc0098015002200b4574867914fd00b63398013002a004401f920d005a19b4b6b402dadb219cc00a80130022042c0168d2f16e900b63398013002a004401f8039005a5b6c697949eadb718242bb402d8ce6004c00a8011005a2a943428a7f9a5e2baa016cea1005a294e3398013002a004401c920d0e1618fc8d5816503e6516a016c4d90ce60054009801123b22ee4b6d949f101e15b440a8a9f211e0f341118aa9157a2824a12877d0eb607cc0168e8914fe0d942128a52adb7004c00a8011007e48344e756d980260054008803f241a5b64558949f0d1a1a5c57489cf15495b663398013002a004401f8039241a15f4304911716ea1a246c88ae8adaf004c00a8011007e00e4a4f8b750c1220242be56d5a38e4d12863c6a5218d187630e878d14bd5b4e4b193449aef075c6bb8126ada31a7c296866ead9f06cc38f56cd8b7e17143bc56cb8d4e41f2b64cb4f01da3b8ab5fc6a300960fa408c81152d7e00faab1c7e119161f8c3f68c892ac631fa723ce4718f60d3c63156c7901622a43ea85352d8b14cc33596c382320454ae4803a9d6f14cc4f98505046a3ada78ccdeb2b8a) (ReplayFast.packedGroup 6 0xd1c1f7891d26da50244928c8d166a2dfc5e18c8f124e3214648892918ce106408a8c83258e294c4ab84530a06186c0218787219e59241c788f9147a2a545608a2f048e474c5268e511afe0d9c7128403015a042410a80c502de0adc10980c315ce13046948d81122a3662529c927190a186c44388a91162322c00e878703d2294463f87ed27a5140e48e936d12524b1c4938c85166a2dfc5e18c4f191e0ccc61a83ef192250246338925191a106408a8c830c360d1c02180f90a0622a44588c8b003a433c0f48a9514a2250c63f450381f2249c6428b3516fe2f0c6278c8f066630d41f7891d19224db4a04892918ce24946468419022a320c30d83470086255c22992111ca20c8c51e90cf14be322c3c0925d191104561a380430d421d0c33580f9022a0464990895708a6394451e8ded1b5e292480d8d7f1c4a100c0ba817104020b6c4c38ff32ce21b9c49d43ef866630d46478bfb07de249c48e8929190a32449b6940918ce140c63f869702aa320452987431bba1a649638669201238a44058f071831402629c8a17003203ba714c92911521f5c4ab83232421294e5fd850318fe1a5c1f7892918ce24749b68927190a24941998c35189e0d1c647804319064a9c081861b2a8e3224645880311521f5c3ea82470a1a473c1cb450387de24a4633891d28124db46488927190a24945fd8333186a323c627850302aa320435288bf254e3224407926c917f18249dc45038c122fec33986852772320a1f7cbfb066630d46278c93089a4bc47e0892312423844642850319060fbc33986910d2e320463f870b1dc6182486e914c87df313c1998c3517f6324c7e092f1089a248c7088921190a140c641891f191a319c1a38c8f0086294c7fe80f907de1a7c335866d0e4614342968c8b112225345838b050f2622fc45e43ef97f6323c63f83ef191640248e38c8887df013c63f8bfb189e323c7e092f1089a248c6338c93066630d41a38e11124232142818c8314a63ff407c80432312091c1f7895d12461f8440087f70fae1f6cad78c19191222b4299801d056221b43d68745047219ac5b187591e4a2512529cbfb186a28f46d7895d117e31fcaa387f719163224436903b042a518c1b480c51dc522fe4908c85123e323402186090d3e22fc60c8a5319161f8c8678c890c2a43246404a539ee2366c69682631cc122fe3f0827b0fde01347148c8a8a071a140819555117d0cce6478c4f14a62fec281912118320fcca2d8c93089a4bc47e08921124632146338e11069e0ccc64186852ac7040c8bf95559d7a3bba199c6090d3e0cccaa587450ef60724335554b803a1d04b574333923e32344918c67012254fc3be8b63127a0ccc47388eb115a1f846ab8c8aaa7f0e140fa545b94a644842818bfb123a4db4a04860928b61a7c9dcc743277254243bd80912d59516e304945b191e320ca87c68512b944862818a5317f6323c62780432242249c48e8929124a32149b6940918ce323440a8609069e3c4c9dc8c830d0a040c30d92a7191208ec3d984d909fe3204ab086312a422a1c3c38d3319160e5c1238356a54f249c6428c830c361a141a78c8d0f024a9c74284530e46255c454839119154ee630489290d3e1d0c96393b38cd61dec0e4801ca243140c5298bfb191e313c021844d25e23f0449089230c12247c9d88c8518ce38446468c89069e1e0489092a727663204348861514be28f48c48391048e366c64553b38e163b8c076914ca54f320c30d953ea2431a7c890953e8a07294c5fd8c8f18fe1a5c281844d1f824a9c8d693b190da2f629a2c20d04e54a9e60c8bfb191e3c1e4008eb78d2e2572281ca5317f631fc34b8c8f123a4db4a04850303723062281cc7f1d6e1f843fb87ed1912322c8a8823b1b8a2cfc94988a9155e21bc9fb829f0faa23a4268829b0a0603b46c34eb7991e2572529cc8f189e3c1c48e8929124a294c648936d2812319c6468c7f1d6e0d3c1f493b327624d14350800b27723202783cfc11e0e24846424a53989e010c493891d125224946428c9126da50246338c8d0d5618241a78a5327663b0402592a7102a32242bf8c812ac2211c26c86152a4224548a34a538c12249c6428c1928b61aac627892918ce0d3c4928c8d191e010c5298c810c2a2574b3d93290e86322c33590cf04a203e4ab2545b98321f843f78c8b115237ac9994a538c121aac07594732626191c94c950f11d6239c3f0894f115e22c44ae8a5103d2294a75bcc191252323c63f88010802257464086730d0203aca39864719064c4c2e287431bba4a6433492c7022a134429c8eb70a0a0be481d545381f23772783cc8f192611349788fc127aa320430a8f071832514c2008c7ea8a730649ea892318ce247c646945b18321f843fc94532ae23222a2dcc8f189e355c4ae8c8b265259eaa29c6090d562d8cac5877d277f07bc5a74f07a7aa3204627892318ce0d3c48f8c8d1926323c02183e9276623e452291891ffa091c07c93b918fe012c40a86ab1e0e57a40b482b1169e2d8c1ba8944a7731a344ae93b18fc24efa647cc4f25aa342c68a83c128fe323c7e08921124632149dc8c671c2231fc1a793b0a77f1fdcaf18c88a763247c64693b31246319c1d7804317862cd422692f1122e24649ea8c81277e4ec29eac0eb0d4e434a9dfc6151f6204e427389f513f2)) (q (ReplayFast.packedGroup 6 0x22d47a5c805277122d645a945f0ce64d2c336866903ae1eec7a5880d27713d2e090801707e62d5a45ac01728be19cc9a5866d0cd2075c3dd88b5009a4ee4402945b28ca171c7a55465817a4f92a2dc2fb04814ee6ae395b2916b005c1f282e3116a21ec9d0c807252522d6a2f8673269619b433481d7116a1f543ef880d04ce39845c8534ba8be14b43dd52a799361c9c6534f7d9efa2d3272bcfa526d12cee8e586e31cad2b7e0eb91de910b098c109486b88e60072434c07100de10f4073934b11090b8e59d8adf05c621a443594a295bf10fc1f28341169e364c0d68adea47b27cc3ea940316d10b8e1f28b3b087e2474171826926024bdc9a39467028e15ec8b4519380ea1c648c7c33b29cd0b8e17183e5167610fc1bb82a729ce0972171d18f087e0b8a8c7c43f07ca248c8c74b3b887e02341f2923d148e0ddc07080bd16762d3c105891d1246464c8c7d18f254e12dc19a829726431f5cad788c2a54f072c86195bca31f12fc25c8297231e1f5a91ec43f07ca0de421f808d01e206a448f923d1b26201c248523d887e0f9448f8379252603c424883851b25464e3f0880d0f76464ca1351cf98220f0c63251b398c23cde1e18c0c8d6b19c4335852d0d693c2e0ec8f0a811b0f94420808f0b8e16f42e185c91b8a534c0468873123a21a421f83771f0208b404595f509ae1904027853113e6473c79b96bb003a522c831c1eb247a12e279bcf370ce60f9421f8377042a3e043f089231242464c6768cd718ca31f467d8cc90c360d3c831519392c231848d98c0c811b023c2e385c929a637141f2808d04c608b4953918990160d04156408d811a023c2e38dc50b7a0f9404595f5231203ac1ba804f254e202c8c951cf93d24bda046c08f0b8e37141f2837906ee0394116808b239e202c953408b811602328e7c08f0b8e37141f28f810b7a57d42e4864106f203941bb822d09ae27cc02796bb0a6200748e792a693d727ac0f052a790f64846492868aa39f538c359408f87ca3f4496e94de811b023c046801ca3130f941bc93a100c6171c32445b7914201cc42f88e50b6e46227decfbd080546264969189107d29d648f868b1142202c3eb891f0d163f049bd88a11c3e329c40591bb10b633b43fb834111d218048908d0104ce007453a91cea3bb148465c4a75a242228440591bb16b610f49e88c4b035e018c131885b25460d047b581f111d21804133801d238e31f41238e1f194e33b43fb8c6500861f54286892b19ae29d46df8c110d2e055465c8d8712e6192253acca708a612840ec8fd7056a1ddc5208041009e19ccb458a74a39f0d04a7194e727a23adc60851c7a58611cc25d51899daa44b28adc1f322b545ee2908cc8a2b71aac7d6512184d2202c8964da781a61a3c11183b3068e3a9c6e08da6a1d7385466495511a8a553a86eccb90dc6335a7c5c8ad115600727b1c7790eee18243584f079cc219c274ccb4b097138fe2958fba9c5312e425e8f8b28c936163a887530a5a587400e474d8d0a1d326c0c3dd2019323ea048af7923a4bc2573d5091bba1d0c386812323b9294e320864509f6140e076807488331a646ee87430eee072471f43ef88da5b143344333915241ca08acc8f189e010c1998c35068e0454649844d1f82248c48f892118ce38446468c85083232243c083ef1906186c3958a5f147a2c148c4894d048e221c4488c8b0fbe1f5c28688092c421a0463f43ef822a3f0448f8c8d083232243c08921190a4bc422683ef066630d46278347191e010c2818daf14be1854640870b1dc603140748367169e4902281c3ef022a4bc43508fc1123e323420c8c89089a248c7088c6719260ccc61a8c8f189e010c51e8b051ffa03e4335866d0e461d143a0894d003a224464593290a663dc463f83ed00a23cf40b58c8103de1d8c5a78641128a3c942824419822a3f0448f8c8d25e211344918e1118ce324c1f78333186a313c1a38c8f0086140c64186a114a628f420c8d851ff9294e4368921190a247c64680431b5e294c64590cf0c2a32043858ee31ec62512529cdaf1b8621b44908c852652200c81d8c7f0f5a085426c836506d2105406289451dc61b6464086150d1a18c2281c86d1242321448f8c8d1926313c1a38bc316fe2cd430d872b083236bc52e901b219e297c645878f207608541b284150836251436c86c70d92160c7f944199926313c51e8b0523122534123888711224974645411587de0ccc61a8c4f068e323c0218bc316fe2cd4493891d125224946428c9126da50246338c8d08320454641861b0a061d243a3894f14a6322cb248a87145e35fc1b38215018a2b9c6448af722b636043f687ef18fe30645eac6ab00962f526c0c4d9190625748bd868109fe31fa57bc7b30f6a1f84407887112ba4c4c9f44ae7808630d4b248af5191a1e1c1a38791108e1f8c8a38f5f1d32136457b967a94a7007461a80431ee230645298c890f0243ac2154a53803a3dc440192272b9237ac809860912e5140e4938c85166a2dfc5e18c4f191e0ccc61a83ef123a32449b694091252319c4928c8d08320454641861b068e010c9638a5312ae114c2818c8b15ce1e04644880324ba489cade824703d23f5c5288a3d12e636bc89487b295cf24a4633891d19220d1c9148a5f145e28f47eb8247155e497460c8b5f1911140e6278333186a) (q (ReplayFast.packedGroup 6 0x43fa523c80f2ae9044e2e482fb16b621f444140e1ad5a044ca6a8c19247e3f341d790fb185e25644b08c2d185610fc52383771bb20cfc5b19633169e21b446e838525720384051877d23b60ea26ecc43f06ee291c73984b714b207ac4f48b4f0c0258ccb2488e716c64c947c58dd8a1f7044ca6a8c191f9a48fc1d796bd213f11ec1d2909f0b5e255c98188af227a09d40f5820d097a4e545e088d70e121de284fc47b1c260ce458b9335213e12dc3a187690ece06ac3b194191aee21f4a2d92088227044c60c896512da59f2089d23f2d16308c0898c2f12b2258461692871855044e91f968b1846245c48c83af0086044c60a90fb2d7b30ac4b4891d185943ee0f996970b5e5b1c23f801d0c0222bc3bc90fb11ce018c25f50fb83e65a5c2d7847f003a18040df86a10d4e43ec60e87790db211d460b834f115e0cfc251892506f2528c61480c50b9218cc4708a8713ee1e1cb5e56c783e65a5c2d78a511836249c61084b9097a51744ab9303085a30a444388d7184e305c3c381bf069e2ee43508c1ead2f0ce4b4b523fa47e5ab2b62cc29108e3092b5ecc270f02200c612523f98260f3c5f98fdb03e63f641d78113185e25644b08c2d18564cd46b5801d0c0248fc5b196bd0ef948fe220923ead7f25142519476ad7b1a84b5e8c1ea66b0ce499a56bd875e3f6c60983cf17e607cc4ac8c2d12c230ac9938923182e0d244908c210e56186c48f8c29122e246402186012ce21df43bc8c1b0d4e17bc2f592e7183a309c9138c250f02139c4fb8ab3150e5ad66bd83630c694c9e4a0923f16c5044e0f9847b097a2474616896918560ce46b583a7003a044c3a3932686370c6c00e56ad98465a2e4b589632cfb30b4b3bc91d185d4a1e0f983e7087e12fc943833f169e2d8cb19567183e61aac3be565d8f16297c10287c68027004c5ff56498e16251293cd2790fa958ce21f8944ab73040c1df8ea91d7a3ff2849c0e7212541ee00d907aab3b290c081965c91b710fc5a788db2b3a0de29d7c2f306854d961a188e4a4cf2d8cac589450c0e39c2890c0e101153c7e43c9676947315649b245af8e8e16ba362c5ef091d176e25c84bf06320d122d7c7490039159629b829b14710e7e2f581d7003903be405912104d257346258f3b07c60f7c60880ef075a03e43ed87d70a1a3e2c0918cc90d0a0e7c63e89231f810e7e664804319da33ec3c083491f820bac30d92a485d7597450f40ef8aca573479d83df19260f8c1d78ced1896448467d878104d2202c229839f0fb61f5cad78f712b7a221c78f81d118fa0d2420b95b924ce16bc73c83672aae08540628cb9275e030c10982d305d6013c2b3855f01dd16be2868cfb0f022fbc5d58b61146a28bc5688a6d080a100c4b682bd05720aec68092a5200e188436086c50bb63fcc2d78830a4cf105c1a48453008627e44fb8a4b145e100c73c8367056e085493355b9875e56e2b07cca72bbb1a5c5524f3b84d2202c8b48f3aab9b202caddc3db2d251596134880b0aca0f6c8b492f68acb202c13487db0a6633242938ca70fae3e2c00d8ced1896159464986810fee56ea593c3e3164d1596134880b06820f7c2b284792312013c95186eeab770f244ae55a180363fea453d5af0fb63fec4b995a0914b2294453801caacb1a9434f8e14a733072c0e483ac83bf4e646768cf518ca30bc1d983471476077c6a455558db24ae2a71c34f22ca3f5aa24c1d90039473607481b30c89124e04980950925441eae68d96a0971e1c66e4d45987e32f46028e6d1a8a47323a9c7530039038e071808a876b0d1c1da467b8cf6441c8254ee799ea324c6328c2f1dce31f298dd3b706f22c64118844e83ef0e140fb5319925649a441f50198f12406258fc47f08fa2c7a967c4a52671475e27f92ce85d708ac1759448a0b7149c81fc4f10ae93b4e606868519891e9e3a291d684db14cc08fc6690e8202a633696c10cd1029e45a8673014e3f94401957100ea02044618b90814f22d4339826d100a201c5c894111186173c039823d015224ac496903f09f21e9c0728ed3023e0dec1f9818d014d1e9e04582c920b5173e93a93188153173c45a826d100a50445c8880700e608f43da80a909f21e9c77193e5204a0dec1be893107e60bbc6ee83a1042637f23d3c073116a2e4433980e50c7e022c82d821105861e9c29a860d003a48f63a2866b03921dd23d3c6690fbe1d0c73e45cf8ce622d4136880528221e943d3923d0c82173c07292950b920bc482d808b13e6135c33485e70b39416e109826f0fa219b482d866884db22d43398081172250444618fbf10ca48f4072826d0e8619a44f98535046a4c6c3d980730c7e18343b9523d8c8a4a6494a4fbf8f5e1eb411e850100e9230e076870d0c8909b633988b501022e4491e808b046a54c43d9850111861f543eb853504de098c136801d0c1a0fcc3a293e503d618fc3ba48c39f7e39f446185ed0cd148f600d84f9247951966f78772a69730343488cb4916f170c43f48b5a42e1eeca2f934b0ce619b433481d70e821d0c45a801d024a4ee48518809116e56ec78b83d9089922d63dd94e3101a0134339934b28be19a433681d70032519445a8f4b0d16113412e843f128a37bc3b08576a9c719cc9a5945f29bf5af433454d396c61df2a32c809277122d6a2f8673269619b43dd866903ae) (ReplayFast.packedGroup 6 0x3040e78016818303040e7818aaee71d84320855912e55dc634c85350cd14c960f59324aedf06fca0c85aeaedb0cf4924576b90e24d4abb4c5c50a095d9e8b483a4aecb203408557638d423482bb0c1c32c61226e44d8db4aebf202c8dd575d8fc61482badc1f31b7d5d664b68c66aeaf18246f58f8b14615d560ea8126aea7083411f57518f0204e2721c6351c860502ba7c1f307c212f2ba6c8151e255d2e6358c6918ea5d263f6914eae8f2f3484282651cc14c8e1a0847b1c265d0471881c926455d1623d847f0d321dec9ed81bf24fa5d0e2528378ae8311ecb9fc3df096d5cf634c877680530d0430488151c3e23ac42e886d10ea2d3c5a992b903e217bc82384bb064e00a2b9cd7390f5d5cee6b3886d169640ecb9cc94504722d8ab9bc74502325b42975c3eb25d55cd6403853f15115cce07c91c494170d34066836884b3282c12c573190ca3efa442c22f11094c1e9838956ae5f1a6c936572d89e657d2b95c1eb0ef145460469150a86f0d3c4c38983137a4d34a1b57298a5a1a7c08f5727a4c60eb2b92d0d30e1603a483e8ddf0b9e08cc06f56fb81265bec91c572380765c860bd80c2ae030f7cb4956a78d4e191483e80dead0f0f8cb49559f8c1a177c3a08668aaf31c2493a87632b3d45b63bf916caa83008cb80519f8c4a467a0c8c49703210e3e485838ea6df19349b7516d921245b254fc787153d429600d90a4a90b010ca42518b8036462a4ccc347133107e600d81f8a65f0d3cb434d578fde355a962c7872d4d35264858d48830b1c2c87640e592165502045c0e5011506060c0808a82f705ec0454121830a022a07ac1210115036e06d808a81bf037c04540dd81ba022a055c0ab0115006600c80f4831700640c54017802e062a092c0170249049e00b8126a0d7122c1c64db7aac23212242cd8102362f3423d848b09121214487838d1b6e5c84997906b04ea55e4045506b846a4c3ca9892c5123a0ddc073887d274a41aab90c5290d4619bab8fd0cf19ed5c763f78c2a82bb1c346c381a902b95c6e3f4895cae33218c42d9210ae2b03a438684ff0c855c4e39681091dd9564e66a8ce10e4a331aa30d593196d43ce0f890f2a8b3321430a8c80a6df4dbca3094590cb2397c0818bfc87a30f445fd8c19077e313ab87c23504254d769ae8cb0ad2312fcb8784b896fb2df44dd808a8307060c0455173aa6244841bc50638cd619c434f85389aef249c431885b0d1515460f986ab0ee903c634f8550817b03c405e8c4681e30d24b4840bd9aee5c4c63088f7268e10fc1bb8921123e24746698cf719fe0974b8a894505f65c6443f80bd01e2171c2e193810c82418c33986990d4a331409395e10e560ea48b9808d01455c6621f88771bbe08ec0f88e99097e11dc97d40f1996a0ddc17d8cf711ee23d4674849110fe170c05e80f103e659c43be8ca32bc219cc09c40bd99d2210410a8017017a516c9718dd719e2341c1238e9d00b235e2b8ac43f06ee1c2c5b18cb505e608dc11e8231097e30ac67481f30eda1d8c3fc8c0d16ae0f5c335852119895c4e1a79691924631e26bbc68b1aee31841a794029aef1a2c67e895926d235dc6238349280724a4a5d4d77ae260e941d39715062e10b421e84bd18f207cc0f59403181a3dfc6158cf107ae1fbc6bb8957064a5a426bbc7670ec61d0c6bb9717a8be2572b48cf7f0b5e007413a89570bda005c71e80f121c2049aa01d713069e31841d28349188e0c5c25e81eb1efe33c40f982471c2623c48f489bb0b5e255c492888719ee500c10a823b19d2341c9028059272d500e1bd9209017a5a440934317ae2a4b7421d83a51c2612c418b90d50b5e4bdc4dd829712ae5b3449293ff227a500c05e837aae2b0e9425b831706ee0a5c97d571388f611d4630834f18f15c460378ddf0472204c3d7570f86324beab86c80705c64542b85c08d2ce927569b48677923a09721c5c8f50cee145c4848615152a2b04a408d990cb6007c3e3872d016e0e2c18889d4ae1303e42c457078eee1df43a3860cae0b03ac9db5703868e1dfc1d987e7293d439e12883b30fce439ab80c6c90d8e06542628d36888f111c1bc56ff868e088c83056fd88ea12e2b7dc533015127ce5be89f2adf356f4ad795c707464cba4f9c9f30cce3cc2b7bc1d92b79371e6e38e6c8d0f1b6c27387fb0d0d5bd6075917ca0e3336c8388ce2878f3e2c3ec43b187622fdc61883c7189d5bce3eb829f11d112ce25f84b7039612cab78c5330fa911260d782f906ea1122b77c09303d61d14947468f99022fec63f868f152732045fd8c35152632121ddc5710a6a36320aec15d0eed0ec61dd83b118695bb60ea866eadd7098c6cd4e7d9b6e39f295fc585257d5ba61a48a1ea2db145c8b68e5ea827504c0784b99874e0e945cc801704e95b9e3b69326adcb1c3c5a54ff58ae23fd2b71c45529c540f62f9903ca04f092c81356e18c2a3252b6fcccd0c2a32bab6ecc210c2a3072b6ccbff0c2a300ab6bc07300de1c647ae56d5a1f217c2b69c6690cda4f140eb927b0c8d5b1e62a861b18ad5af6664861b19ad4eae9d58cb8ad5b25bc52f568b9a9a35eab43c46122fd59f60498091118955d660b83491825030e061808aa0ef41dc620532588fe12ea08ecc7d0692312a01dc11d0075476eb438cb8a1ff0c9418b88e2a1f711fc00e4dd98122))))) (q (q (q (ReplayFast.packedGroup 6 0x53649989591abe503c4228841029a5b141a0930d08fa11fc7028010a61b0d04718949703d6181ca0c94ad002138261f2834108f63d6c72a84cf074a07ac986414d926625646af940f108a210413d8e091f9611ec1ec8e131046427c1d280730c0e5d3c051976f029a071a704c93312b2357ca0797852f063a4c672825119ce09ec95a8933003e249cb4a804312de38248cf861b14be28f456083970f8e19444ae4e0984a2382452f838f1582114c6f8888711f538263a189271c125b7abc2c9331d2609ec95a801f12b2357c4939695281e010c4b7884719de0944bc2978714be185430d89e9233e1d0c704cddd0d3203e433483970a1a382452057879d26211c677825104f64ad4499801f008625bc51e8ac1072e35246f88a7712ba114c443865111f6467abc2c93312b2357cbc1c34f12523dd2bc0c68507215de648583471bf62ed2749d39112662114bbc8e92a38b07ac46b8607238d3a4e8e28845108225ac2fd8e9311c14aa63a496c2a38b24cc42287e11016202400f80c1238a24cc4ac895d281e357c33986810d2e16bc8cf8f3511e1471649992a908fa4712954c933238a21144568809018224cc405801f0fc24aa447d919f2eff1a044ae4f7598ee211c6394905920a3dd2bbec3a30fbd5dee00f8eb6839f22ac0e75779915247129c8c96d27215896af396248e971d3c3a5801caeef238c7ce88c4a9a31f8482b92b4a92b0cfc93a4e939d26467c4998841108a182406086812376007c0dc96c4a3ab3e2c8ea94949d2721144208e930a6a5254a688933108a4714b61c47f26053a4e420884529a23a4c33854d18e821d14a4a4e93908a210474981d70e825252749c84510823a4c45591d49d2721144208e93292b3e2c008833911c53a4e422893303aa4c0c8e2435186a23a4a5f4c3e317d14fbe336866902324ee2954c96b0bf54a5e2e0860aa46714cc29a96c29c3b3e2c4724be982364b8a2fdd2a919b10eae96e84a30bf5007ea4a801f2d8a0f047e593ef1c3a0ebc6b59389246611ec70983a517d210ec0519297266a0eac45784cf281f58544b592a9908e337294bce13028e4eda5f4c4b9096e051c19f8be8a467007c8e2c9591abd46ae3559158a33f330c4238cbe9c3b007cb6283cd2b1127a66598847195d030665088471939007e616801f079a312200fcc2d003e0f047e5401fa7120ebca4a93ef0182007ca6c811723564cd40f9937a931311dc23c801c850f27a46c0401f8182007ca4a93ef22f20a1c4c492e126f526269c48e1d13110a1e00f80c1292a4fbc8bc80f902360a1a4c4ccc7271217fc6af83af19f221040e788e119e6042cb4a861b05160ebc74e8ac126f624646e181f32ce21aac4c486d902ce355465b4287998e4e242ff8d5f075e010c4208e1d039e238447382872782042c1239695074a1cac22984a3129a3e045838cb702663bb270ec5ef1e364dea143d3890bfe33e442081cf11c2042c67996951d3a2b1c51089191ddd03069c483af292a4fbc0218841124e11ec70996951ad60e946c080f9198e0a1c0608095115e09d42678e3d19c2205c06280eb238a32dc54a8dc3233d030689e91ab12ae5a5ca0c87690ad5007e9f79495075e007c6b580c11a020a1e985929700390306a4a93ef27120ebc028801f050e331c6b58f8b2bee210470e8f17065a0e9400e80f904de533429880c1196e03ac58c40c1928e184c9bd8ca50d02010cafb93ef075e4e2430088230b16503c2f896950e463bbc54a80c114bd38766528cc70d0235ac7c59179075e33ac4f493790c02239c2518f81196e3ca409c4be981460dfa00fc051292a4fbc00f82879b02436423d937a803f33cc9c483af292a4fbc675881b194a45e40218c2d2bee33e44208cc70d02145c1438cb72e0a3e0407582150876028c00f8aa909b24aa4b4a861b153e2fa4680401f994a331c28b8ab3157635f46d28db1003e0a0c44392330aa90a1e6798ca5198e145c67595bf050e36c413e82831c3a5612143cac1158e386c6d28aa9050e154a9f7d3ef2d8a53441e98c88a9a35b1442394d0ae67186c8b75589ab123102a4ad4952d8a0f5c478cc0b108e301a411d2dd097212dc0f8833f00e9133e2d789568183329435b9179185a4e2447888f719d633e442588492bee2d745f58ba710822a5454c813314ba2c1c4ae83af07820f341eb8fcb1892303c0f993352e6633cc0608d6b18f600747c5835306aa173494b86011abe239c26783a7074a09bca6684c11fe6260c367846510462532267c353194a23c447b8ceb10962d745f58ba708a6128c4a68f81104632dcadf90cd0a1e133ab99c8f725ce45b4680824717d14a5e9c488a92eee4c0c3918ceb19f2212c424892918f657dc5ae8beb174e249cb4a88410126073cbbc87470ea21784a3b9475101633846638d0f2222028c616861b008608447e592972e660d4c1a48c49038e384c07c9457238a13049308a951fe65c1452e8f550d915cce021861b2d3e287c1d78a212e660e9abbbd38919d622a4420847b27c63f2c0e78ca52ef2202cbbb8c2d196e1a341085779915223842ef87d4aeef21049c488a9039e3294675880b185a0844349868119c2331cbbac7412ee108461e0969e839f20242ff88e0831722a4401903b24ba43fc9a240c1885a0c541ec846f149e0e940608413063a0844b238e268183) (ReplayFast.packedGroup 6 0x5fda770cc2f04a21fbc52f8a3d15820e5c3e3895d01f219443398cc91dc2059a788d2751972077c67a871719920de4770c1b101ba01d42e285bb1dc25a8c6534ee1880230ba38bcc2f07571fbc29041dfa6aa0ebc61783cd18960f0463283d7182235cc66483d319261c5c96e85c10b7617140d981df0db21c241d58cb89ae72f34788900c87573194608980503e6335c30a842d18fa4b742d1841519ea010c1d5837b048235cc67d8d6b23721a2c99a82cf265935ce3c88c1103e6335c30a8c651a0230bc3f78bef16c22eac3c3927312761a2c42793351ae62a8c8ab8ca700a23b840b18a95153253346e190cf158a1304318863306aa0d4c9a497d32a81455e0f9880f1e361aac2ba839f02cd3b862a0894300a23b826b9c78719ae185460887ef17de2a2c099879322ae18c46cc934906aa0d4c6b989432ec252026b9cb61175635ca939ccd70c2a30445f78b6117562bec6f68a8b0266455c318838b06aa0d4c3458d73994e3fac6b98f1a875707cc67a8c2f0fde5aa45438d7d0d164cd413a83a508f2262425194770756294444388a52ad91c5e61783c118ca0f3462583d718220f4c64983af03be33d40218cd70db2467c65c871723b607ccbf981b100ea17142dd98052d522a1c6e1868b300612e4788846f24e62f346648377185e0f5c3f78bef175609043d68a4711aa329c41f8cfb071650c2c02c68d0cf2329c9708cc8afe75fcc61741df985e018c2e480750362077cbf9c3cd2fe6312a0efc5c900ea06b46808cf5185e1fbc9bd8fb70d161c3465c81df11ba0ce44ae86730cf21dec2d28cc883bf018c6808cf5185e1fbcc018fb70976114c65c871723b6077c1c7d7991821077e4208c2f19ea53941f383e1189631940ef834704a2216c1c78cfab00730bc1d783d3097e324ac00c4f102be191abffc7ef1002329c85e8cf4affb1a4460857fbae92329abfcc7ef185d5fde2008ca6afeb0f3461757f3875e0de2bf8cc65078230babf7c80302155fb6405810aafd7107416057e99dea36ac0eb812491031eb4acc8880a25f251489780ed1bbd5f9e3c297e586a627dabf1ca0104515f864c889b113ce261c26281769c433c5c71083a6afbf0be40d78074afbb33443718cb2afb7180c27e857e9a8b351465657d99856303463095b919895c8691c9720971b14342e08b8cafaf03ac70157d5ae062b02be7c6072f9d5f4e4c397a4afa307ac8e357cf8e124532be6c0730b92562abe5c09501221d6a693c10101fa349abe4ccad02aa3012be3cd8f25ed5f168578a951b8637926c2cd851de95f0e4859390af832a1c02d8eeeaf7f031475249e39c36370c4f1879eaf7b3af48bf5515aa2a33d2bddccf319fa222467c57b98f223f143f197b794ea33d2983c47b260d5ed64068e38af67046c886901f1dd21d0400e57b188f60f840f9974f09720bd486a83a4af5f10fcb488376af5b2004bc4c3d712b94cae4938cd311e632d45f38ba3124a33dc48e89290f1e33f463c86e323961b1c364932b0b06209c0ba97892a815eae1eb8eb69c070dec11e8e0306f15ea69b697a7923a1132bd2c7290e5a26f2bd1c51718fd5e7e5ca8445172a08f4bcf837caf4313e43da579f972a08f438a8ddf0c7e1ed272cc07310ee396282cd0590d4604647a58668af3b377c4a2579baa1e30eabccc69112b95e5e0af8bc9284156b637c9746a51f1d0c33495ad251d5e5603a92750ee616fc32053f1864e4fc29d9c743116222bc46993b2af27186c4864d4b83d60072486c90d1a955ba671b860c9bab1dfc2738dd52dd154de1a49536af23310c667978f996205546045003a006229abc6d223099d5e2e062841506f15e26210893aaf0f0d3c7d8434583d612e425e843b06895e163c38bb8af071f3c1d2577b9806034c65556e381821b8c90a539184a25b8a6d4c0f91b5103060609390adeb186c39681010cb15b7e3a9909b235e007298bc3e92de91efe2928529009619cc98b816902d603740f4822d0f7e00b2b4ec04b2d3a18243558f970afe1344b4ac0dd299a05a281fc525207d53463a0909aa21b1d14886540f8bda2312924c7c706221f0a8cfc3dd1f013dd603886070b8a4532749c0df02d1357e351804b2b223b240f3901d1fa600723a9c7510ea527a61a0884491e349d487648458c1249220a6d11124e90306749884512662564a078d5f1eea007c95a919f067e0ce42d7814d018253444789589229e27a2ac4d27521f953460a680c112663a4c7ba92b52ef5053649989591abe503c422919f067216bc19f8e931eea4ad40a695890c123c6c47894d10ee649d4b4a54d18d4a5a528cfc9331d263dd495a814d2b1225646af940f108a210470294d10b5e00440f5919f0ef623ac40d8a510d4a23c4b4acf2f13d1467e499940f1082211474989591abe3dd4a688e05002216bc95a801f029a1824060914f13d25dfc8cf86990cd247c480454d1a83222c4304881b11c53dd649989591abe249cb4a940f1d2625bc42288410682534423e9419162e181c30487230e861da469c80c1233e4cf46df8f750d02186c7e58e8511e1534642088451266503c4ac8d5f06823814749801103d611fcb3284bd11e20ebca68860901821a5cb12895cad8b1a648048668a9a324cc4228341281e21044ac8d5f1c0a00440f5847f097a0ebc2d78e9329a21dec986c67312b9)) (q (ReplayFast.packedGroup 6 0x84c55a88e111c61f5c3ea86010c12571429b8973003a006c95482731a2a0cf41b3927521712ad66d7880310161dc430d8c1f26a232fa3b8cdaf18424d446664213928e385406789271b5e107c1a4821310ae09de660861b199d084e4a38e150d9620840678a491b5e37b420f893306920d641fb844b1a2a35fc1b38215018a392c4ab84532982389415b816f042643b432286490d4e09dc55a88e705fe181c3b8946e956b0cdc19e848d03965b34a37427791e62ad2109c6d924ea24eca1582ff281a03040ea833d0f6a13e413b82130185392e4a38e150b5e392c3228761248a49d2725c8f30d4e1a947258337156b25b455a485796aa16bca0c87610eca1da432288572d2d2d564ab8b1f1c0a180419f84ab24ea1de256ccc5d076e35fc10a87af0fc2203c834895c8d971b2c492966e8d97033c493878b149236bc6f6841f06921b2c49280c119a22e7c5aa8ce715b2010c9a8893b1afe30a437386e9044a26c47b096ad10162f8e95491d48d97033c6d7841f0d96085477e892515b32b641e781f318152b661ac83cd076e0f3c91f8c5f181611ec6df46cb819e1b2c23f847d003a16bc7028601115e0cfc25588e10ef21dec93a880f0f6a20ae77b93eb09a217c2365c0cf12661b2c58b945d12ae22bc56c86cf8f6a1ebc0f596cd124e235446993250ef21dec31c96ce8d97033c3a185af1162506419c86090ed212f447183af0fc22494661977f1941033e4b580cf124a3372067c6cf1b5e107c1a4896b222e308c1e68367018a35fc10b900b250224cca048be319b255b40218b491726249c744878b14ba29246f6901b1d7224ec42688291fe6297c20294330c2a186c3118453105632b4a77821f0d96033c391903b180a2c5c4ab869d237a5b7c4578a170cd13ae60218b4917261e2c52483490dce1ba44d8903b1ec2433c66d46cf92d6445c6118daf079a35fc10b900b00862f8c66c8b491726249c744893325021e2c52e8a491bda107c1a4884110b621f449d8eb903261b9c80d89b11fe63d842029433219e297c2298ff9105e4c0c39186cea22f25ac0218be319b22d245c989271d1224cca0492810f1629246d78ded083e0d2440883412a46114c23f847b08fa530471291a3222e05cc0ba83b70b9a3e746bf884110b6080449d8eb9203650daa91c93328124a041a08be312d633644088daf2ada010c4938e890f162b345248ded083e0d241ac962d06ce0314906884110b621bc49d8eb92c5e1b647aa901b07d60f7c60291a32272548c4ab88e91f3e348c305552396922e4c44388a9115e22c466d9117258a548c0db82bd286d48361a0881123763e7490688b1222e32b4b328d5aac5b0d0440883af079e12f460281ed167d55b620f893306b20fdc10a8efd079a0edc1e7923f234630141a0823908f65d04b168dbea86320448dd53558c36433a906c81106821ec47ce88eb0a0213fc3054e4f87c211ec58b8957115e393a5b2c81106820f7c15a48299492406c4148b649ec31af4814820128652f8e4938be31d1325ac6654be392d6249c6d78ded1c36107c5f1893b1d12089477e891710ce249475c4e899bda107c5f1893b0dce1ba40218b491726249c3c58acd069226c44928eb90f02297c35d9029057a20da5f1c791124a03025b2cff308112c6e280953c9167571cb7b4857875e3d823c5cdaf083e0d243c580c506ce0f245e1895912d625a45f78bd70f2e2f9a3c5c05700a601e403d805500ee215cacb80430f162f2c6f6841f069222cc420893b12b225ac36c8bef2d322f5c6c38bcf0c36297c3c0892517c522ce20f8ded16362f4c4b58bd71b5e015c029807900f6015403b88572b2e4d445d980430f162f2c1a488b314be186c5e78d870db224ec0608959124a2fba459c77f0f022f7c5f1895912da25a45f78bc317ce22ccbaf4b1b8d6e50c242bc85728612b5628b8891157d215e4b58bd710ae25a45f3485790ae25b45e1485790ae186c5e7878b17961a646d7841f06922b5458d80c51b0e191c93a84ff067e25645f78ddd0e86381458b8669241a5b0c50b4b1b8d320d9cb5b83cd076e2ebc5d997b317752b5634c887110fa49d40f889590eee1d0c5f748578f162f2c021807b00f201dc02b805300aa36bc6f6841f0692297c42b893b12b225b44b589690db22fbc5e18bd717ce1e5c6bf8367042a03149398d8715a6216c43e8d3f03e21e1c5ef880311521f543d984d10a6e0a6cae3877895a72f1c5e786812cc61eba42bc84100860d2452f879116ca01ec03c807700ae2c6c0298055149236bc20f896d12b225ac4b48bc317de2f5c5f387971afe0854101903b16a24064867885715a628647448d3a8f2f0f341db83cf17662eec5d78795868211ecba7478b9bda107c1a4956d1276010c4ac89692d32185452f879517b64d545ed80430c2a297c5f38b6500f601e403b80571636014c02a8dc3101e200c5e38b510d1a4064867878b0c32215c4c38ad48f2b010c6d7879512321e5a9aacded2ada107c49d88411b5e1ebc3d6821509b23bf448c9354aadb1b8ca18c9592d314d566e1863112b21854b4c527389fe1a9432344c9898e13228abc5b30b6224ea4dfc2bd137d3c4619c81f329ca12f4031939e9dc301cc037871e83bf077c6808cf5185e010c93a8cb923b63c44b678fb70d1607cc2168c7d069e3b843bf8ced148e) (ReplayFast.packedGroup 6 0x1954347896d1c951a3e35d8699119e542232ac197030e37b420f8191108224ec36c80cf128e24cc1a4835907ee19543a185af116211f419c868f11d21d941d786ca8ecb12dc9ac962e8d971f8447988411b5e386c1b380c50c8a1924ab284d90f4a1e6c64e977f197d19560cb8ded083e0644420893b0db2033c6d7834907ee2c5c4518277962e09da0cbc1871bda107c0c8884112761b640678927128e24cc70a874312da36dc58b819704ef22bc8fc81eb0021065e49389331bda107c0c88841127609dc9ae896d1b6e033c4a381871c2a1d0c36c8a491b5e23ec4928453032e2c7c71286010d7a1de462b8cab03e62ed4b6c4277819e251c0c38e150e86249c4998ded083e0644420893b12da36dc58b892511521dc49818e5d032e19520c3cded083e0644420893b0db2033c4938933069209dc021896d14be061c3a188fb0d7624940cb8db70eca2c5c23f935d1cba19568c886550b7a167a0c3c3490322010c52f896d019e37b420f8841127609dc36c892712660d640c38db70eca4d743b889252fba1e04365925d1006489c43e8d150e8e16bcae48f71067209c48098f3f2316159268ac95725721804ade47658f0e1dfcbee885b0d9732bc3718ccc830f0d240c8804314be25b41fb80cf1bda107c420893b04ee1b646d781870d961d9458b88a392ae11fc23d88a28ecb16bc347833911d21f843b2877d2d2e19cc4bd47659d1607c443e896e8d1f16bc23e85c311ba1d943b4868e8d97322c3c3877f2cde216c644468facf201d45708644830f0d240c8896d019e37b420f8841127609dc36c8daf12661dc434787470b5e34540c38d531bd61d943654d538b5e0ce44928f7106b2200c40491711aa63f641b380c50c9219142e387672cf201d26a9cf7f21465d3cb934187819e24941a4819112da37b420f8841127609dc08a966f030e5e3268acf712dee11f44018c1926a23222347c0cf07ee0d240c88ded083e210449d827712da1dc436c8daf12ae24940cb8115162e228a0cbca4908a638940cb892708f623f459a966f0dce1a3a451c01d0c021dcc353877921da1234a2892b909560d9c43e88e9018a192485f85c72da91dc604892a9099e122c08a46cb8d762364bb995b28d771d0c47d86991bba43b4a8486690c82075430088d92b7a285a13bc6d9114622a445788b1119e16bc00e877903ca21f402196ac8323064445788b1003a22a436580cf124e0d24021896d04ee4fc423f8c8b1a2a433c6ee8e4a84ef25b40c888af1162007445486cb1042033c49383490ee209dc35d8d15022a2b6634c910c8d77033c45885af115e007441581eb1c5a1aea415c6a123e11aee06788b10b5e22bc4548887124e2b346d78ded083e24cc1ac96c52db20f3cb5b8d7f2ef6034c10a86cf018248d435d893a8ee3010c0c888af1162007445486cb1042033c6d7841f12660d241ac90cf2d5a2a840f586cf042a3bf41d783cd097a0d0491f46cf916216bc45786cf003909de4b6819111521b2c4938e4b04ee033c45788b1003a07ac2d78927128e36bc6f6841f06921dc4b6383b7225220aa3b8c9471c2a033c45885af124e393c56c8ef713d223c4bb5877095b3208430d8ad89057385441083b706ce031441586a72aca354c30d8ef799323ae6aa38c029aa73854353956510af215c6004ad9819e22bc458801d03d6251c70a85af1b5e37b420f8e4f18020f3cb5b8d7f018a0854415956510af551c64b482b8ef6191446986d90f5e030449d41918d96033c49389471b5e107c1a4819110562b644ab84cf11f6010c4b68d53219e385442b8e4b91fa186c6414d53924e107c499834906b22a84a0c8f5b067218243b08765184e5d3c83483cd06ce458cbc84ad9819e249c1a4847b0912122c4a9801d0c0223f456c95432d5e1a644b68d159916516402190ce95b324cc021896d15424d5464148fd92da3212415c1910d96033c109818711c21f5cbc6860120d5061e8fb8821019e249c6d78ded1c36107c1ac87e110062024060877112763df436c86e30dce1ba43478957099e1d1c78b90a304e225cc1d783ad1afe498c7f081868d1f1e2c524845308f6122424594c11c4a007415d82b902e617344d78d25070725b45bf42138e8623ec244848b11f906463658821019e249c6f6841f07ee084c3a188fb07060644401880b01821dc449d86d90dc61a3c41588e7273e1de4255848c9057033c47d868f0e8636bc20f834906b218043038e5d2c0a2c5c68a8d7f06ce031432481868d1f033c6d783592552075468a8ddd030e35fa0c8c0cf0e8641cc52488fb08a638940b789271b5e107c499834906b20fdc47088e308da5bc4ae2801d2552075468a8ddd0cd60d9c9b386a1018a1eb434780c32cb206421c1c0cf042623ec3a1896d070604544708b1708fe1804adb4383819e084c47d87431b5e0d644b68115162e11fcadb8e050c020d04255877b1b16206c7ec87790d3220ac6a98d7e84271b2c4108daf0692010c10990cf07062b64b5643838d96010c1a4821314be1e343c08821019e249c3c58daf1bda107c1ac8e4b0706200c0608ccd172e2d34a058c2512761b9c374836721021b6437180c5018e32bc32286a7180d0e0e47088e30fae1f5430086092b8a0e0c1394e4b90162abc47191bb052e40ec55ac96d1911084e0678927128e36bc20f83491c2a))) (q (q (ReplayFast.packedGroup 6 0x17c61797f526f64d4410b836719da0314100817903263ddc73f9049032a032c43e893b182232e420294332ffe07cc3539273061643dc65380512076335c0b2911919ea03e46329019250a094422f89871482145450d8ac504121f1a0bcc2011b5e107c1a480cf12b2017cbfa8367018a30bc9a88ced06d6085c81a893300864dec4518cff1756009410a878b14ba37b46e18179044a26c48148a5f032224ec36c86e3197249cc6538d8710025dfc664419183222b5a112c6b72fea0d9c062835922ae1b9c49d8841109a16a467d82251972476c85a86c70c621c8c3468f1b194d0896bfa8c2f24e65ffc65380510f6a13e410d8c1103e61a9c0b2895d0d023324322925102324c4c38682c9114a0cfc99688e70bba2a6a10dc6972f5905e66d7841f0692033c4ac805f2fea0d9c0628c2f26a233b4499937b1bda335c0bc821b12761bc465c927321ee329c33981b8843721344958cfa82f3033c4ac8daf00be30bc9a88ced114633fc66b97ef083e0dac10a8ded02f224ec42087ae82f30dac0128daf019e256402f8c2f206a1e2c4c889e7136a287473a935119da228c67f8cd72fde0804499804326f61d7420f83492fea0d9c10b8bab14921bd481680cd14be087c315878919f60b0467a8d7702f206dc8ea4201819e3eda02fc0cf0402017c7db4201819e4d5a02fc0cf1146256467f8341126e0dac3c58a4906920d6402f83af079e4f446088d531312114c72b94c11c4a5fb410082db19ae05d44bf405f819e228c4ac8cff06d608546d7841f06920d9c062822519da280460880d31972017c322881104071c3459f405f819e25641128ced1b5e107c1a483671402304406988a319fe0dac10a8e1b1bda2b5465382b70eba24dc02180250f162b34aa38cf514ea40ec67d88411276017c10d82030402297c41b86bd26c5017e1b58215019e228c4ac8cff044a33b44088341083e386c6f68daf06920d9c56a8a01009e0abc6088ca7048e010c5b28c6501a632e434c8cc902061624aa38cf504ce2cfc0f882b702de1ecc31c80c5036a38b400e81b72076210449d8a7519f61a5c5218a21227602bc49b8bab004a1e2c5248f61286e017c2ea86bd2c95280606788a312b233fc1128ced1022107c70d8ded06d608546d7834906ce2b5465380c5068224dc13d80250f1629246e181f307d65d6c72b82ad08a60e34a6081d504020b6c0b382290ce61a9c3508a011972385404289b4844b033c4ac841f1c3637b41b58215114633fc6d7834906ce2b5465382b7015e03141a089370f16089410e87f712fe34dc60881f307d65d6c72b82ad071a075498681669a6f0d24067836b12b2228c67f8daf083e0d9c70d8ded042a583c56ac0c5068227a440a8e1f1082452449d8c110db2034c65c92730d4a33b4321943509b23e2c9558cf4856f36bc20f834906ce031449b80cf1146256467f836b0f1629246f68e1b080a50cc22982b704020b6cbad8c112272034c65c8d3703d625fc56a89e91c3e49cc35288411f1633b449d8cf50db24aac26c864295ab07c4229975b18220d0410a8ca7009e1a5c15a83df095e319456a8cc90d322a9467685cf10fa0bfa4bfc27b00862eac0128e1b0fc25fb440888151016335c676897f194d34de6d783672eb630440698cb9227203141a0827b00862eac0128ded1c3612f425d83df18ca3bdc66b8f7d194e3d843f08811101633b44bfccf512fe406468d8d369ec33df41a082151ec22b546644f7d93d2018c7254f618d323d844f4806322b13d861a08c11194e013c34b8d870db21c3449d8f61167e33b27b0c7912c2e5edc0604ef786825fb437d8e4b15aa332439c973c9c971a948ac4ad59822040c342827b00862eac0128215194e013c15782470b12290c510913b12ba34ec3fb957c926f033c451895919fe29246d7841f12660d247db937b068224dc1b38e7f032a304495b8404926f033c451895919fe3edc1a0893326f629241ac83af079e4f446088d5308a626247128e5702e25fb466b46558fe21e1c56a436b819e36bc20f83491dfa0dac0628e4b126d18ae01186f10c5619544d84e5d82c6059c35580509caf07cc71694e49c9724cc9bd8fb7075e0d6402183cd079e256491f93d118220d048158d5303e653944c48e2d2fda204440596bd19da3f8c67a4e2d8c023e744748f9f00c647e2714c359079a48fc1db8c59189e5d6ca284d5386825d3a49bc0cf126d228e0678933118e1a2a067c933030e4db4008c187002225a4063c92519ed0046067818712660d641fb8969018e0ebc1e683b7079e30ac6308c0d08f607ccba78e2909724cf419d92d108a216bc00884cf0d9706cc9f340c7924e061c20f8ded12d2334c5ac8043019e1e2c5668a491b5e24cc1a48d7f06ce1b2c49d86e70dd2031c4d89035044a0b6c6158ce90806102422986bd0d7e433c41a931d110e20a6aec84ce818f061c4938cd30dc632d436c8b59174603141a4901b019e29244998f6114be1e3c3c0898719d2031c9398c0d03e61a9c72b97070b7e190a365c043030e107c4b48b591746249c6698daf1afe0d241b380c5042a2084067878b1266210442693890322297c30d8615198a32d434c927319464a3c0f98c0d0f5e1aee34b96628cab42ec52f4197ad2e16ba0c8c78f109e20a20c3c0cf124e37b420f8191108224ec36c8187032e) (ReplayFast.packedGroup 6 0x24845e987ef0086026c04e934707b224dc062821520aa283450a8dbb1afa277474e8247074a0ea422980f9129a04f4391872b175e42145e74a0192c600b249bc43f2719222e34b86850d222f1c5e790c9179516a61ac802d00ee01e402a807b00a6015c0e38b510fde09ec4ae896512c619cc5e18bd71242247c4918bd31a7e2efc1a48d57177616a482a960b042a21b43d7880f178e0144569821b21b22eba2d4c02d00ee01e402a807b00a6015c0e38b510fde010c04d809d141e283450a90cf1afa277430d8615117a2f3c5e5850d1dc65d8c33680c5175e03e409e402d97de00b404fc91d17d500b64bf8be717de01dc03c805500f6014c02b81c716a21fbc4b6896b17862f5c2d48bb7079a25744458baf0b522edc4b68bc312fe2f9c5f7807700f2015403d805300ae071c5a887ef005a0f845dd809f141e061c465c929177d00b6339896b17ae25b45e181f312fe2f9c5f7827b2d2e16bc78d81bf178e0144300868102d600b408c8bce8b5325ac5eb896d178625fc5f38bef00ee01e402a807b00a6015c0e38b510fde09ec1d98bbb078225744458baf07ce16a2445c6970d0a1a445e38bcf179618246ee87432136362c58b81c9005916a613d8bef12fe2f9c4b68bc312d62f5c1d98bbb078201dc03c805500f6014c02b81c716a21fbc4ae867303e65a5c2d78f1b178e01442d4816c87670f6484f8e4f0b5e07cc99a409f80ee01e402a807b00a6015c0e38b51013e026c1d9965486d713c4320428f916a25720e3c05500f6015c03c805300ee0dac69f827b013e02840e38215126e565c3c087f9051e2f9c4218d31157a386c4ce8add20aa232c1e083d307ae222c4ba8bbb17862ebc5f797b117ad0a3e1478beb00aa015c03b807900f6014c49b95970ff2071c10a836b1dee2edc1e68a0121c53d8634a869117ae1c2c5e54ef7851e2fac02a805700ee01e403d8053126e565c3fc836b1a7e1e040e3821513ce2f0c21f8ef720aa283c70d879d2d3e210437a894517ae4a1c38588b49def279c5e183d7175e4a1c76dcbd71d5724746d6c96317dd0a3e02a805700ee01e403d8053126e565c3fc81c7042a0dac69f809f0136481455e899d20aa0a3c1d783c107a6091c5dd8bc3074a2d9623d86bc926f25fc5f38b6512fe2f9c49b8bc7100210045e58fe51c4e36b45f74e2792fe2f9c4b2896312b22f0c5eb8beb1c1f1c2c436849e9b5b200c4ae86730d2e1a043498baf179e2f5c3a183ee96cb200c0e383cd07820f4c1eb8bb717762f0c5d7823d1ad6528c7c58e3710de238249bc93704f6071c68a88050fb63eec7c588ad041a22a45f793451a6e25945b28bc317d607ac23c8e0f1aef53fc11f4d3792c62f5a49bc9371a2b2f9c4bfc96912c225fc5f54ad7a5b2097249bc805126e3db468a8bea926f149c0e38a470a5a2f3c286880504f62f2c69b8beb10da1eb451c855b126e2b5c9ad807495af01bc11f820d06ae2fbc03789632b162f5c0f88b6322b124de43687ad09b219e40219283124224745e98bef0e563aacbe241c780aa01ec02b807900a601dc1b58d3f038e2edc49b8beb1aee2b5c5ed4d77879a088c3fc842b0596415256bc93717d625a45f38ad710022f1c69bc8031a2b25ac5eb8b658c1225644b68bef178628c645492a91bd628c256bc1c7176e0f3449b8beb12d22f9c401809f013625645f788a912521f5c5df824700be283c1494937838e2edc49b8be7079a015403d805700f2014c03b836b2152565c11187f920aa2806507969f0ce6248c02a807b00ae01e402980771a7e1e0470d879f09b236bc0218bbf069218b41b49021179524de4b0897e838f015403d805700f2014c03b836b1a7e24dc0e38ad717d62d94acb80c10ff21e044f3895912d225ac5e18bef2d322f9c5eb9789175e0f9c7d580c501d628045e58edb178d2d9656b8beb038e279c4ac896912d62f0c5f78be717ae22a44018b3f25521f543d993f701da34542688a391bd616ba56bc1c7018a24dc04d809d1536279c5e1843f06ee0f9c5d7814513b2370cb4f8bdb12422f4c56b8bcb12ba18543f08dac95af03b4bcf979c95370ebc1e98377087e2f0a0e3c9e71786071c8e08bea838f279c5e18a9b175e0f5c49b805500f6015c03c805300ee25644b4896b17de2f9c5eb92a91f164f940e38f6b10065a7cacb4a9b95362b565e189e792da279c5f54a9b87ce0dea500c1f30d56180cb38877b1e2216ba49bca01126d16a634686970b51280631c8bcf0ce628045f5895912d225b44b58bef17ce2f0c5eb92a90e862c5c9a18668940318e45e7867313ce2f0c21f86f506ee2f5c1f383d9175e22d434b870b178e42dc29697e909e2508249bc93717d60df421f8bc313cf25944bfc91d17dd24de339896912da25ac5f38bc317ae0dec1be93e507ce10ec257911b24ea22d2451d2dd0e1213ec32146f58d121a4c34a867d17962f1c37a8bae8f17040c0a1478990b642ac450892b107e16e493490368deb2aac5e746bd92b22fba31cc6850cf216a2315c96117cd16a65e580eb175d14564b48bea86d7249448f830b97de0b264ac8bea856f34049e095fe844b2294473420987ce5392100cce30d1232e20cac3e51c4d064619d807482f301d493a8de8819f21f4438946a80bf107c49983491bda36bc524878b019e228c1b58215004a25645d58cff0086)) (q (ReplayFast.packedGroup 6 0x22441a78bb9179e1a643208a17278a07cca7388cb169536ee0168bb3101634526d6c6010039232e384911a88b7114c0168bb32eb62f0c22d845511962fba6b9c6a72e49358ebcf86490a0239c41be4bb183d21df232ac88b17de2ec45eb8d630caa2f9a6b1c88b17de00b45d98d37013f2f0c4b6809e9a6f20543048f130b5e387c4f48341115e00740f5932500c61de25d8c88b1a6e2fba3c5c3410f152d9602583eb03e6456c8ef81d703aa562419d9664911700b45d9896312ca25644b08bd717862fac5f3802993d200a43cbc873169518e631c8bee8f170fac8a146f581f2394231cc95912462faa04ec6e31bc9026e0508bbb0a2a026c04e878a81432b540fd80a10a2a257403b807900aa01ec0298057005a2ecc31c888b17625cd45a8881307be1e5c37a8be717d60d046b389e916ca58ba5d8c0a1005a2ecc1ef8515178e013c35e8bdf04d24cc45f3879712b9222e05086390a2a00b45d985a9178e1af45ef88070a7e25746a9879717cd1af628a91e08b5307cc1ef86ab1026456c0258f8d2a3a045cbed8075035e06c4b52801d0bfa3f4c2a840a181422f3c31c802d176619cc2d486850cf21a045eb8baf17962f1cb8a88132a3a173a050c0a117ae2ec476d80a180ee01e402a807b00a6015c31c802d17660f7c6b18b510d7a2fac5b2802d176626ec0508bb7074e0e9494d80f5024609947308baf003a14bc334869f2a8e2f1a35ec07700f2015403d805300ae18e40168bb307be358c5a880a1176e1454021891d1242247c5f78bd3124634fc5df878706921af45e5861514be2b0437a88bd12ba14344459763175d1bd631c802d17661e5c3f68be7178e21b44f446bd8c7201dc03c805500f6014c02b802d17660f7c6b18b5101422edc8648699178e5eccaa38bae8c73015402b807700f201ec02995970c722f5c35e86f51a2a19cc0168bb307be354c5d786910d2e1a145e58bc7179e2054304903f16f91bd635e805500ae01dc03c807b00a6565c31c8bd7005a2ecc23d898917de25845f3860112b22fac37a87410bde2f3c70f8681178d1bd633981bf0ee63d845d746bd80aa015c03b807900f6014cacb8515005a2ecc4ae83910f2e1fdc5ef8be7178e09a454492b1131118e60168bb307be14542d4895d07221f84b498bde8b5300b45d9867d0d261a245e78bc7179652dc08d929b1b22407c185c5eb13110286050863903f72f5c0a2c96b0d7902860168bb307b602845ed82c90a2a07ec0168bb301422f6c1ed807b00f201dc02b805300aa2f1c0a28d6323c22d42050c1fb0a2a02845528bc6814307ec28a807b00f201dc02b805300aa35cc0508bd7005a2ecc97b880d1b1e36b2050c1fb00f601e403b805700a6015418580a12b2e279c5e3869f0dea048c92b85a893cf145455240a1861602840fd802d17660f6c28a807b00f201dc02b805300aa08ec6b18be124124f745a882651cc219ac34f91e1178d0c2e0168bb307b6051418582c917b50c2e0fd851512ba279c3f98bc306162f9a37ac1fb005a2ecc28a807b00f201dc02b805300aa36ea050cbaf01421bd40a24dbba60235ca37ac05500ae01dc03c807b00a600b45d98a792b2e07ec28a86f51ae70e445a84a7987b60b2237ac02d17660f6c13492f7101a45a20a2cbaf03f614540168bb300f601e403b805700a601545e3814525ee4c040ea9261024e515ca238aa52b2d05165e381fb0a2a00b45d9809b00f601e403b8057013a014c02a8b510fda4bf453c89df028a0e44062944717b502860fd8515013601ec03c807700ae027402980a100aa1a6488685a90e825344334866b2ee22f1c28680f916a21fb42aa9031028516a601685a9176507ee0168bb30ce607ec5d786950d221a5c3428bd717962f1c5e7910d29a216a600e91e9091226242d48bee83f700b45d981fb179e19f433c8bd7038e2f2a0fdc673005a2ecc1ed95ad17ae1bd434981fb178d1af67558bea8a2b14545eb86bd1a6f24745d8c96b17d51af65f78d370a2b0ebc0168bb30a2a2eec1db83c3077a2edc5d78bc303e634541a0975b04124b7421f8beb0d7a2b76303969708fe16bc00e87790b9252b232ac969013d14561d78655175e0f3c1ea8bb717860c2c28a462b90ee58ca28acbe7005a2ecc3158bef08f6145418b97408a2b10fc28a430b805a2ecc7048a9b06152b4e4088d6695370d0449b843f046e39cc500cb6303e22d3cb1948a388f653dc2674797805a2ecc3f987e917b65cd45ef4655875e18e45db83c9178607cc0168bb312fe2f9c1a0975b29ca1e5c4c48bef0c0225645f58b4b10e64c9cb5f87788c73279c5e181f31a2a279c5e1802d1766364c704843f06150b264099292838f03ac5d88237262504f619d8261289d00b609e83cd07820f4c1eb8bb717762f0c5d782c9179e00b433986790d0219f431c8bcb178e2f5c451919e805b00b469b82c9179e04f41eb8baf07a62f0c1d7802d008601dc03c805500f6014c02b81c716a2026c05081f3140234fc32a8bc70d5625844ac8be717d628569939158940300b44ac891f17d50b2609e83d7175e0f045dd83cd176e0ebc01681c704f62f346b9820d15360b2209ec02d140204f41644a018c5600b209ec02d027a16a64b28bc2827b00b402a807b00ae01e402980770b522edc5008bd7123e34fc0e38b5112462efc6ab8bbb1122) (q (ReplayFast.packedGroup 6 0x42c438897f21a2197c97986790e462e4c4788b8692ff20743f18b970fd22e8c4bf8bab0fde2dbc5d98ba7021621bc54a8bb716e6017c5ddc92916f52ede11d919507ca0e0a085cbb3174e20743f18b970fde2dbc3f68b830fd22e8c4bf8bab0a2a2e3c0858909176e385c5c34bb78c9a19e45ce86e3152a370c6f284d90f6208ec5b9896d1cda017c5bf8b6b16f646ec1a084750f1622bcb32913c976725fc5d7c91d17552bb68448239172925fe28a8b8f0c36242401a8033006e25fa445caed173e25645d7481d8a2a2e3c30d810b121219344458b870cf22e74ab58a950f0e1dfc6e18b9f172e20745d7c91f174d207633c89690dc62e8c40e8de495ab25ac5d3488b9116279e5c989e192c6270e4b588c91755222e28a8b8f0c36242401a8033006e222c5d5897f8e56256432f8ba71532247c5628aed173d222e44588c9923a2e9a445c96907062e8c4458b831a6e1f245b78b6b0d0a5e22445c969174614545c7861b021600c401980370d02250cab58a990f0e1dfc3298b9f172e154c40ec4d921551f260f986a71e36182472585af2ede49d435ec47d2cf119564b18b928c7325845d145158a2a24845d34515924e10664ac8baa82171f84484864d0f6e00d4019803702162e3c30d86550ce61a0433c867d0d0a2e0c5c38b9316d610645cb8a77158e288432f87230e562eac35e87b7174620644bb8b7f03e60fac5b295890676395220cc6550d0a2dac33c8b870d022e0c339863916e6203c40984ff0832145232ac63916e61edc0858b8f0c361f844848035006200cc01b90d122de257454c877f079a194c5628b9716de1f24408881317462e0c46485548c7318e43db810b171e186c3f08909006a00cc01b86730d0219e433e868517062e1c5c98b6b0caa2e5c53b8ac71442197c39181c710321af63048185037e0e0c5d346558cf22e1c3428b6b0d022e0c33984ff1a3918e63db810b171e186c3f08035006600dc8b7895d0f0e1dfc5cf8b97123e2e9c4b4895912d60e0c5d18bab172620441d98b6f07822dda28acba30f6e042c5c7861b0fc2242401a8031006600dc28a88131706250c3408a990ca62b142aa88c90f9114565d187b70fc22dbc40e83cd09fe2574339867d0d0a2e4c5b597150f6a377c22dc969174d10663f08215083234745b9441996de2e8c01a8031006e0f341488a0d1afa34ac4b08b9f124a2eaa054c8050a5a119c2ba85e3015107ee9a7895c830f20246f540a1a7d2325c3468ca8813f27dc4f0409b902a46ea03dc619020e5f0203cc1e7245e3eb203bd5530bbe23a202bc2b3056a098c95140558f6613446b640538ea63cd2016c07b00f201dc02b805300aa026cacb802d0fee19545e3402d9a2a2b540fd8bbf08b62fbc0508bbb069e015402b807700f201ec029809b2b2e027c1238515008600b45d9891d17d625ac5eb8d37178e279cbbf8bcb179e377434c80f908320e5c3848a3d011e061c5db445b80aa015c03b807900f6014c04d9597013e028428a802d1766258c4ac888b17ae2fac5e389e712ba2f2c34b870b175e5d6c87e832303b2284a0fdc9290c71026e04d8d14828b14b482c409b95aa05145e581fb005a2ecc408809f01420d046b38e0f0d7a2fbc04d91bb21fe22a413c820d0d9d026e0168bb303f61af45f78d37178e05145e588110682359c04f824701422eec28a804310e2033c22d9275175e1a3c5e7809b0206275c6998589073253a45db46bd83f605145e5802d176620441a08d671c4d116e0a28bcb03f61a5c0678bae828b07ec0168bb310222b541a08d67028a25645f5886d08b505160168bb315aa0d040fd8811013e2fbc0a28bdf04ce22a49548dad11d105160168bb315aa07ec5f78d37178e1a3435e409f83f605145e58bc32d322fbc32a8bc713ce2f6c4bf8be70d1a270c28a8929177e027c0168bb3068224746de8beb176e05545d781f307d65d6ca7396971c5a43ea5e1c655178e05145e589e717b625fc5f389c3005a2ecc4b1896512b22f5c5e18beb068221b46b3845b96965ce20a2c9c3005a2ecc5e9897f17ce05145eb845b17de25947138bc30682359a22dcbd312fe2f9c32a8bc7005a2ecc22d87ed17be22a4850445b8caa2f1c28a977f12fe2f9c0a28bd701422f3c34c845b08321c2c5f54bd39a2a19545e3805500ae01dc03c807b00a6565c3fb8515028a2f5c5e98beb2efe2f3c34c845b828a2f5c4ac8bef12522efc4b68bc30caa2f1c0508bbb0a2a00b45d98ddd01f21064384808f176e061c4ae8a3d0d2e394422d8bae883310643224bd3828a2f5c32a8bc700aa015c03b807900f6014cacb87f71386028428a802d176624843858bd32efe2f3c34c8ee30c8210645f7896517860d045a88e6104da2c8c2828d3f8c0e4ba25a8c6011f3e1dca4e1c1fb0caa2f1c02a805700ee01e403d8053005a2ecc68a88112b2e279c5e58dbb16a21f8428a89c317d625b44ac8bc317de0d04bbf8bcf0e86249434c93b316aa23ec8b8868f11b2044c9ed81bf2001270e32a8bc700aa015c03b807900f6014c0168bb31a2a2044acb89e7179636ec5a8877f02162f4c3f080a1177624745f7896517861c2c48f89231cc234fc5df860111220d3c5dc8bcf0d32270a4f3c68d13cd39860168bb3068201dc03c805500f6014c02b8b512b2e1dfc5e38bbb0e16247c4918d3f177e) (ReplayFast.packedGroup 6 0x3b45a78638919302a45bf80350066283c5068e1b1a661e749188215271a2dda1c1c3d7172e1fe403f834904460e0c4ae8a0f0ce63aca45bcb970ff219545c9807f12462dec48f8b9f0f021a9c45b8b73079a0d2411183831d66283a45bc07f0caa2e4c38586a701522dfc0f9877d123e58cc075928707ce4a2445b465592c62eba1c1cb970ff243a2054c9651756125c1c1407f80fe2eac54d8b870caa2dac34880a916de01fc5d5807d173625844ac896317462e9c5c9880b068200a45c1804f1c762ddc1e1881d154a2e5a40ec34110165cea32ac0a916de01fc5d5807d173625844ac896312ca2e8c5d38b9316fe0d04a738b4b10e634fa29fc80b04d247dc29f8b271f1502a603f8bab01522a6a28ac52d0d3e15f2054c0a90fc220045c187f9172e1ffc5d1807f1756291c4ac8963174e2e4c4368b4b0c1225144758345867e2d8a143cd6b1f164c12103ca472ae2528a054c07f17562e1c0548b8b0cf225744b0895912c625941eb83cd17462e9c5c98b7f16d64a1c5b940a980fe2eac03e8b9b01520f041eb83cd07a62ddc5b58b7316fe046c1438bcd012a14d41378f070ca902a603e8b9b00fe2eac5c38961080225745d18b830ce61a4434489650a5a20245b58b9316fe07cc3048f931e365cdc13691591e9637ba03fcb87040e2dbc0548b7707820d1403f8b8b00fa2e6c464807f171601f45cd8333138502a60548b73040e2dbc03f8b8b170e01f45cd851513ae2e0c40e8b930d122954b4f8b9694ab14b484e880511721f6c9a095b293af01fc5c5820716de02a45b9851508022e1a28ac51507a611ec5bf40a9840e2dbc03f8b8b170e010c03e8b9b079a02a47ff891d11da2e9c4b58b931a5a0d162008b828153081c5b783cd00fe2e2c5c3807d173610045c188c9040e2dbc1e68b8708022e0c51e8dc300fe2e2c4938b8f0c2a01f45cd86890db63d1cb4f863116d62e5c26c86a30151081e1038344938725d45d1420780fe2e2c5c3807d173600c401b87431a5a2e0c34682070fc2202c4038ba3172e139c2a98a731c363a3c5d94207970e01fc5c5820716e601f45cd87431a5a2e0c4eb8b6b079e270a4ebc6a100a622ec85849c38d1a249c5c7861500fa2e6c02180310066034c721814109ce275c5cb8d331ffe499424596f8840f01fc5c5807d1736081c56a88c9972620763a18d2c8f97203429686a327dd081e5c38207124e2e3c30a807d173600c401b8b830d1a1f2c3188a8d0ca6154c3f087f70ffa2e5c5d1823b115201549134207924e20745c7407f924e2e3c5c380430c9a19e45ce8a951b86081c5bb807f07860ef41db83c116d62dfc5b98b6f007a2e0c3e58de5103b1b8c46447cb80fa2e6c26c84e71b8a2e5a1ccc9751725081e5c38679040e25743f08ad517260e0c03e8b9b08f62474bc68ba7115225a45d14207970e081c1a2cad51725081e1d7864d008619e45ce8a9500fa2e6c1038b7f08f62474494930b15120e9c5d38b7b0b5e4c1c0089303068a2dca103c3af00fa2e6c1e983d507922dbc5b58b73040e4bdc5c1930b1f8e3fd216fc47b2f06255a03fc64d008619e45ce8a9d148a01fa103c64d008619e45ce8a990ca601f45cd8031006e081c5a38b970fee41d2103cb6f079a0f4c5b98b7f02170eccbd8407d8086042c5c58035006e20745d58bb7118e270c5b58bc7092e24945cf8787040e2ea45bb807d16de0fac1a082df14822b143e587c7110e1f843f687e3237623a47b58b83172e21b42ff8b1f2c5d0b7e5bb807f806a00cc1cb834f177501f6021807f006a00c403e80330fde50e4564899d148a0a4c14882df065e288c52a8399072e0d3c2354ba987c211ec806420782162e2c5d48b6f07820f345bb820716e52ea60858b8b124a2e7c3c38927171e010c3db8bbf16ee0edc5b98929007a247432f8b7b17062e9c5cb80c12bce0d3c6b89439170e2b048a98e1b09b22ea25dfc11b177e393a5e3c81d07062eaa4e1c81d1756270c1c1c3831191270e40e8bab176e2f1c4938b8f02162e2c0218035006624945cf878713861d0c4948b7b179e114c23d8b1f16ee2474300839929c62e9c51e861500be2e1cba28b72979f042c5c5892916f61d0c58b8925173e1e1c01a8033006e2f2c47d891d003a221c5d381eb0f962b04564805f148a2dcc71883b317e22dda4e1c9c317252f2e3a8946c938720744e14ad5923a2b525e3c12d07860f3c1ea83d716ee2dcc5bf8b6f178738249914bb7903a2eac5db8ba2977f3ba43a94bb792d223225d9c925173d25fe350888b83e64a3a40ec81d16ee00d401b888b15922914019803524622dec4ac8923174d20764bf810b1716207432a8ae38e8242124bfc65502162e2c40e86a1221a25fc00e4a9b92ca2dfa37cc3e30df125fe4b0896517462dfc4c483392e9d24263a293d8903b042c5c58b6b103a2dbc1eb890916e6367434a869117262e1c4b0895912ca2e8c5d38b7f0e165b24b19490996d60f5c3f7895d16d60f5c0858b8b0ce61a5434b869117262e0c5c38959174e43244918b9716f60d24571481d96d620745b9896112b2258c4b28ba3174e2e4c5bf80292a8e2e0a40ec96112b2258c4b28ba3174e2e4c54d8b7e8a2b0f5c1e085148cbf0f946dc8811047610f459f451596d636045bb410b903a14545c7861b121200cc01b87e90fda1f8c5d18b83172e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fe449289e104a24ad430286a3008603e408c8397147a2904b568ac5073225742868d472d361d4c1989419029e171c2bb4331803a5a5c9bd414987ce0ddc0a4807314aa00f419882410c1f291c9b44331841e08341988a5503be4dec3a9926f26d10e664798ea32db90cc60ef8a550d462ddc33491af0a52007458b93688293077c1cc8b7707ce05243a9847d0c1e07b403a8331096d183e3a9847d07ce12e22b4c6af048105263518aab07ce19a48d7963d0cd614a4928801d2a622c5c284860f0afe05241bc439983be1a8c01e83e70ad207b40f3807516ee2e1c33488190a520e625c3c1ed00ea0f9c3a983312cd12dde52a937a90332ddc296855d261220622b4c1df0d460f9c5c385290ad205ac0b6811901ce007403a8331097d2e1e52a81df0d460f9c9bd93690cd25a5c3a94b8394aa4f2a5bfd2e500e92dde351866f028e0de252ac921087e077c3518aab07ce247433b96d706f2528c4398605128a171452a8ea1273e284c54dc1d923e1295635181e702ae051c2bb866b0a521d5a0efc1df123a01f2464c0dd06f101f60ef89271212275c52a8971007a0f9c021807d1b8637b452e8a9b03e61aac4e18b7f29760d3c52f88c925ba4cfc30181bf2ce21c8c031892529621e043c3931d16ee4cac4b4968d19d5232649385db2d22232425c8ee1281a16bc3bb4b7f885a5bf254dca5526d200f41f38b7b153501f648481df14aa00f41f38a9b00fa4da45bdc80f040d27865448c2c80fb0f9c01e890903be295454d8a95124e25c402181f313862ddc4ae87e113c201f498e87e92e3901f6a98807d24f203742868ef91cb92a6e54d89c316de2dde9a7896916e753f46624b6f92ba442c5b5cc2b2d3e33a254dcd052c2a2574b4f9179151325ac6114a558d5203ac9c092dd09f6191a0efc1df270e077c4eb8a551512341454d937b007a30bcb6b94a3148e08446764a9b9a0a00f49bd96d712c6308ca518a4704223362544c3e701d65aaa52ac1df04b9278660f87ff1989077e054868b01522a2430196710b921c2435581f3267e1dec0398a5513ae24244f08931148e2a6c1f380a90d5600f4470857511423c2495a801b03be25640fd49e187ce27840548a890c0607cc355877b2ce217243848909085a12e4239801d0bde238454dc7e11536148456accb712b232e254dccc912b2331a544c6ab25ba4e0452a81f30d16456477094a294ab295478d93e094ab0f9c39d873f003a4fb44f0c6ab03e61824788915893af0f9c4f08c6313ae468a4f0c0a9142a3162054c6ab0151242648483c113c228c662c91a3142b258c4f3c91d18c9278648483c10d5602a463183e713ad270e0f989c293af07cc4ac896918ca31844e1c1971e35242601e80e0919312fc17b85da916f07643ad453f83e60f9c3bb89092ce21d04301801d25ba55a222dc7430eed106630481bf1e220e0e3a08745003902a60f9803d07ce2854bd7407f869e548203ec8050a4e49e201bc1f3235500d63048e1f1f1607ac7be8033a08e1dea018c03300622e9c0548b7f00fa2e6c4ac8bab12d225ac5d18b9310121824518403380622e9c0548b7f00fe01f45cd8b83006600d45d1838316e602345b78801006e01f45cd803301522dfc03f838316e602345b78035174600c41d783d707822dac5bb80eb2e0a467c9448fd102264b7443e85c70146190c5f686a726f50e0e45b8035174602a45bf838316de0d0403e8b9b101600c45d3804308b6013c71d841888b700d45d1807d17362e0c45b845b0fee2e5c0548b7f07062dbc0188ba7008614fc20ccfff147a017c5bd8929083122de01a8ba301522dfc1c18b6f00fa2e6c1db859516ed116e01a8ba3170600c401b8ba6870700d45d18b8300622e9c40083cd006f25744ac86930d022eac5c988b7171500d6018845a806700c45d3896917460e0c5cb8b8300622e9c0548b7f008601f45cd8033006e27845c98959006a2eac40589271252249445b8b6f171e2dec5cf8b8b0c361e04340821105d62ddc1a483b316e522de03f80a916fe01f45cd92a90cab1d0cbb88399962e007201ac031174e02a45bf807d006a2e6a1c1c07d1736200c0188ba701522dfc01ac9e723aa4aa420c403181522dfc03f807d173600c401a8383217a0e645d18fe510062d2c31cd53d128a0cfc5ca4399806a0e621c1c035172600c443689c2806b00c403f870b123a2eac01a894510da18e201ac03100fe01f45cd80a916fe24745d58b4b1fca18e2018c91d175618e40548b7f00fe19545c9870b070600d44a28b4b00622dbc03e8d3f17350e0e0188b6f01522dfc32a8b93172e1fcc3fb8ba300522e0a01ac84101522dfc32a8b9300fe1c2c4918b7b07062dcc1a4803116de247c5cf8b9700fa2e6c01a8b7707be22dc4eb85c711920bec79d887e93af190403f48c980622dbc0548b7f00fe2e5c32a8b930e16247c5cf8921171e0e0c5b9892316f60d24420803516ee0f7c03e8b9b04d246243c0804309b2171c8a38b4b10fe186c19d8b8b29ce4a7245bc07f0ce61a9c4ae83cf16d500d603f8043006a00cc1db8397147a386c5d2895d09b253d21c1c03116de01fc32a8b930e1602a45bf807d17360234b19403181522dfc32a8b9300fe1c2c4918b7b172e247c5cf8781006a00c43fc88b716d60f5c1c18b732c6610fc48e88411756232414882152382) (ReplayFast.packedGroup 6 0x2e4e0188fea90b300b442c4b8f80623c8237bc02d0ded2e2e01894828b5700b401885aa880f00b40188406970f00b4018934c96a300c40168ff2966f00c48c349d3805a00c46ae49bd806240a2035c031005a01aa4dcc02d00622cda034c02d006201a24dac031005a43324d9c02d223926c6016803121011196018802d08c926be01680311fed264e018802d13a5263e018898e801300c4004498b8062262a4c1c03113052646018802d200d261e018898692f700c469d4909806200b46924661806200b44de45e5805a00c44dc459f806200b44c94571806200b44d94083806200b4041456f805a2642283c02d136901860168060883300b44d843d1805a26ba1ddc02d1ce907d60168d2882c3576c8118c2480b308c411a822d0036323c0b080591f824db449281f516a60eec1e888a90832562c9d9869f103510663a1876b0c1214e433443d1841a323c0b080591f824db411682310036249411a81f516a60eec2b78929251649d43a188fb022a10643b586090c0e19ac334807503aa14e40d895bd06f21f841d7896d12ba32dc3468ca487770254457860126ed07d60b08c8f00b23f043a1936d0462083411a822d03ea141c30486070c0201d42b783bb0eee07bc0d581a928390eee33986a1077635041e8456f8b6a15c400e88b111f50eee35086731f824db445487d711f61f841dd83d08a0f5424ac5869f103622a447d841991ce4e7c1a141f580b24db47e08c8f02c224a43a18231041a08d4116868f110645c430393a52a121de435081f529f216d4a0e4059af4e323c1188b63123e058410682350036248402c81a10832167c28388d90add141e49189451ce2112430385cb1dc6141a2cfc5a10bca22ac3ef456f8fc22d3cb6488cd0fbe15bc0f78385116a25ea2b7c77d0cc21de220cc059191e08c45b18161041a08b493387d72b5e57245a788cf0e8a07943bc41a190125ca202cc161191e08c41068235045a068430480588343247c4b78921123a248c40d8d4124ce5b240d08bcd0f7625740abc0e107ae53545fd4059991e08c45b1891f046a25bc490891d12460584106822d042a1a7c4eb923d0ee61df43a0801d034210645e68327273e0c64a9f88e91082055c1d787e10a1a01641c7c38f197101664b7927112ca322c644879d00b222f220cc20d074a0eb41b7866702ae25120d0c043022a25946888c6518fa476c617939119e905866478231041a08d4116801b12125ea40b08fc116c6248c0d0859f0ade024c04a849306862d4420c87730efa3c24a3b8157846a08b400d8873127e14240ab44198ce61aac093841896a302541a18b631036499c5a88f9f29d62d3a2cfcfc10c12181c6a08e7100ea02844ae83af01c20f5c1bc83d301ce2fea2b7d7a9191e05847e08921003608c45b1891f0b42068411a822d0b3e25149338e711036172c2b79425267e07343ad459f991e08c40b08fc116c608d4bd4892112462424106822d169e167c0f7838503ca517c1f98127075e00741d68319064e2956b3188e88b3f1df43bc86732f963c8c3ad81d708330eb452a41a1af52323c0b08fc1124208c45b1891f1212083400d81a106e60dbc4a28b4f10e6167c5c384190c122024ae481e50ef2074c0da4b87a8ea180495894ec83435ea464781611f8208c45b1820d045a0684049809528ea180445583430ef2239c9df953e83435ea40b08c8f1f82248c0d0892104622d8c48f8909046a08b400d85a10832182440492672b922d3c0f2877d0ce6295220cc20d046a006c28395a10a6e1f7c46688d3128a172c73841a1841a006c1d483a503aa124cade81a1101214da0b0d7a91212323c118820d046a08b400d891d1252106445483570fbe14dc14d80950e8e0d0c96388e7124a45c45a981610ef21ac40ad83dd2635106648e89271212251c70a8235045a0854492896f00862e1c4b680c10832322460c967b190236dc5598abb1a9a5a7c4fb8dd315fa0ebcaaf893a970f32446168ceb269e0f4cb4f441992da10625c1c6ab2be12dde5a9877882c30254457860106861dcc5a988e682af15dc026816102ae0de2484c90916ee5e9a1e8c3d112b92dde4848c8f046249d41068235045a006c48e93d513ae50442818873128a0dbc52a8aab87525d541d24a55822a2594529cc6519da08446174503a4ea140c93b46af8d5e19024ebd27513ad2426647823124ea24244ebc6a514a524269b68fc1191e08c493a820d046a08b400d890911521f7c29b829b012602543a383430ef22494a3988e722e207d2484cfc1045a085411a820d121229544b68ca5198e1a044eb4a5592da30b24ebc235045a350475749099a82249c6428c8b191230646488c8318fe186c3408909189e249420c969f15660ebc02d83a901f2250a484c68128fe257240cd2751b0d1abe7ba85048c1f186c29fc72b2b7110666458c89183254b46464399902a15d20efcfcd16dd053e8d2945681530f9c0ef8149066202a4a21814e866307cc351841922b1053e0ef8149015207cc3518aab007a0f9c29f8ee108321a2c2ed8d8b0c064b720a4c1df1556275c484803d07ce29545c1814925ba10b4307841526d24ca49bd8ff9124a53141a796151d76278412892b50c0a3d543518043029e19b4335850d0ea629dca0c8ac11082386c6f696ad12761e6c4ae8627196d053ea62834f26f6)) (q (ReplayFast.packedGroup 6 0x15046818d050ce602042fd8cdd013e205c06c935319b10366021878108562acc55e89f71412187c06c409f8e0a332c30d86470086136427f8cd90ff2088c3c0809e81b3088c3fc83cd06d20d940cd8427084a03644e489cd166e28a44d3856f0042214c18182cb0f3902060d9814916e201e41e68eb10cfa2de46828d0f018a03a4b068cd904460da451a8a2f1a9a214403c87f902922dc4758867d1a0a010c2408781102e1c1404041b382923ac433e81b3173753c457bc9230ae506ce03c814916e23ac433e8d0f1a0a2de40d980e92c1a33641118915018a0f341b48a351a9a214403c814916e2088c68286730f02448c3cf485199ba17ee48f85e3924a4dea2b9c92926f506ce68286730c8902064fb861b199501e63398d051d6219f4611807916f2020468781b309f613ae03a80e90c890bb630d8a5e84572054302857e83673414758867d184601e4a7a413d87d654d2040ceb10cfa308c04088170ce6343c5bc813d03664da40258f3b02224ff20d9ccdb26d20cf4a02937b07d6452458a82f9163e12da09ed6b11845020603c8c8f1eba19da03ccb7900f20fac647407996f2343c0258d050ce606cc03c8b9500ea13ec2e096b10afd01e657b86731a1e34145bc81b302922dc4758867d00860cec09e8cdf00f2336cb1c808110265d9466c8ccb1aba1dfc30d844105da31641a3822b13ea146c4478ac51b650bb6220833b2e820972115ccdb0efe2d240218347076e23e44fa8a45158a247c25b885108a613ac5cd40818096441c04a85f70ea901e666f833b00e6012c021880d01025ed4b5d9149056242b466c8c5905da08ac17d824709b213c431f8347076e01e40b4801d01f214ac1cb857d147a17742f18e1b107e515209ecaf716f2343c0258673102a04f479d8110827b3ac433e8af71a1e2de440a951d19b2012c2b982fb042a1e2c10682470676125c3398d05036605245b8804319b61dfc3f18c87102e35742fd84d909e218fc3cf813d02d22acc62c95171c5203e4a3c45fb99b6336489a850d14ee2b0470d8d79125617ea643c91d123e43fcbbb4af79d6219f4643896d15ee205a2b9c815067a0ad20d9c0e9035a3e320a4ceb10cfa2de46828d0f0ce60524611804b07d200f47a38572829334145bc8d0f04f606cc5bc8d0f0292323a7a3d093262d3cee29585ff0af93ac665e94ef123a258c66441b38ce647648a597d701d63e049db8b190c8e06cc1188e9389f601d209ec3e302d245f409e94cc8bef012c1f185f700ea3ac427882b104c2533474942b185620bcc15945f789f617dc2bf4f35990a23f44b28f2199aa3c4e48e8cd69e0f2054b4e4ef9901222a40c393329def2d7c6e084809db7239c30086072fa200724d2c9a50cc13aee04a8091091d281e0d8844684af198450382569d5f4e5ca488cc28c733db431c4eaba2d61eba3c4c8030f112d0e76a883f0f9e2d0a751c0710a0239644f5cbc90c9106660a081430bca06644f54ea1a0e63bd46d5880911565b02747d6c92c9118e64368fe510062d2c70786389ceb145c54f4e6190e62512721c80f2e5d389e15d82b91755299e461914c85bb299c16e4e0398061c946024dfda4be072c0e483a6896b072425a4ac3849a2b0a6dec5eb24f936ee04980910a72006c13c4db783b2487a6b1c0f523712bb640987151bbe2bb23a8c75121353576039957e9a8f0fa48fa4d418116191269fc0950122574a69dc2bd16a134ae389887309f652d2694cb4f128a2e5419f84b29a4f10fc17189450e26023a692c0eb07d208ec1bd439b81f20e6a68ec66b2622444a68ac3a101853446037965b05e62cfa4e5c9cb08312fbe6528ce10d261adc6639593282a4bcc454850d244d2fae1ed929297cf481c9ca49db8912276a573c69915cd2f7e4c38bb697b7018c3244bd781da4f925e9c6810d2e331c8a98c0e979f03b4a4c8074978f13fc85b4b2b88921ed24d5c46d1f16488c00e4885901e422241ec0e903691f3617d801b04811b4e27d90b68823331c34c8ce0881f08b40ca440d98121a14660431f980e1a1465f42d382ce059415183ec8063240c1d483a7048e00c2152c84f109a0eea0c6c5350a66063404580ed135608d418f87b30f6a02443e888652e1e103c925418d8a6a14cc15282d32b7a201c0c680f524a21994701864707e614043d493e4831b14cc15282d3018610442068649034e1b4c0c6440d854a14d42998501178e1f32169d23927450a9629a8235261e0c7c1be8d63165602440ea81d9081a4e9433587cd0d321a7415288852e1e09bc1f942a580de0b4c41e903b054926ae045863d063e07540ec866a863f00741c6831f2e1d1f3603a823d0a660dec1be90251ac64f9417782fd2cea3efc4d587d10f9a50ec98c89311bfa254c1f9869d24a219aa5e3c0c3034a05ec1be87a92b792efe11a913e97775c0c51e4ac3930e19821b8c37506e20ad24ffcf65196100c622980308fe325ec1dd43bf8fe20efa341c4e71af61e6c17289fe877f145c12881030d060efc796916f153a23d48c6403195860292016c031005a5f825dbc031005a5e925d9c031005a349a5d7c031005a50da5d5c02d00624afa1c5c031005a0e2a5d3c031005a55025d1c02d1fe1087e0168031043d2e7e018802d22ed0b9e01682e6973b00b4018964a93ff00b44ff4b9b805a4d825cbc02d2c61) (ReplayFast.packedGroup 6 0x159662887e10fda200462e8c1511524aa41a08f710faa3fdc2b24de39082378a812d1b518c1408e48e91a2a04313743cd500b9152497480b82731d764c0a803c87d2221401643690a9100608f49335001a7aa323a7ffd30b1fef572c00e4d899b1226f24aac6010c0e525c96e8d93039607c41c689549feb1a344368aa51999382634f8e0888b71a840f9845a9fe70f5c8214fc783e60f74216846f097138262968809157209b407a866c94ab0ce446884ce876738241d94981808611f423f847b14aa16bc00e8c5d03e612ac4578601181223a41e187e1130229540f8847d08fe007430084ab295a2d3c679887d19ca22bc47487e116b611ec62e81f318120f0c25484a502262d4c1bb8c431f8e309c4ae8e1f0d2e327a52ac47518ea11ec62e834f08fa11fc00e8601115e249c66785af08a61de43bd8fed14aa49d438686a70d32444443e8b5b181233044b783c32f253fb623e847f003a128c03194ac94ab11f423f801d115e18042d787791eca33cc3bd867308ea31d423d892714aa309c6c9834129ce310ca28979094ab249c23e847f003a18042d78779115e3d943bd847b18ba11d47f985c9078219cc63a8cf30e3e3fb40d88c4306f2129c52a4ff388f631741e0847d08fe007430085af0ef619cc457966311c13fc64f4975b0d613fb63398cb106b25e443558feb8802327a7f1c475099e22bc00e81eb238a1de493a87091fc30cfc8e341998a9206627dac347061d34ae30486a50e161df40c2891f1eba19140f8815f00ea3ed46954fc784462184677842b12522af463a8a091afd3eae30486a5283216bc478877b067e07ac702801c9f43203c27f86a50c123e042bf823900993e4e6ef80e90c8d3e06352927521053df62fb959100393dde2c186e10d8d3d561f58fa08ed70f6430386011312208a36ac88d110e251c36a8f551f0207cc275876b1ec24c9ca808f7528f60ebc7bb4f55928e2d2c3878f548dab1b544a28f9316951b564468947169e110c7c084eb1ec24a1ca80947b0daa0f347be4f93911a251c4b1907103e61dac88d4f81928e3d527bec88d110e251c0f9876b1eea3dde20095029eeb18248ac8f65aa8a2d8a3b5c88d110e3d945b1876b2a893d96339888d110e3dd44398607247658cc47387e10daa0d047b24f75928e1aaca818673111a2d2c24f886d2c4a4a1c36a8f611ecb4574a3d4f618682539a275c1f30e161a9c4658f5d09d53d564b190709e9720441a095a923753d1e564866b148a5c227a1c24722dd3a5e5ab94d89cc731140698c0a9c07261c53d4dcdab62597a056c0ad07293716039958e9b7306c43be4d5d83d2045c0b54d51803a18043a0949c939b006492847fb89ce1fec5d240d782e2035c4c5c98b139926964d280209a6b296c88a4d0f803614e2681cc3701a62ff266fcdb91b8a13f496e4c879216549a5ddc6db2a4d2e6e1ca8e9702810ffe41888330b0a161c2c182bb057a0ae41ff89f7150e2e6c1e886e52d712e6e23289090e6248821ffc35507fe260c4a6873112112de656589f7106220cc1a985870b060ae43f84b71950e28bc8024b37930611944a644ed908643d40c78ab30c3618843118d7d159636cc86092c509d928a65048d5121a5278665b8ce11eaa398a4e4c77f2faa37c24d3c5eb075207641c648b7868e2eec6a444ed930613b218ec31d2cad214610682748f7314c47a047658c2a392238ad10309711c1600d8531255d134e26987ac8cfb21bca97457380ea4b740d883788adf139c6e6905085db033406a87f084b3263c12c407d92661c8c94094ef28124dec03c896b124e332c2b78e031c9e468c03e88a926065b0c9568c9b00ee27841e081b880ef0d0440580770fa901f63918e4f2346249c665861b162e01e40218ff90ae619f41db83c1187e038403e865f0682326c7f685fb0a2e1dfc00e88af12ae11d4a62834f05da0e1e1758ac1070e29da33ec723162e15cc4ae45fb88fe59922b9cff90fde15cc4f08b1f003a0d04b3245739ff21f84b1487ef162a0d044f0456f8c3625ac02189330ade468c23d8929260615cca628ff90bf630fca789229079e107c6ce8a2f06ce0d944f08391042a0d041ef8cd90eca48322fdc12d264627843f797888adf15bc1a78929298915be08183c3162e010c2b7857308a611fc8bf801d148622bc510865b12ba14343f087b90faa336a2b9d30328ba412c7fc456f82060f0c021890d14be0bac2298a3d26060e5c4ae87c11ff114be67a8425aa8e329a165c52f1e8505a69288168827b03a409e41b3836601e448e870b0ce6247c4a286410b8e0b2c212849103524562212c079123a1c2c4a286730c82171c1658921169e01d422682f7084a3b4c4b08cc90d0a3042212d67121fa05642f088b685971c2c339941101d22d3c22681f321e243f20d9c0790e1606cc4a28ddf01d2431ca0841b380f2247438586730c8213fc2808b4b02921a0466489651905052663f8965194d01e603c89d481b3247c66e408191ea0d2c1a6879f001234d203cc8c700f205245b88eb10cfa2d245bc812d1a1e15046818d050ce606cc040809f102e0b2c212887d16b6336406c8cdc884b027c2e4806f01d242cc2fd8882859734140d98081013e0524758867d0ae653c204fc715169d02060a48eb10cfa2e6c0d988c700f205245b88eb10cfa2d245bc812d1a1e))) (q (q (ReplayFast.packedGroup 6 0x33449528a57047a2d8cb19886d1421295e4918c6f087e24dc1bb8c5707ca30846ab8ccf215228464b08cd28c5701d45b1862a93d73bd46d58d870e8a49ea49cc6732d3d23f630196709167023c384876b22361dcc45984a5137613d627a8d4091eb0dd432248b3811e0d0425b8989002a51da44fc1f30d4e232c96e938090c73a242b083af12d2256447e8cd319ae0ecc62b83c30782300c61081f32eb60d046c9883b95ba4b7241bc05121b115862b08c3c905b1aa440a8f7c8e971a9cbd945619d120f3c60183b718ae0f3461083c9190a07cc4b48959267a334c2b08cd68d87016ca6745a592ba133c03c4565a5c202a22b0c5af1c9d156eb9b8f8a88d71a343488c990152300a233c1e3100a32e4625924f08ce156c70a846a8ab731941a38043100a427429687db048e0c943a5867101f20e5c4908a3d1e3a017c6804487952a370c6d78e6d12722ed2235cc65182233240818c4b01a61a441a3924f00862dc4699805b0ab5119e62581e319723044069869118ca0d1c9278043100a335c8ed846708d62dc402d84871992040c2adc3971b2a196a243c80503c632e4348834701a6119c84e852d0fb6091c192839701f2121c36d8ce30b4a5b42243d09d100a14b43ed832501a61a443198a91123e28241da8215215239f4b68825c88d720140f18cb91896476c6088691249e31941a380d319ae119c680868b21ba25b48e58e77150e2a449bd805b13be06846258cb91822034c348924f0086319466495c121d6040c04b87291f6a11ac2b88a5688cf34cc5b843b184c608bc18884a7055d0b4e4a895d9258211fc40287d50a4e078c1698d19047628e48cb891d2de64db2169d5d9258211fc0e581d5100a1f5429390a104c6078c23388b3124e0ec448e848709fa28e42ad82d301b61c7c3ba9408890f428440295d9258207540e581e308ce0ec448e804b0f660a640b586ab08fe50221d8c7d50a1a247423f83b1090e251c70a892708a6517c7a98a9312da31246638c0f18c6478c09441e3900a385c0f1886325b24dec49281e287430b4420941e383c6201470b84ff2bfa158494a8d2323ae1594038957301c624841d095f48acb201427f95fd0ac24b6409593688ac3201470b81e324da13fc43692d90f6615942b086c311524dea361d25d052e23a22b2c1e3100a13fc3d98e17244e2bac4678f9089073e2c96043a1ab6216720f1c80525b213fc3d98e17074221b40f1820d06ae4dea0f1c1e3100a385c1d0886d25b25cbc805937a83c7201470b83a110fa13fc2b2848303c622a4b089013244e38fc00e80ed0a4e5c8a241c8051c2e0e8442d887d10da13fcafe856503c6404c07692a10c9224c40d382d1086e0e7424186bf9f164972168d5c305a1078e4028e17074221f493686a909fe1ecc11a826f1c6a0fd492e92b1003a26240f188d115c22f6c25d43a18742247456b45dd88ee12ea1d0c80524da1aa402685dd09fe57f43d98e170d7e08d43619731107603b43248063035a069c1bc80c30fae0e8480b90d509760fca2eed2d909fe201470b84ef2bea1774aa446c3900a13fc3d982352bfa385c94a95730c92566cafa808a8d7f201493686a909fe57f43d98e172ea6404c35f92952ae627aa35fc8051c2e20ec3eb4565900a5d9c27f95fd100a1ecc70b826904de5d4c93686a9009a101c076808b263e01d2203cbdb06f10c4e1f29292862308bc403922482bb01c434c815c861b228447243078c82191427d80e300e908161a084b71b2646ec0e58f8a8107020c3529022826322a47b54083924e315c4928c5f128e19cc0218b2d18a2408c353869917ee3154b639025118e04c44438fe3159629b402d96f5123a318c2b289f701062254188830706260c344168c5d18b63f2c49487f7106e31342c38583080e1afc36183fd0cae24ec2868afb0faa28444058ff31829020e021805b0bb235f40418adb113e1fb428b82050f8d20b64438301112a16bc2678c5d12523f944019227242655c493a807501da192427c897305364ae49e7456598c6010c62a89272d8e17644438c51165a23d43c0878f0f1a1e1c4168c5b18ba200c49487d5189a143432d8bb30626100ca609067186215948a897ab1829081602189f7040a5eb412b4fe3918e249cb638c55009e2fdc3ae8c5118ae2acc538902b18ba1fb428b87872a8e22544498c31123a318c81497ad12ba30541d7865f0682316c90282150556091c8b6916f0e5a067e09a85aa82634094811869918aa1a9c628892518be19cc0988a99158a40ac76b8c5c8263408c81286990d4e249462f8673205a40c47fb89272d8e31545fb8c5118ae40ac62e936f0fda250c76b8723158e247463190290dd2257458b8fe3026204bc62681710846067a818c92718aa314462b8583205631743c38ed7158224745668c63109a20c2816c9272d8e3154628902b18ba4dbc3c38ed70e462b0448e8acd18c640a44278b171fc620cc15c8c4c9fef249c62b90230d4e2fdc339869918aa409446396c70eba31445968061150a3fdc538902b18ba1fb428b89431b3217d42aa813512b940ae5fb8c511152247463197ad182a202c81491bb0aca0234927895ca05325b46274ff7923a4094811892518be314434c8c551afa3b5c62e88a90d4e013c3398c6312da313c2b2895d249e3f341a08955011a239a76bc7ed1dad) (ReplayFast.packedGroup 6 0x11d44b885411036128c66a8a010fee251424f860711d612c44a9447592e2333c2358c3d08ea5d6c75c44758ed2128c66a8971199e11d44a28433093e0d04008832714ae237c46b84a115ba076424a447588d630f438584751956386460148df8ed2128c66a8a01199a129446f894494af1da42518cd51402333400889890bde237c4a284a511ad28062358c3d076e0f341e78c571842300c6a981f308ea2624b5f88d692e300442358c3d1f1625c41db83cd079e315c6108c0308f2354a4b8c0111f1607ac3b484a319aa33343fb88df093e254e986911a91bf1fdc385914f1955235e7c1849e894733343fb84a28ed300443b488010fda308466788a9103a280466b476988d630f42518cd50ed2333caa38c0303e613ac655868d12ba0ebc1e693271842127c431c34115a51e5e19383828ee33ff459980fb03e91da62358c3d103a18e46108cab079a1002251c01109461aee66788a912a5128e431801108d630f44ae89592a8e1a0466b8c0319761d0c45888af10560072008c0110946334c35d87971e9630843b48cd511ae1dc466787ef11be326449cc609101e23823b8c4a319a61e5c3b48cd5092e200c8ea877112a5235e00884a319a61aec3cb876919aa21f40f884bb14aa254a3cbc76919aa0044666879711ae237c64c48d78946334c70f8c210d761da466a88630946334c008969f12b2335c47d84cf19760ce434288d709751e5e2518cd30fee1fe464c8e1f18411aee3b48cd50946334c00886bb0c12326446f87f70f2e333246fc86312ba25643408cd711f632ea3cbc76919aa128c66986bb0c12326400887ed1002333c61089591052335a35dc76919aa218c2518cd300221e5c03186bb199a21f40f8877d0ce625644ae8cd70fc2295447446bb8946334c3b48cd510c6004446f8c212eb60d0470f8c0311d21aec64c48df8ed2335443180110ff2256466b88fb1976257433986850efa235e0f98c028f2f128c669876919aa00444738339099e254a3b4c4a319a600444358769199a437c4368923247650c4637880f100632643cb8b4b1282181c47384ad09620ce43be92a5070632ec6678c210e46355c62b8b990d4e25c4973479790da1e5c52b47698022128c669886b11ae237c3cb876911ba12ea46fc8d70946334c0088f65128a2d3c0f884b909761df41d783410ce65a7c61048d78946334c2358c3d16961c3c303887311c2239c3f08341096230843be83cd261921ae4358b4b0e1e181c43987790962239a435c5610f2e2d3c46e8f668f2f181c91d849f11be524a2b0cf65128a4ae45a744a392d233544b092a486331ff44ae419196963a6425b81f1032100462358c3d002215841db83cd079e335462b8c21180611ec4c48cd70632284223ac70b0e222d8c387844123250c661a0860111ce1e5c7b040118022335c500831908ea128c66988e711d23d945a787e103e24c343be44a38022258466b44758022335c23a8b4b0c0e284223ac4a312c2334c30484751932383c2758ccd2bba300a251c70f0b86251223accab0c1232647fa868d2cc648ea238c47110d5004618c845308f611d423f847d0b5e31bc00e891d18ae11ac61e8cd5002228f472880f90946235c70288e90fc22574339877b037e1dcc0f88b850b92377438f44a38c02235a18cc319094624e423f801d0c02334c48e8ad69273335c2518a1111be237491d8a008947128c669893915af25a466a493994224a9246bc96919a5128e25584a306320d0461088d70b5e335c49c8ccd1402295e7b2886d128924e64ac8cd51eca24e43be4a0192b2335246bc341184212ac253846b187a1dec3bc86732dce335446b895392b2335a46bc4531ca611d462b8c6f1e1a017c51e8cd11a925a7c1238ccf24ba3332235ca0110c6295c669895919ae0ecc46b8ccf11524aa46428ad708fa254c2358341094e128c2558c2106ee1dec9a2867324ba5a7c666446b91ae333c500895919ae295c6698ad7115211aa56bca5719a628044ac8cd711ae333c9548c851152218c26788fb0672061c66f8ad71c2f50444ae48d794ae334c500895919ae218c70b88b1115e16bc58f801d03d638c461087ef12ba19cc3bd860711ae4b749924e1794ae334c500895919ae218c70b847f08fa32142d7846b068212ac610877b1c6b1fbc986446b9402256466b847d0b5e295c669847f190a0ecc431893315ae239c4ae867308d61dcc9ed8cab0e1a018c08983769c2f295c6698a0112b2335c43184cf11f60ce465d8ad719be543c6014cdf87ce07ccb4b4cd18086114c23a8fd718dd32163008607003a4b7458b847d067251c25edc47910452b6e1a083e5096d2b5e3f08a5719a623a47b58f3f25ba32641048801009e25546104a9387ca337a52bc96914033354789896119aa280449b8c57123e334452b8ccd087e334c9438923254a31bc8e0837707ca30846ab8ccf042222d474781b29403335452b843f254a28044a2910f16c60bcc11b823112c2334c9438a9318ae0f643b58b572a8a23ac1d487cf237128069528a1105f6295c49e928714022a4c5a7945b0146315c0f883d90ed64cd4555838325712a4e10a891f19a2295c6668781087e4a1c49192a5180631bc1e18a011842355c6678a931a664cbc65d8e8f116a5a7a549c7f915665a7c3ce88412c9222d2500c43f1b2608dc5004a57923e)) (q (ReplayFast.packedGroup 6 0x22fa102c80b040924c6aa18ae68eb71854b284207900a081a382c8b90e091ade35b875a8e3b1adc38e492f8d6e24c23abc6b70ead1c7e35b871e8e331adc38c40178d6e005a2cec6b70b39166635b85988b431adc2d04011a88a00420c1c18300211c0e38180108e0f1c1c008417f82fe00422c7c58f00211d3e3a780108e7f1cfc008473b8e76004239cc73900211c0638080108dff1bfc00846fd8dfa004237dc6fb002116362c6801092432484008492b925e00423fac92b002113b600d853324f100b63fa84ec8047008c01649b186922e721c3c7e5070d242e55689b08fcf1f9c4e4425b9216096a3dfc3e90f7d000e0018ba2840b0f941024eab80363aaa5b2c6a916c90ade02182b68d9f24743674d45a386351229dcf410a753c6604a8f1893c31adc4f048b387ca22ca2fbc6a90bed39d630d8e74850f20241434f9780e25f3a7c8c7912dc53e0e03890f28c23567c308400b8d3a002a7bec69d07dd2a7e30d8a9e9eef0bf4a8f4f53901242923acc4d10eb13c1e021952a9c531d4c99b48ef91da23ba5d0cfc5174105e635281789abf2044b1b4bb38c2a3dda382c0950e090bb601182ec877f242c1df4b83879238a22bacb830ae900060008bb292071704be6489b9206226a5cfc3dd1e0d087e40a8d5e804b009410f4111901a0442013c027173d3d3e3558f4e9727009c5c94d8f87064eea169cd8f05a511ae4c4846a827b1aa409e4f3b90123cea7a5c80d2f8d2f964069700920f241c5f24f3587b2536237cc6f92e8d3c8635497149c7f22ac71f4d8f901a363a78ec8132a393c4e1f296a089df20142774ae98d4a2ba25bac6a716e91f7670487dc9df322a492e46d38e261b4a415c74510553bde2a0962482272d3c0894a75924a29d251cc4d114713b860e592ce9d7313cc89b4e999fb6342c74c8d5d2f513a661d78d0b1fb630d41e78bfb022e4b8a6aecf8b23ed1b5e36b8010807f247497888152b22012c6ae86091f2e00fc2f685eb11c24044af2877310ba2d4a744d0850706099470c4e7d98724d4c61b482d902a56444164e6da6a613fc3548b8110f9389e62483c919212d1633885df168a14e270cc11b07c60ea26fac7e90f890a7e928829e945b13649554979855e0fac02740b792f2338205acfdd0c3602dc05a8a1f145a1b226a0c08b1a825da43234dcd9b9a1f526ecc96b189135663428c0e9aa72054b044cd1902a012c3558d96870f1dfc30d977f0d02145c1c34ae5aefe320a1c3ca5f070d249e050895c85931fbc79742a3abda329214fc0db01850a66267936883cb50241c08c0f19220f546678cf319a2205430481e505925d344578ae483cb333c679809109161d2440a8d370c1220b414c81e50ce644346a94299812220b46078d3719220f543048815125231ec3a489270ef61de434f86a50db23b8414c8cc7196e4a2c14f8c4928ce1cf40d8822d029d0a7e1a48417151d0a662458927074e0eb40ed829f034e549438f41e5839207949cc83a705320a7c1518b3f2c2e33aa6a9d6b30ef607249cc82a3074d34ae6078ca519bf1a5c8f04cd791f62f2c66ac8b10039334e3a183df068211ec72a8b171796352a416c04b102a0f8c49386090d5616bc6ae877b0ee615fc0d685c5105a1c7a164cc631922303c1ea82c911f6122424589db16ef1804aa586730d3e59aa164cc91181e0f54631892519f21e1c4948c7b124e00440218cc70c363344304974d11d223842d784cf067a122c4788cb7059254dc62442c987b60b24a9f8b7699a3331c342966a999f22a48fb4ccd8d2218c431980d1173d332e354926c99770d3c8b28996995710fc64cd79f225d31be28b96208e2b1c5425e44b38966251262bcc471dee33da567c05f1529040630d8add13f204045678c20987b249c008444781ce111a610c8331c4e20c2601c90b1ab12e6602f8a3c972b083cb23457b8af65a420adc15b03ed2e1675588a71a7e09ca2e4cc4719ee3314b118ce91856186c3c096fe81c7038cb9040158b92005256ec61b2a16196256bc5c90b7620fa2dcc5b90c912b4e8cc919a955b008c012836c8fe3161c2c187f0860f2e541834721867a0bfa058c3a90e4246e2056c0b10159295e1378b191bea0372508c69b21652806294801c869b0d344c349fd8ae22ab24d0d63d24a125c6216837d06f20f94120495393062e1a008c0111996258c7448f2091bf37643a9479787b20e92145c04307221f8c1d7828b272d1da6304869f2d5d16ae2f289a10b5508a64fe822886d71a9c1ee97d6860f0dac18346bb8c123be2251c36b1a8100460088f3489431fdcbbf42778c12203c474401184ee004466992a515ad11ae1f08e2084ef2844008c01108d611d413b8cd488eb233c4688873169e2d2c38881f109761de419381d90bde007213bc01108d623444ac8cd7116222bc2d7801d04ee018c992446b802211d464c89e91842128466a846b0fde1aea235c4a119aa11ac61e8475193227a461083cd0c1225644ae8cd70ce63eacbb78cab0d22300a250c46b187a11d464c89e918420f3430484a11eba2514b388443180634ac655869112ba5a7c3f0812b199912862358c3d08ea32644f48c21079a1824008870b16c632ac220833f11d61f844ae86910cf2300c65d81f31e361e5c25d44758ed2128c66a8a0108ea3084250870b080232aa250c769199a) (q (ReplayFast.packedGroup 6 0x471a814c4532eb54076304958aa0234b74303949c94971e3c17645e594962c1c2f24ff78f0e0ee22f2c405080605cc0b8882505760eec4a6872f0bc93fd63c7897a9fe713647724fa1868e08540f99015237a49d406294ff06d2114c5178d331a913c8e3c3851705d53c8619f833924ea01d42d781f10eed39be0f8870d09761ddc2298e6e97c7200c5f14e819f2e39c2687ca472ae24c522dacb171fe600742da812304ea343c3384b1ba6a620441a08b1b0f590a7e8a984f90d3a454c8ec85c50e3a4fdc0d38235053d39667679045203d37a6401918b0f5934ee93c95b302463cd23a7c4ed1bf21d3c4d54d1189ee39624bcc34112f246225cac8070fb614cc6cd92332472013c11782ae94af295c6b1420fa076200c119820f2b9201d40be84128243078c7f2880316ee048440187ad2076078c5ca897323f649e25cac09511564d143eb4121a58640ec401846f1a7e3aac5ca8413024206047c595d300ea489c2ef8d109a6b0944a544b7789f21eb25a2c8072af5268680e866b235e268252bca4709ee46942c7907d29163f9426b86652371254649b823d047608d49a383d9087e5e7c5038573096646942e294570f5a02c41d4880321a9253e69a8a86922319cc80e8d04921f10ccbaf92e9128a22ac94b48df87ba360412b8bcd02363c8c52b48b9887e24dc9a38921040a25140d8871900e609040518bcd29f122c64a69221160a188452484051a76100a3e7c6a91bd11ee64de84188b4b29740e785870d8d122628c84e12f89073e52e8a5f222a0d4c5a840b7816e24744929388816f249448e81cf018233cc67580b7116222bc4a8894f003a048c1d38e810cd502de0e7891d124a03046798b930746324405b85b5179a303c1ea85a511f6276c2448b768b4b2e4c48e892501824df41d1cba91ca60f641d988de816f24940608841016e1d0c64740b7923a32442d280b713b60e8c29486708b4b1694244848b0746243c5a288e111ce0a8440d45a5923a324405bc8fb016d073e488891d124a2e4c0e792f70f9e025445c85a50f720a62748c07928220dac05047b991721ee491345a5917202540609179003e16923e7cb93124a24740e792f70f9e4e240609179003e331c748977f19493a4645496110b491f3e5c981cf1e4222ec00e884125ee3a4448e87cf0f2e4db23e7c8bb25ee21043e787af25f64db41ec91e51c253e06b208c2b1002328a790cb931082073c97b8e91123a3c8485182989e433c8400e922304e23c5c40283ad07ba498a790c84125ee3a4404882989d2322a477c92271006488c13787ad2ae2007426889730076156470993648f7317ac98141cf93b6122c4a8848908f6247449288411726073cb3a92c126da489c40187b8839f21049c480c119d6073c8fb8cc7194a30b400f8e7d8d025a7a476c9db117223b429a977d0ce136d6372802694c3010c5304b9386ae30d448e8b928e431e1c4498db485af204419e823311c60b5c11c872085af0c8416b4885910a3c84b0648859f423e04438888498df1fb4bbf4b9392da3122057c78f0f1a370c52e8e911bca2ecc88a80af172520a63c38c6e895730fc34486931cf90d5e7fa9011095611ec7fb87c9105202443a492a906ae048c8f69063003609d21abc4ab08f620a47fb87c9182635aca5f8bf506ae5e6a414c357095611ec7fb87c91826335c00e8c3b06725d3c5fa94bf2a1d0d5e255847b1fee1f2460988010fde30dc621835725523dfa3e4c3df06823d6c6a584bc895712ac8088d170f9240a46098d37186e1fdc3f68c41188622a441450298956404468b87c910021fbc61b8c430c12061c2d793029a2f493cbad8fd8895711f423f92432052493c3e484ab188e345caf987fd11724b0461b44ab8fc211f42d7924308fe2494457860111d223842558341067e1de46098b5310021fbc61b8483188540a623e85af248607cc8148c37202218043bc8fed1ec23f6460988010f9140a62fe86ab037d1f26808902918261f244ae5029a05230ec3a1902d24861804a4e8bf524b22572816cd37186e5d6c75b8bf4a05334dcbbf8c368f9319cc6189029188e40b461d86850cf21a045fa8c390f9230da35ec6bd0b5d40b64928c45008624a43a1866b186619a407c850d2056310c9818535248540ae12894ab285d40a64639010a04b3f6423e83352015404648e8f8ea0170ebc8ce924e9fef11ec04a88af099e3fd648e8dd99bb230fa7f9c8af1ca53f8e3a98123278d3f2e3398f5b1ad611ec94d801d00f207ccb4488a282cf0fac25f81af02cd1afe1c686be9f6b1e1c9104f41823634844d3901c9d130d24a9d4d0990125d9a5d1c26f2ecd2b9e34f838324aa007212bcbcd0646360201fcc35191e342c7ed83cf17f600fc7448c82807f323c6858fdb186a0f3c5fd97a9075e095c63f86ab007e20b47e04257991e342c7ed8e99191630d41e78bfb2f5227241e68d0900861fb43408ae704ae30f4492891d125232346488c670f0e0d2402f8bb905d63c0c5608893173b070c0034257991e30d41e78bfb2f52342c74c8c8b1fb6272434087ed1926095c4828a991f82324c56288bd123e3232573c61b155b30f412bc9211f81001e3e3924904ae001c5cb49c98a1a5d8c5ea97a3190522261c19084805b2224016438780860e1a1dcc3b92f850c5e1ec831680070d2c00148bf8d3e) (ReplayFast.packedGroup 6 0x2e4c62589e711fd29c62ab855093cf3f6402083b71726312c9278d0b075e0d044f394e51429279e02083b71726312c4f38a1592c630fa4f3c041076e2e4c625924f1a16345c0f983351d1927367468c4a911f07cc35388cb111e01d24cdc80b08da56f243dc34121710266025881501320bec15a45c383e6170c43d42d59c060b522e1c90110fe170ca69431180963e347d6831128ae149c75c45518d46012c4ad897502da00742a881af2d4925d608c895b8d463eb245dc8bb2bb124ce02588131779240619d82fd29cd0e6e29a95af2b8e091c1cd867091ff2584b26488f80de51aa2abc04b102617f43558f8d1fa63dba020cd0b1fb20ebc927804112b631841a088110aae31942fd85f310da21bcb17847d003a439472b8c588be70d048dd8f9d19a9155e4f389471fb2256c6308d0b068230c492783af12c631645c181f3066a5392220c5cf01d22062159c42f0862173a098c6a104d90106020964d026223fc020964d126646a2020c041249e3f6468583af06825394159902318c90ace92783af0082342c7ec834129ca015e4b18c58808330c49278fd91a1601044ad8c611016317402b8c59170607cc15993d113ce0cd65a5844308662d3cb72860721864e7ca2488d68567493c68581f3204a16bc58f86011fda1de202bca1521c90106a058057008259348d48d0b169610cc90982b32dca2402159c2b32992493c68583350ce61a34686869318a6316480a81f3267d0cd662e877f056653243fb84412c9e25d419a8c588883317415994c918620f3c0218fd904f6145c2208a5f27a63c0c1758ac1111e2e72220c61b187a04c219ad24f1a16116c098c96127a10106a05805718ba1dfc15994c90fee493c0218d0b1fb20ebc1a0813121762d2c22085f30b7e17043038f6b0132316444380410d262afc28b964f202a531c273855714e629c470d8d7d1af63d443e241319fb2342c1a08c31249e318c8728c59170607cc7168b1f12b24f4202bd24f1fb2342c1d7805703e6079c0f684a5096231647c38f8b2ebe3dac5a7962e80af3f64685805718b23e1c1a091a312c62d2c0988c6480af3f646858057066a402c04880952b79015e02b804105665324a0587f71862493c7ec8d0b075e266c68b83411c5a11c400e8c4d255207649e889cd15be1de487e85f30c0e531c5a584e718c6155c02f8a7295bf4c9c4f3c95918c527363398a9b1a19015e7ec8d0b075e015c1a0899bac9a256e8d4896113cd15ee0b58adf0eed04ae221812a8aa3266c4e642b3a49e0acc62c855112c64f42192c78b102a0d041928755115604422b1c815068202542ff8e1d0ea915469278fd90096342c1d78551068220543c585fb162a0ad489e8f6b071a08348dd962f10da568a2a8d24f05663e1c62c42b39fb2342c2a883af217a0acc3018191235259322a8d24f217a0acc7ec8d0b0d560ebc2b1855127a1158e9278d0b204a16bc0df45518d5607cc25e833b29a6256a159c6ab075e3f640258d0b03e605b455381d523be158c2bd85770aa21d041c1838d066a4cfc159457b9fb2342c1d786030bfa007419a838d05670acc15597df0af51546355804b0aa215f42bb81b10c7e204c00c8dee8ac73f6402586ab075e342c0f98aa703aa477c2948667003a0e3419a82b30ac61dea85ed24f1fb2342c68b8f1b17aa36dc3c550bb8682415c85cc873169e2d2c7aa4f878eba09745c989751f0d42b61ac83cd247d19de85690c70ced42d64b08c46a1630f3c6004ccb9026332a856c81326d21a9493650a3aa2a33fa4a7c08b11865c3c16185ce82e31b940b8894f0c61344600d96331a22127a78bc6d923621bfa5eccf172b0e0e9a3bad085110a1a646c3910d20fa19a492f85390c021dd22f4c9db1dc218043bc43a597b2182440795712b150d0e842910d26721dda14ec74121450a5e3008095128a24744918e71088a124c14b8dc50686206ca3b85e911cd0a5e300809507b60e941d382972eee51dc14e90ac852f0f6c30082a1052e4154856d3f50ef21dcc0a88dfc85eb182447388e105ea20541a150a584ca39c41ed8607273e0e92851c9450d323b8c32081af1ff6285c0bc86090aba56927fdcee3035e1a6433697631d02444a472cf8b23ee488c00e8601275e239269fc803110a3f945bb903b05f25f7c03a881923f63fec69f972304d20d0c00e8f8b0c022392850c01d1f16428a84fc37b1bfa1de491586b686df11141b7909f1016028c5558240a13f5a4c93349ab8d323a84320910d003a3e2c84089ab04e2428c07986af21f2095c792509d812a180445588e711c20bd44058342a127200c9ad903aa1135f945c7508380e601bc38f5081900626aa83ac539142e5e84323823d02bd359e4758f9d0ede359a835c6fd0e0201d26cbc57d0bda365a2f4d4250bd2172a833c1eb1f15379e3bc8fa30962379a82cd6bf1311359e4c484ba8cc724741c184770672416424f89450c0e359c8258663074a12bc88d50598ec6250425d43458c12203c52388eb068a127a7d2c6731f4a504282ac6010bde2382828c58d0039359e30383a7075a12b4257904b1ace1de2825c339064a239a822d2c30c0e11bc95e83ad095e446c33187789acf181c6b388e728ee200c462432186720c8447350438c021cec3bc503f87e212e2525c78d149540c63048de6a05b20441a081eb1ace))))) (q (q (q (ReplayFast.packedGroup 6 0x8444868c2f18221aac0258bd50afe143429396211bde44c24d5c965022915ee5b1857a91b304540a489651d1e0ef463248cf877a1dd662887f718b51abe34f88050d5d1cbe7978c108ba31cbc2e886c68ebf1ce433446af8a5a047a2aec21527e9143e296961d070634b2224c7811a610d8670d8dc314be0d846bd44398e7e00721a1c61509d2432a0c2c4db0b0e143c4e34059923e01620afd5e101d301044ae405982be247402c844d25e2248c3048c990e161a940c2901521161df4074814721722d3c7878d910aba23aa17ad61912b90a760218079123506a60b0895c82bf24740a4815f25e21c2c226886d2c9201640d4803f022a34fc64587ed2efe0a7464141a980b24bc4226892310da592479284150e1625946259469023a06a467a87ed2efe332477180c5035e0d9c6af8a2f1a663b9c14ec29d0ee906a6978844d1246259463e8059189621b4b2490a9100634fc10a84491ae639e47718da30ebd057e21c805925e2113438581491dee057c01f81a92c920454bbf8c830d320a741a141a982be10e4645805925e21134644803f02923bdc3858b4f022a5dfc6418ee30d320bd40d48bfb009e1abc3be86970036236446e821b2b46585c60c415f829210e477b804300b24bc422689230e162594625946919f631f408e8417119e5924792977f19923b8c34c80c5035e19041b3850509a228bc0af89cf1ff634cc07c8e9518c9233e676870b10825dfc6648ee30d320314320836709b2522451a4457969e1c2c869864103522c8c3be84d1119e1f5221cc05925e21134491870b0292115cb24909d08723a6464481150fee26ac5724439a5e2113422b9649213a10543858059124605244b28c4b28d233b467d87f70f025dfc664869913561904632843909b228149238f7122a9115e02c92f1089a1c2c0a484571d3232243fb81152efe320c34c910d05ea5dd432086af09a2428222bc44d169e210402c92f1124605244b28c4b28d233b467d8c7d0f02390461780ef1d1e3b8c0748438869b0d2c1a6417382e6115a50dc349137a2d4450d97eb083140968de93a9211527f663c961f19ed1cde4fe8736a04333643fb8c9a95c73bdc81042f58d321c2c3208ee31246348457180e909a214e45a789ab2c91061649086a70e160614304877d03de07a45a786b72c9202542f782f4a003311461b8c3b1886186c39592e699331c2c3528c989f27329c2508cec9d0330dc34b8bf4952f00fc1ea8a968f4b1e947c943c9879200fa64cc609229a1df40d48644860f01bc18344398e16016477186991f2e10e44368945035e5f7c8a697972152299e300900888731a6438586410d5e1344b694059923a11346478a6719323a048129411029210e402c91ad12ca2a946764a67af4e323c352870b200218245334c99923a10e402c844d02923a0474781148873323c385843919313a3e4b28ced09423322740d001191e1a647408e8ea193581c7a58d06a18b537467f45138a261ca47b950bd99d231e467b8c0d18c233141a787812f251d7e6498c110ebe319284fcca70fee33b23afcc7d0ebe33227f6c7e319d9382e286942e8b43168498f859c8e4f1c943938cc896571fdc65344458fc20584af383db2b76111464f4aad8b7e184243ac9bd0cc110e6738843910ee140459586488e7b13d403a4713ac92326443a8b4f10e603b4281837d0e7a1f3231ec3a723d2048c00e89bb09ea022c31e86651c1511163f096931ded0dbe5fe83d518fd0a9e64983d3185d01667f683af123e42f473884450e26323c556902506f63b8c02c86490a02171c2df891d04821134852836f052e231447082a711cd2ab6bd390bd06ea03ac6478e710e262ab47f683af123a427a85ec3af06f203b485cd0b9191d427e30388731f2e37f434c863d0ef2427c2f385caa1731c2c4a2891d169e1132812c70b2e0a467c353805909ea39c2806c2611555402e2c7808a9fdb400496a4fd992b2257462483cf181d3e1e6088ca719da312c3fb8f869fab07cc35388ca908f00dca4a974e8f9f211c3c08ab30f3a10ac4ae8215185e1a043428341194e304440a9148838b1f3c5a54087838a021a7a8c70b1082127c038807302f23d446508c0b0d2e258467b860712ba086c3f0905718513f4e48e8cfa9f5b0d1c1b44f8d98163e1e1e7895c9b7b024c6de4f6f8fca3ec25b6c7b5234e0df23e7c71307c20c2c7a88071187e32f48568b6d123e24745a7892119c62c6c2ca87cf0e56186c66d86d512de431464d4b6d9ea22db448e8ce296db3d445b6430ba03e40341858ece9ea31c4c0f98a7e9e3b13c4afa4edb885a104c00b892a9d73201429692789b7301d4a5183790d6236e2156c2ab055a20540274e1da596022a701c38510f9079e0f3834111d654f46df85c103b2074436b4d1790160d04bad91bb1cae3e2c9f887451fa90cd619a975a9a1b12948618495128a4a5c9cf4d0bad123b6a4bac8151e3a39b403a81ed0aa1256e0f389748e9330f402581f30d563e344ad857b23be06c438f87490c0606fa4adc6ab03e63e3422d81b10d471a8c025920b12b5335656f96e52ce2180c5a54a7f8d4e29fa5dec6a114092e764058f9c97072564625431183e61aac18845638222024c2b14adfa9ce251419d8b62957f1f2c5b24a0587065a124f3c325013523fe38586a7140a1902020c041076e) (ReplayFast.packedGroup 6 0xd4c10a82b90fe20dec3728d54888f228492e431b98a61a2462c42a799661a2466e42978fde308a110c8090a5a1f620b4c5191366261c15d889514f620e2086c781109608843ce403f807e4bc202cc6150f0e1f947b784e71c921e6c1aa86e516f22aca01fc91f021a113402c803f1972111c43681690cf21a3434881491992329c18d8c1082d3016401f8cb9089a111c43689210c2a248c63e8cfb1926010c086829728d204746258417054e33d43c38d9d13ee3a246178a2f018a25744088f151cf2555c3f6821507c6329c3d88609127213cc355804b02d2365a153c03f089a111c4918c7d19260a5c6258417023a51a402c8cb910da248430a810d2152200c772821509b239e48af8a3701a6374c608863112ba5a1c36c8c2f128a200417c901d194d0a5e01f844d088e4ec414b82a72cc5111e01f80591972324c021810d19da1efc67a84470ce619e43488cc91822248c63e852728d2312c2848c2f0cfe189c9644447807e33b43df8cf50fc633ec3c080591972324c021810d089a231c3ae87d3124218541c882a707aa0f4c60886f9173e332465384470a2e29cc54a8ac107160bac78192491b32070c2d5419d95e61f8c74d86150f02225c3cf86350c6206743c0806b0fe214644e3489789c2009c4c38b510dca2edc88a44479b86386c02c8cb9089a248430a8ced19ea1f8c0868ca72a22399c4f1863110820f6c36c8945088e39c23e9d46907211efe01f80591972043422680ef1f8a0a9c0a4895c8caf031478b428b90822d3c3cd8193004d052633c868d19923824653403f821a113402c814910da0a2c4b28c81007e59ec346869118fe2fec18dc609101e24e408d88eb2cfa03c418d403f92ca11340a4892310da04341458c8b191a195c01f895d1b3a1fb460c8c7f108a0cf419b860912722d8c46289450bde536c78746579242016464093b1052e1f844078c7f0d1a39d4641895d02ae1a842934297a76221b469f428b924621b402c90a910063b9464c821511ca136449087bf051625946408c8d18ce30d430a8349052e320c4158bfb28c6034c8774297986a3b9426c82151006010c3958297152a24142868d1f1572306411f84012126182463f42978c2a370c6d78a5d1fce18d477e8bb30836292a145c673221a2ec20a4c043021a11344638059029225bc490892312ca2cd46408c8d1912322c63386150fc60a2c61a803f2c563f9c5598a0d145e2b048a78e9b10ce41244ae88bd07a21a444d18a2517f600844e48c1904460c0a145c05919020a2c339967b0d22149c5fd428b991632344488059190218546448b3512de00c46418391075e0a2c304869f221a149ca9f954b0cae055a145cc8b19120e441d787e3191a0164640896f18fe139c09c89e3127e25047388ac1052e111c14590a52b0d00c63f1889100861cac54f851b0a320e441d7803101f23bbc56e813306a60d545838b368caf1df48f4893d273d149e6c083dd1e81124e30a86e5294911660508cb3195e32c46548c950fc639d2223c81b1b890a3e39d88c4829304342268059088e382414789651902322401f8148851f043422684471c12248c02c95cd02c2237c0ab828e888f11344908923008601642238965190232346448c3518ce00fc641967b0c2a1e041a4872b2d3e1e64b1a8f271832034c286852718fd111e226810d1242248c02c95cd12ca32046468c89190659ec60c86150f021fe424984532d3e0ebc0ab84471c422d3c71f909d02721162249cc89089a0434ae68c190ff21cac3c08059190218546338b3500860e04b4f83af02ae0f5c2238b4f0fa6278c54a8b050cae3bbc4a6850d01f2221c44b88990fbe36341d38fbb1632124c1c68c7f018a06dc09c86351cca2e5c20a8a8b109621241aa85e48fa713642738c7f0c12202468488e10fa615d23dfc3af152e3f6c97181171ab9043648f810c8453551c608417399da32e47938ca682933c9c63f410d82921934021844d00b2248c7088d31124226ac6498cb918ca33ec63e8cf5077a18541a78ff70f0e27dc47c8c2f29c632ec5178a4d04a614243c893b11896105c73c81731c9a3a24201810d057208a44e8450980b232e42268ced1e4e0e4465386730d22182440a8c1117aa012c29287bf0afe14246f78b229a7f3c7c9334d31924638440a48043089a016449089ab192632e46328cfb18fa18541de834f1b2233b443690a910063b9464c821508da136462581a11cf2105c69f8d309b230ef43c08cbb29c603e41238f27194e202429696d10e8a0f1a69fc6730f76047c5028a391bd52c8e7928e608a4f2f545fd4149923e113402c852710da248c7088b231a7e26ac6498cb91c2a33246328cfb18fa33d433c8787069e0ee44868c2f182220444ae87ed0292182449c804b0d56365a69fc0412762344a591c44d0a4e248c708886d0086016485488031dca085426c8921022a2c8c5d88965197238546328cfb18fa0d3c64c8c4b082e39e4698d15f145e28dc53689f71ba6100c3c7878d0c620ae4176c6e105d932669d89004976321b4339945f0142182449c90931f162d8c5d84b23875e01049498d128a4f016429389ab192632e46768cc918ca33d433c83bd07212b963f180e891b33324bae8cf48a4f113446c860900b220244918e111356324c65c8ced1c2a33246328cfb18fa1e0433c83bd069e)) (q (ReplayFast.packedGroup 6 0x2d84021803f1242248c63e8059194e15948e783908aef057c6768cff19f6210c3f98c65021e00bc65c80431242248c63e834f04223ec46178ca7101a5ca20afc96102be25bc6838ce919e22b94630810f196a00fc21f89210c2a0844615839107ca0f0c09c8c0d0152328a0afc96102bd082e1718ade82bf00bc087803f196a33a46308cf704160104623834702be0ac630a87391a5a1efa0afcce902be1efa105c781021e32d401f8043087e248430a892318f20d3c10889f718562a1c17183e506f2195cb19407f8fc25ca4af0402f923e00bc683810f007e25bc03f8cb919fe332470a8ced19ea428c67d88432432329c1588c4b07225fd41e7820b18210ac60878cb919fe210c90c8ca7007e010c21f892105624d1c49b83d9018a08544918e651af231f45598abb2fce2b2c4fb8dd31ad254a41aa82b91b690ac6054942684171aac0bbc5c319a901fe03f802f1242248c4b0896f041501fe0178d0701d200bc683803f12421f4c4b08c61103e0f0c0548c0c805f043c017807f02ee332470a891f19fe33b43f98c4b021e32e40218cfb0f02210c4ae83af2fea0f3c4918269182231f408e9229228e2acc543951108920ac436c89b882ef247c03f8177005e043c4b0803f19d2311c2bb90ad079e5b945b1918f181915be65a8c470ade33da2bbc3af1246010c65a938b188e33dc4fe90ad079e1e045598a8704d2303415895e11946139cb5a42b1807e203447e804b19aa0ac443f41778ab201fc017810f12c232d49c58c4702ee15be01f87bf02be02f41ef8b6e8ab325846744445af7225720efc6151f0901fe03f802f134501fe03f802f0082043c01f8cb519d231849c58c47068e057c0bbc91f19ed057eb4f878118561e6406280d3181a07cc975407f82be00be087803f087e01fc0179347126e0f645f2969103e207cca7c91a5009a516c5ab96331e6a1db43b78def0a5615da017c07f007e247c02180a903be1bfc4918177088a33b48e7802e888b25840bb41df80fe00fc054963305c6077a03fc03f123e10fc08795e100fe4d1c49b83d9018a08542228961197233ec70a8ced194e210c2b74445abc232d46748cf727165d44651415d9746516a03fc03f123e10fc087804302ba1b6437f8923088a258465c8cfb18fa319470a8ced2a221e0403f4445abc232d46748cf7271605dc651878107ce04e20aec03f2c660b8c529896119d231841088c2a821f00fc385810f218e111434c815d0b9e377c73d4445807e043c46f90c70ab2248448f8923088a5cd4b0c881f12c23fbc08e8cc919ea428cbc28ca6888b043c3d288df218e11144b089d1994e304444cc21b185d11167c08cc5188e328c856977e821f156401f891f0e16043c7718699221a071412082710da653445a5849f10fe262400e82f71eb612dc1d78b6e84e31a64320815d155a1dcc3be874103e6285cbcb42418d323b8c385803f2c6624dc07680152d05071634c910d1dc61c2c01f891f2eea262400e82710f2e2f140e286d31b56127c2489112838b00fcbba89890d32443400e8271178a1e5c771815d22260eb2087c921123e1c2c4918043021e0714683896f0482111435289611fde04746648ced0c36210c8919146888b25bc6838961023a332467a90a31772329a120c91f038a25bc2ac8921124633fc105cb5919d233dc63c8cc5006233c20e2c10f0ab2248401f89230086082c0e28be512c230bc7f7811d199233b46978c4a838b043c2ac870b007e247c3ae87bf0482312cbfa83cf1822071435385c3128909064b0820b821e1564490803f123e248c0218cff19d233dc63c8cc5188e1e041a4872b15ba03e410590ad16dd043e2ac8921007e247c3859633126e210410a82fb13ae1114120881f12c23fbc6648ced19ea329c0878448903f33fc67b8cc5194639d46784241807e0f6449b8d27103e2e8c12045598e1600fc44c86990c821564863850102ba271e6ef849e8ab322644e380410ab21f4a4e4d44d0adb210492045598e161a64320803f139207cc3be933f0c2215642b694de9393010477189c90e8a49ec6d587be93935dd434c8ef51a39271e38588990d3200fc94f9633002a023c0ef48ff8d321c2c01f9633002a19044f585050a665b4a44cc921124622644e390c711be1e94020921311fe2584297cc4b0a5e30424e3c8991a0e03a401f891f1132341c4908923087e4e0488f817798c23cdc0bb48999242248c44c90c711be010490987a511fe01044b08319194d23fe67f8c6118f2331460684612ac51e9601f88ff0d4e1e946b949abaf7a3aa246fccab007d22664908923123e226446f89a380822584b408cec91bf484c020804319fe33a467b8c6118f233143c084610e56186cb1a94e32442143412388872cc2257244cc921007e247c491843f1a4e4e047e6817712c2186667684dfad3e30ba0bbccff18c231e423090bc804718546e186330c62186452e817709be008a0bbc6151b86297430c8633130e1fc44f2817688ab11541a386151b5e292452e901b06a2297c5ee8403130e0b6c41782bb176e26d244bd71f19e120e63948bb28fcb27fc52f47d39a0e25723dfd5e112b91ec628685748c4f0f6c1bc862728cd19fe3a385af13b647a2313c0c5042a18cc6e58d788a130f6c9d0403f923a00fa226c6150086386c6e18acd14be1124418883306aa) (ReplayFast.packedGroup 6 0xaa49058aa6832300fc1f581f30ce60284b88804b0af503c603f802f0ce605dc043c03f0e16431c3208f830a02271a03fc91f00fe00fc0e28087062206440f983e121b2046c02880f113125d3c8828bc4832300bc0e28176810f00bc33980870616064484287ba83230c2c01f83df04e21dcc387819124aa2622185c03f1eb60e0a138c03f07be17f43018558838b01fc0178673007e1c2c4908465038a07cc1f0830b21fa1df42f089890d6e024438a41c5ac0e02f401f870b0ce6010c24d8ee3038a1904138888d09b213ec24f884109225e5c286896119d23c14678455fa97e48fa232c02f00fe02f43858673007e0904232855f1dc6443413894d11eb600722afc02f0ce6090424d45599312064224dc9611da5119601f81c517ca5042120c70b007e07cc2e18a7f093d02f6385803f087e090449b83d9233e58cc7e882fb02f2504203fc91f017a01fc491839a83670f9cbd740bd817a00bc4b08673007e32d49a5868d0b863354651417792c24d2a05ec07f12460e6c017867302ee1c2c32084d91dc6031403f896f1a0e00fc1ff82710da62d2c24f80bd092221fcbcb82fb05ee157c87c82af048e25848628ce903662b021ffc70b007e58cc00a808e82ef247c017803f02ee021c4b08ed3198a2d943408ca280ff247c03f4311841600ba03fc07f005e05dc18883ff12c20104b038673008633a46308cf7185632d4623878104461a341a38ca30a5a1d7c30a8ec287ff00fc45a83e703e65eba188c07f02ee00bc339870b1dc6190406284d905c62584020960719d2318467b8c2b188e1e04111879f1b823eb2171c70b253e23fa0bbc02f02ee082e4b08b7282ef1c2c49089612c0e00bc339803f18c23b4c66281f30d021df465186030152127c42085c880ff247c03f40bd807e170c56f40878ce600fc050817728bd01fe017896100fe2dcc65a934b0d1a1f2c651407f99d233dc3c08c61010e0104339803f0e16248c63c864121a6136406280bd00fe06cc51e8907048e366c6518aad0d2e59b43be41b398c2311c1a38e1b1b5e27243cd410f8f023a242b69146817b19cc01f8ed3036607cc99f8b4a810f00fc21f8d27041622d2017c03f0086043c017891f1246248404380bd197233fc67d8c7d19ea428c30a87e90f0e0c441718c4b023a297c560895d0b2642b41e78cc918223b5c2d48ca686231fa463293c3185e112407440bd805e021c087831105c602f44b08cf1188e30ac8568d9c817b0b8c48f89211246494c4b0803f1eb60f7c446804316b232d467b8cf1188e02f430a878713ea287c52f8ad11ba628845828463198a222432b8c0d01a60ffc7448f170ad9118e3958eef23a22532171c44905c50c46017891f010e2484491810f1f361854188839b08920104909925312c222340218c6119ee33c444b84610f0e28f41ca922112ba03e43918e232bdd112601f843f16cd0e6e929896118c233dc6788d5718550c46490810f123e248c0438f9b0c2a2234021896118c2331467b8cf118f20d3c230872b1f690ac6bfb8c2e82631ff48a74087807e00bc0438cff02625cd461782e30ffe312cbfa895c8263021c01f802f19fe04c4020895d0ffe1ff46178ca708ce057e1f58310826300bc0438c6519fe0ac461787ff1d3d021e01f802f010e04c4b9a86af05c625847c0815e8263021c01f802f1242248c48f810f0d5e11244b0835900823c340218b59196a318467b8c79194618544ae87e11f02200424d839b16e203140698c0d0d4204c492892ee873711843db8d332452241c1cd878d0f1e091c5b493210a6602ac1808258889300bc04386af021e258465a8c61188e328c1588c2b07821002158d70d007d021e01f802f1242248c48f810f03be3e6c158973505c642d44b090ad07021edc0218b59198a33dc63c8c2b0e560d241db8a95160a2414777895d080214343f08f8116d21f5455c85cd2b62221cb96894d0156021c2318b970cc2034c5358b71099a48a21dbc3490e56010c6e18daf149229747f3861d092640d45d9878f136a0f445a88585105e119420542e3807e10fc49b83d9047a5a440f8862a8563043c017892103be248c021896118c2331463c82b108c21cac1db895d0fc20b8c583894d110e1f543eb850d048e241475e95ce85c728fc09989071b2a2412158c03f1242248c6628c4718f21cac21f82b12c6659d45b197d9047a5002158c03f10f221dc17194a32fb100be48f802e82bf311c32b895c805f00bc087803f02be0ac467f8ced19f6156467a90a30892312c1c88593afea0f3c2bb8c108893210c3c08cb916c2010c01f843f1242248c49b83d90c2a31f410a844915662aec4fb8dd306aa54a43728b788ab30ac46768cff19f6210c3c087f3021e32e40af802f0ab2312c4ae856fafea0f3c5f48c108ab333b401f843f12424d1c1ec8615018a04e47328ca709b214b46c18d2d0b265eba158c55912c2057c017810f007e010c65a8cf70f020ac46838cf10ade311c1c88657879e42b4606857783e64cf4444456f807e24849a3893707b218540628215017a27d450f8d4d1ba615da158ccf70f0232d40218657188e1bfc158856e8dff0f3c8568be91819195e01f8921268e24dc1ec8615018a085405e89f700fe2acc54385778f3a3c5c420963282bf00bc087815f19fe33b467d88430aee33d48518ae51972))) (q (q (ReplayFast.packedGroup 6 0x2d2c4a09015211616fc0a388e7224a273a04fc03f005e03a415581e70682027c05e8963187e0c9e66d8c9b2a8e301204fc02f01d22484491891f0556079c48e804124260c9c04d8841013e2d3c85b819309b2258c4b78cd91692336c66e9071180a316463892ab15662b2c6998b3318410c9e0208b91068502f605e881513123e7c84d40e98556079c017891d007e0c9c43d852f0926338c6768ca7197233d49c7962701d22cbc08e89210b9318545dd449385563ea4155803f005e0c9c43d852f271e079c2e48b2f1242589c24945c9ac4e4e3c074452f8366279a249c96319b20d8e30a8c3f19b6326ca788c710efe37548a789f506c65a2a193c2ab03ce247490b8327189633b4608845719e90c9e2498920813700fc1a088151c1a2d2c04d9777128a59f419396128927247c15592171f52079c4b782ab0c2a248c4b1830b99b230fca788c051ab60f3c3cc42ab83ce00fc017802909260aac38586991dc63d74320852f061638bcbca452fada636f450b4493807e07cc43d83eb0d424c9c88d849e855700bc01f802903ce2474155852e88af0f3c1c842ab9242115c185803f03ce00bc014891f0f760aac6578cb101e20e42155c03f06820f7c24d80290f761d740098f5b0556007443586011eca15847708778855700fc1ef89230c2a00a4b13896f009e0d0413d8887092605dc8b3834906aa0d4c6208b29186e310c27380591092212c1558ac11c36370c34186e50c610aae30a88bd1d3a1444123897b05560eec10a86e51df5124e01f80290687589c4ae40459f1a3112009c6152c4e25bc3dd8a5f13ee29cc5608ab3150e25740028177002633946038c412a8e3272009c8c704f6004c61b8c431af63a7410a82470559004e3dd834310ce124c1e783d117fa004c022417782ee311222bc1e7005e00fc01484568b5300fc1a084752eee415c19386071696524c24f449b83d611e425e4457ac4e1eec07441e7807e00bc1a0891d1016115c0f38ea11ee211b400e849b1efa0764b32449b901600fcb8080411722126c6768aa5194d126e0208963172240844ae41e788ae00bc405803f0682079c3e5852d1c1a2d2c1ff8f8b11d258742ff801c87ff2cc482386b483cf115c48e81e7195a258c65c41e788ae00fc01783411016124402083ff123a126c43d90bb121e5d7c84b9213110e3e2c0f3966508a616a42b686150b861e049108f27254d170e4b18cdc89374e3c01f8341101612441ff891d1242126c2d4cc4b19da329c79e8c648937126c2b6c96319b1126e24d8a150082015c2acc615068e3cf4681879888af00bc405803f00521564385869908ae4ba4303849e8ab300bc2d4803f0682202c014849100821eec2ac8caf154a32522acc02f007e00a42d487bb0682202c248804107fe24742ac8b4d19da316c6738c072b6a310464e892318e62484230802f007e00a430a83b50ada3dc41c143b5901623e4a718a09076915b601f802f0052112406986150c6a136c405878f1ee211b44ae801d03d615b22acc02f0b5200fc1a0880b005212441ff8559124116a601f887b07d6345a2acc7bb0ab115ee23884ba8adb034c30a803f0052202c23084490c6a124c78b84e30a9a235c5cd847501f61f5c4bd82470776241c20d82b91f7911264058a87152234cc5048907076b0ed412384488ab3010430a849b0aa230dc6818c51068e1e622a8c0411e4d126e83b878119421fdc7c6449187be2fa40278e3888cb202c4fa94e31a9a091c3d08449842a25e21ffc03f11422174baf439b8c2a1b6c73543119f022572183cc151b3a3172017c91d005d0976344895c805f00bc12e42e387ce07b4073816c855313e40c14271879e442212bc98917b1090612b88511799082e4c48e208367046c6a1895b1dd228020bbc3cf181503c65ff83cf187102f601f83df0d362df44dd83073001021e0628f1280ff3164602874d197900be021803f005e19cc03f8cff017a247c4918087124233ec65c86150d2219e43468c111992329c0f98565028a047467a90a30fd21e1c8f790cf0a1a2b046a186691bea31943a08251185e0fac15440bd80fe33fc017803f19da02f465c86910cf21a346088cc9194e159462580f1165e436408e804b123e05dc61740f1923e01fc0178673017a32e43488c110d1a329c0788c2f0cf2332401f8565189631941a38ced19fe05de67d88430c5103c601f8cd5123e170a05ec07f19da33fc01786731fde248c0788c2f02ee02f4625811d2fea082a0bbc07f01e230bc01f892318fa3fbc6768cff005e19cc632834f078205dc0f981b31896082e87a822314522af20bbc07f18ca03c4617803f1fde1c2c48f8cff005e19cc60886850d2e33243228ca70c821b4c26c849f276a12445598d7d0fd633d417191131b5503c601f807f1fde1c2c48f8cff19da1fcc01786730086090460886850d2e33243228ca70c820ffc36984d9093e4ed42488ab322265e5c6be8dab0a1a3b6467a407f805e19cc01f807f010e03c41888177038b0f847a0909081e300bc339807f010e248c48f80f104160714357839a838b25840c841b3836600fa0c8ccb50d1a328a078c02f0ce601fc043803f089203c40f983eb032209c43be8777038a1784154c8130aa109c601f96e5127a2b7a0e2c03f07d607cc22480870efa1ddc7c185e11bbe1834b74933f0f6a) (ReplayFast.packedGroup 6 0x4fc0adcb9301ed04fe0178045013603a403c803f002642b409f891d0c72258c6178d9d19e904fe00990ad005e011404d80e900f200fc491892103be04fc8548215123a258c617811d1972257436d8dc9100230441438ca6827f03a4009891d025503a603c803f10da248c0098c23187e53c41e68d9d19b618e48548ee5195a085426c895d1002326c1438675180a2a445048ea681372474074809b01ef258c625409b81d200bc48e803f008a004c856809b0c72258c6178cf501ee367204dc91d0026026c09540e981d230fa095d0ad12c630bc67a82011b3903a601f802f008a004c61190ad01d218e466d8f6d1b3a19cc0e28b9081d300fc0098c23215a026c66d809f1b39026e01f8013210242a423c81231e6208fc6bb8d6b00de3f0c35a404592462474074809b123a004c01f90ad008a33b46718c2f2d3e03de3398695038a3042022c013215a248448f809b123a258c66c8c2319ba31c4a7887f904461e0407b8cad0c52453c31680450c2a212c64d8ac1242e48a482f8ab3145e41c466d879f2092282c860802681ef336448f8cdd0f02004c61187f929e242b4490809b005e247401f969f0ce6527c56081c5009a2e44750907119b602943e182470a1a04fc33686690eae02542ff85ef1712551407a8245287d03a650a8c4a808b42b4022409f8ce6485c4888d2102360f844d390908137247403c8013013633b462597f509bd026e4b18c3f002642b403c804592c600a666c969f1845004e021802f002600a448e80e8805300a401f802f002621b440890571e2a247c1a08f9d286224840ad80451c1a0aac5a5859d123a251404d8aed0e3203dc7c5972d034e2cc40614029807e00bc009886d1022415c1a08f9d07be262425b8e371695004e017809f002605dc095802904861162014c03f00524a1c0278334848704ac017803f02ee00a4009891d00823e4a095c02f007e05dc0148013013e0f7c231891d123e33d44b78cc919da329c3f186811242186c09582430b5232e2095c09f1992186c017846319ea145c3408cfb08660e0413d811d1896433cbbf8bb902563c8c56083cf1126079e396800682ef004c017809f02ee01140f38459923a3322022c91d0089079e48e81e687ff589c48d42ab807e21ec4f341e7813e01e40bb8041005e004c490891f0c3600fc6768ce318ca33ec6258727068e1e0450f8a212a9e257443d89e7165505de009809f123a3324009809f005e00fc1a083df123a33b42318cf50fc624846718727212a186c48f896f025610fc73981e715b6296465c8989169e16a47ce8815194d04ae01784330c36118c67a803f068204746258add1e0603e428b895d1dd2329c1e78815182221ecbbb40139246004c0178177007e00a44a382ab009e0cd4020809f282204ac65f8aa5192d0cd601f843f1b262b6c52c895503d62d3c9cf8a1282572484395861b123e00bc01f81770052027c4a38013055650441a0921307fe202c0958f03066a143412387d9078e221c23a81eb24424ba42298607169612ea095d213008204ac96d8c72825711643c08c5b0256301a22ccc5f0256302a19ad2130082186ca0880bd14be0cd49f943ff92de542c9b742ab855600fa19aca3d120e1dd44ae41779246027c1ff802f128e004c0228041013e24842b6921302ee247c01f93750b861e04405872b0c3601e452f8f03152a14344ae87d512c64084192807e808b00fc21f83e51b262b6c52c892303962d3c0228d0c82ef027c03c801300820e442b64045807e0d0440a8e0d13ce2d2c2594013807e00bc1a0809f07be05dc219891f08c625bc19a875d0052589c050892103be11640228ce5198231d464f872b0b52400429383490daa004a2d4c5fd007d01160bb891f005e118c04f803f066a00a4490845903be0284b13896f07be251c2d4937f0daa2244a8185fd008916a60bb891f005e118c04f803f066a00a4490845903be0284b13896f08660f7c2d48cbf18da325c2f08c3b0bfb10fc09c45e1a45225746ea8ab320b916a60bb891f005e118c04f803f066a00a449084590142589c4b78433156232846348c9d167200c2293c45903be1d744b7834120020d2400990292441118e2ca803e886700fc1ef843308de26120bbc03f07be00bc1a0809f123e24842ca833500521c2c27596271eba090c80081771982327c60483cf2efd090e01f843f0e2505de8069627128e400412182ad048e118ca8288912a0605dcbbf4463a8223abc5638ac514422c244ae846321610cd601f802f123e16544908923013e4dd403c833507ff258c65e433592de170c2b68963169200c463842ab83e60cd47b041e7807e0d0421f9381011e21cc259412b88c226aa05ec72b15b9027e021803f005e0d0448e80bd013e21b4408891f20ae03a40ad852f0256026a0adc86d1f3a403a095c02f123a02f404f80e9102221b401f905706823e74a1886391f162d14807812b07fd03a601f8811123e21b4a18881d0b5102f648e803f087e0f9456d8d93124629640e58b4f06f225141bb823716c607dc0ad803d0a4e343204fc02f123a079c15580e9017a027c6718c4b19da304467a869508ad124e01f841516960d942d1821d0f7102f601f834110f61a741f5852f017a3d0401f869d017a2a6c4908923123a430c3ab8d0d0cd212fc50b8941202902f601f84b7097a)) (q (ReplayFast.packedGroup 6 0x4c01f802503e601ac6128c15247e30741f09327006e3c9c60d406b805200fc01281f3002601ac6208c5b195e42b41f09327006e100464e406b924600a401f802503e6004c0358cb3188a317c85683e1264e00dc7938ca080d71fe4014803f004a07cc009878102b60ebc02090ad266a4c9c5948c39186603a401b861500a230dc86c84e718761cac0b8806b1f6202f442080f911ae41641d3406b89ce185401f8029006e1e040f9812d06a60d546b5801d0c021de42f3806b15662aec6e981850c6a4224aae406b8f0200fc0868e9b0f3e0a2c035849f0982480a0adc029007e07ccb4f867301d2056c62983e1266a4c9c01b8777070602820adc05d0d1a19e4909834918d253cc07bc3e1066103a601f81f3186230e41f0868d264e00dc61b40258026157c0128c251852304c60e8bf30f02185434880d30f32248caba40258026157c0128ce7008f32cc02b8c0a804b248c009855f004a2ffc5fa8c0717f20d2402e40258052248c009855f009a011c5a68c41195e31cc30a869101a60d2406c8f2f02c21f7465f872b076e2a544828fdd0a1a03f432584d90c6a05c45438a9114b648a45048bb30f1a00941b440478026157c02688c7005200fc24b87f9008a5a7c339945f0d221f7459e8c3918d6521c658834901d2188c310804715662af44df899d1412362481a8369144e04ec1814047869215043c0879f0f3a136442496db008e143453188bd12f62b2415e824b138103a6635834919621e043f289f715822acc45e879f0a1a1364b6d40578ff25e62022c0130abe1eecb4f4029923e00a402b88df1242015c01f8029087e0114009802f123a248c0749381075e03dc6768ce318ca30bc6088695042103fe3108623069e04fc1c98395049a092407f8874827f117c22e8b87171652cc4c140f792c633646118c5919ba31c407b8c050f020d3c2309793197a3a8410d8c9a82571c947424057923a004c02b813e81373fcc6134057807e00bc014843f025621b44a286d9008a026c490801300ae338c6328cb90782367467a90a9100637a4772823509b2381c93c8eb90a1a1c9cbe28cc880af04ac022802900ae0f044b1803f005e10fc43689450db2026c491891f1242004c6568c7101ee185485488031bd23b9411a823d0cfa136470394a30c623ae46028a87197a34cc997412b807e0114014809b002604ac09fcc2312c630ba095c12b19da0844632412b80ae0f04b4f813e8137485c054938e80530114009803f005e00a448f89230136247431c8f6d01ee258c0958693194d05166258c451862304c6198d57188504ae0098045005e00a448f803f10da248c04d891d0c7203dc0208963185e5ffc4ae40f79846316466e8c7101ee338a04dc02f005221b4491891f008a004c04d92171a0a4e3c18d84ab054e58fc48e8145040204ac61180f79aae336a04dc09b02b6247407b415d982e367463a40f781ee026c0178029123e21b44918045242624840208013025642a4772821509b22d846178cb919f631f436d8615140654843188c110f1a1e3c5438a910802296c5048ca7206a412450581450fe21c9c4da40f792c6026e0178029123e21b449180452426248402080131846316461f8cad19ba31c46ce8cdb1006062c7728ce309b2026c51e8a95120e10041238c9b0fb614b428689051979026e30a8dc31b5e0d4480d86350c6240d41764029808a026c48e80290ce601e40ae869301ee1a540fb896319d907de017892324262474020801312c631946178fc51fde31f465382230f023a847598cf5141e28f456087e71a9206ec87381779126117c4d2415d805201e43268673008a00bc04d89232426248448f891d0082004c66c8c2318b230fc6718cdd18e2088c3fc84610f02355c7598cdb147a2c147508ffd07122e4407c812d139e19ac29985350e461d5c812894d036e03144c98fad0c4654e2014c045123a00a409fc56d19d900a60208029123a004c4b184de8137026c49040d9a56a246a014c0130051026e04d891d008a0104009813f1f8a036209fc9630135036612e8cb881370114020801319b2308c62c8c3f195a0d1c06c805d8c2a088c3fc87811d862572022c02f008a00fc1ec891d01d24d1c0628937123e10fc490809b00f204fc4368235047a251436c89510ae6232452385bb0b8a19f426b8ee50fc214340ae872712c6332402e8cb882bb32f466e8cdb19c639d464d413f805e00fc022892107b203a404d81df00f2248c48e9347018a247c21f8013027e05740b0817712c633b467d8cb92ea2329a0e2c03f07b224dc21f80130f2e12dc19f80a282ef336466e8cad2ea2326a0aec03f07b2004c40482871c7e2e8c74b413f83be01e44b792b5027e1c9c4b18ced19922d8467d8c2f18fa32e467a86db0dd63bcc2448a87151a296cbf38b8f1a9a1b7c08683ba827f25bc03c8cd9169232f46388cdd19b600c4671409b805e011401f83d901d224dc21f8013013621b44a28951048235ac84040e9807e10fc9c08fd11a51026e01f802f008a247c1ec891d126e4d1c21f8921002603a44b7824101360134058812316ae07dca7c82311ce601c45038569128a210446d88dd12c633b46178cb90d0e329c135857881d300fc1ec8937002622e446d815c813700fc0228cd90026308c3fc89370482485cbc48c04808b00bc022809b01d2) (q (ReplayFast.packedGroup 6 0x114020886d068a248448f80131a22127c46b911b0e4619cc35081df01360c1c0878c291836307c0a2c829184d043e009891f060e2474087966719dd043e6ce8feb0389026e4018b8480af00fc014802512460114020886d068a248448e80130f760fc40a28945093e015c035815d007e00a4012886d008a004c1f88145128a10541a287bb1246484c0208921123e043c6148c13183a2fcc30a80d301350516012886d007e00a4491891d2dca2d8c993833f03d61dbc25b939f0929043e01f8029004a248c0229213008221b41a28921123e24740098945093e105402b806b028a043c6598cfb1cc6317c67783671b46421a087c7bb038a36746048c9f01472004797406b805200fc012886d093e181c4a28803282e23ac1c184b111ad01160098025005200fc436834500a201ac0f983e121b235ac99a93270142007446b90550fc2200c02290ad12b9026e744915f0f0e026a035c025005200fc43683450f76004c2af806b2dca2d8c19f96631acd0116490891f20020112035c025005200fc43683450f76004c2af8921123e24744a2849f0c0e015c33188d70962598c47540578c0e1ac46f3911b03d612c4a3b86b6804b00a40128921007e004c0178923123a4a1c0358057195e33b46398c0702b6316c08780a282b71a4461283d70c2a14fc65f822112b9028e01f963308ea3d749438013126e0f640ad945b01462aaa035c03f087e004c38596491eba2d3c43980ed0a061f341be4057807e00a4012802f250e004c0358221030a3f3402b8c1d1d8e2fca0c2c03f021e056c23a963280af00a4012802f007e248c943818518d6015c5fc418580520094017803f123e4a1c48e8185021e5a7c0fbc8b503ee32cc3488c0a83ef07143488c1117ee355c60441c59972314c6ab8cb0830b00a4012802f007e4a1cb198b4f03e25a7c33991590f75056e01f843f038a1dac23b83830ac101ae0128029005e00fc94389231242247c21f801328be06140ad83af1f9a0f5c1bb810f181601ac5fc8b21180258cc3c0803128b6236c5d18c08830b00a4012892103be00fc017928728be247c491891d002630bc6148b25183a305c5f98c1f0f021cac7428c15038a0f6401884791312309c0868e3f0b52306a0adc029004a00fc017928728be5a7a087c711007e4a1c00981c5268e0f643b5898929f24694a898f65115646e2012c03f00520094491891f002600bc48e84eb021e30946738ced18e6301c0ad818518b6355c6728ea1043632720adc029004a00bc0ad810f002600fc275855f063e25720adc03f0e16004c0b0810d0d4a50d2087c013004a00fc014802f09d6157c490891d123e1c2c491815b03ee361c34c8185018a190490984d9040230bc6148b25182e2fcc60a84610442043c310823f147a2c14783890712ba0e2407c87710d2e19b4613852d183508fe3c08e1b1b5e1e6c4338e7f1082124c4a242218fc24ad4b948160840300fc48f87f904460da451a8d4d20721e7c3c08f511fdd07de0098025007e00a401784eb0abe0134490891d123e248c0fb8c1f185e30a4aba8bf30c361cac342963512ba14343f0905302c107de009803f005200bc275855f03ed061601f870b0d3206145a7893f03e238bc3be838311ba17720fbc03f005213ac38581f7169e07c472594112d3d07de01f870b1eba251424f84430c0e05e47d2969e82b7004c012803f005200bc275855f1242247448f89231896304c83b8c3317ea056c6189213028a1184bc98c3b1d42086c61b415b807e00a401784eb17ea004c609855f03ee056c61d41f78026304c3fc803f005e13ac5fa870b0d32190426c818510822d3c3cd81f11576392c3be8da5186e3a0481e41858e1600fc34c86411b0e3d742758945093e110c36988cb2f2a5e5c2578ee10e8227cc50b415b8d0a5a7a012c025005d054e6e38ea6804b247c0128920821b1f8495a975702c10096009802502a60434b3b4153804a2474676410d804a01140868fd3068e004c856805d02a504360098045215a054c0868fd282a7247465c410d8ff22574348806b1246056a035c91d182101165c98c4a804b00fc0148013128e00941c08041008a30946148c13183a1e041a386151e7a306c304804717e607cc01b86ab00d65b943888b631eca2d3c19f9689118a4e7c25d40478d22034c3cc4045804a0e0402080451882339c6578047124631ca023c029002611846ab8ce5008e01ac0b0914f193901ae355806a808f00a4009804d180e3cbc3f081610c1246dc28a8cbe808b248c014803f004a01140f983810082484c0238cb318ee1854230969f0ce64eb478d8f7500d61c8c443896f2441011e1c09213005200fc02281f3025a1fe402088c70026125c3c080470446017459e8c6b1aae32c4b4f867300d6014464a806701d2283c51e89071ffa092407c8d8902ca289c0628fad146a3534086879f0a960c0a074c2230f02386c6d7810d0f3e3bf41b484e5083a272c0a9406794be27dc51e8a2f1ffa019c1b4406b807e07cc01b860910123dd45b184752119011e3c083810082251c61c8c33028a1854230821129c61a3433c8247186e30ec2ad8220808b011c4918044808f0e040208046808b0e049098013009a01044a380290f0201ac02e8c6b27562ffc6ab9793008a32c4654860910121452035cc3917ea1a4410840258052) (ReplayFast.packedGroup 6 0x7cc1a183af008242b41a08e54850718540218c9f19823a946b8835d0a4108ae5fe8c011f223022003c0132c4e25bc61e861500863294adf8cf319f21a3479e954706c2318c6078a951582550ca0a87210722331ca57872d079a001c4a1405d802600940e1805d256a1f8c69b8aa080bb004c0e1892500ba030461e86e30c1200944b786151726010c797822b0ce60a0c3a189291d5a1dec8418b5302ba550c78d81e9258e0aae66b939f003905760ae8bf88507004c33989250c1230f4a2f896d2cf659c4bb7908316a508ae5c98f2f12da08ac183895c84572fec69b855f12b901760098609038630f44928b93008600946798cf90fc60a0c15587430d3e24a4756877b18f606b41a48f2f0e3e017460785c5185a012c11542ab8026070c0fd828380262e4c7138d372159070e00981c32739091639c8eac8387004c04d8025048a070c14182a71f822564653868d0722164c02042838026589c6808ca50d1a3f044ae8fd9075e010412dc1f3266a22220e1d6270086028412d82a70efe25646648e15194e544428b921d2a8e0d845398a951582154ca508da114ee25747af81c30506001a12dc0131a023ca465295bf19e6331c3bf8361152a2b0472f8949291d091604d8025048a0aac176825b0fc61fe418d8cf484b7004c012809b048a0aac17686090086256467a877f1f823c6c19880f70e720e0c1f58c650c2a0ce412d8c2e86371aac3048c27102a012c5ea857f0a4a37bc4af803719150bb60098609008633cc3f1877f1f823c6c19880f70e720e0c1f58c630c2a0ce4616825b868e5bfc76f825a8557026c1228307004a0bb41554307879242b478d8bd50f1636dcbad42ed92b22362155c013048a026c15583af1c4e42b44c6803700c627a2155c013004a33cc9a78390848b026c0128244854f256467a425d8026303c6798c630d223d7a122c25d12b2004c1228c0e85171a7c3048ead0efa3a2c1c1424580261a44122425d99ea30443f18f2e848b115c679424389362292110c61325da3ad4a90415d883e48a4a8c4029a45228bc5af4025802600a40128b93125222a4110820102ba32546578cb718d61fdc02f977f147a32a4aa187430d4223ec629866b08a61bd20aec029004a08045c98221115224a40ae82430ce61a3405094d72a861d0c47d805f18a219ac2298a3d0de90576009815d19d5090e5c98221115225b41218c89255225743f0810d0fae0d041f5975b1cae0e32121cb9312da080411081a910163c9c63f92a906820facbad8e572b790806454892510121aac304818711d223842d782f716a61dca088c0131ed100960098ad5002600a4012868d048a004c08880258402026c01282431e6509364ac8a74848708844ac8444804b004c01480250d1a090c122d329194a256465342438026044633c934f12b23322012c09b044200a408880251e6600a404d82210222009411f8be90f9625642a88ca6804b004c675802517d21f2c6318f3d1949090639c866a844308841e4411184023ccc00982010182026c0218029022206a440582411f8225641a083eb2eb633ec70a951118ca395c22984710f020d1c2328c7c848325640774111802600a4088823f92b21862100c09b0052004c1008e270443010402290ac8403004c675802502ba004c088cbd50a5604447e0415b80263a32014c01300520714454815b195e32dc078969f12da3074640895d1c3e3e620e2d45f03421eea0adcc3d0c2a22a44948925172600bc4b6815b199e01049098185180e302c5fb8bfb0f02387c2ac41858c2a05546398c770f02011a0adc615005e03042af815b180e302c5fc8bf3069218a20adc1551e5e31cc3fc8c16805f004c67595f7181e31ec1e780d306921e62014c01315aa004c9ce802902b6468404d802f008206140e28f2717f907168d0895914ea30bc6328da7194d061600991a102b9056e009939d013600bc020802902b60614348895918210616020818519f630446328781068e011c30a87391a5a3e1a0c2c04112b2056e0098c632bee303c1a380470c2a1ce4696815c80d71ce4696402f802600a470487bb01362b540098e0900d6056c017406b8ade01aa0adc9590026303c65283cf1e4d043e218857a8053004c56a8013273a00a4087804128be056c53a84de82b700a408788a112b2004c020945f030a3f0470f815a830b004c0aecf271949056e00991791fb1043e009809b15aa01040ad895919da33ec70a8c1118ca1e04087415b8026318c67595f7181e3ca4087c347008d026e00989cc805300a402b406b81de186202bc0131f8101161a083df09363572012c013004900a60098029009e00fcad38959079500fe1a0880b1c7500a6a2f8be50abe18645f2855f00262f94014802f92b233aa014c01328be5a7c4ac8c2c804b45e44ae4013808600bc01f8013087e00a4012886d068a58cc5b1833f047a08245b64013807e00a401280450026383c01740138052009402287a50e16004c7514045805e0094014803f10da0d144918013008a010402b94d702ba37a404d815b00d5015e01f8029004a0114020886d068a004c02b815b021e307460d9749184d043e0098025007e00a4436834502b6247c48e810f275a07143468ca718a2355c64f410f8026009401f802910da0d14087815b9bd2381c7724057805200fc02b81f3004a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd45c98c3d0086001c616941b22f2019467e90f52d3e2acc55e867312522824a5d834924520da430d80c5198e191c322874306c21c2497f866880cb004c6168043125231ec0328c910d762c0c6528a2f2efe34cc663821b1bba303c07c811b132e27b2032c013115200cc652977f198e5dd49f188fa80671a9401940358026001c9bd868b1f8201944ac8c4b017a0d0407787f7194e1a9401a40ef817a03bc6328347101633ec0218105194e257433986810d2e332460881f31b7e0fbc3a2899a820b1e040d7815d19921bec89587ce817b33ec6178fc50c3212043398abd00662824653935104361a0463e8c1119923f54bba8067a5860972032c0131f821a2c9bd8043000e312468095f719f201942ca8c63068e019c3fb8915194a06bc0ae802f198e1bec60781030179019e009868b1f824dec003806712ba04146528697181e240444741058026001c0d7802f01d33564663406780260d0440591bb13d22e744568ca512ba19cc3408697198e28146074065802634046248fc10d164dec0038c2d283645e4033879d2d3e2acc55e86731a6628240198ca500a21a0434b8cc7181e5dd486c81f31faa281463183391a723eb463d80c500ca3ff2019c8090c1204140d9927505fa0bdc4748f8b03d600ca033c013185a2d7402186251082212442581b3194a01444ae821b0ce61a046078cc703e63f54bba90d9140a318c19c8d39068e31eca0f806701d228f44838ffd049203e41208165137a031420c8369083a28cc2f243618e863bd21aec18725524ab4267435b91525d7a1a2c0130eba22a4663841111f65dd46ee96fb2b790cde009880b1152238c01288e1066e329430084cf0fee5dfc00e81d51bba331a1a1c72b0e990cd6a3e8c7e86371a6418d413d8026318ca4290290725045e00383eb027a456c0258abf2d76045c2fb801c8637202c13688a1206e575476e933b070648e433543078db219120d7c80b0d4a182482d96eb035e143a12ec1f329362ef20d9c809020a18248469274835f36ac91c8f8a82bb392c8338e1e821f07c4087410590121a9401b9435009a3e2c79d8f3f01ab0ce400e40478022076a012c60910122382003c013004a4da40098025000e32dc4b48cb4800f004c012936d002600940038ceb005b25a467440078026035461e86151726010c0128307005a0ebc02090ad079e2494494847b12de4e2400386e302ba07ccba7933d09720cec2d784cf08a2006636588c0800f004c016804101aa2e4c85683af08f626ec49283cf060e303c00381f322b6012ca6686ab097244640d78018805b009418380d5187a18545c98043005a1b8c4b4801317264844494938913fa57e4a8c402d802630f430a804316ba33cc3bf802d18c60d1c79e8a1f11f227d4652825d1412353456886ab03e64acc1c8934f0e86116c4d089251b1624a42e0871f03fa4e24bdd8cf926d631ec0c980271842041486b402d802633cc3bf8cfd16ba30f430a8043242224a40038cf918f615041a48047005a303c616839103664d3a183c0d517260c1c185c3af008246fc85643078026009406a8925271224a461e86151726010ca5d94b106921e0431489f513ee011c6a68af51cce0c1c371951a860f004caef8ca5185a303c4ae87cb269d0bb6009868a81ab004c012868a805f2f9404c8562804b004c0128f5900260094b0a8025060e323c020802f271e010c17690ad01aa00fcb138185187a24a44b58362807f00fc185804e81ab004c1838025005e4e3c0208c8f05da0f3c8568043194a56fc6708c0f0fee0c2c679877f030a03542e48c3c861709a46ae8479164d0c1e012802f271e010c18381a9191e0ffc03bc8a900ed00be0098025005e3d6210fc5fb0be500be0098025005e323c02083af05da42b41e7881506822f9410f8307187a2494494847b0c2a25bcba089bb25464524607896b0615087e90b821f1a0900be00980251eb2004c012802f2c290a0e4b58cd8805f004c0129409002600941768043005e0c6c3448ce119b61f8c3bf8185187a24944948615018258fca7882828637004c1c88ff8830b004c9bd402f804a00bc90b93291a0900be404802505da0c1c61e8925115224a430a831b005e0614b4f896b18460cd4602402f802600bcb4f8c2d066b02648dd431b80260d24a624307802600949bd42ed802637620e1c3671bee24ea088c3411c3e0f7c24d82ad04ca44f41c1925481e302644f440d591ee0d6c1ae8dce81330d041f5809880bb10a437980d522810096009802500ba30e46578cb719621f8c0e181111972249406080f112ba1eec05095430e8624a462994d7240230744b68c81293a5d6c115c601163d03c661c83c9008242b43ca80f080c301841dd8a8512f617d426e85110a9d070e009805d195e00946588cb71872070c0888cb9124a03044948c6b0692107c4b68af1183a34dc64041c398720c1c078405d802601746758043038630f449280c1004a25bc1768b930dc618544fc8afb1276107c11542ed97260d24115c92918e5017601281c3124a25bc61e86151726010c02e9627000e030411587bb0142550c49480412426535c141d147083e18bc744422b972630f430a9627124a001c3718f2f018225bc021822b12520574aa1804107fd08ae61e8b93124a001c371896d0c2a589c79780c112de08ac1418e4918fe) (ReplayFast.packedGroup 6 0x1cc44a6845308d238cc631402b8026386c4338daf0efe2d742cf8661121229bc0868ca50a220d3452f89bd00560fec8e9884903360f42086c54113d2130c7624081802600bc6798cc7295e03c4bc08c0e80cb0a2c96689e8806b004c0178007256a00d403280810d163f044ac8cf5185e1dfc0868a0f15820e44339812b199204ec0598051194e551c60890d918ca2e842a390e68277221c4528df1221a3192095c6810d0a329c60886091e3600dc93a88612222221c4528df103b2211c632410d92b2017c4968c7c8173229447088e30c020352040cb83006901960098035005e4ad4003896f01822e0c3458fc112b225b44b48cfb185e1864215822315662af46be8d33133a28249a88c7d00ca332405c8b2f010203d660880bd8436329a05cccf5008606ec6329285068e09446a48df103820d9414682e111262e2a040cc7d19ea010c6be81bb14b62b2c3398b6101ee30448f5968f01020d941b489f702760a4412580b9084e0c0c4de8a2681731bec1224081a21a534400e833901ee11bc47b834b0102168c9618d3903e201d4162841302de24ac8539801002e1c8c07a9062810302e437d927505b2020205cd0ed22b21ce40f8808105b2109c1b680c51d26190a040c3bb0fe22864b3f406580861a043428ca7182207cc01b8fd50df649d4961861b067e12fcb7f83e118c900d6009802f000e3124679941b1a021a2c7e08961006a0194009892d18f501960098821185a019451e90870722318c3398081198e443445280b901670a2c96680b28173004c0288ca521b257b2059c609029a0a2a040c0130d021a146528c0f1e3600dc42392751312218419f947680cb004c5ae8e1b1b5e28ec55490351dfa16cc20e8858806b004c680896112ca3f04345941b005e33cc62492b50086001c9e0803518f6019434c808115822c1415b8ed1014a143459782470cd20e0cabc8339208a39bcbcb8d868103004c01a80650d3231ec67c8d01278230b46798b5d256a189470d8daf159a28ec5548af31082212426c82e7068e0d2c631846f165e44340268c0f04363294040860929a25b6c26084c5003a3584180904b06420afc1d68a1d0cce03d428390ed11e2064c37d842f002e104a032c01318f633e46808c2d19e64ad466380b315820adc7688391295e11bc34280648167004c63d8b5d1c3636bc51d884905ce0d1c631846f07221a043428ca500cb211c6074035802633e468093c119e61dfc6168b5d256a010c1a48d5718c6019434c8035141e2b040dd82b721820e442868ecf0ebe0134607821b194a5b6c26c9603230a2acc55e813b2452282414a89bd206a019e513832e806b0d243bf80431c3636bc7f38a3b15522bcc77e8369098e212420e80b3006901960098cf91a0233cc6ab8c6327822d740218cc700ca2b0458282b7072252bc342864f181e2534229884680cb0d243bf8e1b1b5e18747f38a3b15e63bf430f8849083a00d620c9027130d00be0098007005e33acb0a895912da25a46768c8919d24aa40828033021a309464e895d043619cc3408c07197e014c3a18b16805f004c01785e3002600bc00389250d163f0445080351c3e29d44ac831b194a12846634035802600bc492868b1f82001c019816100a200d44ac8c4b185e329c0328c7d1cfa3324bba969f0d2e019c6084065802624944ac8b611f82125c34588c71042010cb4f821b0ce61a046088cc903e63b24bba8c65177a0c0403288f30f0a02e437d873921f902e64928cc904462d7c51a8d4d0f0628cc57d8a2f14b629b420f8b610eba02e481c893b09b21b6480a40b9926a21544298b511c4a1b24366845f0ba61cda032c22316be28d46a68783145e29b402f8a0f083e0d243ce879f13ee21542a58291060609245118a1912f602e41604035802600bc49280071892506c0098c2d0d163f046808033194a014401a977500ca31ec10d8c0f00cf3f54033406580261a64bba88a106925a7c34b8c0f03e63f547648bbd18c6024419c8065147a36bc77e8369082a031425d96050c8d0196bba8bbd01221a6445089071ffa091c07c80f3048205945ba859901be2d6c166883e806b004c6528e7d198d00be0098007006a30f45c9806526d250244548929298a02f403b8595005e36148d194ef00f203bc4b5805f00fa2a5403f40ef8026186cafb8ce10256303a05ec01300ca00d449494c5172603bc4b58cdd017a308a077c013006a01949b488a919c230b40779073194a045e349969e81df004c40b969e80cb004c01a8b9300ca25b44b480ef02ba49fca588781125231e402f8a3d022e5784651895d0d2e5dfc3398c0d1116331208bcb93125231e41a48c3d0086001c4068361022e2f946628c0d1da6318430d810305d636545f8415d999e0454082c80b11524aa41a088e91ee236b2077c01300ca25a44b680351726001c0778c2b2c0e315ca0140ef925203bc6468c67017a3062077c929187a4aa4019816112ba00a432a80e9983e31b466180bd96be370421540298086186c3408c1b194231a43c0802880cb004c01a95f700ca02f49b695df12ba19cc0748ca52efe1a5c663888b181d03a60098007101a0d8408b80e8817b004c61e8043000e24a4b2c880b199e0d14909864d0c360cdc52f95a3147a02f47238247155d02f64949213101634dc09e824712f101960098cf92bee)) (q (ReplayFast.packedGroup 6 0xac4928007005e2e4c01a87e3008633e4648802100521d0c34c8ddd125219a407c8c7b0a1a0d2420b8065147a2b044cb8a7718c6091c8868e190ed234aa032c6991c3636bc1b380c51b0e191c40c870909b2134419e8ba50a0a210442240298026331c1c886730d021a146528c0f0c122054025974d1b2e23a42d7833d11e100860098c91124a33e45ae877f0fc62e4c61e875d008630b401088f70c36188466384110e8624a43348c7b0a1a527c5818417078a2b045178849109636cc53689bf16a220942044021802630b46488b9300864b24002c92918f5000e009802b124a001c0178b93006a1f8c61e89470086000c06080211a6e0d0401487430d3224a466986691b3e14340028ac114ee36cc123888712ae2d5458f91710d1e00544418601022624049ed82ac800b1dfc3f180431c3637b46d7805f1d66406452f800525564acc634821d0c46136468d897b0c820eec36c8429127500a60108d37006a0e44339941103e60facbad9697163e16bc30081be8043249406080350fc6010c0108ac1072219cc01487430cd214346d9888712ae2d5458f80150c02426c790881b11d100a64928029125203a2014c92900860e443428c3d0c3624943bf87e30052019460b8bf92dfe270c1f08c4c80cb1dfc1a4841f13f22bc457d8bf312761b6401b40219c36017c51d8929182d000e009802b005e2e4c01a80031a6e32941c895470ce602046078cc703e65d6c3a1822b0ef5000e009802b124a33e424b88c7000e00bc5c980350fc6251c3ae8043185a506c0018a0f15820e44339897d16222c4c4d48a2b0042331c3a18ddd125219a407c8c7b0a1a40acaff8c63110e394a010c013092e231c3408685194a00846078303006e0b6493a4003802630b44928cf916ba125c46380350fc630f44a3875d0c4a386c6d78a3b10ce21044248fab194a1e0c1c895470d0225f40018cc716162c345878ddd125225ec1e8834d137a03e463d8175019602ea01ac013263a004c5508981006a34dcbad8c9f2c4e3adc6044035802624946778cf3184e10ac55e8a0926a224a463a402b80261a2c0098fc101e21fd409d8c4b16c204443bf87e301e2208401a83410056010c003819b147a0e44339812b19920194653954718221d2c7b081f31faa5d6c0568c65242610542298c7d1ca20e4c07c825325de059c062807506ce0b6451a8a2f1a9a29b44fb8d1b0c42286a0cdc05f18fa02b4608978119920194212413b92b200aa044c68101110446015802f054d03c6017800702761a6407886fb021b1ce40a690fd21da299c3b940f1800e04ec34c802f0056256467a87e319f6312c5b080c112de00d41a08043033628f456080f1194e551c608874b1ec207cc7ea975b015a319420a845318fa0474728839301f2094c9778167018a01d474481c305b226f437386e9083103c600980070d32193467d8c4b16c2030470f89e901e205bc4438c1109b213ec3e18bad11062acc55e82d905f62b2c5048111258a3594632810d0b060d1c5348f7907a1066e34c87e316c2010c70d8acd00be35e44338c7d042a08740568c112a8e329c70f8111110e31946b283470b0636bc8678f790f7105be3048e1f135a0e6209dc02f0056256467a803519920e44095c6850d0230440788ca6815b3d847ea92c28057004c01a802f000e31246798d010d163f0401580ad0d320194652812b15822b246d78a452a8e303c3a58f612eb6318c20a8453068e39441b380f9018a4bba095c013000e00bc05687f519e61dfc3f180430276227492480a50a1a09540958c628277004c00380ad00ca32940178cf30fc61dfc44d8c4902de004c34c877f16ba010c51e9547181e1d2c7b08fd52eb6318c20a92c308a60d1c7288c7b072603e412992ef018a0d9c5178a6d027627da0b7c013000e02b40328ca5005e33cc3f1877f113631245ae80431b5e2924aa38c0f0e963d847ea8c63082a4b0c1a3836518f6297c10e813b93223ce2095c6990cd20e0c745933c815b004c0178cf3198e02041c8402b80263f04345802f19e61f8c6808c49006a001c9e08cf900562b045628e1b16120e443398081198e04ac056830102763294aa38c0f0e965d6c6318453068e0954601413b9c3e503c0cd412b80261bec39c90ed21fa0a8a056c013159a292470d8d01278233cc3bf80430c4a02b46529547181e1d2c7b08fd52eb6318c20a92c308a60d1c63d894d080a1b0452f40ad802633e468093c119e61dfc02185411c3e27a40cd967d0bda44f4420812b25564b14418859f05b9020600986850d02303c0788ca48057004c67c802f1a024f047e0868b19e61dfc3f18c4916ba00d40218007056e029428680810c9a1a640a6816f027602b45838b05156e00ac43383910e62066c65295470a86303c3cd874b1ec23f54bad884918c610549618453068e22c463d419b8c1227a41cc8841145904ee34c8301070619a2056c0430fc60294123812b0a1a1a640b7813b147a02b20b7c0130fc6010c3908ca50c1227a41cc884109b24aac8a292c4815b004c32680430fc602943bf8b5d0b3e1984537810d194a551c2888c0f0e963d847ea975b18c6105496184531e9a07d463d89bd015a3a22086c54113d2043428e88411566161c7f4414d8d321d7a09dc013159a19340528247025600ac9628721108227a4652412b8026) (ReplayFast.packedGroup 6 0x78c40181f321fa033cb6596a720861cfc81d8537041a0f1a117c6fb100643f4067873f23a9011e0018507100601ac39c826d12b204ec01480e9008e063c1208a2f1a663ff4483840101f2091c016867124ba218c4bc853309aa3e2c11c822f002241ac36b42418006011c0c7806b01d2200c136813b08da100401683411ee200745de81eb02960f345da8215082a12ec02a8f0a808f200c2368739008a42044c4874f03d6048c7988046823f047c919824084db1ce437d90fd0d32361c13682410eee515c0f88bc88a0f200c3c4885b2ab229f481d4505868e34d2258c4b12ff5140e3048cd0804324ac01044eb805a1fbc0fd44c7aa8e03a2010c021030a000c2638cf5189631f408e8057197203c4ba48ca7101e107c25884e51992385467d86790f0e25744fb8e890fde28bc0698c2f1afe30441a082152291131e01084c709d602844ac811123c203a2275c4c70042061402b875d000625640d78167022204ec1b6802905820d24272825d03361e1c91489f5150e28bc568904912ba1fbc01689e9108221f441988310e020ae401b82c50b4e1bda272c80f0c12216c05c903103d61cfc19f906b0ef1131e02b8003030a12c426344df809e052c15782151d4d12c639c8ead09621c0443e44c780422564262c111098704ec259d74901d112c639c8ead20620cfc83540218042015a257c11101d2032c12e8ed7033512ae3f787ed1835124e06796a710223c52010c003030a008444284930943044424fc0e918de032a249c003030a00844428959090333d46538c6f199111d68218989097902e642d80b888d31e2457c904088cb1a745c0958088c71a643a1893121c2407c2ef900888c311ec3e488af1145116693a81f31faa4b0c03a8b7526be20f222bc46f03e63f541f095aa8027004c841445180263f6214fc013053d113e00987488897004c4164443802624ba21fc0130e3910ce009871e8863004c9c9442f80264ef2215c0131d0d0a66009829883cb004c0f2442980262782212c01317a5104600984108813004c5f74405802652ba15bc013056d07ee00981fa87ff004c440401f8026007a1fdc01325190fbe00997ba87a3004c90843cd80265182005c01300150f2e0098868878b004c7c743ad802655821ccc0130eb50e5600995be86db004c79443698026529a1b1c0132ca50d7e0098816869b004cb17434b802657da1a2c0132c050cde0098db0865f004ca03432180265212184c01315410c1e00995848607004c9c142e780265632170c0132bbd0b7600995d0858b004c9d342c180264d3a15fc01329890a9e0098ff88547004ca5d429580264c72146c01327c50a2e00994b084bb004c9e0425580265052129c0131da109260099388848b004ca0f422b80262c02111c0132895087600993a483eb004c9ac41c380264de20e0c01322f106ee0098e468367004c8b841af80262d720cdc01319f1063e0098c6282ef004c6484167802631220a5c013181d04ee0098cb68257004c67e4111802633ca086c01319c103c60098d0081d3004c65240cb8026331a04cc01308a10206009844a80cb004c2274035802633aa016c013185900a60098c7a8007004c0018ceb005a004c0018ceb156a000c014802f19ca001c01a802b00ca4ad469b95e680cb004c4928cbf00565dfc4ae8c9d063e3eac0f98fd51e361af44414035802600bc014892512de000c6728c4119d6010c003892918e6017c51e8ac100561d0c34c8ddd162e19a407c850d006a221c45787c3177a402469b92b4806b255c72984531ca2316a015c0132c2900a600980032739008637d86990219000e009802f00063fe4009800326d2004c3bf87e300422e4c0018007124a502449494c50052338467c8035141e2b041c886731d0e01e43498695175232948d180e5005630b48738df102ee22da01ac391002600840019409187a010c3bf8b93125253141a48a5f0c3653bc0148ce10fc6001c3398e870d26527c6528c2d0057026429740298026000c0108b931252531449287e3000e25ac0608cdd29e2107c1c88673005213645d28abd1a9a282457e83671276031418340298c82191c36c80c503850086009937b0007004c001936d0006001c017802b172600d43f180430042019401487430d323774334892901f214340408a3d158229dc6d98247110e25a41af895718c2114c728408180be25a463c402980ca00840158003000e00bc5c98035072225a46628ed30d0200a46514065802600840158003005e2e4c01a87e3124a24a4a5d896918ae30aa010c0130056000c003802f172600d43f18043000a00840328743124a1a646ee866927125eec2868f05294e136456086410c8e2e046d79275018a444c0a5814706760c241b3406580261f8c663977f194a0e443428c0f00533f2c5b2402180262e4c0028cfd0efe1f8c61e875d008630b4010861b198e10443a189250cd21434a4f8ac1294d00160098349000900860098043031e249467c4003800e00bc0158b93006a1f8c021892500060084060802901021d0c34c89290cd214340328ac11b66221c4b68957022a02ee4ed8601126102065c98c3d12521dfc3f18043072219cc4b68c83066a319c30d86850c1220541a4914717f6354c26c8f4e80cb017cbac4029924a25b4b378c1908562af450493511252319a010c0130006))) (q (q (ReplayFast.packedGroup 6 0xce40ac810f2f2d04760c2806b0022000c4428959022203dc160811d10b627a408f411d800603dc065872b110a0b04088811d023f3674016411d90c627a40108341258621f40f884bf09760f7c229822a81ef03f4407806d01ee047c0268331023a4b0c2569524823f01b434f8885101e18242be97db0a5210cc00e8339021d047678d81f329360e0a07bc06d0d3e221443183411c3e10cc0f89689021d01ae02b806b012600440c2800301ee33d40788c4b18fa047420f811f194e1fb4ba4954712ba32e460886730d023f5466487450232443422080cf0cde31940378539142e357cbd08fa1185d047e0788cf50126182444280fd197233243718679151e257460887ef0d56354c61740f781ee056a07ec1eb0c12025a07bc06b030a004400180fd01ee2564088813b096603dc4ac813b022207ac304880f012e032c08f86d9034a216c4f48164823f07ac30480970196044409d803722b21de408f81d910b63fc40b2c3ab005903de0f5875d0c4a22144ac811101d231bc06584110e8a232c3bb870d24ea0cfc6af80f7082a2cc433540f781d231bc065805102ea00b204bc7450d3e1dea035c06b01ee04440748c6f019608bc00181850022025c03580f702ce015c93a833f0e1a21f4074811102ca2044028802d042e105410681f321b212ec0c78495281a1ea47d04217902200b4312802901e205d61068349035e04b486c818f210e28f46d78a4920323bf41b38f39042e05d44c5910082cb49d419f870d10fa2ddc4758f9d0ec214e487040f7970601ac04b81850006256467a8c7d023a329c02f87ed147a25b44ae95472e92324c3398681182232e40f98cc924ea033c19f80f7102201446178ec9250a319407c8d4902ca114c31f94ff0f6903de93a846504662ddc4758f9d24a21d8450b866e80d7025c36c8011030a000c304880f110a01ac07b8167034a02e402b41a580520d2407880cb0e560b0409d8111023e066c3558787044103de5c1806b030a000c442880f012e1b64008895919ea31f408e8cc91972107c547867900ae30444ae8f1b0fde1adc9268c2e80d706140018885012e1b6400880f719ea312c63e8cb90c2a015c078841f110a32e440780b919f61e1c744922901a62bd4608893b1e362104035838281ef061400180970db200444ac81670052015c442813b0c2a0d24088880f0c1202e40cd8787219e48a45608a8701ee24543f795210c6600b426c80d31266052a07bc19b02223cbc45e814b0a1a03dc5ea8252812f025c0d2848103a3256425041a580ae026c0c280970022000c0e88cf501e22d8463e811d194e017c20f87ed147a2b044ae95472e9219cc6088cb920fa449c72c8fd51b0e14e42cc801d18ca124cb5380c5034a0c0461781fd19f635243c38e890e42117c43a41d1812e00440c2800312b2044401480e903a208beba4813a83a3044407486991b0e190483e9127142e14042cc81a503360744106d5470295074634c907d02223964249818f1aae00b20d2c85b114a20fc1669420812f015c04b8185000622144078011017200dc04d811fa8be047c078817f98fa30440aa8cb8823f517c0ef80fd069225640d781110196052c09d825d03361cac069878725da3a244fc92210a36107420d8aa3176626ba07ec9590051025e0c2800300ae01b634f860922b21dcc0f8838310fa01ae19c9030802324ac008404784ce560a010c86325863d82008c057008e004466480f1189631f402f8a95147a107c08e80030042200c0c2850719f601ac608868500da329c10d8c2f007e3194081854517e232e4123817f0e461cfc7e7850d078d01b666480f100be2a544ec841f16c218240f18cb91c2a034c8b08a8f00ba0d9c04b8e890b621b64517878d0f1e01b453680fd136101ae0238003030a00842838cfb002233240788c4b18fa017c51e841f023a2d8440187b7045e08e465c8e15194e1004617803f2eb631942298fd71332091c4bc82151afe28bc536922908061e343c782bb04b1004602380f1189631f402f8a3d083e04745b080030042200c3db818500d61ce4236811f194e013c6088697043630bc02b8863068200fc53a8f7104da319467d801d197207ac0698bb5145e29b410686710a6613540088453076207442018fd701561b5c15d82bd04b21b6430b9140802312ec0ed81a5002202641319600841b200c2368f71003a03e45ca824717e104a6378884d1275011e0ad8021030a011c02b411f8d42047a023c75d0006141c0238959035e032c014820d02760b0412080e90a2a052c10d802d007e063c122844902520b14111841d0836138c37b451592b2000c02385070052083409d824101d20b041b6810905b71004016413d9de637942718a4a821303a401483490006141c0cd80cb035e200c3c8827b007e3d840c78245082a266416d8a3d152a04f47fe9099048e04244bc82151dfa28bc53692290f1a134e3c78bae85b70d246d78a490c3a0d4477e8403131e0b6cbf142419006182471f8deb003a07ac39f87790e0241ac43e908c8473182478d80370e7e1c048358f8b200d0836065800310063f940f186fb01d21a04106814b043600b401f8d5f031e07c49979043148628840bf87230e7e3f3c7c5801d0a1a575a0bfc6fb1fca357c0f8904303c6357c4018f71003a05fc36b859b1b9a47e4269420d8df6) (ReplayFast.packedGroup 6 0xc01084690011008e3718ded06a2008c213893a8013077c00188030f6e1e444ac81af02ce032c160813b031e00b40cd8009080203a2004c72b068e150430486ab006e1b64110807b0f1a1e3c0578009152a29bc48284cd0a1a17442ba8aa309b248da084c8270d8d036e022803f0146004408480db00ad0426a2f817f28be484c4ac81b681b7000c0c2806b0a0e01149098011014600fc0ef880301b604240788c4b199232e46178c7d19f6107c33c86e300be419402e8a95019a100465386091e361c8c7b9850d0aea13646f29521150e2a443c68a5b14122ecc48541098212256407482db027504263048f1b0d5600dc39186d92426077c4ac81af02ce00a406582c1027600b4122818f03360edc03d8221147a2a54582878d0f1e241cb8983891585036e001818500d6141c02292130022028c01f81df1006057c7b0975b082a114c06d80f11896332465c93df18ca31f467d8ca70dc6017c51e8fd7048e25e410a8365145e28dc53692291ba6530415c813c81b7077c001815f0142256409d810902cd011602b803f0146000c035818503b6056c06d817508f207ac04980451006229c1378d7720762cfc02a810f11a21f52101c0e9005a086c0a541db8006061403580a3007e036c0ba81eb008a056c23484790126200c52391c725860cfc03a817d074209bc10788d124b5056e001806b02b600420bfc0f102fe312a0d3d45f03be06bc0b38029019604ec0cd802d0296088c1a4950d150e27dc20d8a5b0f1a1e3c3f889b482eb200c7c593052446489c358801d0a6217ac14d87730ef623840d6887c81b701140f983e1266a036c049846a81b7200c7c5801d0fae489c300826f0a622384a66887d01b6397207dc1e300a205d40f480fa82eb3f944018f8b0d4e477c0f7887d167e01d417988e2807f00fc02b40df9006078c35380cf16ee40ec75594cd11ca037c0f4849c807f01ac0018fe5014600440c2803f03d605d410181a7205a11cc961903e834f000c0c2801100d6028c01f81750406069c0f181da834f000c0c2801100d6028c01f820302ea078c13d9213000601ac28380a328221edc00881b712b22d846258cc9194e319467d8c1118fa069c30d810308ba017c20f8a3d152a26dc5f8913b04b21e3c6fd91d2840707ac04981e31fca200c02288a708d2110c13791c70242404c46889730fa905d6056815b8a0e110a07dc09103c6200c02880fb268a229a07dc6a710062cfc07d81d716e900fe0c2800300d63f940518803002202e40ad803f04064b0c090887d0e1a07c4a4d8175003a2374ae392b882f705ec4ac8167068e063a101c00300d6061400888030172110a0edd213282206dc4ac89d0836f03c4122817a807f000c03581e301460614008815b28223e2c7f28803007e0d046af88e90e1a07c4300801d0d6e043c133877724260f1c3ac864915c2114c0bd81a781e2312cae08b9918f905ee4ac80cb0296558c0c7415b9f16200c3ea815b0bd61ada0adc6a703e606fcac480fb0c021afca7f40a38146015a07dc80304061dda051c003030a004403581a503a208a407e80a301e2312c65c8ca70d1a30440aa8f2f18fa20048168c2e8147056c00181d101fa0694401846d01f611c481681a712b203a409d802d0146052a07dc00303a21d1407e81eb036e0694401850712b206bc01480e90276066c115887d032608a40a5817b048a063c07d80a3005903ee069868d0c2a0d2424b875d076a11243c6878f0c6618d44ae86d90a9a47e45cd87d701f6091c4c3890713de290c0f08b1c82f71d140f5804508f2048c6fc8f3102f6076a115c00303a203f440181a512b203a409d868d0c2a00a41a48507033606bc3db82290296034c1158a3d160a1004016803f2ebe0d04122818f110e39441c983b50892253407d82470f1a1e3c31986b909be096451782bb14da102a115c0d31b8636bc31a8dff1d4d08a6048880308da2ef20e8c1a5100611b400e95b32b9237ac7b88a3920250696401846d1fca06947c5801d210256f43eb83391ee243fc06783f10699069634c880303d61d143bb866b24ea080c0ea94fe82cb160436340ad910a02b41158051046501ae035805682b3320c6378c7e823b203c30486ab0a062f5402583e30bda5f6caf2807503de155a07bc4930e121c346af406b80d600440c28003023a33d462580f7199205648168c2f0fde0594bbf8ca682cb22148ee4159999233d40ac8c6f194d0566664861b01e2203c44280b9197233ec371878702b23044aa88f2f150e1fbc4fb8c2f068e218c1a08c65258611bcb9f4159910a32e466480210e2d03de08e8c4b19ea01ac0088185000603dc65387ed02b211cc10681a70e5e32e20acc11d19ea000c0c2801100d603dc65381592e9232e20acccf5194e312c34c8159056649d419f8165045104760ad811d034a0742119c1eb08ae3f547f0845884571a9c22b80ad03e63f5402892c308b2526c438833f1a1600720d2c11d00d600440c281a508e608340d38959042f052c2638110834f1d140f586a1023252743bb81db0c0e069c219420d8e8a07ac34c88cb0eee52548e341a5823a01ac0c2800312b20444074822f022203a4326875d08220acc0ac9275067e05941064175897e12ec23783f082cb07cca72949b097600741c1899e82b31a64159912720fa191400e84710a72)) (q (ReplayFast.packedGroup 6 0x1ae35380cf2ede3f547908e0503e602b4492888500d630f43c384ab163e12ec20a91cd00ea53fc17786cf12ae133c3b083290c8a5a9c12380c503fa0d9c51a8a2f158a34cc4fb87c71d5e186c31186210bae2d0462a8c6d12a63c02035ccef19863284ab7977e807f008c00188850eba0114008849700122e4c4928c3d007e504403589292426040463a8cc118ba327c604805f0c36040c4ec8a3d152a196c18785d52dea06644ae4101a426040430d8856820350448678a3d152a25743f68c9718a259cc5fe406b99de3284aa38c0a807f0d0440880cf043d008e022801100122e4c4928c3d00061e4403c803f03be008c065813b031e066c08683470db61c948ba814b00d6044445488031df224a491380290a1a5884be292f309b22a543d99599015e5d4c2a0807680d7032c392818f035e1e1c6ce8f0313a600b4202845310220d041f589e7064a3dac1a64023808a01e40048b93187a000c01188a91252489c2868eb100fa0afc5678f728047011401f8011004601e403540238006002461e892529c2008c09e8f950dc625ac518807d1a8900fe0228079001230f4001803f0196043439281010222078c03b807b01d104060048b930022063c1a38c3d008a032c30d89250336000c3c390cf1e0628f44ae84050f8239b4190403f808a01e40048003007e078c03b895d12d6308c4008c9a807f011401f804502020a9c0048c3d124a2e4c02294e100221e1c03c896b1d6228c403e8c05068e040c56e413d80f225ac1538eb1057e28c403e8c050f0e042630d8e848203000c03c8ccb00d725744b58297054d01160228009000601ac036810902021312084c00900064aa40e8410180120114035800300da041c080895d0956327c6588401184d01b661e860900da291c6c581f10865041e3a18b17009219cc3dd866901fa280206dccb318161a4406d4101801201ac3a18b170092011400889471726367c4948925187a000c40883411a6e07e402787bb04f20abc10a80db02025e3c63a41018f0e5d2c6bf8a2f12ba27dc3f696e081b731dc6598e631ced01ae02280110012251c5c98d9f124a30f400180db00d604ec0cd810d0222185436d86890f0e3674a908e6b005a1364ba4814b10220d041f587ad01d22c54437897481b7200c77c833300ee13b478c80a3a68a35b2035c009124a2e4c494804529c2004461e806b057e107c766878712d628c46568c050c2a5de2035c009124a2e4c494804529c200444a38d9f0006008c15f8ecd12d631646118e3500be2b0451e878712d6308c94887ef072e37443e3402390220d041f585fb0be621f40f696970eaa4e3c011404580d6000c0048e43008a04340748693014601dc8f08110814701ac022810d0006390c074869300f706e4016406b800600247218743034a1a6458b8669009240244578bcb224e2604386887d16a901264158d50808b000c0048e43008a200c2368f190ea65b0c00e4045800600247218011128e2e4c6cf8929124a01145c88022808b390c34e82bf00be28f456080450092257425582a6809350b47e495eb0f0e25ac5188c9b252249ac1cb850d01f2273a022c341163621f48e68f5480230114008800908f624944948b93187a000c02488a910063be49819701244e5e34ae3826f0e46123c2b58079202635ac0e681d3074e136426882bf1aee34540558b3f018a064c0d38e771ead01260048011008a11ec4948b930006012408882c11b3a00b41a083df096e12f40fa81ab1abd012661e892900921184035945f00f6027c0aa8cb11b3a307204fcc091b3a2fca03dcc7518d62fe41648c1680d7393c1f081f3032d012623d8929187a01e401f880f12ba25ac15382bf0fde32b4611815506823014b328b15091e393a022c011001211ec4928929172630f45d488ef00920afc0228349022204ec0cd814b021a1e1c1cd404988f623bc230874319ae03f42da4045813e0afc4b597c88023000c0048b93002201ac494804500520d2403d8461110a0124101407b987a032c30d8111124a066c3c389f91546297c54a8929005206bc03c810d081236744ae8725211e1b7c736802d0f7a052c6f1810080d7000c004847b1152200c77c930303c6590c91395c704de586a022c00300122e4c008804508c22214024805da82225742558c09193e086c613404988f61a9c7ea8f212e9d011600180091726004423d8925125230f403c803f12ba25ac1538eb1057e1fbc66e861b083e308c3c38e8906820f7c06284b7097a348c0fa81ab087d00fe03c802392ba25acb14401188f623bc72180211752004410b402195b2335a008c47b175223bc721896b064d00260218057008a0044051803f03be01ac001800901e2312c6648cb918ca19e4371802108ce3044aa88ca70206121c7978a910cb6277c2a48270804300246258011014600fc0ef804518ca32e466480db07ee000c03588030f6e06140108469185e33ec01187231e365fda011cc2f01e20d1c33c805d0dc62d840118a951fba3dcc20081070a1a329c304857509b23794a908a870f1e296c26586c680471b8c1a38a5d14be04240114009808a00fc051801100061e44004945f02f625644a58167019604ec0a5818f068e040c0698e691f5e19ec3708a951b8636bc11183cd08a21324144854d0091002606d80450022028c01f806b030a) (q (ReplayFast.packedGroup 6 0x32c30d8003005a00640c78ef1008324940cd40198046000c0168167215a001c176805d0196002408897b102961a146ce4003800e008c02e80cb025604443f480190082000c63780e90cee07ea00cc02300ba032c003812b02221fa40b3800907be00640f9814b079e543a02ec009000e0bb40118167025604443f480430e862494145805d0082063c4ae8673013200b43f582511e8d02660038023025604443f4805d00820024176895d0006059c040814b2a8e03a434886770275020600381f30d420204947405d80460444003800905da1d0c0b3812b0fd211ecaa1895702960f3c0018f2f0276377434c86690bda40245e3805d1421003e34f800f0cd1020600386770101008e004800705da25a41e282950132008c61587ef000e30341e780032a8e25746518ed326962f1c5088ddd00bb1c348894023800e0f144b48c0d079e000c1768c3d00ba008c49482a280470f3c0aa8cb52a8e008a04cc00712d20bb461e8295078a00240218099198a186c04d90ad18565ec46308347018e249444b40c784a2001c1e287ef12d233141768043147a2b042c4895d0ca250bc063409b800e0bb44b48099001207cc1f580190082000c07b82f507d6001c33b844e8033001c17683d108f624a472a933d09720cec14c85af003102660038295078a25a4176800900861a84aa187431252010463082a300be28f404c8c2b04a247cc2c44099800e002417695430082000c22d87430d4206fc2e0896907d6026404d844f05e9026633b86108033006404c408187d607cc04040f780ba33145b986811996328a04dc00700ba0fac0f981910103204c53886a280bb30349a58697004719dc651400993aa001e004800717260f2401180071726002402084612159008e64780070012010423d892917260ebc1e790ad06825d040fa834d002230144b5814a80230d045d48e4f0bf651dc24740078136061400483cf215a0f240038c1100120f3c85683c90022001e1a0800900825d6c7b081f3131238b43008811000e1a9cb44877d00c6239a008c9590295003e29285291312003a004c0430022002461e800300ba008c07b88a910063be491382470a1a03ec08080e90196186c040814b023a063c8c08320810300245c9801100ba008c07b810102ee24a40148417124a066c06581af00063be41238c3d0102037c09d818f085e06ec4cc84551479040600488a90006200c07d9227020202b408ec8a9199e5e341fa853b09163ffa080c0090006037c05640fb91521aec30482d3030e133a06fc8a9244e200c5a3978d0d76033e29d95cb13b5020600489290102249400180df019e0fb407d40f78046002402e80111726249461e800301ee05dc065819b000a044430d8787219e31bc4fb8a3d01d228bc3048885058204ec6ce802d2e9a16bc080814b03ca393424c832e8203221440786090d56012c52887732fb607bc21940f7804600440048b93187a040407b945f1252054a07bc023002203dc004892900ba1aac304811d0202008c004801102b2354c3a392c6823b0404011805d0022000c0ac811d01ed05664b683092cf6367460c410180ba000c4428023002203de4b681590611036e4b68334819f033c24982d724e9008e004805d00222e4c001892901b605dc0028029082e008c45488031df211b447d8247071a23b441581d50376052c6ee8a3d2a9a04ea011c0091726004406d817700ba24a40148417000a24940cd8743187a000c088878701ee04ec30a92291d125d2451780d301d20d940a5880f1d5a294410a801303de008a07bc0db0222002402e8929005224940cd87430022000c4428ddd0d32118c33480e901f2063c963850d0fda40ac80480f70059036e004805d125200445c98c3d0006036c45488031df211b447d838d03aa20ac6ee81c502a5036e004805d12521d0c0088b93187a036c08092c702b6054c45f87ba82b700243a18003110a5b12080c00912521d0c5c98c3d020204f40a9c96d1902319c0aa8bfa827b19cc3dd910d0ed104060048003110a118a06dc00900ba0044aa180ad92da045202ec011191d011636e8cac807f203c34d8a1109fe2f1c0d8857f0c0a10fa011c87d1f1201d2008c045002200245c98c3d0006008c01f80cb031e186c056811111523be40829227048e062c28688712ea601740a583210d0a5672056cc3d0c360014492819b219e28f463780e91a6e01ac0168505029500fe011804500220024001803f1152200c77c810517c64aa443e887103e25d4c02e83f12d2e16bc00e92c10c02400c38692b880bb22a491392a91006033c02a92ad01b500fe0118045002200245c98925187a00fc02e80ad28be04046608cb118ba302461386e3068e034c0818f2f02a609fc1448de08203517c0ef81010f0e04f40ad83471b3a027c50f8c1d01a6374c3718ef282b7314c5fb82c9182904f66ce8c1e820332cc60582c9185102b605689811962309c7f580db83e6182435580372ede018c52a84ba815b01ac05080ac80d707cc30486ab006e3c6cbb780630e8e16bc58f8bd080bb00fc0118045002200245c98925187a000c4088d371252028402e80db02025e3cba5405d86825d6c1f58e57163e260201fc023008a000c442803f00d60172056c4ab12b901ae01f802300062214022801100122e4c056921300d641a464f81b9184d) (ReplayFast.packedGroup 6 0x33240b38c1081eb000c4ac8c7d19ea006432f8c2f0fde03d465c817f030a45ec6178cb92ff6000c2b280b903ee36720bfc00302fe256407a8cb919ea006432f8c2f0fde0614058917a81eb000c4ac80190cbe30bc0c28885113e03d20bfc2ed0006256467a80190cbe30bc3f7817f19720614258917a82d7000c0f983e70d4205aa0bfc1ab030905660d2815902fd06e60018ebf1f7d06d69b886d680e3000c038806f03e210f46dc403b80061dac1ec8fa30b9616442f389890d6e024401d94bc8363000c3b583d90cbe203c0cb804d036201c421e9173104613cc4c485230af106c6001865f032e0134407876b10fa2f9c49c903109fa0ce42bc90ab281d035600183d90ed63f4443e8be70a021c24afd86490b96022c2c587b513120dd425c84b703d603520d5c0030df61fd40d8887d02a657ec11a85011ade35d496e833f05fe0b0c0d58601003a1cfc91641aba2220a3c3b94153836206ac43e81b50006140427c87a902a506d600186fb0f6a19245e7808b0c0e163c89941b180061bec0f8843d01da06d432487a3055106ae001887d1f7d069e00183d900e207c43808823208626220d2c0030ed60f647e886fb10fa2f9c28095fb0b96402c324419980060f64a9882e310fa2f9c3d684f72d29065e00183d9101e343a0bfc00307b23f4443e8be70a021c0c9a9948a82f712ac64f8801184d059e00192e10aee20da05cc80f01fa02e2058c0030cbe0f643b5825b17c202c45e08d630246110c42d80b9114a1ea447382cb01a9057e00183d900de10f41c295330bb5056e00186991186173c0398be7087608f443e833f2f420bfc83f93e5129e2f3c1c1863f224e352c3bb41598006197c09883d91fa221f45f385010e061924afd8a5682ab000c63a87ef0fd2305c32f8c7882a7022c9f2413180060f9c34e97d68033015c098803502221f8c00c81fb000604c401a81110fc60064065818505da227ca87814a826325646768cf50fc60064664813123b905361dd86f3199904c600182ed030a25646768cf50fc60064664889f2a1e304208ec0030d4a128a080c6a51165006600c810100ae04740888035027604a600183912e921a4407480a90295047602b81010032256467a8cb919da000c1c897490d22329c0548c108203000c00c81850202044401a813b0fc6015c17683d904b65e640a540b38006001c1ec825b029600d4088877f01e206bc3ae80b301d20e5418382e50fea097415b819b014a144442481ff171e27ec54091fd044d040602b80030032061407f83d905da256412d838e81ff341c95a96271eb603f457340f780061dac1ec849b1082089406040b380061a7c886826b0ebd020684483ba8033000c0c28081256a0064088802901e200d4016877f01ee063c8438d5712c229040cd812b00ae2b1444f8df10722052c4438697016603a207bc05701a60bb200cc00301024ad40c286991186010c02b82ed12da25644b48019113e33d45b08c7d19da30bc608877f01a631941a782510722086c653817905b2019c5d08df101ee175c5598abd1a6627dc4ce8397026e03fa033c2510efe2b045648a5f133a29141cb813705260a4410c89bd1a920c1403340f78006319467a8ced0efe227c0268c2f0d322e846f8850d110e5b6c05984d91759034e001869911864434069898908ee1d0489393c92f2a1c24118939481a7000c3b583d90d32230c3cb882300e60054bca904b0705020600181850d32230c066808100ae0bb41f2889f0682031c86182ad06460e341c180fd1b765bb2066c003046e08b493a873c818f000c1a0889f07ca1a64a4b8adb1c62181c384801511ea07ac89388e7227a0ab204dcfed19e902060c2805700bb000c34c910d1eb6023c1c1801d0e1217e43b940198d321bec320873905da449c0a690ed142d001e1ac8003800e000cbd4400f8e86003a004c2c70825000e001801906ae0c2c003805d0256020404d82c1001200be01687ff12b90026040805d01360b040658019187a04ec30a800702560d5c004800312520a8c1a4802f00865cd4403818f12ba1ff4074815f0296034c0818b711a66016c19080c70cb5026e02e809a8103001c02e812b00320024001802f03c603a401187fd00bf5dfc065405d80320d5c0048929000e0a8c1a48925051630f4021896900be107c5ac8a950102331430d805d196a2dcc371815512ba39dc60687e1019a04045368a5b13ee1e343c7811d2f623184b898baf107203da08ec003001200644928929000e0a8c1ab841f12d20204662805d196a2dcc61e86e300be25743f0810102aa303473b861b152a2d64145802f00865cd40af8c6119465c4c07b80851be604a2080c007150e2bd46f2893b09b20b7207bc0cd0c36017c54a841f06922b2c53689f70f1a1e3c5258baf109e0ae42ec85851069017600c8c3d12d2001c0408cc50c360024001892905460d5c02f8a95147a00bc02181e319461a044ae8f8111765cd42d78c6100ba30340818f2d17e2031e286824715d5020600c8009000624a400382a306ae25a40178c3d0e8634b40118ca3196a0644200815518560204606409b8006002400c800701331d0c6968023027603a4098812a80bb56244808b4480471d0c34c97750cd25bbc00e851f2709006600382ec800b07240924003800e008c0b3811102560bb40028c3d00ba))))) (q (q (q (ReplayFast.packedGroup 6 0x2b40a5811f005a04f403680e90d2e3672036c0ad110a01b40e2d45f1b3904f601687ef015a052ca8780cb01ea041c6ce411f80060444056814b0cbe34dcaf380db9d6e03a2056c003026e227c02484ea80cf0084088801900ce02b407440bb800624940cd8787187a2fb47098ba9048e03e406584052e6502b6086869323c1019e001811100ce10ac056865f023d02b6088806708560e4401a4067800600f4054802d17521fbc1af895c807f040c65d4021804200fc05d803f00ce027c05640bb9e8a1fbc4b68c188043036c01080bb1c2d027e408809e817700fc06d8021191e019c4429716813f2fac00140218006036c01f80670032027c3a1814301761a64334802111864b1c43e90750b9d02ee00c803f01b604f404f4021817600820a1c743038a22fa06dc03f0286073406d895c839b027c0a1803f003206fc4ae94fb0d1a25b463f41ada5ea000a0aac00307ba30f414f84848287000c01f80670032203c760809f110a050c4ae896d2cf5050e3558609187a1d0ca848a51120606b4219414180061aac304880f07ba0e9452395711c0646545bf83fb0ef9027e647803f8006019c00c8925187a010c24b865f007e1f840aa817b00d607343ae83b3110a182403681df28be027c0e88c27130231746588cc1069e1b8c08181d313b228f454a830f072e41e42ea8571050a27c40a0814301a207820e9c003187a221403681df1b8618c426c8a472ae21eb496e807514aa3d9a0e8c1df0fc2010c3f78c29182a307460f8787069e1b8ca90810309b21ec417541cd807e07343f782a6839b000c033865f151101ae5bd8002807f000c033865f003200fc613806b181207340e8821b193d07460358885196201b49eb895c839b00fc153406b80060f9c15381f313025a5c25e88230b5e133c52a96cd11aa1eb201fc06b039a385c00c803f00ce056c083895c839b006401f806b00ce22140369716807f01ac0e6803f0539073603580979722257201fc00300ce197c0268019187a00fc90b895c80d7000c00c8097113e01ac0248926812f000c1f380670032025c054819d261a5f5a0ced38f12b9025e0018ba9032e3a444ae406780ce025c55a87e30611025e00c8067191e025c0ce9717027b04f445f81c98f76257209ec743027a25720e2c7690d3e44320cec0970032019c647895d12da3224640967b1e4e550c63f8743258e1d0c4928c3d0c123ab4528801316a607a4155413f80864d240ce40978032019c647813f038a25744b68bfb1832086c3428096838b019c64781b1015906fe00181b10d4e1d0c8a98669258e285a0a8c0030c1203ac021929f2dbe20640a89299273d06c600180eb2e0a467c17c9312827f00640338c8f018e25744b68bfb0d0a1a5c04bcc8318fe1d0c6ee87690c12072404b40fd9bda386c49280c101fa08546bc8ab481fb000c33f83db28ce0dec20a821d01da37f449d80750db257a47bd87790bd2099446984ce818f071c00140678032019c95a96271a6e0a9c03392b50032589c69b87e30505019e0018067003224940608c3d0086031c63a8ce519de32c415383b318ba0d3c7d88c9f12ba02a407e840c818f019c00c80c712ba041ca2f806b014103f600187430766182434f80fd1b1649f466b84a92e85012600183e703e65a5c024413780060d041f281f32eb620ec4c640c78006019c00c895d00f24e3c90b81230151019e00c8067018e4ad4b138d37054d031e001801900ce33940638c27054e227c07a840d2d3d03d634c81b080cf000c00c892512de030461e804301ea4ad44ae867300ce227c1d9804d0362504418f81bf25f20d3c09b813f09b24aac8a38ab30c3634cc780413f8006230c0bc843b1f560bec304813f08fa16bc9ed8376827f000c461817908763eac17b81c5097504de001889f07664be41a78673118650440bc843b05b23eac17b804d092e24944638c3d0086114c25d81c509b24aac8a38ab3157a186c3118621159634cc4ce8b41183e330c60092c5027e094409b8bf0838b1824320857f0ec623344ab41bf97f21a1463641b18006230c1d9889f0e863774bca843b067e4c946428cd724fa04949ed8b1880cf03d495a895d12d6125c00c892512de03044638c3d008600ac6388b49184601e4091929118b20d3c0d5804d180a2e440338ab31afa34cc3e38da917e1019e3398043255641b426c80670c822e043e38b8d087d06ae00183e70015048e001847b17da384c1d18123179644f20acc423127505463a1869911f626b433440f592d6006406396270fc634dc66c40c78032257400183e50ce603d444f8d371186504402780cd018e1d0c4aa93fb06ed03d6001867306820f9403c800b011e2e4400a88152aed02e600183e508765102058c0031c2611ec1d98bc31c62004404781510029006602b82ed000603d407880290222006432f802d0fde06ac09d81850162063c6ab819b2e92257407480b9058102c607a8159003206ac0c280b1036212820d5c00301ea006432f802d02b204440c2815b110a227c06a80cb01d2052c0c781a58c360efa0acc2ed000603d407880290222006432f802d02b204ec0c281a5031e355c0cd84e50965069600c80f5005205640c2813b022206c425941598006044432f802d01e205640c78d570fea066a07ac0f505d905fe00186e3239203148e58ef30d22) (ReplayFast.packedGroup 6 0x1d846a085330cd103ce001818711421a64bba8d870c8242fc41f831d225a1f7c07990f9011616fc3d382cc8327034c0c2418790160d0418d846d061a16dc305416d91425d7a064c00311420234baf40af92b20ac465c407d80fa49fc001807d0a82001402180af187a05b40f188051526061c0548925014e4a04151896905162d6465a8c0d18c25ca430a86e3069e33140818193037e24ec59d8afb15ea032409989f9209a29b483c85d509a506fe0018103069e1b8c30a8791082a108c21081d1150e472c31880c509b21e8c1ff92790b46143420c82eb14ca40ca0c9c6e30c2a0b74427884d09b218c4a908a870f1e209c3c68a5b16a24b7a0c3c00307b211ec5f6930b232e4bec940849b1efd05b600180af187a01f40028043030e02a40b688b5054624944b4828b018233a465a8c610f021854371834f143e08444fb8dd318562bd48e583e52f1624ea0b6c003000a01f4057818701524a044b4836119d23b4c63089d700e608440b64187800643240c381bf00063d2c0c3804d17da09bc1ec930b1c2630f47d389252a263c74930809303ae0b7c2d04187827a2752057c2ed00fb000c002880900fa18240578193124a22a435d80fb030e143c01288e91e9608042d784cf05ee23c424681cb16a63d8a0c9c0af00ad05d6ab8800281b3000c13483db1a1102be03e8609000a02bc454835c815f000c03e800500661824404804301b202a445a81a112b22d8463e8cc91c2a304465c8c65069e05d46768a930a0e55c4523804d19f601d427781930392057c37180af150e2a2c0e88afb127502be3718103069e15048e5863101921364325850d0cb60bac54a8a9d0f1a1e3c0578a4513061ca45c3917e83a31084081834f1a66016c52d917f061e5bd41fc8bab25bd057e00188092ae2291c03a870102bd07260018841126a0a94772903b09b208d4a9080ab0f1a3fd20bac003069e111467d82110f0230bc48683e51c3e0d0422991e71f15057e00188092ae2291c03a81f1034200cc0af90431f16007419c827682bf07ac39f8f628213000c70f90671b2500ce0018033011a27a206cc07d000a2f9470482870066517c11f807f80062f94019828707b238240ba8a4717b501f6647800301b206144928c3d128e150400280a9066601e40848e1512d60afc5188eb100fa33746568c0500fe3a143718a950f0202ba084c003000a0614199807901b202a44928c3d03c625ac01582bf1462337460287811d6201f408440d9800a06144048c8f0043000c45483d91c26394c98581d7073e4ee200cc00308da34ea002c00502be0064065802101b1036e001811117da249406d40d982961a1406c4019800a057c0a58021003203a434b80d982565c6c0884019800a057c0a58021025600a406c8019039225dc0bb41c9825604443f4804303925e6409d41c9800624943a1869f022237743a8866901f20a3428689d712ae0da403993ff1592023c1358a45005a063c1288bf082bf036400c8021000a0444bd4813d12fe127a002c02124fe25a40018021000a057c0e48cf1269625743f087ef062630aa0e4c9690032008406c813d000a33c465a97491945057e010927f0042341c002815f0392057c010800501b2006461e81c512d233a46788c79196a318465181910dc6073630a834f190d071600181f307ce11ec18b8e5482bf036400c813d12d20084683800502bd06fe4b4815fa696257209ec003015200f40854005804249fc00180d90042001414a89691f6604f40a88ca31d6e303209ec003004225a400282951f66036400c80430cee02b4352892518563034145815f18c204f4128950f1482331456287431c1619a20afc00302be2f9c0398178827b33c463c8c61181a30ac1a782511a6a2fc4a298cc4800b000c00c80d90042010c683813d052a0a8c4b48c61000a02a4352895d1da61d0c6ee8925118619a4bca80f919ee1434039902b02db023c615415180061a9c07583e703e605b40e38050800b000c61e8ce919e231e46308ca3069e0e1c66286991bba4a3cb7781ab000a541c6a0413d8006341c1ec847b1fa20c5cba784b7087625a460681791d6e328a06dc24707de0d8a06cc02113a902b600180eb0d5242ca036c00307ce03ac1bd823d1fa2528c7df8501080d019e5f68e13000603ac71e93cc80430064010811100ce01b4056802d01b6052c06c811f005a050c44281c481b3008406d814b015a00b403680670032036408fc21b01d103660a580430286032c34280d881b70084056802d003201b40338111124a066c3c38c3d01b6047c074813d060606fc6ce868d027504f600195431d22367208fc177005222140a0813b031e18541dc40db80420444056802d0fde01b40338177003224940cd8787005230f406d818f05ce0ee452086150c362b1409d80cb02a206fa06dc0350362550c1608390815b01b4010806702ee044400c892503361e1c01480ad0296036c04f818f085e0d3c08f8cdf01d1047e0a58c3d02865e4c06540db829600d43f1811f0286036a08fc0350fc6052ca8780ca815b000c0108111015a3b0469284c2815b01b40338021022200640148c3d006a02b40c7834f009603a41c380cb037e08ba025c00307d2182440a86ab17aa012cba6857f09a257a42d788f128c902b600181b1173e130a036cc8f00cf0084088801900ce)) (q (ReplayFast.packedGroup 6 0x3ee0218dc3159a486c52f883309c20d541a982b912f6053201cc0030fc61dfc00283af01de0d0424d876b00861bec4598039011e11d43b38ca70a2e03ec5598d7d0f86221c47385c70b7a06d432440fb800a0ebc3f192ab1af2136410a8649055a4dc413290510dad017e0d3805e81df000c1a081f3131a11d437e92dc8147001405180ef01eb2564bf840ef81460614002816701c7256406ccc2f07ae3042051c185000a0ebc05180af017d033e62983c317fd02be00186a103e65d6c4c680af03b2125496e86071e22446a05fc959239d02be00190111319028e001865f0682061400283af01a6059c07b849b01fe3d6c57387bb12b233d46768cb92a223044653877f0f362aec6e980870c2a02663718e48810f000c7ad80210706059c06981a701321b6437e8087209d026600181a7068211d402f858d0dae02fc907807ba3921294196405f8da2000a01fcbf90786313201cc003011e1c0c1a0881509f61924320803906ea0dc4156856704c2022c2c784d68073000c047870309f6192470e858f1eb6135c2918f35131212d400e402f98460f0462c402598b20f0c602402398460f5c60240218006561c79a4005800a008c02f803901960084bd489d5004a03a4340831902550096001812b027a052c3428025152600ba012c2e112b90086001805f187a008c01c80cb0c3600140148043115200840748681004a323c0578ef91006489c123850d007e063c0dd8a4314423dcc796872302964b1c4ab95e30a6e006c80b403f9152333cbc6853b09160e747ff402581d201dc03d4021924a30f430d8043004205dc64780fb0d7608041a580d9029600fc0c740218006202445480430042063c054814b0d0a026495480251e7e4ab452a40998296040c4928c3d021a03bc86d8ef9153a091c5228bf08073001402f802300725ea404c89d480a7000c40383128073000c02f8005004622a419980e9019e323c0ae88fb00723be44018053244e0c8cb78818d014500e601a87f712ba1a3401c813a819f008c002805f066603a403b8123005a03d403e810d022e00d202fc023000a0bb402b80cf01c6054c074816d005a200402f4153819603a4057c681015d0456001889f03e604ec0b180c50731038e0018023019e032c0c280f100ae0bb4014800500660b04071816d040e01fc016814b02be183c0c740e38006008c06782ed00ae0614002803306da0b0406580f10052038c0c7824501520d3c0a581b7121a1fd41a540e3806a00cc1608be52d3e00b2067c023030a015c1768005019e0684074816d005a2004048895c819f06840748091015f2a9401a409180061a3434b813b113e052a03ec003100605b40a9818b20f608d443e886f17ad014e00188a910065bc491396750476596445d887d00aa038c99d4039800622a433986970d2610940a5810d253e014c47d97750e120244b0240238006001403e80230072015c93f8c8f12da200c4549227022a14240ae80cf2f19025e0018673118601e201cc003004601f40028097033a02bc1768969187a06ac65a81bf0392105459d80c500720c420e4c00303562d9c18841bf80062104b3a831083571eec4bf80a0833b000c04b802300fa0014b858f81015e0664053895c8333000c1f386a72fad041e00186490c8a1ea46ba40af93aa025e001802300fa0014401816d015e025c83d8153018725646178801194d025e001800500fa008c04b880302ea3f9406192dd00ea03b43d18153088502be0018005004605b403e8803020e41ec0578153800605b44018ef90042054a0c8c1d71e69060e00183d902da01444018199041611b4356416d8006200c189410780060014011880302ea01f4b858fe500a201d4083895c82a709cc0488f19190a37aa083c0030ce60b8c05340c380063f9496e880302ea01d407687a32e16054c383864906f2191427c83e703061acc061846d0cca34ea04bc80302ea1e2476a84468047008c93f816d004601f404b8161191e25b4083895c82bb22a4109410798fe0cd434b874317f6421408a40c992da31fc6448c812f0e313a04bc00502da008c647896d02b9008e0b680c900fa001401181072bc2025c0ce896903222daa0cecc3d2bc203040218913024b25a41458ca319d232d4bc38c60820f008c0b6807d000a01dc0b0819d01e6257207ac00325520ecc454874311f6012458b8e29003a049429a90170fbd03ce08380a0812f01f4a6b895c80ef041403b402380fa025caf0802313aa054470b402380fa025c0b680050046275204bc16d00fa00140d48161012e03cc4ae409780fa00140b681a902c203d40d5809682b31ba40ac41a9800602341ad416d82da0bb20c9c00307b20ea4196867108f238aa0b6c16d00ad05ce63f87f7191105b603e816d12b205ca0c3d511175905b6001807d02da000c002880b068202340c288eb29860812079c00300f2227ca0840c98192249402b40c987a201f400280f30192028412681a8813b32e4a88809d199103260018005124a01f4064816d830a256444f89d081e70014492807d01e605b4057800316b622844058f7108da3b74b78801d22425c820b6c0f3000a249403e816d015d0116371804481e7000c49280f316b621840768819030903ce002807d124a064c0c2800301e6061c38492dc830f000c450869901e649d419f91110e36) (q (ReplayFast.packedGroup 6 0xd4c341406180060db4065813b0682126c3b5814b01d21a5c088865f006a1dfc3f181af0086069c030819b04ba12bc03492e727a62b04425872306aa0d4c6e18fa30db23332030c8a52acd0086001865f022203c4074803b02760e541a0849b0ed61d7401a877f029600a40d788c71eb60e0c01085cd00c6185403d819b04ba0164425884900c236cc74e8511048e0ab410a83071df62acc372808080c318543bf8ac1158e370c52f8da507320d541a980d100c101ee45288e710822d6caaa8e4880c7000c08880f1007604ec32f8035029600a446380870fea2a1c546819b1afa353432980b3174900ee001834109361dac069808f019600ec73a819b114a217c473403b8006023c38488b301a60d0424d84750ece00ec774801d0b1a1b5c9b8807a8077049c741926128ae16e436b4031800600040888005006e052c1eb802d0cbe00d43bf87e30786063c1a080f1005206bc1d78043030a126c4f48e1f1082221c452819b007604ec348806301960db401880698efe0244399873500d22b046d980a5048e0ab410a90611af20d541a98ab3159605a2034ce1b1a9e01a2048c77f1dd6146c28c8069152a2b045828659014a376c4a640699c362b3452f879b10620d541a982d480c73d6c573403b8202000a01bc003000203c40148111000a0ebc021803701d21fb401d818f07820d3c016865f006a1dfc0c2889f012202bc065836d080a3c0c4a493d28077000c0008111000a0ebc014803701d21fb40788043030a227c0f9876b02ce00e4048813b266a032c1b68405011239d43958a951532066c70d8dc30ca62b142d6965d00c600b4034971900e22f9c03980a3215657ec01d82cf15ae235412140a38006136427b8635018a397498794cc8077000cafd803a80d303a4088830704fa0cda031c003000e03a408881af04f6197c01a83950efe05c43414037800604b40788111035e010c054803d032e0e0401680350efe061444f81f30aca3c6c01b80390276032c160836d0e461b642448013152a2b046cc80b51dde34f407c8b971cba06f40628fdf0d91004e00380431b86297452f8ef3222a0d541a980d68003001400080f50002001400980e28037000c3b586a5003649d4384843b10464e548e48989046218fcaca808a8037000c876811d00363c2457492dd27364722009c003030a1dac0558001014600141d78043025a227c0f981df266a004c0bd80a100c601c443e8be700e6168c4ac8cf516c231f46178cc9194e32e437180690b8a19f4afd87b5059e0854077832b11aa2b5c67d878701fe05fc20a83751cba03e407b94a1109e0ae451082e881ff2a1c6e1838b13ed03de3c38517008603e4a6694a122de0bac2608a95049e092c1aa8bdf0b4903be001889f197207cc3b5849b29ca239c1ba8887114a397467d80f91dae3b2ca5040698a2e1de439194812f8a2a5426c8a5d02ca172a031c0a102f6206c4ac8cf5199233b46538cb9013a068c6e1838a8027000c05580a3030a227c0ef81f3000200141d7804314a201ac01b8723256a1b644ac8cf516c231f46178cc919da32e43bf86790912004c03185a3017e108c21081cf07762a5484480b5156601a205fc6790efe010c49d8b3b15f62bd455b813314b65f9c83692ab016a2e9a031c00303e64b7421980e71cba0dfc07c82151fba47fc3ce4013800600141d780630cf2227c01b80130db207cc52887230d5601ac3b580431082007c42a8853017e073c99f85bb152a3bb485780f90a1a15d446a883f1daa0ea2031c03703e6294499a849b29ca00740319476817f000c44f80130ae502ae000800501ea00040c28005075e038c01cc0030ed607cc99a80390ef21bf483592dd067e082201cc73b087100060028001017e000c01c80010cbe028c054895919ea31f46328cc919da329c04cc34f070d00e60008005007202fa02fcc090786317201cc0030002028c0c28005075e02a444f975b131a028421e92dd0dfa181c7d187230e7e12549cf8b5b12b233d463e8c651992329c70a882919f50006001865f0682028c0c28005075e010c07b849b0072017c4ac8cf516c231f46648ced18221dfc30d87e30d0a000465c86e31c92329c70f89e9110e229467d81b301323c4c2d180fb152a2b04b7a87c30f8a091c156821520c21e741aa8353156626cc56582bb1065026606291a529f2472c59d80ab150e108c5bc4001800630443428cf50cbe33b43f1861b0efe2d843b5875d118e0ebc4598fd1011e1a942d18ca70a2e0004a478e0123064f4c56384dd0e520d541a98da51442260c4a18a83026a17d42aa4001800633d428b8c110d0a197c67687e30c360d043ae88c7075e010c44388e716b633ec4498895000229cc54a96f5033e250a000c5170d0a1f8c3bf80431c36297c3ce8ae306a608540008f430559017e00180390cbe06141a080f7014600f444f80a103be256467a8ced194e026465c40398006197c0c2834101ee028c00283af01de256467a8cc919da30443bf87e30d0a00e470a8cb900be329ca888ea5243604bc54a94a080bf000c00283af030a27a402f8f7720d5017e0018185014625641a08005075e126c70f88a519f6221c4f4865f01ee33d46648ced007232e470a80ef18221a143f1877f18fa2d84021847500be168c2e385bd01f62b040b787c50ece091c36b8e831bad) (ReplayFast.packedGroup 6 0xc0008c3d03be2fb40228007000a0ebc42882bf272a0ddc153896b01c200ac75885a3082a02fc65640118006001c000800b01520544003800100160014007c96b005d002e0338002800f000c0028007001e01c4005865f0029002e0028007001e01c400a8001002200140078007031230f4038800b019e1b8c30a8925020a34dc07980c100be39240408bfc80230014007800700e225ac012400f8006002c0038001008600f40078011007e0074014812b031e0d3c4ea897f00a6000c61e813b0c2a00f4088840523de010200ec01100a6000c0058001187a003c01e8007002200fc00e897f03be06ac3ae812d04f6010c14a82a312d232d46308ca3198a1b8c1a78517008e29cc54a8ac12e26144c2d580e5124a0a2a023c0030476225c0238e5a807f000c11d803d0fc2586468c87af00aa35b41e585c70e0a4b7403a95b3067611fc377401d801e2752008c003001e00f40058007000230f402195e1002200a401a813b031e0e5430a834f124a09241a591468023000c01e800f2bc2002c0038001187a010c4928249024a0a8a007c003007a002c0038001187a010c03b81370cbe4e3c0078029006a04ec088818f01d204341a785c8801f4e3c0008c3d057e0114153896b005628c465681cd1935002e0018007000a002c692865f0039002e0038001000a002c0d4801d0002002c0d480108017001c002800f00160076038801592d246ca008c0c713a9003e0038001000a0ebc005805f00e200fc0c4800f12d6009469b804f01720044041800324ea3f4404780cd2f2a13d412f85ae8023000461e800507860d3c5fe83871801003e0018005000e01c400083af1fa2023c039896b004a1a643a197948017000c0038001187a00141d7803d0016003c01480350222032c0c7809901d1003e0018005075e000400580c7007a001c61e82a712d628c415f802b1d62026464d400b8016000a003c003000200141d78e1300220054aad8003002a00040088bc3122630f400283af000e517c00781af005200d409d812b02221dfc1e8828b01b609241f7844d1581003e0018015000230f400381df0022517c4898bc31a0e2fb412394f708f6010c14a82a312d20f4414c828b16b233a465a8c0d049225bc44393970dc62b0437684e901f5001e00380030002244c0088bc3002a00141d7847b137653dc7098c3d008602dc4928fe30ce600740d78029006a04ec088819b07de0164074800f13a900760038003000253dc7098005075e11ec4dd8fe30ce6249405b891300222f0c00a8c3d0086275434f88a3110e0a54151896905162d646748cb500b2328a00ac003000200445e18005075e11ec4dd891317da384c7e8808f003a511c53c8beb002a022c31d82a10c7a1acc24d9260803b000c0478073000a0ebc7e8800100222f0c5f682471c2603e44898c3d1a0e007402e803502960444065877f0d0a186c8b7840502f2275202ec003003a000448980111786341c0478073000a0ebc7e88bed048e384c07c8c3d052a24644b489d507a233140bc896f0c364dcc8b7401d800600040088bc300ba2752008c003000200141d7847b1376384ca668011038a2752008c00329ee35ac00e803d08c202c432f80111c9e142c7dc400180020bb2030c0611901024660d83c118a10226a468c1c810f31841e08c2a80df000c5f3806f294501fe60683d7185500fe01f8004802b140400a81b8808f0f2c4324039919e05ca000c057000200e403f80048003011c01c8001000a0ebc0c28087239e2564038408780060d04405803d113e5d6c4c692dd0c0e3daca928f8b03b23e8a040c3c318a1011e01c8005008e01febf8895900b700b41e0818e808f000c0008005075e202c0b6834100b606140d0804f12aa011c15a88e911d60e0c4508f8b0366044cb954071831e0f0c0a5405b807200141d780af030900e602b8003000200141d781850ed602040448039100605d403f807100ea21f433e88e11f4622ac0c88f8a807302240008005075e061404085950086021c0788cc901b23f1470a8cb9050e082c01c8149115602745438a8d00b635340c3809104de363477f83a88123000c00283af041622ac3b5809101f2533477685310b2e1c8c2f840918006082c45581f30b2a1dac1d48e5d01ce037429880a30fa9021e00080050b2a021c0018089000200141d78185010216543b58043050e082c0f98039014201444558959006a04ec06580e90e56024c54a90af1dde143407c87d51b1a1f7c08a8e5d151a039c06e8d4d0122028e5ad859722222d0a049c00302760a1c1ca8005075e0204065803903be082c45580950b2a0144050876b1b86045431a8de5018a1b647d1839f1b1a4f32048c01f0696399a044c003000200140c28595113e0364043c95900f50206001825b01a6020412b8093115614d43a090811b1a2d5c0c940819016360c1a0849080f700b41eb814a8003000402b406982ee0ef40c74065984e0f4c6454063a57619e4b3d806187a6307201dcc0707aa322201bcc0907aa322a018c003038e1a6488688c3019a0ddc032833d055a09841328d8e804305dc1e9802c8003000c0038005075e010c00081af022200a4078803702960f5c1e1802d031e197c01a87e30efe00c40748697030a00ec09d83950042032c1b6840500c202243958a9515de4bb40b88e1b0dc2)))) (q (q (ReplayFast.packedGroup 6 0x4494800100ae06140058051004e01aa036c9290001018e020806280d71a6406640698182019e4968000800b0004494800480073b6c001406595b6000a031c97100050186102800280bf103c001405d831a000a02dd1c9000501663d1800280ab45cc0014051832a000a027c8230005012e04580028093230c0014047916a000a022c08d0005010e0538002808310d4001403f886e000a01ecf53000500ee5698002807304e40014037a7ee000a018cbe1000500be5e08002805746640014029862a000a013cfd1000500967a480028047364c001402187b2000a00fc0ed000500761be8002802b0de40014013885a000a008c3730005003e11a800280170f94001400780064664795925a800b015c000892905da000c0038001000a0f9ca65842d06f22efc06e84f72c8a21bc0358ee5030a07cc7e384b92936016c2398d510941001e1768003000a0f9c00094cb085a0de45df80dd09ee59149fc886f00d63b940bd818503e63f1ca4d84b908e635444ac8cc919725fc429040058002001449482ec800b000c000800b000a24a4007800700b5003e0018001000a24a400581851f8e03d2005c005001601440b0895d000600049fc842d271e02840f9816b293604646a8400b8006000449480a9000f3f1c0c24005800600041f3842d131a2bda000c005000e003c0ab92d50002027cbd440018016001c00097a88017003c003800502ee0f540a54001800224940028007001e00ec96a8157187a0304008801500160dbc4b68ccf19020eb43b28c8a8017000c0008007001e004400a89250182001401d92d30f024b540ab8c3d075e010c7a580370fc6002c0a181df2eb225b459a8c81075a320c3138013082a2bec59d8ab7018a15749024015a42e1eec0a1945e802300044928005000e003c01d92d3118e4b540ab8c3d075e010c0088015009e0dbc3fb896b12da323c6678bfb191600c407e8c8314e62a54560861b291e144c28b89432dea22540cf401580060014007800700024b540ab8c8f0cfe1824478942905fa5db2008c005000e003c96a8157075e00445c88031282100460018673000a001c00792d502ae0ebc000801100f2025c3048f97019a05e496b976c8023000c3a889db137647a47f183a6801f001cbd48005122e000c00f8001124a00140038011002a0ebc0078d13003a018c95d8c3d004201843718615025a010cbac896d01c259bc6478b3518fe037c03285170f0e03fc8e58085018a4c3c1bc93b72372105410a80f901ee196c8b7884f05722a5414089c4803f0044002800f000e344c0108141280900762428002802b000c00280070022344c007836b191d004600397a9001e00141d781ac801f001cbd48005000e003c0108d13000230f41d78043124a007c00880610016550c95d8063002a0584bac896d01c259bc59a8c8918fe1e0400989950ff500560028007001e00440058d130002550c03192bb187a018430a8925003e00841d780430d76019495a896f12da0384b379759166a32240098afb15ea2bfc55b8a8b0f2627e452d97e706aa04fa009c6e30c2a056449d8415084200541aa83530026009c8178aa2802b000c83089f7042a2a1c32e837e802710841aa835307fa1fc496f4011800a003c0038d130362323a007c005001e001c008803900d2000461e8043124a50f4060801301925d62009c003001e0044002800700d20304005943d007203ac35393130c8a191c6a386d909b2105449d8afb156e508c5d2963a8023001cbd480070002012c647400f800e5ea4001800b0df2071c00780a1000230f40ef838104f604b400283af00862494667896f2c4e004401a813b01d2032c08883950a2e278c54a8ac104aa144c0f3865a8023001c0008c3d01820c244b68c89190632041d6921518fd003e0058001000e112cbd4400b991e001e0018001000e00140058fcd00f600441d9800e80230014003800b00f625ac011400f92d201fa005c003000e0004002800b001e00b402d810b02aa01e400880e91002275400181551ad6384c72780bb1d761b14088839f244d00460cb89d4801f001c002801d002a000c00781f3000a001c008801d011202a4048868d000230f437186152972002c09683af00862494024807d02f603841e08b2d18aa317c62e87870a2e03fc8e58631018a136c72e80f91e4645bc1aa838b06a6093c4c38bb70025003e0028007001e007600180070002042c4ea8003000e0004085800b02aa01e461e8011008a01bc5f68043032e060c727886f0e463aec42887b509b225ac75882a7195a326c28b97c48023000c0058007000230f400283af01d602b4beb819902624c3c3398011297200bc04890230782307c30d872512d230ac492807d028a30a2008c003026202b40758e1317da01bc03694cd0a02041c2dd84d70fa209d404a853c8017000c0968007000230f40028011035e00a401a805b1c26042c00580f90236043409d81df0582032c36d8a610e4a2a546e184290c6203a427089d5050e004c492896e802b25a40434011800600140038011000200540858089027a02443468c3d0dc618540b08925003e03841e08c5b18be139c7228ba4802b001c002800f13aa000c0008e13023601e45f6847b0022001c61e8005075e2494727801f0e463aec00a826f279a03140a3896b097232b420a8b3a802b) (ReplayFast.packedGroup 5 0x427a00bc0010012004c008c1090309002603680090006000400881110fde00b400ac02500ad004602b80090006000401289592ff233d2006c0030fc20314008906f0c6d002600089290012256404d80028013000c01a87e30221000e0008929000a00340a5800902761a4401780090006002c02b400980ae000c00a82ed0002009400981e3000a200c7f2892d02ea01d4004801f024200743d586470c921c34359401580ae003408880f1000a052c0018001004a00b40e182ed01aa22140ad818f01d2032c0d2892a801b000c002800112b2015c1768185004a0364006802312b900360008025185e001460888850179002e0008013000a0084014805b0062053c52740098026200c0ba8fe500ea007c02c802900a6006427682d100ba060401f4003800224a402b82ed0006019c00680050296002409d8691006a009c00b8003001204ec02f861506960004009800502961a4401a800b0212018400a80e910825efa017c07112b900360008013001200140198027001a00842378029009e019400a8073282600ba006c0030222002409d8035000a0032019c003086203c2006c07102510026000892905da000449480570012000c002814b000224a4006802d004e00cc08f4027800600e407840098002002400dc92900ad002600089290002004c02f80030222019c01a8005029603c401c875d004e00b4026801b031e094c5608ac71c3628841a1821b01961044074804902f2002419f84d909e20d1495582151082007417f82c70095006e0028111004e01ec02680d30042006c25040278eba00040098005001601040288065004e05e423780cd01d201c463784108073000c4b1810c802f00b403d969e800700044948003000a256402b82ed030a33b4033805f0076011c65c8615002e32e4002804719da33ec3c080010026002c0848039194d00ee0028c110066003444c8ca6802f01a4617400d8002004c02280608007000449482ed001a018c001800d800a003403540039f6e19cc02f806712de0014006804d0002004c4ac8185185e33d460886850d2e3324653804901a60834304817918ca01cc19f800909b213c45d68ab31afa37c444388e705e200ec17d801d0c7e012c4b38002801301240bc820d00265b6c32385250a52012c2388017001101ae4ac8c2f19da01a606c969e80c72564011c0050045017e495800080475ff465c400d80da015c000800d1f2a004c002895905da0194608846f0d22509a006c0011252015c000892900ce25bc000805f00c603140288215002601ac034800512b20bb4032802319da3044664846f03ba1e743428c65239e2aec4ee800c80d7)) (q (ReplayFast.packedGroup 3 0xd43fb801101d10036000892905da003400a800300320002006c001002e24a4006401780061f8400b800902ea291c03a80010056006c00a800507e600f402a400d80061f8400b800902ea291c03a80010056006c00e800500860054026805f030a068430481f109de526c02a89591822319465c8cc90dc6040c00f800f00b200dc00692b90d862a1a00fc06700061f8400b800902ea291c03a80010056006c00a818104e60e8495884708037005c00e80010016006a00ec0010012005c001801503c6006649480c2802f00044948015000625647e24015800224a417680011252000400a80011252015c001801712b2) (q (ReplayFast.packedGroup 2 0xb440080e903c6291c005807512c604340f8949b000a38fc2418471021e05f420988d1063a496a002c01100061f840048175001a0004012802d100203a452380750026001402681e3125203c40058963021a1824277805503e2526c81d9031001e4d142538181000d00460068001001224a400980030382) (ReplayFast.packedGroup 1 0x2000c006800502560b843ff802d004a5ea2002c0011252015c006800900061f840008013125203c4008802502ea))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438095 : (runProg 6 (evenMask 217) (s2438095,get4 s2438095 0) p2438095).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1341 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1342 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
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
  intro h58 h60 h64 h125 h188
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u125 Z3105 125)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2438095 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u60 Z2667 60),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z798 1),Z3495,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1440,Z4022,Z1440,Z1440⟩,Z2045⟩,⟨⟨(R u7 Z297 7),Z2803,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z956,Z3689,Z956,Z956⟩,⟨Z1571,Z4091,Z1571,Z1571⟩,(R u60 Z2231 60)⟩,⟨⟨Z481,(R u60 (R u57 Z3003 57) 60),Z481,Z481⟩,⟨Z1110,Z3880,Z1110,Z1110⟩,⟨Z1736,Z4167,Z1736,Z1736⟩,Z2359⟩,⟨⟨Z612,Z3318,Z612,Z612⟩,⟨Z1322,Z3954,Z1322,Z1322⟩,Z1852,(R u57 Z2493 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2700,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z858,Z3533,Z858,Z858⟩,⟨Z1490,Z4039,Z1490,Z1490⟩,(R u57 Z2081 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2833,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z984,Z3735,Z984,Z984⟩,⟨Z1614,Z4108,Z1614,Z1614⟩,Z2256⟩,⟨⟨Z516,(R u125 (R u121 Z3137 121) 125),Z516,Z516⟩,⟨(R u71 Z1152 71),Z3903,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1772,Z2381⟩,⟨⟨(R u70 Z661 70),Z3351,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1356,Z3970,Z1356,Z1356⟩,(R Z1904 u69 69),(R Z2566 u58 58)⟩⟩,⟨⟨⟨Z141,Z2753,Z141,Z141⟩,⟨Z894,Z3577,Z894,Z894⟩,⟨Z1522,Z4056,Z1522,Z1522⟩,(R (R Z2164 u105 105) u122 122)⟩,⟨⟨(R u65 Z405 65),Z2855,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1027 u5 5),Z3786,(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨Z1640,Z4126,Z1640,Z1640⟩,Z2289⟩,⟨⟨Z551,(R u125 Z3194 125),Z551,Z551⟩,⟨Z1207,Z3919,Z1207,Z1207⟩,Z1799,Z2413⟩,⟨⟨(R u7 Z703 7),Z3388,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u60 Z1384 60),Z3988,(R u60 Z1384 60),(R u60 Z1384 60)⟩,(R u70 Z1946 70),Z2604⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2783,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z926,Z3629,Z926,Z926⟩,⟨Z1547,Z4073,Z1547,Z1547⟩,Z2201⟩,⟨⟨Z453,(R Z2906 u128 128),Z453,Z453⟩,⟨(R u6 Z1071 6),Z3833,(R u6 Z1071 6),(R u6 Z1071 6)⟩,⟨Z1701,Z4145,Z1701,Z1701⟩,Z2334⟩,⟨⟨Z570,(R u64 (R u60 Z3269 60) 64),Z570,Z570⟩,⟨Z1277,Z3937,Z1277,Z1277⟩,Z1830,Z2463⟩,⟨⟨Z763,Z3441,Z763,Z763⟩,⟨Z1407,Z4004,Z1407,Z1407⟩,(R u71 Z1993 71),Z2647⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2679,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z811 1),Z3503,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R Z1453 u61 61),Z4026,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2054⟩,⟨⟨(R u71 Z303 71),Z2807,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z967,Z3708,Z967,Z967⟩,⟨Z1578,Z4095,Z1578,Z1578⟩,(R u60 Z2235 60)⟩,⟨⟨Z493,(R u57 Z3013 57),Z493,Z493⟩,⟨(R u7 Z1122 7),Z3884,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1744,Z2366⟩,⟨⟨(R Z627 u69 69),Z3322,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1334,Z3958,Z1334,Z1334⟩,(R Z1874 u5 5),(R u57 Z2502 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2707,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z868,Z3548,Z868,Z868⟩,⟨Z1500,Z4043,Z1500,Z1500⟩,Z2121⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2837,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z993,Z3746,Z993,Z993⟩,⟨Z1619,Z4113,Z1619,Z1619⟩,Z2264⟩,⟨⟨Z524,(R u125 (R u121 Z3144 121) 125),Z524,Z524⟩,⟨Z1158,Z3907,Z1158,Z1158⟩,Z1777,Z2393⟩,⟨⟨(R u70 Z670 70),Z3357,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R (R Z1372 u89 89) u123 123),Z3976,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u6 Z1915 6),Z2583⟩⟩,⟨⟨⟨Z164,Z2759,Z164,Z164⟩,⟨Z900,Z3591,Z900,Z900⟩,⟨Z1528,Z4061,Z1528,Z1528⟩,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨Z425,(R u64 Z2867 64),Z425,Z425⟩,⟨Z1037,Z3792,Z1037,Z1037⟩,⟨(R u1 Z1650 1),Z4131,(R u1 Z1650 1),(R u1 Z1650 1)⟩,(R Z2299 u61 61)⟩,⟨⟨Z555,(R u64 Z3219 64),Z555,Z555⟩,⟨(R u57 Z1223 57),Z3923,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1809,Z2418⟩,⟨⟨(R u71 Z717 71),Z3412,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u60 Z1388 60),Z3992,(R u60 Z1388 60),(R u60 Z1388 60)⟩,(R u70 Z1951 70),Z2619⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2787,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z933,Z3644,Z933,Z933⟩,⟨Z1553,Z4078,Z1553,Z1553⟩,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨Z460,(R Z2910 u128 128),Z460,Z460⟩,⟨Z1079,Z3840,Z1079,Z1079⟩,⟨Z1710,Z4149,Z1710,Z1710⟩,Z2339⟩,⟨⟨Z577,(R u64 (R u60 Z3275 60) 64),Z577,Z577⟩,⟨(R Z1293 u58 58),Z3942,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1835,Z2470⟩,⟨⟨Z772,Z3456,Z772,Z772⟩,⟨Z1415,Z4008,Z1415,Z1415⟩,(R u71 Z2000 71),(R u60 Z2652 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2686,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z830 65),Z3510,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R u125 Z1470 125),Z4031,(R u125 Z1470 125),(R u125 Z1470 125)⟩,Z2063⟩,⟨⟨(R u71 Z311 71),Z2817,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z975,Z3715,Z975,Z975⟩,⟨Z1583,Z4100,Z1583,Z1583⟩,(R u60 Z2239 60)⟩,⟨⟨Z501,(R u64 (R u60 Z3058 60) 64),Z501,Z501⟩,⟨(R u7 Z1129 7),Z3891,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1749,Z2371⟩,⟨⟨(R Z632 u69 69),Z3327,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1342,Z3962,Z1342,Z1342⟩,Z1884,Z2541⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z2721 u61 61),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z876,Z3564,Z876,Z876⟩,⟨Z1510,Z4048,Z1510,Z1510⟩,(R Z2138 u58 58)⟩,⟨⟨(R u1 Z376 1),Z2841,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1001,Z3763,Z1001,Z1001⟩,⟨Z1627,Z4117,Z1627,Z1627⟩,(R Z2273 u124 124)⟩,⟨⟨Z533,(R u125 Z3155 125),Z533,Z533⟩,⟨Z1191,Z3911,Z1191,Z1191⟩,Z1784,Z2398⟩,⟨⟨(R u70 Z677 70),Z3375,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1376,Z3980,Z1376,Z1376⟩,(R u6 Z1923 6),(R Z2590 u113 113)⟩⟩,⟨⟨⟨Z190,Z2764,Z190,Z190⟩,⟨Z907,Z3599,Z907,Z907⟩,⟨Z1532,Z4065,Z1532,Z1532⟩,Z2179⟩,⟨⟨Z434,Z2889,Z434,Z434⟩,⟨(R Z1053 u69 69),Z3806,(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨(R u65 Z1670 65),Z4135,(R u65 Z1670 65),(R u65 Z1670 65)⟩,(R u125 Z2305 125)⟩,⟨⟨Z560,(R u125 Z3252 125),Z560,Z560⟩,⟨(R u57 Z1231 57),Z3927,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1821,Z2425⟩,⟨⟨(R u71 Z726 71),Z3424,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1392,Z3996,Z1392,Z1392⟩,(R u7 Z1971 7),Z2630⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2792,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z942,Z3652,Z942,Z942⟩,⟨Z1562,Z4082,Z1562,Z1562⟩,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨Z469,(R u57 Z2922 57),Z469,Z469⟩,⟨(R u70 Z1093 70),Z3866,(R u70 Z1093 70),(R u70 Z1093 70)⟩,⟨Z1721,Z4154,Z1721,Z1721⟩,Z2346⟩,⟨⟨Z590,(R u64 Z3279 64),Z590,Z590⟩,⟨Z1307,Z3946,Z1307,Z1307⟩,Z1841,Z2479⟩,⟨⟨Z781,Z3472,Z781,Z781⟩,⟨(R Z1425 u124 124),Z4014,(R Z1425 u124 124),(R Z1425 u124 124)⟩,Z2005,Z2657⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2695 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z849,Z3517,Z849,Z849⟩,⟨Z1485,Z4035,Z1485,Z1485⟩,(R u57 Z2074 57)⟩,⟨⟨Z315,Z2821,Z315,Z315⟩,⟨Z979,Z3721,Z979,Z979⟩,⟨(R u64 Z1591 64),Z4104,(R u64 Z1591 64),(R u64 Z1591 64)⟩,Z2250⟩,⟨⟨Z507,(R u64 (R u60 Z3071 60) 64),Z507,Z507⟩,⟨(R u71 Z1144 71),Z3898,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1760,Z2377⟩,⟨⟨(R u6 Z644 6),Z3335,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1347,Z3966,Z1347,Z1347⟩,(R Z1900 u69 69),Z2557⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z2726 u61 61),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z884,Z3570,Z884,Z884⟩,⟨Z1514,Z4052,Z1514,Z1514⟩,Z2154⟩,⟨⟨(R u1 Z386 1),Z2849,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1013,Z3780,Z1013,Z1013⟩,⟨(R Z1636 u128 128),Z4122,(R Z1636 u128 128),(R Z1636 u128 128)⟩,Z2280⟩,⟨⟨Z537,(R u64 Z3174 64),Z537,Z537⟩,⟨Z1198,Z3915,Z1198,Z1198⟩,Z1795,Z2409⟩,⟨⟨(R u7 Z691 7),Z3382,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1380,Z3984,Z1380,Z1380⟩,(R u70 Z1938 70),Z2597⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2777,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z921,Z3613,Z921,Z921⟩,⟨Z1538,Z4069,Z1538,Z1538⟩,Z2193⟩,⟨⟨Z443,Z2897,Z443,Z443⟩,⟨Z1057,Z3823,Z1057,Z1057⟩,⟨Z1693,Z4140,Z1693,Z1693⟩,Z2329⟩,⟨⟨Z565,(R u64 (R u60 Z3265 60) 64),Z565,Z565⟩,⟨Z1269,Z3931,Z1269,Z1269⟩,Z1826,Z2433⟩,⟨⟨(R u71 Z732 71),Z3433,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1402,Z4000,Z1402,Z1402⟩,(R u7 Z1978 7),(R Z2643 u113 113)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2797,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z950,Z3660,Z950,Z950⟩,⟨Z1566,Z4086,Z1566,Z1566⟩,(R u60 Z2226 60)⟩,⟨⟨Z474,(R (R (R u57 Z2929 57) u58 58) u61 61),Z474,Z474⟩,⟨(R u70 Z1100 70),Z3875,(R u70 Z1100 70),(R u70 Z1100 70)⟩,⟨Z1727,Z4160,Z1727,Z1727⟩,Z2355⟩,⟨⟨(R Z602 u5 5),(R u64 (R u60 Z3283 60) 64),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1318 u89 89) u122 122),Z3950,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1848,(R Z2485 u128 128)⟩,⟨⟨Z789,Z3486,Z789,Z789⟩,⟨Z1431,Z4018,Z1431,Z1431⟩,Z2039,(R u60 Z2662 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2674,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z802 1),Z3498,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨(R Z1450 u61 61),Z4023,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2048⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2804,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z959,Z3690,Z959,Z959⟩,⟨Z1572,Z4092,Z1572,Z1572⟩,Z2232⟩,⟨⟨Z484,(R u57 Z3010 57),Z484,Z484⟩,⟨(R u7 Z1116 7),Z3881,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1741,Z2360⟩,⟨⟨Z613,Z3319,Z613,Z613⟩,⟨Z1325,Z3955,Z1325,Z1325⟩,Z1860,(R u57 Z2496 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2703,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z860,Z3545,Z860,Z860⟩,⟨Z1491,Z4040,Z1491,Z1491⟩,(R u57 Z2083 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2834,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z985,Z3737,Z985,Z985⟩,⟨Z1615,Z4109,Z1615,Z1615⟩,Z2258⟩,⟨⟨Z519,(R u125 (R u121 Z3138 121) 125),Z519,Z519⟩,⟨(R u71 Z1153 71),Z3904,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1773,Z2382⟩,⟨⟨(R u70 Z664 70),Z3352,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1365,Z3971,Z1365,Z1365⟩,Z1905,(R Z2567 u58 58)⟩⟩,⟨⟨⟨Z161,Z2754,Z161,Z161⟩,⟨Z896,Z3578,Z896,Z896⟩,⟨Z1523,Z4057,Z1523,Z1523⟩,(R Z2165 u105 105)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z2856,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1031,Z3787,Z1031,Z1031⟩,⟨(R u1 Z1644 1),Z4127,(R u1 Z1644 1),(R u1 Z1644 1)⟩,Z2291⟩,⟨⟨Z552,Z3204,Z552,Z552⟩,⟨Z1210,Z3920,Z1210,Z1210⟩,Z1801,Z2414⟩,⟨⟨(R u7 Z704 7),Z3390,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R u60 Z1385 60),Z3989,(R u60 Z1385 60),(R u60 Z1385 60)⟩,(R u70 Z1947 70),Z2615⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2784,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z928,Z3632,Z928,Z928⟩,⟨Z1549,Z4075,Z1549,Z1549⟩,Z2203⟩,⟨⟨Z454,(R Z2907 u128 128),Z454,Z454⟩,⟨(R u6 Z1074 6),Z3835,(R u6 Z1074 6),(R u6 Z1074 6)⟩,⟨Z1704,Z4146,Z1704,Z1704⟩,Z2335⟩,⟨⟨Z574,(R u64 (R u60 Z3270 60) 64),Z574,Z574⟩,⟨Z1283,Z3938,Z1283,Z1283⟩,Z1831,Z2465⟩,⟨⟨Z768,Z3443,Z768,Z768⟩,⟨Z1409,Z4005,Z1409,Z1409⟩,(R u71 Z1994 71),(R u60 Z2649 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2680,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z814,Z3505,Z814,Z814⟩,⟨(R Z1454 u61 61),Z4027,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2059⟩,⟨⟨(R u71 Z308 71),Z2808,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z972,Z3710,Z972,Z972⟩,⟨Z1579,Z4096,Z1579,Z1579⟩,Z2236⟩,⟨⟨Z495,(R u57 Z3014 57),Z495,Z495⟩,⟨(R u7 Z1124 7),Z3887,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1745,Z2367⟩,⟨⟨(R Z628 u69 69),Z3323,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1336,Z3959,Z1336,Z1336⟩,Z1879,(R u57 Z2503 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2710,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z872,Z3551,Z872,Z872⟩,⟨Z1505,Z4044,Z1505,Z1505⟩,Z2124⟩,⟨⟨Z368,Z2838,Z368,Z368⟩,⟨Z998,Z3749,Z998,Z998⟩,⟨Z1621,Z4114,Z1621,Z1621⟩,Z2267⟩,⟨⟨Z526,(R u125 (R u121 Z3148 121) 125),Z526,Z526⟩,⟨Z1163,Z3908,Z1163,Z1163⟩,Z1778,Z2394⟩,⟨⟨(R u70 Z673 70),Z3359,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1373 u123 123),Z3977,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u6 Z1918 6),Z2586⟩⟩,⟨⟨⟨Z187,Z2760,Z187,Z187⟩,⟨Z902,Z3593,Z902,Z902⟩,⟨Z1529,Z4062,Z1529,Z1529⟩,(R Z2169 u122 122)⟩,⟨⟨Z427,Z2882,Z427,Z427⟩,⟨Z1041,Z3801,Z1041,Z1041⟩,⟨(R u1 Z1653 1),Z4132,(R u1 Z1653 1),(R u1 Z1653 1)⟩,(R Z2300 u61 61)⟩,⟨⟨Z556,(R u64 Z3221 64),Z556,Z556⟩,⟨(R u57 Z1225 57),Z3924,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1814,Z2419⟩,⟨⟨(R u71 Z720 71),Z3415,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1389,Z3993,Z1389,Z1389⟩,Z1952,Z2620⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2788,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z935,Z3645,Z935,Z935⟩,⟨Z1558,Z4079,Z1558,Z1558⟩,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨Z463,(R Z2911 u128 128),Z463,Z463⟩,⟨(R u70 Z1086 70),Z3841,(R u70 Z1086 70),(R u70 Z1086 70)⟩,⟨Z1715,Z4151,Z1715,Z1715⟩,Z2340⟩,⟨⟨Z578,(R u64 (R u60 Z3276 60) 64),Z578,Z578⟩,⟨(R Z1294 u58 58),Z3943,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1836,Z2472⟩,⟨⟨Z775,Z3469,Z775,Z775⟩,⟨Z1418,Z4011,Z1418,Z1418⟩,(R u71 Z2002 71),Z2654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2689,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z3512,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨(R Z1475 u89 89),Z4032,(R Z1475 u89 89),(R Z1475 u89 89)⟩,(R u57 Z2067 57)⟩,⟨⟨(R u71 Z312 71),Z2818,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z976,Z3716,Z976,Z976⟩,⟨Z1584,Z4101,Z1584,Z1584⟩,(R u60 Z2240 60)⟩,⟨⟨Z503,(R u64 (R u60 Z3059 60) 64),Z503,Z503⟩,⟨(R u7 Z1130 7),Z3892,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1751,Z2372⟩,⟨⟨Z633,Z3328,Z633,Z633⟩,⟨Z1344,Z3963,Z1344,Z1344⟩,Z1886,Z2545⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z2722 u61 61),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z878,Z3566,Z878,Z878⟩,⟨Z1511,Z4049,Z1511,Z1511⟩,(R Z2140 u58 58)⟩,⟨⟨(R u1 Z377 1),Z2843,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1002,Z3775,Z1002,Z1002⟩,⟨Z1630,Z4118,Z1630,Z1630⟩,(R Z2274 u124 124)⟩,⟨⟨Z534,Z3158,Z534,Z534⟩,⟨Z1193,Z3912,Z1193,Z1193⟩,Z1786,Z2399⟩,⟨⟨(R u70 Z679 70),Z3376,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1377,Z3981,Z1377,Z1377⟩,(R u6 Z1924 6),(R (R Z2591 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2770,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z913,Z3602,Z913,Z913⟩,⟨Z1534,Z4066,Z1534,Z1534⟩,Z2183⟩,⟨⟨Z437,Z2891,Z437,Z437⟩,⟨(R Z1054 u69 69),Z3810,(R Z1054 u69 69),(R Z1054 u69 69)⟩,⟨(R u65 Z1673 65),Z4136,(R u65 Z1673 65),(R u65 Z1673 65)⟩,(R u125 Z2312 125)⟩,⟨⟨Z562,(R u125 Z3253 125),Z562,Z562⟩,⟨(R u57 Z1234 57),Z3928,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1823,Z2427⟩,⟨⟨(R u71 Z727 71),Z3425,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u60 Z1393 60),Z3997,(R u60 Z1393 60),(R u60 Z1393 60)⟩,(R u7 Z1973 7),Z2639⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2793,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z945,Z3653,Z945,Z945⟩,⟨Z1563,Z4083,Z1563,Z1563⟩,Z2223⟩,⟨⟨Z471,(R u57 Z2926 57),Z471,Z471⟩,⟨(R u70 Z1095 70),Z3868,(R u70 Z1095 70),(R u70 Z1095 70)⟩,⟨Z1722,Z4156,Z1722,Z1722⟩,Z2348⟩,⟨⟨Z596,(R u64 Z3280 64),Z596,Z596⟩,⟨Z1309,Z3947,Z1309,Z1309⟩,Z1842,(R Z2482 u128 128)⟩,⟨⟨Z784,Z3473,Z784,Z784⟩,⟨(R Z1426 u124 124),Z4015,(R Z1426 u124 124),(R Z1426 u124 124)⟩,Z2011,(R u60 Z2658 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z2697 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z850,Z3521,Z850,Z850⟩,⟨Z1486,Z4036,Z1486,Z1486⟩,(R u57 Z2076 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2823,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z980,Z3722,Z980,Z980⟩,⟨(R u64 Z1597 64),Z4105,(R u64 Z1597 64),(R u64 Z1597 64)⟩,Z2251⟩,⟨⟨Z510,(R (R u60 (R Z3076 u58 58) 60) u188 188),Z510,Z510⟩,⟨(R u71 Z1146 71),Z3899,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1763,Z2378⟩,⟨⟨(R u6 Z650 6),Z3337,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1348,Z3967,Z1348,Z1348⟩,(R Z1901 u69 69),(R Z2562 u58 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u125 Z2728 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z886,Z3572,Z886,Z886⟩,⟨Z1518,Z4053,Z1518,Z1518⟩,Z2156⟩,⟨⟨Z391,Z2850,Z391,Z391⟩,⟨Z1019,Z3782,Z1019,Z1019⟩,⟨(R Z1637 u128 128),Z4123,(R Z1637 u128 128),(R Z1637 u128 128)⟩,Z2281⟩,⟨⟨Z542,(R (R Z3183 u58 58) u61 61),Z542,Z542⟩,⟨Z1200,Z3916,Z1200,Z1200⟩,Z1796,Z2410⟩,⟨⟨(R u7 Z695 7),Z3384,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1381,Z3985,Z1381,Z1381⟩,(R u70 Z1940 70),Z2598⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2780,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z922,Z3620,Z922,Z922⟩,⟨Z1541,Z4070,Z1541,Z1541⟩,Z2194⟩,⟨⟨Z448,Z2898,Z448,Z448⟩,⟨(R u6 Z1063 6),Z3824,(R u6 Z1063 6),(R u6 Z1063 6)⟩,⟨Z1695,Z4141,Z1695,Z1695⟩,Z2330⟩,⟨⟨Z566,(R u64 Z3266 64),Z566,Z566⟩,⟨Z1271,Z3932,Z1271,Z1271⟩,Z1827,Z2434⟩,⟨⟨Z735,Z3436,Z735,Z735⟩,⟨Z1403,Z4001,Z1403,Z1403⟩,Z1979,(R (R Z2644 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2800,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z951,Z3665,Z951,Z951⟩,⟨Z1567,Z4088,Z1567,Z1567⟩,Z2227⟩,⟨⟨Z477,(R u60 (R u57 Z3000 57) 60),Z477,Z477⟩,⟨(R u70 Z1102 70),Z3876,(R u70 Z1102 70),(R u70 Z1102 70)⟩,⟨Z1730,Z4161,Z1730,Z1730⟩,Z2356⟩,⟨⟨Z607,(R u64 Z3284 64),Z607,Z607⟩,⟨(R (R Z1319 u89 89) u122 122),Z3951,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1849,(R Z2486 u128 128)⟩,⟨⟨Z790,Z3488,Z790,Z790⟩,⟨Z1433,Z4019,Z1433,Z1433⟩,Z2040,Z2663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2676,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z806 1),Z3500,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨(R Z1451 u61 61),Z4024,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2049⟩,⟨⟨(R u71 Z301 71),Z2805,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z961,Z3696,Z961,Z961⟩,⟨Z1573,Z4093,Z1573,Z1573⟩,(R u60 Z2233 60)⟩,⟨⟨Z486,(R u57 Z3011 57),Z486,Z486⟩,⟨(R u7 Z1118 7),Z3882,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1742,Z2361⟩,⟨⟨Z618,Z3320,Z618,Z618⟩,⟨Z1328,Z3956,Z1328,Z1328⟩,Z1866,(R u57 Z2497 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2704,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z863,Z3546,Z863,Z863⟩,⟨Z1494,Z4041,Z1494,Z1494⟩,Z2117⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2835,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z986,Z3739,Z986,Z986⟩,⟨Z1616,Z4111,Z1616,Z1616⟩,Z2260⟩,⟨⟨Z521,(R u125 (R u121 Z3142 121) 125),Z521,Z521⟩,⟨(R u71 Z1155 71),Z3905,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1774,Z2383⟩,⟨⟨(R u70 Z667 70),Z3353,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R Z1370 u89 89) u123 123),Z3972,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u6 Z1912 6),Z2579⟩⟩,⟨⟨⟨Z162,Z2755,Z162,Z162⟩,⟨Z897,Z3579,Z897,Z897⟩,⟨Z1525,Z4058,Z1525,Z1525⟩,(R (R Z2166 u105 105) u122 122)⟩,⟨⟨Z421,Z2858,Z421,Z421⟩,⟨Z1032,Z3789,Z1032,Z1032⟩,⟨(R u1 Z1647 1),Z4128,(R u1 Z1647 1),(R u1 Z1647 1)⟩,Z2294⟩,⟨⟨Z553,(R (R Z3210 u122 122) u128 128),Z553,Z553⟩,⟨Z1212,Z3921,Z1212,Z1212⟩,Z1803,Z2415⟩,⟨⟨(R u7 Z706 7),Z3403,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1386,Z3990,Z1386,Z1386⟩,(R u70 Z1949 70),Z2616⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2785,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z929,Z3635,Z929,Z929⟩,⟨Z1550,Z4076,Z1550,Z1550⟩,Z2205⟩,⟨⟨Z457,Z2908,Z457,Z457⟩,⟨(R u6 Z1076 6),Z3837,(R u6 Z1076 6),(R u6 Z1076 6)⟩,⟨Z1705,Z4147,Z1705,Z1705⟩,Z2336⟩,⟨⟨Z575,(R u64 (R u60 Z3271 60) 64),Z575,Z575⟩,⟨(R Z1291 u58 58),Z3939,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1833,Z2466⟩,⟨⟨Z769,Z3445,Z769,Z769⟩,⟨Z1412,Z4006,Z1412,Z1412⟩,(R u71 Z1997 71),Z2650⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2683,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z821 65),Z3508,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R u125 Z1458 125),Z4028,(R u125 Z1458 125),(R u125 Z1458 125)⟩,Z2060⟩,⟨⟨(R u71 Z309 71),Z2811,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z973,Z3712,Z973,Z973⟩,⟨Z1581,Z4097,Z1581,Z1581⟩,(R u60 Z2237 60)⟩,⟨⟨Z496,(R u57 Z3015 57),Z496,Z496⟩,⟨(R u7 Z1126 7),Z3888,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1746,Z2368⟩,⟨⟨(R Z630 u69 69),Z3324,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1339,Z3960,Z1339,Z1339⟩,Z1880,(R u57 Z2505 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2713,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z873,Z3560,Z873,Z873⟩,⟨Z1508,Z4046,Z1508,Z1508⟩,Z2126⟩,⟨⟨(R u1 Z370 1),Z2839,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z999,Z3754,Z999,Z999⟩,⟨Z1624,Z4115,Z1624,Z1624⟩,(R Z2270 u124 124)⟩,⟨⟨Z527,(R u125 (R u121 Z3149 121) 125),Z527,Z527⟩,⟨Z1181,Z3909,Z1181,Z1181⟩,Z1780,Z2395⟩,⟨⟨(R u70 Z674 70),Z3372,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R (R Z1374 u89 89) u123 123),Z3978,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u6 Z1920 6),(R (R Z2588 u113 113) u122 122)⟩⟩,⟨⟨⟨Z188,Z2761,Z188,Z188⟩,⟨Z903,Z3596,Z903,Z903⟩,⟨Z1530,Z4063,Z1530,Z1530⟩,Z2170⟩,⟨⟨Z431,Z2886,Z431,Z431⟩,⟨Z1043,Z3803,Z1043,Z1043⟩,⟨(R u1 Z1656 1),Z4133,(R u1 Z1656 1),(R u1 Z1656 1)⟩,(R Z2301 u61 61)⟩,⟨⟨Z557,(R Z3237 u61 61),Z557,Z557⟩,⟨(R u57 Z1226 57),Z3925,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1815,Z2420⟩,⟨⟨(R u71 Z721 71),Z3417,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u60 Z1390 60),Z3994,(R u60 Z1390 60),(R u60 Z1390 60)⟩,Z1958,Z2626⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2790,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z937,Z3647,Z937,Z937⟩,⟨Z1559,Z4080,Z1559,Z1559⟩,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨Z466,(R u57 Z2920 57),Z466,Z466⟩,⟨(R u70 Z1089 70),Z3854,(R u70 Z1089 70),(R u70 Z1089 70)⟩,⟨Z1716,Z4152,Z1716,Z1716⟩,Z2341⟩,⟨⟨Z579,(R u64 (R u60 Z3277 60) 64),Z579,Z579⟩,⟨(R Z1295 u58 58),Z3944,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1837,Z2474⟩,⟨⟨Z777,Z3470,Z777,Z777⟩,⟨(R Z1423 u124 124),Z4012,(R Z1423 u124 124),(R Z1423 u124 124)⟩,(R u71 Z2003 71),(R u60 Z2655 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2692,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z845,Z3514,Z845,Z845⟩,⟨Z1481,Z4033,Z1481,Z1481⟩,(R u57 Z2070 57)⟩,⟨⟨(R u71 Z313 71),Z2819,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z977,Z3718,Z977,Z977⟩,⟨Z1586,Z4102,Z1586,Z1586⟩,(R u60 Z2242 60)⟩,⟨⟨Z504,(R u64 (R u60 Z3069 60) 64),Z504,Z504⟩,⟨(R u71 Z1139 71),Z3895,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1752,Z2374⟩,⟨⟨(R u6 Z638 6),Z3331,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1345,Z3964,Z1345,Z1345⟩,Z1889,Z2547⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z2724 u61 61),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z880,Z3568,Z880,Z880⟩,⟨Z1512,Z4050,Z1512,Z1512⟩,(R Z2141 u58 58)⟩,⟨⟨(R u1 Z379 1),Z2844,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1003,Z3776,Z1003,Z1003⟩,⟨Z1634,Z4119,Z1634,Z1634⟩,(R Z2275 u124 124)⟩,⟨⟨Z535,(R u64 Z3172 64),Z535,Z535⟩,⟨Z1194,Z3913,Z1194,Z1194⟩,Z1789,Z2401⟩,⟨⟨Z682,Z3378,Z682,Z682⟩,⟨Z1378,Z3982,Z1378,Z1378⟩,(R u6 Z1925 6),(R (R Z2592 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2771,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z916,Z3606,Z916,Z916⟩,⟨Z1535,Z4067,Z1535,Z1535⟩,Z2185⟩,⟨⟨Z440,Z2892,Z440,Z440⟩,⟨(R Z1055 u69 69),Z3813,(R Z1055 u69 69),(R Z1055 u69 69)⟩,⟨(R u65 Z1679 65),Z4138,(R u65 Z1679 65),(R u65 Z1679 65)⟩,(R u125 Z2318 125)⟩,⟨⟨Z563,Z3257,Z563,Z563⟩,⟨(R u57 Z1235 57),Z3929,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1824,Z2430⟩,⟨⟨(R u71 Z729 71),Z3427,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u60 Z1394 60),Z3998,(R u60 Z1394 60),(R u60 Z1394 60)⟩,(R u7 Z1976 7),(R (R Z2641 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2794,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z947,Z3656,Z947,Z947⟩,⟨Z1564,Z4084,Z1564,Z1564⟩,Z2224⟩,⟨⟨Z472,(R u57 Z2927 57),Z472,Z472⟩,⟨(R u70 Z1097 70),Z3873,(R u70 Z1097 70),(R u70 Z1097 70)⟩,⟨Z1724,Z4157,Z1724,Z1724⟩,Z2351⟩,⟨⟨Z599,(R u64 (R u60 Z3281 60) 64),Z599,Z599⟩,⟨Z1312,Z3948,Z1312,Z1312⟩,Z1846,Z2483⟩,⟨⟨Z786,Z3477,Z786,Z786⟩,⟨(R Z1427 u124 124),Z4016,(R Z1427 u124 124),(R Z1427 u124 124)⟩,Z2035,Z2660⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z2698 u124 124),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z854,Z3524,Z854,Z854⟩,⟨Z1487,Z4037,Z1487,Z1487⟩,(R u57 Z2078 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2824,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z981,Z3724,Z981,Z981⟩,⟨(R u64 Z1603 64),Z4106,(R u64 Z1603 64),(R u64 Z1603 64)⟩,Z2253⟩,⟨⟨Z512,(R u125 (R u121 Z3132 121) 125),Z512,Z512⟩,⟨(R u71 Z1148 71),Z3900,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1768,Z2379⟩,⟨⟨(R u6 Z651 6),Z3339,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1353,Z3968,Z1353,Z1353⟩,(R Z1902 u69 69),(R Z2563 u58 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u125 Z2735 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z889,Z3574,Z889,Z889⟩,⟨Z1519,Z4054,Z1519,Z1519⟩,Z2158⟩,⟨⟨(R u65 Z396 65),Z2853,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1022,Z3783,Z1022,Z1022⟩,⟨(R Z1638 u128 128),Z4124,(R Z1638 u128 128),(R Z1638 u128 128)⟩,Z2283⟩,⟨⟨Z548,(R u125 Z3192 125),Z548,Z548⟩,⟨Z1202,Z3917,Z1202,Z1202⟩,Z1797,Z2411⟩,⟨⟨(R u7 Z697 7),Z3385,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u60 Z1382 60),Z3986,(R u60 Z1382 60),(R u60 Z1382 60)⟩,(R u70 Z1941 70),Z2600⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2781,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z924,Z3623,Z924,Z924⟩,⟨Z1545,Z4071,Z1545,Z1545⟩,Z2195⟩,⟨⟨Z450,Z2901,Z450,Z450⟩,⟨(R u6 Z1067 6),Z3827,(R u6 Z1067 6),(R u6 Z1067 6)⟩,⟨Z1696,Z4142,Z1696,Z1696⟩,Z2332⟩,⟨⟨Z567,(R u64 Z3267 64),Z567,Z567⟩,⟨Z1272,Z3935,Z1272,Z1272⟩,Z1828,Z2435⟩,⟨⟨Z739,Z3437,Z739,Z739⟩,⟨Z1404,Z4002,Z1404,Z1404⟩,(R u71 Z1988 71),(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z2801,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z953,Z3668,Z953,Z953⟩,⟨Z1569,Z4089,Z1569,Z1569⟩,(R u60 Z2229 60)⟩,⟨⟨Z478,(R u60 (R u57 Z3001 57) 60),Z478,Z478⟩,⟨(R u70 Z1103 70),Z3877,(R u70 Z1103 70),(R u70 Z1103 70)⟩,⟨Z1731,Z4163,Z1731,Z1731⟩,Z2357⟩,⟨⟨Z609,(R u64 Z3288 64),Z609,Z609⟩,⟨(R (R Z1320 u89 89) u122 122),Z3952,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1850,(R Z2487 u128 128)⟩,⟨⟨Z792,Z3489,Z792,Z792⟩,⟨Z1434,Z4020,Z1434,Z1434⟩,Z2042,(R u60 Z2664 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2677,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z809 1),Z3501,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨(R Z1452 u61 61),Z4025,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2051⟩,⟨⟨(R u71 Z302 71),Z2806,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z965,Z3707,Z965,Z965⟩,⟨Z1576,Z4094,Z1576,Z1576⟩,Z2234⟩,⟨⟨Z490,(R u57 Z3012 57),Z490,Z490⟩,⟨(R u7 Z1120 7),Z3883,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1743,Z2362⟩,⟨⟨Z619,Z3321,Z619,Z619⟩,⟨Z1330,Z3957,Z1330,Z1330⟩,Z1869,(R u57 Z2499 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2706,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z866,Z3547,Z866,Z866⟩,⟨Z1499,Z4042,Z1499,Z1499⟩,Z2119⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2836,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z990,Z3743,Z990,Z990⟩,⟨Z1618,Z4112,Z1618,Z1618⟩,Z2262⟩,⟨⟨Z522,(R u125 (R u121 Z3143 121) 125),Z522,Z522⟩,⟨(R u71 Z1156 71),Z3906,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1775,Z2385⟩,⟨⟨(R u70 Z668 70),Z3355,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R (R Z1371 u89 89) u123 123),Z3975,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u6 Z1914 6),Z2580⟩⟩,⟨⟨⟨Z163,Z2758,Z163,Z163⟩,⟨Z898,Z3589,Z898,Z898⟩,⟨Z1526,Z4059,Z1526,Z1526⟩,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨Z424,Z2859,Z424,Z424⟩,⟨Z1035,Z3791,Z1035,Z1035⟩,⟨(R u1 Z1649 1),Z4130,(R u1 Z1649 1),(R u1 Z1649 1)⟩,(R Z2297 u61 61)⟩,⟨⟨Z554,Z3211,Z554,Z554⟩,⟨(R u57 Z1220 57),Z3922,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1808,Z2416⟩,⟨⟨(R u71 Z714 71),Z3408,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1387,Z3991,Z1387,Z1387⟩,(R u70 Z1950 70),Z2618⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2786,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z931,Z3641,Z931,Z931⟩,⟨Z1552,Z4077,Z1552,Z1552⟩,Z2214⟩,⟨⟨Z459,(R Z2909 u128 128),Z459,Z459⟩,⟨(R u6 Z1077 6),Z3839,(R u6 Z1077 6),(R u6 Z1077 6)⟩,⟨Z1707,Z4148,Z1707,Z1707⟩,Z2337⟩,⟨⟨Z576,(R u64 Z3272 64),Z576,Z576⟩,⟨(R Z1292 u58 58),Z3940,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1834,Z2468⟩,⟨⟨Z771,Z3446,Z771,Z771⟩,⟨Z1413,Z4007,Z1413,Z1413⟩,(R u71 Z1999 71),Z2651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2685,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z824 65),Z3509,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R u125 Z1469 125),Z4030,(R u125 Z1469 125),(R u125 Z1469 125)⟩,Z2061⟩,⟨⟨(R u71 Z310 71),Z2812,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z974,Z3713,Z974,Z974⟩,⟨Z1582,Z4098,Z1582,Z1582⟩,Z2238⟩,⟨⟨Z500,(R u64 (R u60 Z3057 60) 64),Z500,Z500⟩,⟨(R u7 Z1127 7),Z3889,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1748,Z2369⟩,⟨⟨(R Z631 u69 69),Z3325,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1341,Z3961,Z1341,Z1341⟩,Z1883,(R u57 Z2506 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2719,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z875,Z3563,Z875,Z875⟩,⟨Z1509,Z4047,Z1509,Z1509⟩,Z2132⟩,⟨⟨(R u1 Z373 1),Z2840,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1000,Z3756,Z1000,Z1000⟩,⟨Z1625,Z4116,Z1625,Z1625⟩,(R Z2272 u124 124)⟩,⟨⟨Z530,(R u125 (R u121 Z3150 121) 125),Z530,Z530⟩,⟨Z1187,Z3910,Z1187,Z1187⟩,Z1783,Z2396⟩,⟨⟨(R u70 Z676 70),Z3373,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1375,Z3979,Z1375,Z1375⟩,(R u6 Z1921 6),(R (R Z2589 u113 113) u122 122)⟩⟩,⟨⟨⟨Z189,Z2762,Z189,Z189⟩,⟨Z905,Z3598,Z905,Z905⟩,⟨Z1531,Z4064,Z1531,Z1531⟩,Z2175⟩,⟨⟨Z433,Z2888,Z433,Z433⟩,⟨(R Z1051 u69 69),Z3805,(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨Z1661,Z4134,Z1661,Z1661⟩,(R Z2302 u61 61)⟩,⟨⟨Z558,(R u125 Z3251 125),Z558,Z558⟩,⟨(R u57 Z1229 57),Z3926,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1820,Z2421⟩,⟨⟨(R u71 Z723 71),Z3422,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u60 Z1391 60),Z3995,(R u60 Z1391 60),(R u60 Z1391 60)⟩,(R u7 Z1965 7),Z2627⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2791,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z939,Z3651,Z939,Z939⟩,⟨Z1561,Z4081,Z1561,Z1561⟩,(R Z2221 u123 123)⟩,⟨⟨Z468,(R u57 Z2921 57),Z468,Z468⟩,⟨(R u70 Z1091 70),Z3861,(R u70 Z1091 70),(R u70 Z1091 70)⟩,⟨Z1720,Z4153,Z1720,Z1720⟩,Z2342⟩,⟨⟨Z580,(R u64 Z3278 64),Z580,Z580⟩,⟨Z1306,Z3945,Z1306,Z1306⟩,Z1839,Z2476⟩,⟨⟨Z778,Z3471,Z778,Z778⟩,⟨(R Z1424 u124 124),Z4013,(R Z1424 u124 124),(R Z1424 u124 124)⟩,(R u71 Z2004 71),(R u60 Z2656 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2694 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z847,Z3515,Z847,Z847⟩,⟨Z1482,Z4034,Z1482,Z1482⟩,(R u57 Z2072 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2820,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z978,Z3719,Z978,Z978⟩,⟨Z1587,Z4103,Z1587,Z1587⟩,(R u60 Z2243 60)⟩,⟨⟨Z506,(R u64 (R u60 Z3070 60) 64),Z506,Z506⟩,⟨(R u71 Z1142 71),Z3896,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1754,Z2376⟩,⟨⟨(R u6 Z642 6),Z3333,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1346,Z3965,Z1346,Z1346⟩,Z1890,Z2548⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z2725 u61 61),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z882,Z3569,Z882,Z882⟩,⟨Z1513,Z4051,Z1513,Z1513⟩,(R Z2143 u58 58)⟩,⟨⟨(R u1 Z382 1),Z2845,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1004,Z3778,Z1004,Z1004⟩,⟨(R Z1635 u128 128),Z4121,(R Z1635 u128 128),(R Z1635 u128 128)⟩,Z2276⟩,⟨⟨Z536,(R u64 Z3173 64),Z536,Z536⟩,⟨Z1196,Z3914,Z1196,Z1196⟩,Z1794,Z2407⟩,⟨⟨Z686,Z3380,Z686,Z686⟩,⟨(R u60 Z1379 60),Z3983,(R u60 Z1379 60),(R u60 Z1379 60)⟩,(R u70 Z1935 70),Z2594⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2776,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z919,Z3610,Z919,Z919⟩,⟨Z1537,Z4068,Z1537,Z1537⟩,Z2191⟩,⟨⟨Z442,Z2895,Z442,Z442⟩,⟨(R Z1056 u69 69),Z3817,(R Z1056 u69 69),(R Z1056 u69 69)⟩,⟨(R (R Z1687 u105 105) u113 113),Z4139,(R (R Z1687 u105 105) u113 113),(R (R Z1687 u105 105) u113 113)⟩,(R Z2324 u105 105)⟩,⟨⟨Z564,(R (R Z3262 u123 123) u128 128),Z564,Z564⟩,⟨Z1237,Z3930,Z1237,Z1237⟩,Z1825,Z2432⟩,⟨⟨(R u71 Z730 71),Z3432,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u60 Z1395 60),Z3999,(R u60 Z1395 60),(R u60 Z1395 60)⟩,(R u7 Z1977 7),(R (R Z2642 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2796,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z949,Z3658,Z949,Z949⟩,⟨Z1565,Z4085,Z1565,Z1565⟩,Z2225⟩,⟨⟨Z473,(R u57 Z2928 57),Z473,Z473⟩,⟨(R u70 Z1099 70),Z3874,(R u70 Z1099 70),(R u70 Z1099 70)⟩,⟨Z1725,Z4158,Z1725,Z1725⟩,Z2353⟩,⟨⟨(R Z601 u5 5),(R u64 (R u60 Z3282 60) 64),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R Z1317 u89 89) u122 122),Z3949,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1847,(R Z2484 u128 128)⟩,⟨⟨Z787,Z3479,Z787,Z787⟩,⟨Z1428,Z4017,Z1428,Z1428⟩,Z2038,(R u60 Z2661 60)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z2699 u124 124),Z35,Z35⟩,⟨Z856,Z3528,Z856,Z856⟩,⟨Z1488,Z4038,Z1488,Z1488⟩,(R u57 Z2080 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2831,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z982,Z3733,Z982,Z982⟩,⟨(R u64 Z1607 64),Z4107,(R u64 Z1607 64),(R u64 Z1607 64)⟩,Z2254⟩,⟨⟨Z513,(R u125 (R u121 Z3136 121) 125),Z513,Z513⟩,⟨(R u71 Z1150 71),Z3902,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1769,Z2380⟩,⟨⟨Z656,Z3341,Z656,Z656⟩,⟨Z1354,Z3969,Z1354,Z1354⟩,(R Z1903 u69 69),(R Z2565 u58 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z2749 u113 113),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z892,Z3575,Z892,Z892⟩,⟨Z1520,Z4055,Z1520,Z1520⟩,Z2161⟩,⟨⟨(R u65 Z399 65),Z2854,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1025 u5 5),Z3784,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨(R Z1639 u128 128),Z4125,(R Z1639 u128 128),(R Z1639 u128 128)⟩,Z2285⟩,⟨⟨Z550,(R u125 Z3193 125),Z550,Z550⟩,⟨Z1204,Z3918,Z1204,Z1204⟩,Z1798,Z2412⟩,⟨⟨(R u7 Z701 7),Z3386,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1383,Z3987,Z1383,Z1383⟩,(R u70 Z1944 70),Z2601⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2782,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z925,Z3627,Z925,Z925⟩,⟨Z1546,Z4072,Z1546,Z1546⟩,Z2196⟩,⟨⟨Z451,Z2904,Z451,Z451⟩,⟨(R u6 Z1069 6),Z3830,(R u6 Z1069 6),(R u6 Z1069 6)⟩,⟨Z1698,Z4143,Z1698,Z1698⟩,Z2333⟩,⟨⟨Z569,(R u64 Z3268 64),Z569,Z569⟩,⟨Z1275,Z3936,Z1275,Z1275⟩,Z1829,Z2462⟩,⟨⟨Z758,Z3439,Z758,Z758⟩,⟨Z1406,Z4003,Z1406,Z1406⟩,(R u71 Z1991 71),(R (R Z2646 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z2802,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z955,Z3682,Z955,Z955⟩,⟨Z1570,Z4090,Z1570,Z1570⟩,Z2230⟩,⟨⟨Z480,(R u60 (R u57 Z3002 57) 60),Z480,Z480⟩,⟨Z1105,Z3878,Z1105,Z1105⟩,⟨Z1733,Z4164,Z1733,Z1733⟩,Z2358⟩,⟨⟨Z610,Z3317,Z610,Z610⟩,⟨(R Z1321 u122 122),Z3953,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1851,(R u57 Z2490 57)⟩,⟨⟨(R u1 Z795 1),Z3491,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1439,Z4021,Z1439,Z1439⟩,Z2043,(R u60 Z2665 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438095 ok2438095)
