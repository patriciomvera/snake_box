import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2220843 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 1080978823360118984) (lf 3359031) (lf 141841429446674)) (node (lf 10805813397) (lf 123710025195727) (lf 123155503644696) (lf 10805813397)) (node (lf 12819226795) (lf 893005) (lf 12819226795) (lf 12819226795)) (node (lf 44535120453701) (lf 7315628093) (lf 44535120453701) (lf 44535120453701))) (node (node (lf 1433759) (lf 122060287959190) (lf 3391835) (lf 1433759)) (node (lf 14966841503) (lf 106390194929471084095537232) (lf 1966192) (lf 14966841503)) (node (lf 1531963) (lf 69826438291535) (lf 1531963) (lf 1531963)) (node (lf 120410416455883) (lf 1056895) (lf 120410416455883) (lf 120410416455883))) (node (node (lf 5838675991) (lf 1794139) (lf 3285391) (lf 5838675991)) (node (lf 15436464295) (lf 23891640418) (lf 131956831289446) (lf 15436464295)) (node (lf 140200551866543) (lf 140203773485231) (lf 140200551866543) (lf 140200551866543)) (node (lf 15906480331) (lf 3350935) (lf 15906480331) (lf 15906480331))) (node (node (lf 120407194837147) (lf 6510321693) (lf 3539321) (lf 120407194837147)) (node (lf 1417261) (lf 16108036296) (lf 1417261) (lf 1417261)) (node (lf 13758931139) (lf 9445818464107209818288) (lf 13758931139) (lf 13758931139)) (node (lf 14966972615) (lf 3227925) (lf 14966972615) (lf 14966972615)))) (node (node (node (lf 13020446866) (lf 6107586579) (lf 3391803) (lf 13020446866)) (node (lf 6375612447) (lf 140202833862863) (lf 119859250413626) (lf 6375612447)) (node (lf 16040583343) (lf 131957302051020) (lf 16040583343) (lf 16040583343)) (node (lf 128107668906183) (lf 2089087) (lf 128107668906183) (lf 128107668906183))) (node (node (lf 1812111379) (lf 6510288983) (lf 3490145) (lf 1812111379)) (node (lf 123156108132508) (lf 9445746397716005191888) (lf 128656283091016) (lf 123156108132508)) (node (lf 12752216234) (lf 132507192090855) (lf 12752216234) (lf 12752216234)) (node (lf 129207314800843) (lf 1056881) (lf 129207314800843) (lf 129207314800843))) (node (node (lf 117658348617879) (lf 122610379350219) (lf 3457393) (lf 117658348617879)) (node (lf 10994736881380318609451) (lf 1612349146651181126) (lf 139654083887216) (lf 10994736881380318609451)) (node (lf 139650796044446) (lf 1974385) (lf 139650796044446) (lf 139650796044446)) (node (lf 6376005711) (lf 3383707) (lf 6376005711) (lf 6376005711))) (node (node (lf 120407194820755) (lf 123709890977949) (lf 3391869) (lf 120407194820755)) (node (lf 15906218155) (lf 130857723322570) (lf 15906218155) (lf 15906218155)) (node (lf 12027664488512367419458) (lf 3080320) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 53331750395977) (lf 3277083) (lf 53331750395977) (lf 53331750395977)))) (node (node (node (lf 147339658756124) (lf 14832672917) (lf 3547567) (lf 147339658756124)) (node (lf 10805829787) (lf 140202699612367) (lf 131953878499386) (lf 10805829787)) (node (lf 11879694508) (lf 1957999) (lf 11879694508) (lf 11879694508)) (node (lf 128107668971721) (lf 141304358887647) (lf 128107668971721) (lf 128107668971721))) (node (node (lf 1220629) (lf 6510288921) (lf 3424613) (lf 1220629)) (node (lf 11409866915) (lf 9445746396616225063072) (lf 128657222615126) (lf 11409866915)) (node (lf 4094124077) (lf 140203907735783) (lf 4094124077) (lf 4094124077)) (node (lf 5167996997) (lf 141304358904033) (lf 5167996997) (lf 5167996997))) (node (node (lf 720660063086346376) (lf 122060556427418) (lf 3473779) (lf 720660063086346376)) (node (lf 129204227498147) (lf 131407143297191) (lf 129204227498147) (lf 129204227498147)) (node (lf 13356277955) (lf 141303419363537) (lf 13356277955) (lf 13356277955)) (node (lf 6375989319) (lf 3244301) (lf 6375989319) (lf 6375989319))) (node (node (lf 1286173) (lf 53332690034775) (lf 3539325) (lf 1286173)) (node (lf 7449485359) (lf 130857655943338) (lf 7449485359) (lf 7449485359)) (node (lf 127008023060679) (lf 1007723) (lf 127008023060679) (lf 127008023060679)) (node (lf 12396716465226540220488) (lf 3162411) (lf 12396716465226540220488) (lf 12396716465226540220488)))) (node (node (node (lf 13691617436) (lf 48934106488855) (lf 3162443) (lf 13691617436)) (node (lf 12819095707) (lf 8265145767599913156766) (lf 1785946) (lf 12819095707)) (node (lf 2523156) (lf 69826572574799) (lf 2523156) (lf 2523156)) (node (lf 8560262142083443753096) (lf 140754603065534) (lf 8560262142083443753096) (lf 8560262142083443753096))) (node (node (lf 10537312403) (lf 15101272265) (lf 3408231) (lf 10537312403)) (node (lf 843815) (lf 811043) (lf 128657893703776) (lf 843815)) (node (lf 1564735) (lf 140203773485287) (lf 1564735) (lf 1564735)) (node (lf 7315628109) (lf 3162371) (lf 7315628109) (lf 7315628109))) (node (node (lf 972865490711117960) (lf 6510321755) (lf 3424633) (lf 972865490711117960)) (node (lf 129205167055019) (lf 130857387475110) (lf 129205167055019) (lf 129205167055019)) (node (lf 1613893) (lf 141303419314385) (lf 1613893) (lf 1613893)) (node (lf 14966989007) (lf 3162383) (lf 14966989007) (lf 14966989007))) (node (node (lf 6241624093) (lf 69825498701855) (lf 3441023) (lf 6241624093)) (node (lf 7449600047) (lf 893035) (lf 7449600047) (lf 7449600047)) (node (lf 963883583378350274) (lf 8523833435) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 132505178579145) (lf 3391797) (lf 132505178579145) (lf 132505178579145))))) (node (node (node (node (lf 1335443) (lf 1080987069898670284) (lf 3408183) (lf 1335443)) (node (lf 990879889489084564) (lf 140202833862875) (lf 1523770) (lf 990879889489084564)) (node (lf 16040452267) (lf 892973) (lf 16040452267) (lf 16040452267)) (node (lf 128106595147973) (lf 1711438235333132380) (lf 128106595147973) (lf 128106595147973))) (node (node (lf 1695903) (lf 118761685827734) (lf 3277149) (lf 1695903)) (node (lf 1318945) (lf 106390194929471084095537184) (lf 2080894) (lf 1318945)) (node (lf 11585104751533025091626) (lf 69826438291503) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 120410282221763) (lf 8658083953) (lf 120410282221763) (lf 120410282221763))) (node (node (lf 118208171548823) (lf 104576584825608357357961290) (lf 3309935) (lf 118208171548823)) (node (lf 19864616998) (lf 23891558468) (lf 139653412798566) (lf 19864616998)) (node (lf 140200551866527) (lf 140203773452495) (lf 140200551866527) (lf 140200551866527)) (node (lf 14027432133) (lf 3449251) (lf 14027432133) (lf 14027432133))) (node (node (lf 120407060603027) (lf 12839366271999406604316) (lf 3187075) (lf 120407060603027)) (node (lf 7315234859) (lf 1925227) (lf 7315234859) (lf 7315234859)) (node (lf 13758963909) (lf 811091) (lf 13758963909) (lf 13758963909)) (node (lf 16040714439) (lf 3162395) (lf 16040714439) (lf 16040714439)))) (node (node (node (lf 145140366901257) (lf 1810649) (lf 3440955) (lf 145140366901257)) (node (lf 2080595991) (lf 140202833862815) (lf 123157785346106) (lf 2080595991)) (node (lf 8781505959783715651750) (lf 131957302050988) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128107132035269) (lf 14093889002893577404510) (lf 128107132035269) (lf 128107132035269))) (node (node (lf 10403094675) (lf 5973401673) (lf 3514795) (lf 10403094675)) (node (lf 123156108132504) (lf 8302034753247350751392) (lf 139651399532616) (lf 123156108132504)) (node (lf 12752216218) (lf 140203907735787) (lf 12752216218) (lf 12752216218)) (node (lf 129207314768067) (lf 1056865) (lf 129207314768067) (lf 129207314768067))) (node (node (lf 117658348609682) (lf 122610379350171) (lf 3482023) (lf 117658348609682)) (node (lf 102816082665643) (lf 1612349146651181094) (lf 102816082665643) (lf 102816082665643)) (node (lf 139650795946142) (lf 13577380161132323242064) (lf 139650795946142) (lf 139650795946142)) (node (lf 7449747535) (lf 3227913) (lf 7449747535) (lf 7449747535))) (node (node (lf 120409073901723) (lf 14832853197) (lf 3416479) (lf 120409073901723)) (node (lf 15906250925) (lf 130857723322538) (lf 15906250925) (lf 15906250925)) (node (lf 127007083520195) (lf 25233981528) (lf 127007083520195) (lf 127007083520195)) (node (lf 62127843418185) (lf 3277089) (lf 62127843418185) (lf 62127843418185)))) (node (node (node (lf 1417373) (lf 1810581) (lf 3178821) (lf 1417373)) (node (lf 12819112095) (lf 140202699612319) (lf 139650460008506) (lf 12819112095)) (node (lf 16107577518) (lf 62129856929895) (lf 16107577518) (lf 16107577518)) (node (lf 8560262142083443769540) (lf 141304358756543) (lf 8560262142083443769540) (lf 8560262142083443769540))) (node (node (lf 1677893651) (lf 15101272279) (lf 3457381) (lf 1677893651)) (node (lf 1368103) (lf 843875) (lf 131955757547606) (lf 1368103)) (node (lf 499771) (lf 132507192058063) (lf 499771) (lf 499771)) (node (lf 5436448837) (lf 17249059056) (lf 5436448837) (lf 5436448837))) (node (node (lf 972865490711134356) (lf 120960977551514) (lf 3252619) (lf 972865490711134356)) (node (lf 129205167038635) (lf 130857454854342) (lf 129205167038635) (lf 129205167038635)) (node (lf 13624713411) (lf 141303419347177) (lf 13624713411) (lf 13624713411)) (node (lf 7449731143) (lf 3260685) (lf 7449731143) (lf 7449731143))) (node (node (lf 1946378261) (lf 69825498701915) (lf 3359103) (lf 1946378261)) (node (lf 7449468971) (lf 1941613) (lf 7449468971) (lf 7449468971)) (node (lf 127007486173379) (lf 1007707) (lf 127007486173379) (lf 127007486173379)) (node (lf 123709085573321) (lf 3309867) (lf 123709085573321) (lf 123709085573321)))) (node (node (node (lf 385055) (lf 47834326425623) (lf 3178833) (lf 385055)) (node (lf 14966579355) (lf 9371954918370892693662) (lf 1835104) (lf 14966579355)) (node (lf 20804255782) (lf 69826572574767) (lf 20804255782) (lf 20804255782)) (node (lf 1663051) (lf 140754602934462) (lf 1663051) (lf 1663051))) (node (node (lf 10537345173) (lf 15101272217) (lf 3457383) (lf 10537345173)) (node (lf 6912532515) (lf 7181492323) (lf 131956428636256) (lf 6912532515)) (node (lf 8523341883) (lf 131407411994831) (lf 8523341883) (lf 8523341883)) (node (lf 14027432139) (lf 3187075) (lf 14027432139) (lf 14027432139))) (node (node (lf 1269787) (lf 6241869901) (lf 3449251) (lf 1269787)) (node (lf 129205167022243) (lf 132506789404873) (lf 129205167022243) (lf 129205167022243)) (node (lf 4899512387) (lf 141303419314353) (lf 4899512387) (lf 4899512387)) (node (lf 13893198023) (lf 3211535) (lf 13893198023) (lf 13893198023))) (node (node (lf 10805813403) (lf 69825364451407) (lf 3473791) (lf 10805813403)) (node (lf 11879702699) (lf 925805) (lf 11879702699) (lf 11879702699)) (node (lf 1035941177416278210) (lf 8523833403) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 132506252353741) (lf 3424565) (lf 132506252353741) (lf 132506252353741))))) (node (node (node (node (lf 1597587) (lf 6107619411) (lf 3424567) (lf 1597587)) (node (lf 2214846487) (lf 123710025195679) (lf 109963645616186) (lf 2214846487)) (node (lf 12819226791) (lf 132507057873101) (lf 12819226791) (lf 12819226791)) (node (lf 119311039013063) (lf 1711438235333132348) (lf 119311039013063) (lf 119311039013063))) (node (node (lf 1695919) (lf 122060220711062) (lf 3318163) (lf 1695919)) (node (lf 1297054836638056472) (lf 106390194929471083827036192) (lf 117661166649416) (lf 1297054836638056472)) (node (lf 11585104751533025091610) (lf 110620845065368920025317422) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 129207314784459) (lf 8658083937) (lf 129207314784459) (lf 129207314784459))) (node (node (lf 118208171532435) (lf 104576584825608357357895706) (lf 3375473) (lf 118208171532435)) (node (lf 19864616968) (lf 23891640388) (lf 131957099724906) (lf 19864616968)) (node (lf 105015844126878) (lf 140203773452463) (lf 105015844126878) (lf 105015844126878)) (node (lf 14832738501) (lf 3482023) (lf 14832738501) (lf 14832738501))) (node (node (lf 120409073885339) (lf 15101305051) (lf 3219847) (lf 120409073885339)) (node (lf 4094042157) (lf 109412288176133265261609034) (lf 4094042157) (lf 4094042157)) (node (lf 112163609419970) (lf 203417839222866) (lf 112163609419970) (lf 112163609419970)) (node (lf 16040845519) (lf 3195163) (lf 16040845519) (lf 16040845519)))) (node (node (node (lf 1245321) (lf 1777813) (lf 3522875) (lf 1245321)) (node (lf 6375596055) (lf 140202699612375) (lf 126456320278586) (lf 6375596055)) (node (lf 1369155862660497452) (lf 130307833036972) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 128107668906181) (lf 14093889002893577404478) (lf 128107668906181) (lf 128107668906181))) (node (node (lf 10403111059) (lf 5973401625) (lf 3375461) (lf 10403111059)) (node (lf 1335331) (lf 9445746397716005191840) (lf 123159664394326) (lf 1335331)) (node (lf 12550750362) (lf 132507192090831) (lf 12550750362) (lf 12550750362)) (node (lf 981897982156300482) (lf 8657969249) (lf 981897982156300482) (lf 981897982156300482))) (node (node (lf 84122774184073) (lf 122610245001371) (lf 3359091) (lf 84122774184073)) (node (lf 129204361732267) (lf 1612345298024710182) (lf 129204361732267) (lf 129204361732267)) (node (lf 4765294659) (lf 13577380161132323242032) (lf 4765294659) (lf 4765294659)) (node (lf 5302214727) (lf 3178765) (lf 5302214727) (lf 5302214727))) (node (node (lf 120409073868947) (lf 14832853149) (lf 3441021) (lf 120409073868947)) (node (lf 129754184655018) (lf 1071986469458493610) (lf 129754184655018) (lf 129754184655018)) (node (lf 118211393167559) (lf 3080280) (lf 118211393167559) (lf 118211393167559)) (node (lf 62128917192777) (lf 3391779) (lf 62128917192777) (lf 62128917192777)))) (node (node (node (lf 1679517) (lf 1613973) (lf 3227973) (lf 1679517)) (node (lf 14966595743) (lf 140202699579599) (lf 1638472) (lf 14966595743)) (node (lf 2523196) (lf 69826572574827) (lf 2523196) (lf 2523196)) (node (lf 7969930299079227113608) (lf 140203773386943) (lf 7969930299079227113608) (lf 7969930299079227113608))) (node (node (lf 1243008891927830546) (lf 14564384969) (lf 3539301) (lf 1243008891927830546)) (node (lf 319523) (lf 876643) (lf 139652339056726) (lf 319523)) (node (lf 499757) (lf 140203907735759) (lf 499757) (lf 499757)) (node (lf 6241787981) (lf 17249059040) (lf 6241787981) (lf 6241787981))) (node (node (lf 972861642219094152) (lf 122060489179290) (lf 3375481) (lf 972861642219094152)) (node (lf 102816082649251) (lf 130857454854310) (lf 102816082649251) (lf 102816082649251)) (node (lf 13624729795) (lf 132507057856721) (lf 13624729795) (lf 13624729795)) (node (lf 14027448523) (lf 3293453) (lf 14027448523) (lf 14027448523))) (node (node (lf 4093911069) (lf 69825498701911) (lf 3383707) (lf 4093911069)) (node (lf 4228243495) (lf 7584194667) (lf 4228243495) (lf 4228243495)) (node (lf 127008023044291) (lf 1007675) (lf 127008023044291) (lf 127008023044291)) (node (lf 132505178595529) (lf 3309873) (lf 132505178595529) (lf 132505178595529)))) (node (node (node (lf 647199) (lf 122609976533143) (lf 3342673) (lf 647199)) (node (lf 12819095703) (lf 1843297) (lf 1884262) (lf 12819095703)) (node (lf 20804255766) (lf 69826438324327) (lf 20804255766) (lf 20804255766)) (node (lf 12175256455500821782594) (lf 140203706269886) (lf 12175256455500821782594) (lf 12175256455500821782594))) (node (node (lf 85772108734610) (lf 14564270233) (lf 3391851) (lf 85772108734610)) (node (lf 127005338427555) (lf 6913024035) (lf 139653010145376) (lf 127005338427555)) (node (lf 8523341871) (lf 131407411994799) (lf 8523341871) (lf 8523341871)) (node (lf 13758980293) (lf 3219847) (lf 13758980293) (lf 13758980293))) (node (node (lf 10404224882845128286226) (lf 6241869853) (lf 3473785) (lf 10404224882845128286226)) (node (lf 1053944579064430763) (lf 16108036326) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1459208065542299714) (lf 9445818464107210014896) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 14966972619) (lf 3293455) (lf 14966972619) (lf 14966972619))) (node (node (lf 10537361557) (lf 69825364451359) (lf 1245208) (lf 10537361557)) (node (lf 12819243183) (lf 7584194637) (lf 12819243183) (lf 12819243183)) (node (lf 1035945575865442498) (lf 8255266875) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 132506252353737) (lf 3473717) (lf 132506252353737) (lf 132506252353737))))) (node (node (node (node (lf 1597603) (lf 6107586627) (lf 3359035) (lf 1597603)) (node (lf 4228128799) (lf 140202833862871) (lf 117660227125306) (lf 4228128799)) (node (lf 16040452263) (lf 132507057873069) (lf 16040452263) (lf 16040452263)) (node (lf 114912455614601) (lf 1711438235333001276) (lf 114912455614601) (lf 114912455614601))) (node (node (lf 13825851550) (lf 1777753) (lf 3440993) (lf 13825851550)) (node (lf 88521290514584) (lf 141302345490593) (lf 123158724870216) (lf 88521290514584)) (node (lf 105015911211163) (lf 110621361578709332567638062) (lf 105015911211163) (lf 105015911211163)) (node (lf 120410416439491) (lf 8658083953) (lf 120410416439491) (lf 120410416439491))) (node (node (lf 86871620378770) (lf 104576584825607806998102042) (lf 3441009) (lf 86871620378770)) (node (lf 10994520702001000833058) (lf 1892455) (lf 139653681234026) (lf 10994520702001000833058)) (node (lf 139650796044462) (lf 8855513644349823500462) (lf 139650796044462) (lf 139650796044462)) (node (lf 8707854109071898132676) (lf 3547567) (lf 8707854109071898132676) (lf 8707854109071898132676))) (node (node (lf 102815008776339) (lf 123709890977997) (lf 3375485) (lf 102815008776339)) (node (lf 11879686315) (lf 109412288167125515646877738) (lf 11879686315) (lf 11879686315)) (node (lf 56630687899719) (lf 25233981528) (lf 56630687899719) (lf 56630687899719)) (node (lf 1712209) (lf 3244315) (lf 1712209) (lf 1712209)))) (node (node (node (lf 1638537) (lf 1810629) (lf 3350935) (lf 1638537)) (node (lf 6375858207) (lf 122610245099679) (lf 128655343566906) (lf 6375858207)) (node (lf 132503030849709) (lf 131957301805228) (lf 132503030849709) (lf 132503030849709)) (node (lf 128106595131529) (lf 14093889002893577273406) (lf 128106595131529) (lf 128106595131529))) (node (node (lf 84672462880915) (lf 6510288969) (lf 3391845) (lf 84672462880915)) (node (lf 1306097770826088483) (lf 9445746397716005126304) (lf 126458199326806) (lf 1306097770826088483)) (node (lf 104466155389082) (lf 132507192090799) (lf 104466155389082) (lf 104466155389082)) (node (lf 1053955576194228418) (lf 8657969249) (lf 1053955576194228418) (lf 1053955576194228418))) (node (node (lf 88520954912905) (lf 122060556427466) (lf 3391859) (lf 88520954912905)) (node (lf 102815948431523) (lf 128108608413863) (lf 102815948431523) (lf 102815948431523)) (node (lf 5033730115) (lf 141303419363561) (lf 5033730115) (lf 5033730115)) (node (lf 7449731147) (lf 3195149) (lf 7449731147) (lf 7449731147))) (node (node (lf 837756402579759250) (lf 1826911) (lf 3473789) (lf 837756402579759250)) (node (lf 4228259887) (lf 129758144315562) (lf 4228259887) (lf 4228259887)) (node (lf 127007486189767) (lf 1040507) (lf 127007486189767) (lf 127007486189767)) (node (lf 12396644407632502292552) (lf 3457321) (lf 12396644407632502292552) (lf 12396644407632502292552)))) (node (node (node (lf 1679533) (lf 120960776175764) (lf 3342663) (lf 1679533)) (node (lf 10671579287) (lf 140202699579551) (lf 1753174) (lf 10671579287)) (node (lf 20670021652) (lf 69826572574823) (lf 20670021652) (lf 20670021652)) (node (lf 8560226109437932765320) (lf 140754603065566) (lf 8560226109437932765320) (lf 8560226109437932765320))) (node (node (lf 10268876947) (lf 14564384921) (lf 3359079) (lf 10268876947)) (node (lf 6912598055) (lf 811075) (lf 126458870415456) (lf 6912598055)) (node (lf 499741) (lf 140203907735727) (lf 499741) (lf 499741)) (node (lf 6241755205) (lf 17248944352) (lf 6241755205) (lf 6241755205))) (node (node (lf 972865490711134344) (lf 1810525) (lf 3408249) (lf 972865490711134344)) (node (lf 129204361715875) (lf 127558852591782) (lf 129204361715875) (lf 129204361715875)) (node (lf 111063963566275) (lf 141303419347121) (lf 111063963566275) (lf 111063963566275)) (node (lf 14027448519) (lf 3326221) (lf 14027448519) (lf 14027448519))) (node (node (lf 6241361941) (lf 69825498701903) (lf 3408255) (lf 6241361941)) (node (lf 7449468967) (lf 7584194667) (lf 7449468967) (lf 7449468967)) (node (lf 127008023109831) (lf 8523833451) (lf 127008023109831) (lf 127008023109831)) (node (lf 132506252353743) (lf 3375413) (lf 132506252353743) (lf 132506252353743)))) (node (node (node (lf 148439304618014) (lf 122060287959238) (lf 3359067) (lf 148439304618014)) (node (lf 14966579351) (lf 53332690051153) (lf 1917034) (lf 14966579351)) (node (lf 20804059158) (lf 61030076833839) (lf 20804059158) (lf 20804059158)) (node (lf 12175328513094859710530) (lf 2105473) (lf 12175328513094859710530) (lf 12175328513094859710530))) (node (node (lf 1237015) (lf 1008925627905540248) (lf 3162479) (lf 1237015)) (node (lf 11678310562) (lf 195720318304324) (lf 128658296356966) (lf 11678310562)) (node (lf 8523341855) (lf 140203773485263) (lf 8523341855) (lf 8523341855)) (node (lf 14832738507) (lf 3227907) (lf 14832738507) (lf 14832738507))) (node (node (lf 10404368998033204142098) (lf 6510321741) (lf 3506553) (lf 10404368998033204142098)) (node (lf 1053944579064422562) (lf 15638249672) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 13490495683) (lf 8892402629997261095088) (lf 13490495683) (lf 13490495683)) (node (lf 16040714443) (lf 3326223) (lf 16040714443) (lf 16040714443))) (node (node (lf 14832345243) (lf 123710025195735) (lf 117657945423896) (lf 14832345243)) (node (lf 11745452199) (lf 7584194605) (lf 11745452199) (lf 11745452199)) (node (lf 1646665) (lf 8255283261) (lf 1646665) (lf 1646665)) (node (lf 1008921229322191048) (lf 3522869) (lf 1008921229322191048) (lf 1008921229322191048))))))
set_option maxRecDepth 524288 in
private def p2220843 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x10cc2378383036a0a7c0f7416983a205340d9816904ea07ba0f5c479086209ca072c31705660e8c1b782fb01ca0e2c23c847b086210ac2a282be81cb039417d8181888e10c427840e5862e0acc1d1836f05f60d2c1a681eb03020afc216843308e611bc1c68383070a05241eb807901ca0ef20a4c31707460bec07a80ef02920c2c1a64047812e011a1ebc1d1011e133a1e9c4e7022d0f2623383ed04850efe1eb847086cb060c0a88164862b110c28e831485ff10cc1e94131882a0f4203ac42700ea04c41e642a185fe0e12139c2fb09e1098e0a981bd02c907a625381168393093c04d8252807b01f4015803c8247018c0044115860613c2079c0390105038e0dd81fe806b00d4251408b845212d201ac49b006a126412c827308b2119c23983ea806b00d4251407385660b0a01ac0350935017e13183bf084500d609d812108a600d40998072806b0904099808b08da119c1fd83c908e6045c092838f005209e402f83e707c203cc01a408b848204cc22c825f01c60e3c23c847707f610142048125022a022c08e40738a8211b423383fb079201ca079c27704f204cc071846d08ce0fec1e48473022e0494091838d00660f6a071c27704f204cc22c838504be038c1de84cf01e60e3423c847707f6102408a812481e704cc079812308160fec27e413184be07a2052c3bd099e09dc09881c904be02941524115822a045c1df802907d2017a071c11501c6101c1fb413184ee04c20b8c2db02e103de1b2842d058103c607880f7018504c60e482a0822b04c408a456781a20baa039c11700e604921e3c3c702290f6e07983da8acb0774299400184120002062c10d0189158e1c58479099b0f941b441e983d20a82244c0b909990fae0908488814b02941df83ea8ac30acc208448988c60dec1bc84888abf0334176455d852a0a5c013455b81b604a22acc103020e02c22abc0bd05b1155606d83d905d5154e1ec82e88aa30b6c169454f86ea0dc42474049813e01222a6c1e102f9133615d84cc88c7118c241447588ea152e17c84c6895b0c4c1724481813601ba23ac475098d11fe17c82be88eb0ad415f446b85f60be4262446382760e3a230c34f06a60ba2229c37506de124a227c09f009508b622784ad045a1202210c26b0841114607382ea889f08a4118847e889b0b5416c818905c1086e10d811e88830ba420f830e884309241368019083f0ba407482f0881f0dc42304011881e00421dfc441077d0006229800087c3114c1f043cb88a60f2a1f8c46307e11046235844e815f11ac057440d88d61082204c46b08110d9623a836487db11d420f43d7882210321b2c44d06c90f4e2288364815f0fb4057401187ae00421e8c3d100210efe1e9801080030efc00043bb87520eea27ac36f09e913ce1b884f28a6706f4299454982ee0b622a3c1a905d115160c0834a88b706a419d82e8888b11141b543fb88b60fea21ec46b0879150e065810a888b111422b43d9860a0c1c00c401f87b2007a2a0c2610a7f04dc1c3442581f203dc08d43d5802210941ea441588a61052234c37304b20e0a222c46b08d20e1215ec0bb057a0b2a21bc28d07390c2e222843686130c2400b830a8a7b0b0416282b702b9052615983170595051e0a48021028d01d6236842704c20e1c03a82a28a770dac2738114889f113c1b24539866e14de0a083988a6b0acc15a84be87b3118c1ec453382a606ba298c3b7072d10fe231843e8a5f0dc417c83828a5b0dbc1c144d386720e5a218c45b0861112e11a84d288930ddc1c6442b88961122214c42b085114a6002806d0a5111661ba8133070d0eee1b482fb0775111623a844483db0ebc11781ed07860d9a0f6c3af03da08bc150431586ee0c52202c45b08090f0e1e18458862b0c541c541cb83960b02295c4e9058114a60d782548a4f07b41a544cd863a0b2a230c2f90709110e15a82f5057d0f3e1e7801e879b0f3400843bb899a11621dcc3bb07710f7600f832507ba1094221441988c610621ffc0bd05a90f7e16d82d4878f0ffc1e38368839713a41b341c98392072a1e3c3c708c10f0600f83c107bd149609981248a4707b4152452186420e2a28fc06d025d1476239842c894f129c1fd451b85660b3228cc275071d145e14a8343072d05c60b882d288cb041401343c38786109a0e5c1cb07150fe623583f8885f09fc11043ef88d610ba1f2c3c308b10f8e23183e287b7007c02f83db08ca0f921e2c3c507dd145619883988a270e1c288c4570a1f11ac234450d851e0892285c26504a114261e383fe8a0f115c23583f902310ff621983fc88e711d4239450589f61152281c45908b6111a280c28d0449101e09183c98792101a27fc45d06d9088e0b882350445139e27383f889fb04cc08a44fb88ea10da278c2b30581078e0f184f089f30d140f1802689ef036c17844f587420e32279c2b505f20b92278c109004d13be27084ed828204aa275c1430282009a274c42f09cf11ac22b443b889610ea272c143052e0e72219c3c50865138e05c811a89c30a4c26fc291004d137608280b089b70cfc01343cf87b60ef600883bd079d0ee61dc800089b3046c22a840188ea100226bc1a909ab0a4412744d382e2087a268c1a702ad133e1ed801e899b0e0c253c3c308d9129625384ad045e1292253c2290456129a265c07d0031) (ReplayFast.packedGroup 6 0xca417440738182015404d813b031a062c2da815907560da422b83ef07f213f4039848c8293159c004413b8182015416f809b85b60f5c131846080fb026c015405580aa05640c7826f027609fc0e582db07ce0f8429a807d096a11d42a584c3085a02e40a484fb0802086c16641cb80aa063c09d815904fe09bc0e583e707c1072e25584b508ea08ac217413b831e09bc02a807d02b20bfc0e582db0a6a04ec2d343e180fa04ee1b4845708aa0fbc239813b071d072e17f81cb006a1214117848a827704ec1f0442f886613fa154c18d03160aa21f0c47f091d063e0c78265049e09440e28533037a07540c68023004a0fa4155807b003201bc00180df0b210f6e119842e851f01a4013418f80aa0f9c0ac81c505b60a3c0c7808a851f060c0c6821e838b098c0b281c5049d063e03e836908ba115421d847308020a3c231813b0b4a0f6c28c8447097101562d9818d031616d40c183e1031e030402a45b585060ec413282a880ab0ee4149820f075605642ce802b005a0154116859e8b67030416f815905b60cc41cc8437073e0ec4252859f8b3e127a2c2c52f093d137e0a084de89bb10c4004414b8142052a263c585097d0eae1d5849a87c30a3410f4147800a06ac0a3426984d200620e5c2ff006a123c17c82b503950df608080fd01d9051e0a382548297008c04c853304a9030610780c0828f01fc04c806e818303042d7837d029503062d780c106fa137a0a2c417001103060608147028a105c2058008828b16bc0a2837d8212051a1bdc59d062b01b400441dd804e077402c428f851e12320f7c49f092e125424e81ef0941051e0a380c10b3a01b418a8065024e16bc1bd814b01fa00240b084dc86f7050426a8026862b054c00441ff891e121c245849104ea0c520a3c1ff028d0dde0c1815102f107fe2ce809906ee0a441ca8393050607fc013813901fa0d8402d81590aea153c1bd846b02490dee24783e1092107fe0c581c303fd0dde2ce8099049e14cc012814480fb01f41bd8377091d01f6249837d098d00ae015807c8b63070c1b044dd81da0062060c0c10b5e13740134595874216522d7c0a10132094226ec10109b9132626383e1099116ae06a80b08b43050c01341098212040417544e7886611741b4407d80fa01ba17fc3a105fd030606084bd804a008c0a242c387de0b0a17fc3ab09790b0e29a82c28183168406084e68117022c25e83ab06ce13a423a40c185fe009400384d50342059416d80c10b5516b61d882a88b57049c05845a982220ed41b045a7897a152c1d5830a8b4b12dc13a84ae8b47030405845a185fe0194093802505c2058c2d080188117022c25e45a1822603b22cfc2b50809154e00c81a50aa500b604b802d00951416165850506d10ea61d482fb0395167617f853304a50efe19c839c824b04cc21583bf0249147611a851c8b3706ac174459982ea00222cbc10705ad16561d484c88b270edc1cd456b850a15aa2c8c35b06a603b22c7c251049e01940d2801881af035c013458d86b20ab2067c0cf0251162e1cc839b020607940134589865a161e19780268b0b02e426cc4d906d1160e03280188b030cc41ef82d302de11922bfc2b3057d15f6136826b00310fde15a83f68af702e425b457984aa1404127857780fe119a2bac3a9075612ea2b9c3a9094115c60a0812902060e722b7c0b9059915b60ed8155035915ae0d2801904d201841284569868a0e72233c09708cd151610582508a570194096451d82da087a273c023004a052a253c335072d0fc60ea80e287db039c08843dd808a01a401741e181420b5416981e108c9031e1e683f1018d073e23983ed071e0e2c12180f9039e0f72244c0bd016111fe15a847e88f706fc0d74479813a051223bc255049e01fc0374471832605540be446f85f61242233c02d00dd116606a8128889307540dd8202874f036409443a582120d1a083c107004d02961d2836f01490c5e1ba8316862b0e9c18a442b86ea10aa223c31d0891110e19c82d88837076c20d4047805a011a218c037005d07a61ba813303d110ae0998384884f036c17542f5856a0bd40e543df86620f7a211c32309ea03d4165c2b30595106e0aa817a882f01b4128440b8356093a203c3a706cd10161b384e905850fee036812c87ef0be416041178266045a02cc06d04a5015e02c8057006e012a1f5c17d02aa0ba2147c4930912123a103c28f00d20942000c20700010fa60fe823905510f9e1d084a287c30da4274844285ff0bfc12843db89c612ba189c33d06250f5e19c8398856f04d429d415b82b60adc16143c1849e07941744089810e02241c743b9873a0d3c1cd43a3828204a20e8c1d105910e3606c8141025d07a60f48384869b02fc16c413f839e091a046c13f023a02341c742a186020b140db8382833b04d4150414f829e06721a5c4550802047a18bc133088904f609e842507190c4e06c82ea861b0ca40b8430b8a560da215cc2b705720ee20f7c167057607ba17fc1dd04a50a7e04c8144812b025405441ef86260b220f5c01500260c320dac06504a506ce074812c83030d2c281836882d30244155414985fe0afa072c13506060e12047c2fb05660c5c04782c908720fbc278408f85f606041b783a3062e07ac1c581d101ca0e340a4808f05660bec1a5801f0782106c20b8169057e)) (q (ReplayFast.packedGroup 6 0x6a40fc41bd834206f20ecc3d903b1002e005849f06d20bbc22b430586d2115c287852e85970da422b83f909fa0bbc24742bf894a0d9c23f80b684630da401cc4570a1e1612005c03907b208c4032800b060e09b400884d704a60a4c06781ab004e0ac60a0855b001108c601c82f306d2115c28780c18856030424640b788ae143c02cc42b090500e600580b7056208c41498283052200d416f8027014e016400482bf0072116a15fc32b06fa0e62158c00b016e09de1958396816f0b7c00583b1006a02dc1488293014e08c402c802701e2002413b80190073018c01c8217010608f40554277819a1642118c293052215f4124842d004d02de078800b065602dc20584d704a204ec0538122816f02dc12b836908ae143c1e940b7801608c42be858f019e016426b8293016d01660d580588463002c19580d305d507f614683968017002c16e41f9883e00420f7c4b7045212ba063c31f018d002e00584a2836b03ec1b041158a56019407ac1010255002e1f3800a818b0f64197855e809b156c0268009060e0f640d5857d0369029e0ec80a6816f0024053c027065e01ca040c1ab083d01362ad859b001100462be858e80170b7c18e8349016e0044183835306aa0f642be804d093a002c16f404d85e608e41588081042e05641b4845707de15fc24e4011893a0c7402680b705be0d24005c36f02fe0da42b1845708ba115422f832106460fbc28783c508e610a424d85410542039400883d507a208c41fa83cb00160312026c03505be07f411c8265014e07bc10b827f050a161c1f5807305d206540d5824d001a013426e40b7816e1272078c305034a07e40b1826b038d030627384f0816f0dbc1b4845d087602dc22b83ef0a1e0b7c18e826f014e126c08a81f104ee09e426785410779029e11c82650a160fa406081ef08160d4c1a7807b012200d40538073042e00dc00440ef81e213d407780f5018502de05b8323059506e60dc82be83e3143c1f783010afe06dc296401180220ef420e84cf03e20224152431d893e127418e80b90a090dde048807b014d0cb613283e885df0fbc1fb4269887a143c297826909e501fe03f8254855b15f412841a7834e13520d1c251049e01940d1801884d3095c0cd824e84cf01ac0954191855e064415641e584ce09a20eec109074d07660d4832d05d10726036812a834f069c00441c3834e009a0b2c02700d609520b0c0cb0251054e254822f0971051618a812a806b083c01a410f849604aa045c10f01d900d601a81530116093a060c58d0555022e060808b050600d40a9828d00b2057c25281590b3d022e0ac80350116054c02c84a304de0f82060c3e705060eaa045c03502ca00d40a9808b03920a44013815101820cdc0a282d901fe14540a9825300ca05840dec5910031022e01a808b02cb057c170408b806a054c0e4825301160d6c0328161003203b4065802705020ed2045c03502a6094c0e480650182022c0b0801881170594087808b01d90596013816501ce04a20b2c1d903ca0d820a2c15f05bd022e06581030b62006202cc1c905de026c013403580b20b7c0458035018204a409580d300ca0512067c29300da0e340ee408b806a033c2b2825300ca016404580c109260b7a0a2c1630031033e01a808b0182033c1278251037a160a045c37b0069016604580350182156c01a80c1028a0164126812a80b301640044145828a00d2045c03509560b6c0e2826303920164045800902ca005c2378281066600940e1848481170b6c131805909aa0cc4146837701161382255c0350182167403680090b3a0194170849382c611d206dc0db025d12162d482e088ff0be424f4475819e0062237c027017a16ac0134463850616b222dc32b0aa5114e03e859d0a66008c01544338682009a1e9c38706ea120a1c3c133070d0f062a7846b07050bbe0d483c083df06a4140824e831b009c031842e826704cc241418b88ba10ec0f74123824610ca0b4c0270117155c004405587a60da201ac03504ca015414281c504a206340c5816880ab015404582dc81370ba408182ee8117022c01a809b04fe0a041bb8027067a0bac223c0ff05b1026e02a808b006a111c132809b0389111e132828309ae07141278251031a062c0d282ab012201ec219c027085f0e4400c442d8682157a1d9c07300110e461a080cd05d50b3617d842a806b022c02a82e105ba060c0608159059a0e442ba80348723116c1eb82930722110c17580ff004d0b36045805505ba15d40608159077e00d2153c4e7058900d61b4803508ae11bc1f782c48117083c045422b8856123a0c7c46b06ce115c1f782be8117015416e80c102b208ac045826f031d022e1708183031a056410f809b011508ae0ff828309c20d1410dc3b7073107fe1ce8149049d072e13f821e811f023c250418f8b2a0f84264414983be14ca04dc3b30551022e04581ff05fe00d2039c0d705d50156107807300aa026c0c5821b042a0524188834f031e09bc14281ca831f060c0c683e7043e0aa40c7414983920694010813b04a2027c142802f029216a209dc06100d204ea10dc58905d20bac0d481a501ae0854013800901f603341b08019076a018c12882a70105072e1f380350926114c2b1418f806a121c245849308a609d42b1413b8292006203ec24f00fa094a04dc26305be) (ReplayFast.packedGroup 6 0x93c128841b008e0afc03f824f019609440358065082e0484003819b01aa04e401381a1034e006405680e1094a0dac22b843d0a1e0fbc29a81b1037212742638371081e0be427982e700f2031a06ac07f049e09440358065082e009c0d08475034d011e1f08225046e011a065c0d5066e001c005807f049e0094071825100b6032c1ce813901fa0d7c06ec2f304950356012807f000e0edc19783968197032c1d140bf893e0be424e8367016313a42bf407f85060eac141828d000e12941b5845d0876115c29a82ef097e12c40b384a880b30ee41b3400f804e03542758128800f003c00381e5017e01fc14683bf01620e7c06e825704da0f640848027013a0884113836708ae143c02c838706fe14ea06ec07f077e051c19c824f04a20df40d2809906a601ca05fc007001e0a341df80b1028e0714154826507b6142c119809d063d02c619c828d085a07e42728026800f003c1468007066210dc0588021072502c600780b1000e0cc405f80dd051a0dea06ec43708ca0a3416c817506aa082c11040bf800e02c4007833103fa0e7c21b8139051a093c128826300b602640158217044e08fc1b340b1800e003c198828d085a13940138177044a087c11b8097808e1512003c00f051a04bc1a18345012e09ac01380b10132027410083eb0a1a001c2cc40b1801e04141468592812f04bc1a28343017e003c146824f04a2009c10380970a1a05d400482d1069e005c06e80b0825f003c170812f02ee0b4a097c28d0742078c21b40bf801e0414170828d085a05cc0978343037e02fc1a181bd09f20b5a097c28d0a61041614683db0a16072c04b817702ea13e41aa84eb086d02fe1db838c801f06ec00782650506142c26b840b077e02640bc84650885003e0dd8339025e003c1df8397028e0aa403f817908860b4c232810506a6026417582ad01a202fa154c3390a61003e0dd8339025e0a4414984e108420aa40078339063a06ac0bc844308ca03fc1eb835305d50c7619e846102020f5a154c291052611bc0dd8339084204bc1548179000a06ac20e8253002a1202154c2e1020d06ee154835b06b20994285824f03360df41cd8569073a0e7c1d883110686054418e845706ce089c0dd82aa877314441e043a1804612aa1bec24f0346094404c81e285530d6c09782e106620ee41cb839f0552095c1be40df8006037a1c9c02301320fac12a800702aa0d321bec331072e0ec41c942a98272094402d8369047f115c204837d0905054621e82a880a30d14298400f890a003c002847b05a601f41298151042e01bc016823f00f601421c9c4a5075600e21acc3ab06b10d6e14183ab06b507ae01a859d03d601ba1adc28306b312941b384570a1e04bc2c2805907020f1a17ac42b05ea123a167c42b0915092e0928482825f04bc19c80d909c207e42d083be8363129401c412f87420cc4097842d07260ee40a18397076206c412b84a5073e00e20dec3e9004d06c6127825100ca049c0de8026825f092c149829108de04bc270800900da03d2097c3a107260cc40d884e10a2a0d6c1a98359059e09340aa8447025d0b3e01a815704a6071c16780650a8600621d0c2e1072505ce21681c504c605cc0b24393872610b41d08331072e0e741cf83b10286009c25781a3049d12be25284ad84ae00e601c836a87430e4c1d0842d04ca142c127806b0346009a1d0c3930a620d0c21683b707410e4e1488293095e0cc425680270726107c09442b5898a0ad418544af85220a4c14183b7095d0d561aa81af07d60054233448585220a4c242424b849613ba257c4ad068a1382256c537004d12ae1ce809907d609540aa82d286f70d0c1bd40df81be03b222cc0270012050422c449385220cfc0fc448582f2041a23dc1a302aa041a19ec33d05e111be003802702f20d142ab4453868a00240b582d2885b05042b44173868605cc169441f81fe040c16a40d381a60c1c175441d801206ac22041bf80da105c0df852883c7041c23281e305a90fa60b984d085af165c0b4410785ae041c16941a383be076c169416183b6064a096c1610031032e20b80d50196068a047c08f093903d607a812c82db087c11083e902da011c1f5c25508f609421f4c21f04420554023825487c3087c20d824e8347068c004416782ce15ba1d0c027071b0a4c158c1430735036e013814301b50a5e27580db028b009c06cc0d900da0e3206dc06b01b6008414981450356059206cc34101b20ac40d582f0822b0454054418d80d206320f8c3a103e1079619c81fd07ae145c1cb8297004e04041788109038211942b682d8839f0de40e7418d83ca063203fc29100fd0f2e1088452874f0a342bc43a585b61602062c0130189033e0678416839708cc0e54147828e102a1bec3750a4906c605084de829f06c40a7437b897a0e72100c005069e09520ddc1bb04010b7e110821f08360d52154c4f3093d0646154839f05be06441d54355849e15dc12a434f83be06ba197c3a507350bd617a8490837306dc0dc4323804600841a341e5867e151a091c1e50ad6093a039c07302450aee15d84ac8553002c16e419184ca142c1548191012209942858239063f00ac10b412586ea04920a2c14302890c76048802683b3018c01381a1003106fe0df8254809b138419b8141009a043c067407f8352076403f84d683f3))) (q (q (ReplayFast.packedGroup 6 0x33c0348027068200bc1ce813901b9003600180050506142c003826509ae003411c80270b5e0244155839d03ce0c4425082fb03010036010834100260122002c575000a000c0068017041e038c26b828f04a100be0c683910559005e0068007000a058c001828d05220a4c01380d906820854220824d005e00fc00b803f02b2010c0f7803506d215ec22b822907de12cc17d857e808705641b384570a1e034c1598404802f005c011830f01d603a408580b3006b0d2c1b44023806a107c175401788ca078c1b282d8802b1154200811c801b0014001800d002a083c071815d004d00562498022801b000c0028159000e057c006807f05260a44004802701ae0d0417582f306d2115c1f7850f0afe034a006c29305220ce40b484e10012060c1ff40058006005400b82a904d6001c027820b0426003400280db032214c419f8203004e064c1ee817c801b000c00a80170552082c027826b000e01640c88023040606640378221004e010c006406f802e082c0018015055209ac02780590322001c0118203032605f40a385928047008c0d4847680b3036c001404f81c6000a024c02101b201ba00bc007002a094400b803d042e08d4001824f0892102c26b82a902fa035200bc00704a2093c22480030816135c11e821700760a5c23382a9044206440be8192802b005400184e10682108200ac4e1000e000c1468017009e01641498291068201f400a800306820a341498049005e09341788101076e162a00ac0130902025c1294013802a004c220830f03560eca03ec003051a001c00b804f01c2016611e821700fa06ac224810480a30c5c246404f800e000c19c84e100a2005c1498291051a013c02c824d0196085c018822d06ce115c1fc80df822e120a065c20d025204ba02cc07d05e2085c07f844c80a306ac096404f819604ec0d5800901ae122200bc07f000715cc003800304ca0a0c11c850b049e0c2400b81630a66008c01281f3055601ec00c811303fe013c06f806e809f0c2409380ec802f000c1418265049e066c003850b0472085c00b802b01320e74188815108ae0da200bc007000609941418239049e085c285803d002e01ac2b88026802f07cc0ed82ab009e0652001c153000605340bb400380b2094402d824f033605340018535002e00ac10b822706ce115c0bc831106ce115c28780d30a9e11ac1ce8139024a123c0878490802f0c8c04c839c80070164128824f029a014409180170026059c0de802700de0d3c0ed80030699059e02c815d82ba0942091c05904a20144127812300d20762091c05904a211ac0a681670996085c113812282cf053402c8251002a01bc0aec0990b25050e0a18266829b05340a7c2570461053602c825100d614c412781df029a15c41a3414d885a009a094c049005d043e1b38457087a0bdc15d4103807a03d2070c07d012f11240b9405985260a440138097072a016412b810f02e9016604b8103068a001c1ca8311051a05fc12080e10a3e016411681530195038604b800701c2057c2ac800881c3025c1a2800706220a340bf824102520164113821700fa11240b380e080b314d402c8367031e115c22e81b70a1e10ec06982c9029a0574209841902f207340a74179887a143c2a7846b05ca08aa094c09702060e54094417784ae05d62a7846b07760ad20b9c0d502cf05542a6415382b211ac15341458a6a0c2a09dc07d042e04b4097c00902d202f40c482d4825b05ac0ab4097812e0a34235812d06d2115c28782cf085608a4243412d88d6048e1b384570a1e0bd2082c54d01c30b740c940d585ba03460068196812f0a4c1488097004d032e01b823d042d025e0a0821a808f04ac032812c800f03540238007073e09dc2b98007808e025c13280d50816142c00380cb0042048c034800901a2168a069c4c1059a1232065c09704ca011c26b843301aa025c132824f0a160384023840b034a016c26b809d873a04e406e8072812f027406980070016011c06580970656135c0d4826d0afa0e9c1ec81d701cd025e02380d5065610dc0a3800705be08dc0bd80970a01032e023809d06560354065839c80c3102c1278251034a01841ec813a8197027406980cb094a03540b340cb894a011c04e80d306ce115c28780cb02a6135a065c4a5008e035404e836701a60cac065839c81a7011c06a80118656034c00840e1808e036406dc49301b502760a280d5008e001c1db812f067e0414070839b028e02740bd850c81c3129406a8145076e0d9c22b850f020a120c1ba838704ae03841284105820a011c26d812e82cf0dac04c845704a2143c0a9c25707a505160828047025e0cfc06d412f81aa14c2082c0d5008e038e1a0853081ab0a0c1d5804705220a0c06a832b000e0a34149814501c5039e17680e706bd038e252800b06ce02dc179802701360bac07180fb06bd0356023828d05220a4c14184a5076e01fc219839906ce032e05b802705e6042203fc29305220512023c07f01960994127850b008e0e7c06a857281970eac023c07f000e011c132824f0836072c03f804704ca093c28580cb0762035606a81fb03ee06bc1cb83370386038604c839a81ab0ec4285826508c60abc11d83768197001c0c58368808f011c12b8039060a054a063c4cd08d902b603681bf040209540ea835f01ce0fea023c07f000e) (ReplayFast.packedGroup 6 0x149a003c01903da004c22b845508be098412f850f08e610a40ce801701120292001c02f00060b8c1a4806700760eac0268007093a0acc00184990712003c0108369026e04d4180845708ba11541e683d1082210ec200843f000202ec15e851b03a610941934007805e0eac01b800704de00ac1df8139006613aa003c0030076013401783ab006e04840338499001208141048497061a125411780190092115c22a845f07ca04dc09a840d00c61004214807505e60a8c1f1801d000e01740cd824480130cac01b80030076013401783ab00ce126401a8009092a006422b840d00c6090c179819b00390026008802d0aa20034275802702d6002201ac4f7006a109a01dc02f093500de017800300ce0eac24d804d0266003a017c32b000612641d8803b00ce00bc28a849d092e0acc1028411080610e422b836d0172014a017c04300d20ec419584bd093a000c26980a1006e11940808443067a0554017406986560ec401d84970272000c24c820500ce0acc208840309c5018623f806080cf019c1b9849880cf000c1b784a2806b0bcc0cd803480c7143c234406188d2126a00dc27900360e2a019c0330166136202dc36b08ae0fe415b83cd00160ae41d44039807214e4013855d0561016617583ed06c1015e283836880a7047c10c851a80a30c64267401182e2112c11182db06660042027c07900bd00ae24d802b092d011e1d7801880870ec40218539066a011a002c2eb06ba001407d8110804b0fe427e4021818e0e0a006c02500420034216404d84b21262015c27104ea00aa025c379063209ec2b140498756144c1b34047806e0ac4013404584ba14fa021c3b10a7200dc1cb40418a420c840e8403f8476085a01ec1f108460f3a009c22f00250026004812a803b0ce4174400980ce002200dc01b003a0c9201dc287072d00e614a84a68027101c1e18012806f0a241458026806b0f241c1403386761522017c2eb05e207040d6402d82de1542015c4a30047000c24c4019845e0d9a00bc38b01f20e3a00ac3ad05f611a2009c3af0a45004610e809f020d003e2898368801b0a64001829a801700cc08c4007810e021408e4005860e11441ae4003800e000c002828307620cb2002c3ab002615f40018005065609b41ec85670102003c00680070022002c0048015046a01141104015873a04e40498479002e08b41b5801508fa010424b4017847a00dc029400b800a001c001800b001e004c195857d04da0f6401381f50352039a008c0110005004e00284d7001e0034001832b00c2009a007c003000a003c136857d07b20334045400f800a0364010800d04a2016c20580030656009400380f101390036002800309c200342be824901890036001800f000e00340ac828d001600141958013073204240f082f3002e07bc273857e802f0dac05880508027000c003800d02be0a4c148800501e20cac10a8017002602ac01580830012093406b82f08027000c002800701e2005c1958013001a08540af829305220a34137800b0032029c1af8073004600240f380830862028c01f836908be0d2c214857b092e08a41524019801e0bcc05b8368802f0f64217400d80060014006857d04920314270400d89c20034001800f0526001c00580050656005c055801901fa04041ae82f307b20bc41268083006207a4241401986560e62006c4e10006001c00280f10656004c00683d900320334076400d8526001400b80ab0006001c007828d00560034116836708ae143c1fc80df0062020c126809b05e60302015c06301e5005e0018007047a085c01d83d90722116a009c35701f60baa007c003009a00161d5800f000a004c0a4814f049d004e0158257002e003c015826d005a0f2c003815f000a0e740a584bd06aa004a016c00f000a000c0168149066e0cd40b2402d800e003c0b18003000a002c015826d0afa08440a1802d002600d2016c003000e00bc0a080270a3a00b402581b3015900be0e48437009500ae0028007001e0564001800b049e14cc0d1802f06d1005e0028016801f053c003800504a2000c0058043049e00ac01e8217044e003c14f839d06220dac22b8269093d00ae11e8217007200ec0158467013208841cd839d06a20cc42384043800a011c0218035806a08b42564047800e000c0058005001e0944035824f0086009c0fa81db01a1010e0028003000e002c007823d029e093c128806b004e00e60fa8160802f005c01ac007046a05b2009c0a9047a014a007c14f000a000c19b8021000e09441ce813902820e940158217044e003c17c84c680170b6c005400f816e0daa002c291000a0a4c01382cb00da13b2002c4e1000e0014146800f04ae09b410880950026005e1168038801f0014003815f0012000c19b815905260a3400b822d001e07ac1ff80be805f0b0c22b4017800a1674003815f00120a3400783cb090201ec009c23d089e014a007c2930522003a002c4e1029e0014165400d87be0b6c05e8452800b03d4003800305220a4c0098217000a1164003824d0282055c0c2800c800b0cdc097855102aa0012009c10301ea0a4c1488003000e09340028459049a055c146824d041a0a4c08a8141000e015c0c3800d808e0da422b81c705e60fbc29a82c0800b04b41ef80bd0011000e2b98003000a0a0c132824f034a142c02d84d7001a)) (q (ReplayFast.packedGroup 5 0x97c0104007800a12740038573001a1282007c0670ac1001e0028007093a0acc1d88067000611fc011849f07ee10d428484fd090600e424b820501ed00361b4845707de09ca004c3030581001e1f384a3000a001c047800506d2115c22a840108e6117421d849d0012019c28780e5004a120c00e800b811a00b2004c02507de13c41798483092e002400c802b006600dc0ee80268013019c15982050821001e00283e708fe0512002c007000a0f9c0018572800f00141d58005000e15cc021849f090613f41fe83f6800f0f9c002c067000a008c003836908ae143c17d800d0026067400a804504ae126c1e6836908ae0fe41f7830b058a0ae40ac8057001600c401f847c800f001c002836908ae143c250802300060182003c00506d2115c01282ef0942000c021848e800b128c033800506d2115c287819d07de003c17d800d00920e14027813707a20ef420a853d045e002402d804704f2001a007c00f0009004e03382fd04b60082007c06706d2115c287819d008a012c17d800d001e096c17783cd00ce10641b4845707de1154239845d078a103418580ef02b60d8c15c802f003d003e033836908ae143c0ce804507de0bec006825b0081001625184a100ce00a4163800f076a00141b48013009a008422b845d08aa117c222825f04c20fbc1fc83c508e610a409a83cd07ee03bc185843f0572006c00580a4800b0bcc23f832905d60ba400282db07e206d402c400f853a003c009c06706d2008422b83ef0a1e03941c282a1009d003e0338019053a0bcc23f83030602004c099800f007a017a009c329002e004c1898427006a00ea026c06706d2008422b83ef0a1e03941c28049026e017c1e8822f082a14f2024c06705410106098853c8053128c0208067004209741b4845704b6143c07283cd077a1154200847308ba0f1420683f9061603bc1b182b9011a0464267802904f604fc2b14041858e019c1b48455080211cc09e806706060da422b850f008a0c041ea83f5021a0f441de82f908aa1004239845d078a030c1e3808d016a0e04267800104f6073a017c057033e00a413e8246805b019c017401d80ce01c4022813707b200740078033005900f60338137001e01dc02a402f8566010401e402d84ae00da015c02f005a00da013c02b004d00d60168026806700cc0178588806700cc00985550069004e00982e8808f0c6c02840178676005a004c0470a06002200bc01705d100ee01a803784a2126201ac315093100ce0328498805f01ac24c402d850a1262015c2810931007613f84988033099424c401783521262009c1ab093100460338540801b019c1dd4009875e) (q (ReplayFast.packedGroup 2 0x11415983ef0012009422a840108ba10ec00983d107aa0fcc007800101760af408d80af01f20322001c0070756002c0018023000e0da422b80118a1e11fc23482ef0971002e002849d000e128c17f800b06d2115c28780110935002e033836908ae0acc1f7800908aa1004239845d0876002a009c0670602) (ReplayFast.packedGroup 1 0x1424e8007000615d41b484570016008c0088001001a12ea000c06705c6008c1b484570a1e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2220843 : (runProg 5 (evenMask 217) (s2220843,get4 s2220843 0) p2220843).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h32 h82 h84 h89 h91 h94 h96 h105 h106 h122 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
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
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u20 := (R (R (R Z4035 u32 32) u84 84) u96 96)
  have u26 := (R (R (R Z4050 u32 32) u90 90) u96 96)
  have u27 := (R (R (R Z4064 u32 32) u91 91) u96 96)
  have u50 := (R (R (R Z4095 u32 32) u96 96) u114 114)
  have u60 := (R (R (R Z4099 u32 32) u96 96) u124 124)
  have u62 := (R (R (R Z4100 u32 32) u96 96) u126 126)
  have u18 := (R u50 (R u26 (R u20 Z860 20) 26) 50)
  have u25 := (R u57 (R u27 (R u26 Z1220 26) 27) 57)
  have u28 := (R u27 (R u26 (R u20 Z1377 20) 26) 27)
  have u92 := (R (R (R (R (R Z1423 u84 84) u90 90) u91 91) u96 96) u124 124)
  have u52 := (R u60 (R u50 (R u20 Z2662 20) 50) 60)
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have good : Claims4 f s2220843 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z2060 u72 72),Z3572,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u70 Z670 70),Z2410,Z4024,(R u70 Z670 70)⟩,⟨(R u71 Z1150 71),(R u62 (R u50 Z2770 50) 62),(R u71 Z1150 71),(R u71 Z1150 71)⟩,⟨Z1800,(R u62 Z3178 62),Z1800,Z1800⟩⟩,⟨⟨(R u71 Z311 71),(R (R Z2219 u105 105) u123 123),Z3735,(R u71 Z311 71)⟩,⟨(R u71 Z732 71),Z2456,(R (R Z4098 u32 32) u96 96),(R u71 Z732 71)⟩,⟨Z1428,Z2823,Z1428,Z1428⟩,⟨Z1880,(R u62 (R u60 Z3265 60) 62),Z1880,Z1880⟩⟩,⟨⟨(R u27 Z484 27),Z2276,Z3823,(R u27 Z484 27)⟩,⟨(R (R (R Z949 u67 67) u84 84) u91 91),(R (R (R u50 (R Z2563 u18 18) 50) u52 52) u58 58),Z4154,(R (R (R Z949 u67 67) u84 84) u91 91)⟩,⟨Z1575,Z2847,Z1575,Z1575⟩,⟨(R u70 Z1941 70),Z3328,(R u70 Z1941 70),(R u70 Z1941 70)⟩⟩,⟨⟨Z610,(R u62 Z2345 62),Z3864,Z610⟩,⟨Z1057,(R (R (R Z2699 u84 84) u114 114) u124 124),Z1057,Z1057⟩,⟨(R u106 Z1724 106),Z2909,(R u106 Z1724 106),(R u106 Z1724 106)⟩,⟨(R u71 Z2002 71),Z3415,(R u71 Z2002 71),(R u71 Z2002 71)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u57 Z2083 57),Z3591,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u7 Z695 7),Z2416,Z4081,(R u7 Z695 7)⟩,⟨(R u71 Z1156 71),(R (R Z2800 u114 114) u126 126),(R u71 Z1156 71),(R u71 Z1156 71)⟩,⟨Z1833,Z3211,Z1833,Z1833⟩⟩,⟨⟨(R u1 Z373 1),(R u60 Z2229 60),Z3762,(R u1 Z373 1)⟩,⟨(R (R Z789 u72 72) u96 96),Z2482,Z4108,(R (R Z789 u72 72) u96 96)⟩,⟨(R (R (R Z1476 u89 89) u94 94) u125 125),Z2833,(R (R (R Z1476 u89 89) u94 94) u125 125),(R (R (R Z1476 u89 89) u94 94) u125 125)⟩,⟨Z1892,(R u62 (R u60 Z3275 60) 62),Z1892,Z1892⟩⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z2304,Z3829,(R (R Z525 u67 67) u91 91)⟩,⟨(R Z1028 u5 5),(R (R Z2615 u52 52) u59 59),Z4164,(R Z1028 u5 5)⟩,⟨(R (R Z1583 u91 91) u96 96),Z2859,(R (R Z1583 u91 91) u96 96),(R (R Z1583 u91 91) u96 96)⟩,⟨(R u7 Z1967 7),Z3341,(R u7 Z1967 7),(R u7 Z1967 7)⟩⟩,⟨⟨Z619,Z2359,Z3874,Z619⟩,⟨(R u70 Z1093 70),(R (R Z2747 u113 113) u125 125),(R u70 Z1093 70),(R u70 Z1093 70)⟩,⟨(R Z1768 u3 3),(R u60 (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) 60),(R Z1768 u3 3),(R Z1768 u3 3)⟩,⟨Z2022,Z3446,Z2022,Z2022⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u106 Z2161 106),Z3620,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u71 Z714 71),Z2422,Z4086,(R u71 Z714 71)⟩,⟨(R (R (R Z1210 u72 72) u84 84) u96 96),Z2806,(R (R (R Z1210 u72 72) u84 84) u96 96),(R (R (R Z1210 u72 72) u84 84) u96 96)⟩,⟨Z1842,Z3245,Z1842,Z1842⟩⟩,⟨⟨Z421,(R u60 Z2242 60),Z3778,Z421⟩,⟨(R (R (R Z840 u82 82) u89 89) u113 113),Z2487,Z4127,(R (R (R Z840 u82 82) u89 89) u113 113)⟩,⟨(R u26 Z1486 26),Z2837,(R u26 Z1486 26),(R u26 Z1486 26)⟩,⟨(R u6 Z1912 6),Z3298,(R u6 Z1912 6),(R u6 Z1912 6)⟩⟩,⟨⟨(R Z574 u92 92),(R (R Z2325 u105 105) u125 125),Z3839,(R Z574 u92 92)⟩,⟨Z1037,Z2639,Z1037,Z1037⟩,⟨(R u65 Z1670 65),Z2893,(R u65 Z1670 65),(R u65 Z1670 65)⟩,⟨(R u7 Z1976 7),Z3375,(R u7 Z1976 7),(R u7 Z1976 7)⟩⟩,⟨⟨Z633,Z2383,Z3879,Z633⟩,⟨(R u7 Z1120 7),(R (R Z2752 u113 113) u125 125),(R u7 Z1120 7),(R u7 Z1120 7)⟩,⟨Z1780,(R u62 (R u57 Z3110 57) 62),Z1780,Z1780⟩,⟨(R Z2034 u8 8),Z3517,(R Z2034 u8 8),(R Z2034 u8 8)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2179,Z3661,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u71 Z726 71),Z2430,(R (R Z4093 u32 32) u96 96),(R u71 Z726 71)⟩,⟨(R (R (R u26 (R (R Z1293 u18 18) u25 25) 26) u28 28) u58 58),Z2814,(R (R (R u26 (R (R Z1293 u18 18) u25 25) 26) u28 28) u58 58),(R (R (R u26 (R (R Z1293 u18 18) u25 25) 26) u28 28) u58 58)⟩,⟨Z1851,(R (R Z3259 u123 123) u125 125),Z1851,Z1851⟩⟩,⟨⟨(R u106 Z454 106),(R u106 Z2260 106),Z3786,(R u106 Z454 106)⟩,⟨(R u27 (R u20 Z907 20) 27),(R u57 (R u50 Z2497 50) 57),Z4142,(R u27 (R u20 Z907 20) 27)⟩,⟨Z1534,Z2843,Z1534,Z1534⟩,⟨(R u6 Z1925 6),Z3317,(R u6 Z1925 6),(R u6 Z1925 6)⟩⟩,⟨⟨(R Z579 u92 92),(R u62 Z2332 62),Z3860,(R Z579 u92 92)⟩,⟨Z1045,(R (R Z2646 u113 113) u123 123),Z1045,Z1045⟩,⟨Z1693,Z2902,Z1693,Z1693⟩,⟨(R u71 Z1993 71),Z3382,(R u71 Z1993 71),(R u71 Z1993 71)⟩⟩,⟨⟨(R u6 Z653 6),Z2392,Z3883,(R u6 Z653 6)⟩,⟨(R u7 Z1130 7),(R u62 (R u50 Z2758 50) 62),(R u7 Z1130 7),(R u7 Z1130 7)⟩,⟨(R Z1794 u67 67),(R u57 Z3117 57),(R Z1794 u67 67),(R Z1794 u67 67)⟩,⟨Z2049,Z3564,Z2049,Z2049⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2061 u72 72),Z3574,(R u65 Z31 65)⟩,⟨(R Z682 u94 94),Z2411,(R (R Z4077 u32 32) u96 96),(R Z682 u94 94)⟩,⟨(R u71 Z1152 71),(R u62 (R u50 Z2771 50) 62),(R u71 Z1152 71),(R u71 Z1152 71)⟩,⟨Z1828,(R u62 (R Z3179 u58 58) 62),Z1828,Z1828⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z2220 u105 105) u123 123),Z3746,(R u71 Z312 71)⟩,⟨Z739,Z2458,(R (R Z4101 u32 32) u96 96),Z739⟩,⟨(R Z1450 u25 25),Z2824,(R Z1450 u25 25),(R Z1450 u25 25)⟩,⟨Z1883,(R u62 Z3266 62),Z1883,Z1883⟩⟩,⟨⟨Z507,Z2297,Z3824,Z507⟩,⟨(R (R (R u20 (R Z973 u18 18) 20) u28 28) u52 52),(R (R (R u50 (R Z2565 u18 18) 50) u52 52) u58 58),Z4157,(R (R (R u20 (R Z973 u18 18) 20) u28 28) u52 52)⟩,⟨Z1576,Z2849,Z1576,Z1576⟩,⟨(R u70 Z1944 70),Z3333,(R u70 Z1944 70),(R u70 Z1944 70)⟩⟩,⟨⟨Z613,(R Z2351 u42 42),Z3866,Z613⟩,⟨(R u6 Z1067 6),Z2700,(R u6 Z1067 6),(R u6 Z1067 6)⟩,⟨(R u106 Z1730 106),(R u57 Z2926 57),(R u106 Z1730 106),(R u106 Z1730 106)⟩,⟨(R u71 Z2003 71),Z3441,(R u71 Z2003 71),(R u71 Z2003 71)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u122 (R u106 Z2155 106) 122),Z3593,(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨(R u7 Z697 7),Z2418,Z4082,(R u7 Z697 7)⟩,⟨Z1158,(R (R Z2801 u114 114) u126 126),Z1158,Z1158⟩,⟨Z1837,(R Z3232 u59 59),Z1837,Z1837⟩⟩,⟨⟨(R u65 Z399 65),(R u60 Z2231 60),Z3763,(R u65 Z399 65)⟩,⟨(R (R Z790 u72 72) u96 96),Z2483,Z4112,(R (R Z790 u72 72) u96 96)⟩,⟨(R (R (R Z1477 u89 89) u94 94) u125 125),Z2834,(R (R (R Z1477 u89 89) u94 94) u125 125),(R (R (R Z1477 u89 89) u94 94) u125 125)⟩,⟨Z1895,(R u62 (R u60 Z3276 60) 62),Z1895,Z1895⟩⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z2306,Z3830,(R (R Z526 u67 67) u91 91)⟩,⟨Z1032,(R (R Z2616 u52 52) u59 59),Z1032,Z1032⟩,⟨(R (R Z1585 u91 91) u96 96),(R Z2880 u52 52),(R (R Z1585 u91 91) u96 96),(R (R Z1585 u91 91) u96 96)⟩,⟨(R u7 Z1968 7),Z3353,(R u7 Z1968 7),(R u7 Z1968 7)⟩⟩,⟨⟨Z622,(R u106 Z2360 106),Z3875,Z622⟩,⟨(R u70 Z1099 70),(R (R Z2748 u113 113) u125 125),(R u70 Z1099 70),(R u70 Z1099 70)⟩,⟨Z1775,(R u60 (R (R (R Z3075 u28 28) u58 58) u59 59) 60),Z1775,Z1775⟩,⟨Z2023,Z3472,Z2023,Z2023⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u122 (R u106 Z2162 106) 122),Z3632,(R u70 Z277 70)⟩,⟨(R u71 Z720 71),Z2424,Z4089,(R u71 Z720 71)⟩,⟨(R (R (R Z1214 u72 72) u84 84) u96 96),Z2807,(R (R (R Z1214 u72 72) u84 84) u96 96),(R (R (R Z1214 u72 72) u84 84) u96 96)⟩,⟨Z1846,Z3247,Z1846,Z1846⟩⟩,⟨⟨(R u26 Z424 26),(R u106 Z2250 106),Z3780,(R u26 Z424 26)⟩,⟨Z898,(R u57 (R u50 Z2490 50) 57),Z4128,Z898⟩,⟨(R u62 (R u26 Z1488 26) 62),Z2838,(R u62 (R u26 Z1488 26) 62),(R u62 (R u26 Z1488 26) 62)⟩,⟨(R u6 Z1918 6),(R (R (R Z3312 u96 96) u124 124) u126 126),(R u6 Z1918 6),(R u6 Z1918 6)⟩⟩,⟨⟨(R Z576 u92 92),(R (R Z2327 u105 105) u125 125),Z3854,(R Z576 u92 92)⟩,⟨Z1039,(R (R Z2641 u113 113) u123 123),Z1039,Z1039⟩,⟨(R u65 Z1673 65),Z2896,(R u65 Z1673 65),(R u65 Z1673 65)⟩,⟨(R u7 Z1977 7),Z3376,(R u7 Z1977 7),(R u7 Z1977 7)⟩⟩,⟨⟨(R u6 Z638 6),Z2385,Z3880,(R u6 Z638 6)⟩,⟨(R u7 Z1126 7),Z2753,(R u7 Z1126 7),(R u7 Z1126 7)⟩,⟨Z1784,(R u62 (R u57 Z3111 57) 62),Z1784,Z1784⟩,⟨Z2042,Z3524,Z2042,Z2042⟩⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2185,Z3689,(R u7 Z295 7)⟩,⟨(R u71 Z727 71),Z2433,(R (R Z4094 u32 32) u96 96),(R u71 Z727 71)⟩,⟨(R (R (R u27 (R Z1344 u25 25) 27) u28 28) u59 59),Z2815,(R (R (R u27 (R Z1344 u25 25) 27) u28 28) u59 59),(R (R (R u27 (R Z1344 u25 25) 27) u28 28) u59 59)⟩,⟨Z1852,(R (R Z3260 u123 123) u125 125),Z1852,Z1852⟩⟩,⟨⟨(R u106 Z460 106),(R u106 Z2262 106),Z3789,(R u106 Z460 106)⟩,⟨(R u27 Z913 27),(R u57 Z2499 57),Z4143,(R u27 Z913 27)⟩,⟨(R u27 Z1547 27),Z2844,(R u27 Z1547 27),(R u27 Z1547 27)⟩,⟨(R u70 Z1935 70),Z3318,(R u70 Z1935 70),(R u70 Z1935 70)⟩⟩,⟨⟨Z580,(R u62 Z2337 62),Z3861,Z580⟩,⟨Z1048,Z2679,Z1048,Z1048⟩,⟨(R u50 Z1696 50),Z2903,(R u50 Z1696 50),(R u50 Z1696 50)⟩,⟨(R u71 Z1997 71),Z3384,(R u71 Z1997 71),(R u71 Z1997 71)⟩⟩,⟨⟨(R u70 Z661 70),Z2396,Z3884,(R u70 Z661 70)⟩,⟨(R u71 Z1139 71),(R u62 (R u50 Z2764 50) 62),(R u71 Z1139 71),(R u71 Z1139 71)⟩,⟨(R Z1795 u67 67),(R u57 Z3118 57),(R Z1795 u67 67),(R Z1795 u67 67)⟩,⟨Z2051,Z3566,Z2051,Z2051⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 Z2076 57),Z3575,(R u65 Z32 65)⟩,⟨(R u7 Z691 7),Z2412,Z4078,(R u7 Z691 7)⟩,⟨(R u71 Z1153 71),Z2782,(R u71 Z1153 71),(R u71 Z1153 71)⟩,⟨Z1830,(R u62 (R Z3180 u58 58) 62),Z1830,Z1830⟩⟩,⟨⟨(R u71 Z313 71),(R (R Z2222 u105 105) u123 123),Z3756,(R u71 Z313 71)⟩,⟨(R (R Z760 u8 8) u32 32),Z2460,Z4103,(R (R Z760 u8 8) u32 32)⟩,⟨(R Z1451 u25 25),Z2829,(R Z1451 u25 25),(R Z1451 u25 25)⟩,⟨Z1886,(R u62 Z3267 62),Z1886,Z1886⟩⟩,⟨⟨Z513,Z2300,Z3826,Z513⟩,⟨(R (R (R u20 (R Z977 u18 18) 20) u28 28) u52 52),(R (R (R u50 (R Z2567 u18 18) 50) u52 52) u58 58),Z4158,(R (R (R u20 (R Z977 u18 18) 20) u28 28) u52 52)⟩,⟨(R (R Z1581 u91 91) u96 96),Z2850,(R (R Z1581 u91 91) u96 96),(R (R Z1581 u91 91) u96 96)⟩,⟨(R u70 Z1949 70),Z3335,(R u70 Z1949 70),(R u70 Z1949 70)⟩⟩,⟨⟨Z616,(R u106 Z2356 106),Z3868,Z616⟩,⟨(R u6 Z1071 6),Z2721,(R u6 Z1071 6),(R u6 Z1071 6)⟩,⟨(R (R Z1742 u66 66) u114 114),(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59),(R (R Z1742 u66 66) u114 114),(R (R Z1742 u66 66) u114 114)⟩,⟨(R u71 Z2004 71),Z3443,(R u71 Z2004 71),(R u71 Z2004 71)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R u122 (R u106 Z2159 106) 122),Z3596,(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84)⟩,⟨(R u7 Z704 7),Z2420,Z4084,(R u7 Z704 7)⟩,⟨(R (R Z1187 u8 8) u32 32),(R (R Z2804 u114 114) u126 126),(R (R Z1187 u8 8) u32 32),(R (R Z1187 u8 8) u32 32)⟩,⟨Z1839,(R Z3233 u59 59),Z1839,Z1839⟩⟩,⟨⟨(R u65 Z405 65),(R u60 Z2233 60),Z3775,(R u65 Z405 65)⟩,⟨Z792,Z2484,Z4124,Z792⟩,⟨(R (R (R Z1479 u89 89) u94 94) u125 125),Z2835,(R (R (R Z1479 u89 89) u94 94) u125 125),(R (R (R Z1479 u89 89) u94 94) u125 125)⟩,⟨(R Z1900 u69 69),(R u62 Z3278 62),(R Z1900 u69 69),(R Z1900 u69 69)⟩⟩,⟨⟨Z555,Z2317,Z3833,Z555⟩,⟨Z1034,(R (R Z2618 u52 52) u59 59),Z1034,Z1034⟩,⟨(R u1 Z1644 1),(R Z2881 u52 52),(R u1 Z1644 1),(R u1 Z1644 1)⟩,⟨(R u7 Z1971 7),Z3372,(R u7 Z1971 7),(R u7 Z1971 7)⟩⟩,⟨⟨Z625,(R u106 Z2362 106),Z3876,Z625⟩,⟨(R (R Z1105 u82 82) u94 94),(R Z2750 u125 125),(R (R Z1105 u82 82) u94 94),(R (R Z1105 u82 82) u94 94)⟩,⟨Z1777,(R u60 (R (R (R (R Z3076 u28 28) u52 52) u58 58) u59 59) 60),Z1777,Z1777⟩,⟨Z2028,Z3479,Z2028,Z2028⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u122 (R u106 Z2163 106) 122),Z3635,(R u70 Z278 70)⟩,⟨(R u71 Z721 71),Z2425,(R (R Z4090 u32 32) u96 96),(R u71 Z721 71)⟩,⟨(R (R (R u26 (R (R Z1291 u18 18) u25 25) 26) u28 28) u58 58),Z2808,(R (R (R u26 (R (R Z1291 u18 18) u25 25) 26) u28 28) u58 58),(R (R (R u26 (R (R Z1291 u18 18) u25 25) 26) u28 28) u58 58)⟩,⟨Z1847,Z3257,Z1847,Z1847⟩⟩,⟨⟨(R (R Z443 u2 2) u42 42),(R u106 Z2251 106),Z3783,(R (R Z443 u2 2) u42 42)⟩,⟨(R u27 (R u20 Z900 20) 27),(R u57 (R u50 Z2493 50) 57),Z4131,(R u27 (R u20 Z900 20) 27)⟩,⟨(R u62 (R u26 Z1499 26) 62),Z2840,(R u62 (R u26 Z1499 26) 62),(R u62 (R u26 Z1499 26) 62)⟩,⟨(R u6 Z1920 6),(R (R (R Z3313 u96 96) u124 124) u126 126),(R u6 Z1920 6),(R u6 Z1920 6)⟩⟩,⟨⟨(R Z577 u92 92),(R (R Z2328 u105 105) u125 125),Z3858,(R Z577 u92 92)⟩,⟨Z1041,(R (R Z2642 u113 113) u123 123),Z1041,Z1041⟩,⟨(R u65 Z1679 65),Z2897,(R u65 Z1679 65),(R u65 Z1679 65)⟩,⟨(R u71 Z1988 71),Z3378,(R u71 Z1988 71),(R u71 Z1988 71)⟩⟩,⟨⟨(R u6 Z647 6),Z2388,Z3881,(R u6 Z647 6)⟩,⟨(R u7 Z1127 7),(R u50 Z2754 50),(R u7 Z1127 7),(R u7 Z1127 7)⟩,⟨Z1786,(R u62 (R u57 Z3112 57) 62),Z1786,Z1786⟩,⟨Z2043,Z3550,Z2043,Z2043⟩⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2214,Z3696,(R u7 Z296 7)⟩,⟨(R u71 Z729 71),Z2435,(R (R Z4096 u32 32) u96 96),(R u71 Z729 71)⟩,⟨(R (R (R u27 (R Z1345 u25 25) 27) u28 28) u59 59),Z2817,(R (R (R u27 (R Z1345 u25 25) 27) u28 28) u59 59),(R (R (R u27 (R Z1345 u25 25) 27) u28 28) u59 59)⟩,⟨(R Z1874 u5 5),(R (R Z3263 u123 123) u125 125),(R Z1874 u5 5),(R Z1874 u5 5)⟩⟩,⟨⟨(R (R Z468 u66 66) u90 90),(R u106 Z2264 106),Z3803,(R (R Z468 u66 66) u90 90)⟩,⟨Z937,(R u57 Z2503 57),Z4146,Z937⟩,⟨(R u27 Z1552 27),Z2845,(R u27 Z1552 27),(R u27 Z1552 27)⟩,⟨(R u70 Z1938 70),Z3320,(R u70 Z1938 70),(R u70 Z1938 70)⟩⟩,⟨⟨(R Z601 u5 5),(R u62 Z2339 62),Z3862,(R Z601 u5 5)⟩,⟨(R Z1054 u69 69),(R (R (R Z2695 u84 84) u114 114) u124 124),(R Z1054 u69 69),(R Z1054 u69 69)⟩,⟨(R (R Z1715 u2 2) u42 42),Z2907,(R (R Z1715 u2 2) u42 42),(R (R Z1715 u2 2) u42 42)⟩,⟨(R u71 Z1999 71),Z3388,(R u71 Z1999 71),(R u71 Z1999 71)⟩⟩,⟨⟨(R u70 Z664 70),Z2398,(R (R Z4019 u32 32) u96 96),(R u70 Z664 70)⟩,⟨(R u71 Z1144 71),(R u62 Z2767 62),(R u71 Z1144 71),(R u71 Z1144 71)⟩,⟨(R Z1798 u67 67),(R u57 Z3123 57),(R Z1798 u67 67),(R Z1798 u67 67)⟩,⟨Z2054,Z3568,Z2054,Z2054⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u57 Z2081 57),Z3589,(R u65 Z33 65)⟩,⟨(R u7 Z694 7),Z2414,Z4080,(R u7 Z694 7)⟩,⟨(R u71 Z1155 71),Z2783,(R u71 Z1155 71),(R u71 Z1155 71)⟩,⟨Z1832,(R u62 (R Z3181 u58 58) 62),Z1832,Z1832⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z2223,Z3760,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R (R Z786 u72 72) u96 96),Z2471,Z4105,(R (R Z786 u72 72) u96 96)⟩,⟨Z1468,Z2830,Z1468,Z1468⟩,⟨Z1889,(R u60 Z3269 60),Z1889,Z1889⟩⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z2302,Z3828,(R (R Z521 u67 67) u91 91)⟩,⟨(R Z1025 u5 5),Z2594,Z4161,(R Z1025 u5 5)⟩,⟨(R (R Z1582 u91 91) u96 96),Z2855,(R (R Z1582 u91 91) u96 96),(R (R Z1582 u91 91) u96 96)⟩,⟨Z1952,Z3339,Z1952,Z1952⟩⟩,⟨⟨Z618,Z2357,Z3873,Z618⟩,⟨(R u70 Z1086 70),Z2725,(R u70 Z1086 70),(R u70 Z1086 70)⟩,⟨Z1754,(R u60 (R (R (R Z3073 u52 52) u58 58) u59 59) 60),Z1754,Z1754⟩,⟨Z2011,Z3445,Z2011,Z2011⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R u122 (R u106 Z2160 106) 122),Z3613,(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84)⟩,⟨(R u7 Z706 7),Z2421,Z4085,(R u7 Z706 7)⟩,⟨Z1193,(R (R Z2805 u114 114) u126 126),Z1193,Z1193⟩,⟨Z1841,(R Z3234 u59 59),Z1841,Z1841⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u60 Z2240 60),Z3776,(R (R Z417 u89 89) u105 105)⟩,⟨(R (R Z814 u18 18) u25 25),Z2485,Z4126,(R (R Z814 u18 18) u25 25)⟩,⟨(R (R Z1480 u89 89) u125 125),Z2836,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,⟨(R Z1901 u69 69),(R u60 Z3281 60),(R Z1901 u69 69),(R Z1901 u69 69)⟩⟩,⟨⟨Z564,(R (R Z2323 u105 105) u125 125),Z3835,Z564⟩,⟨Z1035,Z2630,Z1035,Z1035⟩,⟨(R u1 Z1647 1),Z2890,(R u1 Z1647 1),(R u1 Z1647 1)⟩,⟨(R u7 Z1974 7),Z3373,(R u7 Z1974 7),(R u7 Z1974 7)⟩⟩,⟨⟨(R Z627 u69 69),Z2382,Z3877,(R Z627 u69 69)⟩,⟨(R u7 Z1118 7),(R (R Z2751 u113 113) u125 125),(R u7 Z1118 7),(R u7 Z1118 7)⟩,⟨Z1778,(R u62 (R u57 Z3106 57) 62),Z1778,Z1778⟩,⟨(R Z2033 u8 8),Z3512,(R Z2033 u8 8),(R Z2033 u8 8)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u106 (R Z2165 u105 105) 106),Z3651,(R u70 Z279 70)⟩,⟨(R u71 Z723 71),Z2427,(R (R Z4092 u32 32) u96 96),(R u71 Z723 71)⟩,⟨(R (R (R u26 (R Z1292 u25 25) 26) u28 28) u58 58),Z2811,(R (R (R u26 (R Z1292 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1292 u25 25) 26) u28 28) u58 58)⟩,⟨Z1848,(R (R Z3258 u123 123) u125 125),Z1848,Z1848⟩⟩,⟨⟨(R u106 Z451 106),(R u106 Z2253 106),Z3784,(R u106 Z451 106)⟩,⟨(R u20 Z905 20),(R u57 (R u50 Z2496 50) 57),Z4141,(R u20 Z905 20)⟩,⟨(R u62 (R u26 Z1500 26) 62),Z2841,(R u62 (R u26 Z1500 26) 62),(R u62 (R u26 Z1500 26) 62)⟩,⟨(R u6 Z1923 6),(R (R (R Z3316 u96 96) u124 124) u126 126),(R u6 Z1923 6),(R u6 Z1923 6)⟩⟩,⟨⟨(R Z578 u92 92),Z2329,Z3859,(R Z578 u92 92)⟩,⟨Z1043,(R (R Z2644 u113 113) u123 123),Z1043,Z1043⟩,⟨(R (R Z1687 u105 105) u113 113),Z2900,(R (R Z1687 u105 105) u113 113),(R (R Z1687 u105 105) u113 113)⟩,⟨(R u71 Z1991 71),Z3380,(R u71 Z1991 71),(R u71 Z1991 71)⟩⟩,⟨⟨(R u6 Z651 6),Z2390,Z3882,(R u6 Z651 6)⟩,⟨(R u7 Z1129 7),(R u62 Z2755 62),(R u7 Z1129 7),(R u7 Z1129 7)⟩,⟨Z1789,(R u57 Z3116 57),Z1789,Z1789⟩,⟨Z2045,Z3563,Z2045,Z2045⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z2217 u105 105) u123 123),Z3733,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u71 Z730 71),Z2437,(R (R Z4097 u32 32) u96 96),(R u71 Z730 71)⟩,⟨(R (R (R u27 (R Z1346 u25 25) 27) u28 28) u59 59),Z2819,(R (R (R u27 (R Z1346 u25 25) 27) u28 28) u59 59),(R (R (R u27 (R Z1346 u25 25) 27) u28 28) u59 59)⟩,⟨(R Z1875 u5 5),Z3264,(R Z1875 u5 5),(R Z1875 u5 5)⟩⟩,⟨⟨Z474,(R Z2274 u124 124),Z3818,Z474⟩,⟨(R (R (R Z945 u67 67) u84 84) u91 91),(R (R (R u50 Z2562 50) u52 52) u58 58),Z4153,(R (R (R Z945 u67 67) u84 84) u91 91)⟩,⟨(R u27 Z1553 27),Z2846,(R u27 Z1553 27),(R u27 Z1553 27)⟩,⟨(R u70 Z1940 70),Z3321,(R u70 Z1940 70),(R u70 Z1940 70)⟩⟩,⟨⟨(R Z602 u5 5),(R u62 Z2343 62),Z3863,(R Z602 u5 5)⟩,⟨(R Z1056 u69 69),(R (R (R Z2697 u84 84) u114 114) u124 124),(R Z1056 u69 69),(R Z1056 u69 69)⟩,⟨(R u106 Z1721 106),Z2908,(R u106 Z1721 106),(R u106 Z1721 106)⟩,⟨(R u71 Z2000 71),Z3390,(R u71 Z2000 71),(R u71 Z2000 71)⟩⟩,⟨⟨(R u70 Z668 70),Z2409,Z4022,(R u70 Z668 70)⟩,⟨(R u71 Z1148 71),(R u62 Z2768 62),(R u71 Z1148 71),(R u71 Z1148 71)⟩,⟨Z1799,(R u62 Z3167 62),Z1799,Z1799⟩,⟨(R Z2059 u72 72),Z3570,(R Z2059 u72 72),(R Z2059 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2220843 ok2220843)
