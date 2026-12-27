import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s2464782 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 111225898279995991999184976) (lf 286739) (lf 286739)) (node (lf 6641602578041397330052) (lf 3457381) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 140200686117039) (lf 131955623329876) (lf 140200686117039) (lf 140200686117039)) (lf 136903762026697)) (node (node (lf 1695879) (lf 17249050845) (lf 1695879) (lf 1695879)) (node (lf 7315234859) (lf 15301910628) (lf 7315234859) (lf 7315234859)) (lf 117111747322053) (lf 53332690001951)) (node (node (lf 18143619768341) (lf 3260675) (lf 18143619768341) (lf 18143619768341)) (node (lf 11363464596172608667668) (lf 13422362641) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1053962173263995074) (lf 1603340847951945764)) (node (node (lf 86441664369572614550798358) (lf 3309873) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1531963) (lf 123157382692916) (lf 1531963) (lf 1531963)) (lf 8855378520966094717072) (lf 62129722712165))) (node (node (node (lf 172037) (lf 9445818464107210014896) (lf 172037) (lf 172037)) (node (lf 819750800901554310) (lf 3506545) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 96718788228421268288176160) (lf 128657491050586) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 12765570287955624935450)) (node (node (lf 1812111379) (lf 1153061708313116862) (lf 1812111379) (lf 1812111379)) (node (lf 8707709976289488486564) (lf 10200743943) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 118210990497987) (lf 140202699579599)) (node (node (lf 7969822186296669536392) (lf 3326221) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 104465954168982) (lf 16107044881) (lf 104465954168982) (lf 104465954168982)) (lf 14832771277) (lf 61029808136231)) (node (node (lf 53328528777241) (lf 3408193) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723570860077) (lf 12214648886) (lf 68723570860077) (lf 68723570860077)) (lf 121510330671253) (lf 110016382146554406048989228))) (node (node (node (lf 40134926082057) (lf 8121032761) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447402149) (lf 3506557) (lf 128104447402149) (lf 128104447402149)) (node (lf 7121298999747529801888) (lf 138553766936676) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 53332555767837)) (node (node (lf 46732801187861) (lf 70926889525313) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819226791) (lf 14362001415) (lf 12819226791) (lf 12819226791)) (lf 114912455614661) (lf 53332555735073)) (node (node (lf 1286173) (lf 3424537) (lf 1286173) (lf 1286173)) (node (lf 35737953542169) (lf 119856968712216) (lf 35737953542169) (lf 35737953542169)) (lf 14027448523) (lf 66527500738633)) (node (node (lf 8265006124671624773776) (lf 3490121) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115557138605) (lf 136351925076026) (lf 106115557138605) (lf 106115557138605)) (lf 53332287348821) (lf 9298226494919463764140))) (node (node (node (lf 1679493) (lf 2089195) (lf 1679493) (lf 1679493)) (node (lf 58827026571307) (lf 12214902838) (lf 58827026571307) (lf 58827026571307)) (node (lf 46734143692867) (lf 139654889193596) (lf 46734143692867) (lf 46734143692867)) (lf 139103322218653)) (node (node (lf 7822230220957683957892) (lf 141304224686305) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132504104607919) (lf 16912449543) (lf 132504104607919) (lf 132504104607919)) (lf 8560262142083443753096) (lf 123709890961617)) (node (node (lf 10805813397) (lf 3227941) (lf 10805813397) (lf 10805813397)) (node (lf 101717107875993) (lf 119858042454056) (lf 101717107875993) (lf 101717107875993)) (lf 62127843418185) (lf 136904835670185)) (node (node (lf 29140078370853) (lf 3359067) (lf 29140078370853) (lf 29140078370853)) (node (lf 35738356211759) (lf 117661166649416) (lf 35738356211759) (lf 35738356211759)) (lf 53332287234073) (lf 132507192090831)))) (node (node (node (node (lf 1204357) (lf 111225898279995991730552880) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 3424615) (lf 1368103) (lf 1368103)) (node (lf 140200551866543) (lf 119861129461846) (lf 140200551866543) (lf 140200551866543)) (lf 123709622395033)) (node (node (lf 927837191354318982) (lf 1153060608667254972) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315234853) (lf 15704563818) (lf 7315234853) (lf 7315234853)) (lf 7822338331541218279556) (lf 69825364451407)) (node (node (lf 84628054252200188107210772) (lf 3482023) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 103366442524836) (lf 14362001425) (lf 103366442524836) (lf 103366442524836)) (lf 6241755211) (lf 130307766132933)) (node (node (lf 14966595743) (lf 3473717) (lf 14966595743) (lf 14966595743)) (node (lf 11584834534455803985946) (lf 131953475846196) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 1744981) (lf 68726792478821))) (node (node (node (lf 1220741) (lf 1040505) (lf 1220741) (lf 1220741)) (node (lf 26940786647049) (lf 3424633) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115691421873) (lf 139652607492186) (lf 106115691421873) (lf 106115691421873)) (lf 14967070923)) (node (node (lf 10403111059) (lf 70927023841377) (lf 10403111059) (lf 10403111059)) (node (lf 7449485359) (lf 12080021511) (lf 7449485359) (lf 7449485359)) (lf 963880284776317062) (lf 9371954918371161194654)) (node (node (lf 32437673631771) (lf 3260687) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515577) (lf 16912449553) (lf 1515577) (lf 1515577)) (lf 15906611405) (lf 66527500755045)) (node (node (lf 87046200935750735069642768) (lf 3522881) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 68723839311925) (lf 138550679928886) (lf 68723839311925) (lf 68723839311925)) (lf 120960574849172) (lf 130307900350637))) (node (node (node (lf 6198790635083801870468) (lf 141303956054201) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716705222821) (lf 3408255) (lf 101716705222821) (lf 101716705222821)) (node (lf 9445602264933327044768) (lf 16643981414) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 68725718556701)) (node (node (lf 86321931657363) (lf 70926620958785) (lf 86321931657363) (lf 86321931657363)) (node (lf 62125695688749) (lf 15033171975) (lf 62125695688749) (lf 62125695688749)) (lf 128107132035271) (lf 106390194929471083827036192)) (node (node (lf 6241361947) (lf 3162395) (lf 6241361947) (lf 6241361947)) (node (lf 66524279119897) (lf 128653061865496) (lf 66524279119897) (lf 66524279119897)) (lf 13893198023) (lf 66528037642281)) (node (node (lf 2885984291) (lf 3244363) (lf 2885984291) (lf 2885984291)) (node (lf 139101174472861) (lf 116561118134336) (lf 139101174472861) (lf 139101174472861)) (lf 53332287348809) (lf 69826572574827))) (node (node (node (lf 918828892453732484) (lf 1925307) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 58827831861283) (lf 12885991488) (lf 58827831861283) (lf 58827831861283)) (lf 55531042021443) (lf 8265136760400524181660)) (node (node (lf 84023517546408279781031942) (lf 141303956119745) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 132504104607913) (lf 10200743953) (lf 132504104607913) (lf 132504104607913)) (lf 58829979623499) (lf 141302345474209)) (node (node (lf 14832345237) (lf 3227943) (lf 14832345237) (lf 14832345237)) (node (lf 106115288703129) (lf 128654135607336) (lf 106115288703129) (lf 106115288703129)) (lf 101553901283135817486237712) (lf 1117020815994978472)) (node (node (lf 88253503491431971867082756) (lf 3277151) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823350956063) (lf 13422608456) (lf 69823350956063) (lf 69823350956063)) (lf 119311441764553) (lf 140203773485231)))) (node (node (node (node (lf 1335431) (lf 132507192074417) (lf 1335431) (lf 1335431)) (node (lf 56628003266595) (lf 3457387) (lf 56628003266595) (lf 56628003266595)) (node (lf 9371810785588751548590) (lf 128657222615126) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 9150593986187708924056)) (node (node (lf 401425) (lf 17249067247) (lf 401425) (lf 401425)) (node (lf 11611234469) (lf 16644087928) (lf 11611234469) (lf 11611234469)) (lf 8412670172896167501956) (lf 123710025162959)) (node (node (lf 88520954929301) (lf 3178761) (lf 88520954929301) (lf 88520954929301)) (node (lf 846777897163456660) (lf 15033171985) (lf 846777897163456660) (lf 846777897163456660)) (lf 7315529805) (lf 129757943210180)) (node (node (lf 14966579351) (lf 3359035) (lf 14966579351) (lf 14966579351)) (node (lf 1548349) (lf 102266795671606) (lf 1548349) (lf 1548349)) (lf 1531274456747122756) (lf 68726792478765))) (node (node (node (lf 188423) (lf 1040487) (lf 188423) (lf 188423)) (node (lf 89464347826477860678582308) (lf 3539321) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 141300197744825) (lf 131956428636256) (lf 141300197744825) (lf 141300197744825)) (lf 53332555817045)) (node (node (lf 29138736029715) (lf 70927023808577) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449600047) (lf 12482723847) (lf 7449600047) (lf 7449600047)) (lf 44535120453701) (lf 1843297)) (node (node (lf 50031738740763) (lf 3227925) (lf 50031738740763) (lf 50031738740763)) (node (lf 66524279136309) (lf 92369177608216) (lf 66524279136309) (lf 66524279136309)) (lf 5436465223) (lf 62129454243913)) (node (node (lf 123705863954585) (lf 3195205) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723570810909) (lf 116560715481146) (lf 68723570810909) (lf 68723570810909)) (lf 119311441649815) (lf 139104396091597))) (node (node (node (lf 368657) (lf 140754200232120) (lf 368657) (lf 368657)) (node (lf 128104447385737) (lf 1187845) (lf 128104447385737) (lf 128104447385737)) (node (lf 5033730115) (lf 136355146301546) (lf 5033730115) (lf 5033730115)) (lf 123709890977949)) (node (node (lf 117108525670547) (lf 141304358969569) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737416605737) (lf 835591) (lf 35737416605737) (lf 35737416605737)) (lf 128107132035269) (lf 141302345490653)) (node (node (lf 4093878293) (lf 3522845) (lf 4093878293) (lf 4093878293)) (node (lf 66524279021593) (lf 139648178307096) (lf 66524279021593) (lf 66524279021593)) (lf 16040714439) (lf 132506789388489)) (node (node (lf 11476983971) (lf 3260753) (lf 11476983971) (lf 11476983971)) (node (lf 9298023808194401697948) (lf 125357211287616) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 66526426882073) (lf 62129856897103))) (node (node (node (lf 385055) (lf 70926889492573) (lf 385055) (lf 385055)) (node (lf 129204227498147) (lf 14228168788) (lf 129204227498147) (lf 129204227498147)) (lf 55531042086981) (lf 9298167940976408625308)) (node (node (lf 118208171548823) (lf 9482770506746634698944) (lf 118208171548823) (lf 118208171548823)) (node (lf 8855301943827497287824) (lf 12080021521) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 12175256455500821782594) (lf 9445746397716005191840)) (node (node (lf 2214846487) (lf 3506473) (lf 2214846487) (lf 2214846487)) (node (lf 136901614280857) (lf 139649252048936) (lf 136901614280857) (lf 136901614280857)) (lf 132505178595533) (lf 59930564976683)) (node (node (lf 125905424130211) (lf 3440993) (lf 125905424130211) (lf 125905424130211)) (node (lf 69823216705583) (lf 138551887888456) (lf 69823216705583) (lf 69823216705583)) (lf 136904298930391) (lf 1144046262788145326)))) (node (node (node (node (lf 1597603) (lf 132507057856689) (lf 1597603) (lf 1597603)) (node (lf 100616656707747) (lf 3408241) (lf 100616656707747) (lf 100616656707747)) (node (lf 1581121) (lf 139652339056726) (lf 1581121) (lf 1581121)) (lf 51133398212635)) (node (node (lf 1450129) (lf 141304358756543) (lf 1450129) (lf 1450129)) (node (lf 15906250925) (lf 17046741118) (lf 15906250925) (lf 15906250925)) (lf 56630151028807) (lf 140202833862815)) (node (node (lf 119307817394325) (lf 3195149) (lf 119307817394325) (lf 119307817394325)) (node (lf 105015777091735) (lf 835601) (lf 105015777091735) (lf 105015777091735)) (lf 13758980293) (lf 1062977070777794724)) (node (node (lf 35736342749209) (lf 3211583) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723839311931) (lf 117659958689846) (lf 68723839311931) (lf 68723839311931)) (lf 12544200349672429617172) (lf 68727060930637))) (node (node (node (lf 1237127) (lf 843831) (lf 1237127) (lf 1237127)) (node (lf 89464347826477860678565896) (lf 3391869) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 106115557171377) (lf 15301656676) (lf 106115557171377) (lf 106115557171377)) (lf 68725718605909)) (node (node (lf 46732801122323) (lf 70926889590897) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040468655) (lf 13422362631) (lf 16040468655) (lf 16040468655)) (lf 99135754527527676485877828) (lf 70925010329681)) (node (node (lf 120407060603027) (lf 3211543) (lf 120407060603027) (lf 120407060603027)) (node (lf 31339772715033) (lf 105563317338136) (lf 31339772715033) (lf 31339772715033)) (lf 6375989323) (lf 57731273269289)) (node (node (lf 123708011454621) (lf 3375433) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557187741) (lf 125356808634426) (lf 106115557187741) (lf 106115557187741)) (lf 118761685827734) (lf 9298240007368016167116))) (node (node (node (lf 1417361) (lf 2089213) (lf 1417361) (lf 1417361)) (node (lf 8560081976655523119240) (lf 11275378728) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13624713411) (lf 138554572243056) (lf 13624713411) (lf 13624713411)) (lf 123709890928845)) (node (node (lf 117110136316053) (lf 141304358772929) (lf 117110136316053) (lf 117110136316053)) (node (lf 91880723694654925561987088) (lf 16107044871) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 7969930299079227113608) (lf 123710025179297)) (node (node (lf 10805813403) (lf 3359011) (lf 10805813403) (lf 10805813403)) (node (lf 136901614297269) (lf 105564391079976) (lf 136901614297269) (lf 136901614297269)) (lf 53331750412361) (lf 128108474212521)) (node (node (lf 55528088969251) (lf 3424597) (lf 55528088969251) (lf 55528088969251)) (node (lf 35738356244535) (lf 136352327729216) (lf 35738356244535) (lf 35738356244535)) (lf 66526426865737) (lf 69826438324327))) (node (node (node (lf 1433745) (lf 14020102025498287898684) (lf 1433745) (lf 1433745)) (node (lf 1053944579064430763) (lf 14630821978) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 117111478853827) (lf 69825498701915)) (node (node (lf 6715326495144419672198) (lf 3195139) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1387141674337476644) (lf 12482723857) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 120410282221763) (lf 1876069)) (node (node (lf 6375596059) (lf 3309867) (lf 6375596059) (lf 6375596059)) (node (lf 136901614182553) (lf 109963242962996) (lf 136901614182553) (lf 136901614182553)) (lf 132505178579145) (lf 1630363545428901930)) (node (node (lf 99517413531813) (lf 3539297) (lf 99517413531813) (lf 99517413531813)) (node (lf 140200686117051) (lf 123159530176596) (lf 140200686117051) (lf 140200686117051)) (lf 136903762043033) (lf 62129856946257))))) (node (node (node (node (node (lf 548883) (lf 111225898279995991999184944) (lf 548883) (lf 548883)) (node (lf 8412490009117514285188) (lf 3506533) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140200686117023) (lf 136353669906516) (lf 140200686117023) (lf 140200686117023)) (lf 119311307448473)) (node (node (lf 1433759) (lf 16980484285) (lf 1433759) (lf 1433759)) (node (lf 3288703013) (lf 835589) (lf 3288703013) (lf 3288703013)) (lf 125907840344261) (lf 69825498701855)) (node (node (lf 48930482233353) (lf 3326211) (lf 48930482233353) (lf 48930482233353)) (node (lf 103916265447589) (lf 13422960712) (lf 103916265447589) (lf 103916265447589)) (lf 1679437) (lf 1603338648727093284)) (node (node (lf 10805829787) (lf 3375413) (lf 10805829787) (lf 10805829787)) (node (lf 34638576050203) (lf 125356405981236) (lf 34638576050203) (lf 34638576050203)) (lf 8855446076609906966672) (lf 68727060930667))) (node (node (node (lf 303109) (lf 9445818464107209818288) (lf 303109) (lf 303109)) (node (lf 1384489) (lf 3539313) (lf 1384489) (lf 1384489)) (node (lf 96718788228421268019740704) (lf 131956025983066) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 1558296054712582170)) (node (node (lf 1812127763) (lf 2105473) (lf 1812127763) (lf 1812127763)) (node (lf 1433647) (lf 10201653272) (lf 1433647) (lf 1433647)) (lf 118211393167559) (lf 140202699579551)) (node (node (lf 7969822190145161576584) (lf 3162383) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 101167352037526) (lf 16107315312) (lf 101167352037526) (lf 101167352037526)) (lf 15906513101) (lf 13208364209916567142438)) (node (node (lf 53330676293661) (lf 3440961) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723570860061) (lf 128655075131446) (lf 68723570860061) (lf 68723570860061)) (lf 120960776315076) (lf 132507057873125))) (node (node (node (lf 79790579942186610048679940) (lf 13872528070709319761976) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104984289447) (lf 3539325) (lf 128104984289447) (lf 128104984289447)) (node (lf 9445602264933595545776) (lf 139653278580836) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 68725987057741)) (node (node (lf 83417800140907063963435012) (lf 70926889394241) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040452263) (lf 14362402902) (lf 16040452263) (lf 16040452263)) (lf 128106595147973) (lf 106390194929471084095537232)) (node (node (lf 2214830107) (lf 3473689) (lf 2214830107) (lf 2214830107)) (node (lf 66524816023605) (lf 123155503644696) (lf 66524816023605) (lf 66524816023605)) (lf 14027448519) (lf 66527500738601)) (node (node (lf 8265006124671624741008) (lf 3539273) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115557138589) (lf 138550948364346) (lf 106115557138589) (lf 106115557138589)) (lf 48934106603593) (lf 9298240007367613317292))) (node (node (node (lf 1417373) (lf 2089179) (lf 1417373) (lf 1417373)) (node (lf 58827831877675) (lf 12482723845) (lf 58827831877675) (lf 58827831877675)) (lf 55530236715075) (lf 139103053717709)) (node (node (lf 1237015) (lf 141304224686273) (lf 1237015) (lf 1237015)) (node (lf 106114751766697) (lf 16912539772) (lf 106114751766697) (lf 106114751766697)) (lf 1663051) (lf 141302345474265)) (node (node (lf 12684894365) (lf 3309861) (lf 12684894365) (lf 12684894365)) (node (lf 136901614297257) (lf 123156577386536) (lf 136901614297257) (lf 136901614297257)) (lf 62128917192781) (lf 1117024664621449416)) (node (node (lf 55528357437477) (lf 3391835) (lf 55528357437477) (lf 55528357437477)) (node (lf 35738356211743) (lf 119860189937736) (lf 35738356211743) (lf 35738356211743)) (lf 66526963769369) (lf 132507192090799)))) (node (node (node (node (lf 1335429) (lf 111225898279994892218925104) (lf 1335429) (lf 1335429)) (node (lf 56627600613411) (lf 3457383) (lf 56627600613411) (lf 56627600613411)) (node (lf 140200551833775) (lf 123159664394326) (lf 140200551833775) (lf 140200551833775)) (lf 136904298930329)) (node (node (lf 1187857) (lf 2089087) (lf 1187857) (lf 1187857)) (node (lf 7315365933) (lf 16107044869) (lf 7315365933) (lf 7315365933)) (lf 8412634141899923931268) (lf 69825364451359)) (node (node (lf 84628054252196339615170568) (lf 3514795) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 103366442524820) (lf 14362484822) (lf 103366442524820) (lf 103366442524820)) (lf 7315497035) (lf 130307766132901)) (node (node (lf 10671579287) (lf 3506485) (lf 10671579287) (lf 10671579287)) (node (lf 1414163272302936090) (lf 136351522422836) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 51133264076869) (lf 59930565189709))) (node (node (node (lf 1351813) (lf 991335) (lf 1351813) (lf 1351813)) (node (lf 57727649128485) (lf 3449251) (lf 57727649128485) (lf 57727649128485)) (node (lf 106115691421857) (lf 125359358771296) (lf 106115691421857) (lf 106115691421857)) (lf 14967070875)) (node (node (lf 84672462880915) (lf 70927023841345) (lf 84672462880915) (lf 84672462880915)) (node (lf 3154468903) (lf 12080701492) (lf 3154468903) (lf 3154468903)) (lf 963883583378350214) (lf 9371954918371161129118)) (node (node (lf 50029859676187) (lf 3293455) (lf 50029859676187) (lf 50029859676187)) (node (lf 35737953558581) (lf 16912621692) (lf 35737953558581) (lf 35737953558581)) (lf 8707854109071898132676) (lf 57731273498697)) (node (node (lf 106113677910173) (lf 3547567) (lf 106113677910173) (lf 106113677910173)) (node (lf 68723839311917) (lf 139650191573046) (lf 68723839311917) (lf 68723839311917)) (lf 990910679573102740) (lf 139104396091621))) (node (node (node (lf 7379382255801213173892) (lf 136904835801273) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104984289445) (lf 3539327) (lf 128104984289445) (lf 128104984289445)) (node (lf 9445602263833815416992) (lf 16912449638) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 123709890978005)) (node (node (lf 99516071190675) (lf 70926084087873) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737416622121) (lf 15033491552) (lf 35737416622121) (lf 35737416622121)) (lf 128107668906183) (lf 106390194929469984315408416)) (node (node (lf 2214830101) (lf 3277083) (lf 2214830101) (lf 2214830101)) (node (lf 35737953443865) (lf 131951596797976) (lf 35737953443865) (lf 35737953443865)) (lf 14966972619) (lf 62129453998121)) (node (node (lf 1306066984232058915) (lf 3342667) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 139100905971885) (lf 117660629778496) (lf 139100905971885) (lf 139100905971885)) (lf 66526963769431) (lf 62129856929871))) (node (node (node (lf 253969) (lf 1794235) (lf 253969) (lf 253969)) (node (lf 10994520702001000833058) (lf 13422362629) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 46734412161093) (lf 9298167940976811344028)) (node (node (lf 100615582834835) (lf 141303419248833) (lf 100615582834835) (lf 100615582834835)) (node (lf 7084346957107568115856) (lf 10201735192) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 50033081278531) (lf 123709622460577)) (node (node (lf 14832607389) (lf 3408169) (lf 14832607389) (lf 14832607389)) (node (lf 136902151184565) (lf 131952670539816) (lf 136902151184565) (lf 136902151184565)) (lf 101553901350691461298487312) (lf 1117024664621220008)) (node (node (lf 88255274378863047984037892) (lf 3318163) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 34638576148527) (lf 128656283091016) (lf 34638576148527) (lf 34638576148527)) (lf 136903762043093) (lf 1144046262788374734)))) (node (node (node (node (lf 1597575) (lf 132507191877809) (lf 1597575) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 3342701) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 9371810785588751548574) (lf 131955757547606) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 1794139)) (node (node (lf 663569) (lf 17249067231) (lf 663569) (lf 663569)) (node (lf 12684992683) (lf 16912449541) (lf 12684992683) (lf 12684992683)) (lf 1630279) (lf 140202833862871)) (node (node (lf 101715094462613) (lf 3211529) (lf 101715094462613) (lf 101715094462613)) (node (lf 1499191) (lf 15033573472) (lf 1499191) (lf 1499191)) (lf 6241755205) (lf 129757943210148)) (node (node (lf 14966841503) (lf 3391803) (lf 14966841503) (lf 14966841503)) (node (lf 35738222026805) (lf 105565330604086) (lf 35738222026805) (lf 35738222026805)) (lf 1531274456747122708) (lf 68727060930661))) (node (node (node (lf 319495) (lf 1040471) (lf 319495) (lf 319495)) (node (lf 89464347790445215167578120) (lf 3187075) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 106115691323553) (lf 136354475212896) (lf 106115691323553) (lf 106115691323553)) (lf 68725987057755)) (node (node (lf 46730922074131) (lf 70927023743073) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879702699) (lf 12483354682) (lf 11879702699) (lf 11879702699)) (lf 57729796874309) (lf 53332690051153)) (node (node (lf 50031738707987) (lf 3277077) (lf 50031738707987) (lf 50031738707987)) (node (lf 35737953558569) (lf 98966247473176) (lf 35737953558569) (lf 35737953558569)) (lf 6376005711) (lf 62129454243881)) (node (node (lf 123708011454623) (lf 3227973) (lf 123708011454623) (lf 123708011454623)) (node (lf 95507501207548606221221916) (lf 117660227125306) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 122609976533143) (lf 139104396091565))) (node (node (node (lf 630801) (lf 136904768684216) (lf 630801) (lf 630801)) (node (lf 101716705222793) (lf 1089553) (lf 101716705222793) (lf 101716705222793)) (node (lf 5033746499) (lf 138554169589866) (lf 5033746499) (lf 5033746499)) (lf 121510733455565)) (node (node (lf 117110136283283) (lf 141304358969537) (lf 117110136283283) (lf 117110136283283)) (node (lf 62125695672361) (lf 1106022) (lf 62125695672361) (lf 62125695672361)) (lf 128107668906181) (lf 123710025212065)) (node (node (lf 6241361941) (lf 3408159) (lf 6241361941) (lf 6241361941)) (node (lf 106115288719541) (lf 98967321215016) (lf 106115288719541) (lf 106115288719541)) (lf 16040845519) (lf 132506789388457)) (node (node (lf 93469629776035) (lf 3342673) (lf 93469629776035) (lf 93469629776035)) (node (lf 9298023808194401632412) (lf 12885737536) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 53332287332425) (lf 62129856897071))) (node (node (node (lf 647199) (lf 1711438235534458972) (lf 647199) (lf 647199)) (node (lf 129204361715875) (lf 14362001413) (lf 129204361715875) (lf 129204361715875)) (lf 97926090784102505085681668) (lf 1826911)) (node (node (lf 118209782161559) (lf 9482761497348356702400) (lf 118209782161559) (lf 118209782161559)) (node (lf 1482805) (lf 12080783412) (lf 1482805) (lf 1482805)) (lf 12175328513094859710530) (lf 9445746397716005126304)) (node (node (lf 4228128799) (lf 3522857) (lf 4228128799) (lf 4228128799)) (node (lf 106115288604825) (lf 100067638165556) (lf 106115288604825) (lf 106115288604825)) (lf 123709085573321) (lf 1630363545496281162)) (node (node (lf 99517413499043) (lf 3473761) (lf 99517413499043) (lf 99517413499043)) (node (lf 69823216705567) (lf 139651399532616) (lf 69823216705567) (lf 69823216705567)) (lf 123709622509721) (lf 1144045712696787118)))) (node (node (node (node (lf 873787397950718084) (lf 141303419347153) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 100617059377319) (lf 3441009) (lf 100617059377319) (lf 100617059377319)) (node (lf 70922862583841) (lf 123159932829786) (lf 70922862583841) (lf 70922862583841)) (lf 52232909840411)) (node (node (lf 1712273) (lf 17114718431) (lf 1712273) (lf 1712273)) (node (lf 12684992677) (lf 1187847) (lf 12684992677) (lf 12684992677)) (lf 56630687899719) (lf 122610245099727)) (node (node (lf 101715094446217) (lf 3244301) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107859607) (lf 1187942) (lf 101717107859607) (lf 101717107859607)) (lf 14832738507) (lf 7449944167)) (node (node (lf 53328528793625) (lf 3309887) (lf 53328528793625) (lf 53328528793625)) (node (lf 33539064504365) (lf 119858981978166) (lf 33539064504365) (lf 33539064504365)) (lf 121510599237829) (lf 68727060930605))) (node (node (node (lf 1368199) (lf 712759) (lf 1368199) (lf 1368199)) (node (lf 97318121824421) (lf 3416479) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115557105825) (lf 128658162139236) (lf 106115557105825) (lf 106115557105825)) (lf 51133398294557)) (node (node (lf 29139004497941) (lf 70926889590881) (lf 29139004497941) (lf 29139004497941)) (node (lf 11745452199) (lf 13422878792) (lf 11745452199) (lf 11745452199)) (lf 99135754527523827993837576) (lf 53332689952801)) (node (node (lf 837756402579759250) (lf 3227927) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 66524279136297) (lf 109961363914776) (lf 66524279136297) (lf 66524279136297)) (lf 7449731147) (lf 66528037642341)) (node (node (lf 123708011454617) (lf 3408201) (lf 123708011454617) (lf 123708011454617)) (node (lf 103916399665325) (lf 12483084346) (lf 103916399665325) (lf 103916399665325)) (lf 999917878962077846) (lf 9298240007368016167084))) (node (node (node (lf 1679505) (lf 2072811) (lf 1679505) (lf 1679505)) (node (lf 8560118005452542083208) (lf 12080021509) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 13624729795) (lf 139654083887216) (lf 13624729795) (lf 13624729795)) (lf 139103322218709)) (node (node (lf 117110136348821) (lf 141304224751857) (lf 117110136348821) (lf 117110136348821)) (node (lf 91882494582086001678942224) (lf 16107233392) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 8560226109437932765320) (lf 141302345490641)) (node (node (lf 10537361557) (lf 3424547) (lf 10537361557) (lf 10537361557)) (node (lf 106115288719529) (lf 109962437656616) (lf 106115288719529) (lf 106115288719529)) (lf 62127843434569) (lf 136905372803273)) (node (node (lf 29140078338083) (lf 3473749) (lf 29140078338083) (lf 29140078338083)) (node (lf 35738356244527) (lf 138551351017536) (lf 35738356244527) (lf 35738356244527)) (lf 48933972287513) (lf 61030076833871))) (node (node (node (lf 1695889) (lf 1711436585126035516) (lf 1695889) (lf 1695889)) (node (lf 1417261) (lf 15033171973) (lf 1417261) (lf 1417261)) (lf 125907571876035) (lf 53332690034719)) (node (node (lf 7895918115861830975622) (lf 3219847) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1387141674337476628) (lf 12483436602) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 129206509461699) (lf 57731139018789)) (node (node (lf 4228112407) (lf 3457325) (lf 4228112407) (lf 4228112407)) (node (lf 7084382990303170461848) (lf 116560312827956) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 132506252353741) (lf 15906726091)) (node (node (lf 125905692598437) (lf 3375461) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115691372719) (lf 125358553464916) (lf 106115691372719) (lf 106115691372719)) (lf 123709622493385) (lf 62129856946225))))) (node (node (node (node (node (lf 548899) (lf 111225344864161882050265136) (lf 548899) (lf 548899)) (node (lf 8412526040113556504708) (lf 3539301) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 105015911309487) (lf 138552693194836) (lf 105015911309487) (lf 105015911309487)) (lf 136903762026649)) (node (node (lf 1695903) (lf 141304224653501) (lf 1695903) (lf 1695903)) (node (lf 7315267629) (lf 1089638) (lf 7315267629) (lf 7315267629)) (lf 125908377215173) (lf 69825364451415)) (node (node (lf 84626873552489231146975240) (lf 3416479) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 103916265447573) (lf 14227767313) (lf 103916265447573) (lf 103916265447573)) (lf 5436448843) (lf 1603340847750348836)) (node (node (lf 10805829783) (lf 3391797) (lf 10805829783) (lf 10805829783)) (node (lf 1414164371881812010) (lf 12080431156) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 8855446076609906933904) (lf 62129722712141))) (node (node (node (lf 565253) (lf 9445818464106941382832) (lf 565253) (lf 565253)) (node (lf 26940786663461) (lf 3252619) (lf 26940786663461) (lf 26940786663461)) (node (lf 96718788228420168508112928) (lf 136354072559706) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 1558297154224209946)) (node (node (lf 10134659219) (lf 70927023841401) (lf 10134659219) (lf 10134659219)) (node (lf 3288719403) (lf 11274616839) (lf 3288719403) (lf 3288719403)) (lf 118211393151171) (lf 9371954918371161194702)) (node (node (lf 7969822190145161560200) (lf 3211535) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 855785096552431766) (lf 16643981329) (lf 855785096552431766) (lf 855785096552431766)) (lf 14832738501) (lf 1908841)) (node (node (lf 53330676293657) (lf 3473729) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738221977645) (lf 131953610063926) (lf 35738221977645) (lf 35738221977645)) (lf 120960776315028) (lf 139104127639781))) (node (node (node (lf 79791760605864921497911300) (lf 141303956185305) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128105521160359) (lf 3359103) (lf 128105521160359) (lf 128105521160359)) (node (lf 9445602264933595545760) (lf 15704342630) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 68725987057693)) (node (node (lf 83418980732527781374738436) (lf 70926621089889) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040583343) (lf 14630469639) (lf 16040583343) (lf 16040583343)) (lf 110514274869385) (lf 106390194929471084095537184)) (node (node (lf 1946378261) (lf 3490073) (lf 1946378261) (lf 1946378261)) (node (lf 31339638497305) (lf 125354526933016) (lf 31339638497305) (lf 31339638497305)) (lf 14966989007) (lf 57731139051561)) (node (node (lf 1335331) (lf 3162443) (lf 1335331) (lf 1335331)) (node (lf 139101174472885) (lf 139650460008506) (lf 139101174472885) (lf 139101174472885)) (lf 66526426882133) (lf 1957999))) (node (node (node (lf 1679517) (lf 2089147) (lf 1679517) (lf 1679517)) (node (lf 32438747488291) (lf 12483338298) (lf 32438747488291) (lf 32438747488291)) (lf 46734412128323) (lf 139103053717661)) (node (node (lf 47830836387863) (lf 141303956250849) (lf 47830836387863) (lf 47830836387863)) (node (lf 132503030833321) (lf 17046683655) (lf 132503030833321) (lf 132503030833321)) (lf 50033081294923) (lf 123709890961569)) (node (node (lf 14832378013) (lf 3162407) (lf 14832378013) (lf 14832378013)) (node (lf 136901614297241) (lf 125355600674856) (lf 136901614297241) (lf 136901614297241)) (lf 62128917192777) (lf 1117024664621449384)) (node (node (lf 55528894308389) (lf 3440987) (lf 55528894308389) (lf 55528894308389)) (node (lf 69823350956087) (lf 123158724870216) (lf 69823350956087) (lf 69823350956087)) (lf 66526426767385) (lf 140203907735759)))) (node (node (node (node (lf 1597573) (lf 132507192107241) (lf 1597573) (lf 1597573)) (node (lf 56628003282983) (lf 3359083) (lf 56628003282983) (lf 56628003282983)) (node (lf 140200551833759) (lf 125358687682646) (lf 140200551833759) (lf 140200551833759)) (lf 136903761928345)) (node (node (lf 139273) (lf 8658083935) (lf 139273) (lf 139273)) (node (lf 90673421238059478307651620) (lf 16107217008) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 8412670170696942895236) (lf 105785658228184424395685918)) (node (node (lf 84628054252200188107210760) (lf 3547567) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 101167217803412) (lf 14630469649) (lf 101167217803412) (lf 101167217803412)) (lf 5436448837) (lf 128108474179749)) (node (node (lf 12819095707) (lf 3522869) (lf 12819095707) (lf 12819095707)) (node (lf 12819341499) (lf 138550545711156) (lf 12819341499) (lf 12819341499)) (lf 48933972254741) (lf 59930565189677))) (node (node (node (lf 1613957) (lf 991319) (lf 1613957) (lf 1613957)) (node (lf 57727649128457) (lf 3473785) (lf 57727649128457) (lf 57727649128457)) (node (lf 141300197744829) (lf 15033221216) (lf 141300197744829) (lf 141300197744829)) (lf 999920078253801626)) (node (node (lf 1220629) (lf 70927023808625) (lf 1220629) (lf 1220629)) (node (lf 4228243499) (lf 12214255623) (lf 4228243499) (lf 4228243499)) (lf 963883583311200390) (lf 9371954918370892693662)) (node (node (lf 50031738724379) (lf 3178773) (lf 50031738724379) (lf 50031738724379)) (node (lf 31339772813353) (lf 17046683665) (lf 31339772813353) (lf 31339772813353)) (lf 1695823) (lf 57731273498665)) (node (node (lf 123705863954589) (lf 3457347) (lf 123705863954589) (lf 123705863954589)) (node (lf 68723839311901) (lf 105565599039546) (lf 68723839311901) (lf 68723839311901)) (lf 1761367) (lf 132507057823949))) (node (node (node (lf 7379454313395251101828) (lf 140754200363224) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716168319113) (lf 1105925) (lf 101716168319113) (lf 101716168319113)) (node (lf 1597507) (lf 17046683750) (lf 1597507) (lf 1597507)) (lf 123709890977997)) (node (node (lf 117108257235091) (lf 141304359002361) (lf 117108257235091) (lf 117108257235091)) (node (lf 62125695688745) (lf 15301640199) (lf 62125695688745) (lf 62125695688745)) (lf 128106595147913) (lf 123710025212121)) (node (node (lf 4093911069) (lf 3440925) (lf 4093911069) (lf 4093911069)) (node (lf 66524816023593) (lf 136349643374616) (lf 66524816023593) (lf 66524816023593)) (lf 16040714443) (lf 66527500509225)) (node (node (lf 11208532131) (lf 3178833) (lf 11208532131) (lf 11208532131)) (node (lf 139100905971869) (lf 119859653066816) (lf 139100905971869) (lf 139100905971869)) (lf 53332287348761) (lf 62129856929839))) (node (node (node (lf 385041) (lf 1144052859522465978) (lf 385041) (lf 385041)) (node (lf 10994736874783114616866) (lf 13422862408) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55530505183301) (lf 9298167940976811278492)) (node (node (lf 118207768879251) (lf 9482770506747171700928) (lf 118207768879251) (lf 118207768879251)) (node (lf 8855234388183685070992) (lf 11274616849) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 58829979639883) (lf 9445746397716005191888)) (node (node (lf 1302559) (lf 3424553) (lf 1302559) (lf 1302559)) (node (lf 101716973658265) (lf 136350717116456) (lf 101716973658265) (lf 101716973658265)) (lf 114912858317001) (lf 1925227)) (node (node (lf 88255274414894044026257412) (lf 3375457) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 34638576148511) (lf 131954818023496) (lf 34638576148511) (lf 34638576148511)) (lf 119311441764505) (lf 1144046262788374702)))) (node (node (node (node (lf 1335443) (lf 141303419347177) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 3285391) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 9371810785588751483038) (lf 136353804124246) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 52233044189259)) (node (node (lf 1187977) (lf 17249067199) (lf 1187977) (lf 1187977)) (node (lf 11879686309) (lf 16912523388) (lf 11879686309) (lf 11879686309)) (lf 56629748359235) (lf 123710025162911)) (node (node (lf 119307280507029) (lf 3227913) (lf 119307280507029) (lf 119307280507029)) (node (lf 4228325431) (lf 15301640209) (lf 4228325431) (lf 4228325431)) (lf 7315628109) (lf 127558718357668)) (node (node (lf 8191210140627843104918) (lf 3522875) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738222026797) (lf 109963377180726) (lf 35738222026797) (lf 35738222026797)) (lf 1531272257522401300) (lf 62129722662989))) (node (node (node (lf 581639) (lf 1040439) (lf 581639) (lf 581639)) (node (lf 89464347826474012186542088) (lf 3219847) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 141300197744817) (lf 138553498501216) (lf 141300197744817) (lf 141300197744817)) (lf 53332555816989)) (node (node (lf 29139004465171) (lf 70927023743041) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879702695) (lf 12885426183) (lf 11879702695) (lf 11879702695)) (lf 44535120437257) (lf 53332690018385)) (node (node (lf 10404224882845128286226) (lf 3326229) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 35737953558553) (lf 100065759117336) (lf 35737953558553) (lf 35737953558553)) (lf 7449747535) (lf 66527500755017)) (node (node (lf 106113677893785) (lf 3342661) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115557187765) (lf 119859250413626) (lf 106115557187765) (lf 106115557187765)) (lf 122060287959238) (lf 139104127590605))) (node (node (node (lf 9887797121271134814212) (lf 1153058409375531192) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 6789194545579406164104) (lf 1187973) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1450199766641705027) (lf 139653681234026) (lf 1450199766641705027) (lf 1450199766641705027)) (lf 139103053766869)) (node (node (lf 99516339658901) (lf 141304358904033) (lf 99516339658901) (lf 99516339658901)) (node (lf 62126769446957) (lf 15704342535) (lf 62126769446957) (lf 62126769446957)) (lf 119310502109321) (lf 123710025179345)) (node (node (lf 6241624093) (lf 3522847) (lf 6241624093) (lf 6241624093)) (node (lf 101717107974313) (lf 100066832859176) (lf 101717107974313) (lf 101717107974313)) (lf 8781650092566125297862) (lf 136904835899593)) (node (node (lf 1351717) (lf 3375445) (lf 1351717) (lf 1351717)) (node (lf 9298010295745849426076) (lf 128655746220096) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 66526963769429) (lf 69826572574799))) (node (node (node (lf 9961593105864873607174) (lf 1711438235534458940) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 837765199746654370) (lf 14362386518) (lf 837765199746654370) (lf 837765199746654370)) (lf 97926681079912863791333380) (lf 53332690034775)) (node (node (lf 118209782145171) (lf 3162371) (lf 118209782145171) (lf 118209782145171)) (node (lf 33538930286629) (lf 12214255633) (lf 33538930286629) (lf 33538930286629)) (lf 113813212455107) (lf 9445746397715736690848)) (node (node (lf 6375612447) (lf 3162411) (lf 6375612447) (lf 6375612447)) (node (lf 136902151184553) (lf 102266661453876) (lf 136902151184553) (lf 136902151184553)) (lf 132506252353743) (lf 1630363545496281130)) (node (node (lf 125905692565667) (lf 3490145) (lf 125905692565667) (lf 125905692565667)) (node (lf 96114251527134608588390430) (lf 117661971955796) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 136903762043081) (lf 1974385)))) (node (node (node (node (lf 1089541) (lf 132506789224625) (lf 1089541) (lf 1089541)) (node (lf 100617059360931) (lf 3457393) (lf 100617059360931) (lf 100617059360931)) (node (lf 96718788228421268288241712) (lf 125358956118106) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 1558297154291458122)) (node (node (lf 1204243) (lf 17114718399) (lf 1204243) (lf 1204243)) (node (lf 15906218149) (lf 1105937) (lf 15906218149) (lf 15906218149)) (lf 98530627489893313900199942) (lf 140202699612375)) (node (node (lf 119307280490633) (lf 3260685) (lf 119307280490633) (lf 119307280490633)) (node (lf 105015642742935) (lf 15704342545) (lf 105015642742935) (lf 105015642742935)) (lf 15906480331) (lf 7449927751)) (node (node (lf 53330676293663) (lf 3350935) (lf 53330676293663) (lf 53330676293663)) (node (lf 33539064504349) (lf 123157516910646) (lf 33539064504349) (lf 33539064504349)) (lf 121510599237781) (lf 68726792429645))) (node (node (node (lf 1630343) (lf 2039929) (lf 1630343) (lf 1630343)) (node (lf 101716168335525) (lf 3441021) (lf 101716168335525) (lf 101716168335525)) (node (lf 141300197728433) (lf 131956697071716) (lf 141300197728433) (lf 141300197728433)) (lf 53332555767885)) (node (node (lf 46731190542357) (lf 70926889590849) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226795) (lf 14227767303) (lf 12819226795) (lf 12819226795)) (lf 99135754527527676485877768) (lf 70925010329633)) (node (node (lf 981871590655615122) (lf 3277079) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 66524279136281) (lf 116558433779736) (lf 66524279136281) (lf 66524279136281)) (lf 6375989319) (lf 62129454227529)) (node (node (lf 7084274890716363292816) (lf 3424585) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 103916399665309) (lf 128655343566906) (lf 103916399665309) (lf 103916399665309)) (lf 122060220711062) (lf 8855504637150434525356))) (node (node (node (lf 1286277) (lf 2072795) (lf 1286277) (lf 1286277)) (node (lf 8560118009301034123400) (lf 12080685108) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 111063963566275) (lf 138555109113976) (lf 111063963566275) (lf 111063963566275)) (lf 123709890928797)) (node (node (lf 6641530511650192507012) (lf 141304224751841) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751783081) (lf 16643981319) (lf 106114751783081) (lf 106114751783081)) (lf 8560262138234951729288) (lf 123710025113761)) (node (node (lf 12684861595) (lf 3178789) (lf 12684861595) (lf 12684861595)) (node (lf 106115288719513) (lf 116559507521576) (lf 106115288719513) (lf 106115288719513)) (lf 62128917192783) (lf 136905372803241)) (node (node (lf 55528357404707) (lf 3490133) (lf 55528357404707) (lf 55528357404707)) (node (lf 35738356244511) (lf 139650862661696) (lf 35738356244511) (lf 35738356244511)) (lf 66526426865689) (lf 61030076833839))) (node (node (node (lf 1302663) (lf 14020102025498287898684) (lf 1302663) (lf 1302663)) (node (lf 3288703019) (lf 15033475168) (lf 3288703019) (lf 3288703019)) (lf 117111747289283) (lf 53332690001999)) (node (node (lf 7896026205551422750854) (lf 3227907) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1387139475112755220) (lf 12885426193) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 1053955576194228418) (lf 59930162274341)) (node (node (lf 6375596055) (lf 3178801) (lf 6375596055) (lf 6375596055)) (node (lf 9150449853405433495704) (lf 117659824472116) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 132506252353737) (lf 1071986469458493610)) (node (node (lf 125906229469349) (lf 3391845) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115691372703) (lf 14227914836) (lf 106115691372703) (lf 106115691372703)) (lf 136904298930389) (lf 62129856716849))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 111225898279995991998988336) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412526040113757855876) (lf 3359079) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 140200551866551) (lf 139652204838996) (lf 140200551866551) (lf 140200551866551)) (lf 136904298930377)) (node (node (lf 1695919) (lf 141304224522429) (lf 1695919) (lf 1695919)) (node (lf 4094009381) (lf 15704342533) (lf 4094009381) (lf 4094009381)) (lf 125908377247941) (lf 52232909938719)) (node (node (lf 84628054144109948558278664) (lf 3449251) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 103915996881045) (lf 14228267092) (lf 103915996881045) (lf 103915996881045)) (lf 5167996997) (lf 13134568226422339960868)) (node (node (lf 12819112095) (lf 3424565) (lf 12819112095) (lf 12819112095)) (node (lf 1414164371881811994) (lf 128654940913716) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 8855446076609772716176) (lf 62129722712109))) (node (node (node (lf 1122437) (lf 9445818463007429755056) (lf 1122437) (lf 1122437)) (node (lf 31339370061861) (lf 3408249) (lf 31339370061861) (lf 31339370061861)) (node (lf 106115691421881) (lf 138553095848026) (lf 106115691421881) (lf 106115691421881)) (lf 14967087323)) (node (node (lf 10403094675) (lf 70927023841393) (lf 10403094675) (lf 10403094675)) (node (lf 4228259887) (lf 11275395112) (lf 4228259887) (lf 4228259887)) (lf 927851487757353094) (lf 8265145767599913156766)) (node (node (lf 1269787) (lf 3244303) (lf 1269787) (lf 1269787)) (node (lf 104465886920854) (lf 16644186232) (lf 104465886920854) (lf 104465886920854)) (lf 15906480325) (lf 62129454243941)) (node (node (lf 87045020344130017658339344) (lf 3506497) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 35738221977629) (lf 136351656640566) (lf 35738221977629) (lf 35738221977629)) (lf 118761551593620) (lf 130307900350669))) (node (node (node (lf 110512261243017) (lf 141303956185273) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104447402121) (lf 3383707) (lf 128104447402121) (lf 128104447402121)) (node (lf 9445602264933595480224) (lf 16107044966) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 68725718556749)) (node (node (lf 83418980840616371454885892) (lf 70926621089857) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1450033) (lf 14630838362) (lf 1450033) (lf 1450033)) (lf 119311039013063) (lf 106390194929471084095471648)) (node (node (lf 4093878299) (lf 3522841) (lf 4093878299) (lf 4093878299)) (node (lf 66524279119913) (lf 10201382936) (lf 66524279119913) (lf 66524279119913)) (lf 16040730831) (lf 66528037642313)) (node (node (lf 2617548835) (lf 3195211) (lf 2617548835) (lf 2617548835)) (node (lf 139101174472877) (lf 109964048269376) (lf 139101174472877) (lf 139101174472877)) (lf 48934106603545) (lf 62129856929895))) (node (node (node (lf 1679533) (lf 1925339) (lf 1679533) (lf 1679533)) (node (lf 58827831894059) (lf 12885426181) (lf 58827831894059) (lf 58827831894059)) (lf 55530505150531) (lf 9298167940976811344076)) (node (node (lf 47832447000599) (lf 141303956250817) (lf 47832447000599) (lf 47832447000599)) (node (lf 132504104607917) (lf 17046757502) (lf 132504104607917) (lf 132504104607917)) (lf 50032947060803) (lf 141302345474257)) (node (node (lf 12684861589) (lf 3211559) (lf 12684861589) (lf 12684861589)) (node (lf 106115288703145) (lf 11275124776) (lf 106115288703145) (lf 106115288703145)) (lf 101553310987325458780586000) (lf 1080992018976014504)) (node (node (lf 55528894341157) (lf 3490139) (lf 55528894341157) (lf 55528894341157)) (node (lf 69823350956079) (lf 125357748158536) (lf 69823350956079) (lf 69823350956079)) (lf 123709622509781) (lf 140203907735727)))) (node (node (node (node (lf 1204359) (lf 132507192074449) (lf 1204359) (lf 1204359)) (node (lf 56628540153895) (lf 3391851) (lf 56628540153895) (lf 56628540153895)) (node (lf 7084410014100092207262) (lf 14362132566) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 8265118743802991411352)) (node (node (lf 270353) (lf 14093889002892771967038) (lf 270353) (lf 270353)) (node (lf 11879686315) (lf 16643981317) (lf 11879686315) (lf 11879686315)) (lf 8412670172895966150788) (lf 123710025195735)) (node (node (lf 84628054252200188107194376) (lf 3383707) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 103366241058964) (lf 14630920282) (lf 103366241058964) (lf 103366241058964)) (lf 6241787981) (lf 130307497435301)) (node (node (lf 12819095703) (lf 3408183) (lf 12819095703) (lf 12819095703)) (node (lf 855787295844155546) (lf 139650057355316) (lf 855787295844155546) (lf 855787295844155546)) (lf 51132995510293) (lf 68726792478797))) (node (node (node (lf 73735) (lf 991287) (lf 73735) (lf 73735)) (node (lf 89462576903014139050622984) (lf 3506553) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 106115691389089) (lf 128657893703776) (lf 106115691389089) (lf 106115691389089)) (lf 1810525)) (node (node (lf 15944596496403) (lf 70927023808609) (lf 15944596496403) (lf 15944596496403)) (node (lf 4228243495) (lf 12214919222) (lf 4228243495) (lf 4228243495)) (lf 1646665) (lf 9371950412022486253726)) (node (node (lf 50029859659795) (lf 3195157) (lf 50029859659795) (lf 50029859659795)) (node (lf 31339772813337) (lf 17046839422) (lf 31339772813337) (lf 31339772813337)) (lf 5436465227) (lf 66528037642343)) (node (node (lf 106113677910169) (lf 3178821) (lf 106113677910169) (lf 106113677910169)) (node (lf 68723570810925) (lf 109963645616186) (lf 68723570810925) (lf 68723570810925)) (lf 122610110881943) (lf 132507057823917))) (node (node (node (lf 237585) (lf 140754200363192) (lf 237585) (lf 237585)) (node (lf 128105521160357) (lf 1106053) (lf 128105521160357) (lf 128105521160357)) (node (lf 4765294659) (lf 131957099724906) (lf 4765294659) (lf 4765294659)) (lf 139103322218715)) (node (node (lf 99516339626131) (lf 141304358969585) (lf 99516339626131) (lf 99516339626131)) (node (lf 62126769446959) (lf 15301927012) (lf 62126769446959) (lf 62126769446959)) (lf 119311039013061) (lf 123710025212113)) (node (node (lf 6241394717) (lf 3490077) (lf 6241394717) (lf 6241394717)) (node (lf 66524816023577) (lf 138548666662936) (lf 66524816023577) (lf 66524816023577)) (lf 14966972615) (lf 136905372803301)) (node (node (lf 11476967587) (lf 3211601) (lf 11476967587) (lf 11476967587)) (node (lf 9298023808194401697964) (lf 123158187999296) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 48934106505241) (lf 69826572574823))) (node (node (node (lf 647185) (lf 2072701) (lf 647185) (lf 647185)) (node (lf 96218878664867) (lf 14227767301) (lf 96218878664867) (lf 96218878664867)) (lf 55531042054213) (lf 9298154428528259072156)) (node (node (lf 100615985504407) (lf 9482770506747171569856) (lf 100615985504407) (lf 100615985504407)) (node (lf 8855301943827497320592) (lf 11275477032) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 58829979607107) (lf 8302034753247350751392)) (node (node (lf 2214846491) (lf 3457321) (lf 2214846491) (lf 2214846491)) (node (lf 136901614280873) (lf 138549740404776) (lf 136901614280873) (lf 136901614280873)) (lf 123709085573325) (lf 61030211084363)) (node (node (lf 99517145063587) (lf 3408225) (lf 99517145063587) (lf 99517145063587)) (node (lf 69823216705591) (lf 136352864600136) (lf 69823216705591) (lf 69823216705591)) (lf 123709622509769) (lf 1080995317913600174)))) (node (node (node (node (lf 1597587) (lf 132507057856721) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 3375473) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 9371806279240076607646) (lf 138552827412566) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 52233044189211)) (node (node (lf 1319057) (lf 141304358887615) (lf 1319057) (lf 1319057)) (node (lf 12685025453) (lf 17046683653) (lf 12685025453) (lf 12685025453)) (lf 47834058006599) (lf 140202833862863)) (node (node (lf 101715631349911) (lf 3178765) (lf 101715631349911) (lf 101715631349911)) (node (lf 11437260579666835849238) (lf 15302008932) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14027432139) (lf 129757741613220)) (node (node (lf 1318945) (lf 3277117) (lf 1318945) (lf 1318945)) (node (lf 35738222026781) (lf 116560447045686) (lf 35738222026781) (lf 35738222026781)) (lf 1531274456545656852) (lf 62129722662957))) (node (node (node (lf 1122439) (lf 843863) (lf 1122439) (lf 1122439)) (node (lf 89464347826477860678582280) (lf 3375485) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 141300197744801) (lf 139653010145376) (lf 141300197744801) (lf 141300197744801)) (lf 51133398294605)) (node (node (lf 46731190509587) (lf 70927023611969) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819243183) (lf 12886007872) (lf 12819243183) (lf 12819243183)) (lf 57729796874249) (lf 53332690018337)) (node (node (lf 10404368998033204142098) (lf 3162391) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 66524816023607) (lf 102264782405656) (lf 66524816023607) (lf 66524816023607)) (lf 5302214727) (lf 66527500754985)) (node (node (lf 123705863938201) (lf 3227975) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115557187757) (lf 123157785346106) (lf 106115557187757) (lf 106115557187757)) (lf 122060287959190) (lf 139104127590573))) (node (node (node (lf 1286289) (lf 1153058409375531192) (lf 1286289) (lf 1286289)) (node (lf 8560118009301034123428) (lf 10201636888) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13356277955) (lf 136355548954736) (lf 13356277955) (lf 13356277955)) (lf 121510733455517)) (node (node (lf 117108525703317) (lf 141304358904001) (lf 117108525703317) (lf 117108525703317)) (node (lf 62126769446953) (lf 15704580202) (lf 62126769446953) (lf 62126769446953)) (lf 128106595131529) (lf 141302345490649)) (node (node (lf 85837127663781805736280084) (lf 3277089) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 101717107974297) (lf 102265856147496) (lf 101717107974297) (lf 101717107974297)) (lf 1712209) (lf 136904835899561)) (node (node (lf 29139809902627) (lf 3391829) (lf 29139809902627) (lf 29139809902627)) (node (lf 1564735) (lf 131954281152576) (lf 1564735) (lf 1564735)) (lf 53332287332377) (lf 69826572574767))) (node (node (node (lf 1302673) (lf 1711438235534327868) (lf 1302673) (lf 1302673)) (node (lf 1053937981860438178) (lf 14630469637) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 97926681115943859833552900) (lf 53332690034767)) (node (node (lf 118209782210711) (lf 3187075) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339638464533) (lf 12215001142) (lf 31339638464533) (lf 31339638464533)) (lf 120410416455883) (lf 9445746396616225063072)) (node (node (lf 2080595991) (lf 3195179) (lf 2080595991) (lf 2080595991)) (node (lf 136902151184537) (lf 105565196386356) (lf 136902151184537) (lf 136902151184537)) (lf 123709085556937) (lf 1630362445917274154)) (node (node (lf 125906229436579) (lf 3514795) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115691405495) (lf 119860995244116) (lf 106115691405495) (lf 106115691405495)) (lf 119311441666201) (lf 70926084202605)))) (node (node (node (node (lf 73733) (lf 9445818464107210014928) (lf 73733) (lf 73733)) (node (lf 783718705347707014) (lf 3482023) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 96718788228421268288241696) (lf 14630568026) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 1558297154291458074)) (node (node (lf 1543675923) (lf 17114587327) (lf 1543675923) (lf 1543675923)) (node (lf 15906349229) (lf 1187975) (lf 15906349229) (lf 15906349229)) (lf 98531217821735768159698950) (lf 122610245099679)) (node (node (lf 6789122479188201341064) (lf 3293453) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 104465954168998) (lf 15704662122) (lf 104465954168998) (lf 104465954168998)) (lf 14027432133) (lf 7449927719)) (node (node (lf 35736342732825) (lf 3375425) (lf 35736342732825) (lf 35736342732825)) (node (lf 68723570860085) (lf 125356540198966) (lf 68723570860085) (lf 68723570860085)) (lf 119311307415701) (lf 68726792429613))) (node (node (node (lf 1122313) (lf 8658034777) (lf 1122313) (lf 1122313)) (node (lf 92919941079177) (lf 3473789) (lf 92919941079177) (lf 92919941079177)) (node (lf 141300197728417) (lf 136354743648356) (lf 141300197728417) (lf 141300197728417)) (lf 68725987057749)) (node (node (lf 46732801155093) (lf 70926889525345) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452267) (lf 14228185172) (lf 16040452267) (lf 16040452267)) (lf 99135754527527676485861384) (lf 53332555800609)) (node (node (lf 981886983952629915) (lf 3408153) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 35737953542185) (lf 117657945423896) (lf 35737953542185) (lf 35737953542185)) (lf 7449862223) (lf 62129454227497)) (node (node (lf 8264866511433774596240) (lf 3457353) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 139100906021045) (lf 131953878499386) (lf 139100906021045) (lf 139100906021045)) (lf 1777753) (lf 9298240007368015970476))) (node (node (node (lf 1417349) (lf 2072763) (lf 1417349) (lf 1417349)) (node (lf 8560118009301034107016) (lf 12214255621) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1613893) (lf 139654620758136) (lf 1613893) (lf 1613893)) (lf 139103322218701)) (node (node (lf 7822122132367603810436) (lf 141304224751809) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132503030849705) (lf 16644104312) (lf 132503030849705) (lf 132503030849705)) (lf 8560262142083443769480) (lf 141302345490593)) (node (node (lf 14832345243) (lf 3195173) (lf 14832345243) (lf 14832345243)) (node (lf 136902151184567) (lf 117659019165736) (lf 136902151184567) (lf 136902151184567)) (lf 53331750395977) (lf 132506789159081)) (node (node (lf 55528894275619) (lf 3539285) (lf 55528894275619) (lf 55528894275619)) (node (lf 69823350956091) (lf 116561655005256) (lf 69823350956091) (lf 69823350956091)) (lf 66526963769417) (lf 140203907735787))) (node (node (node (lf 1433735) (lf 17249050861) (lf 1433735) (lf 1433735)) (node (lf 3020251173) (lf 15301640197) (lf 3020251173) (lf 3020251173)) (lf 125908377182403) (lf 69825498701911)) (node (node (lf 1253401) (lf 3252619) (lf 1253401) (lf 1253401)) (node (lf 1387141674136010772) (lf 12886089792) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 1053962173398221003) (lf 1603340847951945796)) (node (node (lf 6375858207) (lf 3211569) (lf 6375858207) (lf 6375858207)) (node (lf 9150449853405299277976) (lf 119858847760436) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 8265082710607389065360) (lf 1941613)) (node (node (lf 125906229502117) (lf 3424613) (lf 125906229502117) (lf 125906229502117)) (node (lf 140200686117047) (lf 128657088397396) (lf 140200686117047) (lf 140200686117047)) (lf 123709622493337) (lf 62129454063665))))))
set_option maxRecDepth 524288 in
private def p2464782 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c1c2378df5015a16526fac097012a047c0798dc69bdf1bec5778deb164e1d0c0f28af313ae07542df8def0bce2c4c1848df31bdb0e441e28ded15fd37be0f28af303aa2c1c1848391078a2bfc6f78df3815a0c326f8c78b08e21bfa6f7c7430b7e37b458985ef160611bc2ca4ded86a206944648843145228bc483890b134625142128229021d37ae37d8aef13fa2c7c6f58de7161617d458187450dfe37963bf87890f022cac6f28b229b67026c04c877f0f0236ca6f5cddf1bd32c2c6f3c8371635379604d809900f601e446d88231bc721643f946fb8df62c6a6efc5f50bd62c0c2378b0691f328d447c4dd5834a1092492c92500e9373e143828308491bee58f86fb16461e0439389fd03aa1bfc6ec845f1b9e2c0c2378dd5160d373e04d8099012a01ec03c8a9f0bea1d8412c825f09b60d8c6e746fb83aa1bec6ef88491bb137860ce83e30845377e04c809504be21146ec4dd186de097a37dc9d70136026437d8dd10efe209c3ae8dd89bbb02ec17d46fb83aa16fc04c80950e4a1ca439586fb04be2c9c581836f0c0218345798b0715d6376e05f85949ba327f40ea86ff08be3744581846f160e37546ecc82b164d375e1c9841e9bab17ac6e9c8371615374604d8099012a01ec03c8a9f0ebe096426d825f10562c9c1b185f51b9f088400c84ac9b9b18c42c84dcb922e01526e4c1e51949371e4178af69b8b21dc6e1ca3d120e261c17d4dc187f2111a6dfc0bf0b2536f63a08dbb88de1bfa6dcc3a905f536de4168b269b6b336437f4c7b91ee31ea6d9c827164536c61ff84489b5f2c9c6d6c82b163536ae05f82fa9b5311bc6d3c6ff1b4b335c2c84da384c609a430f861d025a04cc27784e918f136760f28d9d1b43331c3804d9f916a0f7c4474d9d817e07941a282fc938b28cc4e243d188b2146424743cf87a2018c1e74ce5839a0c6c18643c9879233926cdc5230a3e1c426ccc35b063d365e29480690cc21f026cac5250911364e61585f1181936466c78be50be22f826c7c5f50c0e302a6c6c525091d35f66be8d8d16b61cfc5f34d8d8e961cf45b24d8b812e026c5858b130be21bd26c4cd8916d62d6c3988b669b1336243a58739188d36265f6873317d1361e02c805b01361f044134d8597e61d146214d7d9afa30f26c1cb2311662cba6c0c3450082043a6bfcc190bd6301a6becbed0e8a2daa6bdcd7b17d21d145b34d7b8e561cb45ad44c78b6e131c2de4d7988021f9c4504d778c121bd26bac3c5061535ce2f685b89ae3086419149bf943e26fa6b7c77f0e211b7e36f81229adb19d43624d6b950e1e2453f4d6986e2213a6b3c209064535962fc88529abf1c943aa8d5e940328ec4b54909940224244c482fc9ac70dc44284d6185ae08e26afcd2714fd35760fe83089a2b0d9c68a4d07804a00846834d5b876a0c226acc39f070d355e2b286c89a6f34dc2cc4d5593ae28ec4f74d5386b2214a6a8c457094d353e3d680689a9b28c411a8973921a25ca4b6ca2b12d9352e0c982c1082935266a288769a8f33646524d27804a008c38147b18f62349a678c3ff19e1351663589869a8731ac4ec4d4187ee0c8269fcd2912d534f61cf8cc09a7733144f64d398582022269bc9d90d96241c4f84d3586b22142699c831150534c64c289a09a5f0dac428498594762612696c68f0b6d34ae24984ba9a5328ec4fe4d278f6601a2692ca2f1a4727dc4a24d218eb6213268fc4810b4534764838a28929328cc4a44d1b8ec2332a68cc7930e4e1c0268bc3c506a6111268ac2e90891344e24380689a230d641904d0f873221da4b7c90912dd343623e85a29a171edc0344d0986ea213a683c63f0b3134160e782769a07289c680ca3b147133fe2f88cfd91d2213267dc5eb10a533e62f5885099ef0d7c1ff832099eb0dac4274cf38bea2132676c5f119d933c61a9832099df179c676c6930b6d33ae46b844899d31a7c2de498d921a2632673c37505d20972672c3c700d1338e51d898505f933861aa832299bf242c4ee4cdd91be214266dc8dd10a133662ca8cd79402287c4ed4cd585fa334e4ee8cd193ee262a667c9bb199b28ec4eb4ccb86de214a664c703198f320c4c44cc5948e2912661c69d0b793306319887692d328944b44cbf91be32f61af884e932332ec52d490f921e264265dc02300420bf265cc35f10a132de24284e09383242c4e04cb58c022132659c36b1963239c4274caf924e26de51289b6995b17a42dc4cab86b20c8a654c8e51099329e1cf82f8940f291c5034ca588de1c0a651c8d10c162142650c0d30b49327e1e08068993b17ac2db4c9b854a09aa64cc9c5146626ba64bc7150e26149c3d78068992b1c543898527091132362a88c8c99271e043ba4c918f121dca647ca37141b291c5064c8d858a0222645c3a9115621d2644cb43190f02fc5c04a0b943e282a642c0ad0b25320e4848a00990324144eb859298ff1c5c3888757040131de00381e718ed2496492891980aa23ee47d891898fb1f1c6164c7b91ea001a63cc00718ef015447a8a33122d31d63c98c73875221d2638c46f17c931be003807511f228d44924c6d924a01d2635c907147931a607985b898cf03642d34c658e7630fc624872718ad1cee39d8c390e5e30f239dc7290e76311a631cc6318ca2fd42e58bf898cb17542e28c0a98c7300c60a85c11865) (q (ReplayFast.packedGroup 6 0x248e51989229d27331c17c4e9188b213f2747cc250c022f8a746c5eb1d1720dc6064e898b22335c3814e878e4e11bc25c8e85999e1642741c78910e53a0616b880a9c9b026c04a84930936393273fc7270dfd27fe515845f13fe1bfa338cde70ce132de3008cb69cfb1e4c2378e7b90e639e66a1859093b328ac4ec4e77917e1cf44398e73928a1c026c5ca2b13fd19c6338885d1ca5250651589408ce336b45938e531c562cac33888a31b1622a473b4e0191a62142338c6711c9d2a7e4738d2e8ce32c2c6d68b271ca638ac31786710d62192c2f88d8b160e16dc71788e91c022bac57f8b2b00b2015c54f8af306b20c2c43583d2953f0ea405f83411b863982338cb0b1b5a2c9c7298e2b00ae016c31786710bd632742da80f51ce62a7c73bc863165d39d63a78852953f2cac44585eb1c5e2bfc03c8077153e01ec73a885110a623c43ae875b094e006410f831f10d6105273acb1b00ae295454f807b06b20d8c57980dd15de39842d38a3d08be35445158cb713fe2c5c6fec72d1bf939ce7218e0e9ce3219c58f49bd945626f2737c7931b7539b657f8e431c5139ae72e89a49c2317247084d038bca340a734cd1d108539964688e0e9a07340c4214e539ca6015c02d8e5f1cca19b2733c3d7063d39967078e2b0136025c37a88d11b5d398e2f28842996f1d5465b4e61875221da65bc09b012a32da72fcb1b10b220c45974e5d943e287272dc5c90936159425c4e598e9e209a729ce2b1ca61ac43718de71b1636ba72bc0bf19a3164c4eec9dd19a20bea72ac39305f5249e49380749ca7015c02d86691bd217ac6d749f593ee27d2728c78310e5393e47b8af69c9b13645814e4b8f021c02724cc8f0ee9391e3c986fe9c8b025c04a83710c0a38d251cc1d50e0128065008a389c87234c04c809707fe39061af84489c7f0e7c43b4e3d8e5e2c6a482c905147221ca71dcb1f0fbe208a715ce2b1bd138e643b81e51c6f290c4c682f8948b29145238a169c6b03640924e2b9c56383a719c6c510ee38c668089ee9c5f025c04a80f31c5b0d940914e27815a389a485c90b13e935ce0798d729c57015c02d86930d3a21643364e2990722bda713c45f0b4d38960f287009c4717e45754e218bf2358a70fc835165d38763bf86fe995f32bc03a4e1b8bea214a70cc5d71c2f06943624e15817e0bf2709c5d31c2315943614e0f9c162cba706c83515ed382e4188b1a941328ac5044e0983ca0be46638ca49c0f0bf42c687029c0b1f3c58d4e0381e6048a700c05714aa03cc07a80de9217245c4858a209bff27bc3624dfd83ca1c0a6fdc2d7046d37e605680bf06162bca6fbc2d7100537d645f88729bdf11bc2c84de586de213a6efc5eb1bd1371e0d28d56935336bc056809d0b7e379c58585eb1bbe2c1c6e38de5163d243648689a89bdb20cc5974deb8c7e36cc2c94dc799b21c126d9cd4310f523d62b288bf101502766d68b2703aa2c7c04c8097012a23d404e8aff1b662bcc0f28aef06ea097c4228449163620c441c8b2f07fe2bda6d9c36b120e2c2c2f885eb1bbe2c4c1848b0707220f1459587890c7e1bfc635c87b128b31ac4ff49078132025c41d883315ee2cbc1ff88d30891027647a8dad164e02744828a19163e241c4a28b2294530d6418449458f0225145818b1b106e1f1c58585f11626232c4fec565100125162fa8de8922f232c2b2880a920f36b4593809d120a24fc0ea85bf1bce2c2c2f885f50bf22c4c5818aeb034a241c3ae884b15de0794020834b15e637cc08749079b5a2c9c6f38b0b0bf22bac2f88b13034a17d4581809d120a24fc0ea85bf11ee2bdc4838aef03ca01041a58af3021e0d646f94907813202541b1825e91ef20e458d48f59b5a2c9c6f38b0b0bea2c0c3958b1a8df70d4c225409d9bd62c9c416809c877f11b437f40c7917a05ea04ec6fb15de37ac59381e515e62c2c6f7809d06ae371a04ecb0b1bde37ac59386fb15de079451c89fd03aa2c7c0638b07013a2cac3c48dbd160617bc589863f117621ca04ec1d513fa1bec57781e503c607646f58b0b1bde031c5838b270e862bcc4eb8b1f0b7e015c52a83bf015a0c1406f809d11ea2c4c2f78b031b7a11bc3bf87810b222c8c31788e1111123d66f88a9b14a2022c4838469000e23d447b891700aa24de3208592920f1644318885d161d0efe4fe8deb0df62bbc0ea81e5161637bc0638b07120e0efc5894907964e2c7c37c85ef160636f43c08b2311c21da46d943bf963e27f46f58b270df62bbc3a181d503ca078c5858def018e2c1c6f88aeb06522bcc2df8a9b14a2022c6fa8a29145e241c48589a3128a0c3c1c883c51bda0efc57f837d016602f457d81a511920c4c02a841f084a245c1ee822911ee043449b80e8818f2bac5858aef164e1d0c57985bf0b1217a42f38b03162637d45148a2f120e242c4d189f1128a031c6e348ff8c5e117c2d4417b8f1221d2063c04106522bcc54d8a5101160c4c1a98aff034a2324087810d015a027c1878391083e10940bd82cb01d224dc49d88f711fe24b449380c700ea054c2ac86ca9beb0ca442188c9105e2bfc1a98af69bdf1bec5778deb164e07945798a3913fa075458f8def16561e246fa85e7162622ec43a8391061137d658383091b7a0e44581887b0bde18fc5894def9bd62c9c4eb85bf1bde2bac2fb85ed1606) (ReplayFast.packedGroup 6 0x2dca55bc1e5194d2ace3938b66955f2e7c1b28b449557034c553c30d06160a6c1014aa3867e079417c4a9d87b20ccc20e4a958c0229e63aa885294c306941a5842494ab078c3804a538e5a3a4a527c5c11bd529364688f369477230463a401b951a006a51aca75147528ce5388a34945729a45194a2594c228aa50fca951449285653e8a1e93ef2a4450a49eb953227da4f3ca8913d5278e53689e693c329744f149d194ae27824e3ca8513a126b654089c6935729644d6499d94ca26aa4caca791339022652a80889327294c4ca4037804e00da00ec01d1325291e0158f08851f0acc147404d804e0132024c0270091012e013804a808702340214045811a0112021c02f0085011601780448113293c044401380260222008c0110111003e007808880372b6c00d4a3b9586006a51acabf003528ce55b801a94572abc00d4a2595c6006a50fcacb0035285656f801a93ef2b9c00d49eb95ae006a4f3cabb0035278e555801a93c32a8c00d49d195a6006a4e3cacf003526b6553801a93572acc00d499d958e006a4caca9d003501fe03f801a80fb01f400d403d807a006a01dc03b003500de01b801a9327293400d40818102006a01cc039003501564ce8054800f26740034935933a24d203ac9eb00e9247650a891c920728544814901942a24024bdca1513a123f651288fc92c328944b0493b944a24ea498ca2512612456512891492ef28d44e34975946a25da4afca3512bd24be51a892e92cb28cc4ba495b946625920e5ca2b0395256651d89e292ab28ec4c9494d948e25324a9ca4713c106064d5818082af26ac0ab4951935626524a3c9ab128d24a64fb8928929f27dc4f34455943e1152146ca1f051911564d68454851b25ec14641cb92b6072a4a6c959039506064aa81809257254c0c0415792a2055a494c94f02ad24864a6815680eb24ac03a491d925201d202ac92100a9246e48d80549207247402a40079206001a480c901000d23f647e80069c131d147044e778f2639da6d4c72b1b5139be3988e6e9d9722fc7654d878132361a785c3791e153b161ae8ec49e7b1cb47124d7991ae35e216dc09105b5069e04781a68353023c0d440c58042031216cc09105b107b601181ec83d3008c0f441eb804607aa074c03101d108560198214842700cc10942178066085a24ec0350939127e01a849e88eb009423a4473804a11ca23bc02508ed159e04985668087007c021456b812615aa2b4c0930ad1011600f8044818700840614f3b8eaa386a784c2911e113bee1b58d5a851f02641474e2f86ce3bea6cac5f91c5d354601e8d509b1b00b46ca4c9b805a36322c2c09b0b0912b601e84ac895300f425444ab807a12aa253c03d094d1236016848c809b00dc02645878136161a2bfc09b0afd160e04d85828b03026c2c040dd8052037206fc02901bd038601480e085db026417642eb81320baa178c09905e106f604b81bc8387025c0e14049806e0122025c037009509f613e8c9a837f025c0df4c8d807a323207cc03901f103ee01c80fa81fb00e407e4489805a1222177c09905dd081e01582068383025c0e042218076088210fc03b043d123e016848e891700b42454491805a1242102c02b0409080e0158202840300ac1004e918a323a42760cec31d810f4601683d09e731d5c4294f378be22142147c28f05dd3cd60d28341083d3cce02381229e6306e42254f2f8aa615144124f2d9042151c4134a11943e2842795c83917f93ca61ba8ef6930f28ac4c34a0f9476283a793c835172d3c9624187189247248c03a4f23832e1b2a790c4bd097e113c23b4f1f8c8a0ec443b4f1d81760ec417d415382a60bea48fc05513d6247a78dc78310e93c663198bf69e2f20ec5fa46eb8dd6209a78ac2c704bd287650e8a1f13e53b8677088009e2735bc40048f991f2001a788c6331ca123ee16c805511f625fa4d9ca2513653c3e05682fa9363273c51a89b09e1b1e045ff4f0b8ec2183442a4f09839e0812783c63310e53c1628e87be9e071d842fa88549e0312842dc4eff83aa0be277ec78317fd3bee0fe8d5a9df312842da4ef78eae213a77acc071de720c45fe4ef1906e2fd2777c8e91ddb1d8442a4eeb9062301a774c4a50b693b9e27d845c9dcb23ac2be88249dc7200c770c8751dbf340450c4d4f89061c423ddc7af1a9d1ee63dc80670f753b7639f8df69db73b6c41a883b18313b6e5cc883317553b666268ed79066303a76ac06500c61ef2209c18f03263272208c413010610420a6ca3d13e2191443b814d0d891986332866300d1197e32f866100d10936127824d09c13b461b280f31da2048c769c4cd0b713b460b081c1031216da767c19308293b36467884c9d9715943e387310f062002764c5c10b213b1e186830902ce037a762c3fd01de0c82761c86310d62f12760cc2910ca2ed275fcbbd07322f5264acc95005a1c5275ec8c31cc13aee3ae8de49b4f174c6d34eb983e21c4a75bcb851d6b20e45b94eb3950a20e45304eb190722d524ebca3b13ae164269cc03b1a713abe5f4883917293ab616f87e710493a960f285d31d493aae014802d0b4d3aa62e98dee9d4f17d46904ea588de3a22751c74f0e313a8641c8c389d3f30e441c8b9e9d3b2d5474dc83916cd3a662f585a49d2f20e45cc4e9383ca3a4c7124e95906e2ff269fcd3f0469))) (q (q (ReplayFast.packedGroup 6 0x2c02860c0a501b942fe0e4827f04d942f64748f88a17723a465c50b98f26200285bca3712a618724a8c951148542d6099812d018942ce04280faa16306ec3784dab868236aa857c16101b942b674c85a70cb242ae26190a988ae122a853c73f03ca392a852c6071fb9428e0178033159a079411a4d0b8126024440447b58f6a342a850cfeb03ca2c5284ccd8b0e0138ae7159098a13f00a40168a710cb616aa715c097013638ac37b509d8cb6169284dca191001426604b809b0de9425e02a89d28c4b189430e8133025a18dc63c509587221112849c7810dfd42461a3833f17b1423e1c98faaa11b3d8c60e508b869640b2844c645074621da843c4771366246a842c2d31015420e4f8814d1f62372a840c3a120ff1e6c43a507d9c6221ca83dc4850e2141e61a581a5084541de22c85190915295652a8918a04f0f7c8135075a03238fa839c755090a1c5248ac915123541c636181750d953fa60ea8fe892af17a42d141a992ae06a2837c60d14f141b62b28b5aa0d71c4c38b8755091141a66a28e3ea0cf0d146d550658b7e214a831c2d30f36200a830c72510a513f664e8e99014a13f282fc63320bb38fc71886c2a0b7024c7ac4fbb95063eea82cc3411fa9415e2b287cf100138b607985f91c5941564a989eca0a70d146ee839b123141461ef8f9587263e52827c601201113f62f58e990b4640d406e84570c5a0194433854909f941362b29040a08718d4821504b87be41261c98f34a08f17242b28e11029e1b223c2c5610f0a2002822c20f1859410e096861ea0831d2c7e4503f808212ea0d3c1a712af24744ab450f8d92143c362503d88be3f2281dc0e3021540e67da8b46a06f087418f503582b6029c06e4f8792aa26821cec035005e3e1c55c4153873a054a22dc45b0a92129a6eec39d1bb940ce4a089f085030e8443a8281070940c62ac8497097940be3cf8a54a05b0f7c814502b88c21642814c399204f069420f502595e6003c009801113c13c6631f8f18a04712142d3502186ba3ea280fc72d0e05407600889aaa03700444fb5019948227d43624fb18c863ec280bc94510e940563a78cbca02715643645011815a3a62807c5eb0c0a2cfa806c4850e31402e0798120a01312142d1500785f20e6c802c1d718f1400e23f85a2a00317e47da4fff8172164a232c92308ca31b27fec0bd021d3fee0d28b329ff3124c25c4ff788de12ea232cdcb08ca23e231ec63d1f7d028e05180e88d83262c6918cdf131226fc05f85d7008211bc6f78d810d8212fa7fac1d104e93fce24487169fab0e4c7ea4ff18c1a3f727f7cbdd07b22eaa7f6c5f91f193fae04680910471119623285909fd3117c38b4d9595ee2bac6ca8b0a9fcf30447e28b489fcb11bc3834fe397ae1f3c5e94fe186ee0d7c59a4fdf88de16627eec75510993f161bb8fc49fb717d42704fd9900620041668f589faf1d3c4274fd5817e3cd47e9cd3105f53f461c9819d083d3f3e1ce8fcd81820bea7e5c013001e00ea7e4c041097d3f1e3ca856310013f162fc88508c7b190431e891899ab02fc66a8fbe9f87384c5a54fc18aca17843614fbf8bae36fa7dec5eb10993eee58c8ad112493ee639b8c389c4f34a44c287031c4e0bf27dbc5ed1f6b03cc2db4fb3841a082c6374fb18abe1b0a7d7c1d50e253eb638a8711053a08026cdcd9b0afd3eae16b841c9f5303cc190439b87363e9e0f082f8842f08e411b81c7042d3e9616b8a609f472f1c1af8b949f43313c2b28bea9f3f1d3c7c98565188d3e766aa85909f373e6c5fc85c317c93e6e2e085c917bd3e663188592949724345254f978e9e1c4a7cac2d7067e10727c9c75517d1215e1bb88569edf11fc22e43f187e60fc44924901818a2404499439583c60e5416882631edd3e4639287009f1f18147c6c36510a13e2e0998c789f1318147bf4f878aca12f27c2c093011e1b227c1cc2b181a19d460e4b0f961e004c007801113293e0623a800713693dfe1bb885082e3254c5068da30ee9050e0b880a3028604d27becc0710662fd27bdcc43106630327bccf731eef30647bac8311db13dce4198f71906e31327b7c78d05193db61b2884e9ed718f47b4c4710b213d9e5bf867516f93d965fc8bf70cea2fd2198c33106760d1c5b9433196a60cc45aa4f6387262a8a7b0cf611ec6306c3428c0a9ec719e433f8c089ec330dc60c867518513d7e619863318493d7635086a300253d6e2a2854f09bd3d662b1855d12493d5e6088c13181e1f1c3ba4f5581b60f0c1854f5397461e245cf4f5186a2010411c4f4f986e18cc6144f4d831206fa15fc2bf0586074a7a5c03d007216e27a4cb4b168e3b2c59d4f47985e18cc6104f45906a3d0e4188ba09e830f7c1f78b929e133c2479fcc550f12310a79bc7c70ee53c2637f8c42935326a458b4e938f121bfa6f5c39902f531f641a8b9098eb1bfc4d64ad795ae313c3c48c3c95cf31343f8c83917551aa62a986ab01061fc2352c6a9010a1a92571c19101f5177e5718ae70bbe17945a14ae797ca178c59d4ae398662d342f08bee95bf31f4617404d812a013256dcadb16aa0cd45984adb86960ccc59a4ad78f061e4c61d4ad3985618cc60e4acf959619b42d14acb8b4e05a42d14ac781ea0c822e5ca150b9628d2555c01515552b0e1cf8793156e351443a4abf80ca04ea55dcb3306ca) (ReplayFast.packedGroup 6 0x27840168a8100be01744328859237a29928b0d1611d65451e006800b0012376c8a351bd943e0f5455b8441048629626edd1b314da444c006800b0012458c4f391bd1465279e53e802d1502002c004800d236a2784392846f13ce26ac6ed8a0319be1644318863f132a217450f4ddb805a45b454049e7805a2a042378a7d001600240069143138e006c2b289e7005a2a04237800b001200348da89e11406337c4e084b9093628d48db8ddb13a1458e0168a810016002400691b513c229b4759916311d227448648a7108de02fc66c800d0012002c8da89e11d6623a48648a71005a2a0423787251bfa006c4e389e79cde1bfc50f878110b6279a8d9d149152246cc88951c3830a11228d9c00d001600244e391a1109d45862f6912e9acf038c6b35121834a042288fc21f063d446624a84baa22700340058009229e00340058009224229f488c8a1f11ba21442f89112a23300ac53491c314e2448453e911f0016002400691b513c20ea40168a8111a22194532916110aa446400d8ac31476296451e8d8b138e39bc8d95121a39e448452b51cfa23a2a640058009001a46d44f091c314e229a4015917d239b216450f5121a36e44828e5c6c51c6239828e4c0e307ae0c828e1d1bd2385471e2fe91c591a221428a3d14713ed470e00680090016452a8dec00d001600244e3917b00c1468646991a0a373181475551b7a36e3aca015c02b223d46de2fc912e8057002c004800d0652452454891b513c246dc534833f0682296452b89c7005646e28d9c76113c500ae759805d0052009c206802b063a047c8de81208057017c013802b04aa096c3ae91b2a3733acc19080f300c146de194914915223acc1ff8321236e3acc19483ff063e0c84469800b001200348da89e100ba27441a28a592372090c224818501f629340df51c191a6213a8dfc46f0c7e16428dec60b038146ee46f884ea3730034004800b138e46e4030519b919e466a8dcceb306520c840058009001a46d44f080f313a20d0451588d31a1146de0799120a36b00a4015830ca3670adc17751b186ba03cc6a051af81e617cc69651ad915a468a8d5c1bd0de946a62f8860b01f5469e160821e805b00b48d2c00d0012002c4e388312347216454c51a190622a62030c83714e900b688f9149152200b40158061151a1d3c38a40618fea00b401580610e2d467e161821ea33b0b5c1d48ee280c3017c03088610f7d466e469913aa33310748cbc875232b34044d05167843e0c9a2e5c7c7100515ae2df800d0016002453a85cb0ba2459c52b45318a6215aa8c9c6cb0a6615a28c8c7931b79463e2308c78a31b18e443b518b8c72164a8c4c2d7230f15944044fa7874a3e9a8c2c3a505f20a0c20e5183918618fc71f4915905627da021c915008546064d08d011cc140160f090049f9b0e9c7e64dd786560f646eb514d805a009c3af914ca2ff061407e517d875202fc31f85d719a1404e33e9012a2f717ac75551798eba0dea4eec0bf0b8e27746df517790a221343ab837aa2eb003400580091fbe278c8b98a8d22cb1d6c8b2517391821e4c43e4fdf8bb63f7a360c0bf0d8145c6303884ca2c7182c8b1516f91ce1d6c42a516d83ca1d14652516b9b8621d28a1c75d228545a63e48c9298eb2a04006800b00122a243c48c74875f0ebc83f45618ac224928b3c373219d459601680270afa17bc270516386ee433a8b0c00d001600242f8860b0c0e29d44e88a6d08de43ea84fc00d0016002451985fd213d457e3238872a19f00a401390cea2bb182c8674427861a109c187499788a213c21d9c903132e0eca8adc0bf21b93f461ee8fd0a2b319d470851578bee16da8aac675221d454e10d83fb064945464148a98a29f27dc41589c6a287009c0159142a29b15f4270514b93ee45264158a84a28f20b453a5145a25e28d28a1c2e904bd02263f387e5011145062f8913f91d234ba89ec0f103811b060f286c105f944ee02f80270056096c12f82b505dd44e62ed8dbe9bfb003400580090eba271c6fe89aaa26f17e489ac37910a144ce16b8230a263234488f4905920a2862897c029004e402a896c6f3108a1bba88cc74f22322a0254ec2d7153944ae41889c6a227444c53a512988de36d2893c125024206140e05125834a36fc6aa86c4a2470ea43658e3110f9448688a8a74a23f2a6488ec8311509446e3b08852a233003400580090eba1d6c4d58e0914d9445e50c8d0110f94456006800b0012444e41b89c6a22306240e0510f91963842886c79f075621f2885c5e70b4944260f38700a20f1ea43d38068a20b0dc4881c0d90615440603280630f8143fe3ad84e0879b0f2c1e68068a1fb18c47df50fb8b8e02fc4ee8594a1f315f426f50f788ae12b287ac5c71b7d43ce0fe8712a1e3079484c50ef8e7e1f2437f90ed9dba43ae6948a1894ab159c52a89cea1d30eb40cf8424948b22d46cf8a451db9439e0c481bca1cb141c2394a15962600440078a1498ef077c63b50e38412399a870c3af0f3e21d286fc359063d436601a891921b143761cf863919a1436e4698fc4a1b314f486bc17f18d9435605882faa1a70ea41a0898705f1405647390149a2716942d3816b1a25327e7aa8c9ea1a300440098038a19f06ec09250cd8b72432e2a78d50a19317f465c50c7998e407a862c8170ded430e049808d097e)) (q (ReplayFast.packedGroup 6 0x284c5ed88b118c1284e45288bd17b91c1e01280230e0d1e8602a8a130f41274657580110026003c4e84d13834619043624c9f82ce037264bc83716f931fe3e38b8698ef20ec41c8c0e9533134c6c64a9185aa2492004c009193d0f3600483cc951b002486847b580121ed2540c009220d29f60048d1294eb00247e5407f801201fa03ec00900f900e6004803881030024040403b801200ea538c0091e9500f6004803c8cc3002433047bb80121eea32fc0090cbd29b60048ec694d300246cb47b180121ec21e4c009079129760048c969227002463f4069801201a231ec0bf034a0184087863d1226011252cc29705dd295e3c9870084eb0a4413a49e7878a10bc0b0830a93c3058422349158a66435a2c5c3a910f915ae238846918ed040e0ef82fc81cf0ffc02fc35b064901760738108805b1d6c8b8402b8fce087a013d1a70641002688a8008801b02fc63a400b8c0e45ba004c02b11463acc02f805d001a002c0048a35004e29f40168a1f1176230c4548a9114562a641af83ff236a46dc48a81bf088a21941ea402d801200340058a35004e29f4015802d14d222dc8d1402d801200340058a35004e29f4015802d13ee22bc8d1402d801600240068a35005a2a34013858b0056228c759917b06be29c47538cbd13ce29b2016c02714fa00ac006800b001222fc4598102804f002c004800d1d6600ac4518027003600b454885f1197215ac534402d805600340058009117246b450f40279d6600340058009004e28ac0168a5906b6450c8a549159d660ff4044c0f7064100b600680090016088c01689f722a2002c0068009004e28ac01588a31d661a4c1ff914901122282016c00d0012002c75980271456162c01588a30be245941af916310a9009e759802b114600b4540800d001600240138a1f117a2a448bd85f122ca29c469a8a6d13c20ea448a89ab132b0cfc70449158056228c759890986c600a63ae8854804f3acc01588a3005a2a04006800b0012009c4e88859153222c454885f122ca427c69a8a6d10a221344f0846f06520d8c05f8dfd1356079448440279d6600ac0148027001a002c00480f30be604841b289f71162468a2c5c02b1d66003400580090b7e162c52b891513ee265451a912f06ba29a445e88b102052656006800b001224544fb85c522d924562c58a570b7e00ac4518f8d1d65162e2df802b11463acc006800b0012451c53885c70bb617742eb8a3513c62a4453e91650ad632e4515456b801a002c004801b0056230445a8103a346287a015ceb3001a002c004802b0b7e040c52e856b06b20d5c4fb89d10bba3aac519456b820646d452e4103805616fc006800b0012040c194856b1522245452b91b914e2162c4ca89e314fa433c534833f14b245343b0913a922b245453a856b15223acc006800b00120d042e385cd145628cc53e8a8591d2432248ac56b15220ca42df800d001600248bd91b714e227442c58995068a0d044f18a7d14b23bbc515456b865216fc7598029004e0034005800906860d1c1a48a2b14b2295c805856a82072a14006800b001224548d9802b0b7e3acc006800b0012265453e810314b20d8c4e3858b13c645343b0913b234221524caceb3001a002c00485d70b82295c51a8365236d040e01585bf020644c22c5c5bf1d66003400580090bb6170c8a28a56820700b454081e5236600ac759800d001600241b2835f13a229a42ed85c7017e278c51a89c7132a1cb44b589a11212407c2c582fd1316261c66f8a3d22ce45d450f88dd1d4e006c16b8239020610928b3c00d001600241c983a922ce2672898d13110a146ce0158009001a002c8b6d147146545863ae8ca8a0d341a465351478b7e3aaa015c02b1509336639f90f098eb11bc66c916c874b23748b84061874a079c180402b801a002c0048eb318ea00ac1b18914805700ac030418182620f740c04ce385a2078c1184a898e5a126c237903e94cb15f487f4995805a2a040f28ce2805726544358eb3001a002c00489ab18ea451c8b08a6914ca00b4540802b1512466a4cac00d001600244d5899514ca46cc544c83115122a6288cc041223146ce0168a8122c229a463a802b1d66003400580092336451a8d2c19f017a055a8cdc39314a5451e8cd8a5c932b0024006800b132a00b454089ab0e5a31d40158eb3234a27848a3898b130a337c513884315220d948bd89d114e202fc8c59166a34b0024006800b18ea3acc8cdc3591229451e006800b001226ac8b08a6918ea00ac0168a811d6607948a3836522f6274453880bf06020ea48b3c85f143d458663a8eb3001a002c004835f12294526759800b010603dc8b35147801a002c0048914a23b03dc1934a89805a2a04006800b0012218442c8a890f12287a889c3b101760c0263ad113223a2a64006800b001200ac63a91472292452c006800b001226ac0168a81236a27848e0875b00362b0c432899ca293444c88e8a9918ea45245488761233634228a3c00d001600248d28a1e9bb70ad42244c75805a2a04536914714e211bc01591b30e4a003400580091bb627dc4218a271a5220a454c885910c231d450f5147805646cc392800d001600246ed89f71086289c4c291131d66451c8b083ff22a1458675585e7001a00240059161236a27dc759805d064203dc0df91511d660c7c0058009001a) (ReplayFast.packedGroup 6 0x322c51e8941021e02b42d247df8ce2027458b807900ee01ec7228605204a1f7c591874f1d9a2cbc52b8aff19160ea419f8a3d130e47f42d24a5791ce215a3efc07b00f201dc7229025013a2c5c65b8b031bce2c4c2b287df15fe383c482c8d31f111f7e6f38b13117e3a0450c8d0118e5027603c807700f6382c597809d15d636bc52b87df119e2c8c4828e45204a38ec51e8cd91c7628f46c58daf120a382c59787df119a2cac45188cf164639b452b8671013a2bac1bc88530e4a1bfc22f85a29c7701ec03c8077013a2bac6d789051c8a40947058b2f0fbe234c71d8afe920b382c5978daf0fbe233459588a3119e2c8c7368a57013a2bac6f38b13160e394c1b88853120a2bbc3b08b0322da2c6a482cdaf1c162cbc3ef88cd1656228c6f38b13160e18fc52b89051b5e382c59787df11a62bfc4678b231146295c76e8b1b0f8e397e4308b1e9ca7382c5978daf0fbe23345958de716262c1c31f88a3119e2c8c73688d315fe295c04e8aeb00f201dc03d902523ee162c1bc8a3d19b3336457747df94ae36bc04e8aeb1bce2c4c03c807700f6397c5958e53204a3d643ef875d0eb62c6c5778b031e7a280c66f8f910b7e18148df8b069f2336bc7ac8b1b1cbe1f7c3ad8b031656295c6f38b131f2245b45834f9194ae01ec03c80771ca6409472f8f590fbe36bc3ae8aef16363cf4502898d03ca19c42d28851015a0ca417e4f5980f601e403b8e53204a397c5958a571c162cbc6d78671013a2bac591920f1cda3d647c488510b4a2bfc19480ad22a13d6672f8b2b1646382c5978daf241e39b403d807900ee394c8128a57013a2bac6f38b13160e47dc31f837706f22bfc577858b03ca1cfc7394e6d9b5e02745758de7162616fc302860d160e2c0c31f8e7c9ca7397c5958a571b5e02745758de7162639146b18b070b7e183431f8b031b522c6a725c60d0ecd295e7058b2f1c96295c9064e4b9b5e382c59788cd119e46e45954e3b919a233c5958a3b164537661d490f1147a21d21fcc099012e016402b83f9089526a610c831e813b02747058b2f1bce2c4c58d8e5f165620ac59388c31cd902764d48e5f1656295c6f38b13013a320c51f8d879c162cbc03c807700f621cc3198863161d295e7058b2f0f2638ec59149a99636382c59789a9119a37624d4c09d190628fc58d8e0b165e2cac4158b27119e2c8c3c988a311a62bfc8f0886515f5027658d8e0b165e295c5918e5f013a394c5958e0b165e38ec7c887de813b382c597886101390b6e20f8425054e0b6a04ec09d0ce2397c5958b1f0f12361c52b8b230df2026c04a807b13522c0c90a8f590fbe1c9472586fe9eb3295c5918b1b1c162cbc729c8cf1bb126a672f8b2b163e1e2437c8d8716361cac37f845f1351392e22f91d109b1361e72f8b0714ae2c8c7058b2f165636bc4678e3b0fbe1c943ad91bd0dfd1f7e7058b2f0df2026c04c88250fbe361a52bcb1b1cbe2cac3c987270dfe117c52b8de7162622fc7058b2f1536022c03c807714a201ec432886110c62bec58f8e4b161e394c3e385a30c662c1c43985d7147a28fc51b817113b23974508867b2316200c4008c93017a0a0c1338f58a42f00540e68a6ca42b11e44d4c5a3135216a2909c46f242318fc8b3520f9bce2c4c45f920d90b22caa905c3ff1b31482600b80dca40f18fc43952058e8a01041a581a505ae159436489f113e625b44de8e5d04723f2437e8916850b0a1414584248a23145428886caa2fb0d048be52038f1205ec380839103aa0c22900c1cd040547fe12f825d039a08128fec0ad05f6036457951fb875a192443b51f98c8e11ac2c851f7812e025402b81250246029407051f586ca214a548c2cf152147ce3cd82d5100538ae34986ee9bcf379c71551f183aa25b411c51ef817e0c028f6c74b1ac301041a58d60a3d7117c3884e2b961636b47158b269c1b0d6470651e988be35ba8f3c0bf23cb3984732cd43231538ae7328e2aa3c7075411a51e1873221d28efc3ab08394776299853f1001476e16b8424a3b303cc08f51d7861a029453651d583361b128e9c327048a0c828e8c9570959473e3c48700a37b11bc58151b98f262c8a84bd0970ad146de4e78568a2cf1e4c8b386fea36b18fc73dc7831cf546ce31c88729c972c7c04e8e4aa35b465420f51a38c7e39426ddc73d1b75468639889fca2f73b2c31f8a191a0239428bac56508de200487586fea2db18fc2e98da89c77026c04c877f0f1238ea8b3cc83147e21ca8b2c0ad021d370604c80971b81458e1968a529c5717c471543f988920fe41ea5151875245aa8a6c1df18f143de06c85a49a0b137c87b84e085670fdc1a98063229a056c0b0838f088221a41598d05061145361a9830aa2970e645c8514985d220826d0c74503ca36847b151478eba45161b1884ea2871e043b9513b90622f12898c90d0839009e0138322a25f005c06f51159f0e0e12867c30d0612059c86751078612435e1dd83bd00d1434618683090e261c540b38527219f0a7c03450c986de0dc4024509f91823b8a6ddc7811b75402e2f585a29f9714a40b580689e9722fc5614eef8c5a21ac0c1815902753b1e44485a90e1e0c3a3bcc2670ef13ace2be85fb0dd90efe3ce83be8357239c7598445035601a2759c8e71d570b9c2214a2595ee00440078013144937f6325910a9b2f)))) (q (q (q (ReplayFast.packedGroup 6 0x16da6e0cb9322fa2cd253ac05714e936b678c8df4857f075415f4d87968e45f45e947ed917e36b2360c3450d811fae3c08d868f1b1e34884466b8fd6021c3f646678cce01943354a55812629526dbc73d22e936be3c9909e9b5b1cf490946c18e8a1b026cac8c1233915ae011856a9b0f22d48774d8380663eca544c5c71511359e45b908a9a7322dc8134ceb918640b2642c8c32051069e04781a6965f23046e94b2b918247ca593c33f23352c8e2e49012963f0cfc7d34b1b916e412a58bc5c920612c4e3a68f5096171cb4817491581262452583c8ab1cc12c0e1ad915295ff179c84e417788a24392051c177014509d615d8ff4839f073c13a4afb89ba150c2704af780ae00440078013138d28ae02b8011001e004c5154aef905a20dc6244aeb80ae34e253ac01114e92a6e6308a519066305a483c94713bd23de1b2906e8ce3261417c43f986a60ffc18f438d81ea009a19dc391015a0c2a183c63f1d910a1e00a81f714d902764a0896d021a359c11a40998752016619582f880af36b4593805700b202644678e0e81371d4c87940579c1e397c591920d0f06015a04cc09d162e026c04c8e58812f19e431986c2812b01041a582388117101c18f407b81e60d5c1914079802a037202cc09d162e1dfc3d5805880ef29b48eb8015004d0166595805780b22c2c6db80591616015c1fc836b120d016602b83f91bce2c4c1438b070c7e027458b8a9b012e0254045833b164e2c7c1b58aef1e762c0c2e98059163619c451e8a3f148226f472e89f500b62c8c3a5856511ea384c365880105a60aa433991dd02ea31b403b804115d617e409240779bce2c4c2e9808b14a212f425f849308d624642da81a11c45016e3a78cb280b30a1c5838de71626027458b833b164e0fe402b836b1e762c0c2e9863f10de01e403b805900f6016c0568307163619c451e89d923161664587845f10ce1c5438b874f0f7d0c1e0568287160e379c589809d162e0cec59383f900ae0dac79d8b030ba62c7c5778099012e01e403b807b060e112c45188d311ce19c45978b23147a28fc3a5856513b23974400918b0f9239c4587433b80ae0fe41438b071bce2c4c31f88bb0baa19c451e89d91a3a0e346428329013a2c5c04b8095061a07f4577835106762bac8ec8af68ce30a1c5838de7240e2c4a1c6cde71626175445d8099012e210c417882915ee2cbc1a98e3d07fe33ac59140579b5e23dc51e894113b219c46f38b1307f20a1c583863f10de016402b8afb15ee0d641c68b0b0b82164c056830b07a621946f6438d95ee0d6458f8aef15fe027458b8de71626016402b85ad1e76365458185d7034a0104087810d1bf2038c1e9838d1a212bee1fc8aff0ce223dc521890d163e2bbc41d8b0b1c3e379c58988c3013a2c5c4328afb07b2374c8148b2315d61d3c2fc8ecc91ef379c5898aff1186361a338cde716262bfc46183f9050e2c1c31f886f10e636bc51e89d906522bfc04e8b171bce2c4c03c805900ae2c7c577834b0666365457b85c10b2602b4186830b03ee0f4c4198b2f080e447a1fcc3f91b5e01ec03c8077204a0a1c5838de7162618fc3388aeb1f7e0d0419789d915fe2bdc51e8d828ce30ca433891f687f301ec03c8077204a0a1c5838de7162618fc6d68b2711ee2bec1fc8fbf15d619c48fb83651c9d19c62fc8de887f301ec03c8077204a0a1c5838de7162618fc43789df13b2263451e87f31c1a2bfc597867111a62bbc6e083f907220ddc8338aea9c1b22a44394d83850e2c1c6f38b130c7e027458b8e43202a360c43948f79b5a2c9c03d807900ee40941438b071bce2c4c31f839f10f628f44ec8987073e0bec05f8de7162638342e088f71b2938361cf82fb0172329c0ea8fcf1bce2c4c31f809d162e2a6c0458a510b22117c38a87550eae2c0c57791f908c2401a705c39f22d5381605f832f05f5374e1cc8a9c9637027458b8de71626228c45f88c316462bfc3a78cf48fe7230c2c54671963e234c1ba83f8850f36b4593867116360a1c74c8dd2850f027458b8dad164e0a1c7028b1f0eae19c458d805701ba383c3f98dd29c0b027458b8ddf8eae1f7a58fc09d162e1d5c04c8095163d374606c8cd986da0c3265bc3a91c6d1fce3f988931f792c7e0fe8dd095e70e7c43a47f39d32029464e47df8c0a1cde1bc8852850f2bbc1438b1b013a2c5c39b8739164e32dc58142879b5e377c04e8b1715de0a1c58d87df1cea2c8a3efcde71626027458b8cb716061f7c57585e1008219c42b287f3137a3f2425e845f1c9a402c58547f39bce2c4c2b288bf143620046f38b131d961f3c58f8861165d0a1e57787df15d6027458b8cb716060ca43f9874f16462c6c1438aff06be38a2143cde71626159445f85e10082022c52882868fe70ca46f38b13013a2c5c65b8b0315de1f7c57585e10082022c52887f3164622fc2b28af315fe0a1e0d282d71d02286c5108a2312da26f44fa890d046e08e47e484bd0d961b24212842321d20abc143851321b12bce57988d310992bce57787df0fe62c8c5978e051bce2c4c04e8b17196e2c0c2b288bf0fbe2bac2f08671100220cc50d8b0b137a40f480547f3813a2c5c04d809900f201ec7668af315fe239c41388250f461fca579cb2f19b238345794cd995d6379c58981a50652027458b8cb71606178457780410ce2) (ReplayFast.packedGroup 6 0xc7c6f388a083db1e4c1a88749117220ac54182d703da28f451f8a431b16397448691b91d023b74874853514a907b68f08f9c838f20ac623811f168e484c071883d17d2012c2f28747038e30e43b181ed1c8a102c42c927f18962d9c45c879306a2349473180ad144e34a46808dbd10e62ff4177c62f0b4907b64158c470d2603d417781ed16ce0d5418f82191dd200e2177c0871056311c1ff8319063a085c0f68b66842f097412d829505dd071e08f804b10562fa462392130d2603d40e3808703da2d9c1aa81fd061216d4252808104320c7c12a83ff14b107b608f882b168e038c02083510e8e1794349882b10b2312c45c8d251cc602b45138a2d145e34044df8d23021a065c4308c451ca218bc88586ef17fa155c2c78fc8838f1be44158c4717d21d1c08f8b470bca484c34980e305e620bc72282a30816216462588b924fe2d9c1a880411a4a398c0568a27145a28bc680896f1a4604340cb922511b22f4c16b8b13046e085c0ea81c712ce0c3c4af839120fe07b293fc3551c5149f693e8169233a037a93ed27701be49ee03484870b4549de032816124ed49e61e9806502c605ac93bc5810ddd49d653680df00c6080a939cd011e0d34961a88041108634940854d4d86a201046a68842a42720ac9095271852a0bb2734ca3d0bba39a2937c5ff233a1692155c1f7061908fe0ff90cf0e2d05667ae85bc823f20ac4168c0f24da0d5c7d4840d08162bdc3508fb717fa0ffc5e980f300f605641558fb50b7a16fc2fb85f3094a116c5f48c2d0076232410c81cd16ce01341a6874d1086289c666811f015a03542c9813b0c5e18c43168c1e823f0c4408f81630381056693682ab06ae005407580cb06460c8420680270156056411f830c82b3047c0ac8863027d49b6415882918990aae4158829105a31341ab84071f52303a10ac1c7055609fc10a526b9d1630e2934c2b505d9499e06a830aa4cb18e4311526387860f04034495b9d32402c0b3852700d1085610a895b03d5392e6b48e4b1ac5498620e8d3105f1497e4738ea6a4bb0d941b18048a4b717ac2da52598ec2180492bc36310a54956415882f17410cf61aa90ce866f0cf459c833716690cf61a7833d1725439e37b90e70dd9494e10c803aa4a318043ad8ecc9a7b230c69e524f87263e764328bba9f2318c42378f9d1f2149368538cc7156d49164659244a497340468752499a023302923c7811821491616b9078a48707bc184524180921362139c27300210ee610c876a876f0ee41db8068a47f13a4492523d98261f1c6074fb982f61e24724474387ee0c7a0d5c1ab1f722d920d5c7290e862d9a02bc05703553f2e02b8fcaa193015c86450cf80ae433a883c057220d434602b90d08013015c00443cd80ae0f32546c05715191ed602b87b49503015c5404a7d80ae29f2008c0570021003e02b800e8027015c0094f5d80ae3d72768c0571da1198602b86608f77015c3dd465f80ae197a534c05714d11ec602b87b08793015c1e44a5d80ae2972024c0570091012e02b804a991b015c646406980ae01a21d9c28b0765380e1b08e02a47720e4626465780ae195c3298068a47317b42d3523782c6440a91ac82b189548ce42c885d185148c614d8204a45f0d847d4522d8682435280dc0570026406a4fbc05713ee1a8c350800ea4571e246d449f780ae1a8c35080111eba27da914c05703fa43cc38a8527219d41168228b9ca44f0b5c11b896d13462cba912c6f10dea14842c0522391ca3a9a86bc05721ad488614d816b07a5487e14f829d06214876675919523c1486e31f8e82a43316d42de85f701f148564549206a03b015c009901ca42720b4607520f8b7e17bc2f98be9168e1d1c1a78842a41b07f453651fd8f0639448fbcedf100147ce8f988b9117630c28f9cc33117e315a8ecc8b9117a2f5a8e8c5b7237f029407c4d3f9a7e407a8dec4990ab212f28dcc2d70e7e202c28686fea33b015c32c865d00d1365e6cb8c5ca3372eb44588bc0a2eb015c24290090e221c545658529053a01a2014c37511ce00a28a9c0f5064d449600b80fa9cb3062c72c512182c206f288fc783170d43be25185b492b7256c4ae50e58ebe209a847c2e70895422e6a1887284a7015c1298048a0971604376503d88be459a64bcc97170940c64188b8ea05f20d45b9502d84363662814c73d22cd409e2fa845aa02720cc5be497792522e3a4bac5f10b6924a64188b84816f22fc31f8e83147e28446498c91146e254c72e8a3d1b1629043c491671be21c04400880308d2072413f855d054a416c636897512ee23e413e84f1026602dc82183a30d7624a27facd29199a1bfc43885909f67015c3ad857d0c0e45bc376837706ea012487f84df08ae326a7d3c5c31b513e462e086750d853d665dd8f5190722e42738c32b067e2d52736cbbf0f262ee272fc0bf1c153966054813a9ca72ddc5b98b3316ea393e19a83d919093936395872717d9391602b800f1519390e0f280589b0f2ff45c28d87185931fe5c48c7f170938f678c8bf90c72306a2a0ca3d137a12e228bc5410a2e160a71dc0f10b6d38de2eb91249c53086c18f4e23817e0d0489041c38382070c0b080470241387e7b18d31211d287e02b80110026003c50f4e0f89ba137c28f848e9bf330ec6f6c8bf22f537a60f28cd49bcf0b0c53a4dd381ee)) (q (ReplayFast.packedGroup 6 0xea48b582fb0efe261438c8a2718721d044214a8d843239a2073c82b19862fa42ec882d181e49b47cc8693241a271c10c80e7064e2f4c203840b17762a34008520f83e230e2906c82d1056303c93691512373102c10d83269f3320b44158c0f0b1249b441e8c2d1f32271c8a8840b04362c0c1928bd306c223245a386110b6e19cc34e8e370c62307a8a8c013094a05627ccc21901ce0c9c1918bd307ae101c1b088c9177641645a34cc3905a20ac607926d22a246e44e3821901ce39a4193832317a6101c2058361177600445a383930d42128c2ee80bf05f616ec661898b0bde307c66f8f99185946e6416882b181e49b48c891b90d4616dc2f78c2d081a20b44158c0f24da48bc5638b4706b62f4c8be8d24a373003c2518ef8a323102c10d9152a2a320b44158c0f24da12842dc85bd02b2330c2fb85ef0ce62c0c60f8b47185a2f4c31888c91c6d44c63c19150a0ff03bc1924ffd817e2eb486e8bda9df32244350800e9dd317742ec8b3a9cd3103488e462588c218926dec0411e41295637b86910b0128c645c8c5a90530adc411411f905620a408f8c4c92cf003c00989ea9223067c7fe489181ea16f213cc2e304f120be1fe8aeb06a60fec14cce450645071e412881f05320baa08fc82b038e484c07b8cf1023e2f4a116c85918b1047e415885914aa071c206921301ee0c841aa882b16ce071c206921301ee0c84194811f045a21644158911168d08b64158865185a047c4158b471056218c60f81c7081a484c42c80f706420ca44158c4b105620bc416822c869f44c452141c7905620b40e38c0e829f0e645138a311a0225544868d0f23c20a041c2841d083e053c28a82a5033224920e3c9671122102c20381c719e2047c1a74c8d87321e0c589c2d7213d0d3e677869310562d1c5e98bbb15ee2ff41a785dd151b16f41eb8c8d0a861524415869310b2312c45e8cef17fa16dc349882b07322a344d08a27083a210c90782c70e4a311c46a8824951b0e6468089551a1e46341c3862f183e049c31649679122047c4158b4712ce30b251ac013001e004451a4891838e33c4415889117a6216452ac8bd189522460e3832106aa0ca4678811f112220ac5a38bd316ce2164488cc4b105620b46078cef17fa1a4c43288630b6e2eec60f85ef073218e45f488770e9a340a448c1c706420d541948cf1023e20ac417882d168e2f4c5b38c2d10b2312c4318c1f10ca08b631985e3034a2c645688bbb07321efc66083dd07b628f45208a43128234744fa890d10861b142128677045a249c086810f1276210604f80e88a631f946f341c79056071c42088650a612106616873b91763492298c82b1626071c616811f168e484c07a873b065221041a78351063e2f4c5b3885924fe08646258a8d00721a842528531188e29544488861188a36f451e8d8b1222498c18481d503fa473c61c491189ea155428f845c8a63235c29888a08e772c4c0e3921301ea047c415891117a60d4c18f873b11ae14c445086a11c8a0ad422184491a9b0f0c0df473b9056047c0e3891117a60d4c42c8c4b168e30b42f18c471a9a39a4421873b0e9235745b34e69944e34046dec86310c231147888c1e9a9b20ac623811f038e24445e9835310b2312c5a38c2d0bc60e446a68b670e92210c5138d011982163a6a6c82b188e047c5a381c7185a178c4308c451e3628f468e88430e4a48a439d4a5586a60c7c07a8a5507820f0c93181bf08920ad49348a8d043208ec3508039094a13d42da845d14da167c1864a55888a110c0df82b500c60584176823b062124464158bbb023e2d1c0e38c2d14aa0f741ed8045834a20ac5dd85e316322b440718863183e21646258399198218cc51e8a411486250468e89f5121a043442186c50d96109433b84b7045a248c48880449a4b21646254a559056071c616811f168e2eec42c8a54962720ac0e38c2d023e2d1c4b3c82b07fe2f4c464834f080e2eec1eb885910c6259c91a47bf87321efc6424a559896218c4b3c399190a307c3dfd2491341071e90980f5023e1a4c0e388d50a622194450840b07fe0c6454685750f7e21644b3830b05360f4c0b1816b0de5259e89086f50de6179c0b480de8f7f475c18685e701b646aa298c7e70fca2a320f6c4bb0a6212fa0e3c11f10562d1c90980f501c620f462381c70b7e17bc2f38be917fa1d1c0f68859189622e43df8b670ed60d446928e63015a289c6948d0112ce075452a919118712956187839110ea28b63bf871292cf1d1c1a88e63145a25bc0208d4d0472082416b831f06a62f4a3dfc82b188e484c08f80f5038e16fc2f785e710b2312c45c8bfd17d20d5453681fd187239f431c858f90c6307a0f6c04b17d2311c5a380e3107a0f5c20583ff06320c745e981ed16ce085c906876283db231c3a3834f1cc628c44868a2d12de010416b8d250472107405681d507220c420e3d2130d26071c87781ec84df1c9442141ed838e12bc4158c4724261a4c358811f168e03d4722840b10b249fc6258b6711721d241a8858f17a60b5c0f68c3912be21944b38bbb10c20e642da8c451e36128426484c3147a290c01c8d1d121a07dc0e98843084a1c5c13785dd032e1efc5fe86590ddd28be76f880292cf22e44158865177621841cc9175188a3c6c7348bfc92bf391407a821d1df200e22c7c35311b2) (ReplayFast.packedGroup 6 0xe7c5798951070d011641582a51896039c08f8b85008a2d9c1a3882d181e49b445c8159185a18cc2c741598c5e219443188611776307c62286390f062ff470580ad2215039e0a7811f10562e140228b67068e20b4607926d02b230b407388a3107e08f45a38859189622f445c8bd3188e0ffc6bc88a1151a1f945fe8af701ee33ba073c82b24da3494415811f170a49b40d580e7144d06ae4158159185a053c08f804516ce20b4607926d0356311c3a48259047a2d1a12ccb8516ce0d1c42185bf107a03fc2ee8e6317fa2fa467785b50942128c07b80f5138e2bdc4af840b063e21941bf8bbb11b241a415f88a08357053c08f882b170a01145b38347105a303c93681ab17a60ea47308a3d130e2a8c61c823d168e419c5fe8cef0bce03d4909848517d21d34731423d81e617cc2db41ab91aa2d9c1ff8d791142219481087e517762d1c57b8e3f073e03dc51e8cef130e419c5fe4159905649b439d882b105a303c0a7823d023e2e140228b67068e49b40ac8b4704b2210c392874d03562fa442c8c4b151a2ff41a4c5e922e90566415882d181e053c11e811f170a01145b3834724da05644218259944e039c692415981e62d9c3a68158847b16fc2f1903882b3455c5f4414f823e20ac5c2804516ce0d1c4168c0f24da19cc34986a30d421a746168af7183e0a8c20582a5189622ec31980e7134227bc513814f168e40845e983a91cc228f451b898712a62c7c17d82f90c3e1874050814503ae3e7458c8ad115063f440ac84eb09ca401a0accb1915a22a0c4938fbb09ce23f20a7c5e30d8a1b0c42181a50aae1c943a48bd3188e1f9c46b82e11049039e6808e3f1f39031e6418702808b49b408f882b105a088c5c28c0f15062c6402286730d261a8c350869d185a2bdc60f840b043648bc9058b4717a6349446483a90c66143c43b4045905a20ac0738bfd181e047c5c2926d107a3edc0228be90bd209142da85b701ee03d457b895f24162f4c42c8c4b075221849098c4508be131424284c318721e240638a3d1b163a4c3828c6503aa0b7c12c404582b220b44158c0f095e011404280f7094e16f2022c82d1056303c0738bfd1f6e12bc5a385e502b249b40a784a715ee0a8c10d920b10b220ac4168c0f01ce2ff47db8b470b6a179c6168bd3034a23242de811f170a0d249368c4b10ca218c5dd8c1f0c661efc022817f20e9053e0a7811f10562e144168c0f01ce2ff47db8b47069205649368861188a08f467785e710b203d42da8c4b138e154410c88a12416228c46a8bd3249e311c78d87471a0508f6936882b185a1cec4158c2d24da3e74415926d029e2184622811f170a20b460780e717fa3edc5a38349044608f462387471cc6289c6808859189609be1cf8f1a847b14b42f2834910562c6454187e510b2218c4508c4b183e235c1cf863319822f4c8348a3d1482290c28781a50f7e261c4fa890d0cf60f6c6ee86cb1b9e157c7dd414f823e20ac5c2882d181e039c5fe8fb7168e0d24111926d07ae101c20583ff081a2eec57b8bd3072609145f485e5029e179c61688c9034a41244d189a1134e261c68e8d0112aa27d417c8ddd10860e140e4823c829f20ac4168c0f01ce2ff47db8b4724da10342058af7048a2fa42f2804b0a5a0ffc5e9840717760f5c08f8b850692056458c8ad1150616dc07a8319063a271c42c8c4b117a053c42187250e82483c12d423d84fe08f2122c5e921dd08f6464882b16322a0c3a081eb10b2258c625891f0a2231ca0acc82b01ce2ff44168c0f023e2e14936823d048a0f5c203840b07fe2eec7ae815917a60e4c7db85b506320c741a18b470b7e179c2f48c2d0096232482489a3130e347417c884303aa1c9412d4245847a113441580e717fa2c645688a83105a303c08f8b8524da48345a3834910b221944318c4b1776307c1cf87ff0b6a16fc2f385e9185a2fa445d8633048a33048348c39147a075423f8d1d04de1c523ffc82b24da2164625811f170a21945dd839f10c6307c4168c0f01ce2ff49068b4716322a0c11186730d263d74616821b1176482c6608bd30a1f069446485e3069228f45208a43130e34744fa890d05f60be4421850f0d92373c21280bb123e1ffc4c082da848b0e7c3a083491cc6289c6948d01130a0efc8708ddd194e43548a6423d823e20ac5c2926d105a303c0738bfd094a48d49068b47069212845f48457002e484c42c85b10bce312c432886306420c9c61688bb1776307c11e8245073e1c546608c39147a1d0468e8e62a46b102c2068012a427169c56580dca41b03cc7db836123233d748c2c21b06493e6636b86d10b453be68ce85a524ee0372073c11f10562e140738349068649b4415882d181e2f4c5a38cc387fe48ba073c82b24da20b460780e701e62d1c2ee82a51f312a364328a8c854b216493640e7905a20ac607926d01ce464466182a51a49330e44886a31df10a96415926d105a303c6618be90bb2039c9068c2d0c7e22ec00b8589107a129c29686a10b6e21943088bbb245e0e7c71f83d707fe28f451b8a4317a627644c3890f121a47e47e79185070a3f4420e82a51f75483634985b70be62d1c42c8f9990ca312c546cbbb22b6163a073c82b19862fa42ec882d181e49b4073840d0d462a344e385bd08ae39a4190922f047a0d6c1228b4717a602fc42c8c4b117a))) (q (q (ReplayFast.packedGroup 6 0x3c8a752e990c63de2452c8a518be229c62b44f7814e13da964cc5917b6232c61a4a9b90c648bc97492c915354b96428842f0ded4b7e41b8c18a35349b46308c59116630d254dc85d10c6020c22f872508224be44518a9b2352134c3b08d3525b64b7c97251a98582020c2468767002e0d8c191885123524bda54dc8a304f20f4422f87250c5a2afc2698d350b6a4b7c54d52f990c6104413c885d08be1c9497a92fb09a64bf497c92dca6033104629909318b14bfe56b8874a5bb020c04392dd0b721ab297ec5b51ee94bee392845f10ba4bd443184110582020c1e88767157e0d8c316832325ee4be63478f74a5ef020c04392dd0b5e1ab297ac85d10c63b0c976cc6117ba3cfc97692f3928a4782974d22f10ba0b041628863056e020c04392e907a2081c3ad875d1046124455f88e711ca211c03384090c5a104419182030d5a0c2407992ef25e320c45fe8b6718722fa45c28c2d0d822d1a977cc43180e2fcc6308c4d1e7e45b461b52ed9e123182975cbc3171a2f6c7b18b6e957f12342488017157d4ba6268851f09211026032806707a509e626184570919081e1038279049e1022973cc6125cb316445a8bdaa5bf4b3496f52e397a20ea45c152df98862e3c62d8bdd1e12251451d52d998862e3c5d58b71189a2f7479f832d0752294a103c279049e004415e8aeb040e1c340e94deb906e305a518cbbb25763e1c6ac48a5914a28c2247d2d92529093e0c9818d091e18b2103c86710c6020c1038279002a1c94748824f09a6130c6f5922f0ec21d6c42e92df1ef14b8616b8bd0a5bf4b6c3478cad1e8a4b761fd831911e2214296dd2d725930fec96a522f90c64aba6f5c62d09ee1692127c2791d22218c15b82c50106081c00c801508be122c25380650a3e04ec31692c9255e37ac45188230ece093c42885eb0bfa1ab26f5d2af056e0b1439292db1eea00542f58e990b7237ac0f780dd01e63d126f5c1d510ba1c943b3882311ce48bc9508703190628fc4188bbb188a37ac5e952db83aa21747618c4318aa31848e78789190628fc8f08bdd07f62b9a3f5cad70fd6310296cc045106a2e9a103c86b040d10260088409080a4b52966c8a724a91fae629878118b11a766238c450fd62f4a103c279040e1c34964848f90ce3a42103c279259a13442698019091e0f4496580652592019c00a813b0c5a1a7410352d796e231846218c4d178a31545ee8c5b05ae1f1c1cc8dae840f004410392d59e8a2b9a969c83517414b464758822840f0b1415b83fb25a2081c3b092aea5a321740f792d10eb634d496788f0a5a31d9441188ef259f1a3c7bc469d802a04ec31692c70d3a35da966c019091a1224386851925934b24965c193031a18b2964c01115d60af40e952c7881a102c008427990c609e426984c325164b162da8f78a5872f14960c83117754a9e95980db03e601a227bc15b027509e6042886b010e218c20b841509ee4a9c386848725664a2c43382791ef113f62a6882284f302140438417082a3edc02592bf04f213f492d42798ed60ee41ad81d304f2095295fc74f255f0114857d0af18914a9e042886b10c6006400a848b00ca146409d92a6a5572ecc41b8bba89ef0064955870d255e13dc2a4854b20d6122426992bd8b6a4ae2070c1210246058407052bb985a2eec5e98b8520922d1a95cc045256f2bbc60a52b59072312a822d04516c54abe435886325164aba959d26325630d4c18452af810a3de400c80150c5a04ec0328489255b134c26185b4a55721ac0428019002a123c1e8806502764aa286ad0d517f54aa643192a7a51618b2952c339008234fa951cd8b0e064a864188c38a53f1c0c749929d970e07945b4529b86d2440a6cbc7ff1b2d4a667ba9295808a317a81cd28320723dd494a529786de0c2294acc3717e631546268f0921d63b2a949cc4b252320e45d4528f906230b433f8c0ea51b316c609867f18614a2e34d8f78a5133dc460c528798264a1641b8c46a507305c41b8c4aa5033d245a45277988e126c5f6526da4ce316c4548c30a4cf229c45f8c36a4ab316c4558bd6a49f3184917c8311895483e62d920d9062311a8f4cc150cfe30ca8a6c8311859435631f8c2aa15f20c462f503998b620cc6094f8b918222fc5e74e639cc63e2c59e85cd17f13e2e2e085c71685398e6058bf50bae2cfa6bbcc771a3b2e64681c83717412a365ca8ba517462e847658b9c918b47cc62c8c5d118a30d2513c04518b9284e31f8bce938f133c28f84889337312c31c8c1e9303019403383d492cf049479c804c87db1d4483d43eb87d60fb4636419b83361b140be810c91e71a5434888b98022259a421c51f0a4a1bda41fc2dd105b0fec22448258886111c1ae81be8fff284c5ec88ab18bd1d36034926324cd1d2628f85808e8f020c04287ee8e831494931473b8afa35da0f8c1f119291c1672e89bf100247a425c450f8bda43da275c5ed054a03642d285250cc20f34273c1f90621010e0d181a500851396450885911e513160bf91dd00eb01d44cd83f4857f09641c342a581b248e212cc12d1f150116022925483571a8c3508a74835305cc0d4414f8f06365208fd0a70f0243b2073d1951f290116936811f105620b4607814f01ce0a946258045188e18bc4318c1f0c6618e46168bfd11aa3edc67785e7221603d485786f082b3) (ReplayFast.packedGroup 6 0x30dc6038b8f17ba38dc5a844119c6e2f4a093c829024d064e962932910e5049e0c981270c5e117c208845708f611fc431885d257e48bc9998f78a5cf40fc97353338b6a16fc2f8917b235220c49278bfd188e39ec62252c59c7e4af65c48e51170d105e0b4816b061d10460c981270a4a18bc95e864b090a166c32a8863257e4abc2088417094e4b12208c4850e1a117c2088f790b6a3ed42a0c4932352493c999854110623e4c5a385e11859150639293331062311c6228f93185a3e7c2a08e50a6672f1462a8c4d171e2fcc61b8c5b265e38fa208c0090821105e0428416a6630d5418652bf90c64afc0c9532f9dbe3b2a95ec1930e1a049c6c68a9909864af2218c42f08621bd22e2c5dd0b8a2cfa95ec52520d64af28eccc0117f2232c5e448c7918e476462b88c117b1231e5ed8c5d118e3162996c3570619064e4338192a63f063c0c680ab00f925461cf8e3f12a20e1298ac39f07322dda989cbb91a1e2f42986d2630621064e0c988298c4e049a162c2c510511046208930b91e234d2972c85125b70d8c3b35299a53230d445b8bdaa53322ac4548bce9537310c9898c608327049c0c985252156166c54d4417810e105a945c36f0ecd064e42e8192a36b237c65c469d91be3f120c9c1270a4a124464d845f10c646d40c9928b0e4a4abc3ad876125b64b5441883fb16ce1a7461c51b5824e149424884d304f22a6a093c867024d18ae2038d76849f28d441b8af6824f21ac0934207944a20e457b4127824e46d4127820710c618ac23f8485090e48bc3a79299082e021c03f8581094e4b7497b86ad0bfa23a497252f79d3217ac05285b8a5bb496c7bc529987f63de42f5931f263109be5e08c5118ba315c1378b8a80130d4c004830887a32fac5b48c4518220f445a4462b90c618ac96a525590ee18fc5ff8f1b180145ee8d48c5518c2301c5f98c5b189a45ec61b4dfd974a20e46234a31978a31845c7932515e513de6018c5109ee3172315c12707f6218c8da824f040e48bc3aa85190c563de41fd869b0cd722e44188af68c571d5c3a7866b06be1d547bc862d0c5623bc2f880271cb216c403285870aa922b66fe8c06914b22946308c5d115a316228cc51908b21222477c5b7261616d236bce590c5918ae7228d510b79049e42e8126857b0e1c5e04127824e46d44318415010e081c15b82bd05820b14208824f0e1a23bc23f8485090e01fc51885a50c5602ac18c85af01d61ab402586d704aa17f43b54a3181a603441e782a100d123be09391b510c61054043824f11de1d3c3aa8d5114623de281fd255259a23045ee4dfd97e6170c60c4a318582104434792f725ba212c19148ef90c64a644318127040e46d420a82b7058a021c208824f0d1e134447788231bfa28c45134dfd89a6130c23d93150b7128c63478d97008a300c62884f797de30cc624917b18ad0f4624d903e8273475c1914127a36a218c20a80871d22081c15b82bd05821044127870d07ae18b442e812709ee28c42d2847f090e4c3403f80a902720c8c034832905420e441e78357253237f41e85329977a1e0c5df532598aa1e0c62d43d1808a0f4462f52cb9d2a2fd28dac0851d224b2a518c863049e081c20a80871d2218b45188017015246d47bc531b87260e1a8dac5bd0986129a518c415010e3a4431684f7024e1c3422f807f0276115c0ae830f1ef210441eb85b50b7a16fc07992af0e9e17c45184f8797122e145bc8b81170e45ec5bd4a31a352493c7c3883114622e127c3cc0718aa30dc8da8c5a9a7320c45e9448f810e103a127c86b10ba093a1e8c04517822f646198b4d070e3e1c69c424f87a2081c431848f26364b54994824f1ef20fec992931ea657179c98c532987f6093c7bc931909a617ac3b153278c5a13dc2d2532386a62a9a98dc86325aa123c43183d1049e081c1fd931b26463de4992c3fb0d3617ac8a75323a63e3de2990c8e719714c7e34d931d8026003c538531b849e4abc3ad875d11ce41dc8d38cb90c5a167c98653198b6e4c5e2da8e45261703d4252803c891f218c1e8824f040e1054208848f26164b3c04388f10d5a4c5c3b187670bd60d8c4285317898611e4656931581ea01fa985c24f10c6105424782b7058a021c20892cf26154c4e7618bdd171e2fcc79f8da116e11b5e36a86d710454c2e22f872509a21ab49858823114623bc3ad875d1aa24c462dc80f3249e4c3e97a883116ce2eec6228c3917a630b45a3834b0f124872127c085049d123e43183d1010e020c1608e910c5a13dc2d2848f261e0fec748862d09ee16949888e991db54c462698762a61f134c27b84110ec64c3674c860510960c8c05480fa891f0f4404184f70b4a0adc162808710c64c3c1fd930d09a2208c422848ea61f0f4404184f70b4a0adc162808710c64c2c986c5fd0bce4a62985c4d1104621144774f8b9f162f5c4618c30a6132f2c983c83717a54c161b6830a89a3134428f857e87a321ac1e85303801e006a945d28b00254aa62e98c0aa25744ac4f5514f801e011480d4da59b4a3a4a1e8c27907a2063455f84d30c562a6e2da92e887a3218c54d83d1040e18b40c98417082a453c1af93030ec2009c9548e44a6072a6c1e8862d032612349548012a5fb310c6038bf318c2316c3f68c3694a3294445492fb985a4be641b8c0aa29f218c0c9928b0026)) (q (ReplayFast.packedGroup 6 0x30e29c6c2eb10454d9e6218c5502f631829a3c7e711ae4d1a9adc83917454d4e4668f78a69b311c4538c4c9c931e0c7248f1aa6934d245b7533fa73e300297bc3a91e354bd66278bd523b62da2952cbd10f122f52951c63f17fd05ee749894502f5494e41a8b989533311c5fe8c4526ce39ea36bd2e718c2313462d8b7117ba130e62a93250f8e0b5c77143d190ba0f42246d38101f50f4654c922f091a1044431812709861d6c99f907700ca14941e893c30dad40d665c92d48daf16947bc86d70d36129c2dc92f701ba2b0e07992d487a31d6c99f80670eba117c3928ac311ce0dac42885bf0b3e18142f5830b061a0e440ea920121be219c573934f07a222a46158be5185a2d8c5a18b9d208a4a921e8d2a3147a4d94381817b140627041e84ac38a4a019483b84091586167c425830a958744142d280d31ef21b5c34f869b094e16e407c835926a5130e54c922f091a1044431812708be1c942619077091601942928ac313024bd481a85eb10ce40e281ac76706ea1c942d2886724a640e481a86d70d3e1a6c33584a705ba16e4088c11108814bd647893c30ece1694428836306f240d47bc4ac38ece4d6c96a44c390c648bc09384d309862b0c7bc92d5255a0d7c9a94ac3a45e1d842698863153246a420888f125ea4e34927883110a22eec6238c3916ce2b0c5c252f590c62a6491784d32699326e43392f4953348bc24685fd0822326c4318a9920ee122c28f93c51ef14e366218bc518c2313462d921196e22e3c9d38bdc953348bc24685fd0986218c9ae8f78891b1044431922f08be1c94246875b153246a42a0924f1062311c61c8bfd26ce459a54cc411091a218c9c68f788a8346a46218c6118b6301c9088c368a330dac86f9201277d104642e922f0e9e1c34431845f0822121c28c8a990b424ef496a874f0c9618bc3aa88670c4e3de4800854124b54ef69de836b26194ef6325934d91e2152669a92d48a3310449178863024e14642a493c30b4a4d3496a5035a06a4ef431653c58d1e060a9a6c75506be3de41908ac71f524d3407b90350c5a1a6c9aa4549882248bc43193c30a924b529e1c5eb1ef1152691788630e9e104428c92e710ce16940568f790a9223c44288329249e4f0c4188c47188a2f4c8988b84a787316c5ee8c5522622e3a9e0cb5717762f145df8b75175a2ef43e7814ea69b116c314925a8a934d3407b85488a331044243922f0e1a14641b5926306114ef634f869b237e129c2dc50b38b0202142a293269d232e8c72cc83918891466093922f10c61c343a7875508224b546888359061a167c06c80d310ce34d447885192702152407d451990ce18a422d8e910b6a42ca208d22f0eaa1c34431812720d6363428c806500ce219c9de898108224b543ab874f06be0c7c19092691cb21104221862d11d23de47d48f4c88234b54208884b0642396431685af1ef110463a792e70eaa1d5c0268f790dae1a7c339868f038245ec7168831274a10429dec7570e1a4ef49e092d48daf1b5c2db53c186d64efe9cb8f78a77b10249ddc30927730d6496a53b79c024ed61af8d76a76730e45b38bd31ec62e12863c1e5218e3d8a9d8c9450dfd2b0e1948ac2a75f2f4c1ec8ba0a75b20dc5e553ab906e304a9d4c5c11d114e9e3c98b26999333247b152c985ae36ba954cf8b25913e6e7cd8be125522fd29d1d3a3106e4e969b38bfca7474dbc60b53a190722e729cfcc590c7e30c29b3d36718954e7643b9315178a2dd45838baca73721dc98a8bb716ea3af45d65373a62a4dcc5ba539990ee21cc75f8783177e343c5eb53979f5201da9cacbaf07be2f1a9c9ca751c8a0c929c8c54f094d152634785e7264e3a442a485b4a71f1e0c401538d8d1e4ab29c5d1210de102a60548038a23f447c5c45389938228827f7cfef17894e1e5e18bb70c7e2ec29c2cbbb07be2f4a9c0c19127014e0e4df8fc8a3d347a462f5381831618b202fc0390076017a9bfc35506114df641b8bb2a6f720ec607537990762e922e8cb3d16ba3e945e445c58b8a305460185c7169917162e28bf50ba22cf29bbcbd323b62d9a9bac38b070e0ab4136537387522eb24f0c16713c13e167c28b10a6e3312441c8ba6a6df302c31f8bf4a6db2f5c1ec8ba4a6d34da45cb52e1a5c22d929b5c0a500714da61ec8bc8a6cf18fc6165365906a2e7a9b1cbbf1c7e2e229b0c79315e54d7e0fc8308a6bb1a3c2da5253a3a636640529252a6b7474c1aa831f0482086401d80a526610a4e0f981d305260c3a9accbad07ca2e429abc5b9014a29c29aac321063e00e410e8e44a6a71a6c34f85b9158e391481b8a70a6a330cc5a685d7180545fe0928aab22fe04829a7c8351751060e31686ef03064c9a9a6c5e71a594d2e5e183df17b50df61be830aa69307945c6534785c2208a64dc64b19354d1600a8202a6874c4c43b8e831d7d394e7298b808fb31f643e787c918891f6662387d9189d4d061b5830a824f21ac093533f8e9e1d6c245533da67a30d462e88c917b54cf699e8bd9118630ca99ec8bb117a2f3a99dcba30f062e9299cc7c71b29049e43381269533166c54c533790662eca99acc7717214cce4698d2ea6532f0471f8b8aa58b4b149948c31116a2f3a994c8b3116e2f5a962cc3718b6232c5ee52bf96e22e3c8338b50882320a44188bfd168e30b42088b849053) (ReplayFast.packedGroup 6 0x493c9d88863245e1d3c3ae875b287220c47bc8bc50bd6152479f8b7115362e3c65c9163175504ee7c780090ca618b4246813b031a34429d8c81710c648bc3a7875b0e4a50ec61c8c2d189a31145fe8be9189622a43c4846f2762486aa1dd22f0e9e205ca1d543fa00201daa1ed22f0e9e50ee431875b25df20c497754399062310aa1ac83117e5205e91794350c9617f437685a3102e0442a1ad43510c648bc3a7875b0e4a50e45dd8c39189a31145fe8be918962f4c23788ab073205eaa1cd22f0e9e50d4431875d0eb650dc7bc85f11a6a20c454d5435a45e218ca1a943790c64b52a1accb9286717c47bc5431894e063ca17c01701f150b641b8a34a8570cb45c551178732445c6fb542987fe4d9a2f1c0c10bc5509e4019425941a285aa11c40108062532a10c2cf0fa636baa0fcbbf16ae37dc5d6541d985e06945a4541b83fa4cc2247c085091d057614d815d00d150665ce8b9716e63efc59a541783f24dfaa0acbd707262e22a09c5510a9a1174040541190562eeaa07ce5118895036989940b90e621dc736879307322f5a8b1c39f22c5502658c93ed16014e1e008801313594a8e7b18b5c881f021404387e5081e228286ad343270e4354951878923c22f2490d8bcea80f0dcc2245405a62a21d254cc0631531500e362940081db03b401c5401979e343c5db53ff87220bea838c7d30ff241c463645e3817215aa2eec5e30bba2fe29fec29b052e09529fbcbd306862e1294dcfb500f63ea434d869f15d5487e90f86568e830a949fb874125354fee0b0816306154fe659b8b391a1e2d3a9fbc60321ed490636c81bb24811ece3d983c7111128560098a14a7eb005406f405f86b626a4563805ea7e7024c04786caa7db024c0468b09093612f29f4d3ed27d11e363c6894521c14fc6321879d10e54fbe5c3839f17794fb63cf83a110e94f8e5dd8d0f17a5481e3ce93e3128a481a9f5c08f0122108a80ec00f20394fa684483f0a7cf038c08453e586a6128c250882f158e4d528efc2d123bd189e2fd86269c3b1c9422f8e1d02214f8e238879d0dfd4f860d186caa40734a468092028e7706ec39d4ee983ca473a2f2cee9167a17945ef53df80ce08fa8d7d1af16c54f7606985a8a7b7313c6178fa110012c4e1cc8b12a7b3180c63340eb81d600e29ebc70b0f4e433a265c5bd099616da54cc0db153105d60be8174a7ab0e7c1c253d3868e0d44599417582ea04329e8c19f12494f3e3848110a79b283c3b953cb97e22f7c31f8be4a7931f94411501b8fca2282674c57110452a6632b85a8887f1bb421f86ee8e9b0da43a6494d801e406a313c64b0b45082e0eb820b12990f463c8892485bb0dac553411190c6189c1e881110a4a0b74674849088232f641d48b8a85bb2174431845f0222149431383d110d6104422b847b245e2a647bc897510ce0b727a0cf411fdd4dc67629392a6cf01149b852dd97f215945ef52cf98aa2e1c5838bd487a3218c917862702221494967847f07a14b3e85592dca53b00f401c85baa07320dc6164eef91964c2255fcc2f11962f5254cc74f0eb61242313c627022129465b58c59187a2efc5c48b4b03ca0d1483448b1906e4eca22cc4591875146641b8c4488b34a747444127a1e228f2088c12707a2116422b922f10ce2174088862d10d6218c28c88b11532294455f8ce9a55a3de255fc863157e4e043b391d325a92a6643189751ef122c628c845910c621ac00b8eef08ae117c392847f08f2496c23e90390bfa42cc377451988b2218c435862d08ae1d3c3ad8519157e4e046748f788a834f245c6451988ae496c97444d38c0a43da088c86310d622c41e88867245e115c00c8017024e117c39293cb010e020c08892cf23521ab45288a9909a61d842dc854126ce4b54079930f1a6a23c41af851900c6037c553530fa49e20c45dd839f17092a663b3930f25a9294622f847b05bb45ec8d4924f10623e4c6168bfd0ba62a62088d3cb0106021c22b801708be1c9423f8479259e46a435685eb1d3216e43b382dd11e2294408842dd90a244d41b180f88223020c1ba902d05ba044407c53cb9ef21a6c34f8012a7932fc46028b6f188230d43608b4ea61f0d8c71452ed973a18fc5cb52a3a54630ba528c39126cd22c642e886b25da48bc3ae875b0e9e0f444338019002e049c22f87251162228c43193c7261e12440328a51180e31546308c371886313478487890c7e20dc6418c19147e1a6c34f8fc510f6004c0df839105c2111a528c06704064f1c4518a5106d629b469793118bf23de2528c065278e228c4c090351146212c2228f4d0bf22942987c863278e005c43188a325aa32e41af8f8f0bd62b8c19048b187a21164433886b25da48bc3ad875d009a1d3c00c812708be1c949e593110922019488888631162493c96a8e2d261d4c4691793c9245e049c1e8801908b2219c976886b27961d743a7845708be1c9443193cd262222c67ba88b0a79b3d1445853cb8eba239c431903510964b54190831f270216bc10f80870d594f262f592e8a78f4a646308c3711862f72976c863259d23265f38bfb0bb62d12458d2ed178922be4578c5f17b222dc61948af919222c44578bce919330dc4648bdca78b2dec0f28b5ca77f15142a9882287a321ac1e853bd973a4e9e41c8c2ca73f4a846215367a6ce493c4188c4502f6))))) (q (q (q (ReplayFast.packedGroup 6 0x290c4868e4e996317e4965415d99620574a2c934b22fe3de29a5d45928ca46a4a2e8bc3180a31845ed934b269e2aaca338b8ca69f0d649a7545da8b251949dc8aab06f220c4a2f415da8ca32c4004815d18962ff461c8c471db2214c2fa87ed17d132c6658945d1ef245fca349462a2ff0ca49d2917f289d51a67bc945d1962493c96a883120020d64a2f5467a0b20de45a75465985a518e4188c36a8c31cac0bd545f980e2f74a298b8ea8bb32c49e3800902ba312c5fe8c4d18724e949f18a3d13b220cc60788530b7e17d46f78be882bb00247bc88530bea219c97740a7814e0c2c186840902b9516e14d8068996332c4a2cc35f25a932c60048cb0814f029c0ad80dea8af1cb48e75455986e514e8be8b50a8a30d145a8544fa78e2eec6258c4d185a2f4c9c28b4727c64654642544d8e722d92004c85d0011126e24d85651d0d510e0f29260a80b30b44658bd2a7b32ddc4658b80a7832ee45ab8b75175a047c5de52a7981a2df45e58b5f023e304290acb8316a63b745bb50b3971e2fcc5b886c116a1426e4188bbb17fa31f65c28c2d168e2f4c9c29058932b18347c6465387262652313c8dd288508fe63e8bc4831b20d45ce400990c600220c1c83b1741002691792150012060c9e7818d27823b620c6c183245e002490a93cf189a20cc41a8c0f1742402c1ac8653047e195a0c1c18d0012312c9a68c4d242a311c5dd922f0e4a30e43c98183185a426c5c2944d15e61d8451f8be91cba159440088670fb1060e32585fd24fa189c83b81110a4e42cc0c1509b8012312c0c68c4718721e4c9a68c4d245e1c94953876106de219c5f48c450fb21594901909aa54f00246258c39031a311c3c9934d189a48bc90a8bbb0e4a1d9c5b388670c021f643dc8b1302222f4c9ec85a30b4e0124317865301a650ec2ab8833106a13646078ba109424a9c538521590c600246258bfd17760634623922f189a4d3490a8b85073e219c6228f1b147a261c41a8ba1289e30e43ab8b6720ce501476c544f988e0e7c78d8a3d1b161c946dd944d0ec22fa2a26cc470f262bcc51e8d8b27b950168008b46a7bb38945b35215831a0024625934d189a2eec623922f0e4a219c62287d90f0648549ee875716ce2c4ca0253dda45e00245dd818d188e3134625934d10ce31143ec921517fa1c9461c93dd0ec22fa4237817b073250165e991411db14f769178009177606346238c4d18964d344338c450fb248543c187250ece2d9c589938717a54856625878317fa1c9461693a5242a50ec51e8f9f0aca362c61c8be9239e20d4419876103aa2e84a1f8c0ea76320dc5af4efd865a0d1459a46d79dfa4ec2004c86300111236722800f01c10026917848d279e00247bc86d7278317ac9ee8c9c8daf493c96a80091ef248bc24687570eaa063439292110be2219c85d93c1262a20c436b448d90c648bc24692e9193a17ac004818d10ce1ee408893dd8b4e0294909917fa0024b52313c6270222219c3dc448d90c64b549ee922f091a1d84004818d0e4a219c3f58f790be242ec973924f2276501451e8d8b287245fc37f8c0108de2fb29eec18d245e12343b0921190ce5112555c831249e316c5e2921118852a6662c87cf18c113e661a8b4f17b62e349a59058899720e45d2448da5aa00240c6922f0e4a493c4188f7918b6301c6218b71171e40043c98d9d16a10026431800925a904ee3ec87c718a90026265922f06b200249e7875715324f7c32b806920164f742d188450c0a04ec1e9830903ee009c01c84f9091904ee1ac93df0cae168c30293dd20162a640348aab03ee1c5c28e813a95570d64013944b01f5002691784cb031a218c1ac88670f72044493e80090c0249649ec85a30b4e34d4555865311e24a9c013944b01f64f9492d544b81060ff4981c21f21bd002643387b9022249f40048766a4fb192c2fe85a280133de42f5900b1a6a194c32b88f103f2002293cc0112605132e43184ca91df20dc60844cba5aa48bc7bc886709961d5c3aa818d06b24004a1f828703fe009c07a944520020d648a085f111de49e493e830aa8930a1c01344cb90c6132c927543f86b250fa265c863099650e2a23d36b154d132e974818d245e44ec265876110ce51148a092e722fe20c462d5445906245ea96bc46f17e5132e97492d5031a219c91787670bea16d42658725106203dc9f292d6a887181c69a5441918247828bfc7931062301c5f9917f17b950f669a8d76a87747dc43953b196ba2c4c5e453878c0e44fa9aacbf9117e3002979c00f270d45fe9798e6e9d93350c7644df383aa37ca0c6c8670319458e1a290fa9a8f03641b8860522fd2a6e5af8bcb132a2df240bc60b1f192056237830b061202b40ea8d468c5b20bc9aa418da45e1d743a7875b0e4a218c0c688a3108a239c40a88e5022218b45dd8b67187230b46268c4517d2312c5e98789073236848f0817b170a290c237890d17fa359c6338b468c5b218c927818d102a044491788e511ce211445188630e9e1d743ad943d0b46169c31780ad10622dc45f98bc51886315479f8c3717ba3a0c5938a3d171e25046338b51008217841a581a5021d0636431922f0e9e1d743928817276206345dd8b67187230b46268c4518961e247bc88a90bd621443168b8503ca39cc579462d865222a41b58d6317a648745a3418d90c6) (q (ReplayFast.packedGroup 6 0x2a4440454c588be12eaa61cb5b11ee2d52359c3a9119610944d089a51a0239742c586b3100d53064018e6b084952fe0d086c4a7c34f8448c50eda1da3cf2a5ece8110021f1c5b454bb859e200aa5cc837187152de30687378ec21cdaa5ac60d0eb6214a6edc36b11d242ec417831f0db2376c9c950f38eae43caa59c60714f152c60fe90d10443097c12d82b5044152be41c8b92a95b0dbc3b0884ea957069480c4a13a3c2284c43954a9843e07f48eb518586c24612776c3751dd9529e62187a518a951c63ae94708dd70dd43758028a94b2f746d58b50a9472f446d58b44a2df0ddc306916ea94343d45a8549f90762eaaa4ec7c71b6d278e00780130022278aa4dc341166952661bc8ef692030cac02c82fb03be2402a4bc7c717fd52563b09144a9270e4c6d58f63166151ae46d875d28d552463ad860d1d99148e2918582a91f2d0c4618b38a8432f244618bf88a7f14fc2998806a7d30f7498d4937818224da987c0c10b2544263cb9108a5ef222c987495f81ee257a7c8c5c11f2148162f09204871b00541c6505191824bda00fc08f003d256e45a905089d70db4275413b8fea04ea1decfcb12b50ace1de82b28c7b0d0431e4fd991524fa2685cd0b1fb11bae47586eaa22f230488b47bf91861efa768c60d1da110f61a9843c8937174c24d52079152481a27bc8c509ed489e19992269a7f1cb469f521d91524872902c8cb2409490636e92408c5b1c9ca10404386a618b200fc01f008544c6460913092cf41bc4b34fb391ce3eca88cc739223100362ed800c9c47175c71140979152025a94dc35725354d762f3935c92b70a7c4ad483f86b620faa37c693047948ee41a923a9e830e047a048e3883251ba3d9c8e30f65523632a85a2a05b0fec8164d7586a635d2966c88b259923ce34988f2932f141c4cb4f7591163dd27e5c29f1f95522e0478091084952264d482190816085aa43c681290b067436254838fa231b29bac0a126e94e569ca8be5178e2de482c8b3aa04f30b46238c451b6e2fa2792c5b7204e16f2442c8851e4a0f32a2ac115004d50fe5e78bd51b6e2f1a9ecc5f51ef142ce8598c429b6f1e046db5325916e38da908c60d109945fe4138f2d0afd40065c08b77116e2e3a0aec85d02b93f569ec8b889cbf2e5c5b98b9d1faa2cd20aec00925d205742f8886310a64ee4974800902ba17c44298329109a23944518cff10c650dc8008867249e397c4188bfd17a62e146238b47188a02fc8984e5f980e2e3c5e28b51264a397a0aec15d22fe0d7ca1b51db919e4b52675cd0f232a33aa8bfd17f02ba0d64a1b517f82ba45fc8ed9211287d476e60291db171950fe43192e9001221342fc932ea2ff45fc00492e9109a17e443193c709f33c549978bc309f23012997d4811e29484643188f0a2ff233c0ae92e922fe4b5480088311e2b5154603415d90c605749274f058e223c1422e415da5d20574004884f1e2a239c43388631e7645ec3ec932f1146214c2fc804b24224e946168c47188a2fa43c1856528761d2c41a8b67087a2e82908c86302ba4ba479d8009109e3c544739210887b07f49bf843d04bd3c56431924f10c6519443192c30012057497488530bf23cec025884f11464cbc4318ef50c7e50fc5e98c4d270a2d1ca2793e3073206941a58a4316ce243478a543f906200240ae92e910a617e479d884f11464cbc4318ef50c7e16fc5ee8b5117e6343c0d28a3d148624347278bab245250fc5b881d50e7251fe1a5804101393c5621081fd1e294cbe004947f2382493c974815d0012213ca3f88e723823cec433917b1146214c2fc932f229a18fc7c38193147a28fc4ec8e5d1f7e4a02997c00902ba51fc974884f11ce228c79d8bb117fa2fe45bd8bdf073e219c6008bff265e4952a3fd2e90012213c45188530bf251fc4319455290613e45e15483a8aa52064188d86a8ab2f745c7945518c151fe5fe88631dd551f60fe937ea1a307dc868547b997a234c7bc547997d2159482e4435886a0972a3bc60b28e151d60fe836f21a151ce30591f4a8e30de442a546fa8ba0cd4599546d83ee3252a35c379109d51a61b8906ea8cf20dc59f545fa0b61b2a918c37920dd39e673c887a82bb05745324ef186be4a42532c863249d05760ae800925d217c44318a6511d2516442a4a6590c63b0c532939e9d872eec4188ec294cb4ba40ae85f114ca00247788c4717fa2f4c3c988c10732478451e89871b22234496a9001168e36ac6a98b849de34ba40ae85f114ca002491888d125aa3bc44295231a5d205742f880091099215e474860b10ad458e1ac884e9de30d8c1ac8aaa94cb0574004945f14ca0d7c67f8d7694cb0574472800914ca36462f8884c953706140de4a6582ba517c77888e5001235dc1ac836306ca29945dc8bb316ea2d5c59b85c7001a45c45d74a65a8be35dc92e836506c60d640ae8ef1262a2a6c61c8c0f170a2d9c5a385c7001a458c5f4845f0c0e299254dce8b02ba2394004884d28be35dc1ac931506c6057477886b1106e2a6c6c84ef191ca00244268bfd0be23bc2375c2e904ba097c0e69231040a112c14e86eaa8bf057400488e5109d5176195832f16710576431815ca69f2e341ac9290a3b731645ed8c3517864aa48ed8b4f06ca4a4a8edc3930652069482c80bf07b20bec5d4898506c626848ed8b6ea697) (ReplayFast.packedGroup 6 0x558eab18bbaaad705dc64c89968a27144c28686c289b71d9402484daa16317fc85855698aca1f1c40042e585ca07e412f556790e64a0aab2c1f50e25558e5c2839f189546162059184aac33164629914318814bae4c28d0126864bac620555f98a230fc3c48c5caabb01145ec555b808a3142aacc0451865555e0d1841eaaab50948a1458b8752162aaa9c33f166155462b28dc2aa9f3b2c5b4469f87521a7a6e1cc471b123a045b3458b9b86162a27cd2e309f155366c58d18aa97003c0098036aa9307040b081650b49551e39f9166a43f03342d34c678c0a43dc06c8371243e18141b88c670222214aaa2cc0b10762e72a78c6011a35394e51e8a43130e2434a788e52aa87451c6bb55418c0a44d2a9fc8c318562d8c5db8da1170154f661688c317a554ee9d98bbaa9e30ea417c4fad96262d9a65ac60129e132563aa8cb4891332547d6820100ce1222a9cc8dd1099053e5d68bbf16ae2ef45e1814f16e949d693a8aa6aa6f4fec0e045d197f21744600553591ce32f2a99cc5b18861cf45f946db8daa1b6c42646cd8d9a1b4442652fda5fa3102a98cc3d16962dac0068becaa5f316c5b88edd1885528660394a1183154b6a518bfaaa4f473ca93552b89821bbaa94cbdd1f562dc2a93cfe517d554966038bf3171e2dc45a8800d188539ce08f8c4290fb1fac43e8e7309f1526e471949aaa470dc4651415d90c60572a90c5430de954664188be8aa17170c744547791ca1d74a3b54ed808e0de4070415d80863de4347886b02b953663998df68aef15dc873547994b2097aa26cd7b289a2f9a375c8e50eba1baca3b804aa89b513461c5459a95e2f4a9d2c29d04094e4ea4f8c18a5db0c2c0348161089544ae30591350ece213281ad1350ecd3d0e025825e9da73b4c388851d00d13b4e38a829d0e2137e67a18baa8d3f0cac6e2469b86f23ce2021c863008518a65d48b93174a2d5497694d910f913e63f594db187910d6473835f19c2532c14cca750531010e974886b02ba1a7c34d84f910ce010c2fa925f086a18a433587b928b24bbc429811125aa3b4c1c683fb009240dc89584a109b2145c22e462989f24ba402185f511be40d221ac4f925d253b4021d2d509f2010c97488e71f8a21ac0ae869f0d360d7ca65866a8087219c021885d1bf1010e96a84f910ba219c974886b02ba1a7c34d867306be10d4026838d2a164e4c02195090b5e16cc4298629279e11729c9d17b2352453492788312a2a3e1c6238bbb274a51e221ac35f1e723ca43ab85f90b5e012c581939314ea10d2a76d4591e75532e17083fb29d9513e5438ad5163a2492a01ca7f159a2c5449253f986ea239c3ae884e9bf346a46fc52ef8bea446a94dd51f16a13386079836500763ea216fc2df0436097227cc4f925a92aae31f93f9034a500a27ccaab09f22174974886b02ba1a7c34d835919c2219ca65929b2a1216bc429875b25de2f4c5b38b47274a0d2ca27529b8bf24a6aa65c3590e9e434442985af004d33863ae8ccb0b5e338227cc4f925a94cbe3ae944889f321ac55592e9299613e4927932f2a4113e69e3875d09f1532ea658aab25d2236ca8c8ea71fda4bc2997ced3265d532e974886b1556532c3a7885d09f2493ca9088f7265d548692792e9009a4cbca85c5f92a1513e6a2484f8a437209c40f82b905d5251690d89451d25547e4188b46aa3b17d4a8392d4aa371e245c34f0194e203e4780551991b6451aa8bc0bf021d5456a8a8bdf0bae2ceaa8ac5d30bc22cf2a89c7bb0e21160e26f84dd0a3e160aa88c3711ac92aae55592d4aa1f2edc5fc8bcf16862e041c98daaa9031d84a24c3791ac94e565e48b3d066a2e5a84dc75706de52c27eed395175d361e6158c3117ca36ec6174aab90d64ba442e88f12a1e426c2fa8d35249e51246c38fdd155551262fa80f306ca542c2dc84cd10a9426ea87885d10d6057496292e9290217e42d788671bf2426c1ac9448a903543c026885d11e24ba469a950b1e2a5204927550f90ba23c497492c5288a409c4338df89da717d407983651aca3b4ca855509aa1232aaa86c76710a5426e6c492c5213631346038bdd186e316c5b88b5117e62e3c09d8041034a175c05f91891446251c19f810eaa174a6c0798365071a0382670cce12a132bac688509ba58a426aa83c36322354bc697890b3980e42cc61b5505978e37b45ea5503978e3b2c5ea544586c63bda97ecc53171a2f6c62c811f16dd409e1b18f029bf33bd497e8df9288a1f6481354f9a9f2301a31ec5d70c7938a62028e28aa03311c5b394ff8f023b72a7ec32b06662d4aa1fcbd7287e2f42a7dcb9f17461e045d254f9989a310c61b8c5b17e6527462a54f79e7253d61b192d4a9e717d4a78c761109953bea298bdc9ae303cc6b8403b95d60c8a01cc03900760c8aa76c449088653ae0b181bea9d31cac40a4de996e237a45a854e7a02a35daa72c9d921e9538e41d8a24a9c30ddc837529783fa4a5aa6fc8cf1d7553768ca8a60a5eb2f54a0e92f4a9b730e45e88b65188230ec39982d70f8e427a6fccc3d187230ac6208df917cd536676f8edc9a9f458c6bb47ad8f5a353aa6bc06303fe2972a6ac75728e9534e38b81110e25461e3989186a9a33e6c47b8e62a99f23dc5a354cd8846416aa65c85d278d514ea298c60a9930ea47d2442387c20b3c21154c78aca))) (q (q (ReplayFast.packedGroup 6 0x19d45d588631735582e3198631175203745cb472185ae1cc42b28041034a1b2c4f889f312da26f472e8dfb097a1c848c35609a79e49f2b03d33b287558163028f2318ce0a9487b96038a4a19b242bc76710ad52ae031866ca83b50745ea531397a22d14a559312ac03010436289f112820274affcdf3021d57f67a78c60abf7302c60b8633181157e655380a524e9274e4de8fc883db274c0f65359906a2e6a8a5cbf918e257242c84fef9726452c5d44f419fde3d049ac55f7975a22ac5e14f539ea62ea279fcf3f18c157d660e8c270f123082af9d18b0b2a57c65f8846f188157be5cd83e5179957b659f8c0b1c2e2f2aaf5cc1711562f2aaf4c39910f136464728d90abcf241c08755e58eba332aaf1c6930dd9577e8668d51010a46fa01dc3651f6e3ea40798d730a9e104c01d50338436482a72ac5eb1caa02b42d2862f273640cc521548d906a2e4a767cbdd171e36e46304e559d9e268c41a898716e62e4c72a8b90a0672434767c8351d9d3fe6af191be9fa70e4c7e98dd681bb03742f5885306c6198caf24ecf973a2dcc59a8b9316362e4206ed5e511ba237c46685eb0ec2211c06e866301e63edc6b990cd0a9e2b2ca4691110d5638b42098247064922067fc925a8cc7233496a40f98c5e402a06ed5e50ec223342f580dd2016487c330888703f24dfc96a40ddabca211c3b08757219a03e406e86630cc2221c9af46638bd6579446688df0ec2211c86680f501ee198c2da88dd1d32036c44083cd14974d7c03448818a4e11f4088885f00721aac4d480871d9d198e22b8d51007a021c4d4885f082903763b090cd0eae03e407a888124b642ac032866301ba3a62440c5eb0ec24334af288dd11be233445195df0ce6292c44085a49497038c056885f10b640cc3ec8d3910622d1c9c28c2d170a2eec4478a4b209140ce62d8bdd186e2fcc5a88b8f0bc215941a081a5206543362f590ccabcb17ac65a8fbd10a255043ab836f06c6487c07c90cda19a327207cc5eb01f2578e04281912bc3354492d40f9a37e03e42d280170cc6122aaefc75d11b63ef290fc5a72426029400b8c9d272216e2721ce7f18993736302921e8b170cac460858a915b4a5425792d7180e27644568e431b9a30daa35c15d1851391e2ca8591017e18fc5a8946b18c1390eaef84af25ae310c6c58c5b2a66390c7238c609b9b05746e68c289c87362c6038c431b76216c62a48ad9b16578c45695e118c122b660385db16a2174c61b84af115a16fc621898711ba390c7e295ddabba2f72af1cc070ba630dcaefc4af25ae310caef8c4cabc3301c6218c5b1cde3132721c8dd102e3f1489a8bab17ba390c5b855df980e27646c5872b194a07945b8947716a202fc2ed8594abbb0ea41c98c6110be2f1221bce2d086e3ea2ab2d56500d1576e2fe9538abb307fc03455d783ca1cfc3c99098abab1d546268c4303ca3462ae9c9871b56301aae8cd8105a202ec48c44999d96313224ac495093231baae7c8e71a4152fe31a94beab9b2fec60e86311855572e71e8c27186a18c460255c9aa2a2f942ed8b42a32322648c855c79706307461586311c6d5716266804cab8731ec1d38dcaa20b441406c8887079a12042d555c183221a9aadfc25d04b60b8c10246ad9062307a353c6a710c61ab2adec5931c7a18c461355bb83de086412d50178f26405c68c55b985960f6c83c55b791ee4b522a9c5470aa61bd2adad5b315ce036c1ac8d53061a0c2c386816b0b5556ce2c48f711afd517e1b58f54a46f377c0268f2381b60dc430292370249133e6cd8711010e0ae4267881e9b371c447968827099f133c6cd401f93b633344df89ef097e007c3654cdb93de3c8c71645d997e6301c2df85d90bb6174c62f8b51186e0dc466d442391462e3c5ee8b51180e2b9454b86b1034a45f431890fd0bae31844148cd513be333446d867b131a24344f78c5b1f9a108c6e7945ea067042481986c8ab63301c60c8d7f20164f3c42955af90722eeaa08d411178156b62c4815ca3030ea416b88c1230210724eec341075218e44ee55ab9782382c5c555a982763132ad3c26b0eed4b5e60392d71885561eac38c02ab4b2f0c5df88c117591b5e36b8c00ab470cd45a65279802649e2ad0c5571d01567e59b8e0516e9457e3cc915ea62b4c545ba5407835e501aacec399165e465443c5599ab322ee236bc6d718090c5e1ec832b062d566e7359244ab333b745ab5597817e3712ab7d56f234556564aa931aab272f4c5f4918916cd56466258e3f170917762ee8b3d0baa2d0a8abc0f122ad563e9d792baa46b083c11b40cb8196506a148c40d246a003c01c4277852209da88ac39307b6099c88a8f949be33dac66b8df0ab1b0754118558b977a0f645d15589834a2ceaac3cbef08de30fa638cbf918e230aa90cc017243156165db8b9d07b22f3a90cc4a12431560e6168c471896468c622558194ba07ec034557f8f0a531a14fc44308920edc931829f02c60f5296ed2dd1801361e6c38bf8aafb164c5fc557b90564fdaabcc40b043a0c9a16fc361008e0b7a850caf121422bb2abbc3411c1555d63c98b88aae730f46158b4516ca4b845308bd09bab2edc59b8dd5175955c6620901f16dd3cce1b98f32a5ff07dc38b4c8f8ee6323c97f556f8f0628fc5088f3680bb069419a805caadb31645c4839f177d) (ReplayFast.packedGroup 6 0xfec27d84f524e221b41e692eca31f51942578223009a1d2c4b69333179e4e9c5ce95371a6a0d645a18041069637ec1048895063d41962ed918b0b2247e405e80b3231d0c16056830520ca164aa49c633216e3c1aa3ac4030802007293dd19d24f550b6389871103fe121c034535181b619742d245dd8bba4d429e2c29d04054c764198b3e8bcb17945a68c030bb62fba979c87318c14a765f2867917e549e66218c2b0cf230728e6c70714fd472e62c8c23180236ce8c586391b653d5696e86c294972e6c3188b9c80ff237c67a407d80fa01fa040c3671eaa498c525407f810201fc00e51ab86ee17e442a514f980618e461250f98bce16d2846c8631811409659f8b5f17c22fd40068c0ca03b234c65e4fe9982e57ec59f8b7d16be3e4675e919529913c366118c1317122d2c6188c590b9a19d40d2863323953b961ab8fa8915f4cf442c88ae9c8b578c67786930cba03dc8d54e0f8b46169424080db00d1381e46a86931141380e2538d51002e484a63ac57d18e9339e9fd81bc995b58543764c758d2631d4af186f50106585263ac57d10ca17bc349840f161f16dc37a818500392bde182888881371eac04d4a75881e3542538cbdd10c62f320e1c0471f6a03cc7018189038528d635186a1003928ce3ab91c09457159445f86332875289641b8b988dcf1d5454a8485192a432427086e7209d287e5d28b9f0e4e2e8250acb6906c62e8a4f1cc5110c2317a3fbc7f70ff610924e8c83917a526b62f89538935736ac7028b92933b20e45f44993881a00724a6c2f307260be4a969493278924ae5e6908d16c122e6a4b8c008e6b0dac66e45278a4e168a394c46f16751b6e1ac830a8d0f2d1c6238c2d1b8e2fa2335c5651f21160e2c18e128bab34e45ee45839aaa3aa226fc8bf0f263c1a246c0951fd23f22244c1a50bc21b2a118d5110bf254dc03d80f3048e57142dd42079e1a2fea01ec7c729b100e60cf82da806f18c466a401d8022453a00dc2e90ebe3b92009c13103320f7434380e52b2a24aa008caf7285a003e10384890be22854008800f002600f400d8e4514ea007446588b3145622e41af83ff064900760088013001e00e424485f913a20044009800f046228cc7228a751956409405f85f1142a00f400d85f513c6159401b8993003a0d7c1b18a2b203a069416b80410e9636044a189411cba26fc4d189f1122e462425e8a61248a1b24288828b05620e9c86c448980224c7201ec03d040d0a663ae8ce6849f1804ae7403d9c8a29d401e835f064a0ffc335403d801e0044009803d049e08c62f58a70807b00f44e88a2b1c8a29d46559025002600440078a330462236c4728a1f22fa2852118c0110026003c519829906c6391453a8cab204a00f44e880bf046228d475380110026003c519901d1c8a29d46559025006e278c63a92f30e9e1222118c0110026003c5198231106622e2118ce4514ea32ac8128a2b007a27441a0803700260044007886310ca2c3c4ce915b239900f61b28298806f00f401b89e3229e16fc0098011001e29c451a85c90b9e28544e8881729c500f601b89e30b7e004c008800f14e228d42e48a15229e23443354037806e004c008800f1c8a00f4656824e806f453c2df80110026003c01b8e451466160c51a85c10b8e28544e88231091a54245129523106a22e2118c011001e004c01b803d0b7e453c5198583146a170450a85c313c6175400d85c713a2137c194837706ca0dc41bc8a2b144a409480e82d70db61d544d68af703ca083c118896b1a52261470346dba29e0044009800f1466160c51a85c713a20d945128037007a16fc2e08a150b86278c70788351172234485245d58eb643e22c1c0130b7e003c0088a7089bf16fc0088013001e00f401b872515ee137c4a687290e6a1cbc2ea44df95ee1c942df80110026003c01e80371c8a49e400d87270e621ccc97989e31356160c26e84df2a0e121484d8a3329da27442e38a350db64a7293cc7250b7e0044009800f007a00dc722927913c651d47078cad24f2278c2df80110026003c01e80370e4a51d47078af7135a1cb44d584df0afa285451a96270b9a2742a3ad27913c616fc0088013001e00f4392803709be15f450a84dd1c8a1214766815d14661aac2e085bb146949e657b87250026004400787390e5626ac97994750b7e5844014869b22ee274447285e11429175693c92f313c6137426f84850afa28cc2ea8a14ac5758ac428562d86f244d4b15c8530eba23c2b14c5a70a4a3a62b13c6050e6d32860c88ca101f558960b5866e948f147c29286f2851f291c1478254ac47301c31f8c60ac4357c42c853cb978e2de42c488a30d622cec8428863119a2f8c5f893cb21fa350c75e508597e62de45e38589167605745f186310cf238da3c3c7872109586e05e8592a27b17ac1b88f2301b25814090812511be44f2a9bc3711c5a3ea40c395369eb71c94b0d8c23183e587c5b0873917c617d46a98f5aac3f307ca6f961d906230a2b0dcc1f0e661cc45b08be306de4bba7adc7251eb6308cb0ccecd25a93d6e5b08733183d341668280851eb6585e37686f52c2b05940de4fdb9e7643247ed5613986e57f42f08720993f196c57f8c9f111158461b18f388fb713b43ed8772ac1f23a43038eeca4cb2c344318b2c8a73000c05092650c3e14e4279560d8cfe)) (q (ReplayFast.packedGroup 6 0x19e4318874508de16447448ccd03ca27bc70b8b3299a721342df884f065234248a38f411c8e2e3c5e28bdd0726334a3d5cf7d11b6213c194885901361eac8128b8f18322d4460392d72a4a43ec68495dca04b236c42c89c70f563df404d8833204a2df27bec8db109a213c42c85f51efa42ce1ac8eda9efb236c016884d0bea213c194885d10b2026ca658f7d24662e3c6218c3716a22dc48598c06a99721342fa89c69efb0ca47be54a5a1fa2cfa82cc83317953df64458f7b2026222c82c8f7d106607946048c0b006e2cfa859c1e5006d3f7604d85f110b242ca45bcbdf1f4622dc7ee53c586ca3b6a93cc83716cd41664198b5e815702ac03e4e5f8be23b6a723c83517262e745c888b71cbd334e5c78c37180e4b5ca528cd31c8d412e5c8959f1761271e8a38eda9043271c410500196fa2d7c5938bca888f100c2234fe19c6e2d1a6f4cc2b24f22fec5e888b72b79378e5dd8baf1b522ec26cdcde9171d36365ac8b5316ae2cc45ae83df116e41624e3c8352a4920865b98b9f16aa2e747f08b950d822e5a3d5c8db109e0d6421cc85925a909261b7830a81371d3c46d884d138e20843a787ab0e260a5438888db10b2026c427824904020f3400c835f087222242cd96411b19271e410874f0f561c4c14a871111b617f432f88890136213c12484390402486c00c89c690431eac3a788db1042378c3f3884d1b3636447bc4de38f56236c3a78f2d1042216c6f143cd9b360f343894e1797022ddc8008e169a2f489403281652095328604194ca8f5b1d443d648138642345c36cc18509f51b4e1ff831f0da61a5c45087e51bce087c0d981cd08924acc03b88130cb21bca369c3ff19e20b846bc8103206e110c34986dd0db2058c369934719421eec9e291d6ad0b0b842008448ab872da43c48b64878f0f1c32f508f802a087a1e3c3c7211d20b64448429277d040e170882c80c3040c03095c306011ca63948b3c9217242c9564f6796fa3d9c33f8863171d5a0e4b689bd1cba5912b40c5f12cdd59fe429884f0be223c2a36c01928d959f634884a6ab1356245e3567b9072307aa6bc8cd1c41133e3ab8de4879b133c14a82ea8137026c3d5805b11b61d3c42694d7079a366c26782ea91c317747728c62879b238432f921b111215ec1e64699819e01f234bc6970d3146263a59188acf3206422556778e9e458ab3ad2ad034a1854364567391be3ca2b38cbfd10622164603566f91a221327cbc7a31f2d59b60b082ed888a112c15b82ec8d331a6400e566b8cce14ac2c280870a8e073e0e7877c93a7274c4f8507f86c241fab34c5fd1951599e3ae83632ccb4f0c4295663a32a1092b30cc61186e30a4afe964b9e0e529e718915893d7596c5f98bc50df21db42c4884d114653dc5b889eb0efe529c3d18a810f52318462d8acb073e2bcc3a5845f147a261c4de94510b4a467461b88f10aca592c5a885e11f91514605680d728a20bea4f5c9eb2cbf216c63049eb8e260754a7b8b71109a228c5e285892cbe2d44b258bdd067e41a431785a501ae03344f5565f978a0e7c437871303aa53dc5b8884d1146596c5f9834505f241a44c4896f2cba219cafe565d91ca23a462d91ed17b9596e30091748fc7214c428875b11e11f863f087e3003959667bc8d4b86ca3ea403d8d4b0461595e46e8816acab061c0c28326a16f42dc43948f98c0e23c2233c8f908ce2462b29c39f14a55946ae48ea71cc547be1d491eeac9f035c0b585a4ac9b18141b880d90241592e60395b18c0a55961bb885293d7168c8018487150255944f54f4f8c5e56c47a7564986ee3372b23c7f50d622f749629188ac8b0b5c3a58e810efe1232b21c631185158f6a7a963cac8317d476d563f82ba3d82b1ed2ef1ef13d567aa8bf8ac7716b46bb563990b23de2b1bc837183d50d6a1a8be8867727c44f789d91a0257cc19d918cac6b4bbc0255325914633344f78e13279617d4a83948d106a4c92211cbdd1852316c5a8834121fa108c6668bab13de0d8c95692ef279558ce33c86acac631e5400f562f9062160e6238be90b0630e2b0acbed1d5230f2ae3c83318154c965b98b35264a2eaaae2cbed11962f1aadecb452b8e2f42acac83717c154b65bf8bcd183638dc5a05509943a1b0aa76d44b16694ab646592aca9c72e245998b811faa2ddc9568b78a92f20e45c2544b90722d1a981cc3717ba4b1462d92ad8aca122289ad4f30b7e44d4ae452139b52364a7adc9f51f8103462fe927b0b4a400c068807c9e0b327495685a7014a484a43fd5d314791dee4ec8f9b25f656f496545b1980e2fe45fb92dd012d1476388877f06b243440fe92ed004e07fc0ea8d530b7e458c45180fb00fa17c42fa85eb0b62057422e887f09c61dec28e8f0500b6233c43690d7061602b4a32944b1eb62dc45b7930316c1512e5f98be326062fc27adc15d06b2512c7ad873918962ff4a3fce652365512eae5944b17ba4bcc5a881a528fe28f2a25c831183e312c981c67929254bb61ac80270106063c981518fa1a20c34013811526d6475c23f8714a08b1d2c111896d231e212c2fc85eb168601049768bcf069635846fd81d500ee4112976cc2d04461fd49d084f58bf2212c2f5828702ba21141c680772896009c03e81ff0e1a16c422e84fb25da0ffc27a52eda1be49a422444fba7f606fa27ac3f7105e) (ReplayFast.packedGroup 6 0x337c4b8448d8aca0b5c8c48a1b12da26f4246442390622d420bec75728922074211885b02f9108e00c801725de17d425083630b6a16e40c88f0082fb0374b388757289203744d695c92ce602540ae94d50f56220c0be84230e0a1b245a087b1288a53b2364d0fd0d922f32382cfd5171231fc5bf8b790c62159439894e30b2227cc22f8e5d1e251b2687e80bf0682308c5f1859511961f1c2b2873108be1c5438881d50efe200450d89871c29108e04a80dd0eae26b4a24967302ba53544418831186e20e44669445173905f604a80dd0eae26b4a24967302ba53543d582230df227544ef8a0d131a05f46188b43179e29ec5888c1b15be2e041a0842303aa1c4c3bf87b50eea1dcc13f81c903d625840a084e91235108e70a8b8082fb33344f789df128e276c72e8757289203744d695c92ce602540ae94d50f56220c2118c2314ee2b145868bcd16822f8c5bf88cb0f8e388c0d285650e624ab48c386c90f0a1c14320853d02fa2a42211cccd13de1d5ca2494d501ba02540ae9673135a18c4a71881916722d2c59d94ed1196384ca22867908452066b3980950eae5124a6a8ccd13de26b431894e301ba057440c944528b237f495688cb10b24212441cbd3168e307c6238bfd185a2fa424b863111b5207621c8883103a037404a815d2ce61d5ca2489ad0b5a51141b196110432228c46692ef0b7e01f4563885b07ae2afc4188d7f18522d445f98631260627c44ec90fd0b262e3c57fc0ad28352afe5e98be9168e307c6238bfd188a31342b281a50cf218c43e486cb1a76223a441c757135a30b44419445119a518a441c757135a4ef240ed6730eae26b4441881d2779220ea24809506c64bbc025825d042e0adc81b915300f9207606e809502ba59cc3ab9449105a20743c58883174a2e4c5cd8b3516e62e54b0590fd11b7355495648838eae5124b39882d1106217c40e80dd012a05744d689d1292e512c0d280bf11b6308c5da88cb1fa5236e0d290fd13be20e44868dfd280a375c5dd488391c651745bb482d8eae512484d836f2c69207606e96708f6303740ae8631092e20c43d84819919a228c04a86310f6219e471b932517ad1ec606e80950847233421147ab812a313c5ea941d185e2d246108b87157e175c31890fd1c6e333433c89ef18aa1b2c46694f31f411e2ea7992ef119a53d225ccb49184243f45c34497968e307c61690fd170910ae5da8bb1166e43f45ba40df89da48fa04dc4970971025646d8439012a32e404d88592785026e06f9670812b10e406f88db2c7216b442c80951a6a17ac7798d7e812b236c21c96391fda216406f80950eb61d7404d885f08562ff45a38bd317764ecc5c28c4d0bd6261490f89a1219a2c6c07a80f70f1630b2215c85f11b610e4b1c8fed10b2037c04a875b0eba1c9404d8eeb0bd6487c22f943908561a92357cb370bc22eda352c83116e110ae21581e5206110ae4188bdd171e33245e24415928204321e4c83718110f1e4188baa81bf216496a84150b12217404a875d0136236c65c835f078e1eac1e4842b078a35d418493fb02324d1406f442bac720f1c04a809b11b621643ad875d1fda10aa1e4c41510b21abc2c48415078e02543ae809b07920f1442c875b25e119a661c8aff17d10f2646d8095082a0d7c1e48103078e32e42c4885d0eb61d74444844508960ff440e8811003a1ec40b486690a361a94307838d01bd1a961e3841506be236c65c885910ba02543ad875d0d3a045435280270aaa006425447b1882a02541e388590eb61d7404d8d7508561abe34e8f788857162497843c9910659e21e3c41506be025446d83c70f62220c40c8f30878f236c20a8cb906be0f1c2f8965710b2217404a875d11120f242bd842b020644b457183fd105a1aba571c321063e423c571442b887610ac0d992d106420c7c372c0fb0586423a1e3c6e5078d105642c841485234b1c1484653970a30e45e98b670ca62eea45bd59517d1105604a875b286a217420a8703ac3a307a20ac589116e327c237885f012a1d74392809b11b637a47bc92d506b234d403b838d0b7e17c40ea9275039a32ac86f80f7082a20547448703110618c450182c516862d8c4e085571f9137a645b88db1c423de26c6c60b1ac5334e82c8bdc993f026c9cf48b78b1202543ad875d0136236c96a8f791fda549495088db25aa3de47f680950eba22dc57fcb8516ce00345a348b7813602543ad875d0b12236c96a8f791fda20c4a9247b3ac6e30223d5c06700c619a43d9478b8cb62bfc64f91212189025646d884d0f5617ac04a91470f1620cc929409590b2236c42687ab0bd6213c85988db109a1eac2f5884f276a02523c5c8592725025646d884d0f5618142fe86010bd616fc04d885f10b23dec04a88331766302c59f8b7d179636345af409590b6217c42c923317e62a5c5728b2d171e30dc60c8c55178a2d445ee8b710e8a004c02081a51ec636840f2898913161e2c4b789bf1a46025458b82cb2ba231b23d5c8db109a213c42c87ab0bf24f123d5c8db109e21649dc87aa904359ec5cd47ab91b621343d585f11efa16fc427885f10ba216404d8cd31fba22dc1af8820916f37a470b88b718362f8c5b08b7f0d822d0270bcb7b17922fe45ae8bb1167a36367b18d31163522de45b8b6317ca2d0c0068b80916f0dec1898d8d116e)))) (q (q (q (ReplayFast.packedGroup 6 0x483c5d288cd1f190e36623838d107247d45d2438d988e4eac62384cb241e0d94526920f227a2f5c3928d4702ba308c6008c590c7208b45f68c312552174c0709611187a585423789d91d1228f40ea918d1cc20e445148b8881c303cc1b2804d071a54dc0704dcd90c6308a6a3d2151bf91ba6791806881fb03641b8804d1e4603f43748d47090e440ca2d830c8dd31ba471040fdac9a0dc43028e35030a373415280fca42b4d347c783650c0a08b49428c1301e63ed463492151596153c253920f1c024644888804d1c594cb606c932ca69b08b462393ab250f03cc86652159f323ed289ec3771c0124960988924a023218c4688c230c6630c271cc3331c7131e630f861d028a114463c4f058c0a214271cc3a91c711ba61b885f921ee44f43748e349a93352417c4cb78c5e404231eccb71cc108b6907804518ae311c41b883918262e942fa822d0c7a48545c48d531a6a1d544668d9c845b011462b8c47106e304c2fa8839174a08b446886932d02205c69a8f04845b311c41b8c13008a315c41c8ba50bea541c5b58863184630c49438c951a6a32e461e8b8917ae4a9c116533f88be407a953c63315454a1e6188c47106e304c0228c5710722e942fa950716d6218c61188a3119a234c62c8bd70c664a1c3928755187a2a8c5c492a7147a362c4308c4f28ae3a4c0ea845f1452402c565866d10ca1022953c63310ca502a551c3a91d7a351455152879862218c611804518ae233462c863311a62f5c4518c47106e304c41c8ba50bea541c5b58d5310a62e24194836507523af46e28a3d148602b44c3890d0b4e2a8c2429572a42b011462b8c010c7a485446688d311a2316499f8bd718620ea475e917d147a2d2c4c3804518ae311c41c94b7174a2dac47b8aa3187948560228c570bea21343aa88591b3b21843f5463d90c6308c0228c570bea18f442694f30e4a1d546ce8b6a8c7b011462b8c011146233446988d12776316499f8bd7186228f4520898713ea18f45b5921522fa0ea45a58aa3187a23dc6fe5215808a315c9438b89254e218c611804518ae3cec90a463d895e218c611804518ae18f45c494b706de346c5a592ef0b7e06946b68c129b3b30f4600920d18b636749dd8a3d1b164d326ced287008a315c2fa8c47107221445d2835906ca2e246ce8b4aa777011462b88a3119a234462c933f10e54d3661e8e25241e4a1c5c4804518ae4854953c3591bf9485690a8b6b187a2e246008a4d186218c46d38bed0bea4ccc42988510e4a228c4668c4718b220e44398ba5147a0e346c5870103aa0c347688a6c9b4f18c423787451b4d485661e8b8918020dbc9778a4d17da30c431885d31b52311a84fc0dd269918f64318c2317da3c1c51e89d90c7a1d8442983631bf918f63068601169643f460044738fd621cc51f8e5d08e631fc90a44738fd621cc51e8d8b09f21bfc38091cd146e254c51f8a111cba261c4a089d903ca077c0f38b6116b22da45b38aa515da1f6ca5e83a91e6e1f1c2b1909f1c9218b4277927d08e618f405b85e3166219ec6d1858b149e053c5aa92a7080e3ea293ec9af136a2594491805504fa19ec82146578ec2316c4bb95d516e1064e0ae88511146214c392885d10c6582454a874f279e168c317819318aa31846268bf3186e316c3c18565027650ea0c9c15d10a64f3c2d1862f10ba218c42896090e9e2a5479c804d0cae228ca1b914d10d600247bc8673243e38b40cb927d0326493a93eca4113ea1b1c4188f9e8caf057442993cf0b46195c42e886310a249f43a788f1078207fc9dd543594ca1d9a93ec15d2c1249f44728766a78b036489353b58c021f8a93ec15d0bfa45845324f738bd65792532c15d10ba1ee49d993b50e4a1d84088886310ba49f4a3287eb14ca3dcc7bb900b0c5e21cc51f8e5d278a315462d8c4d2ad22fca9e2c7eb0fb254644fe920ca76b218ca7a885d02ba218c9da934d1ef14ed60ae85fd10a54ece43188a323524b9c2fe927d06ea044442a534d8bd63ef4429837511e1299642e8a64a68b2d0c1978b9ca64b4e94102806722fd4c565ce960d17314bc65ee8b8f1e7e31ca968c0290dd6183a964cc0111662fe293ace991ef1494e4198c10a47f52dc895523391962fac8c48b68a3cb1d3c76651799476575c51e41f18eae07c28a9ce3d23c943ee61b8c07185200dc5a850c596c600346154729aa2a3efc2c887291689423e3348bfca10b02140d9869524493ff68428b5117e62e3c7fe8bc4a10b229c812cc2317da2d2c5c48bbf1ffb176c8ad4fdda69a312a656ce150aa7154c2a38cac9fab38540c392249efb26844ad4f3197124c545a992c917053206488863b190224fa789c0bf1cc228f44ec85930bb650d26f4ceeb249e3bd46ba929b1bd24e7451e898712ee3c061d48daa9dd7391c59c95531665391e723834506822d62723cb7706962d4a70bcb8d16de00346204e15a44a345c0de4de98c7258744cd4d7597922ce45e385db103935562538543010a585a471d45911c6526c5b94d3ba8423012329cbfd0ca62fa2664c84d22f2214264fd2a913e228f49cd8a549637572c5bf8b7b29c62e3498a8abf9c62463252acc5917b62d3c61a92ad17e112e625c8c2e903b2f2459c8b771ffa2f3240cc78314551ec65a58ded169112e625c8bfe8f57590c603478594aa1bc2382c5930d93) (ReplayFast.packedGroup 6 0x30cc62b8c5d2ade3142448c40d15d50a460fe821b23ae0a4419043b981960a1c04383b9094622446438a6c8773021c065828729520ee2643c1fd043d27ae59e8b41231a2d3a308cb610c722d721dcc0cb0096021c0428287064233c42db85bd080e150c01381fd28360c2489083b91dee537c4229478877307f41848391283602b42df88630c22216420496250de6228c0228c251806317406ace652319032e77280f300f60ffc206840b080e454457581ab0b6e16ec2fc80d5043e032c03e40d583ee0aac86883b910b20c2406a87bb08123fca2ddc4a30bee16ea3d1c63129091e1632e910b02c21e12387c86111490c6e06b865d090a16aa139c273024a3de20a0cc291756301c5ee8639065618f2092c77f0f461e94540814110ce033c01d812504e60c6c46894451aed0c6e28e92cb063614d4ae5870f0f5221cc51e8a3f1482276472e89f513d648c49848f9b0b26008477c903927e61a0433a867d183e2b146438be29df330246078b091582302c5f0867b0cee321e39891f9152223d24f5ce630b2632247b38fbf167e3d9c7df867516811ea66138c350cea305a387d5cb2ace0c6c29a95cb148227d46bb94d10e1e23dc97d8e13116d1d3641b8be88e1f29044fa8a3d13b2125c41b95ec8a6b0e34786431b86ea28cc7bc4273824a00ec3ab80cf10ce1e943d1877f289209ccae5851d0a6a5724b0885bf0bea21cc51e8a3f1482276472e89f510c216c40da831b2316321c87e897686370c6c61441b5836a2d4229ac861249d14764518f2925510c6e6118c1f18362f8c3e791a084e700ec3ab87a50f465a0467f94f52cfd049601d8757019e2a043d1812504e651242f5921f2c224334430909f0cba442caef91bf0d2a496a139c03b063617f4139431b80761d5c6bb947b007635dca2287a50f4621844784273ac2235da0dcc869047504963ab965a80770494a3187a315022184ae481250372033c3d48f79289609cc00a85fd0cba442c28e803b24b63be40b08543251909ceae48a8110c204940dc865d1ef2147480586950d221c3c86682730636074a0dcc5350f461e945408861024a23c40dc453595022184ae4812506be3de428ec5eb15961c2442941b98e9a3de2092c1a92b92218406788670f522a043d287a30efe049445191a925ce3f7465c881703720d7c2df85f105da0e446f588a717122d2c60080bf239504963d28861249e06a406789290352572406788670f4a1dfc09288f70eaa14744188c1f16ce47d45a391b3017e0d1451e947f13b2261c2df8597092e117c85d871517a607548f7451d90c23bd2092c8611dea1e8c6c4804d035257243d2886710c22a043bf81250a3a20c429a47a7871a2d2a29acb47036e38b476b451d8efe1e8c3d28a8110ce2184ae481a9009a362409280cf017e14d4a3f851c8a6b36242df85db21762fb45f48b5b2ba22f1a28ecb61068a21a4a4b4125ab9621cc51e8a3f13b2397409280ff017e56f48c5851d18450496ae58873148227d451f8e5d036a0e34092851d983e415c60d41b596762d0c28e8fc2824b28f44ec836526223e3447881b51c5a0494a6880ad231506a6ae487a510ce21840678a8102821ea43d387a30efe31846268b8f185227acb058c070c7206a42df853510e628f44ec918b017e2d447f1c5f9251114d65b88c29171e3184451903f2352205c1af81b916a20bb41a283b71ff906a663081a9114632e481f41a99852318431c8bf3171e313462d8873147a29044ec89f5035230dc96f8e1321fa19cc7da8b50835331844398a43121a28fc72e8c5b189a2dc43998b2d15ca1ac485d8bdd1fc60ea46ca833f05ae460429a87d31e2606a4212560b971e27ac5f987a50f46219c540877f2c161c24565858918b617f46bf91a92cc1582e2c48b8f13d62fcc3d287a318b6219c3bf960b109e214c45185fd2cc235fab05cb8f13d62fcc5b887a50f46316c433832906ca0d7c4348b5125ce2f7411d85fd2c2527ae4338c290f4a1e8c3bf87552bba180443489eaabbb23dc5a88c61180e18e484592e717ba21cc1d4887ea1171d5447b835f197a3cec451908b2941575605f85db2315415e82b8be2aba31f3c6ca55c990c24b5254ecba116ce2f4c54e8bba9b871d545c28bd31f3e1fcc76f8dc2ab7b5454ae48bf89ebb3d742da559fa6aa3012acacedf11e955a661a8bdb034a2d3aaa9c8d31971532e51e896d1bf552f64fe8df7178d3c369548f0d17ad526e5b18d95179d525e5bf8e0b1769518e3aa965aa8bb28ac5f0545b8be235daa25c65d01a1504e2f58d76a8170f643df4adb95b62ce45ac833917254db662c8c31177e2d2c5eb936d0f7e308a067c861019d4eee0fb81d2a69b30145fb8bb1167a2f243df8bf8a51b1bbc42486f29fc71ccc740943b1fc62f72867c7331d011d362f58fbd0e122b2a28ecb430cf22d02067c7a50f522a043d387a327724f5c867870f251a498c3a6830b019e147496a528da77259fc7bc5215acba2d428fac99b17f9132e22584cb088938d6b118c3695332a646254dcd8c7e3efa357c6af175d10ee56389a900f908ee4f58b8e814b373493183c1063e33c421d82b524d21a5c4d4823b1142291c43087471bce504c052830c9b9b0c7c22182b5061208ec9384d478b5a1ac433a8dcd2519132e15b9270871b311c1c685f927550e361c68c471072)) (q (ReplayFast.packedGroup 6 0x35b62df860d0bea2cdc5d981a51ad940665d688c310a2213c2df860d0bea1d6c59b8bb3281a069433a9018a097181c8e249b190b2142c5dd89b1176e181c468884d005a1d845df95a5207f218481f49b190b2142c5dc8bbb1d861a165d68bc311861ac40ae8bb5176218e45dd8b75273626c4467949111221a1281fcbbd0f8e4f04761c83906b22e426f1c60d2c91142e0ae8bb51762142c7618de3206b21645e14de397622ee473686391bc53dae468912a9d872ebc2df85d30b86176c5db8bb3166e5a0446890348a172ebc5d88bb91d86142c2df85db166e02545e188cf1d9a21443ae832906e22d5c5ba93731c11142e0ae8bb5176202545e18639175e142c5dd4ec382ba2ed45d88095178618e45dc8baf17763b0c59b85db0a1736a43c4850a9d87233c7e2937c8c97192c5e14d6fa66e2f126a6c60510a5328e3358bbb22761d741bc88cf109d19ae6518bb7175a3b0c5da8379177e232c6a692c3119a52dc89b8f051dee2ebc5d98bb10cd62ee26a6cca3176e2eb45df88cb1d862ed45e186331ade28f46a64d6f9d862ed46518bb7178618cc5df8bad1776362c4ec8d6f177239b44d88b75296e39fc5d7845f106e3aa45d982a5176135be3ab944926f935369cd8873281a07f43bf87570e25328e5dd913b06f2328a555cbbb0b03216489d45458b0202142a2938a93630bcc5dd8bbf178644ec1d48a3b22f228f45ab89d9130e26c45558bb7296e0bcc21592591ea12aae3b088d10c0e21547858cb506c6412a4d8cbbb17862efc51d8a3d1b1628fc72e913b175e39bc5d889b1176e471c1b18f5093632f0c765850a92f706ec1ae844892971a4c2da47978aca27f440591dd0552248a16ac5d30e7a11bc3cb82d513ae286448b456991462ee45df872704460b5c2b4897b16ea252c5e18e6d2b323b8c50d83911b16346402281d514522f024bdcbbf11462ee48768e6d1786252e46694108ad32efc29cc7c70a1721845de40738b1205745da86b1012a2f0c2578bb70c661fd45318af90a722eec03989d5199a27644a989ef147a053430e86c310ee21cc285852f0516425a29cc75b11463a9c8b1933480e702545e18bb70c6616443ad84af0fea01cc0a88a371482254c4fa861d0d86144c228852f08ea26c42b4415197722f0c5db86330b22117c6b7887280e702545e18bb70c6616448c5858914c62be40a88f6b08d22eb43428e8323f644346e58949138a01cc4ac89ef1556524489d40738c3e187429c813500e613ca342cbb10c721fd451e8a37148227644a989f5231616442378471175e0ecc30f861d014205143428bb70f461b0c09a852f0ad225ec4a54685a4464df21d9c75b07662edc911860717663b343428bc4876719e433a8bc51766233c7534151976205745da863911ce054451e89d90b2211bc5d7875b24be32f499a4151883218e41798a6315f221dc4398e830f3a2ef41d98151028e164c4ea89530c3e21845e286850cf22ecc8a08bb69a2b0ba446b83ff19e23ff468a81851a993ff61ff835b08851a0e34191d483870d842fb81c29a5b02e417e468f883257dc8cd88b50c9702545df44678e021bfc0ef8466857b179c696868f0c964e04993417982f205fc15e4ff38f061f245154fdd8b02150c34885b49fa730e45f48c4b17fa1fb46164fc3abce164a7cfc0410bc228f452089d9128225b44fa918b0b22066c05680b308c20c346c191e29df330d42b28c589ccb3e7c6164c79804231e2729c8cb2afd358646594c68c534aa4314487d90de21f258dd2a91635323e3b68c8e99d7238c7294c81817a320227ad14109e9253620c894c990f563c5dd4ac790de43521dccd8907711c8646587208ba347642e844f990de13e2526c8c3224523864548cea91231624b2847b1867e46023d6c32b1fa51b5e39993388a3b14744624517a86a48ba0f8c01903e113fe1a091ee80bb173402e413d91964622069c727221101f6069807c81eb03d403e40c9819201f2066c0cd00f9005e00b813c802b005409e40fb802a03ea1dccb67168e2fa46238d6117a50a463d88b4283572ff45d888b90dad0276065828710c60ee434986a30d4206ac27d8aeb05220ad49cb8321158e01240ea85af0b6601f442c889310ca34d422488e1013a11ec26e84d908ba1d4428b409da67a02721dcc2090196218c1dc829100ee0754448832101ee379c43288a110b2228c27f895f0f5a235c46a88cf013b572c0228bd918922db45e08b4d17de31746198d0f034a0d2c39c8041013a28f23d6c0cb12be01143d6495f8bca2934ade47ad90c2216406587ad12be39945a3495f819621643d68ef91b12228c430895f188a2d9c5f48c49188e394464388d3147a28fc2b2968317a53be6431914f149a38f2732cd89169a2cf45988b4916762d2c6f68c8692bf3624451895f18ae2dac5f68a4d11a60104618939917ae28f40d28a6d869602724afcd8912be29b464384f71782314446c87c70f062c4c5ec4c87949a234c5db8c2f15be32345e74a6d96da29345b1495f9b12228c35884f711a64e6451e8a3f148225b472e89f52a064ab45ad834b22651eb6451886318ba312c5a78c5916de2fc452688d32b9630d45ed872186961c8227fc3b911220c8407b8de71142228c563886110b2032c143807d10c63cec250895f08f617bc22e84e309fe1eb40228c031892) (ReplayFast.packedGroup 6 0x239c69a8ab107fe20bc1fe83f704071bec1018a29084e4acc03b84290ae216742cf84fd0a55080e1019201195603ec2f5815d10d91bee473806707820b9c95986fb03e613ec0138a852bf12ac65a78b6f06962f6c3f583512abe239c1a28b8d06522ac41e08eaa95630acc7a98b6f169e0d44aaf8345171a344486f87eb06962f6c4738d350652312c90091d70bd637aa159c2b316de0ce45a742b3ab860ce413bcb490f122d120c5c697114102a61da82b306a60fdc6a0831f01520e3c15d81d104ee356a054c0a903160052054c0a90316005a555c8d91b61111e0d9844694c71f443fc93e120e11abe07b93e48c970ea48c64581817e454a285cd4903aa41ca215c713285a07fc0fb944a87670d6418f8cab031e44920a8c1d51451053e3a58e8080e7142c0a78bb102ba2ed42c0875500e618e43188bc3074a2eda039c50b0b021d540a7815d176a2ec437c8bbb07662cdc3578bad15562edc2eb864b10622f1403989f113de2764680842b14c617d499a8151119a458a531c14f07662aac5db815d00e627c44ec842b1776142c2c087551aa63d42039cbbb029e05745da80730d5e2aac5db8bb107662cdc2eb8bad034a192c4188bc50a1616043aa8a63156235b436286cb10a6213433d8329119a2f0c57f89df13b2243451e939b23f646346a983ab299a2e4257fc14f02ba2ed45558bb70d5e2eb432583b3166e06945d885d70d8a19d45d986cb0aae142c2c087550856164422f8fda9557142c2c087551776181cb37913a8e0b181c67e46af97762ee428585810eaa4704347cf3b1ef10ece2c0850b11ee3d62039c50b0b022efc039823f91ee524496a4073829e05745da8bb1012a2f0c31c850b0b020ecc59b868f176e175c11f9015175a192c71b807316e908fe28585810eaa4cd42fa8ecd047d1a3e2c0866b91ca00b22c0c50b177616045d6866b0d1e192c5e28bb710b256943a7968126f919ae0a7815d176a2ec4335863915562f0a335cbbd177e3d642c08bad175e053c0ae850b17761abc5db883717661c1433580e18bf20382382cbb10ba62cdc956872113e22d5c4ec842b15fe164a357cf59029e05745da8bb10d5e0d646548705072246345e1885911ba2f1442888330be22eca382cf590d5e0d645de8bbf0b022eb45d7814f1762142c514830b252e07540fb80ad16ae009c3828b372a4603cc6b747058bb61c148f64ca99eb20d645de8bbf0b022eb45d7814f0a1628f44b692c1178a2344a9184cf166e01dc5ab8ca383aa47b2357cf590b022eb40a78bb117762dd45558bc31cc228f44c38f01166e1abc40b4bbd9eb216045d6814f02ba2ed45d8850b012a1d3c5e18639177a2edc4728d9128e6458c5d98b3716ea43d46a18e60977b142c3a78f5917762ef46519162977b2ebc0a78bb10ba61ac40ae8bb5012a2f0c285874f1eb216045d68bbb16ea454c05f8b37106e0d946b28bb28b03142c5dd8581177e40547a8458197764df45dd8baf0b022edc47485f119723d422c0cbbb10622f14430858117792ee61af8f508b032eec0a78bb11bda16045e1414f97763d640a7937d0bd6554c89d44dd8eaa41ea178c2710542074c15a82f0829f2eec26e814f0d5f234489d414f97762ee45ab850b1eb213742fe8569177e1ccc69a92c1178a21644308bbd0f8e053a2b4c74f195113765d68f590a16375426e874f0ad2354a26ecf5906b2142c5dd84dd10ce4df42f5819289bb2efc5db84dd15562f0c5dc804d175e2d5c5dd8bb50c6620dc5d99605166e1abc3904dd597722eb426e804d1eb22d5c5ba833f20322efc16b92ab2586218c5da9035175a2edc32593731982290c4868dd5084a415e0cb8e2ca0332eec80c850b0e9e2eec766913a8a4703d486644dd9eb22ee42858bbb11ee180424287550092138426e85430a46494489d4ec389c213742a185238a4641ea52bc60514ad328e467913a97732eec7a8850b2c2215a62f592aa8a172eec5dc850b2586218c5da85691eb20d8c92c91c7175e2edc7368bbf1d86234c4668bad19462f0c59b86332097137c81fce3125593b0e1b1901910a139b646791468ad3142c2b48bb71cda2eb45428f589cdb2ee428592c30ad22edc42c8bc3238e39b45dd8b570e5a21845de87891bb23b0c5ba45699cda2d5c9618863176a142c5dc904b175a15a404a88cf178618cc81f86051f1e358c5c88e3916e940fe9618863176a15a404a8bc30c66142c9288baf20962eb43588e6d16ae2eec59b86af069606940208837176617ac81f86730d8a27c44a0810d021e038c05690cd0b4d40fe4308c9d2686038c20a8a3c8ad3412c5d68b572586142c5dd903f0ece15a47de937ca07f412c5d68bbb16ae4b0c81f85698ad23d4281fd04b0a1618045df8e6d17764b0c81f8850a0972eec28592c3106e2ecc2f595531ea139b65dd850b1cda40662f5937c9cdb228c96195af1722554c5d6864b1cda2164ad24e6d976e34d42858f8f2586554c5dd9251106e2ecc349921f1c8a16d472ac5751aa1192e46188cb0c9526c622f921e91c70d8cb1546858bd64cbcaf293f90eba238c6c88e548a7319cc64e450b977644ec2858bbb0a721a142fa937c8d0b554c7ac453982ba2ed45d88859178618e42858bbb17722eb44d8904b176e230c3429019119e2efc736940d0e4e28fc5208e5d13ea35b468d8539283d))) (q (q (ReplayFast.packedGroup 6 0x482214c8eb05d215f487242798aea33a20a1c36705d20ffc8168aab03160c7c0d98530801721bc2b8886f001609e40a142dd90de09e65428f5311921e2472c414380162b5c0a193210bd633920a1c59d001621bc4548f3f1ea6050c27e93330bd6003a0a1c86f11523cfc5d888651eb1003e1598839177252e2005c87111462b5c37d800b22de2abc2cf878908de3114395800d0b3a174c101883708b20acc3ae91aa801b3114395846f22de0ddca3b804d22ba02b42cb89db1906080c94f400b8df62b5c13b8d5b0e4a1d6c3ae859f2b86176c00584fd001a23248a0878908de0acc6228ff513762a22006c277001613f456b8d5b0eba570c3ad859f0df621c4437859d11523cfc007800d13bd003e00584fd0df62b5c6ad875b0b3e176c3ae886f02ba57d44388d6b0b263aa40568c3b159a2c5416e8791038a4192006c94711461d6c999860f0082176c3ae834d0e4a27544ed8953137e003433986b90d7a12f4086849301c616f2006c75b2666183c0ae866706d61c94afa877f0c3a138c00683ff0802100c44e8f53001e10a441c8815187100363ad93330c1e0dac00684fb2d0a112400788110d422282006c36b0d46228440788110886112493181850a5609e42de400b95ae356c3ad859f0eba570c02086fb0bb621bc1a6815d2bea21c46b58d15017e002c006915b23163f0c2ce8c3b162a27544ef86bd03421e444a989470c3e372c08589490285356e43788a31ab616744548f3f19ea2ed627e8bb51adb21940394d5b95ae002c65984fc801723243c48c450df621bc56b82f310723d4c1af800b0b3e1bac00695c29a2b1e743c78c3a99fb2ec42ce4ce991ae4f22654c3ff1dca34525dac86f0ae22ec64378bb10df6057467495f497632b5c65492a511ce2ec47c48276976303fc4378bb5069a2b5c5d8875b2b861c9465492a505e6146415985eb243e4c8422f8f531d422adc663929e99d32b5c5d8875b0b3e21bc5da834d2b860e7c2e98e0922b62abc13b4bb195ae32a495288e710de2ed41a68ce904ee33f443195f50a322ec4159859f1f7a17848ad86fa99fb2ed465492a519d209dc56b88e710de0d341cf8f3f115220cc1598fbd0df618fcacb4ce995ae239c8d58ce58a320aca654c86f176a0d34ae1839f11863294afa86331982352451e81e5130e32a420c886f069a0bcc56b83812a762abca1c894d119e14647de82b299532ed4ae1839f070221bc1a688c3194a57d43198d4903ca30ec3c78b15159a330451e898708320bcc97589ef1342008c56b875b0b3e2abc13b81a5209212242f095b920a6245483a4ca590de218c5e1cf3f177b20c45ddcc3917731e246224bb595ae21bc1c0875d17723cfc454883305662eec9528bb52bea0574342c5eb24ae1a125ddc86f17723cfc41982b311522b5c3ae877f05d2239c01488271f7a16fc2ab86fb02ba18fcafa867920b92ee656b8bb927f24a925dcc86f10c657d456b8bb5056620ec7368f52976b2ee45da834104ed2ed656b875d10de0e045da859f177209dc2f0915b0df63ef42f58ecd10a6228c79f83630d092ee69978ad6976b2b5c319839f07022ec495288c31b8a2ed437d80bf265e09da5dacad710de494492c86851e7d2ec656b916f049e09dc37d8baf8bae456a28cd4b90f121462464c86f187223245abc8391ea523265ab88c8975b1c948b14b75a2822bfa5abc86f150a3a847a94b378cb23a62464c6fb10de0574afa8639155e09dc61c86b115ae0d7c005859f119220dc6068d93228200a427e834d2b8602fc8ad80410b2601cc4ef8d41128e40ea557cc3901fe21bc41c8831155e3cfc56b88cf187221442fc8aff906e0aca2cec59d18552ac64178c3b0f3e513a417c7910f12500a214d263085233a22cec789185d0d3602b8570856730443c48c0c80af0d34159805706521fac4738fc51aee239c99088171f1e010c054859d105e0454672886d07fe437a417c0a919e221b22ced45505b90d361a6805705661facae184fd068e557c47383291e0a1bec8b7859f1f8a51340ae95f50c7220bc60685c30b3920be3c481e508de542c60846fb97fe1e245fd459f97d61e245f3459d8b3a276c6418dc924d516762c8846f24d50d36159805706521fac6208b6f069a2e349a483472abe45bc473804d17e23c143a28c052be232945018cdf1f8a30141948c170b8616442ca80ad22ba572c419886318c10d3615980570fd60d342b8c0452abd109e1fd83fd00390d36473842718950ace02b83290fd60acc5b78bdb069a0ccc19f955f1ea62e34a5a8c4b009a109c47295371bd5109e7108dea8567015c19487eb2b860acc5e8834d06660cfcaaf8f5309fa52d461c804d084e3884745442798721fac47295371d150aceae1805706521fac3c48bd5069a0ccc19f955f1ea613f4a5a804d05650d4606c86051f1e3c8c472912685671e2462287eb0406233c4728f3f2a6e494a101ce2111dd015e21395c304ee0d2c95282b31ea6109c13b95c3068a13f41a8955f06521fac3bf93210406437c02b92010ae201dc3c485eb11de311202bc0670782015c37d4571884e570c13b83512abe1fac1a282b31ea60ca461c84fd0efe080c86f932124023a3403b44fdaa362e0a101c3fb07fa00741fb83ff11ce080c990442785663d4c19487eb0efe2dbc5a7834506960d445c68bdb2abe) (ReplayFast.packedGroup 6 0x1cc5898bcb1d2e437c6ed82c31141104e46888512cde1d9c8958d17244a0dd40de43958c0e1d84b3742db8be242ea106c25302da2a14a9a93f9264217ac106827791ce0d7c65083ff19ee0c7c571821f114203ec40891c2841b05b49e1932082db002c5cf816d1742239c1068b550eba3ef4512420d97420f1c4738837173217ac432800d10a201cc5b983292ca505b65cf8ba304a62cd40058b9304ee13f419482db16aa05b45ce88c3034a2e841068b9524a20f1a106cb9d00821784106893f13de043407188311756218c5cd8633106e1b1429c8b98841b03e4512416d96aa2e4c0b688ab175635dc2fe8ecd24a223944328cef0d26103c92d84a7285e104c0c28e07101e1bd20b6cba10bfa23941948b93166a2ab452f8af510de15643ad8b95008235dc10680f9127e20c45d5886310ca33bc3498b9b00e6103c7f780e324b61af48f084a702f6169c51f942f08da02b4508839502da04143ed93d0859719cc92d40f99a52340437f887308be03e2106cb93041a0b2c11b896b1a52340437f887308be18bc2d1455991ca119e7de8d7685b713f419482771726094c59a8aad14be2bd45d18b9f0fea002c111875d06de2dcc16d966917390b6e1d488c3034a1e346398a3d147e290c6c589872132284448686ff245a077c79a82db084a25f44bf82a712ca31ec23384511bba569a27ecd03173217ac8ed885084ef2e7c13b8b950e562e8213bd2511bf1094e0058253173e09dc27e8ba12c4e1cb45aa44fda2de2e4c9288bab115652d407f837906e22d546ec8aba84ef094c5cf80ff00162e5413b837706f20dc45c98b5515761d146d08dd900e622ac43292d884ef094c5ca8b9f00162e84395827717263c14451883717324cbc07e8b551bb22dca13bc8e71f8a2892129c60506ca3e3c9908853296a233c3ae804d06a225dc2ea800b273e3e3c451860506ca214c3928dd90d4a2d9a005c86f178621bc022955f0a32167c005827729222b5a005c5190b3e2b5c43780452abe1d6c0058bbd1e7e494437d85d70b8e1674b4082b2801714642cf8ad710de0114aaf8bbb00161bec9288558801f21bc022955f15ae14642cf86011a41002e4378bc301fe14642cf8ad710de0114aaf875b00164a943bf88cf001e230c2ce857d0c0e5a04413885504a63412007c86f008a557c2c4815d2bea18e400592a523ce21bc022955f15ae233c28c859f0eb613f48b18ea7001e3d4a35cc691048915c634a8dd28a3321bc0e0857089230d5c881434da35a21da0e0cbbb10de2d5c28c82b3095e0d340e084911f6a432c634449180160d3428c82b3095e07045dd8ad710de09dc35c859d11ca21c424886bd0d261562438c0650af6149487346bda4b6115c6aa46b9869a1ae427e886f194a57d400592a5118618cc0d285e117623af40398a4113ea1b1433c86bc869b21bc65295f50a320acc257800b254a2eec6b58ad70b7e17ac2fc85f10df609dc2ce8e3d118606942c084fd06b20cec36293f30cf219dc79f94df2b860d34a2688651f3e2b1a0e0c519056612bc0058ad710e24cbc7da836501e601340918121031205840e088e510a121c635c84fd10de3294afa8519056612bc00592a504ee487c1a086fb017e18e42ed918b21ba27640398a3d160e1af64328f3e8d7321bc65295f50a320acc257800b254a2b5c1ac8d352bca228c46788e52b860d34026944d1e7e1674a9b86790c6609dc0d285e12c0115664188f3e846b17ac1b28359243d080e2f588531aa60d9490f400b977621bc022955f0016080c2f58afe840721bc022955f15ae239c5dd8cb916ad015e4738f8f14ae1d7407e400d8bd62a7a005c20315ae21bc022955f11ce002c5dd8d150df60574afa8639001a0dac02b859d0d72167c2e98559155e09dc6598ebb0e4a570c1a680410d7a24fc4b589bb13de066c8de94bf1562083441c82351ea61b260ea80768d7b21bc022955f001a2b5c4738ebb0d72167c2ac8aaf04ee30ec3c88b15159a015c2ce86fb0ba60574afa8639177635ac666918b20ca20e405681c526463d4a35cc86f008a557c0068ad711ce1d6c67a45598f122c743cf80570b3a21bc022955f001a1bec0ae95f50c72080c56b88e700162eec6b58d150ba620dc2378ea91fce27544ed8ccd13b2254c4df89ef21063aec30e86c3138a570c2ac911909e5015e43780452abe00345ba8bba801b1bec43780452abe0574afa863900162eec56b84fd177a3cfc35c859d119200343c48277017e21949f788391b8a3d4c73680568d7321bc022955f177a2ed479f400d90de0114aaf88c90f121bec0ae95f50c722b5c473916f001a167a101c86f04062f0a16eca9f243d080e43780452abe218cafa886500e6080c16e859d0cea2ec415984fd0bd64cca16ec86f008a0b74aaf420395ae21bc022955f0ce62194039820304ee218cafa800b17761bec31c86b90b3a23247d987890b3e1cac2ed846f1d1216440ea89d9147a46341c893ef145245046bb46b990de218cafa86fb0c722b5c022955f11ce2194039820304ee002c5dd8d6b1a2a19dc33d86751762175c15984fd1d4e0daca6f859f0676570c1a6944d27e601047cf8cc121120e445588309061608340ea80ad046a1b24af9420390de218cafa80452abe2b5c4738bbb120a45bc55786fb0b3e1e2431c8203001a33f427e4459819a)) (q (ReplayFast.packedGroup 6 0x30446098539054250f45be42a18f061b5a0e3c7d32905039e6238fad17a500b6034919d0dda147c2d1400f872a00b40e3800f01ce0704468886510c2216444d966f00e6104c3f387e50eba20344078811003a1bb437a81b1036633241e785732caa087c0e881cd0542467441b8652882723440e088512cde003c44d8861005a3dac3b3874706ea154c209439591a207040e3943c805b071c07381c111a20e5489f886510c23bb40398851005a554c19488592c762df427e8b5e872b071c07381c111a2218443288592cde2144016839500e61c94194943d0ab215ca0e3c1c10d26123c8778693038216dc24783952d0223440e0800f031e2144194869301ce071c00e87e910b221943f5897500e6132437686f50c5e045cb0b91412aa63adc35e92b5073e37f443d8a3d2bae3a6a35ecb5517522e8c9268ba4891f23440e0800f2d02063c34989750aa2104c0e3c8610e8d063e34987e70fca203c587400f83822344432800f227e548c69a818f038e1a4c45089750f12103ca1885b6880350bc25341c7801e23440e0943c831f003c46881c12cde34d4a91913f1aee23440e08693114225d42db84c9031e585a0c1c7932881003e00788d110ca01cc07381c12cde100435e8b8517d2071c5e98183181e1a4c67688a110b2063c2478c4b10c2104c5dd875d1b422d9a0c1c6bd001e060a0e3c401001e0704b3788d1038e214235ec40111a20704428966f001e1af40e3c3750ece071c7038d768d7b003c75a840111a20704b37800f10ca1af43ae923f0b8e1e26450848f1fa91af60738401038259bc007886500e61d9c04a8861295e4a440058b271d61189641c8b9a8803216443084008b8f1a4c6bb4401872a0704b37875b11a221441948725001e219403980e70fd63a7475b886503ca1c04502898d05f2329c9489562801f2344432807301ce070443088592cde214465c88170e4a0ca41b18401081622843498573001e1d6c2acc5c70ab22e322e3c22d106e3114625924d16cd003e0398cb906c615cc0078c968ae7303c6088c170f124002007ccb900e620dc8478c4b17a62d9c5f4800f1b41100634b818b081a0074b0b8575080115665bb8c7f1e6113f660b8c13249a3042073c0e70382554c74f443183660072200c5730ecd071e2008403003a1a5c0e0857508623802073c1c7170607044688bd11d3e218461d886500e613f41eb840b081a1a5c00e88591882214440b836316ca039c61e85752c2d039e46080e720a113f65e881c717063a7c43280730726234443081c109fa021c0c587e510b230f43f5885106c6536a27ec8d109fa2284349926a89fb1f1474f886500e623444308bd103822164b37885118821c941b1800b16ca2c4c61e87e7003a30e42b88e8a838f23440e08d351d3d07062f88d770be2071c607860b167e17f45fa88631812181c5f085c700e613f41eb85bf11a21ac41ff8861179630442ac916310b21c9460b8639038251143a78b5f182648f430cc783222d15665608a7316122df405f83931b56260c4c5890f12a6337c98d83850b26165430b861904c609a431241c790b213f4a2d840b081a007434b88d110c20ffc2e383d70be217f4303860b0b7e218c35e85590aea1f940e387250e9e212c40a8e9512fe2a243a6497f92fe2d1a544c00b297211bc37f8a0319be27042c891f51512184240acc0517e22d3c6208e17102a339c20496250de515660398863250615644d0930907324a144608837168e2d9c1a58faa93bb1e0c01e46bd80e6511435e45599a0220dc6258559188d1af6431930925060e6441b8be917fa47d435e497f96822cec59e8b45169e2d2431c922a8c5718e44608d0e8ab321bc62291f50ab22f4a2e3c5f10c5613f22acc8c11ca113f643284fd10c217c42fe86070c1616fc468886300e6171c43785591aee25fc41b8b8517d22ff45a391f52ac60d1435e944516cd25fe41b88c9970a307c5fe915b168d0ce677e8b3306722dca438cb5316c22d748ad8b308df72f8c5bc8bdf22b62cea2cfcc2117fe2d245c38b69068a456a2acc8610b3e31142e385590f06167c2e3886f0ab21fd42fe86070c1617c4468886323ea35dc86f916306b234448eb81d504820734976821f224a021c161936b11420c2c6ed83910772280443d45d58c7241922e3c4fd106e34922acc5590b3e311a2acc59f11a216fc2f885fd0c16181c27e807310c6307c2e38b85012a47d45fe8be9189621842ea8bd30732156435ecc39177611bc73c45d5a9be182c2f888d106d61b4c6bb45c7968e2ff404a8c4b05e6456c2e3834517a62d9c79492d08b8f312c5fe89dd168d167e41b84fc8b3b2d0405f8bf689fb21842f885fd0c0e182c2df88d110c61ac45f08c0917ea2cfc607859d0c72070427e8c130e9e213c194886500e6456c6a78b7c89fb1ac42f885fd10c2181c5f08bf50b3a303c4318c090c720704608860b167e16fc46887c70b3e2df426784fd1d2e437c1ac8287043d167e608878310c6302431c80bf2316276451e887b073e21945d9459d8be214e227ec8610be217f45fa88631812181c5f088d10d6213f46098095182e303c31c81c10ab31d3c6a741c18b7e070490944fd8be2303c27e853990b2305a27ec8650be22344358860717c217f45fa886118221e0c2df8863181218e46d48d93099e2d7c3988083010e) (ReplayFast.packedGroup 6 0xa1c36d830d03aa16f48f680f517ba117427a83c31da500967e089f113de27644de8d0112b221dc4398e510516009204bc5650cf2025c4f889ef13b226f4680895910ee21cc72884df05161e64012c391004a187c30e814708a205345829086829b159487e918b015a1b6c5788b5300aa01043a589cb097a14dc279400390de199c5f6929d17e62d6c5ef8b3b000605344f889ef13b2340487e918b10ee2de41dac0ad1501053618986c5029a06947d1400397be2fb473d8002829b1b140d28bc70d86155c5808a6b1572117c0a689d921fa462c5bc80ad0db60c341c883b524c607548c68073146e254c30e84e30a561dfc1f887c902e10fc60a68d8b15621cfc380414d93ca28f472884df1561000e4e98ab917da4a745358b0117e62f7c59d859113aa33344ec8cc512a627bc51e814d0c3e1874361868310ee21cc8af852f0ff20a2c6e5888f129227141f884f3000604d24e9cac7167a4b746008b5d0b621d2c4e94ac78b22276c66689bf13de06d45638b71209a316a563c6791f82483a55dd30317e52ac633c861d012e3f0428984510a5e11d4557cc9909e52a6e2f89464951317ac2f880431c792a061c886da94fb0ffc1ae81bb12f6111414b9269063d29c61e284cb0611294640a88c692ff483c431822b8f4e01cc5eb920f002630c48be8c01034a0ea4179886f16422a2c1c68329102a308c786936d198218cc3df8363147a290452190691b8a0f6c5b58a510bd626f44fa890d03aa078405680bb14c241cc2d3822904562fb422f85e1091212ec83a855f21b1244e1d48dc51226308c431920e922718cc61888d18026483a366c5eb10de1b34468900326d61692366c6cd090a4332366c5eb0b6e168c56589750d9a19b40338529122525d62f58755243d234646885a7159648249b548d18c5e11fc07a94591d6e12147308a3f1cba37f42008a8d1072212e6168b47170a31145f485e10aca06943c18a4c90870c340ff8a7d061520ae400880b05060aa447d47978cea19fc53846818aca28fc5208e5d13ea20044058283055223ec16c904712fa1a043cb481590de4b9c0098f8a800303140009374901b12143aa86011d851fa631f8cd48f870d646a987670daf219c0c9466583aa407a1e5c661079619840ff8561061d162e23f87168ac319840ff86650f6a168438b44f996aa2e5409e8b9288e7308c3d390fd1711003e1d4841905e621bc3fa88c10dae1e0c1508f1b0f8e2bb45528b5d16c2184451e85611b16276427c882b10621c9c68c8e6f0dfe2db45b885e3001e162c8c58b630c52175c239836516611b5e46087f5075210645b487330dae20c426146d78fea2ffc5b488c107521064610918d008a314451e89d905e645e427c80130b8e12e2368cb690e660b5c5f5923311ea1f443e987990f36513a2e3c839106e2e8c60888f701c1158651e882b147e39744ec82a116da20c45b8801316c637347658b311072530a147cc0105422ffa0fac1f5079e21b454082f0840b104c2f885530ac2081436886590cba327492d90c12152169a102c5530826402c885820508ae122c032807926d64332102c4130aa6442c056900b20ee158446e88e9114617c400989750b721b5c348869500ca018c00e91bf0f86122c00c8205051e214c1b1897725361b7c9278d390fd22d9427c8c3d05ae21a42e380728fd348343c4c83122f22d9a36fcc6117ba310c62d917916e10a3e05688a30096211c3b38e29043609544bb929b00e60a3c16382b90efa1fac2e38c612aee2f722e3cd3907260f7c1a082fb1a6210722b0c4130be2171c4ba85b90d2a1b7c2b091bf166d1b7e2f892e51f791b5e904807926ad1af620985f12016442c89086f710863f722e3c5f110a23ef435e92db0b8d1af62f890ac8b8f104caef85f10aa6104c90f45538be2154c7de928b10a115862f889750b721a542acd1bf285e122c2d345538be24d44209804b0aa625d42dc86910d2a1b447cc801d221646fc1ac8d530ece0ade10d927f056e09540fc81ef00d211f407a45538be2004c2a98d5325a9154e2f884130096211c2a98f990b46467420085710ece4d7c9fe821b04324caa2a9c4132156115c32c851f2cfa13f229cc01317e648545b844fd8be24d4489f8c9d153644b2261cbdd16e2130c62644c998c2310c96b8c29091f18e48b3442fa32a2cba209c0130be248ec6fc8571047a1a4467041c18fb2223a08bc11728e6100208bc5f10d36013408b8847038203cc200c01325a9070636f85b6822f004c073c81725a9004e46881c1001e15a4b3788510eaa004c0738ced022e0e52073c8d10026205c6bb401391a2070400785692cde1d540738395276e004a1cac6930b6a548491240e78026070400795532cde1d544688851085e06cc07388a11aee16d42db85510801039e0e080132aa6171a009c861001e0704b37875511a215a4009869310ca039c3c487471959039e349800f038259bc3aa88d10ad215c44ba8e150a86585a009c395181e31146bb800f038259bc3ab88d116ce2f4c2b48c4705ae2d1c3aa8be910c6307c58c8a8315a22144194872506b221945c280730026104c4b589a114320ee40f0885918961e0c46080e7029e445487487cb0ac1104e46881c1001e21441ac8b850ad2311c68090511a490e56984800f038259bc3ab93b1001e07044688569106e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40745eb917d180233ec432822a94db2a043ec8c5b09661dbc42c8c591712218c00987a7071a2e941978a6d10ca2a1a536c0131862218c61187a710ca234c0398fbd175e30023b7c85910c6004c1c68c131e1a40749bc44b38fb2316c4318c23002630c45408c4f10b2316431987a7153629445eb81a51bfa354c2df84b3182619d436289ef1a02256430e876f2bd221945df44b3950237f46a985bf06b21e9c3ec8c5b002630c454d8bd7034a216462c8a5110c6308c3198cfb0bea30045f68865273228f452089d913ea16442c986830d9612cc25a80ad061a506c0ea8a6d16d52a6e1b591c0950f2e945eb833526d9066605f83411b56382c4c289a10ff61e643cd87f721d20664a2742d38e960b4c3cd88f495031f6404b49e597ae2f543e38bd2917322e45fe46838c6258520c0c9d517d9025e3418859012d0396072818091df1f1c477490b987230ec3e38c3c90270e4c93047f991ba2a142fe8bdd1a6a217c5c78da100e51e1e4098a7107fa13ea24fc6331c1a19e47ad8a40851f010445f85650c66394451e8a41137a27d425e8fc9073a45647e093f3089e0a3c24f46d188de176c2c846818bfa44fa2e3cbcd0c662f6a165d5951ca10a3e33d8cae82770dc43028f232789025e3fc87250fb21c0c14789d50d021d5c02695a910c6004c04b8adf255215942e38c4516ce307c5e987830f961f3431982d71216370c09d82cb168d171e02687c716d22f547a3814b16921b445c382cb0b8d1b465b482d71d7a0ea419f8a3f1486397448684250346067436842cb8c0a0dc491b93c48297178439040978d021d5c3fc828f13aa1c0c3ec8725012e31346228b67183e004c3e587cd15be399445f8633027624145a380410bc2394451e8a41137a27d425e91590d86124c1658c0e8277307c31988bf0f062ff46d685d3147a28fc5208e7b13b239744fa846b23161e1c70986cb0cf6052c7dd40978eae27543e3813b0026219456f8f4700e6025c5ff85d3106e304486d859f266613d49ad40978276004c56f88bf10ca01cc3e389d5120a2d242f08837182217ac9998c7f243e38fc22f8a3d137a025a340c7f9051e275438187d90e4a1fac3b385170446279420c837515021f1c09d8ad5150e2c7461d8c2100262b7c7a388bf0fda137c8b38e77117211b43408c110bd63802540c41913aa313461c8a8316322b4460f801315be3f4c45f863309be459c73b8e0108da1a042f58c0e93cb1fac4ea87030fb229443668a810f8e04ec61d8bd51692004c1bc8adf1e8e1fb48b388b908be3c1441b8c1124720a940568c7f0d3e27945d14a818fb21c0c4ea87eb14a21b346268c39183e2f4c5a3801306f22b7c7e98f070c663c1451f8a4122ce39744fa845f22b2303c91c82a5015a31fc34f8a8d13cb35c40798fb723220332366c6cd189a307c5e9801315be3c1c319903e8d9b1f1c09d80130d9a2b7a4eacbe90f8e2faa366cc3b1e8e30848258bd4851f1c0c3ec87f90e4a0e343d38c4f18b62fb462388630026308c61886330bc237f44328073051e1d9c61e86cd25522f5ca06922b073228f4600883702f6362c609845f239e17ac489d21f20162b2c0ea8a29081219b2366c7c52aa60ffc46988a123a616bc41b923c851f1f646fe8c5b00260e343e28757051e554c1af83ff11a6228419081910b5e1a9c0438ae2851f1e9c3fc8bed0eae2dac02087030fb2316c6fe886500e6004c61885e110c6308c3198c47071a1c949548bd7034a0d2c41b8c1304560a3c1de802701c60434925893e877b0a1c0fb82ab0bd628a40568d35077a043c4498717128616d422f89bf1a550a3e3ec8c5b002630c44318c230c661e9c5f685e1188e2f5c0d2883718260d2c0208073189e1f741c68b2115162b6463f902526c61b34147891320ea28f40e285eb243e02c433d89bd092a5312115c22b06b22e22366c7d918b6218c3d38c4717ae20dc609834b071a31fc81286cd051d1fe63fc822c911f004caa9835f07fe234c2fa88a115c60c8404395c08ff31d543f587030fb21d8439287f918aa30ec6228b6910c6004c6108adf09be28f45218d8b121a1c0479e81d5170e3a441ac888f2aa633c4300860d23ad223e1ac830d015a28a41c888bf0ec22da45ea82d714c22d249968bff149e3b4460847f98eaa1fac38187d90ec21c943e387cb0f9a313461c8b6710c6004c60f8adf0c6622fc26f9167147a28fc5218d8b1cba243477491cf18fe07540f187f91742223c99985f51aed223e45f8b6715a22a0c5e9833305ae3a046f0905b03460eb49bb47f990c6307c3aa8c3909be290c4868a4113ea22fc009876116ce0d64514830d07221fe460785f526662f4c16b8a611da22d1a3fcc359061a02b4514839110c6307c3198ad1163212bc33a8a4f29262ff40bb8601265a26bc9998b4712462f4c2e694868e07312c62c87c718a51a0ead48c5a87e302a4436411f97a6541c5b395390c4e1d545c28c3910b6311c45a87d9023e3112145c5eb0bea21bc8bd414d873e381204bcb691f422fac8208b4880071c0c2fc929b241e16fc2f585f50bf217c45448a9b0006274c22f8565012e301c96b846b08de0094339814d13e228f4365930310ee21cc0cb835f07221dfc38b8711108a132a0a6cb710e9601042f58c070aca17e42df89d912da26f487e918b097a2e3c056849306b2) (q (ReplayFast.packedGroup 6 0x112c0c389e7037d108e5ee874b2c8e22e4510406198aa01842118595097e106c45192c5197a2b9a366c3752375106e2c48c4d083658f43db8c430d9a315462d8781189a2dc4399818117ba4b548768b8f10be08c403947b78836162461b87ab2512313461b85890bea1b345ee92d51aa623dc5c78b5110523efc33989df128e388c37bc0e30b6d106e626858929f24b7c0be86cd08361fc2366ccbf0fe112fe61b8c5b097e31822cac061186e315462d885d11de12fe8d491a2884716240ae8c5500c20afc6218c5b0f0230dc2c481811b5a318425f842315cd12fe2c48c370f56315462d82bf18861e043b08c4d29f24a245f98da9114644d2211c589186e1eac6148c4318b61e043928b711b4e2fcc6268423171e217c1ac80730462237c6f1878684630d645b88c370f5630a462d8781165a2a5c5728bdd258a3b7450d8a171b1605c438086731ec20754118807688472dc46218c371e7a280c6948cdf14323efc5a88de317ba4b14a9742bf8e4a30dc2c48c5b0eae1d54626917b02ba2dc45f987ab251215942e982bf171e1fc420d88df1f8a0d7c5a88041068a3efc05f89db13be3f0c4df898d032e12fc9ff84cb05da117c3db8716883730dc3d58bf316e2316c5ee80e108350afe3aa815d251230dc3d58bf30eae2dc48bd8c4d18b6217c41c8bab057e2f74b2c841b8296108a15fc75709ea1cd2030cc5b030223fc4778c61185223744858bdd13aa1c94030885f0eae1d5415f8c4d25aa2fccb2b841b16e22d44020834b0bb60b5c0398b8f072602fc41b92bf183226244c585f11cba337c69188090b26043c2ab862f032e1bda030c72518aa316c0c08c430f0216545c7806117e6189c5a896570c6f104c76d46278bb61b32030c18118b6242c2ca8b8f18aa1e045ee8b2d152e2b943b08c4d16e21fc479e833f03ca595c4fd8a0516a228344c680bf228634b427784e900c116563928c550b2a2fcc2ecc62725a9165642f80730f0223742c48b2d152e2b942578dbb08de17644fd8a031b6a283466f8c932286164413182690a1213bc31d8dcb18f602cc6c68b50857f2f7446e885f0eae1d540398c4d25aa2fccb2b82bf083734d42f892de857f2dc45a880410696176c5968a9715ca2e3c1c980bf257e26244c1898b12de243c66f8d2323da164c2ca810f03ae078431b846108360afa4eac9ad251123fe47f88151217313441b883918320b6c5d548ff98aa316c3c1858910e618e4a3548ef90c6217463042cb8f060b2a45cc34b00821d2c0d285e10aca348c4e089f5021e3f2495680ad11fd212e1b28d4c8f972f545f58c2f255a2d22381d2a9199a27644f78a3d10e62952366c0bf225108ae466884c830308ac3ec95a903022164381428f9eda06662fc8d76830308ac3ec95a900262b7c4318a8110de29b445f8181188a0a3c43288d3153640740398c7f2ac62e84ac88a3d130e06645a38e0510762ff47de923c83330604437822b0fb256a4431801314da2a041478a9b15be22fc43280732b2229044fa88d306ee2a7442a860d13a9060611587d92b522a04366819903020ddc8e041818fb208acad487c71502004c56f86cd033223bc45c87cb296e212c0c047cb8d9a08ac3e389e515021f64ad4819911de218c00787cb18fd23be6a683651d21212e47787ed0bf21a6c48547cbaa2223ba0ccc22b0f8e2d243ec95a910c6004c536884b15be2a1c4f292ad17d6507461088bf150201cc75f819918fe1f2c45c92550bae290c36586c5121a1ff433a8e4f14c2304450a92ef16d11f2e3008d531d21066611587c716922a1c75f80730fb256a4431801314da212c56f89e5255a2fac61087d30fa222fc1a087cb03321efc5b488b924b2562a543c7d9045656a4431801315be22fc5368a8110ca234c54d901d27de31fc5d1832f1b8a02fc45c883b1f7a3042425c22b0fb256a40098adf117e218c5368a8113de34044258865153601cc71f8c7e909708ac3ec95a900262b7c43187c7184227bc68084df121627e44868b49117e29b454089e5283a1dbc63f8df50ff61b3475f87f714c20ca49148b688d9b08ac3ec88652b510a3e4f2822b0fb256a40098adf117e218c5368c45183e1e0c3668b47051e069460785cd0cea1b144f78d01150d1b3611589e50fb256a40098adf117e218c536884b1cc21b34520837913ea2a74a5b89d4953b1f6411595a91502218c60f8c4500262b7c45f8a6d22b2359491e484b845631143c187d92b52218c60f801314da2b7c5408c7f06e254446a68853181e36b43068675148206044fa910e8d9b2d9c1158c450f0627943ec95a900262b7c45f886314da0ea47309179147e290c4858e5d121a1b3447b955103011b364328a9c851f27943ec822b2b52218c3e3878300262b7c45f8a6d168e1b345b387cb18fe0a3c1ac884b150f57a47ce484b974208ac3ec95a9148624345978f9c8f9722fc7c846cd84561f1c5a387830f9608ac3ec95a900262b7c45f886306de4bbc0c094d50d991f2e5409449168e27943ec822b2b52218c60f801315be29b463f886510960d0403985f52a0e4ebc3df428f84561f1c5b387d92b52218c60f87cb0f9a004c56f8a8110a616fc2fa81811b120a3a536cadf1e8e18cc3e38c1e8edf39848288f4689670e4494b422b8fb22a043d38c5b10c6004c618885918b212cc5c4876f14da) (ReplayFast.packedGroup 6 0x126663084990cae33fa24ccc5b171e31842678b510be21e0c5ee83a906821264a838bab1d9e016405681d50b4e41cc22f8e43188512665ee8c610932316a267d0bd296e2f7424ccb710542313208bc42318aa316c630878304622e3c0028a3d1b160574614811717e612642678c432bba2b9a267c5f118b6429c39b8b708933316c6308783171e27646c58b510932310c8538b712c1e2f741d495d28933301c6308639171e4294a5995dd099e23a41bd411782ba30a46038b8f13b212bc45681172baa2d42211cc5518b631840028a3f1cba30dc211849917e5108e2118b710ec213c484f92591db513c62118b71186e08c45c78005147a27646038e35099e299461490fd296e2d42267d2312a3a5282211c231171e315462d8005147a362c8538c43051638d46038c3718c2108c5ee88f122fa3fc45a8442398b61e0c8458ae68517325427894e111e108c60028a3712a628fc5088e5d147a362c5968a9715ca315462d818105162dc42118c430f02324c8a1873f046231842ca91cf1e1207540ec81e30a0e3bec0398267099e30dc8d487f1271e20042ae85d90b1255ac93e81768bb330dc6308781165a2a5c5728c071c6a02dc0ae8c290cf605c2267c681227e181c96b423198aa108c6218c5b0f020a2c5b88005147a362c11884cf17e636ec60382050ff24e4a267c5d904632a5c42f8073030231540028a3f1422316c2118c431926098c42e8c29228613bc57284e9165a09a412c828b16e21cfc3c08a3712a630dc25f8da70c6216245f9861f1ec217d439a823125a9108e1458b71000a28fc72e8c5518b606042118bf30e96133c41488ef186e0afc03f964691df133c2c4818118aa001451e8a3f1cba0a2c5b8842317e620a44b68c5b11ba242c6c68bdd25aa2d441ac8ca300ed20a662d874b18c21e0c2ca890b0fe31fc462d44cf98b60a2c5b8842317e61d2c0028a3f1cba31540c08c07099e31843c185950d021fc661b91a913f9165662d8bdd25ce37da267cc072b6a12fc3da85fd11ba196c84e8af710a1108e3aa8c4d10722eac20dd3d91aa50a2e20d8539084621742a2828b2511108e20d85390a8a133c451875700c2108a2a2c5f12511108e62a8c5b18c21e0c614841b099e14e40028a37165a2a5c57281812bfa23c4717807305163d840b8428b8516318220dc36f000a28f46c58c5518b606046218a650f0230a47bc92ef17e654cc6dd8c0701ba08146308a2b186d018620d84be800b16542118061180e00142fe913f0a8a53c42a992888a8b15146308bdd18b6108c62a8a5118861e042ca8061180e06045b8952f0e7e286407c90b3240516562a28c6118aa316c0308c070b2a00122a2cc5518b6108c621878100c2301c0028545171e1ede2fe88dd109a1c9432d885110be0ca4039909d0b4602b422f86ff140a263417d82fd072607945ee837516e115160308c07000a17f446e85488847018460380050846237464a865b0bfa213496a9657236a42742d18709090e22240b3854521cd108e0308c07000a315462d8c61084616565c7905117ba2a1496a442380c2301c00285fd084614e61b78f38884700140308c070bfa1b9c62d8c4d18c244fc5288bdd2b6a31543c1818116e22b9ca6c88371aa634d450d8c192c1225b4209853924f6075443683bb145100160308c07186e12fc2ca8b51000a13c43db87f117e6316c5b88181180e31347b888391afe2eac3e183f108451ede0308c07097e165400284f117e61be45a88c5518b631843c191a9186e2cb454b8181171e0ebc78f88730c8601544da87b716e21fc63ab909f25111ede2f085650e9601044fe93891e4113c664a8a9511e20dd413ec049101900162ca8b5118aa316c03084bf18c21e0c8d48c37180e2cb454b818118861ee426f8e83185218bc322864314ca2dc439f87b717e618042d1845f02221bfc4fd8d29141a28646488c9320c64e3c4008edd123e01542ae8bdd12f2272c278800504fa0e04518836b10a51ede39f8783084627f450d8a191b16429c5c7836b2405165662a8c5b00c212fc6308783235230dc60381810b2a2dc43db8bf30e9627f450d8d8b0fe2310c74190a70c5e134c5c747f18302316c03084bf18c231543c1859516e21edc5f9874b0fe20ddc1b88bdd1b2a2e3a3f8c061180e181462a8c5b097e31848d48c3703263c4461447b780c212fc60387b7192a1d54ad888f08f6f0184603860518aa316c25f8c61235230dc62187b909be3a0c614862f09a6168c97881112ac9165603084bf2352318461b8c0718b60de42ca8a951886299426f8c288b2b31546268c5b0f062fcc7b88ecb0e62306450c80f91bbe310a25fcc07189a12fc3db859516e11ede62a8c4d03024b7c3028c4d18b61a745ee92c50f6e1fc408d8c430f0243b45c791051c41046e3aa848519f6046c91c47f1a58a2f7462d813b171e203473947b7989a088c302804d10722eac9438fb71c5a2b2c88844bf989a30dc6038c5b03022d442ca8b71106e12fc5f9844b084512fe6038c4d0302316c62a8b510b2a2dc425f88371afe01243db8b8f089620345ee92c51ce51ede6268c5b16e21ccc61b8c5503021cd45ee92c525aa0d2c0d28d530eaa310c3c088032982286c1c88d8b147228a22cac0dd25bd12fe6268c5b05ae2f7441b844b989a35fc8da87f0830f237c1b583c50886))) (q (q (ReplayFast.packedGroup 6 0x316c002885b186e178471a87211899027e1a581a50082178449f896b134226ec4f789110406043c0cd84bb1f921b1404f80e90a7a157c49c893d1232247467182af23bd09b604a8c61180e3334680917d171e057461481cfa31a0ed48c5419196e22fcc5a8804101ae30dc2f08b2d152e2b942f58ae7032216e492d80e30ce6073c5ee81a50696080c49f8943128226144df89f104da025463093c71f621b14626862f2bfa191439c900b1d32117c056911905ba1d3c6a98b8f07520c04916900485bb117c64d426d986e316c9628d56839f496c2f585b901ee162465c835f2642237c4518cfb18c2035c61b8bf318b6159439280050ce617842d68b710ece06a47a788690d8601cc4f8905d137a2e3c7e487c308be1aac3548717010e152c0e7419195ce17ac2c48b7117e62d4402080d7186e17842d684930322117c62690cd0e72038c25d89bb138634044a3820317ba32e41af932111be228c67d800518c21d9c4348f4f090e1c3403992b3047738fc5c74203834a0d2c08641918bd6169c056900b0c5e2b9c5b88bf316a2010406b8c370bc231341018235243e1ce442888a30322310c3b38095025231845ee81a50696043c49f8d012406343c62a81a190d201ca0c8c5eb046a21444518bf316e2313439c8203201618bc56585a70926010406b8c370bc22cb454b8ae50e9e15849ef8c5b000a1f0c63080690aca06a46148503097a1c5c4df89bd03ee27cc50d92ed004e3f0436582d30b6619ec33b81a112324c641518c6c825317ac16e40e78bd6496c2dc81910ab1035e06b8c5b11ca039c2fe823b1ef22dc45c780d718b6039cb34874f1886079404a8c61189a17f4472812917e62144194826d16a2487c020845f1a7e407c1078a0519062eac4c68a3f150a2adc5ee8073075221a4180800b015a0bbc43d426d81ae316c472881715cd039e13680d718b650cc47281290ad2039ca92426d81ae316c4729433047734d457341f583aa3a2206bc5450fea0014434844b0fea001442d80d703ea23a44518129189a05746f4841325bd035e3fa800504da310c42d8c6103ea23a45ee844b171e0ea45b8833f08560b5c45181a901ae07540e6886915ce08ec93088471ccd035e3fa800510d210ac0fa88e904da310c3fa80050e26216c573844b079e01cc4238c6117ba2e3c1d48b71067e228c0948bf30e960bc493d919d0b4a035ca288b5113122614020896f134237ec8718f94889710ac0fa88e917ba228c3fa800504da310c42d812917e62dc43a5850b03ee1c4c38b884705560c24056839102ce112c24380d90b4249ec5a88ae704e201041a593bb041208746fd897112de348c4d2952907ae3444071810b0b9e30647ee88f309f9112e00c906b10d21022215c1f504da310c225850b08560574291442bab6a10ac93d884703fe210c2cac71708fe01f2291cc290fea001442d844b16e207d44748bdd05ae31840948bf30e96301c31c8523108e13c45a88041069621a40398ae70c5601dc8f88a3c8a47301c28581f504da310c0948bf316e2354c388871308be075431b8b51242a176c4eb896a8a171fd4002826d0352310a225c7f5000a09b462181a9089613c62098f7888971fd4002826d1886216c63081f511d22f745c783a916e20cfc0948bf316a2112c38b81d52cba19c44b5444b96a21fd4002886908950356603815d017e176c06a8c2888971fd4002885b18c207d44748bdd171e2dc419f812917e601cc2258c07017e176c86e84cf90ce30a2225c12904da310c23f92d50713148c7bc41f583ea3de215fc7170b460754317906883eb09b462182bf0fea001409492d51f7a58242fe885110b642ec11a8d3510d215c423f84870a461af43c281f523390afe3fa800510b631840948c0701ce2d4494485f102ba30a431c92d5217634d45ee92e71e262e3a136c7f5000a597c37c81290fea09b440a928922820afc10286f92a490afe3fa826d102a1be4094885684db04a45f98b710e9621bc37c826d180e0574264426d8fea04a437c8205251104a662682bf0896239446e88e915ca2a5c5968b710d6212bc62188a318c22f7462d80050eda21a416b87930e5a01cc1cc9441162618b451e8a3f146e1f446c58e5d121e346458586ff101607642868567139a273c4b28923123209b41ee81290711112e303844b0a922e3a225c2bf22e21d6c22584c38dbe12fe42d80048897181c85d8ae6857f429430388a311ba23a44728c6117ba00140d484dd02ba301c614863915ce1d546a988f7171e2d441d4887f1cc108c63c492a0823f19ac00992d50c0e20c408f4117822e18bc827411787520cac285406191ee3d12002cc5b18aa001451e8d8b13b208c45c7811710ba30a415f8bf32c7a2dc48538c430eaa0e9461b84bf00c243f4451921116a10afe0028a3d04622e3c62d84c316e21d2c2578117147e39744c38181189a20dc41c8c1917560afc5ee9647186e237442f85f1082601cc2b88b51072636ac603865b0d790afe2618b7118b6001451e8c55189a20e45d588371832362c1188b8f214e310c08b8cbf05b60afc22544c38986045c1188b8f000a28f46c58c5518b6310c45687811b761edc25f44c3822e12660be9288822f4a241188117084631540028a3d1b16261c24c8b8f17e608144858bdd18c20ea497385f118b6313439894f70985) (ReplayFast.packedGroup 6 0x5114b0886e30602218c01290150a7a2e3c2918545a8923de229ec3632451148e01282f32cce3c52285c863245e00943ab922e8a0b16842cd88428a07193c431865500864a5227ec8632529133e431815d2529130e2ae86770d8512fe1f58384889717a415289570b4e2b2c024807d00d21284225447188a211d2235c8891d8e036c3da44698cf61e8a1dac96303d509ae48f891b12f223f422891430eee1f34135423babfa21dc63040cd819a169a0ecc23b178901860ec83b511e201842fa8548876b1ac40ec92e7007612bc012815d1a723bd41da920f08d220c49278b6718720b5c39f8793145e078a234cef50f922a643ea87cf13362d9c60f8c390e7e1e4c0f190b7147e397474085050ace27348b389c5097d0ed6907803b1dea00940ec8d3902ba1ac497384af249e0ed44cd8b67183e2c645688c390e7e1a2c344879303c628fc72e8df71d021f5c49189cd0ace11c4aa343b5906200920ecd38703b1078e45388310f26266c43941d9807600941da872502ba11ac8d48ef528ca572c23d924f241e4a840ae88310f262d9c60f8a8316322b444398a3d146e362c4a9861f240e459c380846903aa07640f18efb04b201ca25fc46909e511eeb19946488d70dac46f8de3030e0f14538830909f6020c93843b586d6386c030cf75004900ee00780251e8a0d7c347400f80c21d5401292e72b6e0ed4775800f00760574927871310d207540398ef5125241a4418899a801f01841da95b725ce00940ae847b249e3bac90784bf08d62f240078bfc897f2f540078c4488d734e4007846b168d11ee5c68b7716a62e245bd8b7f223e2e1c5c291b31dbe00f2235c0bf2261106e7288c2e876b1d5403092d5074b458c47c8d5280c3217c030426d90622d9a11fc9d9035320c424b40618eaa009403088df197a3d1206bc75519e5018606b807300c2045c0128191106231f477a41178eaa0e92030c0610049035e3aa841b25a9009608b800510b60ed40128755022e00140d4871303aa035c11f8b7118c246a471a826d171e11ac5a8834520d20682235c005047e31848d487550e26075447b815d29c20502136c025076a09b447b8ae684db035c01283b5022e001411f8c07186e2d442eb875503521c4423d84830e2607fc03481f70d32318471a91a908be16444ec8a3d10ee0e4436d92d483530ed408b81a9000908fe3aa828b0f4a41ea08bc025076a1d5408b8b8f047e18042428a952b6a43243dd84e11d4615e4aec423f81ae00941da8117171e08fc0c88bdd012a1d5461b8e3502ba4b5447b83591aa62d4479d85bf034a3d841368dfe847f1d546594117876a009408b8bdd202a497c9c94117812a31841da802501ae30dc1d481171c6a3af451e95d3047e2d4208bc09518c230dc461846b022e2eaa235ca95090a3254300875524ba138440d84dc876b035c5b88c43076a2e3c0f28c4d0e5a11ac25f8bdd03220cfc261809518c2133c4348073194e41a47bc89890c5e320c99f900a899f31846218f3f1bb1130e1da8b8f098612fe012846b0c02573c002965f004a0ed45c7846b0c02573c0028c5b189a2dc462181e501ae30dc22084ce88d7310c5b883b5171e079401280d7186e301c235819109fa318425f91a889fb4b545b88025076a2e3c27e80d708d6228c0ae8c370f56301c62189951b3513f619f834517ba378c5a8446b96e2310c1da8b8f01ae009423580e918c111ae61b815d185231340f2844108d6316a220c44109bd11ae6038c3702ba1eac2358bdd03ca12fe8b78b51068a1fa2235c1e5067e18f21dac3b5004a035c96a8f7906b217d407487e2876b310c626802501ae30dc5b8836b1ef217d492f87351a5e316c63091a925aa0ed461495fd09be551c51e845f1b1634640ea8309256610b46888ee5272e03dc02485a327ca112e29084d88883553451e442ba42e57e21dac02502ba093c180c867000906460c893c6804b00947bc412181b2210a012c04d004a17e40908c0715ce0bc66b98e2d1f6a06242a78ce0855f228c1788fc503230254962411382264332090c02501ae16240c8802506ee16247e288e701ae30dc5f98c5b0aca0abc1788e3518c2174c02685890bf205746148301231602b456181208603333466d92d485e3228c7e293c685df05743d542af804a1a7406b85890323038496a4025804a03a604a84be804b4b540c880d71c6a31840748c07186e2fcc5a885e116e20d7c157845f25ae11bc235901518b600148d482ef171e05741438c290006009442988690ce64f5c03b92ed004e16d427d80f508b61294b35801d084e498c86f82b508810bbe6308b51068a02fc43482dd80e60e7c6e242af81d20d7c0c880d71c6a31846038c3717e62d442f08b71055e49b480a8c431b0a1b046038b8f03eb07d403b42af8322035c71a8c6101d2301c5b88bf316a2010461b85e113ae24fc16e82af171d0b761af8345017e042c2cc80e313b2350451e8e3f00e50abe074835f0322035c71a8c61180e30dc5f98b510bc22dc40ae8c2913a6164480a89db1886313403b8c830cc903a60c88c0701ae30dc5f98b510bc216b45b88b2d152e2b945ee80e9012a31849e38e3525aa0c4c1578c431b0a4b5c136809e855f035c5b8834b186e06946038bf3008217843a7826d127e080c08780e3017e2e3c1ac946d004d03a65a88bdd17e6)) (q (ReplayFast.packedGroup 6 0x1c400086450026054c4c281990672329c0ea87130e9e1952332c8bf1815195e6808e3f11460e7c03880010c8a004c0a989851e525264a4789ab28265082322cd01199a21bc0128c290a2a08ec2ced26d27f24f1a28ac5fd0be2182c60386392941054e00080711a020e7c4378153004a30a4a2288a3047646342fe8c0682a70004680839f002614543fa859d102a054a2cec7f500262614680886f06be28cc2ce864f117e2d8c32290db0bd62d0c833959e8c8b004c97c459d8026054e0a988768a2b004c0008d01199a0e7c1798515202a30c461184731982311c9aa85eb275514560098001130a340417983810a2a1d3c467884f1eda0ca42ce950f0bd64bea2cec0010b7e21bc1798381022220741d7c5eb261104464c2839f05f60004680886f1a7a3af42ce85eb2c6e57ea000c0711a020004b08802510c6004caa981110e9e0ebc28acbd7186234f461143af800234041cf80712c220094aa981110e9e205443b801310c6054a088c9851a020442000c9851a020004088c84d10a6228c1948af3194e1dfc7d74001822201c4680839f0e9e1d5c40a80250a1621dc00980012022054e78d88611e8d0006038850b10de1d5c01280131a020e7c088874f102a21dcae5858915e614542a58955130a0bcc1c0885122ee0ca44bf80ff19760bec0a98f1b075e247c481897912660002088c071130a0e7c43782f30702031401288630026234c700884d06520ddc3a7875505f61914088959f191222fc812411180e203140128985073e380419482fb015a340432b887b0c5e044232bc071018a009400988d3109a1d3c322865590c24cec41c864f985a22fc6234645930a0e7c03880c5004a380419482fb015a004c4318d0110de21dc31795cb02233a646bb40c586ea3ce2038c0711a7204440628617950a3d12308c5fd0ad10ce6179833916aa0cbc5984111818a01c44c2839f0c2204445e788e70c2e30ac2ec82f90c8a2d8c3ae914714ae4d12322c345065a2d0c7c78b9c8bb307540f285d916c5185e308807102222f3c47380c511161d3c80a8fbd1db5044630887f500e204441f7c6f902910a065e6901517350446680839f115221dc3178af30a2a1dfc78f8cc10c221fd406280710a9625544c2800b0eda185c5e88c1d14fe239c3d0828905020bfc1f780ad173e16a40888cbc8c2f34044548af300161db41cf88770a2a3c7c6608611018a01c42a590e10c2e29dc5e6891f1206239c4bc89330c8a07540f285d916c119162c48955130a0e7c17c82ff00020cbc1a28b9b228e2d8230bcd0111522bcc433800a8c234534906839f10de222c8d48d0119823c6c4188c1f10ce3112062c15d018916e64539360876b229c0a4c88b1062483c96a8c39202a2f4a062c071111634041cf883117fa307c5e9918d115230b47bc82db25a901c64558071018a1be40a483b51de5168642985a50ac30ca478743b5818a10641da86f9130a0bcc1c088312a750ed603888ab07023dd43ae8684829310644c28d01073e16248c18dab231a05744c28d01073e21bc4958c1b28ee27aa062cd01160e21bc062858902ba20c48fa40c59a022c1c4c280c5073e0bec056862f111620c47bc8e9917f903160388d01160e10641798329067e03140a48b5d1dd62d943028e74829334045838071018a0d04195832910de1d740a494771aca35349d14149966a2cf45a296111066403a062c341065610644c28d01073e21bc2c49183018a052459a94a316862394a224149a8ee04de0ae95ca818b0cfc20c82f31dd62d945b1860b0ad101c66808b0712aa0f7c6ac8149191614549ea88ab05021064445854b130a0e7c17983b50042028448f891b1b96258c4bc89311292158409b8a3b00e20be4194833f068203143159183106616843088e711dd646bc5af45a18b424dbc76d8f7b167e182cb0845a195123ce40ae8c1c80e3072403881ea826f30046d587a680e32c1c0a483df115648348288f95217e267c03887d7198a04dc30b8d9e8ac334046458b070a2a25541ef8d59029222ac140854b073e26149ea83b5015a18bc4459274876b0bec17f833f0682008c0e487a7123e28ec1da454b9a020114592854b15fa15645969265002634f4588455980de01b40358053009e01442ac454b8a962c140228b25130a15842d08ca703aa176457681e5162a40542dc8af48bb300a43ae837505d218143008f428b7301bc036806b00a6013c02888391f7515862b080ad008a2c942a58b051a022c842dc8af50bb218f645f88a70b9d17662a58b05008a2c94680839f10ee18bc74c883b1611173e5968013162115862a58b05008a2c94037806d00d6014c0278051130a34041cf82fb0b422c842dc8af5065e2ba448285608b730e7c5428b11117e330478d8b0d10ce2c722d0c06f00da01ac029804f00a23eec2d085b390622cb22d0c90527f22ba41a28aec8b3302b417f81d529a5152e2a58579808a2c922a5cd010a9638fc66682f32b5a159c58888bf1b9a230c454847315d22bf4596837722de2c047548b150e9e47022b3c06f00da01ac029804f00a2004c2b0cb2d0ab320c47dd454b8b1218e4586804502ba2c9229ec2690415148e03d91a71f510c06431830125a9140e23c92090b4d0c0643180250602599c0ae430190c60c0401284fd90ce2992180c863286e140c28584fd004a) (ReplayFast.packedGroup 6 0x2e3c182c43d29610c066308bf3186e009462182990fda316a14cc37511ce0ba43ae82991d76097c0e693248477301c2df8c37004a06441808b8f04760dbc4f889ef13b234047f1860f060a318471a88770722057494b833b18510c16012817d25ae0bbc2c88c0686033f8c5ee8bf3180e30dc012860f060227c4456817d28a508ee5f985bf25aa3f8c5a88b8f0322301c61b8025189a05743d59303012a1d741978391047628f44ec8ea9060a506c621432f804a2e3c1b794e9252e310a180cb5117e6301c61b815d0f5653bc04a930283b316fc0ec9289175621bc71a8c0706021d5ca248b51017e0cbc2678c2921f6462c0ea89d90e2628f43bf92f283b321bc71a8c07060216fc61b82f30eae0d8c7bc8d6516a202fc2c994ef13b2405451e800510d20762180c301114651143ab8e5f10990c06437859c84f31a5400e407180e24abc0228d0104f221bc0388301118e0bcc1c0886104dd0c060388279008a0804680839f2572315c46c88630d262184628878310f618bc8a785e70b6a578c2d184c10a861d22173c16b0a8e1bca13cc0451a020c04579877f05ce0e7c43b862f0402218c0388985229e12fc46a832904f22e9c1978b4d037642c4211d6850d2d09e61ff831f130a4ae413c85e70ae214c2173c20100e2108c02282e7086634041cf830110ee218c0388045229e18bc1008985097f0bec056910b257110ce1a08b4d28de4ae2211c0712ab90fd646a86930bce3accaf185b51caa168a180c20110c601c466683010fca1f9c34b801d008a4ae49b3946f01ee2d3467785b7229e300c2df8dbe87a317cc71d42898fce1a5c3f2801d0e260a2438b43018602080403882e707a2381c95c43d184022354431807112aa33341eb83ff0816103444f93d5003a098c296857507a24ae4a3796170b7e179c2f7955d117a2fbc1fa91f918050fae56e8a8f18dd0f4661288bd17990b9e038936684f3235413c8697268e1b3c36a86dd0b4a1584b42427991aa2284a3a82790aea0b9c219919d0de50c0603888612ab50a2646a81b3148e218c408880f088e1bcc37a859b2c490806038955900e20c0445d83eb07a20a241948d01073e01c443183010cca18cc43d88bb10de4cf48f988a305e60e043c787910846508c10084490886058c14d83d484030ca417982e905ce2db4100832d039a0c7c5d3442380e2218c180866523e6228c29687e507ea0f5c25f43f580e22a3c56e854b12aa4f546ac8267025a24921e8c2891a020e7c038886306021994319887b0efe108c45d8c3f151e2b74437933d23e6228c2a5895510c231443c783f50a5a13441eb93d51ab2099c096813107a113463f284bf91421a8495c43f58e2e1c4c3a984d116da4d1c1968345003a2e9c7628b4c851301c418088bb05120fae4308c50851334041cf807110c60c04332863310f61e3c4c28ca7051222ec5478add0a9625644aa868518063f3c48c83f5174e12fc33d867718da0fac13393d4897f18746d184ed097d0fd6680839f00e2218c18086650c6621ec3c78985194e0a2445d8a8f0a961a146018fcf1232266417d80bf169a372c05c81d50efe108c61f8add10de4cf420c91f31146222c4ac895506260ffc34486730c3a368c30f84ef070a04c463d900707ea07145b682a30ea60ba43388f2d280e552a344c35d07fe35e445087e526e11a164c2839f05f601c443183010cca22ec4ac92b926ce1a1482180bb0ce63edc5a6468590de01c4180933d130a329c0ea8d01073e218c332863310f6108c45d8c3f23e64d9c1ff92b90b121e3c14482fb151e2b74451854b141e25644aa8919123624c4342877109de0e2c12c90b503ae03fc5b687530ce20d2402546858c46187409886730cee228463687c50ef119c63a982e906b6097a332cc251176306a211c86300e2108c2ecc0451849108e37c8d01073e108c3198598884701c4aac430190c601c4680839f10ee01147af407180e20004680839f0b32054c45180710026108c1808985073e21bc31786852bf6176428a863320711766000830100e2004c569866508462614338820d120a4fe41898339194e2adc2ec863316c119c6437807100260c041cf89850846054c451862f0d0a57ec3388e6d1aed1a162f58e990ac22142338c001130a0bcc458466590c201c228acc1b117e308a0a9c0710002340428a8af280e3108c180800100e234041cf886f188600940a9866515e608ec3c98c5b0eba59a2332c025114621343ae8761235216861028f7888470c0400080711a020e7c21185a1188600946148c070c72463443d88a30f26316c32bc75d0c8b53d442a45a186020004680839f10de1682211c301000201c46808ccd073e21bc21185a18026572c2ccc87b0a2b218400544238b7e30a460385150c7230dc7df859116a2183496b4301800201c44318c4306022614694839f02ba054c2d18e1d0b41054e00080711886340443785fd02a6316c8d4936082a716246bf864500490006038886f0002054c43180250b322a2460c815d0bfa219c2118645acce527a2ccc07102a6218c012830100022614680839f10de21ec71f877f02ba228c3ab88630bfa18042cc93b3278e16a41748199890e45fa0a9c19902a620820ccc39f00e20004322801302a621bc0cc95cb0c6617acaa246558cca304a0ccc6571a020e7c43d877f1c7e)))) (q (q (q (ReplayFast.packedGroup 6 0x3ed42098e2d18d2153c07081892aa61aaa15dc0e9164201ac036805100de013c0298fbb0e6604dc4de8b0105762c2417893ed0b922c42178c01310662cb215dc06b00da0144037804f00a63eec0748b210e6625b41968af5011e04dc0a08223009a0bc2047c06b00da0144037804f00a63eec0748b210e6604dc0a089bd12822c04179808f15d20aec58283510bc22c441f2c0130b650d4686189b128110aee05f85db1b0105064de8941011a023c2df94090bf217ac5748b05068a545a09bc0e9164218f443781370bea1804306860702822c24582815d15d2572ca7289f0826f03a4590863d026e2c543aa806b00da0144037804f00a63eec39982bb03aa0d4450d8a2312da24341968af514f20ca41af8afd0752522a1a8cb210122024c516880a857703a4590863d026e2c543aa806b00da0144037804f00a63eec399809101260aec4b5896d00e2286c57c880910d2060215dcfeb0652214a09bc06b00da0144037804f00a63eec3998091012607943c98d1921d6202a074c13715fa239c035806d00a201bc02780531f76023c15d8af106a20f94580873901d2430ca04845f1f8a04a45748b0502ba02fc5868d81120e462a074c06b00da0144037804f00a63eec09b8afd05762bc41f28b010e7226ec4e1807112e62be41968af506be40541fb831f28060824074432d80d601b4028806f009e014c7dd8091011a0cb491a43e58eb6497ca9a8d7686a301ac036805100de013c0298fbb0b7e4c8418042bb80d601b4028806f009e014c7dd82bb060320e457a42bb826e2bf4035806d00a201bc02780531f760aec1ff85b2857701ac036805100de013c0298fbb202a0dac11190df1a220abc772800d08550abe41b8b08826f01ac036805100de013c0298fbb044602440478419046604dc57882af06520d2c1998ae915ea52d4580804d0e720d44582815d161a0aec8c68a3d148626f4486842107ae3b9411742bb86662bd41a58ae90652088c1c8839914522be400b8407165a20cc5848523039a01ea157c13715e208cc11182af29164fac1c8839907ae2be400b8af507ca2194596401794521b6c86f8d11039a087c976936b05760e3c435815b002d0abe09b823300d601b4028806f009e014c7dd89a3134e27d415787250e722c0433581411d9a15645964141962221bc04780930b7e050430086cb10c6572a177c359231e354a157c9bd12da2504578806b00da0144037804f00a63eec048808d011e3fac11b81d50412083c57a835919560c3407180ad020a2ba4a5a80d900f62c04582822f9612170c9f64137846601ac036805100de013c0298fbb04460bcc19f83a92916268c4b6813728061cb48504137826e2c741d4833f0466522c4d189871dfe3e5a09bc3a9067e08cca4589a11a02268c4b6886f00d601b4028806f009e014c7dd822f0efe20bc3a78e61026e2c0439c8faf1fd504de317866b209e04da139c8cd007508be1d4833f045e08ce46188ab0b9d08be8cb948a837322d446585ce828316fc5888b2d1f0a4fcc33f8a89161103a60f28091011a08bc119833f068e0d143a28afd164a2ba48b78b0081ab2c442e985e10b922c1457496051611033e8c986c4804b01a48ce8d1e800b0014b1e80248133009400280e90c0e346c5c7400581d200940dc82af11ca001404c8b8f019e43ca04cc1b901d20abc472800511d20264012875711460bbc63080d516a251cc0ae814104e63eba06ac0e9055e23a45ee81b905de31841d48099114603545f942af83720094a2280e90eae397c15742ef8932009211dc8dd109d06e66218bf301d231343958f71183217c411d8c5b000a06e44288099180e2fcc012836f06f22e3c5a8862710b61e4c63042af8c8a009211dc0e9004a239432b41b998862fcc626872b0132057460380e911462374264409981d20bbc4748bdd11ba3184180800518b617f401282af19962e3c04c8a3b0372310a04cc02501d217f4157885306c62eac6658b8f05de23a45ee88dd18c20c0411d8a3d130e02640ea871301d200942fe82af10a60d8c18082051db50abe0748301055e0092177c0e9060217f4012884d055f1d5c2d0423b84761be42d080e88477310c11d8273000908ee30880e99ef23134219800510ce10cc62d8c37004a0abc84f876117e615943ab8c4301ba31843c991a90e4a00143b680e904462a5c5728b2d185257f426f84411456459c07c8a370fa61f44236846313de28644a988f505b21064956823a85b30a0c41582d912fa271449184f3025619ec31042af8866316c0748c37004a088c603815d0f560bbc1bc8c4d25121a6c6218727097e58f466e82af17e64b5c5ee85d30aca3aa46d482d52c6112fe2198c5b189a03a401282ef25121a6c621872706f2057460391a925de1322177cb51186e130417784be898303a401294f510a512fe25f843318b603a461b80250eae1d846218bf302ba22b461489f1147a2aec26f837519ba318225fcc37180e175c2198c5b01d200945c7836f1996346c29c815d10a21c9496b87ab114613242c88cdd199a27bc55d443381d230dc012809500520c04603843329de57945c74433804a1d742a2432f86f2036488190f718ce169cb27960286030094b3392d4847758b45a841d98eae48a2074d5b327b23f8c074804b004a08ec1ba8c0718c20c043ab81d91dee) (ReplayFast.packedGroup 6 0x31748a78bd918ba2f041cc8b6d187e3174628955f189231aca2b44c1a33a17ec7074303a572026608a81f303ee07bc179801301320c0c2608013114617c42a444cf98822fc45a78c052be2176c74444c1abd64a0c45593068607004c4518f790cbe216c04a8e21084617c44d683030ece222476a85770f79045608a84c1099354f462544c1822a0e764578095280a311a180d5c517c9045645784c1005200bc457819110b24aa4432807310c2218c45181cd03ee07bc0ea81c519560d648b18d350eb6045407d85eb2b9634ec1ce948f0602132450183990742337c5338bcd0baa2f1a1cec39d1a7504560c888630c0a0454ae58d3b06160e44264839d873a57c4ab844c9801631ac18040fb9956437c20680fa898320e425fcb9d1726232c4618ba5012a2ea225dcb9b173e2e745aa8da71729108e42788510bea1d9a1cec19110c6280c66f88a32b9634ec9548c3518824a4475491630eb62fc2180c2af11862d8c6158c2f28ae30b2157cbd317a22d64a2b8bd484f3235cb4240e98bee16d2046c8d90376108c39d40378d2209e201ac1ff0a0a1c5a019c8d9026e29f2017c02f15a100c645c8970805f00cc01a883715820234074883110722b9455680131fda2b24550803701ae511455c8aa50bc21ce4017884f0e9e2b641ce89b9140e218404b8722805f03a40468837158200dc06b8ab910722ab4a228aa50e7220c4572801315923fb455085e110c62b140178031006a0d641af8aa9156a080c49f8943199a26fc87e84bb157a117c4ba8fbc806f03a40468837158220c45728839155a3fb455080131592218c5628acd06022a9439682af06520d6455481e5214600dc4b58abd0bd6389a157c301154a1cb4074883115ca004c5648863158a20dc560808d19f2214455e85f50c622ae47548ccf055d0c06074883115ca004c5648863158a023441b8ac110722ab47f68035228e0d8c8138ad919f2257c55c8565157a18c474342af906e2b04074808d005e00d467c8851157a16fc7fb42499c420d6467c807683730d741ff8fa8821b1a8480d408d811a03a60228adc811f0d9c6ae875303fa0f0c52e408d811e02345668033006a218c4668013119e2b145708ac915b21c9c26f8a3d1412024e0a087228123153c8c884a6811b228c019802f011a2a940488aa910622b9443188cd0026233c4698ac515c22b2456c8ab50c661ccc19f94cb1cc102460488ae1119a023a048c091011e218c0098ac50c662b22048c08d154a20dc560883110722b945568013119e234c048835915922b6455a8aa11e76052c55c4091811a234c0098837158251a4026953710722ab2046c08d011f20c4572408d906e2b043ab9449154205f4570802f0062218cb4088cf11a62b145648ad9156a18cc0d294d515523af41a08a3d148227644a089f521fa041408692ad157a02b42df9023157101be62591f527c501b67b38b8080d7308c04a8c2480a7272c27940518f2630aa027c6471ed100a6035806d00a201bc02780531f760abc035806d00a201bc02780531f760114592808d15da00a41b183008053023c57e8045164a00a40468aed012201bc036806b00a6013c02880e91622024c67d80dd0bd64bbc39287570eba2ca4b158b0128062c84445879324ca245c76f8f06812703a4588808f15fa00a40228b25011a2bb4582815d161a18c40dc8b010ba6024c9f98b1513e227bc0be89d91a022ca48c5918d1d7a02b41c8824915e106e60228b25011a4bbc57640e9808a159c592409388de01ac036805100de013c0298fbb0e5600a404680930c62174c00f8ea8811f01ac036805100de013c0298fbb008a2c940468aed06ea15645969265002628cc4698b1128063c0c580872b19f22c1423786310ba63a148614029808a2c940468aed00522ca404a8b2103722bf41ba80e9165a22cc588808f161217c466e40e9805203a2119c7810c4d00a60228b25011a2bb4119863d15fa2c841ba875d00522c4445491c1165900a60228b25011a2bb41198afd0c7a2c840148499802650ca20ac41513e1111e2ba8f2f0dd910ce2ba801c87cb23641ca43518ebe15f47568697003610a417487e5003a06cc2238fcb0de50cb6565850285770d5415d42f191b20ffc819818a85771d64914422f81b237440fc926e83130f14958413786a61b4c34486970376040a046c08d0af103a642c8b2881ab18147db8e2d03125522046c08d1652156442c8b2c811b0234584808f80d601b4028806f009e014c41b8fba811b01ac036805100de013c0298fbb07ca01ac036805100de013c0298fbb0b662c440478af101d22c8431e806b00da0144037804f00a63eec399886f04460244049888b24ca18cc04680d527e627cc72e814110110236588888b24ca18cc09b896d011a03a4590863d00d601b4028806f009e014c7dd873301263ceca018793045e50ea046c08f15e201ac036805100de013c0298fbb01d22c843998091011a0ca41ac8237041e2bd2117c0e9028321840c040d59602013406a413781d22c8431e806b00da0144037804f00a63eec3998091012604da047c0e9164218f4035806d00a201bc02780531f761ccc0488093011e04de50d880903021f3c4308b2c811f088c09b804d160203a4590806b00da0144037804f00a63eec399896d137a0cb457a8141011e0aec582815d045e)) (q (ReplayFast.packedGroup 6 0x12345a08281119e308c60d88cd184e228c2f5961116c20124a64880d134e22e45f1448d91ee17e4b08804d01aa0382100c5c117ee12342428be308be0a043568005119e308c0098c1b119a309c4518c1f0e62396c4dd8d01040206843b7448d8b822fdc14086ad000a233c41e8c1f105e2d040a0848d17c63a3c3f4448d85021ab400288cf18461cc414086ad000a233c6118013183615944668c270752228c770877f0e2212343ab8b60905f307c14086ad000a233c61188cd184e377c5b082a10cfb218461045c185021ab400288cd184e233c61180131836228c53b863f0b82398451e8a3f1482276472e89f522fa24dca438b4111ee2f8c8fc8e110cfa15e460f8731230e245c3cd8626856b0c0c2b0400f91ca518c007422183fa1d5c1b7825b04be0ad452c8a29044120760d28e32866305f404a800f0796413a08bc17d012a045c007427d91ee09f2147c83100090a06408811185022f340098c1b103a02543a78c27109e230c194828f168206944158399022230247de8bf72b960d341ec8b9b22fa1e1c5bf411185022f3440e8095184e20ac1cc801318360a3c5a081a50e9e213c19488c31d9a16fc4308c21107a29dc41d8b9b288a1e1c5b08b7f22fa04445fb893f134227bc7478d8114c23f44adc8b2301760b4428281f30662190c2af8a4c9057222c760428f903a1d3c1478ecc903b20ac5a088210026306c1408bcd034a222c7608859184e0e64611886118421e0c4658181288a2d8416b834b103a53045d68b7e9057307c41c8b9b1fda0f2240ecc1b1196222c42c8ec1184e08044d094c8850320444308c1f103a2f8c408801318361064610967b17360a0465c88591846309c6f68bf7106e17ac60448299842306c611851503021d2c3c189fc903b204406b87551812407440bc83b1735205667c83c890231ab4002477d90763022109c53112d2084a13ac275233e1df2407d04320aa52fa3fcd0e7037a38ac476410f834a0d2c1018841021d1fc6133826301bd1fa63aa91748fc70dd45194787919e59da23bcb410cea2d0a125c783117e1b8a0c4c4510a0e2abc23b4187812a0d640c488df030e092c3c347d791be3e223e7ce991ff243323e4c8611cba553a246c5e109191f161ac81ff220d1f0e2fe88e51a691f0607a80268f7b01f497691248f6f149485580e68f6b3a6480580ad27ce43323d5c68f112e22642aa47a58c0a0dc409046e986e2353424084d70dd11e8e3e7885900091e8630085bf181630248078bcb17c2232c4fe8a1d0eb11e5e50e89fc8ef353c43008095220a392a3b8c6ab2bc1045e06e8095022e203408d80488ed313e45d246618346067406f436d81b21984443836c8eb31594b3a42458d4209123a4c0672955139e0f7933086db0db4273473f80fa169239dd2e700264aa2378cd4718251b8e2b2950913f91b8659f8bcb1b8e2f8236ec6dd16b1046e08d880c8dbf1b7c39f8ab28dbf2dac3968c46887b377c1ba8a9500963ca421e909a8dbb2f1c3a58bd68dab2d4c5bc874b1711093624285290a42093480646d392620df2367c0d906ae17b442146c18ea61af61aa92288d535764959468f8816264a345c5e71c891a163a8900c8ccb06742bc44778a0e11da32fcf450009195e00588728a6f03cc8c289f688a71f4ca5d434991ae0ffc45043318f221e3c0f942bf986630548f4867510c630920a3c4850ce630cc62e85e90692255c2da8acb0b4e16dc91787510eb219b42508c25118a14a49b586790e2e317c0fb8865171643045e082bf01e60cc45b6942b174d014e4ac8d012b96394443988770c3e18743cd8799028e114c29b805500a5191e145803a874f0e9caab46458a8e07ca31ec83300090b6628281f2805f0df40588548805300bc01482d887d700a41f5426b805200bc135409f805200bc04f4627805200bc53141c7805e00a40e34621805e00a493e40df805200bc06f45e3805e00a463c45d5805200bc8024495805e00a424a45cf805e00a472945b3805e00a46b0459d805e24022cdc02f1f0115ee01488fa8af300bc0148a908aef00a40178fd88ad700a401785e280eb00a40178074898b00bc01484c484b300bc0148258816f00a401780b682e300bc01481708acf00bc014856a8ac300bc48a4559805e342a0d3c02f034d1196017802908c9152e017905a800f00bc0034549805e23f22a3c02f18f51516017802918d914c60178029124d1416014802f1245140e017802912391346014890287eb00a448f4055805201521bec02912350c0e014891883e700a46e541b78052360a0c7c02f0052368a0b0cbcf0f2e2f2a08ad3db188a1cc45f5409983e607dc0f780191146045404c83030a06365c463886102c229a40db83f506fa486c282818e86fb1a4c1be43f5822a0c0c04c85031b2e231c0f781f31146006443081f702c229a40db86931c0e0b141bec6e10afa129c2da41b7810e1f942ba938c82c30c0c08a80990a06365c34988c7114607cc0e681f703de07541fa85310af615d4034854509a21bc40db816302c20df2268cd9710ca218c2f3804509a1151673492c7003a150e3f38e068a63578c90d85058bde1da2162c823058a0baa1fac0990a06231c6cb81150606219434988a303e607340fb81ef07ea1f04880857b0812578c37985f3037a4fd4734837c8a07216404c92ae89a3) (ReplayFast.packedGroup 6 0x27e60f8031183a02546138811119e08040098c1b00d62d8453b8bcd11860ef43ad8be3070201ccb3d8b9b1a6a126c5a08837181217ac5fb95cb08de343c680809e85b30b4416c449b979a0e04039806b077a1d6c0268be31022004c60d8095184e230c0188c1d119e04ec7108bf72b9630242378ec91a1d0e06408838110550ef660f8811119e458c3124305a2823de2093c793024e16e2165c83500090ade3c982d7233108060358b61006230743968c1e83e322a49f8416b80064c2a035c2b7183e07c4035816b2a7101ae60f82b7183601ac5f1828f119a1e2ca4a83bc80d701ac60f41f1983e1d845f1820100d6306a0b5c5f1079101ae0b582b7107a00c460e81f117ee01ac5e688cb293a0b2a0b5c2b7012a20f403581f117ee05ac1118031183a29dc20c837519ba46ec42f885b0e4a1d840398c211502307c5f18dbb0f0220dc4fd8d291812283450c85f10ee6324c60d850904ce098c2b286410af6201215bcc1f03e205ac14095ca83e3307c0f88c1b0503004c14741f1983e0a3c0f88b410fbe1d746118031183a307c3928379060a5504451816b0c5e23346138793050220dc4fe8c09143627fc805428183e22d043ef875d028107c660f81f110420d8c40a41f189360a040f88b7f06de0c142f080ff29e2012c60f83c9006230741b78305183e1caca78816b0c5e03747b9900b1d3243346138c2308be036c2b28793106239fc15b8005140628d44e08880893707c45bf94f101fe05ac317881718120f8e3e7900a8623233414741f1983e0f2414086b102d618bc06e85eb2016309c22f8c1f03e2308c47388cf000a238c9ac41f1806230743c988311cfe001464188d3147e28ec5e6416b806207c45fb8311196a0f8c60f816b183608141e4416b983e07c45fb831102d62f341ba881482d707c45fb83112a822d0465a8be30bc2126c60f83e3184605ac5bf803106824ab40d289f112820f24aa08cb50bd633e490f87b506c61eda24dc311109e0d8c41043e383e22fdc188875d228e3ef41dec77d17350c460b58b7f03e22fdc4518311012a1d7447388cf11ca309c5e6800518360ea45838a41148627d448687df1682069479a95ef06c6238c67d85bf1ec21b12188c31107c6309a188cc1f184600c460e879302d62dfc0f88bf71062001400988d318362f343f98a3f1cba0c445f192590c490c466118831000a004c60d8ecb0cf90c1641e8be31d1e446a128c5eb20162b2c336416b83e22fdc0188c1d06de53c45f1830511461ecc06e8f730aa633ec6138c231836307c418800511a62f341de92ad168204ec15280d909a60944292866d02d60c421dec79320f90c160f88bf706de33e43d941f18402306c0f88b4109363c2c5f185d3077a309c0188c1d0f6617e4a3883051845126e60f849b184614fe467828e89370ef46138201183607c45a08031183a1e4c60f916d296e2f8a1dec3bd07c7233440843bd83e22d04a5b8be3107a01ac1008c1b0062307489b8c1f093630220f8cc1f051e07c4177c859184d07c60f88b7f05de2f8c68d85f50f650bbe0f88b7f05de587c61142ef806230740f88b7f05de0c163c98da9183d0bbe2df85db1a362f8a0f8c1f10bae0a0660d8201802620420f8c0bf0062307441e820117c63f7c4ed8c8305022f340f88c2700d636ec165c85b184107c64ec8a3d006230740f883a90eba45cc61142818062307405f820117c63f7c4ed8c8327f2308c6dd8c21183e218414742018ec2080461386cd0402309c17980ff0f16302441d8b9b292a233446e8f61114654b2100c761017e164c0f8c9df13b2263451e81f127f22f3458383a9000a38147368b9a83e321bc0188c1d18461e4c43988a31a121cea02cc36b1e761d5ca24804b060900c61408031179a234c408403180b22dfc0188359104100c60188be30eaa386c3d9403180b22dfca6a82810d5a00144678c23183e1cc40098c1b00b22dfc0f887a5168217840d28b6100820d2c390862f04022114423900300622e6c1e487a5077a1f02018c34b00820b5c398820f006208da100c05916fe07c43d28b4116c2010414086ad000a233c6118c1f0e62004c60d88cd184e08045cd820f244e35b2100c2ef03aa00c48f641f185021ab400288cf18461064466805916fe12bc08e8b6105ae228c61380132b96306c3a582cb0cf904760f881fd0a720884025811d19b1016614086ad000a233461388cf1846004c45180591682170460485f90d362d84100876f023628fc5f18e5d10c220a2100c6bf05021ab400288cf184601645a085c1181217e434d8b6105ae08045cd832b119a309c1d480131836228c53b8bf72b9639846a4869f0f6228f451f8a41148607540eb81e1015a030405c83e107c6276472e89f5121a11942a584250d86065c29f89670efe211c38946bf85021ab400288cf184601645a085c1181217e434d8b6105ae08045cd832b119a309c0098c1b11461afc3d883d91d811afe1d486bf2cc61dba2e0c201102d01661008b9b0efa1ab4002801318360a044668c2704022e6c8be8bf706560ea44678c23114617ac2e089f50ede28f44c38db900b202b40ea85a520e618bc9568be28edf004c430876e8b830cac1d48a41131621dc65b8db884031ab4002801318360a044668c2708320804604848d168217048be8bf68b83106435680050026))) (q (q (ReplayFast.packedGroup 6 0x2b4af94159859e024c0ac83ad00b611e42a943c988ee2cfa1d6c40302b2024c43193331536180439282ad80620b3c24d81610302154c3c1883728ba302a0acc06d077a024c9748f6111a62194039815314320e7c4458031059e126c20c82ad00163e0c5798a3d147e362c50883ad02c2050464990a7191e099c28a861b1a1205642a98725107213121d6c093059e31dc10642ad8126539c04992e91ec201b401882cd06be0ab2166c3bd01262194039839f059e126c0b08f1b146e243c51f8a110f0605043f1851502a62864445841923821c942a98ee310723cdc16684c50c363562167c86105650ab61e4931481274ba47b08861012507ae26b85aa812709749748f61119e024c0b0c6f11861024e974803103d61854049851502c21ccc2a94161812614540b092e909361e0c12e8f61119e06041de8df7279a28620f5c49b012614540b083bd0f06394451f8e5d007a154a049c553106e4ba47b0886103d64ba40188c0b0cee19ec12e8f61119e304c53980931f06154c0b083bd0302126c3c18f07147a28fc4c38e5d14223b2c79b8be109d252dc59f82cf00da07f415642cf834a0d0435991130af10ab63ab836f0a72434411084d50e2907ae12e92e91ec2233c60980931f061d5c0ea81e909361e0c9748f6101263e0c3ab81d503d2126c12e88cf030200c460586770cf621bcafd8c130aa605841de887314e6088c51f8a431cba28444868f370eea072476584e904fe2f840f594b712ba258c59f850507ea069416782ad075a10820f4c1250e25024e2a9822325d200c412e8f61119e05841de886f03d214d403687930e4e28ec1d48a3d147e18b46c58a091cba39fc68c91dd03be20dc605867b0a6226dc22788390aa6084c049444f889e127438e8a2a83d3154c974803104ba3d844678161077a07a40ea85090ac219d480b8c308ac3302c2208c128a130e646b641e98aa620dc17985530df2088c974803104ba3d844678161077a21bc6058c130cf619dc18787930e4e110451f8e5d1422114c298896107924c54514933102ce14240f481c910c23d5a284c86f04f621941e943c99072154a159cf75000909766bb82b322c601b497482b322c63d8443280730062158442683c91f1e3bac189851502c20ef40a9893f04ba302c41b855284bb18042df84810cf619dc284900f17c20f6c020825c8ac30acc8b183bd02ba3d840188e3d10ca4e6c51e89d9130e3db4a8784811ece52945fa43c98ac2218c4e383c88ac33d846b683c9228e4c5401882b302c20f64427832906f25514284c4810f7e2cfa1e4c2b3079214548a28d7687933de42a988630a120acc2b09163079115860b0886f0a6a0a840364553985a1204607451596c612045af4509893614242408f7710c2126a284d5c710c2001224dcc2f1822120633f8675000a218c01842b38566100e947800485674bec0b083bd10de218c01886750c6619ec33b886500e6100c3ad875d0e9e21846078be116be01346068657056615cc8b68a3d14862fd44a0890d027620e459f85e108b30104adc825d84ba043a201c16125f621940398863006218cc33a8725077a1bc42018be10aca050424087931f061d5c22c4481a3ee57a222cc07311161c945af8861012e1864608440380e6222c39287550ec230345af879310c2025c58943bd877a05844618c0b106e54f21dec3bd080622340024403877a218c43080310806302c32a8c0f27f22d7c22c875b0e9e2f847c182b31b4e2fd423cc8390419116680e8d7688070ef443180310cea40e21e4c83926290c7e4ca835f203a525413b831f06421d1c37243bd808a0afa1d5c403280d0e8ea5e89fd16b50e062528ee6861f305c6068c131eee137c84642ef9cfe303a12ec93b0a61096e3e38f370eea3f1c401862102ed089e0238361044e01a457d847904b60864075845884b7096c14a825c844f12042b684e084031764018c81100620bba04fc9950ece3db2035c34b1c320174874907907560c0c158856080632044430803080bb537443a4031813e308c0188c1d0f26204400985150402306c0358b61184206041c08b7f044e2f3416b8df71dc6286c50c83911b1625046809203239e36b41b8835903aa03e45a08b9b061e3024056805c844f0e045bf809f030230846118031183a1e4c40880130a2a21bc1008c1b00d62d8453b93330b7e0e8c5fb95cb1b5a36dc05b8a3d147e29045f18d8b128239744fa860d239e4e3c5a082270452066a1d1c81107022dfc432807326660dac4698031183a308404f818118461e4c00985150402306c0358b61107a29dc7c48e8f19f22d042b2882900823024770943b143628641d183a10c86362c4de8a0f03e61bfc58b8773138a265a1c0c09f1842308c0188c1d0f2620440098515111601ac5b090a7190628fc5798ec0813f01ac5b0809f16fe0e045e6833f013e2dfc04a8c2704022044445806b077a2d821c0c09f16fe01ac5b0838116820d1404a8c271022080444583bd806230744308ec118422adc6638ee88703204486d8031183a45bc5f18811120a2fdc2378013012a572c0358b61013e2dfc0f2820118364ea4604409f9022233c60f809f168238841e4409f983e0f24408809f15361d6c5f18031183a02546138201002600344308bf72b9657d423786ff1406320c66f8a3f1fbe21ec05683912681) (ReplayFast.packedGroup 6 0x44bc031966c85ab2e045c48b3316f22dec5c1863111b63aa2119c01f10b20ef203cc01f00f208cc166c0131252001211dd013000908ce20088dd093234d208fc3bd003d01e61d982d5003e047c00980950466483c0098419059a01e41598013000a22d4039839307be05f477a8831168e2d9c6d58d311f2901e617982cd0026237432d85fd062a168c80191770b4a059c03c838884670b541d980730726004c002801f023e237404a83c90466576c102865b0bfa1c9442d85a310a2169422f8329015a3dec17d8989190620cc8498c108467004c00280730726106416688dd0d6208cc5fd94a3130a26844ad8b65075a4d92119c2cd0026001442d883125aa2fa45a38bfd188a08ec11943f5802618f21e4c01f00260ef604a920e8767217c00f43ad86c621444198d92847702543928d7d06c608ea16ac2d5064a0b6c200432580263de218fc0131db50c6627784e904c6191218ac8dd2bb6196c2fe88890e12168a16ac013059f34e400242cdacae004c31b411f8c0e007c20091b50026047c00242ad8766511a14bc601223505a62f5935106b249ec3e0847f27bd007e00f924e818b1d5438295cf018a191a084c60d22e9007e6259291052e0ab40b4801f002630d4431803111ee40745a78bdb2ad20b349418e1b0bea0ca492e8359171a2034ae58c050bae38dc87e80bf0ce6277c4a386f702110b360b4901d17b6007c14b88f7169e0ab40098c3510c6233c9288ea70f0e572c60287a91c6e2e3214bc8611896007c14b8c4b02d2214c166836325210b360b4884d11a63b340c08c4b055a4bf46a99290855b228c0b4801f1896213414bc5f51bd505a66259291003e1d6c3b0875502d2234c1af8995084609fe447886107fe234c009831e82d3312c0b48dea8407073410f416990c2080c423801f0eb61cec5ed8c4b0eaa310462c876116de1c940098c3518a61fac0b4803d1436288c6c5890d0e020754514830d07223e947688b4e8407007c3ad87610eaa4a0c2fa8d3510c205a639d818125f9007e00f928282170104101401f803e05a43f38a350fca00744678013113a042c3ae874f25263fb407b8c9d1a221502085c01f0216312c4678bf110c6004c13f4169803e042c62588cf17e2218c009816904ff3ef4426884f2b9630142df85f9169e55a413f8b6f1cda4a4213fc32900823f0c05f934e82d3007c0858865119e004c43187250eba1d3c13f889f02d2103c7f682972b96150426781d504910a5e67c8319193909fe00f875d0e9e1c94085886500e62f6c4678013114228d49498c4116de3fb40bf8b8d0a824d247b18cf9046a2624063c45f018d05fe7f683591a2233e481b95f882d3312c34792908217312c00f88cf1f8a042c2f58fbd02524794aa987b707c5042e00f810b202a4a42085c8630026572c5f8801f119e4fe45b787391f8a133c2a081d504924a4200fcbf1002630d4431801f169e042c2f08c41189605a4469928310c21fac0bf95cb1b5230120bfccf91f7a0dd43b3416990c6004c00f810b0e762f6c62c8bf118821cf461a8b4f0bc23be401881411b3a200450c8a21141e27d43ac88612ac1007e00f8bdb11a63f14941401f98b22fc40098c3510c62a4c4658c4b02fe572c60285d3003e05a462096211b520b54666879513de189a00fcc4b17e2004c61a8c5910c605fc6028837182e572c77c827f17e2174c39888cb18825884af88da905aa276c3ca8e5d027a007a13fc419002609fa0bfcc4b1bd6312c4308bf118b21cc420c80131df205fc13fc48d252105fe6298181002630d462c88cb10c600c45498c410fd6200450d8a191442362c50789f52ac2324c980870108be09fc805862f02fe19cc51a86c7054619820bfc6051f6a4a420b4d2830832004c2469292821705a45b78013169e042c5ed95690696004c61a8bf10bc231643a58ef910c6312c39088370c5e572c60b87b52016250c22f9382821705a40858b8d15364ccc6258837182e13d4948410b91a6004c61a8bf1169e17840b48b6f0082312c41b8c1702163bc467c410b96de0d144698013186a218c01895cb180a43f405f929113be3f0c1ff835f128e065c0858449088a038c14b9269064905a63ab928328922d3c0b48c050026218cae587e317b630d401894d5171a43f44ef8ccd131a27bc52a8e6d10ca2ea403983931c0905a6941875719f60d8c949416182c22d4c5898b7682c301c450c83a32935056662e8c5118ae31243e38e48812701a49318169061501b60ac963f02fe0eb40b08159059e126c04983bd10c621943f180311c7a3d9403985151ca228f44c382ad00da0e7c83382cd06ee0f22156c09311a6218c0bf83ad19ea1c943aa82ac82ff0b3c24d83ad02c21e0c0c0815901260ef443787b9251e001443188d3006238f43338f651f06394451e8a3f1b162764508877309c605fc1b58d2f19ea16fc3928591231650ec380845f015a155c0ea852b261905fe04983ad251e00144328073059e126c0b087830302218c0ac83bd1c7a394451f8a110eea098c13380310ee6186c27484ed146e243c51e89871eca10640368d5902fe01d418a850513223f3c0f943ad82b20eb4445963e875b024ca738159000a218c7b28093077a0b3c24d93f90a2a154c71e803110de3e0c32b872d147a362c4ec8ee928ae01b40ea836b19662a7c186875b0b7e)) (q (ReplayFast.packedGroup 6 0x4344a8a8b4717d2009c70c81a5069601040718414831b027c00288310b124b54001815d183e19e431f805317a63dd41ac88a910de30e40c68d531aca386c2df8b47067638620c6c3590b121c943ad8be901c2174c23781f480a720c42c493212a6a0d7c80a88e727f216fc392875b18722d9c5f48f7508de014c7f68e890d922e1202cca3d146e29044ec895313ea164c30f8e191a26028406140538e8a3a92001c2b325aa027c00288a90b1218fc029835902ba00c433c800325de58bca2280590239000e0ae835910de0184001804d1aa634d43b388f1086e0a1c03b81ff0e161c341f8814586b21f0497688690702109c35590df0b6a116c13a405380a629044fa8a3d13b2362c0a292d5013e001445485890c7e057401884730cf2384c0d4800506ca3594392883116ce2e147c98c390f263892029c14525aa027c00288a910de18fc43b80531fda23c48d892f680a7027c00288a90c7e21bc2c4887700a600ec32b886925ed014e2c4815d0062027c00288a900a6078c5f64145a5aa027c00288a90c7e0d8c9778145031a54640f1c09f000a16240ae80310cf222a431f920f036b384c11f89f0831b21bc2c48005071a17e40ae81e30d364a820a2c0050b1229044fa8145071a0574a8c847b1c25051652089f5147a2764002858902ba00c423981b50cf243f47098b78826b02840a2813482d72e547548b9e829b2dcc75e8b92813f07b4002818d013e05340b5858903da00ec918886f235230c4146944483db07b45c0809f02d605342c4886f10c600c471e83890fc648c428e8bcf168632242c0869f0b7e541c5ce438983da2e040a6809f0eaa05ac6188b63185a218461793bd054240745e741ed83da4ef2146c38911e107b604f814d28d21d540b58c3110de0eb40f68389074907b62c4814d013e0d6479d806d0eaa354c2df816b075a51a45a186f9186212bc53d8863153600c471e8bcf0a12463451e8a3f146e290c4ec8953121a1644abe861d0c3e114428380ad0142051423a830d283626bc4da81d516c6252402a82d706961e6c8ef828d084a05cc1c18134813f05ac618814d0b1230ac1e487250ec22d8ca3281ed274e2e7404f8bcf0a120b5c6d7886115bd027e1ac88d319e20fe404f842a83db16240ae8c2b185a38f4a3281ed27410f26615858902ba30b4a3293a10b1238f40a681ed1aa620dc6c741ed82d630c43c9814d17024be40f68a3d10f60a661cf8d6c83db17d45c08d8b1e7a541c5b1416b8b1205740a692fb0bea1d6c766886f24be05ac4718b631c360d645c0836519122d0c92e93c7179e21342c480311c7a192c51e89d9130e165c27f845f03aa079487f8c2b10361c620b5c14d0eb64bec2fa8ecd031a00120a6c14d03da10841de414d8b12100c14c8c31029a2e040f685890c72453461b93330c1e21841e4816b27790f266c38cd722950a660f6814d17021624ade8be500b6239c54f93f9185631c4a26860f02ba30b471e8e891b52075428c82492b9105361de81ed07922d0c05f85892b7a218c018918b0532277c80a898d173a05346b643c9968602fc17985892b7a30c41de8863079200c471e918b13be27644c68a3d1ada30c4437839f10f6419c3c98b630a3a30aa201c15d00610a660258b4317ca0a6486241ed8b1221bc5e781ed1702100c5a195bd1912106c9e3815d0b12454c018441b86820ea42c488631c7a3342201c58903da100c618841b25f6233c2fc947101c24ef220dc58910de0014ae385f9106a2e7447180e083db07b42c4815d185a00c420d8c31077a1e1c9d041ed979e16240ae8c2d006238f420d828f17ca30ac97c8c310e5616246388a7b119e537c5b18e21168656f48a58041069636a44ed8c810f3a1e7c4df805503d9100e5e78b81080630ac51d8a3d1b16113a201c40325f612349de444f97ca30ac7378c2c88371fd4437873b0c722f942c4841b185631c4814441b88061fd48a68c370c722f942c4811d16c64bec3fa886f0e7654448228a3d10ca5002201c7f510de1cec8a68c370b122d0cade841b16c6100c6164421a1b64bea1c4d14d186e1f8c210838907911086469875501ae4074aa2416b8b1256f45a1886f0fea05ac5b1851d08360ef68a68004875b21bc4518cbd14a105ae5a18be50082088c2c495bd0fea30b40ae8e3d183605ac5e7835f077a228c9338851197a21841ff84f5185e2e0464483ad0f060d147e18a3d032e425443d43bd8b122f948a68c37077a0f220b5c58902ba306c1118be52b7a2d0c43787f5083223042c08b81077a05aa1c4c58910c638f446993330712183a1e4c5892b7a0f2220dc8631836162471e8be51cfa30ac3fa804518661f8c5e7811d0b022e02201d55925f2218c2c495bd1c7a2f9473e8c2b07920ef49d043c990c6162471e8c890b2627644308a3d08350ef61118b4310c638f41ac809d00ee0fe404581d5179e500450091ec875b3ca406b8fc50b1256f431c89d91072164c5ce8c891a6a13d48b140538c7234cc3fa8d890b1256f4309886f0cf220c45a38be916ce1594709804113e227bc4de805309790e261b5884f0fea34bc27a88610fea06043aa8725071228fc72e8a8d1cb21e0ca1d88391cc90e2643787f510e6560c41c933a862b0dac427828726820c2418a870d099607fc34c936b09f63d3403480851e4a1614385852a862b) (ReplayFast.packedGroup 6 0x27bc0458e1310ca01cc9b9839906b229e45e3412b90de29446808865014f21849cc4099967e23dc5f0408b8f4e38645eb4053a642000c432806b0006233c69a937300da218c018809f0b1221bc7368ecd1f1a3bac3ad8e631aea230c029406b8626000c4318031013e16b409580992aa601ac73688cf1d9a21943ad88911a6a0634039406b80060264aa9812b0116218c018809f0c7e16244378a51014e541c03583591aa601dc39281d502fe04565eb8bd108822f4a035c00310c600c404f806b17ae2f445e98b7716b20794220406b90de294400188630062027c31f8115147a28fc5208a4313b239744fa890d08e6125c03583a922fa55ccaeb8b3080d718fc5998b5314b62e0c2eb81a50e660b5c3c9804f0d9601ac401411590de294478388771d7a55d497140a780060264aa9886f14a204ac04588630062027c31f85892a2a04bc053811505aa1ca46a1864a822b0d8c429800310c600c404f863f0a12463451e89d90b2602b499884e7048232ac86f80f50d1e102c2528f5c814f000c04c955310de2944095808b0ece354c08a40998256022c001809f0c7e16242fa80991146233c4698849014e35f408a807703aa04bc0bfc50910c221f2097cbd717a21fb45e341158006218c0188589022a0b545bb4115813e18fc2c48729025e54c44ef8793121a4b8cab940a78006026442488cf11a604ac2fa804b108a522445185bf0116027c31f858910de0454203840b081a503410b8a3d14820c744ec89f522a21ca42c994e3015a029c05541158132212400188d3119e228c2fa85bf0256022c4318031013e18fc2c4886f064221840058657030204bc3818a3d147e2904a1f8f870d06362c72e89f50a12475c08a81d5191e3d243ac8be717d23934a9340998bea04ac0458003013205fc80e83ff0ece474c6cc80f704863ff4a758e4082ff022c09585f5000621840058099025e060443285bf10c600c404f863f0b1221bc3818a5116361a0c2c9865706b2458c0568a3d08461c949988d8b145607540d440998006219403985f50b7e04ac2d6831310c600c404f8e6d01321a8435185af113e10d4688818c8133000c736886500e617d42df812b011616b418988630062027c04c8d79081605fc0c64099811617d40018e6d289a2184005886500e616fc09585ad0626218c018809f0c7e162443781d70a5a1f941a4818d06b209240ea8203195657e404c8657067628f45218d8b12822434157870108d22d145f3845916c906362c4886f1dd606320ebc68f003a447407b821f0b7a006425341a98e022f9a097c00310c6027c31f858910de0bcc39489d9147a219443d8dad2ad904ae00185f9227a03cc1b285891fda04ac0708c6901223ed2095c0031fda233c1c683651aca17e489e80f3011652dc4308003119e228c39288630062027c31f81810cae002c51e8a3f146e50ec6c58a091cba28444a985570ac6357c40192e10e02459c14181a91bee2da43ba80b7039219ec30f818f025e04ac13541a9919e06045e98b5917aa3cf41128c9116ee1c8c2718d1109261eaa045c0030116436c246408b8352000c4318031013e022c0eb87551e760eb480e835917ae2ce45bb886121fa2f544ec8a3d2345075e0018861011606a4001809f03c61f8c0eb8bd283c706a40c0800310c600c404f8d8903c6311c5f488191889078e04f85892a2a022c0d4800310c6078c0eb901d10ca554c27a80730b3e07a445f8ded1f0e2d6c1a286fa83d32e24812834516d5075ea828bd6811706a400188630062027c31f85890832230c04583291e7654540eb94d500ee14240ea918d147a29044b689f5077221840f181a506961b2c8368b6a83af027c2c4808b06523ceca8a88c3083206a40018863006218fc4378eeb110607a43ab94451636327c9e5858113b20a442c8812523d5022e0d48003013e022c0eb85bf0bae584459987a7168e2cc443082a11691022e04f88c3083206a4001886300621624a6a835900ee142479d809d03aa463404590df147a01cc1eb896d0f7e21840f183b883af000c43281d683d3027c46184190352000c43180310b12220c4348f870b02078e1488b3a83af027c46184190352000c431863f0b1201cc9cd88c9147a28fc52089d91cba27d423981d706c61d5ca2292ef2796538c7659069097207540f441d78832027c461863f0006218c9cd8a43121a28f44ec858900e623249b988711f4a218459982a1097106a62d683130006218c018809f0b1221bc73688cf23ca1e1c3a790151d4e213c7f685bf06522194039818d9aea230c2c488710df621bc6ba93730c7e4e6c51e8a41148627644a089f5121a014c683859123f211a433b846108b22ccc8348fff126e1752029c63f00a63fec71940538c7e162432583a91c6e454c51e8a371a922cc459d80b913b2254c0f081d723f2178c2c84003813e18fc2c4800511524b54001883100a606340d4815d1eea2f4c60f8b8516ce19e471b8aa3168e123461c41a9831a027c31f800525aa000c02988a90eba20c42c4815d1eea2f4c60f8b85289219e47f0418d813e18fc00292d50006014c41888a910de16241ac815d1eea2f4c60f8679031a1d74af292ef289216fc5a38e19034a0cec2598e32831b027c00288310b124b54001815d183e19e431f805317a63dd41ac88a916ce06343a7848d1e76))))) (q (q (q (ReplayFast.packedGroup 6 0x1c2eb85d3026a054417995110e4a01ac03780a700aa016485c86c7101615e415481a6814f18fc45f806f0a0e158c2cb943b1016030c15489310a6101be297853b287501ae6af8a6a80ab054409a95110e4a0dc40018863013e16246d68a3f142228f44ec88bf05e6014c31f81a90b2e030c4968933125e141426882c907423b8c02a81c717d10166003809f117e000c4318031292614bc2b180730c7e16246d68a3712a6187c0988133208628f46c585d70e0e01640f9854b138a459c22884f30f9a05c202cc00310c6027c2c48dad147a362c38389d9117e06340a882f30c7e0e8402c892d0186165c2288701050607747718549030227243b684f280b31c1c8b3870108a207742a3400780e6027c45f8135031a0544179800310c600c431f8589000e03fc86d9511014e1c9470986c30986158c02c8dad292628f451f8a371b16276450889531a0e164c2c8861f208611440998131018606a449689330a8e13440ee870080b3027c31f88bf0d86158c709815106e2000c09a90db05e6014c43180310f261e6c02a8bc714d618ac02c8d130da501568378e9e800f027c45f8135031a0544029800310c600c443785890cce18fc00388d310c22a6c99981810e4a17d4757806b0dc60e443bf800b21e60c52003c073013e22fc0c6815105e6000c43180310c7e029c70986c30986158c0378a3d147e28dc4ec8a1112a6341c2c8861d0c3e410c2288133026206a43c981e103021db427989cb000e01520f0c63f146e254c30e8a3d13b2164422890431a0e07840f989c502e213ca0f0c63f146e254c30f81330c3a28f44ec859108a2341c1d08007139613cc0c78fb8800f1be431f8a3712a6187451e89d90b2211446838935000e01640ee81148353114423a89af136a2714282805509e61f34130879b0ee901be04f8073117e014c001886300621624437862b295e01ba053c9ef1a02029a0c6c003119e06347538134833b230c687418d826a000c43081510006537c02988630062027c0c6800b097620e461c8b671b4e2fa20c6c00310ca01cc46781511c42537c02988630062027c02d8adb031a2d1c9d787bf17a506363a7815100b6000c8f288cf1c42224443285ad29be0f343bf883900a62b6c039800310c600c404f863f10de12fc5c98b55166a2e547f78a13034a1efc7198a3d14860f7433b8941121a11620bfcb3128162d620a8c0531d6e054409a80530006027c31f817f17422a0c0c6953d17a63af41d4832b0d3e45f451f8a431a9203045a38e5d121a17e48f2869b071a2d9c9bb87b105ae07840ce83e10a96218462281810f06201a0c6c151026a014c00188630062027c2c488d321b61f8c06b9515168e0ce40c6417f82a204d4029800310c600c404f8589107205fc46990db0fc6035ca8a8339166a06368ad8d6c82ff014c0a881350006027c6e08b930bf2479434d8ba516aa0a840b7c8611745054609a80530006027c0a8816f02fe234c74f818d10722e946e08b930fda17e48bc8b950e6e2d520c6c09f188e2f4c3f6917922fa2fa45b39481168d05fe0b78151026a000c4318031013e05fc61c8c4709be1fb43c98a3d17d2362ca7986df27b905fe001805310c600c404f8839173e2e943f68441172a0794a798b5482df04d4029800310c6233c753816f21b621849fc800b0cd220e425d416f800604d443288cf02a2027c31f80531d4e05bc4ec8a3d1d7a27440a6416f8b1205ac3948839265e194a0a8c0531d6d04d60298d76812f2f1c36e881917a9022e680859880d718fc45f8abf1c25014e02985bf00d6000c04f863f011649ac04b81350c1a22dc6f789d9147a166209ac0970006014c2df806b00da027c31f85890c1e026498488c31c660694095d467168d0266469949504fd025e0358003012e04d41c883590a124c241ff88d3088a1b64678409780a601ac30688b700a618341c8806b011649ac00185bf013e18fc23787ed071a219473680731af60e7c7448151192d022e00180530b7e01ac03688630062027c31f858910de1be404b88bf01160e44095860f01fe026470989f10ef602b436d81358532325a095c09f0006218c018806b00da014c2df86f9012e022c3aa901d0a124c2204bc00300a616fc03588630062162404b860f095e1d541168099203a1e1c4328e6d192e391c8ad8072812f0d941c688cf1fad022e31f88bf231a38cc51e8a37148227644a989f51a0e164c2c8861d0c3e130c2898e13014211440b784750b3626bc4a489c50a0a04d427987cd04ca3922029c06b00da000c4318031013e18fc43780532aa62944095918d148227d40458e13012e026407f85d71c324c1caf64099813220dca678be8812f025c035926b02fe21bc001955310ca0f3a04bc09f0c7e01ac03680530006554c4378a5110c600c4095918d148227d4045926b0f2628fc72e8a3d1b16222c2c483591aa61c9438081d5061a02b43bd8a4f2a0e303c5e58b5f29b2218404b417f813e18fc035806d00a6000caa9886f14a2218c018812b231a29044fa808b0f2628dc4a9861f147a27646c5886500e6410c099817f192e354c5148725147105fe31f879302fe159c8348701065241820bfc793060e0bba095c00300d6554c029809f025604bc4329372825f0e4443180310a1228a40ea8114825721bc001955314a201b404f863f0256) (q (ReplayFast.packedGroup 6 0x1c5e494592c2209f40358bd31a722f745e7809f28b2001c5e482f3275a01bc246921e813f001c5e485eb275901be431803117ae2f4c0038bc9090a2f1c398886117aa060440c406b8026001402a8d38801f17f4b088013001e325202ac013000a3d140378281187201ac2fe8013000a0154a8387890cd6311a02ac28100de30e4009800500d617f417980551066303c1028d9111ca451c39288512a762d9c11a898903ca031a03bd1610b4101564348013000a20c4009800500de002c6458a3d187201543c48b67188e43c4335944c80ab01bc03585fd05e601dc4729477228e015203bc013000a20cc41a8f771bf24964102406f802601ac2fe94f700260014418840100d618440098005115617f46238b6705ae0004039806f0c5e21a458387d9188a28fc3c18e5d1b2a201c3928d8920c2155c242925d09c101be009800500d618446238b67000201cc434806e800300047be406f96ce311c3ec8c450f0636548278d8880d7004c029c0050077001c7794039875228f44c3922d0682362c79e8a43121a1cac37f90d3077e118c0f381df0a8e25f401c81f280071be40018013000a00ec45583b4800f000c0098005007622ac45383ef000e000c07780030076004c00288ab1a71001e0018013000a00ec45588a3000e34e43058f7e800f000c0098005000e014c418866880a7000c00994f500a6000c00980050076228c003886f00d61bac3ae8855106617c4af5406b8006004c002809f0075014e0018013000a00ec4518ebb013d00ee01d800300260c142c48403000601ac2098053002600140378a3d13b24a8400380030026001431c951f0da25462037c63900de014c32b8869281901ae029806f0076001c035835900ee304c6068be12b5a1e4c39e846f006246cc31c8a3d1b1627647f28df30b2d01de1fa800280a7014c001801309e201bc0018013241e000c00980051a7216240ae80310c72001c03b8d01026a3944315807310d22fac2ed8b4880ef00ec2c48359000e01bc08e807703aa000c009800512d620c41dc41358076333468081ce81df004c18240c3803a1a44b0b406f8076000c472806f0be234d402940a7836203bc0914061a542001201dc00700c200ec0018013000a1624437815d0062547ca8c89770c7202fc2ed947f2be6002c4ec8a3d1c7e0682030c003002613c202ac8e5199100ee00184010006004c7bc803b0eae1d3cad68031000e000c2c4886f05b6104c775806100aa35d459c80bf10d2029a02ac74f0c72001c3258a3d13b201545a5913917d901563258a43121a28fc72e8a3d130e0ea43ab874f0e4a18e400380030026001402a886915022cac13687b105ae36541f383e9271e2024212879917d62d242ad819f289d01560018013000a01cc780895b166100eead680310c72001c0018013000a21bc01d80550be23644b3f96110652030c5a98b7717121b5416b813510d201cc9ce937307be0d3a09acb890006004c00287d9170e4af476f938e814f2f1c5eb80a717a9030e0018d91007621bc009967f065251cc31c8007000a20c49078b47017e0b746e2886907522f545e380a78f06176ca3f4055800600eca3995ad00260014053805520b20d0498e40a78006004c11d4055806218e40018013000a20cc6698b3f0752565a01dc8e91979001e2c4840310de000c3038013000e03142b4858900aa483c00292cd0c7200ec9ce8e5110d24b3a01dc003002600144378589000e181c2b4803b018a541c02a94b7205e28f44c3883517262cd41d489aa813f229c907406f864a000a035c31f0005001e0018013000e3de2030c2cd000501665be8c0d16be45e45e540559a360182003c0070cd6000a003c86f0b12000c003815d006218e43038013000a0154b0789771a722c1c1d48a3d130e541ca408df91c0a4a6a02ac86f0b12000c003815d006218e4009800512ee014c16d8d39160e28f44c38231071a2d2c61e8b6b03ca13fa029c4010005001e30380131a36488c030400380a606346fe800310c2014c748818d0302001c04f88bf026a0544029800310c600c43c191a3147e3974546883917d21fb45158c39105a3622003c13502a2014c00185f5266651640a88003026a17d49998d1b013e22fc0c680530c7e015443b8a3f14863974486800728d22b6c43092f500b22d1c0d2937680b31e0c45f803d1d61001e04f863f000622fc02a8877147a2764521890d12da054409a85f52666001c68d818d00a601ac2c980ad00b255cc61c8b9f25c22d941b887330666083cac6830c80b318fc45f8877147a28fc72e8d8b0f261b7c02c86bb00de0ca451c830c80df22fc31f8877147e397402c8793148624342c4886f084a4ddc3fe88390c5101ae45f863f10ee290c4868a3f1cba1adc35a8059173e4b845b283330849016645f87930dbe3a0474e40558a12000a003c00710ca000a003c09f117e04d40c6815105e6014c0018863006218fc03980070b7e174c2eb933300aa1e4c3cd879929da544402c862b281a51a45e34059947a28dc6c589d912a601ac30e861f208604cc268837d126626cc06184710b2d01560a88003000e16fc999809f0bae01cc45f80530c7e162402a9515166a2ce468d959d166101560018863006201cc04f863f0b1236b451b89530c3e04c40999043148227d451f8e5d147a27646c588bf2926) (ReplayFast.packedGroup 6 0x7b60398bc083d3001462f41e389de13a432241e18646485c01341dd860646da0e7c5e92045071e772868f01e61a842dd41b1894600720d3c0d92609068628189e882e74864076416f994228d20b6c55b0fa220020b5c57d0bde585a090c5ff06ae04820a8c57d0ea2207a054c86901510536686873e813f180c3af809e826f1c0417a88748223218c10040fd8b1e3132037c0650bce1e1201fc1cf282603f45d4803f1e8a2eac0098b9d10c62e6c5d08b9f039e01bc5aa813726662dcc0f28441022104de7a28bab00262e7407e8ba9007e01bc5aa8b9f039e05cc0d38111974a21840b640fd9e8a21645d5403fa5aa073c01f806f0092004c07e8b950eaa180424292511d8503f621c81cf01fa1d3c467846681fb01bc5aa8ba10e722ea40098b9d10c62e6c3198ba501fa159443081812c0d03f645388bf1756004c5ce406f80de2e740098df880df2e8403780fd144901be6bb806f0c5e1ac409b803f01ba05ac1f1406f8d6204dc0a88ba9029a34742f5816b172a05bc5b9811100dd05be3588151029a34740b58ba9026e20b47b98b9f034e2e920b5c1370bd62ea414b876129e22dcc037886302de4024242824d04a1053668e80fd826e17ac07e4111972605445d4803f166a2dcc0a6811114823b344fa92ad1749054609b80dd1a3904de01f8b35172e05740038ba900f22e745258137172607840b58b9502a22dcc71b878b262905460b58b95172e05740038079149604dc5c9815117522e846658de50bea2334418939282d72e5c0ae800700f2292c09b8b9302a22ea404a8ba5173a00fc59a92d5255a23344f88de513b250620a8c007175202545d28079173a00fc59a87570ec22e5446d816a826f2e5c01f8b35000e01e45ce85d702ba292c5d4809517420dd4b3991bb173e1d8496a8b951b522184a7d41118ec22e543ae8ba50eae2e7c5d0803f166a2e4c0f08055173a069c0d285e10aca2ea496a8863144a03745cb80bf08de292c69b40fd86ea38046fc403f839e00fc5b9813702a22e4a01fc111007e211c0e780d918ce1e945cd8b9f034203f45d0875b0ef22e941868ba91bf207540098441173906860e787a5173e0364088803f0e4a228c302875d174a43dc2d3862f06da117c8b38ba8826f1064088803f108e073c09b87570eba0a5c5cf8ba5174201545ce81a7175223341e341378832044401f8847039e068454a874f174201543318ba5172a2e742b28e7116aa10644518a5f175223c41d48863173618cc7308a3f14863974486876905a6433c3fb81370f32068c18141a196aa04445cf81a1175245e48ed8ba4807f073c302803f10a506863318111839e18147c495411ac621345c98b5516e604445ca875b1fe22e945cf91791752217c0e7860502222e547f88b9f1ac62dccaa08b5503ca3e245c9884d0eb62e9416b81e110a20ca442c81b08223071c25781e3173a073c3028d6316e655045aa8f89172621345d081e90e9e2e941508ba3022200040d041118e9e07845c98bab0a1604443198e61147e39740ee41e983c62e740e786051ac62dccaa08b551f122e4c5cf8f451756218c9538b9a83c7073c3028d6316e63e2402a8b9283c32e4c25f8079002622ac5d541cf972e001c0e3c439175106c65c98b7317223d04409403f86f22d541bb8b9306e22dcc302884d038e2ea401f8863039e218c5d588e5174a45e45cf800110d601ca01fc37116e60ddc5c9805506f22d541b88b7306ee2e4c0e38ba903622e948bc8b9f05ae2e6c1d48605109a228c1948b9d11e218cc43b8a3d147e25b472e81dd101a00fc83981d517421ccc11c41dd974a050427c41c78c0a071a0e7c1b111e1071e11592d48143187c30e80a109de13a42ea41b1812a2ea40038b970c0a58620d4c75d0fbd069e5ca87f50f261cf46fc88631736067e0a08a2a82df218c5cd8013173a2e7c0038b9724a22e9426f8a3712a628fc5088e5d147a362c3c984af172612fc52f8ba1143e114c2208e7f02e62d54a788b7303ce077c0b7818d8fb6096a0b9c8631736004c5ce8007172e49445d284df147e39743c984bf1726050476e4151920a37e20a1d429115d04f643a887b0ffe218c8a741378ff6071c20e8173084904d620c8f75091a3d12092c41900aa0254264405580aa01e2084cbfd000e3492001c10917fa000c692410997a604245a38859002630b44318c1f189618cc092410990b22f4c3d28b851bbe2d9c6238013185a218c60f8c4b0c663af451f8e5d02122fa40a0813c82131d540844125802630b4625800717fa04942df85e117d23e4c8ba4125802630b40d28c47000e2ff409286c50d964ab40368e6517d217ac8ba4125988e001c5fe89f113de27cc4b689bd1a0239747308b85281e004c616812509ba43cc5f48b670aca591208ecc39000e2ff4782954104a60dc45b38e39170904560a1813681df1d4424285fb0afa031c27081fb0091031e2fd919d2011027e11382df003901be035886f11c64b52018c00717920ebc014803116b20b3c46791e510a22f4419481e510c20abc502898d156e35b2018c02917a61d74766828e80532f4c533806b179e21bc5288bd71a722f7443180310b8e027c0378bd1022a137c3c9872722ce079451f8a3716b239744a980c7178e159451588f508da118c76587d30fa200a2063d507295d01be0358bd3013e))) (q (q (ReplayFast.packedGroup 6 0x2f4c6168b67188e50145f4856505ae00ec068811d170a54dc03b8b4713e2286c1a59245034a17842448a612b72053c1ee83df050a1444343815501fa19dc7dd411d800250145b38c2d17a600440398393067e3e949bb9057168d0346000800f188e50146168d89002201cc4d189a1134a3974ac9818100ee2e14038885b003d01de4b6894100762fa45b38001185a2f4c007804d2a6e0d645a383b9069606942f080412bfd00ee000800f188e50145b38c2d17a60044039883d275e00540f480030ece30e401d89a11a02060c035c859003d00ee16b801100e63e5483c8b852a222d1a007c011012a007c003800f0e9e00ec5fe85eb23ca00149c292d5000e2ff42f580012a7a0044039848d1aa62e1402ad2bb00e2268201dc095003e00d400785eb23ca0a3a01ac0070b5a0004008807317922fe4a108b5d02ba2f7c78c87391a1e28f45208a43128226f44fa890d107200fc0708b3d2b7a0d2c02091bd03361162007c095003e001c0268001002201cc0078bc917f250845ae815d17fa2f7c5fd8f191a1e28f44a089871ec620e45bd803f2a6e0d640f08b3d01c60182007c095003e0134000801100e620f42f580352c0a003c5e98c2d16ce2d1c5f4834b0bc200ec0f480fd119e502c69a803e807706941a5801100e6359c47089a30c5e25043da400f801e14fc67c400f801e00d601a8095003e0004008937300762e045c2903110c6080441c88cf198200fc67c8a3d06ca08d44a090cd01c601da01dc035012a007c0268001002201cc0188071134200ec67c88cf000a0f7c4188f4501aa4aea01dc095003e00c401a883d007600fc1bd8113106a18bc0f48839119e218408e403b802201cc04a801f00e224fc0188035289a00041b2823508be4334071803b00d601545b38b4700c22fa2035cb65168a01845f340558626025400f801126e601cc0bd90c70d4a218450a403b985a2d8c8638c2a806b025400f80010022228c0c8953d19f220e401f835910c2002c01a8031118654fc5f2403596ee230c5c0400180f2001c00088a304762f242fe806b17a621445bb800f86b2056a000c0530026000401d87c325a9000600083f5007617f400994f10a7208147bb400182d217f4000800f040258246a9840080030344009920f000201545a94001802201cc03c80d1002600140b480011251003e309801302d2003c20080351ef1034610e80d104010876007801319a600449ae845b05790346007816900260014309821d1796523403c80d1006b104c2fe807910de004c008935124f6019c7ee803510d908762d6905882d3004c0028d3911a20874008807300f2004c0b48004843b003c2fe83292a19003e2fe807910de004c00280110076003c69c826d06660d2c01f929b265a124406c922105361ba42d541d38f4e0d2c5b5400f801e004403980790026001469c920f02d30e641ef826d056e4a8201dc079002600ea007c5fd00f21b9c035800f1d6d00d62f8935124f607fc2b883591aa64f5c6738169006a09c40e986ef043a00da089c5eb0b4a402c08983e284570604009886304022f545eb803116b21e0c5bb94d5045508fe3e3824a8477004c03c88ab000908e641c810880a7004c0298078842f56f400f95cb000e085c5fe423193a200fa008c865002108364f7820c84572f445e38bcf17ae1cf451540e78bd602a42d3848b08ae039a106c6c30d8a1594ac441d183be078a0e4cbc90c622f3a0adc839007d042e5e88c0d22aa2f9a075c5290a4d03460188b76815317acb14403b80d625da008c0050022005641a803e802321ac43283b3007603441af83f70e863504054810b152a00440e880eb1ef217ac07b921f090e0edc1c7801502b6057c74c40eba3623de2008c0d106be00ec0858a95002235043a181c9015221bc10f80870106083430291b101d612ac23f900308ba146c567420d800a3dd42f58771243d07269e18f38829306140df410b81a200ec189810b10d20832085c0d101520d7c0088201000a00ec2c4926d08f651944bb86331ef233ec39288690016060432b920f254249cca1d8831147a28fc51b8a2b22ce2864524855d0ac6524c5418c451b1628444a98177100607048b4878d239e0a9c0e4862081a300ec00880d110de00140a4847b28ca23c47c788691ef217ac085414981a20044002820100760c4c43482531ef217ac8a68679021700144188c39188a0804319886f11c6001494c8e83148227d4136883117a62d1c0d286c50bc22fa49da8359254e2e12068c86910de004400282010076034414588f1288a36248a6828f188e31147f98be881a3004401d810b01a20ef2085c74f2cb5034600282010cf218cc01d874f10961fd437c886f00224a647bc85eb1aa620c40a48b4717d22e141d485e1103901de5bb8b5316662de4030c5e10215005e5c08c2b16c637645e7401180762a14002806b002224a401d85fd06b2005c8ce80d10556036c93d401780ce1f12008c061007617f437c801124b201da008c03b150a01ac00280110f8624a2008c03b150a01ac37c85fd000a25dc4198d531eee1d9c2b884c10d720eec0088405002d089e00392ca844b014c00f421797922d746008bf917be1c8459e403b90be00ea107c28f17f900ee41e803b10ca07a201dc03b003d07ee249927724b6304a0fac725109e21341b186011af9) (ReplayFast.packedGroup 6 0xec7ba4015802a1d5403b805d06b2458c54a815d047602541394077802a1d541b794f1295a35740fe815d110a08ea02ec15b15b600543aa801717a6017462388cb000635dc19880cc80bb025400f800728c62ff200ac035002e0044039801517a630e45a3805d007e4ebc19a807716ce04bc04a801f00164874a0580fc825f31140c08c471196566ca7f407786de4bbc9bd405d806a00546228b4718722a0c5e9801700020044039835900ba53c4a4a92ef02ba2ff44518553040208ec3188e19012a27b40c08c470f0205c202ec35918722f4c01a8017000200440398b6700ee007c003800b11860e6402e8bfd05ae4ed49288c4680ef2d9c01a8c4517a6005c0008095073a060462380772a01005600a8201025e085e003801f0087216414740158002218c021885d000a00549da412f806a005c00080110c26056c10b821d0c0234d46a988a30e4a1d6c14788cd003e1fac319812f10f228f45218d8b121a55cc38086ff03aa117c5148409159d08761ac8035002e00045ff8bc9167a2fec5ae823b012a060460091d90f023b7403bce6b00ed085e0ad83590c2653c4a4a92ef0476233431e8bf4806b08cc0ae821d006a216c080c01f0202001c9ca4035802201cc119815d0402087400b80010492545410b8095003e572c0039421046a2ff45e48b3d006a0e640d294df1c66093633c8004842f0924119821710c2092e0ae8201002e0014126824a842f0924119815d043a0004a6a885b042d09363188ef28497005c0ae8201000a19e400081912c5e3bca124c3590466057410e885b047700040088073003e572c003942117920e646878a43121a08d49778e1b0eb6174211ac001000e508400880731792343c52089f5002e2cf40d28e6300da1b12119c235046600041ac886110b64ed211ac8610cbd08ce42d88610465078600b8bd316ce2fa462381e1168d08ce7bc8233043a17ac67c8d3506de21840078005291a219c0bf82008467000443088f1277208cc069800e846721847bc401586b2005210ec86103d5085606c860506e23534000813b0022135c881830d244216aa102c1a30cc907eeaa0836d09a507ae7bc8011000a00046a58f4483531dd43f8877282ff007c00b863315b600fc39d8001002201cc9b6817f085e343a080c01f000e0004008807326d24d32066c01f000e005c000801100e60014478884d1f7a2a245e488e11679005e41e8001179e03345b18017186230b441881e90e660404000883d185a20c4028c85903d1005e00080cd012a007c0038bf9002e0ef4928800e802f0004028801706b2551200bc001012a007c0038bf9181618f492880cd002e03fc0cd8bce80a300041de8001179e03345b181a900a233ec67c8725119e2334080c01f10c20402013caa70f7a009a0d4c00117f2060e003806a81f732ac07d82ac820330c40088073185e060464640cd800203341de40d3800203742f5962a819b216443180d3000203346158051002e03fc5e7801100e6007c003839917f217ac67d829719f21c943ae88a3185a3674618883910ea00fc51e8d8b0dfe346422f891281a700041b193a7007d03360288223002e03fc0008bcf002201cc41e86f902fa1d5c00f800707322fe42f58cfb1f7a58446658329114600fcac28b8100e2263c4d088351bae07a44318ecd18621dbc51e8a3719d6261c48782fb070a040418b88390429014600092fa802f00049de801700a223340008b431fda07ec616405180020ef200bc00100a2005c616405180022d0c00f800717f218141bc81a92c561e9c1978001000e2fe4a5b8be51bbe30ac3c98c2d002201cc5e78183147a362c73f846308be1f7c39283bf1a3228dc4878863040255041bc860514f62e0406981df04b24c6c1eb9585106e26a460580cd1f6e03cc8c8401780022d0c00f800717f2081445193bd06ca212c0f58017009a035497c40178e4a00045a1875b20de1e9c028801683d7212c3028001002204ec06c932d009a1b6c91081ea840b00040038bf91f1e4ef20fdc00125f1066e00092fb024b218c1008001002201cc0cd855316ce303c5f48b85168e17240d281e1188e0254092801f0c6641d20f0c7f5119648140018c388337218c000883716fa2f8459f85e1034a066c60988cb10b23fa20cdc863000200440398095119e007cafd825d118641d20b4ceeb0bd6487c86680e302aa047401d8839007e003c0008153002201cc6188b6b0f4e2fb45c48061127e01c41194161801e00041948eeb091a03843b38d4c82a7054c431800f0002038442c821682a7013400080d5002201cc0078d8910c221640a0801f0732058488f878302a6268497a415596ee00c4035411d801e034204bc00f0002025c0c880d190b21cea04bc00f012e483c007809717ae1e9c0d28bed03a62dac1ac804d000254dc01d8d8910c6034442c841f042e0f5c67c90df1a220824071806110c2224c4a1818103f6282c3914097801e04740a788630402216400f88610302025a0a7c28f0075047601d811d051e0134000953716622d6c01d88630402216400f8633255a1f244f9411d809a0004a9b803b001e20f403b8b3b106207a40688859003e050441e883103d2218c10082d7230e492450c40d1802201cc1cc806a80ef0b5c0088073107a491453083df073201ac0f4403b801e0134000801100e6)) (q (ReplayFast.packedGroup 6 0x2faa02ec0350002212c06a84cd1ae501665f6816102a501565ae873310b2003c0088861035500d601a92cb000e58e400f4035802a325c02a8017006a3bbc00793aa806b015400793ab1ef200d402c87df0e4a377caa0805524b2003c00b8001002201cc4318201119a007c0368633005201c471f89ef143228f40858d8b106e349c3c9916717c2245c0b6846d0aca08143634059802201cc02a803524b20d8c0078017009600c47bc8059109e5114392805d106e2cfc5e58a730dc22f846068341072606944f889ef13f2261c5048d01121a48b417c830f20923f4421281d503be0f6c16382550f461254104872280bb00d41b1884f0e4a5114428886324b2003c00b800109023e0c43092470115016600b80310002004403988630402233400f806d0c6601c41064055801e00540008c47170a50140088073006a49640078017000220f402c803117a62a0c2a98c0f17d22d1c3438ed7072615941a081a513e227cc4fc81e901fa03944c389bd1cba000c02a880f187207d40a082f913fa3f1c37e809b0b65016600b80012a82154c6078be90aca17247bc8055802201cc4318201119a417c00f4035801e005400b801100e600d43028f8f071a228c9848f7910c60804466801f00aa2e145b38003067e3d2c61c4055802e007c319801500224dcc039800f071a0d940ce8a43121a20dc5be8b5f00b20b5c19f84251b8a065c0568966806b4c2400a8c97006a3de493c8035002a003c0cd9463025608b400b801100e60e4c00a80271346261c41b953a806b003c00a8017002201cc41e8c0f16fa2cfc5e58b5f182620c41c981e9004e066c4d19463130e3d8c60640318062025c59f40318b9201da013c8cb1f49003e0138031001e001496a8f7506c6034a007c001006206440028027012a007c00a801100e6003c41892d5270a2e144258054801f00c4002875b001e3dd2018c027012a007c92888cf00ba17ac3029543002a005c01a812500623ada02ec8cf004e4944766875d001e35dc01ac015002e4c247c78124804f025400f8007002a00040088073107a2dec0ae95cb28422ff45e48d0f147a261c41881e9119e009c0808b3d068200d48f28909129900d604a801f000e2f24000801516f650840ae95cb002201cc6878a3d130e20f45fe883103d2009c11a8101119e17d48a3800e804f025400f80071962233c04a801f000e004403991e528e24a8c5fd4015802a0dc401a8095296a007c013800717fa20dc5fa932f001d00d600a837100ba41bc01a8779042900d600a805d296e0dc48378e4b0002004401a8007003e233400288352cb200fa01ac15d040200541b8805d0c1a214c39294b720de392c01a8181071a005c0088073179206ac5fd820716ba2334002867914890176013801500ba54446b492cb000e4d4c00f405d804e00d4008872500ba033400f80070355033602e8767004e033402180150002042409a8004819b005441e8bd3106220dc0f494d7179501763928757002e00d400a838d004e0574100805d10b207ac00a405d8302007c3f5800714562f7a013c015000204ec302804d03f60cba00ac035002e00040088073002a009c111836f00ba03ec0c080cd14ca0804097814b0b12037467d801f0e763674392822b0c660e64af48a3d147e28dc5208a431b16282472e8a1112a627d448691cd25024f6c3b987751c9e13b4131826904ce053c5f48bed17ce063473f414f834a18cc51584890bc2311c61e86c528c219ec25882130e45052e013803501f6033453282010302005400b8001002201cca8a814f029619dc33d817b0c62573431a8bfd17be2ffc5378c010e561e042e79425035105ee0008035002a03ec066802714ca005ca8a814f030205ec8ec8bfd17be4b745ff8b3d17f63004244872b0f021e5a0bdc02701f6033400a836f00ba060c097414f84022f4c5e38bc903922f545e88bd70f0236a20a5c027002a0dbc02e80fb019a04bc01a8a65002e545442c8201002e000400f873b0fd6572c003927313de3d52097c0d3049503ee02e8027012a537c7b9822480bb01747bc40cd804e0dbc00a804b0eae4344110405d80ba009c1b78015006a005c00088630402537c9848859003e01b431981d90fd649cc4f78a192502069436285cd012f17845f0408b8302005c0008be1181a304460987a12aaa27f202ec027002e00044518ebb0e764c241ce88cb2755009e00a8097001e35dc00a8097001e017400f80170002009c46193ad2a79009e01a805d003e025c066878700160054a26801710c608043198001001e233c69a85bf046a0d6401380fb039a28a41c8887b147a362c8e68a3712a6022c4f78011061a036c1e9827b038a01b403986c526261b0ca0e817b0a1a187430f845104b1033600a8097001e3de204bc0cd012e0a3a066c097002a033204bc0150002025c01d855303c1025e02e801f002e218c1008011000e00d400a8d890356056c1ac812f17ae1e9c5f68b6b03a6069402085e1106e304c04b85eb19f6268c3b3894122ca210a097c05d003e005c319873b002a362401a8181000220dc0978097134a269c72e89f507461e0c3e5412fa6122f845af814b167d01de2e68b3a80bb216496a801500ba233403b80cd80763de203bc31100bb01741ac8cf92c71017600a800100ba34d43078859029d017646680051062) (ReplayFast.packedGroup 6 0x456200ac0130d62080400184af0002004403985eb002a001433c802906be46d465c932119f6007c4518633005e2e1462380710aca27bc7e086c7168e065c0798d731f6e048c2a7804d048e109c83f86aa805f004c3588015051d00a601f80130d620b2c00ac5eb000612bc00088d3120a2184aa98fbd243e00fc1f187250f6e20e431788591cca4794622801f188e193c0c091fc8027003c000883d002a004c5fc8c2d0bd645340f488392aa600fa009c00f0002004c00282810c2e2ff200ac32525f5003e0038079001e085c616400f800e007c42c82010c620004003801f11be01e400180050cf2003c45981b51f8a3dd2007c007023d000e0078be9051e000c007818317bd003e000800f11a6005401f89950002554c2fa8098802b31dc007800121b6000400785f51c02003c014802f0eb6000443088d30bea34bc3b0886304020ca400a402f8002234c6798c768053000400788d300061d5406b8001203a00fc03580071e2d003e001800f1ef1009e000835f06420524720400f800a3d142fa8001236a0892001c003001e009c0028029106200bc32f80390002180439a824f0d020a2ca3291a9000a2a0c6238c3916ce00ec008807307e600043008735003e1e4c1b58cfb0e4a03e401a8a19190628fc0f89081211215dc3ea8558807700041278c470c0200bc39a801f0d020a2c61c87930cbe0dac67d872528ca46a4002801101f2292401a8c83147e137c100800910ce19cc0e0403580020dac67d872500721d0402486011a5e1c0437f81d508be4acc51489570a4210b426c86af1a2100be01c8001049e18040178001018a00d201cc00106ea0a5a01ac977003e0014000801100e648347a2883104da0d7c61c9061024d00be00080050c0246d47a240299eee009e30080012aa600fc12788630402241499988d31dda3254700832910c2005641c8181002201cc5418c4718722d1c5c28b67188a079485389fb140a28344c6914319260e6c17e8ddd09de13a4134802e801f000c0008be10bd60054aa9800e802f17ac000836b0dad0056a8c8004801f267401f40038b5a0004001874d0c02554c7bc4003907600fa000c001000635da000c003007e20e40148027001e005400b800102ba2ff4623803b1106501410086310bf21a6c084824d0b0500a602a8003007e20e4001803f002201cc1ec85eb004e003c00b8029188e00ec465869b007100a600a8b85004e00ec00b8029006a232c001803f06560044039839307b217ac2c48027107a037400f8071134220d464283a703d2218c100863319821a7c51e8a37004202b44c3890f0152169c6ac848b026611342ce8c38806b009c001803f001e005c0088073071a1e9c5b580e7034a0374056873b0f5900a601382230075009e00a8011000600fc007801700e600a401a805507b253f40138cf901ae0dec1c688cb00b22e1461c8e1f16cd0166001815a804f00540148003007e009c01a805529fa004403983d910c608042fa800f002e000445188cd003e05fc75b93730c6637141c6811b0f6202b45b285a70dbe40f202ac003046100d60138003047200fa014c003007e1e2c00f80071e56005c008800f004e1e2c39d8015003e4dcc43182011982290c4868761000600fc00087df1072321a013c65f0007003c00a801100e600d40018007003e00a401385f52a0e01540028117241a20c45c28bd318722d9c9c28393067e0b5ca2140558306000a013c029006a005441e805500760584013883103d2054c0aa40278006162400b8035000201540709515002a05840ae82010c62003c008802700e501560018007003e00d40be8363001e216409740298006001c00f800110b20642013c7a71712505472b4003804e2ff402c8029004e00d40078015002e00040088073170a2f4ca028003072601545a381a5068201741b1925919f62fa4392807680bb4ddc698953a80ab00d4007884b00ba01543b34059804e00d40078001002200140c893850072212c246836500ba034c3b34039802a2e140078001002201cc95d89a31342261c038801f01ba012401d880d2a7500a6013800f188d009e01a800f002a005c0088073004e00a41478863040201645eb87a7171250545458c010bd60374b08801f0e76367461e8039198101661478029004e0054398807716f601645e44077806a218c100800f002e17ac06e9611003e36740cf4059802e232c0138565006a12bc014828f00aa218c000801100e62cf402c88cd003e572c03889ef0911016600b8035004e12bc014828f00aa2cf40d295150aca218ca228bfb10b2005c000801f2b961e4c526405586c603cc2fc8c691f6a02444284029851e009c2578035002a0584007811d02aa054c1c681691801009e007883d106207a4068800f107a20c40f4807700b208b400a805500ba3bac0138b77005201aa02ac00f107a20c40f4807700b201541164027806a17d44318201001e000402e8049101a01ac0078015002e0004008807326e618cc6608a43121a55cc393879322ce117c2d380ad1c162d4c0138b3280b300d4007801500022f1c180805880ef20f441881e910c6080401a800f002a005c000801100e60d8c9778b7917be2f1c1808bed14d60e4c2f580dd19f6584400f872517ce18cc0388a3b0c5a11043c99167143228fc51b81df03ce28444a9818d10c2)))) (q (q (q (ReplayFast.packedGroup 6 0xb7a0a2c69507a1050e022809a82834fdc02d413d808a029a076c23d006e086c07640098ebe0b7c46a800882772e34045834317b503b607983610645005607680148003000409e41358002050a097c001115d04ae00081468253000415f412780020562092c0010ff1048e0008536823f00041f5411d800205e208dc0010e1d046600085e4822f00042ee4113800256aa085c00113c5042600095868203000426d40fd8002557a07dc001082103e600088c681d3000427b40e780022292072c001215d0386000826e81bb00042e240db80024ca206bc001267903560008aee81a7000446240d180021392066c00123e503260009090818b00042ef40a980020dfa053c00116d9027e0008c3281370004547409980022f6204bc00118a102560008ba68123000462b408b8002317203fc00117dd01e60008c1480ef000463140738002300a036c001171501ae0008b4c80bb00043b5405b8002312202cc0010ec5015e0008c3e80ab00043b2405380023192026c001255d010e0008861255d00fe25180e8807700045b68b4d069600046198c5d17821efc5a6403980024d9a01ad1e11e0e2eda018c001066e2e9cad18bd8805f000460a8bef18063e9c61f402980024ada013c00110c6080415f8c5d1ebe187200fc00101ee4ae200bc0012571005606480aa80270004451818b1189004646a86f2801f0004513400d9c0e04343f3801c80171a4c1ad82e907fe2aac6bc810d08610026023875f06c2218c2be86090d2e029c37a86ed09c20594292809f0cdd001e0008a8f17823144099812d03c500161528525034e374427590d72441000e0008c3317b22d345c58c5d06821efa000c00100220802000c001000e000c00f87d710b2003c32f4003802a002461c8005181e003462380010016001c3408c2d0006193c31994a709bd002600a8005181e000400580070d0230b400185c9001a311c2b280090b1212bc37c87a5002600a45a38d8916ce007c020864f0c6645644f889ef137a25649398fc9162e18743c18188802300544318ed9000b0034000800b000e0dac00184af19f6001400b84fd0ecd001600a800d188e000400580070d0230b42f58735003e4ccc002836b19f61c9467c88a30012000c25782010c663fcc622802700220a941288b4701d63f044f78d0109be4b4c61c80130e2e07dc0a240278002002c00385eb0e6a0dac67d800d0d02000c257806700c60f043a490f707c61aa4a0b876680230004005836b0022149404940118002002c00385eb0e6a007c3408015185a18cc0068c4706d633e44518009000643dc74c8b4701b63f0403489ef090e340426f8c388013001c000800b06d600443398027005e17ac67d9333000a19e40048200805f0054000800b000e1a042a94027802a000400580070d0230b200ac831106e003400184af002a088c01387670052007c39c80010016001c340836b107a07a428588d3266633e42df806d1826302cafd8861047e3042014c0070016000446f83c5079611aa013c0010016001c1b58a9b2cc9005600a828f0002002c0039333106e403a00ac0ff0002002c003868106d620dc14788d3153620e467c803f16be0fe41ff824328be009a009c7570879003e000800b000e1a040c3807e801b00040058007001a3de4000800b000e000c257805711ce3aec659800d0d0209dc6bb40078002002c0078007012a239c00f8e21044d001e0078001000e1a747bc8859000f004c007838d00a6000c41e801f000e4d545fc8bfb0f2600545fa802903d2218c10095cb2c9500a6445815d00a6000c25780151f36003c1c6801f0026001c5fd879317f236b471885b0802b003c00090db0449004e00780010026007c003801511a6083a00ac01f000e003c0058e212595004e000800b06d6237c39a83c52ce629c408c830a801f003c003801f10b2002c0298001001e001c00f807f030e197a007cbfd051e003c5fe815b0002002c4738ebb00b60dac678842b07f1003e0298bf90016000c000883d1802003c0f4886304022a6c392886103022ffc40c806a801f014c0058001001e007c03f81871e4d003e02992c91116000c25792dd18022cf45fc8a6f2b7a002c008807302ba08042d8849f13e227bc3c9879b0f3226f46808bfb21120df4a6a89b316ba1d2c6de400b8016218c0078f7902ba00044738f89000612bc2f5812919f23ef499093cf0f6e044a007c00b10ce002c43180051eea002c0ae8003095e00042f5800f0a2e064c9e78377243d003e0058863000a00040ae8cfb06be3d12005c00b001e004c00a92cb000612bc000951521b600ba005c00f00261ac400a8b7b17fa000c000801100e600a45fd8031003e572c038839f143200bc4308bff00163b2c43d8c01147a362c79e93f916b900c60218bfc8053003c009801525962ff4014801f10b200be00780151de900a65bd800300020044039807114320a3c43090db0fc6167c7658c01202a056a00ac83d005e07a442c801500261ac441e802f03d20004482801f005200c401d8d768063004c45f86b12756193a014c2010026007c31980150d6201b400184af000220f401781e9120a00c40088073007200ec01493ab0aca20dc01a403b800240747368276807300546bb4035a0ba2df2017c0151ee900a610080130c66000c0088073170a303c623807113de) (ReplayFast.packedGroup 6 0x4c49f440f583421a32078c4b7096a1bfa05ad52b0b6902ae28f816480d30534034406580ca139c2d4847d01ea10ec055931f027d0286025805904bd023e3b6800701361dcc18c8774810b095412b875f0095020e921807c803306bc00c4047808e1d7c8ff829d04bd00ae04d8505023e02d40f940299a52340409b401981e217dc79940118e661cbc053400b868e04f2003c02b0072001c3bf800b005203fc00b808f047a013446a80830bde0044347800d01ee00642de401191aa021404385750fca0044411881f037a1d4c03182ea80331a3c6a884a7026a0c9c38b87110032090410f408391aa15c4af1800d0aea1a3a014c04d000e00a42ba8087001600e43bf811111aa216434b87e501fa062c411881f02a21d4c162806701060a540c3858b095205fc2aa4029800e00a400b808f8d260132014c029002d020e0338063030100a607f80d10072001c014801d026a0132014c0070efe00e401480a1011e020c07b815f03021494026868f0e2e1c4488e91d30405057e0d6815f032a103402640a180ce018c0c080a0805300e4003877f0cb619748ce80fd018e00a47db85e721f2056e2538d510b16169c0ff9208826b1a3c2a1408f82f605f4034400b8efe001c01c802901fe023c02688eb07fe22840068d79001605a4101911c81ff03f4068c8590099023e00388eb0072016c047808307f60134006803a811f001c01b803a80a3048c7db402b8296008e04580ff00a1001e07f81e9000e052c0ad401f8bee03cc0b985bb2af21fbc34780d0800f03fc0f4885901fe07a4003802311ae06d402b877f011e1d4401582e92292209c79687e7003a005c01c8a35003e131a015c05701161dfc0158017025706e401c402b814e1d44039806b022e04ac03680170e2607dc0158038825704441a2915b015321940f6408f81fe07a40038073004606d402b877f0116235c02d803b011e1d4c1748711104e147c8bf408f90ca07b404f807f0ba6044446b803907fe4084030806b146a226c65081150652456c036403b906e01e2003c023036a015c07f81e911ae1dfc01d80ff03d2001c09a8023036a015c42c877f007221941f6801711ae04340308a350d46226c9a382e1022a15fc03289810381001e07f81e9004606d402b885911ae1dfc0038673025204ac01d803900c335e40cd81d680770fb43a982e903321c42015c11500560fe2003c0ff03d2044404f8023036a015c42c808b0c661dfc00b886507da001c4a78a41007221dc06d811519520d4c1fc83910fce080c1844007804603fc0f4886503da044404f8633012e1e4402d81b500ae026c30e861f031e410c0038131038a037c1518211007601b406d8951147a28dc1eb81cb0072082c81081d5014e012c338403b80b6023c10f83f903c1008e00b80ff03d206d401188590116025c3c787910efe00ea00ac2a508fe17b415290f70a4a060c20b815f03ee005201dc0390222027c02b8859011618cc0978099013621940f6819d147a29044c389f500761d4c36081eb1d7201b407a91b9146a3edc2db806b000616fc0d283411e3a0f6c83a82b50d9500ee04f808b0c6602640f6819d147a25041cc812f00b6029c01d806d019235240ea86850b1601fc0b7806b000602a48e4806082df35cc9c88fb68077029c04f808b0c6607b40ce8a43121a28f44de8941062616b436781dd00d600ec062807f00820f7439c91bd08b1008e07f81e90046056e42c808a8047005c3bf81b501fe07a404b87910f1e008c03687f500ae07d403680970f1e1e4404f80ff03d204440398631025e02640da805701361dfc01c886503da067451e8a4113b227d40fd81f102b601ac08b81a51c32164c365867702dd056e1ab90d102b507ee03686bd00ad07d604f812f01321d4c3a8807f007207c603985d3014e16b40888631062621940f6819d147a290452189d9128227d4486859108d2117c97f815b00d6116424485331c31008e04f811100e618c404c809700ae026c1798ebd146e005c4a9803910ca07b40fa81f10ea61d44053802300fd07d608886310ce628d430f861d20860a8c09880de83e3027c039809922fa01ac75e8a3d13b2015c0ec91eb0b21008e04f85d3013204bc07d80c91d7a33446a48a3d018202e44ec902b004507ae23f871083c320e404a40ff91160132018c0ff013200c41a586c1014d07762f4848512ae4bfc56583cb0896019c0c141739f6a16dc8ab817283b316fc7da807683a709a408f41cd868a01aa0e4c6412c3507062138824836b013437c885901f906ae022809082df02f40ee411583720d241a988d7022a05ba0a5c0970f060242077c3dd02620e1a063c0c702961eec1f640c781de031c3d78684834f0d6c174902d086211220cfc04500d9066e3f28348832f28d407b9316832716fc63485b50d22045a0c8c5ef006e43bc00e418d80f60b047724189806e08f2052c353014905b62f7816c830f51bc34541838c2619b20c0c6130cdd05fe3098500827f184c09f417d8ca208020bdc64d040105e639887c710320286088804c80430084050416d91aa31d20b4c859051105967ee8586804b17ec01241618ea656020aec8c113b9056e1ab852282b3236453e40238046175201fc6a1007d055646b868882a7235c1a8411591aa04520a7c3552b75052e301831a829318c475441478ebe)) (q (ReplayFast.packedGroup 6 0xeac9df86a680431284251842700bd000e022804d033e044406880170072219401a800311aa1a4c02381030235000e02280d1009a067c01a806b0046218401c886503da01c44f789a1073e005c003809b0222027c319887b147a28dc4ec898712a63efc17c82fb1e3a01cc05681cf00fe012c0628021013204bc00181a509120f6c7198dcf025100860ea8861012e044433880a700c219cc01040358072005ca3780450072005c0dc80990046218443281ed00e226841cf805b000e025c04d8111025e027c01a916b0c663f4451e8a3f146e02b46a489d9130e28443ed80f900e63f3405c81a90e3a1f742a2812b014e070c091807f03b216448fc84610606076c08f412b8a6202e429e8b1f0a92119406f858d08a903e691c8fb701f235cc3508d508237049c08d41298abe0ad2093c5bf023215c40b540f98ea2121407c412582aa0d740dd82790d2d040e46b83ff01861a4c006810300c1047600685e70ae1046e01181ed00da01ac8ad8072820706cc475857d0d2a17bc37a40f98bda2b2ca8940d18012009c026804791aa005c01c85e728de15c400683ff0816011a061c8d507fe069c3f282f0808f10cc0614027808a01b4004804d004e04bc023801710c2001c04f8023022218cc07c8865190607b451f839f10f5011e004804500da013404f8023022218cc02b801710c2025c00381110046026c43281ed073e059443d80ad147a28dc6c58987008e42644a986ff03be117c91c807500d617a478e80b100fe078c1df846304b2188a013c045013e008c02681110c6601b402b800901a2218432b8a3d147e28dc6c589871422243c4a9802701f2026407d92a71a92029c0ef8097000e0444011805b00721f6c38d886500a21dd464881ed00d6099c27780fd245a047a013c097013e008c0888633013604a4013861f10ca07b4653812d0266079c0e840f990c2001c02b805b00723cf439583ff014e01fc816805f0bd212847ae40d1808a027c011804d022218cc02b800910c2195c51e8d8b130e005c0368861000e008c04b878d00da1c040ef86ff08be008c04d886503da044c1cf80ad00ea48e42f4806b00fe3c7405883bf08c6191200ac0d1002903d6068818281db034409d402781a2009a009c0d10025000e068800281d3034409340e781a20492070c0d10235035e068829e81ab034407c40d381a203a2066c0d101cd030606880e0801f0344007408d81a22602045c0d101a5021606883d480ef03441e940758b46169c31780ad02c900663478575030d00260688009008a026c045805700da01cc048879301ca014c02d888b022218e403a8039003222fc08d809710ca1f1c0f6839f10f628fc51b8a11121e05c406a87db1926047413380f480330344194808b00e6044431c805700b61e4c8b38873021228f46c589d91a323cf417b80a7002e462c00c8099068201ac091823d038500662df83ff003210ec08b84a1129501d6039809100da01d4068808b019a044431c80910f2621940f6839f02a2059203ac0d1011601cc088863900b61e4c036916710e628f46c58d190ad62194089404783ce4262017c2e70fdd00260688009008a022c02b806d00e6027c31f802f007201d406b80990192011c1a08e61014e04440358a3d13b2051a03ac0d100720c4c022808b00e6002404f863f00da026c20c804d111604444308865000e025c0f6839f10f628f451b89d9121e254c6e6806b037204a4013818f02e2187c29d93d502620ac403a402f81a2011404580730012027c31f806d00ae026c01780d7013203ec0218e61012e28fc5088047022203046e28d49017215ac0ef81e7128a078c648871b00b5011e06880450132002404f808b00da01cc06b863f1cc228f48be806b1b16010c003805703d2016c8b68f3d10664b5403f80a7038601e2017c04500e60024017811700ee04ac026402f80da013401c80d10222022c43281ed22b6006e03581b9002d0026022806d00e6057c01783290072002403f81190b8601e407688eb0376040c0c4400981a200bc01c804500da006c04c80c90682029c035813700123de200dc02f06520114036801b014e0d14026808d00d5006e475802f00720ca40af85bf0ebe011c214801b05d203740428149274a0a743f089a914d2111c213402f81a2057c022805b00e601b402b808b009a04444308639000e05a40538153023200bca37803882a703440368861000e022c03981110c72054c07d8165017e005c0358137007105a60688861000e022c529839f0151059617d8d4510f50216174801b11d60d6c0a480850436379c01b90ee808f011c214415f81a20114039806d011601340888861000e00e443281ed073e36cc05f814d829a01aa0a8c0bf00d600e40a6d46f002d011e1748373008d03061d88649018237120a4c1b307fa1122079c1cf00fd01ee0c6820300f50066079814900322c0c0d841498bee31a20a3c14900fe04fe0e18016817b001c2e58096803f044404f863100b636a403f8091025e026404d80970f8e37c409f81a3072e02f4035818d146a007a09fc631027e27bc4f68a0f02e219ec0d4413f8c6211a4261813e817b18c409681c9017a2764490413f835215e4a13413986aa07f404e807b027104de0a38188826b18ec98740ed81320d04064806b01da029a07fc341014e01ac028801681fb) (ReplayFast.packedGroup 6 0x16b400280a700121cb4a2b806b1d260d2c0d295b914c2117c0778531045224ec4d9810f0b7e17842d38177015a188c0518104800b0114007802301320134430886503da0e640038111013e18cc0978873148227d451e89411b16015c04b805b000a020c03581a5004a01fc02580c50e56122471991cf01e219cc0ea80bf0122059c0568077020e03249fe80e30432474c2de807d094a1a3a012c0830bd20092011c017009a008c01c4005800a0382004c0090071034e022807300fe04646d4407b8bce033403d40818bce03340698081011a01ea001c1390005007e00f8002806300c400140e783ba000a070c50f0005005600a8002800b001400140dd8242000a049c0930005036e15d800281b30fe400140d7845e000a019c0330005034e421800281a3053c001407d80fa000a052c0a5000503369a880028197506c00140c985ca000a061d3df000503069f28002817f4dfc00140bb8526000a05cc33d000502d693f80028163475c00140aba1a2000a050ccf1000502761a98002813703640014091861a000a047c3c1000502360ff8002810f07f4001408586ce000a041c355000502062ca800280a3045c08c805101b9009600182450d1e26a493f81970641006e012801a80f7179c93d4075825a18ec1cb91a480e3000c1a9809d07f1006e00188d906a60ffc1fc8cf10036029404e91d70d522aac0a481fd0406120c8928087058612b492088a080db06ec2f983e480d3000c0dd836911b20ffc0528aaa80cf000c2f38cef01ee168c9a880ab01cd01962fd869319de03dc4ab910b224202d2012c00311b2006c35480670049017e0e380028033235400c811c80a31a4c46a802902d900de36080028057000c1ab8111002a032a014c16b0bde15c2013c003004e17fc46a8693054a29d42da4027800603649968491053649ba011c00311ae0ffc1fc8cf1022a03dc0868de68037000c1a9806307864feca3e82ec8027000c0fc81ef233a01a2005c00306aa179c2b8902d010200dc00e865900ca16d42b784a5087e020a004c00300f64cb2001c039002e01140018023001203ec04c804d033e044406a800b00e6192c51e898700261a4c11e8dab00d5004e001800901aa0114011804d033e0264088800b00e6192c51f8e5d147a276402d8091013e218487e814b012e034c035803d0386029a005c009008a0264026819f001603241a080a700a201aa005c04500b6000c0488023001203ec026819f0222035400588650d2607b47db806b10c2052c04b80e90182044c3e38269147e02c405d8a11011d002e022805b00060244011800901f601340cf811101aa027c01388610c66025c6e28179015a03ca004c017008a008c036802b007200a4026886503da0e7c0018861029623641ff811100120ca4349946f114201ac005805f0e8e029c90580731bce10ec05f84a5032636ca004c04500b600a401580390652000c00480e507fe004c00580a71352006c02c804b106e56fc03c821b00c31a4c2f385712631006e0158039008a0394009800b014e00a400b86930035004e022802300da00ac01c80290006039443281ed073e024402d8861012e1f1c46c83ff00ae1e4c0298329037605644bd8013058e3b8a014c017005600e402683ff0652011401480731f52011404f8023022218cc001808b00da01ac87e89d910ca28f406d4029809a011404f802300b6000c048802900fe00d60bc802f90c2025a014c0450046000c045809f009a0444319802910ca036c51e898700da07b41cf81cf090a17a4056895715960bfc07a81d50a521c5a014c045013e008c02681110c66000c045802b012201b402b80530f26459c014845f1432005c022806d00ae000c04881110046016c22081e5014e07543c98053001200ac01c8329198600d403f802f014100d6015803907fe0ca421d85e9065900ae0268111008a01b40118003002e00e41ff802b10c22194a37814b03da01ac1cf803500be01cc31c80bf02c9017e46c86931142000c67785e70b6a154470187ef039e0ae44f090c0806b0114011806d002e0134015886503da0e7c01c83ff0d26218404b80030296024400480570bce493403a85b5014e115c02f402b808a016c026811100060244036809b0046022c04f86330086052c04b88651e0e044c3e381ed147e28dc1cf8a1102e203a479b87db0cf6099c131826909d213bc015402f858e23d2010cf0710e618e45fc401b8bde00842da40138006033445180e107fe2194555883f088a0b8c0098697005e0212005d3d3039a01b2001c003007201340cf801b0016011404c83410299002e00d804d033e000c01c80c3024a04f400581cc8037000c01c804d10c221940cf8111003655ec07681410192026407d812f0136027c04b800703da029c1a08cc10c6601ac51e8a3f146e2764508890f0fb603f409f807f106e01e4091805103b201cc7ff8db3026a164417b81a908c21c7c3ee811f04d2072a00dc035000600e4026819f00c204f400583450035018600180390652235c1ff886505d23ff4224808d02c6058201ac04d033e000c01c8009006a55ec06480ff013100d60018039009a2184432819f02220ca446b83ff008a008c02d809f000e07b402b8633073e21ec51e8d8b1e7a029c1748ffd089202340b180d7006a06fc0c28320806b0ba446b81b902aa))) (q (q (ReplayFast.packedGroup 5 0x1534058936b0aa23dba004c001009a001406d80090066006a004c005009a005c04e80db022201c407384850bd2402407580c30125001600b800f000e0004022805300b6010c04b87c702960134088800900fe28ac04f88d90d2601b400285e700de00b404780390002236404e83ff014a110a004c03900120134050805f01ee030400585ef1295002e0228007001e0004053805300ae016c02180970f8e052c0268111013e022c319943b2a8e155c22f81008013003c003804500020134029805b0086025c3e3814b02220214004807f1456027c46c88650d2601b400285e7001601bc009908523a20242002c001008a014c02b8043012e01340888073021204640024009800e0004022805300ae016c02180970f8e013401c80450002003c0038143012e052c0888865014240b401281ed01ee01cc0c88639013e022c01080b7146e19ec0b84007835600060008016800b003c31c8da480030114007804d000a2354011809900b6218404b800702221a4c43281ed073200340048073000218e451e8a3f146e290c4ec894112da28444a98039006e51bc0148127014e01ac03f8db30b220d2c020873900ea47e40598461002a04c40ba861e802b050c3ed81a9036e1f7416c823680130034026800511aa21943498023018e01ec2f380090032018c3d785b5081e056a006c00f008a008c026800511aa1a4c02d8861000e044402b800d00e618e401c946f0052034a006c04d008e0012004c04d000a235434985e7019a00b4432802301360514013803f02e602ec575800c800b005c01c8045001e013443080070222016c04b8015004604bc0108a3f14221f6c521890d148227d451b8953121e01cc002809f0c6602644328037005607b4053806b00a20e641a595b914c20694234800906990056022800f009a0014088809f0c66008c097809910c2001c00a806b00620254054800f269657a2018c045001e008c04c809f034a0014018804d022218cc097805b10c2025c0038865006e07b405395e9073228fc51b8a431422243c4a9890d0fb63214adc8a6101de00261688143008a002427780df025a055c1c580af03a5002631183830eed001601c8045001e0134430800700b6015c04f800500e645b403f886503da002402f8016801301140078143009a2184003805b00ae027c011812f000a01cc8b68111012e18cc4398a3f14221f6c52089f5147a276404c87f500d601440d281c9009e11a406781a9139a1f7428240058072005c022800f00460264026886110ca07b41cc83130b12001c088805b012e027c319812f10e628fc50887db1486243451b8953121e28f44a08d8b00ae) (ReplayFast.packedGroup 4 0x374026805b001601fc39880050132179c033807b0ae203343178659011a06f488b8395014e225404180b913520202005c001000e003c022804d0012001404c80d500b6036c053801105ae002c43080bd1432340443291e103d9002e0228001001e21840a540098002003c0038045000a0354029805b00ae03940888009001a002c0538793013221940f6801316250036022800f000e015c0398109091d002e000804501ca002c006800900b2035c02580d100c2005a006c00f000e0114004807f01ca016c01a809e8013005c0008045001e001c00480a7001a0154072811100ae1e4c02980050132035402f85ef00920054039863910e6459c51f845f1cba568427040158002003c00380450012029c00680e500be015c3c98053000a026402d886500ca07b4317911700271f1c017400d8002001c022800f000a0264072811100b6015c418879301aa027c26f8a3f1cba00f40854009808a039400480170016020c0c8840d0111002e20580b48013005c00780070002011400280570f26014c072805f004a2184039811710ca007c0f640058072003c0008007008a00140218097009a016c04e83ff01b2002403f8179013e2364005805d0156087c16188a10d2600ea005c00111b202741ff80a5029201a4050902d05e2021c06589a9003a)) (q (ReplayFast.packedGroup 1 0x1cc3158a3f1cba010c04b883702ba01e400180a6800300040078007008a07b4005807f00b6010c0a580970f8e05e404f803b001e001c00080450012) (ReplayFast.packedGroup 0 0x39009a21940078007008a01340888009000a026402d81ed0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464782 : (runProg 6 (evenMask 217) (s2464782,get4 s2464782 0) p2464782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1329 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  intro h58 h59 h115 h122 h125
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2464782 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2880,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z892,Z3780,Z892,Z892⟩,⟨Z1569,Z4119,Z1569,Z1569⟩,Z2263⟩,⟨⟨(R u71 Z310 71),(R u125 Z3187 125),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1067 6),Z3926,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1730,Z2389⟩,⟨⟨Z528,Z3323,Z528,Z528⟩,⟨(R Z1295 u58 58),Z3991,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z1903 u69 69),(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z709,Z3550,Z709,Z709⟩,⟨Z1428,Z4055,Z1428,Z1428⟩,Z2060,Z2754⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2907,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z950 u115 115),Z3831,(R Z950 u115 115),(R Z950 u115 115)⟩,⟨Z1611,Z4135,Z1611,Z1611⟩,(R Z2300 u61 61)⟩,⟨⟨(R u1 Z373 1),(R Z3262 u123 123),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1105,Z3943,Z1105,Z1105⟩,Z1774,Z2425⟩,⟨⟨Z577,Z3380,Z577,Z577⟩,⟨(R (R Z1371 u89 89) u123 123),Z4007,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u70 Z1946 70),Z2613⟩,⟨⟨Z752,Z3615,Z752,Z752⟩,⟨Z1490,(R Z4071 u115 115),Z1490,Z1490⟩,Z2161,Z2776⟩⟩,⟨⟨⟨Z161,(R u59 Z3061 59),Z161,Z161⟩,⟨Z981,Z3878,Z981,Z981⟩,⟨Z1634,Z4151,Z1634,Z1634⟩,Z2342⟩,⟨⟨Z440,Z3279,Z440,Z440⟩,⟨(R u71 Z1153 71),Z3959,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1826,Z2450⟩,⟨⟨Z633,Z3434,Z633,Z633⟩,⟨Z1387,Z4023,Z1387,Z1387⟩,(R u71 Z1988 71),Z2661⟩,⟨⟨Z789,Z3658,Z789,Z789⟩,⟨Z1518,Z4087,Z1518,Z1518⟩,Z2224,Z2804⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u125 (R u121 Z3142 121) 125),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1008,Z3910,Z1008,Z1008⟩,⟨Z1695,Z4167,Z1695,Z1695⟩,Z2371⟩,⟨⟨Z472,Z3304,Z472,Z472⟩,⟨Z1198,Z3975,Z1198,Z1198⟩,Z1851,Z2472⟩,⟨⟨(R u70 Z670 70),Z3491,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1409,Z4039,Z1409,Z1409⟩,Z2023,Z2693⟩,⟨⟨Z856,Z3733,Z856,Z856⟩,⟨Z1539,Z4103,Z1539,Z1539⟩,Z2241,Z2835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2884,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z898,Z3787,Z898,Z898⟩,⟨Z1575,Z4123,Z1575,Z1575⟩,Z2267⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3210 u122 122),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1076 6),Z3930,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1741,Z2396⟩,⟨⟨Z550,Z3335,Z550,Z550⟩,⟨(R (R Z1317 u89 89) u122 122),Z3995,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u6 Z1914 6),Z2579⟩,⟨⟨(R u71 Z721 71),Z3568,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R Z1452 u61 61),Z4059,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2117,Z2758⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u59 (R u57 Z3000 57) 59),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z963,Z3860,Z963,Z963⟩,⟨Z1615,Z4139,Z1615,Z1615⟩,(R u125 Z2316 125)⟩,⟨⟨(R u65 Z405 65),Z3267,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1120 7),Z3947,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1796 u115 115),Z2431⟩,⟨⟨Z583,Z3386,Z583,Z583⟩,⟨Z1375,Z4011,Z1375,Z1375⟩,(R u70 Z1951 70),Z2649⟩,⟨⟨Z761,Z3619,Z761,Z761⟩,⟨Z1494,Z4075,Z1494,Z1494⟩,(R (R Z2168 u105 105) u122 122),Z2786⟩⟩,⟨⟨⟨Z188,Z3097,Z188,Z188⟩,⟨Z988,Z3882,Z988,Z988⟩,⟨Z1638,(R Z4155 u115 115),Z1638,Z1638⟩,Z2348⟩,⟨⟨Z448,Z3283,Z448,Z448⟩,⟨Z1167,Z3963,Z1167,Z1167⟩,Z1831,Z2460⟩,⟨⟨(R u6 Z642 6),Z3441,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1391,Z4027,Z1391,Z1391⟩,(R u71 Z1997 71),Z2665⟩,⟨⟨(R u1 Z798 1),Z3665,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1523,Z4091,Z1523,Z1523⟩,Z2228,Z2808⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u125 (R u121 Z3149 121) 125),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1022,Z3914,Z1022,Z1022⟩,Z1701,Z2377⟩,⟨⟨Z500,Z3309,Z500,Z500⟩,⟨Z1207,Z3979,Z1207,Z1207⟩,Z1860,Z2477⟩,⟨⟨(R u70 Z677 70),Z3501,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1413,Z4043,Z1413,Z1413⟩,Z2034,(R Z2697 u115 115)⟩,⟨⟨Z866,Z3754,Z866,Z866⟩,⟨Z1544,(R Z4107 u115 115),Z1544,Z1544⟩,Z2251,Z2847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2892,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z911,Z3806,Z911,Z911⟩,⟨Z1582,Z4127,Z1582,Z1582⟩,Z2275⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u125 Z3239 125),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1089 70),Z3934,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1745,Z2413⟩,⟨⟨Z554,Z3351,Z554,Z554⟩,⟨(R Z1321 u122 122),Z3999,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1921 6),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 Z730 71),Z3589,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1481,Z4063,Z1481,Z1481⟩,(R (R Z2138 u41 41) u58 58),Z2762⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u59 (R u57 Z3010 57) 59),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z973,Z3864,Z973,Z973⟩,⟨Z1620,Z4143,Z1620,Z1620⟩,Z2330⟩,⟨⟨Z424,Z3271,Z424,Z424⟩,⟨(R u7 Z1130 7),Z3951,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1800,Z2435⟩,⟨⟨Z596,Z3415,Z596,Z596⟩,⟨Z1379,Z4015,Z1379,Z1379⟩,(R u7 Z1965 7),Z2653⟩,⟨⟨Z772,Z3633,Z772,Z772⟩,⟨Z1500,Z4079,Z1500,Z1500⟩,Z2205,Z2793⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3101 u122 122) u123 123),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z993,Z3900,Z993,Z993⟩,⟨(R u1 Z1647 1),Z4159,(R u1 Z1647 1),(R u1 Z1647 1)⟩,Z2359⟩,⟨⟨Z454,Z3296,Z454,Z454⟩,⟨Z1174,(R Z3967 u115 115),Z1174,Z1174⟩,Z1837,Z2464⟩,⟨⟨(R u6 Z650 6),Z3458,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1395,Z4031,Z1395,Z1395⟩,(R u71 Z2003 71),Z2685⟩,⟨⟨(R u65 Z830 65),Z3692,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1530,Z4095,Z1530,Z1530⟩,Z2233,Z2812⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3172,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1037,Z3918,Z1037,Z1037⟩,Z1710,Z2381⟩,⟨⟨Z507,Z3314,Z507,Z507⟩,⟨Z1214,Z3983,Z1214,Z1214⟩,(R Z1874 u5 5),Z2484⟩,⟨⟨(R u7 Z691 7),Z3514,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1417,Z4047,Z1417,Z1417⟩,Z2040,Z2710⟩,⟨⟨Z875,Z3760,Z875,Z875⟩,⟨Z1549,Z4111,Z1549,Z1549⟩,Z2255,(R Z2857 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2898,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z926,Z3827,Z926,Z926⟩,⟨Z1587,Z4131,Z1587,Z1587⟩,Z2285⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3247,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1099 70),Z3938,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1752,Z2418⟩,⟨⟨Z566,Z3373,Z566,Z566⟩,⟨Z1354,(R Z4003 u115 115),Z1354,Z1354⟩,(R u70 Z1938 70),(R Z2593 u122 122)⟩,⟨⟨Z745,Z3608,Z745,Z745⟩,⟨Z1485,Z4067,Z1485,Z1485⟩,(R Z2143 u58 58),Z2767⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u59 (R u57 Z3014 57) 59),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z977,Z3874,Z977,Z977⟩,⟨Z1624,(R Z4147 u115 115),Z1624,Z1624⟩,Z2335⟩,⟨⟨Z431,Z3275,Z431,Z431⟩,⟨(R u71 Z1146 71),Z3955,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1820,Z2443⟩,⟨⟨Z613,Z3424,Z613,Z613⟩,⟨Z1383,Z4019,Z1383,Z1383⟩,(R u7 Z1973 7),Z2657⟩,⟨⟨Z781,Z3652,Z781,Z781⟩,⟨Z1510,Z4083,Z1510,Z1510⟩,(R (R Z2220 u105 105) u123 123),Z2800⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u125 (R u121 Z3132 121) 125),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1000,Z3906,Z1000,Z1000⟩,⟨(R u65 Z1673 65),Z4163,(R u65 Z1673 65),(R u65 Z1673 65)⟩,Z2366⟩,⟨⟨Z463,Z3300,Z463,Z463⟩,⟨Z1184,Z3971,Z1184,Z1184⟩,Z1847,Z2468⟩,⟨⟨(R u70 Z661 70),Z3477,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1405,Z4035,Z1405,Z1405⟩,Z2016,Z2689⟩,⟨⟨Z849,Z3710,Z849,Z849⟩,⟨Z1535,Z4099,Z1535,Z1535⟩,Z2237,Z2817⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z3182 u61 61),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1054 u69 69),Z3922,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1721,Z2385⟩,⟨⟨Z521,Z3319,Z521,Z521⟩,⟨(R (R Z1291 u25 25) u58 58),Z3987,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,Z1883,Z2541⟩,⟨⟨(R u7 Z701 7),Z3524,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1421,Z4051,Z1421,Z1421⟩,Z2049,(R (R Z2726 u49 49) u61 61)⟩,⟨⟨Z882,Z3764,Z882,Z882⟩,⟨Z1564,Z4115,Z1564,Z1564⟩,Z2259,Z2862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2881,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z894,Z3782,Z894,Z894⟩,⟨Z1570,Z4120,Z1570,Z1570⟩,Z2264⟩,⟨⟨(R u71 Z311 71),(R u125 Z3193 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1069 6),(R Z3927 u115 115),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1731,Z2392⟩,⟨⟨Z545,Z3327,Z545,Z545⟩,⟨Z1306,Z3992,Z1306,Z1306⟩,Z1905,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨(R u71 Z714 71),Z3563,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1442,Z4056,Z1442,Z1442⟩,Z2061,Z2755⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2909,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z951,Z3832,Z951,Z951⟩,⟨Z1612,Z4136,Z1612,Z1612⟩,(R (R Z2301 u41 41) u61 61)⟩,⟨⟨(R u1 Z379 1),Z3264,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1110,Z3944,Z1110,Z1110⟩,Z1777,Z2427⟩,⟨⟨Z578,Z3382,Z578,Z578⟩,⟨(R (R Z1372 u89 89) u123 123),Z4008,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u70 Z1947 70),(R Z2617 u49 49)⟩,⟨⟨Z755,Z3616,Z755,Z755⟩,⟨Z1491,Z4072,Z1491,Z1491⟩,(R (R Z2164 u105 105) u122 122),Z2780⟩⟩,⟨⟨⟨Z162,(R Z3078 u58 58),Z162,Z162⟩,⟨Z984,Z3879,Z984,Z984⟩,⟨Z1635,Z4152,Z1635,Z1635⟩,Z2343⟩,⟨⟨Z442,Z3280,Z442,Z442⟩,⟨(R u71 Z1155 71),Z3960,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1828,Z2456⟩,⟨⟨(R u6 Z635 6),Z3436,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1388,Z4024,Z1388,Z1388⟩,(R u71 Z1991 71),Z2662⟩,⟨⟨Z790,Z3660,Z790,Z790⟩,⟨Z1519,Z4088,Z1519,Z1519⟩,Z2225,Z2805⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u125 (R u121 Z3143 121) 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1013,Z3911,Z1013,Z1013⟩,Z1696,Z2372⟩,⟨⟨Z474,Z3305,Z474,Z474⟩,⟨Z1200,Z3976,Z1200,Z1200⟩,Z1852,Z2473⟩,⟨⟨(R u70 Z673 70),Z3495,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1410,Z4040,Z1410,Z1410⟩,Z2025,(R Z2694 u115 115)⟩,⟨⟨Z858,Z3735,Z858,Z858⟩,⟨Z1540,Z4104,Z1540,Z1540⟩,Z2242,Z2836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2885,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z902,Z3789,Z902,Z902⟩,⟨Z1578,Z4124,Z1578,Z1578⟩,Z2268⟩,⟨⟨Z315,Z3211,Z315,Z315⟩,⟨(R u6 Z1077 6),Z3931,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1742,Z2398⟩,⟨⟨Z551,Z3337,Z551,Z551⟩,⟨(R (R Z1318 u89 89) u122 122),Z3996,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u6 Z1915 6),Z2580⟩,⟨⟨(R u71 Z723 71),Z3569,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R (R Z1453 u25 25) u61 61),Z4060,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2128,Z2759⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u59 (R u57 Z3001 57) 59),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z964,Z3861,Z964,Z964⟩,⟨Z1616,Z4140,Z1616,Z1616⟩,(R u125 Z2318 125)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3268,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1122 7),Z3948,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1797 u115 115),Z2432⟩,⟨⟨Z584,Z3388,Z584,Z584⟩,⟨Z1376,Z4012,Z1376,Z1376⟩,Z1952,Z2650⟩,⟨⟨Z768,Z3620,Z768,Z768⟩,⟨Z1496,Z4076,Z1496,Z1496⟩,(R Z2169 u122 122),Z2790⟩⟩,⟨⟨⟨Z189,Z3098,Z189,Z189⟩,⟨Z990,Z3886,Z990,Z990⟩,⟨Z1639,(R Z4156 u115 115),Z1639,Z1639⟩,Z2356⟩,⟨⟨Z450,Z3284,Z450,Z450⟩,⟨Z1168,Z3964,Z1168,Z1168⟩,Z1833,Z2461⟩,⟨⟨(R u6 Z644 6),Z3446,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1392,Z4028,Z1392,Z1392⟩,(R u71 Z1999 71),Z2666⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3670,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1525,Z4092,Z1525,Z1525⟩,Z2229,Z2809⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u125 (R u121 Z3150 121) 125),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1025 u5 5),Z3915,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1704,Z2378⟩,⟨⟨Z503,Z3310,Z503,Z503⟩,⟨Z1210,Z3980,Z1210,Z1210⟩,Z1863,Z2479⟩,⟨⟨(R u70 Z679 70),Z3509,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1414,Z4044,Z1414,Z1414⟩,Z2035,(R Z2698 u115 115)⟩,⟨⟨Z868,Z3756,Z868,Z868⟩,⟨Z1545,Z4108,Z1545,Z1545⟩,Z2252,(R Z2853 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2895,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z919,Z3817,Z919,Z919⟩,⟨Z1583,Z4128,Z1583,Z1583⟩,Z2276⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u125 Z3240 125),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1091 70),Z3935,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1746,Z2414⟩,⟨⟨Z556,Z3352,Z556,Z556⟩,⟨Z1322,Z4000,Z1322,Z1322⟩,(R u6 Z1923 6),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u71 Z732 71),Z3591,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1482,Z4064,Z1482,Z1482⟩,(R (R Z2140 u41 41) u58 58),Z2764⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u59 (R u57 Z3011 57) 59),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z974,Z3866,Z974,Z974⟩,⟨Z1621,Z4144,Z1621,Z1621⟩,Z2332⟩,⟨⟨Z425,Z3272,Z425,Z425⟩,⟨(R u71 Z1139 71),Z3952,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1811,Z2437⟩,⟨⟨Z599,Z3417,Z599,Z599⟩,⟨Z1380,Z4016,Z1380,Z1380⟩,(R u7 Z1967 7),Z2654⟩,⟨⟨Z775,Z3635,Z775,Z775⟩,⟨Z1502,Z4080,Z1502,Z1502⟩,Z2214,Z2794⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3102 u122 122) u123 123),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z994,Z3901,Z994,Z994⟩,⟨(R u1 Z1653 1),Z4160,(R u1 Z1653 1),(R u1 Z1653 1)⟩,Z2360⟩,⟨⟨Z457,Z3297,Z457,Z457⟩,⟨Z1176,(R Z3968 u115 115),Z1176,Z1176⟩,Z1839,Z2465⟩,⟨⟨(R u6 Z651 6),Z3462,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1402,Z4032,Z1402,Z1402⟩,(R u71 Z2004 71),Z2686⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3696,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1531,(R Z4096 u115 115),Z1531,Z1531⟩,Z2234,Z2813⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R Z3179 u58 58) u61 61),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1043,Z3919,Z1043,Z1043⟩,Z1715,Z2382⟩,⟨⟨Z510,Z3316,Z510,Z510⟩,⟨Z1269,Z3984,Z1269,Z1269⟩,(R Z1875 u5 5),Z2485⟩,⟨⟨(R u7 Z694 7),Z3515,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1418,Z4048,Z1418,Z1418⟩,Z2042,(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z876,Z3761,Z876,Z876⟩,⟨Z1550,Z4112,Z1550,Z1550⟩,Z2256,(R Z2858 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2899,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z929,Z3828,Z929,Z929⟩,⟨Z1597,Z4132,Z1597,Z1597⟩,Z2291⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u125 Z3251 125),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1100 70),Z3940,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1754,Z2419⟩,⟨⟨Z567,Z3375,Z567,Z567⟩,⟨Z1356,(R Z4004 u115 115),Z1356,Z1356⟩,(R u70 Z1940 70),(R u59 Z2599 59)⟩,⟨⟨Z746,Z3611,Z746,Z746⟩,⟨Z1486,Z4068,Z1486,Z1486⟩,Z2154,Z2768⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u59 (R u57 Z3015 57) 59),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z978,Z3875,Z978,Z978⟩,⟨Z1627,Z4148,Z1627,Z1627⟩,Z2336⟩,⟨⟨Z433,Z3276,Z433,Z433⟩,⟨(R u71 Z1148 71),Z3956,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1823,Z2444⟩,⟨⟨(R Z627 u69 69),Z3425,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1384,Z4020,Z1384,Z1384⟩,(R u7 Z1974 7),Z2658⟩,⟨⟨Z784,Z3653,Z784,Z784⟩,⟨Z1512,(R Z4084 u115 115),Z1512,Z1512⟩,(R Z2221 u123 123),Z2801⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u125 (R u121 Z3136 121) 125),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1001,Z3907,Z1001,Z1001⟩,⟨(R u65 Z1679 65),Z4164,(R u65 Z1679 65),(R u65 Z1679 65)⟩,Z2367⟩,⟨⟨Z466,Z3301,Z466,Z466⟩,⟨Z1186,Z3972,Z1186,Z1186⟩,Z1848,Z2469⟩,⟨⟨(R u70 Z664 70),Z3481,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1406,Z4036,Z1406,Z1406⟩,Z2017,Z2690⟩,⟨⟨Z850,Z3712,Z850,Z850⟩,⟨Z1536,Z4100,Z1536,Z1536⟩,Z2238,Z2818⟩⟩,⟨⟨⟨(R u71 Z303 71),(R (R Z3183 u58 58) u61 61),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1057,Z3923,Z1057,Z1057⟩,Z1722,Z2386⟩,⟨⟨Z522,Z3320,Z522,Z522⟩,⟨(R (R Z1292 u25 25) u58 58),Z3988,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,Z1890,Z2557⟩,⟨⟨(R u7 Z703 7),Z3531,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1422,Z4052,Z1422,Z1422⟩,Z2051,(R u125 Z2734 125)⟩,⟨⟨Z884,Z3775,Z884,Z884⟩,⟨Z1565,Z4116,Z1565,Z1565⟩,Z2260,Z2863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2882,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z896,Z3783,Z896,Z896⟩,⟨Z1571,Z4121,Z1571,Z1571⟩,Z2265⟩,⟨⟨(R u71 Z312 71),Z3199,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1073 6),(R Z3928 u115 115),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1733,Z2394⟩,⟨⟨Z548,Z3331,Z548,Z548⟩,⟨Z1307,Z3993,Z1307,Z1307⟩,(R u6 Z1909 6),(R (R Z2566 u49 49) u58 58)⟩,⟨⟨(R u71 Z717 71),Z3564,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R (R Z1450 u25 25) u61 61),(R Z4057 u115 115),(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2062,Z2756⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2910,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z952,Z3854,Z952,Z952⟩,⟨Z1613,Z4137,Z1613,Z1613⟩,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨(R u65 Z396 65),Z3265,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1113 7),Z3945,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1783,Z2429⟩,⟨⟨Z579,Z3384,Z579,Z579⟩,⟨(R Z1373 u123 123),Z4009,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1949 70),Z2647⟩,⟨⟨Z758,Z3617,Z758,Z758⟩,⟨Z1492,Z4073,Z1492,Z1492⟩,(R (R Z2166 u105 105) u122 122),Z2784⟩⟩,⟨⟨⟨Z164,Z3095,Z164,Z164⟩,⟨Z986,Z3880,Z986,Z986⟩,⟨Z1636,(R Z4153 u115 115),Z1636,Z1636⟩,Z2345⟩,⟨⟨Z443,Z3281,Z443,Z443⟩,⟨(R u71 Z1156 71),Z3961,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1829,Z2458⟩,⟨⟨(R u6 Z638 6),Z3437,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1389,Z4025,Z1389,Z1389⟩,(R u71 Z1993 71),Z2663⟩,⟨⟨Z792,Z3661,Z792,Z792⟩,⟨Z1520,Z4089,Z1520,Z1520⟩,Z2226,Z2806⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u125 (R u121 Z3144 121) 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1015,Z3912,Z1015,Z1015⟩,Z1698,Z2374⟩,⟨⟨Z481,Z3307,Z481,Z481⟩,⟨Z1202,Z3977,Z1202,Z1202⟩,Z1854,Z2474⟩,⟨⟨(R u70 Z674 70),Z3498,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1411,Z4041,Z1411,Z1411⟩,Z2028,(R Z2695 u115 115)⟩,⟨⟨Z860,Z3737,Z860,Z860⟩,⟨Z1541,Z4105,Z1541,Z1541⟩,Z2243,Z2840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2886,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z905,Z3801,Z905,Z905⟩,⟨Z1579,Z4125,Z1579,Z1579⟩,Z2269⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u59 Z3217 59),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1079,Z3932,Z1079,Z1079⟩,Z1743,Z2407⟩,⟨⟨Z552,Z3339,Z552,Z552⟩,⟨(R (R Z1319 u89 89) u122 122),Z3997,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u6 Z1918 6),Z2583⟩,⟨⟨(R u71 Z726 71),Z3570,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u125 Z1458 125),Z4061,(R u125 Z1458 125),(R u125 Z1458 125)⟩,Z2132,Z2760⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u59 (R u57 Z3002 57) 59),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z970,Z3862,Z970,Z970⟩,⟨Z1617,(R Z4141 u115 115),Z1617,Z1617⟩,(R Z2324 u105 105)⟩,⟨⟨Z421,Z3269,Z421,Z421⟩,⟨(R u7 Z1124 7),Z3949,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1798 u115 115),Z2433⟩,⟨⟨Z590,Z3412,Z590,Z590⟩,⟨Z1377,Z4013,Z1377,Z1377⟩,Z1958,Z2651⟩,⟨⟨Z769,Z3627,Z769,Z769⟩,⟨Z1497,Z4077,Z1497,Z1497⟩,Z2170,Z2791⟩⟩,⟨⟨⟨Z190,(R (R Z3099 u122 122) u123 123),Z190,Z190⟩,⟨Z991,Z3896,Z991,Z991⟩,⟨Z1640,(R Z4157 u115 115),Z1640,Z1640⟩,Z2357⟩,⟨⟨Z451,Z3291,Z451,Z451⟩,⟨Z1170,Z3965,Z1170,Z1170⟩,Z1835,Z2462⟩,⟨⟨(R u6 Z647 6),Z3454,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1393,Z4029,Z1393,Z1393⟩,(R u71 Z2000 71),Z2667⟩,⟨⟨(R u65 Z821 65),Z3689,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1526,Z4093,Z1526,Z1526⟩,Z2230,Z2810⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u125 Z3155 125),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1027 u5 5),Z3916,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1705,Z2379⟩,⟨⟨Z504,Z3312,Z504,Z504⟩,⟨Z1212,Z3981,Z1212,Z1212⟩,Z1866,Z2482⟩,⟨⟨Z686,Z3510,Z686,Z686⟩,⟨Z1415,Z4045,Z1415,Z1415⟩,Z2038,Z2700⟩,⟨⟨Z870,Z3758,Z870,Z870⟩,⟨Z1546,Z4109,Z1546,Z1546⟩,Z2253,(R Z2854 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2896,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z921,Z3823,Z921,Z921⟩,⟨Z1584,Z4129,Z1584,Z1584⟩,Z2278⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u125 Z3241 125),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1095 70),Z3936,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1749,Z2415⟩,⟨⟨Z557,Z3353,Z557,Z557⟩,⟨(R u59 Z1329 59),Z4001,(R u59 Z1329 59),(R u59 Z1329 59)⟩,(R u6 Z1925 6),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z735,Z3596,Z735,Z735⟩,⟨Z1483,Z4065,Z1483,Z1483⟩,(R (R Z2141 u41 41) u58 58),Z2765⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u59 (R u57 Z3012 57) 59),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z975,Z3868,Z975,Z975⟩,⟨Z1622,Z4145,Z1622,Z1622⟩,Z2333⟩,⟨⟨Z427,Z3273,Z427,Z427⟩,⟨(R u71 Z1142 71),Z3953,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1812,Z2440⟩,⟨⟨(R Z601 u5 5),Z3420,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1381,Z4017,Z1381,Z1381⟩,(R u7 Z1968 7),Z2655⟩,⟨⟨Z777,Z3641,Z777,Z777⟩,⟨Z1508,Z4081,Z1508,Z1508⟩,(R (R Z2217 u105 105) u123 123),Z2796⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3103 u123 123),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z998,Z3902,Z998,Z998⟩,⟨(R (R Z1661 u41 41) u49 49),Z4161,(R (R Z1661 u41 41) u49 49),(R (R Z1661 u41 41) u49 49)⟩,Z2361⟩,⟨⟨Z459,Z3298,Z459,Z459⟩,⟨Z1178,Z3969,Z1178,Z1178⟩,Z1840,Z2466⟩,⟨⟨(R u6 Z653 6),Z3467,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1403,Z4033,Z1403,Z1403⟩,Z2005,Z2687⟩,⟨⟨Z845,Z3707,Z845,Z845⟩,⟨Z1532,Z4097,Z1532,Z1532⟩,Z2235,Z2814⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3180 u58 58) u61 61),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1051 u69 69),Z3920,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1716,Z2383⟩,⟨⟨Z516,Z3317,Z516,Z516⟩,⟨Z1280,Z3985,Z1280,Z1280⟩,Z1879,Z2486⟩,⟨⟨(R u7 Z695 7),Z3517,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1419,Z4049,Z1419,Z1419⟩,Z2045,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z878,Z3762,Z878,Z878⟩,⟨Z1559,Z4113,Z1559,Z1559⟩,Z2257,Z2859⟩⟩⟩,⟨⟨⟨⟨Z35,Z2904,Z35,Z35⟩,⟨Z935,Z3829,Z935,Z935⟩,⟨Z1609,Z4133,Z1609,Z1609⟩,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨Z368,(R u125 Z3252 125),Z368,Z368⟩,⟨(R u70 Z1102 70),Z3941,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1768,Z2420⟩,⟨⟨Z568,Z3376,Z568,Z568⟩,⟨Z1365,Z4005,Z1365,Z1365⟩,(R u70 Z1941 70),(R u59 Z2611 59)⟩,⟨⟨Z749,Z3613,Z749,Z749⟩,⟨Z1487,Z4069,Z1487,Z1487⟩,Z2156,Z2770⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3052,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z979,Z3876,Z979,Z979⟩,⟨Z1628,Z4149,Z1628,Z1628⟩,Z2340⟩,⟨⟨Z434,Z3277,Z434,Z434⟩,⟨(R u71 Z1150 71),Z3957,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1824,Z2445⟩,⟨⟨(R Z628 u69 69),Z3427,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1385,Z4021,Z1385,Z1385⟩,(R u7 Z1976 7),Z2659⟩,⟨⟨Z786,Z3654,Z786,Z786⟩,⟨Z1513,Z4085,Z1513,Z1513⟩,(R (R Z2222 u105 105) u123 123),Z2802⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u125 (R u121 Z3137 121) 125),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1002,Z3908,Z1002,Z1002⟩,⟨(R (R Z1687 u105 105) u113 113),Z4165,(R (R Z1687 u105 105) u113 113),(R (R Z1687 u105 105) u113 113)⟩,Z2368⟩,⟨⟨Z468,Z3302,Z468,Z468⟩,⟨Z1194,Z3973,Z1194,Z1194⟩,Z1849,Z2470⟩,⟨⟨(R u70 Z667 70),Z3488,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1407,Z4037,Z1407,Z1407⟩,Z2019,Z2691⟩,⟨⟨Z852,Z3713,Z852,Z852⟩,⟨Z1537,Z4101,Z1537,Z1537⟩,Z2239,Z2819⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z3184 u58 58),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1060 6),Z3924,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1724,Z2387⟩,⟨⟨Z526,Z3321,Z526,Z526⟩,⟨(R (R Z1293 u25 25) u58 58),Z3989,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R Z1901 u69 69),Z2560⟩,⟨⟨(R u7 Z704 7),Z3545,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1426,Z4053,Z1426,Z1426⟩,Z2054,(R Z2749 u113 113)⟩,⟨⟨Z886,Z3776,Z886,Z886⟩,⟨Z1566,(R Z4117 u115 115),Z1566,Z1566⟩,Z2261,Z2869⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2883,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z897,Z3784,Z897,Z897⟩,⟨Z1573,Z4122,Z1573,Z1573⟩,Z2266⟩,⟨⟨(R u71 Z313 71),Z3200,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1074 6),Z3929,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1736,Z2395⟩,⟨⟨Z549,Z3333,Z549,Z549⟩,⟨Z1312,Z3994,Z1312,Z1312⟩,(R u6 Z1912 6),(R Z2567 u58 58)⟩,⟨⟨(R u71 Z720 71),Z3566,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R (R Z1451 u25 25) u61 61),Z4058,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2063,Z2757⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2911,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z962,Z3859,Z962,Z962⟩,⟨Z1614,Z4138,Z1614,Z1614⟩,(R u125 Z2305 125)⟩,⟨⟨(R u65 Z399 65),Z3266,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1118 7),Z3946,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1795 u115 115),Z2430⟩,⟨⟨Z580,Z3385,Z580,Z580⟩,⟨(R (R Z1374 u89 89) u123 123),Z4010,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u70 Z1950 70),Z2648⟩,⟨⟨Z760,Z3618,Z760,Z760⟩,⟨Z1493,Z4074,Z1493,Z1493⟩,(R (R Z2167 u105 105) u122 122),Z2785⟩⟩,⟨⟨⟨Z187,Z3096,Z187,Z187⟩,⟨Z987,Z3881,Z987,Z987⟩,⟨Z1637,(R Z4154 u115 115),Z1637,Z1637⟩,Z2346⟩,⟨⟨Z446,Z3282,Z446,Z446⟩,⟨Z1163,Z3962,Z1163,Z1163⟩,Z1830,Z2459⟩,⟨⟨(R u6 Z641 6),Z3439,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1390,(R Z4026 u115 115),Z1390,Z1390⟩,(R u71 Z1994 71),Z2664⟩,⟨⟨(R u1 Z795 1),Z3663,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1522,Z4090,Z1522,Z1522⟩,Z2227,Z2807⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u125 (R u121 Z3148 121) 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1019,Z3913,Z1019,Z1019⟩,Z1699,Z2376⟩,⟨⟨Z484,Z3308,Z484,Z484⟩,⟨Z1204,Z3978,Z1204,Z1204⟩,Z1857,Z2475⟩,⟨⟨(R u70 Z676 70),Z3500,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1412,(R Z4042 u115 115),Z1412,Z1412⟩,Z2033,(R Z2696 u115 115)⟩,⟨⟨Z863,Z3739,Z863,Z863⟩,⟨Z1543,Z4106,Z1543,Z1543⟩,Z2250,Z2841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2891,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z907,Z3803,Z907,Z907⟩,⟨Z1581,(R Z4126 u115 115),Z1581,Z1581⟩,Z2271⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3235 u61 61),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1086 70),Z3933,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1744,Z2409⟩,⟨⟨Z553,Z3341,Z553,Z553⟩,⟨(R (R Z1320 u89 89) u122 122),Z3998,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u6 Z1920 6),Z2586⟩,⟨⟨(R u71 Z729 71),Z3574,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1475 u89 89),Z4062,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2135,Z2761⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u59 (R u57 Z3003 57) 59),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z972,Z3863,Z972,Z972⟩,⟨Z1619,Z4142,Z1619,Z1619⟩,Z2329⟩,⟨⟨Z422,Z3270,Z422,Z422⟩,⟨(R u7 Z1127 7),Z3950,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1799,Z2434⟩,⟨⟨Z593,Z3413,Z593,Z593⟩,⟨Z1378,Z4014,Z1378,Z1378⟩,(R u7 Z1962 7),Z2652⟩,⟨⟨Z771,Z3632,Z771,Z771⟩,⟨Z1499,Z4078,Z1499,Z1499⟩,Z2203,Z2792⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3100 u122 122) u123 123),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z992,Z3898,Z992,Z992⟩,⟨(R u1 Z1644 1),Z4158,(R u1 Z1644 1),(R u1 Z1644 1)⟩,Z2358⟩,⟨⟨Z453,Z3295,Z453,Z453⟩,⟨Z1172,Z3966,Z1172,Z1172⟩,Z1836,Z2463⟩,⟨⟨(R u6 Z648 6),Z3456,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1394,Z4030,Z1394,Z1394⟩,(R u71 Z2002 71),Z2684⟩,⟨⟨(R u65 Z824 65),Z3690,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1529,Z4094,Z1529,Z1529⟩,Z2232,Z2811⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3158,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1031,Z3917,Z1031,Z1031⟩,Z1707,Z2380⟩,⟨⟨Z506,Z3313,Z506,Z506⟩,⟨Z1213,Z3982,Z1213,Z1213⟩,Z1869,Z2483⟩,⟨⟨(R u7 Z688 7),Z3512,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1416,Z4046,Z1416,Z1416⟩,Z2039,Z2703⟩,⟨⟨Z873,Z3759,Z873,Z873⟩,⟨Z1547,Z4110,Z1547,Z1547⟩,Z2254,(R Z2855 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2897,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z924,Z3826,Z924,Z924⟩,⟨Z1586,Z4130,Z1586,Z1586⟩,Z2280⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3246,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1097 70),Z3937,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1751,Z2416⟩,⟨⟨Z559,Z3372,Z559,Z559⟩,⟨(R Z1343 u25 25),Z4002,(R Z1343 u25 25),(R Z1343 u25 25)⟩,(R u70 Z1935 70),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z739,Z3602,Z739,Z739⟩,⟨Z1484,Z4066,Z1484,Z1484⟩,(R (R Z2142 u41 41) u58 58),Z2766⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u59 (R u57 Z3013 57) 59),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z976,Z3873,Z976,Z976⟩,⟨Z1623,Z4146,Z1623,Z1623⟩,Z2334⟩,⟨⟨Z428,Z3274,Z428,Z428⟩,⟨(R u71 Z1144 71),Z3954,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1818,Z2442⟩,⟨⟨(R Z602 u5 5),Z3422,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1382,Z4018,Z1382,Z1382⟩,(R u7 Z1971 7),Z2656⟩,⟨⟨Z778,Z3645,Z778,Z778⟩,⟨Z1509,Z4082,Z1509,Z1509⟩,(R (R Z2219 u105 105) u123 123),Z2797⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3104 u122 122),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z999,Z3904,Z999,Z999⟩,⟨(R u65 Z1670 65),Z4162,(R u65 Z1670 65),(R u65 Z1670 65)⟩,Z2362⟩,⟨⟨Z460,Z3299,Z460,Z460⟩,⟨Z1181,Z3970,Z1181,Z1181⟩,Z1841,Z2467⟩,⟨⟨Z656,Z3472,Z656,Z656⟩,⟨Z1404,Z4034,Z1404,Z1404⟩,Z2011,Z2688⟩,⟨⟨Z847,Z3708,Z847,Z847⟩,⟨Z1534,Z4098,Z1534,Z1534⟩,Z2236,Z2815⟩⟩,⟨⟨⟨(R u71 Z301 71),(R (R Z3181 u58 58) u61 61),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1053 u69 69),Z3921,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1718,Z2384⟩,⟨⟨Z519,Z3318,Z519,Z519⟩,⟨Z1283,Z3986,Z1283,Z1283⟩,Z1880,Z2487⟩,⟨⟨(R u7 Z697 7),Z3519,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1420,Z4050,Z1420,Z1420⟩,Z2048,(R (R Z2725 u49 49) u61 61)⟩,⟨⟨Z880,Z3763,Z880,Z880⟩,⟨Z1561,Z4114,Z1561,Z1561⟩,Z2258,Z2861⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2906,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z947 u115 115),Z3830,(R Z947 u115 115),(R Z947 u115 115)⟩,⟨Z1610,(R Z4134 u115 115),Z1610,Z1610⟩,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨(R u1 Z370 1),(R u125 Z3253 125),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1103 70),Z3942,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1772,Z2421⟩,⟨⟨Z574,Z3378,Z574,Z574⟩,⟨(R (R Z1370 u89 89) u123 123),Z4006,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u70 Z1944 70),(R u59 Z2612 59)⟩,⟨⟨Z751,Z3614,Z751,Z751⟩,⟨Z1488,Z4070,Z1488,Z1488⟩,Z2158,Z2771⟩⟩,⟨⟨⟨Z141,(R u59 Z3058 59),Z141,Z141⟩,⟨Z980,Z3877,Z980,Z980⟩,⟨Z1629,Z4150,Z1629,Z1629⟩,Z2341⟩,⟨⟨Z437,Z3278,Z437,Z437⟩,⟨(R u71 Z1152 71),Z3958,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1825,Z2448⟩,⟨⟨(R Z630 u69 69),Z3433,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1386,Z4022,Z1386,Z1386⟩,(R u7 Z1978 7),Z2660⟩,⟨⟨Z787,Z3656,Z787,Z787⟩,⟨Z1514,Z4086,Z1514,Z1514⟩,Z2223,Z2803⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u125 (R u121 Z3138 121) 125),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1003,Z3909,Z1003,Z1003⟩,⟨Z1693,Z4166,Z1693,Z1693⟩,Z2369⟩,⟨⟨Z469,Z3303,Z469,Z469⟩,⟨Z1196,Z3974,Z1196,Z1196⟩,Z1850,Z2471⟩,⟨⟨(R u70 Z668 70),Z3489,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1408,Z4038,Z1408,Z1408⟩,Z2022,Z2692⟩,⟨⟨Z854,Z3715,Z854,Z854⟩,⟨Z1538,Z4102,Z1538,Z1538⟩,Z2240,Z2834⟩⟩,⟨⟨⟨(R u71 Z309 71),(R u125 Z3186 125),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1063 6),Z3925,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1727,Z2388⟩,⟨⟨Z527,Z3322,Z527,Z527⟩,⟨(R (R Z1294 u25 25) u58 58),Z3990,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,(R Z1902 u69 69),(R (R Z2562 u49 49) u58 58)⟩,⟨⟨(R u7 Z706 7),Z3546,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1427,Z4054,Z1427,Z1427⟩,Z2059,Z2753⟩,⟨⟨Z889,Z3778,Z889,Z889⟩,⟨Z1567,Z4118,Z1567,Z1567⟩,Z2262,Z2878⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464782 ok2464782)
