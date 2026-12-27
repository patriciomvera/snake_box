import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s2188760 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3457353) (lf 548883) (lf 548883)) (node (lf 132503030849705) (lf 136354743648356) (lf 132503030849705) (lf 132503030849705)) (lf 53331750412361) (lf 109412288176133265261609034)) (node (node (lf 10403111059) (lf 3359103) (lf 10403111059) (lf 10403111059)) (lf 66524279136281) (lf 1777753) (lf 111225344864161882050265136)) (node (node (lf 981871590655615122) (lf 13422960712) (lf 981871590655615122) (lf 981871590655615122)) (lf 11732696719620923834398) (lf 139103053766813) (lf 7986798679)) (node (node (lf 56628003282983) (lf 126456051843126) (lf 56628003282983) (lf 56628003282983)) (lf 127008023060679) (lf 128108474179749) (lf 8389402689))) (node (node (node (lf 1122437) (lf 3490135) (lf 1122437) (lf 1122437)) (node (lf 1499315) (lf 139654889193596) (lf 1499315) (lf 1499315)) (lf 6107586579) (lf 68726792478821)) (node (node (lf 117108525670547) (lf 12214902838) (lf 117108525670547) (lf 117108525670547)) (lf 136902151184567) (lf 66526426865689) (lf 974931)) (node (node (lf 14966595743) (lf 98966247473176) (lf 14966595743) (lf 14966595743)) (lf 35738356162593) (lf 140202699612367) (lf 8389615723)) (node (node (lf 89464347826477860678582308) (lf 138551351017536) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 99135754527527676485877768) (lf 131407143526599) (lf 3514795))) (node (node (node (lf 1286289) (lf 3359079) (lf 1286289) (lf 1286289)) (lf 12148170901) (lf 102762974708232082422267924) (lf 1080994218402152620)) (node (node (lf 84022336846697872777953286) (lf 16912449541) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1564851) (lf 1117012018962530456) (lf 1859795)) (node (node (lf 3422855203) (lf 105564391079976) (lf 3422855203) (lf 3422855203)) (lf 8338874188302428700867) (lf 7181475939) (lf 14020088513050675347548)) (node (node (lf 11611234467) (lf 126458065109076) (lf 11611234467) (lf 11611234467)) (lf 58829979623499) (lf 57731273269289) (lf 3408153))) (node (node (node (lf 1695919) (lf 3424627) (lf 1695919) (lf 1695919)) (lf 105015642742935) (lf 1761367) (lf 132507192058031)) (node (node (lf 101715094462601) (lf 1106016) (lf 101715094462601) (lf 101715094462601)) (lf 1482909) (lf 9224371956933029675210) (lf 16712114405)) (node (node (lf 55528357437477) (lf 119858847760436) (lf 55528357437477) (lf 55528357437477)) (lf 1026930679425286276) (lf 1876069) (lf 1148555359906676926)) (node (node (lf 4228243495) (lf 126458467762266) (lf 4228243495) (lf 4228243495)) (lf 6375989323) (lf 132506789404841) (lf 3473717)))) (node (node (node (node (lf 1597573) (lf 3342667) (lf 1597573) (lf 1597573)) (node (lf 132504104607913) (lf 136354877866086) (lf 132504104607913) (lf 132504104607913)) (lf 132505178595529) (lf 131407411962059)) (node (node (lf 7748434236364146507923) (lf 1105925) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 31339638497305) (lf 48934106603545) (lf 1085498367919587536)) (node (node (lf 1319069) (lf 786449) (lf 1319069) (lf 1319069)) (lf 106115691372703) (lf 1135028616763703452) (lf 113643491687329514818043960)) (node (node (lf 127004935774371) (lf 138550679928886) (lf 127004935774371) (lf 127004935774371)) (lf 7896134315035445444742) (lf 9003056068993060733092) (lf 7584096321))) (node (node (node (lf 1105927) (lf 3440987) (lf 1105927) (lf 1105927)) (lf 1466515) (lf 14295916691) (lf 62129722662989)) (node (node (lf 6641530511650192507012) (lf 14228168788) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106115288703145) (lf 66526426767385) (lf 1007667)) (node (node (lf 14966579351) (lf 116558433779736) (lf 14966579351) (lf 14966579351)) (lf 1597507) (lf 1004422578034032798) (lf 8255266907)) (node (node (lf 101716168335525) (lf 119860189937736) (lf 101716168335525) (lf 101716168335525)) (lf 119311039013063) (lf 1044962122311188646) (lf 3195149))) (node (node (node (lf 1417373) (lf 3506535) (lf 1417373) (lf 1417373)) (lf 1499191) (lf 117112149942421) (lf 1957999)) (node (node (lf 118209782161559) (lf 1187975) (lf 118209782161559) (lf 118209782161559)) (lf 1466523) (lf 104576584825608357357961290) (lf 2007157)) (node (node (lf 11476967587) (lf 119858042454056) (lf 11476967587) (lf 11476967587)) (lf 55531042021443) (lf 6913024067) (lf 16980549853)) (node (node (lf 15771984035) (lf 138552693194836) (lf 15771984035) (lf 15771984035)) (lf 12175328513094859710530) (lf 66527500738633) (lf 3277083))) (node (node (node (lf 1187977) (lf 3252619) (lf 1187977) (lf 1187977)) (lf 855785096552431766) (lf 103367511405016791359471638) (lf 131407411994831)) (node (node (lf 6789122479188201341064) (lf 16107044871) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12953493677) (lf 9224362949183415074970) (lf 16980549845)) (node (node (lf 125905424130211) (lf 128654940913716) (lf 125905424130211) (lf 125905424130211)) (lf 1630279) (lf 107598678076773038304280644) (lf 8523849793)) (node (node (lf 16040468655) (lf 138553095848026) (lf 16040468655) (lf 16040468655)) (lf 14027448523) (lf 136905372803301) (lf 3408183)))) (node (node (node (node (lf 1335443) (lf 3424597) (lf 1335443) (lf 1335443)) (node (lf 3691421747) (lf 136355146301546) (lf 3691421747) (lf 3691421747)) (lf 5839167571) (lf 9224444023324234498218)) (node (node (lf 46732801122323) (lf 1089553) (lf 46732801122323) (lf 46732801122323)) (lf 66524816023577) (lf 66526426882121) (lf 1085498367650955440)) (node (node (lf 1302559) (lf 15704662122) (lf 1302559) (lf 1302559)) (lf 12819292335) (lf 53332690001999) (lf 136904835801273)) (node (node (lf 127005338427555) (lf 117660629778496) (lf 127005338427555) (lf 127005338427555)) (lf 1646665) (lf 108203214782563847118798918) (lf 3219847))) (node (node (node (lf 1237127) (lf 3473761) (lf 1237127) (lf 1237127)) (lf 11363716797751741530148) (lf 14698569923) (lf 132507057873125)) (node (node (lf 1237015) (lf 786437) (lf 1237015) (lf 1237015)) (lf 136901614280873) (lf 136903762043081) (lf 111830139851395718072385586)) (node (node (lf 35736342732825) (lf 125354526933016) (lf 35736342732825) (lf 35736342732825)) (lf 13624713411) (lf 6510338129) (lf 2072827)) (node (node (lf 6789194545579406164104) (lf 131954818023496) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 128107668906181) (lf 62129454243941) (lf 3211535))) (node (node (node (lf 1302673) (lf 3441003) (lf 1302673) (lf 1302673)) (lf 93696104730989123407855654) (lf 134705007206597) (lf 69826438324327)) (node (node (lf 7895918115861830975622) (lf 12214919222) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12819194011) (lf 122610379350227) (lf 8121131061)) (node (node (lf 12013854883) (lf 131952670539816) (lf 12013854883) (lf 12013854883)) (lf 55531042086981) (lf 15369789635) (lf 115457101795695841518534718)) (node (node (lf 1417387) (lf 125358687682646) (lf 1417387) (lf 1417387)) (lf 128656686538946) (lf 62129453998121) (lf 3375401))) (node (node (node (lf 1204243) (lf 3473785) (lf 1204243) (lf 1204243)) (lf 31339772813353) (lf 122610110881991) (lf 140203773452463)) (node (node (lf 7969822190145161576584) (lf 16912539772) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 16980123805) (lf 53332555817037) (lf 16443416757)) (node (node (lf 125906229502117) (lf 139650057355316) (lf 125906229502117) (lf 125906229502117)) (lf 56630151028807) (lf 107598678076771388835266596) (lf 8523751521)) (node (node (lf 12819226791) (lf 15704342624) (lf 12819226791) (lf 12819226791)) (lf 13893198023) (lf 136904835899561) (lf 3309887)))) (node (node (node (node (lf 1089541) (lf 3359063) (lf 1089541) (lf 1089541)) (node (lf 12282405043) (lf 138554572243056) (lf 12282405043) (lf 12282405043)) (lf 6107619411) (lf 9224444022773874507946)) (node (node (lf 46732801187861) (lf 11275378728) (lf 46732801187861) (lf 46732801187861)) (lf 101717107974297) (lf 66526963769429) (lf 958547)) (node (node (lf 6375596059) (lf 16912449553) (lf 6375596059) (lf 6375596059)) (lf 140200551833775) (lf 69825364451415) (lf 1121530463204868280)) (node (node (lf 8486285992611741450374) (lf 126456722931776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 57729259970569) (lf 108203214782563847118569510) (lf 3350935))) (node (node (node (lf 6198790635083801870468) (lf 3424613) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11363716797751741415444) (lf 46734814781461) (lf 139104127639725)) (node (node (lf 47830836387863) (lf 15704563818) (lf 47830836387863) (lf 47830836387863)) (lf 136902151184537) (lf 136903762026649) (lf 2007219)) (node (node (lf 725166411895472272) (lf 136349643374616) (lf 725166411895472272) (lf 725166411895472272)) (lf 14161600707) (lf 6510223393) (lf 16846250203)) (node (node (lf 8560118009301034107016) (lf 117661971955796) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8560262138234951729288) (lf 62129454243913) (lf 3178773))) (node (node (node (lf 1433735) (lf 3441009) (lf 1433735) (lf 1433735)) (lf 105015777091763) (lf 9003002018649834406036) (lf 140203907735787)) (node (node (lf 84628054252200188107210772) (lf 14228185172) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1581229) (lf 121510733439179) (lf 7852564565)) (node (node (lf 29139809902627) (lf 105565196386356) (lf 29139809902627) (lf 29139809902627)) (lf 125907571876035) (lf 15504007331) (lf 140204511707358)) (node (node (lf 15906218149) (lf 138552827412566) (lf 15906218149) (lf 15906218149)) (lf 6241755205) (lf 128108608659657) (lf 3522857))) (node (node (node (lf 10134659219) (lf 3375485) (lf 10134659219) (lf 10134659219)) (lf 35737953558553) (lf 999917878962176198) (lf 9372022478413690945710)) (node (node (lf 10537361555) (lf 12080783412) (lf 10537361555) (lf 10537361555)) (lf 1564735) (lf 68725987057749) (lf 8121147447)) (node (node (lf 1368103) (lf 117659958689846) (lf 1368103) (lf 1368103)) (lf 118210990497987) (lf 128108474425509) (lf 8389599329)) (node (node (lf 62125695688745) (lf 17046683744) (lf 62125695688745) (lf 62125695688745)) (lf 16040714439) (lf 132506789159081) (lf 3342661))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3490121) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 132504104607919) (lf 138553766936676) (lf 132504104607919) (lf 132504104607919)) (lf 62127843434569) (lf 109412288176133265261609002)) (node (node (lf 12013723795) (lf 3383707) (lf 12013723795) (lf 12013723795)) (lf 35737953542185) (lf 53332287348821) (lf 132507192107241)) (node (node (lf 1946378261) (lf 14228267092) (lf 1946378261) (lf 1946378261)) (lf 12953575607) (lf 139103053717661) (lf 7986798647)) (node (node (lf 56628540153895) (lf 128655075131446) (lf 56628540153895) (lf 56628540153895)) (lf 127007486173379) (lf 9003074085041039229124) (lf 8121098337))) (node (node (node (lf 1220741) (lf 3539287) (lf 1220741) (lf 1220741)) (lf 12282388643) (lf 14430150867) (lf 59930565189709)) (node (node (lf 117110136283283) (lf 12885426181) (lf 117110136283283) (lf 117110136283283)) (lf 101717107875993) (lf 66526963769417) (lf 974899)) (node (node (lf 12819095707) (lf 100065759117336) (lf 12819095707) (lf 12819095707)) (lf 12953575609) (lf 140202699612319) (lf 8389615707)) (node (node (lf 89464347826474012186542088) (lf 139650862661696) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 99135754527527676485861384) (lf 131407143297191) (lf 3547567))) (node (node (node (lf 1417361) (lf 3408231) (lf 1417361) (lf 1417361)) (lf 12416622757) (lf 102762974726248130400518164) (lf 1135039063399415980)) (node (node (lf 84023517438318590189256710) (lf 16912523388) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1564843) (lf 1117012018828214424) (lf 1859763)) (node (node (lf 3422871587) (lf 109962437656616) (lf 3422871587) (lf 3422871587)) (lf 1613893) (lf 6778806339) (lf 16980599005)) (node (node (lf 15772000427) (lf 128657088397396) (lf 15772000427) (lf 15772000427)) (lf 58829979639883) (lf 66528037642341) (lf 3490073))) (node (node (node (lf 927837191354318982) (lf 3473779) (lf 927837191354318982) (lf 927837191354318982)) (lf 855785096552530086) (lf 48934106488855) (lf 140203907735759)) (node (node (lf 119309428007063) (lf 15301927012) (lf 119309428007063) (lf 119309428007063)) (lf 2072757) (lf 8191345281055680184474) (lf 16712114389)) (node (node (lf 55528894308389) (lf 12080382004) (lf 55528894308389) (lf 55528894308389)) (lf 8412670170696942895236) (lf 57731139018789) (lf 8523849849)) (node (node (lf 7449468967) (lf 128657491050586) (lf 7449468967) (lf 7449468967)) (lf 7449731143) (lf 136904835915977) (lf 3506485)))) (node (node (node (node (lf 1204359) (lf 3440975) (lf 1204359) (lf 1204359)) (node (lf 7084346957107568115856) (lf 138553901154406) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 114912791167120) (lf 131407411962027)) (node (node (lf 1220629) (lf 1089543) (lf 1220629) (lf 1220629)) (lf 66524279119913) (lf 53332287348809) (lf 1085498367919587504)) (node (node (lf 1286293) (lf 1187936) (lf 1286293) (lf 1286293)) (lf 140200686117047) (lf 138553297895580) (lf 136905641238745)) (node (node (lf 100617059377319) (lf 139650191573046) (lf 100617059377319) (lf 100617059377319)) (lf 8486430125394151096454) (lf 9003074083391570215076) (lf 3162371))) (node (node (node (lf 188423) (lf 3318163) (lf 188423) (lf 188423)) (lf 1482805) (lf 14698602707) (lf 62129722662957)) (node (node (lf 7822122132367603810436) (lf 14362386518) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 106115288703129) (lf 119311441764553) (lf 811091)) (node (node (lf 14966841503) (lf 117657945423896) (lf 14966841503) (lf 14966841503)) (lf 5033730115) (lf 1144036915530023070) (lf 17114833147)) (node (node (lf 101716705222823) (lf 13422559304) (lf 101716705222823) (lf 101716705222823)) (lf 128107668906183) (lf 1071984270166769830) (lf 3244301))) (node (node (node (lf 94568470151300) (lf 3539303) (lf 94568470151300) (lf 94568470151300)) (lf 34638441930775) (lf 121510599237829) (lf 62129856929895)) (node (node (lf 118209782145171) (lf 10201653272) (lf 118209782145171) (lf 118209782145171)) (lf 1400987) (lf 104576584825608357357961242) (lf 8389599349)) (node (node (lf 12013838499) (lf 11275075624) (lf 12013838499) (lf 12013838499)) (lf 46734412161093) (lf 6913024035) (lf 16980484317)) (node (node (lf 1053937981860438178) (lf 139652204838996) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 129207314800843) (lf 66527500738601) (lf 3178785))) (node (node (node (lf 1319057) (lf 3375481) (lf 1319057) (lf 1319057)) (lf 855784546461073558) (lf 103367511432038939215052822) (lf 140203773485263)) (node (node (lf 7969714099905612644488) (lf 16107233392) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12953493661) (lf 9224371956382669815962) (lf 16980549813)) (node (node (lf 125906229436579) (lf 131953475846196) (lf 125906229436579) (lf 125906229436579)) (lf 47833655337027) (lf 107598678076773038304280612) (lf 8523817073)) (node (node (lf 11745452199) (lf 139652607492186) (lf 11745452199) (lf 11745452199)) (lf 14027448519) (lf 132506789388489) (lf 3473719)))) (node (node (node (node (lf 1597587) (lf 3473749) (lf 1597587) (lf 1597587)) (node (lf 3557187603) (lf 138554169589866) (lf 3557187603) (lf 3557187603)) (lf 6107603027) (lf 8781713157805590528170)) (node (node (lf 29139004497941) (lf 1187973) (lf 29139004497941) (lf 29139004497941)) (lf 66524279021593) (lf 48934106505241) (lf 1085497268139327664)) (node (node (lf 4228128799) (lf 16107044881) (lf 4228128799) (lf 4228128799)) (lf 17114325175) (lf 69825498701911) (lf 136905574121688)) (node (node (lf 127005875298467) (lf 119859653066816) (lf 127005875298467) (lf 127005875298467)) (lf 44535120453701) (lf 108203214782563847118798886) (lf 3227907))) (node (node (node (lf 1368199) (lf 3514795) (lf 1368199) (lf 1368199)) (lf 11363716797751741530132) (lf 14698569875) (lf 139104396091627)) (node (node (lf 30238247673875) (lf 1089632) (lf 30238247673875) (lf 30238247673875)) (lf 136901614280857) (lf 136903762043033) (lf 2056437)) (node (node (lf 53330676293657) (lf 126454038577176) (lf 53330676293657) (lf 53330676293657)) (lf 14161584323) (lf 53332689952801) (lf 17114816747)) (node (node (lf 8560081976655523119240) (lf 136352864600136) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 119310502109321) (lf 66527500755045) (lf 3244303))) (node (node (node (lf 1433745) (lf 3457387) (lf 1433745) (lf 1433745)) (lf 93696104730989123407855638) (lf 121510330671253) (lf 61030076833871)) (node (node (lf 7896026205551489900678) (lf 12885426183) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12013887643) (lf 122610379350219) (lf 8389566565)) (node (node (lf 15235113123) (lf 136350717116456) (lf 15235113123) (lf 15235113123)) (lf 97926681079912863791333380) (lf 15369789603) (lf 140204578824415)) (node (node (lf 1450157) (lf 126458199326806) (lf 1450157) (lf 1450157)) (lf 5167996997) (lf 66527500509225) (lf 3408169))) (node (node (node (lf 1812111379) (lf 3506553) (lf 1812111379) (lf 1812111379)) (lf 31339772813337) (lf 122610110881943) (lf 8855513644349823500462)) (node (node (lf 7969822190145161560200) (lf 17046757502) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 16980025517) (lf 68725987057755) (lf 8523817079)) (node (node (lf 6641602578041397330052) (lf 105565330604086) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 56630687899719) (lf 107598678076773038304034852) (lf 8523751489)) (node (node (lf 16040452263) (lf 16107044960) (lf 16040452263) (lf 16040452263)) (lf 14966972619) (lf 128108474212521) (lf 3350935)))) (node (node (node (node (lf 172037) (lf 3408215) (lf 172037) (lf 172037)) (node (lf 1482931) (lf 139654083887216) (lf 1482931) (lf 1482931)) (lf 5839151171) (lf 1941613)) (node (node (lf 83417800140907063963435012) (lf 12080021509) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 136901614297269) (lf 53332287332377) (lf 958515)) (node (node (lf 4228112407) (lf 16912621692) (lf 4228112407) (lf 4228112407)) (lf 140200551833759) (lf 52232909938719) (lf 136904768684216)) (node (node (lf 8486322024707295297670) (lf 128655746220096) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 57729796874249) (lf 128108608643271) (lf 3416479))) (node (node (node (lf 7379382255801213173892) (lf 3457381) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12416622771) (lf 102762974726248130400632900) (lf 139104396091621)) (node (node (lf 47832447000599) (lf 16107044869) (lf 47832447000599) (lf 47832447000599)) (lf 136901614182553) (lf 136903761928345) (lf 2056419)) (node (node (lf 864779649745649808) (lf 138548666662936) (lf 864779649745649808) (lf 864779649745649808)) (lf 15235342531) (lf 106389051217826615441096736) (lf 2056427)) (node (node (lf 1400875) (lf 119860995244116) (lf 1400875) (lf 1400875)) (lf 8560262142083443769480) (lf 62129454243881) (lf 3227927))) (node (node (node (lf 1695879) (lf 3482023) (lf 1695879) (lf 1695879)) (lf 101717107957927) (lf 9002984002601856041108) (lf 132507192090799)) (node (node (lf 84628054252196339615170568) (lf 14362402902) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1581213) (lf 121510733439131) (lf 7852564533)) (node (node (lf 55528088969251) (lf 109963242962996) (lf 55528088969251) (lf 55528088969251)) (lf 125908377182403) (lf 15772442819) (lf 140204511707326)) (node (node (lf 1941677) (lf 139652339056726) (lf 1941677) (lf 1941677)) (lf 7315628109) (lf 128108608659625) (lf 3375413))) (node (node (node (lf 10403094675) (lf 3416479) (lf 10403094675) (lf 10403094675)) (lf 66524816023607) (lf 999917878962176150) (lf 1974385)) (node (node (lf 14698127515) (lf 12215001142) (lf 14698127515) (lf 14698127515)) (lf 35738356211759) (lf 53332555767837) (lf 8523800679)) (node (node (lf 30239321546787) (lf 119858981978166) (lf 30239321546787) (lf 30239321546787)) (lf 127007083520195) (lf 130307497681093) (lf 8389599297)) (node (node (lf 62125695672361) (lf 126459138850916) (lf 62125695672361) (lf 62125695672361)) (lf 16040845519) (lf 136904835670185) (lf 3375433))))) (node (node (node (node (node (lf 1204357) (lf 3162443) (lf 1204357) (lf 1204357)) (node (lf 132503030833321) (lf 128658296356966) (lf 132503030833321) (lf 132503030833321)) (lf 53331750395977) (lf 131407546245323)) (node (node (lf 14161207443) (lf 3441023) (lf 14161207443) (lf 14161207443)) (lf 35737953542169) (lf 48934106603593) (lf 132507192107185)) (node (node (lf 6241361947) (lf 14362484822) (lf 6241361947) (lf 6241361947)) (lf 17114341567) (lf 121510666338460) (lf 7986667575)) (node (node (lf 56628540137507) (lf 131953610063926) (lf 56628540137507) (lf 56628540137507)) (lf 127008023044291) (lf 9003074085041039229092) (lf 8121098305))) (node (node (node (lf 1351813) (lf 3359067) (lf 1351813) (lf 1351813)) (lf 12282388627) (lf 14698586323) (lf 59930565189677)) (node (node (lf 117110136316053) (lf 12885991488) (lf 117110136316053) (lf 117110136316053)) (lf 136901614297257) (lf 53332287234073) (lf 1007715)) (node (node (lf 14966579355) (lf 105563317338136) (lf 14966579355) (lf 14966579355)) (lf 106115691389105) (lf 140202699579599) (lf 8523833451)) (node (node (lf 89464347826477860678582280) (lf 116561655005256) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 119310502125765) (lf 1071984270166999238) (lf 3383707))) (node (node (node (lf 1286277) (lf 3424615) (lf 1286277) (lf 1286277)) (lf 12416622741) (lf 121510599237843) (lf 1135037413930598572)) (node (node (lf 100615582834835) (lf 17046741118) (lf 100615582834835) (lf 100615582834835)) (lf 1564827) (lf 1794139) (lf 1728691)) (node (node (lf 87650737709102135901454371) (lf 116559507521576) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 46734143692867) (lf 6778806307) (lf 139104664527069)) (node (node (lf 11745452195) (lf 131955623329876) (lf 11745452195) (lf 11745452195)) (lf 58829979607107) (lf 62129454227529) (lf 3522841))) (node (node (node (lf 1187857) (lf 3506547) (lf 1187857) (lf 1187857)) (lf 855785096552530070) (lf 103367511432038939215151174) (lf 140203907735727)) (node (node (lf 119309428007061) (lf 15436144742) (lf 119309428007061) (lf 119309428007061)) (lf 2072749) (lf 9224371956933029675162) (lf 16712114357)) (node (node (lf 55528894341157) (lf 125356405981236) (lf 55528894341157) (lf 55528894341157)) (lf 1026937276495052932) (lf 59930162274341) (lf 8523849841)) (node (node (lf 11879702695) (lf 131956025983066) (lf 11879702695) (lf 11879702695)) (lf 7449862223) (lf 136904835915945) (lf 3522869)))) (node (node (node (node (lf 1335431) (lf 3375445) (lf 1335431) (lf 1335431)) (node (lf 8855234388183685070992) (lf 139653412798566) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 131955422773392) (lf 129207851638955)) (node (node (lf 29138736029715) (lf 1106053) (lf 29138736029715) (lf 29138736029715)) (lf 66524279119897) (lf 66526963769431) (lf 8892402629997261095088)) (node (node (lf 14832345237) (lf 15302008932) (lf 14832345237) (lf 14832345237)) (lf 140200686117039) (lf 1826911) (lf 136905641238713)) (node (node (lf 127005875314855) (lf 109964048269376) (lf 127005875314855) (lf 127005875314855)) (lf 8486466157489772093574) (lf 9003074085041038983332) (lf 3187075))) (node (node (node (lf 319495) (lf 3408225) (lf 319495) (lf 319495)) (lf 64324987297813) (lf 14430134467) (lf 68726792429645)) (node (node (lf 7822230220957683957892) (lf 14630469637) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 136902151184565) (lf 136903762043093) (lf 811059)) (node (node (lf 1318945) (lf 119856968712216) (lf 1318945) (lf 1318945)) (lf 5570601027) (lf 1144036915261587614) (lf 16980599019)) (node (node (lf 128105521160359) (lf 125357748158536) (lf 128105521160359) (lf 128105521160359)) (lf 119310502125705) (lf 1071983720075411622) (lf 3260685))) (node (node (node (lf 647199) (lf 3359083) (lf 647199) (lf 647199)) (lf 34638307680279) (lf 121510599237781) (lf 69826572574827)) (node (node (lf 118209782210711) (lf 11275395112) (lf 118209782210711) (lf 118209782210711)) (lf 12819259563) (lf 104576584816600607743361050) (lf 8121131109)) (node (node (lf 15235063971) (lf 125355600674856) (lf 15235063971) (lf 15235063971)) (lf 55530505183301) (lf 15504023779) (lf 1139548161054703836)) (node (node (lf 7315267629) (lf 119861129461846) (lf 7315267629) (lf 7315267629)) (lf 129207314768067) (lf 57731139051561) (lf 3522851))) (node (node (node (lf 1450129) (lf 3408249) (lf 1450129) (lf 1450129)) (lf 1515577) (lf 103367511432038389123694614) (lf 140203773485231)) (node (node (lf 7969822190145161576596) (lf 16644104312) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 16980123829) (lf 1810525) (lf 16443547861)) (node (node (lf 125905692598437) (lf 136351522422836) (lf 125905692598437) (lf 125905692598437)) (lf 56629748359235) (lf 107598382910851810972958756) (lf 8523817057)) (node (node (lf 12819226795) (lf 15301640288) (lf 12819226795) (lf 12819226795)) (lf 14966989007) (lf 132506789388457) (lf 3506487)))) (node (node (node (node (lf 1597603) (lf 3490133) (lf 1597603) (lf 1597603)) (node (lf 3691405347) (lf 139653681234026) (lf 3691405347) (lf 3691405347)) (lf 5704933443) (lf 9224444023324234301610)) (node (node (lf 46731190542357) (lf 10200743941) (lf 46731190542357) (lf 46731190542357)) (lf 106115288719541) (lf 66526426882073) (lf 974965)) (node (node (lf 2080595991) (lf 16107315312) (lf 2080595991) (lf 2080595991)) (lf 17114325167) (lf 53332690001951) (lf 136905574121656)) (node (node (lf 127005875364007) (lf 12885688384) (lf 127005875364007) (lf 127005875364007)) (lf 40136939708425) (lf 108202919607636519910162470) (lf 3260675))) (node (node (node (lf 1630343) (lf 3375461) (lf 1630343) (lf 1630343)) (lf 93091568007182266614972436) (lf 8043744303020015894674) (lf 132507057873069)) (node (node (lf 47830433718291) (lf 15301910628) (lf 47830433718291) (lf 47830433718291)) (lf 106115288604825) (lf 136903762026697) (lf 2007267)) (node (node (lf 87045020344130017658339344) (lf 128653061865496) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 15235326147) (lf 53332555735073) (lf 17114816731)) (node (node (lf 8560118005452542083208) (lf 138551887888456) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 7969930299079227113608) (lf 57731273498697) (lf 3260687))) (node (node (node (lf 1695889) (lf 3285391) (lf 1695889) (lf 1695889)) (lf 93696104703966975552176150) (lf 9003002018649834406084) (lf 61030076833839)) (node (node (lf 7896026205551422750854) (lf 12886007872) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1126004372394033306) (lf 138003676373211) (lf 8389566549)) (node (node (lf 8338730055520019054755) (lf 138549740404776) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 97926681115943859833552900) (lf 15772475619) (lf 140204578693311)) (node (node (lf 15906250925) (lf 128657222615126) (lf 15906250925) (lf 15906250925)) (lf 5436448837) (lf 132506789404901) (lf 3457321))) (node (node (node (lf 3422724115) (lf 3187075) (lf 3422724115) (lf 3422724115)) (lf 66524279136309) (lf 122609976631447) (lf 9372026984762365821102)) (node (node (lf 1269787) (lf 10201735192) (lf 1269787) (lf 1269787)) (lf 16980025501) (lf 53332555816989) (lf 8121147495)) (node (node (lf 8412490009117514285188) (lf 109963377180726) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 56630687883331) (lf 130307766132963) (lf 8523620417)) (node (node (lf 16040583343) (lf 16643981408) (lf 16040583343) (lf 16040583343)) (lf 16040714443) (lf 136905372803273) (lf 3547567)))) (node (node (node (node (lf 303109) (lf 3424599) (lf 303109) (lf 303109)) (node (lf 12148170915) (lf 138555109113976) (lf 12148170915) (lf 12148170915)) (lf 5839151123) (lf 62129722712165)) (node (node (lf 99516071190675) (lf 12080685108) (lf 99516071190675) (lf 99516071190675)) (lf 106115288719529) (lf 66526426865737) (lf 1007735)) (node (node (lf 10805829783) (lf 17046839422) (lf 10805829783) (lf 10805829783)) (lf 9371810785588483047582) (lf 140202699612375) (lf 2056315)) (node (node (lf 1384489) (lf 131954281152576) (lf 1384489) (lf 1384489)) (lf 99135754527527676485877828) (lf 131407277777095) (lf 3449251))) (node (node (node (lf 7379454313395251101828) (lf 3506533) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 101716973740197) (lf 102762089264516544363790356) (lf 139104396091565)) (node (node (lf 47832446984211) (lf 16107217008) (lf 47832446984211) (lf 47832446984211)) (lf 7084382990303170461848) (lf 1117012018962530504) (lf 2056403)) (node (node (lf 1335331) (lf 98967321215016) (lf 1335331) (lf 1335331)) (lf 14161633475) (lf 1859683) (lf 2056411)) (node (node (lf 58826892337187) (lf 14227865684) (lf 58826892337187) (lf 58826892337187)) (lf 8560262142083443753096) (lf 66527500755017) (lf 3277079))) (node (node (node (lf 1433759) (lf 3359091) (lf 1433759) (lf 1433759)) (lf 105015777091751) (lf 9003002017000365523092) (lf 140203907735783)) (node (node (lf 84628054252200188107210760) (lf 14630838362) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 2072769) (lf 122610245066955) (lf 7852433461)) (node (node (lf 55528894275619) (lf 116560312827956) (lf 55528894275619) (lf 55528894275619)) (lf 125908377215173) (lf 15772442787) (lf 140204511576254)) (node (node (lf 3288719403) (lf 14630518874) (lf 3288719403) (lf 3288719403)) (lf 1695823) (lf 136905372803303) (lf 3391797))) (node (node (node (lf 12013707411) (lf 3441021) (lf 12013707411) (lf 12013707411)) (lf 31339772715033) (lf 972895731106496662) (lf 7584211053)) (node (node (lf 14698143899) (lf 12885426193) (lf 14698143899) (lf 14698143899)) (lf 35738356211743) (lf 139103053766869) (lf 8523800663)) (node (node (lf 56627600613411) (lf 12214599734) (lf 56627600613411) (lf 56627600613411)) (lf 118211393167559) (lf 125909316706469) (lf 8389533793)) (node (node (lf 62126769446953) (lf 128658162139236) (lf 62126769446953) (lf 62126769446953)) (lf 8781650092566125297862) (lf 8855486620552901755048) (lf 3408201))))) (node (node (node (node (node (lf 1335429) (lf 3244363) (lf 1335429) (lf 1335429)) (node (lf 132504104607917) (lf 131956831289446) (lf 132504104607917) (lf 132504104607917)) (lf 62128917192777) (lf 131407546245291)) (node (node (lf 14161240211) (lf 3506559) (lf 14161240211) (lf 14161240211)) (lf 66524816023605) (lf 66526426882133) (lf 132507192074417)) (node (node (lf 1286299) (lf 14630920282) (lf 1286299) (lf 1286299)) (lf 106115691372719) (lf 138553297944732) (lf 2039929)) (node (node (lf 56628540203047) (lf 136351656640566) (lf 56628540203047) (lf 56628540203047)) (lf 127008023109831) (lf 8707908163813707907236) (lf 8120967233))) (node (node (node (lf 1613957) (lf 3391835) (lf 1613957) (lf 1613957)) (lf 1466531) (lf 14295916739) (lf 68727060930661)) (node (node (lf 117110136348821) (lf 13422862408) (lf 117110136348821) (lf 117110136348821)) (lf 136901614297241) (lf 66526963769369) (lf 1007699)) (node (node (lf 12819095703) (lf 109961363914776) (lf 12819095703) (lf 12819095703)) (lf 869299194036617376) (lf 140202699579551) (lf 8523833435)) (node (node (lf 89464347826477860678565896) (lf 117661166649416) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 128106595147973) (lf 1071984270166999206) (lf 3178765))) (node (node (node (lf 1417349) (lf 3457383) (lf 1417349) (lf 1417349)) (lf 9002839869819446395028) (lf 119311307530437) (lf 1135039063399366828)) (node (node (lf 100615985504407) (lf 1187847) (lf 100615985504407) (lf 100615985504407)) (lf 1466539) (lf 51133398278219) (lf 1126034062429536434)) (node (node (lf 11208532131) (lf 117659019165736) (lf 11208532131) (lf 11208532131)) (lf 55530236715075) (lf 7181492323) (lf 16980549869)) (node (node (lf 15772016811) (lf 136353669906516) (lf 15772016811) (lf 15772016811)) (lf 12175256455500821782594) (lf 62129454227497) (lf 3195163))) (node (node (node (lf 270353) (lf 3539315) (lf 270353) (lf 270353)) (lf 828762948696850582) (lf 103367511432038939215151126) (lf 140203773485287)) (node (node (lf 119307817394313) (lf 15704580202) (lf 119307817394313) (lf 119307817394313)) (lf 2072733) (lf 9224371956933029609626) (lf 16980549861)) (node (node (lf 88253503491431971867082756) (lf 126455917625396) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1026937276696404100) (lf 64328208785445) (lf 8523849825)) (node (node (lf 12819243183) (lf 136354072559706) (lf 12819243183) (lf 12819243183)) (lf 100949364644900102929465414) (lf 128108608430249) (lf 3359031)))) (node (node (node (node (lf 1597575) (lf 3391829) (lf 1597575) (lf 1597575)) (node (lf 1466419) (lf 131957099724906) (lf 1466419) (lf 1466419)) (lf 1728595) (lf 9224444023324234498250)) (node (node (lf 46730922074131) (lf 1187845) (lf 46730922074131) (lf 46730922074131)) (lf 35737953443865) (lf 53332287348761) (lf 1085498367919390896)) (node (node (lf 1810589) (lf 15436226662) (lf 1810589) (lf 1810589)) (lf 140200686117023) (lf 53332690034775) (lf 136905641107641)) (node (node (lf 100617059360931) (lf 116561118134336) (lf 100617059360931) (lf 100617059360931)) (lf 8486466157489704943750) (lf 1892455) (lf 3195139))) (node (node (node (lf 1122439) (lf 3440993) (lf 1122439) (lf 1122439)) (lf 11363446580124630417428) (lf 14430134419) (lf 68726792429613)) (node (node (lf 7822230220957885309060) (lf 14630821978) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 101716973658265) (lf 119311441764505) (lf 679987)) (node (node (lf 53328528793625) (lf 10201333784) (lf 53328528793625) (lf 53328528793625)) (lf 13356277955) (lf 9371950412022486253726) (lf 16980599003)) (node (node (lf 128105521160357) (lf 126457259802696) (lf 128105521160357) (lf 128105521160357)) (lf 128107132035269) (lf 1908841) (lf 3162383))) (node (node (node (lf 9961593105864873607174) (lf 3391851) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 30239992635415) (lf 119311307415701) (lf 69826572574823)) (node (node (lf 6715326495144419672198) (lf 12080701492) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12819259547) (lf 104576584825607806998102042) (lf 8121131093)) (node (node (lf 11476983971) (lf 128654135607336) (lf 11476983971) (lf 11476983971)) (lf 55531042054213) (lf 15772459235) (lf 2089087)) (node (node (lf 11611234469) (lf 14362083414) (lf 11611234469) (lf 11611234469)) (lf 119860593516738) (lf 66528037642281) (lf 3178789))) (node (node (node (lf 1712273) (lf 3449251) (lf 1712273) (lf 1712273)) (lf 35737953558581) (lf 122610110882003) (lf 140203773452495)) (node (node (lf 7969822186296669536392) (lf 16912449543) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 16980123821) (lf 53332555817045) (lf 16443547829)) (node (node (lf 125906229469349) (lf 138550545711156) (lf 125906229469349) (lf 125906229469349)) (lf 47834058006599) (lf 107598678058756990325784612) (lf 8523817025)) (node (node (lf 16040452267) (lf 15435874400) (lf 16040452267) (lf 16040452267)) (lf 16040730831) (lf 136904835899593) (lf 3522871)))) (node (node (node (node (lf 873787397950718084) (lf 3539285) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3691405331) (lf 136355548954736) (lf 3691405331) (lf 3691405331)) (lf 5704933395) (lf 9224435015574619766954)) (node (node (lf 46732801155093) (lf 10201636888) (lf 46732801155093) (lf 46732801155093)) (lf 101717107974313) (lf 53332287332425) (lf 958563)) (node (node (lf 4228112411) (lf 16644186232) (lf 4228112411) (lf 4228112411)) (lf 17114325151) (lf 52232909938767) (lf 136905573990584)) (node (node (lf 6715398561535624495238) (lf 125357211287616) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 48933166948361) (lf 108203214755541699262988326) (lf 3326211))) (node (node (node (lf 40134926082057) (lf 3391845) (lf 40134926082057) (lf 40134926082057)) (lf 11363716796102272647188) (lf 1744981) (lf 139104127639781)) (node (node (lf 30238650343447) (lf 15436128358) (lf 30238650343447) (lf 30238650343447)) (lf 136902151184553) (lf 119311307448473) (lf 2007251)) (node (node (lf 106113677910169) (lf 131951596797976) (lf 106113677910169) (lf 106113677910169)) (lf 13624729795) (lf 6510321697) (lf 2089211)) (node (node (lf 8560118009301034123400) (lf 139651399532616) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8560226109437932765320) (lf 57731273498665) (lf 3293455))) (node (node (node (lf 1302663) (lf 3408241) (lf 1302663) (lf 1302663)) (lf 93696104730989123407757334) (lf 8117540287063797563540) (lf 132507192090855)) (node (node (lf 1253401) (lf 13422878792) (lf 1253401) (lf 1253401)) (lf 1581237) (lf 122610379350171) (lf 8389566517)) (node (node (lf 1351717) (lf 100067638165556) (lf 1351717) (lf 1351717)) (lf 117111478853827) (lf 15504007363) (lf 140203773386943)) (node (node (lf 1417381) (lf 131955757547606) (lf 1417381) (lf 1417381)) (lf 6241787981) (lf 136904835916005) (lf 3506473))) (node (node (node (lf 3422740499) (lf 3219847) (lf 3422740499) (lf 3422740499)) (lf 35737953558569) (lf 122609976533143) (lf 9372026984762097385646)) (node (node (lf 1270031589472165906) (lf 11275477032) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 1135012671294636188) (lf 68725718605909) (lf 8121147479)) (node (node (lf 8412526040113556504708) (lf 116560447045686) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 56630687948871) (lf 128108474425541) (lf 8389599345)) (node (node (lf 1450033) (lf 16912449632) (lf 1450033) (lf 1450033)) (lf 14966972615) (lf 136905372803241) (lf 3178821)))) (node (node (node (node (lf 565253) (lf 3473751) (lf 565253) (lf 565253)) (node (lf 12148170899) (lf 139654620758136) (lf 12148170899) (lf 12148170899)) (lf 6107586627) (lf 68727060930667)) (node (node (lf 117108257235091) (lf 12214255621) (lf 117108257235091) (lf 117108257235091)) (lf 106115288719513) (lf 48933972287513) (lf 974947)) (node (node (lf 12819112095) (lf 92369177608216) (lf 12819112095) (lf 12819112095)) (lf 1581121) (lf 122610245099679) (lf 8523849851)) (node (node (lf 22542605918217) (lf 136352327729216) (lf 22542605918217) (lf 22542605918217)) (lf 99135754527523827993837576) (lf 131407277777063) (lf 3482023))) (node (node (node (lf 9887797121271134814212) (lf 3539301) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 101716973740181) (lf 102762974726248130400632852) (lf 139104127590573)) (node (node (lf 47832447049751) (lf 16644087928) (lf 47832447049751) (lf 47832447049751)) (lf 9150449853405433594008) (lf 977398781112287384) (lf 2056371)) (node (node (lf 2617548835) (lf 100066832859176) (lf 2617548835) (lf 2617548835)) (lf 15235375299) (lf 6913040483) (lf 2072701)) (node (node (lf 58827026554915) (lf 125358553464916) (lf 58827026554915) (lf 58827026554915)) (lf 1663051) (lf 66527500754985) (lf 3375385))) (node (node (node (lf 1695903) (lf 3391859) (lf 1695903) (lf 1695903)) (lf 105015777091735) (lf 9003002018649834291348) (lf 132507192058063)) (node (node (lf 84628054252200188107194376) (lf 786439) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1482925) (lf 122610245001371) (lf 16980582645)) (node (node (lf 29140078370853) (lf 117659824472116) (lf 29140078370853) (lf 29140078370853)) (lf 954873085387358340) (lf 8634112179769926238370) (lf 140203706269886)) (node (node (lf 7449485359) (lf 125358956118106) (lf 7449485359) (lf 7449485359)) (lf 5436465227) (lf 132506789404873) (lf 3424565))) (node (node (node (lf 14161191059) (lf 3473789) (lf 14161191059) (lf 14161191059)) (lf 66524279136297) (lf 999917328870719638) (lf 62129856946225)) (node (node (lf 14698111123) (lf 12886089792) (lf 14698111123) (lf 14698111123)) (lf 69823350956087) (lf 121510733455517) (lf 8523800631)) (node (node (lf 30239724216359) (lf 125356540198966) (lf 30239724216359) (lf 30239724216359)) (lf 127007486189767) (lf 134705812644037) (lf 8389533761)) (node (node (lf 106114751783081) (lf 131956697071716) (lf 106114751783081) (lf 106114751783081)) (lf 1712209) (lf 1925227) (lf 3424585))))))
set_option maxRecDepth 524288 in
private def p2188760 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x187448a86930cba16bc2c8890e8e17246c485870b17271b845c8c779122d1c2e485891b00de01b40218645170e245c3858693171f1df448a4b8d890212c425d890511ea2e2e2088b89812e10fa5c3c91b170b1de44854b838bce0a4c47b4b818b922dfe1a7856896fb0da45bdc343076d29263c68a4896f30dcc2324b7796da23ea3cec79d10212dd6349891496e7170c48a4b718ec624725b7c8fb123a2db6185832696d70c4c47d4b69812e08ca5b3c56910721e763ce8b6590fa1d025b1c34f16c315a455e843a867b1b1c19e83cf09b21d325afc69f0d2a058c5ae8ab30ad52d763518695012e058c144823496b70cc41b24b59884a13925abc083019d2d560c681b696a70a741314b518eb21d741878a80965b0e1c5964b4f93562d3625889ce967b2cf45a689430b8e26b25a6c5d10b8a25325a5c6610d212d26018803508fe236a5a3c04300de19143494b3d967a27fa5a2c9150ee224725a1c5af004a009c45385c10b9a22dc45a8b418a9a162259fc289006e037a59ec9b10b9a254259dc5b50b6e250a280c5010095102633184090d212ce61858b378e561d7259ac6c108b52cce32e85a495a312bc5684b318bbe169a597c21b048d200642d8800965b197c2d24b2b8326099a594c3690b592c9e0eb804a964b20542b887a110792c8e37282b30e2d2c8637282b30e292c7e3d2881908c92c764418878963719643ac481d90de207258cca6908c92c5e4418818834f07f40d34b15952620d2589c3730b212c4639b875c961f210444187fa961b0cbc1c547d9842208d23d1c7a30fb12c2e318868c85eb0c2c17a4b0985422b8a2b9c53f0b2d15b62b686970ae52b8e1818ae2960f06342d34b0595d21f4a581c3f90d212c062928aff8cde1d6257ec3810b492bee57687c0958f1d6c563875c95f307c40314af78bba1c4a57ac6dd15152bce14d86e50e2d2bc616d82d900952bbe37282ad0e2d2bb643d87dc95d71ff4574c87b106d18f631e804a95cf20cc3e14ae58bea1c4a221c5fb156910f621e869908852b8e110826495c310442204adf8fc2068c3eac79f0fa92b7635887db1106217231fc63f00952b6e2f28ad9856e1c52178c65d0eb50bbe17882ee95af1b8c256871895ab12b438b4ad3895a2b46211847c959f12c43894acd947e1f6a565c79b10850bd610c829504c90bce17982f500951f963d187e495930adc10481b6958f149c3328062958b18ec34942ef85de012a561c7a110292b061b4847c957f110455ec83b10b6204a55dc2351573205441987e2956f21ec4074ab58dca0ac438c4ab394e21f82558c51d08fd2abe29f856e955b0894111801684730a8438a422f845e1a6c11c47c785421c5a3d8c35d07791e4602787b10f221f1c07b4aab8bae1c4a554c7a110052a9e25a871287cb0ddc23283e50b212a963a8881d10de2212551c2ad0e29145e38084190a2e0ddc2324aa1884612ac23e4a9f8bbe2a7632e86909537086414d826695331b443844a97842209c40c182350b2e2a563ed8a9391062102548c6d9069e15ba547c53f0ad52a36087850695171ca420986b0900b108c256847a8fef201443a87f695130d7c2c44a8187f22a02543c67107f2018a542c5410c3a180a541c6570c312a060fa806294ff156400b4a7d91061f42529c2c509cd293e52789f10e4227dc48588b314a6293c4f8872105ca27da53dc317062a018a53cc43b06d20d0c1a04a778aa61b1a53ac6630eb1299e05f80bd03092996497809712c5296e3f5818790b6211a0c2c185030e28ce51980028a07140c0254a4f949e29944fb4a4f949e07240e1890b11c222cc39189dd14a2012c0878a5b149e071c0e4871d12162384459871f0e4627e44ee83cd14ce005c539c0ff09c929c63cf883a94df02ec1294a6d83060942535c467087e29a652f881894b7293c0e381c90e3a242c47088b30596296c4fc8a6513ee1c8c4ee8a5109d6299e291852100c5299652781c3121622cc5294a638aaa1b1a530c43b14bf1e944064a5d8b16160c2f881729483000c0b28a4094b7293c0e1890b11661c7c4fb8a5385ce012a528c4330862005a527c90b1166293c4fc871f14b5293e528871d14a6297c36182d50d82242c47088b3062e0c5452780630c2a295c4fb872313ba14842754a518e3a294c52f86c305aa242c47088b314a227e418b831500c60f2c52e4a5f8e3a23844858a5113f2298452786190c22294c4598a5714be27dc39189dd0796018c18a8a5905a9298652889f914a61c7448588e111660c5c16a86c5044e08a400b8a5f0c2e295c4fb872313ba148c2754a5f921622cc1e68a5d93ba1c8c52dc9f7147b0b9c51e4a59844e08a400b4a518e3e27dc1738a5094af0b9c31c4a538e3a242c47088b3020e294c07e80ff148a29545278a5113f1295630881db0095294e4ee872313ee242c45981071479294648588b30e3e28f44fb4a4f8cda19ac0314a4d8f621ea601f87910f51292e325859294931e2c0014a478ab60f3430b4a458ab6157400b4a438006290601f878b10ea1e9a51fc8830fcd28f6172804a8c7318e40254a3b8da208c2514c6c3145128e61c08478946f0d3c4d54a358e021642519c04f0f1e21dc3d84a318f62013a517c85d110621aa516c3350662183a515c0c908f928a60c685a8944f08843634a2586b6116a511c0a5048d) (ReplayFast.packedGroup 6 0x245c2f281b3037205e40c6826d056e0ac415d88fb11fe23e447a86db02ba05941088a4d122a190430e82bf06862b8448280bb0e0a2a7412a832d082210743f3890300061e9425a878b0f7e24043c68131069a2e62570c4b1095a24041a78902953b23d4240806f00d2118405d870504aa1ac43f6871d0e421ca43d0891b120e20843a6846909fa0da41db84be857f1b6c41b880f090215a42e28901096a12c448182bf1209293621c891d14771dd448547c38f86245243bc06f00da186c34947cf82261f3c48741318262024c06c478f90ee1e3a3ccca4d009d0f1e1e3879910111f3e3c289150bc21f0e21c891d0b2b1db4485456381760952089c83702ae24442a0856107ca015402980430b1e044c48a86410ce6187432585b10b2a15a42b189170f0b1ddc3c2891b0f4f0b7447f45638686245402a80510ac624041a78903095a242c3be8b4512361cac3ac874d0c4b13f429445958b62055c240806d00d21a5436686db0db2159c48b88f912060ac425a84ad03622404482890b02f20dcc2038593161e0e722b1c06f00da01a402a8053119212c42fd81b303720edc1528a3a8227055c089806d00d21b3436d891711f217dc09fc2b10371044e2c7880f02ae24442a083e5090201bc036806900aa014c2b181130c36188431286230aca1a3c349891b0c9219e42fb85f90e56245c3a686f5027e06c40bc859310821e94435870b02ce23e4261c2ed08e723fc143c7871215059e036806b050e09d45bb88fe827f245c37a89010e56203c2b1819d10be1f742a0848104da06b4385886b0f4a21042c98591027e0dcc1b68905098613f4257890711ea1ca40b386b117421086107821111f60c4c13584730eb9059e463888f00ca1abc21080030f161e343d387cf007e059c0498232898724041b9890506d213b4240890316f610ec207847f01c6130a2b1c157090201b403485af0b6616d42b181b9122e240415884b5096212ec47c8903120a23d415fc09715c1044e2c7883702ae24442a083e500da01ac034856906862a74480834f1206165448b811304da06c415f87c311f20a1c47f832712160c2c511c76d12391f0e136806d00d6086412380a511ea0a4447f832705da0c2c5b8891a857f09b402988c911f6066c13a828102a20afa329c8ff05da23e215fc8f9144623d2089c9110a82055c1a18a9d12020d3c4818595122e1bd41a38561090201bc036806900861c2c43587a50fce210408981b102f2164c2cb86490ca2195432983730d1e24744828645095e1cac48588f50eb60be45cd88fb06162e7a089c481122215040ab8343153a24041a789030b2a245c38588730f421f0c43587a510821f9c37a83470ac201bc03680430226192432886550ca61a3c48e86450e560afc2cb8373120a12bc47a875b05f22dac5cdc8c7111e019412882570282085c05b8a32857f194448e872b0ca6192448b86f5072a23ec5d182f9057e0aa415a88f911ea08445cd82529747194448e872b09790afe17c82bf17430b8c47c42bf91f6245c37a88c7111e01941158211057e094c2578a6712090e56189875a82271bd424085910b260dcc1ca8371120a12bc48588f5022623ec14e8b9f8f0e23fa089cb9b01ba044c09988f9055223fa5cdc8c7111e019405980b70309044e10888c7111e019412980dd01b6044c04681848b2b01bc0368069095a12e42fb890511ea1a440d981b906e61c04324817904da0a94158859511f623e4423821101761e7c3f58254953b163c240806f00da01a402a8053119217e434881b3076e06e4324817906d209b42ca88410f4a21ac3858917054a12c451dc19b002a0e3a385c6f50e1112f6324875a887301bc0368a9c87cb1c2c36f8917173623fc1f2876f12390f9635c86c90e161b7c48b86eb11f21b9c48686e912062e6c47f828709021d1c5cb8b9f10da1e6c3ee8ba110d61e9442e884110321f9c3a489110a821adc35a86b3118e223c03288c9112612f44878ba305f20b0c162831311f608441298251087208cc51d8a8b016205e4353808b02ae241c044815509ca005c28e8329120a0f945334ba3897a243c35c86c90e161b7c48b86eb11f21b9c48686e912062e6c47f828709021d1c5cb8b9f10da1e6c3ee8ba1101e21ac3d2884112221504359806f00da0154029875d0eb6192433985930b221a4c0bc8b7b120217e447b8163030608bc47d809704c609ac07188f496f70d3c1b989050a3a241c485841309de10ea25ec70b0dbe245c37588f9173623fc35984bd042223ec189875b0cba1e1448a44bd8d721b2438586df122e1bac47c86e7121a1ba44818b9b11fe0a1c2408747172e2e7c436879b0fba2e8441b886b0f4a217440c87491222150435b86b50d66231c447806500aa10e451d8a8b0d4e058c48388f716f60b1427284e90eae14741e884bd066e179c2d24b7b8a82120403780690eba1d6c286851d0cba241425e891508ca179c30e836916f615a25d0c6a30de61bd437b86f9046628ec48e890f120a23ec04b8163062623d447b80c9031a09aa5cfc28700de01b454c876f0f0a1bd448e8915121e2e7632e868e97370b7438544398a821c24435886d0f4a1e6c42e87dd106e1ac41198a3b082e105421c809902ba059400185690f16188c3c68b998f4e00fa5cbc06f00da16bc2e18b74972b1504037806d0c36)) (q (ReplayFast.packedGroup 6 0x2ac48b86cd01ae022c08983e50902010444988f9015e0a34226822f0fba1e6c43684c30e121bcc48e87438e561d32261c9110653187448a85af10ed0afe05589170d9a022c08989110a820afc47c828d045e1f843cf883b0ad616bc2d985c30f86243a15fc4c3170d02ae06b808b022624442a083e5090201540208893057e24142568ae11216240c05780ab0db20904008801300fe01ec1e883290ae220ec3cf8813088210f420984ed09f2241c5cd891a86531584488806f00da186c310861d1236245434987cf0bba1d0c5d542bf81ae15841f2891100de01b40208893057e0ca430d861d122a1a4c3e785dd089a1d0c05780ab04820044009807f1757157c363432992160afc194878d8db62e822b2c3d109d10ca606b82bf08c2022c08989110a8215841f2848100860ca42d7856b106a20ec3d2879f103221043f08565120212fc226878d121e1774320874d0e562d123c6c5af0e020dcc2cb859102f21924328864b123a245439587590bee143447b846508d6060c35780b111f608dc54d88f88acb1c442d780531192010444984b50aca17ec2fa85e3015e02ac47b8915121e090400880790c96164c0cc818304ce23ea194c3e50082224c1948113122215041f2878d0ad620ec3cf87e1172e1c525d3c3730ca216425cbc08b04da091411788f88f1b0f943c68a5f8b9a16d448a88f7121e2b6c21c88ff0eea24723c6c5af0082224c2e28329920212d405782450e290afe2b0804312361914485806f00da01ac3c0877d0ece23fc48a891d0d261c4413fc305064d044e488854107ca055c089879b0f82210c13f8917057e2e5c47f878d065223dc0b188f90436091c04582e314be246c48287210c422eac47a828f174e02c405d88fb04ca0c4c3b4891c97571b4c24084b90976240c485890108220d3c27c879d0881297e24084b10966242c48088f5026600dc14780de8f1b09fc48b891102261e6c3f482bf172e23fc52f878d11f12ea639b875a974f120406c81331215297e388826d02ae1504240806d00d21b6c0b188f7054a0aec0d988fb11ea05e4108825504a202ec17c82ff120a24742568ae10e6e240c3ae80970a3a241c2098af50882297c42e4b9784fe245c5cb82b7055a23dc0b188f8972f0afc13f891702261e6c42181571222150419488f702c62d9e16b88f8865301b403481b1037205e42d785f70bca2454525890e857f09fc48b8157122201b40358069057e0ca447f8b6711f2058c47b82b703721794193890f0df61c0c48e830b11f52d9e34e86950a820ab45b78905095a2b84485890305da246c31084f916cd2dbe036806b0e0a1bf45b7432986522dee1a689148acb12c42f189050e02243a1a6c78912150ca615f827f122e044c3cd87fd0f82055c1f2848116e2241425884b3095a2b84485890111ea240c099834d0bee1c4447b816302c2056c01b828f11f20e8c19480de869b09fc48b8b71120a12cc47a890b026612b448184b112022b8415f81130f361ff43e0815707ca12041a688fb0aca23dc0b1816102b600dc14788f90746037c14d8329880a0ca22b2c06d00d20a940dc434d8e061bfc5bd42bf84fe245c0ab806d00d216bc15f891516e2241425889010b9a16d447b890f037210e4152891d0dfe23ea15fc5af00da01a42e385c511ee24040dc84b1054a1594482427f8902044c3cd884310da11cc16e8157122215042b0806d00d6010c48d8645057e23dc0b1827f11f21bcc37c891d11f60c2c14a8326857f01b403482bf0dea1be448788fb031a0a740d842bf8d9a2e5c037806d00d21c241368777036206e448a81790bc21a3c48786490b2509fe366806d00d6172c384826d04fe1d8c5b74113822623dc0b188f9149a044c47b834d122e058c47c877b057d2e6e39784e8965f0bb448d4a9d8306165a194c8c91126022c1e382470652188e10e821f002d10562a0862306a215a21a6c11311ee058c47c815b02c220dc4078157122215041f28481069a2a745978905096212cc256890111ea240c2e686d90ad2186c31086230c3a246c48a87cf09da10f421d8415078d2cbe1f284811736240c25a89010b9a2cbc36982be974b177438a4ba391061efa597c9110a820f942b4861b0c42187448d89150f9e11345974b9b8db2104410d84410116091a5bac06f00da186c30e8b74953b0ab447f878d8e22158403682e312362d1c2b3c77f12290d3608988f702c623e40ad8161101e12042b38ae1120a0d3448084b50976240c48588f506a20d2420883c7087e13e415f45658e0a23ea1e3c8c7111e0194047809514850d3657089050aca044c47b816311f2056c42781571222150424088c7111e01bc036834f069a0d1c48184b9121623d401b878d122a2dc454e826d0e220a6c156869111f623fc32480bb026603743df87a50fce20645cd86a90d5e085c300846700060f8428783c70f2d2e6e12a825303060bfc5bdc90f0872247254ec56100862a74171864496e31bf4380891d121e2dae2ee8438953b242c1f2821b048e11343e7891b0f02293616b88fe8f9f01bc036805500a61d34349868f0e56177433c478d822623dc485816311f21df415f478b826623fa196c67b0efa2d1448d873509fa1d3215fc2e3123504c63c488fe8227217c0ab89110a8215841f28481118e223c036806900ca010c089890f0f9e) (ReplayFast.packedGroup 6 0x5345ba856b106a1e94420824d01ca15841f2806f00da01a44498b7108721a445a3890f0c921cac2c8836906e6240425a84bb076e240c47a83650666025c19a88f904361b1a1ccc34f08750936485891d0dfa24440a681130a820f94240806f00da1dc448a8b750ad620d43d2881910ba220434883990c92240425a871512061044126439992221504089814d123a1dc448a8b750ad620ec3cf87e107ca1dd438a88ff04da0e6415686af046223e20a6c113122215040a6891d0dfa242c3b889150bea2ed4480856b162a1f0a0a6c14d12221504089891b0c4215ac41a87a510821114426c915106f1df448544458bea2e6c480414d822624442a083e50e5605342b5861b0c3a1d3448a8b710bea24045488903172a11145db8419120d053624088350f4a05345b885f50bba2404487878b081e104420c8903176e241a0a6c14d121508de208843a829b1cac1f280430ac219043a684ed122a20dc3cd882d106a1e9440c87110902053448184b9096a13f447a8901120e101c20c850f0a7604cc5dd8b6f11fd0536276883b0f3e204c38880ab0ac20f94240805500a6010c0208893086e104421d8505069e24042f185fb171a19cc47c87590436091c2688175029a1b1a072c113122215042b083e50902010c07284b51206242c11b884d0bea2454320861d0ad620ec3cf881314be2d12426c84d046e039425a89030822242c08989110a8215841f2848100de01b4034804316ea15ac41a883b0f4a1e7c4208813174e110427684f90686246c1db872b06d21d343208b7108721a444878acd8c92164211bc0e5097623d4485811307ca16bc4268b55046e143428789070e6a2df421c87150eba243c13682f90b6e23dc15282b111f623e405d8acc96fb16bc42680e512162d5411b850f120e1cd428684bb11ea044c1f289150b8e16c447b890f0cf623ec05d87150eba09b415882f911f22b361088235159a094a33dc06d00d219ea5aac5af00da01a43828b710e0223ec48a890f0b8e23dc33dc2a516a908de2d7884d01ca12d44818411097623d408983e5090208dc48a84390e2a243c13685b711ee0a9415888fb11f202ec108823508ce0afe58b87da846f120407284b5120616bc42684bb11ea242c08989110a8215841f280430cf6171c2d8864111ee243c15f86a90e3a1c8448d874d05c613b447c8ba7157208da15fc411057e1e944068a5f974e13b427c874312352136072890b123a144c37e84b51206104408989110a821204037806916ea213440688130f4a1e7c40c883b08ca2df42b8484d890212d4481891d12162e9c27c891b065b1dd43d340e587ca240448580e50b5e171452f43298eea23fa072c9010652106448386a70d42103c488848102260394481890b08c21504037806d00aa0144196891d0a5a1dc448a8bb50ad620d43d28841109a1f0c5df86490d212efe48885410c020efc5cd872f09fa1382196c9010652106448386a1081e2444240811301ca240c5db832d12292ede39a84b911ea240405581130ac20f9424089110086224c5db864509fa11741b08331066a13a45dec2c90d8d2ede2a0806f00da1a4c34785f70bba192447b890f006e0dcc2c888410f4a1fec41a839f0ad60d0c310845d09fa246a196c3290832241c488848102260394481890b0ac20f94021867b0c820cb2194c9110902044c0728903121615042b0804306522e5448a86410c3a15ac41a87a510322d1425c88f507ca12045db8bbb9216118402a80510f121df419688ff1236241c294850f1672119c5dcc0bb11f52ede485870511f61e2447f82a116dd2e564858113122215041f28b7107322e5448e8bb50ad620d43d288410f861c525dac91100de01b402a80530c362dd42ee86790d1d2e56485839916e2044c1f28481122201bc03687150bba243c1b9878b0f4a20d4547861b0c421a3c48d86490e862e5427e8847120e1e7c287881f08c91e2e1b98b711222150440c884108ca2e6c2c8850d0e561c96324875887332dc408989110a821204037806d0e222dd4348856b0c9220d43d2881910822174440824d123a10e4517424d8e4a144c358875108ce1dd412688ff054223ea194c9110902044c0728903121612e447a854107ca16bc2e285b50b9a245448788f716e210e448e87250a262dd415f87a50f7e20d42b883990e2a09b415b878b01bd0afe40c885d08ce1ac405880bb041e23ec0c682a504cd03962a083288157044c488854107ca120404580ab11ea0afc48186d901ca12cc25d890512020ca6208834f0882204c3cf883b0ae20ca454840e581ca242a5d9c78717630bb447f40e5922e02ac47a80e500da01ac3b68787123a2ebe13f88fe889b220c3ed42bf81160afc48d80e50a82120425c84af014a12dc2268917120a242c47c89010d9a1bdc2e48baf10da1e6c41b856b0c361d0c5114baf95321db40b3891c857f150431082bf120612e459242bf857e2c965c28916857f1b4c24082bf0976242c482890109f20d3c5928ba6975b0ac438a4bab8a2624725d3c411087d0afe48586d3090212b457089030ae213e415f4b9b8086158432289110a8201bc0368b470d1e2dc42ee8649145f2c4c48748778b661ac4517870a8f8716bc2ee8ba7121d130e0c985a8857f2af421e40af87a213aa055c911057e188448d82e312220afc310891b0c36))) (q (q (ReplayFast.packedGroup 6 0x2d5452c83ab882221ac43687a50f3620644078a7908c9038e48189051216120c20884ed00d601a402888c90082224c58f83ab0022087411180ad11f223ec06a86dd01d223d407184be87571c5436189050906104427688c91126297448686d9029a2ed4333890f177624041d584bb07620d0447a8881002d2ed6361875b059a186252ec5af0d86241402a88c90086224c2eb85ef0bd2243c1c68901122a1c041b9840708ca20643d287fb073a0d0c1a08017043e1d2c52e4b1f8d86240c482890b0906014c4648711176a0ae425d8b21054e0aec47f890111f223ec36e870502962f240cb8b1f121a161431d8bbe963f10445dd834f121e10ec2d4880d06d22c7a5e4c9010d86241448180551192224c00a815107122a242d4890d1776243a0a5c0431126052c0b94bb5920623d425f8bb5043623e25dac26d041e1b745c6809714d52206208821f044a23e447d86dd01c722045c6409d80a2015429484d7120624144858483034e14bc5cd84110a1a232444986c701c61a5434d86cf0dba1b6448b88f9121a15442a98017013a09b415682b305620a6c47f88f511ee23ec05d8b6f176a2f1e410857990661fb204ec7150bde15e425f809d048d038e5cd852f00a2015429484d7034e143427682dd01c52f16036806b04fd2f0e00880130abd2e0e182875a88e7206c43d885e88db039438a8097057223d2071c6c7120a240c02888c911fe11cc48b846d14c6153453f890d01560394044814d0e2a038c47a80d3012e0a6c47c414d8b5e0532236c53d120624144858483082201544648893121e1c0423685510aa60e3c00b8b83120212fc1b984651032207c3d2879f101a211c5d3808b0112038c062871511f616bc2f885971783060c47b4b8380de01b403485ef076e15ec3498bbe88db243c4818905090624345dd890108da2e0a5dfc78912292eee380841106e60d3c2328a6908752e0e037806917060cec19a83b6970701bc03480551192224c1c78365076d2dde2d785b10b6e1c5448a88f706660aec15880e511ea025c47c4a7f9192224c2ab8a7e8a5f0154028804109aa1424395852e8ba71a44349865d0c76243c2d9890c855f0c0c19341a7920624140d38917090e1b3c15784110a1a13b402a80510082242c296850b0f0e23fc2e988f516ee2d54435886d0f4a1e6c40c880f16de2e9c47d809705ea23e25bbc06d00d609b41408b7696ab1bdc037806d0e1216bc3c18915155f1d2c34945d3890e1bdc367841100de01ac03480f101d60aac15a826d011623e447b8ba7101a203c3d2879b103221b42328a9906d216bc2e98b54834f069c02087170dbe142a0d3c2af120a240c28684ed00d601a4020889304da2e0c47c81a711ea03ac15382bb011602b447d88f700261c141088bbb0e26240c36e806f00d2224c3708aaf06ca1f8c1de87a1120220542428ba69777240c36e890500de01a402a88c911262eec486836502c608d43f187a1102a2e9c24289010bc60e3c1da4bbb882217bc2eb8901121e12141b98b1996322e9a0d3cb8311f21b7413684110912025c5d3880d101e204c40a87a50f361e7c3d088190fa620ec3f18b6f11f60a8415288ff11ee2abc38981a708ca1c045ae890f0bae2432557c6e1121a058c11741a78b5e2abc48785e30bae1774480890d122a00dc0b181a6955f16bc1b4806f00d20dcc48085ef076a24341a18163155d2dbe3828b6e970709b42088af30dca2df415982b1055a23ec47a88f711fe02ec24484671032207c3d2879f0fa2203442387131706240401b8bbb121a1b641cc4bbb8b5e175c2f4890f122a060c5dbc1fd03492e0e2d7806f00d217bc2f1890d121e1b6429f81830876165c1a18369076929ae40a87a10fc608ca236c7890bea2452157c90512061434276805111920104058890b0a16120c15789170dbe2e0c38b88f908da09b436e88f501a6025c1508ba711fe203c099879b0f820362157c905090602c4208806f00d601a436786f714d6119c0458819055e1e9447c880d10d6025c21d878711ea0d0c47f80f3056a09b447b8bbf153111b647c806b00d20104449846d018a0a9c05680f288db02c44818905082201bc035806900a2232444988fb01aa1c141088011002601e4040808301e609b415d82b911ee23fc5da87ed0f422084233846d090a0da448083bb0bde0d941da4bb580a6010c12a825303060be417f890f123a1cdc5d482d50cce072a5c1c06b00d201444648bb7055e245c57980d3056603ca157c0b1120a1044037806b00d2014446486cf0dee121c23388190f4a2034435843b06862e0c06980f304da0abc5e04b838686241424386f70d9e2eec10f8013018a23d45e18b8312020d3c48686ef048e05bc47b829317692e0e48286f700de01a402a88c9077a0ed42d7838f17061c225e1c06f00d209b414b8bc18e1223dc5dfc5af0ba60ef44804bbb80d601a402888c901a2035414c80f2976f02c448280511192022c03c80d515e6245c2438a6b88221b3c37b8a6a976b174c3844b9b89a201042824b958dba2e2a5bec6f70e0a245c14d88fa810f0144020808702012dbe05d846696ab0eec4804a5f8082224c03f80ac9103203438280bb0f4a206423342bf857e08ca222c7330dbe1d6c3ac874d0586015430a861109a60cfc1e7433380de01b432c86330d1d093648885410226) (ReplayFast.packedGroup 6 0x2f6e30e8bda97c702ec13c8b6f05fe2f865e3825297bf004400a843497bb28fc4064bdb8a8215aa557c25304222e8213dc25314ce09420b3c26d02ce09ec47c47b38f66013a517c6490cba054c517488780de01b4557465385220a3432947c386261d721d5c90700821414283890b013a2f6448b84b5095a240448284190a1e0eac48e8727168a2f6c48e86fd090201bc036890f06e6119440f882110b620cc423888717ba2f2434785e90c662434488853f0f852f7648e806f00da01ac02980550c9219e43a886330eea0be434988ff0e220c9a5edc06f00da177455743ab895a241425a890109021cac3ac875d075624543c48bd487571924037806d0cba054c487870106e6119440f885b108e16442d785b507552f66485809d0b2a24743c388ff0e562f5e182875c8ba701bc03685af0ba52f5618288fe976304cc5d84bcf8c761a3a5d7c787122d2e5e00980ff015d2db630e856a89b7136c07f8b6d0d8d291e36283cd148e0b4c2754b6d80aa014c464889314fe29143394b1d80d601a415984b90f3d29f616386168c4b01b4035830b0acf0a84193422d92221964347409d8c4a246c04e8b2482a7197432c890f0a8e244204ec625123608b4036806b013a242c3c08bae813b08b4312891b02a6241404e84ed00de01b402a805104da159c25a87111202242c29487810efa1cd447f891505420adc15686930d2223ec47b88f90c36197432c87050dae084448789110b82060c39085470e822c745e1462582a6027402a80510c49159e04e86e30e26054c4828a7d0e0a1c0447d890f054217742b388fe94fb027437187130b5e09b4116815300aa014448585290f021df439a88ff122a0a8415b8aef057217742fa85e911f623dc47c88f5121e24044868211030600dc29f816314fa068a0a9c153045b24741168ad58f36246a566c6e315a92b063f282308f3f0294079479b8ece242a295c06b00d2032415380f0845b027402a805109fa14aa0a9c09d008214742838153045a1e6c47d891512161f5c48a86e9121612b438b82a102611e6e34a86e90df21c0c48b890f095a1e6c38985e511ed08b60a9891500821474283890b013a08b43cf87d78f06245a3e8c06d00d62db23d2c5470b211e8652c86c68f3f1ba421180551192010444984ad0e2e1c4c3cf88f7057617ec2f882b1054a17943d0847d161a0e2c22d801301511e8602888c91126033c009807906c2116a3cfc6e9095a1c4c2d7871704da245448584230082224c3cd890f0f3e24342f78b97120223e4203878911fe0a8415c88fb11ea060c10884a5006e1e840d181570fa21e943fd8bd48fa3243c395805511921f9c5e182550a7a151c058891108fa18dc586858a8f431f443eb87a50f421f9c4018255074202c4560479f921e067437487130e2e24542b085fd0f3e0b8c47c816311f209b448a878911fe0a8412f88fa94fb29f45e1479f8b5e1e7c5e747dd85f21d6a3cfc7e10f3e20ec3ed87a5108214fc037806902c62f4c2b7861b0c3a0d0c48883b5088a0da4566479b8dd212b438985af0e2e09b448a890b084601044498b550bae240448684070f1223fc1508aef057223ec47c88f502c60844252803704621f743cd87fd17ab0e8c1d0834306d2116c23e807901512f460458bd484bf0844118422d82a62454020851d0a0e0274374890b0846097c48b84ad0e2e1c4c116890d0db62f3e5cb88f8845b16bc136869b0d2e1cac2eb85ef0be2243c48088f7080e2e5c47c878911fe0a8415c88fb11ea060c252803717861e943df87d10ff6068c1d0822d06d2036c058847c97871f9c42082510b2612f617c84bc972f2bbc098425f8da223e4020851d05c6141a0a9c0410a3a141c04e825f0e960ccc39586e90a3a108c037806d00a6014402180410d261a3c3ab865d121e1c0c37a88fb122e17a411086c71786054a12fc0410a3a141c19989110e560274374890b0846014c0288043179e23fc3c38917095a1c5c38985af0bea17dc2ee85e911ee243c486854704be19243ab8bd111f21b6c0b18b970f4a21042c9859103060da447d847d0442032c363815382020b540a981ca972f1f6c41a856f172e2f561a1845a97a3224c11d82450d8e116c19a836084bf244438985dd121e151c2f4890d0bee23dc2fa85af0e2e09b4037806d00a22324347875b0c360be412f88fb03062f4423e80b104ae1f9c3d2883517a623e4591821b019e2f0c3634bd38db6058c5474bd1921e015446483690716165c19d88470d8e1e7c10787eb04a1097e02a88c904be096423e86c706760e2a5e7c51d034f010416e8506813b010404e81a70a3a14120d3c1a7123a0cb6196890a979b058c2b7460b8c160b525e5c4b316452f26037806d0d212ed6037806d0bba1a425cdc5d70ced2d5603780690702178c25883ba9597025c11a4ac58306164a53cc211012e23ec15388f494bb060c35885931596217a422c86f1089203e0e486168e931b640b1823115662a42297c6330cf10eae562890c84f709ec5d841a78082142a04ec05500a2027429640e38ec6245a04ec0410a161d2402880550a52134c48189051216069c2978b9b0a1a02740718917044e2ecc48b86f70d9e1b0c241850d09da232444988f9101e23ec112801707562d54440c26d02cd203e47c89170dee1b3c36184830a1a13b4464889304ea)) (q (ReplayFast.packedGroup 6 0x175c2ee85e3121a245448085410c3a0bfc27e890b1206122c20886d916c502be057814d00821c4c1d2c6e30a15069e0a38a50829b1b7c38940af80aa02740a980af0d821aec3f740af810602bc48d81a70bae2434369814c834f02bc0d3891505ff20dc48d423d90de20e20d3c06f00da1a4432e8ad5123902be041815309fa240c05788870106054c27e8903015e242c39783e51126232438a81a7121a0bfc36e88f9047a1d2c2c242ff8106054c397890b09fa240c05781a7121a0f9438a826d1126232417f829b05662df447d83a50b1208f611e816b14a21b1a1d2c8f5010602ec230815309fa12fc48184110902014c02a84ed06860e9421d85a5101a19d44418bff0fce2aba17fc08302a6242c27e8903015e069c48683e50e2a120447c826d0106054c27e8903082213b43a585830b0a0d0c0ab843b102a20cc3f1822f14f208c20d3c3e5122a1b6417188f908da04c2057c5d7121a1b640a640839192014404e8153120a2f2439781a7122e1b7c21580af0d8e0bfc23f8083096608845ab40af920a02740d3891702a610ac17f847f010612c448084b311ea12045e484fd12061cbc276853d09b6243c2bc80af0aa214aa2bcc09d02a624142158bc90e5e069c48b82ff08fe136c48780b1010612cc47a848109fa240c44988c909da29142a780cb121a23ec5708bc30e0615e447c8211012e09cc1298bdd087915e61718bc8815f10ac397847f09b6243c29e84b1120212cc47a848112061b7c02888c900aa02bc0678c030a57243436c8ae10b6a044c2b7883b10b6204c21e80971741136e02a8a7f0aaa02ba17fc905034e245c04184b1120212040a98bc909fa240c48588c900aa0da417f853d06760e2c2d085550a9a2454488890d080e1b6457085c50c3a0e74575856885ff069c48b8bc90dbe054c3978905085602743638b9702a624142158bc90e5e069c48b86df0d8e224c464833714b1020e0d3891717921b7c0a9872f120a10ac04e8893119211e4041875d09b61b1c16782ff14b1136e0298bc9034e245c04181530e5e241404e842b0dbe0154464875908f21c4c2ce86c306760e2c2fa84db0ce61824275408382a62414215809d034e245c23c836908f602c45e484fd1206242c36f872f1126232448e80830a56032c47a849b04421b1c29e8a45122229fc48787170e262bcc37d865104da0a842d788f90b2223fc04b884102662e8c06c4083923a02740a98905034e245c5e4842b08f20da423d84fd1206014c02888fb0dfe2a5c18e808285ff0cdc275408391f602740a989050856069c48b8bc909fa240c23d847906d21bfc54b88ff05fe02c448586df0e5e1c5c389826d0b5e020c2d08b550b36175c48a89010d8e24342038497069e083c1ce82530af2200a041c5af04da23ec37f836901621b7c02888c9121e020c06782b3057623e447b82110306094c3f5885b108e16645fd8bee8107015404180810c192a5e47d86df0e5e0144464805505da1c5c38988f905720adc2d786dd11ea033c5ab88f7012e02bc363853d0a9e1554486890f02c62a5a5e4c905034e245c0a9842b013a014402088c900aa246c5e4847b12161df43b387810a16245448e88ff0dc61cd43ac86250e2e196415c80af019d2f260d38917120a0104256850a972f0b24275460d8e7a2e5c16a86c70c1a13aa511c53f0b6e2f323ffc86f0ffd1fbe5cb8a7e8f431fd43f747458d8e183c1e68a588b43054c397842b112623241c285a10f4201bc03687448b43166c2d08bc88e8b1d14347859d0d25069e4858a2302a6027439a81a712150cfe19f83d09807224c4648017155a29da057c013010202ba5e7c5b30b7a243448084ab179d300630682d497872f0c5ffc2f902a61cbc5fe4bc3978624725fec09d0eb92ab644988c915592fe610c86ef0d8d2f6629f862716fd2f0e17f87a682a701040a98504889b19745f543ab88ca164419ec187103d0ca60378069119201541dd83bd06ae0e3a0a9c153122e2f645fc41a78eba1e1c5ea415397f2242c374833d121a0eac04e81a7123a1cac3ae87170e262fac13685af065219740a985f7121e23dc17188f906261b6c0b188fb04221c0c0c18231089a2f0a194c6e90e2e1cac3ae89150f120c8c47f41a79216069c194452f80de01b40298055179214bc3494bc18b5e17dc5e04bfb80de01b4324868f176a18cc487865112212fe6020850697ef01bc036861b0c421a3432b8910867b010419e8506979f16bc2de8bce97eb19243074bf38a9e1cec3634bf18bae169a3d8c5ef0f612fbe3278914979f1ec4480433d97de245c19e890b179e28ba3d8c06f00d21ec25e7c06f00da2f3a5f7c33d013a2f944858b4517d71cac3ac4bc19782164a2cac48b06e6101c1ce433d8dce0eac04e805300aa16545f68beb122e2fc45f7833d155619da19ec72d00aa1d7416182c1067a185a5f7c6e700a601545f74bf18dce014c02a863717df2aac3394bed80a601542a7854d0ce52fae2ca8be9921628be3c189148b2b28bc32c891d17ca165448b4be58c7601bc03685e90d2528be31d806f00da2f94488863b0c920eac04e806f00da014c0208055121e19e42a38693121614142d785e90bd617b448b890111ee1bd425182e311f20a2c54c887110b6211c5178591120a0da45f3c42308f1176e2a6816f0bb616225f2c5d50d25) (ReplayFast.packedGroup 6 0x166a5a8c6d917752d1e01a8b5094f31c1453c42ff896a0bfa3e7c6df0f9d2be636c8b80950f01b45a34a8385762be242dc5f110b529fe1118a7e908f1b844234a51853e2942408c5b717a51056372881086ab1b6420a4353806a2a1a061c02b018504d62aa8a8280cf019c09a401f803e0d4a04dc01f06a9006e00d809a94c71ccc5314b1b8e662c6a239c6e308e5176e37785da961b00d4586467b8bca19ea5abc03116ad0e3e01a838e871300d41c4438d806a0e321c5c03507150d8e0138362807b00bc01e440b80de102a206c06f081902a601180a8815b008c056420d80da0832105c06d041500e60178038807700bc01d413980d604e2540c0351501033e01880ce81a300c406840d38062034a0cbc033032d035601880d486bf009c1af413b80d604ea0cdc03303350666019819886cb009c1b24361804e0d821b3c02706cd05de012817682eb00940ba4173804a05ca43ac73d10e92d6e0138b5a95e317c45784495892a2dba5a4c10f0a152cee1c385ac8d170fec1f6869087df1a2c1f78692963f186430781c30c8d2b5632e8ba890b70adc56a485390b6214a3efc86f0fbd213e43d884e8f5f1ebc02747a586e61e9258ac6ab0ad12c2e27989ba960b04841934afb84221c1405d827304aa2f1c235478f8f1e000a57cc5fb09761c6a2c6c17904a9161e2c386b50b192bd62fd84b10e352bc6370871895d71b842f8871495ab1b8438a4ad3883226ea563c90311522bc252ac2d5020e2952557c7390c212a5e0c6826295171bdc37c89789513283437e89d294ff064c1354a7b8d361a6434a80bb17c229e2261c559098529e605d849308d12986241823694a30c24063826490eb1cdc4f5485f951220e60138588902b14fc5b14083902a020c17188ce902317dc5d644218826125c5b042d390be1ac2041ca5101061cac23082d30a3a10ac3ae8b4914f50b4e40886df0e561084169881511c617a431d87130e9a12b40878504902b2944041872b158e29440418a7a9023294404186df0e5619742268af70bba1d6c29384710b5615c60198af888432944041872b0c6619643ad82c314f6185400783ce85a7294436f888701061cac3e882d3095a1c4c2d785f705ba296441c857110210b4e3e886db14a21b7c44380830e560b4c30d874d09da0b7452c88391022239446b88dd11ce236443a834f082617dc38a8713054a1204468843b0e06205457a883310c90b4e52886df110e020c3958a5910221084018803306260b4a52cc665062a1d6a210c6db107210844084a518e56291e2928a7488431f4447288d711ba239c46c88d10b6a1082522c023004e116a1ccc49708260e62443c4b115c921d659d8571806200d446a88d70ae22332423c5e90b1920e610782111071210657d82328ae30a0c3a48ad311b11086381842088e7108c256845888430d3c545856914e2218a041c6df08c2020c3a1861b17ca243419989110a820b7417188ff11f21b6c23986830e2a1c4c13684ad096612c45708113120623d44808571012e108441dc83f0fca08ca239cbe5121a1b6c037806d0e561d6c5da86910626243c2d785f711f623dc108826f1005108636f872b04221a8c356820f0dba192432e86590cc6199441c80830f9e2f94210890f0c3624340bc834f0b6a11cc2c94839902200c401985a111a120460318a7b1021206618d88118a4e1d72401c1630f622f4a3f7c8ed00c51f9e093847e8fa314fc2a08a048f7b15ac3dacb0503451ebe43a87ae8f632acc118478b86620f423a2c59108e72c542b441538d6211cc23240e38046009c22e409d8c46246c057891702a6027448780e3123a1cd43bb87590ceb197448a40e38c46246c05780e28183013c06087b510aa1ef2311c0af122e1826304890a82cf09b40b387d111f5183621d8abd0add18263c387a68b430c4c135452f89d60eae16786c684871c041d5414d867a1192057c1530b421cbc04e814d0eba2f540578b7a834f090c38a414d92162d14057c1530b4213f448181a7015e243c0418be5121a1b642978333029a2ddc126452f82a6168427e890317ca243436c80831216120c057890f09da247429785130bea2eec480414d82a6168427e890317ca243436c80830822242c24180af121e13b40a685af0bea24041a78a610f1516860a9809d1236242c3b38781123a23fc39a8bd68b371b4c36b890d11f213662f48aa2874b084453742ff8bea0ca2169c22104d5069e02081a6815f010405781a78dbe0e92057c0af02a61ce42aa82d3034e224c4648a5109b207243a58616834f054c16984fd034e242c17f80af0aaa1ce40418461013a13b4363859b079a13ac1678bfd0e261c545d58b1e8b37243448186d9090615542308893119201541b28aad11f615e447c859b0712169432b85a08b371c14208806f00d20ef41db84bb171a0da447a880d0176220c40c84688af3224c464862285a7069c057855502a61ce404e80411126232428584250d8e29642aa873900860f3427582d3148e2a0c32341a7815e0bfc2bc86e1121615540a988931192166c48d86370b0a069c2d0c6671689069e2aa87390b4e069c3a2459b815e0bfc426857980de01b432b8b0a8a5712d43d844db90de204217fc90b0bba245417f846d8efa246a17fc5dd015e02744858b450cce2faa057c08302a613b448880af0b5e)))) (q (q (q (ReplayFast.packedGroup 6 0x48409d4b798e022de251ac64b146932fe0248644997b1c042348cbb867a165a65cc70106e6170401b8597161e0e82190c18301761c041b985c1006e29e440f88230faa1f143d081a501ba0c8412b4cb786ea0ddc5194b278e9a16140878b26996b1044244809714d61102288c48f0a222f22659caed046532c60e882d4995f1dfc4d14cad8422200a655c6e308bd32a6377816f0b09329e39d86c700fa089c01a4c898db615046448bda994b1ab41184ca3991215a2650c90b001a002c4374a4182ba2902615c5551855327e1198ab9087d0dae20d836b08d132760c682a50369292e2a38a4a9937003400780309933008c013845e992f11f41fb8b0c992b104c2654c93840e1a3a243c487186932460e9820c991f2b0c3e64c8d8b8e2f6e0b18bda99172ae4220467f8cfe0682644ca710f55321e1a5839c990b153c31b8025004e162a641c6b708f132062a382d28c530d443148c2e85170a2c141899e98ff025c2204c7d86ba1bb42c14c7b8a9605f42c94c7986620d8259ac6e1096a17bc1ae8b350b1131c6638839c98ef104c21d44ab884612ac22a48cb8976232a63ac6e10b0a162c639c5ef06bd2da61448b6898e32c5c3fd48cb8dc2232a637c41108c928e62588a3898db0fac2064c6398c61382635c6310b0531a62c581490c2d319e2ae86c698cb00dc1cf4c63824a13a21b7c40106de0e82317c62f1191318647c800b001e00344304b0b89f22c2a62fc42308b5300e3718c0298bb14fc2db856e98b700344154c59801a21a262bc6e10bd208e262ac08b08e5314e1ae858698a30324077415982b2290a20bc417012210fa627c1870f55312629f8748967f18b452145358a8a150c3c743a38fc62b9c56187e1100229c404b849b006e0d3c6248b3f0a6a0e8a61fc4bb187d31363d688350ad5312e2598bfe98930d3c2e6843b0d562a42623c1df03c60682622c4b1120d310e45a86370c7622e432688bc98830d3c21e4c3f8bde1c4a61ec4b3112d30ee455889718530ae46144c398976241a61bc5e90e2930d620884669867003c0058032880b1014618c037074530be0b1856c985b0fcc3c54c2b8cae1692614c4b30e2d309e55c843c9577025c55d8b88984b175c5a04b8989362e22611c6e3095a1c4a5e8cae915da15bc5e882349843032423d441f883e0b4a60fc18102fa28ca60ec5890b0607640b94c1b8192099260cc2a11329305e1fa83ce982b065c42fc015028e217a609cc13137a12144d54c138906122c4d24c118a8e303e1b98242981b0fe41c44c0b8a9a175c2d24c09884e0d6c1a04c078a9a160a602c5af0ad5300e25c8bff854e1c5a5fec6e309722fea483c5e30e251fe6483800f00160034413401f803e000c3fc4bfb85721c5a5f7c2a70e291eee3dd87b297c7088c0cc4be187921e4c4034bdd92c2143c4af4bd988b60cbc23e4bd38a4a149c007433b971a0cec23e4a55839229525e4c0bb08d52f0e09281009783048409c4bbb83de07cc0aa4191832216b25dac5df0b492eae022850701c52e8e02b805b0a512e3601a803108f92e06391872113c52df6055890c96f721944198b618a8215a230fc61f141e18844ff4839804a20e25a8c407006e0e8258fc05d0a5923ce0128023048d23c62ae821d0d8d23b602d80570a5923ae213855b0d8d239e09480d08d4f1a9c354846711cb2f1c12a48e3825203522e7c5c70b9e280201ec06900792386470893f04f2247a470c28f04ee248a30fc61f0c4e27f246ec3cf0c31043622d810d08a9236e065826491b321bc246889291af209c279886e91ab0cc458f41cf806a00cc2d641498292073a0bac24703ae05d2468c36108a9233e0b18230919b1b8c25a88cb8bde1c620e7c1cf02e523260b08a8e900716dc40148158db22052461c6d516c122be2428b508f9f02bc3e74017917a005a449c8ab1195223645488c89113229444448839142220a43dc8c310f521be459886e90d322fc4344867918a219a432c8b910c9218e453886290c32274430485d912e217242ac8b710a920ce45a8832905722644154827915e209a031c89300c520964498824805f00840174029911600a23f9c0190fe500f6010803c8073008401c403b804200ea031c88d00c5003e0078062801b0034031400b8016018a00bc8eb002d232e46d80169193236400b488991aa005a441c8d1002d21ee478801690df238400b486991da005a433c8f3002d2196473801690c7235c00b4861919e005a42ec8cb002d215647280169067238c00b482b919a005a413c8dd002d2096464801680b3016400b405780ae005a01ac035002d00ce0198016805f00bc00b40298052005a3f9c889002d016e02d8016806300c400b40038fe6000a027c82b009d1e5e42a87968f2b21543ca479390d21e4a3ddc8690f751ede43787b685a721ec169482190f6209a3d6c8830f591fd64418824828b1fd40a247c58fea1f12405c83310411ac643386b08f9b219435847b790c21ac23d6c85d0d611eae43186b087cf202c1f341458f9a0512027c7b7009d00fe3d5803e8f2f1eb401f40038f2e000a3cac79500051e4e3c9800284f71c0c13d4b778dbe2dda52ac73b14a92d8e3828be28e9317343a44a678e062f02401c6db1005183636c860c8e8b14fc3a248158b6a2052015c02b14cd0616016818496c316e45ec459b8d92) (ReplayFast.packedGroup 6 0x5a1f4c0e30012001c00283e884b7038c35c8009000e001412d826d0e320fa625983e910b9096e35c80e3159e1ae43618839116a038c66188a9114e0d3c33487e10fc629c45618b9704b6226462187190902195a621c0e3198622a40048007000a0aec42e849f0caf10f427c88b284b71ae43618839116a038c66188a9114e0d3c36e86bf0012001c002819d02c62d0c6178c5d0ade186c3138621116e1aac45e88650882195c24086110b4e1c640f5825b032d2e5e35c80e3198622a404b889709661c4a51ac5430a8a290a334c6b90d8620e445a80e3198622a436e820f0012001c0028669012e225c25987190576233c415466981c6330c45486dd041e08ca285ca71185d0fa61398cd887a30dcc2a38a34857f1b742088489012e0afc5b740e38d720fa40718716826f03cc077811d0275038e1f488ab026e23144598005000e00241e8887b01c613b42408669199222a428586b90d861c5462185f5116a334c4534669890212e445580050012001c07183d110f613f44138419026e231442e88b30a16088433447258012001c00285af0bae17742f288b5002e32244154669841e0024003800511422d8c2b1c2dd11110fa64558137118a1bf44598005000e00241e8887b0a16038c10786c50d721b0c1f484fd148a12d425c882709021c44453885d0e4e106441c8cd5116a218436d8b971036208c16987a10a7e150445b88650ac60da41c486690b4e05e412d8cda8ac71c44136820f0d8616a439281790ac622825cbc4810012001c0028b6f16f2119444188b706d21c92289c3b918da0ef21f4c8b311520114282850b09da1ae43618009000e0014289885d07d21c4441c88b50db22e5a66ac20f04320ab44508b6311492e5e0048007000a086c1108861199a22821f4c8b31152120c208850b0d7e1b1435c86c3004e00840048007000a1c4c2d78c43116a334c43185f50bc6005c42a864f0a7e090c1b483b5081a0fa41f68b9699a700240038005115e22dc2ee8cc98ee2005a621c8a908220024012856118ea17bc62188a68a270ae46654137915622cc002800700120f4443d850b01c613b435f86b90d86011401180210a26086c11088611142238c09b8cc91152141436e8ccd0a42148c44b806305720c54660875b01d619c438884bb10aa20e445388af1169332609b826d11560884450870501c60014003800907a221ec28988b30a161afc10786c50d721b0c27e8a45096a12e441384810e22229c42e8419107202ec5b788b510461e8412a825302f20be43ad864907f60e242d4885506e614fc2da8242826f22ac11088a10e0a038c002800700120f4443d851311c6086c43088b30a161afc10786b90e2a1c5c2d78481026e215466484fd096a12e441388a710ba10641b98b7904e602ec57d882303061e8444c825315d60be445a875b0a7e19241214cc98442228400380050012086c43084ed1166011401180211152141436e8ccd0a46225c07482dd027504de35c8005000e00241e8887b0e2e120438a88ab01c6144c11088e31142086c43088b30a1613b410780230042175c2ee85e30bca22d400b88a710561b6c2038cc9115212fc09b80e9105e04b429d4cc984e2058c36d84810012001c00284fd0972209c42e841916de206c57682308e4b1b0c12d87110b51144e35f8cc88a171afc3628009000e001428685130a1e23144138beb0eba07d418b82cf00c60fd427543d181c622cc45580450012001c002873f0a0e142c2868513118a0f44667450b915622cc07180450e7e141c35c86c50a16291425a8009000a001c25c885d19aa229c66988b50902335c42a83730b6a1c9266ec7dd04a51c9629f87010042009411088a11792207c0c3859702f2060c44c81b5056e1c9266cc2211105335e66c8cd699b72bec4504cd98d7e1b14361800919b216941c4852107e21d8416784ea99b3002400380050cba333a66accd30012001c0028cd50bba333a66ac009000e001466a85f7199d33562fe8cd519af1d9c4624cd58d7e0f44290852314b2018a1e8c6bf0d8a00243ac8b1b0eba199433183d100c6048c2754cd38d721b0c0138009000e0014012858919a317a4667c77d002d038e11080e2956717ec38c40e3800a001c0048ab310f622cc07187258f0222922b2c009000e00142ee85f70bea21544158c49114d038e0718cc4826f16bc38284110d7e0024003800509b62074422843b069e22d42eb85f110aa20ac1b98b7903061434392859881c722cc35c86c501c622a4002800700122acc43d88a10daa13e445586bf05920b043b388c50eba04dc28682b9199a217209bc8a10d721b1407188a9116622ac35f802300420024002875d0eb6143447183fb199a225c074813700c614a43368564999b120c2088b6f14d22e22559c2dd156623144598ccb8eea2292621c5af0012001c00288b51886175c31b88551823304445c4cc787e613a2559c2210d721afc3a6861b115622cc36280e31152120c20880450012001c00288a105ba2294665821b058221843ae826f11c63304559885d017604cc5b78cc710452ace36e820f0d721b0c01180210012001c00280eb01d21c4425d82bb1072229c41588b502c62d0c1a78231156615b2665c6bf0a1a3326160875c998f09e43e280d9012e331610d889c99871b1435c84ad1489047e08f875c9983)) (q (ReplayFast.packedGroup 6 0x18c1fd8629860a2c42243c72118850f5e10882d71139030e65980c287ab192c2a38a5c85570f541eb82368553002400380050a8214fc4328667116d0576449851d104d030e0048007000a057400b80c310d209663bb887a847719c4031415d991605741368009000e001406188690d7e083c36286b90d86009c01180250c521eec4628a3504b2223422e82a90cba1994331865910aa018c45c8547061e1d7429385231156209c5d584190e5208ec3a588610b161b4443b88b485531afc5c142598f76231451a862902ba09b40048007000a030c43486bf041e1ae43618027004a1b3c154882b055622d42c4858b0b5e1754341870910aa1d6c43582f904b228fc53688a0855700240038005055220ac06188690d9e1eec4628a350c52057413686bf0b961c2443881871076086415588a110ba2c143ac875b0a1a04ac17c830d090e018c2928892960b002400380050c92197432c88550fa22b1241dc15d04da1eec4628a350012001c00280c310d21b3c31482a91056172c3848871030e21b457686bf041e2244445801910c20c140b1875b0eba08d4324865d0cca198c32c809110aa1f4403185930b2231ec0888527030232dc45542a98f7623140ae826d0d7e083c0048007000a0aa414e82b510c20c14450885d0eb61d7452c86630a1a018c29382bf11551eee0048007000a030c66288688c5300240038005018621a436286b9004e008c240845b107622a20aec009000e0014061886902ba2314314876310f518a60038009000a057446287bb0ac505760ae83051915057635c80230d8a0014004800702ba22345228481018621a410d88610da21afc10780210eb61d7432e86650cc61964459885500c622e437a85470242149c29181291156209c07484190e5221743d6828d0f0e21ac44486291531057635f8c8b198623140ae83050eb61d7433286630d0a2c14031415d9916330c4628a3505ba057251ac009000e001406188690d7e1be437a8883116e20e618582f082bb1b0c01386b9004a162c45a8a351916001c002800904362184061886910f620e43148009000e001406188690da2083c448888b00420064012870910da21c45748aed030e08c4119816302ba05940488099113208242b285f90bc206c4453885502f20d3c29f85970ad20db459f4cc58ec6310a661c009000e001406188690ec621ec659c2dd191520e613a8cd88acb008401285648c5300240038005018621a435c86c3004200942d78839116a172c3144c8b8012001c00280c310d231b6452813b8f0e22ca08fccc1023e04ea51ac009000e001406188691077126445947bb8012001c00280c30ede21a2314c8990acb08240dc44958cca198c03144878012001c00280c310d21be410786c50d72009c01180bb0502094c3f6880b092a121c20c888d104e117427e843d90f60e8e3bc88b28187030c662425b8b4a16a433081968237058c448888b003218a451a8a9081c7058c1d182348187038c35c80c30e2622cc0048005000e12cc42e8715198622a43618839116a1204258826d012e20ec08d8899056e229412d84038f12005a12dc6b901861c540718cc311521b0c41c88b50e261204258826d0012001400384b310ba025c12d887b1076046c44c82b7114a22cc04181fd8eea231208dc8a7041e1ae40b18b431879030e6598009000e001421e88b50be220ac2f4801718da22940fe86b901c6118464585d710aa096c43d86c3004a330c63a86371172192c2a3861b0aca229c2d788a9041e224444580970122225c2598bff1142060c3818593109621143d0885904aa0944340811b01860bec20187ba996700240038005087a22d42f8882b0bd2005c35c80e308c2322c2eb885504b621ec3618025198631d431b88b90c96151c2d788a90dba083c66c81830e06164c659884299170024003800505060a2461d8888887b10f4636c005000e002412d8c4385ba21ea61ec34f0dba2a4411a86ab1915288e0048007000a17742fb8855144620aa21ec8a5087a038c35c826d050a30f438b443d8aca229c0718cc311520d3c2d78005000e002412d887b0dba1afc10786b91886179442a853f18da217404b849f107615a430d874d09da29ac21e483b8dba083c41d4c6d8d7212cc628c2bb0e2d310e2b288a701c6330c45485af000a001c004825b10f61b74107882b02c61ec40b1834f0dba1afc10786b9185e2a4430d86ab0e9a13b411887e3158610ec24b88b28acb16bc00280070012096c43d80e3198622a436e820f0d7212c42f785fb0bc617d438b88b51056215400b826d02c6088411888a105ba1f840c188a50faa0fa60fe81a084b7083c0048007000a096c1f4856510c617bc2fd85e30bea22d44158855002e189c401456598a21ae438b80e3198622a463688b5069e0fa412d85af0dba083c0048007000a159400b86271886179441581630f6230ba621c009000e001400b80e3198622a463688b5069e0e4412d88550bfa230c15d883d10ba2b0c04b8c4298db22cc0048007000a334412d4c5187d2096c0718cc31152083c0048007000a120425884b3114e2174459809709f2314466888b498bb1d6c2938525061a018a628c6dd0012001c002834f087a204c40b8a710fca08d40b188990bee179400b88c310a90fa61f4826d172f1ae438b46698046008462846578eca) (ReplayFast.packedGroup 6 0x10f22b1c6b31071009e0048007000a009c434843d0012001c002802710d204ec2b1450586320c6c0314027803200240038005004e005c28282a1111514160048007000a009c00b850510823214423888b914a1e2445948478012001c00280170032030c4598771118a1cac59c830b0eb6098c0f983fb0ce521060048007000a009c00b887b0efa22ca013c019004e00240038005004a315c42388a50c762e2a29ac1f103311416013802518490e8e0f9819884eb00640618023004a0a6c12341fd862600620e5c30b0eb5057604b885c8033006444e815d114a0024003800505c62e2a08fc721190102fe2448b6e817b104c27b843e8033057445288b303fa322445588b31082225c0ae88a50046008400380050e6e322c08f80190fda202c05f88a9017a10442418315062e018c06a80eb01d212ec15d8711114e065c0e587590a1a0fdc5bc83a2839700240038005092a100a05fcc8b1082225c25c8a44817b02f40ae822b1916047c4208897004600840e580eb017e03a20e5c0050e6e3224471875c817f1cdc02380450e1e2ea43ae81cb05ed02f600c87ed101605740028009000e322c08f8737191222ac42088970046008406a80eb090212e425d88a9114e2ea43ae84110476143413a401982ba08ac0028009000e322c08f80231082225c0108cb301d203ac38784bb057620ac5a188a7097222a438884811142229464488ab017e1c14108826f1122222c0238045004e006401282f70a0a0be418a831704a6094403180bd030605fc1ee88b714622d0445a85350e91141645484110e6e0024003800517521d7432483fb0a1a072c11d806310aa19b460841cb8e6e030c0238045000e017429181250a0a0b543a68607039532ce0028737191232ca08fc737008a047a645c0050012001c645415f82be08c2522cc891082225c0ae80450046008400286e3148a1af408f80eb1967035447181270eb9322e6458868994701140118021095e108c0758cc108f53226459815d114a32240fe4c998bc2169a645c15d18d932260028009000e22cc0ae88a50f0221ec63dc7890f0e22f404188be847719bc11d4c5f83ea0c720e3c1c7062a0b5205fc705042209bc17e80bf04a505660af815898bb1dfc00b4841908222ca620c7290a8e1f32420c009000e0014420886902ba1e1c452484182ba22940028007001221045c5c87b16c71e044594841916605744528009000e0014420889316c62314041840296c722cc0ae8cca967f12b459f484182ba229445988a1042209bc0618047008a0024003800508c21c1424780bb1082223441d88270832143c5b18467118a208c39587a104a60be43ae875b07f62f0c29482d500ba072c32c84029083228405d848f02ba2294099821104de1b7404b884101b129ae04b848914d62e2a61ec7170e2617c415e4b3f804e008c3718c5e966b127c620415d8012001c002815d1885038e04b86dd01c52c1602280270046116c64c84250a0d29764558483116528d624d88b291e717d432b48d78bea1c6a0aec15d117323143b388b29133058c2e68c3c8acb17dc2b24877832e16b242cc07301ed20ee3748027004613f4212845c8f77108c522474b8a7e054a0aec30502b91c96359875a82bb05745d444a18f420952243c72b18b90e8e2d588b685531af43ac427596f2215212cc0bf08cd0576450815d04b21cdc0038009000a09d44348007001200141d18c4284eb0c3c0048007000a1d7428685230a4e04a409088b31156128442e848f16de207c41181870f4209d436486df0dca1b8c43d88611152235c666427581761c1432480210012001c0028025090e2184108827304aa05e413a889915b6216c15b81b510aa22d42d785fb055216441b988a684eb001c0028009090e21841088027004a060c45b865d0cce005c45c82750e4a2d0445a86cf8b8e3222250c02300420ae407444878186008c01287ba84b300240038005081e0964359872b0e6a209c209885884b3057412c83d7861e1d7212cc009000e001429185270e95057645086cf0cca0c3433686710e6e096441d8009000a001c42a8017114222e42a3815d10d20e4e3c188b282bb103c0118009000e001401286e110b61d74415815d030622345228b3517fa120425688a710ba22cc4558407197109663678737061a1d7445086cf0cca0c3433881e903e6002433680611172001c39b855f10ee09d41eb864904b109d60048007000a121a12cc8b5001200140038855002e228412c86b704ea223421284230a5109d62d887030a8e00840048007000a009436c839307aa0b4c434889910da09d40d88709056a128212cc009000e001400b88b510aa16c438185470186008401286c70d920e4c1ea82d310d22264436825903621ba413682b511521c24250c4a110b921de0048005000e030c20786c70eba057444686e30dd20964434415d8012001c00284130822057212cc009000e001412c801690b32eac446483b8012001c002801710aa22e402383d710760b743214275818609b413a88f3113920ee0138009000e00140128587188616bc38180c3004600240038005004a1c843bb88bf0dc2216c41583d50dae22743ddc2ad048d1d2e413841911550e4e30e85b10e06151c010802507aa1edc1698ca31132216442182b70b2206d42fd81b1114e07dc1c986808d9f))) (q (q (ReplayFast.packedGroup 6 0x1d8c3bd89a28acb169c2d2837b032600d22afc425198e2d62298c08511cd140e47a800d001e002c42e450184221c1436d874a84a308441378250892b1a5c652448792b625ac4af85b906e6090c3258968889b1d74473826a886b0ec41af44098be217dc48a80430c8e0e8e1a687a6872701b403481b30e2206c219dc5d316e50c26029805100aa103c21284650a1e1fe2002c00519350bce002863e85df0014593429f800a329a14ec005186509d60028a5480b3001402c41fd800a2e8a0e7c00511d9015e002805680630014018405b800a016a019c005006507360028b8c806b001401a41a1800a073a0c0c0050675057600285028277001431e411b800a1402025c0050095038e002863881b3001452b40c384e232b2031c00505dd011e0028a3c804f001417940258aaa16b2011c35106922902010c53f00460084012802680432a3c4648020804f307c51881a1039a1ea2012c181188e164a011c1610043056c5214019800a00cc018820f04221684441400986160a74134400781760362002c007000a002401188c5003221a43b688b28033008c462802101c600640048007000a1b7c0128889047217d466488b2804b008c46287751165008e07180190012001c002872b004a22cc011886907261e1c45e88391111008e459802501c61cac00c8021008e1b7c42085e3047222943c488bd0cba1d6c011831904161022012c0e30e56006401284610186002400380051166009c43483930f0e018c45e8889053e0a7459c830b11ce1d6c13586650331009e45980190012001c002811b004e005c3c4830905422222013c0e30dbe1cac00c8021004a118401380c30012001c00285f50cb21254389855f063612d43638b370a4610d208dc0e30e56046a010c0e3004a008401388b5003200240038005114e0574446883b104e10640fe88a51166143c3ba88c50e5604ec42a853f06e616d41218649072904ee0fe88a501c622cc3c488bd0eea2314226813b07da102a09dc0e303fa229409d88bf11661dd4462872b0f1222f400c80470bba210432e875b0d220c6410541fd85ba038a0aec8a7004e22d40048007000a07f443485c9004a1bdc1a784110db2038c010801904ea09b4384886d156e110409d888905da0a7c0ae886084eb0024003800503fa21a4459806381c6002400380050f0e1db403141fd804e22d41a7802508221b6407180210032002400380050dbe09d443081fd112e0a9c5f785af11660c2445e8a230bba20d441e8855162e2aa41b98b790a620e72184c0e30012001c00287890ee2018e4448063118907f600380050012038c36f827510c2009c45a834f004a104436c8021012e11040fe882b051212ba0fec81314e2203454980e30dbe006401388b5069e1b640128009000e001442082a510aa1c5429f83730e0216d42fb85690b2219f400b40e38012001c002887b01c62d8c452411b83fa1d6a071c005000e002443d88b9116600641858005000e002443d802508c2008406187790efa22fc45e82a10aca098c132811b0d661af439a8239175617d42ee80e3074622a2012c0190012001c0028893116619a445e802510f61de43c08767117e222446282a106160c2424a8ba8804b00140048007112622cc01288a50eea31ec4624025800a002400388930cd222f44598019004a21a43b688c51672149c24a8486804b001c002800905da21844498669117a008400c8b3f0dbe0a844548887047230ec2b288a7004a0a244154669916600640048007000a1e0c3be87890ee222fc43d8889118a0a8403143098032030c18480cd04c901162fb871a804300640048007000a12040108897008a21a43dd88930cd20a7c63647bb8012001c002804510d2118446c40458042225c00c82a71142227452e88a88043008451a88a88043008424080190012001c00288b3160a1b8c43488d9094e225c02280c9053e328a010c4810012001c00286e90f76236445588b7004222fa45bc4810012001c00288d9116e22fa010c481003222cc2478897054e0082522c6670eb512be36d85cd069e2afc25745058832143c232426182c6025c117423b819a09aa08dc75b0eba04a411d40638032030c1858b3900c604a413240638032030c1858b390e56098c3ad81f300c50116022801881c700640238007000a0344130805d023a066419385dd041900964598027116a001c0028009004a218436d85af069e141441580e3023620f4561843b09f2310a08dc027116a0d3c36d85af0012001c0028a23095e30bc00b8099012218ac08d4505804e22d44598007000a0024420856510aa005c2038505004e22d41a78007000a002401288610db620f441f8ac315521f941ce83731126227442e8899812e110435782328a0b230c62144af82c622643568a9081c7009c45a85cd000e0014004802510c21abc20880e31126227444b4137823a0c9a022c4af0cd1008e2828018804301140118021026d238e20c850f08cd22de37187c7003122866018018874721541d188a6913b006425986688747009c45a85b50a7e0064061826504c602c40648179115610441b98cbc8477001c11d83a280c70fec0314891869e13e411b488b8dbe1c52423c6b30eb900960618023004a1b9412348418032008401285e5193910f627083fb0c1d009e0048007000a009c37088690dce) (ReplayFast.packedGroup 6 0x24742b082ff00861c24438886b0faa2c5c0d1830902c623e410c86f10d8e298c395864482f70da401b82930d9a02cc48584a5009e163c04e8a3b123a1be4384887110d621cc3ea8801162e2b9c0d183a1073e058c2998343069e23e448289030de2108c1c284550af202de5318112816728ec48e85c90b8a245c5b58914809f28ec48e82ff02f21c74480804f0b5e171433a85a6809f0a1c47d828112161c7448084a502f20bfc3c685ad0b4e0da414a85e10bba23dc48b817b02fe00dc36686f90e1221c4439880115ce0e841cf8401068e019402780dc80cb231c032888f016e02cc519404f9216129436686f90e1221ac51f8a3b118e01944478133025e28c4027878f0fe202cc10b830104a514ce05d8bc90a660372184c90b08460c244824295922a242c51d891d0b1e027414a878917aa1a92222ca3b123a186c511844512350a5648a8a3b123a158402182948f1b28ec48e85610b1e0274021865d0cce245414ac6410523242c3c1877d122e0a3648d86df0e850a1e4858a3b123a0a1c48b862511fe0a3432e8bbe851b0a1c48b8a3b123a189447f890b02f20bfc2d385dd177d0a1e1108a3b123a0a1c47f830b0e3a24041488037051a172448584a502f20bfc13580b1052a1f043fe80dd0f0614e448a83a10cba2ca214ac29100aa014c028828711fe05e451d891d0616098c14a8c6102c60a3438e89010b921b345748aed05ba125456a891b0f1a15aa148c22111ee05e451d891d050e23fc1858b52851b09b41498291051a23dc47f88f90616086454b471d82f21c7447d87d792160bfc51d891d14ae24543eb82ff1476247452b891512161894098471d8e3a28ec48e82ff02f2295c48a890b017624145aa87d68e3b28ec48e8a9d05fe05e452b891512161c7434d86ad0d5e084447c86090fad1dbe1b4838108d22412304c2ff1476247452b8915121601bc0348b550bc624142d385a9091e199c1b4891108d2187440d8ae90ede23dc2e386090ad20d0c1de476f80da01a43b7428184f209cc13e828111fe23e447b89170dca2b6a38eca9d02f2242c5378903093618cc52e89168c67240c36c82ff1476247452b85610b1e0274037806900862d542f189050b4e16a4208866706d20dec488864108d20d942a0881b077a0b4c1f2871d0e4218ca54ec7050df224145aa891694df2974520891694bb0bfc51d891d17d2295e32e8b3094ab1b8c6558459084e0d82468c01308522342522c0130151290e3e38c29019d290625a86e3120d28ee51d88ff0f36227251ec3bb065e0d9251ac53f0b25021e11080510d7a10942148427010e209416a814f04c609ac15380d09447189c48a85dd17ed06de03680690372051c0db41b18bca066c0d84519883214645bc48d586b62352476c677155d03c60358069008203cc0788079015923161538718917f09945f18268917b0c2c3ae48b98bae1c52157c06d00d60a841574545829e0b522a1c6ab0a8615141e38440916f0f3427044ab89560e3a45ac6210ad522ce1a789008f1b189c48a434d8a1a143c1a6476f856206da319c74d12351826488811316d915d636c85c50edd0e8e5d0891a869b13843fc432381fe13a2116c06f00da186c310822c85ff0c8c17f891b0d761ad43048917015e1d3431983a312290cb6138880286470cb41918b4512150c8e196891500860bfc48d86bb0d6a182448b80af0e9a19042ba871517da1d6c191834d11fd0cb617f891b0d761ad43048917015e1d343608be5065a24743c686830e262df44558903096a229c22e48ab96d6243c041890517ca243436c8b7704991e3617f891b0c12245c196891d16d6243c5f28083120a2dc448686bb0d6a02bc3a6861b0d8214f4037806d0eb21a4428685af0bea24041b9878d1216122c453845512061b64208834f08ca22a62b48ae91035229e19a83608f1b182448b82ff12360cb448e8083120a01b403786910b5e2f94486878d04990cb617f832d1235227616e891a8c130bfc304891a85ff01bc03680430e7e1e6c48e82ff0aaa1534322889d122e1ddc5ce8914913b0bfc39f889d10990bfe42682ff1649228616987e914dd0bfe3cd891d05fe166e47f833f8f02242a17fcb67121e01b403582ff120a09fc35a8887120230a447a862511f6229410882730e06166c05786bb0a7a0adc47b85c1060a1d6c324859310862bb45b4823318aa240a17fc90f0c4a23ec45280af0d821aec029805100aa118445084110832240c3fc82ff17fa240447a837309262bec2868b1b067e1382452c06d00d205e40c188f7056e17dc0db48a18c4a23ec10887030b361aec036806b060a0c9c3ae875b0572196447a8911023e2284286881b16dd2286247890a913b15542a685dd150d225e04280d4853301ac034829901e1220e2fb885d854a1c52352c7331489180630e86008d3b1a9434e8a9c8a6b099c29a8264901f1cec407483b9076091a170c2df05c2012a420c6ef043a154c12385851077042c0ed804a9073179455a47bb89122e523d4c10717851e462498c0e8edf18745bf467d884619f23a5c6e10aa6162a33ec6e3095a1152267c10f0095041626784c9022e04143c8413b8e621d34173813a8c5f1b4c31746698e562c0431f863907af149c1eb463f8e5618f6338830d0eb518e647d800d0016003c44145d38b4226843b78a208b43)) (q (ReplayFast.packedGroup 6 0x58c47b85f717210a56526819f067e246a122c6590e662e0a0cfc19f035a2454027890f0a7e28ec48e85611216014c02880550c461cac19986e90e9a186c13089010b6a0a7c08982450ad20d0c0b0840f0846109448287f90a52143c14a82a8848b158436686db122e23e452a82450e2d0a7e027890f035a24540cf8261120216d451d891d0e56158431186e90e9a186c199853f1216014c02880550ad615b434c86cd0686245c0b08083084a24143fc85290a1e1d6414ac6490f21098651d891d0e56188c374874d0c360ccc4878261022612d448b86cd0b662a3a130c2611476247439586230dd21d3430d890f0a7e01bc0348713077a0ca448b8343179e1b342b442618ac2188c51d891d06661ba4129872b0e9a186c487853f00de01a402a85af0bea245c3668a8f0ad2044c1a184ab0769067e14f86231216240c24d81ad122a28ec48e829f009e243c29f8295122e194c2d986d90dea1c244398ae710e2061c4368aed066624441aa806f00d20c044808261151e15a4089834306920ef41da85f906d223dc2cb88111192056c0cf88f9078e2ec406f426194762474199891100a6014402a861b16ea1d0c2fc86eb11ee098463043019216240c24d81ad122a28ec48e829f009e243c29f8295122e194c2d986d90dea1c244368aed156e014c028805515f20d3c30d87430dd6226463042959476247419986d90dbe1f3c455861b052a1c4a14fc9030db206b448a804f121e14fc51d891d12362c941168293052b16bc2fa88b30ad10a4e51d891d0ac201bc03686910cb22a1a143c81111ed06b6485846d009e243c2d88a3b123a188c3958785122e1b7c3a682e30c36013c487853f01ae014c028805518c21b6c4088a8f0ad223dc0ab8281050e0a940d642878ac201b4034804103660e4c2fd8901069e240c52a88d1015106b647d8343009e243c29f82ff00de01a4029805502f2066c0d6801502a21c4c363848115c2103c482838f01760edc65e837312010a062048714816f1b7c1368715016e23fc147840911ed02de029805100aa189417688fb04e63182059c90508220da4485805300a20154482838f08ca0ce419b834c809f242c02789170166240414a80b681cb2c5421d40b7809e245c05b80b3120228ec48e80d70ac2242c149865d145d013e14080b3120202dc51d891d009e199c072808b122215044818b55120a104414388f90db2158410786a306020a7c2d187d71772182214fc6e50bc60bfc037806900a616a41db8365002a0a7c0cb4281860202cc48080b714762474027866701ca022c14388f90dca158414087d70326086414fc29b02e90a0602780b312022d5448285e3121602dc481849b0ac201bc034805311f62a7405d86330b46065c1db807f802a0d92027c0b7120602cc4808b55120a10442f1828711f2242c24d804f147624742b082ff00de01a42d2837b06ca0ef4180807f11f62a7405d876f10160a043f683e904a901fe2f182ff0b4a0dec2bc85a70dca15840c98565053605d4055807f053d0fa635185e305fe16944818b55120a1044485849b11f602ec3b788230e6e1e843ad82f904ad0c060598901050e23e437285e317590a1e48580b71206126c0598901009e28ec48e82ff050e199c180891716aa178c48285a508220fa447b867b11f62a7414080bb042209545e3876e87d328ec48e82870cce0bfc05989010602245c2f185a506d22dac48a8b55120a111405b89030db2013c14481630b8e2d7c20286ad042215ac47d883f0c4a1e8c1f488fe880b104404b890b093608d455d87db09f22c5c48d84650a1a2faa180ca3b123a0a1c33380b7121602cc48080d70ac21c1c14982958bbe28ba149c2ff00de01a42d28afd06f613041b283bc850f02dc48180970166240451d891d121624440728917050e23dc2f38439145d039648186d90ac201bc0348b550bc624140728a3d07790a1e144890b016e240c24d86d9016624042e58287107e29c43f2887116ba1c2205bc0b3120228ec48e890b00de01b405b89170f062a7c48a428782c6150451d891d00de01b45ed856b122a186c32e85df0d19094e213835702c105fe1088254816f1b8c05989010bc62a9a059c90b016e2454059813082c311545be845c8167058448b80b7122a02cc0278a3b123a189447d828102fe23dc01b830502fe23dc51d891d00da01ac029805100aa1a941938911055a318436d81630f6a2f6a0bfc56100da01a402185e5056e2b6c0db81b90dca05da0b0c90b145e02de51d891d16d6245c366865d0166242c2528391009e158417f806f00da014c348868f0bc2186c47b8293006e02dc2d6825302fe23ec0cb86f9002a0544384836110da21c455b87d51002068c0b0809d12062be41a784050a85027651d891d00a2015404e8423084a07f629482a882ff01b40378a3b123a197434885e111ee1a3c30d8b6b122e1b34059819302fe15ac2b48af902c60d0c48188f90432027421184250852109c0fe82a884a7242c41f87a30346058c3c3877911f22cbc47f417f947624742a0891102f70c4c35240b7806e0a4c30d86cd0166242c252804f06d205ec47d80b7073e1ff44008ae910e215a434f8708816f0da430d86cd01660d0c1a7890302fe1a7c37b890508460e1455687bd013b163c04e8a3b123a058c47c86f1016e11520bfc6cd1476) (ReplayFast.packedGroup 6 0xbfc029805100aa31840a5804111ea126c04b80690b120d0c613808511ee010447a806512060154029805118c2083c36a8b6880d3010c48685e910990106032890b0442056c02080ad00d601a4028806c810b010c486833f10b623fa03ec2b7178901b6078816101d10196485806f008624343768b85122e02bc03e8065010a11741ad85f105fe1cdc363806d04522092036c043121a01b4034816902a206ca042c90b008624342f88427085220940db82b7026101f6021890d170a245c032817b027e1bb417f804101520214214807d018505ee021890d01d717c437680ea827f010c48685f100da01a40b7813e81d712e415d871881871cdc363406592162e4448588f700ca03ac4878043121a14ac48085d1018503ae021890d0b7e170448b852b1201019648580651721021e0a8819680cb23dc0438065121e242c41b80c3922a2dac037c767123901964268043121a14ac48084ad120a0dcc380806511ea1bb4037806d00a6014402a85e9067e23fc62b87150d2223ec13682ad0c92060c05d8c610b320844055c4a11095021e021890d1216021c2f48b8e810f010c48686ed0e2502163cd891c80cb010c48686ed097220dc48a804f8bd21c4a021c0c3010e019402788f514762474485805300a20154042891b015631840218b6b052617dc2fa890f11ee2404408883d158603ac24084b90966240c448890481d7021c04280ab1236013c47a890b01d603c40adc2b902631e0447f40eb8186015402980510156318404280430526021c2fb88f7147624745b5890f102220fc3f281630bea02bc032804f11ea15843718c0314aa1c5c47d808b04da1f62021c0851476247404380af0ac2010c48a8647052102ae042891b018628ec48e8087009e23d44858b1d1646240c24084b3097613e44828901082220544878b6b171d021651d891d010e013c47a8085066602ac58e8b231156240a055c087147624740428083120a2dac487833302b60bfc36f872b0d8e019402788f500d601a402880ab034a23dc2db824d17fe225c07540ab810e28ec48e808501060ccc39580af0dbe1d340ad82ff0d8e014402a80ab14be1c4c212868303f9021604386df14762474395815b05fe1b1c02788f5121624540cf808514be2ff40984085922a021c02788f51216021415c8130810b06940218a3b123a1cac04380af0dbe1d342b0864102b60bfc363804f11ea01ac03480510e2e1c5407484b3097602142fe817b01a9069651d891d0e56021c05786df0e9a013c47a82bb0501067e48582ed0261030e04380af1476247430d80c30519059e36f874c82b7056c120804f11ea021c0ad82b3043e0884035806900a203a40798161896603520adc1610f4e1ae435f8161010e02bc51d891d0e9a186c02a805300a2318411088fb041e1584021826f044e0b040bb815b11ee200c4878b6b0d4a19020b0c91b010e013c47a8a3b123a0cfc47f82b91789056e043804f11ea01b40348053057606c40dc411386260992072c4b708b1021e48b8a3b123a021c2d785c30676056a043c917010e2e1a059c42b1561021e48b890b010e28ba04ecab715d20392043ca3b123a01bc0368087121e197434787471216021c4878a3b123a10e42ef8901094601b4037865d0d1e186c2f088f70e561d6c19989110a82188c03280b310da2ba42b48af90ad60d0c481811308aa1b1404e40b392162ecc029805100aa3184189888111f61be454c408794762474199872b0ac2188c032890b05fe014c02880550b1e021c2408499091a128c481890512021ba4211826104a61b1c22c883f041e15e404587e518c2220411940878dea163c51d891d066624442a0872b0c46019402788f500de01a4043886d10e221ac5748187162e058448082611206059c3a6861b0ad215ac1a18113076a0ef41b480b30bf2165c47b8811030623e447d80c90531059e2c78261120628ec48e83331222150439585610c4601bc036806900a6014402a86eb07ca31840b3836901660de42c883650c920ef434785f90c360a1a0b3c06500de01a41dd83b50bf20d0c5e688f682c3021c4368ae91476247419989110a82013c47a890b00a6014402a81610dd21bac1f2890318c203c4548816311ee0ad45cf4161810e21ac58b886d15d21bd448885411476247439585610c4601943a6861b0ad22be41a1890302c20c2421183731209021e0328a3b123a242c3858167173d013e02780658da61b6c1d1404f809e243c04380650b5e16c40adc2931229019651d891d1216013c487819f010e246c3bc8917107e1e8c41a8a3f152614fc2b0806f00da010c3be8781122a23fc14986250bee17d447d88f712021c0c13e88a514ce00dc2cb864907c606940d1836d0d1e077c0ad80650c8a095c39987dc818728ec48e8627045a245205bc6270185021e0cf8a7110e2013c487890b010e245c25385b30ca61c2a043ca3b123a1cac311819f107e1f94027890f1216014c02880550dbe0b743a688ff0c3602dc3c4891506660b8c630808711f608441188803022623dc0d6c5f70e25021e02a805300a2318451d891d033e20fc3f28883062623dc0b182ff046208bc1078211012e1b1c47d89030846021a0cfc19f052a013c487853f035a245448d86d3147624741168c0505250a560cf891b035a2454485805300a20154149829518c2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x90c0a984650c92207c411875b030e1e8417c869d05020d361a68954867f120c20885b106e60d3c2038c7116f10cb637086df1406282c50c85b113ee14fc372896f0dc6272404286b90d661b243838a130c9618741b7875b0eba14341fd867303de07cc19f89d90652104424180af04860dcc149c9b504220a4c49d8a83065a255219fc75d0a3a27a419f8211131209ac16a80cb0f510cfe394841309de1eac3e68a7115860cfc12f893a86df1b7c50c836f13ed0de6292837d19050dbe3c4830513410d36541893a867f0abc0fe8955150626d219dc041001a003c005887a8653010428686e30dbe27244ec841114161b84501853f0d72098c13582a50e1e1c341538955007224ec47385b70f22004c4da838f06030d941dc40858dbe02141808a0b0e060c4c4c44301810a04fc35086e30dc21adc35983010652149419d87030eb219ac33183f907ea187c23c848109620cfc1a6877d13890d3630f84f9069a20541aac77d13fd0d364ba830b06931e044c6433f89021b8c37086b70d6626f44f68b4f102a13b427b84e113b90cee18083290a4a1acc3ac89ef0cc6056a194c301010a0ca419d8999061e0c340a5433b810a0c04194878113dd0cce0938a8086530c243818329062a18e2194c30f064325cc3c0897c8613010435c86b706360c6403e800d001e002c0e680050e1e099a180c085027e274c381831312f102163598085108e0fec3ad42b58d66030e292875c810b021406182b485ff07cc03740c38e061b8c37086df0dca1ae4359875b0eba030c4e88979137227644af82ff03e60c04037812904ca0a941538947061224aa037c04100dd0c06310862713aa19644eb42ff80821b94061895f0dbe276437189b90e0625e437089d10d661d743ad86b904c609ac15282a70252251c226892b0b6e002c5af866d0cca187a061c6b30eba1d6c38186e30dc21b7c37286b9060219b433281f305fe280c4e4896f1312284c50c85b104c6187415282a70186255217fc6b30eb607cc332866d0e061b8c37086e50d720bfc30f89ff138a25ac4c28263054a0a9c4a88937061316dc5af43018082149c5e9800d001618e4019803104d50bfe359875b0e061ae40f9877d12fa098c3bf8c18856b021436f86b313a6282c392875d13de149c0a5866502b71df450340f58fea325407a82d4810b1acc3ad87050e0226040ad80850d721acc3ae82b5140e19940a5812913de099415082bf8f02266215ac701010a1df44f740238b76008a14fc493053d0a4e1088292850309cc14042af8db63232154c22511b50a8e36d8bd080471c0c1ea401d803a008a14fc27706410a7636e8aba805b00b460f409d8db2027214cc6dd14d50a5636e8ccc852709cc15f4291866a2352146c7050d4d0a2e2138bd8850f150430042818e0a0e920afc28302bd0986382851084bf1b745c4425389160dba126c70517910606360818084831b9426c422f8dca2a8a116c5b70c5d083e2dc83d083fb15042ba41c78e76071a05ec6d50179077e3708c3e836f1b7420b41918ab206420d8c73714b106962ae880e804b199c012419f8dc22aaa0bdc551181105862bd88a682b704fc359815b07f61d720adc725027f1c04382813f062626020a5c041001a002c0078854827f1c14189813f0cde19c418b8638827f1b94382831312ae1b8c4bb86e112fe1ad409f83170d461a7c089807d061a169c4b985e50bc624fc4ba82830e9104fe382808501e2261438281318efa25f2078c6b30d6a1d642ee83f70b4902b6020800d0016003c44440858e021c1437b80af010a02b436f8a0b0626010436f86e512de1b8c4e486e114061ae41328263152e06540c989550e4a19bc333865d053a284c50c80c70c3a171c061cb5f127502b637b8705015e0c4c37b8705015e02143808a09143a030c375896d0d72098c056828b0261030e02086b90d6618fc1858b3904ca098c3ad8129032619bc14e40858dee1c1405780f1143a1b9c37486eb1402271c4b680c3010a26ca061c26d01860c4c098c6f70dce1bac4b68701141228040b186b30d461a543ad86a50cba284450b85cf0f622f6a061c0410dee1c0450486b512a602b42f385a90b4e0d4c18d80c2810b09b437b84610d461a7c34a834f0e9232d4042893882270104005800f001a0682078c04104da1bdc38280af0d6a1c0435086950dc21b8c36f829b054a1c3c38682a714062724505896f12aa24ec01c848916ba025c3f184af158626d422083430772030c18d825d06a6169a061c0410d721acc3ae875b06a6168c094826a815f262436f8986815b254c0c68a08810b0a9c15189470dee254a03ec0410ae101be006829c80db1f1440b404385361c52020c90b008223fc021878112350196137825e8087019402088ff008624344858be5175d01ae11386c680cb242c0208bbf11fd0106020889c80ab032408940538dba00dc56f8aca80a31b9c3a64041808624344858b9300820b5c2cd4041970a245c020805500a60144630806512061b5448588170fca1e043b388ff123a0abc03e88fb11ee2f1410882b916d223d2020cb85122e0154029805118c2010403289030daa242c27c82ff0f0223fc0358767123a1b1c5e2840f05722e2447a406b92161cdc037404192162e44114804080d3025c13982328083086c042890b00ca240c27c8043121a) (ReplayFast.packedGroup 6 0x3262329c3850069033606685d28c1308ec13583c70ba61824329803084770c6c11d46338442098a105c20b0c6519d617f85a88ca70e142d6464594421de44fc46418eee286a31fc1e70d1d172637985c913f21de40318a208c6704ac1fd81f50b97002c007886684170fec09581f500190756348868903aa082a2d1c527019a0c6c02e8a7f0b46172c23f842f00ad18be32e875e8c4b064c2ac800d0cde2cea311c00f0016003444946098ab2155c01846018c022642301c72b0eb518063c389ce8bf30fac1c445e18dde05ac12345d38cde19c400245cf821e11722e5c4d9085a11fa2e4c9a30f0e27e22e1c3130e6e1d822dfc6ed07a908360f2820c85570aac643459b861e1d6a266c1b10eb6198c00242eb89ee1332174c2eb05d2105a2c9c10b082d139627280fb082d15ee5908b23097617f22bcc4ad17cd15d637a86f913010d4e25a8ae480130634185800916a6031c3618a2906a62c1a2b8c1690b1115b62d38c0d0b511516338875a85b70b6c16c84168a871d34179c2e705e50f061e087988a670b940ae452b85ca105a267c6d30dae2592072c09f01c9010602084ce8a23010441d413b808204ea27fc04110810bce02082f285df01041774275808209d2006c0410019002e020800a801f010400744d980822f4a0aec04102b913060208b468237010408d435380820d4a01cc041007100ee020803a896f010454040e38082038a06cc04101b112be1bf85aa89570104037800b001e003401a85aa894f197452b85a506fe01f2025c04109fe012a251c4190a1e2de2246c541116911ee020800f18b111b639c860e88d7010429085230fdd11363ad82ff04d51116020816f0dde20ec654444192fa060c4f742e180820b8221cc04101c6184220bc0410095011e0208046881301040078c5a8667010413385a90666169a202c4050eee1de44f9440593ea1df450b43f58eee1dec4ce40cf80f2033a1f8c2710b6e14fc36d81630f6215ba1f4c1f3032d0f961f28a210e4627aa1f2c71f0e4e27a2013c041004d0f8e2e98a1c87bb17ec38d43d580820d742c18589021a076402543d1830617042cb4045856e011219ec33d08d50f1e065826a877b004c06843b78ce21d821dac5d50b4d046626684c902322162031c04100c50e9630d83ff0d110e4e18b875c81e31b9436f896f12c606ec37283930dbe25bc078896912c619643b3897087471ae4094812b04c90e4e37286df12de0ed4359875b060a1b944b186df12de0ca63c0895885271d944b541bb8efa25aa078c6e507461b7c4b786e112ca188439086c901e21d043728293076e0fec1c9896b0cca318429189610eae192436f896f0dc2259431085410e4221fc43c8853074a06ec30140f18dca0f1c4af83b705260e4c4b586b30eb604ac1de80410dca0edc14986e312ba0e8c286839312d617fc36f86e112ca1b241f680f112ce22bc194895b0bea1a240ea8cbf00950f1e37283b705260e4c4b585250a4e0ef60d88c6085271b941c9896b05260ede37286df12de0ed64b8876712c50e9637186e512ba0e8c28686df12de1c8435c86b301e90e8e37286df12de1b8c4ae84f912c50e4e37286df12de0cde3be8962846312c4118432d82561ad42d385a507ee01f2194c53f08221a4434785af0bea186c4ad8485069e22a45bc430983b605da15ac411090a2052149c6e50d661d643ae86650cc60c5c630424b8702320a118c6b70d66320c23d80410eba0ccc3ac418b87e20cdc1e740058082002c0024121961626f427b89dc81db062c131402b82160bda00ec6df13ee282c3708a030a7e246447786e512de1b8c4e480850d661b24015824b0eb61d7432483fb0cb219942868a13056a0cec4ec81290242148c208848313d213bc39488af136a0a4c35887cd0fca2b0c12f8ba714c206dc49d808b0132007425d823104da03b2149c6df0676049409486e512de1ae4359821113120ca4132827b854a0b540a7819884971b9436f896f0e0e1b8450189f7062602bc37189c90d661b241498a1304f61d640fa8663049509ee10882f90a7e143409581b106760f74292852113b227a4208848309de1ca43588501115e1e841ba827b13690a4e38386df13ee0c4c0578b1b0cb204ac14981b106750a4e28686e50dbe25bc37189c90dc2280c35986b506fa14841f989d913d2183c277861b115e0a4a015c6df13ee282c0428a19065a00ac4c483090d721acc15283130eb61d7413182650cd60e3e09482fe86131b7c0428a0b13ee2864196802b13120c4c36f86b3065a021450589f7143200ac4c4836f06121ae43ad875d0c9219ac194833b033204942a2436f86320d32184c6b306fa0c243ad866d056900ae35986df0d921b8450186e313921b944b7802b13b20df41b786df04960ad21bec5250cd61d6215ac6df0d661d7415a852706750dbe18a834d8cda1d6a015c02b0eba1d640fa866b04970c5c19d402b8906104410885b10a7e143419f89b506de0ddc1ba802b0fc21fac40f827b16de30d4125893b1506233c4aa402b8a1a0cfc4da8483082216c429f8919118229c43ea8187069a2dbc61a893b00562a0c2c9895504e2058c33f8810869b120c48c88c11036208c55b87a104f60be43ad86490cda19ac51a833b0222148c0c289e909de06da13dc211123223bc460827b050209c41a6436f8422)) (q (ReplayFast.packedGroup 6 0xb3e361855d059d14b616086c689cf01fc27084fd060a138e27189f7143a1e1c4d0428193b225bc4c482811275138e271899f0f0227d2271c7790ef62652270c07f09bb2d2408dc2e5023510d6225843488db11b424689f30ee62652246c7710eea2672236c9f914361e244d1446b8ede1d8a1fac2970f1d0ec650989b513b2282c1078a1887570fec00742cf8112015a166c1f50c7d082e09189f70eea2682091c7690ece2652072c33b08d6003c3bc8ca08167017c091878b09d501fe03f80b30e7203942bf85770e86011c105835b084a123416686010866016c2d085e90bae19dc1d88aae859b109439c82cf0eae2abc16686c6859f109439c8b59059e2fca105c0e504160eac2f785a087570fd4059873901ca15dc3a1820b0f6a11b41fd83ab0b410fd610580b301ca15dc2c0862509c21ed463a85eb0abd082e07285770afe02cc105875708da2abc26e83b1859a2fca105c317060a02cc39c80e50aee1d0c2c0807f0c4a1824270805b10f61ed463a85eb07ea11ea072c0470762139c246864101ca10cc059807f0b5e082c1ab886710f623cc2d0420b891a10cc28684250e720be463c846d09d219241fd820b05a2003c19d871f0c2e218c2d0853d0aaa052c37d8751110a211458987b10c450ec6273848d0c8203940598739060a1d5c29080ad145a0ec4374874c876332841d3c7810675039632084e7091a1094059873900fe01840fa831506221d0c271846d0d6a31e41d883a701ca11640678aa10a59190627380b30c031ce41628b5889cf02cc39c8b5b0ed60b0c30b446d8e7211b430986c105a213a2271c1f5145a0162270c73909c2138c36082d10c2d0eae2f48b9a8167011c059873d0aee15fc273842507561802273c07f01661d1c27386a70bd217bc3da878306461cf41828641015a003c62e833a8d4f01fc35385a08f0b1cf430487a909c11a9e18286a68e8f1cf403087850f161d1a219c00b07e60c8e39e843306451a9e27383150d4e148423580ad0ef60cea353c73d0c121ea4353476d8eda272436e896e8edb1b5c36a895c8de71db44e5455f8abe1bca3dac33106bd1dbe37c876f195d1db64db848513b5192e50a89b71436276c50683730822151c325824289cf017c3c584e681671db405947b1895a07323d4c78b0662016a3c7c219048d133e2678a030db625ba246c05f09191bc61978388875f1bc44ce878113e503f61d7840a81672d6c059873d0e9a1adc3a340b38f1e01fc05980fd0f051e9e2f288768f37002c00b4657892e273a1b1c87b0cae219a07ec07f0f1e03f42fa836681fb1684059c6eb0e7a2d6c27380fd068616bc18983050c8218e4056800f0016001419d836310ca20cc05986210c462dec382883515261dec23d85f50bc617ec00b840902961e660c18a4a8f1f1cf45ad807f0f0a1d1a320c52109c210c4219805a8abf19042af8a1e8f1b28644d0878913ed1e16218843300b11e0e384870e8abf1d9450b40fd874e0cbc1b1407f8abe01fc246800d0e7a03f403f876d8e7a0b143004763944228643b989a08c831d8c320461f8c3e1b2e36586d712d91b4623883888c3f2874368896e891b04ac0918b5909c61ce43c541c58c3e1db450141558da6123207ec55d0e8501fe2af80150e7a01fc2a985810eee055400680fd0256138c3c581c906be18442ec85eb0ced055611381f1038a05523bbc315062e00323b7c7650df11db6509861d14311dae39e86c10e8f0b14274474383ea07b430846eb8dd6280c36c89c889cf04ac09184e389c61af4273464592c625c43b8896a8b431684322470d92ce257c4b4820f12b505462d681510d8d1106220894a8def0ec41d384788abf1cf42af86f68deb1bd438689da8b4316843a18a1c8b431d8c3b689f687c716841f146458c8a287a37bc6f7002a01fc2f5835e8e871d9c4fa46f78e7a157c37b470f8e1e2862390ca03141625544c4896f07e308441f8471d8ab21b1a37bc6f7002a31cc03f470f94421dc44fb470d8df62a22384c70914361c2e3b389f28e131d943be89f88df3286c3b4899c8def011c20246f58e022a22379ca1914421dac50e46f18efe1df44ca46eb8da61b544df44898dd61224494848f137912262418489125d1bae4e789b9093624aa366c6cd0e0a1c0c4e946cd92f21c044c046a78e7a294a2afc2c50abd1a860988984880b101450c8a1d0f0627da344c42506c9185635d85dd16650e761b98411073a2aa43e646138c2a1aec309466982c60a0c0d146258e7210c445b4609886629ca2e5c00d0b951806212855f0f1613a22d0c5a1133e1da450f45c9846e10ec20989cc8aeb1ad4361824689b30b5c4ab43958df20e5454586f3131615d426c89730cd226243bc897c89b31be41ca878712f90e5637b85c90d120e5426c860087ab1bb42a685d907a91806300865d13ae1e0c4e746018eb60c2c30044d98e6e17221cac5c90d121cdc1ca43c78a4e14941e3819509b21b0c11186530b5913660ca826b0c1211dc0c843c7844a002c0ca83c6872b1f0c2928527072a032c112800b063211321cac3950f86149429386710cba136431280170f063282344c6f513de1a243bc8a0a8d130b74344469f89de097a346c6650eb51a2637a86888153116c08680a88bcf179c1bd8a288d1327bc3c38998895f19bc257467f8636031c134467b8cba) (ReplayFast.packedGroup 6 0x1bce3818ac48dd31c0c3cc42cf8d820b3a368c70116250bae39182ea87a31c0c1e844a78bbe129a0b8c6ef02e10b6624282d88d271cdc3e146098e761822145c73505151a3e209869e8947122c251437d8e660df221cc72d087109e618f827888671cec21945e187ee1b42298c21d0bc10d4e371835288eb11d4298468983b6010233cc2f9166d14b629689808c9f12cc38c43ef8d260fbc20545218a4225aa312c6250b8216e44a84625936216ec4a144ff82d613fa100c16f056213fc0dc81b50402066a2f5c15700c9160615d871a84f3124413c89208ad30aec38a439d890a1044380853f0739010e3728042873b313c1ce449184de09cc49243a593ee12444fc439d882214fc3d58a71069e16d407e839d0ad219241d241558b6e05522bfc53f069e14722bac9970f1227b2295ca9500c914864ac878912c5147e25d8bfe8a3b323c21d44fd84e20a2449143fd80be0ff226ec4dd127505c60b8857503b6162a275c00d0f3505d6270817489af002c26b44e9989e0f42273c27d04a90fd60b783f487b725f44bb895704be248a1ecc3d907b513964b2853f12cd134e02f805d0ce507d63ae81f509a5137e186830f067513764e489d90f7625ba20ec41d0a2a0612266c2210626133422644d7801a003c41944d1934227dc4c489d909a224ea26ac6490cca052c006800b001e188c43180fd1065134e18d833a89a304cc00344918eca27ca23dc2d712d50b7e16f841688a7003c650444b85b6263213ac55d044e09d2204c00b08110ba61748962886b0ba44b7443185c225621edc3db0ad10f2e0e184168647058c0aa42cd811a00b20d0c21112b6068449e428b8a4229d2103c9b506e627620e7c00b08f5046e006800f0016188c248886281f7075c20b405384e208440c18052809703ec08d82cd009613ac07d84fd03830b6c1b340fd8a7e2c4a025c0fb00961372072c701039d01fe4f887891335012e07280fb09aa01fc371844b08a613f407e804b0a3a147c1b387830756004c521828a81fb175c2f185dd06c20c8c3c1404b81f613f4072807f0096195c21883aa809703ec27e804b01ca134c26a83670f06070432782070bea229c34480fd1926182433c436594321b4c4ff433d85d2133a0e7c7a506e60cf20e0c0fb09ae135403f835b009607046588229039d0c8e29085230a8a003a072c0fb02360394166cb4901f5039607d84fd01ca0c8c29182cc8647139c07d41c783860102072c0fb00fe046c07283650bd60d7a072c4d7086a1354268804b038232c411480e48383089c0e082d481cb016407283ca81f703ec19181c70cad11ae1aa89ec88631cd429085230eb619940074367841628844fc87811345071e07d85e90bea0d9c0e3833108621cf4274833501f61b8c39e8bbc86471cbc0b340fb838e10c407d80150c4a1e1207dc1c70e7a0cc421884e901f614ac0e383310e7a10c463185a1059b1014290800f09c603f416642d988222de20e3c07f0e7a16043748167038e13943ae83ab05b211aa0e3c73d0dd2059c2c082e100fe0d0c0e38c2d0646318c26f85210a3a15fc00681b10caf0b6c320464b92d627cc4eb89c50c02261414a89368aff2194430887b10de224c36b877d0cae005a26fc73d0dd2059c38f878286c71bcc32541c780fe137c1b181c7175221bc43d8659199d0d8e37483ab06c515de2bf85770d8d195e2d785e90bea1774419886310aa2ea431083730e0219243a243cb839a073a1b1c07f09be0f2c191836287970f2c03f84df0dd2160439e83f30d1e2d6c63c86e30bc6195c36343cb80fe137c37485810afe15dc2eb83cb0cae2fca390c65917511c7e1d586e9808e0b6c27144df8e7a069426f84328d1f1b0c39e84df1801195e11482c700b223b2219c2270cad071e291822901fe071c21942cd8cca0b32344c3ed07f61a3a272c73d09c919de1fb83fb0b59160634486c10cee10942c08c748d4f08440114677884a19dc1b242d185a22552300c601138919de212835f008e17ae2f584048caf072416a4651932e18844cd445188a219da327c061163d06560ca82628c97192c4e543378dae0cdc4b5464d927a2b144ab4641875e1e3231fcc13134e195c4dc4601943213e44f9452f818e001221ec06f000a09a21c5c3f707150f2e39c83cb087914b64e98b6f1265063e362826b00de063c01944eb8e6a01fc3ae41a186e60f420c8c97516f226020c7c6c5031e09aa089c11303220682270c0790061114630781ef0c2d0ff602e867687c727645058b7913690b460b1896e859b080c34740e58a42148c07240b38166193c3268a048167281c3288a0e80ff1cf41f182d1086202cc19a833100fe138422884fd059a1e0c218873d0c0214ba166c73d07c610c419a807f09c21144513804b05a202cc197833107fa0b3427544039942100c05644eb85b20c721f1c3e309d615fc2bb858118ea109429644eb80fe0f8c1d5834306ca0d8427e85fb0bc60b843c18313060a0ebc39043ab8bd217d41b042d1866a0cc4218873d0c2e1d0c51682d109d604ac1d54601862a148400743fd88621cf418a83fd001e0fb430046098386185a300c2c509d50ff618a8317001e148433183fc8a5b15dc39e852c816704ac059455f8d8e08a411381cc89cf13f42d042cd80c203f416643e380fe138402582d900fe139c27084fd07c5))) (q (q (ReplayFast.packedGroup 6 0x34007800b006a0014089874502361274254888d15a2140a089c1cf001a003c0058035000a114c46c849915422232022c481001a003c0058035005e16bc089814b008a073c2d985bd07710116089814b0b5e1204006800f001600d40178045002e16e41dd8744808b16bc240800d001e002c01a802f000a01143a2820106022a840228745001a003c00582010226052c41985b71056114c3118a83091e140a100c4810b5e06063708712808b044c0a585af0902003c006800b005e17042da882b09ae142410084810a120114183872e822716bc240800d001e002c01a818110d2044c35a87128303002c037800d000a003c01a84810b5e23b40c085a88773135c3a283b906ba223424c845291db0034007800b11b1238e023887a91b727dc3c48a18888b086422248d7919e31dc4f4440b8816075246ac40b03c9203e23b8129101d162e25883810bc6311464186b50d6e07a4407812908f90fa62a68c0b07d216a2284c2a515e1074636f871680971a24087855b0b161614198804b082e14240e8872d0c2d0f8621386ed06b61174344858a85d709ec4bd899313ca278c32c81ca80031c8c000807305d632541f083c891931c8c46448d18a1e232613d897a9157018c4c445bb915616ea12dc557065e096a208c9cf082226f2463c3890bf201844644109918e04244dc48cf936a0d3c50148c98cbe0752463c10915a5223e344845c83cb07945a540df8baa197c447406d80da037a45fc5f7156900ae658802a819f22d406742338db608ca45bc4ad0846325c40248b580be04a458685788717108c371845b015201e40098805071611f2459c0bb0e0a123c47148ab8ff62c5c25148a9828e15b2452c12113d227dc27789c8893f10344d5849f125d0cce35c86b50bca0cca262c4c5090212ec25c89b1138a0d3c36c84ef0b912276094852886831b0c36283408a5309ec29440f3821203cc21f4109882610444e640f3824213bc4f440a7814e0acc25c810901e5226614284f7053113ae00784ea90cb003c005800d10c9221644289d6912f202c23445d58a9a17542d24893829e065a1fac6ef07e9224617089568a2b26f451b89ec876b15341da42598a2a0962447c5d70a9a203a444c2d718c1221638289849103011c50c487993de26f44d582d9139d1f663ec89bc895f26f45d389ce831b063425745f38cba177c2d545718be615c20ecc5d90a9a076243bca130a82280a1bac53f0de509861bb826081d315241ba406b807a03a2019c6ed0a9a0d6c03580330d8d0c462ab8310806708a401948738cba1902438c65d0eb121be113871c90db179438a486b844629da433c54f0b7d218e36989d090c300ec0da4443896a110a42cc6e310b12136371884c90bb12e415e416198f2184c63c81610c31216625c8c5090ab26644928991131a25040558972857f0afc4f7484d896a17ec38948458dc617bc553478581560dcc3558a788b77123c2dd878483ff0adc18681ff0eba0c9c0848bc090830c2c15088be81570dcc380818304fa02ec05583d089571774255483f8dca2eb23f8c35f10750cce0c682a506662a5a38cc7f1131d12ae32e84aa876f0c541db43118cde0e0c2d240e18a9a1b0435a838109620c4423e871901c200e23d4c7a90e2907a61fb83fb0b4907960f481e50b4d18d60e186350c2120ee3708c1c906f27244fb848313b12096407807d096e169a019c033006a16a233ac965042225fa089c6750225203e2d482ff0b49200e2d383f90b511ff6179858281db0a9407647f1932225cc49287ef882202fa321c6430f811f6e00a8c1c80cb1f6c03247bd86be160a034c21100d111b616d846c83b316240ec8582853f276450589b51276255414f8988860f0aec578429392e20a4c4b7420384060c1c3de40498092191a3f6c2b70bee1c52133c0c9054e099c60d406b8aa601aa3f5c22718cd103620689a50936249a206c497094a24a21ddc40d07751f8637282b30c9d06d62f882b103691f664f689f3135607f44f847d7854a2aca3e7c2a515d50cd61528af486230ee419a830081db088418880ec8f83076c17b426780fa099a018c0310066099a3dec3270273042409c47b5991e097a3d8c7130f530ae425f427b85b609ea3d2c2b911951e6e2088b188c870124321479993de2664023878114151e2e02386408f0b0dcc5a8471f8e7e0d9a291c6e10bd21e121e6c71f142509ee023827b0c810a2e1e6861884f7011c145426b8442099413d826a85170d9c39e81b10516148c0d8875d062e1e2c19d45238a460e9a3c5c1b10eba0c5c3c3c0ad0f02114a1ffc3ff0a7506d60b784ff037206d40f2819a8f0b153c635477990860f423b7c2b10bf61c52346c3190d190f7615b83dc8ed717dc2c0476388161a421d3c0ad074e114a1a6c30d06991d4615c84bb11ad1d1e186868c8e8b002c007800d10c51d0e15d8aea8e7317ec42e45698dbe17dc2b447358bea12ec389441b925e1e04492437588360dd40a9462b931e1e044de40698dba01a227dc6dd013213ec21f41658c56059454741a18e0a06821e3c319078d03f62da80fc8dd316ec37442cf8ab60b3a175c41305d50dbe399836e804316dc010439d8db20e720d0c6ad03410aae24282aa8e5f1b8461e43c78ce20f1a0a8c55902a10bbe37382ee899b1cdc266471f8e021e9207ec70101f9) (ReplayFast.packedGroup 6 0x164005411b84e21d22089c6d90afd037e330865f001502de22b86b708bd02b64f685c71295020e4ef85c71291004e00980a880df0c6418d818d0015018e2938525001501463808504808b26c449b8a8312a100d618d800a8063018418e40278ada0ce42d4400f8e523202006c6e70c6e153c634400b801a003c00588e305b61e1a00cc4ef08260a7200bc00f001a002c00c80170062172c3b98026806300c400285290c5100c6006800f00160064201402f8e0205342cc402982c60a8a002c0050c7200bc22984b30a060034007800b0236223400c80170f121df4056887b04f60bb43fc802918c10016229800d0016003c00c8017000a01bc3c48771015a172c150830b04d100be006800f0016114c00c8017005e1e24056402f801e002c00681cd08561fe408d888d08a61adc6148aef0f8e140c630863900531a3c40b87e500d1009e056876518850066007800d0016006408d8050803300a408986390c461c14006800f0016009c3a28529003202b4018840904ee114c01784bb0a0602ec3ba85cb04f612ac3fc814b1166060c41187810f4221ec33c8256805f0034007800b006a00bc01387450bea0112018c0270e8a00a4028862300622a0c2814051804e1d142fa800d001e002c01a802f096201160c0830080630034007800b0052223422981130c7209ec20a87f909323182014c02706a61d12013c08300520e4400c80ad022618e4007800d001609ec25587f90236052c31186cd08320dcc031887b0e56009c630826f042200c441985b50a7e1b6c022850310b210241e881630a5501161c88a790176207c41181870f42135466e40318e56009c37185e90c761c4c38a80510972057415e820507dd00a608986390062003c006800b0fe600a444680df10660d3c36c80450b5e17742fb814b04f61024381853f0ff2104c04180b70e4613dc40a860d087615fc310862d0282203410b886515261fd458d83d10a1a0dc41b68be1099102de007800d0016037c41980450bba052c2fb8409111a0d3c089863910f60fc40e74083803202da022c00d001e002c44680df10661b641a781130c7200c409d827b0ff2104c0d3814b0e0614fc02285cb082a3184108835f0c46020c19d872309ee14721afc88d072211841ce872310f600742b484bf0e25011609d8045082a3182022c13b04f61fe4393800f001a002c06f8833111a0d3c36c81a7029614fc08986390e06104c0188211008a14720d3c413022618e4018800d001e002c01a806f095616a42e584150a7a1ad437f872718c21c5410882bb0f5a140c4068c7e8277003c006800b027609ec413413b801e003400580df106610242e6888d0db20d3c1c88019015a044c31c80310826114c20584ef0c9210ec4068a930eea172c25583750295037e00783910032037c63083a70bd218ec1af86e1034e161a06fc00d001e002c13d87f90dc2223406f84ed09ee04ec43d40df801a003c005888d006a037c13d87f90826044c31c814b0e0617a43708019015a00c4031887b0c760e5c24e872910ca0d7c291449d8dba0844358851d0fca0d0c2f58586872f18ec007853d0f79018e3c38019822618e4018800d001e002c01a802f00de0eec031827b09561fe40a58703003208bc6308211072e188c6118083111a0cec3b6841309ee1c8c24e87450afe135c37087f1185214f428187b508a51276611888709621b841804397803208bc630827b0ff2044c31c800d001e002c1cb874506a61d44229888d0a061266277850f05290e5e2308063003208bc63081130c7212ac0a5870304f61fe4037800f001a002c01783bb08120e44183850305722ff4445871508a60cec370850f0e460e5c419401980de003c006800b005e0eec20481130c72018c255814b03061c0c13d87f90b5e17d42f487451066006431183730ae6212440584a308a5006603184ab0296003c006800b0bd220cc29f85f50e8a044c31c870304f61fe4018808302360cec44686eb0e46104c27b834f0a3a006444443bb8bee2b221cbc6230e8a0034007800b111a104c36e81130c7208440188035069e114c277851d115e15040a588650bba30aa031c0630b950c1e0c18271042202ec3c28201978e05fa031c45300c61d9c19d4113800a2c24089411b895a046a089c4cd016f02b41dd85ca808b13bc2294031801e00340058113060e140c02282a7006101161838503016e13ac005800d001e120408982010236188c37180450c721c1424e80ad0932172c25583530e263144591814b0e8a17a42048c6103060dcc41985730db6058c29f884310962ba43d1856f072e19a224ec3070a0602dc275800b001a003c24081130402046c31187510e8a122c2294499815a0eee3ba8452860f002c006800f0902080408d8623091e114a018c221006102de007800d0016238c1008113016e1d14005800d001e120408d86230926140c5fe83ba816f0c1c08982010dc61204007800d001621144268907106610240a5804706760eec089848115de0a8405b43bb8efe02b205bc639016e31821dcc4190d9d0c1e08982010dc6120438b4201801a003c005888d0402188c24184528403044c240800f001a002c0e686b70e2e114c100849b002e140c3c482b90159080600784810016003408981cd0d6e114c24b88870e89073e0138c608237108c0e64113839e)) (q (ReplayFast.packedGroup 6 0x11ec0b340c582ce12ec06281a785721c5c18586b30d72098c3ae875b14a20fec17f40c5897603120b3c3af1101057639882e501b205740b340099102069c00486f8834f002450d82dd0e1628620a7c30b0eb6167c337867f0879019610881630f5a0192004c009110104fe10881631899031e2eb8bef027d00261d78009130a031c442827b13ca1c8c39f89d708320ae45fe80e1067627144f9846b0c02120c0a78b230e3625ac2f185e5042226c40e78951069e205c13881630a3a1f9424a414f97fa271406389d713e6120c13d89e50a1e1cfc30082b901c211ac19d8009110a1c8c20c84c5101a136c58b87f510fa11942648369077e053c0e28740829f15543998667069a009430c85a5029e1e9a004c27b13ca1cfc1538c0301c20cec4e289ff034e283c0e28541075e27cc0e884bb136210844a885e50011074618582a717fe2e5c3598a5104ca174c3ad41a78d4a0c2c320413f833e1d0c37085d70a9a077c25c8b21059a217c02f412b8976178c38d40e18dc222e2063c0c701931cdc0d340c78966031620f82b903a21c2450c4059854e032402c86c5165609ba02cc2a7096630845158387018a04ac02c86c304cd031615480c480b312cc5158387184204ac13384b70446089402c40c58ca611dc53f40798256209200cc395142e006450d86fb0dfa1bfc50389d7130a178c258838101c22a8421180cb073a0eb200cc395142e031450387010e06275c4c284b100f20064579896a80f30314503870113ae108c1ca8a17010a1c0c4c284b104f627cc6118c0315e61f1c03c899d0a4a149c005836f0f0228643958080818b0e5450b858b018a0e5450b80c70e722212063c395142e178c35a86b706660eb444240c5872a285c2f1827b13ca25440ff86b50d6e1ae436f86e10dc603c41d68a1913fe27144eb888509ee04fc062893716ba2ae43dd40c58bc60a9c13280c5018e174c2b241ff872a285c0ff84b5085d07fe4a88395142e178c13d89e50d46271421689d7110a08e44ce842f097624dc4f9828f008625ac22b889902c61cdc50c81ff13fd10be1ca8907142d10b61ca858b142d03861ca8a170df61bfc0708a07130a0ccc3eb4019938a09ec4f28395142e12c4351858b140e021438187130e2e02a44c285ef04da254462589ff126e058c00c89f281c30e5450b86fb0dfa1bfc50389d7130a178c1c080e1098609bc1d6442189de0d3c2e68420885709ec4f2441f943626743b4888087df218c4ec430986120fba207c2791246255c142897287b725f44688978875b0eb457e43b78b4e06ac348411b92c627b44d5811b12f90e762ab855900ad0bbe13d82ee85e70aec43642ef808e055a173c75d15fe0edc14ec317001507fe2eb854d05e60bba0abcb8102ae284a0f7c53308a5020611083130f861d6c1fd84d30ce611340f782d505ce020408041af808e0d9a061c2110539014e35e826f0186014c523877680a7014c32041578e5227a2061c6bd01861af43ae815700a609bc36286bd0d6e1b04237852700161d6c3898717177606bc15e418f8efa24da0abc42f085a055c293852508ea063a0abc6bd0eb903d6335866d0015014e35e839d0922108c215826f0d8a1af420786b70d8207fc314850d08de149c29287130e2e002c2d7826d056e0d3418687470eb619240f78bbb02ae014c07a89c3126a25a44c182110031014e49689e1137626a44b0897b00a6252207ac0f512d61df416e896e81eb1ca407a89770422117a07ac729067613bc07a841f07b6151c108849881eb03d440644998e060b4c3d68843101a1bcc326891f0d1e25220ffc49108460cec35e840f13de258c4be8a4f042218a4031834d0e8e07fc4f889f30046252a248c6bd0d6e1f1c23788bc88bf0cec4e2894513862704011897684f309e4248895888af279449b801912d5114e3988542883f24cc4f089ef0d3e259a1e0c3c3078110261b98cbb16f1100e055895e87e3099413183f111cd07ce06881f307e300440cc43e98d5e1aac20c89a9129224b44bd80ab13c10f464bc841912f5022604480568767002c29486650eb101ae03584be875b12c42f18381147204ee1fd813a874f1cdc5c1439d8c7a2c040c6830f0015080e02e8202872f0d043ad41438a960b4c0a1859687070df41b7881900150dd613d8bdc86e304ac294436d8be220fa1b1c0bb11ca22ca10ec21d043e015a166c54d10761c5415e8c3907d21fc41c186f0825f0a2406e80db025e0b321afc75d0eb6134c1a0c3fb0a510cee02382e10ed9012e396854f0c6e059c087841703ae012c63a42298452015a19cc3890bf22c0a18ec8970f990c6e00a85590ad90c060198c1c80bf200c2d4856d0de21f6a018c05f006106ce15d81b300760eb41d98340854727743b389ea84ef106420989d918462722137c42f085a015a10bc7590eb606c4095800a81df12e415980a501dd02ce23086f506c6119c0598aa4840b27943be89e8839f26c41cc89fe839b26444ac8973052a249205fc963139e24bc3dd8a69017d069e580818d062e0c54005418d96021d742a28527001505364f28985140e283c1088703188102a62fd8ace8143028402b4079900a1bdc22d80790151052e2a4841e828310a421380570d6e1b041ae8570827711f4407847880b7002c0cb867680b3194c2d6807d02561f9a02bc05700b6) (ReplayFast.packedGroup 6 0xcb43ac442b8b12051c41d442987ee2faa213c30b0e4a08e21dec9dd129627c44f6897d12c6106430e85410e0a04fa1c8c6db083209cc10883908433011c10c42f58efa27c20bacbfd12761b8c4fb8955140608f440e82af12de2bbc25689d902ea22cc4c442198c9219041d3878282eb0ab418582f504321d7c09483bd02e90fc63e382a1061612c43ad875f0d7e0fc41328061113910862eb8c0687931fdc1e443e1895a175c2f7838a848f1bb41f08246883f0d742f784b50a2509361b9849304990b7e08782de87c31b0c1f0821c809b154c026440d8e7a0b52204c7590eb60c54031440786de25aa201c959008e25bc200c78112c50fd652d819087af0844053439d8efe27921ccc95712b62484201893c872b09b413880f10e2d0e4e43b893b04e60e4638288a0870f15342eb86e10cba19ec60581a90de22d021c0c4fd124209f44ab42b5982a017a101c9690a8e121a0e5c34f0c42172455e8b60833327f415482b4826f0aa427b82b481a317741508203061621040e586bf04c60fc40cc875f01a21a1c09b41cb917a072c1fd889c86070c0c3194321855225fc190897d070e092c1c043878dc60e1c3f6893e870f26044be835312ea0e1c40d838104f625ec251836f12f10e1e4c08ae9102213621c0c76713150a76331829d0eb90dc63b3897c83c7165c0f1859086df06c439b8a47002d0c1e25682a705360e2a154c28f05b60aa217fc4ad15dd00163a38a4707ae001216cc70304222b7403442cd8e6e0b9c1f6821681bf0a841b3407d81be01f42d542b3854e04aa154c7810ca10a7e1c280a2851f27b431089f084cf158c5d2425b846e09ec452424b8cba0e9a09dc6b515fa0e0435b813b04950966150871a849f0fcc1b84219853608640c9824e84a30a3c5db424f84c62a6c09380d080af23c402b4235828e05ca114c6e1009d089e06588b6844b11141fa84ff009b154402b400188261c8c26584c9000203dc02683c88427084c0488234843f040436341ff8a7e0742036c06d087d07be4fb84071431019636d8064827f1b6c09f40f3886e03ca025c461009507463808408839f005412d41a7867612ba074c70101d105d610e817481fb03f420241918e0629b20c7c6d907310606381830682cf1c1412c41658b620592099c5e70145040621381328147088c08040578146015a07cc0f900ad032e0658056813f027c02b40ff81fe015a099c42900ad01ee03d80568203089402b407180e2015a008c0110201034600880d0823b063c49740b78d1202da08ac9e913ee143c4ec40fd90b6190207dc781132503be25c8580818b111c38940c1801224da059c40d093e26f200bc0630726005a042c733069a02041be8527002d0206399834d0eb21d74335830f002d01de31b86310cad01564fb89a1026624ea028c29f1341012e366852d0322119c5bc80bb124d01164708925128209f44b9401b8dc221aa00ccbf3001b089c114400981ae002400c80c500aa120425989d7001a26c413d89e513e6143c4e28a0709de22bc4ff885b136209ec4f2850f138a281c27788af13fe006c0258044803725445038625063e27144d8833b04f62794277837300a2206c55b8a6106960d1440e882f103e061c41087010a1e1e6c209891311d222ec64a84c90286040c0398a490f261f2c403801b00ee0f2408b81150bfe039405980678c920e9a00dc04d0802019c29d400d818a271400c89b100aa27cc25989d70676002413d89e509de281c1b9848100a2206c55b8a61068a0d0c28788af13fe208c3d0881f030e2084380879b0826035c47488bb091a286c3a186250c821cac0258c950992050c0818073077e29243dc801b0456047400680811309012e370804b05dd01de4108413192a13240a180730f2600b440387b30b3219541e44055808e0024503807700aa1c0c2368085118a261202ac0ef00ee0024062827b13ca271400c89b1140e030440d884300aa275c16c85190a1a286c38986b30dc21d644ff864901f9015603b80550c9e0ae4320405580ee1f844b580ef0012031413d89e5138a286427b804508260cec00c89b1140e1ae437089ff0afe08444c282a700aa1e0a077c0c5138a00644d8849713e5030655b8077018a09ec4f289c5143213dc209833b003226c421d834f030227fa03bc009018a09ec4f289c5143213dc209833b003226c450380d7122623a42d780ef13ae121407d8077156e10ec1a789ff16461b844b58bff0422261203bc6ad090a0dcc38084131036210c16c851708d21b442cb851b00ee093c0f180c081f703144e28019136203bc4eb84850012281c380827b13ca286427b804508260cec2bf89ff0dc203ea08ec99d12a2281c0c182510b320be43248ba881f728645fd83ae81df0024062827b13ca271450c84f7008a104c19d80191362281c07789850e0627cc24b80fb0dc203c44ff82110afd03ee614864081df1e0c06ac1a70c81031625c86e30e260b6c00486e3003221642fe81ef0c81029e1b98419014b1c0c2a3800f0ef1011650c8723085500f605282b309721b8c01e80a70f3e03bc08e8bcb01aa087c07d82468053084429f82710b6e00a200cc42b018a26140e7821102ce0ae400c83910012281c06b8045119609c44ff86db0a7e058c0e886df0dc628644e2872308262b0435841d182ce0ae425d8716839f)))) (q (q (q (ReplayFast.packedGroup 6 0x8fc123819d0492011c0c28033077e0cec18384b5108a2bbc267430786761a6c34b8399045e17f417ac54f00ee0c1c30b423f848e011c0c2803301d60cec34d86970d2a0864320823f1276282c13e81830de6212c3d08255016202ec4ec84ad18462bbc2678845116e0f8211fc64106761a6c36b83650efa0bd423289ef125e258c13e8aef047e12b417c835e86cb190419d869b0d2e0d9410080c1140e211457789b1095a02ac24e4385808e0c7c1c286408713107c19d43878eb2102c1f681d4870b06140198047048e09240ce831f05c20cec34c84cf057a100c2f488cd15ae1b5c028438183220be4390846486c727ec3698a0a860f086c0e4821e848f011c0c2833b0d9212e4123830705720c6e0278640860f0cec0c284b90d921c5a0d2c0770349091e267833b09722c8a11fc3f50dd1089e2bb88b7116a2d5a00dc01b06b60c1a00dc423060e006c1134033830a00cc2eb82e1008e133a112c33b088e13a2019c2e10065087619d86c90d8e087411f8a248353091c19d416f93ee1b5c4b1416d93d21b5c4b04033808e133c2a68185077e0cec364822507aa05bc18d816d006616240d480e08637061402384cf0d920cec2a6842b018a00ca158c9550dae24f2112c047099e06142a683bf0d92089415887ed0cf60d9a158c0fd099d08962a6833b0d9205bc422805e82df153419d86c9084612b40b7855e8403286436b896a8373258436d89de83270cec21184250d361a54492899306c626420c4c0bb040222ca0c2c2e109b103ae02380eb063105be1c2817a82db062408040eb81d605b417086ca81d70cec0c280eb032605bc1588443037221820c9c16d030a216c36b840112b106160b686d70b5e0cec0c28481096a12b425c81930d921a6c34c86970d2a08bc11c893d12c6257c490895707020e641ba80bb16de259c411854d00be1e842c6419382da1b5c218878105c2258a0c2c5af0d921c4a0b6c5af09ce1b2450e81850e250436086841702da190c629418589ce28740c98a0b0636230419d86c90d2a120425a84ad097226d401d89f713b2081c49d85c10b72255450c87ed134206d44b78285044a26241b3817f14f609ec3df82f905fa27a4268836b011a2ea432c8a13078a0f0c0c242258d92220a0dac22503690c6e19d84cf140616c42da85b706ca26d44aa84b5117d064e0c9831985c2133a0c9c4e7143a16bc0c984e7143a067c19d86c9096a12b407e87ed06ce0a5e2a68ba50cba0e1c2ea83eb076d06260c4831a83270b844b7854d0b5e0cec3648955033e12d425689b500be17442158a1906b6064c605865d0381064e19d84b5097224ec256848106d20e240308193032e315c463419382f227640c9898915f609ec08a4247896a116a0b7c16f10720ac42ed844f048d08962f68297044900d618c803488b70cec1ae86c909d2116c02685be89d30cec36486c1020205ac2c444e7808e1c1c170861e81370f4c04d44d9808e187a26ac2110869131607d89dc805300a43f4414980ee0522257c4d909a9128627587c8892712bc4e9400392be256c12b89208003000c27588090f920002231c4d70985095e2e0825687d31314261424d849a255218ec3e906e60c740c084e90a8e24d218ec373123e253c05d84930a8e0c7212bc373030602ec249827d14f232f441186ad094109364ec89b5127606044b7404b83060dcc025892708c6139a0f3c0bb04fa095a0bfc24d02fd00fe0f3824d007d04ce0f3824d02650f0612681e7078104be126812e82b309340f38158803f079c00f410583ce09340824021849a079c010400383ce000a275c1e70f2913660f3879289af079c52444d583ce09343d944c5849a079c3d744c3849a2e62016c24d005906161268184890b0dcc242879a896f25f44b98781091f011c4c4444d8e2a1c5c25885fc82ab26644cb894102aa266a214c61907e623720f3c1e7085110f615c871483cf237c3c081e688530b6c46941e7808e23ba0f2c5df03ca2d2c35d81e705e110761968ba4876717942aa866707661134320832d174a0b341db43bb85c225821b5c50f06d50ece2d2842908790dae2478afa843f1b8c10f43098e6e18a43ae8759075e098618b86630765093618482610499009e360802686af0d5c22a4309808e2462130c7811211093616d88fc837317c41124147856e08242fb83bb082a06e40a3830882ff0dcc05d8273147e2c5c0bf8a7906d60934130841c895f14fc4e844ab93ce1dec4c944a993ba1df44f2449f8d4a020403cc1e900f112764eb877d139d12663ad88410cd6227224ac7011331056e0ad89ee89230adc578448d84560e0449f8273123d121e4c98c5712f511ee141894a823314cc39d80d90e9900fe3cb803f0f921e4c1958118832b0654297826488a700542ae845288ef191436b870e88eb075c2c9446f81461b1a228c955143225bc50986a7131105262a785850292160a1acc4510c1d05260a4835908a511ae05f89bc88cf17bc3708ace88cb0b6c0d744618e760034363445f895a1b8c57b82ff0715027e04f845888af0d6c00c44538c22305c30b4133817202d4519406f80de0a940998a96889b0cb456d444598de206c55b8236887b2fac03c860287ab12d41ea835d0202051c5a0442f8f12264a1c8c9cf12fa27744f68963072224ba216c32d0f621c52196c6b30eb6) (ReplayFast.packedGroup 6 0x2d637180470fda13144f44061805e02d44968a83008e27a415d846500c2264c254876b028e0824073827e80c301844ee40b5877602d424d89dc816b02d436f89e9098a0adc3598097005e277c36c80b904e625ec06780cb10fa136c3dd8b35139a0cd44d440cf8dbe1acc17783e5074e2f5c1c183a30681032e18f802f0196277a05cc0b50dbe27a426282b70d66025c01789df0db210dc05c887d019e327c11981090fc62b0c59a8af51351033e18f802f13be1aa410880cb8e82188431382eb054502e636c84db0fbe10fc3578232816b025c01789df017226a459a80cb1326013405a85f70739032e01789df012e02e44d48b35102629c43f689e5008e27a405a88c30bca278205cc04d0bf602d43dd80a9139902d640b87e5016a01a4441897a816b1cfc56c86408157153c37085f100ee16142c1816906b6003410f40a38e9e21d40d8829d0eb1026e3a78874805f2774017808793260186023806080e30c4c5d483fb0d1a1334094812504d5005e336801680c31e044f4405f8e661d6c127860e80bb0214399834d06161262017c9dd063e00bc2438053808e0812017c05313ba00bc4b0824105da0812029c05d08ca011631485d7045e067c2a6885b0dc201e4022875318162fc42f0832f0855011637085d7047208bc0cf854d10b618f40c68045056a065c043842b088e1c72017c05d135211944ee885b129227840c185c100a60204042850d139a122c0c08373125a2ff40848067005d014e232874f10ea011c0ab89e10e0608ac0b689e90422092402e89a908ca216c02f8bfd063a273402984ad1846089c1c5405f80ba11944ee86e10efa27942f48713000a1ea202ec85b0dc221140ef84670bde24b44e6822f047225844bd848d008e08444dd88a50531013602389e8808b15342eb805f0b52018c260404180c20174294403b97be0542019c54d11521612016c32b07a60f2404d401380261cdc232401b819e22da009c047063200ec023801313121b5c4484013877e004c0d2833b0d920614009886b084610941118045048e011c01980eb00361f3c0168337053605ac29884490a221d2a016c465030a17a419d8c5701d600cc0238247008a1b24009886b084a108c00d86d7009e1a342408225005a0e1c0b6816f12b625a44af8967124202d4324850f01c9006e36484650036192410c8c57110617a40264013808e061402082a100261b2418d401b8d321a5c49d8a0b136a276408a87908027061412380410026154403883bf0066011419d81010036028c152829b05421c440d7802d808e05bc24082b1008a091c01980eb0d321a5c13d802d0dae256c4af896712420dd43c882030c9201363468386805b011c0b6816f09020114123803301d6230449d8a0b14262764055804d07860f1405c802c80270a9414d833b02021b24237835b00261c4460e40a386761b242a7807708de183c0bd83f9071901060c287cf0081013634c8697141626d44ec811503a1010619d81010d9201042a88a268083061419d8033048e011400d81010d92028c23785350a9e1384020857d0f1e0132020c247067600cc0c280450036028c29a84e102021b24237854f08ba01340b88040809b061402380330d92013438a40ab808a091c023803301d61a6434b8695118224ec50589b513b2081c4b7803708d232f440f882310021f141cf8253065604ba026c5e908ee0c4c1af401386761b242a8835b17f2004a00dc101095a006c284804d0aa20d6c5fc838a809b028c0658534808b061419d8845030a0cec01d8047008a262425a8af3099d011619d8185096a00ec02386d3008a133c579897e808b211419d403b808e061419d86c9008a00ec17084cf056217c402684b50282219c1ae849102190136023803b05c208042678247006603ac1df86990d2e02ac36b89671242256c0d4895f06e629e440f8187009a1c320d4c2e1030a011c2678045056217c4611833a81570cec0c280ab05c2011c26780450562064e2f88c228157011c4da80331416091c49d82e1099e00ec07583bf0d321a5c4ec820714f2207c0c383b1009b1b442a7807717e900ee0228047030a1b2401d87ed05620904055403b808a091c0238185006603ac19d86c90d321a5c02681930bd200ec13c816f035224ec505871313b20d9c24084b504f6081c4da811514f612f412141a98dae0ca201dc1930bd20cec0d4803b036a25544a087811295064e2678415015501360228047030a0cec256804d099e22fc055c9550da62532026c185067612b4364804e808b09241238047030a00cc19d869b0d2e06741c2823f01561b4c36b82f5132e01144ac89990bd2060c4ca81a9032621542568ad7043a013416f847285eb0cec34c869506a60bd417f824106c624c41f7825713590bfe34c86950006259a17ac33b06a60bd2055c33b0d361a5c49d89a114160d4c4da80ab13b20bd617f845f1846133c1ad83aa847f0e14123819d0072011c0c28033077e0cec34c8695047e0bd449d89a114160c1c4ec8257136a12d45778389099d0c1e124833b0d920cf217ac23f070a06141df833b0da61b5c183899705ea2562183c23f0492091c023818500660efc19d86c9060e0cf621184ad010a0cf42a780770c1e1b1c1ac83fd16ae0fe423e43078dae08fc023818500660efc19d830706c60bd44b343078dae)) (q (ReplayFast.packedGroup 6 0xabc4b786410af60ab449d844d0115017600985f50c82004c2fd89550bc6282c028898903061c0c00e89f704f6001c042811513b2017438b8aef072a0ae44b781891275017613d80070832004c2fd89550bc6282c028898903061c0c2f78a030a7e120425a84bb0676272449d87ef017609f440d828d09aa0b4a028c0130bc600742fa85fb0bde0144150851f089a0fc402f805d0101017e18580610d7e0d7a028c0130bea1902009c73713ee26d402f89d9091609ec0038419022a004c0338051011a1054501806d141600741f182070b6a14fc38a88831046090c15d87a10c921f74140406d8026014420a896f011a133c033827b000e017c4ec84190cba0bc41d9832d05f20bbc44182f3131208441c9405180ce017c009805100da013432e82f1083a137c192868a80db08bc02f8a0b003a1c5411c82b9049a2622028c95500ce27dc4da805f13b2122c13d80070832045400989a100d6282c00e83e30b82206c40f8801030e01b4028868d070e192432c83cc80db2bb455b805f13b21c0438989b512aa1704103827b000e106408a88c1164225bc5f784b913120cec45289c903421a740a1815f02961214155809080d719744388041070d019e4fb89b500be2764245827b000e106408a80130b5e17dc2f485dd12aa280c505853f040e07fc12181830c922624038875880bf0dbc00940458bba1974196841d15ee009402286bb0eb2291c293847100f9011659685a711aa1d8c0d5840a804b177432e832d15ee0bc43af84710c29004e4da89f704f6001c02f893b008a129450180130b1e19040128085038a019c45289c908262052033cacd18460adc2fe40258c82017c0228a03002614fc50c89b50b8a24ec13d8007022a276420c80670f21004e13d8a0b002601b40ab40138026282c03589b500be0114320893b13ee09ec00380b51426199c3998025103e028a05ac93b0dc62b6c4aa803713ee09ec00384f109ea286450185c503de230430e821901722a14428884f0ffe05d442b866f0ce202d4340800b13b207ec0fc80ca8173280c30e893b0dc62b6c4aa803713ee09ec00384f109ea171446080b9050e214442787ff02ea215c3378671016a1a0400589d903f60774065c11104a60fa205cc0cb103e18744fb827b000e13d427685c51276129446084c7017220f45748aa910ae30c4340834303ee07ec0ee867d07822764088816713120c2c09c8566819729c405cc2af0869004e505806b143226d402f8045140601b41778a130432071443b80b914e2214c143864100261b8c56d8a030b8a15ac16b82d08173282c03586e313ee26d402f893b094a07bc13d8007103e20c43c68adb074e19bc33884df016a04544ec853b116604b44c48c910acd02d63388c2300c616742bc40a38c7a1d6c3ac830b00c6026e4c4808b91662762036c667074e1e32012c3b312aa00dc50c8a030b8a27dc25281ef0faa20041d08369004a05e403682d704a22682036c95512de0b4414481a280d728644da805f008a280c2e289f7127612940f7827b067622944e488d7119e204c538880103fa30c450983b312a9017e50c89b513ee09ec46d89a117fa0ae419d88a51392125c02f8a0b01c2280c46b881314e207f45098667074d017e13d800711b626845fe89c9082626d44fb8497114a0cec15c81ef1432163c00e8c290e2e04544ec83e3067e1c0440f881d1406121407e8187105e022c1d8853b010201dc2a7812d00be0fec44e806a808b1e3421a89f7136a24ec252808d12aa00dc50c85d103de09ec003822b008a282c2dd89d9010a284c0368c23159a0f841508343131230c458786e880db0bbc4aa8289045627dc13d8007067622944e484130d1e025c228881700da0c2c15087c5025a036c19380b103a60834134408d811a216c1b7878c811b09ec003808d1392104c4da89f7092e229442d89a1022a028c1f1881b156e1e2450c84150e861372046c85b0be21b840c9808d052e1e32046c27b000e064c4ec8419022a27dc4da85f101de24ec252885b00aa0f8c505881b10462074380820710421f143d087cf06da103c4c484d1050225bc10880bb06d6023417c81e1013603745d48753015619241778a1301ca003c1cd801307ce0412051c5f10dc20a5c07e40998dc621bc2a685d706010246048809908c5026e17c8b1081271cdc3ae82610eb1021e39b82e681071cfc28682db06120d9a026c62f009a21c2030c51f054208e439c80d104c6099426981f2809b1acc35d830d061e002c2ee8615094e2e941888325067100be35a86c108b1006e2ef865d03ca0752003c04d0952277402389e901f61194003824513c5001e1708961000e2524030802f13be011c4f484650036150419188351526028c12583a700e2278432486f312f5018604d846480a71774216401b805e001c04189e508ca25244ef85b713c2011c4f4824b0989001e0238007114a014a003c00710b224b2003c9dd000e10544f284a9085e0bb44f440078dc6001c44180b8800f00bc0dc896113be21344d4806113c216d429f89dd094a035c371805309da22b44bd8703016a279400d89cd02fe20d43df87fb02ca0f642ca8343068e001c045808d012611742618101027a135a003c2730a6e001a030c9dd0dc62b6c043401b8cfa006c239405393ba018402940b989520132030c0611376) (ReplayFast.packedGroup 6 0x10dc002801d0bc609ec003841313da27bc29f812100761cfc1d285fb129616bc4f98627149e258c029897d0e0604fa00ec03b13e627b43138005149e1b5421b873f003a09ec4f783a5000e048429f85b10826016c4be870300ba08bc4b1813f0086252c54183dd125e1eec5a6405d80760eba02dc03b086e048402986e500b9014e01d89f30c4e001452786d512c6014c5b284b112c608f4408894b0fae08c4076806280a700ec4f98005149e1b5439f89cf00861eec49784bb01a9010e313879c803b00ec4f989ed0c4e001452786d5086e09ec090801d169a12ec49782e112c61e743dd401d80761cfc3c1803b13e600743bf82591329007621b827b0242010c4e78007082600ec4f98005149e25f400e8053015a0ef4577806c80a7020c0028839150602fa00ec3b30039010e2c580048077001401d8887000a00ec25885f5149e1b5437080f1027627b413d89ef0a7e001c2098043125e014c16c897c80a7001401d80530bea12c439f80df0e35014e35984b106f21a3401a8063108d010e2fa84b1027627bc37089ed01e21d444ca804312fa0a9c38d40438a7e293c38180650ed6252a01dc0050bea293c21b89cf0106104401d827b13de0484380804313f2014c37286e101e227b429f805b09761d44541871b132a252c153806512f9016e21b841108d601544be4053808627e421b803b04f6048404180050bea293c36a87130e6a1c54240805304da265402a892f139e27bc380843704f6001c20888b112fa02fc05d87ef082a206c411894b08822adc41087a103ce069c11b84c90996095417e808f012a0cac10a84a101ed014e208805a8087014c21b827b0242104404180050bea010c091805b845e08e402f4053939e00ec4f78701086e09ec09086e501e2014c21b84110106273c497848908d61eec4be880d162e30d43b480b116122652029c00500871cfc02140458cba0cb4389403b886e09ec0908411010600142fa8a4f007601144fc865d065a2bdc61c80530752006c037841500bd014e2fa865d065a30e420e86150be617545da875b0a7a156417c825d03e20e443b78196808b048c01dc43704f604842088083000a17d43a8822f08d625f4150826708c90016232803b00ea27b40028045135610dc042865900a601ca01dc43700ea14544f68005008a26ac36a89f30b8a189c13d81210eca27e401d808501e218fc03985c90766204c285894a8077001402289f304f61d944fc8733069a020421b812100ea27b431389ab0b8a145403482b918521c5431f89cf010601cc2f2814f013a199c2aa897d1036166c3828c6f00b60da401d407d8dc230da002c069008a000400289cf086e18fc36a873f0a2a01f43ec883d1586096a039c43704f627bc090807280fb11944f68005139e10dc31f89f1008a01a415c89ab0daa09ec0038121026e072c4f785af0cba1072002c069008a01f461486b3000a119203ec075051e293c36a84370fb229c443f827b02421d0203ac06900020112034c04505d224bc04b843701660114232827b000e02f440b87e500ce01a44be4067874e0a84349830315c60fec1c74045886e1cfc4ca82e112c601b44f98045125e02cc5328367050a1b5421b827b000e04842098c9f04221cdc25b804f8f860c4c1788070808b0b8403689f312c626544d586d5086e1c7c13d800708260dbc4e7804f0dc217a4022874308f62fbc4f78067129625f41b98823042202943d0838113e1013e21b82e100da27cc38f836f04f604844d589ed00e627bc2ee865d065a2fbc17989ed12c626544a58283135625f4108811b189215044f789f10bba1ccc035404580da27cc39f804f06ce1b8402280c6809f1b8403689f3086e1c7c02284bf009d01ce4e78083115d01b63bf899480cf020c43c40018f4a26ac15c80d7149e22c436a84370dc209ec6148715000e0484070863f0212273c04185af0bd227bc5bc870106e61214060881b103e11144108187068a0d2c265820f028601cc081800080c31b842f78467047208bc041805f88d625f202ec239075d0146023801280871d441054029842200a40c8401385b6004c1b3401d84f6155433387330b4e16941bf837b11ba07ac449401380a2004c4fb827b000e09dc0218955150620fc426893b12de22944e4825f101a2c5c02e86b50d6e007419983ad01350176028804312aa20fc4b78013109a27244fb827b114a001c13b8a831276097c40b87c50936025c38a80a90e7209b415b84d080870144009805d1312010c00e8713047212c432080558e6e01c4049404380a201744c48043033a004c13d8a410b16229415984dd156e20b402a82390542109c18586b30d7219bc0fa889d04c9015613d80130b1604545208837114a01544fb405d833a0144009805d1416017c61c812b065a0ae4439405f8026162c4ec827b022a290441b89c9114a01444fb8007127622cc14a881d12de20bc11780558c8201541ff801a80bb09ec003805104ee004c4fb88c10b1e1c0c0c1801d0e261c5424084b1096a12ec136811513b20cec45289c912760a5445980bb12de206c411881d051a08bc55b88210f4220bc4d0805501e610ec64a84c903ce095429d8075022e0cac17d821507be12ba028c01313ee09ec00385e30bde17ec2fa8a0b003a280c4aa8a1900a2262402e8a130dd2210c4248ae91016))) (q (q (ReplayFast.packedGroup 6 0x7c010898b12fa007425b877d130a0914190402186e2014200fc01d003e008c01c802112ea17bc25a835d06a6144a010c047131225f413d897b09e623242b0801d086e00944c08023127e008400f8923113e00dc2e084a5005217a438a8c2304da25e436683d107b60dcc251881b103e208440084c904a6319401685c1006e0dcc25284a3103e20041d0825310461f140c3854703a2078c0be83c5026614e406e40298d422622012c97d006a261402385dd131200043b3802912ee262c190865d004900d625b8131115500a62aa897d096e1d9c24f898a804b011c4c4800112ee25f42ee802300420b8457b854d1482302c1da84ad0856073c2f084b70ece01344c5402392fa011c4c48021096e1fb401240218e0e1b8c057800112ed007e00e8bfd096d00764bb8001091d006e39f8050802f0c7c3cc400f8002263c0078353075d003e38f8001131e003c25680691322020c25c898d075e1b8c4cc89950dae08ac13d80070e46106425180171036265c2f487150e6e01544b982bd042202ac08f899a801f26341d78001131e26644ca800f12821c7c13d8229000e265c39181630036055441a8b1709460dbc4c8401b8dc61c5c1368229132e26643998b1b0cb214343ad82f9002e108c1c1802912e5005e4cc827b000e264420c83730916140402d8972801f00044c786e3035a0eba004c73b0392114a000c2e100010016161861280031194002836f001206ec000400980121b84002801d0036119413d80070826000436a800f18520214010811d0d1e2b0c3be814c801f0014232836f075d0026010801f003609ec0038001006a00ec00483550e46104c27c877d130a26c4108800e8013002400280210e7e12c41ee8640801300ec002801f0042006c232827b000e1c8c20986d5001225fc33a894d13fe008c4fe873306fa005c2044009803609ec0038413000213e43be89850012254402189368077008400e815a806b00740ad801b00021c0c012c77d13090086232836f0009007e002846500021df4203400f892e044a002c0010efa007c002801b003a1b3413d80070e46104c00084f90daa002402f800f12f227444af8493132208443d68751101a063c4d3400f80be0014004801f00360074366808308ca09ec00387230826000427c86d5090600940108035094622bc40d8675132e003c1228198806b1c8c20984f90daa26044fd899904220d3c28e82450fa100863668021135e1d444cc4021890609ec003841308962a0c3a88941132e25cc451827100410096078896712ca1cd4457895a803f001400086e1003e018400485e9087a1e044c8401f800a000400f877d003a1b8400485e9087a0afa00fc01f0002120c370800500360074366808304f6001c27c86d5004a0dcc222878106861df43a180090bd2148c21e899b00a60f5c4a0402580021b8403080090e6a17a421e8348803f00140008329057201f401a400580360074366808304f6001c3918413000213e436a843709120014012895712ce226c4af87810fde02ec0e6881b10462adc41087a1087e10ec264808f06560f4c01d856110b624f412b827d0306007c10a8254807709ec003800109f21c8c0418413000a006c012895712be1fbc40d882109921b5421b8489156e10ec1e9843f012a023c5748781039a226c00e896701e21b3439f84e512ca0b4c3be82150c9600fc3f6822d1279009613d8007000a0004347880d162e020c21b801b0049001600d801d0d9a020c13d80070e46104c00086d5086e248c499892104220014498853f05a6206c012c78105b61c62002c00510b6106a002c921112a24ac00e89330036248c21b84890d9a020c232827b000e1c8c209800109f21b5439f891f091a008449880250a8e24d400284bf045200ea012c27b000e104c4918933112a248448f848d004224c40c1821101d20b4c35887b70f5a054c28e87e9103620a440683730096059c26481b709f600141e9801f02b224d40a281bf037a0f02010c21101d214fc280816305a61eac35887ad0a3a0ddc3e9881b108629c43f2880d06a2059c10984fb0041007600d800109f20094020808305c200741708025086e0104041801b08ca1cfc030824b0c9501060648464804b0004232804500b2119421b805d00c2002432e85dd004a0bc4179842d0ebe1aec0f48041081501863be800080bb016423280010d660bc401a405980b21194000805d0bba00d202ec6b500f2021a022c5e30976011401a405988ca021c1798c3908ca1d5402c85dd008a2e9425982b900d5016600080358efa002200dc4650626119402e801b006a2ea402c82a70eae0d040308bef0b3e19fa01ac05d00360a9c23280650cde00d4110819480cb170c232401b80ba119400d8065078e018a032c46500ba006c2e1866f0ce2033401a800b14fe168c137823b053e11fa00dc05d08ca10dc032873f0c8219742ee8045065a12fc39c82cd0035019618582a100ca018425f85e30e2901a624a899080cb0c2c15087c700c3211c35983a3072d0176000805f00ba1194033877d1339017e3c0800080bb119402dc73700e21a4a029c78112e5010e13e8163018500ee3be864a803b1e040e6400584f617bc37087330291000601d801d0e7e00140008640800b09ec0038413086e048400e803b13e60014030806c803b007416b805c803b) (ReplayFast.packedGroup 5 0x456380470026000431580058dc60464002800b0202109400882e10012020423240098866041c004400b8dc61cec3f5800b001a03e407f8015008e141a00ac6e30e761fac005800d08c201ec00c845d005e12d41b0400d80161b8c39d82c911d5002e371873b0fd6002c0028025001a23ac10d80150c0e18140ed868901b2007c1ad841705b6191c0bb810b026a196c342868308b2066c38a81b310b9007e371803108b90056371873b000a002c00688eb003e008c00a845d023200aa00ac015082d00ae13d850680471b8c39d80050016003413d801f11d6086c52284b902320f2c2ad873b0c2e2a341988454803f042c37180050016003400f83310b9d007e371873b000a002c00688eb0ab629f2006c73b001a182c23040158d86003419886088017002c16386e3000a09d400581c302021cec10f8bf3006a005422a801f114d005602386e3000a09d439d88eb002a0404011808900ae00ac1d38464804712b4371800504ea1cec01288eb006a008c06981290ec2119201ac1c700150056165800b800a09d4371873b00160054361828b0019005639d88eb01fe1032005c00504ea1b8c39d800b002a23ac03d82d4802b0054005800504ea0404371873b0d86086c0068619066200c622a84b90216291200ac00b000a043c20b81db04ea1cec30882e1008e0b6c361855b00f600aa005c015021e002a00ac00504ea0404371873b08b2117425a845702c1002e002827502021b8c39d84170016118421c86350522141c22e400b800a1cec20b82750202153c17285070dc600bc22e84b502c10016162873b04f600140e4845305b6001406c873b0392157400a82e104f61f041b387770cd610a458d807700910016371873b000a0b04475400584f600140058047002607041e783f30611002e02384ad0202001413d81c1062a018c0c58478800b001401a873b081200140ae8317006a003416d810105c2009416186130f821a24050802301a60222002c0350dc6040423082db004a00c40e080370016049c16780a101c6001201bc1ed01b2184a01ac2db004a00d418b81ae806b03d462f402d8e12004a014c10f05ed00263e08008804b011c2328737009e019c320402382021b8c25c809e8037006c0098001158e18aa008c433024a041c008401f82020d5c00f4007800e0b6c02384ab13d100862ec854d00421bb41ae8b4118fa11d4447402186ba17642a68c7d004602dc01086ed06ba17642a687fd096a1012010c1410dda0d740ec85d91682008411a854d18fa18ec5208a570b41008e376835d0bb211d45a040218dde0d74080816b1681007e08084590142105a00ec0471312)) (q (ReplayFast.packedGroup 4 0xb6c00080070012003c0284001801a011c009800101e20024012800b0d9a001400e80110fda0b5c4b4896712ba24f42a3835317fa000c35783988023001c218400d800e10c4023800d05ae0a4a006c00b0012001439b830506bd001e18f800d000e19041718520800f003418f827b000e0024012800b0d9a0074023801300021e0431582bf139e258c1a98419082a00f44d5894b04ae24ba006c31f04f6001c004802500161b34002801d042200340238017002600043c086d70c56273c4f88353083226ac08f8373014e206c4a58a7910b2106a006c31f0f15002e00582db0f15002e1b7846480130024002800b05520142005c0090c360b84006801b0dc6153401085d7084216141ad847503ae05cc16d8047006600a423940098012002c39887370059002e00585d700361b8c170800d013215340108423004e0314215400b80160026232824b0011002e13d800b019211b2005c00d0036290459e800505c20bbc012801d000e005416e801300221df40054011802225aa00ac0070a42004400a800a8023283c4eb888513fe00444a8401584221e2403f85751282264438283b8802310642a0813e801b006c3718adb008e1e2c004836680170ef44e740098e6e177432e88710362085c16681d5083a1a441fb81ab0b55001600280470026) (ReplayFast.packedGroup 0 0x2382db09c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2188760 : (runProg 6 (evenMask 217) (s2188760,get4 s2188760 0) p2188760).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  intro h64 h93 h94 h102 h112 h123
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u29 := (R u93 Z1428 93)
  have u30 := (R u94 Z1481 94)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2188760 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3656,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1196,Z4150,Z1196,Z1196⟩,Z2016,Z2721⟩,⟨⟨(R u65 Z405 65),Z3880,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1385,Z2223,Z2882⟩,⟨⟨(R Z628 u69 69),Z3992,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1558 u29 29),Z2365,(R u57 Z3013 57)⟩,⟨⟨Z905,Z4071,Z905,Z905⟩,Z1780,Z2583,(R u64 Z3280 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3722,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u121 (R u93 Z1255 93) 121),Z4167,(R u121 (R u93 Z1255 93) 121),(R u121 (R u93 Z1255 93) 121)⟩,(R u57 Z2083 57),Z2758⟩,⟨⟨Z454,Z3910,Z454,Z454⟩,Z1408,Z2239,(R u57 Z2921 57)⟩,⟨⟨(R u71 Z721 71),Z4016,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1595,Z2422,(R u57 Z3110 57)⟩,⟨⟨Z973,Z4100,Z973,Z973⟩,Z1824,Z2632,Z3337⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3784,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u94 Z1301 94),Z2141,(R Z2802 u102 102)⟩,⟨⟨Z495,Z3935,Z495,Z495⟩,(R u94 (R u93 Z1455 93) 94),(R Z2272 u112 112),(R u121 Z2942 121)⟩,⟨⟨(R u1 Z800 1),Z4035,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1687,(R u57 Z2493 57),(R Z3183 u30 30)⟩,⟨⟨(R u93 Z1035 93),Z4117,(R u93 Z1035 93),(R u93 Z1035 93)⟩,Z1860,Z2657,Z3433⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3837,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1365,Z2170,Z2839⟩,⟨⟨Z561,(R Z3964 u112 112),Z561,Z561⟩,(R u94 (R u93 Z1513 93) 94),Z2323,(R u121 Z2974 121)⟩,⟨⟨Z858,Z4054,Z858,Z858⟩,(R Z1742 u102 102),Z2541,(R Z3263 u123 123)⟩,⟨⟨(R u7 Z1127 7),Z4134,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u7 Z1973 7),Z2680,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3670,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1207,Z4155,Z1207,Z1207⟩,Z2043,Z2738⟩,⟨⟨Z417,Z3896,Z417,Z417⟩,Z1389,Z2227,(R Z2906 u128 128)⟩,⟨⟨(R u94 (R u70 Z673 70) 94),(R Z3999 u112 112),(R u94 (R u70 Z673 70) 94),(R u94 (R u70 Z673 70) 94)⟩,Z1566,(R Z2380 u102 102),Z3076⟩,⟨⟨Z928,Z4075,Z928,Z928⟩,Z1794,Z2591,(R u64 Z3284 64)⟩⟩,⟨⟨⟨Z88,Z3737,Z88,Z88⟩,(R u121 (R u93 Z1261 93) 121),(R u121 Z2100 121),Z2765⟩,⟨⟨Z468,Z3918,Z468,Z468⟩,Z1412,Z2243,(R u57 Z2925 57)⟩,⟨⟨(R u71 Z730 71),Z4021,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1640,(R Z2430 u112 112),(R u57 Z3122 57)⟩,⟨⟨Z979,Z4104,Z979,Z979⟩,Z1830,(R Z2644 u123 123),Z3373⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3791,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1322,Z2152,Z2806⟩,⟨⟨Z510,Z3942,Z510,Z510⟩,(R u94 (R u93 Z1460 93) 94),Z2297,Z2946⟩,⟨⟨(R u65 Z824 65),Z4039,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1701,(R u57 Z2502 57),(R u94 Z3203 94)⟩,⟨⟨(R u93 Z1048 93),Z4121,(R u93 Z1048 93),(R u93 Z1048 93)⟩,(R Z1875 u5 5),Z2661,Z3446⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3854,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1373 u123 123),Z2194,Z2844⟩,⟨⟨Z574,Z3971,Z574,Z574⟩,(R u94 Z1518 94),Z2327,(R u121 Z2978 121)⟩,⟨⟨Z875,Z4058,Z875,Z875⟩,Z1746,Z2562,(R u64 Z3268 64)⟩,⟨⟨(R u71 Z1146 71),Z4138,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u71 Z1988 71),Z2684,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3710,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1220 57),Z4159,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u57 Z2067 57),Z2748⟩,⟨⟨Z431,Z3901,Z431,Z431⟩,Z1394,Z2231,(R Z2910 u128 128)⟩,⟨⟨Z686,Z4006,Z686,Z686⟩,(R u93 Z1571 93),Z2387,Z3098⟩,⟨⟨Z937,Z4092,Z937,Z937⟩,Z1799,Z2615,Z3320⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3761,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1291 u30 30),(R u121 Z2107 121),Z2780⟩,⟨⟨Z474,(R Z3923 u112 112),Z474,Z474⟩,Z1416,Z2257,(R u57 Z2929 57)⟩,⟨⟨Z751,Z4025,Z751,Z751⟩,(R u65 Z1673 65),(R u64 Z2443 64),(R u121 (R u93 Z3138 93) 121)⟩,⟨⟨Z998,Z4109,Z998,Z998⟩,Z1839,Z2648,Z3384⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3805,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1344,Z2160,Z2817⟩,⟨⟨Z522,Z3950,Z522,Z522⟩,(R u93 Z1468 93),Z2303,(R u57 Z2950 57)⟩,⟨⟨(R u65 Z832 65),Z4044,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1710,(R u121 Z2522 121),Z3237⟩,⟨⟨(R u94 (R u70 Z1091 70) 94),Z4125,(R u94 (R u70 Z1091 70) 94),(R u94 (R u70 Z1091 70) 94)⟩,(R (R Z1901 u69 69) u102 102),Z2666,Z3508⟩⟩,⟨⟨⟨Z368,Z3862,Z368,Z368⟩,Z1377,Z2201,Z2850⟩,⟨⟨Z578,Z3976,Z578,Z578⟩,(R u94 Z1523 94),Z2331,(R u121 Z2982 121)⟩,⟨⟨Z889,Z4062,Z889,Z889⟩,Z1752,Z2566,(R u64 Z3272 64)⟩,⟨⟨(R u71 Z1153 71),(R Z4142 u112 112),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u71 Z1997 71),Z2688,Z3611⟩⟩⟩,⟨⟨⟨⟨Z35,Z3716,Z35,Z35⟩,⟨(R u121 Z1246 121),Z4163,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u57 Z2076 57),Z2752⟩,⟨⟨Z440,Z3906,Z440,Z440⟩,Z1404,Z2235,(R u57 Z2917 57)⟩,⟨⟨(R u7 Z701 7),Z4011,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1578,Z2394,(R Z3102 u123 123)⟩,⟨⟨Z947,Z4096,Z947,Z947⟩,Z1815,Z2619,Z3328⟩⟩,⟨⟨⟨Z188,Z3778,Z188,Z188⟩,(R Z1295 u30 30),Z2126,Z2788⟩,⟨⟨Z481,Z3930,Z481,Z481⟩,Z1420,Z2265,(R u121 Z2934 121)⟩,⟨⟨(R Z787 u112 112),Z4029,(R Z787 u112 112),(R Z787 u112 112)⟩,(R u65 Z1681 65),(R u64 Z2455 64),(R u121 Z3148 121)⟩,⟨⟨Z1003,Z4113,Z1003,Z1003⟩,Z1849,Z2653,Z3412⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3828,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1349,Z2166,Z2834⟩,⟨⟨Z550,Z3958,Z550,Z550⟩,(R u94 (R u93 Z1509 93) 94),Z2307,(R u57 Z2954 57)⟩,⟨⟨Z847,Z4050,Z847,Z847⟩,Z1722,(R u121 Z2529 121),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u70 Z1102 70),Z4130,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u6 Z1923 6),Z2676,Z3515⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3873,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1381,(R Z2217 u123 123),Z2858⟩,⟨⟨(R u93 Z612 93),Z3984,(R u93 Z612 93),(R u93 Z612 93)⟩,Z1534,Z2341,(R u57 Z3003 57)⟩,⟨⟨Z898,Z4067,Z898,Z898⟩,Z1774,Z2571,(R u64 Z3276 64)⟩,⟨⟨Z1170,(R Z4146 u112 112),Z1170,Z1170⟩,(R u71 Z2003 71),Z2692,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3658,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1198,Z4151,Z1198,Z1198⟩,Z2017,Z2722⟩,⟨⟨(R u65 Z408 65),Z3881,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1386,Z2224,Z2886⟩,⟨⟨(R u6 Z638 6),Z3994,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u93 Z1561 93),Z2374,(R u57 Z3014 57)⟩,⟨⟨Z907,Z4072,Z907,Z907⟩,Z1784,Z2588,(R u64 Z3281 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3724,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u121 Z1257 121),(R u121 Z2093 121),Z2759⟩,⟨⟨Z457,Z3913,Z457,Z457⟩,Z1409,Z2240,(R u57 Z2922 57)⟩,⟨⟨(R u71 Z726 71),Z4017,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u94 Z1614 94),Z2424,(R u57 Z3111 57)⟩,⟨⟨Z975,Z4101,Z975,Z975⟩,Z1825,Z2639,Z3339⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3786,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u94 Z1306 94),Z2143,(R Z2803 u102 102)⟩,⟨⟨Z496,Z3936,Z496,Z496⟩,(R u94 (R u93 Z1456 93) 94),(R Z2275 u112 112),(R u121 Z2943 121)⟩,⟨⟨(R u1 Z806 1),Z4036,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1693,(R u57 Z2496 57),(R u94 Z3194 94)⟩,⟨⟨(R u93 Z1039 93),Z4118,(R u93 Z1039 93),(R u93 Z1039 93)⟩,Z1866,Z2658,Z3437⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3839,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1370 u123 123),Z2179,Z2840⟩,⟨⟨Z563,Z3966,Z563,Z563⟩,(R u94 (R u93 Z1514 93) 94),Z2324,(R u121 Z2975 121)⟩,⟨⟨Z860,(R Z4055 u112 112),Z860,Z860⟩,Z1743,Z2557,(R u64 Z3265 64)⟩,⟨⟨(R u7 Z1129 7),Z4135,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u7 Z1977 7),Z2681,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3683,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1210,Z4156,Z1210,Z1210⟩,(R (R Z2059 u102 102) u112 112),Z2739⟩,⟨⟨Z421,Z3897,Z421,Z421⟩,Z1390,Z2228,(R Z2907 u128 128)⟩,⟨⟨(R u94 (R u70 Z676 70) 94),(R Z4000 u112 112),(R u94 (R u70 Z676 70) 94),(R u94 (R u70 Z676 70) 94)⟩,Z1567,(R (R Z2381 u102 102) u112 112),Z3092⟩,⟨⟨Z929,Z4076,Z929,Z929⟩,Z1795,Z2592,Z3317⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3756,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1269,(R u121 Z2102 121),Z2766⟩,⟨⟨Z469,Z3920,Z469,Z469⟩,Z1413,Z2251,(R u57 Z2926 57)⟩,⟨⟨(R u71 Z732 71),Z4022,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u1 Z1647 1),(R Z2432 u112 112),(R u121 Z3132 121)⟩,⟨⟨Z982,(R Z4105 u112 112),Z982,Z982⟩,Z1833,(R Z2645 u123 123),Z3375⟩⟩,⟨⟨⟨(R (R u70 (R Z280 u69 69) 70) u102 102),Z3792,(R (R u70 (R Z280 u69 69) 70) u102 102),(R (R u70 (R Z280 u69 69) 70) u102 102)⟩,Z1328,Z2154,Z2807⟩,⟨⟨Z516,Z3944,Z516,Z516⟩,(R u94 (R u93 Z1462 93) 94),Z2299,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z826 65),(R Z4040 u112 112),(R u65 Z826 65),(R u65 Z826 65)⟩,Z1704,(R u57 Z2503 57),(R u94 Z3204 94)⟩,⟨⟨(R Z1053 u69 69),Z4122,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1892,Z2662,Z3469⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3858,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1374 u123 123),Z2195,Z2846⟩,⟨⟨Z575,Z3972,Z575,Z575⟩,(R u94 Z1519 94),Z2328,(R u121 Z2979 121)⟩,⟨⟨Z880,Z4059,Z880,Z880⟩,Z1748,Z2563,(R u64 Z3269 64)⟩,⟨⟨(R u71 Z1148 71),Z4139,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u71 Z1991 71),Z2685,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3712,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1226 57),Z4160,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u57 Z2070 57),Z2749⟩,⟨⟨Z433,Z3902,Z433,Z433⟩,Z1395,Z2232,(R Z2911 u128 128)⟩,⟨⟨(R u7 Z694 7),Z4007,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u93 Z1573 93),Z2388,(R (R Z3099 u123 123) u128 128)⟩,⟨⟨Z939,Z4093,Z939,Z939⟩,Z1800,Z2616,Z3321⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3763,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1292 u30 30),(R u121 Z2109 121),Z2781⟩,⟨⟨Z477,(R Z3924 u112 112),Z477,Z477⟩,Z1417,Z2259,(R u121 Z2931 121)⟩,⟨⟨Z758,Z4026,Z758,Z758⟩,(R u65 Z1675 65),Z2444,(R u121 Z3142 121)⟩,⟨⟨Z1000,Z4110,Z1000,Z1000⟩,Z1840,Z2649,Z3385⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3806,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1345,Z2161,Z2818⟩,⟨⟨Z525,Z3953,Z525,Z525⟩,(R u93 Z1471 93),Z2304,(R u57 Z2951 57)⟩,⟨⟨(R u65 Z837 65),Z4045,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1716,(R u121 Z2523 121),Z3251⟩,⟨⟨(R u94 (R u70 Z1097 70) 94),Z4126,(R u94 (R u70 Z1097 70) 94),(R u94 (R u70 Z1097 70) 94)⟩,(R u6 Z1912 6),Z2667,Z3509⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3863,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1378,Z2203,Z2855⟩,⟨⟨Z579,Z3978,Z579,Z579⟩,(R u94 Z1525 94),Z2332,(R u57 Z3000 57)⟩,⟨⟨Z892,Z4064,Z892,Z892⟩,Z1754,Z2567,(R u64 Z3273 64)⟩,⟨⟨(R u71 Z1155 71),(R Z4143 u112 112),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u71 Z1999 71),Z2689,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3718,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u121 (R u93 Z1249 93) 121),Z4164,(R u121 (R u93 Z1249 93) 121),(R u121 (R u93 Z1249 93) 121)⟩,(R u57 Z2078 57),Z2753⟩,⟨⟨Z442,Z3907,Z442,Z442⟩,Z1405,Z2236,(R u57 Z2918 57)⟩,⟨⟨(R u7 Z703 7),Z4012,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1579,Z2395,(R (R Z3103 u123 123) u128 128)⟩,⟨⟨Z950,Z4097,Z950,Z950⟩,Z1818,Z2623,Z3331⟩⟩,⟨⟨⟨Z189,Z3780,Z189,Z189⟩,(R u94 Z1296 94),Z2138,Z2790⟩,⟨⟨Z484,Z3931,Z484,Z484⟩,Z1421,Z2269,(R u121 Z2939 121)⟩,⟨⟨(R Z789 u112 112),Z4030,(R Z789 u112 112),(R Z789 u112 112)⟩,(R u65 Z1682 65),Z2457,(R u121 (R u93 Z3149 93) 121)⟩,⟨⟨Z1004,Z4114,Z1004,Z1004⟩,Z1850,Z2654,Z3425⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3830,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1350,Z2167,Z2836⟩,⟨⟨Z551,Z3960,Z551,Z551⟩,(R u94 (R u93 Z1510 93) 94),Z2309,(R u57 Z2955 57)⟩,⟨⟨Z849,Z4051,Z849,Z849⟩,Z1727,(R u121 Z2531 121),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u94 (R u70 Z1103 70) 94),Z4131,(R u94 (R u70 Z1103 70) 94),(R u94 (R u70 Z1103 70) 94)⟩,(R u6 Z1925 6),Z2677,Z3563⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3875,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1382,(R Z2219 u123 123),Z2859⟩,⟨⟨(R u93 Z616 93),Z3986,(R u93 Z616 93),(R u93 Z616 93)⟩,Z1539,Z2342,(R u57 Z3010 57)⟩,⟨⟨Z900,Z4068,Z900,Z900⟩,Z1775,Z2573,(R u64 Z3277 64)⟩,⟨⟨Z1176,Z4147,Z1176,Z1176⟩,(R u71 Z2004 71),Z2693,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3661,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1202,Z4153,Z1202,Z1202⟩,Z2022,Z2729⟩,⟨⟨(R u65 Z409 65),Z3883,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1387,Z2225,Z2889⟩,⟨⟨(R u6 Z642 6),Z3996,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u93 Z1564 93),(R (R Z2377 u102 102) u112 112),(R u57 Z3015 57)⟩,⟨⟨Z913,Z4073,Z913,Z913⟩,Z1786,Z2589,(R u64 Z3282 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3733,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u121 Z1258 121),(R u121 Z2096 121),Z2760⟩,⟨⟨Z463,Z3914,Z463,Z463⟩,Z1410,Z2241,(R u57 Z2923 57)⟩,⟨⟨(R u71 Z727 71),Z4019,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1618,Z2425,(R u57 Z3116 57)⟩,⟨⟨Z976,Z4102,Z976,Z976⟩,Z1827,(R Z2641 u123 123),Z3341⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3787,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u94 Z1307 94),Z2144,(R Z2804 u102 102)⟩,⟨⟨Z503,Z3938,Z503,Z503⟩,(R u94 (R u93 Z1457 93) 94),Z2276,(R u121 Z2944 121)⟩,⟨⟨Z814,Z4037,Z814,Z814⟩,Z1695,(R u57 Z2497 57),Z3201⟩,⟨⟨(R u93 Z1041 93),Z4119,(R u93 Z1041 93),(R u93 Z1041 93)⟩,Z1869,Z2659,Z3439⟩⟩,⟨⟨⟨Z315,Z3840,Z315,Z315⟩,(R Z1371 u123 123),Z2191,Z2841⟩,⟨⟨Z569,Z3968,Z569,Z569⟩,(R u94 (R u93 Z1516 93) 94),Z2325,(R u121 Z2976 121)⟩,⟨⟨Z863,Z4056,Z863,Z863⟩,(R Z1744 u102 102),Z2560,(R u64 Z3266 64)⟩,⟨⟨(R u71 Z1142 71),Z4136,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u7 Z1978 7),Z2682,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3707,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1212,Z4157,Z1212,Z1212⟩,(R (R Z2061 u102 102) u112 112),Z2745⟩,⟨⟨Z424,Z3898,Z424,Z424⟩,Z1391,Z2229,Z2908⟩,⟨⟨(R u70 Z677 70),Z4002,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1569,Z2382,Z3093⟩,⟨⟨Z933,Z4090,Z933,Z933⟩,Z1797,Z2593,Z3318⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3759,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1289,(R u121 Z2104 121),Z2770⟩,⟨⟨Z472,Z3921,Z472,Z472⟩,Z1414,Z2252,(R u57 Z2927 57)⟩,⟨⟨Z739,Z4023,Z739,Z739⟩,(R u1 Z1649 1),(R Z2433 u112 112),(R u121 Z3136 121)⟩,⟨⟨Z986,Z4106,Z986,Z986⟩,Z1834,(R Z2646 u123 123),Z3376⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3801,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1334,Z2156,Z2808⟩,⟨⟨Z519,Z3946,Z519,Z519⟩,(R u93 Z1465 93),Z2301,(R u57 Z2948 57)⟩,⟨⟨(R u65 Z828 65),Z4041,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1705,(R u121 Z2516 121),(R Z3205 u128 128)⟩,⟨⟨(R u6 Z1073 6),Z4123,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1895,Z2663,Z3486⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3859,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1375,Z2196,Z2847⟩,⟨⟨Z576,Z3974,Z576,Z576⟩,(R u94 Z1520 94),Z2329,(R u121 Z2980 121)⟩,⟨⟨Z884,Z4060,Z884,Z884⟩,Z1749,Z2564,(R u64 Z3270 64)⟩,⟨⟨(R u71 Z1150 71),(R Z4140 u112 112),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u71 Z1993 71),Z2686,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3713,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1231 57),Z4161,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u57 Z2072 57),Z2750⟩,⟨⟨Z434,Z3903,Z434,Z434⟩,Z1402,Z2233,(R u57 Z2914 57)⟩,⟨⟨(R u7 Z697 7),Z4008,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u93 Z1575 93),Z2389,(R (R Z3100 u123 123) u128 128)⟩,⟨⟨Z942,(R Z4094 u112 112),Z942,Z942⟩,Z1803,Z2617,Z3323⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3775,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1293,Z2112,Z2783⟩,⟨⟨Z478,Z3926,Z478,Z478⟩,Z1418,Z2263,(R u121 Z2932 121)⟩,⟨⟨Z760,Z4027,Z760,Z760⟩,(R u65 Z1676 65),Z2450,(R u121 Z3143 121)⟩,⟨⟨Z1001,Z4111,Z1001,Z1001⟩,Z1847,Z2650,Z3386⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3823,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1346,Z2164,Z2819⟩,⟨⟨Z526,Z3954,Z526,Z526⟩,(R u93 Z1480 93),Z2305,(R u57 Z2952 57)⟩,⟨⟨Z840,Z4046,Z840,Z840⟩,Z1718,(R u121 Z2525 121),Z3253⟩,⟨⟨(R u70 Z1099 70),Z4127,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u6 Z1918 6),Z2674,Z3512⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3866,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1379,Z2209,Z2856⟩,⟨⟨Z580,Z3980,Z580,Z580⟩,(R u94 Z1526 94),Z2333,(R u57 Z3001 57)⟩,⟨⟨Z894,Z4065,Z894,Z894⟩,Z1760,Z2568,(R u64 Z3274 64)⟩,⟨⟨(R u71 Z1156 71),(R Z4144 u112 112),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u71 Z2000 71),Z2690,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3719,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u121 Z1251 121),Z4165,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u57 Z2080 57),Z2754⟩,⟨⟨Z450,Z3908,Z450,Z450⟩,Z1406,Z2237,(R u57 Z2919 57)⟩,⟨⟨(R u71 Z717 71),Z4014,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1585,Z2420,Z3105⟩,⟨⟨Z951,Z4098,Z951,Z951⟩,Z1820,Z2626,Z3333⟩⟩,⟨⟨⟨Z190,Z3782,Z190,Z190⟩,Z1297,Z2139,Z2794⟩,⟨⟨Z490,Z3932,Z490,Z490⟩,Z1422,(R Z2270 u112 112),(R u121 Z2940 121)⟩,⟨⟨Z792,Z4032,Z792,Z792⟩,(R u65 Z1684 65),Z2488,(R u121 (R u93 Z3150 93) 121)⟩,⟨⟨Z1011,(R Z4115 u112 112),Z1011,Z1011⟩,Z1851,Z2655,Z3427⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3833,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1353,Z2168,Z2837⟩,⟨⟨Z552,Z3962,Z552,Z552⟩,(R u94 (R u93 Z1511 93) 94),Z2313,(R u57 Z2956 57)⟩,⟨⟨Z854,Z4052,Z854,Z854⟩,Z1733,(R u121 Z2532 121),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u7 Z1113 7),(R Z4132 u112 112),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1958,Z2678,Z3564⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3876,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1383,(R Z2220 u123 123),(R u64 Z2861 64)⟩,⟨⟨(R u93 Z622 93),Z3989,(R u93 Z622 93),(R u93 Z622 93)⟩,Z1540,Z2361,(R u57 Z3011 57)⟩,⟨⟨Z902,(R Z4069 u112 112),Z902,Z902⟩,Z1777,Z2577,(R u64 Z3278 64)⟩,⟨⟨Z1181,Z4148,Z1181,Z1181⟩,Z2005,Z2696,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3665,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1204,Z4154,Z1204,Z1204⟩,Z2028,Z2730⟩,⟨⟨(R u65 Z412 65),Z3885,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1388,Z2226,Z2892⟩,⟨⟨(R u94 (R u70 Z667 70) 94),Z3998,(R u94 (R u70 Z667 70) 94),(R u94 (R u70 Z667 70) 94)⟩,Z1565,(R (R Z2379 u102 102) u112 112),Z3052⟩,⟨⟨Z916,Z4074,Z916,Z916⟩,Z1789,Z2590,(R u64 Z3283 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3735,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u121 (R u93 Z1260 93) 121),(R u121 Z2098 121),Z2764⟩,⟨⟨Z466,Z3916,Z466,Z466⟩,Z1411,Z2242,(R u57 Z2924 57)⟩,⟨⟨(R u71 Z729 71),Z4020,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1638 u128 128),Z2427,(R u57 Z3117 57)⟩,⟨⟨Z977,Z4103,Z977,Z977⟩,Z1828,(R Z2642 u123 123),Z3372⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3789,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1319,Z2145,(R Z2805 u102 102)⟩,⟨⟨Z506,Z3940,Z506,Z506⟩,(R u94 (R u93 Z1459 93) 94),Z2281,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨(R u65 Z821 65),Z4038,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1696,(R u57 Z2499 57),(R u94 Z3202 94)⟩,⟨⟨(R u93 Z1045 93),Z4120,(R u93 Z1045 93),(R u93 Z1045 93)⟩,(R Z1874 u5 5),Z2660,Z3443⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3841,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1372 u123 123),Z2193,Z2843⟩,⟨⟨Z571,Z3970,Z571,Z571⟩,(R u94 (R u93 Z1517 93) 94),Z2326,(R u121 Z2977 121)⟩,⟨⟨Z866,Z4057,Z866,Z866⟩,(R Z1745 u102 102),Z2561,(R u64 Z3267 64)⟩,⟨⟨(R u71 Z1144 71),Z4137,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1979,Z2683,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3708,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1216,Z4158,Z1216,Z1216⟩,Z2064,Z2747⟩,⟨⟨Z425,Z3900,Z425,Z425⟩,Z1392,Z2230,(R Z2909 u128 128)⟩,⟨⟨(R u94 (R u70 Z679 70) 94),Z4004,(R u94 (R u70 Z679 70) 94),(R u94 (R u70 Z679 70) 94)⟩,Z1570,Z2383,Z3094⟩,⟨⟨Z935,Z4091,Z935,Z935⟩,Z1798,Z2594,Z3319⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3760,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1290 u30 30),(R u121 Z2106 121),Z2771⟩,⟨⟨Z473,Z3922,Z473,Z473⟩,Z1415,Z2253,(R u57 Z2928 57)⟩,⟨⟨Z746,(R Z4024 u112 112),Z746,Z746⟩,(R u65 Z1670 65),Z2434,(R u121 Z3137 121)⟩,⟨⟨Z992,Z4107,Z992,Z992⟩,Z1837,Z2647,Z3382⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3803,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1336,Z2158,Z2811⟩,⟨⟨Z521,Z3948,Z521,Z521⟩,(R u93 Z1466 93),Z2302,(R u57 Z2949 57)⟩,⟨⟨(R u65 Z830 65),Z4043,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1707,(R u121 Z2519 121),Z3211⟩,⟨⟨(R u70 Z1089 70),(R Z4124 u112 112),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R (R Z1900 u69 69) u102 102),Z2665,Z3488⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3861,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1376,Z2197,Z2849⟩,⟨⟨Z577,Z3975,Z577,Z577⟩,(R u94 Z1522 94),Z2330,(R u121 Z2981 121)⟩,⟨⟨Z886,Z4061,Z886,Z886⟩,Z1751,Z2565,(R u64 Z3271 64)⟩,⟨⟨(R u71 Z1152 71),(R Z4141 u112 112),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u71 Z1994 71),Z2687,Z3579⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3715,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u57 Z1232 57),Z4162,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u57 Z2074 57),Z2751⟩,⟨⟨Z437,Z3904,Z437,Z437⟩,Z1403,Z2234,(R u57 Z2916 57)⟩,⟨⟨(R u7 Z700 7),Z4010,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u93 Z1576 93),Z2393,(R (R Z3101 u123 123) u128 128)⟩,⟨⟨Z945,Z4095,Z945,Z945⟩,Z1814,Z2618,Z3327⟩⟩,⟨⟨⟨Z161,Z3776,Z161,Z161⟩,(R Z1294 u30 30),Z2117,Z2784⟩,⟨⟨Z480,Z3928,Z480,Z480⟩,Z1419,Z2264,(R u121 Z2933 121)⟩,⟨⟨Z771,Z4028,Z771,Z771⟩,(R u65 Z1679 65),(R u64 Z2451 64),(R u121 (R u93 Z3144 93) 121)⟩,⟨⟨Z1002,Z4112,Z1002,Z1002⟩,Z1848,Z2651,Z3388⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3827,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1347,Z2165,Z2833⟩,⟨⟨Z527,Z3956,Z527,Z527⟩,(R u94 (R u93 Z1508 93) 94),Z2306,(R u57 Z2953 57)⟩,⟨⟨Z845,Z4048,Z845,Z845⟩,Z1721,(R u121 Z2528 121),Z3257⟩,⟨⟨(R u94 (R u70 Z1100 70) 94),Z4128,(R u94 (R u70 Z1100 70) 94),(R u94 (R u70 Z1100 70) 94)⟩,(R u6 Z1920 6),Z2675,Z3514⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3868,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1380,Z2214,Z2857⟩,⟨⟨(R (R Z601 u5 5) u29 29),Z3982,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,(R u94 Z1533 94),Z2335,(R u57 Z3002 57)⟩,⟨⟨Z896,Z4066,Z896,Z896⟩,Z1763,Z2570,(R u64 Z3275 64)⟩,⟨⟨Z1163,(R Z4145 u112 112),Z1163,Z1163⟩,(R u71 Z2002 71),Z2691,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3721,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u121 Z1252 121),Z4166,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u57 Z2081 57),Z2755⟩,⟨⟨Z451,Z3909,Z451,Z451⟩,Z1407,Z2238,(R u57 Z2920 57)⟩,⟨⟨(R u71 Z720 71),Z4015,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1587,Z2421,(R u57 Z3106 57)⟩,⟨⟨Z954,Z4099,Z954,Z954⟩,Z1823,Z2627,Z3335⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3783,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1298,Z2140,Z2797⟩,⟨⟨Z493,Z3934,Z493,Z493⟩,Z1424,(R Z2271 u112 112),(R u121 Z2941 121)⟩,⟨⟨(R u1 Z795 1),Z4033,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u65 Z1685 65),(R u57 Z2490 57),Z3158⟩,⟨⟨Z1017,Z4116,Z1017,Z1017⟩,Z1852,Z2656,Z3432⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3835,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1354,Z2169,Z2838⟩,⟨⟨Z553,(R Z3963 u112 112),Z553,Z553⟩,(R u94 (R u93 Z1512 93) 94),Z2317,(R u121 Z2973 121)⟩,⟨⟨Z856,Z4053,Z856,Z856⟩,(R Z1741 u102 102),Z2537,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u7 Z1120 7),Z4133,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u7 Z1962 7),Z2679,Z3566⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3877,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1384,(R Z2222 u123 123),Z2863⟩,⟨⟨(R u93 Z625 93),Z3990,(R u93 Z625 93),(R u93 Z625 93)⟩,Z1541,Z2362,(R u57 Z3012 57)⟩,⟨⟨Z903,Z4070,Z903,Z903⟩,Z1778,Z2581,(R u64 Z3279 64)⟩,⟨⟨Z1194,Z4149,Z1194,Z1194⟩,Z2011,Z2700,Z3654⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2188760 ok2188760)
