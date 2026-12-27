import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s1544199 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136905372803303) (lf 155653) (lf 155653)) (node (lf 2886000675) (lf 3309861) (lf 2886000675) (lf 2886000675)) (node (lf 136901614297269) (lf 105563317338136) (lf 136901614297269) (lf 136901614297269)) (lf 101553901350691461298487312)) (node (node (lf 1302673) (lf 69826572574827) (lf 1302673) (lf 1302673)) (node (lf 8486322024707295297670) (lf 3490121) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 106115557138589) (lf 123158187999296) (lf 106115557138589) (lf 106115557138589)) (lf 14564384969)) (node (node (lf 118209782161559) (lf 137454121795762) (lf 118209782161559) (lf 118209782161559)) (node (lf 7315365933) (lf 3375481) (lf 7315365933) (lf 7315365933)) (lf 1597507) (lf 52232909938719)) (node (node (lf 6241361947) (lf 16711950529) (lf 6241361947) (lf 6241361947)) (node (lf 12550824083) (lf 12080021511) (lf 12550824083) (lf 12550824083)) (lf 110514274869385) (lf 6778560549))) (node (node (node (lf 172037) (lf 9150666052579048063176) (lf 172037) (lf 172037)) (node (lf 29140078370853) (lf 3375405) (lf 29140078370853) (lf 29140078370853)) (node (lf 136901614182553) (lf 117659019165736) (lf 136901614182553) (lf 136901614182553)) (lf 14430134419)) (node (node (lf 1319057) (lf 132507192090855) (lf 1319057) (lf 1319057)) (node (lf 128104447402149) (lf 3391835) (lf 128104447402149) (lf 128104447402149)) (node (lf 69823350956063) (lf 119861129461846) (lf 69823350956063) (lf 69823350956063)) (lf 136904298930329)) (node (node (lf 48932092846103) (lf 2056411) (lf 48932092846103) (lf 48932092846103)) (node (lf 4228259887) (lf 3539327) (lf 4228259887) (lf 4228259887)) (lf 125907571876035) (lf 140202699612375)) (node (node (lf 14832607389) (lf 3514795) (lf 14832607389) (lf 14832607389)) (node (lf 846777897163571348) (lf 15301640199) (lf 846777897163571348) (lf 846777897163571348)) (lf 7181393987) (lf 1892455))) (node (node (node (lf 1122313) (lf 1126030764565946538) (lf 1122313) (lf 1122313)) (node (lf 8412490009117514285188) (lf 3506487) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1414164371814563866) (lf 125356405981236) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 118761350267028)) (node (node (lf 1220629) (lf 8855513644349823500462) (lf 1220629) (lf 1220629)) (node (lf 1400875) (lf 3391845) (lf 1400875) (lf 1400875)) (node (lf 140200551866551) (lf 126458870415456) (lf 140200551866551) (lf 140200551866551)) (lf 1126021967331868826)) (node (node (lf 6789122479188201341064) (lf 137454792966332) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16040583343) (lf 12214902838) (lf 16040583343) (lf 16040583343)) (lf 56630687948871) (lf 53332555800657)) (node (node (lf 14966595743) (lf 3293455) (lf 14966595743) (lf 14966595743)) (node (lf 100617327796375) (lf 12080021521) (lf 100617327796375) (lf 100617327796375)) (lf 14832771277) (lf 127008828350631))) (node (node (node (lf 9887797121271134814212) (lf 132507057873069) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 88859811084653856798556166) (lf 3440961) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 33539064504365) (lf 136351656640566) (lf 33539064504365) (lf 33539064504365)) (lf 999917878962176150)) (node (node (lf 17044108140563) (lf 13577312604388730732592) (lf 17044108140563) (lf 17044108140563)) (node (lf 129205167055019) (lf 3342701) (lf 129205167055019) (lf 129205167055019)) (node (lf 35737953509409) (lf 139653681234026) (lf 35737953509409) (lf 35737953509409)) (lf 15101305037)) (node (node (lf 87421711769747) (lf 2089185) (lf 87421711769747) (lf 87421711769747)) (node (lf 106114751766697) (lf 15436128358) (lf 106114751766697) (lf 106114751766697)) (lf 8486466154191170060422) (lf 15101272225)) (node (node (lf 53330676293657) (lf 3522841) (lf 53330676293657) (lf 53330676293657)) (node (lf 31339772715033) (lf 15301640209) (lf 31339772715033) (lf 31339772715033)) (lf 7449862223) (lf 66527500754985)))) (node (node (node (node (lf 1204357) (lf 136904835915945) (lf 1204357) (lf 1204357)) (node (lf 12013838499) (lf 3260711) (lf 12013838499) (lf 12013838499)) (node (lf 101717107875993) (lf 123155503644696) (lf 101717107875993) (lf 101717107875993)) (lf 132505178579145)) (node (node (lf 1433735) (lf 62129856897103) (lf 1433735) (lf 1433735)) (node (lf 26940786663433) (lf 3260747) (lf 26940786663433) (lf 26940786663433)) (node (lf 12685058221) (lf 131954281152576) (lf 12685058221) (lf 12685058221)) (lf 136904298930391)) (node (node (lf 118209782210711) (lf 204517216649268) (lf 118209782210711) (lf 118209782210711)) (node (lf 12684992683) (lf 3473785) (lf 12684992683) (lf 12684992683)) (lf 13356277955) (lf 69825364418591)) (node (node (lf 6241361941) (lf 3187075) (lf 6241361941) (lf 6241361941)) (node (lf 4094074917) (lf 12482723847) (lf 4094074917) (lf 4094074917)) (lf 128106595147913) (lf 130307497681093))) (node (node (node (lf 1220741) (lf 9150666052579047833768) (lf 1220741) (lf 1220741)) (node (lf 88255274414894044026257412) (lf 3522863) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9150418326558640242840) (lf 126455112319016) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 14564352197)) (node (node (lf 1543675923) (lf 140203907735783) (lf 1543675923) (lf 1543675923)) (node (lf 128104984289445) (lf 3178845) (lf 128104984289445) (lf 128104984289445)) (node (lf 69823216672815) (lf 128657222615126) (lf 69823216672815) (lf 69823216672815)) (lf 6376104027)) (node (node (lf 84628054252200188107210772) (lf 17114816699) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 7449468967) (lf 1106053) (lf 7449468967) (lf 7449468967)) (lf 13758963909) (lf 140202699579599)) (node (node (lf 2214846487) (lf 3227913) (lf 2214846487) (lf 2214846487)) (node (lf 1499191) (lf 15704342535) (lf 1499191) (lf 1499191)) (lf 1486246157188972610) (lf 1612349146718330950))) (node (node (node (lf 79791760605864921497911300) (lf 62129722712165) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1368103) (lf 3440955) (lf 1368103) (lf 1368103)) (node (lf 103916399583387) (lf 136351522422836) (lf 103916399583387) (lf 103916399583387)) (lf 52232775721031)) (node (node (lf 10182836931263069331460) (lf 1974385) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 58827831894059) (lf 3424615) (lf 58827831894059) (lf 58827831894059)) (node (lf 140200551833759) (lf 139653010145376) (lf 140200551833759) (lf 140200551833759)) (lf 1567303803656044572)) (node (node (lf 7969822190145161576584) (lf 210015244632126) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 35737416622121) (lf 12885991488) (lf 35737416622121) (lf 35737416622121)) (lf 113812943986883) (lf 12986944728738600517712)) (node (node (lf 12819095703) (lf 3178773) (lf 12819095703) (lf 12819095703)) (node (lf 855785096552530070) (lf 12482723857) (lf 855785096552530070) (lf 855785096552530070)) (lf 15906611405) (lf 1044962122311188646))) (node (node (node (lf 1286277) (lf 15906726093) (lf 1286277) (lf 1286277)) (node (lf 100616656707747) (lf 3547567) (lf 100616656707747) (lf 100616656707747)) (node (lf 11658617006051033448476) (lf 117660227125306) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 1777753)) (node (node (lf 47830836387863) (lf 16175177961) (lf 47830836387863) (lf 47830836387863)) (node (lf 1053944579064430763) (lf 3408241) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 11806208975238779502624) (lf 1826911)) (node (node (lf 120409073885339) (lf 17114800321) (lf 120409073885339) (lf 120409073885339)) (node (lf 8855234388183685070992) (lf 16107217008) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 40136939708425) (lf 15369789635)) (node (node (lf 106113677910173) (lf 3277083) (lf 106113677910173) (lf 106113677910173)) (node (lf 35737953542169) (lf 15704342545) (lf 35737953542169) (lf 35737953542169)) (lf 16040714439) (lf 62129454227497)))) (node (node (node (node (lf 1335431) (lf 132506789388457) (lf 1335431) (lf 1335431)) (node (lf 15235080355) (lf 3424553) (lf 15235080355) (lf 15235080355)) (node (lf 106115288703129) (lf 131951596797976) (lf 106115288703129) (lf 106115288703129)) (lf 8855446076609906933904)) (node (node (lf 1695919) (lf 69826438324327) (lf 1695919) (lf 1695919)) (node (lf 89462576903014139050622984) (lf 3342673) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 35738356244535) (lf 119860189937736) (lf 35738356244535) (lf 35738356244535)) (lf 136903762043033)) (node (node (lf 7896026205551422750854) (lf 8120901689) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 15906250925) (lf 3219847) (lf 15906250925) (lf 15906250925)) (lf 15235342531) (lf 140202833862875)) (node (node (lf 10537361557) (lf 3252619) (lf 10537361557) (lf 10537361557)) (node (lf 103915996995749) (lf 13422362631) (lf 103915996995749) (lf 103915996995749)) (lf 8560262142083443769540) (lf 130307766132901))) (node (node (node (lf 73735) (lf 7315742763) (lf 73735) (lf 73735)) (node (lf 99517413499043) (lf 3375413) (lf 99517413499043) (lf 99517413499043)) (node (lf 34638710399019) (lf 139649252048936) (lf 34638710399019) (lf 34638710399019)) (lf 14161584277)) (node (node (lf 10403094675) (lf 131407411994831) (lf 10403094675) (lf 10403094675)) (node (lf 128105521225897) (lf 3375457) (lf 128105521225897) (lf 128105521225897)) (node (lf 106115691405495) (lf 123159932829786) (lf 106115691405495) (lf 106115691405495)) (lf 138003676373211)) (node (node (lf 84122774184073) (lf 2056429) (lf 84122774184073) (lf 84122774184073)) (node (lf 11879702695) (lf 1187973) (lf 11879702695) (lf 11879702695)) (lf 8412634141899923931268) (lf 9371954918371161194654)) (node (node (lf 4228112411) (lf 3244301) (lf 4228112411) (lf 4228112411)) (node (lf 1396149973103861782) (lf 16643981319) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 761933) (lf 1612349146650951718))) (node (node (node (lf 7379454313395251101828) (lf 59930565189677) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 30239724216359) (lf 3178813) (lf 30239724216359) (lf 30239724216359)) (node (lf 9224227824150620029082) (lf 109963377180726) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1540279456911376406)) (node (node (lf 10537312403) (lf 62129856716849) (lf 10537312403) (lf 10537312403)) (node (lf 96218878664867) (lf 3359083) (lf 96218878664867) (lf 96218878664867)) (node (lf 9371810785588483047582) (lf 136354743648356) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 14832853197)) (node (node (lf 32437673631771) (lf 1720444884026638398) (lf 32437673631771) (lf 32437673631771)) (node (lf 62125695672361) (lf 14362386518) (lf 62125695672361) (lf 62125695672361)) (lf 127007486189767) (lf 12986944727638820388896)) (node (node (lf 1318945) (lf 3211543) (lf 1318945) (lf 1318945)) (node (lf 1515577) (lf 13422362641) (lf 1515577) (lf 1515577)) (lf 5436465223) (lf 62129454243941))) (node (node (node (lf 1679533) (lf 132507057823917) (lf 1679533) (lf 1679533)) (node (lf 127005875314855) (lf 3211591) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115557187741) (lf 126456320278586) (lf 106115557187741) (lf 106115557187741)) (lf 66526426882121)) (node (node (lf 47832447049751) (lf 16175145137) (lf 47832447049751) (lf 47832447049751)) (node (lf 3288703019) (lf 3506545) (lf 3288703019) (lf 3288703019)) (lf 12953575613) (lf 53332690034719)) (node (node (lf 837756402579759250) (lf 2040049) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12282405043) (lf 17046741118) (lf 12282405043) (lf 12282405043)) (lf 99135754527527676485877828) (lf 15504007331)) (node (node (lf 106113677893785) (lf 3490079) (lf 106113677893785) (lf 106113677893785)) (node (lf 66524279119897) (lf 16643981329) (lf 66524279119897) (lf 66524279119897)) (lf 53331750412361) (lf 66528037642313)))) (node (node (node (node (lf 1597603) (lf 136905372803273) (lf 1597603) (lf 1597603)) (node (lf 1351717) (lf 3162411) (lf 1351717) (lf 1351717)) (node (lf 136901614280857) (lf 100066832859176) (lf 136901614280857) (lf 136901614280857)) (lf 1728707)) (node (node (lf 270353) (lf 69826438324271) (lf 270353) (lf 270353)) (node (lf 89464347826477860678582280) (lf 3473751) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 35738356211759) (lf 128656283091016) (lf 35738356211759) (lf 35738356211759)) (lf 16711885001)) (node (node (lf 18143619768329) (lf 16711884985) (lf 18143619768329) (lf 18143619768329)) (node (lf 8707709976289488486564) (lf 3408255) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 55530505183301) (lf 123710025162911)) (node (node (lf 12684894365) (lf 3350935) (lf 12684894365) (lf 12684894365)) (node (lf 103916265447573) (lf 14630469639) (lf 103916265447573) (lf 103916265447573)) (lf 8560262142083443769480) (lf 1062977070778040484))) (node (node (node (lf 1122439) (lf 130307900334251) (lf 1122439) (lf 1122439)) (node (lf 125905692598437) (lf 3359031) (lf 125905692598437) (lf 125905692598437)) (node (lf 1414164371881812010) (lf 109963242962996) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 14832672917)) (node (node (lf 14161207443) (lf 140203773452495) (lf 14161207443) (lf 14161207443)) (node (lf 8560081976655523119240) (lf 3490145) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 106115691372703) (lf 131956025983066) (lf 106115691372703) (lf 106115691372703)) (lf 999920078253867162)) (node (node (lf 101715094446217) (lf 1941725) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819226795) (lf 11275378728) (lf 12819226795) (lf 12819226795)) (lf 47834058006599) (lf 1843297)) (node (node (lf 86441664369572614550798358) (lf 3162383) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 101717107957927) (lf 10200743953) (lf 101717107957927) (lf 101717107957927)) (lf 7315529805) (lf 131407277777095))) (node (node (node (lf 237573) (lf 13429734148748914294828) (lf 237573) (lf 237573)) (node (lf 56628003266595) (lf 3309887) (lf 56628003266595) (lf 56628003266595)) (node (lf 1548349) (lf 125356540198966) (lf 1548349) (lf 1548349)) (lf 122610110881943)) (node (node (lf 12147957909) (lf 13577312605488510992432) (lf 12147957909) (lf 12147957909)) (node (lf 129204227498147) (lf 3539307) (lf 129204227498147) (lf 129204227498147)) (node (lf 35738356228129) (lf 136354877866086) (lf 35738356228129) (lf 35738356228129)) (lf 14832853149)) (node (node (lf 50031738740763) (lf 17114587327) (lf 50031738740763) (lf 50031738740763)) (node (lf 91882494582086001678942224) (lf 15033475168) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 127008023044291) (lf 15101305041)) (node (node (lf 53330676293663) (lf 3408153) (lf 53330676293663) (lf 53330676293663)) (node (lf 66524279136309) (lf 14630469649) (lf 66524279136309) (lf 66524279136309)) (lf 778319) (lf 66528037642343))) (node (node (node (lf 647185) (lf 15906676909) (lf 647185) (lf 647185)) (node (lf 127005875364007) (lf 3375433) (lf 127005875364007) (lf 127005875364007)) (node (lf 12685107381) (lf 139650460008506) (lf 12685107381) (lf 12685107381)) (lf 53332287234073)) (node (node (lf 100615582834835) (lf 2056371) (lf 100615582834835) (lf 100615582834835)) (node (lf 4094042157) (lf 3277173) (lf 4094042157) (lf 4094042157)) (lf 12953559225) (lf 69825498701903)) (node (node (lf 981886983952621714) (lf 1974465) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12550856883) (lf 10200743943) (lf 12550856883) (lf 12550856883)) (lf 99135754527527676485861384) (lf 1876069)) (node (node (lf 8265006124671624773776) (lf 3277089) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 66524279021593) (lf 92369177608216) (lf 66524279021593) (lf 66524279021593)) (lf 62128917192781) (lf 132506789404901))))) (node (node (node (node (node (lf 286725) (lf 132506789404873) (lf 286725) (lf 286725)) (node (lf 1306066984232058915) (lf 3162407) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 106115288719529) (lf 109961363914776) (lf 106115288719529) (lf 106115288719529)) (lf 114912858317001)) (node (node (lf 1433745) (lf 62129856929871) (lf 1433745) (lf 1433745)) (node (lf 1384489) (lf 3539273) (lf 1384489) (lf 1384489)) (node (lf 12953559221) (lf 125357211287616) (lf 12953559221) (lf 12953559221)) (lf 16711885015)) (node (node (lf 100615985488019) (lf 991333) (lf 100615985488019) (lf 100615985488019)) (node (lf 90673421238059478307651620) (lf 3408249) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 4765294659) (lf 69825364451407)) (node (node (lf 4093911069) (lf 16175079617) (lf 4093911069) (lf 4093911069)) (node (lf 6863008549520194945170) (lf 12080701492) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 119311039013063) (lf 13134568226422339960868))) (node (node (node (lf 303109) (lf 9150666052579048063144) (lf 303109) (lf 303109)) (node (lf 55528357437477) (lf 3440941) (lf 55528357437477) (lf 55528357437477)) (node (lf 7084382990303170461848) (lf 119858042454056) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 14698569923)) (node (node (lf 1450129) (lf 140203907735787) (lf 1450129) (lf 1450129)) (node (lf 101716168335497) (lf 3440987) (lf 101716168335497) (lf 101716168335497)) (node (lf 69823216705591) (lf 123159664394326) (lf 69823216705591) (lf 69823216705591)) (lf 136903761928345)) (node (node (lf 48930482233353) (lf 2056379) (lf 48930482233353) (lf 48930482233353)) (node (lf 7449485359) (lf 57349) (lf 7449485359) (lf 7449485359)) (lf 13758931139) (lf 122610245099679)) (node (node (lf 8117414157133615939732) (lf 3547567) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 828761849185206420) (lf 15301927012) (lf 828761849185206420) (lf 828761849185206420)) (lf 1486237360290627650) (lf 61029942616135))) (node (node (node (lf 40134926082057) (lf 1126029664987136170) (lf 40134926082057) (lf 40134926082057)) (node (lf 8412526037914533249156) (lf 3522871) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 105016045559963) (lf 126455917625396) (lf 105016045559963) (lf 105016045559963)) (lf 120960373522580)) (node (node (lf 29139004465171) (lf 9372026984762365821102) (lf 29139004465171) (lf 29139004465171)) (node (lf 32438613270563) (lf 3424613) (lf 32438613270563) (lf 32438613270563)) (node (lf 140200551866543) (lf 128657893703776) (lf 140200551866543) (lf 140200551866543)) (lf 1810525)) (node (node (lf 7969714099905612644488) (lf 2089087) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8781505959783715651750) (lf 12482723845) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 98530627489893313900199942) (lf 53332555800609)) (node (node (lf 10671579287) (lf 3326223) (lf 10671579287) (lf 10671579287)) (node (lf 105015642742935) (lf 12080783412) (lf 105015642742935) (lf 105015642742935)) (lf 15906513101) (lf 131407143297191))) (node (node (node (lf 1286289) (lf 15906726117) (lf 1286289) (lf 1286289)) (node (lf 88859811120682653817520134) (lf 3473729) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 33539064504349) (lf 139650191573046) (lf 33539064504349) (lf 33539064504349)) (lf 972895731106496662)) (node (node (lf 30238247673875) (lf 16175194349) (lf 30238247673875) (lf 30238247673875)) (node (lf 129205167022243) (lf 3285391) (lf 129205167022243) (lf 129205167022243)) (node (lf 96716463925156082222497824) (lf 136355548954736) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 15101304989)) (node (node (lf 102815008792731) (lf 2089153) (lf 102815008792731) (lf 102815008792731)) (node (lf 132503030833321) (lf 15704342533) (lf 132503030833321) (lf 132503030833321)) (lf 8486466157489772093574) (lf 8302034753247350751392)) (node (node (lf 87045020344130017658339344) (lf 3162395) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 66524279136297) (lf 15302008932) (lf 66524279136297) (lf 66524279136297)) (lf 14027448519) (lf 57731273269289)))) (node (node (node (node (lf 1335429) (lf 128108608430249) (lf 1335429) (lf 1335429)) (node (lf 15235063971) (lf 3309863) (lf 15235063971) (lf 15235063971)) (node (lf 136901614297257) (lf 125354526933016) (lf 136901614297257) (lf 136901614297257)) (lf 132506252353737)) (node (node (lf 1695879) (lf 62129856897071) (lf 1695879) (lf 1695879)) (node (lf 57727649128487) (lf 3342667) (lf 57727649128487) (lf 57727649128487)) (node (lf 12685058205) (lf 136352327729216) (lf 12685058205) (lf 12685058205)) (lf 123709622509721)) (node (node (lf 6715326495144419672198) (lf 2039929) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 15906218155) (lf 3506553) (lf 15906218155) (lf 15906218155)) (lf 14161584323) (lf 105784551419033653416149022)) (node (node (lf 6241624093) (lf 3195139) (lf 6241624093) (lf 6241624093)) (node (lf 11363464596172608667668) (lf 12483354682) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 128107668906181) (lf 130307497681061))) (node (node (node (lf 1351813) (lf 9150666052578913616040) (lf 1351813) (lf 1351813)) (node (lf 95119098552483) (lf 3178801) (lf 95119098552483) (lf 95119098552483)) (node (lf 9150449853405433495704) (lf 128654135607336) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 14564352149)) (node (node (lf 1812127763) (lf 132507192058063) (lf 1812127763) (lf 1812127763)) (node (lf 128105521160357) (lf 3342685) (lf 128105521160357) (lf 128105521160357)) (node (lf 69823216672799) (lf 131955757547606) (lf 69823216672799) (lf 69823216672799)) (lf 6241869851)) (node (node (lf 84628054252196339615170568) (lf 16846250203) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 7449600047) (lf 139269) (lf 7449600047) (lf 7449600047)) (lf 125907840344261) (lf 140202699579551)) (node (node (lf 4228128799) (lf 3326217) (lf 4228128799) (lf 4228128799)) (node (lf 31339772698647) (lf 15704580202) (lf 31339772698647) (lf 31339772698647)) (lf 1679437) (lf 1612349146718330918))) (node (node (node (lf 110512261243017) (lf 62129722712141) (lf 110512261243017) (lf 110512261243017)) (node (lf 25841275035683) (lf 3473723) (lf 25841275035683) (lf 25841275035683)) (node (lf 105015911276699) (lf 139650057355316) (lf 105015911276699) (lf 105015911276699)) (lf 1540282755513507910)) (node (node (lf 99516071190675) (lf 62129856946257) (lf 99516071190675) (lf 99516071190675)) (node (lf 58827831861283) (lf 3457383) (lf 58827831861283) (lf 58827831861283)) (node (lf 9371810785588751548590) (lf 126459138850916) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 1567305453124812828)) (node (node (lf 7969822190145161560200) (lf 210015244501054) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 62125695688745) (lf 13422362629) (lf 62125695688745) (lf 62125695688745)) (lf 118210990497987) (lf 12986944728738600517664)) (node (node (lf 14966579351) (lf 3227925) (lf 14966579351) (lf 14966579351)) (node (lf 828762948696850582) (lf 12483436602) (lf 828762948696850582) (lf 828762948696850582)) (lf 1062970472298815684) (lf 1071984270166769830))) (node (node (node (lf 1417349) (lf 15906726061) (lf 1417349) (lf 1417349)) (node (lf 127004935774371) (lf 3178821) (lf 127004935774371) (lf 127004935774371)) (node (lf 11658630518499183001628) (lf 119859250413626) (lf 11658630518499183001628) (lf 11658630518499183001628)) (lf 53332287348809)) (node (node (lf 47832447000599) (lf 16175177937) (lf 47832447000599) (lf 47832447000599)) (node (lf 1053944578930204834) (lf 3441009) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 11806208975238511067168) (lf 53332690034775)) (node (node (lf 102815008776339) (lf 17114734817) (lf 102815008776339) (lf 102815008776339)) (node (lf 8855301943827497320592) (lf 16643981317) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 57729796874311) (lf 15369789603)) (node (node (lf 123705863954589) (lf 3391773) (lf 123705863954589) (lf 123705863954589)) (node (lf 66524816023605) (lf 15704662122) (lf 66524816023605) (lf 66524816023605)) (lf 16040845519) (lf 66527500738633)))) (node (node (node (node (lf 1597575) (lf 136904835899593) (lf 1597575) (lf 1597575)) (node (lf 12013887651) (lf 3457321) (lf 12013887651) (lf 12013887651)) (node (lf 136902151184565) (lf 136349643374616) (lf 136902151184565) (lf 136902151184565)) (lf 8855446076609772716176)) (node (node (lf 927837191354318982) (lf 61030076833871) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 89464347826477860678582308) (lf 3359063) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 35738356244527) (lf 123158724870216) (lf 35738356244527) (lf 35738356244527)) (lf 15101272265)) (node (node (lf 1253401) (lf 1693419987324829752) (lf 1253401) (lf 1253401)) (node (lf 12684992677) (lf 3416479) (lf 12684992677) (lf 12684992677)) (lf 1017928977795809475) (lf 123710025195679)) (node (node (lf 12684861595) (lf 3260675) (lf 12684861595) (lf 12684861595)) (node (lf 103915996995733) (lf 13422878792) (lf 103915996995733) (lf 103915996995733)) (lf 7969930299079227113608) (lf 128108474179749))) (node (node (node (lf 188423) (lf 7449960491) (lf 188423) (lf 188423)) (node (lf 125905692565667) (lf 3391797) (lf 125905692565667) (lf 125905692565667)) (node (lf 34638710399003) (lf 100067638165556) (lf 34638710399003) (lf 34638710399003)) (lf 14832836805)) (node (node (lf 12013707411) (lf 131407411994799) (lf 12013707411) (lf 12013707411)) (node (lf 128105521160329) (lf 3408225) (lf 128105521160329) (lf 128105521160329)) (node (lf 106115691405487) (lf 125358956118106) (lf 106115691405487) (lf 106115691405487)) (lf 122610379350171)) (node (node (lf 101715094462613) (lf 2056413) (lf 101715094462613) (lf 101715094462613)) (node (lf 12819243183) (lf 10200743941) (lf 12819243183) (lf 12819243183)) (lf 1630279) (lf 9371954918371161129118)) (node (node (lf 4228112407) (lf 3260685) (lf 4228112407) (lf 4228112407)) (node (lf 1396146674501730326) (lf 16644104312) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 893005) (lf 131407277777123))) (node (node (node (lf 237585) (lf 62129722662989) (lf 237585) (lf 237585)) (node (lf 56628003282983) (lf 3277117) (lf 56628003282983) (lf 56628003282983)) (node (lf 9224227824150619963546) (lf 117659958689846) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 12617996333166656798742)) (node (node (lf 12147925139) (lf 62129722499121) (lf 12147925139) (lf 12147925139)) (node (lf 102816082665643) (lf 3391851) (lf 102816082665643) (lf 102816082665643)) (node (lf 9371806279240076607646) (lf 139653278580836) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 1810651)) (node (node (lf 50029859676187) (lf 17114816703) (lf 50029859676187) (lf 50029859676187)) (node (lf 62126769446957) (lf 14630469637) (lf 62126769446957) (lf 62126769446957)) (lf 127008023060679) (lf 15101321437)) (node (node (lf 53328528793629) (lf 3227927) (lf 53328528793629) (lf 53328528793629)) (node (lf 35737953558581) (lf 13422960712) (lf 35737953558581) (lf 35737953558581)) (lf 6376005711) (lf 66527500755045))) (node (node (node (lf 918828892453732484) (lf 16175177933) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 100617059360931) (lf 3227975) (lf 100617059360931) (lf 100617059360931)) (node (lf 12953559227) (lf 128655343566906) (lf 12953559227) (lf 12953559227)) (lf 48934106505241)) (node (node (lf 84022336846697872777953286) (lf 8892402629997261095088) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4094009387) (lf 3539313) (lf 4094009387) (lf 4094009387)) (lf 12953575609) (lf 53332690001999)) (node (node (lf 981871590655615122) (lf 2040033) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12550840499) (lf 1187847) (lf 12550840499) (lf 12550840499)) (lf 99135164195684672269221896) (lf 15772442819)) (node (node (lf 123705863938201) (lf 3522847) (lf 123705863938201) (lf 123705863938201)) (node (lf 35737953443865) (lf 16644186232) (lf 35737953443865) (lf 35737953443865)) (lf 62128917192783) (lf 66528037642281)))) (node (node (node (node (lf 873787397950718084) (lf 136905372803241) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 24741763391523) (lf 3195179) (lf 24741763391523) (lf 24741763391523)) (node (lf 106115288604825) (lf 102265856147496) (lf 106115288604825) (lf 106115288604825)) (lf 1728659)) (node (node (lf 401425) (lf 69826438291535) (lf 401425) (lf 401425)) (node (lf 89464347826477860678565896) (lf 3490135) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 35738356211743) (lf 131954818023496) (lf 35738356211743) (lf 35738356211743)) (lf 14564270233)) (node (node (lf 31338296188951) (lf 136904768684216) (lf 31338296188951) (lf 31338296188951)) (node (lf 1433647) (lf 3441023) (lf 1433647) (lf 1433647)) (lf 11953832472922519257092) (lf 140202833862863)) (node (node (lf 14832378013) (lf 3416479) (lf 14832378013) (lf 14832378013)) (node (lf 101716973625493) (lf 14630838362) (lf 101716973625493) (lf 101716973625493)) (lf 8560262142083443753096) (lf 1044961022799544484))) (node (node (node (lf 1237127) (lf 1126030764565946594) (lf 1237127) (lf 1237127)) (node (lf 125906229469349) (lf 3408183) (lf 125906229469349) (lf 125906229469349)) (node (lf 1414164371881811994) (lf 117659824472116) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 120960776290500)) (node (node (lf 12013756563) (lf 140203773452463) (lf 12013756563) (lf 12013756563)) (node (lf 8560118005452542083208) (lf 3514795) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 140200686117047) (lf 136354072559706) (lf 140200686117047) (lf 140200686117047)) (lf 9224371956933029675162)) (node (node (lf 119307280490633) (lf 1941693) (lf 119307280490633) (lf 119307280490633)) (node (lf 16040452267) (lf 12080021509) (lf 16040452267) (lf 16040452267)) (lf 56630151028807) (lf 53332690051161)) (node (node (lf 10805829787) (lf 3211535) (lf 10805829787) (lf 10805829787)) (node (lf 105015777091751) (lf 10201735192) (lf 105015777091751) (lf 105015777091751)) (lf 7315497029) (lf 131407277777063))) (node (node (node (lf 368645) (lf 132507057873125) (lf 368645) (lf 368645)) (node (lf 56628540137507) (lf 3350935) (lf 56628540137507) (lf 56628540137507)) (node (lf 35738222026805) (lf 126456051843126) (lf 35738222026805) (lf 35738222026805)) (lf 118211661586583)) (node (node (lf 12147990677) (lf 111225344864161882050265136) (lf 12147990677) (lf 12147990677)) (node (lf 129205167038635) (lf 3178861) (lf 129205167038635) (lf 129205167038635)) (node (lf 35738356162593) (lf 139653412798566) (lf 35738356162593) (lf 35738356162593)) (lf 15101305037)) (node (node (lf 50031738707987) (lf 1148555359906676926) (lf 50031738707987) (lf 50031738707987)) (node (lf 91882494649641645491191824) (lf 15301640197) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 127008023109831) (lf 123709890896033)) (node (node (lf 35736342732825) (lf 3424537) (lf 35736342732825) (lf 35736342732825)) (node (lf 35737953558569) (lf 14630920282) (lf 35737953558569) (lf 35737953558569)) (lf 909391) (lf 62129454243913))) (node (node (node (lf 385055) (lf 8855504637150434525356) (lf 385055) (lf 385055)) (node (lf 6715398561535624495238) (lf 3408201) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12685107373) (lf 109964048269376) (lf 12685107373) (lf 12685107373)) (lf 66526963769369)) (node (node (lf 118207768879251) (lf 1859795) (lf 118207768879251) (lf 118207768879251)) (node (lf 7315267629) (lf 3309941) (lf 7315267629) (lf 7315267629)) (lf 12953559217) (lf 69825498701855)) (node (node (lf 1286173) (lf 1843393) (lf 1286173) (lf 1286173)) (node (lf 12282388643) (lf 10201653272) (lf 12282388643) (lf 12282388643)) (lf 114912455614661) (lf 7315726437)) (node (node (lf 8265006124671624741008) (lf 3457315) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115288719541) (lf 98966247473176) (lf 106115288719541) (lf 106115288719541)) (lf 62128917192777) (lf 136904835916005))))) (node (node (node (node (node (lf 548869) (lf 132506789404841) (lf 548869) (lf 548869)) (node (lf 11208532131) (lf 3211559) (lf 11208532131) (lf 11208532131)) (node (lf 106115288719513) (lf 117657945423896) (lf 106115288719513) (lf 106115288719513)) (lf 123709085573325)) (node (node (lf 1695889) (lf 62129856929839) (lf 1695889) (lf 1695889)) (node (lf 26940786663461) (lf 3162443) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953559213) (lf 126456722931776) (lf 12953559213) (lf 12953559213)) (lf 14564384921)) (node (node (lf 118208171532435) (lf 991285) (lf 118208171532435) (lf 118208171532435)) (node (lf 11879686315) (lf 3424633) (lf 11879686315) (lf 11879686315)) (lf 565315) (lf 69825364451359)) (node (node (lf 6241394717) (lf 1144050660901912768) (lf 6241394717) (lf 6241394717)) (node (lf 1482805) (lf 12214255623) (lf 1482805) (lf 1482805)) (lf 128107132035271) (lf 130307766132963))) (node (node (node (lf 565253) (lf 8855486620552901755048) (lf 565253) (lf 565253)) (node (lf 55528894308389) (lf 3457325) (lf 55528894308389) (lf 55528894308389)) (node (lf 9150449853405433594024) (lf 123156577386536) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 14698569875)) (node (node (lf 1712273) (lf 132507192090831) (lf 1712273) (lf 1712273)) (node (lf 128105521160359) (lf 3490139) (lf 128105521160359) (lf 128105521160359)) (node (lf 69823216705583) (lf 125358687682646) (lf 69823216705583) (lf 69823216705583)) (lf 9150593986187843141784)) (node (node (lf 84626873552489231146975240) (lf 17114816747) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3154468903) (lf 1105925) (lf 3154468903) (lf 3154468903)) (lf 125907840311491) (lf 140202699612367)) (node (node (lf 1302559) (lf 3383707) (lf 1302559) (lf 1302559)) (node (lf 846776247694688404) (lf 15435874311) (lf 846776247694688404) (lf 846776247694688404)) (lf 1486246156383649858) (lf 61029942616103))) (node (node (node (lf 79790579942186610048679940) (lf 1126030764498763946) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8412526040113556504708) (lf 3359035) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 103916399648939) (lf 128654940913716) (lf 103916399648939) (lf 103916399648939)) (lf 120960776175764)) (node (node (lf 29139004497941) (lf 9372026984762097385646) (lf 29139004497941) (lf 29139004497941)) (node (lf 58826892337187) (lf 3359079) (lf 58826892337187) (lf 58826892337187)) (node (lf 140200551866527) (lf 131956428636256) (lf 140200551866527) (lf 140200551866527)) (lf 53332555817037)) (node (node (lf 7969822190145161576596) (lf 69826438225983) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1450033) (lf 12483338298) (lf 1450033) (lf 1450033)) (lf 98531217785703672605851654) (lf 53332555735073)) (node (node (lf 12819095707) (lf 3424531) (lf 12819095707) (lf 12819095707)) (node (lf 7010591510958326464662) (lf 12214255633) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14832738501) (lf 1071984270166999238))) (node (node (node (lf 1417361) (lf 130307900350669) (lf 1417361) (lf 1417361)) (node (lf 88859811120685952352403462) (lf 3506497) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 35738221977645) (lf 105565599039546) (lf 35738221977645) (lf 35738221977645)) (lf 999917878962077846)) (node (node (lf 47830433718291) (lf 16175194345) (lf 47830433718291) (lf 47830433718291)) (node (lf 837765199746654370) (lf 3309935) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 11806208975238779568176) (lf 139654083887216) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 1810637)) (node (node (lf 102814874558611) (lf 17114800369) (lf 102814874558611) (lf 102814874558611)) (node (lf 132504104607913) (lf 15704563818) (lf 132504104607913) (lf 132504104607913)) (lf 8486466157489704943750) (lf 15504023779)) (node (node (lf 87046201075363972919820304) (lf 3195163) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 66524279136281) (lf 15435874321) (lf 66524279136281) (lf 66524279136281)) (lf 14966989007) (lf 66528037642341)))) (node (node (node (node (lf 1597573) (lf 136905372803301) (lf 1597573) (lf 1597573)) (node (lf 11476983971) (lf 3375401) (lf 11476983971) (lf 11476983971)) (node (lf 136901614297241) (lf 126454038577176) (lf 136901614297241) (lf 136901614297241)) (lf 8855378520966094717072)) (node (node (lf 1433759) (lf 69826572574799) (lf 1433759) (lf 1433759)) (node (lf 57727112241161) (lf 3178833) (lf 57727112241161) (lf 57727112241161)) (node (lf 7084401006900703232156) (lf 139650862661696) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 136903762043081)) (node (node (lf 7895918115861830975622) (lf 8121032793) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11879686309) (lf 3539321) (lf 11879686309) (lf 11879686309)) (lf 15235326147) (lf 123710025195735)) (node (node (lf 85837127663781805736280084) (lf 3219847) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 101716973740197) (lf 12885426183) (lf 101716973740197) (lf 101716973740197)) (lf 128106595131529) (lf 125909316706469))) (node (node (node (lf 1613957) (lf 1925227) (lf 1613957) (lf 1613957)) (node (lf 99517145063587) (lf 3211569) (lf 99517145063587) (lf 99517145063587)) (node (lf 9150449853405299277976) (lf 131952670539816) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 14832787653)) (node (node (lf 1234000593027235859) (lf 132507192058031) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 128104447385737) (lf 3318163) (lf 128104447385737) (lf 128104447385737)) (node (lf 96111964126363120197550110) (lf 136353804124246) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 6376087579)) (node (node (lf 84628054252200188107210760) (lf 16846250171) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 91277957943850287122169894) (lf 1187845) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 15369576645) (lf 9371954918371161194702)) (node (node (lf 6375612447) (lf 3178765) (lf 6375612447) (lf 6375612447)) (node (lf 34638307581975) (lf 16107044871) (lf 34638307581975) (lf 34638307581975)) (lf 663629) (lf 1612345848116068390))) (node (node (node (lf 6198790635083801870468) (lf 62129722712109) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 30239321546787) (lf 3506491) (lf 30239321546787) (lf 30239321546787)) (node (lf 7010609527555859234970) (lf 102266795671606) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 12617996333166656798742)) (node (node (lf 10268876947) (lf 62129856913489) (lf 10268876947) (lf 10268876947)) (node (lf 10994520702001000833058) (lf 3506535) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 9371810785588751548574) (lf 128658162139236) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 15101305051)) (node (node (lf 1269787) (lf 1720444884026638398) (lf 1269787) (lf 1269787)) (node (lf 62126769446959) (lf 13422862408) (lf 62126769446959) (lf 62126769446959)) (lf 127007083520195) (lf 12986944728738600452128)) (node (node (lf 14966841503) (lf 3277077) (lf 14966841503) (lf 14966841503)) (node (lf 855785096552431766) (lf 12885426193) (lf 855785096552431766) (lf 855785096552431766)) (lf 1695823) (lf 1071983720075411622))) (node (node (node (lf 1417373) (lf 16175177957) (lf 1417373) (lf 1417373)) (node (lf 100617059377319) (lf 3342661) (lf 100617059377319) (lf 100617059377319)) (node (lf 106115557187765) (lf 123157785346106) (lf 106115557187765) (lf 106115557187765)) (lf 66526963769431)) (node (node (lf 47830836371475) (lf 16175177905) (lf 47830836371475) (lf 47830836371475)) (node (lf 1053944579064422562) (lf 3457393) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 11806208974138999439392) (lf 53332690034767)) (node (node (lf 120409073901723) (lf 17114734785) (lf 120409073901723) (lf 120409073901723)) (node (lf 8855301943827497287824) (lf 16644087928) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 44535120453641) (lf 15772475619)) (node (node (lf 106113677910169) (lf 3490077) (lf 106113677910169) (lf 106113677910169)) (node (lf 31339638497305) (lf 16107044881) (lf 31339638497305) (lf 31339638497305)) (lf 1071978771065200838) (lf 66527500738601)))) (node (node (node (node (lf 1335443) (lf 136904835899561) (lf 1335443) (lf 1335443)) (node (lf 15235113123) (lf 3506473) (lf 15235113123) (lf 15235113123)) (node (lf 101716973658265) (lf 139648178307096) (lf 101716973658265) (lf 101716973658265)) (lf 1761491)) (node (node (lf 1187857) (lf 61030076833839) (lf 1187857) (lf 1187857)) (node (lf 89464347790445215167578120) (lf 3408215) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 35738356244511) (lf 125357748158536) (lf 35738356244511) (lf 35738356244511)) (lf 16711950553)) (node (node (lf 18143619768341) (lf 16712016089) (lf 18143619768341) (lf 18143619768341)) (node (lf 15906218149) (lf 3359103) (lf 15906218149) (lf 15906218149)) (lf 1613893) (lf 123710025162959)) (node (node (lf 14832345243) (lf 3285391) (lf 14832345243) (lf 14832345243)) (node (lf 99517816152213) (lf 14362001415) (lf 99517816152213) (lf 99517816152213)) (lf 8560226109437932765320) (lf 130307497435301))) (node (node (node (lf 319495) (lf 1630363545496281130) (lf 319495) (lf 319495)) (node (lf 125906229436579) (lf 3424565) (lf 125906229436579) (lf 125906229436579)) (node (lf 33539064422427) (lf 102266661453876) (lf 33539064422427) (lf 33539064422427)) (lf 14832836757)) (node (node (lf 10403111059) (lf 140203773485263) (lf 10403111059) (lf 10403111059)) (node (lf 6789194545579406164104) (lf 3440993) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 106115691405471) (lf 126458467762266) (lf 106115691405471) (lf 106115691405471)) (lf 122610245066907)) (node (node (lf 101715094462601) (lf 2056381) (lf 101715094462601) (lf 101715094462601)) (node (lf 16040468655) (lf 10201636888) (lf 16040468655) (lf 16040468655)) (lf 47833655337027) (lf 9371954918370892693662)) (node (node (lf 6375596055) (lf 3293453) (lf 6375596055) (lf 6375596055)) (node (lf 11437260579666835849238) (lf 17046683655) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 5436448837) (lf 128108608643271))) (node (node (node (lf 368657) (lf 62129722662957) (lf 368657) (lf 368657)) (node (lf 56628540153895) (lf 3309885) (lf 56628540153895) (lf 56628540153895)) (node (lf 9224218816401005428890) (lf 119858981978166) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1540282755446259734)) (node (node (lf 99516339658901) (lf 62129454063665) (lf 99516339658901) (lf 99516339658901)) (node (lf 129204361732267) (lf 3441003) (lf 129204361732267) (lf 129204361732267)) (node (lf 1581121) (lf 128658296356966) (lf 1581121) (lf 1581121)) (lf 14832853149)) (node (node (lf 50031738724379) (lf 17114718431) (lf 50031738724379) (lf 50031738724379)) (node (lf 62126769446953) (lf 14630821978) (lf 62126769446953) (lf 62126769446953)) (lf 118211393151171) (lf 15101321433)) (node (node (lf 35736342749209) (lf 3277079) (lf 35736342749209) (lf 35736342749209)) (node (lf 31339772813353) (lf 14362001425) (lf 31339772813353) (lf 31339772813353)) (lf 7449747535) (lf 57731273498697))) (node (node (node (lf 253969) (lf 16175177901) (lf 253969) (lf 253969)) (node (lf 127005338427555) (lf 3260743) (lf 127005338427555) (lf 127005338427555)) (node (lf 103916399665325) (lf 131953878499386) (lf 103916399665325) (lf 103916399665325)) (lf 66526426882073)) (node (node (lf 84023517546408279781031942) (lf 2056419) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7315234859) (lf 3195253) (lf 7315234859) (lf 7315234859)) (lf 12953575601) (lf 69825498701911)) (node (node (lf 981886983952629915) (lf 2040001) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12148170915) (lf 1105937) (lf 12148170915) (lf 12148170915)) (lf 99135754527523827993837576) (lf 15772442787)) (node (node (lf 7084274890716363292816) (lf 3178785) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 66524816023593) (lf 17046683665) (lf 66524816023593) (lf 66524816023593)) (lf 53331750395977) (lf 62129453998121)))) (node (node (node (node (lf 1089541) (lf 132506789159081) (lf 1089541) (lf 1089541)) (node (lf 29139809902627) (lf 3260715) (lf 29139809902627) (lf 29139809902627)) (node (lf 136902151184553) (lf 105564391079976) (lf 136902151184553) (lf 136902151184553)) (lf 14698602707)) (node (node (lf 663569) (lf 69826438291503) (lf 663569) (lf 663569)) (node (lf 97318121824421) (lf 3539287) (lf 97318121824421) (lf 97318121824421)) (node (lf 69823350956087) (lf 136352864600136) (lf 69823350956087) (lf 69823350956087)) (lf 16711884953)) (node (node (lf 48930482233367) (lf 2089211) (lf 48930482233367) (lf 48930482233367)) (node (lf 3288719403) (lf 3473791) (lf 3288719403) (lf 3288719403)) (lf 11953940561512599404548) (lf 140202833862815)) (node (node (lf 12684861589) (lf 3449251) (lf 12684861589) (lf 12684861589)) (node (lf 103915996881045) (lf 15033171975) (lf 103915996881045) (lf 103915996881045)) (lf 7181393997) (lf 1062975421309026468))) (node (node (node (lf 1368199) (lf 9224444023324234498218) (lf 1368199) (lf 1368199)) (node (lf 125906229502117) (lf 3424567) (lf 125906229502117) (lf 125906229502117)) (node (lf 11584834534455803985946) (lf 119858847760436) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 990910679371776148)) (node (node (lf 14161240211) (lf 9372026984762366017742) (lf 14161240211) (lf 14161240211)) (node (lf 8560118009301034123400) (lf 3539297) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 105015911309487) (lf 139652607492186) (lf 105015911309487) (lf 105015911309487)) (lf 1126021967399051418)) (node (node (lf 101715631349897) (lf 1810621) (lf 101715631349897) (lf 101715631349897)) (node (lf 12819226791) (lf 12080685108) (lf 12819226791) (lf 12819226791)) (lf 56630687899719) (lf 53332690051105)) (node (node (lf 10805829783) (lf 3244303) (lf 10805829783) (lf 10805829783)) (node (lf 105015777091735) (lf 11274616849) (lf 105015777091735) (lf 105015777091735)) (lf 7315628109) (lf 128108608413863))) (node (node (node (lf 630789) (lf 16175177963) (lf 630789) (lf 630789)) (node (lf 56628540203047) (lf 3375425) (lf 56628540203047) (lf 56628540203047)) (node (lf 35738222026797) (lf 128655075131446) (lf 35738222026797) (lf 35738222026797)) (lf 122609976533143)) (node (node (lf 6641530511650192507012) (lf 13577312605488510795824) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 102816082649251) (lf 3244397) (lf 102816082649251) (lf 102816082649251)) (node (lf 35738222010417) (lf 131957099724906) (lf 35738222010417) (lf 35738222010417)) (lf 1843421)) (node (node (lf 10404224882845128286226) (lf 2089209) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 106114751783081) (lf 15301910628) (lf 106114751783081) (lf 106114751783081)) (lf 7896134315035445444742) (lf 15101304993)) (node (node (lf 53328528777241) (lf 3473689) (lf 53328528777241) (lf 53328528777241)) (node (lf 35737953558553) (lf 15033171985) (lf 35737953558553) (lf 35737953558553)) (lf 6375989319) (lf 62129454243881))) (node (node (node (lf 647215) (lf 1957999) (lf 647215) (lf 647215)) (node (lf 8486285992611741450374) (lf 3424585) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12685107357) (lf 117660629778496) (lf 12685107357) (lf 12685107357)) (lf 66526426767385)) (node (node (lf 100615985504407) (lf 1859763) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094009381) (lf 3342709) (lf 4094009381) (lf 4094009381)) (lf 12953559201) (lf 52232909938767)) (node (node (lf 2214830107) (lf 16712081633) (lf 2214830107) (lf 2214830107)) (node (lf 12282388627) (lf 11274616839) (lf 12282388627) (lf 12282388627)) (lf 119310502125765) (lf 7315693605)) (node (node (lf 1335331) (lf 3522851) (lf 1335331) (lf 1335331)) (node (lf 101717107974313) (lf 100065759117336) (lf 101717107974313) (lf 101717107974313)) (lf 101553310987325458780586000) (lf 128108608659657))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 136904835915977) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476967587) (lf 3227943) (lf 11476967587) (lf 11476967587)) (node (lf 136902151184567) (lf 119856968712216) (lf 136902151184567) (lf 136902151184567)) (lf 123709085556937)) (node (node (lf 1302663) (lf 69826572574823) (lf 1302663) (lf 1302663)) (node (lf 22542605918217) (lf 3195211) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953559197) (lf 128655746220096) (lf 12953559197) (lf 12953559197)) (lf 123709622509769)) (node (node (lf 118209782145171) (lf 827445) (lf 118209782145171) (lf 118209782145171)) (node (lf 11611234469) (lf 3449251) (lf 11611234469) (lf 11611234469)) (lf 581699) (lf 69825364418639)) (node (node (lf 4093878293) (lf 3162371) (lf 4093878293) (lf 4093878293)) (node (lf 33538661720085) (lf 12214919222) (lf 33538661720085) (lf 33538661720085)) (lf 128107668906183) (lf 128108474425541))) (node (node (node (lf 1122437) (lf 9150634525732254580904) (lf 1122437) (lf 1122437)) (node (lf 88253503491431971867082756) (lf 3522861) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9150449853405433594008) (lf 125355600674856) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 14832836819)) (node (node (lf 1204243) (lf 132507192090799) (lf 1204243) (lf 1204243)) (node (lf 128104447402121) (lf 3539291) (lf 128104447402121) (lf 128104447402121)) (node (lf 69823216705567) (lf 126458199326806) (lf 69823216705567) (lf 69823216705567)) (lf 1794139)) (node (node (lf 84628054144109948558278664) (lf 17114816731) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 4228243495) (lf 1089543) (lf 4228243495) (lf 4228243495)) (lf 15369543875) (lf 140202699612319)) (node (node (lf 2214846491) (lf 3178761) (lf 2214846491) (lf 2214846491)) (node (lf 846777897163456660) (lf 15436144742) (lf 846777897163456660) (lf 846777897163456660)) (lf 1486246157188956226) (lf 61029808136231))) (node (node (node (lf 79791760533807327459983364) (lf 1941613) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8412526040113757855876) (lf 3391803) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 103916399648923) (lf 131953475846196) (lf 103916399648923) (lf 103916399648923)) (lf 1761367)) (node (node (lf 10182836931262867980292) (lf 9372022478413690945710) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 58827831877675) (lf 3408231) (lf 58827831877675) (lf 58827831877675)) (node (lf 140200551833775) (lf 136354475212896) (lf 140200551833775) (lf 140200551833775)) (lf 53332555816989)) (node (node (lf 7969822186296669536392) (lf 210015244632158) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 62125695688749) (lf 12885426181) (lf 62125695688749) (lf 62125695688749)) (lf 98531217821735768159698950) (lf 53332287299617)) (node (node (lf 14966579355) (lf 3490067) (lf 14966579355) (lf 14966579355)) (node (lf 855785096552530086) (lf 12215001142) (lf 855785096552530086) (lf 855785096552530086)) (lf 15906480325) (lf 1071984270166999206))) (node (node (node (lf 1679505) (lf 130307900350637) (lf 1679505) (lf 1679505)) (node (lf 96218610196643) (lf 3522881) (lf 96218610196643) (lf 96218610196643)) (node (lf 35738221977629) (lf 109963645616186) (lf 35738221977629) (lf 35738221977629)) (lf 999917328870719638)) (node (node (lf 30238650343447) (lf 16175194321) (lf 30238650343447) (lf 30238650343447)) (node (lf 1053937981860438178) (lf 3375473) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 11806208975238779568160) (lf 139654620758136) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 1810589)) (node (node (lf 120407060603027) (lf 17114800353) (lf 120407060603027) (lf 120407060603027)) (node (lf 7084346957107568115856) (lf 16107044869) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1646665) (lf 15772459235)) (node (node (lf 88521357631641) (lf 3244315) (lf 88521357631641) (lf 88521357631641)) (node (lf 35737953542185) (lf 15436226662) (lf 35737953542185) (lf 35737953542185)) (lf 14966972615) (lf 62129454227529)))) (node (node (node (node (lf 1204359) (lf 132506789388489) (lf 1204359) (lf 1204359)) (node (lf 12013854883) (lf 3408169) (lf 12013854883) (lf 12013854883)) (node (lf 106115288703145) (lf 128653061865496) (lf 106115288703145) (lf 106115288703145)) (lf 8855446076609906966672)) (node (node (lf 1695903) (lf 69826572574767) (lf 1695903) (lf 1695903)) (node (lf 57727649128457) (lf 3211601) (lf 57727649128457) (lf 57727649128457)) (node (lf 1564735) (lf 117661166649416) (lf 1564735) (lf 1564735)) (lf 119311441666201)) (node (node (lf 7896026205551489900678) (lf 8121032761) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12685025453) (lf 3187075) (lf 12685025453) (lf 12685025453)) (lf 14161600707) (lf 123710025195727)) (node (node (lf 10805813403) (lf 3227907) (lf 10805813403) (lf 10805813403)) (node (lf 101716973740181) (lf 12886007872) (lf 101716973740181) (lf 101716973740181)) (lf 128107668971721) (lf 130307766132933))) (node (node (node (lf 1105927) (lf 7449976939) (lf 1105927) (lf 1105927)) (node (lf 125905424130211) (lf 3244337) (lf 125905424130211) (lf 125905424130211)) (node (lf 1531963) (lf 136350717116456) (lf 1531963) (lf 1531963)) (lf 14832787605)) (node (node (lf 10134659219) (lf 140203773485287) (lf 10134659219) (lf 10134659219)) (node (lf 101716705222793) (lf 3342687) (lf 101716705222793) (lf 101716705222793)) (node (lf 96114251527134608588390430) (lf 139652339056726) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 1558297154291458074)) (node (node (lf 84628054252200188107194376) (lf 16846119099) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 11879702699) (lf 1089553) (lf 11879702699) (lf 11879702699)) (lf 15369609413) (lf 8265145767599913156766)) (node (node (lf 2080595991) (lf 3195149) (lf 2080595991) (lf 2080595991)) (node (lf 1396149973103861798) (lf 16107233392) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 630853) (lf 13208364209916567142438))) (node (node (node (lf 7379382255801213173892) (lf 59930565189709) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 56627600613411) (lf 3522875) (lf 56627600613411) (lf 56627600613411)) (node (lf 9224227824150620029098) (lf 105565330604086) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1540282755513507862)) (node (node (lf 99516339626131) (lf 62129856913457) (lf 99516339626131) (lf 99516339626131)) (node (lf 10994736874783114616866) (lf 3539303) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 9371810785588751483038) (lf 131956697071716) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 15101305051)) (node (node (lf 17044376608787) (lf 1720444884026638398) (lf 17044376608787) (lf 17044376608787)) (node (lf 35737416605737) (lf 14362001413) (lf 35737416605737) (lf 35737416605737)) (lf 118211393167559) (lf 12986944728738332016672)) (node (node (lf 8191210140627843104918) (lf 3162391) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 855784546461073558) (lf 12886089792) (lf 855784546461073558) (lf 855784546461073558)) (lf 663631) (lf 1908841))) (node (node (node (lf 1679517) (lf 132507057823949) (lf 1679517) (lf 1679517)) (node (lf 127005338443943) (lf 3162439) (lf 127005338443943) (lf 127005338443943)) (node (lf 106115557187757) (lf 125356808634426) (lf 106115557187757) (lf 106115557187757)) (lf 53332287348761)) (node (node (lf 47832446984211) (lf 16175145169) (lf 47832446984211) (lf 47832446984211)) (node (lf 1417261) (lf 3482023) (lf 1417261) (lf 1417261)) (lf 106115691421881) (lf 69825498701915)) (node (node (lf 120409073868947) (lf 17114603713) (lf 120409073868947) (lf 120409073868947)) (node (lf 8855301943827363070096) (lf 17046683653) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 57729259986953) (lf 15504007363)) (node (node (lf 123708011454623) (lf 3408159) (lf 123708011454623) (lf 123708011454623)) (node (lf 66524279119913) (lf 16107315312) (lf 66524279119913) (lf 66524279119913)) (lf 1712209) (lf 57731139051561)))) (node (node (node (node (lf 1597587) (lf 128108474212521) (lf 1597587) (lf 1597587)) (node (lf 8338730055520019054755) (lf 3522857) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 136901614280873) (lf 98967321215016) (lf 136901614280873) (lf 136901614280873)) (lf 1794259)) (node (node (lf 139273) (lf 69826438324303) (lf 139273) (lf 139273)) (node (lf 89464347826474012186542088) (lf 3424599) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 69823350956091) (lf 126457259802696) (lf 69823350956091) (lf 69823350956091)) (lf 15101272217)) (node (node (lf 13745439023113) (lf 16712016057) (lf 13745439023113) (lf 13745439023113)) (node (lf 15906349229) (lf 3383707) (lf 15906349229) (lf 15906349229)) (lf 55530236715075) (lf 140202833862871)) (node (node (lf 10805813397) (lf 3326211) (lf 10805813397) (lf 10805813397)) (node (lf 103916265447589) (lf 14362402902) (lf 103916265447589) (lf 103916265447589)) (lf 8560262138234951729288) (lf 1062977070778040516))) (node (node (node (lf 581639) (lf 138004750246123) (lf 581639) (lf 581639)) (node (lf 99517413531813) (lf 3506485) (lf 99517413531813) (lf 99517413531813)) (node (lf 34638576050203) (lf 105565196386356) (lf 34638576050203) (lf 34638576050203)) (lf 14564237461)) (node (node (lf 12013723795) (lf 140203773485231) (lf 12013723795) (lf 12013723795)) (node (lf 8560118009301034123428) (lf 3473761) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 106115691372719) (lf 128657491050586) (lf 106115691372719) (lf 106115691372719)) (lf 1126021967399051474)) (node (node (lf 119309428007063) (lf 16846266557) (lf 119309428007063) (lf 119309428007063)) (node (lf 11745452199) (lf 11274616837) (lf 11745452199) (lf 11745452199)) (lf 56629748359235) (lf 9371950412022486253726)) (node (node (lf 6375858207) (lf 3326221) (lf 6375858207) (lf 6375858207)) (node (lf 1396149973036613654) (lf 17046757502) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 6241787981) (lf 128108608643239))) (node (node (node (lf 630801) (lf 13429720636300764741676) (lf 630801) (lf 630801)) (node (lf 30239724199971) (lf 3277119) (lf 30239724199971) (lf 30239724199971)) (node (lf 9224227823600260169882) (lf 123157516910646) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 122610110881991)) (node (node (lf 10537345173) (lf 13577312605488510992464) (lf 10537345173) (lf 10537345173)) (node (lf 102815948431523) (lf 3457387) (lf 102815948431523) (lf 102815948431523)) (node (lf 35738356260913) (lf 131956831289446) (lf 35738356260913) (lf 35738356260913)) (lf 14832853197)) (node (node (lf 50029859659795) (lf 17114718399) (lf 50029859659795) (lf 50029859659795)) (node (lf 91880723694654925561987088) (lf 15033171973) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 127007486173379) (lf 15101321425)) (node (node (lf 53328528793625) (lf 3375385) (lf 53328528793625) (lf 53328528793625)) (node (lf 31339772813337) (lf 14362484822) (lf 31339772813337) (lf 31339772813337)) (lf 647239) (lf 57731273498665))) (node (node (node (lf 385041) (lf 15906676941) (lf 385041) (lf 385041)) (node (lf 127005875298467) (lf 3342663) (lf 127005875298467) (lf 127005875298467)) (node (lf 103916399665309) (lf 136351925076026) (lf 103916399665309) (lf 103916399665309)) (lf 66526963769417)) (node (node (lf 87421443301523) (lf 2056403) (lf 87421443301523) (lf 87421443301523)) (node (lf 3288703013) (lf 3228021) (lf 3288703013) (lf 3288703013)) (lf 12953575585) (lf 53332690001951)) (node (node (lf 981886983818403986) (lf 1974497) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12148170899) (lf 1187975) (lf 12148170899) (lf 12148170899)) (lf 99135754527527676485877768) (lf 8634112179769926238370)) (node (node (lf 8264866511433774596240) (lf 3211553) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 66524816023577) (lf 17046839422) (lf 66524816023577) (lf 66524816023577)) (lf 62127843418185) (lf 66527500509225)))) (node (node (node (node (lf 73733) (lf 136904835670185) (lf 73733) (lf 73733)) (node (lf 55528088969251) (lf 3326251) (lf 55528088969251) (lf 55528088969251)) (node (lf 136902151184537) (lf 109962437656616) (lf 136902151184537) (lf 136902151184537)) (lf 14430134467)) (node (node (lf 1187977) (lf 110620845065368920025317422) (lf 1187977) (lf 1187977)) (node (lf 101716168335525) (lf 3359067) (lf 101716168335525) (lf 101716168335525)) (node (lf 69823350956079) (lf 139651399532616) (lf 69823350956079) (lf 69823350956079)) (lf 123709622395033)) (node (node (lf 31337759301641) (lf 2056427) (lf 31337759301641) (lf 31337759301641)) (node (lf 3288719399) (lf 3506559) (lf 3288719399) (lf 3288719399)) (lf 13490495683) (lf 122610245099727)) (node (node (lf 14832345237) (lf 3482023) (lf 14832345237) (lf 14832345237)) (node (lf 846777897163571364) (lf 15033491552) (lf 846777897163571364) (lf 846777897163571364)) (lf 7181393999) (lf 1062977070777794724))) (node (node (node (lf 1630343) (lf 1071986469458690218) (lf 1630343) (lf 1630343)) (node (lf 6641602578041397330052) (lf 3473719) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1414163272302936090) (lf 123157382692916) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 120960776290452)) (node (node (lf 7748434236364146507923) (lf 9372026984762366017710) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8560118009301034107016) (lf 3375461) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 105015911309471) (lf 125359358771296) (lf 105015911309471) (lf 105015911309471)) (lf 1126020867820241050)) (node (node (lf 119309428007049) (lf 15906611389) (lf 119309428007049) (lf 119309428007049)) (node (lf 16040452263) (lf 12214255621) (lf 16040452263) (lf 16040452263)) (lf 56630687883331) (lf 53332689952801)) (node (node (lf 12819112095) (lf 3260687) (lf 12819112095) (lf 12819112095)) (node (lf 101717107859607) (lf 11275477032) (lf 101717107859607) (lf 101717107859607)) (lf 14027432133) (lf 131407143526567))) (node (node (node (lf 630829) (lf 132507057873101) (lf 630829) (lf 630829)) (node (lf 88858040197222780681601030) (lf 3408193) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 35738222026781) (lf 131953610063926) (lf 35738222026781) (lf 35738222026781)) (lf 999917878962176198)) (node (node (lf 1237015) (lf 13577312605488242360368) (lf 1237015) (lf 1237015)) (node (lf 129204361715875) (lf 3309933) (lf 129204361715875) (lf 129204361715875)) (node (lf 35738221944865) (lf 136355146301546) (lf 35738221944865) (lf 35738221944865)) (lf 15101304989)) (node (node (lf 10404368998033204142098) (lf 2089201) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 132503030849705) (lf 15435874309) (lf 132503030849705) (lf 132503030849705)) (lf 8486430125394151096454) (lf 15101272273)) (node (node (lf 53330676293661) (lf 3490073) (lf 53330676293661) (lf 53330676293661)) (node (lf 66524816023607) (lf 15033573472) (lf 66524816023607) (lf 66524816023607)) (lf 7449731143) (lf 66527500755017))) (node (node (node (lf 9961593105864873607174) (lf 62129856929895) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8486322021408760414342) (lf 3457353) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 106115557138605) (lf 119859653066816) (lf 106115557138605) (lf 106115557138605)) (lf 15101272279)) (node (node (lf 118208171548823) (lf 1728691) (lf 118208171548823) (lf 118208171548823)) (node (lf 7315234853) (lf 3252619) (lf 7315234853) (lf 7315234853)) (lf 7121298999747529801888) (lf 69825364451415)) (node (node (lf 4093878299) (lf 16712081601) (lf 4093878299) (lf 4093878299)) (node (lf 12550824099) (lf 11275395112) (lf 12550824099) (lf 12550824099)) (lf 128106595147973) (lf 59930162274341)) (node (node (lf 2617548835) (lf 3227941) (lf 2617548835) (lf 2617548835)) (node (lf 101717107974297) (lf 102264782405656) (lf 101717107974297) (lf 101717107974297)) (lf 101553901283135817486237712) (lf 128108608659625))))))
set_option maxRecDepth 524288 in
private def p1544199 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1645958025003e00140008b231b2201fc4dd89bd131a26444f28a7302ba151c2ba8a79134a291421c8db389be36c64ba8b469b23361c53c89a5162a363c6c84da989be36465a3896912fe2dbc5b3888d129135fe06f81af02360474128825516be2d3c6ca8b4b1afe2cac012801f000a2c8c03f89bd132229cc4898547161636262ba8a8193422a026bfc11d0236361c21bca7f086b267c584891285170924192828b086e095421a87dd0fc22d9c4b88b6a886b2cfc0d78d7f086a047408d80df0046008400f829b141e284c4cd899f14662c246c84437851606bc1928d7f086e016c02c8b2b000600045918da904ca2814503898d1322279450d89bd1b12057a6d7cb4703c22d5a6d6ca97160e2c6a6d4cb5f0492047408d80df00ba2cac012801f164603ac5a78a1d0f9e360c5b58d9b9b0a2d2c3f787f516b62d9c3b287c70f9221f4454853316de252458a89a514f215cc6cd807f13722624546860103c225fc5a34d9b8be236664be8b569b071f3c3f687f716b62d2c3b285530f9128765a78b5f16560094011801f000a2c8c14d8a1513422a046ca8b4b1b0e15d403f8547137a2bfc539428b835e0c946bf843502262c94596801d05060134124811d0236037c02c80250046008400f8001051628740af8d83167e366c5a78d991b4226945498da916d6363459d838b120e28cc5ad899b14f636b45a5853d0ae936b629686991026165c29989730c961bac5ab4da9920a2cec1b88da9079536ae44889489b530fec5a38da783c20d545ab8da592ee2d9a6d1c52d0f391bf637e85410c953686011802114622c046c8c38b1b222cea6ccc32500b62cac0018b2304ca28146cc8a069b3f192c29987c90eca36764838b5a9b370c9402d8b2b00060004591864701ea27444e98d99931a264450d89bd1b130b3c2cf807e9b0701640d78001064a35fc21a8a1d02be0a2c21b8249023a046c06f8b2b004a007c0028b2301d609545a78b5f1b062dac6c4807f137a264453989130a8e2c244cf8a7f0aea365e5a58d958aa6364e30a86810cc536260758b4f04aa2d7c1458249023a046c06f859f16c61db44898b01161226944cf8b1514fe361c5a585531b121f344a588af16dd362637486ed0cca1a1c5ab4d83969e2d7c6bf84371656009400f8005164636145a58d8900fe26f44c88a730a8e15d453c89a5162a363c5a38d830dd235da6c4c05b00b22cac0018d8714f2269458a859f1b1e0b3c5a38a19131227d40f286ed1b05361e012801f1b0d360e4a5896916dd287614583250492047408d80df00b62cac0018b2313c627944f48989131a26544dd89d1140a287403f82cf1b122cec6c18b3f1b022b144d28b011b2336344898b6a9b1b0dc420083ca9b0728ac4fa828b0492047408d80df004a007c0758255169e2d7c6c18b4b1b1a2dac4898b09133e29fc6c34d8d9b1a363e0f0835516ae25f45b34d8d80b601645958025003e07941ad85f30af229e44d28b151b19360e51585531b0a2dac4898b01134a2c546c683551b062d9c43e88030f95363602d8b2b168e0d6c4418d271b17258c5b74d898492047408d80df004a008c010801f071628c451989a513362b1453d8d8101d609545a78b5f120a2dac6c28b4b1b0f15d42e885789b0b154c403868d0f9223ec3314d8383c22d5c693868716de1c5c3324d818006000459180f504ca150444987a89aff016c02c80030002057416689e915c628726becb17158935ee06c841912ea25cc49e86e70dca0e841d3807311fe0ddc1ba82370c82006c28f8051028e052c0de81f89af3034c31f4d778c2a1a0c3304d75950a2c3c5354d738f361e642e3887100e5359e2f48d669ae322ec2f480929adf0b8c4224d6d909220d26b5c26b10121f226b4c8a110892b4658b8ad09acf0d040494d658ee2006a6b1c2931ac32b146afcb171419357647f84470d75356e16984529ab31dac4804d5781e203bc6a84d55947e354e5778aca9aa3096c12e8d219a42001a6a7c2190f3935360b786ba9a9703ac1d84d4984aa0eba6a3c76d1201351636b80729a870dfc1c0801a9a8326ec69fc061135f26344d74d3d90fe1eaa4c3c987000d34ee0038061130e2c3c4d64d39875e34de5808d35962e28e2699c07f0bfa26e45878a8c9a632b143d44d2f90d621a40394d2d8e4a1ada695c37308da1142694c8fd1a25349e25189489a4b154c32f4d238a92144a690c07f13162c444dd4d1f937601fa68ec50d1075346e30f86210035346613587c89a2f04043314d158aa6344e13887c89a231e74687c9390c85343647e87690ed6006c06983a5127a18fa685c0d30c81342611a8377072a006c29386409a0f23fc30c861b01b2006c682c22d0745340e06c86409a0334146448c4f1a0233c41f183e507a2307460089031a06320a682cd0518be335c1ef89130f9e33b43ef87970a5a326a682cd0107a20f7c1fa83f707d630cc60c8bfd12063164681c23b01b20e8a680c9130f9e33b43ec87f10f2e14b464b4cff98861f646234cfd87d6313a67dc3f5183133e606d80d900e62eec5e383dd179d33de334863b0a5a33d667a8ca30cee323a67ac66d0ce2324a679ccf1189e0fac6194cf187b20f7c61b4cef99da334466c87d119c533b66768ccb0fb2333a676c7d30fca335a675cca50cda32fa674c029016206440b8808100e5) (ReplayFast.packedGroup 6 0xa2c59b811d035e053406f83a9075a01f45b587cf0492044c5968b25003a09845af8d85009e2d2c1ae8b5b0fce2d9c4be8b5703c22d1c20e836505790d760898b25165a00746c2804f03a237045a3841d057a0d746e842618f9e37045a3841d123625fc3468b670fb62d2a03ec7cf166e09240898dd914a22d7c0e881e116ae01f447d876516b61fac5a585530d0e198a03ecb5709aa2d7c3e78249029a2cb4592805d00b22cac012801f0006000459187c90f8e14cc2a9855b10fa2d2c3f88b67115a22a40498b6f0e32073c4a484cb162a10bc4d2815d14f2278c4f28573131226345468a050c0201f41304dd98f9e09246e3c1130fa61f7c5ad8b4b1b8e29465288b46890b1214039405b85162cdc124811b035e037c02c800300022c8c02d8b3f01ea27444ea898d132a2794504815d04be0c9c1928dd7167624146cdcb6b1b7628c44d28a451b35375e1b883fd0795016e145811d023606bc06f83ad00b62dac6df8dd583c236c26e9c5330cc537465968b250eca246c3e484f50ab6195c0e780929b9b009400f891b0d121a344b4897f16ae2d2c5b78b670bf6361e443857912920b3c53c4a73882e246a02dcb37169e044c02d81e116ae361c1248a7312062d6c6e68b250c2a19fc36e86610cc61c542af8dcf8a4e18ea6e6cb4f12062d6c6e3c1e11b862d5a6e2c87f10ad370e34386151b4314b436e863a94e736545a58a73004a007c3e48533086e15d26c3c025003e36845af890316b6205c4088b4b16ce2b6c4898b6f16121c5c4cf8a7f0aea14cc30a866695b7221c489894906b72c04167cb171629016e5a38b3704920164000805b02ba27944c689bb14a22cac591835b1b4201fc12e8b5e80b72d1c59b8249059e016c528cb2d164a0074481890514a22d6c59d804f0476103c6e34a738eca2862528c903120a2d6c59d823b081e0aea02dcb3700b601645958b2306b636845af825d00fe26e44c489f51456294456d81e506ae017402d8059120624145ad846b102e20446e6843916962d9c42b8a4f0bf623844d18af286b736845af8dc312062d2c5ad853b1b0e204453c8b67134a222469842cf968e2d3c59b8249165a2c9402d805916560074002800316460c944828b3b081e0d6c6e2807f137226ec4de8989131a26444fa8a1b140e29cc0f282cf04c2240c5ad823b1b9a0adc15d8365009e2d9c2b3887f0a86244c3d48d7d1601373640b881116962d9c2fd887f1226237c6e5cb051b932c1c5754dc78a5a120c3cd88fd073d37164828b3b166e244c584899f14fe361c5a58dc31a1b2c9400e890316b608ec30a86810a5a34343cd4dc3902e28626dbc53b0f5136863ff8a1992062d6a449ca7f15de2c221adc32500b62cac0018b2306ae28ac4c489b91406286403f8261059e0d6c2d3c9a51602244a1adc893158a1ea4299853b1b262d2a145c11b01be0a2c1ad85a701d62cfc6db8b6b049236845a183790796101c5a38dc183c236fe4b98b569b43363459d8da1146226945228975168e078422d8b570872125c6dec96716dd36de59f87cf04922cb459287f30fc21fb43fb8b6716be2d6c5a587650f921f1c2a68551115a024c6d983cf09722d1c0f0897716ad36ce592801d1b530df41bd801a9b072cac0018b2300fe09944de8a8995fe281a2d3c35b0516092408d81af01be0164595800116462d3c2d38b6b15122cfc07a8d8d13a2274c4ea8b3b131a26444ca89e5137a28240ae8dbb146226945228d8300fe0c9c6cdcdb90871360e59f82490b4e2dac0018b2300fa173413286ed0fba2d1c5b381e11b312a2612485a716d61f3c08e80df00ba2cac012801f16460eb412a82511b362d7a2d3c7e11b062d7a1adc28b0492047408d81af01be01645958023003e0004591835b01d62cfc2d38b6b15120a6c5068a0f134a266c58a8a331b422d0c0ae8379143a27941e785cd131a123c26089bb16de01fc19489489b4336346c8cdbb16752a261248b3f1b520c7c02c8b2b00022c8c6c8807f137626344f2815d1b662a246d04d918b9a28746c88b42943b0de46db83ce8ddb2cb45928407079a12e425b80928b4f047408d8023003e1bb41ad80eb023a046c0d780591656000c0008b23063e28740ae89e5131a26ec502891300fe099458089a50b4d36de5968b25097e12f40494a1d86b603ac145811d023628726c0c9051675287650e84db09be244c5808a89934a291421c4a1d967e092406f8b47120a2cec1b883fb0795169e18f81af00ba0164002800115262b1437e815f13ca27a44c6899513a228145448d810b4d0d6e1458249023a046c0d780df00b2008c00f80011646287459f80f5139e27444e989d5131226344c8899513ca26f45048a7502ba057c1ad8b6b1b1a2cec6dd8a331336283c6db829a9b77008c010838b1b73116c6d84db784922cac591831f00fe36466d98da1134a36446d4c48f09b60f342038b469b23291458a8da908710d6e5958023003e2c8c6c8825300fe0d6c376c29b086b10d4509435b945627d44898b01160a26944ce8a45156a0d6c26d8db686b7016c02c8b2b03ca0d6c37685f30d561d226dbc4df087136d6296859a9b232d3c0128023003e00140018b2316be09946ca807d063e2d2c2a3829b0aea35fe5408a14943b2d3c1458249023a046c0d780df075a09541288b5f143a35fc5b58d851696)) (q (ReplayFast.packedGroup 6 0x382633d828b16ad380e4b0895d16ae19ec5b54deb967e0f740018021003e37ac09745e1929617844a44deb93be268458589db133a29844eb89a5162a06bc6f58e029c0f24a42284e05893a0eba701cd0d16de12744a484eb078b0c8c1e24d0d92ba257c5b58b67122610d43e787f1120a2cdc5a58d0d167537ae0d783ad1bd5380647b86609bd7277c4d08b0b13b6267453089d7134a2c546f54dff80fe057c4dd8b1113c937e6355874a9bd713ac18f83c516de25740028d8116d50f1602c8b2b00022c8c4a589490bc201fc4dd898d13ca057c3778b5712e625dc5b58b67119e244a002c95d12be2dac5b3891306aa1f3c3f88b371a1a2d2a001c0df023a00140758003168e2cfc0e88deb16ae0f1424784bb16de37e46fec6f5164a00744a58b1b133a2a5c48189050c962d6c59d853309060dc41fd83a1073e034c11a801b1bf71da430c85270a250f165a383c51bf325d45b543c5968e2cfc59689051676120c1b883fb09fe0e7c1e2897906620c3414e83689bef0d6c4a54df593022daa6f6c9a5162a252a6f5c97b168d37a65a184c116dd379e2058291166d379623c84509bbf0de41e44ddd873a1e726e6cd9b166d36f614b8b369b4b354c3d6400383c22d5c00280eb167e000c08e811b01be36944b98b6a9b4b07845ab8d9b166e10d46d24daf8a5e01ca21ac023003e0d543f98435052136764918450941f0dc420083c883cb267c5094005800a283c5b581e51b61283e002848f029a037c4828b3b141e2d1c4b18b6f1b1e2d0c2518dd1167d363e4918d2a94eb21e40394a0f969e037c0f0805b16ae0a2c5b7499592fe251c4468b6684c3081c17341e583c22d5c6de805b835e01640008b23092e12740ae80f513ca2c444e84005969e000c08d81af01be01640008b2300b62dac0028b5f03ca2cdc13083af167e03d44e8898d13ca05744ca8b47080e283c59d89071bc9283e5968b25003a36346e8827904ee12e468d80930ab61a0c33149f58eca1fec3e24995885e008c00f84d503c2363c5ab829112ce37ac5078b3b133628cc6dd426183ca2cdc011801f147228f44d2899d141a2c6c14882971b1e2d1c1308ddf16dd09860f28b370046007c1488d8f1bcd0796404897316ae07845a3841d1be5001602d8b6b169e000c08e811b035e037c02c800116461e841308b3f01ea37a44e789d113a627545b78989131a26444ca89f513ca26f453a815d02be07944b98b5703c21bbc5a38df1000a2cec44d8dbb12a236461678a3083cb10bc5a78de916de2cb45928059165636745a381e50dde00142e6889b0dda25441368b150126269425c8a311ba23642002cb2b000a2c8c03f889d12a22c6c4ce8ac90f561ec42a187db1bb9367620584d503c22d5c3448ded12362cec465c8151b390986011801f075e28e44d28a0d04c22cdc6d7829684c30ebc51f899f159628e44d28abf14f20094011801f04c21eac6e08b47083a373440f881510362d2c5ad8b670af2232c3c14df38d06246a6f5c689164a00741b88d8d08020f2413c82771bd537c62038b2506e236346e8833d04fa0814278839e9abf357c58a4def92fa25244438b669bdb1a242058b25003a0dc46c683c904da09a46f5c4cf1a361c643304de992ce2d5c0f08de792d22d1a6f2cb5b1bc71a0c6f0c7fb1235377e4a488cf1bbb25fc5b34daf8fba2d9c4be897f1b5d371e30a866294f7248435d405b969e000c08e811b035e037c02c8b2b00022c8c02d8b3f01ea273c4e88989131a27d44f2815f1b8e2d7c48189051b362d6c59d8b370eca18541b88a7b1202269448e8b1516de281c0f28ddb8dde252a503c61503c2281c5ab4dd98dd219826e8c37107f60f226e3c023003e366c59b87e11b7310d414b4d9b965a2c9400e8903120a2d6c59d837107fa375c11d8269073e0e8c244848b01a601cc00d852f10ee1da43ce405b80b62cdc53d8d29934a28e41d74a7b8046007c506829714a31f843fb8a099b2e2d7a502c23b073d016e5968b25003a0ebc51c8a3d134a26745808b1b12261f3c02d8a0516be09ac68d8a09168e240c4828b5b16761d9411d840f09061e641d3887710f2036c0394a0983c22d5c1458b6f140f252c374807c940b244c3e787d90fa61f7c5b38b5b1696241459d89e38a5a08ec436879e80b7244c3e7811300b62d7c52881e116ae0a2c5b7890316b61d944a4835d90fa1f1a145c7170c2a01f633f866080b7244c3e78dc68007037c145805b01d601f400142638c2e098a03ecb3f166e092424783cd081601f45b5400381be06bc08d811d0516016c075835d0f9e2cfc59b8249004600844f18b6b081636341e683cb167623f41bc8b431b720e2c0018a3116be26943e38b1510fa255c4a48b6e93c70a2c02d80eb167e2cdc12480df00f90d9622d843886bb2cfc59b8249004600841ae8b6b081636341e583cd16760de42478b431b720e2c519899b14f60d940018b5e86cb36cc012801f101234a4299854d0aea2d2a001c0591656008c010800300022c8c1c58a31134a29145498439064a097c5028a07131a26444f289bd02be1bf403f435d967e2cdc124807c84c71b3435d407d920a375c59d405b85162cdc124811b035e037c02c800300022c8c5a7805b00fa2cfc07a89d113aa375c4c6899516762794504815d04be098c19383251bb2366a03ec05b169e) (ReplayFast.packedGroup 6 0x29844a584e70dd21164330839f040a346a6f7cb4f0242047400180df1bde12747184def9c6237bc59d8dbf133719a433c8b4b0c2a35dc374894b1632266c550890716b614b431d86c30da61abc5a94def8cd2008c00f898d166e37bc5af8d9716ae25f45b3835509d6297453089a5133a2c545088e2905361fd45a54def931a2cdc12a8e209b3b37bc4be8b1516ce26941aa8a5d09d526363348e0b169619e46df405b8df2253a02cc61d16a5000e00181af01be016c0758b3f078a26345b580591b3a28661fc83f107ee2cdc59d8b4706e20f4450c4d9d891e36745a38d819ba236026cec01f004204bc4ee899f1426123c6ce8b3b06e2366c59b8e3504920f3a71ac023003e0a5c3e787e10fee1fcc3f68b5f16962d9c5ad876510da381e296879680b301647038b469c1b21cc71a4e079c0e0f441fc83f1166e2cec1b88a1989060e7c11d8a189c0f008400f812f13ae269458a896316de252c4bd8e0c80b3008400f83f7025e275c4ed89df134a26744d08b1514c22c2c489805916de257c5b38d9b0fe62cda4c6c00300b60f140758b3f01be26342478a0f167636c46cec48f029a0fa4701845908662d0c1bc8d9c931b263421a4d899c0e14f46c48acc931b037c0d7800300b603ac59f83c51319394644387a89c3f120c1cf4e078f9e0924138881f16be2d2c29e87ac931b36c44c683e907e62cec59b8d8d04e22d7c703894b1bde383637a8b569c0f09c45af824916760dc41e88b15163626944ce8a5d15622b2470384e912e625c45ab8b670dea221c3a788d50f55381e22c839f047625c45ad8b671bff221c3e887aa9bbf14f4325498d8042007c09789d713b626944ce8b1514c226326e6c4b11bbd363e13887c694670de42608e0680b30164275498d931a2d1c4c0896916ae2dbc4f2c6f5129526362758059086b25745b7405980b22cac0008b231296252438386ff064637fa1e2c6750cde36fc5b5415d8ae62d2a02dce0d146601640d780011646363c1d480f513a226344f2815f02ba2d3c00180df078a123c02d83d107e20f241b88b3a80b7000402c81af16460ea407a89d1131a27940ae8433091e2d3c00180df0042007c0978e0313be2cec4d083711ba22c2c1e483cf168e244c1fe824900b61f3c59b8b6f0fc21fb43fb843516be2d6c5a58b6711521d946c5c5530f890f161e283f91b990f16010801f025e275c4ed89df134a26744d08b1514c22c2c1e28b471b16252c3778e1e878b139c275845b16760f140028b6e878b0f144a44e0d946636ce7068b4e946701640d780011646363c1d480f513a226344f2815d0006037c5b58a33091e10cc5078b3b1b66380c726c3e91b61390e4a38e33859e2ac2701c0230042007c097838b1c8627626d9c00100b206bc5918d8f075203d44e8898d13ca28cc06f8b6b02be1a9c5a78db31c662d1a519cb6b00b206bc0008b231b1e0ea407a89d1131a27940ae8b4f0006037c7018a329c1f0cf40494e098ea236ee4ce8ab4946728cc4ba8b4707d20fcc59d8b37141e383c5b789591aed28ce010801f025e27644cd8a331b762cec6c68a0f067a25d4217895d1c11380e5b58059035e00045918d8f075203d44e8898d13ca057c353815d13a626444de8b4f0006037c0908e031b67101c4c089691bea2d2c6c9854b1aee179c6d9873309720f22701cb6b1c062d3a725c5330f51380e7018b6f168e39347254e4f84923632726cb2b164628c451989a513362c5452f8949129613ac381832300fd392e4a1842f1b762cec6c68a0f067a38262678deb839a35da6c7cb4f167e37ac5a38d8f1c11392637c874f1c8f17544a34e458036034c05f4dbd8046007c3e7881f1b79363e247814d12ea2dac4828b3b12c6363c5b784a31685390e5898a329c8324bc35f4e3f8e1a198271ec9031b862d6a560cb13158138d643a80729c4734d45064e09800606bc06f8021003e38241d58e23025e275c4d28b1512f62d5c6c5805916560004591894b12921be437783291bfd388e6fa8b4b0cd2388c708cd930aa62d7c12a8b371c22107448d4e098006037c7048e351b1538ee0978e39961638de55d89de9c6b34a41f083d707ca2cdc59d8b6b1c1f009400f86830c2a35dc53986630dd21f3c40f853312962d2c6c48b1e9a53008400f812f1a52275a704c0df0242383c5b789691c122daa707c6150cd2383a711cb6b0cf6387e4bd8b569c1f387c3304df58cf219f46fa8b569bd72d3c06f8deb1c1e388c719c05b1c63380c5b74e2f9afa2ac2716c8871291388e59f8e23169d38ae296879a9b2f19e46cb4e299bde252c5af86e91c4f154c3324e2591221ec2711c3dd1c1a2dac7018b6f1c4335dc70fc6e91296387658d899d147a0eba70dca391c2b2c5c52e4e0f969e37ac59f800301be0eb470a8e0e9c2309246c28e109c3326745824e15969e053470a4e178c2a198270acb3f07ba1354592801d1c062dbc7068b6b12e62d5c33c8b4b1b2635dc2a586e9039a252c26684d1162a248c6a18339134a115452e845909cd384e5828b0714c138465af881f04aa2cda707c14d1c1a2dac7018b6f049219a41ee8b25003a25cc5ab8679169636146c98d7716be152c374825512962cdc58a881f134a29cc52e8b3b09ce116c22c8b431246350c2284e0d8cd219ec33e8b571696185436e863b0a5a2862705c81f14e5))) (q (q (ReplayFast.packedGroup 6 0x277e0008b330832037c5968b25003a03640a389df00a2341c6bd863e9433106448d49df8832246c06c8b2d164a00742c68d7b0c891e8e58b8a928c0b008c00f87dd023b0d5414d400383a20522000c00116d6000c0758b3f14320472256c07f095a26fc5718a568a4b08ec4088798823b000c0758b3f00022dac08e80df0f462d1c2928b6f09763602292cb47165a2c9400e8903120a2d6c59d83711ba20fec241848f096e12e41e583a1073e024c06d80d3040a08f46fe801b00e62d5c29288770dca18142e547a3800603ac59f80e900022dac08e80df0042007c6cd8b370f462dbc4b08b5703c204bc4ef89a11616244c3f9895f16cd1e8e3d18b5712ee2abc3f98b668f47008400f81e10dea04bc4eb89db13ba277c4d2899d133e26845498b15156a284c585864b13ca251c7248913093e38d43d18d8282bb122c244815c940f1f6426fc53d0f5100163b38900800700045b58905169e00045b580df165a2c9400e8b3b000a2cfc1b88003168e37441fd84b709720f2c04989031b362d6c30a848307420e7c06d80d3047a08d400d807304fa1dbc2aa85250a25000e59d8005167e0dc45a7800116d6047400180df0046008400f83f71b362cdc528891316022c2458589a5133e26845228b151426277c14d8297025e136c26f8249140e10ec6f483ce955f0fdc0118021003e244c5848b0b133e268450989df0536369c09749d38ba6391a4ccc639074905764398072800b00045b58b3b169e047406f8005168e258c4bd897909062dbc5ab8b6707ca057448987d90fe228220aecb250042007c00e8b0116122c2c4d2899f13422c5453f89df025e05744a58947091e128c443888116862d7c5b1892306e6113c3b682e31a3624024cac025003e1fc46cb47a586e611b41cf415d804a007c374873f0dde2d4c30e86610cce1a04299815c800b00045b583e5169e047406f890316b600140f08b5712c225dc71e8b6f16ce2d2c24e87f112262c044d28b15140d00160008b6b07ca0474010801f025e276c4ef899d1342298458589130f4a2dbc6868005075b0eb427547a58f9e007c010812f13ae269458a849d1a52252412487a510fa2d7c3b287c6886b2abc1e2c07f1332270a000c00101d62cfc08e80df086a046c1e28994932317ec3a743c59322283c6c6848f078a2d1c4c0896912fe2d5c5b78b670dea279458a89a515621d3c2fd89d2878b0fcc59b827116be36fc247897112ba2d9c5b783c513a71a645a54991932226567268b3a93230f4448d87cf164a009400f8a0f1b1a0dc4247833d13222cdc1f98b47130225a44bf84f116ae2dbc5b3839f13ca081458a827d134a201c53c8d9893231f3c012801f1c1620245a58d8916bd135e5628b1714f110d608e80df000203ac0748dbf167e135c48c8dd51b62007c010812f13ae269458a8435141e0f2459d83791c06116c5a14435891e279421a44d79baa007c010812f13ba267c50989db133a2ad44eb89a5162a2cfc26b8b4712d225fc2038b6f16ce246c6e686f51686252c3a78947132a12942fd88871b0636f45a544d7803e008409789dd133e284c4ed899d156a29844eb89a5162a2cfc01189911676380c22d8b4312e225741bc8b6716de1bd44a5874f128e123c24f84d70be6221c1e48d831bcd2646011801f141e36341b88401091e092448d84e70f9e116414b839f05422cda07ac61d1c7d00065a7811d01be000408d868301e90f16012801f0bf61f6c6c340f581ea2d1c4c0897f16ae2d9c07a8b4707a2009400f86151aee198c374891b0a661f3c1e28b4b0bf615d43a7898d9b7629f21e2c807103e2cdc1f083ed167e37c459d40f5965a2c9400e83dd07d20fcc59f8b3b166e283c6c6826d04d2346c33186610bce073404940598a12157a000cb4f0d0636c421a83c50366123c5a780df164a2cac00e80011646125c24e849f16862cfc07a8379141e0f244e983cf1676102c4c88249166e26f44c6807f134a016458a86ed16be09dc68d86630f8236ce49189008ddb226c4a343c5969e047406f83c5168e26044b4897f16ae2dbc5b386830dda2d2c2fd8025003e18546bb86630dd214cc2b98ded14f1266e49589008ddb35dc6c986e90bce252c58a8b1b134a26745068a3d0dda266c59f43c5878a10d26cccb4b1b2f17ec2bc4a318802246a50ec6e912950f165a7811d01be35dc3748021003e252c58a89a513ae3704097411d878a047250bc86f00e528465088b0c823b04746d98b6a94230a5c090c9a3142d04765a7812101be04745088b468f63221c3d84a118cd226044b4897f1bea2d5c5b78b671696365c6c9854f1aee2d7c29986e9110e251c58a8b1b134a26745068ac90dda2cfc70887af1b7a1f7448d841d166d1bb620386ed123609246de499b9c220eba465cb07142104766f78b3f169e048408e800301be000459188cb036603d44e98991137a38c42478a0f167619a45958b23093e125c03f8b430b9a0de450e83c90492102c59b898d134a2c5402c8947113622345af8b671b2e366202cc6e90e060164330498d8046008400f8a0d14620a4426b838a919738c44c68b3b11962cdc4cd8b5f1b2e36fa6cec1cd067a133a4cdc98d167636744cd8b56919719a420588cb123526361b88d8d080219a448d87cf04922c94011801f003a263459b8297141a28444d2899d162a) (ReplayFast.packedGroup 6 0x195c6844e4596ee2cc44808d590ed23912775c08300ca0dcc2278d5905cd3ba648e8615010602045bb806500c62cc41b889011ab21d9c3b482e70036034c08380bf02ea130423c844e9dcf028404f83d107be0fdc5e38bbb02021a140a44ee58202367a771c42501b210aa770c1e117753b7e28a86409dbb3ab44804edb92062f8a76cce9d101a241c5f14ed797962f1c1bc84509dab0294051893911e52676564899d1636251a769c08300ca00643b9884512020de41724ed186f60b92767c0a5013e3b362a988070d1a1662765c68d12353b260f0874a9d8f09543d54ec58bf61d22761c49d1c3a2c8a760cb1b147b2c1c51e4ebf96363af65838ac89d77247c75cc86310753ade443888117ce2fac75ac76d10753ace0808148934339ec4d08af09d6301945988209047d3abe54d8abb14813ab600a80170eed35965bb8b310ede3592755c0a1013e0f441fb8ea982922eea6ddcdbb16093a9e1aa82989d4b028404f808116ee043408883ff02953a8e3d18b009d43020403180bd02e53a7e075864e817302045bb80b902193a764828bf2934b2694549864e9d370b9410a883a9d330d5446c4e978146027c74ac40b1c413a4e44089469d231b4c35b47818f022eec34e8e709c7f028c04f83d107ca38fa3c0c7811d1f240c746c95d17e53a2e13b87cc99f309dc3e4478197d62fdc3c0892117b633e45ef89731ce133e63778cf917de22044a38b15134a2ac4738866912ea1a645e78bd31cc707844c847818f021de4033806512062fcc4b8887b0c6a250267cc9711ce1299e491892117962f6c509c4971bb51e067388e630f021a545ef47818226116432380c1010602045bb806700ca018c598890717860e741cc839301a611e4241863502e204345e58bcf03c21e0448e8bf7099e125c1e489e519f2268e59084e7133f268c533478183c21a645e9890717861e043348a13177e267c37486eb1c622f6a509c0a3013e245415f499f8fde010c1f9812f13ae27744d2899f1526284c327829701d609246c68bc69d1314f4743c8910f513a1637a89469d07078402183f3025d3a066a58bba9cff10041b8839e9cfb17ec46b4e7b8bf6238273cc0a3013e102c15f4e778146027c13882b49ceb22443d54e7387f2244a3c0c7811ce3240c5f945178a2e14d42ba4e6f8dd21ada736c0eb1cd312441d84e678142027c0408b7701b20e8c0a0837706e20442730c6c30a2a190a69bc2550f5929fe69b83b090370dd41bb801a8f03206c5df8225178608643c08e611cc61de433486990d2a1a745e98bdf17761fbc0218e67018218d4734839f09062f3c1f981e1025e27744cf8a7f0af217ec735c97117dd39a6033806511f20e4c4a0897110f5399e1d383a3090611e41b88bcf17962f1c1f981e1092203ac1d8812d1ccb28e458b89d69cc33984731c68317ad398620c8bbb08262f3c2008bc707a219a407586990d2a2f4c5ef87ef0086078409689d713ba26944cf8a9314fe193c2bc86f50bf62fdc72fc95f17dd397623c84ce9b9337244ed481b8432028c04f881b17ce240c5f98809057e105c72dc9071785396649086b6818b076c062812893172c444c54e5783be35066a0807e90372fac40d8bef10fe1f4410c86690146027c48189070f022fcc5e184170d321a0c34a82b517a62f5c5ef82490a7a17ec3d58e5589ae15c2729c53d0bf6393646b8ae71a632c5c698481b8432206a68dc8911a3539260ec849b09d5206e051809f1206241c5f98bc31036105c15f4e4788b6139a4d6c9ad00c1262637486ef131138fe15e8271178d2b961fc8bbe93131adc5ed49879312261a44fc07f113e27045568ae49c7b0b1c16586af02aa056c2d0859d1a7538d624b894c950b2c3c5424e318c2e1aea714c0b70215388613882bc890b121c2424e118b8616fc3cb4e0384ea1f226feccd111921f9c67785531939360e2ad8d828dc71b8c0394dcd9b9a37d460f87e9192937d63fa87e7184d37c664f87ef19a537366e68cce9bdf2d845ae8de98eca1e6a6f3c3ed008604ba6eac683195d373664d87ef1859371e6e38c970fde30a26e3c7d50fae307a6e0c91d1242339c3778cba9a8b1b646a24dbf923a339a6dec483074136c62a887c49b4f23ec3204d9f8d0a371a6cdc49109cd1486290879a8eb71d6c3224d998c72166a6cbc361057d362613483ca9b0f2bbc53f4d8391561f126c0c2490f9935ee13b83ca9a5314b43224d1b893a2522522c2490795277e4d28a930c950a461488b6b148a277c59d890716b620544ba8b3707ce2d1a4efc91513bd29161e880011666282634e891a8e8f269456287ac85232dac5228b3b00022ccc4838b5b0d3a25c44ae897312ea2d9c5b78b57168e28245a786f505221d1c48d4d0d8f2e24e431d4747902620543fd8b4b166e2d7c335853d0c0a192c3d18a0c85231bd4011801f081a108448b8b3f166e2cac24e8355162a2c6c4d2899d141a29745738a970536181414884eb0fea2d7c1248b4b0eca367c3e3852d0e8e21f43cb8d07908e2372504cb4700022ccc34e80df165a2c9400e8d771412246c409881500a205240a38197038207e2504c0df1aee1ba40008b330046007c2068421167e2cdc5918355162a2694506829b0c0a1fd45044b2b8dea2c8e24e894a955f1bd44f28a579b5a192a528cb07152d29160008b330d3a)) (q (ReplayFast.packedGroup 6 0x136448e8e4512c22f7c4e18f4117ce2f6c3618e5f0f2e1ff43dc8bd31e7e275272fc4d9123a39144b08bdf13863d045f38bdb16622ddc361852d0a4e18b45e9890113aa197c33087b9016e1e64104801a93ab397c4b08bdf17ae1bac4ea8913120a3a945e14f41810a228c04187a1118a24744608bef09b22f6c7228b770d861b745ef89c31e822f4c7a480590c5a197c5eb86eb0a7a3bac777864a9e93242c3cb879d10523d1e11d8f0c9e832474052809f00ca2cc45bb852d0f2e1e742c988171d6208fc7a0850f1a1224027a0cb3116ee02142b2801b0c2a0ddc4804eb1840e210a4e1cb3116ee19b433b8bd717a6185429689010f2e1e7468488171d61228e43e8bdb0d8621b47a0882d114622843b38bf717ce25c45f9897717be270c33b8bd31e8b203c70349c38dde2dcc051809f012a251c58d8b19162a2c1c5898b1715922c145508ab10e921d2c7a2891307a21eac3d486af0492174428385ad034e16945458a5b138601fc1298bbf10220af27a2c7cf0fbe1e5c7a1c52d17a53d06436887d09b22f6c050809f0d863d043b287f911521e5c5fb897112f225dc5f98bcf17be1bbc2968639128e2f4c58d8b150cee2c1c58b8b0515621d2c0f08bbb02960f4448987f7120a2efc20a8bc29e83020c042895f118d3cfe30a865e9e7b1d9411d87ff0f353cee24b89489e73247c41d4f31910e14f4796ca57128d3ca607583dd1d3e127475783b0817302e450744d98dba136278cc3b11aae0eba4dec9bd00fd3c5e29e865093771fe43cb44d98cd22f6c050809f0d862f7c31a8f1913760504342869b0d3a0f445eb8bd317e61bac26c8bf71cbe27544894ed3978610445e749d5960a2c1c55a8f1689b31a745f9868517ae1bac34d8bd3022619a436184d913aa2fbc3f88f1f1dd5275636186690dd63b4c4f281b3128e0cac43e8b73012a3b543e7891316062c045898b1715422a4c357864b0bae02ac03f89bf15c625e44ea8bcf164603ca769cb1b162a2c1c58b8a97160a2ac432589130ad61d222d3c5a7162926ee5ef86270cd21b0c5dd89bb17e61a643418bd317ae25744b88ed197ee1bac041806516622ddc5f785fb0e922ad455c8b0715762a5c58f8e9f0c96251c7498bc70a7a21f45f58be7123e1db47698901108a350c7684f238a7a3c763258a9915972bbc56587a8937726ec5fb8bbb0c662f7c33486c31e463c743408bd70dd63ca45838ab51e593c8e3348f3117ae1a047918bd29e6f0ec45e34f3592be2fda798cb05160e2ad43758f2d8e96078478d4f1d921619a45e986a51cbe3c7448949bb977618cc5ef86690d861bbc4dd868117a63cb455c8abb163e3cc2799c7f712253cc63778f31160e2c144a3887d1e662fbc749890317d62f8c75dc7671d753cce76a87cf1226240c1fc8be310222efa798c6c3156a3cb6775874b17de07844bc8bce93772f7c377890b177619a45eb86a50ace3ca45838ab5163626ea794c0a5013e2a5c582864b0a6616543e7891312060fe45f18817177d26ee4f286ef128e0cac5b980950e961d240eb89d300fe26ec4dc8b11161e2a1c5468f2916022c5c549864b0b5a141c2ff8e930b493ca63a581e1179e1d244a38f2d178e0f944898979119a2fba78cc0df1e322fdc79484d98dde19a45b980950d86044c342869b0d3a2f5c5e98bf30c9e2a545498a9b16262c5c55d8aa115622c0458f86af1dd61d2c3a489e5128e2fbc0be81a713a621f41958ed500fe1f3c4df891315c613644fc81e29e533c645fb86ef01be19a40408b770d862eec7948bd7021e193c5498a9b162e2aec5588b1f1e5a2fcc3a581e11e5f25d45e74f2d814602844f2874b120a123c0f08bc3179e120c1fd84fe9e532eec5fb86330cd21b0c340868317a62fcc49e89391e562f3c7948f0c9e57028c050897917de1fc47758ab515722c1c55d8b05163e244c4a583d1091e13fa794cee71e42240c3e787f717c61e7c11d8bbe9e4f38cc3a54f258946252c76083b09e3319a43618f190d021a143418bd317762fcc791cf1d1c13397c4af896312262fbc5e78b050bf607847044f2183c21d2c78fcdbb12253c767738f1b92c62f3a71fc3f91c7e2efa72fc7f11cbd3c665eb86eb12c62f3c5eb80df0cd2193c5498b17156219a44af87490e962fbc0f085fb17761a6c5e94f179dd6397a78acabb15713c4e0408b7701b2034c0854f118c2a3492787c59317a53c364828bc29e171e5c3dc8512934b037c4d28ab09e13028404f84190d3a3bda755c1e11d3e3bbc3a54ea587be0fdc7558bc7177603e406c8ea49ddf1e8c5584e459c8a021404086d30dba1cba722ce451ddd3c1e75f87ae9e0b02045bb8133015e042a781c8d71e032c5477fcb1715cd3bf6462883a9df70dcc2284ef98142027c1e883d907ca2f0c5dd86851def03640a54ef59d26221c5f58be7125a351a779c0a1013e0404778c40d02913bbe04280810da61b743994eed90fe1ea2775c5fb0cee1d22722ce451d1926864d08ab89c8b242c481890517c62f0c4b189391c893ba606983a49c8b1c84774891d0c2a028c04f808316ee2cc472286591dda24046ac87650ed20a0400d80d301f619043c3878d057210ac1d14e45923a185472287671dda2402722c91d0e42185404080631dda39140ba847912b23baa776c61516ee2cc447e837706ea006c293879d0a26) (ReplayFast.packedGroup 6 0x3f6e29987c49fb33c0446c4fd780961a8c0a44fd59b5a3a7a7e9c6a312353f46183844e84b7096c3d54fcf9122251a7e6c2e3089d3f2e12482bc9ea70e047a94fc98a96197a7e3c61d12013f0e2998fc29f8b06ec0c781f69f8717bc2c94eff91ae2b1677f8ac49f83207c7654ac99636221c3e88ac89f7f207c48d4a178a561e5a438c871142d3b7605e8edc94df2c3c5374fbd925620f27ddc271078d2b265838ac90f553ee63f48e989f6f128c21d4fb59a4e25247d9c497189d3ec613b83ce9c2b01bc036887a9bd7185c74844cd839237aa265c4cd011a132a549c3dd03c23a7c2738e1515253ebe384894a9f5b3c0c6934cf98ee233e27d5c0eb0ce619427d4cf6d12913e9e5648b07163625227d2c12b02520784612804319253e8e2ae85e30bd223ca371c6e70dca01ca370c6e10dc53e8627c84f1078d3e7e037807109193e760e684ce9f3712e407e83c89f33249c4978c789f2f32f44948c6a9f2b00b43cd4f9387b63e4624883ae9c1f00f47074f8f805200b43204f8d901a1e7a7c5c6150d0618fa7c4cbb301253e1e0e486669f0b167c2ce82c91a8126e658789b89f0732ec34c8c9082bb2d740ae8c409f0300a401686429eff13041e74f7d90323bd27bdc35511c13de65f387cf0fb63bd45e94f0f814a027c299853d1e1d3dde1cd879a90372cc45bb881a9eeb1db47b9c92b1075342634c8d089ee324bc7b7c37912012b0e5838ac293b72c1c4ed4f6d95962c727b5c35509d529f65838a7c9e231a047884f6981a60e82521ca6914853d9e11d82b49ecb128c2488f639e362fda7b0c08100c63d7e05d81709b532cc45bb8da89ebb1d947adc37112013d665988b77103624027abc6d309b13d566b28e5117cd3d4e05a84509e9f123c27548a390fe2faa26cc8a317c613647384f419aa62a6277ac0a5013e2ddc04285990b36147c2b24ee18a220e0c4804d999a86298a58ace3d10692ae64488bea93ab2efc40f859889b31b745ef88a317c613645ed8e4500c62cc4033893d126624e44ae897112ea2fdc5f78bcf0dde27545eb86151aee3d047a7865f0a662a5c5f38ecf0ab214c432080af02663c1420080dc952f1f447288ebf129527567a986dd17be2f6c4ae8bf70dde25d45e7897117de24cc49e84d9014a028404f86c315723bd458d8b19162a2c1c5898b17152e2a8452e86af029a27547628bd31dc214cc32a864b01be19bc5dd81490286245c6cc4ee1814a028404f85930b3218e440f8bbf06aa13ac48b814b1dc13b163358ec49d6f21f475b4ef597b61bbc4f28b2b128e125c4ea8bc717963a841bc8ef495731bbc55c4f538dba2f7c5ed895d17ee1bbc4ba8bcf12e22fbc49c8933127a228c5f184d91c8a1b0c1e88f4f17ae3d4c7aa8bd30cd617ec3a48ab995662ae45898abb15422c7c35789e5029a27527aac3d1014a028404f85930b3218e440f814b177e0fcc5dd4f5397c614cc7a98be70fa2221c4ce8e509ea70f440328b3116ee021448d8807101215745df801907e60f9c1208f519776399c5e14f4f8c2a3d0432f891b0f9e14cc5ed86ef12962c6c58e8b0715de2b245768e5117ce3b3c3dc87b510122f4c41d8bbf17d60d544248e7a9e9b3c245e14f4b90fa20ea7a4c87d12913cde24783c69e571d9c76bc92d12013b563fd87c69c9719f44894d09902636d2582c88717dd28e63e787f11b6a2f4a4eac48f093a125c76b48a389b22f6c72288a31a122fcc49e893313aa2fbc76a89770ff2203c408895f12f21f3c5ef8be717a62efc5fb8bcf0cee1bbc1fa8913160a2c045838b1716362a4c4a58f411bbe2f5a4eac6dd13aa2f4c51c8bf71a122fcc26c8bdb0d862f7c6da87cf0ffa392c5f34a39927224cc6848bf309b22f6c72280a5013e2cc45bb896112c62f7c5e7852d1b6a164c3e788170a662efc1fa8a3917ae1bac336864b1c133a8c4894a398a5a18542a586610c8202bc00d876b1ab208243ce49d59a122fcc3f88933114613645ed8e450d863cac4b0896317be2f3c33b89d50c2a3b9c4ad86611226382424780df16022eec58b810114723cda795cd09119224f45ed86c31e561b745ef4f41891e0204031849d092e2f1c5e5837908a205cc75080b50cc13cae5fb8bf30e7219dc3778f2b130936d6052809f1b69392e4438e4a9d7714cc3254e4b814a027c377894716362c545838b1715922ac47758bd30a5a392c2c94d0991462f6c4b88bef1d762fac68487cf10261fec40a8bd317ce2efc43f897317be17ec4ae897517ee2f3c377894706aa3b4658e8eb191be350e5778aec9a13228c75d8beb12e22fbc26c8bdb1c8a01945988b770d86246c4ae8933127225cc5fb8bdf0dde3ac43168d430eca1f1c3cc8901053e083c684823e9a8714b45bb808517ce016432f8e931a862f5a758c97317be25744b880a5013e2cc45bb80850f2e166c47d87650ed21dac5e986410abe006c32f80cd17ae2eec3358ed09a872c6c28a852d160e2f4c53e87db138719ac29e85fb0ae123063b3883a9147020c0328b3116ee021445188c113862fcc49c8f41123e257446287fb0f2e1e6475885270c5a24044218d4305c93d0604180851cbf257446149c39146230449c89c29183020c04287670eca23024e1c8a317de21f45ed8f4117ce270c5fb86c30dba2f7c3778947162a2c5c5588eeb17a61ff470349c39e36)))) (q (q (q (ReplayFast.packedGroup 6 0x40de649867b180540d66638c130cf23272728c51f0b252ede7288bb6a0671dbc3e250318fd21fcc668502f86ea2404105839ea05b0e841d383750481014604f8050a057093410f82cb0766080c51f5029a05230641ee8bf8a0530fcc1ed8bfca04f035c31f81a30c3605e2674c6170ece149c321883b16ee1afc4328ce8a04b32fc33d8c0aa047301c0758c549ca339446518675181140863b987750035407e320819f0c7539161bb861b12012e6e72286d117353f1608383c89ca319b433d8c049bcb2bec3368b06972f00541bb8b969b371f1c3e6858710552ede6638cad0cde304a5d9cc3f187619b46244baf870600ec01e83cc975700fc01e87cc96ab081c5aa4ba787a210642008c1118be07846cd4ba38fa230a25cfcc59081a302a5cdc6d516ee01ca5cbc0d317270e8c1d0831304812e3e34c8b8b900e246a5c3c49107b613925c1cc5106f60df45774b7f8d322dee409891a96ef20ec185884496eb07841f984ec96ab0c1c11f4b2989220f6c12a83af164b386c2724b178e9a2bb44704adb8fb22b6a589c7d11ca1006e5b4801a960f2d445834aff96922bfa57ecb4115f92bee5ac8afa95f32db457c4af796e22bda57acb6515e92bbe5a68aee95c72cf45714abb966a2aea556cb6115592a965ae8aa495432ce45504a9f968a2a7a54dcb5515352c464918de481272cc40494a8796622a1a534cb2f14d100e60138038805f2c9c0174a5b803a296a587c32f1f8901460138050809b009c026404f804e013a023c097008d011604b80448093025c02440478062011a022c03100890126018804881272ca404940138026024a008c0110125003e007809280372ebc00d4b07972e006a57fcb8f00352bf65c3801a95f72e7c00d4af99766006a57bcbb700352bd65d5801a95df2e4c00d4ae39706006a55dcb7b00352ab65d3801a954b2e8c00d4aa196fe006a54fcb8b00352a6e5cd801a950f2ddc00d4a6996ea006a044c0890035021e043801a807f00fc00d403d807a006a01cc039003500be017801a94b72c9400d408b8116006a01dc03b0035018652d8060800f296c0034a1f94b6287a4d5ca5b135501fe556807e93672b8c4d9499795c6265a4c9cae3132527ce57f89f2931f2bfc4c749ff95fe27fa4e5caff139526a657f89a893fb2c444fe4a4f96222a1a50dcb111435280e5878a02939f2c3c4e740ad960e02b20c6cb130319291e5898aa094532c4c5234a27962e2a7a196ca6906590c0e5348302938f29a44e341b994d206e2512ca69149d278653489e0938b2aec4e249bf957626fa4dbcabb136d288e55d8aa494432aec54d49ef95de27ba101caef0405242657c890893fb2bd448449fb95fa24224f9caf7121127c657d8908865b28a41964303944e0c0a4f7ca25060527b6510830293d7288c181420393f6080a4e3c9fd040506e64f981b8938b27c40dc49c193de06e20c6c9eb031926fe4f6818c815b271405649b7938e02b203fc9c100fd26ce4df807e80c326dc03049b1936201824cbc9b300c1001e4cb80069327264c003498f931e001a80ec7d917de2da43e787e1185a08ec3ef8c9b0a5a1e6c47d8769175e1dac00d80d30c8623f41d281a10f3e0c5c2e480729adf1dd44968d6e9e171dbc7854d578066355a6a8c0351aa1406e48e89009f4700fc7d14edd81763b72752cee71d490576436815c9efb1a647be40c587d20312503c87f140d3ec61bd8fb09faf10847eb4f9b880a3e6a6f2c3731bc9380e3b88e02932b19dc4ca4d71807e35c26b4c76d1ad10d6604d835883c702640f140c78042031a1abc09b06ad08a60118228844f008c11340f3806603ca12fc03504bd099601a82648a8700dc2a14547806e151a2a2c0370a89146e012851a8bfb02742fe5019925634b26b5c7711ad5011e00f8046808b007c02240c980420322300c09d0c0117fe04e85fe8093007c0244d5d91f23572808c9251a8d3f1605190109de71a447794059807e016274bc8091d2d38a601d8e288c2302943084565807e15922aec03f0ab9158601f85608ac700fc2b1455f807e157a028c03900a1184e05286128c1f0294307460d814a183206ec02901b90da6051836886cf028c1b3436d81460db21b7c0a306dd07d605081f483f702840fd404d80720132027c039009d07de05081f69acf00fc6b3410b8076042a086c03b0219043e01d810e84f700f413d4111807604421b5c0a306d5091e015824683f302840fc427f807a09fa140c03d050109f601e827c8a6300b4298424580560912120c02b0481090e0158242847f00ac11f4f9981423f127cbcf991f2d405e40a891aa02b08b411b82e6a02719d474f5011860a0daa807c3791f7540360f083e909cd402e7808948a013123c4a450078eda22c441d50058eda1f32801c3d71a95400628487c89fff38cc3a74ad795de2b5a7fec04b02953fee12485330f913fe658082cf1d253fde54285a2946b2c1c51a4ad396262b4a295c52b0f3d3fd60e3845090c3217c43080729fe70b6c22749b9937201fa7f8c30b05cd3fbe2f7874e8a3b15dc2bc85030a393fb61958329075d26d60308aad13693fae37f864a95db2bb45778ab69fd303ac1eb83b31d5e194a7f3c5330cbd262e4c58006935f0d5c03089af14593f96190831f075d3f8e2f78fe18a6616627efc20f041a113a7eec2e7089d) (ReplayFast.packedGroup 6 0x26ee29789baa3ff027404b857917a11c0e3818946a3fb1bfc6524f2d911a14e479651fb8fca309a8fcc12d23ef278454e51f5892e47628f9c57f23e31424298470b8c2e1b3431f4435886a1c2a8f7cebd09bd47b64a38e93110e33528f5ca511d3d47a638c871521f9479e04e809b11bd1296252888f129129d643b8a74a3cb44341128be0a3c71d9c431802b005a1e728f0c029005a1b7432251df8dba477630a863ea2931b7429691490c8a21dc43c80d700e5456e3b2915aa3b70fbc1f38c8aa3b3116c86251d78d2647563668617225934963438d24a3a7200448d45478cf2151a8e8c3f303c213aa8e7c24f0f5547368b18642a397125c8a651c98ffa45226d3c699102614b46d3879aa38f26a44d851c5933e2af28d5d1ab0ae1470e29a864aa383077c0c4874aa37f14b48dd51bd8182190a8ddc6150d0218ea8dcc765105146de47d879ca36b185c369863ea367185c369912ca363247c8ac4f6d8d462dea376c6150c2e420229dc89b0a763db437651af813a41d28d6c65323571e8c53c51a98d22246a5c5c6a317153bc608086911de1469e1be837b15fd46963468d24a347037c00151a1892e42a622d90a8a33f21f444087c70eda321a8cec4971295466e3a790cb2333075c6a05197a0aa1afa8cac6992259464e30b8f8b22c61ae24fcc9f90d6d464642d8796a31f262c8a8518d8f3a462e5aa8842a31318948c3c37d120146163fc876510da1e628b9c6c722e542463a587490352078c2fc9090a307125c8c0c45b201945fe335917d8bf63b140c2874ea2f7218c66f51798bee212c46b517786f645d63ba8900a2e7055435751718b621aba8b7c0430ae945b60e380bea2d7458c35f49f9838e1afa4d9c1e3136627e22dbc74f0b6e1d2a8b4c2790f99459e28a90f6a2cb037c0955163832202c406e51618876457e5148a5e8a8f010c2bb85470af1425e01b8031212e2e428aecc7b12f2326a8adc7fd1b1545664318940a2af218c3ce515593b62ad28a9c0450aed427e447909ea2a3129c2528d1e8be317c429c8576a29f1f3c3f687e10fee31046219149187145360f084e6a2972f0c007801300222b8a8a4c7651c0d451e2968de8a28b1854320514380222a828a0cd870ae144fe0088af8a27b28a421d51358d0a44d289dc0a90c9d44e64fb8d1f03c644de2f8874ea26b04041e48d9f079a0dec1be863b0a1200f2899c0c11f150086341869d18090006010801f000204aa898c52d0f3d44be5e8912d8a5a18ea055c0ab0c9d44ae3838a570dd944a63ef8c28a24f311c4438c42a24b31144408c46a2471d943cc51218a6615c288fc8031b15447666288811985446e3b38798a23308341724dd994762c641d8894b01be376288bcc8d0922318a88ac1012221444e30e910f04ee199c38f90fca2231a3c2a98662a21f09dc2ad90fca21b025c04d829a86530c8c1948292a21738645245109978e2eec7798bd6a20f2d247068d2f220144164438c84a207333c4408ccca203321c4408c88a1ff116c0ec84e6a1fb004c007803ca1f716cc41a50f98ece219c3ce50f7808615e287ac7650ff21e62879c5590d4943c642985f911ad43be0308aab0d9143b6872843aa1d70c4c11f50e991421f12873c8811a4d43965128b20a1c71fec6f450e199061fec64250df8bf619e43a450dd8dd2037c6bb45478a06151a86dc5fb1102235a86ccbe5174a350286bc7f7192943560f0812ca1a7185434290d182021982867c253049e3482866c9ad21971b142fa8748a193072c39950c78f361e5c18a823ea18b0d5427250c383821cca860c1010791099614d829903fe099285fc35516e942f612a8e74a17733742fd8c98a1733c543a450b794922a8c71e8438a16b145410c8de8a167192c7778ec4a16336b44a350af933e2c82856c80d0f3142ae2518d48a1530d541f384e4a14f128c1d850a58bd21572851c3551cf542863b28796a13f0d2c46f509d894e12946a0509b91fa0f224f7c22308ba0d3c16389eea133056c69d50978bf615da84ac09d01321d3a5edccbf194a1bac6594b2997b6004c007801115352c561aa8b28944f289c5688b1493df21444f7509383c642464cb89f8a11f00dc2eb8545211b001c53b508b987a1bac61d50899a3e293c2d25087a10e0fd41f58c16a10f30741f78c36a10b42141f183ef1865421660b83d918314206840908319621bfc65150838dde1bd46505081999232bc3758cbc9b833704663507f85aa210283ec7290e56004a83dc5e50bce166283cd05f0a22198a83bcc1d0fd2322283ac5f90be63502839c0db09020e82838c0eb0ca541be0e38172a0db0fe4021829aa0d714bc3ce506986760cfc10b506784ea1f32832c09120c721145bb82e4a0c3021c045872ea0bf00fc01d8662a0bb1794308505b83c21d32829cfb320a5416624b84a3189d3ece4a5904f1f65415e8278c5f1d26317282ac1c702e11e063c08be2a0a731945918c4ca0a302343994f9580563e52674c00d12561d9c5cd8ce8a09f128c4a5504d8bf6010c2bb4d379862336c69b8c62a0971cb42f58733011a072c46287b90cc541262f588c5208f023439a5045805600a41d150438eea1cc61ba89008e5b1cc4047872ca083022c0438734a07f2394474883aa07b18643b98900a077072c08650399d5e0eca81ad035206f40dc33b867d1811)) (q (ReplayFast.packedGroup 6 0xac3fc8de89bdf00340058009240e493a517ca89145d2cd60138669127e00340058009240e2be493e8b491bde244c59a8b59168206ec59e926d160234d41d88517005200ac1d183a508b22c344cf84e506aa2ce420a8abb01d619fc5834b35801a002c004920715f249f45a4926d004e19a449f81bb167a145c014802b1bde0e8c1d2891308b22c344cf84e509ce0d540f08b39082a2cd2941c0df04920ed2936c00d0016002493e8b49168206ec59e84911a23344454f526583c24a0c5ac5207804e145c014802b03762cf48dbc9190745344628b802900561c6a013c1bb167a49f45a48b410a2e00a4006800b001200ac0138491153e1c6e23c83a481271c6c0494027804e24fe0dd8b3d0a2e0f44822402783762cf493e8b490a2e00a4006800b001200ac0138a3d14c224fc5b683a3074a105c20c845915422aec27384e506aa07845b4897d16b124fe0dd8b3d0a2e00b4014802b074a240c5ae92071f1e24fc8db402796820034005800907620ebc0138a611c3249b457c81bb167a2d0428b802d00520034005800900560e8c9328b35082a2a8412a8b61250a244c481926f16ba2bbc6888de8a50b1fb493b8b5ca4cb2d04006800b00124992936cb41076206ec59e851700520034005800900560e8c20c8abb24cb03ac9428b06804f2d041d880df03762cf493e8b490a2e00a4013800d0016002401583a508b2139c0e881431576078493641bba4fa2d245a08029004e0034005800907a64a2459a92c116e2127493292a70762037c0a181d125162c844cf81bb1c8e248c54f528b96824af45a8927d16924b045b8928b16562d62953d2bd16a24a2c5ac92c116e249f45a492c516814996006800b0012499494492a6a58b28f458d8b2aa5870d5495cc5fb11bd06ee5a0928b25122cd493e8b4907a601a401480270762037c0dd814285ef0bdc27241bb83a207e40df81bb25714b06004800d0016257493252b9a4fa2d245a083d30a2e0034005800909ce391c22c92b8a57f1a148a252bda5124af459a4045a38e011295ec68525094aee3da8900a573114454f52b78682134295ac2e10986115a959c2e708a94ac61e9849b01e20ec2957ce1309cd1c1e38385390c95391e1e984911c8d4ab64408948a5174a249458b34a55706f408852999012246a944c00d00160024932800d00160024944927d16924a0c5ac8b41001a002c004866f25322a6c3758f2924954aa64ba8b6ca54f1a7459a52a58a7a3fa2951cd3515614a8644b89b8a4ef00b401587cf0fc249da94fc4ab076206d44a5529d8956039c1d84ea39d46194294dc02d005620443cf5299805a00a494bc6d3252b185c32152938dde252c357848f029a1142948c99714a549f6006800b001225d493e528f801a002c004928da4be2be2945c69723c14a2658392878d064a1630a8f8ea5071a548f052818a0a168a93fca43076549f69398af8a4f703c432752799a6a0eca6f7c7cf005a00ac3f287d91bdd49de6f48b60a4eb14f47d55273801a002c004925f0a2e00a4015927189060e92937c6690cee49b68f08b58a4d7411459e401d965e2c9c00e81df03b241d287fc49521fd016e446805aa4d313ac0c184e4a4cf1a3c3305265920a2be2222c44505c9498e1a68fed11b13cb63838f2ca4c31bac762525f920a2b8a927c90315f13446006800b00121ff440b924f1559145e006800b0012145c57c88ff11fa00b4014802b120634445ae525d95fa125c1bc8a9ea4b700b401486690c814966436879c8e3b07340e3845281271c74049525395022992928c0ff03f14916035802700560aec15f833106d542261aa82928a2f49148448516a49b0d545c3508991fe1a547c74f958a7a3bb228bc8ff005a00a428b86409f03052c0a381bd03f1145e334895d16e22d445ac8009001600349268f810d861a6434e8b4d15763e5428b8aad1bbe294455a8b1b11f223f4006800b00123b144a38b6910fa224457a885d1075145e9268b2f164e0034005800924a21f3c3fd880110122d7400d8aa10bf63b147968043156a2ac453e8a51059e43dc28b864f13ca251c749851901d20cac8445251a49a23f4006800b00121f144b8887d0036251c7198ec49f2b2d44004800d001625745b88abb16b2493447e856124b20dc457192531f2a494292cc00d001600245a08f2924af25d457f5255920e2b8a929c7fb24a3241c5ae524f84aa2a82926c6f5249725745b84f8191fe3e02924c8b120c5491e1b98a9ea48b23fc3418f8ea48707040fc52418dea414a91fc67f23b9219e433886500e548f620c923b81b20e8291cc6511e833d043d644d789ae15da91bc50f0bc6159291ac53f0a823482919c489091601ca918c9070a5a334a917c1690d7d182e3058598a45b14242b2522b88a20c2422b5229864a080416652279df6115419c8ff0a44b08ec3cc522386aa1fcc46f52218762484424d89b89c6b38d47808fb8a43f10046c683c7015e12fc086521d92521304227451b8b5e146a90dcbdf0022003c57d50e98eda43a290cc401078d485e341865ea42b070c08552138ede1dc457a41b7836e347a908c3b1064e0eca907c27108160aea6d7c63f0c8206846d7520d8096165a905c7910f26172a831c8f911fa418a904c011002600ea903c029005a1912902c6630bce0162901c67d0ce632b2900c5e900b1) (ReplayFast.packedGroup 6 0x37bc0ca8173089e351418383a49ecf002401e803f0946349c56d887d11022ab48028af49bdf0024043819f0da62a6c0b986ef1622413c54f4d3b96822be2699c3710795344647c83a096e306540b94b6d81b6068a2e9c40f1ecd06de2e981b696d32db40048373153e0dc457e84a311fe23f45b48b4512860224045848b12062a9443680db0036230c31f8643175619a43ca8aad15b60f441d34b6d80122a1c5ae4b6980122a1c3738b5d94ea2d025a2cb4516ba2be25b2c87d110e2eac5564b5d90c62d025a2c95d16892d261d083a5082e09025a2c009007600f46c68afd150e34bc245885d003621ac4318847010e022401c8af7168a13441b58b4916ba0e841cf819104822c4415e8973153e1f3c404881f15f62ab4577888716c317ec7d64b5d8916105c1208b5981b60e925a8cd431cf52d264318b4515fe23fc5a4838f12722d3648c863e9693002447f885d10d6022426a836b150e34bc24588631272036c004803d007240b415e89150c7d2d165a0897515f12d064818aa4967b19a46f288ff20bd2ce637a8748966b181c2e545dd8ca21774327432984a60ca43d54b318446087c69d4b2f81d604a2593c1c30219291637f8e928a6f1bac32540698abe199a00ec0e90039009e0ac849503710076380864e801b0d3c11182928017010c29b400980120034005801d16ba4954004800d001601a400e8b5d004e1004927493f82120f3a35ac0df1489196e37f864e8a6f14dc2ba45178dfe252a049c6eb0c9d01a600e8b5d0016002400692550a2e4112016c809241d00ae35b85eb107500a6199836a803b00b4015801d16da00a45b4886d1f1900a60068009001600745b68093155a478c5b2802d0056232443f80690f3e211c32d8975169249140148aa08cb700ac01680690f3e211c8f18b65001a0024005801d16da024c556887f004e102c2038aa1169200a63ee835500522362034c00b003a2db4049881510262d34006800915421f3c8f18b65155a21fc4b98b590bf625d45a4835511be00a60058009001a00745b6802915c60f9c0498069091e478c5b28aad10fe009c5738af3059e267c8ec8a9f098225245b844d7867a09f2049c02d0056438a034c069169223248f18b65003a2db4013802d001a002c004802b155a21fc049879f0f36211c47d84d70cb6102c922465b84920034004800b155a21fc55083550fba23645758ebd1cea492a26bc00b001200340138517078e0f3c1e8840d0816037c55d8aa106aa1f7446c8aeb13b63e3c006800b001219a426b80430d322bba26bd2650259024e8f18b65001a00240058aad00d200745b680270a2e1f3c40a881315422d34049827d078e0f3c2068abb0086196c084897316a22d64337853d0bf6135c776465b8012196a049cb4900122d343e780270a2e023404983c7079e103432dd2870219024e1aa824910fe25cc4ae8b5916e217ec73a806b958a237a034c01d255100a60138517005200ac20083a2803b01a42478d11003a2d84015802d1bd21ff45a6800d001600243fc801b127e2a845989277004e49bc4898b0d133e01ac5b884bb218a2d22035c00d0016002449f8aa1166249dc00e8b61005600b46f487fd169a49bc4898b01059e478c5b28069091e1fe4956801a80d301ac016802b003a2d843b2879d108e37a43fe8b4d001a002c00487f9003624fc550927700d221f4598800d0016002493789131612350c46c88d706aa17ec57f897b16b101ae016802b003a2d843b2879d1216145c0148901126e0e949474069803a2d843b2802b005a37a43fe806b11ee01a45a2879d108e2d34006800b00121fe400d893f15422cc493b890b0a2e00a48f1926f16ca244c5848b011a860b3c049928f0cb60e8a049c95b0126258c5ac90a31691196e006800b0012006c0138b71251e22041fd8b3880d7009c28b800d012209e43e683cf0cb61572034c069005a00ac00e8b610eca37a43fe893f1216145c035800d0016115c22891e305ce11cc23c8091066e1f3459a855c80d300b4015801d16c21d943ce8de90ff200340058009127e2a8459892770a2e2cbc48086b5164e256c5b88def1612350c03491e3108e0034005800900362d94440847311b20d545a44069801201a430b817696733cec5a44b2f80d20024491892102ed2c9e0058009001a145c014802b16791ad603480090d6a41ba00ec00d0016002449f8aa1166249dc4858517005a00a401587a124e62d2459c801b06aa37bc5848b0d1a86354c4cf9145108e1e743cf876710522d942b3887f1096213446f87a90f5617441298b41165e2c9c27684e5003a06ac6995145801a002c004893f154249dc5988def1612350c9398b491672006c1aa88d910fe478c57a4def805a00a4006800b0012244c33491e1228a3792688c00d0016002428b802900562d0622c8b3d874a497a59cc02d0056496447d925b0ece2d949398b49001a002c004893f15422cc493b891316020b3c4828b3d12be2dc44488f3b1a212cd60138517078e0f3c080842c9663145c1e883ef24d524fe006800b0012497c0138517005200ac1fe83a283771d9c8ab40278a2e2cc4014802b03762cf459a8b691bde2d741d280271672057494d4027801a0024005927d155a37bc5ae926d1682481c57c80270cd224fc93b8913160234d46a4527d9bde2d7459a8b69005a))) (q (q (ReplayFast.packedGroup 6 0xfc47e8b690f922ab459e866914f62a945778b5d15f2357434e869512e225d44ae8b0715762bec00d8aff15ee14f42fd81e10dea2c4c717874e96d32cf448a8b68975f171c2984b6995f22d7653d8b40967b002453d8aa5175e2cf442388ff007e00e4543863f0c76171c2988b691c1a006c5ae8599249e002447f905f160e23f4043803b007225d44ae8973103e245c57f81f915ee2bec550814916ca1bd471a924701b92da647f8baf14f618fc55280db24a92d760048a7b154a2cf404588eb0c1e25cc9274a7b80122ebc59e88f911fe23f401e803f01162a1c436886314ea21dc00d8af514f62be46ae9195160e2bbc3068b5d0c7e18ec5b480d7032e1e3c35b876315761f2454d8afb0cde2ab437587db10fe3c8a5aec009175e23fc53d8af9232a2bbc6ae8b07167a218c57a886d00362a1c53a887911fa00f401f8089007219a434a8afb0bf62d7432185150f1e1f2455687db0a7a39547764b5d91fa18dc06d8975123224541b582bd218d29ee0048b3d150e29d45d788f911fe00ec01f8a7b16d22d746c9852d0d26190c83081910d7d2da6004808b167a2a1c53a8baf11f223fc043905f0c7e064435f906112c21cda5aec00915de2ebc59e886d003641144318af5108e23fc47e803d007e19a45ae8b091a86354c5b486430f1e1f245568a0710fe2c1c46b923f0bf62bea5b4c009175e2cf4436801b208a19a45ae8b0b1e2a29ec485808b150e29d447c88ff010e064406b86bf0eaa2bec352873316d2258c57f4a7b80122ebc59e886d003641144318af5150e29d447f88fd007a00ec01f8667160e3d9c577867116ba2c246a98a07155a1f243c78a7a9ecf23fc296864301b6497a53dc6430c760024822803b11fe00fc3338b0715de19c45ae8b01059e242c5d788fd01ae06443528a7b12c22a6c57b8b651bdf1bfc4a34d338d3603725d7c939167b002447f803b007e37bc00d8baf0d861b7457d8d3315f2411459e8b5d16163c547b38b070cce364c3748eeb15dd3d9e0048d3315f237bc00d9045175e1b7457d8b3d16ba2c2c78a8b010f460b3c04586e50c1e1b4c54d8a870dc60bbc361803b007e00e40178a6914b61bac0498eeb0e961d2457781d1035245147b38abb03c2077474f8aff20ea2bf41bc8963153e129457b4f678d36050a699cd5d1a662c1a6aec00911fe438a699c009175e1b9c04386dd0dca25d40fc8aff15f6022c6f7860f0da62a6c361801b007600fc01c86eb1a662bbc8a286990b32207c550835502862aec0f0866f0e962af44cf91d11ece257457b4d3380122ebc3698a9b0dba2bec37586c31bde006c47e803d007e19ac2fd8ec5156a2adc5288d431bbe2ab43e487cd0f9e202443e88df15420d5492b4baf801237bc00d88f911fe23f401d803f12822ebc57f8d5d153634cc4ae897315ee455c57d8b651ece199c377894d160e2c6c58f8a511e2a478c577866b23b2192a8f1c8ff232a1a64552863f072649528ecc00911fa00f401d803f007214f42fd8aad0e9e1f240e881e1122a245c0a48aba9a672be45438903154a34cc92f4445861211128cbc30f06d5411600488fd007a00fc3e787d92089357600488f91282021c6ae919712e61d5457c91d90e15465e004808711f225046ae8baf1bde23fc8ab895d23c64a342459196a3c723e447f84470d7d47861a282b8a3b30e4c92f5157801223fc043808b130a1cd4871c68320bd2ebe004848309e213e42398bae9abb23e447f86bb1aba3e360c981709ecf127492e4def80122a1c0448f6712e22a9457c8def24bd3d9e4b8924e9bdf00241b988f911fa21b469986e30dce122411e8d7311e240fc17683189a67002447c88ff128248cc1c9852f0c852da600488ff007600fc3338d9f1b261ba455d8e6315dd2d76489890515c61e941b88aff07be2bf259ec00916791e96004803d007637bc69980091bde258c57b897515f225ec57d89790036120c043803b007e02240458afd0f4a2a7c26984a31f1a2d744a08b691f1e438c57a88c31102349c58d8a511d7a1b4c54d87330dde3d9c47d88fd0cce0e84583901301b22aea7b3cafd15ee2be47b383a10c5e24027b3c00915f600f401d803f11fe199c3e68b071bca2ab40498adb0fb23d9a8a2c6390c6a164a871c84315f21d9c5a04f8f860e0b925b2c00916c92da6004897912c625ec4ba8af915fa2bdc3d28a9f09463e3424180870112134c5ae89411bde0e7c1d388fd1f1e2da2822c7c915593e3e0048a870dc618e487c8b4096d3002457b801b007a00fc044803901162a1c57a88c311021f346938aad16361f6475e87ab04aa2a84371836105692d766f7896315ee25d457c848316d22d741cf4f8d80122bdc57d801b010e00f401d803f0112022c47a88f71242247c54d873315ea230c37786670f9a3a4c5838de5155a1f6456d8b1b14a23af40498f67875639d25aec0091bde258c57b897515f225e42418089150e2da418a83a112062a9411d8a7506d2065c27f47a5801237bc4ba8af909062a1c1b989230f4a0e847b38941168a489c0c88b5c9ecf00244918373010e2a1c0cf86d302e6115418386e29bdf00244bd8afb12c62bdc4ba8af912f2006c241808907a2103c20883fb09e62a8455d8afd0fe619ec4898b01059e3d9c54f83731bde248c2278941168a3fc26f7c00906e62c440438a871266) (ReplayFast.packedGroup 6 0x1f6c04289d50cd23d5c47d88f5010602043448bd70a7a3c743aa89670d6e1cdc5fb478193aa3d5c0418081010a019c3bc8d650f021dd43b992c89e8711641c54d6591f61a646e8864293ab3d5c47d80830102021431f8f4317c627548ea8d6493ab23ec7ab863b0a1a3d0c5f1863f0106020404289d50eea4b2654391d581a612a24eacf4317ce2fac75689d51eab25745fb49d592e22fbc43f8f4317c621243e8806711f63d5c31d850d0a62029404f8ea91d262c6c58e89751d7a350c5e78f551f7214cc4ea4f4392e22fbc47d8f570c76143431f88f5014a02840418081010a1d943b3876b232a2f9c2af8beb150e2f4c3ed887f0162033405786bf1776198c5948bd724ba1ba43758f429ed7231c4794f278e66198277ac1e11e4d3aa605280a10dd21d8c4c48bde9d4b1f6c73e498991f623d44c44e3f82de1afa6e8c50d0a6136d63ed925c93a314345d747378dfe2ca2254c90722950c9e050809f01023ada0d9c73717ce06cc3388bd31b6a3b6a0d9c73717ce3bd45e98e3f01be3a943e78edb0ffe2efc1938913161628840d992c9238506ce75287cf1c7e037c39b8be71db61ffc5df832712262c049648ea50f9e38fc06f873717ce3b6c3ff8bbf064e244c58481e509521fe45f78ef517a6020c0408085059e06cc4e88a89920a452a4e8ca89178e037c5b98b2d1d522eec0728043131e3b4c1328355179e4b2c6e841b39dea2f4c39b8be71d4a3b6c3fc8bef1ea20b3c3e78e3f01be1ffc5df832712262c240f284a9178e2dcc04a89d1036624145e18ea9177603a402189bd1da70d2c12582989d53028404f83ff0291274606f8b730142027c04a80e501da2eec4de8149111e10144a7849f179d06ce71f80df0e6e2f9c7528edb0ffe2efc1938b73165a262c4e881b2864f028404f8ea883673bd45e9873717ce3a9476d87f917de3d4416784a90ffe2efc3e78e3f16e602544898b09161a07944cf81b301d2010c4de888f0696253c193829883672f1c06f80a1013e2eec0798149036606a42028f6b179d12a639b8be71d4a3b6c3fc8bef0ffe2efc3e78e3f01be3bd45e98b730142027c04a8b2d01d603c407783e31776244c0a48b01059e34d43d18ed32592470c7a884a91a413b4e1f1824d1c0a241476944a98952223c4a74f518f461c1a752cef517a61cdc5f38e3f01be3a947a88b01059e4752967c527259d475639b8be7120624145f18bc30eca47543cb87990a4e08d4967ca870c36034c31f91b509b147564818be310c621b45f58bef1eae47547494f519226240c48287f10fee2f8c5e18bef177e1d9443692249d4b028404f8ea49d6f052c0a480af022138fe7ab8eb723aa193c77a8bd3014a028c5288a2116362c2c71f87eb0fe22f8c5f7894710fa21b44794e3f8e6e2f9c050809f122624141e88e3f17863bdc5dd4eb78e6e2f9c76d87f917de3d447ab863b23aa23dc3278a511636251c7498eb710c62faa7a8cedb0f261cdc5f387ff177e1f3c3238f5723aa193c5108b0b122624141e883f91ea14b367338bba9deb3bd476d4ea987a20fe475452cb891e252a8eac0a501421ba437a8f438ec62f7a77ac73717ce36d63fe8db49d4b0f440a48e3f17751cde32392cb25923a9458087371db63c3c77a8bd29e1f1e8c6ef4ef58f42191c77a880f0a5a2fbc78788871a611cde4a18647014a028404080850e6d3a964a18647014a028404080851d4a1cde336867117be2f4c4818be323aa1cdc26c87629d4b4b2432392cb1206244c5f1890517863a945e7897917de221c78e853d1e863c3a965c7a1014a027c04287cf0fbe4b045e952c98dea2f7c05086e9014a1b743b152c781b218fa960c599245a166a197c07f1416097a130c4b107f601b495e8191032e34ac22684ff125a0cbc130839ea57b0fec1d052a9890e2cf2953c47906e6113a94dcb21251f267c272528b8796135c1e4528989222e1c8afd15f08714a1e49682e3108549ce1d1839f033a49ca942c373073e49f623a847700e549de1ba876b07460e7c3cc879b033a171c939c31700e549be1bf838115f949b64048a72a4d7105c20c804ca4cb288c58f525d8ce63c8a92dc6150d0618ea92cc5c9034201ca92bc373247549562a98d95223e1f2c81980fb0ee200f2927c805249709bc3e35247978e0044007801315f949167888d950396042a91bca2515b148ce1ba837320c5009601280230f05483e5998bb9136948263e387c50a9a09dc01f4d818946349c1d7887d1b01481e06980db02e547a630b86be95772eec0088013001e2aea8f1c3d3075d476647f83c70796072408651578b3648dc2cb5149833a037289acc39188e30ec3ed853d1e3a444e43f8c44a21f32ac63490a918f943f66a48ca6a1c70d4c6a050798106020404286170c961bac5944009801248ca83ac00923d14186004920894eb002453a48678012219a82fc009229136be0048daea08b002489a50418012443a7b3c00921f938be0049112811300240444e0d801241025cdc0091735021e00480868077002401d408b8012022a01ec009007935ce004905e807f002401f4bab80122eaa6a2c00920f11b8e00486e290e3002443846e180121b82430c00910c134be0048e0c890b00242424b69801235125aec0091ae501ce0048072967b00246974a7b94f62a9459e8b5d0d32493a5aec009007a)) (q (ReplayFast.packedGroup 6 0x29474b92ee960b39c45828bd309b22f7c7a68bbb0dea029405c8f7d177e39ac789c7ef00860fcc0f083550bf61d3c55a8ab7119629f46a1829b21ee1dfc73d4b058c8e39c405c80a51e262c127a6cf4d1ce13df626c8bdf2212191c335866f17a62eec2068b8f160b2f9c7be8b04a2130ea426c8bdf17ae442433c8bd31d9e4bbe9718be68b7b0bec18084ec8b7316f42dc8750a26f041c05f4d158df244da05cce71014a02e468a8e97177e1fbc5e98f13810a020c04084a91cf310045c74d15814a02e468a8be70fa21f545f78f7d17a534563e7877900ca4bbc68a8bf325e22f9c3eb8bbf081639e47898244a5e334545f98e971d9e2efc3f78bd29a2b1f3c2e987ed0fa61fac5df8be71a2a2f4a977c7cf0146027c9778bf30fda1f4c5df8be707fa3882977c7cf0802246c3468bd30faa1fbc5f38e97177d3a86120839e817339c405c84971796123c0528ea10c2a4bba976c6ef128d3a8605283790ba636cc1bc808111ee185c30d86191d422a1c22b820d078e0f3c206810c8173029426c8bdf0ef2020405c8be712062fcc9768bd70dea253c58d8ebd09be1eac5e98249120e3d345e18699080236347058b9702194bb64818bf301722f9c05283a90c8e44244a48b1b16423af44cf87ab0492185497692ef8ba64baa976c4d917be13544a1808301022f2c2679183178648661b89218a5d7248c7b740b9814a02e45df8e971ce14ba61e38e5b840a090205cc779014a0a0c4818bf312864ba426a80830102019405c8923099e396c20083c704ee090449a839e817302944a4890317e64ba458e8d431eae174c0418081010a240405c8bcb25d611e425452eb928225c44238fb917dd02e605280810106250c26a842f099e396c4818bf31e12185405c52e981060204042837109514b9e42a89aca5cb0f6c3eb82550f5637de5678a431c0902965e380a5177e127426c8bdf1bee2c844cf890317e625c45f7835523a22eec7a6c9071e994b8e4438e6a9bef13645ef8bc714ce3d5c72d80810106021426c8bdf064e2ca45958b2317ae1ba46fb52e18c3a1ada96fca3d1c09402e440900b1f7137de30e8df6a5bb18943118a869e27028c04f82bf040a0af2193c6ef164502967388e6b1ce21de45e384d917be02945e985fb1e262f5c33592dd17761a742108326a5bb1bd424e81e11bda41c6558874e9e273d5c051809f01060194033925b0c2a1a0c7c58531003214243318f051e26246c122880905020ad2052cf57178e12744a184d917be174c052809f0106020403180850d32382c40f914b0b32246c1e9853308422eec8388bd70c2a3e2c78280dd1aee02cc3998921120141c637a866f1a963abc83852dba3de2c6a96ccd351a954b5e37f8ddea5ab1fcc5df52d387be0ed2968c7ff177d438e1a690e293bf14f44ef8a78a59f188c480470981d21c2432752c988063eea7b0c7f5023b010c1f9811c9bef174c35d890106e63d8234fc37f150d136605280a109b225cc4bb896117e61a7c37487631bee19fc5eb4df792e62fcc4b089770d3e2fdc0418081010a1bfc6fb8b28a3ab12746a54f6b85ca2112689c7ff1a253b6e2418a889cef1f343e282a5105537de49084d90d3e1ba451cc6170d6d1a7e4bd8bcf17ee13645f78083010202144818be30d3e123c24e8497178e2f2c51c8e931bee2faa51cc4d9010602040428a391bef46c423c8a8889b31b3c26c4a39963a350c1bc892317ee2fbc041808100ca018c5f58881120a2f0c23c92a716220b9c00a823502e60e7c36783fd12822efc42387f31d311a7e5fb890317c625ec5e78bef0ba6028c04f808300ca021451c8bbb12962c6c75e8e190d3e0f441ef83f507d62f1c5df8bc304760afc73b8371073e0ad43e78be7118a24d449d84790492446473a883d17d51a7e6fb8bd7036619a434f89130fe22f4a6fbc68b120a2f0c06c91de947325ec5e783f71bee2f5c33f894b1636386451c8dc31c962f4a6fbc97b179e06cc33a8df707ee244c3f8869317a5346e24f84a125412b96288855e8e6f0bec27245d38e6e2fcc76d873717e623ec3b4876b150e24145e180d30ba61e1c7ab86428ba72b942e9873717e61dac3b48a87120a2f0c069876517ce1d9c5f588fb0146027c8ea8f6b17de21fc4898b091602361c6a982cf0f521eac299824925922f4c5038bd71eae346c321863f17be14543c686850bf60ae45dd90f7177d2b9639b8bf3120a2f0c3b588fb0cd23d5c967863a8ba71cdc5f9876b0ed22a1c4828bc301a61d9447e83d10ba60e8c5dd823b15c94b26052809f0a5a1652754d22306aa1d142764d1b9eae2f5c3b28be70ed61da4543876717d623ec042896112f62fdc5e78e931a361ba47548bc70d0e041c0344f6b814a028c04180851ed547563b28be70ece1cdc5f980a50146020c04287d917de3dae4af886d1ed535960b784548ba7028c050809f01060f440a080f9178e0a041f183df07b22efc5e785d31785275647e84030791262606686a48f0319c4791473791f63d5c3c08be30e6e46545e947379eaa25c45f7873717be17ec3c08be30eca2f9c3b38beb10fe1f6c4ea86691eae2dcc04a8b2d1312251c29d8b1b163a2c7c75e8d431e2a3e5473a917911ae237c3a4874f17ae213418f81850d2225d469f8bbb179e075468f47378f022f8c3b28be70ece2fac4b88bef10fe) (q (ReplayFast.packedGroup 6 0x39ac781cf0d17e53be62e9806717c602843cb930117de39ac5f987f109b22f7c2fd8e6717d6211c2dd8bd701060204042887f11ae3be45754e6b8b763d5c7be4a198d22286272fc04307e60a6a2ddc0a100ce2f8c26c8bdf0ba616ec5f38797108e4c047338bef17d617ec7358e5f1e7a2efc3fa895d1dfd397e2b380a10c8e16ec5f385d300ce2f8c3cd8e6b1e061e5c9808e67010a431c72f855d002e143c9774e5f80ce2f8c04180851cbe27d2781c5d3010a0064102855d0f913bfe5f784d91dfe2f7a735c4d917be174c0338be301421e5c9808bef0bf6399c5f588470b762f9c323856717e61fc47358eff97ee220478193069cd7174c0338be31eae2fcc3cd80830102021448e873f0c8624041ca8a888e7f174c042861b0c32157454382050f9116ee050806717c613645ef85d30f2e211c9808e6717de2fac08fc5fb0fb621fc77f8f94814302845f987cf0e7e2f5c0338be3101a2fbc40a8bbf0ff62f9c08f8f548367249c30b8900823f14f426c8bdf0bf619ac5b98095165a1bd44438d3115622b9c53c917d0e9e237c46b85770ae20d2c1aa83510b76010c1448d3f0f5e44e46a981ab163a253a050c4d90e7e2f5c3e7856700ce2f8c0418081010a242c08f87ff0ff22fbc735879101422fac55c8bf703661a947ab8a891d03019c5f1823501b2190c30d8619150d2ae62e988af157102865df80830102021454484d917be2f5c335806717c6174c050809f010602040428235259a21344258f6316122c045858d43059e34d478a930717ee247498486eb16523c3c96e8bc712020f8c1b98377072a0e345e5811102823d94740530989b22f7c2fd866b16e60254596917d0e9e26b44b18bcf03b2488c442888313714c1e37a8e92a59b2c145758e191ec7244c7a3c3d107ea0fe41f18bcf17762f1c2418371247539ae3e7873f023e019c5f187ff177e1fe45f784d917be2f5c33585d30f3a211c7338beb120a2f0c5828aeb1c32244c1e883f925992c1626c8bdf0bf63dec86d8f62823f1cfc5eb890b0f9e159c0338be30ba62f9c5828bef105239ac08f8d7d1f2a2fac3ce8e6780ce218c5f1411f89b22f7c2fd8bd70a7a19ac051809f160229e4489857707a2241415a8bc30492399c91c811f177539ae582890b0ace20a40338f4717c536961bc84c1078d2c1639f8bd717ce14f426c8bdf0cd61f3c0338be310222efc5828bc707c6244c12a8da516112c163e7873f17ae2f9c26c8bdf0cd614f40338be310224c045828e6b1e693c3e2e9892725ba3d6a76cc66b1bbd39ae26c8bdf0cd61bd44898f0f16012c165df8bd700ce2f8c2e9808307a20fbc1fa8bc3179e0dc43ce823504fa13645ef83c70796123c25d80df17ee1bd43298dad13c91cfe0338be30ba639ac5f7880d10221fe45f98bbf26021cfc1e883ef07f20f8c5e18bbb178e0dc408091bd0f3a0814945473f9cd62fbc980806717c620343fc8be710222efc3e785d301063b645e1879d046a09f439f806717c6174c980879d046a2c147ab930581b2190a8dec37102020ffc1e5473f80ce2f8c2e993010f3a08d4582821909b22f7c5f986771776010c6dc8255178e2eec0218bf309b22f7c33b8f570e7e2f3c0f08edb161638dc8de812e8e7f0dc402184d917be19dc1fd83cb078e037c24784bb17ee244c5848b01161607946c382cf1c6e0a5c4a4894b025a1e9c39f85769db339ac76c8beea607005406e530180ce21b45f14e6b9eae39ac92d8bf29cd71f3c0418081010a39ac77cce191512387e26c8bdf0cee3b6c5e7891307a23d5c0338be30c2a3be431d8bc70d0a0dc45dd83f9177e08ec70f4edb9dce244a735ce6b1db62f3c98088471eae019c5f185d312821e7430a83918ba6020c040808512020e445445301a60224745fb5301963613645338bde9db72c6c76d51598df222344a34edb9eae019c5f180830102021497f891f1db6456297fcf5712c62fdc26c8bdf010602040428beb1d261bbc3748b2912424b82735caeb09b22f7c2fd8f570f9e235c470887d1cd64bf45f5888112c62fda97ec06717c6174c0418065123e218c41e91590f3a081c23982e49cd7019c5f1887d179e0d545df87ff17ce221c43f8bf717d624744318e6aa5f708143cd50db8fea436a97cc5270c854bde06c92f5882a0e8a68cc06717c61ffc2e980850c361854543855d1a314bce1c0869ea5e3103c1cf52ef80ce2f8c0428f5725de190c2938a870aba35aa977c06717c6018c977869d0c6e3cf406e52ef80ce2f8c3ff80631bc229cc21080dca5c73e2c0578d76a52324a44804f059eae13645ef86e90dea2f5c7c5868312363c146bb51dd9a122f4a8b3c20f04f50d76124835ca213030471b812e9ffb49fc5674f7da4b62f5a7a6ca7d22ce496a797c20704813bce23c894088d34a442344ecf8d3618fa74bc4d917be19a43368f5717ae03648ee4e8f84d20f1a738c4150d3603647fe4e6b8ba620ea582c6210c3e2a1a55cc925107527364cb89cd018d019e0338e8f17ed019e73880671e5d02e6322863f0c3214c2052c3b31c460a5a033ce71014a2c145eb8ef31eae02e43bc85d300c618547c5868300ce03741b8840112024b8c5f391d317de220448f8bea80cf3d5c92d8615128613642e98081010a019c00b837d020e14c44808d771d9e1ccc5f3892b15712c165828e710172) (ReplayFast.packedGroup 6 0x2160318e0e810700447b340819fc2192a033c40d1ed9018e0338be300c62f4c45180850106020404f8a88814314b4321409f89b202845f9809f1e8e2efa04fc4d907a2018c5e9806717c6028c04f823b102e0afa26cc06717c6018c5e98d090d3e2f3c2e98bf30f9e220c4898b01059e258c0338be300c62f4c3fe84d917be203c5f78083010a2fdc462873f10362f5c9838beb1eae4bf22e9cbf300c62f4c0338be314ce2fdc29684d917be206c5eb86f51106019c5f185d30f2e28149808e6712262fbc7fc8bea94cf1a7c78d481b9eae018c5e98067237e2f8a34fc06717c6018c5e988a311061a7c58d8e191036019c5f1806317a6244c2968a0580ce2f8c2e987970f364c0411d92d517dd206e0318bd300ce2f8c3e7881312262fca39fc06317a6019c2968be28d3f0284441806717c6018c5e985d30d3e14b439f8f570f3623fc1ca86428d3f02845f9881b178e220c0338be300c62f4c2e987cf102e203c3fe8913177e2fbc5f38b0906aa09546a181e505261a7c10c8da29107018c5e9806717c6220c451cd0917e5206e0318bd300ce2f8c40d866911062fcc2008b7a910713645ef867b1d2e2eea40dc37101421cfe0338be300c62f4c29684d917be2fcc26a85d31eae1cfc3cb879d0f9e205c4078e8112262efc5f78bbb161a0d540f0899f09da11644a0891d13091cfe0338be300c62f4c2968f5723762f5c26c8bdf0ba64c047338bef17d64c1c5fb891d1202391430c8a87046a1e6c3e788170ffa244c5df8be716120d546a1869f908e399c45188d889c324847e340a180ce2f8c03191dc812b276c465812d0d6a0a5a032c0c11bcd018e0318f35014213645ef8a05179e018c4b88bf32602020c0408085012a019458082cf09c23d5c4a084791796125c8ce89e50dd21bbc5eb92e11651138603189711e0502560338be300c625c45f993010ba6020c04080850129028626c8bdf140a2f3c0338be300c625c45f993010ba6020c0408085123a24844918bf716522f2c377919d1636386403280958f9e1fdc4418bbe80cb13645ef8a05179e19dc031930100ce2f8c2e98913120a0fd45e18525177d018e5028bcf0142159c26c8bdf010202145f7809517ee018c47b84e117e601945f380590fb6221c4908a670e662c6c75e84df242e2f5a270c063012a2fdc26c8bdf17de17ec5028bcf0cee1fc426c8bdf01060204042891f1242299c5f58b2916362c7458f88810dde38646a18f151226237c270874e80cb018c0338be30142149c04a8b050ace13642e98083010202147ab87fb0f32247c49088c30e6627d43e3855d040a4b8c543406380ce2f8c0508527012a2c14502856709b2174c03280631eae25044c2869f0ff61e6439f89011eb208242468381150d1cfe30a873e8d3f02545fb84d917be2fbc2fd80a10a2a2f9c3ed88870d3e18545eb866b15711a7e5f7809517ee2f9c44387db010a159c050805909b228140338be3160a3d5c4c289410a4e2f7c2fd851510362ae45eb86830d3e3e2a55cc53d0ae234c453c469f8ba60194031866312023d64057869f0919206e0338be30142149c50284d917be174c03280630cd219e431f8bbb019a3c24543848d07230dfc48040959d1a2c1404a8beb15722f9c26c8bdf17de17ec050851500ce2f8c33b87f10a4e0e445eb853d0ae229e43d19079120a2cb440d8bc2872318541c84b2d812a2fac49285d312010e4604a8beb124a02840338be30ba6149c48080850106020440d8a88812b2c1448e80951eae250204acbef160a25745f987f10722212c42684d917be19dc0338be3140a2f3c2fd85d30106020404284591a322f9c04a8bbf0ffe220e9128a88812b13645ef8b73012a2cb41aa83f512262c245868d43133e488c27688851106076472b4d1989b22f7c33b891d00ce2f8c50285fb014214542e9806500c6281c5eb85271b96206c70f4a078fe2281a1c8c4d917be28145e78bef0bf619dc1c88be710fe235c5758ebd1c323e5476d8bd687232fbc48e8b051eae250426c8bdf0cee17ec5028d1900ce2f8c5e785d31db6185458483911a861e647bd92d0960b13645ef8a05179e2fbc2fd80a10a2a019c5f185d3108e399c3c78beb1b522fcc33b87f11cd6247468c8edb1dce2c245828d8710fa21fc2b88fdb17cd346605087f109b22f7c33b85fb0a2a2f5c4828bc31a322f9c503ca070a7a395268cc06717c6028429387f109b22f7c33b85670ba64b347ac8d19177d39ae5f78da917e61fc47338beb108e13645ef85fb140a2f3c5fb8eff11022f5c7738b049b53399c041808512ba230c5f5884709b22f7c5f785fb0142159c0338be30a4e36a430a862917ae157477f89f51ef136a64ae8bf712622fbc0338be30142149c7338beb0f1e1e5442384d917be28145e785d30146027c0418081010a24047ac8da922962f1c78283d316463b0c58e82491a860ae486d8bbe9c3f4bcc2464a0592ea28126e5c615120128164b18bf317ee13645ef806717c63a745e186770142120c7ab8527103625e45f787f11b962c6c70c8f6312262efc1e88a049b97019c5f18483236213645ef8beb25fe4c1c5eb4b0589b22f7c33b884726022fbc2fd88d70b77372c48940a18b762f5c050806717c6174c3cb88472602399c5f78beb1cd62fcc3f88ef917ce3c3479e8e1f177e2c246a18b049e1b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfe402189131c7204aa6dcc3f9008636e21b4c30d06d14cde40587caa66b24747ae53338d2e1b8431f5331846a0e8a997c8b91176387a996d07d0c3e199a995ce1312254ca6721874ca64f083c10482b8a64b0ddc1ba8af69d37247c74d8840a5432264950532391221e02990c0d507414c7e13883ca88ff120423f8072a63b171c039531b91ee23ec4228b7714094c4e206840b00994c463418f3e9fe724b423d8ff2a61f207c34c840b12354c361fe837124e547d68fa8c0107be2ff28fac3f707ca313a549ccad182632ec6458c7718c2331c24886eb1525476618482e89ceb08bc3cd499d9122267473a510f8c2a443c24b930d18f9443e30a930f18fa250c30b92ff195a443c33486950d3200846519081191e07844a58b1f1e2a1d3c2fd89711955443e8fa8615261e31f44a18617085e4bfc656891b12e225cc840894b16362c84561899f23b230ec88793111841476630a92ff195a25c4655891b0f9e186c30c8b070c2e328447f88f711f64764602923d01b224f449d83a30c8a086410382350a2a32944218783109232a28ecc973194625c465588ff02264c4c62991d904d2308498cc35523a14c4e1ee93132396308422c9317845a0e7a8fac615261e31f497f8cad0c2e32848fa8c3b0832100420b8c0518a63084989931592e6328a989c3271642267c8e8897106aa32aa8fac615261e31f430b92ff195a116c1e8894312e225cc6558ca32102252c590899f23ea472c610842118094c4640a8907194942963e390a50f914c3e30a930da5fe25d4656530b892210e2984c52910554c0647f823109120e9297fc6150c3618645838903120a329461d823520d74bfc244848b20d54bfe47f88f7074a2d643178a7512814bf622a81c502e52d6647f8b58a5e707d43b1447188e211bc03952ef91ee23ec3ce852f0c5a4b864a092dd88fa4b5623d8072a5a311f453a52cd8b3a3502835c8fb00e629d4835489f873e3b8c1d247379292178444f42fd86021cda17bc2fd05ed4ad61ed824d1c094aa658c8a291f6d4a9e0b98073038a11ec16b844ea50f2294453800e9d9f03347675285a50a309c3f08ccaa50b1f4c3f68c2880c7018c954525980c64962935c06324d549ce0319272a4fb018c942527780c649da004c063001141d6031907494eb018c53a486780c6219a82fc06320bd36be0318daea20f018c883504180c64102717c0631c5d00460318010801f018c007401380c6004a83ec06320f921c6031887090c3018c430415d80c60572697c0631a5d121603184849ae3018c6b84b5d80c62d72026c0630099013e031804e9acf018c6b3407380c601ca59ec06316792dc622a844f038a2dc2927c5510f9549060318083001e004c008803f0f953ace2048eb296d3018c5b452358dd6377a90fc8ff0c32186c1d1822d0075487606c8199033648ec47f863ea42f0fdc33a89129e2f19c478b5215923a248465e52138ee21dbc57c51df8ed21dac57c51dd862a0e9289fc063002644fa7c4c0630e4a1c9c7c451d580c647543958729001d4756031872b0e52004483e8af88dc7018c371517d91f6171c2e48642a287018c11d92250f36171c939513999ca12746445119893a0ec27d4c8870fb63ea2889ceed1aaa0ec286cc6210215433e031927ca1230c5c18a83a6a11f1dbc3b88aa0a0f3018c00991429b47018c1e587c91b461f1a70bce1720db02bc0854ff5839a3fd2833c8fd0f9240cc832c33f04f5418631f86430d2614c2370c0630dc141164a78ebf0f55401e36886be9fc312744a74fc7908620ec19d82e49f8b018c008800f00262a7a7cac83b1f2a210278cc49107be3c627cac77506720b927c7c0630a5a44b43cb879b203e172418a80729efb2b34510866b0dea377a7bcc2550fc61eb27b6c107079d3d9e117906895c70e041bf8ae29ecb0234048855d1ec7005c0864f599176256a733c1c31ccd3d5e0cb81f49eab1ff43e34f478a9e197a79ac89118893c861f28c329e3738cc4f24f0f8992131c8a54f0d8bee14642b84f098e2a1c648a54f05820a021a157c063055e0132781c4a3076d03de07b80869dff125c61b4ef983b246ba773c2c110693b6e13582ba8d131a2432f4e9d84f21f1a74bc5e701093a3644892e49d030f4c7344e6b920e31ba733c0b502e1395e3ea87d11935387e031800f20c1383e62391131885379e3d487d70fa230b26d8c26d078d36a60fc81fb032e012c0a34da38392359a6a2c33f0105346608486608107018c0414d0989aa49025fbc3dd23a92f7e33d8bde97e70df47e248bf80c6064403948bd917a024445f4b31a12a4242549c66f1525008e0118b3097df00dc91a4beb806a433a503c671140d1e063ef878097cf21fc6da4be386f2487a4d9c09913652d7e5af90d897bf0fdc79049bb90de26ea5ebc615208917c633585f097a7141c8474bcf8bd641925e5c7f720d92e6e3588b9a978f23ec6a24bc38fb63e525dfc8ad249d2eee49692b4836f02740db4b738ee2419a596c923254d2c9e3ba9286960b24ac8034ab9915e4012543c67f23bd146e282851a94cf0de490e4a05866e44624e8c78913a1111610984449147081c7c74883816a485240dc76d24251cfe0318011001e004c556469f80c60044007801315fd174e6d880a289b302d459340a380c6003c00980111755027e617827119b1) (ReplayFast.packedGroup 6 0x24ac2214d2d9c264df235ec44b12561af46968941147213c44ac84ce9a5b112c495834120fe3e52225d14d1a5a24bc3c3861723d2112c480545f99fa517675f8daaa8b724bc35b53f5925e38fe3128e3e9a5b34b449093f4a8b311fc774c3771dd14fee1b893faa8af230c0515125a24a312aa27cc71110e31d287ecc5321fa3082a05ccc51982330c62b8cfd1849461e23f83a49a5b1af48a687871a5a513c26584cf281624844a086bf0326461c0b85455887631daa29c53d1f5151466738cdf193a32b466c8dab0a7a3afc743400180022ccaa27c61712b2249c35b544d98fa31ec6428bc319114f1e22d843aa6a7321c6d58c84a29b4f1c35e8617091e1f3c490894123d21164a06819309e246d40b88e670cd2162c48a8017017614c435b8f9f0dd225643aa84cf0996024419e87350d0a375c1e583d126a6252c58d8b211c32267c4898c8b198e4534609535398f233849a98ce6a8974cbc331544586e20e8aa20c67f28891ae630b94410d713cd679a8c42a893400ca23cec112a151163308f3f1c3e041c2aa803ea88715fca1f5441a81a18faa1fc5090ab950f6637890318ed50ee20a83a0a873249c51c5437925e1afc0b78e0d9ae63832a1ac00f003533f612a8d3c99e333c463083d3191533c66788cfca8670dc46de54319f1a2502a0cc1931ccd5036058940ca817188c31280889a5b4f1c69686bd00220ce4042940b0ed61e4ca0d91e92832064c4a0542f8cae1572a0ac3551905502e046940b0b165052a0dc8f5283550b648189051881502e046940aa857162c31f542985ba085aa13c4c3098a0042a12cc271996333462c8dab28473afc85e5421929625249f0888727c5507e60c941da6322ff2a0cd4190d7b07340e286b98d7223dc35e541980220214a0c8339283723e410b5419802a0044042817106721afc47f8216a82f132426380109a5b4f1c696858b011e505630b8015124247a4a06863ea8270dec9fd80db046201caa06c19102e134b604793c7012234b4267940d282314bc9fe540f988630ec61f8c4b188e30e47be940699eb33d464e8cad0cd6331aa06c08f278e502e00c80150a6201bc0b8892123d134b630b89271a5950264838cce940f17ec5035407988630ec6228bc3187150161078900a8070e7c1d283ff1ead50066608c71190a310c8c08c0ca7ff187432f53fd924212144a053fb88fe4fe61fd839ea7ef162c2bf865ea7eb13c44a053f3999a32946658e8919294fc6208923aa7df33344488ccaa7db421c489535da6ba339a9f5cce727d3241462553e784aa267298bc417262d4f966528ccb178632529e0d3c119494f8e66086f5194d4f866728cab0dea33125f3cbe7195d4f7e66d8c851982329c6148cd5181a4c1c8579318a7bb32ac6728cd719ba4f5c9edc8911e394f666728cd7133a33729ebccd70a7a326a5f3cc9f19ca338466d8be718294f56666899d19954f4e66993d1920e312a9e7ccad0dea331a9e6cce32797241462353c986c20c629e3c92f088747a42218940a78b1dc448053c3928211cc4c253c18dea32fa9dfcccf1206338a9deccad120632920d9c8210ee206ca9ddd00319594ee64818c40a76f11f40394b6596ca221c440881b15594ed61b99162a7673d5c3b153b19aa20eba9d7c33d09a14eb60e180b50221210636a8f8a907f210447a883ea75724ac9d4c6230d6d35363128d4ca74f23ec3b286630cc2179c57253a584a622543d553a38e321c549a8c01126a11c6e1b9871aa7434c941d248a5914a229c70f532180e611fc9904edb845a3b6a9cfc5c508fd4e76375866d0c954e6e3499372a70f22bc9c3539992020dd41bb803ea72f23f41d153618eca09ac9b053958a2a3cf29c9c7f107ea0d549c1539186ee0dd4997538fa5fe4e3634292c6a7171a149c280d90c7e17143718009271308dc1d34a598cbe19842ad80ff1c3d01160ef81e1008912be03f8a59095d4e1e492895aa70b036495f4ef99df213aa9c1c6770b7639ea9c0c7cd0f961d94415537f8eca1ffc3e3509982aa42629bec3f521894cde2a99336a6f31cac9bc537b9e22365439587291c3d49564019254a6f31ca4041537781f210b29bac37d06f629ea9b9c7650ffa3e3a49fc72b0e524dcc13c893f11fa0dec99787cc927f09e41e7893f0cba2dca9b9c37d001e09e47b65371920e2a929b7c37b010d4db63fb8e4a9e8f1a047a3536b9c32392a9b4c641203e037283ed07d04da0f329acc7550ea618ea927c8b9249d4cbe2ac803e927f24fc1e78f6d265e4ce49ac803a927f132449f5367881201440a15365885a0f2a9b1cd450f91344e3b28d12a6c31ffc3e4535f8ee21f3445588ad00214d764818cd2a6b73c543a753598ab21f329abc4b108a14d560839338939b327c60a8e4b16163c5471b866917ea2dbc66481e117be04bc2db818913994d4e64686691862334c3e786e917ea2dbc60a8c9f0086392c5848b0b13de38dc78a867f19921ccc0f08bdf0d4e04bc2db818921dd4d46007801315ed0bde17b834f05354d3e45988b11c3d4d364ff89b09dcf3b9c227534b86e20ff47dd53498026003c0088b06a68f0dc41fe931ea68b117c8d75343934e0122995c67b0fe64cac98c5341857a0aec186836aa67f0dc41fe8db0a6771b8499d933d80e614bc31d533b80de065c3068762a6731dc43b7803a9c73)) (q (ReplayFast.packedGroup 6 0x54266538c2118fa32a47468c52a85350a40085507925e2c9c04595059ee62316a5888c4836706cca81c9210da62454a7550478122411a172c2e5107d4fae47c93eaaa03221c97254ffa812311aa7ecec123c553ee82c8fb516362c8451e899f29f23c0c74094fb21c153e6a7c8c5ea9f709547408c1ca9f330648548c4ea9ef4f5c6554b1598f2336c6728c31191a2c5463154f5910e1ebaa79c61729213bf649594b100563bf2a78c787120153be7358c34a9db332c4838c42a9d7185ca5354e786e21004a22890104162e4aa59cc9919fa307aa08cc850922316a9f5c8ff0d7e27e47af41b38da606ca78dccc719ea32b478d8b389f27331c64e8ce719ea32b4a6889e51b5a377a35dd46b230d10f612a8f92836706cca5986bb0ff210f4a7553e9a15e3cea35dd4b30d7606cc490894108b24fa463b8cdf19b2339c448852f23d212140a693eb19154fa6a5986bb036624844a084590a5e47a40048485029a4fa44828c35186e3cd49f5c49721da3cea21ec9210c2e10f235dc1b329661e1c35d87f90ffe4fac6178ce32822339c63b89211282116464583550c2e514ca738c60a7d71aec0d987ff0ff252cc3c393eb29d750444c253eb9242250422c897b0c2e14bc00493eb28a624146238c35186e305c619835529cf49349448a5d05820b3c7de887d1f69514e9ba89008d7706cca598921128214b43c394e71022185c297802b090a157c4c286bb29d631dc64e8cd919ce338c6458cad092e514aa75c6171242250424289850056157c35d800927d253ac4828c37092e51b2a75c905186953a68ce9105128d539e490852d0f0e40fc41454e5878e04cc1e7548da91a480c33a8c8ea9c7319c24b8c7aa9c31a5c96354dd92965374a4354df8106387c1e654dd91225352a6dc5e70abd4bc623f92f0a99b415ca668c72a9b302d401d54d795022bc288bd11718f1535663884971909534e24e8c64a9a34f3c67354cfa95a251aa66ce9318e9532e0d18072805724ac01554c981ae18fa882d1051911531e34f8fc5233a4d42a62c37107fa0e7aa01c37128051aee386867f0d7550660c98f5e8d77187435d94190cc952ce0d98787124e250430b94b32986064c7af8900a987249c35f54c18bf614f48d5d1ab1db152fe66084df192552f60278427056952ee6538e9f181952e66548e9f181d52de64d8c1118be4f5c7d554b591be0bec46b54b38e4e50e2a54c425028143f66348c5318fa124487e549798a2377c62d5095a12a2f72214c1430851523e51e8a48844f4d3411354859912124462f541591b24b26a0a8c268367185c0d94e5981462dcc5d541b38da624844fc86d3124206cc21eca390eaa524438541b38da6248421e81b3104225042948009160b50b4a5242d5815e00ea0d9c1b30da6248421e8443160a52a44158a390b1615fc16a948f0e6906ce3698e5903661d54a4952a988562e4a0d9c6d31cb210f40d99497104106ce3698e590dd2248421e844303662504a5391e908b2064c2c5814d130a3d7c41592c926ba0baca1e92a920ad0bae62c890318c106ce3698e59124210f422187250e421afca488941236a258c0c9858b0d4a25547af94850a6220ac0d9901b04de01c47cf82eb082a0d0c1549396a96320ec19d884287e30f641f88bfca95f31bc6938c58a95b52b44438c5f209e31d2a56cc71209e316aa55c267042d08ae1158216a6df0df49b754a99256202c582876d0a6252247b9900700de22cc0e39484a91f4e1c3b68b050e4e255455c8fbd066e028a16ac76d160a197c6ca87231c3e4d3c7de87cd05aa2812a3fc8bb04de1f32943c237073d3dd63868f3e85570e8415583a49ccf0dd49e2443d8886399c49586d312be52a47ba947f103a01bca4486bf292227e44a089790dd2053482a80b51ebe11647cf9287291e20fc160935d287a41647d990e5087952a649588fb207d3dd67338f750b1624ac36994a7a92246d2a52ccd12947241c62454a198ca1274626549f8cc602bc6b95377879e0f1c9bb803aa93b3afc79d549b8cc6240408387750075524635b94910d7d3dd641388a11ee95266a0683a49ccf185c3698e591cce525e2c59492a92b42bc8e55493924247a48da9491838e5032733c6d31cb21ba4490895f08861f3c29886bf00de25044bc814d20aa399c22c8f9f016202ec8da8669291e52444028edca9232e5c1e8935d20a62c6c58c8e191452244c63b8fb718c1523ea47882707fa51a415083cca91f24043db83cea91b30143388c02a557052c5cb92ab028d522e63784971905522629885c50d6d521e6398497190d52160078170a90712446415481a902221c4408cd4a903335c4488cdc86670ce41998318a56712f41bc92b2a8ff204440e8530a8fb32a437a8cc2a8f73c446ca871f1c3d51e6480838106fe35caa3bc08909a1112e1b9844aa8eb24bca3854738392387aa2fcce719be30bc66c8ce328be3182a38c2db108551be1b98900a8db312c6238c431872514c61d52a598da313460d8c79186a319c6388c6917fe095437a866b25491af6311892b0d794ffe2bf93fea8d70dd41bb8d72833f067c0d083a49c27023c709546987fa5112a33d407188d4cae1fb932aa8cb0ffca22546385b251863ba884288871b4c221514d88fe0e82709c09109a51af600b86c1032a07140b8444ba19e0e92221c6bd0896) (ReplayFast.packedGroup 6 0x11646378c0b292a3ceaabcc1df0ea155de13f942c9e8724843699295128203047a15575a52a1a6c8b1427f924209faab9c67f0c7555c606f812caadf0fd41fb8bf8aadb034c94a556b81b629d2548ca91047a2da48d84a918626218c3b38a909fef0d5c515cff7145555a68b191e8aacf1b5c2e5556599ba330c85d88d6aabb185ca3a427f84fe55729becc5f18324df4627556398ea349c62f556187ca2fea36cc6170c7509fe13f8a750db205a48f4555da6ae556e30b86d328e955660728beeaaab1a6c68140f981f200eaaa3c6691a062eda432c79110ca49ca8e6c0d5074d340e30b8d02a2a726a48a94d659aca2da48e6550798720f6462855058f3a08f4548c2351f8d180630b80db2aa906d61e28a910c0106b60da81ad025918062ba85770b6a1802a1bd437182551d6a488642a8bf076c6a054378c2e1b34a7053578f1e06ca238c47123bd497e4a589472272221ca89520ba9022522237c46f0616113a8efc37926ad3ef6a1b8ce69acb2da47184d4d96d2553a691c8ef0b9509fe0d9827f0ece1e74aa38d232a0a35345b493f52a0d35363b394749a471d9c40888e508872d547de427f8366556c221827f11f61da43b58af70da655649e14443aab61f3ca40827f11fa1da43b58d6519b2338c66f91df2416205c64e8d230d9e3534374870d08863a4a905c16f19be336492f86cf1de6482a92fd3c316d248aca2f8984a417312461786cf1a9a25ec374870f0e26322c8ed899d001e37dc1248c61097a4dda6b2d55b1a4609fc0d986cf1de623ecaac876b0ed2497a691c6d3278509feaad81b30f3a348c13f822f04722da49e1894108fa01cc905955d15f109fe69181b30f3a551caad88bd10522d54ab093c316d20c4c1198d65130a09fc57c55618d9e250423e847b166a01caaafc4bf097a0042691c1b30f3a551caad8d23045e08e45b493c3128211f4039920b24be55763129559a6b23532905c6230d6e1d5c9054d2383661e74aad88292ab208cc5b491d7278509fe5aa823f062635943118d2304fe12d42598012aab706cc369894111de51f623e847b28f937de12a8df7217951f62e580729bdb0b3c6f693e31b5651f2aacc79d2a8e08fc18995578da625026b2c3811ac9551e779823d16d109fe11f8313061a2d54227954706f205b413f55058c46144c7b985e92a0955565b486429a67185c5b486431a6618ea13fc27f0686004a691cd230115517e24784b128bd551e5aa9547047d4c862089320a27f003c89f55538022004c00793490ce22bba937c37924dd01a60098e1f00d15546366863aaa9f18ec32180d90d4955369158b68aa97185caa4c6cd0d6d551e1898452aa8b1da43b5803aaa8733647438cdeaa83188c009816d0d8154fe82c9116a9530144a54553d9842329c7638c52aa77061c4d65539a6e2452a867c44b06e60c1c867553799b630c46708c8d18c631e467e8d55087954d62388452aa6732944838c3aa26b44d4621553198ce307c64b8c51087a31ea6adc47b1ab506ce36981b2aa5f0dfc16b8456aa57104c1cf54998bd6230aa26d44d190d50c67c69498836706cc31180172a56248435f89f92861520ea418c6ea9bb53744a352d59282148c96a552b8366148c0d9892f0c461afc0b492d51281549ea3f882aa19f433c227551f92963f347499138a86f318424e8c8aa5b7320c5918c589fa30f7c1f18c1c9f9b321c5918c5c88874b6c656402b8c4627e401594b100250dbe61f8267920e32fa0d9c617036624bc35b943708b23f341338617036624bc7e884430f9e1ba49fa86bf13f205a4223844912ea11ec4ae8915122e25c44b9890129e2490c70693c5042222f41e3951f0e3e00441a1834506de207ca9393d2aa53241c6695527aa4e52044a38b1d1642350c4cf95292a32237c4248c950bf632faa94cc4718be44e464483d309c9549e6708cc321763374a408ed19da2251aa8fc47b00e61f3c28a91b50a524524a078eb70082547c4839521994a325466993f31efa32faa8fccd719b633046538c972a2617ec3358ded14f215e2a8ecf7d09bd50de0d9892f12814a3610a89009f9b185c0d9892f0d6e099c30b81b3164e257448a8973286d1d1e3a38a7884cf06cc1338b27251923c61bf8fcc865f24bc35f84491085099ea97951d2a5654840fe95270c2e06cc4978fd108861f3ca8f86e90d7e27e4a948283103a25044bc844911ca23c413380110b9a1c7c9ae942d17622fc466f8c8b19b2514424f84a1093a0cbc4ce426784ce0d0aa94c1b3125e185c35f81692a3a549c4139529128154be0d9892f128206cc49786172a3a549c35f81692a522082a96d481128d54ae4af81b30c2e530c0b4816d2a420dfca93951d125e110c410945b0e4a004416e844f2a5311ec2948072aa4f06cc49786170f0e0e44a90552598ba1274643552382da115aa90c1b3251b3f449fa928caa3f185ca2d81b2aa3b185c0d9892f1fa24fd4946951b86fe4f12a8cce9311023f62a14c37f0ee250a413a8010aa2f11ec4a0545786fe515aa8ac90718894f7e66d8cd72a264f7aa2bc0890116021ca2b5139a272317aa89cc85093a316aa88cad31069543647f88fb2a193f460d9892f08860dcca8885c50c722da48678fd1089554460d9892f1de5509662c8c83093a5092a87c37308da4fc2a86c01104ce50a2a85c2190f05))) (q (q (ReplayFast.packedGroup 6 0x52ec62d542399ca335ca409422ac17582c3f187db1859582e64d87dd183d582662b843d1849581e11d94c4a4ef08d493b5605abfe0f745fd40459ef60112b01c12115e501161a98044ab2b52c4aca5601980212445fe4e6d87ba39b2affc3d307ae3002afec31300e557ee210891aabf330c48538c189d1b32fc6648c251902330c7468c56ab5b1f8c6135503aa0656b2afbc907188d57d64838c82abe731044248c44abe3310460b8fb9186d34c66988ae711bd57be8579182abdb172cac055eb86aa2124a8c500b9092402aaf4c849181d579e65f8cc9184a315ca808c80abcb0f541f68bfc964b2c948f155e3a9ae15daaf0c00f1549577e667888719a51cc63b58730ab330f74889421186ea40bc48082112b3151ae01f808b28d552bea578cd2abbb520443f8ce0a86b0044a1a542399ba30b462f94232ac5576e6c68a0f0492123ca2e8d3cabb3043c05f55d785aa2e4a986c00f261949fe56783e101d649fa955c0d908321a7495555d5920e30d2557c53d155d574e200904306e2539c480928b0ee60b52ae8c53d0cd63c72ae7c0170215573679a8c4aab9732644488c9eab930f5462455c790d6518aae2ca49278d570e5688ae6ab8321e4119879cab7f2da449c823d0f3956f663a8c1b1d3231926eed2950c0229d46ee8940ab77335cadccc8918be10f461655b799aa321c62e843d185556d66548d4b181d56ce66181e1181d56c611d9468ab5f38544a055ad844a37ae4938deaaaeb55d436c55ab8d3e124492355a9846e5312ad2c5e90a26022aacac8a3108555460df81c902915536207822d074d4536207914caa931eb45668a211bbd529ea538cd89a9b08f46a655439c624a540e2940ca94f10f4630542b97ca4f3c5e853ff8e225522986c01100262a92978c6b32a993fde6418cbf194a316460581e1165d28be6b7808880571dcc015460180da180213fc0fb0075089613f822526b90c766a98d4311161eac18f88d8844b248413f822510460a0c41087cf0c2e1b4c7fb8ccf19963344443942d2b0e302c9789025261a261466684d50906250442393ff16362c6458e8ebd1c322b4c6a18d3d122620d446c83e5063a08041788357145e097a9ffd42b19994bc67fb827f0c2e089441086d319a250b4ac38c0b1996333c49086930e165544ad2897b294e034c0d985c70a3e320c69d887b27fe0fdc16b8ca5165a19d42478ada9fef09fc1128823050620843e786a71206241c66c8ce31892221c9788cc7261a337c424898509aa565458d8b19163a3af45698d432a8635b487888d911ae173c283831d05e23fdaacaccdf28571b4c30b89211cde3f3a986c6d3124226142418941167a21aca1552f1920609fc30b822510421b4c4838c492b0e304c66c892110461a4c385955101b606cc2e3959510f6337ca53897b046e4bc49ff8c8b261a36ac6568c612b4f2c6c51e8bf6ab4b5654036942a9347268c6d541b7931606daad1d5690c7d568661f867b17f5567e24f91aeab3b0b04acdcad31ad95666189830f0569565e4358b0f108556563678921167a06cc4a086cf0012564e49d8b34a8d7183c2c953ff8d0e1c349ff9550a7df42445b4539f8c2e561c06c955527de2da2347c68f270a4e7c28f946aa73f4e14ac3939f27e1564617182168333065c0cc83a09f933f24a35422584fe08949ae55878d364b1a9f7d0910365486e47489409ba70ce42284d2385a6113a453c1011ba52076009921a8cb32184453907e8757103c11b82b4844b09fc3e78225103a348c9f78cd9193a337c44886d312f2322cac186e91f9e267458d8b1f1642276c75e8f15133e550c26f8cad2b0e31dc1d588e903650eae3868cc704921ba430b863b252a19a432c86850182304c0f091830e9e31242b68dd7025e049c1d58c60ab0f1b4c30b892111d206cc4a08ef30c764a5423e868501ba3ab6756838112014fbe13f8d23044a20743e795830dd2240c66593ef192a33347e78b1b1d7a38649f984df0e1a1b4c4bc8cbf190619dc489942d07ee4e3c6054d2384fe561c66886d3294621740d989211a465602ac3c85d0366248413f86d311de172cac3558f88f60b6ca3888fd08a9563624b89791915560e4908dea9d1f0dec7475567986a467461b53cf813a025c5ea853d0aed4bc61b9807108ea08dc97894c51f79217e23a823706e60e7a413c92b2acd0896474885f185e336413f882703662484ac18cdf1122089463b93cf128e2c844cf86170da625e44a0863b1916554422c869b198e304c1f991caa79f1b4caa891bb29a1089642f8cd92b06337c4488921036630bc13f8cd1104e1b4c4bc8ef32aa246ec62493cf044a476c7a1c9471b223d0aa4aca8f2929560e49081b310be09fc66888272b061b4cac094a2ab17226c2a087a8896712cc25a913eab1312fc25e913ea92b347c2ff81d90e99217ea4a885d04fe209ca4a885f12561b4cac3d5812859559e5b48a38a8572da430b860101b650aa42fc85f0c1214a4ab355858132026c2755079801e41e22e8c5d10f51560e42e86092acd55ee30485caa76f55ec7f993b6ab0300244a0557b9256114422781692af555fe06f8128aafb094c44e87aaaaf70b6c0395577806e00d43d655518c2e1a4caa84f2f860e3cbaa4ad57704fe209c4818979124225dc36993ef184e320c65f88e907ea06cc4a08ef32aaa) (ReplayFast.packedGroup 6 0x320cb648cbeadb70b5c22a50c5991a431461856d99b6202146b387c6adaf0d0446156d5807a00fc3e456d38aae144ab68cc8f1926326c9838c98ad9f4cbc289568198a6315c37a9680ad9b1f243e2833f11854d8e9b18e58ad971534833511da23a3322a91c92f0f8e09d4106952324815b266528cd318b2596e37a965aa01f102c807565b94ae596a6d8c7c91a8a1f126b5c8090aba35ac6d855ad8f8e17a43e452d1ab5a4b443cb56c790c6462c88d4db18aba00f43e448a5881636c2430c8a510c220fab62c7dd1d315b0e3b4876b011156b63cd90c716aa5b0a6e3cdc72b5a3252a8ad51519995b0e1bf844eab5b56b466556c1862a0912b5fc019218d5af63b382db10ce210ab5dc79b062a1e5ab5cc421202d5ade1eb8e1c96c72d8c5d48be91a815ad65ad8ba117c23502b59c03f0076199ab3bc101081a59dc86054df899e537a1afc35f04da0af2b04cc6d2c123202ae5c8fd079d0e463b583909ba7374c22a52e5992a325cae58c1f25ca3142b58c1091c3d45d61bf9174ad5f086415c56ad8e9e235427545bf8b32165c2df860eab7756ec63a56ab9906316421e8c26a9a7319460d8c6f25ca3132a56c3b1214e534a7d9d4ad1f6652844a756a9903e5a9e21091a8ad375a6c64356a5894246bab50d6a11b195a8e63392c318355a860428a0ead3f020c9a04fbf88163efab05d60b19ae30a43fa8c96ad3b127470e5571aae2199ab4dccc32b6642ec3a75695990632fc6678ccd181632540f085fb2d095a4ea408ccb1906333c62c8c95093a1f6cb4a4de7a9025a0c58d8b1d1d7a350c6f38c852d263352b4ccc85133a321a773c84712763b9ab4bccc319ba32646078f13185536c61bc84bd1b615176a2e8e86ad2b332c6668fa71d0d5a4e66b8c2910923ee2b48c3d307b6305ab47c907186551f6a3e8940ad1b57cc623568b87a60ec2b44cc5918ba212462f568784721e7ab42c74f1c663f3ab41d66b2a2659ac7e79524a7cf321460e93e7190d5a0662e8c4f18be599460c567f9a8628fab3ec2390f311b0630e866111061b02123c313048d59ee18a8246acf30cd415e4d8982023622b3bc085079559d601d803d0795387670e8948a02b40547975673ab1e58c2b38ccbf2cdf3314661900b184959b66658ccf19a6309c3ee9424acd752044a75669823e31eaac8c76706e608d4ac8566780da08f45ae566586aa546295cc79d03661e62683c7db25711d1636184e509d611643a28d071281598e8e28750a2a7361c8a989bcacc348ac173565f89320d3427556598bf65962b2ec379078d596e37a8fe0acb3438c46f5657993e019c63156558a7e1ea2826c53d20994d0e9a1812caca720348c8565187d207843a788d509da13ac23284672b3f1284acf564f91b23664276564d83c255c2190c32111a6347c0d5874eac9703b44c741dd83ba1d2ab23cb1b15d62ad4b23874eac9307643a75647929e136c46f53b1893a0f4c9d856459ef6235c43f8c2aabc30d3446c4bbb806e00cc01a9238916f22dc1c0816f177513162619427098a004caf055fb8d4628be40f95fa916f24bc45b82e1145e1dcc4225643928e21f46b752cf8ee64b3a7e9c8191fa559061ed8e04ac7f2054539563d83c20f747368e65165d46463b39190ac774c645fd5639983a5704627563798163164b1ace9f1d5e39b2b19c249243158c63e88fb9158a3b1a8a0ca990a2a4502b17ccd310c63382b16c167034558ae7579002ac53003c009801115dd589e3e8887f1c9b21247265625802e00641c156238b86183aadfd1af0e9d50864a19420a54f00549534f138cf23c4a6eed5bf1bb9515e1c09456a9271b4ca49493f898e24fa71cc67d1c7136e63fb8db8a0bf1ff482f52f190d64bc2b10c7d509bd4ea649793a8ab831f7467e538b882a4e2aac7c8c92b813db61be8f6c84c311dc13053b1876203c407793b0808b007c0224d4d8c2e3532a8fc9432a3d2c961e98b24955f19ac557546b807251aa953d2a702ed4f0e49193c2a257150489555758da655d218ec7d1063937764908ddca5ab248c96a4df787ce37daa2bc8fd28ad510630a9440927f22ec49f4e398fee38e26dcc67d1b714e0e3f8938280171f8c005522786e6489a82fc69b20bd4bc648f958e8d631ac4978557d8fae55f2aa0c92f2a81433e03890cea9e718e4a795605925a1ada9b3d36702894e2e30a938a9e1b1f9c78650678032419a684c42f1a1138be13c8e2e9f9323fc7e4465980da1962347c6150d1d57764958b76945f22dc51743ab86c20eaaae0c7a12bb951c649694709ab7248c6ad46bd8d7a4eaa98bc375262d3b3e30d8ece9d171dc47454f478c2a3d1a7aac7651ea94e3e323938e9ecf1dac7b352358cd648d2803c617200d09861b88260a08309e4820553f885e54faa46c4d52c0950ce3b595c08db31b4c36c48f1925a23c2678c38519e150be1fd9432a833242ca4653a38bce50ba998c71727454a061ba93309de7248c77945af8b5e4a024ddc7651375111e223941895c70dcc5715259862e4962b0dcd3f135a347cb0d8986ac3f026404d84eca237218c88d561d8dee07643a5561b9116096612c87aaac3309743d55617992631ec61c9183180558563b3961390c65846aca8798952324843b3886315221e62b07c4971e7643949e3553799b654dc3ee8c30ac1b24ec2958008a977)) (q (ReplayFast.packedGroup 6 0xbfe0ec90e28283257c0a0426386fe004416e9427089d0506369826312ba1c843888cf50146249caae8515028232746568cdf198e338c66c853d0fb617ec72a8bc28283249c39087110282098caae91e90a5e149c28a80a30c2e1314398958105fe059c53a44c592ba1c843888cf50dd2028c482913485ff2bd400d8afb05fe2c1a131c1410e22417439080a312ba185c493839104c6145429393f515ea006c57d8b0715f20bfe5778a071559098e30b944282831b4c0a087270146249c8f481719dba3e34ad7905482831b4c4ae80a304c6050426282ff0a1a1ddc16e87210e222cb4a16817085ff028c4ae87110e42185c17f8170898b1c9c392971900221dda0b8ccdf19c63344424817085ff553ca1642638e4a130c26289031f110506493814123d205a49fa895d01461c8438886172036550496a8373108e50b40b8cc9d195a337c6638ce3023e33620a0c0a30e421c942b18617124e406c75685132a81028e36980a30c2e249c39086b68147185c493817101461b34388826320324eac9c381c50aba021455c40a382e2028c0a08171279a0bfc9c386bd115e1db430b89272032550c2ae93570f890bfe0b88617202222bc3b693cd0e4a1c9c5cd82ff19d2157472c935701664a52051c1710146249c51c8141915e1db4aee8b68814705c4457876d279a2574493872701462e6c31e896d177e26240a096f29313249c3b6903e8c7b1c9439381710eda22bc5cd80a3279a2574493863d2a4e36c231ec55d0a125d2436c43838fe23252101c7e719a105c6369943912be080a0a0c0510c2e005c3b790330f8e524435f850904f218f40b893ad2a9e1094352818f0281080e1c182ff0da6080a17fc7250e4e2dcc3b28d4d0a4e5bca101c38304061c9c39292408407257438893cd29261a9439289890ede15741c1872716e61ba449386a7117602244b187cb014e0334124826f04f24a5ca6180511b9a4eb428a8531175e059c2d58941248611640a083d1287a080c64e8cdf198e338c6688c2f18c2322c2fd88491ef636649264203a87a373467a891316122c045858b0d1a6a1e8c78a899f277a5d1c10194852df9080e6c391ff1a86425cba58eeb0bf626548e1917f0d922aa4555974d130e018416182ff04055d36470890325915d2e63d8c51249a307aba3cc571f2232024c4c3830e4e1c949e68617124e5bccba38db087071b4c9e68617124e0e0c4aa80a32e1251d21c1c7250e4e2dcc38893cd12ba249c1c1876f2e1253ac044898925290e0e45d87250e4e2dcc38893cd12ba185c493949320365d24a3f916910560e0c53d80bb29850e0e00b85272a9e0e0aba4c61727465d1e284947481471c9439380a2ae8b034cb975743a61a5d06481913eae63130cb988088a79b257c3698927279a28e2aa0c37f14f54f3630b89270e4a1c9c5b993cd0eca24041c095412e3229eaaa0c927279a1d9430b89010702257438887270e4a2dcc82e80890da6149ca21d2950c761a9406b8a7528f94f3639293cd12ba20acaa0944303665c245d7947f2e3155064ae87110c2e1b4caa78b04aa4730fc6238e7b18714f3630b8927279a5cdca919540ae6f1d9429383912e822402aa0c9272a81548e9e687250e4e548cb9b524192aa4902ba0c3812da94f36ac187250e4e548c6a6895f27991fb63f587ed183d353638887270e4a25743b296bb0f365bcc6d88d4d047e5c646b8973d84de4dfa9e6c9630db2257438886a50c2e1b4caa786d30e4a1c9ca91871112ba185c4938643019a41744aa924101121dbc3e3947d04de211c9e6973d19165cfe4818c82ae7b5cf448194a2ae7b334464a8cbf2726309ab9dc90326195ce6b9c851f007200fc2df57398c2e18ec368946b0c1e15342c856f38e4a1c9cb8355419eb252243b796f32a815cdea1f86d327ea36c44aa876f007a1f2ab9ac26f0f953f1692393490d3e207455d963d1f895cce0ef84e6ae630e04358572f86e6112c23a830708a95cb65b49474ae57066c75b572986f64f12b93c8d92be2241c964572584e24d02916d22d0b7d5c8e26c83ceae430de4358571f898e256ab8ec3e717f1359630b8d64ae370dec6ac57198e4a1c9c00957178d3a5ae20cdc1f9032e066c31f57159872241c64a571397f6241c60555abab563f12b88c01700320e0c81e5679ad3e3514b3c53ef819a1902681c69d0c2e4b1c06c841927de1a7420c8d030366246ab87c6991c155c3641f970b93a2211242fc41710bd59a66449669190d394e7298c1119ba047c62f8f7918592b1656292c2ae1327440d954c38c2e530ab34cc85190259a463e504d8cde1f74826527f8a4e431a7bcc53d1ef2095493f524b9166492ab83c55d1b615c16138840b1b463eeab81cc6718ea1fd460d570191662112b7fc03f007a0224b6a87cb0eda230ab7ec3af18bd5beeb4b8c8696e70064008855d11762dcab7cc4191715548e3b8837f0022509c45d9522adef22ec044854d206506660cc81f89eb3130c7ac56f58b82183ab79c8b90aae1f12b78ca3d2d155bbe2688456a11f1d943b8876f1036423c00d8af7154a57ac57f56ed811a021c1c08456add7179c2f587c4acc31cd49978db088af598422b56e9866a0cc43e356e7866e0cec3e356e5994a31648018c0aadc732bc6258c6320063052b70cc9b11023262b6fd10319a55b762bd8762ad93) (ReplayFast.packedGroup 6 0x1c4e8eb924e8b471ba4927870d120a168cb418b1b1d7a1b3e367870d0c2e1c4c8eb875526b21e24a338ef32925168e0518cdb195e563c3c091d7193d054636686e901461a9c677926716d62ec45f88cdf19ce31846718fbd1916334466c887f10925a0ca2e90452a322c6458e825d06a6175c2838a2915a6350c6b688d70b5a168c5458a1f078a0184914815108be3eda933c6cd0146493c38686cf19de1ba430b935d0eaa5a0ca168903258e2c6c6418ca51816386490b46cd8d9a1d94389c9210146185c36989850eaa4d64a49852f23d24d5c0b484c48d9b1b3405194930eaa2612366d3bf249e1c4c387870d0d9a24bc30b86e901464d643aa91e90e164fd49ae82eb24ce080ca8f8b1b147a38649de927b19a2320c64a83df0ce2244a93dc903120e322c6248bf7286d499e28f852928ae4b7445f894106160c54227942928ed493e0518984a483240c6675213847a1e62906c01328692dce70f808316e547ee3ff922495eb004c007801115e9397e10c8e5ea3cb1e9425451e1a9f230ca8eeca29278d2b165628ec6a2bf1d943fc87c4a26b321464b92c3185141de12491e109d541560f0834509d540ee07f9266a0335044a004ff7ac1233027c6c0590f2d3e2644596189ee7095414c45dd936226b44c785dd01de48427afc77117253be69348ef89e430d4c42688d89dc7116c24982c922be42a2442c849110a0b2474c95c31ad93b76138937e9d9f21341a888d88bbb26e44c380ef0bb93ab6a418c589ceb1fc472ac7f3183d37ae3b8826b2b5935d681891fb185d0e0e1018ce3199e1fac64d42038706080c64e43838fca0e0a6a6c6f724f533ee1ef8cfa9a6745e4b2c4cfdab0a438c69f845d09c933de22e8d3e99d31fec3b28db096e7452c6eb907896d31db4404924a965f41dc6414b0588b62c924ecd68f18b114e6afa8c3685ff17ec29c8e7b05fe1d3a493d74718d9028e4af80a28e4f09c492744498d364832139c4c704e60dec1e74263978247945de40a38c2e249c9ff958313b2028c224852904c61c9c58280d30146249c36989632b02002476781fb2c5a2cf2582c9d901461124294851f04c6185c49386d32b02410c5a24afbad56332a57ccccf197e302c61392c916ea320a51cca39188127664ae80a3089214b458244498da61122392d25923b91c86482913e88931124a1c46d199e233cc62446b3902e39d21f8c3f11e422fea224c2630c2e249c369929708925242131c617124e4ffc131458784720ada261c6d314ea3bca23ac4c31a45098e6f5847504c61b4c051852d0c2e2bea23ac95d0e4a3e2405182630a5a185c493858708ea0dccab68ce88d6307841ee8b2e8b0f25743928f890986028c131852d0c2e249c4ec8b690da21acc67b86b105a60e04a9a85870e424da2392c6d315f111d635986d116d2028c49383732e5e5d1423a8dd30c6a1c9c3929719002251aa2c3cb69014614b426196c316e65aec2c38dfa99ef1304b904721814614b430b869b0c820334393872112ba130cb618b731f1e37ec40b85891dc65caa57cc2630c2e1c8467b8af913b133a6b61890097371d949484af98e42028c30b912d0d3614b4ab6903b0c024a5406087270e4a258c6ee8a7512b223f43b587692d863bcc01e83cf1f89276613180a30a5a4a5430b912d0d36249c8b548b7981a2ff467e8bf884c71b4c4ec80a30a52147c57c895d116e1c9c49391e904c653ccac08e1510f63d7c58349d98da62762577c1d7235d27663938af90c02028caaa81f7116e257460987212a8e3e246568cc70e4a185c493956d0c764a54577949112ba337c6718cd910fe4a54060872101465554ab6903b18263344424837312ba3e242618721195a2cb44b182c1066e322c1e781e118c20f74597951113b12bbe06088bb15de484c6cd8901010a0cc413c8373071e0e4c6308c7709fe58f46454af992ba22dca5242638e4e1c9449393f515f24b7413145af8a3635d42d74b738d662da4493952f2e6122de36987270e4a5cec0518927285a22dc1bb956d01a614a48f4816700e62c1eac0800923b922de45b87270146249ca498b070a3e47a42c5857d0112380c0b84b078c2e22dc57dc92728e92bbe405826f2dee1dc43e34aad8a9a144a51ccc5929065b92503cf9f12812656411804d0b2922de3938725116e5cea4c4c76f0ee202224b6c54d0ede144a45bc8b71de650b245bc4c30e42028c4ae86171c2a22dcac3837312c62cb45888bb709b20b4c16e833702de01cc1e78089203647d43b7917d19de03044898b0b1c6e240c7fb48b789861c9c39280a3124e22dc4b692dd27ea098c044496d8c2e14a4aba86be916f005c28f8d332aea356a388cc6718de588463440a38146560a35ec6d310d6545a0a0c5152a9d028e4af895d0e421c4467a80a30dd2050449386bd193a3e246638cd9195a338c45b853d0fb617ec4ef85710a2a556a35ec6d30e2225743908cf501461ba40a0861708921af4aa7851512da33bc4c48903199e325465f94c1194926264818cca92db4d5c54846bd82822554a16876710c63dca224c95512b21b4c30b8927116e4fd48ba971914f64edc434883f0d7e11244a045638ac6335231ecccb192a32943ef84de82831b4c0a0456d8a6615b4ab8456399523264b108ccc82830504a1c42338ed608cc3cc44c594ea01cc4a083130f31)))) (q (q (q (ReplayFast.packedGroup 6 0x326c91a866b19ae024c06f931e90a30dc4428848327e12146416869d10a1346e36386eb1a3521463758a95163247dcb7c952c909f10041b88779105a213c42886eb148e1a744ba895d02ae1b1c68dd1730d5e31d40a6892308f2374c22a9015073d055e6728c8908020dc43758b67175a2fb4141882d135a26c40ab96f923ee294458d894b1a36251a0abcce50dd62d9c5d68bed2a5a52049ec8cd716362c84124824f04a63af41e383cb2b16595424780df1372263c0ec8157037147de20083710e72014464d866b0126037c507814922ab55440cc514d9d323c047da50efadbe52ba806c57d0aba18dc91f4fbb89ca139c1a4945e942f01cc53a8a1683db1a6c0f6441b91fa23fc28941ed83da106c0258f9781b2051a397c72f01461cd20f6c68f03d937766718cd91a7a337a0f6c1ed06e21a6c20d80d9243e19048a685c52b0d07b634d841b1ce2036490f81ed0c82561c08885c51bb9089605182249c0732e46628093195537761bb914c9ac711fc9c48072976723e447a8fbb04e2368a515c34909264742471c0db00da238c5158bb3074a08d43718d6295ef186457b4d638c8a18fc2938af78c362bda5d9c06f001128ae4718a1f81b601bc00489190741238e06d806d11fe4c9429386e30c851e2e06d84190d3a48740a546f787b609546b18ec68de7247c460456f825245543a7456998c631e4625864708b612443c544c398c6323460a83dd03c203ac39c864717ea2ed45b7897119ca130c4718c791cda58f4b1a8a3b148228f406086f30dee2b0471b8a211e2a298409686512cbe4c6427389bd1a3e30c422c81871352105c67e8049074e16e42b78569043208ec3c18cd291c725c46728921182a078423c86d31282238c4fb8417123230c48da9319018229844ed812893ef0dcc1d0927d01b60c5403948e3924211e436989410c2e10bc4b88c150c8e171c43486b70c76190c374869911c62f9a261c9711242123c88b8373165a2c4423c81690da6185c26189410d6e2cf4185904710f640542e3839f123218ea471c0c111c604a48fb809291c732f47cb861701a651bca8d876f15ed212e47189408f17312cb718c15147a298480647138d0a345a367c8ff1b9d195e0518c6a8b471d9c433950489571bfc3778c690cfe31b21dbc92129e50d5e36986dd18d61bbc63642eb8eca24020f1d58302a3054417585a318c2028c6738ce30dd2337c7498b1b14a225ec66384d50c2e1b4c3c586690e261b3c3e786690146339c67186e919be3a4c58f8f15163a350c58d8a3d198e24844408bf116d61a9c64e87db0bf633643a4874f0eca06141ab88dd0cae411c65686a52932044c1db884b03c60d1c4fb85b11a7d0ede0d284ab01e21cd41db85e704921f2a32bc0a30e3e195cb66484b9762028c3528113136617344fc87348e2719a40518ce71d262c7c78a8b1d1a862c6c528888117e22dac35387130bf63274367c6810d361b3c656478b8da6248405191b5292647a49e1819114e91c4e50f87488b47168c0a882eb0e264f2a2d1c15112f6168a0d5c1ab03520ec22d1c61705d6054437485a3120a1c4c6228c330f163a4c3f8890d19fe2c6c61c8a5126e61a0434d8c3b1d3e2fea3c5c71318661ba4353884b290254b458d8b1d163e38646a18f15145630e48d986690d36558448947138da6248430b84830e2625043b4878b0e623ba43d24a2ba3ce311459d8a2b187d212e30b86e901461a9c3b28713188a2cec5e08c33187e44947498b1b163a2c7c70c8d431e2a28ac4258c39122619a49b94a2b8cee17ec7758a1f91ae1d3c0c2835690970f641f2950717f61a6c9b947138da6248430b84831bba2504297852723d21e5453a94590f4a27e40b48375286116be9b98c388b471b4c49082eb02a2028c4828c4b0906168c4a087690ed61e2c7748af68b471b4c49086170146120c6ee89410a4e47a453a8795274205a4a4843579096213487742eb82a20bac4bd8cdf0146339c3748c6109aa1a9c66385a319c622046688e9316322b4c6b68b1d1a862c6c75e884919de3364a8c90f111ae0c7458995c105e20d5c2f985071455168e30b8cd119be028c6738ce30dd23a4c49086d313f22c6c5288c610d4e168c10185af195a241c624870d2b0e1b3e74f8c128b5f338c10187cf0e3e37f43408d9528f6380c8da80af2e71168e66388811d262c746a18b1b14a22b0c4248c6111ae17cc2fd8c9d0b5e1e0c48382191892120cac38ee918264914656870d1d3d0bae38982eb24821b4c30b8cef0dd2028c2d18903199a31647498b1b14a23864367942d271e409460583e512251b3e6658c590d9e5482389c97b02a10bae92086d30c2e1ba405182eb0f9e080c3f28cd3199a31647498b1b14a21b3c39185530d0251ec8dd8e03236a147ca4f46cf99d63294a168e9f0d9b561c60542eb85d61ba40a885a30d9e1b4c36683e5285a240c9c78c0a8d9b1b3c36980a3285a240c9c796df204a1b32367c6cf12063162367c6d30c2e248405186cf07ca240ca1696df197e302c241950f2b0e25046378c95108e2d82386c669176e4b1c5d946cf8146240cb6f8ceb0d9b169c4a345a381464d720a8c6cd02a2168c6718cd90d9e1f6c3898c9c8d9f028c7de924f0e1a475ca2845a382a21b3437480a30b463394b418b1b1d7a028c48286cf1309168e0a886cd0b45) (ReplayFast.packedGroup 6 0x1a0c539891b08161c4c28f83d112e625d44ae89710c2a3d4c988858106ae01b43738f8b25c6452416a906d011a0dac9938d1d123e248c39d906fa90241bc83fcfb52942252268ec6e7128224043ba8e1486af1c4c2948f53262214cc7a388830a3e25d44ae807306ae4b8c08280b7001e41fc49e89331ba6132a1abc88301be1c4c4ae897312ea1a0c30a8d7301ba18fc49e89331272518c770873b2902347451e8b1b06ae5a0a83fd3110a663d1c06f895d12e625d430a801525c6041405b800f126624e491589010e761ddc83f887d1a3a28f458d925f06af3ed41ab4d1da7de52b462d8c59189e1f4468e4f5381be25744b989750d06185437481cb20da042c399863f012224f449984d11ea61cec7d9906f96362c8451e899f162f4ffca568a0798662ff4627918318991cee6728c8d1992312c6318c79222e3a0470d90c48e271a0c97393ad240908464b9897512ba25c43418615102a207c48b880904224e2c1e0810121a61c4c90285e7203e1b6492187331de2133415383cc87831f3c4b9897512ba1a0c30a83c10dc6496c7c58515240a035c06680df00e6171c29181b31ae6281c39d93d2940f247c8ba8a068e772c5c39d93ee962f520451f8a3d1aa62c6cb4186e9262214cc3d4951312911ceea4093d927fe41bc2fd8aeb15ce29f4167968325d61ba439d912126210f064ae87cf12e625d43418615162e198c32f80df01f61ba41e093d329025a0c58d8b1d147a350c9ec93ef27fe41be8378c8318824f5c62c53ff987e32049eb8c56a7df44e46448c472d16317a837d06f1cf94f6661c8c7b18a24f5e24e968aa0df5a3442496892a4a5a2c64343c180da2cf41e08e4d83661b621e0c06d167a247c83792f107812c5e038895d0f9e25cc4ba86830c2a14cc8f9927b24b61b64361893312722c5c9eb93cd19ca33246698c9f19b633842fd958f1c994f5ea3194710a2235ca9e6d4812d264f34975c94712924bac64086ef18fd4f3658d8b1d1d7a350c3d48cd71982325c66a85fb1092235a975c49d2272549462a8c512d12315c37785fb2a32136c9944ee186fe5b6a58bc07123e6496c49c89330d0614cc4ae87cf12ea18549e983c129022c5c00c855f0bce35dc06f8d1d18ca321c9758c849a3b347458d8a3d1d7a1ea4a898c432d16316a68ec9471e760d5a58bcee11ae52536288890087831854b8894631ae508464048917103e20543e7897312ea25744b886830c2a013c1e0925b25ce1b6436186e3127a24cc49c885f042208dc94394c511fa25346bb86630dd2179c82585330e6620ec04682ed06320d149e58d1d19ca32346648cd3193e33840f085fb10922c5a68ed4811a394f2e60a8c0d181630445ff953f152d25361e0925b0dc62024341881f25ce245c49e928711fa08dca6289330c2a013c108885f0db21f3c4b9897512ba25c406f8e29011a072c1409311056a14ccacb894d182a30345ff8c0f25d754fca2e494d8d862534a408d1d06ae3ed458d8ebd0f5232d43778cc09a3b414c58d8b1f1d7a3c543d48cd71982437c64b494d99ca323466d8ce1222e566463143c19012245c40f8815240a4eb41e08371129a1b8c49e9286929b1a0c30a895d12ea205440f8917101248140838109129a197c1b889731f16036c68e80091d1f4a1c0394d1d86e2171c29181b31de659d43998e8f01223e724a6d1f30a12016401f86e50b8e02447478ef3099d0f0640f8809240a20549d6810707824c448f9806f0dca03747c543c18c2a1a0c40a881f276e202490293ad0212245c3e7897312ea25744b886e920961ccc04883c10c7e1b0c3728933127214c46e88d1d25d64f4c29c894d2e254efe4838c36929b537458f8b211e2a267c2b7961704ce311c86f8c3e84cf460c133456f98da319c86f8c748783041c06f804f01820374037806d0a6237441b5801925d6091415a82490782240448f856f29025a649df894d18194efe4ce948720892536a6a8cc1188631c44a693bda15e46022b7cce5191a332464f8c15189619e42fd83e903c215ba9dbd1b50da624848b552058d0618549028d76a75b1a0c30a9325270f023c0e5933780b24c42992d06d021618fc00b86e50a614b9e30a864126d202bc00b8d7729b6198a948c0eb0cde024a922d2451b2a3c440578105236a1ccc83d85eb05464cda93dc69d0c364fba429c85325cd499e53c87a32469493eb1a8c62a48324543cb51f790da3d12862cc8d08b6460486295fb182945561c09540a0fb08641c54e6588ca0fa4276835312e233922e0c5c111f646520eec6c703b9346e4ac907c8b13162402846b1a00619bc73286b0909f0dc4206923d01b21a7497b891b05420ab41e38fa122aa052a0abc15719ba0dc420686eb0ef2213c34e895d12ea33946448d1b163629448fb921da47a036449e80091d4314a43224d1b929646744a3848f18ea21f46b78ff308f23a82427c69d109d21464049704909f57ec64d840d12364a643e7895d19ae4f5c672921d15322abc6a9848f2c661eb20abc40d0dd6191c416869d12361f3c4ae8157185a57ec94c8c9b0cd64f720abc8510d3a0dc42068ac112361f3c42781570f06145491e80d9127a19120abc8510d3a0dc4206891b0f9e25744ba8779148e20b468d821904460e7c0ab85ab00112146428922992ba3392428ca9510a248761b8840d2bf6)) (q (ReplayFast.packedGroup 6 0x3c00986691ae644fc008800f00264d24aa98de50cea2aec54486dd2b0d1bf636e863e8b2b18546b9403d8a5a00fc043808b011200e401e91d70d26370c59485970b264d243e787fd101e205c2f7896112f61cfc00d907926a21a7c1aa80dd8dfe221c768403d8a5a00fc043808b011200e440e803d101e47dc43685970b2a1e7c47a88fb0eca1a64340869b0c1225e439f913f26922aec34f86fd01ba190a37ec6c30da61b8c59482390dd641e43f08bde807b022c0448087103a14b401f803928ee4d2437e87650ece00f436186d30dca2ca4307946b0dd6165433486990d361f3c40b913f157641e45ef83f90d3e244c58082cf12c654b49a8403d8dfa1d9447d88f50a5a51dc53d803f011600e489686430cd21a6c01e860f0b2a1e1406ec9412b02452201ec0c10076021c0458089007200f4037887701ba25043d28ef3232e0e741cc8fc5056a4a2a37ec08b010e022429694772692207453d803b28f61bf4037807110ee285c8e4879d0f9e205c409873f044a41e411f913f16521e947798de50dd61a7c54f83f528de244c58d8b01298e34d448e843d12822bf41cb928a8dfb51ec0458087011214b4a3b93490036207401f8a690072296c307946b0b2a19a434c869b0f9e1ff440b913f15761cfc112907907f22ca44898b091602354c3d1939d01261bf429f80e501d22fac69e8af510c6247c3ce947d2b2951ee0458087011214b437196bb10f2204c3ce913f047a2a22a3bd1bb0d021b94a354da18d263682a37ce1914a2021c04580890cda48d448996290fb247dc906545f80260044007894b13ca376c3749457a6922a6c30e96b2a8a329f452885f1238634827bec53d1efa2c4aa21c641287317147c54e278dd215ba229c6871c4d113622988f9089950de69780db150d50d652e82cf12964d72a18c371228550a632e81cb1b614946b758db10396198a133c37106ea38a4997826682971a0c20c878b01b2051c0a5897524a1509e20c83711de243040df8198a82320241b8934726aa5c12a00c76513ea419683287c8a7df01342cd4f6d9a26156413887ff0eca56b476e8f6d2daa0dec7d88f672d614f6697f863ea7af102c80b53cb923e210a9dbc6190a4e190c92c879ca75b2f640518bf4a6d31bd43758c6301463152992ccfb0cee244a85cd0b9163d4bb644392eca5d7499c82652e386aa1f6c2fd804303c21d4455a8ab7119629f46a18ea70aee1e9c6834f318dfe3cc2385c6950e153ad64928eb49757251c8298fcd10fa0dcc3b6892d1ade40f47228baaa56f4a446054cf788be33da922d5b3190d48c66408c57181239b46364fa5990230947d28c08a457301c63f8c231f4b0fcc7d2516d98d24486ad38b2aa11b2cac7608e6c9c1b278409646b98c2e3834043945b0d712bfe1b9892f12024f143b78afe8a07010c0f089db147a29f409692b50aee43dc2a380e30a06423288bc455089e071495b50dd891e113c862d1172a7e5282837d0231941406662a849d18fd40063258c0519463b2463e4f53aa7e0eba718c621020a45b43304e1b94d629b44dc80610bbe52d22b7cb23093a5bc458d4357925e38c214fc10b04cf072c32f40af8d0618544b8895d12ea25cc108891b2d4e29cc1e8840b015e49141ab829f0d861b94369893d1266400447e876d0ede1dc46e8864105aa527c6bb855b0dd21ccc7fa8e1b1ea6547c58f8f152e2615bcb0b94ff21be30fc1338c80a0031a0c30a890120025bac39981cb0cc61564298864101664da2800c6830c2a4c446bb8559016e14c49b44f5394ca3c547408c5518a22ff462f8c570dde437a740ca5d059e298451e905321ba52b270dcce5191a332464f8c151896318c63c8a9783c219e42fd96631c8d0a7e1ab82112d4e2574341891b081625cc0579245009e0f44539897512e2185492d8f8b276e0a7c38985090ab614c4037807101ba4b8c05986e90e6602341b582b904921f044808db3123e4f4c2c0d51f16362c8451e899f0b0238141d784a318c91c4e30a86630cbe072c992429f853e1c4c2988dd120011c4e037807101ba0054122435784225a9c4ae86831236102c4b980af248a013c539897512e218541ab87650a5e149c54b8f8b0e2635dc33185e71c3608e4117807301a235ca70dc5270eca18543cc8a7510f224c49db80d105d61ccc6b99327011a0daa54bc6e3127259f2389c2d520da08bc6f5826b011a446c461937e815f1a0c108891b08160f4453996a712e625d44ae8971015e0d5c2968527240a1c4c7c58a07a70e41b2389c88301be1854371893d126624e411c82330f32446c6b988fd020a1c4c6e996ee8e2741bc6468cc9182a312c6318c7903c2391c70d8e8086af084492d86e312725a1a057c6830422246c2058a732d4e25cc4ba895d12e218541ab925b0c824da4371893322c6005400b80af0166527c6bb89010a661ba43bb92f1140e4f4a1abc2112d4e1a0c539891b08161c4c4ae897312ea25c428f852906ae364c6bb85330a9e1ba454b8733099a071c7a9845192464b748aa84509ea7281c9188c4a952f1a0c30a93b6940f3ecc58d8b211d7a267c68e953f2032281c6208a97188d347663a8c6f162631c2503d3cb1f662c844cf953f2032099c6418a97191116065038c5686af1a0c108891b081629ccb538357236a1b4c8c981cb20d90d5e06f82112d4e) (ReplayFast.packedGroup 6 0x2b8e017913f007241e43ad869f07ea1f840cb806926a2244c5808d3504aa381255dc3e3215501a6017913f00260044007806916810f3601c9079005e44fc70f80130022020c00783f5079a1a7a52dc87f2d89231e4318767231901a6009800f002200e483c802f227e1f840cb875b0d3e0fd44898b011a6a01a421e8a9f0f462c246a9803d2c5229ec0518b2912c2257c40e801b246a570497f8f2b15e901a601c9079005e44fc3f081970eb61a7c1fa891316021e8c0098011001e00f4b148a7b01462ca43d08e1f01062bf41e7896112b2207491a934925fe01a2390c75b0d3d0f361e883e3079a2bf201cc721007106563ef8e091e2d00e604180110026003c01f8aa5261a1c0439f8b45248e452c11d8ae3118e4d443ad869f005e44fc0cb8a7b007a41ac97b962915761f7c4898b01161600e43d18f151022006c93a89612692207403481e114b500e6586899f16022d149238aa5261a452c11d8ae30022004c0078195118e4d443ad869f0072387c04182bb057210541a28abb09d6078440e828b25b24d22380c7ff0e012d161418b7295c71d6c34f8283005e44fc0098011001e0f7c1f58b7315f92a96017974094b71ba44c8447794ea21e4431847d1fb9065624788c726a2028c3ad8283123a1c840ca8b732b5506568a580130022003c23b8b11168a05cc0ca8ef28e4300bc390447780260044007914b15c6115c0b9806d08ee3f72463c75b0d3e387c00980110106003c52d8afd118e29a62478497153e270693783ce918f004400780131382006c4638b01059e00fc0418a69255a2bd48028e2d0e7d29a64638b01059e3d224e0c9c112ee207252dc9c1103a1d6c52d873f14d225dc9064a698d3e1274017913f07be065c56d4a5b8eb61a7c24e8a5b14d21ffc0179742954321a441d4a6992860044009800f2dfd296e4638b01059e0044009800f007e020c4028f490f95231e017913f0eb61a7c4a1819714b60f7c4898a69120624143e7930d229608ec88d88c7230a230a534c0110026003c017913f032e00fc0418aa0938300bc89f875b0d3e065c0088013001e00fc0418a6910fa270452d83df1543244c48187cf261a1f2c01e873f0fbe58a24e0cb01059e250c3ad869f1382531c0098011001e387c0418b2312962bf4937848f079d2a2618282b894d31d6c4e0802f227e1a7c0cb80130022003c01c8083128e2c6c5908e19133e296c1ef849d1226240c48287cf261a452c53d823b25ee0ae482a8aba94b700bc89f875b1286004c008800f15fa296ca6f8903261a24148a584792c0d296e017913f07fa2a224e0c0130022003c37486f50dde515a40ccb3d12811d6e017913f0026004400789050eb51e96017913f0022004c007803f01061f3c3f287d9261a1cfc380c7650f9117c620c8f96805f00bc76844bb84aa3872254c15903aa125438080e923ba2702190c65b0dfe42c2017c95d005e58a4008800f002625c400d935109761cfc443800f0022004c4b8802f2c5212ec39f801b09521f44190930c8977201cb7f44a989524d249a886f5128e2c6c75e84ba8a33185c3699604897712a49a496550dea00bcb148011001e004c0cb8a6914b6387c041894722562c6c528864f0f56355c57e8d8d22964dc4190c73912e20044009800f007e00e440986990b7d00be25493490022003c0098971003600bc39f87db12ba4d44443951c805f0044007801312e2006c2fd856709524d2401f8039010633a455287e7005e2a844048d6b2dfe1f2c40d80a310fa25a44248b2911ae5a7c575840b084229449239291157500be008800f002625c400d803f19d22a942549349097600bc9a880a316521bac78989690d3d00be25d80430022003c0098971003600fc6748aa50fce17ec2549349032e29a452d802f0dea2d942f8832121ee14647428b1d163e350c78a94b511be45fc3a7834b23310c8637a87e70bf629e46c38a7d059e2adc575894f22fe52d487888df11ae34fc19045f19ea229e42f844bb95760044009800f007e33a414195390952004c008800f0072387cb5092aa879b12ec1e644a98026004400784a88eb71e948a5460b8e5e1ada2cac80121d112a63418594832f065c254920d12fe1d6a0cbc00f0022004c334875b0b2a4d243058abb0952483401f8039032e10648a58fc5103a19acb1488190b2e14b49b84fc58eb612a44be920c832f182c55d84a9241a19a40098011001e00e470f8149028e065c4bb81f88c1712a4906800f0022004c334875b0b2a4d2401f80390ce619bcb14860b103912a60078011002619a43ad8595269212a4b14866b1da325cc40e44a991921d6c33480110026003c01f80390952245c4b985be89531d6c0098011001e2dfc55284a923ca1a7a254c0130022003c3ad8b7f154a387c0418ed115fa36342544ed180260044007875b16fe2a945c7873f0cd2246c40f907907b60d5412a8ed115763f14a8093509f8b1d6c0088013001e00fc70f89671b26207433793489da313543ad86690026004400780391c3e05240a381d1032e07e44b393511c0a12746f2ca3d14c213aa6e1c6ff1d85182e40c860a8f0b123c8f1475b8f0a18543ad4d7381ae07cc0a1475b8cd244fc008800f002637949a48675157600e401f95531c3e35cc2c98dc30eb6050a6e1c0d9151135ce008800f002614b45a047858022))) (q (q (ReplayFast.packedGroup 6 0xe841d291b50c7e190493586e30dce147c1188917005e48b404781752bb100fe491847906e625cc4ba895d12e20f3400a8017007e1e8440e869f0c36034c05a83a1169210049358917123201c432097450a6205ac916809109a100fe40e803f016b1a7c1e686210e7e25744ba897306e611e449180d31dd21a0c05784cd29ce3cbc2688455012202d4793403f879a25c44ae897506e611e4491803f195631f46578ca7103a1a7c652848f01a639141d0876d082e22a6654900b1841220e20083a0807f00fc40ec3cd06e611e430d80d31dd20e8411e89190b131b8c31f403f92e6257439f9081079a25c44ba806906e611e4491803f0d3e123c2c48cc9182a19bc30d80d30742100448c8c630c7e1b0c755473f879a1cd636993f48d3f0f3400a837308f2248c58880b1219e2d222c4d081002a0dcc30d80d31dd20e845a48417080224640388315060e5cbc31f9117029a1b0c41f96710d3e1cd4608858918bd1cd69838b191642291c4cf87350d5e308a39ad00b0d834c64605469f981e31742c4c66f1d550f3634f8ef308f20f3453a887701b627dc38d89190f2a19121e6c6c10d3e3bcc4b8837308f21cd439f881d11060f34039887b01b60b8c5a443cd80d2171c2e186d9079a01342c489170b35220e01f8ef3108e25c44ae897512e601a442f887b0b8e496c36c863b079a420447d86190b12245c6e68a31214a2f9cb3693df290254249728e531d19217e59e886901b602e240ec37308f20cdc1068ff116921d6e06d8b3c8e7f25c44ba8b0f00d20dcc23c8919122a1a641cf89f7009e081c797886905ce0cdc15e4735807e1b0434f8ef3108e25c44ae897512e601a41b9847912462cb422a848f038a1cfc1d089f7240e21a42e386170d6e496c36c86e9208e1cd433489150d321344a4c85e7205e59d45f1903304921d6c6648ce519c2336c657811f193d1d6ea40966b1bda2c6c5588ebd0f4a1d6cb4a47a5981a335c6608e63192d1d6e72b87aa8e7f0dcc22a81c5080249ac48b8919222e13449d780912c461c8447d86190c2a185c3e392c1240e2ebc32247218c7618fc2e388be8d831a7c779884712e225744ba897300d20dcc23c892300e201b4435830b10f2217c4fb8b2d08aa138401f804d0802245c48c816d1106185c36c84d11b6637440488989245a16fcb368d770a661ba46f38c6319ca30c4b398cda8d3f25c44ae897512e601a41b9847912461b0c49c86d316e21b8c373885f0dca0b6c18382d7009a0e7c1d28999005e100448b89190c5e1a7c3cf8db3011e3fd401f85110ede183c98885932cda42049ef96971d1a1b046728caf193e212408f46c1acda371c9e695090a7a4b92034c47900d11a7e1b981731ba6134477d402f81160224043802e89c30dcc23c892309c100fe23c803f00d3106492b403f92ea25c44ae8c8d12e63204600803f18fe1bbc03486c31de60f3459785890802246462786c10d3e186c6bc46c180de01b470a80db089609047c5964318fa2c6c33791ea8d3f25d44ae8c8d12e63204377897106e6248c8838b3d128e4f9c58d908f14a22404948861518f916261b9847912460e7c1d08b971e5e036c270d2fd16590f361b984791246105c98b9287074227dc06980db10d2489c0b9808d038a0b9c596403f88f225d44b9897106e61b4c30b8ef3108e00fc20b80af074227dc06988690b8e2bfc31d86992cd100fe4ba89731902257464689710da63bcc423861706e62cbc1e68c7d0dea00fc48c8a1f0d322e5c59e8aff2cd100fe3698ef30c2e25d44ae8c8d08f246d436c80d301b6171c57f8b3d13ee4f9c01f43cd809a1b4c779897512ba32344b8897306e611e4491868309c2496c7c589d10b8e036c15389f7167a100462786c10dd24f9a034c92308f225d44b98c8112ba32344b88c8918020dcc37783cd21be31ec0348b19148e1abc2c4814d18fa11546e98efb015e3cbc266839f080213422c4cb1b14a21a642c48fbf2522313a034c97512ba32344b88c8906e6248c7498947129601a46439105091e2404b218807162202f430c96d48b1319bc377837316362c645288a472522196c3578c4f01be05342008d8d141e11545c7820d09ad0f361b98ab31562291c1679292854f1a0c2a988071e22065e83d85be80d332247498947190e1db4882403f8802313a01ed0a50a1e1f2201cc1e10cf21d42009ca190d22509c8de8101054e16243324011992a212464c400f801e0044009803f007241e4034873f01064d441e6819700361e94552930d0eca39649b1887d0ffa58a43ad869f007a2c246a192c312c220720cbc08326a20044009800f007e01a439f802f227e22a48af8b4081071c84034873f0022004c007803f032e1db4041887d1cb1020e017913f007241e41fa803d16020b3c70f80130022020c00789c0832f003c04180110026387c034873f005e44fc01c907907ea00f458082cf007e2bd44e0887d11021f2c90687f91a7500f601c9079005e44fc0cb80130022003c4818f33261a00f4b1449c19e76252454f848f093a270457e4069802600440078e1f010601a49a8875b0d3e2b8c57e8a6900d24d44017913f007241e43ad869f07ea1f840cb891316020b3c0098011001e252ca2f8b29269236ac57a8517153624ac40e86e92a952ca640e86e90026003c0088ae328822bf20dac0430369) (ReplayFast.packedGroup 6 0x11b6997855b001e11b425a816b1df52d9657688dc96c3324c3778c9e9167334c65f86ef196500960128b5a8e1b023480a42a9a65e1f14ad296cc810b4cbc3e682a9010918966738cad064232ea311c7c72b5a230a2e4c8ff06ea512a1d5c6250c46021a154c1cd1f0d0226924800e80c7103c031808b0b8e17240448483073e08b4043876f0c322ab4289932f12f625d4aa741e99102338a044c0d30c36190a043c0870111063e54585a48117103c839847f1d1d018e031818f06ee0dd447e96d511fe103c4bc897501163cf470a82a910f6358c18a80d903d10aa647f88fd0b922ab445941e9855221ea045c40f0a4e171c70a887b1ac60c5406c81e880c70dc41b988f911fe103c1c288470f9e201440588090ffe022c2e391f300c638546b194f301b218e431b89630e2625ec38684d312064d74b6f8c95199e32fc62c8b6118dd022e404880b0756172445940898116022400748b386ee0dd447f88fd14f6144c4bd932f2a9d0eae3ff880b100a0ddc1ba840f00c6385443d8a7b1ac6036402783ab0f7a106a031c75b00c5134e6738c131976318463b8cad0dfe3f54827418f80c60e541ba80db01b2034c3b6840f2daa07a40c742a986c20afc14ecaad009d07a62e3851f00e6013c6cb418f8eda492c47f92330a262ab43e1804f0575018e3b6818f2496063c20790910eda247c59e806310d21b8c6de83a72a9a27dc47f837714f6228c321851f0a125c2c3e488b1053a35140f481a3038a13fa0c7c40f212222cc0c78963167a018c43486e3285e0e9c0d189f7055213fc0e284d291671ffc20788b304de42443b688690dc636f447f87cd23e6190a0c7cb65081e003c458891f167a018c27b8dbd031e553477d906296cb07a459e4b49a91e10e2455c8ad1156003a5a2c8232dea166a5a0c76b2a8a2f1a598cc0b0fd22fe2594ccbf0fd23092587c6171f16240457ed491276a1afa54fca45163e3c5437f8b19148e45cc5698a291102128c22086ab1662213441a45e187fe43020dac8f70c7618fc294810581b601ca03ec5e1036a31ec03e8c8915fa240c4828c83186e24742968c8d2a7e041454f891315b61fcc6428f3d18392a7e4908c7f123a32340da8c7b11ee240c6418da119021bbc48f8c4f11ea19a44868f8f26e6205c9f341b5836a247464641b580fa322457e88f7036a04142f0c92318c906d63f88e4b0bc2244a082d05900fa322458082cf255a247c643407d965223d403e8c7b120647dc641407d989e248c632891d191a247c64388f500fa32143ef8a9f020901f6627892318ca24746468afd11ee23d403e887d1a4e2c6c70c8b41020b307448189051906149461b407d923a323449190c518ca2c3c63e8afd189e23dc47a81b5168230745df88051b061f1c3e2800f049209ac7a9932f147a041458d90531bb61ba403e8c8096831fdc7998e4b0bc319dc4828c0119022bd461b41b5989e248c632891d191a431448f8c87161e31f44648afd11ee23d45e68b8d16122c046c382cf1a6a41fc94f90531b0217846ed8f53214e226437485331902092406f86610d161f1c3348c010f9e20140da8c1c961f2c3c594c92118fd2c3e57e88f5120624146418c371246247429291f7218a323460e8c7b0a2e19c41ad8f328a4b21b42924aff840a09ea57ecc4f1fa233cc8fa88f925ee08ecb9f4af581b22b8e34b86fc9577145c6d6865a94af1bfc52b8516954b037c7004a9fa17a355455d4a9b840235b2534cc8d014631fa393c4c709921c9c0074a1f940a21124e0c04b21a2040475981c11b51262676e8f6d04e2344c6b381c9079615649b7494da7ae19a42058943102a09c45d98d131dba1d94b8295ad0a6621f447f837d06f625349978c7d131231fc6f786ff14ad262649c86b713f21d54b30494d91fa469c40a85270f2d22de019803507662e12195c9470656252a40ec66d0e951d6640b8e068acb1bfc9ed45498fea07946c38ea71ff615d2266c6ff148a2eaa1b6c81316fe14b4935859b0eb2465432288fb1eed0da662f8c590fa2316a0fdc4c9001d07de4838cb2816b3294641963718dd00be4ae923d0f4200fc1b480b50c32186c376970f005e0db420981f703f60f36371862f260107ee209970f009a185c30d803f1282245c59e915701b648b4047817903f6068a1b6c6ed247a00fc1d0897501b618bc40c81f686d300fc490891f2e1e42044ba81f78f421a7cb368fb32902542458d94d3147a3af4adc95b72c721f4442488b71cda5a0205ad23d0f4200fc05a80db06da023c0fb940d06d10db63d080b501b6133403880d3247a183c1b6802f079a4a1c026894d1ca10f363d080b501a6036c26680710c1e0db4017894d07990db691e8019262e08c42b2804d073e245c2cc43698f4202d406d84cd01a648f401f809106d200bc98b804d04620e7c209836d103a1b4c31c90810a924a3418c45498f42211c435966d0d3e379c7e18548903b1e844a091e9122e211c43590812cda1a7c6f38fe30a911a7ea9b8ce48a931e847d9948116362c74a698a3d1a8656e43e888d6899b1b8c03989410b8e18ea1b4c03f1c2602443d0923d0a3e152436c863b21021b0c37183cd073e4a1c1b4804d09fe165c72887cf0bde40f4a11966d1d1a563ca9b907f26522c6c58e92451d7a350c42496452c710f3628f926b122e165a05ad23d007e)) (q (ReplayFast.packedGroup 6 0x1a344038553234a17ac1334a1b86aa232461c87f52a45138667b8d1e859b0dcc23c89230e361154058819109c1088e3f488491d322b9c1678907186a088c61e892f0c2e3a4c3698e6e8447241c805849f09422e045e087e910923a64575890318922ba45698d6d15861de42cf8d1f1436088caf587830dde14541b786dd0dfe496c61d42238446087c166501589425ad24cdc61d133523ce27d88f29f4b339463a8cb919561bfc8ce45f7985a306c61588811e75076e64d8c9929c64ab208ec00123fe339460a8c9f1862010c87b811d0bee04bc11481db26992a96a6e86e91f4a2a94840428f83c243a4509828f202944fe249849508ba4d1289bc8f70c5e2502218c35503c221fc52d964f15d22bcc569899f106a10c498c4819923e2062895c37127f1441e48f88631fa206ea87cc8811f59419683287c4a1d3125c50990af23a126864d08038a1b33c5401c50b981964bd2858c6eb1d5542b69308aed95da3e1a855c55927312bbe4178e7a93d31d2c577874893cf21f45bb42c3a59254620afc43b087202ac0af89e713d2263c1618996a11f42e48ce508b9876422c37a80a3189541ee07583e11d3e3abc8535079ab2a1e72002c91f000919960cb85bf0cbe199404790d89fef49943574ee98fea3ba26aacff71aaa502a839cc6d18ca2ffc60d8c6720524b8a834c7a922693e967d286ef2455418e48f9612a0ab1d9411d91fb14ea24ec8e650238a7a159280acb1b13b604ba77acc891dea4672802c76b047d3fee1ba8377010d3f8e69f9151136a2954235843b02b23f8a7fac84d058e20d27f1c9ad136a42744dc8a55059211ac21c4d2d9a5a244a7eac0d51fa93f763748bde9fab0ffc1d04fd1933225027e2c6ef1d25033e06780869f8721e49094fb38fee4c927cbc7e711ad3e1e3fa92c29eef211c41a4f6ba60e3c0486d4f4980720784354874e9e573c047494f278dde5a1278bc76710b642b277dc6eb2c693ba69618f011e753b4640496a69d7f086404a4eb381be375a747c4df1d7e37ba746c0190ee24292742c78d0c8539963bc882d2c5e2bde48f87672c210e061c2882d19a60e047328af72c5e2c9a1c0c92d19a61d9c4168e8522ea3cac1c080870a4e58bc3cb4e8595ee08bc88d4e65925a1d9c8ba8f2b218e0e042938086818f04b409780a9018d3676ad687c9214a50fcb5f401386e2103486091bd1b3a004a72cc01519f248242f488c2837f06fc0de83ce8ba31f4444485d111ad394e1b984549c63355476346218c42187c0434e2d8c96194437590228343035c0d0863e9c3f0d543f482928be31a742f84e138ab65bac988473ba5863232358c08f0122133a228c81f0d32246cb878c4b261e318c34c8975191a0f4c4b88ce5015e32bc4b98cc908423054075873b1c261b648da85290a3e03048b186b1091e1142709ccc903c232bc075866f07a62ed45b78cbd21024a447558a9d14a21b1c521899f156a48449588e652b7d382606f8d8c89a3115422781c509a137b64438dee9bcf2c6c193472b8e56003a6edcaed0e91371e01c92a3076136c66238bfb187e30dc61c80398bf600e26d4c63f1b9e03460688086887b336c6468c63186210f463c4d978a4e1e6a3c2c217089e09243c24d81a6820234b3c4d798c36186404388fb1ad714b43594d0b8a3e1642674cce319a2339c6458c7719be30bc424914c97cf1dc413a90690f8d2eae3b785590f23197c38a8266853f14c4685808684cf198ca14865e83eb50646568c130ce632720f7c6690eca07bc4dd87f92cce01cc0fa9373055240d20fac1ef0ff2186c30c86151756021c6568c13046a19cc6f4852d193907be0fa8c1303de186c30c8615010e480c11a8c9d0ffa451a0f7c1f518261d943349373206a327415492031a8a099c11e88f903de19043cd879d01a62f9a0f7c1f5182619a49b98c9d24060a7c13388f9206a0aa46a2823d00e21d9429387910d762f8c185927301a607bc043821704ee09ac4b7842a8f23149c0fa8c130cd24dcc64e9203053e099c81a82a91a8a08f43b287ff19d10a7e334826711f24dcc81a82a91a8a08f40388765125624b443390f923f60a7c3cc41f58eca19a40fa87fd0ffe40d4a0c861504ce0aa447c8d4500e208f43c8892b125a43e414fc527053e034ca2c8e31074610ac0ba9136853f021c16c829e9a8b1b8499e47918f2219a40fa87fd2832185413390350ffe1d9411e879d0a4e33a6543807111f2185481a866901a618e4043829f041a0b44674855b0c1a003c69dc7191c0206f43b14ce98cbe4e0438b94988f2319a40fa87fd2832185413388f90eca1e3c3c88be30c76034c3718be786160a7cb678086853f085c13b87bd053e198a0fac7650cd22eac9b990352832099c47c82a90d76219c5f180d303de1c5c145865f265e156c11a933b1bd201c431c860d0ec606f44b781f497c718fc5e3c7250dc51aee3cc8797047a14bc03942a981b61b7c31f41ef8cd2099c47c9373206a1d941548087046a49dc6f4852f178e1f143e3855b04ee09ac13a800f0c1a10ac38c86bb03de18e43b14bc7a0d2526446185e90cbd0aa63b280190a4e0aa2133c76505d639141334bab8c36186430a8087283208d48a34b97982a22046074b73862a09022e4d6eb1b61099e13385c8943f1db44578a1f15712dc6ab18ce4896b1db404888b11ed5) (q (ReplayFast.packedGroup 6 0x33943538c5f188e0f4c7098973231633143778327103e2c6c06f8a3d0cc238143998249011a188a5f9c6c322650df600c8559280102162068101010a23fc6bd8620810b103434890d11a2e156c1be81cd010a23f4b3b437d97e64232042c6911a2e156c86881cd2cee359c1bd837d0109120624084fea11b4cbc32e8fb0a0670734b6c416d884210742058c111912317c0578ce50e724f840b68caa9faf03647c04f6991fa3da434f44f59c4213d49a54fcd8ede23d435b89f927463f0645587ca848b202420582449f2f48445fe8c3307d2313a737cc37093a312a71fcc5726d2314a713c69d08424a626c5ce6f1b153416404840b17663f04b94804f048b00b4710830d048929ee1ba9202903f339462f856f188d206e330924302851cfe6468cc91862428c64f473598e631b463a8c651836319c44092ad1e023e1a35cc40b25311a7e3b78771010d16360378e152b010ede20b8d0482e3156481941499242185c369814902e251d2111c19d06260e742464171844605244b989750da624844b880a3076e47a48da8f8b029a1a7448a89190d32136402781710a5e163435c893b0012064ca07848d098a0c4c187823311fa0afc945869e8d73028c369892123d21634293804f029a0edc30b894113a229d43ca890102ce0e9c53d940f2e36083c15d869f8d3e4a94a40960e82e30524369892123d2185c4b889f90d6e05c436989210c2e05241db91b50d321adc4b98f8b13f21cbc4ba80a30d621ba48f4869d09b2246448a814d0a2a088c4b896eb11fa27446e883c9128211647cf939704321ae46708cc318e632a4607908d18b91ae605190c50cd21ae48cc8dd48d73547c58c8a29016a1ae463a8fb718bd1ae658c8a2916362b0c42487830fce10ec6334223829225cc4ba86d3124225c40518c89190e3234640910104460edc8f491b51f16245434c8c7d18f64c1c2fd8b1b163a3af46a1944d0b1a320c4248f968b1b1b4c30b89210a4e14bc3b290a5098a2404107816714f5088e0a486d30c2e2484a3a41498da6185c490873f02921b6494b869d22d5052636989750292248439f8c3723d205a492795f482932484369873f0c2e052462282230d3a18ec8da80d7249e241c6664223924225cc0a48cc3014633844ba873f0c2e25c41e095b30cd21a0c34c8735195242ec37a874f23de2ac440d82cf1ede3f320a4c97102921cfc62394090da6185c49082230d3a18ec8da80d7249d088e39f8971188e24844b98617014630441e0873504450f0636986171242568a111cce50d0632ac9f08391010e1da47b78c5f02db03ac2b7414992421cfc36981490d3a05b4ab4929682db24840a48699122a1a7434186691c7e25cc36989750e7e185c4b880a323d205a40b7816d249e1adc37490470e5e52642f383c12a5a2c7c78a82228783546c81980868447503c3d289072d29052671f892112e61b4c4ba873f085e185c4b880a30c7646d48f4816902de05b48b181f9249e1ae411183c1029216340578fd70d6e1ba4a968b1b1d7a241c9f2458d920e59b20a4c921081a3dbc48d81490b1a5c221e0c0a3085e1cfc49089731c7e1b4c30b863b23d205bc0b691b522c625d40b481f9249e1ae41118971026604c41e0828306aa241c665966d0fba3bc448d93c10366211ca8c43c1a36a1cfc36989210c2e18ec8f49163026204cc06f80a3085e25cc71f816f02da25d40b481f9249e1ae411183c11ede246cb84881f22910f064b88eb7015e46a41e08c191c4e4fda111c88112e231041118c17015e4994a0746b992421b4c30b863b23d205a4927816d12ea25cc0fc91b50e7e458c0b78e3f110210bc051951b28b61ae4374876f0a3e4b542848f6f108e17243e78917101201440a480df24de305c1118c40a4df59942b78c189c7f248439f86d30c2e028c6258e3f0c7647a40b4924f2a5138fe051892112e6332436986170cd21a7448a86991baa305464f81e124de336ca8d8e3ea4df028c4908973199217ec39f86d3023e2f0c4238849159a25046698f1525ba11ec3a7852f0dd235928f7ccdd19c232a466a8c992176520437a87db23de591a932cfd71f7e0442927c52f14ea4b8271fce3f010e1dbc480924f0a124ea44fc85c8a49f185c57e9296a4971d3c7778e9e85cf11546e982e6a49325c4923c97319894916443969ca4671e8461b8c171896449c916c49d097548ae6228c37188e402c620485191fe23ec4285227a44e3004b8e8bfaa44f489c1f683e91839489e61b83f3182d484e8c090a917f148064318767123e231c900883a9abb197c825883a8b47462c3fd8863123e1a0c30a80051aba4b9c80f803f0b4535763fd87670a4e481405b8d5d0426210a8c5c0af0ece218c88d891f2c2a00fc8c55211a91a57fc61b520d8dde3f3a904c95d08a1480e1b88377265e41928fec59f259947d66558c0519463c4c61051eb97fe19e463651e5920e2fea8eec53d2a91473632f86630e26072c8368640a34f307c6108ddf185107de0fb8c3ca34b43146348ca3180a30ec63e8c53277a2c8a8cccc79182a493c646518d8946352a744cc7f092e31aa51ccc2b183e3a2461040bf817e021a081ca39120e30ec61b8e6d17f500ee081803aa2eb31746438cc3064e32da8a6d1fd1965452e60b9149920e309a8a3cc4b17f630dc61e8c35187630cc37f96349cdf) (ReplayFast.packedGroup 6 0x3a47fa8f8510694b8e3e78ce319a233bc6ba8bb307fa528a7f1cce30f9e4b347f192d9924232ea7f1c3a91d262c645698a4714522c843238943085e23dc47a86a71fc633447c786690d36134a7f1c4a311022dac5d88bf111ee35b416382c91c7a16742cf86ab120e1b0c21d8c490316561c8fe8fe3182603a40ea8026a59b248c63b52c599b223d43e787f5013e1f22795cf2b1cf9183630685e30e2a3cfa961ceed1d264b0629992ab8dd23cfa952c5591bf5434634590d0a5471a0c397529f8f6e09dc946c0d3120149ee7b0803918492a964a18aa4a4eb55dcb0d4fbb87e63eea4efc66b13bd16067cb8580a0e7142c8394e8187523a028d2c9432349040e2178102962f3e5c58b525f9286497a939d37526ed409e1569026a0fb191c83e524b8cde492a044c019011149be9ba949aa4cb185cb9641958ce206527a9c3a91ea522163f48884a49f25c4ac64fd59ff6575a034c8af00d11a2630a868895fb23fc57e4fb385063eca7c4c677132136261bd8d8882d705acb764eb58cde58f2156c61705590ede1ba83b697570dc47ea461f8c3e2eaa6e7c7d11f1117861b885e08c3722bc75a41778c32373a069c61902ed021e069808682cb0594043416182c2021a0b5c16b010d041e0838086819b033404340cb8196021a0b7c16f010d02ee05d8086816702cc04340bd817a021a05bc0b7010d05de30d8086816302c404340a7814e021a00bc01702ed05ce00b817282f3005c0bc4015802a05da924c01502e5491e00a817882170054085410d802a0432844c3f3211148461f992e2a40730446008bf921522ffa8f7cf011cf934a634d81448dbf035c36f8d289d4b1e8c7d54e65997a32e465a8cb11922221c7524381870239928f5c6731e6146a64a394e9289d46260098c109cdf39bc619516b994e1f7461051499cfa3a6463d50b18cde42c285cc0d70d3a050a83ed4bb292e193c6ef80eb180540a68148c01183a0f84627502198da315c6408c092c6a328a7eccd6f1c893aae6498c8f180631ec7558c509c8b391481e80869dfb1bfc629849d18f938b65288e2c9daf445c4224d4999ae31c465a8c29181a3214660835521d1340e61286ef1845207e495918922ee021a36ac92b096917c6ad68d808ba719a4a75450ba3d6319a252c4a506963f620b3c167010d0dde93b80cf07410b7e11794aa853f0b7cb8041bd92821e7c22c907c8343003c45885d282af191c39c86eb037a4f82034c76d16ee287a00dc3731dad004e34e80131972185c15680a302ae46d40a486d3167a03348108efc8027491c0d0801b188e01a462f897519120f4c0098c9b02ae335c1bb923519565a9c14f8c2c86ef294458d83272451068691489750342006c034801302ae322462f8943188e0f4c1bb8cab0dfe3524616881528110dde4a1920501be207c3779246855b035c36a863e834325d434e86d91972006c623806918be068461683d502ae0a7e4b9895d198a33943778d48842323dcae386e2837b028c65c41a18842006c623869d202e502200dc0690d3a004c06c8111037a068432088ff0c320edc00d41a1802601a408881bd01b2106434e81a111fe4b1c53985c5042224f41d34211846e0ab43c580728343036420c869d25ee48ec1db8237010e142c29181a100e506f634e8015002e0ddc30d927b21724b1c11d85c5053d044606c84190d3a01443c58ef70be206f4108814b02224aac1bb852f247657f41d1414b8c2a052a108c5f108321a7477b81bd24f64e1408840699a061a748a48cab0c2a407c03490d1081a246c009897524863bc41088050a29325d44ae801302ae340c93d869d081a246c3e789731912339466b8647193633149f0866b0db232e491a8aaf27ba294424b891f20422c6c63a8f6f2c8618640434fa581b25192681c1570d3a103448d8d0326ae32e43c387930f1e335c0098b411956326c4ba924912ba322491a8a5116363e941bc92ef1b65340e0ab80130d3a103448d8ccf104a25cc42795f69683040490240698c2a4d64868401392ea32240ab875d19565aa46168b41188e2864034895d12e6004c6728cc518be0f6c6a486e90dde540c65c4b418eba32ac351895d19ca340c63a910f120e333c409852d1a1a49ec5a04d0392e633144ae8ce502ae340c65c86ef0eba32acb548c2d19120f9c6a48067281135266728cd718be44e492f8ec11a91340e35186d9211a14a496e475d9a061d746234d038c8e3224351806918ea25744b98ce527c2467458d8a3d243a055c66b83712bf656e23aec64728123224351815719ae5ae4033895d12e630b462f913919ca4f8412a94fd1295055e3ae8cab02ae19a44b98cc50cd6326c6818907199e44ce8e4852d127229d4851c0d70c89340eb7c8c4682af25cc8518cc5188e1064b7c875d19561a747138d031bc2014465c8ccf02ae4aaa851c975120e333c644895d19ca1d7434e8de1081a317c9238de107a232ac8518249258a3812851c7650ff63b543e4887d0a66596a846c69d02921b4c6bdd1b51a2f035c40c475d8c2a03ec4ae875c81f7201c8888d8b01f64ce23aec6150d22345c93680510297106434892c702961d7477b4d1792ea311c3488d171bc2502234fc69f0f6a03ec3314d17988e345c3b294089a2f021430a8691188e245c68b8cb9120e333c6b3d18b0291345e6238c892812))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f7412a8c67022241cc2858bff0d86010c7bc81e11d4e31a450a91091f150db64b88c75023e306c4ba8c65189a0f6c8a18c710fba0954388869506da319c0888bff00863de47538c69141a35f4ae085a318e5450e638811f183631344b88c75186a257463c8e0b20eb25d46324e0b910e382a08fc11f015e31a27e5c95d18f1047e7d7811f189a257463c897518ca41d48908bfe823f1c4440a8c7127ae102c98797170d2a1a0c633804f18da31a429e895d18f21bd48a188fd26ea149c3cb884710c631cc7e7811f163631d475e88ed1f9638928a1c69518da1a0c6348c790dea31c4633853d0cd21c448a18c7310c61d9c3cb86290009450e7e78b1b14a23af432986b51c4941aea1895b124ee3db63b480868e2325743884d1d8a2a4b9a388c97118f231d43888c6b12421b4c68e8c690d0653aa68ecc71110e347430b897318da31bc7be8c67261e3e14aea4d1d92e631b44ba8c6518e23134a699057155302bc8b68bfe8e2325d463c8c710e2225cc63686ef0d4e31d44438c6f0fa22d0c5e48b8918ca2aa458d8b19163a3af45238d431a3a43c42998f6d20d6306ca6995bd06aa55f477288551092237c63485f30e82595435785a5151601840a983c49edb31e4636866918ea221c63787d117fe142c3378c69015e18549888d9329a656f4026810910921ccc63985e5123e394493747119f5e25d463c86ef18e231d4443894716363af451e8c6f18ca450c5ff8f6d015e31a43888bf7261e31328a1cc6f18ea31c463c86ef110e251c58d8ebd163a350c58f8f1522861b1c6328d1d0a661f448788a5116862f245c4906b1836534cade83552afa473c772885511be31a48d789b101265954b25514398ca31c463c88870fa243c45a18bc917121d2c3a481e103be07642f98bff21c641ac46c8c1b10aa55f48d7507592ba41ae63c897318da415c6358c7112e22aa458d8a51015e31a491a95fb18cd415e34e892120071b4ca754fab9d9a3eac7d7c97318d93eae6358c7118ea306c3ee8355110e13545548b1d1a86237cb5185ef1026019c34c852d27dd3b36490814910c61b4c30b802b26ea0012705c3e724592aa637791a88a83150478e46c993722aa436446578cae31e23abcffb07491a2631091bd21a209b483a46658d1a382c0268ecd100e154c51886650eae1a227c2c9212ba605227b6cc75110e306c3f4835509aa2d0c5c4894716362c7458f8b211d7a350c78a899f2afa56f446f81dd26322154b524f67920624146378c351ecb2bd479ed06b046a034a674c8d911ba1fc42fe46cf89423eba15ac88f093e252214fc6e90dea434c634426f92e231d2098c7e906aa39249348ef91372214c7bd40838c2a2a1c785890104de02dc104820f0cfe51e44a180df0dd21c5438c865d0b92020c71487cd26be1f3c14f813301ae04c443e8335056a1b3c4bd942d19d11b3e4a186dd14ea25ec4a090c508b2252c58d8b21147a267c30f8905210a4df488c8c368c3f3124630856f191509be30a8a871e16240436e867f0c760064b1286cf0a3e1424291861f12ee3cfc8e692dd12e61c5438c813301ae04c44a0882b010601ccb60826f06220ad2785c76f0ee20b5249bc8f501ae29d43cb852f0a4e24dc0394be391ee23d435d80db0dce18fa08cc1191b7d2a7e3408f8e906f1a6c7c74791846a021a16fc8f711ea154c34387908233250c3e78ce311f223dc47a8f85193a0e0c3ed87f519b230bc08c82df1b1e027c9628bb30bd24294204943f1e1620dc19dc6232dae3d941e742df993a4b346718c6109460b7c299833b123e337c4408949163629444908cad193a23dc65d86ff1f56192c6098cf514af1bf436e80d702ee29d46a289378466033219dd2cd094632b4334833b1256295c65d433b8cd24b342518943195a338c66f8937110225246248b1b147a29448018c130d2e534432542dfa59a128c4a18cad16d62ec467188f911ea1f243e29361049221f470e8d2707a22c6c58f9143147a3c546248f032006478c06f80f11826247c66f96cd05be173449086690d2e32ec66394d10bf645fc54f874f059226ca16fd2cd085e23e447b88f52d9a023c4908dfb019a18fc05f86e702e904666718f85193a1fd461787db19b20e0c4a187cf11ee23d448f8f3d18c2046416f92511e7d0b7e6718cdf11024b346938b1b147a128c4a188f911ee23d42ad855905be4dfcb9e824904d6020c1d78f0507a238048a181c7189202fc1eb80cd18250b7e47c88f711ea230c7b382df244a021c5f142df91f2230c7b3808d11ee23d4624892105be38043998a8701a229d4b3e8d4485bf037c13f83b107ae304a08cd2cd18c2128c6718cdf110232744a188f911ee23d4334867f0d0a331c60985fb126e31246e0905707ae2c6c58f8e1d147a29f478a8249214e437c3a7870126fe188c36181190a66156419d82df0ae614543cb864301a229d279ecce3193a1fd461787db19b20e0c3e788f51b1e4b147b685e92dad24de47c88f504763cf49128637126e0e92972c1cb269d3e167c292e3923e337a7f1c03b02c3058405f4f85928620b47f18cad1f0a1bfc96c4fe38f9e338c47b88f50d023e3c6778dfd1e225bacb664f8599c622044a187cf11ee23d47498b191fc631849718f8f1c0e19a434d8c13108e2b4c32392cd16d62ec46718bf1124229d465d862502f6) (ReplayFast.packedGroup 6 0x31b40f08c1b0056047c464835509ea31a41538c672e06142c0218039156a2af44ed88cb133e04b41d68ea689eb44848588656895b047c4b98c6d17fe06cc62684ad183649b43418c6909ea1b2483a44f58056028c4b48c6b21623192256c11f171e25cc2858bff12ba06cc08f8b8f18ce25c463a897518f231341f087f518da17ec08f87a116862e2463290c522424c6437c83c38a0629820d9c11f078612b43188d7b036624d473f41b3823e10041e184ad0c6e2e3c4b8926d2e06306c3188d7b11ea28c407e851518ea0dc401584fd062a06cc635897309ea3d4227ec3c3095a18dc08f8401171e25c493697031836378451886311af6036c07e851518ea0dc401580731cb6171c1e381b312a631ac63c897309eb2ffc6338c6d0a1617ec37790f7131a437a256c11f08022e3c07e804f17fe0f0c4b8837100560e84a228313095a19a434a86830e7a13f4404934b1c4213d401444fd98ce31d463685fb04320c4c28a8c1b2e06090487b852f1506361c23f8121156e49ec63244ad880251141b883a106262e3c9368de10482006439e94390a6103f62008b8f06e2389c34e80d9247a01440a3878b1dee03f427e897303f10f0e20083c30d3a0364322862f0c810f0e08f8401171e319c4b88c7506e20ea40158bc917122ffc55486690d2a1a0c6368c691b0a1cf40698643018235ec04388f51c3609c460d83c3141e037c7b181a5095a3d4680d8c78895b010c37a90df156a2ac44ed82cf1ea204ac4f2832b07e612b21e1c97118ea00ac24783c31ef2132425c8c7918ca279471980389ef3047cb6996a09c3710041b883c71b1a07247b1473d88020dc413b873c9b0b10041b886350742511418986e29553047c2008aa90c5e19044998d7b86e25ca4639c901161f1dbc043462f86e218bc49e83a0955328c4200837124b618ec47b80d3253e1cf61e38d8d0dab0724086429fa0820f3a015c9730055016e4be8664805709bc63686c3023e257463c829f00b61b146358617124205243b6802b10d61cf4626917728a61b549d594eb13f24a8a39ecc6d12ba31e414f805b0d8a31ac015893b211a2ffc0a4811f0eda25d463289210d8644845878c688057047c636895d18f20a7c02d86c518d6248430b81490eda24044ba8c650b561b0c01589412b024dd422c8c35189a43143648c1b06aa241c5928c6f04921fec8ca918b1b391b2663c8c6d023e389c554429f8d86047c0bd86c718d6185c4ba892102921db440c8b3d120200ac7fd8c35091a0c4c95c8e6a80b741d4636829f18ce016c5ff86c918364c3c057916d18991b266368bff03c2232408f8807171e2d0c5c4828306aa01341538c690cde1bd48908c4d080230d43648d7b0bde1d3c39e8ab510fa22045288c730eda3f6c3254d7b823e2e3c2008c350d32201c2cd852d1cd51bee43e89468d930d540f08af115e63c544cf874f16ea4c64232959e80b7047c5c783d109aa250c71396f9081a306c61a8c4d218a0d5437d86c90be6223402d8b1d1a861cf646f88dd0fd2211c8e48c6e8d93047c7138c1b06aa2d0c5e48b890d9213ac272873d08ca34fc68f82511d851b265308a5d147a0b3c702832704a21b2237dc4d5023e39245308a3d1c0a52b4958824901be3614634429f89aa31b408f85670bf61be414f8e1b1c4e1a740288d7b1fc21bec3358f7918d202140a58c4d2d223a027f0c11f0ace2324b8196a3110231cc3b685fb18363dec423888f10fa2d0c5e48b8910a6347c6378d3f0ff6378476a879905de1064102823e9af7159c63688c9023e386c7139703053e5a8c4408c730bf6306c7bd884706aa1a7437c86c316862f245c48ab1157a0b3c4cf8d7b081a3784637891f10a6250425081d908b213a270dc29f0df231b42fd856709aa232408f8bff009e142c0f08e1b101202bc63486f522421d3c6268ab108160b3cb92930716d231ca70dc5fb0ace23245a18bc91712306cb8196a31ef6010c4478fab157a2a0c37d857710a6386c28e4fab87e6010c1aa81e113c204844cf812f1ec22dd42de838708d10a7e37c8c6d0bf6159c46486c3023e2d0c5e48b8915d62b9c5788af314fa0b3c78a899f1ef21bec871829f17fe07843a786e90dde1bd46358c690d06496c8c993110a2a49b429997030ae10a7e2b38c6d023e389c34e80511af6103414f8de10e9e31bc0e88ef72ba935ee08f8e2718361a7426a894318da1b0c62690c507b60c9c39a84e518d611646bd4f798ace13546368943023e142c3a1866b1c4e31a460d8051010a052c1aa8c4d218a5a4427546f98ace2324636811f0df222347bc8fab2e065a8c6378ae715e20b3c78a8fe1189a4014334850b081a3782802c88d0df20b3c7f08c4d023e3d4468a8c6903c202145ff4fab9836223437c8567023e1f9cb518f1315ce2ffc1678fe1189a0214634866b1ea13de663686f90bf6159c08f8e27015e2ffc2858c6903c23d4483846fb8df65922429c7e70bf6438cb2c88e1111e26e44294f75900e18746c5454987e6010c3b281e50a9242d47b047118aa63dd208fc97512ba047a1b6d2e70a4e31c208fcc65023e25c41b687111f5631e2638c1072409170629696230c1e381c3cf807120090db608f871118e225c463a914312ea0db47bc869916fe14b4409926b0b36165c2f196230c1e17047034f7998ca31b460d8c4d07b6)) (q (ReplayFast.packedGroup 6 0xe6c1ce8395183a49044a0901b191601f42d78c7b1b42203c4c245af9c721ad46dc45358ed63db20dbc00b01b2300406d80c11de6319479e8b8d168e2f3428a852f0a5a149c31b9581001201cc63d8ffb010e23d4490891d047a3f0c1cf81fd18fe32343e783d1122e322c03e867d1c960ff45848b01183a361c167804321ee38e42ba89d301be14cc3318c7d0a6a145c072918e80173bcc79e8b8d168e18fc32186690a2a14bc29685272b02002463d8ffb11ea2474688891f074a32341e88919043208ec11a879319163074053807d1e661fdc40f8b09160230040f28d87059e010c87b8db9179615d4124831f0a661f2464294dd26a6002c12781b689371b9c3718a75047a114c1d288fd1ff6149c3ce44538dc608f43738a750c72114a221c92306e6110c3718939047a3f441d284538f3a50cc7b6444386e63cf4779886d14ea21dc4c280db08963a1480d4435983231447c38c4e860324146178c611916338c63b835509222c120d6c0df076103d61248f528107305c1e18c490106310c3f08c33285a03d462581ad1d8e354c58489612b424fb20d6c87d035a257c70741ad923a218c3b3895f107a2d540dd911b0a5a20a207ac0f5187a020c1e18c4917f630cc61b9691182e3f6c2d785d5224d03d604183c3189230cc61b9691182e028c1128c4b1fb6449c79a887d10ba50b488d87670885020e07a83c318922fec6198083187619d407581ad189639bc55d41ad835a258461f41ad987603ac33a8c170126288458581ac810703d41e18c4917f630cc61b8c1717822cec5c085f5188e0d543f9808312c230fcad081e126564fb424d849909222c245858b0d1a863c544cf8b75086a0c0422981dd0dd23c42229c469235e16e47bd43018fe60c0474c887d22b64ee221acbfb186e30fc0f08c4717822cec61c8a1b1b6216e43638faa810730dc1e18c490bea311c60b87f3086a03d45fd8c332d222f045c08c4b1cde3f6c95a85af10fa4494447888d187e1db448f80830b6a2c245808b0d03ca0b3c4cf894b095a1ba403f8a0108a630e40218f6105ee3a9c11482490ef220ac3e344538aa6114c94187cc8107312433e8c391e22020c6ca45f581ea0f0c6248bfb1866257c62585af0bab25dc61f45b59e661cda2d7cc37182e19ec1938b1b1c324fb44818547188110d66198bfb0786312407a84351876290c5868c372d22305c4818c410c2a151c9f68e4b0cd216ba2a3c7f3229e21b4623443594862c345208a21182e19d480986ff189606b64af8c470fe64fb207ac3c318922fec6198c372d22305c61e80a3189603d433a9121187e06b45218b0d12063ccc62091d7187106b66198bfb0146312c5fb8c3681eb30ec1e18c49182e30cc61b9691187a028c6258fdb10fa39bc5fd80f50cd206b43b6899b086a30e488f8687188e4cac61f443590fa2f0459d8b8100861fdc7258b0916022c340f28d871a6a267c7028fed253a0bdc12487cd0a6615642bb857522aa17542da8c351a3e33dc7dd41ad8cd230ec43e8c49187a028c62587a118665a4460b8bc116762e046228899112e1c4461c80430fee392c5848b0116162c340f28d87059e38dc4cf894b05ee06b495083c5086a29dc0f08547025e139c2fa953a8e231c4462440f5987a30ec1e18c49182e30cc61b96910146312c7ed887d1cde2fec07a873798721c468ad942c81eb30dc61e8c3b01ea232430e80a318962f045c080430fee392c33e8b0116160b3c71b8711188a226444b894b0dd206b4330964d08691c4669a82cf0146312c3d08bc1170220b47f6929d0e6d03d6623932b0fe630fc38880f51872037c53f8e4a878725741e18c4a9bc33a9c93c8a0c87873ebc2118bfb186630dcb4889431cde305c59d8b810f422e3c61c8973187e448433c8c3b1ea21a0c6f091d31b9a311c44693190bf60f0a7edcbfb128639bc61b8c330976310c4a48b1b147a386488c8d4b01be30ec6ca936d18713f2e58e89489ea32fec4a18e6f186e305c7d78f51188e2524590899f263225cc61f4faf92e23de64a18ed49ea3108c34191d29def41b4ae785310c811a266c486889dab30dc6218c332d2248ca735cc371886305c619969104aa49121a0c34128e536de4b888249b4f52dc6554d85abca2fec1f08c329a3314248634d0b84923b52682c8091b1d313674c8b439e0237ba554c6ab087526363958f472076003a4a9c54b1a15226e38a8f468e331c6468c481f87fe48ea39ac683123628c420692e68e571ca43954185830a04ba391c2792b9645a238fc7230e3e003a25cc87d064112de25b84b9001d070e39a81c324911cd6a6c81c302e51be611883a48a17368c1e344f5913636da256c7050942252a137c40d171506cea088d04823f102c4c4402b92e23ebc63a84ad09ea013460d811f04de1fec4ba8c6517fe06cc01587390c5e319c28580390d93152455b44f5823e09bc3b287fb12ea31942568bff005625c4057897318d231b427a8c4d261e09c476e840b009e17c232bc76d103d18be3fd86990a5a165c2cd85510b8112b60d98c35023e1a74256840d1bc239aa281c2191b4d12b608f84ad04de13f634e9132895b25d47e5897112e63194626811f1c4e127439a891f04de1fecb0a426fa9de06ce08f81b304de389c1d6d6f9022109be4b984ad0826319420b926b07a206cc626826f17fe) (ReplayFast.packedGroup 6 0x10640a4897312ba312c30a890719a61d944fa87c70ab615ac046916715fe240449887988ad71ccc0078d7704ea09fa270c06512ba33821d4c26500ca2574495429f88322822132c0652451086e5118a40822f037c0a680be80cb250c39f918900ca317c08b8cab12e6447489089c8822f1cfc0a48cf31286087ca408973223a1bbc08b806518be337444b88992312004c5f68b67175a37cc057897507a2013421191012a3e0a9c01f8b1b163e2c84b70802b147a3c544cf90cb174e4a7427041178e7e46240099481128625cc88e86790cde326c65580af00ff013415340658e7e052467989432312520410f887d12ea44044b9911d03c21bbc10d9125058a31d4032807f091e12f425f894b001e2c7c7278f1512361d2c1dd866f0f96156c655407f80ca1cfc8c48943029233cc10f948112ea44044b9911d043644941628c7512461bbc0f0887d022e32ac337874b156a2acc5288a4700fd045e1bc81710d0618549e2810702d60a7c331407f86f232ac7018feb01be1abc2998fb1029a1c8c22b40658e7e46244a1814919e652044ba910112e6447410d9125058a31d41f486ef03c20ea466e889711322fb45b38bad0f421b0c36386c500ca1c0c256894b151a26b403f848f08ca282c8078c2d069e08845ba8a6114ca232c51a8a511e2a0e2c0608f8b195619bc7f5865b0e9e045c2ff856b04c901964a194810e7e25cc88e91890026393c35c804d00ca19e43378c9b054e32aa032c73f2902393c35c8c2d0026013458d8a5113b6250c4b9911d0d86086c892918912ea44040f08e2319560a9c7c580652dc1388e0a48cf32902250c43e8e229c9f2c6c52889430436449439f814919e6520443e86690d0632ac711cfeb0a6627d46d842c5abde284a10dc73f029233cc4a19481043e25cc88e86ef12ea440466e8897113246245f68b67175a00fc518802b0cd21a0c34c849714263bd465596e116362c8436386c51576294436780df01ca470c4dc8d1f268e36344c589ad185a0924162821b138d1c260438b928d9f1b3c6d687089a17388c7534bf38ede1dc4043473f910252044a1821f10fa05244ba910112e6447439f8b9717e6342c205930f1a0a09c476e804f11fa1dc415d82bd078e091411b80289a17087c440814912ea4404a4089731286447439f8b9717e633cc377804d1a161a6451891250c5e36c648396de9a1722046158943172e447488094812dc25a5c33c91030d925a6a5f9d17518ba54945909121133e32a498c80af18551cfe0a48cf31286520410f8973223a1bbc4ba9101110221f450483d1081a106462e9125120e440c76187651a15087e39f821f139325d4880421f92e61cfca4088091d0a2204616918907e6201cb7080431286004c26a814919e61fecb6f911d0dde19e40f0821f2a3e317c58d8b1f2242276c78a91f5025e2fcc3a5421f8e7e3a144409189128644740f09481100e5b8433c814919e61bbc4048c2d07e6010c5f68b67175a225c44c8db119563afc07489b91392087c50a81e5119638dc78a8a631af607748658b75018e11944d6421f8e7e3a1444c8881175a225c5f69189029233cca408809185a201cb70804307e619e40f08ebf01d201fc50580e501be0ea4377894316ce1fecb6f87a10f9e09946bd9451043e241c14b8e4f224935ee55a8b1b1af53afe8fc865a9b631cfc74288812312520440396e11286447433c8809185a010c0a48cf30ff65b7c3e78db10c2a07841f9803f08021c2c1b8802b126a284c1cf8ebf16353a16742897319853a1639f9481101213540a4880712861fecb6f80510e7231c43c58db1920e44926bdc6ef0cf20d3c38181dd219933ce65c8881196d31c665b86ef2df52f2e8c48cb9198a2f2c6554c65810e3d7a5e5cc5f2c564a425cdc69d033603340a1473f92ba1cfa582c0e9004d2bf69ad8a649593332c666887f199d1cfe4b98ce119ca24ac3fd96df1092201c64f8809186201440a48cbd0f9e44742fd8ac9182a19e453f8caf12ea323439f835513422bac3618f4c94ff1bac53f4ac992ea1e2c9e84a7f99ca30c47898a6992ea323250dc84927a21a0c30a8c9f0bf630c4028814b182a473402186790a6615dc53e8aeb12ea1cfa500c6790dd645fc8cd478b88321a743c58fd693a719e4908492bab1e336a420c7870c811c2e6bd94e68caf195c369899a8caf1b4c30b892b22ee004c32b903d0ee64eac9f58bcf13f22bf4420870b0e5d195e495861726ea240432b94eb29221a6494a917d0a61195e4b986170cae24ac8bb8ccf120e311c7c280872e1e4a5c172c6170cae24ac8bb80a30a62522463880712092411c172499b92560de49678617125645dc0b786be86fb1fec1be48e7859e315c664911d1a4d22e63fd90a08367047c0d9488d91fe18ea38ac715001d1c0e25689b925421c0a173c92905cd16be1d185af074d220e48189051906002c61b47378dd61bd45344711959237b22cbc52d10261a642cd85970bc617022cccd950aa616641df88e70f951ad64a185170dfe4314b21951e8d0f0f4430a92c7247e05dc6798d89019917d68aa8b9a8bab0dc444145b9818245922dac7cd079e22e40fd45af91fa4edc7fd400b8016126e37184890935002e79e800b036f29d406d848b0c861e54293875680173cf400580c101b230040db863b0a6a1e743cb82190476))) (q (q (ReplayFast.packedGroup 6 0x232c43e8aeb0e751cd630c863f0c76035c348cb3d25a90ab63b6869d0da6185c156908d167a0cba2b8c97100a225cc4ba878b191a10343e78cc9193e052c657866b1862339410e85fb06aa247c1c08cdb104a218c29e8ecd0ece32f491a8d31153221f46c3883d0ae22d54229c51503750e064b98975043a01443c583811895052e02884530296312c348897312e20874416890719a658bc8c58e4d0e6925fe646802b08b62c521c0c90707011cd68c587fb0ece218c48f8971240218546ae44539862327c60a804312e6332433c86830c2a114c331931101be1ba44ba8c8d03c21c9c4ed8ab512e2168e664899119c9114e6188c9f182a010c4b98cc90cf214cc22985150b46336c90287e301be15d454189e114d21c9e0f083f30259168e2d184530a12185439344538b46185422985590e4f4dd44b8821d123e351a229c6830b461cd49738db70d06496c30a84530c81168e39389710b460872393c6150d061c9c4bf93110cc627d60e5906d288525fe3938c311be2305463183e1193e010c4b989f512fe1b9492d497f8a6618543418cc9193e305433c85150b8a15d47c58a831b0e03044f08ab7025604bc06f81e10cc23234374897f21be33924fac5331992327c60a86790d86496c7c58515018215d454189e1025e0784534472793921c9c36191f124b5272630a86832622198c0e58ef68e4f30c46f88c1518c60f8430a8683193e010c4b98cc90cf214cc4b88ce50bf615dc53c8a831b0e35f44f08ab71a6e15642988641018204ac06f86610dd2437a1c0cc4b19a61fec1c0462f838a4922032c87d10760192281cb4311bd0cf6227911709a20cf43e344bd889e12fc25e800e843b25cc10e437d809a165a10eccc919ca087c0a4821d19b60df42818c3108a202bc64f8caf21021f6cae8450399c2336c0a48cc919ca087c3ee8727195e420428195d1193d140e670821f12ea159c67287dd191a18bc1aa89c919a62dfcb2b81390a061bda4e4c69d13911c9e34e8cdb19ca25d464687270c5e225c66989c99092241cb188c4b18c60dc490e4897902614b46f98139257d18be141878b0c5d1c9e646861519b61f74141869d1992327c0288ac518c62d048698ef1203e490a1bec21d19b605246648ce5043e30543938c31112e32bc30a89c9193e25d41be49c9843a336c10f8ce50292305439388971baa01344e4862f8c5e312a4e4ccdb19ca30c43ee8cc919c200fc4ba802b191a27d4a9b4897843e33940a48c150e4e01346188cbd19924bac3758c9f0d322724625803f12ea00ac60a8cc919ca1f746708c8d112e27d61f98a311026334c424843093930e14317472788a202bc64f8caf210236d2317c5972a5108764ba821c8bbb03a40728d20843b3324672821d100e327c2fd87fb19a620240288c310f9e052465e8bf516de2ed4670821f0e76241c5748af118962b4c78a803f0f1635b40158c15058e0b242cf85dd140232ba10ec149043e25d46468cc919ca087422880af1c4e327c0278caf210230542fd81e12496318c20583358052388419a9724843b33246728c31043a103460a804d0bba1c9c47d861901a61cf413b8c4b214a241c3178cd28e4f103460a837d193e1a649b98a3127a50df61be8c8c8bbb32346648ce50c2a0a9c64f837d8fea1cec3648af0843b30c46468cc919ca08746f9861506fa00fc50c926b218a30541539319193e1b24532437d8c2a37cc3418c4b0846241c07d8cd300a21d941be8d0d1c26177413f81330c7e24e411986e28bbb14bc3418d770e6607040a190b9126e18e4262421d98c632f46648caf21021c9c625890719a608745c784fd084508763b28c4b195e323461883db06aa2fd45b78bb5193e36743fa873b0cd642b41248aeb0d8e1b144658a3d14a20a4c95891c3043a08842ee4727807e0eb444b43a98a2a22e210fc97300ff01fc032821f12ba32ba137c459217d087e4ae821e84cb1c9c9a5421f8292087c03283a904ca1144137804d171e100489285971b61087e4ae821f04ca01fc1d48065223a4204b6f8907189625d4b7c8899807e225e60a866f2331087e13283a9043e21f47aa87cb8d324dcc29680d3040a37a239fc6691f06301c7318c7e84cb257413246c987e6010c3fa81e10cf217ec71b8a811e2a04bc87b803901823982132c97500fe0ea41328065043e323464f911d195e17ec33587cb18621cfc2068c1503c2052465e908114fe1d3c3648cd2881b1034504473f84ca019464f87cb18621fd4028911d00fe32bc33585fb12ea32341d4821f10fa318c39f8c150f164494483814919a642043b289f51b3a14cc38191410c951cfe132911d00fe01942fd81e10e7d1f2e0328c9f223a01fc13285fb12ea32341d4821f10fa389c0278c1503c200a4631873f829200b66579081249500a60168d0504e2102c71088fd078e0c3401447238eca4892381c79b040a431a20fc41f141115ae47e87710ede319203fc97500fd13866438c99198600e4607407f843e37cc2b584e107a20ea41328065043e21f44b9807f0e46100420b895d191a305488e8c9f0e0637d450d96de8e47257443e821f00ca0ea42b5897307a209946258c8d182a44743818db080ff25cc904807e8e0702bc3b2915b13ea30c43e38c9f0a66092433c87f5008617ec2bb8d7f1d4d15ae1d4821f10fa05c403280850842) (ReplayFast.packedGroup 6 0x1fec5f883f904f22ee2229cbf1012e02747998b0903ca361c88685790432114a13cc4b50ff62fc41e883f507c62f345e2837110ca3e6c13c85898eda1f349a783ca84f31db43dd8279107620fc4968a05114601c49fd44b58ff61db43de84b50e6216245e044b58f7214cc3fe8bd10ff62fc43e7876d0e622f043488827123e12d2413c533012e02747fd83710ab22f145ea83e30ce215dc4498f328d232fc448f86908e6324145f846918d221af64828bc08d231f3c04b809d0e62143c2bb8d8716123ccc1e883f92502168e06c8bb88a1f19c497f44b592021884287855d16ee12d22c4c92d2b220dcc7224569912615da28ccd1920cd130e5cc8def1729114665c8feb19550e1e07c80be85cb0dc495e421d9ff6022a044c76710c629dc703402d92e600b2017ccd3005e218c10e402f92fa00b60178cc9011225c467282e51c4e1ae494c926d182a02bc631841d191a07842288c9f0bf60f0401642e592e20874044802f05ca334c40a88630ece1e643cb822f0472149c29780d300e603442c442e585ca336c4b8821d19ca022401782830fa211444ba891f193e0e1c36986170db21adc35f94eb209205a46b7869102dd0e1e657853d19ca33242fd866b191a2ed45fa8cbd2102130c91a8f1d03b2078454c888b1112454a172c0af005d02264b8891905ca00bc10e8b690d32327c6648ce50bf61a7460a8975191a022462583e903c220240278dd50d0619a4b92934118c6092448f80eb005a0ecc2b48a410d7a209c78a8d8a811325d401782e510121a6434e804f0d06105c4b88edb043a034c5b4876d007e247cb928901070e3fec369808885cb25d434e8c1505ca312c28c89710cd21a0c6ea8699193e336c6648c8d03c2130c76695288987130c66442e599921a7460a8c8d03c2336c34c8c9f1baa1a0c334897105ca130e65e9081246a3bbc2d142e592e2087448a891f0d3200fc34e8dd50cd2332436986171522410c2618371207a021c2ea929512760b926c5c6e90b4502264fc80888a33336c60a8c630cd2332434186991baa327c6c58ab114ba25d464681e11c8e31e44b8821d0b461ba428c90809b1714f47524d4190b635026bfc107017d35063b392b89a432ec45b58d209a6f03443214d31add640ca682c5270c52514a63ac2c1041a3cdc21c484191f62102632c41d202d2e9e1c28d8518320f5c5fc4b6f87ae3c925a1c6f517a92d060518b988aeb1fdc2ba44d786e246f426b90c0962b05bc22a43ab8756390257fc7f904492b160ee80e524e9078e241912b1032078a085cf111b2a072c0854a7f84fe02fa305c9f90c1529de3fe82248daf3cf424d9304865f21a436b832e94d350b434b86dd02ed286e4a38def1a4e1ba461d90d11865282e79d8d5f1ec126ae066864092ff2484aab48e38626067403941679242059c8f445f3928e17cc4a448c5aafa227424f8fa6913332e43778cc4907b362c2a98cf90c411a366088c8918be39b465545f39dfa406225dcc1d189e321488284ba8bbf231441d42219d9e11941108aeb146a0e2a2cac7dd16362c7475e8d43274a3b3c6a0453f8ece5b1a29bcc2d1822317c83d8caa82c33c140b0414b807e5652017c14b005e25c410e83a98ece204c4318e06805f334c01793d0865324b48aa8900805f052c01783a912ea0ca21d4d6f912e21992194c14b005e39e4017897302965be41c38c15199232bc33784c282630dc4b658ffa805f334c0a58973199230c45fa8b6f176a336c3eb8975191a00bc1b8837318c610f4862825507b628fc51e8d4303ca354c530800d0f5a3b1c2ef8329195e04c429b8c1482630f6c20c8fd30eba373c09843298a660dc463183db1ff6140447f85670c8e1a347e486630a86072c53b8e291356044c20c80471fa63a9c672402f92ea32340a58973199230c4194802f0752305401f843d218a28f4530853792e24c6467243a98d1a4872017c14b0d320ca44ba8cdb12e625c401f802f08b22c521c3ccaf1992420444c4329870e25d4669814b12e2087448f95d30d3230c4646897119ca0d5401f802b12e632bc66d814b19922fd45b78bb5243a185c37680d3182a32f40fe866f03c20fcc1d481dd0e9e16dc2f9802314c24c6489f8b74804719bc3eb88cb14a23af429b80930a7e03942ee802306510ea63378ab5157a29444cf8537003a024c5159558870f25c410e891f0c2a574a1c0c10d1fa9052e4ba8c8d070230544b98cc9193e052c618897119ca08741c38cd31e26420464f8c31199233946468cd31e261ba448f86ed1d210e1e4b8821d123e25cc6728387189600fc6468381182a327c6648c310ece218c4718f3d0d761b243fd8a411eb610f21c3c38712e208721c3cc31070230541f68385193e010c4b98cc9029632bc335952912e225d44318ce5191a0ea40f08a8313c204844cf812f1ec20e1c85f43a9870230544b98cc9193e052c657866b1862165467287f50bf641341d490f68b2b30c464f8381182a010c4b98cc9029632bc33585951e2e594c5aa85150aea1f8c66d873b914220fa1d4c3a919b51656299853d0b2a336a2b8cb2701990e064b889730ae2318c0888c4b18620f540a58cc9193e32bc3358ce5043a1fd42fd89750702336c4bf82550a7a24b44838cd30ece218c39d879d2572145484091aa8e7730c464683550fea08645aa8293107a)) (q (ReplayFast.packedGroup 6 0x9e61f783e317820dc45e240d580aa015c03a807700f2014c2a896b508a6098c02a805700ea01dc03c80530aa25ad406a821904f21f2c02a807900ae01dc029807516c6026c04e910d11962bac4b88bed043e212446d427980aa01e402b807700a601d41318b630aa25ad413c87cf10022fb4424814917b2026c4ae897317ea2f74377951884f30f44131891b04f219a45ee8295142a3c5484a814912ba2f643778bf4852b015402b807500ee01e402985512d6a0a543e5c7e9104d0a561e8855101aa0864141809b012e0a5412487cb0ee21dbc1218b931faa032c6c68bb907c22f123e5c3d1123619a404b809d0f921f1c299887d0f9615dc5c78bd08f97026c04e8a7d15d6237c413455181aa0864131809b012e02743b2855117a21f2c5f887fb11122fb410f87f51522443414a83d10492246c3e486690a66578c8f3427984f226045e648898f9625c45f847cb8eca1f2c5fa890517823cf480d47cb8aa22f443fb80d50432015403c805700ee014c03a826316c6026c04b87cb17da22048f38aeb15ce232c167910d052a4ab41e883e30492123c1e38bc48f9715445e887f701aa08643fc87cb111244340f2890516122f04489886d0cd22f8a444c7f901aa1d941e883ef07c60fd41fc8bc1178a2f345dc823d046a3e6c99088ab1c2221bc3e288f30f2e0e8428480ca8f9724144dd8bc110da126cac0455181aa154444487fd0eca08645a18bf10f961f225a1cbed0ffa1d943f9809b012e1f243e2824910fa0a54548d60323cd15464448bed0aa62f543fe876504c6026c04e852d23925aec42386e30aa22fc410f91950c2e23745ec8ae7059e37bc4be4551a392211c4448bed0aa2035410c809b013a1fcc54888cb15d62382548c09b012e443414a83d107c60fd41248bc5179a12dc1e348898eca47da06ac0d5178222243984a1792e62f72444c97117da098c0a48bd901aa2f0402a807900ae01dc029807516c61b6c57382cf120e2f843b287fb0f3222245ea8a4512fb25745fa48898eca1854498890081ab03545f8897d07461064444497d81b222265dc80d517e2098c4b8803f12fa2fb45e48bcd0db60fcc579899f2b0a2514444497d890654aa413c97117d91b6e02a807900ae01dc029807516c6232410f809b013a23748f3884710921f3c8918be081ab224c41386db00aa01e402b807700a601d406a87ba928b1164241961f1799224e1e883f511260e7a06ac7650182025c04c894516122c2c6c38e37025e2ee406a8a750f3a1e6428a87cf0ffa47fa4a2c9131e661fcc5e891f717d9209e36d882717720fe493883a5179a1164244848b2c3e298470c890312263ccc5f087cf17a21d9450b48278db6209c5e683f5074a1164b0f8a611c32240c4898f3317c21f3cb068bd0904f10441d146db9216015403c805700ee014c03a86db0b462f443dd876503de1ff406a8fc3142d168e33e85a28db719a41d2848912062f8479e8dae8d4711fc36d8ea08a1f19dc33d866d17a2143c5dc46a18a2a47fa13cc3d107e6246c3508bb884c7098c5f0876d04f2218c35190630eff126c77946a3850609e413186a317c1052e48f853f0eda218c88d891f02951a8e48f853e84c709e4141890317e225d45e6826307a20f9c1f9897312362f045dc86a300a21dfa131c90317e225d45e6882717da1fa448f809b0132098c01f897317922f744be84eb2c3e125c22c8945275925f613c876d0136025c5308a631196350c14c835d23cd251601f8bc90136026404e8945108e23845758af31196267c88684eb043222262488888928b00fc5e48099013a2504361895d005a1bbc24b874d238a5612131c82717da1fa43bc891f0eda0a0c04d809d04c6232c57588e123ce211c7a5482792e2114a13cc82717e225cc13c8283100e01444a28bc10eff25d45e683f30efd251613c892d87ce21964ba8bcc8a1f1a3c5ea42798506209c5f8880717a20144287886504f1222673f8bc490cb25d44b98bdd0cf21dfe3c58bb884f3015402b807500ee01e402982790b125ad2287c05500ae01d403b807900a609e4b5a850f0b13241c5e0450f904e2fc44008bed0f9e026c04b850f04920a6450a81e511963c545318aeb013602644ba8bcd12ba25cc27591e7212a2514016450f904e2fc44038bd110022fb43e7876d012e02742878a1511962a0457585770a661f3443e91e68a1f209c5f8880710022fb402a805700ea01dc03c805304f25ad43e78283221a162428782190efe0e92287c8070f9e23fc7fd88651b0e2adc4b98bdd12ba245484a802d0a1e2d0a432cffb11fe2f443b68097013a24b22c4c7cf100e2f4410c8589178a1db404b809d10ca23fc1b98ffb17922224496d1ff0aee1454299851291131164541899f1112224e2418bcc9113026c04c849109c521963e78807043220045f6877f122e0e8a3bfcbd1043216243b6809b012e026404e80c110ca47fc2bb877f0a661f34088887d1772236c6e4812e90cb030404b80991506278409785a28b13026c04b8099013a0dc473f92190802363422c848f0392162429985771506267c2718fa11799209e02a805700ea01dc03c805304f21eee48196b48d23147c320450f8eda15643e6865f25ca198a25ac6750b45114e4818bf084f31fec5f886bd0ff62fc43fe8bd10f9e09e422981ef0cee143c57a8bdc84f3) (ReplayFast.packedGroup 6 0x2ef403c807700ea015c0298055033209e45ea85e1237a123c1388b5f0fb2221c1ea8fca84f306641ec8bcd07d62f041ef8bc504522f741e880d5177a026404e86f50e9e2adc55883d5059e1fc43f2930717a22f845f4876704f106661ec8bcd07be2f141f58bc106e20fdc5dc822917ba0f4406a8bbd00f201dc03a80570132014c04e805517ea4eb425a8bd50dd61d3c55a8a7d14a2024c06f934707922d7c26487d92856066473844b587b22f341f58bc107be2f141fb8bb90bc246f4263937921a50f661e880d5177a01e403b807500ae014c02a897917da258c5fa84d7178a0f641f28bc1177212d44438be520aa1eea26bc0d5177a24144818bc117c208ec1d643d59a86361c1ea91e687f303545de87cf0fd61f7c5f08be510e21c8a114c229178a0f7c1fc44b581aa2ef40f68bd10fe2026c04e88df15ce0b3c693950f179108a61148bb907ee0fe64bd8bcc845308a435e43d590fa03545de8097013a22044438be917ca09c43b687cd1b1e14cc405857717a108a606a8bbd06e2098c1144279902e50c2131d2f7045a034a114c0d5177a0dc40e0c0d925ee08dc99940d583822fc4131827907de0f8c1fa83f917822f145e68bb907aa2f5406a86690ce219b425a8bd117ba1a8c40f40d587aa2f540e08bf104c60fd45e682290132027426b8bdd0dea1d3c55b8d4301aa25e45f644d783822fc413183f917720fbc229cbc112063d945f040d5845201d403b805500f2014c02b80d516be07045f887e10136027444388de87ab07045f8826307f22ee41f18bc507de2f0413c83d101aa0a0c8de84d7040a224a131c263045201d403b805500f2014c02b80d516be07045f887e117da221c8f38aeb15ce3af470c82cf122619a44a387a90dd219242998f3f17a9098e131897717b9098e1318bc100ea01dc02a807900a6015c06a8b5f03822fc43f083d503ca2c24481891317c219a4336867725fe126c89743d5845207045f88263178201d403b805500f2014c02b80d516be1f8404d80970532443412a8219178a0eb45e683d5128a11e452e8bc9059e125c4818a131b562f845ec8d4117d10f5603a807700aa01e4029805701aa2d7c04d809703822fc43f0829904aa2f141b8910d043202641cf83a507fe03045dc867b1c76244a1d6c37109064fe21d4c0df024908a65fa822912be2fb2114cbf512c22fd41148963179908a60e08bf117ea247403a807700aa01e4029805701aa2d7c3f0809b012e0fd41318bc107520a6411483ac875307045f883f500ea01dc02a807900a6015c06a8b5f0fc202740f288cb14c62bac4a289031ef62f84423849b128108a65e081c117e20fd403a807700aa01e4029805701aa2d7c3f0809b012e027414c910d049e08641d4822913fe2b741ea894514c6350c46f8dc51ef50f565ee83a917c20dc40e08bf107ea01d403b805500f2014c02b80d516be1f8404e9107073e2d8c1ff887f1772488c33d85ba87530704229432f8ece3ae2131c7310383285c1d48bd112e22fb403a807700aa01e4029805701aa2d7c0e08bd9275a25d40a486170da6221c1ea8bcd1dd22f845e491b10ece0cbc96e41c18e720ea45e8807500ee015403c805300ae03545af897117da1f74141809b013a070414a8bb925d6098c5ea861512ea2f344e986c90d862bc45328f8b11be251406d8819043d0a5602889750f15098e1f9886483832f040e08bb907da0a520e0c73905060ea40288bd100ea01dc02a807900a6015c06a8b5f12e22fb4131866b17aa25d45e685190337185434e90d31de207040cd426387522f4403a807700aa01e4029805701aa2d7c4b88bed0fba098c5ea92672855098e1d48bd100ea01dc02a807900a6015c06a8b5f12e22fb43ee8097013a25d45e682630aee14cc7728519978a382c4be4263813202745418d8702422adc131874f178a1ba4869429587522f4403a807700aa01e4029805701aa2d7c4b88bed0fba025c04c8bb90cf24bac5ea868325ce0a549028a8301be38321d4c97d12e62f7403a807700aa01e4029805701aa2d7c4b88bed0fba221c8f38ae7059e0f545f0869923660ea45ec86ef2a590f5603a807700aa01e4029805701aa2d7c4b88bed110e1f748f38ae7059e2bac75e8dff1d8e09245e28589201248621d6c25517890a568ff8d1d2855098e03a807700aa01e4029805701aa2d7c04d809707aa3dca06ac82717e225c4131882717e20eb45e080d511f223f41418099013a087c483829517c208243fd823f00e201b40a484c512ba2f644b986c317ea2f743779328852b209c5f8826317da15445e683ad17820a5406a88f911fe23f414189070db62f8457987fb133e587c22d8bc92a363dbc28c9154904f0eb435e47cb8412090a2a8c3ad178225d439843ad81aa0a0c1b885510f960eb45f847cb8aa203547fd890317c2149c36b455181aa0dc45e283731792015403c805700ee014c03a826316c62ee43e58bf10aa2209c5e6896312f22fd45f6888109464ab478091e6904f098c06a837317920dc45e28bb90f962fc42a882950136026424884eb14c23864489890303de2f823e5c09b029225d44ae897317b22f345fa90e917b9154606a82830f9e1fdc0988bd0852b035414a8bc106e22f142a883e11771154606a829517820dc413c8bf107a20a0c5c58110852b035413c892d17e1)))) (q (q (q (ReplayFast.packedGroup 6 0x25e4828b8080cf1f3c01a8033006e48e4033807792062e82033c67516f219b45ce8671172219a4296806700ed01e63b58769135501de06c86411082191447f879d0e4a1b82033c905170208d406c80d30c8100be47d86470f4219a45d091570f2e1e6c06982190cd22e8401a8031006600dc11a822f17022df4026807717622dec431806707a22ea45c288b7147e02946a987dd1c4a004c4b2802e80ef19a401a8031006e19b41f787e1173a0a5c36f8a0d10e2219c6be8bad1dda2ea203ac37104e24d2c1fe93471b463c2c1d0406b811a023c25e84d080af32e44b88cba80ab1cac52c401f80a6007c8e3804880a701ac5f8809b17b2052436980531772423434e9057127646d439a857080a702645ea806b17e2026c4b98bdd04f225d45e693ad12e22fb403a807700aa01e40298057012e2d7c06a8bbd0cde448484a8bc5156e0f5498787db17a1026e0358bf112fa02745dc806b17e225c45f6809917aa01d403b805500f2014c02b809716be03545de91eb0dfe026c5e887d10d324c3c5f08bc518ca58fc0758bcd0ade2f0204ec06b17e225c45f680d5177a108434e809d17ea026c3e7891a813b01ac4ae8bf0813702645ea807500ee015403c805300ae025c5af809b013a037204cc06b17e203540578bbc812f01ac5f88971013225cc4ba8bcd17ba025c06a8bbd00d62fc44048e27015e2e3c5dc8bd5009e448419a8bc48133025c06a8bbd00d62fc404d809907a2108420e840b17722f345e2849d09d6298451e8bf7015e2f5204bc06b12fa2fc2035c05500ae01d403b807900a61eec06a8bbd024a01ac5f487670eb20662035c1ad17da01d403b805500f2014c02b828b16be1f6404b82490136027443f806b1a79066606a8bbd17a224145e0823b035a2fb403a807700aa01e4029805705162d7c3ec8125012e0664912879d054a1454114843723fd0a2e09280d5177a1d948fd86bc824b049435e422981aa2ef411d85a30b5d049606a8bbd024a2f34207823b2ad616ba092c097049204945e28199013602641148bc9092237947c8422990ee03545de823b2ad6112a0d6c979179a06b44af8bf4835b025c1248125178a066428c92df14c10656340852d1af2407a04bc0d5177a01e403b807500ae014c02a8229012e1ffc3dd409780f201dc03a805700a601543dd8195096e2f7404b8bb925fe135a04bc3eb17a219f40d68229032a2f5425b8bdd0332025c04c809d25fe19fc1458b091616361c71b812f025a030406f86630cc214cc2b985150ea61912145c19901aa2ef44828e4b17821f3c3f580630e462f820d6c19517aa12dc5ee83eb17a206645e681ad177219f497f867f051624147258bc10fe20aa41fc8bec8517066404b809916162c3471b899f025a146406f828b17e906b61148195096e2f745ea868b024a2f1497f81ad093a12445fa8bc90e2e24a47ac8a58835b1a2c0928bc50332026c04c84eb14c2297451e82cf035a0a2c3308a1d17e908a625b8bdd07d62f44114867d17722414229422980ea01dc02a807900a6015c5af84b717ba08a45f6850f12d62fd2287c22917da0fac5e887df0332244c586899f0a32143c5e64519824a2f140cc809b01321274275450f896e260c5ee422987d62f443ef819912262c344cf8b091a8606545ea84b717ba026c04c91e7045221f443f8bf517d21c5c4b7892512b63d3c5e6419587d62f440cc807900ee01d402b805300aa191c338819516be1f7c21b93ce832b06541f58bd10ce2191c0cc8097013a143c01e87cf0ad2244a01ec8fb0079143e1f58bd100f201dc03a805700a6015428787ba832b01e403b807500ae014c02a87bb07d62f4425b819517b9143e06a8bbd0a6614f43808be489af1a5c52b4195824a2f140cc80d5177a24145e08f6504762ee425a80eb0a6a036c0ca8a7523f62f9225bc125178a03545de8099013a12dc13c89051206492c5e08be117723cf411d80d9096912de1f58bd10cee066406a8bbd012e02645ea890512064bfc5e08be10476126c9c78bb9096a030429a80db025e149453a89dd17da1e746c387f10d4112d624d86430a5e149c004875687d703545de890512062f045f08817047614b46bc849b0f3614d432143d9902e08ec1cf88fd0a423fea114c199013602743ef89131612221c75841258d7a049406a8bbd12063e9411d8be0824b03545de890317c209b40cc8bb90132025c09280d5177a240c5f095b1018204bc71b8b0b07fa01e403b807500ae014c02a8bd1045226245af87df1c9509e637586f5275909b61fe881720d508a65dc80d5177a01e403b807500ae014c02a822926964d1c0e48f63021a0b54ad887ba84532f44092819901aa2ef404b807900ee01d402b809900a601545af87df28562a0c4f0812f12060304ad88be0824b03545de8199012e02643348229177219ec33e867517ba2f445ea92ff0e32226c007933f04da123c25b8dd7179a037cac28a6113b6049406086fc84530dc406a8bbd04522f543368bdd0383098c0e042298cd203545de83fd0d1236245ee86210a1e19dc4e08bd0833303545de83d104522f741ec8bcd07ee0f7c1f58bb9178a2f041b881990cd219b433b8bd517a2098c4e0419983322fb41ec8bcd07d62f041ef8bc507a203545de890317c22044835419987b22f341f58bc107be2f141fb8bb901aa) (ReplayFast.packedGroup 6 0x9e204cc06700b62ec41fb809900b62ec44eb890504da2e0204cc0670132191c0178ba51dba21f43b282cf1e76130c5c486171ee1026602d8bb1005e2e945ca898907fa025a033c05b00ee2ec202dc09b0f46016c5ca8033006e02645da80a31732019c32a409992e62e7404d87a300b602645ca409b813625d45c6409b93ae026c5c8805b172a00bc5d28035006602745c28973173a032c5bc96f917020f4c1d98a3d163625745958bb481bb00cc01b865301261bd406e40cb806200cc0f083dd0cde04b204ec9d7005e2e9404d8b91100e016c5ca803100664c3c2068b7d16f225cc5ce866f0e4d026e02d8b95013a19ac04d409d80b62e5408f8bb5013a159c0178ba5006600dc0658b791c4e2df43fa8973173a1bd48d690968197047c5da805b172a032c37a809a8197016c5ca809d0ace00cc01b8653153207946c38125170206cc5ce90970fce032c5d041b3813a00bc5d280350062260434a8b8d24da2df41f981b2824b00dc02d8b950066194c54c81e5013a00bc5d2803500623fa45c28125173a260434a8b8d0d720fa45be81b38fea3a9a092c03700b62e5408f8bb50066194c5288b1b1532361c04e8567005e2e9484b87e70fea2e845be86fb1db9047e04e856700b62e540188033006e028c4b38b99173a019c335864d15322a746c389e1212e1f9c3fa8ba116fa032cb8b896917022de45c683e921a903765a08bb480b7016c5d0802f174a00d4018803312e225d45d68b8d01ba2e640a4876d1eea2e443f3811f010a3b445c28b7d07b6378208fc971175a016c5d0802f174a03745cc81490eda3dd45c887e70c3a25d45c68973173a00c40198b790cf2078484b8a8313c21c9c0968b7d07ba06cc5c240dd92ea2e344ae8bb512e225cc5ce802f174a00cc37780dd1722201c765811f0cca2e042b78b8526260a9a08fc0dd172225745da8973173a1bbc4ba8b8d005e2e9401980852df20a2c5c240dd92ea2e344ae8bb512e22eb44b98b9d00b62e840178ba5006a00c43f380dd16f202147688b8516fa0f6c1938d5f1d4d03764ae8bb512e62e743778975171a25c45d6805b17423c4c114405b8136037402d8407171a00bc5d2808516f2047c5be87fb0eca20f45c88031006619e439389dd0a92027202dc973173a04945cc8b85006625744ba8bb5171a016c377828b8ade2e0202dc0dd082e2df40178ba512e22eb42098b8d06aa10645bc83d1006a00c4019849d076a28fc51e81e514c23a9c8e887f5173a016c5c84125805e2e943fd8d6681bb00bc6f18ba4819700bc5d28031006e25c45d687f50bf62df49ca857280f310246c4402f819625ec5ce80dd07aa2e841458b8100f22ec40178b9525fe1a0424d912c81bb0a5c092807917622e4433b909701ba29e214bc0cb033325e45d6412581960a2c5c0807917621f3c3ec87df0fc21f4c5d68b9116fa2e8411d840f07b211fc437852a81970a2c5c080791762240c5d080cb0f9e1f643ef87e1175a2e444f18b7c81972e3403c8bb101962e141ef8035006600dc7fe87ac81972e341458b8100f22ec40178b95006a00c41f580cb16fa1f840cc895f024a2eb20ccc19900f20a2c5c083d51742261443682970efe2e2214bc19900f226145da8bb101962df43f083d517422e3401b842f092e51745d4891f0ece418c472832e8333032c5be802f172a01e41458b8107d62e344b08977176a06645d640cb87aa2e841458b81171a01e45d8823b298a11e45c480cb173a25844bb8bb5175a221ca4e8296819700bc5ca828b17020f545d0823b298a24d40658b7908f22e2422c95b1018201e41f58b8d176200c4019867b0256276c71b8a611616472c4898bb512be4072065d5b107fa362431080cb0ed23d6a1f5cb8d17620fdc1fa8b7927162df21eac07912062ec2136c371006200cc11d826d2b624bdc5c880c116f219f40954297806a00dc3ec94f4851701e413cc905176108a60578b7c835b179c68d855e80f301e44ae8bb4833300d40188037110e1f740d6407983322e0403c8b7d006a00c401b897112ea2eb45c688870fba0f9c0d6c7af1ac23a9a0ccc07916fa00d401b897112ba25d401f8bad176a2e345c488870fba3c1c79d41259d4e283406ecd7d2aed01e601780af172900be03c8bb512ba2ec401787d9175a01e44af8bb481ab44c4044c2390dc501e60178089173200d401980370dfe195454c8d531c4a2ea403c8bb10fb21f7c3e98bad17222e843b3885b1e8901e601b8089173200cc37f80dd0ca900be0448b99006a00cc01b802f1762019c7a0865480cf1bfc375802d12ce2e72017cbbb0ce219d45c88b7900ee19a403387790a5a00bc03c8f8e811303545d88125173a19b45dd80d5176204945ce866d01462ed401b80330dea194c4818ba1006a2a646a98e2517521f7c0448b90824b03545d8812503322e443388bba833303545d891d700ed04963ec8977175903564b980a3176a035406eca991aa6027401a80370f6103560518bb5173a026637a8033006e1952033c0671762026404ec971175902660338bb10132026e4b98b9c813300dc01a87cf013a1eb45668a21150202645c08067176200cc04d8bbb0caa19bc3758b79173210649cf409d80ce2ec43e78035006e20344098bad013a2e743a3809a813b019c4b98bb081372e4433590968133241c5d0406780ce)) (q (ReplayFast.packedGroup 6 0x2edc948862518c2037c1e58dd7080631243a38c8a8f63205c47b88f5106d1ebe7e78b1b1d7a22044648119195a5954ac58cbb163a350c4a191cf274a3b3c3bf8fcf1632291c5b588f70d3644b436186af0b3a1574966477f995a2dac6098bb70bba18923adc533128623dc47a852d153e1a046c988171e7e072c617873304aa179463085931dca01323a9c6e9198e2dac490892319761cb463b86470a8629c48b983ea8e8f460c9664737a10a30bcae48c608e6b338c66f8c49255a1cc66c8838a8e4b320c8908cbe8e47221c72190de8e03141c2eb818f80c2063a20ec43d08391bee1ce8399057d09b61368c8e8dc33b6461c46df88ce5cca36dc48f20891af621b83d88d7325c466746a39996320c6138e0b18811a8664b8ca7196a303407586730641014e0298d208d23014c562459580a6424a017c02f00a616522eec02f00a61772011c02f00a6008a345c053005e35ea344c02f00a6280233dc053005e47f2329c02f00a6214a328c05319ed1936017913e8c9300bc4f4415f805e014c0af422780a6089a310c02f19f918760178ef885ff014c01782fe8b7700bc0298d32808b014c02245af805e014cb2c45a380a649d22c4c053135d15d602993b08ae700bcb284571805e014c871456980a600bc78c455f805e014ca4a44af80a600bc257455d805e014c84c4551805e014c950446980a611a22a4c02f00a6289a295c053005e4882290c05317dd1466017805322a1143e029802f2139132601789b2898700bc8d74007805e001a25bc02f132511fe017898a88a7014c01790b6887b00bc4c74437805e261a210c02f00a6347a20ec02f00a626f2204c053005e26e21e2c02f00a60f12203c053132d0fe602989b480c3014c03043ef80a626c21f5c0531a7d0f6602989ac87ab014c5f543d3805e014c71e43b580a6355a197c0531aa10a9636995810eb646d2150d12117f50a5e640873718f90a2e28f808684f3559466a87db193109b663d9121180508a629485ca836721c435d41998fc6137a095c669258e2eda092c7ed21ae309a08fc20b040a00641e583c703921ac4b6c935f10061572082c1c5248d026e1e5809b078d03761e586d5078d032e370810520c102963708693036902768c48cab1df6331204dc4c902190266a0b83c6812f3fec1b887cd02e2459c15282a1074d019e1678d3520a610f202dd43d19de00dc4898b01059e533c9ae403799de338c66c8c2f19ce318444382550946411201ad4cd0dde33ca018cffb11fe1a6c01840339ff623fc018c0d90d2100be0188b8d033200cc5ce805b176200bc5d28067006a47245c8867700622e343f88905212e2e0453c848309360b3c8d8897f12c62ea45cc8fc5176900d60198b9d00ce00c45c6802f174a211c4368863175a2ea44b18bb5110200dc5cc8617012e4dcc01a866901ba36b4983409780b62ec45c886770fe239f4a6b9096806f019c4368bad10c62ea40188b8d12c62ed4440805b176200cc5ce8847006e1bbc7498b1b163a29446a1939d006a2e4403bc7f11cf900d602d8bb125fe2e540178ba50eca1ff454f4033806225ec5c6403180b62ec404b8b8507be22dc03b805b1762025c5c283df005e2e9401a8031006628fc0f2890317421d9404c8bad230a47dc10c8b910fee029204cc07700b62ec404b8b8507be00d401887f31d4d01de5be807716f2016c5d88097170a0f7c0178ba5006a00c4019890512060ecc5c08ba1148207bc79e823b1c6e04ac06084b480ef02645da80a31732026c5c0807700b62ec404b8b8507be00d4019803715ea4e2c5ce8b9520724e7204cc09b1702036404b8b8500b62ec401a8033093a4b4c5208a3d14422c6c04c8b9d064e2e649c591b5172a19a406e409981362e0457a807780b62ec404b8b8507be00cc01b92ff116e290451086510ce22e446bc8076812f025c02d8bb112062e844828f3d1701025e04b8bb500b62ec40178ba5120a240c5c093351741025e02d8bb1006200cc01b809916fa0fd404e8b9525fe032c5ce867f012e2de408f8b910fee38e433e8e4b01822c246c38edf0ae9047e33f802f174a016c5d8937300ed025e33f8719005e2e9402d8bb11dca41048de80968197016c5d8809d25fe2e540178ba5019619dc33d8b91222a2de2065c05b1762027497f8b9501322df41fa802f174a00c401980cb16f21c9c4818e3717422c2c3b2822912262e443e78a9e8197016c5d8809d25fe2e5404c8b7d07ea00bc5d28035006200dc03391150eca2e443fb8f330366047a04ec05b176202645be8031006602745ce866d01ba1bd454e8a5113c22c6c393919d120a2de45c48b8106f211e440f409d80b62ec404c8b7d013a01dc0178ba500661d940928b7904522e4434987fd0a5a475c3cd8b990972032a114c02f174a1d9402d8bb107ea00d401880370fee3ccc6dc81b3961208640f28d871d4e15d45d685150ff21e6a092c05b17620fd40198037024a2e447518f32824b00bc82f8ba4823f016c5d8803500621fdc5088f32819700bc5d293731eaa0814069409d80b62ec404c8b7d005e2e9433486711722027443e80670eca1ff49b9852d1eaa4bec069409d80b62ec403b805b176219d45bc8671172219a40178ba52392475c36f884710e22e645d687f3189902660178ba500ce1ffc04c8b79081241ac5c0809b80b6) (ReplayFast.packedGroup 6 0x3e941ff92e889b714a42e585ef0e9e078460580d90d3619121c3c90b14a23864049891301be0bd667793471ae9078e4818ca5197e123c2d58459285a242c7ad812b03c6561c2948c0b0c86172c0f083990bde1d3c4d2909a83c7242ca16812b120632946678cbf092a124c247805b192a0e0caa785fb0a2a078c5248aa3156a2bac8b992610e9e1aac26d843f1cf6237c17a85db2d69078e53e8e191386244c66583d1269615aa01dcccf197e242c9c78c0b204a07841fb8017192a0e0c78f8f88802f14a48dd401580b61a9c00a8903285a25042418c8309161164ac08ef318de2d6c485803b19a646743008b1b16321aac75e8a29148e10e416083d3199a210c41f876d28c223ec47e877310fa021c05f80170c8621842948985247e18f201dc05b0d4e0054481942d1282120c64184592b023bcc637896112be32fc667803b11fe034c30a8ceb017a078c13180b507fa09a404d41e39216309c6ba8d2c817b23fc1fb83f51816098c613403b9206333ca16890b0076148c2948ffb192a0e0c33b80bd181603640f1891307a20fd41ef83a3184e3164116838683c7016c5818b0b14523c5421d86ab1dd502f60f083f7255e392a01dd42d120618ec32185cb0cd203642f78c0b03c20fdc57e84e6802f3fec043863f017e19a4782803b01ee02d200ac903285a25042418c8309161164ac08ef318de242c0a68175002a005c0e180bd011a071c0e280bb010e18fc32186690a5218049ae895f0706078c62c8ead07be184621d910b1225078e7ad909b12b60f3c1fe87bf04f9016e482890300b6078c051861712421b4c4bf86b70d7e1164374814d0bf250b46698ef3090618066378c83291610ec872919c8bf3185c36989210d7e053435b86e913f216142fc852f0b964a5c36c93590bca458c342872e8bf3028c62586d312fe11649fe92dd186e559c61a85e3892e43b22c2d5810a5e0b4a0f1c05b120a240c61e8cb303c60b4e79e849b0c76190c06d85350d761e7411e823500e6021c2e58dfb11de16143af85e30c21078e4828c3d00b6240c659849b1de631ac79e852d0a5e149c64880092b023fec8d888f5242a32dc0f180730d7608f43e784b5073e036431b83d1180e392c33e8b0116160b3c71b82d31972439c9568c5507f63a22169cf3d096a036406088f509363bcc87a897912ee149455241e3920632cc4828c3d093614bc00491b1196e016cac0921511ea14b464885271de631ac79e890b02f6036c3f5863f1a2208ec11a87930cd20f446118f330fee2c245808d43059e078c4bc897700163a24658919d1e7636ac841887d196a4e3c0b087c50f8e410421541e3996e2d4c65c8cf31d263b3c95691790bb2143a02dc9051206016c61e8cb3036f126c79e81b682d31fac3ca864280b7242c30b89210da61adc35f805b14ea218c436819102a24a543c4852728a5016e30b86d312421afc0a686b70dd227e40518903285a2d6c669893b00b621d443989791a5e25dc42e884b11da1c8445f8c830c0205a465f8ccd0cd231bca45919d16362c6451e8a511c3228a422082c110660b2416581e318b2132c1ef8e05223209241a1871f001e3294b6485cd1a9a03bc283841c83c719a41b883a507420f441fe891316e60494942857d1d15016ea1689030146334c369861712421adc374890b199e016c03888690b8e054466696df24ca4d641b88e93130a2c642588ad31dcd016e4818ccf285a24ec0518cd316b6185c36989210d7e053435b86e9120a242c1698cbf130a135402d831500e61c8445f817b02d219a4a178c6f18b2128c8278b19163e28a478a844108760bcc2358a5507f217e42d8874880b71ba436989210146242c1d681e302a2036c3008169054a49c41d386691ff60f44207805b0a12147c415906685a724ec30b86d3124227e435f86b712161c3c3aa800f29d61c8415282d306e612f40a847ed916619fc65241e9843e07a23f5cb5901b612d23f2c81701aa02866bc80a088af0de422b800e8ceb302c33a8ca48fa703ac71c4457897e115a3e8c137026619020f4c1e919bd1eee04184251a5252a236dc3cb0792092436d47b1911657821abcce718923184609948109465ada0b7c4790f7624ec62487b115fe11cc645893b127a4b7410c80a319ce14bc4dd92970f2e464466c87690416337c448816f019a0d5c60986e907d23d0a3ddc93d12764ae43b4876b075705bc1d547b1925e028c4bf86170da64f0c23e92dd08f6351429787550d2e35920b0c8f911ee05823d7ccc7195a534437580a319751d1e48e8ce7124631dc39c8dc11976232408c8b6b14522b4c3a3883521f63274426859f128e2c7458f8d431e2a1ebc36386ab0a1e11023d7c5fb21be1d340c1815902aa1d4e2dd8594830710fc22081830a1d1d1e5698d6d19a21ce448e8dc119ce100c66c8f77239117462ae850f129e2c6451484408807232466381191f9e2c6c75e8eed0a662c746a18b1915a6291c4408943197623dc2b3840319a221246b690f10ba254642d082f10ea61d1c3adc6810cbd1d1e4a188c90806248c63b8119133a3f3c58c8ad3110233446b68201197616844248b1b1d7a2c746a185d1063a291c5b588f70efe0f4c36189072b0e3122201c8c9198e04647e78b1b1d7a3bb4590899f14a226741248881128632ec47c875b195a1ebc61787b11826))) (q (q (ReplayFast.packedGroup 6 0x17ec4f08a43161604b429583b3242e269c146804885eb248c23c837301b250ec03e871b01a63cbc5968e5312ae18bc6b78e1483830bcc4818c83124650b423c83731216250c4c282f501b2070403e881f0d2e1c6c47d8645062a3cbc2e38ed710f50bd64818ccf194a50b44858c0b0cea3ca462c84dd128e0c8458d80df1c320bd490b44dd928621f4aef91031ade332c3b680d31edd0bce491942d08f20dcc4818ca50d4e21d44398d2f12be2174425897711d223ac4fb80db19a63334675872d08960bcc605872518b20ff45b98f2f1cb6082c25e85ed2b5a14cc66592850ac90bcea168903287601f440f8e5b11f61f1c9429424817b2a8c53081e122e6139c27684950ae10106481942d121601049ae8963190631bc6528015108e2d6c02d893b12c2257c65f8ceb199e032405e8a6115462ad456a8aeb05e645cc2a280c101b2036c2d685fb18162cf41fb81e10d8a333454e8a2113c22c2c09784dd242e3fd43f9801e817b240c6678c83194a50b45288e190126037c30080bd181602d41fb83868c03333c4858c950706377c9c989131996309c1ef934718b102f64859587006202f41318d7512250bce4818ca5199e03246418c6f16b650b402d890b14c22a8c55a8aeb22e615142d685fb192a18041798b010f461b1460595870062098c365cc271aea3a62362c01d07ee07842b886c48c03240c2fd8c9519062d6ca16887d09ba23445808d350f464e74299860118160fdc0f086c589d619342764601ab0e00c447d80d304c60e9440f82052d561f346654545999e2d6c3a4874f0d8a07440f081d9181615c447083831ce235d226ec5fb119a32544899217017a1b32179c90318de016c551917315d62ad45248ca5199e03246418b5b285a242c03b8c9505e616b41ad88d90f9e33bc6ba8075016a11ae018943a86b723542b88913092a056426e843a85e71d243a788dd0d8a0a6e0ec85708193240c641942d0bb6175c2e7864b153229446a18ab500ee23743a78c95259207440f08e71181501064818c6f194a00544238b5b285a0d6c0648ccd10ba2cf449d8ccf068e2c6c58e88cb14a2350c235804105e6176c2eb85cf0c96243446b404192063294a1685010a0e3fec3258655074a0e843348911121a33ac33a80df043210546b9897b184e4b24020829a88d7240ca16801518de0d6c0648ccd068e2c7c78a8b19148e2c6c70c885d199e24ec59e8ca500b6242c2d89171029a068c0e8881d197e25ec3b081f303d6320c1548c0b0cea02d4a0180d3242e08b46ba434798de252c827948b285e3162179c17b00b616945458a85149e018454685190a2e2c6458e8b1f1452350c78a834708820bcc21d4347829a056435581a3078a07444478347103a33a2064c943120631bc652801516b650b402d89050b42167c2ce80c902ba34bc4bc897702f6320ca45863d197e33ac509845d09b62aec58d8b1907b2302c51e8a291756203462c81590aba0f7c7a982570811032602d859d0b3e16844168943120631bc6528015108e2d6c4828ccf2dbe3a4c58d8b191452291c5698ff5106a0f4c16482cb0d5611ac089854507b20fbc40684371396032405645458d8e062c65f897b0c0111ae6528b5b181619d42ee832086b7250c4818ca5108e2d6ca16805b01b2036c6058675167a34bc6668ccf2dbe16842cf8e9306422c6456988350592049616585dc80fb0364ac38643074a50ec5d783150032090200ad42d00b61a9c4818ef3002a23dc48e8cd30d9645342a28cbf08d60364ac38c95104e10541ff8411024a414c03e835b2649209e481891d19a6247c66688f9285a34446de84590c7920361ec850f08820b24165840901da10da36cc90319a6016c666859d0b3e2d6c66796df1d2617ec58c8b1d163e28a45698d431e2a3fd403b8b391f1220c435581828a8b016c3538903002a247466986cb229a329448f8ccd0b3a167c2d088f7285a3bcc6378b5b12f62bd4641863d181619d48ce8651163625dc5388a511c32333c7f592170fe21f642a246cb9206005448e8cd3123e3334a168ef3271e302c235897b0cfe320ca4583f70d961ba479f853312ee23dc4858ccf0db24ab4a2e8b1b199638646928e4b19291b2e4818c8307ee2474669873900b6247c666859d0b3e31bc5ad890b233a2c6c58c8b1d1c32291c6a1863d08ba117c328897700c22a3c66796df15561b643658e4b0d5e17f40ac857111bd1b663e7838305be33ba31ec90318de320c8ce8b19148e28a4a458b5b00b617fc300446b9206302c02d8015123e33342ce859f123a334ca168ef318de2d6c3538905197e22cc81284db09aa25e466796df1d262c645148a4715a645cc7fa84070a1e294c2358611887617fe21c86ab07a5136e02d859d0b3e240c6378b5b1906522c1fb81e114262c6c58c8b1f164238645148f15133e244c3a5874f09ce13ac355845d0ca223542208a2d151e0b241ac87f70bfd0056a168ef300b61a9c481890b1282560422c84831906005435486ad03c64e3c00b8c0b192a19f41fb84db197e22cc4af8ccf07063c7c01c44db920631bc485896112ee334c1c1948b0c21078e8a68bdb12c24d7200ac903285a25042418c83091256047798c6f00b6242c00a848f1d5a522c1b8935d12c2257c65f8ccf007632940f18ceb017a0e1c55a84db192a3e240f08c0b04c6) (ReplayFast.packedGroup 6 0x50b437280090dce1b0c02d86a71216320c17986e90bb222cc378891d05860bd40c380d9257e1a1432f86610a1209fc7fd86f8830f240c6418c2707ea333c964890b058632fc30a8b5b120a302c81281e12656244c2478b0916162c344ad8d431c6e3c54364899f10fa23643a88c9515f216cc340864d08d2061cabf866085eb240c65f8615285a0a0c9c5823718164094a6283f703c2244c62c8b0b161a38dc78a899f0072597c64a84090d023f244d38661074a01242dc42f39206320c6678cbf0d4e242c13e935d05e6302c5ef82c3858635d2179c91d0c2a50b4481890b01b24afc9c58c271aea0fd41708c95131a00c428f808d08ea372c1d28175041629fa170ceeb0cee3c7a13ec90b128626120f1c903002a1b7465f942d0dca002437186c300b61a9c464895f19a622cc4bc8c830192010466681c118de467458d8b1f147a386478a815d0d0a078c9c583710066309c7d98c9483c70364637865903c61784a1d83a52d560c1c6b48cca82bb057465f41e38c2a133c26586b11f3a04246a386610cce24043408ae4838350b41b981c125963fca020c903190632fc177942d00b6167c2ce804106e6070496d832b252612b440f8a472d6a302c8128ab303b907064818cbf285a2c6458f8a471e2a1abc0a6972f01b2057660590251d91010602d859d1206320c5ad804118dd032648189791906005436e895f19a6016c35388b311921b8c17786c316b6247c4918ccd18de1674020c63d233a117c58c83d900c2291c5698ae10d5e0f4c42c803b82b2154441a401580b61a9c00a8041007625e4481942d12c64e3c0ae80c912f640920aec97b116503264bd8903285a258c6698ccf0906211c65f80c918b250bc89580db062a2cf40398ccd2dbe005c7498c9501cf2c746a180768193240ca16896319a6333c9c78c0b12160f94064894b15b62c6c6658e1904f90326481942d271e302c1f28cbf12c6334c6678615108e242c24784a318de248c1b98b11165a11bc7cc87210d0232541c185fb12262c245808d43059e01dc470887d2bbe440c1a28ccb167a590c41c82e1090211b473b403b920650b4020938f18160054423805b190603240ae8c59038200ec0f1891d12c232fc81280e7091e520c59683730616372c41c887a81cf07844818ccf07ee2d6c485932b184e0b0c5ef89130d8e2c245808b0b161a350c69a8f15133e0ec4931874f09ce13ac07382f909850b0e3e7838319de4dec2a988bb2e69078e4818c830382333c0ae8c59019250b4020938f18160fdc30a8015108e2d6c02d8cd3093a2c8c7618b1b16322c7c5908a3d1c322b4c78a899f07624a7407181e30cfe0aa459e8ccd2dbe16842cf8835064a080420e41e398160fdc65f902503c25ab448941c19206057462c80c9285a01049c78c0b19060fdc00a8b5b00b624144858d2f10ba50dc4af817b199a32fc8128cd30b3a078426d849d085e50d427384eb032f0be4234415d8192240c641942d00824e3c60586150c8e00540ae8cd3032e34bc42e943701b6333465f902527b2190c26d8681124627447b741979206320c0ae942d06e218549c7890b007607044808197130a48fc33f863b0e32197c4e88f572db907060048ccf19a6211c48f887b2dbe251c18a8b1d298a350c3654197a85a240c641803b0012333c0ae8cd306e21854423890b1202261491f867f26b20aa42868b3d00e6021c66683150ee2531467682c282bb50b41b88615271e211c481890b123a372c4af8ccf02ba1c5c395872912b232fc99f893f2c46309c02688232726325434089530c7e065c043865d04e50576481942d271e302c1fb890b199e258465f902503c2078c3408c950706392c6dd8f888077240c30a942d0b8e55cc01d40c99206320ca168041271e005402d86a70dd21aa40648371038224746e58903285a4e3c60583f71216258465f902512be078466781e30d0232541c1815d1c95078e481942d271e302c30a863f0cbe198406080db0a66037c7858b3d0252332c6768ac9159627720e0c6e90c2a191c45987ed247e18ec38c865f1eae14243b1857b175d032602d86ad1206320c0208015019224c402d86a7120607044af8977116507064818c5900b61ab435485d90dd250b4020938f18160fdc30a801516b61a9c66781c103c646ec3408f110a3e18fc7e48ccb19da021c06080db254e2cf40398ccd1dc216841798913204a258466990ef0e0a491458d832f01c602b2179cb091aa63f9c77641e39206333ca16938f18160fdc4858c950706392c5808b0b059e3c5401c8cbf247e258406d8cd3167a127488189488383240c667942d271e302c1fb86151216171c00b863b192a0e0c33f8e4b197e057686c8b0a8193240ca16938f1816320c1fb8905121611640ae8479001231bc7568017087632541c1936b1491010602d86a71206242c0f18903194a0054a16805b0d4e242c020837308f203244bd897912c64fc465f8ceb199e334c60581c118b20f94075929106422884aef8b0b199609f6489826180c635d20e0c47912460984a1791df096244ac59e92070e1a2cb2064c041124650b423c83731206329400a884700b61a9c4858c8305e6333c0e0935d12c232fc67580c905ea302c1468c5914ce28cc26084d907920f3c1fe8fdf066e034c7f8901104f90a360f083df01d64a449258a9d1442)) (q (ReplayFast.packedGroup 6 0x14b41798c3512464554227898508aa12c445f8c330c8a03ac34d8bfa85e716747fa83d305371aac406428d920a311c3238963186e09ec67f946727da485c13ec52d102e11245fd427b8dce1d940f187cf0a8e1fc43e48c17187209ac06880a083c7242c9f689131a261b420c3cb3b188633fc2b487ab122630cc12483d1017b4dd41e5409b90fa383c3b287c50f9e1ffc9f6404180b61bac39c8015120a2c6c0208883013602f4431886d188a311c7498186817b005439c805b0dd62c6c020888301362ad45248905017a11642398485186a14bc37285cb12c617bc6258b39128e1aac43e843f058220cc41f8c44817b005439c805b0dd62c6c020888301362ad44828979188e02f461c91c9188637b40c3c963189502f63758905188e498436189632362312c89289468137191c485849b1e7a120c4b191b101e6250477982d312f223e4296852f0a4e022c9f886a50c7e03040439413299a327c6188c150fa6318a020c015017a0104004852f10ee0b4a020c0bd00b6010436385b10d86135458d86eb002a241404d818712be0574625892325ba251c4dd887d118257320c3c0410d8616c402d86c7017a026c58d86eb002a24146238187187247246218cff1bda312c48e81c11c1e24148e48c430a5a116436184d5156a3c7429981e30142205c898844904462feca3e81e11fdd078e26a8aeb14c2305c8438ea8838314b43b38759118d06be2ed8540830f2c6c02d86eb002a241406785db22b2167c3c08c4b188a186c62140cf956a3e240ec87f116762bac0b485af10fa20bc3798c448137241459d84d516362bac02d86eb0c8e00544238a7510c621b40ce847d188a311c0ae859f013605a461c40bd80b6010436385b10d862c6c5758ab50dd6191c39c8015120a46c4067884714ea21b40798b3b188a311c2cf8a45189605a461c809b01ae2fec0f080bd0e9d05a65758ab50fe23e2414d8e7a819f46c426a8647120a242c4a088f511ee23e4491891d130a3d140ae82d30a4a149c067905329ba207c3fc86a517c5033e7a28c9f18620fd47998b010f46192c6ef853319b6457c87a87f9115a22ac11a86bb0f92033c7f1827a82bb559c62540bda3622c6c5758a6114921bac3238905108e29d443680f31676311462385fb148a30e4625809b0322035c5fd83f7051a30cc5198c35017a1b143268a2109d62c2c1ad409b8a5a1354482890b0c86028432288ff01a6305c34d8a5b085a020c6218277013503ce53a8f3d01b605a2020c4d516362ad4551805b0dd61ce400a890512161abc3a58749029a07440f085ef0b5a173c0208bfb09360324004844317fe467460a891d12822db453a40c98a5e21dc2e54041956a1bac3a485ef0e96077c0e88aa30d5e0534b0e890500820324079893b0dc6135458d8ab502ba312cab3892325ba14bca3e415d8dc6135448e895f188e3b1461c852d0d3651f4322819d091903ce22c8b3b09aa2c6c177831708f60c241f58c352ace10842498c4b08a624746228767108503264828ab50e9607440208b3b0e9217bc0ef961d16360324177887907d610841958c4b12be311c7628c390a5a472434d9433188633fc069888b13563c742998dfa81931b8c0558a7500e614bc2e540ab81ae068a020c49b1e7a1b5c06c852f096a002411e94ca802b016c3538903121650b45ad80150d861b9437186dd00120bbc65f8187194a2f6c67581e31906057406c8041199e02ac5518ab50d5e3b1440e961d0e9209f40a68c9503a2077c261935d006239c448e881f184e35d467d972f18b209444898ead1a7102ae4818041199e057400a86dd197e078c641818719d6016c3538bdb194a50b437280090d86242c70c80ab148e2acc762881d192a07440188e71103e35d467d89128157032448e8903030e329400a86dd19d6016c3538bdb14a2193c06f864b0a0e175c70c8a3d008250b40ae80d9022632fc0f18c830dc60bbc37280090dce1b0c357814d01565cbc637917301e616cc2ce8601199a00c459e861b2876207c57d40f3835e2d6c2ae96b507b2273c07983df04ae3e42064c0150dba01040f1890b13090106a16815d01b2240c00a86dd197e078c641818719d6016c3538bdb194a1b8c17786e500121b0c5ad88c912be03246698041199a07046378347211e2c6c58c85ad0b9e2944523864b22e6141c0c7415d9206005436e8cbf03c6320c0c38ceb00b61a9c5ed8ca5285a1b9400486c3181605741fb90b1156a2acc5588c59148e0b3c1b882f312be03246699293142631ba179c387199d078e00a86dd1206061c675805b0d4e2f6c6528cbf0dc60bbca1686e50d862d6c4858979199e078c605896319a60bd4179841d18b10bce075929107ca0c845288913119a2ad459c41e392f2005436e8903030e33ac02d86a717b6329465f942d0dca0024371950f01b24fc42088c6f11fa23e40189091074e3254aca89630db1061e48180150dba32fc37182ef0dca1b0ca16805b0d4e242c0f18ccf030e0bcc4b18cd3066e0364347938b285e32541c18c2718b20f8c1704337920632fc6678b5b285a242c605902505ea0cdc20ec3710116309c6ba8e72866f302c667890b18b20f94489838319de35d47888d950116072c71442f596022c2c1678f150656077432442f38dba258c45941879206078c6678615002a1b7465f86e305de) (q (ReplayFast.packedGroup 6 0x1e66238c4310523bb403c85331866198c06f90a680ef19a4485849b1e7a4b1c0bb863b0c7e40dc0fa81ef1ff614bc06d8535010e002453a80730d7608d44a0897710520e7c30694c5056234ec18c8e1705a21c52020c015120a242c39c80410cda19dc03b8cf5206e30e424d938e80ef4bfc33489050a5a44b432086e3093650ccad08c3b01ce0332020c01500b62414485804125fe01dc61d80cf0a5a1a048df93730c821b8c49c8933188650cc0e08c4501ce033405982d50152311c4bc880f01aa020c216928a815324140668bfb05aa02cc37182ef0d862cec3ec80a91106258c62586ef05ea2674489824907a20f2c1f840e78a9637ea067c9050082016c00a807718762cec97f8c3902d2033c2ec86a90dde1bc4625896312be30dc62387f10bf60164622859d02022c2c0738f15105e1d440ef811a8203244c0d493ec81cf17ec5848b0b1a863c54abc85ba80b324743b394b11076210c30d8005116a111410991b10dc60c1c0dd852700b218cc05b8662819f241402d8015008201dc61c81691876033c6228767123e52c441d884310fa039c623895f12f204044508c4b1886251c3ef85a681cf2414622891f0ece30e459d89030fe2039c4a38c4b12c6372c22291b10d8606b417040e78bf61fc458e8b1f1a863c5446b94b51dd6432c42b86c700c22b82067c90500b600540208077187205a461d8b3b25fe1ce4485882d0b3e16740678c4b02c225e462380e71d2621344188b19163e28a478a8eeb1f121b0c35593c3030630d20b0c905189630e400a890b130a04040f18c430eca05843fc8797182e3ccc58082cf2ace09f6491973682c300544dd90f50eca20446c18797047208bc0398bbf0a4e1b8c068800f02ba05844a041e38fbe169c7e74101920a30dc48583d107ee1b44843898917f6040477288110d0a434c9d385e71f19033e482805b002a010403b8c3902d230ec4b1895f186e311c06781ad8352421a067c7f10b3a167c48982e11c321b1c06741a9986e242c1e883f70da226245fd81011dca06b48694169920a010402d801500ee30ec59d890b108e29d4431886d127205ec6228c470b3e16743f8811b01ce258c61b81691c32244c1e883f70da22fec7728bd71e1e179c869411b8fe22cec48586e90d521bbc3788c4b12c630dc2b889a127062fec86986d081cf311c6228c4b224a039c74940f3989644943fc8f3481531b0c31a82d5019a19847ee8bfa80ef126c97f87390d4e06dc77982d30b0a1454296852f0a4e247c48e80f3271e02a44bc809b043a0fec03b80bd16122c046c382cf02361fc42fd8579006a30540218c30806b1a9c3778035128d046e672803516e102f604d83d1017a046a03bcc9b16c2327c03b8c988153126c9c78935123a247c47c88f5036e3bcc39c890b00162614292956f03522c245808b0b161a38640f28d87059e38dc4cf81e301522d8464f919d18cd02a60008739120a1fdc13e8ce118f230540f0804322de43dc393812f0a6615b406f80c10152198c37483a5139a0864163834f08ba16f44f5427d8dde0cac4a58a1329ba521c5ff90f50d16397a0f1cc311426306a0d4c8f911ea242c48987cf0d761e6406d8377046a10ac0b0818703523ccc89441a9992e1f8460f41879b0622ac74e800e81e7126c0db8585123a23d4169852d1de6242c657908118d2323c079800b130a46742928b1b184238641fa8f3281e7126c0db8585123a32bc48f8ca905a6149c4bc8cab00ef3fe405e40418e72005402d86470dd6010451e8a511c32192c2998dfb00ee126c7fd81b705a61614296852f01e613544bc809b017a08748ae83d102373ccc61640f3921624d448e88f5093606dc779800b130a149407983d1247655ba079c8f51216244c3e78be30f321a9411a881f20ca54c479991a6817b126c241809b01e60f4420782d3122614b473a409b9ff6120c6de8791073d01de00a805b0dd60104528864b0a6637ec28385d70c9e386475e8905167601dc0c38c4b03c6311c04d84d5017a1d948e4827d187216c436387f11226046c43e8f392249046e2fd87f1128e2c7458f8d431e2a52d47c481a90236165205ec9051676037c6218cff224e244c3d583d104920ed405e8c3284fb1bac3b291c91872498455882cf1d26251c622887d1e71078e4bc8905002a016c375804114a2386403b81871896192c299827d051a1b8c0f18c431db230e440780d5182e151c9f641e3920a43d40f18239229e305a146c905186e25048d888f5124631147a28c351872125c9918c430ff2457c0f187c910fa243c8a78249182e38746898c3284fb241402d86eb002a24f40ae852f0b9626ec30486e11885057622c8905186e312c59d801500b64b7461a815d092e2c645148a47087610e435582c107a631143b393ca84f728a452383d30871061e48289630136257c623409b8c9614cc482809b2392078c3f88c388137241461b88c90c9614cc6218cff1db24fb490b827d187101de00a805b0dd60104528864b0a6637ec32780df0a0e175c70c8ebd147a241453a887710c621b46238077090a11f461b8c35013609ec0c34077920a00544368c4710c6311453a86e702f621e443b88471676016c375804114a2192c2998dfb0a0e175c3278e191d7a1ce4485828d189644945228b19163a28a45238ad31a8620d403b82c11872) (ReplayFast.packedGroup 6 0xf746ec8b230286291c58f8b2104ba1abc78a899f030605fc27341f38c7e1904371893d0a3e08dc3ab41ef8d02185478885531b2a072c2e48f0b11fa18fc32086e3127a08dc4cc41e38c2a076c3e788c91aea37f4161820319de1a047888d950396172478588fd0dfa18fc372808b1309076e3e78971007e25cc4ba802b03b602bc3418df3143225746e68b2f14620f440168665092e0da474081e30d7232fc3608c2683c7078c3f48ba283c730b43eb8cd683b71f3c4ba897312e2076c0f186990d3a395c6e6804f082e257401681ef03e61f9c6628c891956335c890833518bd07ce6498c7b191e325c890833518a107be60187e72311078e0ed803f00561f3c4ba897312e2257448d8a73146200b420c8b2f03de078c598918883df30843f48caa83c7078c66281570cde14da0f1c7e91652448460c41db8f9e25d44b986b9194a076c4ae891b14e628c4669841916621c9462c41db92ea320c4b98cbf0d7200fc01586690d321a7464a8c0b0bf607844ae8cd30dea3ffc8ce419f949e10820c3c0d30c2a09dc01e404193761d94b33807301b60dc40208527033e43d411a8fe3030e5c1c455809122be3e8c1b384fb05c9067e2938f5d13761d94b33807301b60dc43ca885b1f4a067c225863f0d4a061c0468fe305d209dca0d404193761d94b33807301b60dc40208de90f2e190c11a925917561a940c392a51fc506ee55a8ab314a2291c32781170d5d06ce1d783b1049a09440d6c0ef01e2014a0d4c10101a5060e0f0905b0e9616b42e7867907d6157a0b4cc7b0fea32220b0c139009905766498c250fea33120a2d5130762316a0a1c3271d823812020c0410c82407c29a81b2823b305c61c87f5188d04061358e8c819f3fb4b0c40bd93960fba054c4c703f5026e2ae844080f31e748dc879e80b714bc2938073014e05ec35e404191f6034c11a879a802b1d9c49290788017016c48280150082002c2968077187e1b746d088fb11ee4bfc6bc91f712f6305c4638961188e449461b854706aa312c6f78503189a2c642f7884714520324067894080ef06dc169400b802a01e40db82d30a5e126c2c2891d123e23e42938ef300ee0104005897b12f2022c04d8c6d192602f41fd88e71601002e03c8015036e0b4c29780090936161448e891f11f223d429385151e7a01dc020800b0152338464f8cc91eca25dc60a8ce507ee1fc44898b09161607946c38d531c6e040411d91fb244a1fac1cf93a119b624ac03982b1010e18dc26f8eed063232bc29982d12662197a080cc9f19ca1fc460a83f7001224144818c3100863d84753821903fe1fac9d0807301820bbc08e40a980f2005400581b70936161448f88f51de601dc020805b015225dc2928cc318da324c612849707ea3ccc5818b0114520b3c79d919d10661ab422040a9801606dc169852f0012126c2c2891d11f223d448589851eca02a458d8e19028655bc08089131caa326a0a1c23b23f653146804101aade244c79987f1185902a624d81b70b0a247448582d30a5e00244c28f650016247c47c88f50a4e14547798f3d03b602a443e948123f617dcab787f71e662c245808d870f460404039823d096a227c0438e8b0a6645bc5cb8c1082033d9429780090a4e3cf415487eb0cfe08643c990a50f8a09242998db91fd63012054c9470dd237bc0058f3b1e7a126c77982d318d241fc63684ab0a5e48fc3068719276501e603b8041002a241461c8c3f0dba02a45fd8079236225846258101128225dc491897b188e449461a8c370fe23cec1fb85a68203241400a8041187e1b7403c91b1188a258462580a917f630e459d807714ea21b40bd8c47224a1fc4080897b1105046e5148a4715a60bcc41a410180b60fdc4898b091602350c1678f21056a12b433d4079920a02a461c8077127624140208c3f12c2312c5fd86dd002a016c4bd8977186e311c1fb87f112262c0c5808a29059e03cc96e8c3500f2559a079c52f0b961d7c297807100de3514073c6452606034a067c905008230fc4b08c4b00b64b740ae8c3500f31ab403c40a9920a010461f8c3900ee005402d890b14d202a447d88f701a6185497f897b019e24ec4bb8c470fe2016c4828041187e258462586ff186e1b7400a815d0a5e172c7cf879d0f2e17bc593822f01e6140c1aa8c16819f25ec34b86dd187246c44a0896112ee449453a8c4b188e0c8406b81f31e62037c3228143188605149b387bb0f1e0a8c85240a9920a010461f86970dba01dc00a805b09ae18ec3c780cf2362250449180a8819f24140208c3f0dba005434b863b09ae1e3c2978ae301ae01cc3c3807700b64b7418493cb01533d9c48284d712c203cc62586dd0d2e1f3c50d8b1b1d7a3864489897b27da1a1c3ff897728cd01e622c84851dfe10ea03bc0150cd2241403b8c390ce24bfc0208c3f0cfa2fec61d8911015225dc03c40a9920a010461f80150dba2584625863b09ae1e3c297817700b623e48aa9375128225ec7b38c3308b2057473786ad227a376203cc0150cd2241403b8c390ce24bfc0208c3f0dba18ec297867d17f618fc06b807305de25846258177019a07f426b87930f0e30ec59d890d1222016c4858901000a248c62280f31ece16842ce8a1b0aba2c6c58c8a3d1d7a28a403c80a91866434c13b8f0905a2506a054c4a31c3a110412482c12835)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25cc4b8823b04c207b40ae8109194509860098c7d183a042412ec7f518f508f63e7895d005a25c4009840d023a13f4735423b80261f3c2068c1918a61fd40848c5083db1f3c4b9895d005a28241e88971002600ec24e81ed0ace1fd4b058c210eca052c6b38e13043e340c70e856f0492037c101c62320a235da0f6c97312e200ec101810903da307a101c971002645ac27e8c8e83db25c400983550f9e2574016849d14120f444b9803b0212462c6b38b4b043e326464889491c3a2c84128899f0dbe392427284650cf5042644b859680771f3c005803b294a25c44b981090d7232fc62081ed1b9a309c6fa86990fba257448d8ccb005a25d41e88b2f2592080c0898b9f046a329430a80fa846b127435c8b5b0dea2cac2b78ec316362c6459080ef01e209341288a51148e267c5e991a10dbe13ac272864b0056074422c84650e864234659867b0d5e33340a692f10dc602ac40c420392e207b43e78dcd0d3225d4597895d005a042435c8c270fba332c48d8c4112e632fc5ad804d18160f0421182a719662f6ca9982c50cde00ac49184dd1bde2c7c5908f15133e15ca0f6c7cf12e6042465f86b9015e54cc0af8c950fb617ec6658e270202302c027824518b225d40edccbf19061c940f0802d2496028c5ed415f92e61a647df95fb12ba316460589750e4a00b2084c97312e2241c6238c3f0fce1fa461c8c170d323efcafd80af12ba25d46198bfb2a6600b48908c3680771f3c00581db19a20424656803b19ce028c4af8cbb19c60e0c67790311aea1f9c4b1815f04ca31840258961032f002c6568c1301d6322c1ee8cc70f5e2edc0f0929124962a742e789e1148614ac9a1404b81b2105434d804b2b0e487c0a3415f99161b0c37286dd0012331c03a81e318c242c4609403b83b6002c0848cad19a22dac3e781971916057c6178d750fae1fbc6718cd9193a04c40c0800903da1b0c36986e70dc61b7465d82ef198e1ebc01d820318ee467458c8b1f1642291c78a899f22e608d460980d90d360e94320823101a508d651581828407002c65d80091246080c0a692a70d5e034c5238b1916562794630848f1ede2c3c86742039dc25cbc069896d010d00ee084800b03b607b436e87af032e331c37182ef02be35d467186e71a5e1b4c65d86c319a230bc3f78c9d030200243e787d719b204c46458cad0ef62dac31c89991e5e1cec66f859d126600ec63b8b2d2e5e123c0a68ff713c900ee8ce8b19148e2b4c8b986af07a600ec1ec41ed8016076c0af8d7519c6334461787ef193a060400487d719b2065c6458109195a2dac3e781ed040625fc4bb89411de632ec66387af11ee247c63b8a132b0e04ac66f8b19163a2c8460986cf148e27bc4cf9173145619ea101c13110ea34bc06d83a50482396c3b887c7109606d42be87c883db1f3c0ed8cd1185e1fbc64e87d719b204c46ba8ce303da21d469780db074a190c72d88fb11ee212c3e341ed92fe25dc4a08ef31976331c47b8c772b0e190c0958c1301820fcc14741818dca21cc294957a82bf002c0ed8197021207b422c8479001231dc2d586e50406057c4bb83830a52564a0afc00b1826322c24b8cad16d6331c3d78bb703c227943678b1b16322c7c5288a291e2a192c21d874b0a0e1aac0c0815e8407080c47f82628407036464584970dca32b457a812b0c86331c3d7852313ca3fec58d8b1925ee2944514822d0c9e045e08b843a83db002c0ed8197191604246568cd10f9e07b410180d9082a078ca1d8d11074e327447e88ff1ff625dc11b87d50dc63364aa7884b0a121f12101c00b195a1f3c60981ff193a1f5466c807518c244844bb8cc683ff002c0ff8693198e4484630837107fa4a1c1d086e301b618dc697957b00e507fe0ff8977198e4484630837107fa4a1c37181b5128107fe43a8d2f0dc6036c31f80d3045a2d620f6c1db1916250c3e78ce3070633bc03a811918c23ef40f18c1322422fdc6638a3d0dba1a4c58d8941255a145c66f8cbb10d20a920f1c0d908d5065e0ed800b021232b43e78483032e07fc65d81e312f2247c4bd8ce319de35d403a876d03da018c6308c13176e20ec07584b883ff120c0ed897f12f2338c1308cee83c7076c35381e31aea07be4bc8ce283c7076c0cb8483128632b43e781ed182625e44bd8cef03d22edc03a862501d631820cbc9790705042600581db19a2078c671895f26ba07bc64e87ef0faa30bc0848cd883170f7424b81e114262c6c5908a3d133e13ac2738fe50ca21082084d38b009e002c6098c9d12be18545b583850f9e25dc4bc8cc703f640d464581e1021231847de83dd16462c6c58f8b21147a3c544cf929d075e1d2c68a85b709d6139c18f818b084219440cb4109a6964d1c03a810907fa0d7c72e41ef83b6002c0f18ce312be4d7466887cf0d0207bc61787d719b23c442a98d95039622ac2e492550ad601344bc8599085507be0058ce30f9e07bc66c897700161854663817f03f7331c37486ef1b823a4465d417f8016338c30a868103e6036c697938b182625e464581e116d605fc8dd80171de6560428f800900e631dc47c891f1242021c1778363046e0c64927928719be32ec0fe82c107a2268c44885a10b3e167422f85d082ff002c9c58c1319c625e464581e112be18545b586c30da61b8c49e8cbb05de08dca628c611f7a) (ReplayFast.packedGroup 6 0x1f3c37182330da632ec36187690eca336405891310f3e327431987db19c625e44af8ce70dde483458d8a511db232b49d380df020e187a058c76519b21da447e80d3198e1e3411c8307185e11543f187dd0162327467186410d021a6c4bc8669195a1ebc6098c8b01e706ec7644089801600040208c4900761f3c04489231282116496e847302de14bc0648c8b19761e5c3cf85ef11f61da43b582190c8618ec06080cd0cd21d7c6098cc707d207841c58a371e2a1d3c3548750811300ec3e78af70016000463b8041189200ec66f80891282046447d876519b203cc65d80a30d7e5244673814d252a2244297960f090a322a079c00b000200ec08c876519b21da43b580a711f6337c044894118ee01045b587cf0b42167c08e86430f3e18ec06682d511c6088c189866918260324079896312f213c411f85ef198e339c4ea8f2718c20d5c0eb832e823b002c000803b02321d9466c8cdf0112250422c852d0a5e327424287db1916338c4af897719ce01ac66341198016000466f80891282116463b804118922dac01d87cf1c0e1e643cb8c9d0a5e131424288e3062605ec0c98c8b23d232ec08c8cc712c22a1c4bb8ce7195a338c0f484970dfe2914b078b190d5609ea08cc59d0b3e16840058001191600ec2938c77008231245b5806b19ce257c67187f5185e08bc069945318c233c4248805b087228a452f84e521fe15c202dc2c70596016a035c00b000231dc5b5849714261bbc03540898016000463b804118922dac490891d023232ec673897912ee322c6638dc1092e116c509806b963228a452385ff28a90106005800116d600ec3bc87cf070a126c79e81b700ee24242fc85851de614b465d88f5123e31dc64e92250d76337c617817b0b3a1f8c203811919b20b1c4bc8977191601041a7845d25123182000c03b0f9e000424d81b700ee1614297852711ea23e400486bb17c624641bb400180761f3c08e80010d3235e4896802192720352000c03b023a25d4b8b80af12e625c40a5895d005a0004015806b10c6087c0a48f3b21022c6c5908a3d133e585c010866927ae4694335826480431f3c4b9895d005a0004015803b023a25d4b8b814b12e201ac431821f1e762c844cf9617163e3c5458c8a291636294451e80af0292420402781ed0042102c3d287651d2a5ba4b92406b800200ac3e78973007604744ba895d005a052cb8b80af12e201ac47a88f7123e248449987990f2e087c8408239045e14bc293894700e62c6c58c8b1f1642034451e8a5114523c544cf863f2c2e19a448c81ed00422ecc3d2406b800200ac4b9803b023a25d44ae802d02965c5c0578971000a42048ce8b1b16322c7c5908a3d14a228a478a899f2c2e01ac8d282650cd607b2035d71727ae19a401087a50eca341445c40218fb6377c65540018f9e25cc01d811d12ea2574016814b2e2e013c057897112460014840828d043e00044a388a508160de49eb8b1b163e5c949a08669146a294475e8f1528ce09a43d280d3251a1da4035823b12824b742978643018206f41f48c091806008491a8c0680d70de44918a7510f224ec23b8165256500064b887cf00760a3410f895d12e604740578923000a42043968975005a052cb8b804f0002097448d8b1b16322c7451e8ad31a86099413e816d011223ec47f80d30c3206a41178561117a1e6c3cc852f108e24ec30982790bda20d4a8682c100d502264918391011229d449c8da88113248c1c8828f050218ec044879e85031d9447e89230a5e1e3496e89410dc60a841408a8909a10a861998d22851f1e5c480852722a90a363b388630f2e2c9c29380d30651001630b86d3029227e435f8005088e46c2000c7cf12e600ec08e897512ba00b4b8b80af2102097458d8001147a0992000c7cf007604744ae802d12e625d4057908104ba2c844cf8b1f1e2a2c6cb8b8f970296000413e425d924625d4057897124be547c3b281a910c65cdc3cb400180765c5c33489db000229444b887cf12e602bc4ba82612102248c016825d0ae61d9c43180210f2e41f4314973684fb30cc1508c3a84bb25cc057908112ea00b44b8825d04c109966048ca318ae03ac9ff4261a2722f2a12ec03b12ea25c4a8f8b1d1a8625cc33497172d36087c4ed800114a2002c39f85730b3e1674601802117fa45fc7628d4d093a15c43a241eda10200b401590c5234a451c8108b1703da585c9e3906f0d56498211dc6e30c665a1a0f6cc47290a2f2a0b4cb650e9d052e4ba9717015e1f3c4b98971180232046448c7d052e31ec33c87db190a052c0aec95d0059052e6449717180225347cb8c4f01d63a7c54e8a5114862c6c1d989470492467a08ec9750f9e25cc4b8803b03da01342cb960b02ba04743b2814b043e05240b4823b1be6246c4ae8d9d005a420438189470c522c844cf827d047b00ac24b9183240508ee4b8814b043e1d944b9804d0b2e489c211818704761a0c6ce870304ee0ee41df85270c6e36cc80d80bf005600b40a6960e84771d944ae8d0d005a149c9ba94531b6624c4499802b0f3218fc10c80c11e76116c398416982d230720f6c7cf12e625c401d840d002628244ae83d1005a07b432381392c1605743b2814b0dea367410f951f04922c746a184351d86097460e41398d3a25c429685970272191432086e32866034a0f6c03b047a)) (q (ReplayFast.packedGroup 6 0xd54753849108b2138c091843b0d5a3a7a006c00b18c230bc30a8cad0c2e32ec06981fd16d60004334862b24e20e941d18c8b08b20f442158f9109221a5c34d8a3b147e29043d78c9d14520794510843b001a470c2ae423f80e22404069822317ce059c30a86170c32002c01d8cd1042e42940c0825d10d208fc174862b0e3509760c086e512823bcc2e5848323b2181c30d8984847f1b9432280d919c61f2429987c710fa0b040388cad10d2170c66f82e90c46166c6b6847912c2013456a94c5198e2edc716422382ce240430a861901a608b410282310f8e1f2485286e30446191406c80db073a013403991370b86166a111c5670a66034c11886e30016185465686690d36160c3498c13198e1ebc3258a95153229445608d43163657b40f6c87d01a608c4005822d185e086430a8cad03fa00ec6688b6b0002211c3c1851b0a0a29ac21b80e502da21cc4348ce319be4c1c67389631f72322a0b6c87d0dc6185430b800900e6212c2c688af0c49059e00589010c2a32b430b8cbb0c32034c01d8cd100021454318862d2602059c10c82050f8e429443e852900125604425884710f61e0c4578abf19ce0b3c6f741678c62002c30b8cbb01a607f430a803b19a22dac93883a50e360e8c6458459001231dc1e885ab0b8e14a40c38e8d03523184124820d185e12447c89461147628fc66f8a2913de16842ae843a80830f6c0058c9d195a331c3d78f1b1656173c58d8a3d14a201020b1ccc719c632b46738c13176e03ac74f8b6f14a231dc58d93c3260e45ea09fccbb18c232b4673897927e2304c5db80eb09a62aec312848f1fe607a209ec00b18c2339c6458fbd17ee28f458d8b230a2e1ba435b8cba823b1b8c49e86f880d7318467389411de6120c8298c8b1f7a2c6c1ed8a3d14a21c1c020d1c3036500ee24d81b70b09000600587cf00760004020806b14ea21e4431886d0dce338c044893b126204740b38cd902c614b43ca8c9d0fea30bc0b6805584d6006437381011bd61f1c30a945305d60154461808d2dd24c9c15b804f027a04fc81340558c2a258c45d836b297a1a1402a416d8016000401d806b10da338c0b1852d193a1fd46178a750dce022408e816719b224c43e7837f020218546ac41638016000401d806b10da338c53a86e7011204740b38cd9126224ec02087cf0f3608bc1048205040e05b4968845502c656b4b6c416d801600ec035886310da000453a86e701121f3c3cd816d19ce07a4671811d045e30bc3fa8c9d237e32b40fe89311276337c0bd8879108e01046248b6b18ee499465d85a10b3e16746f780b1163225ec56988351fea0b243bf867b03e21a6c0d2902682db002c000811d007608bc6178207040a082410c806b10da338c53a86e70112059c66c89311276218c66f817b108e01046248b6b0f9e028c4b18cbb19161f1c3e4835510fa255c6b8844f034a31dc22d8ee30cf63fd41638ad113d9059e3ed87dd193a35ac617411d80d624ec01d8a750dce0224005800110da338c431887900821f3c0698167014625844b18cbb023a31dc0b682e7146645546308dfb0a4e05dc86386430506035c0de8cd90fb632748df8196837b2ab4879411d801600040b38963191601ac498803b14ea1b9c044886d19c6218c66f804118921f3c22d811d10fa233c43f8cd90f8e09240dd8c6109222c920ddc0d31dba49fca29411d801600040208c4902ce258c645845b007601ac4318cdf014632ec2ce859f01a624c453a86e7011221b4671817b108e2dac3e7811d092212542498c610ae219ec7fa82c712022b6418193750432365a08ec00b00020104624816712c6322c22d803b00d6218c66f8847023a20d491b8438823b002c000803b00d6218c66f8167014632ec2ce8963191629d40a5804118922dac16382cb023a1574ae241678016000401d806b14ea218c0a580d3126221b46718cdf0dce01046248b6b19ce07a40b38c8b037631dc22d84972c1e3cec0a68b190d7e28a45698cbb08723fd42ce82cb0ab906ee0058001007601ac4368ce3130a368464e87f5185e1f6c66c80411892322c3e784d718260fa4027886319ce07a44988a750dce02247b78c611f7a109c70e82490be24dfa0b3c00b007601ac431886d03d2034c498893b0002338c66f8a750dce211c0208c4912f6331c0fd8e9316362c6458f8a3d15a63c5441a82c102ce31dc0b691df089a1154630848f09ee12cc8aa80ab1bf6304c2aa93ba82db034c0c892f902c9059e0058001007601ac4318cdf108e20d453a814b126221b467186e7085e3fd408e85b10b3a16b465d85d30e91052e66f86e70a0216840b38cba823b00ec0358a7502f6002c0008b6b07de218c66f82cb059210bc06989310dce21e402d843d24ca190c65d80c101ae19ec2ae80ad0233038460940b19916338c66f8b6b19ce07a479d960f163215745698ff4811323ec3b4876b0f1234da035c00100761f3c005808902321d9466c806b19c61f6c3ee8c9d01aa30ba035c00b000200ec08c876719be02c463b80890dba331c3698cbb008201ac6244119801600040588c7701121b7466386d3197624cc3718041189200ec3e78e070f323274aca823919be30bc3fa8ce300d725e44af8c8b19ce116c03540b18f9e00ec04486e30466034c0058001126624f437380412d7a337c14786dd198e) (ReplayFast.packedGroup 6 0x340b194a512f61ebc656897919c61d945b581650f2e5aec4238a7510ee218c45f817b01ae337c2388bb718ee49944b18cbb19ce16842cf81e9148a189408d8b1882cb1d94293863128a5058ea528765189231840b281630a5a14bc29386310c724294262940501a1058e4bd87af12f21e5cb5d8a750dc6035c0b1416598c252944bd87af12f21d94624816501a607c4b5d879b0dc608bc10286451b3a1a6c0b1c96302c507c6656897b198e25e4671852d0a5e18b464e81a9090a46c44a08c2f19be211c7b5811682cb3184a528765189224040f88165041e082471590a483e3149c687879682cb1d944809155017631dc10d86430a5e121410d8165128229d40f881a2843725ec663897919c61b0c3738a752392258c64e8ce70bf607962518f1a82cb25ec3d78cad18262edc1eb8e9f153a290c8c6811792c6339a006c00b001a23ec47e87710ede1db40438117195a0594a1781670069059608b800b001a1db466f87710ede021c47e88fb00763344645812301f205940b5cc2f01e61b948be816b1de631da079cc13195a021c00483a504822dcc583897f0d861b7465d8cc70f5e2edc079416b91f61b94321863f0a521a944bb896119c6339c24b900a82cb00ec00680f90016045c65687710ede021c47d946900ea4d2c9a382370012123c06f84d90dc6401c321863f197614a433486a5027f2aec09bc96119cd03e63b7877111fa0ffc07c931f0ad5048e0058c8b195a1db466f87710ede021c47e88fb007631840918af50f5e04dc63b847924ae1c6ca1d83d1185e09047978b73219e115458a8941091e05340b24137801623ec57a87af18c232b43b68cdf0ee21dbc04388fd0076124409b814d027e3da41d2943b07a230bc5b9894112fe05963618cbb0b42167c357821b036504fe0058c61092223ec57a87af198e32b401d8cd116d6000422c8009087616ac3728a4914962934514812b2b0e29446a18a231e2a2c643258c9d1a12339c051895f1976338c8b9884905fd04de248800b11f62bd43d78cad0eda337c3b8876f010e23f401d8b6b017e037c09b845900121b94803812b1976193c54a8a5114522aa4229413781be002c3b68cdf0ee21dbc04388fd11f633445b58f69074a50ec1e88137185e0904734863f236a40ac1778a3b0d8632ec52385a10b3a157435741238016322c3b687710ede021c47e88fb027e02fc08781c902d6048c63b413f8016322c3b8876f010e23ec0918c7708f2059438d8f69085608dc371807322fa2502091c00b182631846568e6d148228840b387af176e3a7a08bc00d0ee21dbc043876d11fa23ec01d800b150e331c01a8c8b0246190c31f86850d02304c29889d103c201bc4a08ef308b231dc09f8c6109220f742738a6114be28f451481171cd104fe3b7877111fa23ec08380bf027e05d40518e2f1f9a2612091c7710ede021c54388fd11f61b9436986e70dc600247b483a5060e08dc091842b020e02fc09f8175165a12f453383bb0ab63f044c2413f8ee21dbc08388fd11f607140e383cf0f82199a091c76f0ee223ec95f827f2222374201ac00b198e337c01d8cd116d6120c4bc9271285e36f4671840f04823cbc5b98071160e25fc4b186c309e632ec6738b2d006a07a40fd8c771632291c56983d31ad90036005800d11fe0dcc7fd817102460e341ca813f195a29ec54382370dc6560403181e4827f00340b8812306ea00ec111813f2b02018c5b9413f844625e400688ff06e205c40b3864702460e541c68ffb00161b9c3718d63060e0c5409890671086258c299850919ce07a409f42238c8e002c00688ff06e205c40b387af02460e541c68c611ff614041b98c77191612440f286d30dc632ec1838315046e210c617813120ce337c1ed8cf50a66167c3258eaf03650796004803b0c86560428490910f8a01cc425858d143e26120b3c00b02cd05c61b88ffb11fe002c37285230c8618ec20d8aad01b2156460986a503ca32b2091c00d06e23fec47f800b02461f1c3e4887d0a6614242a68559195a059c09fc00b195a32741b88c6111fe331c3d7954f19ea192c3618a51156a04fc64589791d8a338a09fc64b14a22ad4b2d8ec519ce257c67141238012002c006837118c20dcc63b8ffb11fe00ec0008249027e0e9c1e88123195a05c42ac8a7b150e21f420d840f082a331c28f8c8b193a47347c88633147e56044258d43108e39f46714123801a0dc447f800b0246059e36e94e112c225ec09e8c12824709240b38c8b0822103c09141678c8e1ebc66383d106e231841b98c771ff63e445208a3d14422c6c6848ce7014632ec9488c130062105467a8ebb20cd04fe005800d06e231841b98c771ff600ec06080d91826059c6568223198e04fc75a8c8a84470dc447f86dd03cb25844bd813c82cf23fc2ac841b0a3e18dc8e6413f81b601cc006838f01b23fec47f800b0246018c1b09581057e18e414e412398260dc4630837318ee30bc0988a7b03ea32b43d7896320f6339a006c00b1202034c30b86150446003400483a516b244dc039830b042e09ac13b889f12c625ec09f400d8446059c00589010c2a32b430b8cbb01a600ec66880010b561b9411f824904d6083413b8c2f059a318463b800d0c8a036460980eb07c20ecc51d8a3f148228f451481e5144229849488cc712ee25ec6718c8b113e))) (q (q (ReplayFast.packedGroup 6 0x38fc7898c508157185430b88fb00aa00344b989710002257448d802d0dda25d41e881150156046c01f841900564314829910f16362c8451e899f24621a340af941f189d057e8c683af166630046038bf90492094492683550f8e117443e861d0a05052e65992b718b1046e08a891b07a225d44b9895d0dda00b430a86170c3223ec4b887a12a66108c009811b196631646418c2718824b2465f8143046a09242b390a4823725c4009802d01a6241c61b8e6f182e252c8058355164231144cf821109ca191422c8d16822b25d44ae802d0c2a034c4b98e27020229cca99815f120e30fc07ac27d186d02ae006891b07a225d44b9895d0dda00b430a80d311f601544b88001015603d401e8249041a210c10f951f16362c7451e8d43022a00fc86296fd124e0ebc21a411593b2387470295f51cdd03d6316894108b2246c1e8897512ba00b430a861701a623fc47d89710a52002403292dd048e17cc01590c517ce2c6c58c8a3d145202ec21c82c1108502ae31686310a2a25d44b9895d0dda00b430a861901a623fc47d8971108e2ebc2e3893b01ea00ac8298b1b163a02ac5618a3d1a8648f498083a50d1a396c10c87c70f0621f4a0a40abacf602aa07ac33d05c60c2c43d40ab81a623fc5f389751236108c4b886152a661d7449d884707a225cc4ae86ed005a23ec01590c520a62c6c58c8b1d147a28a46a180bb167a06840f380ab029a11041608217108a092443e83af2be2583c62740bb93b203d43114055801a25c43b2803b000a015429685270176045447f80d30c2a18a401e81a904ea08344ae891b0492081429f802d12ea0f443cc821f0be624ec59090dd09a2267c70e91e1005504563b280550a5a149c05d852f001a240408a869d02365324262411b8a5a5c5c028869d083e149c3b289730dce1b8c31c8939046602dc8328b9b1036023ca1f41158eca01542968527017600ec00681150dce1b8c3198a7512361e644ba82390845045600689750eca01542968527017600ec0068115015e108c6f9411580761d9402a852d0a4e02ec0069737120200144b990a50492083c08d886312e2045208dc52f098a01b4002803b12e23f1c08ac95d005a42042c04055801a001401d876512e625c400087972d761e6c4238a7510c61b8c10f925b00aa04548ca89010c86407c0b180d70cd237ec299897512ba00b4840894716362c7451e8a511a86099432584511cfa323a08ac76501a618641178205214a2dfc27e805b92ea108a02ac03b12e625c42068055030e21441be405592ea10343b296bb0dc600ec4b8919528a65c6c0278dfb218e06ec2ab840b04e23602006c00b001a529462487650236322c02a87972d761e6c53a886310da1b8c10c805b022a514c321901f1ede2ab495280c101ae31dc60986a508b60fa44b08ce7092e1cd208ac05b00160034a52876500aa1e5c4368ce310c6337cb5d86e310ee29d43cd811b1916312447f80d30c2e18540c3822f04ee081c65d8cad1eaa30bc43e91db022a191434d842d0a15016e005800d294a1d9402a879710da338c4318cdf2d761b8c43b8a75108e1e6c08d8c8b189200046308cf100b623fc06986190c2e18541178205040e32ec6568c2f0f8e429443e81150c8a1a6c3498c13198e4a4474c81479a862a6208ac17b00162dac00080c1117e238c06b8455182631dc2548ee3044219ea02dc00d001652943b280552d761b8c3cb8a7502362404321901f02c6035c55692a518261a94656896102790156005811b19160034a52876518920004296852f0a4e02ec630805b0c7218c426289012e6e01b40ce80d118ee46c44a0820f0412116c423886d00aa1f1c6718c2f10fa0d545c38d991d3102ee0c3945280b7002c00694a50a5e1d942968c9d0236322c624800118c233c402d88ff01a6185c30a803d035232ec6568249041a081461791850f32338c4238dc306aa339c18092dd0f0a258451f8b51198d016e0058c61028e0034a52852d193a149c08d8c8b0eca312400089012e6e18fc63b849100b6083c10487c72b5a1f2485291850f3221f4806868519c6211c6638c131cfa36648c0405b8016318408d8c8b001a5294b9b8c770922312422d8765120233c429784c500da149c5b580bb0d7e32ec08a911b0f32337c0a588470b3a016c21c8a49149628f456b8f9106ba20d208ac00b18c2046c6458c7709220034624845b19e252942978765098a01b4293852d16d608643ca8fc719be052c2ce805b087229245148a35147a297c1c5968b1f22139c08a824918261a14852414780160034a52852d193a149c28a811b19161d9462480010dce1b8c36e862d0c6629d466389012e6e514c3cc823318ee318411c80b7092230bc212906500a2051c2998c13206a4604929916e8237002c00694a50eca25e44bd8ce3198e046c30a8a9f05d632742fd92a528a645546308c7702c614bc24281650da61b9c37186390c6629d43cc823312c608e418680b700a2198469881f12dd6430a0f8c42909fd0596005897919c600048d8894119be211c4b190f919cd058e3cb96bb0f3629d437182091a6d046e005800d294a1d940b1811b0a4e07c4a29411b8236002c0068163294a25ec4bc87650f2e5aec3cd929710c61b8c65d8cdf0c8619142d0859f01a6061c4b181fd040a1a6c7aa8e5910fa0c6c3bf411b8016) (ReplayFast.packedGroup 6 0x185c0af403d805a420401e40558e161cf4069403d80a225d43c5803f005640a402a905316362c7451e8d430d1a00f443e8b7710761b8c42f403d80ca000401e88d7181217ec60140fb8c2a1c2c4809391239903d648b800c80ab019410f8001007a302c6048b33180258048c48c0717f2300c6028c0f0cd617ec73e86eb215a0d542ce859f110a2bcc0b486c7133e07643108420807b00f46628cab02ae322464d866b2c6900f601e8c8f1922325460f8c7b19264a440a38fb8807b000401e80551946328463e8c211e261aa40dd4065822a315a02ac67301d601546408c7f1cfa051c04940559cda28fc6a18e7d1d32309201ecc59194a32fc2fd81da805322c4422400d801a25cc02a802900ca00f402d80908177311c48386b8816b07dc4ec814b25224792048d53306de27644ae8975005a03d448387251815016e057805b1be500f6006897300aa01941b78029007a25c434e841f141225741e8802d012203ec05d81010dca1b4c37181f70dde02d44808e1304ce156429889ab0fa2083ca318202820303ec34e925b0c7e250409986630ab2033429893c506fe3e7a05dc0fb0d3a24e492d863f175e04cc2ac8662812300344b9841f0d3a25740168a0907a2389c02a806506de00a401e80012a661bd405a8901012202ec080893929922cf2080c001001a01540148065007a107c4ae8a0907a225cc4b8802d06de54cc37a80b51202389c0488187017620b40fb872d0026002c41d94b1108621f48b3800f088a17cc3e4894116362c6458e8b210a661b0c3718a51148e350c4cf86af05de51c432a9727029a00ac86284cb01be0a442d99173039e0fe40e88adf2652215c469890709d630da05dce270f962574016897306de54cc37a8971083e28241e8801313b2087cb66951f0a662c6c58e8b21147a29446a1899f0c9619acb8a854d22aa00ac05d96e92dce5c9c423968d01ee241c22c8c83249a309a07bc94106321b8a05ac02d1c4e1a744ec897111fa1dc43b7876d019a090c0a4951f0c7e2c6c58c86c30dc624f449c8a3d148e02d401582a103ee1abc0a696ef01ee02fa05ad0a701be02fc0a686af03ed0196006829f001a00fc0158975005200f402a897312e20004080804d00ca1a64332813112ba057c48093c5005a4314840810f0ede1db4a8f85bf010e2c6c58f85330c8218fc5618a3d14a23c5428a86c3127a1a341d2821920020274918814b0cde57a43c1409d994a22a463e4065820200f402a800d0342240453d803d001a015408081a112023fec014837520ca142401f802b12ea25cc4b8800102be019444686430cd2036c1c9894110322574423821f005a42047da9021022a06a41364065807a003402a810103422404032838f0c6a246a032c6e500121b0c0068973007a057c02a8101034224047fd802906ea4194284803f005625d44b8800100161904334895d123224e40169081074e01948108537016a0274aca884918e106ee1aa89a082af055c655409d805625c48108eab022a02742fd8ddb1cf906a658d8b1d147a350c73e868c83431dc43b7856b010e2d34372853112321902087c08f021e024447e87710ede1db404380bf02ea1b9c2c64091812224048b395ac82bf00fc36981490d6e061c3b69043179d0406006803f007a02bcb8781010342057c36981490d6e1db45e7415f801a105c4b8970f009e25d40d080912682173401f802912ba43140168a730cd202bc015803d00aa25cc000800b2102057c8299021016a21f445887bf16362c6458f8901158628f45148a4715a63c547fd868d0e7e5a6c28080ab22e621246b68abb004a0bca0d0c00d12ba00b4b87804f14e619a420b80af12ea00fc014803d00aa25cc4b88001030e42040af9053016a360458d87bf0f862b0c4808ffb0836145429186370c660024ac083a7108e542a0c3c6d30c15057e862802d0cd200ac005908120a6408405a8b1b16322c7c51e8a511452291c5698f150d1a1cfc8b980ab1576192c14885330bae141c3e2876d043e5a6c1798d6c8157301463e8e63191d00a601e8055001a25c42068975015600fc385970f26964d1c027895d0d620d0401440ab807a0034b948975081a01544b9897106de057c02680ab054e1a0c4ae83c1005a058c48386b91906302c61392c9192a32cc36490e915e200ac26e8f8682c731046238c3717f6305c61c8c3d0dde3c4a055c00d00aa103401e972902be25cc1b7897512e20004a9980ab1882311c61b908b17f6305c789835518721a644ae83c1005a30f4874802b1ede1db410f95f31899057e122930f009d02ae4b9836f120e1ae44ba8c83081a302c4b88c2701021a6464a86c9142a29947b0838915f102064ba86b92592309c206804d2a6625cc1b78c0b0cde320c4b8800112ba0f040169081196643a401584dd0a06251c2f785fb163632545288080807b0154006897312e223ec0698615007a10344ba873d10a209dc67c95330f8e56b4299895d10fa00b4376894716362c84528899f0c96195406f8fb1091e557c1b7866f24062fea01ec00d12ea185400680ab0d3200f412481a90d3a185c02a89732052057c1e1890712ba2f6c62c8c831d8600b20afc615001a02ac34c80d3007a081431588ff236d046e8148cc519265d1c6048c81184a010c685409d80ae0274644411598b2313c62f8bfd1832)) (q (ReplayFast.packedGroup 6 0x18dc5f989011ff60dc455680408067002c01d8cd1005200cc1b8942f1a8e24046458cdf0ee21dbc0b58033001632b401480110cd20034405934b268e1a9424780df09b21b7435f813f197500ce0058cad005200440068033101601060b386a4806700ec0148011001a00cc01ec6a512ee20aa019c00b195a00a46098c61002219a4006858b0d26190c94b8cc70d861b8c079893d197642c41b990cf074213cc645402980221a5c005869d0d0a1ebc34d8669001a00ec0148033007a120c0318940807b003400580110cd21a74342869b0d2e1ebc01d80290066201406c8985007a010447f83731ff605c432185090012560403480f110f501061318900807b00ec00886850d3a03e40914033993a32b4617882b12be25e490d88e900d6122423c83ff06e23e9408f8240805300ec06c800b0d861b94371800901e230bc415895f12f2339c645802918c20dc440f4029893a0102008c00d0016004401d802901b246d465d805518c200f457192c70c82331c37286e3001247cc04e88fd006603c4617882b12be25e44728ce719161f341ed8249028503c620a9388813b00a401e92c70dca00240068011007601549f889010d3e048a01ec00d002200ec0148055001603648da8cbb000223ec47f80d30c3218541319301195a30bc3718645013a200c2bf852919c60024039958126420e942c688471916396c1038845157221f401e409d985e32b464e8baf1056257c4bb908119ea01aa02ac0d901f20ffc1b8881f285e2404004848b04c61b94322852900a220ac4bb8f8080530044006800b005232b430a806f0cc601541b89355120101560068011001600a4656861500de00ec02a91cc80df1ed48554055801a00ec008800b005232b402a86dd0c2a042c7888d951016072c8368e2917262404215876d0069015602a86150c7e18ec4a085c723e6399c145871280ab185400486e5002e18fc8e68393257500a60058011182600343238029176e07d44bd880b19160154630842b00de31dc8018e6d197628f458d800b002225dc671897b12c21334673406f8dba00ec1b984791de60e7c0b383a11e5e2dcc30b80db165a18bc7294055801600440068647005207d44058c2f176e1b744bd8c8b12ee338c000837100aa03ec7798cbb12c2211c6738c4d10fa07a43b68fd8805300a43238011001a002c037837308f203c494f80fb1976027490d810119ce189455d81e9091e1db44788e4482031304b918a32813b11e41b986470d861b9437186dd198e1ebc0498a95148e1abc0a68455013a5cba078c06f08f20dcc323800b0022304c63080f10d861b9436986e30dba32ec66387af25222a5452386af029a3b84b9780d318e503c6005801118c201bc23c83730052191c609803b19a20034779921b108e338c078896312f6018c6738cc70f5e30bc74f83e1153a29445218b1b1a964c1c2478cdf165a34ac23788691e5e22fc8c340f18016318460980f119ce3ef409e8abb0c2e32ea078c00b1826322c1ee8ce30c8e000405189611976331c3d7929103c22a5454e924b1582278452185cf0bf604b429583b3032e0a1c535851b0f0501be323800b0022304c63b9003197601bc63080f1191658d43d786ff026d03ce0058c6118ee191c60986dd0f5e58d464580f192c6134a037c00b0022400c65d80290c8e304c0068371253e015436186e50dc61b740048cc70f5e024c5288ab52b5203c41e383fb1d92322a02ac05526964d1c0e480f280ab002c008803b20060dc4006929f00de03c41e783c701e602340df8055020223ec069821707360e5c11886451282068c98e410192023c2c31f40f3821a3d8c06980870c7d03c600580110076400c1b8800d253e01bc07883bd039215ac086928c81e30dc4006929f00220f2c1fd80f101e501be1b884d9268e0f3c1e5806f07f6322a014c64700160044609803b001a037c0758c6106e24a7c9a383cf07960fec64580f1005203cc0e2806f281a46d2079c03b01e623ec069821707360e5c11886e324362504322882b0b8e15fc039887b00d2068cb8084cf03d62612079c9010ee21dbc04380be80df0714082817502f2034c03780f28053123c0058011185e0dc401d8cd1001a11e4ac48e53098212fc67380fb0202338c8058cdf0eda00a2080d20724361b94373811d02e6034c07940fb8c2e1b4c7b787710ede0eaa078c00b00220fec645848f185e00ec668800d1e5e0ce402a84790e36130406d8ce7013a1b8c90d881919c6402c66f409d88f20c2c16b9137010e1dbc7b7405580763cbc1b88055074a036c0328073061644dc6a389010ee20bb2032c0710dca20641744055873200248ec86e50eda191481f9308807b3134673401181ea003440487fb0ad6201c0288801001600fc4ba895d12e600ac3c5802d01f6015481490c500ca0404840803d20a616cc58d8b1d163e28f45288d431e2a1a341d882910022443c075923101e2302c6008c0322fe19ac383865280230034403880900a203d44b989750f161fec2b580fb00aa040401f895d218a20040329029005a42048298b1b147a0ec4837800b052200ac7a982490d1a2c7c78a8b19148e00f42d98847070a24047fd80110f72106c29180092b021b0c37186390d5e0bbc1d3815507de56544f988492b69004642387cd1076142404e80110c7648c436192608203) (q (ReplayFast.packedGroup 6 0x32b42818c4d0bde211c06480331281018e0698a8705d64a940594041801600340088003294a1fe4353802919ce07a400c80d3007a337c2ce859f19c61ffc61787fd193a2dac0008cc703f617ec7498b19163a28a46a190db296a211c020894127861b1c355845918ee143ca2a40198016000c0068011294a1fe467187fd193a018c66387ff00321d9403794530e6e3184353802919be30bc6248001072231dc03c896319160d54034845b09224a3c57940798016000c00894a500de0e4463b82eb041200343fc8ce30ffa32740318cc70bf600643b2945318c207f401e86a70052337c2ce85a10ffe30bc624800119ce02c40f48fad02ca00cc423852f00f1018e00c800b0022000ca52876500de514c0fe86a70052337c2ce85a1001a1fe4624897b00c619fca3c8961016231da037c0030016185465681fd0d4e00a466f859f0b42003400894a50ff2338c3ff8c2f0ffa3274000806f12f6331c67a85fb00fe318408b8ce303d2140c190834b035901fe0058003001a0044a5287f919c61ff464e806f12f6331c2fd861519ea32b447f81fd0d4e00a466f859f0b421ffc6178001253e258c67381e90a060c841a580df0efe10141e5406f801a000c008800b294a185465688ff03fa1a9c0148cdf0ff2338c3ff8c2f0ffa32743b280011916018c94f806f12c2331c67a87af00d22bac52880930c96037c29982730b6901be0058003001a0044a5287f919c61ffc6178c8b06aa00f4353802919be16742d08c490002339c05881e90a0631dc62685ef108e032497040638016000c6458cad03fa1a9c0148cdf0b3e16840068011294a1fe467187ff185e1ff464e8c490002018c5758b1b0d6a01a4673806b92c2331a034c35515de3e1a031cc6123b6322c6568a3d14a24ac40d984991f7a014c4b080ef198e33d4049403d8016004400194a50dc600f4069862d286500f6001800b0022529400687fd0ff2338c36186dd0ffe018c64e8cc70bf61b8c17786a70052337c2ce859f0b4230bc3b28c4916d600f4a19804119ce258c6459453014e17d46308c770602116c771824d249a014c2ae8a5f0de2291c35740638016331c64e8dfb254a14cc6568cf50f5e42ca020c00b198e337c6718b6b000207a40fd9329128e2c6458e8a471a861abc84f81a7008100f6005801100060034a5287fd0ffe1fe46718c9d0dba331c2fd86e305de1b9c36186a70052337c0288c2f0eca2dac00085270c6618e4a298c610e6e00f44b18ce703d207ec994894716362c6458e8a3d148e350c0d586af213e01060be867a807b31846638ce31892322c4c284250bea3e0463b8a97182500a60058003001a0044a5287f919c61ffc61787fd193a1d946248863118e210c30d883b296214bc2938ce710fa1ee4014803323621b0c37386e30dba18b4b5e8cc728a6357463b85fb03ca3182019c48525ba322c63b849727d242a2014c6330c52250422289008007003448a8011001a1fec4039715100202ec404914b0f4225d40148355000203d44b9836f12ba00b40018033010a54cc2fd803d03ee140c43e807f0eda20ec49c8869167a035c05c403d8c2e1b4c0a494eb0eda3dba01ac90706aa000428184dd0056522c85490af142500ce8a580bb0782058c0fb89070dde325460585fb0cf20b140f0802b0e9e1374576400392ba00b44b9836f0176452c1aa805113b25a44001803301060f04048890703ee185464a8c0b064e1b2458f403392ba00b424e897306de00cc193894903ee0ab403f4033893a2c6c5908a3d133e44648d184ea80072574016849d06aa00ac80181f7064e43a458d8b21147a267ca5691a109d6037c0018bfa80534efc8704011801a004448a802900220034000800b182600cc30a867f0d0201bc6638c9d006a23f41b98ffb06e231dc6fd841b18c218cc31b85230012560490d884719c620ac0318c8b130a0f74a3f8097265a21f406f8e7d2cfe39a201ac0330c2a399c00580110d02327433f8cc7001a01bc0148c1316d619a41c2800105d624043b7876d0f6e1ecc5f9803519160784034804113b6232c0358107007a4d1c1e783cb163e2c84617848f07a23c544cf8043025e47042db82f7017a031a035ccc71826322c0f08c6125520f744028ce30bf61d3c55e899f0556116423c84e7092231da034c00b198e185437481fb0cce339c06f81070146257c4ad8c611976338c24783dd0d52371a020cb1b156a331c6098c8b03c218544808bf305d6399c64e803d255220144c88ce2807b185448087b70ede0bac7338107268e0f3c415848f12be252c6734033801600a46098b6b002219a41c2800d0f420004656803b19a200cc47d88ff01a6185c31581fd1976010494f942f19160154617803d0ace200c3498ce31b36331c3d7835510fa01a454c8a9d14a2350c4cf8ab511be43c474c931916ea077442a864d08d101a6327864b01ca2f4a02ac22d28d1010600880330c56034c47f88fb0076002c656802918260034630804112ee1a4c4bd882b191608b4135871b074a085c63b8459058239b42488b488083002c65680291826318407580330c2e32ec008862b01a64c04313862911fe23ec01d8669001a331c35292910ace163c401880b152a2a6454e8a51185e2b046a18a4316360f841d982491b3605b42e581ed074649c42154033801632b401480110066) (ReplayFast.packedGroup 6 0xc66c8b6b0002221c0fd894716362c6458e8ebd148e350c7638b13239e1abc8788c610a0e05342ae91df18ed0066005803b002225e46718483003230bc4b1894119ce00a463083ad04162dca008c019001630bc01d8cd1001a32ec0018cd90002322c037801119ce01fc4a088470082338c4c288872d8a31345758ae7195a3af4167867f16264b044a3404180fe250447e80411a5e036c321863f0d02274203fc00b19ce322c47e800d1976000c66c8b6b08b211e463b849700fe331c0fd8a1316362c6451e8a29148e529c21d8439029a1aac1e98cdf22ee1dcc4c280871afe010203fcc8b19ce11e463b849708b225dc57a8ce31826221c1aa8f3b07e64a6a008c961001600ec4af8ce300de322c00c88fd185e33440018cd90002331c008807f19be212443f8a5b15d62ba45798ac315a6267c6b682c1010a036460983f3217e10c422c8a6718ed0216000800b0c8614543c182191f4a0e941378c1280ff23f461791770ee6021c3218b9307fe304c03f8459001242fc2948a650d92327203fc94116e60e92008c06f0016322c00c88fd185e00ec0018cd918c200f412a887f0022337c21587750ee61c22037c00b1916006447e8c2f0076000c66c80010dca1b8c004806f12be338c1aa807f18c2227c10c8f2f062a1bdc43e887f107e337a03fc00b0076257c67186dd198e1b9400486c3003223f4617800d1976000c66c881f182607844e98c9d010a01fc3d7874b15662af4523899f0d5e42fc98c814d086628cc63b407f8dca002447e881f009a257c36e868100fd0216372800911fa207c026895f0dba19a45db807f80fe18e45a280838e523d1a03fc6e500121b8c47e83a5178e19041188f2f0a3e041c3bb866112aa20fa037c00b0dba331c37182ef0dca00243618c8b003223f4617800d1976000c66c8b6b0002339c0fd806f00fa304c02681e107e6416c3a585ef0b5a19a45db903500f2318403f8cdf0b422244906899d16362c641278ebd148e1ea43578533029a15748a2972f18ed01fe47e91770ee6021c083926f017e19842a781c70e6501f640f923b18c20f4403cc255028500667ad801880df2acc5588a47059e4a4c8ce8c768083002c6458ce7001a32ec65686ff007633440018cd9000225dc09581af118a010412780631276217403e8cdf0b4201a6448877e80c725dc0058ce700063364ac08ef3030231dc24b8f928083002c0068cbb0dfe000c66c800123ba267464e8cdf03022174ac04019801630bc0068cbb00063364630825500321b8c0208ce312be25dc4bc8ce7198e004464590290285010601d80190dc6002c0018cd9185e318412a802919ce258c645803d10fa21fc66f883b12c224ec59e801101b610ac816403d86aa002c630803b19a2000c66c80011d8e1bdc75e877d15d65b12014c00b0006336412a803b19a2221c6ff8acf1aa6290c58e80292c82322a014c00b12f607ec4a3401980163184617803b19a2003465d800319b200a466380190082322c4bc8ce3007a354c58e896325da339a020c00b0006336401d8cd118c200a46638255001a32ec1ed814319ce257c671803d159e04845218e1f294e086438d8c76807b002c0018cd904aa000402040198016000c66c803b19a230bc6308029198e01c412a800101b2304c1f0801919ce257c6718963191610ac01e8acf00833b1c4f38ddc807b336463082550242290c84494a7043249f463b40198016000c66c8255001a32ec00086ef0032050c6a98c8b163a25e46718887128d00a64bb897b12c2338c645950119cd006676390bd10fa2ddc66f40118002002cac392c7193a19a43428cad0f5e4772006c00b0146339c30b80030da61adc374800d294a00441b98ef3245e2cf46978cdf29020544a968b1915a63b9c25895890e1e2612008c00b001a529430b86d30d6e1ba435f814d0146339c63b8011128211642418c8b0bc64672008c6170da65244321851500160034a5286b720061d5463b8cd1120e1ba435f814d0146339c0018cd916d60004423893b0022217440c8ce3130a05ec443942f128e318401b8b1b16322c742518fad05062b0c75e8a291a8610ec2d6878304b6236417c82268023002c00694a51276211c30b86d32922190c28a86b720061d5463b8cd10dd2028c673800319b2000466f899d11223f3c1248b1b16322b0c5698783106a086416083a51ff60dc428f8c6102a2128c4bc884b11da3e4c26583430e3d003630b86d30d6e1ba435f800b0146339c001822519b2000401d80110c7e190c3aa852d0a5e331c64e800d18ee0064423886310da54b40f491ef19c50066624814d0da6028c673897f27fa064c64584c52c1e1d9c4488cde801b1b4c30b922f0019004630b86d30d7e52440c8800d82de29d44bf4003801600340088003294a1d943ff87f9003232ec30b86d326ae27e435f86b7118e4a54a068f6f02a100660058003001a0044a5287f919c61ffc61787fd193a1d9462480010d4e00a466f803d0032034c020901b12c2331c031894112c6116464591db06aa01a45758af115e628d4364899f182613b40e8806f0c86149ca2980b7295101be06080b30716149c6a7406381a61d9453a878f0c76190c06880d7037a37ea020c019007a1a9c014800b0006003400894a50ff2338c3ff8c2f1892000467381e9008225ec645835500c6))))) (q (q (q (ReplayFast.packedGroup 6 0x12c64e8529002e172c65687af176e2a4c2f7860306e20ff4054874f07922ad406f8a510125012e00d803b1282002c0228c130046258c645803d198e2324008800d1976000c66c80010ace19e4410804f00d22ad455b8ebd1a86012c3d58d0704920d1415c83970579012e0058023001a32ec01e8cc70006336400d896319160114609867900d22acc5148ef318ee25042448459002221f443f8cdf1d3620fc7ca933f05824c2c63040458076006c005803d198e0044668800d1976000c66c8001271632b43d7801f0096327467a85fb0a7a48d47919627153221f466f8d871076270c47d8140803f0364371893d01e1006e0118963108e002c01e8cc7002200ec668800d1976000c66c80011916006c06c84152716424465687af0dc6012c64e8cf50bf614f491a8a9914a2277c6a18ab50aee3c3473d80450e9d006e0058c8b007a331c008803b19a2003465d800319b22dac0008c1303c2006c2b3801f0d861b9c3719259167a0bbc11b95a90616337c63082cd0b42167c2ce887f07ba42c463b84910092015412d82cb2b362b1a024c45f02aa4584273401f8016322c00d8567007a331c60981e1002200ec668800d1976000c66c8b6b0002012428f85291ff6002400f86470c2a1a046e5863f0182036c0438b3d00e607f41058215205e337c17795a9059a0f442d0859f0b3a318463b84910aba0154363845f137e293421d405587d60fbc538843d0a86038c889401f8016304c6458cc7050632b43d78bb7032e31841fe801f074101262b3800b1826322c6638283237632b43d78bb7032e318400f805501a6190a00fc00b19b200040d788470506030406d8b3d00de01244d3801f03ba2ad455b8a51063a0074204401f8092269c0058cd919be21fc2ce88c90002007c03e8f2115322bac574801d1d7a2b4c2048ddd064a35b2037c00b19b2337c43f859d0b42318400081af03c223241418b6b00de077403e89dd1532049c00e80df0ae2375c46c824915d63af46ee407d8016336466f887f11922dac0008d431aa62b5c18e8f211bba35b41ec82011406097a037c00b19b2337c43f88c916d6000455a8ab3156e276c75e8ad3063a049c6ee8d6d0402177200dc00b1826211c01e8cc71192004401d8cd1001a32ec0018cd900023274410804f206a17ec0348ab5156e2b0c5288d43246a235c73d8cad10fa21fc1a2861519be2cf443580db1a1e211c28a89d12e1a1e0c00d8a052d5d01a62fd8f48807b2584011c8c9002200ec005800d1976000c66c800119ce221c01186dd12f6322c01e85671d1e20846568615150e19fc9c5863b0552304c027806912820e641ce86fb05760cc48cb40698b8e002403982372b520c4463082b907ba0924922403d801600ec011897b19161b7439c800319b2339c443801119a2003465d8b6b00023274349804b182600f44238069001201bc28f807d195a185454380cb010e0bbc11b95a910d60c2c0fe8c611f7a337c166894928ba16842cf859d18ee2c642a1855d145229c43288fb680fb221c37f8def16362c7458f8ebd00522c4a037d1bb0c8a223431d8cad01b623ec069871100e60924185822a80d31b740258c130d26322c2e38869002e18ec66f8cad1276034c522822d1636531451e8bf718c100f636e95810a522cd2014c5070bae350c44388d9063a235c1a985ad0bfa2a345478a6f08120fac2a1815303aa128407489c4804723244c2800b198e339c008803b19a2000c66c84830046078c9c58c9d1efa32b2011c03b0906002c0018cd919ce3344443800d1976331c377894716363af458985070bae14cc6ff8b1d1a862c6456980110002304c0148941108e39f418e8c9d004621a400b8cdf15361dfa011c21d0046022a014c00b0d861b94391821d01163274011c51f08350046005803b00d2257c67180110c2a32b447d8cd1001a32ec0018cd9004601bc64e807d2c422b34510923500d5008e0058029191630bc01d806912be338c1aa80110032185465680d303fa23fc668800d1976000c66c8b6b00020024ac08961108e331c3d7807f007a236440f8aeb15e2304c5db8f1507e607840d781dd0b6e008a03fc0192b02002447d887d10fe337c4228b3d1e5e2d62037c00b00d2257c671801111f6000c66c806f00fb21f443f8aa119bd01be294800b0052322c617803b00d2257c67183550006208c66c800100de211c2e188d915d63af43d485330b221a6c4ca406f801630bc034895f19c6004400c8029191600f4294835501a623fc0018cd9000225044b085cb08b2331c2f7860311be2bac5798ebd133e1eac85f824918260ffc04c4069801600a46458011003218546568c2f001a32ec0018cd90002339c034800900de338c1aa88870082140c74788470bde08a464e406f801600a46458ce700d211e463b84970012004430a800319b225dc0c08f9280d3002c6738029191600ec00880190c2a32b406981fd11fe30bc668800d1976000c66c80011282211c462804119c625dc42e8cc719be01f42d0859f00d101064438c4c805300ec008800b0c2a32b406981fd11fe30bc668800d1976000c66c8b6b000225e424193f112f6338c6098bb70f5e258c67388870e220c8478e825301d203942904019879a034a008c00b185e00ec008848312f6006436186e305de045c0058cc712f2338c668800d1976) (ReplayFast.packedGroup 6 0x304c254867a808b067403686c70b622dac29e8cad0c2a36bc3348685182601a41f48ab7157a350c4cf90ff0b5d008664e8e7d15d228a401082cb087d00f60058c8b000214b40508645185e1a6c8ed8431182500ce5538a251546167c2d0800b16d6000422d93c7087e123c24a849109260b2c163883318c219ec02987a90f56030c05685330492037c6fd9375079d00be2ce85a1000205642ae81550cf6225412c402190fe16742d08a2915a63fd441a855d059210ec24a867a8033002c6738011189252940068cbb000633640008019185e008464e802f00963a3c6568615007a01046a98b1d128e07ec36e89770cfe338c31d852f0065010630a800b185e0044a52800319b2000476387a90f56318429982491bf63b94b8d9375020e4a2c1e784ef085900f6005800319b2008464e8ce70002003465d8011294a0064617802f00963a3c65686151892250436186dd198e01143778979128e322c8ed8b1b00f23af463087a90f5614cc124971b1bf63b94083937526c900be0058011189252940068cbb00063364000884714ea218c43686e719be338ca4080231d1e331c656897b0cfe185491f8c8b02ee03446fb971b18c100860058019185e339c00894a5001a32ec0018cd916d6000429688c719be16842cf859d1122008401e8941237e211c53a886d195a05ec67186ff1bda0104017899d191601ec127897b0efe1a6c851403d912216742cf85a100162dac00086c30dc61b741779433198e1bbc906899d16362c641278ebd148e1ea435785331bf6029c1ea843702a60f62010c0190016339c0088c49294a003465d80030002013c01091f7101e1dac87591308043002c0008003002252946248ce719b2006429688c719be22446178ce300661b9406491bf0c06181c3d789850b8226742c7824904aa22347d08c608033002c6738011189252940068cbb000633645b580010042013c025803d0a5a35e440b801900361f940e0863b1b4207ec8988cad19be19a434d8cc7128e238c2d0859f0b3a18946098b1b163a2c7c064818101d23af46a18f150bde338ca5a8690809f2dac4238a7510c621b40bd847d090e337ca408ce318ee322c2cf859d2c1e05642b886ad2a3100f60058c9d0042339c0088c49294a003465d800319b22dac000804b1d1e32b430a803d12f625dc543867f1916338c0ce8d4505de11ec63b84971e76583c0ac815b02aa3ea458d8b1d0bae141c75e8d430b4616cc2d688d6807b008449e800b0006336400894a519ce012c000800d1976331c377894716363af43d58b1d1a863274010828316d600f44088ce3130a01142fd8d0709aa16c436394b5063e162201ec0010016000c66c800d19761bbc4a38b1b1d7a1eac1248c9d1d1e32b430a8011294a00f4645848509f213ec29782bd0c76190c09d804e809721f444888c119bd00f6005800d19761bbc64e8011189252940018cd900023a3c4a38cad16362c7c30a8ebd1e2a1ea43d58533049200f4025852f019218ec2f786690d0a1d3c0f08c128097185496e807318ee06741628daf0d0a304a01ec313061e161c15c804f026a367a010c00b19ce0044a52800d1976000c66c80010042327401e86c30dce1b8c36e8a750472331c377804510220d8c5ae823b2236337c448899d1d1e092465682b705724e9c09a804e808b00040058ce7198e1bbc29d8ce3130a221c2fd872309aa251c9948b1b16322c7475e8a471a861eac3578d07034e05f418f84c8807b002c0108c9d19ce004462494a5001a32ec0018cd9000225048d8884714ea21b466f94810112338c2d0859d1d1e32b430a8023198e25ec543867f01ae458c0bb901f009e03443c781fd016231dc8aa8f6f08aa0b74213820d2681008e8f7920c80430a0c0058ce7002252940068cbb000633645b580011af236840fd801b128246c44238a7510da337ca40952d130a05ec671859d133a546458c84d5063e2b4c2c482f11069006e40b80208033205c8df819514ea0352008c00b001a32ec0018cd900220064671895f12ee25e46738cc719161bbc00d81810012078c60981ff02fe32b200dc00b001a32ec00c8ce312be339c4bb8cc70dde25e464580110036116423c893d127631dc0318497233a4e2c58c8b1f182640d45148f1503c237e421d401b80160064671897912ee257c008800319b2006c06c938b28763e4c1b88fbc80370004005800d19760064671895f19ce25dc66386ef0006336464e853b12f2322c0088c13206a006c01e8c610046379a01ec3fd2b520e8437180db1a5e2502011cebd147a002c64581e119ce1bbc5b5800118c23ef419383dd019e2c7c590929d1e2a267c21085b703ba139c27582f907d5006e64581e119761bbc5b5837306e231dc8298c6116362c7c1ee8a3d1e2a4a742db818a8033004401d800b001a32ec00188c9004600f4663801b12c6322c0228c1303c2012c36186e3127a08dcad48c6107ba42c46568055193a2084027903500722ad455e89db147a267c00c837318ee124483b8f90803300641d28dcb018218d409491cd01be2b94394866080ab1b8c11b893d00321b94340808303e6183c31c8055250e372c0378087042a03dc15882af0b3501be340851112a60acc72840559ff6152c20d404b8016008c00d8963191600f4663804518260784008800d19762504ac08ef308b2)) (q (ReplayFast.packedGroup 6 0xb400280010a4e481406f80ff04fe1dac6ac837f042600ac862803d00823cfc37485eb2352019c4228b1b15ce087c6aa8a3d1d7a44d400895b72c725a4488c404192e23de43bc85332402087c90594fb1636246c51e8ebd07a256dc7438144807b1ccc99b403980421a0c30a92e700b653c490293871c510086057897112e6165c084804c803302bc4b8801916fe25cc989859680331854b8d868312ea02bc028897303360db200ac95d0019004621a8c5e801b000c0058cd9001a32ec00894a5003200545668a21004200e466f876710c652c40e091b11086258464e8445198e48d4025403980160064035800b0006336400894a5003200844af8ce310fe000400a8ebd15d6258c6458f21001a32ec2cf8acf14862b3478a8a21158e28a46248b6b007a327491a85fb1cfa00cc01c8cad108e20c435586a90c2a25043a784590cd210fc31d8c770a5e4b7201ec00b00220084a5291bf195a000c66c801912be338c43f800d197616742cf80151d7a2bac5668a2116d6000401e884714ea296c46c817b185e15c46bc80a1225a035c334801d182500f639c800b00220084a5291bf0f5e32b42968015159e290c5668f15158e28a400c8c49001a32ec4a08459007a1aac3638041034a4ac40ec8c61008a31dc24a9454808b250439c92dd28fa13041bc85ef0c061d3c007872f0cd22edcb8f833f009d0106010894108b2002c0018cd90032257c671887f0002005475e8aeb1e42003465d859d0b3e2b1c5148b6b0cf615c43d888df106217bc21f947d18ed00f6010801112821164005800319b2529400c895f19c621fc00080151d7a2bac7908739237e1ebc2968acd1e2a2b1c523800d19762dac357803d18ee51f42f788df0e9a0d340ef81d90cf500f60ac8155007a114a010c0151d7a2bac567899f148604845668f1514422b1c52380190016004462494a5001a32ec0018cd916d6000436186e30dba0bbc66389631916008466f804119c621fc01c8c9d003630bc8ed835511be011c022807b0de218740d886ae8073002c91a80391959011e36e8cc703be119c68384ed193a0f9c00d8c2e808b21fc2ce859f0016322c36e8cc70dc60bbc5b5800107de16ec2b8867b1352327400d8c2f23b6094c14c8293008e0e2485f404192be006201ec4930cf500e630a859f0b42002c6458b6b000221fc2fd80391a0e304c1a6868500661d3437486ad0de2434c330867b18c233c406f8467031a0ecc061832e8067077c0ec85ba8043002c0088019294a1b9c53a86dd198e1b8c3618015159a3c540068cbb0382518c4af8c9d01a6338c93080591959005600c800b002252940068cbb000633645b58001006631dc010803d0dce1b8c53a82ef005e005201ec00b006631dc0068cbb0042056c0ac86ab0d5a00644a180111892000c66c8b6b0002010466f85a10b3e00bc163846112be338c6ee887f109a3fd4197854915b22b9c5128f2111b210e418f84ae8067002c00894a50066337c0018cd90032257c67180011dda14cc6fd9155008a372c6568bc3193a14b401e8ddd049221fc4b189011af230bc7638c611b4a1304216869b009f53943224045807a002c00894a50006336400c895f19c600040198cdf1dda14cc6fd91551bba092443f896312c2003465d88fb0ed60114141804f12824b7429780c90c860b5406680532376159c0cb8f7f18c1014e6718c9d178632b482e8666809f022453a403d80160044a52800319b200644af8ce3000200cc66f8eed0a6637ec8aa8ddd049221fc4b1800d0dce1b8c49e8475007a23ec3b58045003608e464e8bc3195a4754333805303860c1422a4045985e3b1c63084c124e500f6008800b294a24e449e800319b200644af8ce3000200cc66f8eed0a6637ec8aa887f1b9632b45e18c9d0a5a006c3ce8c2f16aa3b1c5338c608067002c00894a50ece218ca3886e30081008600c800b00223124a52800d1976000c66c800118ee25844b1895f1916338c01086c3127200cc00accdf0ece00540e0883b0c5a327443e805909be32b2019c00b198e00040198eed0d5e14cc37487af007a18543ad8c9c8043002c00c801112be338c4b18c8b12c2331c63b8c49294a003465d800319b20004010804119be00cc77686af0a661ebc01e91bf193901060058011294a218c02791b0807b002c5b580010b3e1674019887f17861abc65686e90de2185432f86670cd21a1406f8c1300722ad455b89db1a8603142d74021801600446248c770032258c645845b12be338c4b08cc7294a003465d800319b22dac00086c7008225048d8884714ea337c044887f1dda14cc6fd80210016322c62494a5000214b401e80d101ae1acc6099227086230ba020c00b001a32ec00c801112c2331c36385b112be338c4b18c77189252940018cd916d6000449d804f19be168443f8eed008a14cc2468dfb05de0c4c184830f07b2010464e852d226250cc40b80a7185e473c21b404180160044a52800319b200644af8ce3000224ec0278cdf1dda14cc6fd8ddd049221fc4b18567178632b4020805312b247544aa834280a7185432f86670d0a52f4b8d8106809f002c00894a50006336400087672962070441d8843193a21f422284df0097372c6564045833a1b1c0058c8b16d600042cf887f1dda011464e852d237e028401e8645195a30bc426869b274a) (ReplayFast.packedGroup 6 0x141b7800d12ba00b401880af2a660244557930f2e2900c6006895d005a221c4a48b21133e2c746a18975000a00048a59727006a241c0184035ac7630da018c5b3001a003c4ba882d000a25c40008b5b1882320c60583e912ba25cc01695df06de252458d8b211d7a267c3d486df05fa1c02007c00d12ba003a012ca4722e5005666b8c5f185a38c4adc400f801a25cc00780af002a009400c8294804b00344b8800512e6003c00a8975007e00ac30a80af005a052410f80030002002c6a4801d198a462466e8c8900ae508c44c8c2d03c243a41f9899d1e7610041b894e705122c6c36d80c113b60ea200ec02b005a087c00e8d53163a251c4a48f3b1d121bbc640401d805a352401586830c2a087c3d487ab0a66092479f86630dd2072c06f94e90e662c6c3588a3d243256dc8629029284a58e480595f8802b00340028973001e02bc016814912e2087c0018001017654540fb836f0b3e1674377952d16362c7475e8d43002a25d41b79515229654b458e8d431d9e2c844cf97272d1a21246658c8327aa302c57c82532632119c80a4015aa2a25c405d86830c2a02bc10f89752e4e21246659425114e1ea2007c00d005a05244b8821f000a000c000800b2102003c4ba952d16362b0c51e8ebd002a00fcb87802b003235243d487ab0bae141c00e8cc5231232ac64480572b7630b40f090e90cde10041b883f3050a0a2404a401d805600b400e8cb7190e303c6158355004343a4661401d849200ac016801d284a431481496391092402c01295f921fa0ed460c401d8802576c00dd2191c3607241c040198d3200c490e4015801a25c4001952d1642267c58e8d431636294400289750d32052410f8001017654540fb953306de00540898a2f22965c9c767968d10922d6c3518ccb190650949ea92c9173e094c8d0803507ce092401580410c390056002836f001a05240fb951512e202ec10f8003000202d4987914b2e4e3b3cb46884916b6332c64193d518162be4129931908ce128433d400f801a25d40068149210200b44b8821f000a000c000952d16363af49f9944d007a241c0229467007e00ac00788490ac5003e00090812a5a2c6c75e93f3007a2c746a190f116322b4c5238a2914a22b0c58f8e652aca009446c8e7d11ae16842cf91731e4220d41ec857107a6323c165843702b21d04179913b136d001600689710006000401d8005002a00b40078973210200644ba8021043e0074a968b1b163a28f475e8d430036211c49c8039281e513401e8e652aca01142d0859f1cfa45246478b4b192e307c2ba93d718a100e62968b7f232a204c8ab86451af2058200dc00d002a00b400c8971001e000c002897321020084a968b21133e2c746a18b1b1d7a232c4ba801d0076250436186e50dc60bbc01c891b0466011c00d859702720132023c00d005a000c840952d163e3c5458e8d431632291c58d8ebd147a22f410f872d0002503ca26803d0c2601140198c8f19222d2c64b8c992b163bb4b2a86af0aea14cc0a6802f18a237ec2f6802b26ea374c22b40338bf63b149948ca719522d3c27a8032808b462464d867927b900e6006821f005a000c0008813102a245ca07803d007230b46558c9b0332335a01cc003289a003410f8001226a1ea43d58a390a66092412a83e706aa3e1c30282531bf6004446f8b83078e123c30e402192ea00144b99081005a00ec4b8876710c607048d885df1076210c01c86e70dc6023c43e85e905b20b6c40a8915122e07e44a38dfb01a600ac0288b1b1642514c82c8a3d133e3de41308eb7174e099490984ba8033003c00a800d000a25cc4b88019122a25d400e88630071007600686990d3a19a4840802d00060004005821f27ba54b458d8b1d163e294475e8d431e2a513401e873f0f4a02acb4d85a10b3e167432d92d71e420a44601801d0d21006622c800f002a00340028973210200b401d893b00322054010876712ea52c4463883b1086245c297887d058211144a392dd251a2c640158a2918ea431421c4021801a00640078015000a25cc840803b0006000449e8971102625cca07821f102a11640168975122e54b458d8b1d16423af46a1899f289a00f40108013226a1eac51c824904aa0f9c8d08355002200ac2728041891e5972010c971047a4b7423e852f01ce18ea00cc00d127611640078015000a25cc840802d007625c4001800112ea24f401c821f004254b4a07801916362c849eb840d1d7a267ca26803d047a4b74297863b11f61e5a01ed4bf194500868ca88fb1c0d00660068975002a00b44b8800f000a25cc840800324be2c746a18b1b1d7a28f448d83d10076000400c802104c900e63b394b11086446c14688a28043000c58d8a511b4e3af4006821f289a00843508c5a804300846298c5118aa47ac5fe402180022c6c75e87a90bae2c746a18a3d0016127488c95b504da268c1488032803325d44b989712d72004c29f821f281654f421a913509be52ca007c00d12e600344b880030076006401c801312ea00843418615015e00540168005000200f4463925b0c82407c10f86e314ea50cc06687691bf61554480879d0a6658945aa8313008235dc06f80ff0386003c6ad848f24162c6c58e8a3d1d7a350c83493fe80831c74399403d802a0034001803b003200e44b8801312ea00843418615015e))) (q (q (ReplayFast.packedGroup 6 0x92458f8f1516322b4c58d8a3d124200c400e855b0ab21a0c47c88f711ea004485380df1c021ba4399808d0c46001406d83990736021c10b82c100ca14c431d86c300a2462464d86791de901462708d6d0082309a027ce1d0022046a00ec0030036012c4b88973015e00044128df30826247c4908923123a0074a1140058d063e2c0028640809702bc4b8801312e6006c00181110096452c1b79715123e248c48e8975043e00ac0168ee90a71012e4ba801b022225c400989730006247c491891d043e00ac862802d12922c6c58c8b1d147a3af45148d43008e1fec49989371f15011e86280011daa3554adb95311cfa44d441883652c7100c634188f70cc627244fa8f3e803725cc001891d005a248c0158971123e087c3418975124200c49eb80510ef2066c01f804117f2307c00d8c24808300040208b47180231ec6438c7f1902010c33c86ef0b3a17ec7498b1b163229f45238ad30a3a45cc7fa806114d90106000800b1e760d5458e8b211a86267c74c88df234227ec4f880412176330a020c5b31e762c645698a29092e0d547fa88310872117c030920f16ae43a45a9403f92e2000c48e802d124600ac490891f00162d9c8c48057185a322466e8cc521d216740f083f3092e0b141a78049006b01844fd40318d06000c47c8001001625c448f892112462474057897512e6087c015802d00a2066c00a84011462209449989350f42496c1cf8515043200645b3918900ae30b46448cdd198a326c87480430cf207841f98349012a1a2a00cc02b0032326460f8c9518f6538c8054019803230246408a0b1849006600c8bf90037340c6158c23183a19e47498e3300d100662fd8ee918024384643867921ee2124a6b90da802b452c1b797150a723ba405d400f91ee38046c68a0f0cc6073474b400d86f60372003d387240900162e291f31391000e0068973000a003400a801906de25740068971002a004c002800f12ea000c00c85390036452c1aa882d000200b40208031000e2d6c6208ccb2bbe0f9c4a48b1b163a2c8475e8d43133e1eac46f8e9904a60bf430e40078002241c59d8c43224e23144a48b1b163a2c8475e8d430f52473c8788e990a66175c28385a510aa3b9454595332116001c03083c501da074c0a781b8806327647bc89070d45006e001800d000a005400c897100261a740578a2f2a665c544ae8973005a0dbc020946d155e241c66540198d3a00644b980d9052a0edc00f80d3258d0056006800f12ea00144b88003000225cc00d8cc50176322466b803f005625740168497002a21f40188047185a00d451f8a3d1aa62c6c3d6942104aa1854ae98c5e806b56ec01a931b2ba5011e4b880af2e1e32ac5578c9a806b56ecae992191b1a034c30a86d4806300340078971000a006c05d895d005a000c66b8015113a176c4ba8c89007e00ac24b8973198a46240f08b67105a002c29985070f4e00d461683f3008e467458d8b19163e2c8451e8a471e2a5bf401886572ba6015c582910e808f1ba498893e0802b00340078971000a006c05d895d005a00fc015800319ae25d4644918916ce25cc662882d0002002c79d8b1b16322c7c5908ebd148e3c543d587a90492175c2838035185a005412986571b1a015c06f889903c2009c018403592e202bcb8794f68063108452785a90b4a45cc02f85b10305006e0068973001e0014001801b006200d40ae8041800a003400789750a72123c4168971000600044a1803b0942127c24e89d906f240f47f986e3133607dc37780411996577c4a38b1b1d7a1eac3d482490a660f1c48b89190816020430a926e808300044838c43224e251c58d8b1d1d7a350c3d490f10bae141c0cf85a4807700aca458497277d00d62478975007e00ac4ae802d2a7e5354a458497110e48641248dff1aa62c744a386ed052e02bcae9403192ea0dbc640803f0056257424b802c803700344b9800f12ea00140018001006200fc4ae802d0076221c4a48b1b147a3af43d58249006a006c05786152ba6579a00dcca3007a48c4b8784010036363201ac00d001e00c44ae802d000625d401d88870002252458d8ebd0f5214cc3d582491642267c58f8f1514a228f40028041008e00d463f8c7d180219bc94883211c12313a023c03f12e6185c3699003030e1adc33486990d621ba4055921920f900d6001800d000a003c018895d005a25d401d888712922c6c51e8b21133e000475e87a90a66010428385d7163a350c58c8a47007e00ac4b9882d2102011c6038c0b166600d48b990f108ba063a023c00d12e6003c018895d0006001401689750076221c4a48b1b147a2c844cf80011d7a1ea4299804121021eac1248b1f1e2a294401f802b105a011cb87804f155e19bc0258c911d660c82027cc8f0cf202aa025c66f20f9011e44389491642267c98c81e100022c6c75e87a90a0e175c58f8f15163a350c6138b371846308487880350cde2c1422e8691064101064ae802d007e00ac4ba8971015e185434186632ba6037c81484bb295a5074afc403b807e00ac4b98971190a330401c942114261a0c8018cb4807330346608971163e2c8478a899f263230a4057970f194e4f8c33787a4806300344b98005000600c4a76403580022c6c58c8ebd14521eac3d484390876175c28383250402056c0ac8421149e11fc02e85a48063) (ReplayFast.packedGroup 6 0x28a4523899f22e6001c609800d001e0044163845d087100461ec84090aa20b24196824b0ba1003e00280030016331c47c81d902b213ac27493c707a2116491d8c48801b1bbc5098b19148e45cc5148b210b3a16842cf800b000a2dac00188f706920d3c33d81d902b2009c9e386af101a3124361938d1959001e002800b198e1bbc5098b19148e45cc590899f145216742d08b6b21d20784515834f0cf60f640ac8027088203841658436800b000c00580050d32001c4b8891f1242248c48e802b005a25d4008970f12e6003402b8cc523122d9c6168cdd191222640f08a1307e643a424b804916362c841a4834f0cf628f45828027253a32ac06f800f18bd0036001891f12ea004c0068c868027000c48e802d124600ac24b8014801b004c001891d000a001c48f8923005600b44ba897312e22484008800d043e00046008c7f168e320c64085a10b3a21243778019094a251ca8c84a716320d44012867a803321245a3802d1902252425286ef16322c745909519148e2b4c6a1835122e635b446b83ef09860b2c21e81d702b203840dc40158026000c0028007123e248c015891d005a2484008800d06aa25cc00a900b181632cc8748cbe802b32dc0108c0e8027000c0028007123e2484491891d005a0044b878385005625d44b8821f0ace00046138c231856307459b88490b42167479d849716362c645618a2915a63fd46b682cb0aba10ec22f822700c21e0c536851a802300ac4ba8971043e14e405d803b1e762c6c5908a3d133e004c8a5930f0021004e8d0922a8023276434c80af145e040a006c8f9126a48f2003c69911ee23d44098f8e800b000c002891d00590016002800311f223dc47a80011286001c0088401001a1e844b8801500261fec48f89211246087c07e873d172603040438e1b0f7a144c28a852312ea00244b98e7f210208644a38019163633148c48c9b195630b464489db0cd63a0a009c007002228c434a8669000a0034206873d12e210044a1800311f223dc47a891f124225d449a821f21020e844a38637010e2c6c58f851314a23c5429984510c9602ac651400d92e60044003800d109e0a52006c0051286000c4909081124600ac4b8891f043e001c0088401000225d4a748b1b1d7a00f4a268045092e00e43d582491b1a386c00682d5126a1752008c0130006248c0158971123e087c490801112860014000897312ea4204a0794e916362c7458f8b211d7a350c78a899f007a5134b0b80450066460cb0786ab180d004e001892300562484008800712e600540098c031926324461c82c512ea31ea00ac40b10122eca009c0031242248c4b9802b0022004c5fc8c17184a308c16289751839004e001891f1242248c4b9802b12e2087c008800500261de44ba8041007d004e4a19081043e0004005836f017654cca8a81f70cd6251c2fd8f6b0b3e0c8458f850310920bec1488f1506961a24605401192860014001800112e2247c490892312ea25cc009821f210200ac4a38b1b163a2c8475e8d43133e004400a804b280e00f4a269135234228e2008c003123e25c410f8005128625cc4909081128e2c6c75e80110025001e0028003000e25c448f8921043e25d400f801b0be5007e34e88f70222007c963401b963a350c58c8a2916363af451e8971128625cc001800712ea248c015891f043e004c00d80470062012e34e88f70ff624cc49b863e8063000c491802b123e25c410f897312ea005200dc00712e2004c001891f000a004600097171c4e4fcc4839406800f001c0029315000e0014008801b12e6324a00ec9210005006e00d89731811006e0018923005625c448f821f003a000c491802b094625c448f821f1242006c4b98943187e4204a24401b8006248c0158971123e087c490800112ea19cc63f801b0dfe4974642401d97ee3b0479d401b990231fc34a86ff24da41ec60e4011800e25cc62b4007800e00445fe8c510cde2cfc37a800312e2247c490892318be317410f8c5500563cb42ce85a1260e0c8458c8b1f1452291c5698f1522e63fd414d8ec48023001c37a8739000a000c0088c030cde3a7c5288b1b12e2247cb684011800e001433586f5000600044b8891f1242248c10f802b0946254458d8b19163a2c7c5288ad31a863c5474f87071a9a52e45999189180e16742fd8ff522fe1d4c3a740078e72250c0028003000e2484491908112ea4692003c005191e314c5a787391286000c000800b070a25c448f8921124632ac654821f2102328401585fb0b3a3a4c7d68b191092213452389fb22e60182002c005015e012c4b8801b0d06000c47b8001123e2484491891d00b6087c015802d000e1fec8a5897306de5c544ec80bb2a2a07dc6c285fb094616742d08fad1c3a3764424884d106209345148b5b0135001e00180050096006c34192e7240a001c83689331f150016025801b0d06000c002849b036e01dc7c58be30ff6281c902400592ea00440168005000637cc00e87a10036012c018853312e225cc05788f9000224d448f8921124624cc1cf821f20fe496c10c8b1b0a2a29f400c9189185a331464d867922dd004648e8002800b000c48e802d082625c44b980af0036000c48f8923218a001465f966f19010016000801b12e2012c057897307a2104c0168003123e087c491802b218a41fc58e8d43009e)) (q (ReplayFast.packedGroup 6 0x445b58001148a0c8458d8b1901d2276c4658a29148e2b4c7fa80190d5e20340c48184803316742d081550aba3b4c33d401380160014001891d19ce304c008800d195a248c63b89211976001c440859d0b42167c5b58385148a0c8458c80e514522b4c7fa8013121227f425b84070a320b2c0aa84408027001c00580050006248465d891d19ce00346568a4516322b4c0088881064216842cf892318ee304c5b58001109235b42528124802300140058003259a002c002801119b219a4007800d195a001c00188f70026247436e8af519ce18eca52852d193a25ec29e8c8b092e3ea2009c00b000a000c00e8cbb123a00140058ce7001a07d460980070022336443f8669001e32b400188f911ee1bfc36e86fd1b4218ec66894a50a3e14a442480a5010e002400c40118cd2003c002800b001a32b4003800311f223dc00889211246247436e86fd197631dc673863b0dfe004c66894a510922bd460981f5014a147c2448087003308c41cf83d1002a3184ad483ad185e38d464540158946511c8c64013801600140018921197616742d0866911ee003c36e892318ee1bf448e800d000e2324416939b02ee07d457a801b0199004600388c9105a0014001800b03d236fa007c007000a000c0058cc7001a1ebc6568b6b00022484491891d197631dc673859f0b4216744408a4516322c745148a4715a61d1c6a191731fea20c41e9850f05e6235c3a08aba801b001c00280030002002c0088c9d001a331c490891d1b82003c6738e93105e004a006c67f002a0034005800500223274003800311ee23d44908923123a135c36e8cbb18ee339c609863b02ee2204297801f00e629d43cc897b043208e46458a0b185d0056005800500223274003800300023344491891d109231dc6738881001e005479d897b19150056003800b000a3344001891d19ce220458c8ad31ada0b04424800100223274007867f11ee1b7431d851516362b0c3c18219163a350ca5282a915ea2a1c46b88d90bde0d1469d8019002a25ec37492f2803319fc47b82a9001201cc4988318802b001c002800b00062474673888116322b4c6b682c11092000428a8b1b15861e0c10c8ebd124631dc464882d11f223d4291897b010e322c10b8e35049230bc1358ddc801f2474673888100290036005800500223274003800300020034668891d1092339c440800f002b331c6e08f2a801f001c002800b0006003448e8ce71102248c63b8011119220ac41094a519a223e447b88f50cfe1b7454382a90c76003c039852312f6021c645822d04d63cec10b959d1631003e33f88f70dba18ec9c58071046e12248f994c523990036001891d001600140088c9d000e000c0008ce71102003433f8cc70bf624846e0800e801b0014005800325b21a9c00380050016339c4408011193a000c000800d198e37042fd800f9d262c6458e87471a8620c446b400d80160014001892318ee16740038881001e33643ff8c2f254a1de45b588f7003e3514177897b1916125c79d8b19164228a44cf800d2342117c01a400f8ef2002c0028011193a001c464800311ee00043d08829044a32ec00a867f0dba18ec0bb852f0f1e1e4c00f8d4505de00140058003123a339c4918c770b3a168400388c9105a2dac00c800f05820b2c0108c8b0162125c484800d08be101a010c4852791007e543800b000a000c4918c77123a16742d08007119220b406d80d10037312400bc97b03fa02c2007c59d0b3e003c00b4019800e00045248a291d7a2c64961400f8f42001c41686ad0d56003c8f64017801600145b58441087e1464287846313f9005648e8ce7197621fc663920d0046004e58c88310e8d00460038005000623dc0058681002a00449b98a7719b223dc48e8da10026339a008c0150d02001c002800311ee23d4000800b19a252940088921124624744248cd918ee339c7888d950aa6202c44086e90396037c6178e3519161a3c026897b0dd231dc673880b185e38d464588c920961ccc4a387cd0bca2c6c1248593158628f428a87831e0608641d68c60802b001400188f711ea002c54f8921123a004466c8f111b2a0b7cb7590c8802300140058003123a339c490800700221b74009cdc1080500463d08007000a002c001891d19ce22044918c77124232ec6688849294a1a042b388c916d623dc00080172b0e46ec0da863f1826147c04382310022322c4c284971e761ce4a2e8b1d163e14cc95580288023248c63b891d11f2022c1d6897b1b8200da007c00b000a2dac58d8b191d7a291c01786ae800f0014005800703de322a003c00b000a000c966800b000a000c00384971b7d001e0058005000636fc003800b000a25dc671400d801600145b5843b087205540ac82c9058e19ea003c00b000a338c5b58cc7000e30bc00e8cbb002216842ce86ef14262c6c58c8b211d7a28a4523899f22e6003422c845d08b60fbc624801305920b2c33d843d03b2009c00781188027002c0028b6b0b3a0f642d0844102b200bc2ae867b0aa233641968257100a01d46304011801600140038cc716d632ec2cf85a10b3a1bbc5098b19164228a45238ad322e6003422e845b0ca2018451689fb06b20c8c18f82c90ba220d43be89c6801b002c0028b6b0c21001e002800300164b64002800b198e2dac2cf85a10b3a1bbc5098b191642) (q (ReplayFast.packedGroup 3 0x529462487ff002a318476e809f1a2617a419d401587ae005200cc00b000a00040068cad0006248465d891d19ce00440048c9d204633640098c2f000e22044918ce7197632b4269832101be4d1a004c00b000a004c617800f0dba000c48e89231242004400688f70d26368431d863f294a147c2948087014a002411894c509a5004e00380050016000c48e8ce711020034656892119761bfc4918c77001e1b74609801111ee41ec6308013193a1a4c6d0863b0c7e3344a52851f0a52021c4248e352826322a009c00b000a304c0098c4907da010c0038003123a339c440800d195a248465d86ff0b3a16842cf892318ee) (ReplayFast.packedGroup 2 0xb00060014971800311ee003c0008af5001e000434b8007119220b4002800311ee002ca528c491242248c48e86dd15c605dc65d8c77019a16842ce801680030044002800b001a32b400388c9105a000c47c88f50002304c4908923123a32ec63b8ce70dfe22040098c2f001232748118cd90032))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1544199 : (runProg 6 (evenMask 217) (s1544199,get4 s1544199 0) p1544199).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1287 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h37 h58 h106 h123 h126 h128
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u101 := (R u37 Z1852 37)
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u126 Z3158 126)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1544199 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2678,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z804 1),Z3495,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1405,Z4019,Z1405,Z1405⟩,Z2035⟩,⟨⟨(R u71 Z301 71),Z2808,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z950,Z3658,Z950,Z950⟩,⟨Z1519,Z4094,Z1519,Z1519⟩,(R u106 Z2251 106)⟩,⟨⟨Z510,(R (R (R u121 Z2945 121) u122 122) u123 123),Z510,Z510⟩,⟨(R u6 Z1077 6),Z3858,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1640,Z2395⟩,⟨⟨(R u6 Z642 6),(R u128 Z3309 128),(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u121 Z1261 121),Z3947,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1829,(R u58 Z2561 58)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2694,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z856,Z3527,Z856,Z856⟩,⟨Z1421,Z4038,Z1421,Z1421⟩,(R u121 Z2106 121)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2833,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z981,Z3735,Z981,Z981⟩,⟨Z1544,Z4123,Z1544,Z1544⟩,Z2268⟩,⟨⟨Z537,(R u126 (R u121 Z3137 121) 126),Z537,Z537⟩,⟨(R u7 Z1118 7),Z3886,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1722,Z2420⟩,⟨⟨(R u70 Z679 70),Z3337,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1318 u122 122),Z3965,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u37 Z1869 37),Z2594⟩⟩,⟨⟨⟨Z141,(R Z2750 u101 101),Z141,Z141⟩,⟨Z894,Z3578,Z894,Z894⟩,⟨(R (R Z1454 u25 25) u61 61),Z4056,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,(R (R u106 Z2167 106) u122 122)⟩,⟨⟨Z421,Z2855,Z421,Z421⟩,⟨Z1004,Z3776,Z1004,Z1004⟩,⟨Z1573,Z4141,Z1573,Z1573⟩,(R Z2328 u101 101)⟩,⟨⟨Z574,(R u126 (R Z3209 u122 122) 126),Z574,Z574⟩,⟨(R u71 Z1156 71),Z3910,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1763,Z2446⟩,⟨⟨(R u71 Z721 71),Z3388,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1362,Z3983,Z1362,Z1362⟩,(R u70 Z1946 70),Z2636⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2783,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z921,Z3616,Z921,Z921⟩,⟨Z1486,Z4074,Z1486,Z1486⟩,(R Z2219 u123 123)⟩,⟨⟨Z475,(R Z2885 u64 64),Z475,Z475⟩,⟨Z1045,Z3817,Z1045,Z1045⟩,⟨Z1604,Z4161,Z1604,Z1604⟩,(R u126 Z2369 126)⟩,⟨⟨Z607,(R u128 (R u126 Z3293 126) 128),Z607,Z607⟩,⟨Z1200,Z3928,Z1200,Z1200⟩,Z1796,(R u128 Z2480 128)⟩,⟨⟨Z758,Z3439,Z758,Z758⟩,⟨Z1383,Z4001,Z1383,Z1383⟩,(R u7 Z1978 7),Z2656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2682,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z826 65),Z3503,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1409,Z4024,Z1409,Z1409⟩,Z2049⟩,⟨⟨(R u71 Z309 71),Z2812,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z957,Z3666,Z957,Z957⟩,⟨(R u126 Z1525 126),Z4098,(R u126 Z1525 126),(R u126 Z1525 126)⟩,Z2255⟩,⟨⟨Z519,(R (R u58 (R Z2972 u42 42) 58) u62 62),Z519,Z519⟩,⟨(R u70 Z1091 70),Z3862,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1670 65),Z2401⟩,⟨⟨(R u6 Z651 6),Z3318,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u58 Z1287 58),Z3951,(R u58 Z1287 58),(R u58 Z1287 58)⟩,Z1835,Z2573⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2698,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z870,Z3543,Z870,Z870⟩,⟨Z1425,Z4042,Z1425,Z1425⟩,(R u106 Z2145 106)⟩,⟨⟨(R u1 Z370 1),Z2837,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z990,Z3742,Z990,Z990⟩,⟨Z1552,Z4127,Z1552,Z1552⟩,(R u37 Z2278 37)⟩,⟨⟨Z550,(R u121 Z3144 121),Z550,Z550⟩,⟨(R u7 Z1129 7),Z3898,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u106 Z1730 106),Z2425⟩,⟨⟨(R u7 Z691 7),Z3353,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1322,Z3969,Z1322,Z1322⟩,(R u37 (R Z1878 u5 5) 37),(R (R Z2615 u49 49) u59 59)⟩⟩,⟨⟨⟨Z164,Z2754,Z164,Z164⟩,⟨Z898,Z3593,Z898,Z898⟩,⟨Z1462,Z4060,Z1462,Z1462⟩,Z2175⟩,⟨⟨(R Z447 u42 42),Z2859,(R Z447 u42 42),(R Z447 u42 42)⟩,⟨Z1019,Z3787,Z1019,Z1019⟩,⟨Z1579,Z4146,Z1579,Z1579⟩,(R (R Z2354 u42 42) u62 62)⟩,⟨⟨Z578,(R (R (R Z3233 u59 59) u61 61) u64 64),Z578,Z578⟩,⟨Z1168,Z3914,Z1168,Z1168⟩,Z1773,(R Z2456 u64 64)⟩,⟨⟨(R u71 Z729 71),Z3412,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1371 u123 123),Z3987,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u70 Z1951 70),(R Z2644 u123 123)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u126 Z2787 126),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z926,Z3620,Z926,Z926⟩,⟨(R Z1506 u62 62),Z4080,(R Z1506 u62 62),(R Z1506 u62 62)⟩,Z2223⟩,⟨⟨Z481,(R u128 Z2896 128),Z481,Z481⟩,⟨(R Z1054 u69 69),Z3827,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1611 u64 64),Z2382⟩,⟨⟨Z616,(R u128 Z3297 128),Z616,Z616⟩,⟨Z1212,Z3932,Z1212,Z1212⟩,Z1803,(R u121 Z2522 121)⟩,⟨⟨Z768,Z3446,Z768,Z768⟩,⟨Z1387,Z4005,Z1387,Z1387⟩,(R u71 Z2003 71),Z2660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2686,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z834 65),Z3510,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1413,Z4028,Z1413,Z1413⟩,Z2062⟩,⟨⟨(R u71 Z313 71),Z2817,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z972,Z3696,Z972,Z972⟩,⟨Z1535,Z4104,Z1535,Z1535⟩,Z2259⟩,⟨⟨Z526,(R u58 Z3068 58),Z526,Z526⟩,⟨(R u70 Z1099 70),Z3868,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1682 65),Z2411⟩,⟨⟨(R u70 Z664 70),Z3322,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1300,Z3955,Z1300,Z1300⟩,Z1846,Z2580⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u37 Z2710 37),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z876,Z3563,Z876,Z876⟩,⟨Z1430,Z4047,Z1430,Z1430⟩,(R u106 Z2152 106)⟩,⟨⟨(R u65 Z399 65),Z2844,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z995,Z3758,Z995,Z995⟩,⟨Z1561,Z4132,Z1561,Z1561⟩,Z2305⟩,⟨⟨Z555,(R u128 (R u126 Z3186 126) 128),Z555,Z555⟩,⟨(R u71 Z1142 71),Z3902,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1742,Z2431⟩,⟨⟨(R u7 Z700 7),Z3375,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R (R Z1345 u25 25) u59 59),Z3973,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u37 (R u6 Z1914 6) 37),(R (R Z2620 u49 49) u59 59)⟩⟩,⟨⟨⟨Z190,Z2760,Z190,Z190⟩,⟨Z903,Z3598,Z903,Z903⟩,⟨Z1477,Z4065,Z1477,Z1477⟩,(R (R Z2194 u41 41) u59 59)⟩,⟨⟨(R u106 Z454 106),Z2869,(R u106 Z454 106),(R u106 Z454 106)⟩,⟨Z1031,Z3801,Z1031,Z1031⟩,⟨Z1585,Z4150,Z1585,Z1585⟩,(R u106 Z2360 106)⟩,⟨⟨Z583,(R (R Z3237 u59 59) u61 61),Z583,Z583⟩,⟨Z1176,Z3920,Z1176,Z1176⟩,Z1778,(R Z2461 u64 64)⟩,⟨⟨Z739,Z3424,Z739,Z739⟩,⟨Z1375,Z3991,Z1375,Z1375⟩,(R u7 Z1965 7),Z2648⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2792,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z933,Z3644,Z933,Z933⟩,⟨Z1510,Z4084,Z1510,Z1510⟩,Z2231⟩,⟨⟨Z493,(R u128 Z2903 128),Z493,Z493⟩,⟨(R u6 Z1060 6),Z3831,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u128 Z1617 128),Z2386⟩,⟨⟨(R Z627 u69 69),(R u128 (R u126 Z3301 126) 128),(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u121 Z1246 121),Z3938,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1820,(R u121 Z2529 121)⟩,⟨⟨Z777,Z3465,Z777,Z777⟩,⟨Z1391,Z4009,Z1391,Z1391⟩,Z2016,Z2664⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2690,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z845,Z3517,Z845,Z845⟩,⟨Z1417,Z4033,Z1417,Z1417⟩,(R u121 (R u106 Z2098 106) 121)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2821,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z976,Z3721,Z976,Z976⟩,⟨Z1539,Z4108,Z1539,Z1539⟩,(R u106 Z2263 106)⟩,⟨⟨Z532,(R u128 Z3097 128),Z532,Z532⟩,⟨Z1105,Z3882,Z1105,Z1105⟩,Z1705,Z2415⟩,⟨⟨(R u70 Z673 70),Z3328,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1307,Z3961,Z1307,Z1307⟩,Z1850,(R Z2589 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2733,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z884,Z3572,Z884,Z884⟩,⟨(R (R Z1450 u25 25) u61 61),Z4051,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,(R u106 Z2161 106)⟩,⟨⟨(R u65 Z409 65),Z2849,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1000,Z3762,Z1000,Z1000⟩,⟨Z1566,Z4136,Z1566,Z1566⟩,(R Z2324 u101 101)⟩,⟨⟨Z567,(R u128 (R u126 Z3198 126) 128),Z567,Z567⟩,⟨(R u71 Z1150 71),Z3906,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1751,Z2435⟩,⟨⟨Z709,Z3382,Z709,Z709⟩,⟨Z1350,Z3979,Z1350,Z1350⟩,(R u6 Z1921 6),Z2626⟩⟩,⟨⟨⟨(R u6 Z258 6),(R Z2779 u62 62),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z911,Z3611,Z911,Z911⟩,⟨Z1481,Z4070,Z1481,Z1481⟩,Z2203⟩,⟨⟨(R u106 Z463 106),(R Z2881 u64 64),(R u106 Z463 106),(R u106 Z463 106)⟩,⟨Z1037,Z3809,Z1037,Z1037⟩,⟨Z1593,Z4155,Z1593,Z1593⟩,(R u126 Z2365 126)⟩,⟨⟨Z596,(R u128 Z3247 128),Z596,Z596⟩,⟨Z1186,Z3924,Z1186,Z1186⟩,Z1786,(R u128 Z2475 128)⟩,⟨⟨Z749,Z3433,Z749,Z749⟩,⟨Z1379,Z3997,Z1379,Z1379⟩,(R u37 (R u7 Z1973 7) 37),Z2652⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u126 Z2797 126),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z942,Z3652,Z942,Z942⟩,⟨(R u126 Z1514 126),Z4089,(R u126 Z1514 126),(R u126 Z1514 126)⟩,Z2241⟩,⟨⟨Z503,(R u121 Z2941 121),Z503,Z503⟩,⟨(R u6 Z1071 6),Z3847,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u128 Z1626 128),Z2390⟩,⟨⟨(R Z632 u69 69),(R u128 (R u126 Z3305 126) 128),(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R u121 Z1255 121),Z3943,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1825,Z2541⟩,⟨⟨Z789,Z3472,Z789,Z789⟩,⟨Z1395,Z4015,Z1395,Z1395⟩,Z2025,Z2674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2679,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z814 u25 25) u49 49),Z3498,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1406,Z4020,Z1406,Z1406⟩,Z2038⟩,⟨⟨(R u71 Z302 71),Z2809,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z951,Z3660,Z951,Z951⟩,⟨(R u126 Z1520 126),Z4095,(R u126 Z1520 126),(R u126 Z1520 126)⟩,(R u106 Z2252 106)⟩,⟨⟨Z512,(R u58 (R u57 Z2948 57) 58),Z512,Z512⟩,⟨Z1079,Z3859,Z1079,Z1079⟩,(R u1 Z1644 1),Z2396⟩,⟨⟨(R u6 Z647 6),(R u128 Z3310 128),(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1263,Z3948,Z1263,Z1263⟩,Z1830,(R Z2564 u49 49)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2695,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z858,Z3530,Z858,Z858⟩,⟨Z1422,Z4039,Z1422,Z1422⟩,(R u121 Z2107 121)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2834,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z985,Z3737,Z985,Z985⟩,⟨Z1547,Z4124,Z1547,Z1547⟩,Z2269⟩,⟨⟨Z545,(R u126 (R u121 Z3138 121) 126),Z545,Z545⟩,⟨(R u7 Z1120 7),Z3895,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u106 Z1724 106),Z2421⟩,⟨⟨Z682,Z3339,Z682,Z682⟩,⟨(R Z1319 u122 122),Z3966,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u37 (R Z1874 u5 5) 37),Z2600⟩⟩,⟨⟨⟨Z161,(R Z2751 u101 101),Z161,Z161⟩,⟨Z895,Z3579,Z895,Z895⟩,⟨Z1457,Z4057,Z1457,Z1457⟩,(R (R u106 Z2168 106) u122 122)⟩,⟨⟨Z427,Z2856,Z427,Z427⟩,⟨Z1009,Z3778,Z1009,Z1009⟩,⟨Z1575,Z4142,Z1575,Z1575⟩,Z2329⟩,⟨⟨Z575,Z3211,Z575,Z575⟩,⟨Z1158,Z3911,Z1158,Z1158⟩,Z1768,Z2448⟩,⟨⟨(R u71 Z723 71),Z3390,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1365,Z3984,Z1365,Z1365⟩,(R u70 Z1947 70),Z2639⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u126 Z2784 126),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z922,Z3617,Z922,Z922⟩,⟨Z1487,Z4076,Z1487,Z1487⟩,(R Z2220 u123 123)⟩,⟨⟨Z477,(R u128 Z2887 128),Z477,Z477⟩,⟨Z1048,Z3823,Z1048,Z1048⟩,⟨Z1608,Z4162,Z1608,Z1608⟩,(R u126 Z2371 126)⟩,⟨⟨Z609,(R u128 (R u126 Z3294 126) 128),Z609,Z609⟩,⟨Z1202,Z3929,Z1202,Z1202⟩,Z1797,Z2483⟩,⟨⟨Z760,Z3441,Z760,Z760⟩,⟨Z1384,Z4002,Z1384,Z1384⟩,(R u71 Z1991 71),Z2657⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2683,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z828 65),Z3505,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1410,Z4025,Z1410,Z1410⟩,Z2054⟩,⟨⟨(R u71 Z310 71),Z2813,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z958,Z3670,Z958,Z958⟩,⟨(R u126 Z1526 126),Z4099,(R u126 Z1526 126),(R u126 Z1526 126)⟩,Z2256⟩,⟨⟨Z521,Z3052,Z521,Z521⟩,⟨(R u70 Z1093 70),Z3863,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1675 65),Z2404⟩,⟨⟨(R u6 Z653 6),Z3319,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1290 u25 25),Z3952,(R Z1290 u25 25),(R Z1290 u25 25)⟩,Z1839,Z2574⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2699,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z872,Z3545,Z872,Z872⟩,⟨Z1426,Z4043,Z1426,Z1426⟩,(R u106 Z2147 106)⟩,⟨⟨(R u1 Z379 1),Z2838,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z992,Z3749,Z992,Z992⟩,⟨Z1553,Z4128,Z1553,Z1553⟩,(R u37 Z2285 37)⟩,⟨⟨Z551,(R u121 Z3148 121),Z551,Z551⟩,⟨(R u7 Z1130 7),Z3899,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1731,Z2427⟩,⟨⟨(R u7 Z694 7),Z3359,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1330,Z3970,Z1330,Z1330⟩,Z1905,(R (R Z2616 u49 49) u59 59)⟩⟩,⟨⟨⟨Z187,Z2756,Z187,Z187⟩,⟨Z899,Z3594,Z899,Z899⟩,⟨Z1466,Z4062,Z1466,Z1466⟩,(R (R Z2191 u41 41) u59 59)⟩,⟨⟨Z450,Z2862,Z450,Z450⟩,⟨Z1022,Z3789,Z1022,Z1022⟩,⟨Z1582,Z4147,Z1582,Z1582⟩,(R (R Z2355 u42 42) u62 62)⟩,⟨⟨Z579,(R (R (R Z3234 u59 59) u61 61) u64 64),Z579,Z579⟩,⟨Z1170,Z3915,Z1170,Z1170⟩,Z1774,(R Z2458 u64 64)⟩,⟨⟨(R u71 Z730 71),Z3415,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1372 u123 123),Z3988,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R Z1952 u101 101),(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u126 Z2788 126),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z928,Z3632,Z928,Z928⟩,⟨(R Z1507 u62 62),Z4081,(R Z1507 u62 62),(R Z1507 u62 62)⟩,Z2228⟩,⟨⟨Z484,(R u128 Z2899 128),Z484,Z484⟩,⟨(R Z1055 u69 69),Z3828,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1612 u64 64),Z2383⟩,⟨⟨Z618,(R u128 Z3298 128),Z618,Z618⟩,⟨Z1213,Z3933,Z1213,Z1213⟩,Z1805,(R u121 Z2523 121)⟩,⟨⟨Z769,Z3452,Z769,Z769⟩,⟨Z1388,Z4006,Z1388,Z1388⟩,(R u71 Z2004 71),Z2661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2687,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z835 65),Z3512,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1414,Z4029,Z1414,Z1414⟩,Z2063⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2818,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z973,Z3716,Z973,Z973⟩,⟨Z1536,Z4105,Z1536,Z1536⟩,(R u106 Z2260 106)⟩,⟨⟨Z527,(R (R Z3077 u59 59) u64 64),Z527,Z527⟩,⟨(R u70 Z1100 70),Z3875,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1687 u101 101),Z2412⟩,⟨⟨(R u70 Z667 70),Z3323,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1301,Z3956,Z1301,Z1301⟩,Z1847,Z2583⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u37 Z2716 37),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z878,Z3564,Z878,Z878⟩,⟨Z1431,Z4048,Z1431,Z1431⟩,(R u106 Z2154 106)⟩,⟨⟨(R u65 Z402 65),Z2845,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z997,Z3759,Z997,Z997⟩,⟨Z1562,Z4133,Z1562,Z1562⟩,Z2306⟩,⟨⟨Z556,(R u128 (R u126 Z3187 126) 128),Z556,Z556⟩,⟨(R u71 Z1144 71),Z3903,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1746,Z2432⟩,⟨⟨(R u7 Z703 7),Z3376,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R (R Z1346 u25 25) u59 59),Z3974,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u37 (R u6 Z1915 6) 37),Z2621⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2765,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z905,Z3602,Z905,Z905⟩,⟨Z1478,Z4067,Z1478,Z1478⟩,(R Z2195 u59 59)⟩,⟨⟨(R u106 Z457 106),Z2875,(R u106 Z457 106),(R u106 Z457 106)⟩,⟨Z1032,Z3803,Z1032,Z1032⟩,⟨Z1586,Z4152,Z1586,Z1586⟩,(R u126 (R u106 Z2361 106) 126)⟩,⟨⟨Z584,(R u128 Z3241 128),Z584,Z584⟩,⟨Z1178,Z3921,Z1178,Z1178⟩,Z1780,(R u128 Z2464 128)⟩,⟨⟨Z743,Z3425,Z743,Z743⟩,⟨Z1376,Z3992,Z1376,Z1376⟩,(R u7 Z1967 7),Z2649⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u126 Z2793 126),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z935,Z3645,Z935,Z935⟩,⟨(R u126 Z1511 126),Z4085,(R u126 Z1511 126),(R u126 Z1511 126)⟩,Z2232⟩,⟨⟨Z495,Z2908,Z495,Z495⟩,⟨(R u6 Z1065 6),Z3832,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u128 Z1620 128),Z2387⟩,⟨⟨(R Z628 u69 69),(R u128 (R u126 Z3302 126) 128),(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u121 Z1249 121),Z3940,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1821,(R u121 Z2531 121)⟩,⟨⟨Z778,Z3467,Z778,Z778⟩,⟨Z1392,Z4010,Z1392,Z1392⟩,Z2019,Z2665⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2691,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z846,Z3519,Z846,Z846⟩,⟨Z1418,Z4034,Z1418,Z1418⟩,(R u121 (R u106 Z2100 106) 121)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2823,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z977,Z3722,Z977,Z977⟩,⟨Z1540,Z4109,Z1540,Z1540⟩,(R u106 Z2264 106)⟩,⟨⟨Z533,(R (R Z3102 u122 122) u123 123),Z533,Z533⟩,⟨Z1110,Z3883,Z1110,Z1110⟩,(R Z1715 u42 42),Z2416⟩,⟨⟨(R u70 Z674 70),Z3331,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1309,Z3962,Z1309,Z1309⟩,Z1851,(R Z2591 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z2747 u101 101),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z886,Z3574,Z886,Z886⟩,⟨(R (R Z1451 u25 25) u61 61),Z4053,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,(R (R u106 Z2164 106) u122 122)⟩,⟨⟨(R u65 Z411 65),Z2850,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1001,Z3763,Z1001,Z1001⟩,⟨Z1567,Z4137,Z1567,Z1567⟩,Z2325⟩,⟨⟨Z568,(R u128 (R u126 Z3199 126) 128),Z568,Z568⟩,⟨(R u71 Z1152 71),Z3907,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1752,Z2436⟩,⟨⟨(R u71 Z714 71),Z3384,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1353,Z3980,Z1353,Z1353⟩,(R u6 Z1924 6),Z2627⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2780,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z913,Z3613,Z913,Z913⟩,⟨Z1482,Z4071,Z1482,Z1482⟩,Z2211⟩,⟨⟨(R u106 Z466 106),Z2882,(R u106 Z466 106),(R u106 Z466 106)⟩,⟨Z1039,Z3810,Z1039,Z1039⟩,⟨Z1595,Z4157,Z1595,Z1595⟩,(R u106 Z2366 106)⟩,⟨⟨Z599,(R Z3263 u123 123),Z599,Z599⟩,⟨Z1187,Z3925,Z1187,Z1187⟩,Z1789,Z2476⟩,⟨⟨Z751,Z3434,Z751,Z751⟩,⟨Z1380,Z3998,Z1380,Z1380⟩,(R u37 (R u7 Z1974 7) 37),Z2653⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2802,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z945,Z3653,Z945,Z945⟩,⟨(R u126 Z1516 126),Z4090,(R u126 Z1516 126),(R u126 Z1516 126)⟩,Z2242⟩,⟨⟨Z504,(R u121 Z2942 121),Z504,Z504⟩,⟨(R u6 Z1073 6),Z3848,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u128 Z1628 128),Z2392⟩,⟨⟨Z633,(R u128 (R u126 Z3306 126) 128),Z633,Z633⟩,⟨(R u121 Z1257 121),Z3944,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1826,(R u58 Z2552 58)⟩,⟨⟨Z790,Z3483,Z790,Z790⟩,⟨Z1402,Z4016,Z1402,Z1402⟩,Z2028,Z2675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2680,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z821 65),Z3500,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1407,Z4022,Z1407,Z1407⟩,Z2039⟩,⟨⟨(R u71 Z303 71),Z2810,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z952,Z3661,Z952,Z952⟩,⟨(R u126 Z1522 126),Z4096,(R u126 Z1522 126),(R u126 Z1522 126)⟩,(R u106 Z2253 106)⟩,⟨⟨Z513,(R u58 (R u57 Z2950 57) 58),Z513,Z513⟩,⟨(R u70 Z1086 70),Z3860,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u37 (R u1 Z1647 1) 37),Z2398⟩,⟨⟨(R u6 Z648 6),(R u128 Z3315 128),(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1269,Z3949,Z1269,Z1269⟩,Z1831,Z2568⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2696,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z860,Z3531,Z860,Z860⟩,⟨Z1423,Z4040,Z1423,Z1423⟩,(R u121 Z2109 121)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2835,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z986,Z3739,Z986,Z986⟩,⟨Z1549,Z4125,Z1549,Z1549⟩,Z2274⟩,⟨⟨Z548,(R u121 Z3142 121),Z548,Z548⟩,⟨(R u7 Z1122 7),Z3896,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1725,Z2422⟩,⟨⟨Z686,Z3341,Z686,Z686⟩,⟨(R Z1320 u122 122),Z3967,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u37 (R Z1875 u5 5) 37),Z2601⟩⟩,⟨⟨⟨Z162,(R Z2752 u101 101),Z162,Z162⟩,⟨Z896,Z3589,Z896,Z896⟩,⟨Z1459,Z4058,Z1459,Z1459⟩,(R (R u106 Z2169 106) u122 122)⟩,⟨⟨Z433,Z2857,Z433,Z433⟩,⟨Z1011,Z3784,Z1011,Z1011⟩,⟨Z1576,Z4143,Z1576,Z1576⟩,Z2331⟩,⟨⟨Z576,Z3231,Z576,Z576⟩,⟨Z1163,Z3912,Z1163,Z1163⟩,Z1769,Z2450⟩,⟨⟨(R u71 Z726 71),Z3405,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1369,Z3985,Z1369,Z1369⟩,(R u70 Z1949 70),(R Z2641 u123 123)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2785,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z924,Z3618,Z924,Z924⟩,⟨Z1492,Z4077,Z1492,Z1492⟩,(R Z2221 u123 123)⟩,⟨⟨Z478,(R u128 Z2890 128),Z478,Z478⟩,⟨(R Z1051 u69 69),Z3824,(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨(R Z1609 u64 64),Z4164,(R Z1609 u64 64),(R Z1609 u64 64)⟩,(R u126 (R u106 Z2372 106) 126)⟩,⟨⟨Z612,(R u128 Z3295 128),Z612,Z612⟩,⟨Z1207,Z3930,Z1207,Z1207⟩,Z1798,(R u121 Z2516 121)⟩,⟨⟨Z763,Z3443,Z763,Z763⟩,⟨Z1385,Z4003,Z1385,Z1385⟩,(R u71 Z1993 71),Z2658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2684,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z830 65),Z3508,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1411,Z4026,Z1411,Z1411⟩,Z2060⟩,⟨⟨(R u71 Z311 71),Z2814,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z961,Z3689,Z961,Z961⟩,⟨Z1528,Z4101,Z1528,Z1528⟩,Z2257⟩,⟨⟨Z522,(R u58 Z3066 58),Z522,Z522⟩,⟨(R u70 Z1095 70),Z3864,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1676 65),Z2409⟩,⟨⟨Z656,Z3320,Z656,Z656⟩,⟨Z1297,Z3953,Z1297,Z1297⟩,Z1841,Z2577⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2700,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z873,Z3546,Z873,Z873⟩,⟨Z1427,Z4044,Z1427,Z1427⟩,(R u106 Z2148 106)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z2839,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z993,Z3756,Z993,Z993⟩,⟨Z1555,Z4129,Z1555,Z1555⟩,(R u37 Z2291 37)⟩,⟨⟨Z552,(R u121 Z3149 121),Z552,Z552⟩,⟨Z1132,Z3900,Z1132,Z1132⟩,(R u106 Z1733 106),Z2429⟩,⟨⟨(R u7 Z695 7),Z3372,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1339,Z3971,Z1339,Z1339⟩,(R u37 (R u6 Z1909 6) 37),(R (R Z2618 u49 49) u59 59)⟩⟩,⟨⟨⟨Z188,Z2757,Z188,Z188⟩,⟨Z900,Z3595,Z900,Z900⟩,⟨Z1475,Z4063,Z1475,Z1475⟩,(R Z2192 u41 41)⟩,⟨⟨(R u106 Z451 106),Z2865,(R u106 Z451 106),(R u106 Z451 106)⟩,⟨(R Z1025 u5 5),Z3791,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨Z1583,Z4148,Z1583,Z1583⟩,(R u106 Z2356 106)⟩,⟨⟨Z580,(R (R Z3235 u61 61) u64 64),Z580,Z580⟩,⟨Z1172,Z3916,Z1172,Z1172⟩,Z1775,(R Z2459 u64 64)⟩,⟨⟨(R u71 Z732 71),Z3417,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1373 u123 123),Z3989,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z1958,(R Z2646 u123 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u126 Z2790 126),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z929,Z3641,Z929,Z929⟩,⟨Z1508,Z4082,Z1508,Z1508⟩,Z2229⟩,⟨⟨Z487,(R u128 Z2900 128),Z487,Z487⟩,⟨(R Z1056 u69 69),Z3829,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1613 u64 64),Z2384⟩,⟨⟨Z622,(R u128 Z3299 128),Z622,Z622⟩,⟨Z1214,Z3934,Z1214,Z1214⟩,Z1806,(R u121 Z2525 121)⟩,⟨⟨Z771,Z3456,Z771,Z771⟩,⟨Z1389,Z4007,Z1389,Z1389⟩,(R Z2005 u101 101),Z2662⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2688,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z837 65),Z3514,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1415,Z4031,Z1415,Z1415⟩,(R u121 (R u106 Z2093 106) 121)⟩,⟨⟨Z315,Z2819,Z315,Z315⟩,⟨Z974,Z3718,Z974,Z974⟩,⟨Z1537,Z4106,Z1537,Z1537⟩,(R u106 Z2261 106)⟩,⟨⟨Z528,(R u128 Z3095 128),Z528,Z528⟩,⟨(R u70 Z1102 70),Z3880,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1693,Z2413⟩,⟨⟨(R u70 Z668 70),Z3324,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1303,Z3959,Z1303,Z1303⟩,Z1848,Z2586⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z2722 u49 49) u61 61),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z880,Z3566,Z880,Z880⟩,⟨Z1436,Z4049,Z1436,Z1436⟩,(R u106 Z2156 106)⟩,⟨⟨(R u65 Z405 65),Z2846,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z998,Z3760,Z998,Z998⟩,⟨Z1563,Z4134,Z1563,Z1563⟩,Z2315⟩,⟨⟨Z561,(R u128 (R u126 Z3188 126) 128),Z561,Z561⟩,⟨(R u71 Z1146 71),Z3904,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1748,Z2433⟩,⟨⟨(R u7 Z704 7),Z3378,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1347 u59 59),Z3977,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u6 Z1918 6),Z2623⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2766,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z907,Z3603,Z907,Z907⟩,⟨Z1479,Z4068,Z1479,Z1479⟩,(R (R Z2196 u41 41) u59 59)⟩,⟨⟨Z459,Z2878,Z459,Z459⟩,⟨Z1034,Z3805,Z1034,Z1034⟩,⟨Z1587,Z4153,Z1587,Z1587⟩,(R u106 Z2362 106)⟩,⟨⟨Z590,(R u128 Z3245 128),Z590,Z590⟩,⟨Z1181,Z3922,Z1181,Z1181⟩,Z1783,(R u128 Z2467 128)⟩,⟨⟨Z745,Z3427,Z745,Z745⟩,⟨Z1377,Z3995,Z1377,Z1377⟩,(R u7 Z1968 7),Z2650⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u126 Z2794 126),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z937,Z3647,Z937,Z937⟩,⟨Z1512,Z4086,Z1512,Z1512⟩,Z2233⟩,⟨⟨Z500,(R u121 Z2939 121),Z500,Z500⟩,⟨(R u6 Z1067 6),Z3843,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u128 Z1622 128),Z2388⟩,⟨⟨(R Z630 u69 69),(R u128 (R u126 Z3303 126) 128),(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u121 Z1251 121),Z3941,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1823,(R u121 Z2532 121)⟩,⟨⟨Z786,Z3469,Z786,Z786⟩,⟨Z1393,Z4013,Z1393,Z1393⟩,Z2022,Z2666⟩⟩⟩,⟨⟨⟨⟨Z35,Z2692,Z35,Z35⟩,⟨Z847,Z3522,Z847,Z847⟩,⟨Z1419,Z4035,Z1419,Z1419⟩,(R u121 Z2102 121)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2824,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z978,Z3724,Z978,Z978⟩,⟨Z1541,Z4110,Z1541,Z1541⟩,(R u106 Z2265 106)⟩,⟨⟨Z534,(R u126 (R u121 Z3132 121) 126),Z534,Z534⟩,⟨(R u7 Z1113 7),Z3884,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1718 u42 42),Z2418⟩,⟨⟨(R u70 Z676 70),Z3333,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1312,Z3963,Z1312,Z1312⟩,(R u37 Z1860 37),(R Z2592 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2748,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z889,Z3575,Z889,Z889⟩,⟨(R Z1452 u61 61),Z4054,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u106 Z2165 106)⟩,⟨⟨(R u65 Z412 65),Z2853,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1002,Z3764,Z1002,Z1002⟩,⟨Z1571,Z4139,Z1571,Z1571⟩,(R Z2326 u101 101)⟩,⟨⟨Z570,(R u128 (R u126 Z3200 126) 128),Z570,Z570⟩,⟨(R u71 Z1153 71),Z3908,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1754,Z2439⟩,⟨⟨(R u71 Z717 71),Z3385,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1354,Z3981,Z1354,Z1354⟩,(R u6 Z1925 6),Z2630⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u126 Z2781 126),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z916,Z3614,Z916,Z916⟩,⟨Z1483,Z4072,Z1483,Z1483⟩,Z2214⟩,⟨⟨Z468,(R Z2883 u64 64),Z468,Z468⟩,⟨Z1041,Z3813,Z1041,Z1041⟩,⟨Z1598,Z4158,Z1598,Z1598⟩,(R u126 (R u106 Z2367 106) 126)⟩,⟨⟨(R Z601 u5 5),(R u128 (R u126 Z3291 126) 128),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1194,Z3926,Z1194,Z1194⟩,Z1794,(R u128 Z2477 128)⟩,⟨⟨Z752,Z3436,Z752,Z752⟩,⟨Z1381,Z3999,Z1381,Z1381⟩,(R u7 Z1976 7),Z2654⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2806,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z947,Z3654,Z947,Z947⟩,⟨(R u126 Z1517 126),Z4092,(R u126 Z1517 126),(R u126 Z1517 126)⟩,Z2243⟩,⟨⟨Z506,(R u121 Z2943 121),Z506,Z506⟩,⟨(R u6 Z1074 6),Z3849,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u128 Z1629 128),Z2393⟩,⟨⟨(R u6 Z635 6),(R u128 Z3307 128),(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u121 Z1258 121),Z3945,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1827,(R u58 Z2559 58)⟩,⟨⟨Z792,Z3486,Z792,Z792⟩,⟨Z1403,Z4017,Z1403,Z1403⟩,Z2033,Z2676⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2681,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z824 65),Z3501,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1408,Z4023,Z1408,Z1408⟩,Z2048⟩,⟨⟨(R u71 Z308 71),Z2811,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z954,Z3663,Z954,Z954⟩,⟨(R u126 Z1523 126),Z4097,(R u126 Z1523 126),(R u126 Z1523 126)⟩,Z2254⟩,⟨⟨Z516,(R u58 (R u57 Z2955 57) 58),Z516,Z516⟩,⟨(R u70 Z1089 70),Z3861,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u37 (R u1 Z1653 1) 37),Z2399⟩,⟨⟨(R u6 Z650 6),Z3317,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1286,Z3950,Z1286,Z1286⟩,Z1833,Z2570⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2697,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z866,Z3534,Z866,Z866⟩,⟨Z1424,Z4041,Z1424,Z1424⟩,(R u106 Z2144 106)⟩,⟨⟨Z368,Z2836,Z368,Z368⟩,⟨Z987,Z3741,Z987,Z987⟩,⟨Z1550,Z4126,Z1550,Z1550⟩,Z2276⟩,⟨⟨Z549,(R u121 Z3143 121),Z549,Z549⟩,⟨(R u7 Z1127 7),Z3897,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u106 Z1727 106),Z2424⟩,⟨⟨(R u7 Z688 7),Z3351,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1321 u122 122),Z3968,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u37 (R Z1877 u5 5) 37),Z2613⟩⟩,⟨⟨⟨Z163,Z2753,Z163,Z163⟩,⟨Z897,Z3591,Z897,Z897⟩,⟨Z1460,Z4059,Z1460,Z1460⟩,Z2170⟩,⟨⟨(R Z446 u42 42),Z2858,(R Z446 u42 42),(R Z446 u42 42)⟩,⟨Z1013,Z3786,Z1013,Z1013⟩,⟨Z1578,Z4144,Z1578,Z1578⟩,Z2333⟩,⟨⟨Z577,(R (R (R Z3232 u59 59) u61 61) u64 64),Z577,Z577⟩,⟨Z1167,Z3913,Z1167,Z1167⟩,Z1772,Z2453⟩,⟨⟨(R u71 Z727 71),Z3408,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R Z1370 u123 123),Z3986,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u70 Z1950 70),(R Z2642 u123 123)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2786,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z925,Z3619,Z925,Z925⟩,⟨Z1493,Z4078,Z1493,Z1493⟩,(R Z2222 u123 123)⟩,⟨⟨Z480,(R u128 Z2893 128),Z480,Z480⟩,⟨(R Z1053 u69 69),Z3826,(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨(R Z1610 u64 64),Z4166,(R Z1610 u64 64),(R Z1610 u64 64)⟩,(R u126 (R u106 Z2374 106) 126)⟩,⟨⟨Z613,(R u128 Z3296 128),Z613,Z613⟩,⟨Z1210,Z3931,Z1210,Z1210⟩,Z1799,(R u121 Z2519 121)⟩,⟨⟨Z766,Z3445,Z766,Z766⟩,⟨Z1386,Z4004,Z1386,Z1386⟩,(R u71 Z2002 71),Z2659⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2685,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z832 65),Z3509,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1412,Z4027,Z1412,Z1412⟩,Z2061⟩,⟨⟨(R u71 Z312 71),Z2815,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z970,Z3690,Z970,Z970⟩,⟨Z1534,Z4103,Z1534,Z1534⟩,Z2258⟩,⟨⟨Z525,(R u58 Z3067 58),Z525,Z525⟩,⟨(R u70 Z1097 70),Z3866,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1681 65),Z2410⟩,⟨⟨(R u70 Z661 70),Z3321,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1298,Z3954,Z1298,Z1298⟩,Z1842,Z2579⟩⟩,⟨⟨⟨Z88,(R u37 Z2703 37),Z88,Z88⟩,⟨Z875,Z3547,Z875,Z875⟩,⟨Z1428,Z4045,Z1428,Z1428⟩,(R u106 Z2150 106)⟩,⟨⟨(R u65 Z396 65),Z2843,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z994,Z3757,Z994,Z994⟩,⟨Z1559,Z4131,Z1559,Z1559⟩,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨Z553,(R u121 Z3150 121),Z553,Z553⟩,⟨(R u71 Z1139 71),Z3901,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u106 Z1736 106),Z2430⟩,⟨⟨(R u7 Z697 7),Z3373,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R (R Z1344 u25 25) u59 59),Z3972,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u37 (R u6 Z1912 6) 37),(R Z2619 u59 59)⟩⟩,⟨⟨⟨Z189,Z2759,Z189,Z189⟩,⟨Z902,Z3596,Z902,Z902⟩,⟨Z1476,Z4064,Z1476,Z1476⟩,(R (R Z2193 u41 41) u59 59)⟩,⟨⟨Z453,Z2866,Z453,Z453⟩,⟨(R Z1027 u5 5),Z3792,(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨Z1584,Z4149,Z1584,Z1584⟩,(R u126 Z2358 126)⟩,⟨⟨Z581,(R (R Z3236 u59 59) u64 64),Z581,Z581⟩,⟨Z1174,Z3919,Z1174,Z1174⟩,Z1777,(R Z2460 u64 64)⟩,⟨⟨Z735,Z3422,Z735,Z735⟩,⟨(R Z1374 u123 123),Z3990,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u37 (R u7 Z1962 7) 37),Z2647⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2791,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z931,Z3642,Z931,Z931⟩,⟨Z1509,Z4083,Z1509,Z1509⟩,Z2230⟩,⟨⟨Z490,(R u128 Z2902 128),Z490,Z490⟩,⟨Z1057,Z3830,Z1057,Z1057⟩,Z1614,Z2385⟩,⟨⟨Z625,(R u128 Z3300 128),Z625,Z625⟩,⟨Z1215,Z3937,Z1215,Z1215⟩,Z1809,(R u121 Z2528 121)⟩,⟨⟨Z775,Z3462,Z775,Z775⟩,⟨Z1390,Z4008,Z1390,Z1390⟩,Z2011,Z2663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2689,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z840,Z3515,Z840,Z840⟩,⟨Z1416,Z4032,Z1416,Z1416⟩,(R u121 (R u106 Z2096 106) 121)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2820,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z975,Z3719,Z975,Z975⟩,⟨Z1538,Z4107,Z1538,Z1538⟩,(R u106 Z2262 106)⟩,⟨⟨Z529,(R u128 Z3096 128),Z529,Z529⟩,⟨(R u70 Z1103 70),Z3881,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1696,Z2414⟩,⟨⟨(R u70 Z670 70),Z3327,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1306,Z3960,Z1306,Z1306⟩,Z1849,(R Z2588 u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2728,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z882,Z3569,Z882,Z882⟩,⟨Z1442,Z4050,Z1442,Z1442⟩,(R u106 Z2158 106)⟩,⟨⟨(R u65 Z408 65),Z2847,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z999,Z3761,Z999,Z999⟩,⟨Z1565,Z4135,Z1565,Z1565⟩,(R Z2323 u101 101)⟩,⟨⟨Z563,(R u126 Z3193 126),Z563,Z563⟩,⟨(R u71 Z1148 71),Z3905,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1749,Z2434⟩,⟨⟨(R u7 Z706 7),Z3380,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R (R Z1348 u25 25) u59 59),Z3978,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R u6 Z1920 6),Z2624⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z2778 u62 62),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z909,Z3610,Z909,Z909⟩,⟨Z1480,Z4069,Z1480,Z1480⟩,Z2201⟩,⟨⟨(R u106 Z460 106),(R Z2880 u64 64),(R u106 Z460 106),(R u106 Z460 106)⟩,⟨Z1035,Z3806,Z1035,Z1035⟩,⟨Z1589,Z4154,Z1589,Z1589⟩,(R u126 Z2363 126)⟩,⟨⟨Z593,(R u128 Z3246 128),Z593,Z593⟩,⟨Z1184,Z3923,Z1184,Z1184⟩,Z1784,(R u128 Z2469 128)⟩,⟨⟨Z746,Z3432,Z746,Z746⟩,⟨Z1378,Z3996,Z1378,Z1378⟩,(R u37 (R u7 Z1971 7) 37),Z2651⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u126 Z2796 126),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z939,Z3651,Z939,Z939⟩,⟨Z1513,Z4087,Z1513,Z1513⟩,Z2240⟩,⟨⟨Z501,(R u121 Z2940 121),Z501,Z501⟩,⟨(R u6 Z1069 6),Z3845,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u128 Z1623 128),Z2389⟩,⟨⟨(R Z631 u69 69),(R u128 (R u126 Z3304 126) 128),(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u121 Z1252 121),Z3942,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1824,Z2537⟩,⟨⟨Z787,Z3470,Z787,Z787⟩,⟨Z1394,Z4014,Z1394,Z1394⟩,Z2023,Z2667⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2693,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z849,Z3525,Z849,Z849⟩,⟨Z1420,Z4036,Z1420,Z1420⟩,(R u121 Z2104 121)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2829,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z979,Z3733,Z979,Z979⟩,⟨Z1543,Z4112,Z1543,Z1543⟩,Z2267⟩,⟨⟨Z535,(R u126 (R u121 Z3136 121) 126),Z535,Z535⟩,⟨(R u7 Z1116 7),Z3885,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u106 Z1721 106),Z2419⟩,⟨⟨(R u70 Z677 70),Z3335,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1317 u122 122),Z3964,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u37 Z1866 37),(R Z2593 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z2749 u101 101),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z892,Z3577,Z892,Z892⟩,⟨(R (R Z1453 u25 25) u61 61),Z4055,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,(R (R u106 Z2166 106) u122 122)⟩,⟨⟨Z417,Z2854,Z417,Z417⟩,⟨Z1003,Z3775,Z1003,Z1003⟩,⟨Z1572,Z4140,Z1572,Z1572⟩,(R Z2327 u101 101)⟩,⟨⟨Z573,(R u126 Z3204 126),Z573,Z573⟩,⟨(R u71 Z1155 71),Z3909,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1760,Z2444⟩,⟨⟨(R u71 Z720 71),Z3386,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1356,Z3982,Z1356,Z1356⟩,(R u70 Z1944 70),Z2633⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2782,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z919,Z3615,Z919,Z919⟩,⟨Z1484,Z4073,Z1484,Z1484⟩,(R Z2217 u123 123)⟩,⟨⟨Z474,(R Z2884 u64 64),Z474,Z474⟩,⟨Z1043,Z3816,Z1043,Z1043⟩,⟨Z1601,Z4159,Z1601,Z1601⟩,(R u106 Z2368 106)⟩,⟨⟨(R Z602 u5 5),(R u128 (R u126 Z3292 126) 128),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1196,Z3927,Z1196,Z1196⟩,Z1795,(R u128 Z2478 128)⟩,⟨⟨Z755,Z3437,Z755,Z755⟩,⟨Z1382,Z4000,Z1382,Z1382⟩,(R u7 Z1977 7),Z2655⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2807,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z948,Z3656,Z948,Z948⟩,⟨Z1518,Z4093,Z1518,Z1518⟩,(R u106 Z2250 106)⟩,⟨⟨Z507,(R u121 Z2944 121),Z507,Z507⟩,⟨(R u6 Z1076 6),Z3854,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1634,Z2394⟩,⟨⟨(R u6 Z641 6),(R u128 Z3308 128),(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u121 Z1260 121),Z3946,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1828,Z2560⟩,⟨⟨(R u1 Z795 1),Z3491,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1404,Z4018,Z1404,Z1404⟩,Z2034,Z2677⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1544199 ok1544199)
