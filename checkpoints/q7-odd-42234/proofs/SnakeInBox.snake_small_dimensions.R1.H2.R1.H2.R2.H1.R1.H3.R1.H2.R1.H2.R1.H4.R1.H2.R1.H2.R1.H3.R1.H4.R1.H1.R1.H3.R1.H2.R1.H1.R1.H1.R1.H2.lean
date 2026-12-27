import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s1835067 : Store4 := (node (node (node (node (node (node (lf 141841429446674) (lf 8255266875) (lf 141841429446674) (lf 141841429446674)) (node (lf 1450033) (lf 128657088397396) (lf 1450033) (lf 1450033)) (lf 128106595147973) (lf 140202699612367)) (node (node (lf 100615582834835) (lf 3490073) (lf 100615582834835) (lf 100615582834835)) (lf 105015642841239) (lf 8781650092566125297862) (lf 130307766132901)) (node (node (lf 12684861589) (lf 3506533) (lf 12684861589) (lf 12684861589)) (lf 106115557138589) (lf 119311441748119) (lf 59930565189709)) (node (node (lf 1368103) (lf 102266661453876) (lf 1368103) (lf 1368103)) (lf 13356277955) (lf 999920078253801626) (lf 9372022478413690945710))) (node (node (node (lf 1695903) (lf 17114710238) (lf 1695903) (lf 1695903)) (node (lf 3959873587) (lf 131956025983066) (lf 3959873587) (lf 3959873587)) (lf 1663051) (lf 123710025179345)) (node (node (lf 84628054252196339615170568) (lf 3424567) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 12416639129) (lf 1080987069898670284) (lf 131407277777095)) (node (node (lf 14966579351) (lf 3424627) (lf 14966579351) (lf 14966579351)) (lf 34638576148511) (lf 48934106603545) (lf 130307900350637)) (node (node (lf 58827831861283) (lf 116560447045686) (lf 58827831861283) (lf 58827831861283)) (lf 55531042054213) (lf 105181121531399715726917660) (lf 1085498367919390896))) (node (node (node (lf 14161240211) (lf 3187075) (lf 14161240211) (lf 14161240211)) (node (lf 33538661834773) (lf 138553901154406) (lf 33538661834773) (lf 33538661834773)) (lf 1053962173398221003) (lf 6778806339)) (node (node (lf 7969822190145161560200) (lf 3211591) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103916399648923) (lf 14430134467) (lf 15638257893)) (node (node (lf 864779649745649816) (lf 1245208) (lf 864779649745649816) (lf 864779649745649816)) (lf 140200551866551) (lf 123709622493385) (lf 1957999)) (node (node (lf 1417261) (lf 125356808634426) (lf 1417261) (lf 1417261)) (lf 1026937276964839618) (lf 139103053717661) (lf 111830139851395718072385586))) (node (node (node (lf 99516339658901) (lf 3195149) (lf 99516339658901) (lf 99516339658901)) (lf 828761849185206420) (lf 8707854109071898132676) (lf 15772442787)) (node (node (lf 120409073868947) (lf 3424599) (lf 120409073868947) (lf 120409073868947)) (lf 68723570860085) (lf 121510599237781) (lf 130307900334251)) (node (node (lf 15235080355) (lf 1474612) (lf 15235080355) (lf 15235080355)) (lf 106115691389105) (lf 52232909840411) (lf 132507192058063)) (node (node (lf 1433647) (lf 139650862661696) (lf 1433647) (lf 1433647)) (lf 127007486173379) (lf 69825364451407) (lf 7986667575)))) (node (node (node (node (lf 13020446866) (lf 114852565098911132447113276) (lf 13020446866) (lf 13020446866)) (node (lf 132503030849709) (lf 119861129461846) (lf 132503030849709) (lf 132503030849709)) (lf 119311039013061) (lf 9371954918371161194702)) (node (node (lf 100615985488019) (lf 3227943) (lf 100615985488019) (lf 100615985488019)) (lf 828762948696850582) (lf 114912858317001) (lf 1062977070778040484)) (node (node (lf 1302559) (lf 3424615) (lf 1302559) (lf 1302559)) (lf 139100905971885) (lf 122609976631495) (lf 62129722662989)) (node (node (lf 1324114368627269666) (lf 117659824472116) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 13624729795) (lf 53332555817045) (lf 132507192107241))) (node (node (node (lf 1543675923) (lf 140203706269886) (lf 1543675923) (lf 1543675923)) (node (lf 12282405043) (lf 126458870415456) (lf 12282405043) (lf 12282405043)) (lf 12175256455500821782594) (lf 123709890961569)) (node (node (lf 101715631349911) (lf 3359035) (lf 101715631349911) (lf 101715631349911)) (lf 12953526425) (lf 5704933443) (lf 131407143297191)) (node (node (lf 53328528793625) (lf 3252619) (lf 53328528793625) (lf 53328528793625)) (lf 69823216672799) (lf 53332287332425) (lf 132507057823949)) (node (node (lf 102816082665643) (lf 125356540198966) (lf 102816082665643) (lf 102816082665643)) (lf 117111478853827) (lf 123709890977949) (lf 1007733))) (node (node (node (lf 46730922074131) (lf 3293443) (lf 46730922074131) (lf 46730922074131)) (node (lf 93091568025196665124454420) (lf 139653681234026) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 5436448837) (lf 6913024035)) (node (node (lf 50031738724379) (lf 3490121) (lf 50031738724379) (lf 50031738724379)) (lf 105015911211163) (lf 8043744303020015894674) (lf 15638257865)) (node (node (lf 1008911880453062808) (lf 105563317338136) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 140200551833759) (lf 119311307448473) (lf 69826572574823)) (node (node (lf 7315234853) (lf 138550948364346) (lf 7315234853) (lf 7315234853)) (lf 56630151028807) (lf 9298167940976811278492) (lf 15168323762))) (node (node (node (lf 810733705035423890) (lf 3326221) (lf 810733705035423890) (lf 810733705035423890)) (lf 34638307680279) (lf 6375989319) (lf 59930162520101)) (node (node (lf 1286173) (lf 3359067) (lf 1286173) (lf 1286173)) (lf 68723570810909) (lf 990910679573217428) (lf 131407411765419)) (node (node (lf 1351717) (lf 1638472) (lf 1351717) (lf 1351717)) (lf 106115557171361) (lf 122610379350227) (lf 140203773485287)) (node (node (lf 7449468967) (lf 123158724870216) (lf 7449468967) (lf 7449468967)) (lf 1035941177416278210) (lf 123710025195735) (lf 1769656)))) (node (node (node (node (lf 1638537) (lf 16980345020) (lf 1638537) (lf 1638537)) (node (lf 131953275027628) (lf 128657222615126) (lf 131953275027628) (lf 131953275027628)) (lf 128107668971721) (lf 9371954918370892693662)) (node (node (lf 819742003801809042) (lf 3244337) (lf 819742003801809042) (lf 819742003801809042)) (lf 35737953558581) (lf 132505178595529) (lf 1892455)) (node (node (lf 10805829787) (lf 3391851) (lf 10805829787) (lf 10805829787)) (lf 9298023808194401697948) (lf 999917878962176198) (lf 68726792429645)) (node (node (lf 127005875364007) (lf 126455917625396) (lf 127005875364007) (lf 127005875364007)) (lf 15235375299) (lf 68725718605909) (lf 132507192074417))) (node (node (node (lf 10134659219) (lf 8523751521) (lf 10134659219) (lf 10134659219)) (node (lf 12550856883) (lf 139653010145376) (lf 12550856883) (lf 12550856883)) (lf 129206375243971) (lf 8302034753247350751392)) (node (node (lf 101715631349909) (lf 3522875) (lf 101715631349909) (lf 101715631349909)) (lf 34638576115755) (lf 5839151123) (lf 1071984270166769830)) (node (node (lf 123705863954589) (lf 3375485) (lf 123705863954589) (lf 123705863954589)) (lf 140200686117051) (lf 123709622509781) (lf 139104127590605)) (node (node (lf 129205167038635) (lf 138550679928886) (lf 129205167038635) (lf 129205167038635)) (lf 125908377182403) (lf 139103053766861) (lf 974947))) (node (node (node (lf 46732801155093) (lf 3449251) (lf 46732801155093) (lf 46732801155093)) (lf 103915996995749) (lf 14832738507) (lf 15504023779)) (node (node (lf 102815008792731) (lf 3375445) (lf 102815008792731) (lf 102815008792731)) (lf 855787295844155546) (lf 102762974726248130400632900) (lf 16175145161)) (node (node (lf 3422904355) (lf 119856968712216) (lf 3422904355) (lf 3422904355)) (lf 9371810785588751483038) (lf 15101272217) (lf 61030076833839)) (node (node (lf 15906218155) (lf 117660629778496) (lf 15906218155) (lf 15906218155)) (lf 12027664488512367419458) (lf 53332690034775) (lf 7852564565))) (node (node (node (lf 954862087519273109) (lf 3293455) (lf 954862087519273109) (lf 954862087519273109)) (lf 93696104730989123407757334) (lf 14966989007) (lf 107598382910851810972958756)) (node (node (lf 6241624093) (lf 3342685) (lf 6241624093) (lf 6241624093)) (lf 106115557187741) (lf 1761367) (lf 1071986469458493610)) (node (node (lf 99517413499043) (lf 1835104) (lf 99517413499043) (lf 99517413499043)) (lf 869299194305118384) (lf 121510733439131) (lf 140203773485231)) (node (node (lf 16040468655) (lf 131954818023496) (lf 16040468655) (lf 16040468655)) (lf 1646665) (lf 123710025162959) (lf 8523849851)))) (node (node (node (node (lf 1679533) (lf 8523735135) (lf 1679533) (lf 1679533)) (node (lf 3691421747) (lf 123159932829786) (lf 3691421747) (lf 3691421747)) (lf 8560226109437932765320) (lf 6510321745)) (node (node (lf 963870386419851410) (lf 3506485) (lf 963870386419851410) (lf 963870386419851410)) (lf 106115288719541) (lf 132506252353741) (lf 108203214755541699262988326)) (node (node (lf 10671579287) (lf 3457393) (lf 10671579287) (lf 10671579287)) (lf 35738356244535) (lf 999917328870719638) (lf 132507057873101)) (node (node (lf 126456052433063) (lf 139650057355316) (lf 126456052433063) (lf 126456052433063)) (lf 55530236715075) (lf 68725987057749) (lf 132506789224625))) (node (node (node (lf 10403111059) (lf 8389533761) (lf 10403111059) (lf 10403111059)) (node (lf 12550824083) (lf 138553766936676) (lf 12550824083) (lf 12550824083)) (lf 129207314800843) (lf 1013430876934635680)) (node (node (lf 6789122479188201341064) (lf 3547567) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105016045559987) (lf 14698586323) (lf 57731273498697)) (node (node (lf 106113677893785) (lf 3359103) (lf 106113677893785) (lf 106113677893785)) (lf 140200686117039) (lf 123709622509769) (lf 8855504637150434525356)) (node (node (lf 129205167022243) (lf 116560715481146) (lf 129205167022243) (lf 129205167022243)) (lf 125908377247941) (lf 123709890928797) (lf 1007699))) (node (node (node (lf 117108257235091) (lf 3383707) (lf 117108257235091) (lf 117108257235091)) (lf 101716973625493) (lf 15906513101) (lf 15772475619)) (node (node (lf 120409073885339) (lf 3490133) (lf 120409073885339) (lf 120409073885339)) (lf 35738222026805) (lf 102762974726248130400518164) (lf 109412288176133265261609002)) (node (node (lf 12013838499) (lf 128653061865496) (lf 12013838499) (lf 12013838499)) (lf 96716463925156082222497824) (lf 52233044189259) (lf 140203907735787)) (node (node (lf 12684992677) (lf 126456722931776) (lf 12684992677) (lf 12684992677)) (lf 118211393167559) (lf 53332690001951) (lf 8523800663))) (node (node (node (lf 30238650343447) (lf 3178773) (lf 30238650343447) (lf 30238650343447)) (lf 101717107957911) (lf 16040714443) (lf 128108474425541)) (node (node (lf 14832345243) (lf 3375461) (lf 14832345243) (lf 14832345243)) (lf 139100906021045) (lf 103367511405016791359471638) (lf 62129722712165)) (node (node (lf 98967590576290) (lf 1966192) (lf 98967590576290) (lf 98967590576290)) (lf 869298094524989600) (lf 122610245001371) (lf 9372026984762366017710)) (node (node (lf 12819226791) (lf 119860995244116) (lf 12819226791) (lf 12819226791)) (lf 99135754527523827993837576) (lf 140202833862815) (lf 8523833451))))) (node (node (node (node (node (lf 1335443) (lf 8255135803) (lf 1335443) (lf 1335443)) (node (lf 1369129474381430828) (lf 131955623329876) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 119311039013063) (lf 140202699612319)) (node (node (lf 100615985504407) (lf 3522841) (lf 100615985504407) (lf 100615985504407)) (lf 105015642742935) (lf 1712209) (lf 128108474179749)) (node (node (lf 14832345237) (lf 3539301) (lf 14832345237) (lf 14832345237)) (lf 139101174472885) (lf 122610110881991) (lf 59930565189677)) (node (node (lf 56628003266595) (lf 105565196386356) (lf 56628003266595) (lf 56628003266595)) (lf 13624713411) (lf 990912328639266970) (lf 1974385))) (node (node (node (lf 1695919) (lf 17114710206) (lf 1695919) (lf 1695919)) (node (lf 3691405347) (lf 138553095848026) (lf 3691405347) (lf 3691405347)) (lf 58829979623499) (lf 123710025179297)) (node (node (lf 88520954929301) (lf 3473719) (lf 88520954929301) (lf 88520954929301)) (lf 106115288703129) (lf 1728595) (lf 131407277777063)) (node (node (lf 14966841503) (lf 3473779) (lf 14966841503) (lf 14966841503)) (lf 69823216705591) (lf 53332287348809) (lf 139104127639757)) (node (node (lf 10994520702001000833058) (lf 117659958689846) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55531042086981) (lf 123709890978005) (lf 1085498367650955440))) (node (node (node (lf 7748434236364146507923) (lf 3195139) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593337380) (lf 139653412798566) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1053962173263995074) (lf 6778806307)) (node (node (lf 1269787) (lf 3375433) (lf 1269787) (lf 1269787)) (lf 103916399583387) (lf 14430134419) (lf 128108608659657)) (node (node (lf 1008894837821505688) (lf 98966247473176) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 140200551866543) (lf 15101272277) (lf 62129856929895)) (node (node (lf 3020251173) (lf 126456320278586) (lf 3020251173) (lf 3020251173)) (lf 1026937276964864197) (lf 9298167940976811344076) (lf 1859795))) (node (node (node (lf 117108525703317) (lf 3244301) (lf 117108525703317) (lf 117108525703317)) (lf 846776247694688404) (lf 1695823) (lf 8634112179769926238370)) (node (node (lf 837756402579759250) (lf 3473751) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723570860077) (lf 119311307415701) (lf 130307900137643)) (node (node (lf 12013887651) (lf 1490998) (lf 12013887651) (lf 12013887651)) (lf 106115691389089) (lf 104576584825608357357961290) (lf 132507192058031)) (node (node (lf 3288719399) (lf 116561655005256) (lf 3288719399) (lf 3288719399)) (lf 127008023044291) (lf 69825364451359) (lf 15638143161)))) (node (node (node (node (lf 17716936713) (lf 139104127525053) (lf 17716936713) (lf 17716936713)) (node (lf 132504104607919) (lf 123159664394326) (lf 132504104607919) (lf 132504104607919)) (lf 128107132035269) (lf 8265145767599913156766)) (node (node (lf 118208171532435) (lf 3162411) (lf 118208171532435) (lf 118208171532435)) (lf 855785096552431766) (lf 123709085573325) (lf 1044961022799544484)) (node (node (lf 2080595991) (lf 3457383) (lf 2080595991) (lf 2080595991)) (lf 139100905971869) (lf 122609976631447) (lf 62129722662957)) (node (node (lf 100617059360931) (lf 119858847760436) (lf 100617059360931) (lf 100617059360931)) (lf 14161600707) (lf 68725987057755) (lf 132507192107217))) (node (node (node (lf 1812127763) (lf 8523849841) (lf 1812127763) (lf 1812127763)) (node (lf 12550840499) (lf 128657893703776) (lf 12550840499) (lf 12550840499)) (lf 113813212455107) (lf 123709890896033)) (node (node (lf 119307817394327) (lf 3391803) (lf 119307817394327) (lf 119307817394327)) (lf 864792845495992472) (lf 5704933395) (lf 1071984270166999238)) (node (node (lf 53330676293657) (lf 3449251) (lf 53330676293657) (lf 53330676293657)) (lf 106115691405495) (lf 53332287332377) (lf 132507057823917)) (node (node (lf 129204361732267) (lf 126456051843126) (lf 129204361732267) (lf 129204361732267)) (lf 125907571876035) (lf 121510733455565) (lf 958563))) (node (node (node (lf 46731190509587) (lf 3326211) (lf 46731190509587) (lf 46731190509587)) (node (lf 103916265447603) (lf 138554572243056) (lf 103916265447603) (lf 103916265447603)) (lf 6241755205) (lf 7181459523)) (node (node (lf 32437673615379) (lf 3195211) (lf 32437673615379) (lf 32437673615379)) (lf 102816351084699) (lf 1744981) (lf 16175145189)) (node (node (lf 2617548835) (lf 109961363914776) (lf 2617548835) (lf 2617548835)) (lf 7084410014100092207262) (lf 14564368537) (lf 62129856897071)) (node (node (lf 11879686315) (lf 139650460008506) (lf 11879686315) (lf 11879686315)) (lf 56630687899719) (lf 9298154428528259072156) (lf 8389566565))) (node (node (node (lf 954848893111279762) (lf 3162383) (lf 954848893111279762) (lf 954848893111279762)) (lf 93696104730989123407855654) (lf 7449862223) (lf 55531981545509)) (node (node (lf 6241361947) (lf 3391835) (lf 6241361947) (lf 6241361947)) (lf 95509714830349899919622172) (lf 972894631594852500) (lf 129207851638955)) (node (node (lf 55528894275619) (lf 1736788) (lf 55528894275619) (lf 55528894275619)) (lf 106115557105825) (lf 122610379350219) (lf 131407411994831)) (node (node (lf 11879702699) (lf 125357748158536) (lf 11879702699) (lf 11879702699)) (lf 1035945575462789314) (lf 123710025195727) (lf 15571026104)))) (node (node (node (node (lf 147339658756124) (lf 139104060407996) (lf 147339658756124) (lf 147339658756124)) (node (lf 131954281685166) (lf 131955757547606) (lf 131954281685166) (lf 131954281685166)) (lf 128107132035209) (lf 9371950412022486253726)) (node (node (lf 963857191877664914) (lf 3375413) (lf 963857191877664914) (lf 963857191877664914)) (lf 31339772813337) (lf 132506252353743) (lf 61029808365607)) (node (node (lf 10805829783) (lf 3441003) (lf 10805829783) (lf 10805829783)) (lf 9298023808194401632412) (lf 999917878962176150) (lf 68726792429613)) (node (node (lf 100067236438178) (lf 128654940913716) (lf 100067236438178) (lf 100067236438178)) (lf 8338874188302428700867) (lf 51133398294557) (lf 132507057856721))) (node (node (node (lf 10403094675) (lf 8523751489) (lf 10403094675) (lf 10403094675)) (node (lf 12282388643) (lf 126459138850916) (lf 12282388643) (lf 12282388643)) (lf 129207314784459) (lf 1013431976714764448)) (node (node (lf 119307817394325) (lf 3277117) (lf 119307817394325) (lf 119307817394325)) (lf 94905178124558541550665770) (lf 6107586627) (lf 1071983720075411622)) (node (node (lf 106113677910169) (lf 3391869) (lf 106113677910169) (lf 106113677910169)) (lf 106115691372719) (lf 119311441764553) (lf 139104127590573)) (node (node (lf 102816082649251) (lf 139650191573046) (lf 102816082649251) (lf 102816082649251)) (lf 117111747322053) (lf 139103053766813) (lf 974931))) (node (node (node (lf 46732801187861) (lf 3482023) (lf 46732801187861) (lf 46732801187861)) (lf 103915996995733) (lf 15906480331) (lf 15772459235)) (node (node (lf 120407194837147) (lf 3391829) (lf 120407194837147) (lf 120407194837147)) (lf 846779546229620890) (lf 102762089264516544363790356) (lf 1080992019110461640)) (node (node (lf 6644129827) (lf 123155503644696) (lf 6644129827) (lf 6644129827)) (lf 9371810785588483047582) (lf 14564270233) (lf 69826438291535)) (node (node (lf 11879686309) (lf 119859653066816) (lf 11879686309) (lf 11879686309)) (lf 113812943986883) (lf 69825498701915) (lf 7852564533))) (node (node (node (lf 1237015) (lf 3326223) (lf 1237015) (lf 1237015)) (lf 93696104730988573316399126) (lf 16040730831) (lf 107598678058756990325784612)) (node (node (lf 10805813403) (lf 3318163) (lf 10805813403) (lf 10805813403)) (lf 139101174472891) (lf 47834326425623) (lf 1062978719843958954)) (node (node (lf 125905692565667) (lf 1867876) (lf 125905692565667) (lf 125905692565667)) (lf 869299194305118368) (lf 121510733373595) (lf 140203773452495)) (node (node (lf 11745452199) (lf 138551887888456) (lf 11745452199) (lf 11745452199)) (lf 57729259987013) (lf 140202833862871) (lf 8389615723)))) (node (node (node (node (lf 13691617436) (lf 8523604031) (lf 13691617436) (lf 13691617436)) (node (lf 3959857203) (lf 125358956118106) (lf 3959857203) (lf 3959857203)) (lf 8560262138234951729288) (lf 123710025212121)) (node (node (lf 1253401) (lf 3522869) (lf 1253401) (lf 1253401)) (lf 101717107974297) (lf 132506252353737) (lf 131407277777123)) (node (node (lf 12819095707) (lf 3482023) (lf 12819095707) (lf 12819095707)) (lf 69823350956091) (lf 1777753) (lf 132507057873069)) (node (node (lf 1400875) (lf 102266795671606) (lf 1400875) (lf 1400875)) (lf 55531042021443) (lf 53332555767837) (lf 1085498367919587536))) (node (node (node (lf 12013723795) (lf 8389402689) (lf 12013723795) (lf 12013723795)) (node (lf 6863008549520194945170) (lf 139653278580836) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 129207314768067) (lf 1859683)) (node (node (lf 7969714099905612644488) (lf 3457347) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105016045559979) (lf 14295916739) (lf 62129454243913)) (node (node (lf 123705863938201) (lf 3383707) (lf 123705863938201) (lf 123705863938201)) (lf 140200686117023) (lf 15101272279) (lf 9298240007368015970476)) (node (node (lf 837765199746654370) (lf 117660227125306) (lf 837765199746654370) (lf 837765199746654370)) (lf 954875284611965122) (lf 139103322218701) (lf 811091))) (node (node (node (lf 99516339626131) (lf 3178761) (lf 99516339626131) (lf 99516339626131)) (lf 103915996881045) (lf 14832738501) (lf 15504007363)) (node (node (lf 102815008776339) (lf 3539285) (lf 102815008776339) (lf 102815008776339)) (lf 68723839311931) (lf 119311307530437) (lf 131407546245347)) (node (node (lf 15235063971) (lf 131951596797976) (lf 15235063971) (lf 15235063971)) (lf 106115691421881) (lf 51133398212635) (lf 132507192090831)) (node (node (lf 15906218149) (lf 128655746220096) (lf 15906218149) (lf 15906218149)) (lf 127007486189767) (lf 52232909938767) (lf 8523800631))) (node (node (node (lf 47832447000599) (lf 3277077) (lf 47832447000599) (lf 47832447000599)) (lf 105015777091751) (lf 14966972615) (lf 128108474425509)) (node (node (lf 10805813397) (lf 3391845) (lf 10805813397) (lf 10805813397)) (lf 139100906021037) (lf 103367511432038939215052822) (lf 68727060930667)) (node (node (lf 125355869642914) (lf 2064508) (lf 125355869642914) (lf 125355869642914)) (lf 5033730115) (lf 120410684874907) (lf 8855513644349823500462)) (node (node (lf 16040452263) (lf 123159530176596) (lf 16040452263) (lf 16040452263)) (lf 99135754527527676485877768) (lf 122610245099727) (lf 8523833435))))) (node (node (node (node (node (lf 1597587) (lf 2072701) (lf 1597587) (lf 1597587)) (node (lf 1369155862660497452) (lf 138552693194836) (lf 1369155862660497452) (lf 1369155862660497452)) (lf 128107132035271) (lf 140202699579599)) (node (node (lf 118208171548823) (lf 3522847) (lf 118208171548823) (lf 118208171548823)) (lf 855785096552530086) (lf 62128917192777) (lf 130307497435301)) (node (node (lf 14832607389) (lf 3359079) (lf 14832607389) (lf 14832607389)) (lf 139101174472877) (lf 122610110881943) (lf 68726792478765)) (node (node (lf 56628540137507) (lf 109963242962996) (lf 56628540137507) (lf 56628540137507)) (lf 14161584323) (lf 999919527894007962) (lf 62129856946257))) (node (node (node (lf 13825851550) (lf 17114579134) (lf 13825851550) (lf 13825851550)) (node (lf 3959840803) (lf 139652607492186) (lf 3959840803) (lf 3959840803)) (lf 58829979639883) (lf 123710025113761)) (node (node (lf 101715094462613) (lf 3506487) (lf 101715094462613) (lf 101715094462613)) (lf 12953526453) (lf 5839167571) (lf 128108608413863)) (node (node (lf 8191210140627843104918) (lf 3506547) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823216705583) (lf 53332287348761) (lf 139104127639725)) (node (node (lf 10994736874783114616866) (lf 119858981978166) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 11953940561512800755778) (lf 123709890977997) (lf 1085497268139327664))) (node (node (node (lf 1220629) (lf 3219847) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593337364) (lf 131957099724906) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1679437) (lf 7181492323)) (node (node (lf 50029859676187) (lf 3408201) (lf 50029859676187) (lf 50029859676187)) (lf 105015911276715) (lf 14698569923) (lf 16175145191)) (node (node (lf 1008911880453079196) (lf 100065759117336) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 140200551866527) (lf 123709622493337) (lf 69826572574827)) (node (node (lf 4094009387) (lf 128655343566906) (lf 4094009387) (lf 4094009387)) (lf 1630279) (lf 8265136760400524181660) (lf 1859763))) (node (node (node (lf 117110136316053) (lf 3260685) (lf 117110136316053) (lf 117110136316053)) (lf 846777897163456660) (lf 6375989323) (lf 1876069)) (node (node (lf 981871590655615122) (lf 3490135) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723839311925) (lf 121510330671253) (lf 131407411962059)) (node (node (lf 15235113123) (lf 1523770) (lf 15235113123) (lf 15235113123)) (lf 106115691323553) (lf 104576584825608357357961242) (lf 140203907735759)) (node (node (lf 4228243499) (lf 117661166649416) (lf 4228243499) (lf 4228243499)) (lf 127008023109831) (lf 69825364418639) (lf 1900760)))) (node (node (node (node (lf 17717329929) (lf 16980476124) (lf 17717329929) (lf 17717329929)) (node (lf 132504104607917) (lf 125358687682646) (lf 132504104607917) (lf 132504104607917)) (lf 128107668906181) (lf 9371954918371161194654)) (node (node (lf 118209782145171) (lf 3309867) (lf 118209782145171) (lf 118209782145171)) (lf 855784546461073558) (lf 132505178595533) (lf 1062975421309026468)) (node (node (lf 6375596055) (lf 3506535) (lf 6375596055) (lf 6375596055)) (lf 7084401006900703232156) (lf 118211661586583) (lf 68727060930637)) (node (node (lf 127005338427555) (lf 123157382692916) (lf 127005338427555) (lf 127005338427555)) (lf 15235342531) (lf 53332555816989) (lf 132507192107185))) (node (node (node (lf 3422740499) (lf 8523849825) (lf 3422740499) (lf 3422740499)) (node (lf 12148170915) (lf 131956428636256) (lf 12148170915) (lf 12148170915)) (lf 120410416455883) (lf 123709622460577)) (node (node (lf 101715094462601) (lf 3440955) (lf 101715094462601) (lf 101715094462601)) (lf 1531963) (lf 6107619411) (lf 1071984270166999206)) (node (node (lf 88521357631641) (lf 3187075) (lf 88521357631641) (lf 88521357631641)) (lf 106115691405487) (lf 48933972287513) (lf 139104396091597)) (node (node (lf 102815948431523) (lf 128655075131446) (lf 102815948431523) (lf 102815948431523)) (lf 117111747289283) (lf 139103053766869) (lf 958547))) (node (node (node (lf 46732801122323) (lf 3350935) (lf 46732801122323) (lf 46732801122323)) (node (lf 101716973740197) (lf 139654083887216) (lf 101716973740197) (lf 101716973740197)) (lf 14027432139) (lf 7181459491)) (node (node (lf 50031738740763) (lf 3293515) (lf 50031738740763) (lf 50031738740763)) (lf 855787295844221098) (lf 51133264076883) (lf 132506789388489)) (node (node (lf 2885984291) (lf 116558433779736) (lf 2885984291) (lf 2885984291)) (lf 9371810785588751548590) (lf 15101272265) (lf 69826438324327)) (node (node (lf 11611234469) (lf 109964048269376) (lf 11611234469) (lf 11611234469)) (lf 56630687883331) (lf 9298167940976408625308) (lf 8389566549))) (node (node (node (lf 954862087250813074) (lf 3211535) (lf 954862087250813074) (lf 954862087250813074)) (lf 93696104730989123407855638) (lf 14027448523) (lf 107598678076773038304280644)) (node (node (lf 4093878293) (lf 3440987) (lf 4093878293) (lf 4093878293)) (lf 106115557187765) (lf 990909030104334484) (lf 1071986469458690250)) (node (node (lf 55528894341157) (lf 1753174) (lf 55528894341157) (lf 55528894341157)) (lf 106115288670369) (lf 122610379350171) (lf 131407411994799)) (node (node (lf 11879702695) (lf 126457259802696) (lf 11879702695) (lf 11879702695)) (lf 1035945575865450695) (lf 140202833862875) (lf 15571026104)))) (node (node (node (node (lf 1417373) (lf 139104060407996) (lf 1417373) (lf 1417373)) (node (lf 131954281685164) (lf 138552827412566) (lf 131954281685164) (lf 131954281685164)) (lf 8560262142083443769540) (lf 1843297)) (node (node (lf 963870386017198226) (lf 3391797) (lf 963870386017198226) (lf 963870386017198226)) (lf 35737953558553) (lf 123709085556937) (lf 108203214782563847118798918)) (node (node (lf 12819112095) (lf 3457387) (lf 12819112095) (lf 12819112095)) (lf 9298023808193998979228) (lf 972895731106496662) (lf 132507057873125)) (node (node (lf 126455515504802) (lf 131953475846196) (lf 126455515504802) (lf 126455515504802)) (lf 1613893) (lf 68725718605901) (lf 132507057856689))) (node (node (node (lf 12013707411) (lf 8523620417) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 128658162139236) (lf 12282388627) (lf 12282388627)) (lf 120410416439491) (lf 1013431976714698912)) (node (node (lf 119309428007061) (lf 3350935) (lf 119309428007061) (lf 119309428007061)) (lf 94905178124558541550665754) (lf 6107586579) (lf 1908841)) (node (node (lf 123705863954585) (lf 3416479) (lf 123705863954585) (lf 123705863954585)) (lf 106115691372703) (lf 14564384981) (lf 9298240007368016167116)) (node (node (lf 129204361715875) (lf 105565599039546) (lf 129204361715875) (lf 129204361715875)) (lf 125907840344261) (lf 123709890928845) (lf 974899))) (node (node (node (lf 10182836931263069331474) (lf 3514795) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 103916265447589) (lf 14027432133) (lf 15369789635)) (node (node (lf 102814874558611) (lf 3424597) (lf 102814874558611) (lf 102814874558611)) (lf 855786745484361882) (lf 102762974726248130400632852) (lf 1925227)) (node (node (lf 11208532131) (lf 125354526933016) (lf 11208532131) (lf 11208532131)) (lf 9371806279240076607646) (lf 8265118743802991411352) (lf 69826438291503)) (node (node (lf 12685025453) (lf 123158187999296) (lf 12685025453) (lf 12685025453)) (lf 118210990497987) (lf 53332690001999) (lf 7852433461))) (node (node (node (lf 30238247673875) (lf 3490067) (lf 30238247673875) (lf 30238247673875)) (lf 105015777091763) (lf 13893198023) (lf 107598678076773038304034852)) (node (node (lf 10537361557) (lf 3514795) (lf 10537361557) (lf 10537361557)) (lf 103916399665325) (lf 103367511432038939215151174) (lf 1071985919098699946)) (node (node (lf 125906229436579) (lf 1884262) (lf 125906229436579) (lf 125906229436579)) (lf 869299194305052832) (lf 122610245066955) (lf 140203773452463)) (node (node (lf 12819226795) (lf 139651399532616) (lf 12819226795) (lf 12819226795)) (lf 40136939708425) (lf 123710025162911) (lf 8389615707)))) (node (node (node (node (lf 148439304618014) (lf 115457101795695841518534718) (lf 148439304618014) (lf 148439304618014)) (node (lf 3557187619) (lf 126458467762266) (lf 3557187619) (lf 3557187619)) (lf 8560262142083443769480) (lf 123710025212113)) (node (node (lf 13745439023113) (lf 3359031) (lf 13745439023113) (lf 13745439023113)) (lf 12416639157) (lf 1008921229322191048) (lf 128108608643271)) (node (node (lf 14966579355) (lf 3359091) (lf 14966579355) (lf 14966579355)) (lf 35738356211743) (lf 53332287348821) (lf 139104127639781)) (node (node (lf 58827831877675) (lf 105565330604086) (lf 58827831877675) (lf 58827831877675)) (lf 46734412161093) (lf 68725718556749) (lf 1085498367919587504))) (node (node (node (lf 14161207443) (lf 7584096321) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 128658296356966) (lf 1482805) (lf 1482805)) (lf 981897982156300482) (lf 6913040483)) (node (node (lf 7969822186296669536392) (lf 3490115) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105016045559963) (lf 14295916691) (lf 62129454227529)) (node (node (lf 123708011454621) (lf 3408255) (lf 123708011454621) (lf 123708011454621)) (lf 105015911309487) (lf 14564384969) (lf 9298226494919463764140)) (node (node (lf 1053937981860438178) (lf 119859250413626) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1026932878649893058) (lf 139103322218653) (lf 811059))) (node (node (node (lf 117108525670547) (lf 3227913) (lf 117108525670547) (lf 117108525670547)) (lf 846777897163571364) (lf 15906480325) (lf 15504007331)) (node (node (lf 120407194820755) (lf 3359063) (lf 120407194820755) (lf 120407194820755)) (lf 33539064504365) (lf 121510330785941) (lf 131407546245323)) (node (node (lf 11476983971) (lf 138548666662936) (lf 11476983971) (lf 11476983971)) (lf 106115691421873) (lf 52232909905995) (lf 132507192090799)) (node (node (lf 15906349229) (lf 131954281152576) (lf 15906349229) (lf 15906349229)) (lf 127008023060679) (lf 69825364451415) (lf 7986798679))) (node (node (node (lf 47832446984211) (lf 3375385) (lf 47832446984211) (lf 47832446984211)) (lf 105015777091735) (lf 16040714439) (lf 130307497681093)) (node (node (lf 12684894365) (lf 3424613) (lf 12684894365) (lf 12684894365)) (lf 139100906021021) (lf 103367511432038389123694614) (lf 62129722712109)) (node (node (lf 125356406513826) (lf 2080894) (lf 125356406513826) (lf 125356406513826)) (lf 5570617411) (lf 999920078253867210) (lf 9372026984762365821102)) (node (node (lf 16040583343) (lf 125358553464916) (lf 16040583343) (lf 16040583343)) (lf 114912455614661) (lf 140202699612375) (lf 8523833403))))) (node (node (node (node (node (lf 1597603) (lf 8389501021) (lf 1597603) (lf 1597603)) (node (lf 106114751783085) (lf 139652204838996) (lf 106114751783085) (lf 106114751783085)) (lf 128107668906183) (lf 140202699579551)) (node (node (lf 118209782161559) (lf 3178789) (lf 118209782161559) (lf 118209782161559)) (lf 855785096552530070) (lf 12396716473473078771788) (lf 1062977070778040516)) (node (node (lf 8117414157133615939732) (lf 3408231) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139101174472861) (lf 119311441649815) (lf 68727060930661)) (node (node (lf 56628540203047) (lf 116560312827956) (lf 56628540203047) (lf 56628540203047)) (lf 15235326147) (lf 1810525) (lf 111225344864161882050265136))) (node (node (node (lf 1204243) (lf 140203706269886) (lf 1204243) (lf 1204243)) (node (lf 3959840787) (lf 125359358771296) (lf 3959840787) (lf 3959840787)) (lf 58829979607107) (lf 123709890961617)) (node (node (lf 119307280507029) (lf 3522871) (lf 119307280507029) (lf 119307280507029)) (lf 12416622745) (lf 6107603027) (lf 131407143526599)) (node (node (lf 1318945) (lf 3539315) (lf 1318945) (lf 1318945)) (lf 69823216705567) (lf 48934106505241) (lf 139104396091621)) (node (node (lf 96218878664867) (lf 123157516910646) (lf 96218878664867) (lf 96218878664867)) (lf 112713432342723) (lf 139103322218715) (lf 974965))) (node (node (node (lf 29138736029715) (lf 3227907) (lf 29138736029715) (lf 29138736029715)) (node (lf 93091568007182266614972436) (lf 138554169589866) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 5167996997) (lf 6913024067)) (node (node (lf 32437539397651) (lf 3457353) (lf 32437539397651) (lf 32437539397651)) (lf 105015911276699) (lf 14698569875) (lf 132506789404873)) (node (node (lf 1008911880453079192) (lf 102264782405656) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 140200551833775) (lf 14564368585) (lf 62129856929839)) (node (node (lf 3288703013) (lf 131953878499386) (lf 3288703013) (lf 3288703013)) (lf 56629748359235) (lf 9298167940976811344028) (lf 1728691))) (node (node (node (lf 117110136348821) (lf 3293453) (lf 117110136348821) (lf 117110136348821)) (lf 1499191) (lf 7449731147) (lf 59930162520133)) (node (node (lf 981886983818403986) (lf 3539287) (lf 981886983818403986) (lf 981886983818403986)) (lf 68723839311917) (lf 990910679573217476) (lf 131407411962027)) (node (node (lf 8338730055520019054755) (lf 1572928) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115557171377) (lf 104576584825607806998102042) (lf 140203907735727)) (node (node (lf 4228243495) (lf 119860189937736) (lf 4228243495) (lf 4228243495)) (lf 963883583378350274) (lf 69825364418591) (lf 1900728)))) (node (node (node (node (lf 1245321) (lf 16980476092) (lf 1245321) (lf 1245321)) (node (lf 105564995961004) (lf 126458199326806) (lf 105564995961004) (lf 105564995961004)) (lf 128106595131529) (lf 9371954918371161129118)) (node (node (lf 118209782210711) (lf 3211569) (lf 118209782210711) (lf 118209782210711)) (lf 1515577) (lf 123709085573321) (lf 1062977070777794724)) (node (node (lf 86441664369572614550798358) (lf 3359083) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 9298023808194401697964) (lf 122609976533143) (lf 68727060930605)) (node (node (lf 127005875298467) (lf 125356405981236) (lf 127005875298467) (lf 127005875298467)) (lf 14161633475) (lf 51133398294605) (lf 132507192074449))) (node (node (node (lf 82814444134824463330082835) (lf 8523849793) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12148170899) (lf 138553498501216) (lf 12148170899) (lf 12148170899)) (lf 120410282221763) (lf 1013431976714764496)) (node (node (lf 119309428007063) (lf 3506491) (lf 119309428007063) (lf 119309428007063)) (lf 33539064487963) (lf 5839151171) (lf 1044962122311188646)) (node (node (lf 106113677910173) (lf 3219847) (lf 106113677910173) (lf 106113677910173)) (lf 106115691405471) (lf 53332287234073) (lf 139104396091565)) (node (node (lf 129204227498147) (lf 131953610063926) (lf 129204227498147) (lf 129204227498147)) (lf 125907840311491) (lf 121510733455517) (lf 958515))) (node (node (node (lf 46731190542357) (lf 3416479) (lf 46731190542357) (lf 46731190542357)) (node (lf 101716973740181) (lf 139654889193596) (lf 101716973740181) (lf 101716973740181)) (lf 13758980293) (lf 106993846205060452603936802)) (node (node (lf 50031738707987) (lf 3342673) (lf 50031738707987) (lf 50031738707987)) (lf 855787295844221082) (lf 48933972369429) (lf 15638241481)) (node (node (lf 3422871587) (lf 117657945423896) (lf 3422871587) (lf 3422871587)) (lf 9371810785588751548574) (lf 123709622395033) (lf 61030076833871)) (node (node (lf 12684992683) (lf 116561118134336) (lf 12684992683) (lf 12684992683)) (lf 56630687948871) (lf 1826911) (lf 8389566517))) (node (node (node (lf 954862087519248530) (lf 3244303) (lf 954862087519248530) (lf 954862087519248530)) (lf 93696104703966975552176150) (lf 14027448519) (lf 107598678076773038304280612)) (node (node (lf 6241361941) (lf 3490139) (lf 6241361941) (lf 6241361941)) (lf 106115557187757) (lf 990910679573102740) (lf 1071986469458690218)) (node (node (lf 1315106069726666786) (lf 1785946) (lf 1315106069726666786) (lf 1315106069726666786)) (lf 7121298999747529801888) (lf 121510733439179) (lf 140203773485263)) (node (node (lf 12819243183) (lf 128656283091016) (lf 12819243183) (lf 12819243183)) (lf 1035945575865442498) (lf 123710025195679) (lf 15571026104)))) (node (node (node (node (lf 1679517) (lf 2089087) (lf 1679517) (lf 1679517)) (node (lf 1466419) (lf 139652339056726) (lf 1466419) (lf 1466419)) (lf 7969930299079227113608) (lf 6510338141)) (node (node (lf 963870386419859607) (lf 3473717) (lf 963870386419859607) (lf 963870386419859607)) (lf 35737953542169) (lf 132505178579145) (lf 108203214782563847118798886)) (node (node (lf 14966595743) (lf 3285391) (lf 14966595743) (lf 14966595743)) (lf 1564735) (lf 999917878962077846) (lf 139104396091627)) (node (node (lf 126456052375714) (lf 138550545711156) (lf 126456052375714) (lf 126456052375714)) (lf 46734143692867) (lf 53332555767885) (lf 132507057660081))) (node (node (node (lf 14161191059) (lf 8389533793) (lf 14161191059) (lf 14161191059)) (node (lf 12550824099) (lf 131956697071716) (lf 12550824099) (lf 12550824099)) (lf 129206509461699) (lf 1013431976446263456)) (node (node (lf 101715631349897) (lf 3408193) (lf 101715631349897) (lf 101715631349897)) (lf 94905178115550791936065562) (lf 14430150867) (lf 62129454243941)) (node (node (lf 123708011454623) (lf 3441021) (lf 123708011454623) (lf 123708011454623)) (lf 140200686117047) (lf 119311441764505) (lf 9298240007368016167084)) (node (node (lf 129205167055019) (lf 109963645616186) (lf 129205167055019) (lf 129205167055019)) (lf 125908377215173) (lf 139103322218709) (lf 1007715))) (node (node (node (lf 10182981046451145187346) (lf 3547567) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 103916265447573) (lf 14832771277) (lf 15369789603)) (node (node (lf 120407060603027) (lf 3473749) (lf 120407060603027) (lf 120407060603027)) (lf 1548349) (lf 102762974708232082422267924) (lf 109412288176133265261609034)) (node (node (lf 11476967587) (lf 126454038577176) (lf 11476967587) (lf 11476967587)) (lf 1581121) (lf 1794139) (lf 132507192090855)) (node (node (lf 15906250925) (lf 125357211287616) (lf 15906250925) (lf 15906250925)) (lf 127007083520195) (lf 69825498701911) (lf 8523800679))) (node (node (node (lf 47830433718291) (lf 3522835) (lf 47830433718291) (lf 47830433718291)) (lf 101717107957927) (lf 14966972619) (lf 130307766132963)) (node (node (lf 12684861595) (lf 3342691) (lf 12684861595) (lf 12684861595)) (lf 103916399665309) (lf 103367511432038939215151126) (lf 1941613)) (node (node (lf 125906229502117) (lf 1917034) (lf 125906229502117) (lf 125906229502117)) (lf 869299194036617376) (lf 122610245066907) (lf 9372026984762366017742)) (node (node (lf 16040452267) (lf 117661971955796) (lf 16040452267) (lf 16040452267)) (lf 99135754527527676485877828) (lf 140202833862863) (lf 8389615675)))) (node (node (node (node (lf 1433759) (lf 140203773386943) (lf 1433759) (lf 1433759)) (node (lf 3557187603) (lf 128657491050586) (lf 3557187603) (lf 3557187603)) (lf 8560262142083443753096) (lf 123710025212065)) (node (node (lf 84628054252200188107210772) (lf 3408183) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12953526455) (lf 1080978823360118984) (lf 128108608643239)) (node (node (lf 12819095703) (lf 3391859) (lf 12819095703) (lf 12819095703)) (lf 69823350956087) (lf 48934106603593) (lf 130307900350669)) (node (node (lf 58827831894059) (lf 109963377180726) (lf 58827831894059) (lf 58827831894059)) (lf 55530505183301) (lf 68725718556701) (lf 8892402629997261095088))) (node (node (node (lf 12013756563) (lf 3162371) (lf 12013756563) (lf 12013756563)) (node (lf 33538661834789) (lf 131956831289446) (lf 33538661834789) (lf 33538661834789)) (lf 1053955576194228418) (lf 7181475939)) (node (node (lf 7969822190145161576584) (lf 3342661) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103916399648939) (lf 14698602707) (lf 132506789404901)) (node (node (lf 123708011454617) (lf 3441023) (lf 123708011454617) (lf 123708011454617)) (lf 105015911309471) (lf 14564384921) (lf 9298240007367613317292)) (node (node (lf 1053944579064430763) (lf 123157785346106) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1026937276696404162) (lf 139103053717709) (lf 679987))) (node (node (node (lf 117110136283283) (lf 3178765) (lf 117110136283283) (lf 117110136283283)) (lf 846777897163571348) (lf 15906611405) (lf 15772442819)) (node (node (lf 120409073901723) (lf 3408215) (lf 120409073901723) (lf 120409073901723)) (lf 33539064504349) (lf 121510599237829) (lf 131407546245291)) (node (node (lf 12013854883) (lf 139648178307096) (lf 12013854883) (lf 12013854883)) (lf 106115691421857) (lf 52232909905947) (lf 140203907735783)) (node (node (lf 8707709976289488486564) (lf 138551351017536) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 118211393151171) (lf 52232909938719) (lf 7986798647))) (node (node (node (lf 47832447049751) (lf 3408153) (lf 47832447049751) (lf 47832447049751)) (lf 101717107859607) (lf 16040845519) (lf 130307766132933)) (node (node (lf 14832378013) (lf 3457381) (lf 14832378013) (lf 14832378013)) (lf 106115557138605) (lf 122610110882003) (lf 68726792478821)) (node (node (lf 125356406571173) (lf 100067638165556) (lf 125356406571173) (lf 125356406571173)) (lf 97322144410151951708749891) (lf 999920078253867162) (lf 9372026984762097385646)) (node (node (lf 8781505959783715651750) (lf 126458065109076) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119310502125765) (lf 122610245099679) (lf 8255266907))))))
set_option maxRecDepth 524288 in
private def p1835067 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x309e32c86ec984b239447a88a4984702d405780429843000c0028662983f237c49a891e983b1f7425283cb074213d454f84d091bb1f8446e4c1b8faa2faa46ec07b09ed216646887e100f6216446e84f69827304c1224c198742134260bc5870c69305625284d098272dec4494c11898e038a5b2cb650cdd303e25284d4981b063c3594c0b831e1aba604c5a71021301e21f8584980b198c3e44c038e9a1a52428c80910a223f2600c29d045209725ffc74d0d2d2ff61cf866c97f71bfc4044bf9863209b25fbc63f0e020e8c3364bf58d8a1f9a43ec89d127621f25f9c80104421f021fac4f907ea0282421c92f10852186430801c97e308641364b3d80a22cf25f7c0471551217e42f801297db173c31a4beb894a2fa602884d497cf0e843364841961219b241fc841107d2f961e584f497c701441224be187422f7e3368b0709a12cd625f8b3497bb06740d085650ac603240678427084629c2188c383089e0f02187c311002a0c3a5edc15504fe09825ecc4b90afd2cae5eb8b0d0e5a2caa5ebc811101e17045ae4b5f89322d7a5eac03b01212c361838b0c97a7116422a868697a31d8c0c686ac979b2f342dd873110192f365978bcc979f04f42de8632979b203440785bd16192f2e55b843c97932084412833b15952e361f28b8c978f117c00d85bd0e792f1622d83ba978713041f18bc10d5614643b18761011e00925e0c00707c62efe3558bbd8d5e1d8c0c94bbb944e14ec5064bb9977227a429d89e4977314f42a68a0a976f116c1e04bb592f225a435e897297671d8c3d14bb1941a1adc5074baf92f225a401286bb0ee625d25d4cba50e621ccc5d44bad8ca21a2a5d5cba50e5e1cb45d4ca8d00362e9e1838810974b2034407830515192e8e4ba8ba18d7225a25cfc113023e0dd2546c5b315192e763b284910f452e6e19b88249733153c31b4b978606097a5cac3db0d552e4e36386ac968b03fc22f8b4497231e945c7c1f10f35231e48d88c6971b1d843554b8b831e0a225c4c1d900352e1e31d81810d592e1615387e897070a9c3f34b8191f21d2449cc859127220725bfc75910412df649d88f891c324ac4704b7b927623725bcc90511f12dce185830916e52dde1e5869496eb194c3e44b738e5a006a439c22b05da0972426c01d109a21ca5b8c2e105692dbe3e286ee968f12fc5a34b6d87020fa25b5c0e105a92da6394801a96cf0c0c4084b6595fa23e25b1cb0915b52d861db868696bf1ca43d24b5d8e5a2d1258cc337163119d631e86948ce319c43d5867496830cac5a04b5b84620d041674b5988fa1e8a5abc60516ab1dcc4104b5387ba1aaa588c823162220925a8c1f900492a5e54b8938969f1b143f24b4d8faa2b4a5a5c29d0fd12d2615287e8912b24d444a4b478bd2144a47dc93511f52d16397801a910323d444044d98da21f92269c4d30f5a13625a1c30305320dca5a0c231050d2cfe1dc801a967b129426b4b3b84520a741434b398f822cde449893b12392cd62fd8b3388721612598c811101e16fc2e08b2f8e66006a596c75f10452cae2df880c926724d44994b298a761f92593c81d15fa224a592c5350fd52c8e29a87e8964314ec2f986370a26145c260846f0fca10141f44b1f8a7a1f9258eca6d11252c6e1988a66909f213c4834b1984520a641434b178be6144a589c4b916252c5621d85849627168c2bf485790ae226a588c607161f1d9c0124b0d860a006a585c4d710ab215446c4b0989ae2c1e47f891b11ad2c161238b0391b22c0647a889895ff2314469c93511a52bf649d893895f717f428c48899252222257cc29f0fcd22a642c88a895ef0a7c3f44af5854a0de2579c6c10fc9232642a88c895e31c744074aef8a8e1f92235c3cf09ea11ac34a4aed89ea2bae40e8ae991c224ac49f4ae7854a1f9a2edc7dd095a176c1e784f495cb0d24571c347004914ce25b85330a292b86114829d05112b7e10d82e10485241649d890495bb116c00d4adb8fa20e843394ad98c7a19ba56bc5510fd12b5617f801a95a71ffc25387c0956f114455b4ad1896e14d42894acf8d161a2422e872b00352b36345868908ba0eea565c47d157d2b2623e8024958f06e437a4ac58c7e1be436c4ac38eae1bd2560c63f0dfe1b5a487c93b121d2afe0fe8024957b114c0e8801a95771d0c5144ab988a6160a55bc45310192ad60d482d095670d141a180249563195c3e44aaf8eca2082556c07f00fa2aa2451c8a31557246c4854aa9830a061c52fca5f00012a9e0a48124954b03842bf485390a623fa551c07b04d92a863dc87a90742147c2684a9f952e237254ec603153718040124a998cb21f2254bc85911a12a560bc868c94df00040b68a6e9527160c548c4c7151f13140044a8d8b62006a545c2fd14d12a2617e82fb00352a1e11b8a8584720022541c6ef0dea0774540c453003529fe06c8a6894fb05a40b34a7b8866006a53cc77110db1dbc012486190da2116009884510c129de3a18696907f20fc0004a758cbe10ec3794a738cc20022538c00114df004c41f892d10bd29b649d889c94d7241434a4a698e4a1c8c00d4a6784560bb41674a6587ba1442531c3a113d129863ee869494bf0074421892f10d92976436801c90a3214449b4a5b870e0e0c3764a598982295e261800894ab021c28a4a53876213aa528c0f50035) (q (ReplayFast.packedGroup 6 0x329c5598cc70bb6146c29a853f1022203c2c387271466286c51a89c1196e27f44aa84a70c8a086c02884d511a224ec48e8b4d0fbe2b944d44cd399961d7c6388b4f0d8a208c303850319a32d443584cbb99961c5c3ac880f10462acc65d489b9996226c6358ccf8ece33361a1882299971814557489b998e14d465385db101e1c9c38b86f711361d7c63886c5196b208c28187e70d561ac432e81f904f6064a44dccb7174632d46648825155e226c0128ba3069232ca65ac767196a208a664c6070c0a0092663cca70bb6203c39387170dee2d3c3f286b50f12208441185fd0c0a181c5eb8025196b32dc1a38cb4998b14a42538c18994f14f426c45db99761d9c3b287590bb6329c2fe84bf0b622094012811b023e161428c8cc3871210fa653c5db020a32ec3b287670ebe329c00c80250c0e209408a811f16422b442e24ca78bb6041465d87670eca08f41868ca71983181c0124cbd8d961a3a653c7650ece323e41288ff867600922edccbb0eca1d9c44d880509e220340ee87270e5a1e2464787e70fca0a3c29f853b11fe32442ed4b378692209247fc5fd097e15fc07b801a9137086c10c8ca68bb720142ed851b0eb21d7c16b889b197a23fc5198a1b12aa28d43ef80510c8a2b4c59b824491ff1d7c16b83a111fe28745148957094e162402888d909a132f640285db0ebe26a447f89aa995b1e2c6564cbb9042208c3028607195632ec3f387e50a7e32f265fc79d0f461cb424e4cbd847a2b8c1554cbb904620843028607195617cc2fe86b50d8a1b2c3688caf15c60d2c0f787a10dee202c38b8c9b192632dc65accb51973086c10c899a996f1f543e989fc996b25cc659c963194a25d44b4896f12ee25ac3ef8cb0992712dc6494cb187422b4c3368853124532be3c98cad893a115c4064cab86720092654c4570f41329e6538c6b804a2acc6354ca793363246012834918d7181c41248ff901a1e243f3828f0fca1bdc3af8759194a1f5416b889b0d720e8433688ff1236225c122890b80a2250244dc51b101a1cb43ea82d70ece1d943ac8bb912962d7402880f7048a329c44d89e71172129c2c488db09a9176e2ed8c8f1922242c40687890fca14d44b64bef823e1462485c75f0eb2329416b823d0ece1d943a089f7140227fc012880d0212181c37b878916ba20943f387e505fa0d2408f828f0a7e14f44dc89a1129a278c10d87df12162fcc2518a7d98d61462485c6b90fbe248c48e891b127623fc48588930cda1a5434b824507320f245f745db8ebe1d646488ca5191e1d9c3b2874114fa28044ff80250fba203408486f70f121cb45ae87e501d20bf407b851b1372086c4008ca713f212b42ed4ca7953a328e2bf8581071e10fa53ec75f0eb232943b28a7d19462032652c63d0c7e28f2651cc9b0e5a12e42768ca116ba327e07b858294fb1d043af87590eca323c4068ca519361d9c65184ed09de1f0c3e384bb097a29f44ba4c1f8fc22fcc60f88dc94fb150c2a387dd0a36077437b8b5d05fa06fc53e8a1f137a327c400821b07961ae43e0884f0d2929f63ee8a7d19520f2c35c8c6f0ba228ac65389be94fb1f74491891b11fe242c5d186970302002453e8ad88bb71f04491891f123624d448a88df0dae1b642ed8423033a32b2651c7410ebe1d643b28c8f101a32943c486f7072a2d7417e89750fba328c65587e4995b067c430486b925a21aa655c395193e32ac491891b11fe19b42a38ba29957151c654c9ef136e329e3ff821b0f81329664d872d0dee128c3d984ad09da0e545ae8ca109d203dc2c18c9f143a328e1e586b9193932861c1843e993f151c4f34c9d8d2a2de43364c9b82022d72648cc8f0ece1d643af8a33146a27f4322880d0f122d743f282fd01ee146c29a85470a86270450689eb144e200410d87dd0796324464c84a3095a286c54e857e99331f0460f84f4991f25ec6478c978fa625ca648c5cf0ba22f6450d4c8f902220343d687ab19321f446488c97191d32665b9898e992f20343c488110ebe1d043f2851b0a8e150c5b98991131e26144c68b5d07961ae407b8c6f0b9e17445ec898a992320344088c8f19222d7464ac4b70202324e29a84e899232dcc4c44c8f96e6261a646c21b0485322e2688b070ce531be3ee8c6e95ff1adc1d083f715fe1342644c2e1126e2022643c2191545321635b866c990708c41464a6b927629aa46ac92b11a932063b4882098ff08c43e448fd925623f2453c8b9114d31f637582d498f700fc0714c798ca231de11487c898eb18f43838be698e700e41674c718ebe2082637c4f50d2a31b655588e298d70fa40028007071a31a611d87c898cf0be41a54c6584562dd2631c6c10d59318633d87c89233246c48c4c5f879612141fb4c5d845e1f2262dc43d0de52c0625b851091b32364580824498b301ec14a88dd063e315e612826c98ab000c00384c898a718fc3374c5184da2ab4135486f90de0072627cc2d04d9301e00280e1180d31363e3843b14ea0b2c2c24c4b853e0dda624c77f0dd9311e11582ce988b01940604c43854202fa620c743187f191434a4c3d8432090a61dc317104530e602f826296fb30843e4489d96fa227261bc6e705a930d629f8b8498671bdc3364c31920a2342617c051048d213e427891e985b24fc450c92b114130ae49f890992562422614c85509a1) (ReplayFast.packedGroup 6 0xc6c191899c9a8b35146a5ca490dfe28ea6a4c7430dad351e08e80e29a8b29246a08a3a9a87329437f866c9a8318fc3364d2b9a56291437f8a369a7f007c3084d3d8cc2183611687c88c13183401086089a771fdc3f889ca9a7312ec32f87c89a6f04840494d35984a09ba699c121013134c632d86aa95772aec5154d2f84be0994116817a9a5b258c14a89409a571bec3838a349a53254403d89a49a4f32c42e484e69a4b0ec40044cb189d6040c2734c75845e12f43e449298b5624a260ec08d050d2f0e3fa87f713792f0610881d71277072c377493587060eb44964927800608bc493492f802e038a279c4f304dd24b637689170e7d23de0ab88f6925726a41508954925315ac2d789170035249e02f892584c2097c0ec817a924712e421d84330ad60ef427349218d921faa48fc233046a002248ec43b0725246e36787ea922f1bb40e886f491ef07340bc48f58fa232c244dc7d1113523ce32d8bc291df196c5e048eb8f9a31d245ac51f1839004e45a8012800322d4000401d91e60072424c8f31091233647988cc9097245c42548479252211a42ec92910b9232e49788ca911724b44454877925621da474c935123d239649a88ea915724d44554875927621d245cc93b11d1043e45c810e805f22e401748b1917222c2441c8b9110521a647a886890cb23d443248bd91ea23ba45dc8f511c90dfe48d837e8f83249c3e04885924a1f0243bc9210f8121d648e87c090e3248c3e0464f91ee193a1bfc8bb06fd21a645e837e821f2214087402f90ee00ba432c875005d0076438801c802721a4009486390c6004a425c865002500064258000909321240004847908e0002563c661158d31463ef8c5097bb20045ee4aff8fa22bfa658c63f196131663f08c5899171f446454c9d8c7a327244dc6b9113511ae3ee846a96fb00fc5be4c758d7631d2603c4c7180d30763e88c1c992b1f8464a4bdb84662f6a65fc233197d2f4632e8bd097ef1f445fb4adf8f9e2b7a561c65915852b063f98ac090e70a944394ca1889e3282691c1050b9a348600c83149a3f10e42be4d1d85e62d165a283789a3711fc23887a29a331e7423987a49a2f075c1bc4d158872120248ac91b1229244649a89109a2703cc1b94cf78bae33da688c1a903fd343e07c82ce9a1b04741674d0b893218d25a2c80f168a2042684c7190e36006a683c1b1059934161f2848090d721ac00e4d0383a206f2680c5f3104930fe1e58c3e90cf004c479886699ff1f1c1674cfd8b1627e267dc62d0f4933e63ce84590f4533de10c87e100f60a4c1378c2509f533d609e837499e718f44fe4843908600025b7cb6f059933c6179880e99df00cc07a806e99db057c0ae82cc99d701ec4a64ce9839a0b32673c7df030a192434b4ce583720b32639c23918e5338e25f87c899c30444079814299bf04dc06f812499bb10dc1c94cdb895a27e266cc3b50d0d335e039828a96d30b5416680f715051cde3958b688e6b1cd400c873696fb01045be4cd584420c8c15a4cc7998e1f6c3f08a16998f268c3ec89b29987290c3ec8a0e997f063c1464cb3802e005439c4caf897216b44088bd9195b15f40ee80f7156e006a62bc7af0f5a1e9c03d8c5719290d3e08f812315a10d361a7801f0699302e32e8c0a992b01ec29384f898cf17042df801a97c316ec2de801a97bf005c00c830c969b048c1a84b218a3a3052588c26104ba2b4e080806a94fb116424e489b8c7a2f82427c30318cd176e110831904d5092e6658b11049607bc3b388210be6332c6538cbf195e1e8438b86f70d6a226c2ed8cd317e632944278991143a28a44f68b5d061620445eb858713fe1f441d084a714f9213e6538ccb19a6176c125876703de0d1c41085f3197e2fcc65787a10e2e329437b86b5109e1e9c3d987df12fe267c4d38b5d061620445eb858713420e8453ec52917bd213e6538ccb19a6176c44d8ab304961d9c0f78347104217cc65f8bf3195e1e8438b8ca50dee1ad4427897f133e26b44d289a716ba0c2c4088bd70b0e26843e884a70a5232c410b8ad2909f332c5598965194e332c669889b04961d9c0f78347104217cc65f8bf3195e1e84110884e923f247c3e0484f8e2e1bdc5a68b5d17ae041464a424b9996334c65380250c0e0cec1a48115023e20845908cad049613041f485170a7e213c53e8bf38d9625ca53ec7e705562fcc3938972909f332c012860719a6047c653824b09820fa428b853f0a362b4408a8b2106920cec559896b194e334c44d8ccb004a181c4108b7f109e29f45d18199194a1f1c25187c3195a1f446598789101e04142e2801914b206fc0b38169191632ee1d0896899672e8c3f382ab15a62fce40787a50612083a569c7d1194a1bdc405872d0b8a040c1318169191619bc1d088f913da27bc4db899f12761f7c48e8bf294fb161c427c80d10221e243f38b730555092e30388210e82047c5688b7f0692332c559889b19a6329c53e8519078a2db41f4838d0f92085c659880f04a2092c65e87e70d6a25cc652897512c625bc4bb896b0fbe1f4434a884f15a532ce37b872712e62d365d1896b0fa232ca44dcccb0bfa12fc412882116fe1d9c012811b023e15fc2c285190b62330a2edccd31996329c11e85db0bfa12fc412882115661d9c0128349023e29f22edcccb1622334c65d889b1996))) (q (ReplayFast.packedGroup 6 0xf2c3228a6098271f54252852100a2304c46e4ef19a9e105a777c7e115453bb63e282770fc61aba775c6c907cd3ba619888249dcf147425288dd153e2fa2772c64518dd3b8e23b85829dc3046c1a54edf82920504311811510493b7608b814497cb1f745f24a618e862982735c5311cd5314e0b68c529db71c8438f801a9db3019412f4ed7802e005439e4ed58fba13e4769cc6d0d313b46368841e9d9f0c24185801a95bb203c406830906162b72766c80f101a1a240828b889d930bec17e8ec89d97229c3e04ec998ce006c22e880c9d8f327c2d68811101a0bec17e8ec588ba006a72fc4a50a42397a761c4a50a42014446c84d69d830e041f74ebf893618e275ec07b12bd3aee07c82d29d730b3c0e782d49d6f311c16981f51a05248e25c8e730b4638e42bf89230b0539f62db880d1022077473e801b08b218bc31c83691d6b045c0a04e7d81fa040473e4eb386820b32758c7d10742129c757ce6f0cd93ab6228801a94df05ac5374ddb8cb2376a10ec643043a23a2755c29d05093aa63ea82e10b223a9e1228ea596061352751c11901213a8632d8e9f8cba00220f3c26d03ce09ba74ec047043e091259fc4e909d6041459f4e9b9ad62b5253bc64514ed3a663ab86ac9d2f05a456f4e958a2a11ec5b64e938a862bda748c7930c713a3e2ee8a0c9d1b08341ba4e8b894e1592744c20d0f413a1e2ee896c9d0b220c4734e8383aa0842740c9311172158a02bc0cf0192015a73fc85511092f8e14b8be29cfb16dc27786390c6611c422a87e50816127a73dc4a512d539e60ee830c9cef324c27585b51ceb10041c083bc9ce712e42d184e89cbb242447085271cb936ce2a68db2979b2f342de8ba69cd335fc2de8e689ce317d42f880249cdf214c4384b2f8e622cba736c5b71cd712dc2744e699afe32bc733c30517c1399632288e89cc7169c2f486329c4f086c16f8e269cc31be43364e5f80a2135a72ec3cb0d2a1eec27a4e5b8706396622783bc9caf21744314e519ca20fda72ac5531235394e344868d0d9e0eea728cb7b1185393e25284f49243154c4904c43810e14fc6214a658a7a2992726cd470b0538b62a38e2c9c7738ec2be4e4b8e2a1a1a724c68d1c8f23dc3794e45898e38fe11a87c88b1b163471f4e438466390633087c89c7f03242b24e3d823a010a71dc11d0b0538e607a803300d138de07a84ec9baf1c7440a43279bae2972192c327064a29726d8c2211b6138d6226849c99fb166467e4e338a961fa2718c6cb12f112c63628974805300a425884f69c5f1b2c57c4e2d876e139a715c3b109cd38a636889789c4f014c1244e25897e14fc6e744ab8956013426a4e23955621c2710c7e90d9e15526eec5ad101a204425c8ddd1959387e31f89929c3b161c16b88109c3720444078733151938665148e178e9a28aa70aca2d0e8a28aa254c4a90956210a709c6530d1138460ae81ba9c1f0ccc0124e0d8aa636ca705c4a5142d38264f083191365381e46c8c0e9c0b14fc6d04e0390a619ba700c5fb004937fe1f280249bfb0e8426b4671874219c26fdc53d1b2d37e651b8745146937de31f8a109beb0aa414f894489a70e842694df38b662e9a6f8c955141a37661548dd89bdf154c6cb4ded8d961f9a6f5c4a509ed37a610d82df00a609126f3c7fd12f9379608b83749bc7194c390868c9bc3194435f86889bbb0c1c5868ab708ba160c6ee84ec995b20444068cad0afd364e6bf85b10b66364a657ca69101d327e2d68811101a077425c8caf193e1c74398801b01ee04042c184ed1bbf11dc6504c9f8b5a204440681dd097232bc64f810100362adc2c18ddd8066351a64fc1dd097216b427484ed0a8e11741de801b0706327a6edc7570d55376629f87e89baf166c2cb8844960b01445828be89bab12a4255883e97d314ac5f44dd3901e20442e08a689ba314d43f24dcf810e144a6e6c4b311d1372e345868703b605e26e4cbd30939371e043828697971c745e58c67101937164e6829f133d2f2e3998653101e07640e7868d0dde1bcc1d884791795370e4078ab71b7d370645688ed17ba0aca6dfc1050b8936f60c98dbb800e05545664db99b7227ec28f89e89b73147429189e29b6f0f2c6374db58d961a226d9c6cf0fc91fbe15487ee9b630c8c1364daf88fa0f9a6d6c8dd135d36ae32886c10d5536a639386869b4f12ec1d883929b4b19443434da38a96368615087e89b3f085c6cec073050d366e0678a709b33152c6c34d978d921f926cacd7f0b8216fc6c9ca69161a203a6c8c5530fd1363e5138a0d0ba2286a6c6c9710ba225ba45fc80312dd0e961d28001117d362e31e863f13fe1da45004d89843623a26c3c2a90fd1361651d87d91419360e15087e69b031ff44018a2488cf119c52e4d7f901a20441838a689afb08cc0ca4d7b91d224f26bccab70726117422d880c9aef262c2e889889aeb1ff43fd89bc9ae735cc6ba8a190bba282a6bac5d30bae28226b9ca31142e17445124d71844209aa0d5c1ab0de135be27583810a2935b60dc8b689ad7019c180825e9ad301ec27d4d67935a1bfc4d44d65822e050a6b1c3b90d1935860fb81fb02cd357e0c686b29abb34243764d5b804611dc37a89170375356636386aa9aaf1fdc3f989c49aab20dc4ad4d538242025a6a8c52711b9353e23d83ee97ff19143eb8bfe9a9b) (q (ReplayFast.packedGroup 6 0x652829c4a50a3a32643e083cf079a229c628505182423aa2827c3471ca14136302904b8ede2082728c77110452fb628e84a50d6e0f2c1d084851ca22f9243ec1fd0ef5027e148851d043201ec028812b1dde21f404f48818432129403d80510a420a4c777889f114a234c44088bb09aa161c5f64b1d963a3bba800c41b083a11541e04fef867632aa7e5c11f15953dce3ef89629d5307ec0124d43811e144a643c4a71d5110ae32f842a95470a545514c138432304a36ac6d51a85314e1498c86983b1adc7b94c038e06314a3bcc7d718051dde11a8c1c8b8f1ddc01187788b87170c00b85c68ccf1f443334ea984363aa2582c7d516093f263a18fee885710ac7e54aa38fb22a8a783c21b1e0d23663ea88d89cbb1f7472e4ec38faa3b0a773c7d51dcd304e1498c128b3b0e1c2ce4d438f96350a6b7c4bb1add3f0e31f8fc8985f1f546174c878fc2321a7b9c7cb1ee5314e3e98c52843b1f4c10e4be98faa2fa22c6c8030b19356e23f8d5a9ad31f846b44c038c8a300a530c6bb14c12f9e31f8be69e571f347954f498fb23d22255c7d5095537a63ea8de89abf19746af4cd58ffa33527b1c6611f8539b63b48f628a6314c47364eb384623aca6d3c6551b4d38460f98e109fb711d4800467d8cfa3f6a7b8c1571ee13a8e01c8ea2972b2e540124f5180723d42824c2a11ca9411e1798810a08b0c8c6b850438b322c82820c00302ea2c4261ec291187940fe0c986aea07b08dc3e4503b9706155281cc1550d5d40de1188341050940d60aa8fc68e97000c03443278e960c9a819c22916223fb40018fc6a0630014071502f8d962b9a816cc550f9140ae0288293048940a618f8f8ca04f057c0c944f389e62372812c15702f5408e17c88148a9315242745021808a099280fc1b90ddd2bee25f8afa911f000c0374205911e081280ec75920370cc4411426f843209ba80cc00707cd2e4e3af8b92a02f13bc27484bb077940566cc8b4900d1404e0028068a0232bdc6ec8090a01f3b44760841ca01b18f434b500b82fe059a804c2291d55401e25f8c7ea00b05540bd5003927e23846f5500187120fa27ffc717101924d625685dd17c916761d88934873b1f342ce839d09a13ff615087ea9afb0a1c6be828a9ff71b043f34ff980e62cea7fbc35302ba0b527fac4c50f912a962638aa495470c7c5514ff3887615f27f8c3850f913fbe35d86451f653fb6130803116210e361c683e89fd70e341f74fe981c20b4a7f3c0b500e13f962528db69fc70e1c1e04be78fa21af45f34fe181c2160a7efc38707793f7647d88de9fb70e1c7be4fd991d2227c5514fd791be23727eacced03253f4e01e803b0f913f4606080bf006202627e7c06509d13f3620e8ec1083d3f2e38f83af0dda11f41c94fc98df21b5a279c7e10f7e13ca72cca5b1cb13f1e1448f39050d3f16002806a9f8706e43794fbd84c209740808fbc9f8308ac12e8fbf85ea0bdc00d4fbd83ba006a7ddc12300493ee6153800e9f6f0bc406c81069f6b003c20c4c1b8a42306a7d9c5271b6d2f9e37c8be69f5f12dc7d74fb18cae1a327d7c53509cd3eb622f810500353eae07980e49f533e942de8be116ba3e9e17d880e9f4b204440682fd16b93e8e534830b10212ff63e5871117f93e865fa89aa9f3f3e741b9812f00353e7610683709f37181c7ccc33b10493e5e3ba833910453e5632a865700113e4e1168f91845e0022771c4b91dc62f627c7c03d1a6d3c5610c87e10fa63c527c6c219052209aa7c5c7c7050a0a2408f80929f1300dc0364f87820201a27c2c985132a262435d83cb18de1d0c4c94f8384c200dc5884f8185ae09227bfc10501f20b427bec45d07793dee229843e9ef3113c21e4f7781ee038a7bac30918cd3dce3838ad89ee307340dd4f6f83ae08427b6c1d304213dae18180ff10213da607d83749ecf03fc0a14f6581f203927b1c6590d653d860bd826294df0e8c1cd8a6e9ebf050431a446989f211a427b4bed89ee2fb404f4f5d80f6027a7adc6d11eb315343f24f578a9a365a7aac6590eda3c027a9c76910453d4608c80929e9f1e2c31a4f4d811e0a32793cf2703293d2e0f683769e4f07ec7934f49895a177427b4f478256027a7a2c5430fd13d0e25685d109ed3d0625288e89e7f15f423f86ec9e7b1dbc30088289e7731b427c4f3983f2065279bc1fb03293cd619b88229123309427c488991122242799c39714e12fb60938bec9e63161c3174f2f8fe63992796c52111b93cae253859109a93ca60db82d49e4f07cc3774f2583fa0d4a791c1b706860b52790c1bd05a50c763f0821905220c7403f826c9e3f044c04c4beb8ffe191444243f5894a148402887d51d860914449889916f622041fa48d980a2148446c8bea9e3b0aac3f444d38a5a134a78dc4a70faa14845f585dd10b13c6636887ec9e2f064c356432983261aca03cc7db065201e413648b3897213b2175c2eb109622ca78ac63d19313c4e1368b1d963a0912788c26106b6098a1bdc37b08513c1e2538f069e1f0d8c3194f0d85522b5a785c07f09ed3c261e58c949e0f01447544c0f85da0b32078c1f1042103b607880ed181d3c160b588469e0717b44124f01836e1bba333c8d311d2199c2684eff824604741684efd8bee2aba77dc53b16913be629d87e89def3a140504ef5910a3bce45d8c9494c3) (ReplayFast.packedGroup 6 0x46e62048455077546de00d84331ab942b67df90aca36b047c08c82d4a367046401c8098a1471f6c85151b18c7e3aba8d7ca410b222872464c3cb094a0fdc4648884a35b004406051ab84720b527f9c4c51fe546a63e186510a2a144c23d838ca34f115422d8638a0b3191482c51a586660dda8d1c3090e5e203a420c7d1108113ce46f889f09e5468625c8ee31942160a8cfc5ad0972386c406871d165e03dc0808ee30b063284276519d982a13442538a089733126c5cc519b844e21d28ccc7691051465e7c987c8a32b1f14130453780ca14da6cdc0c91b3530660fc81928f671ecc3d38c18a2ff047411882d51a1a073c0de51798c0e181485c819122fe1f141199178a2ff0644146917f0a1e357a85cc235004a064485c5193901a20448c8c307165d463e2c48be8a31b1d9c411518b869200928c4c4eb196201a28c3c5f7104146161a480830515321e02889b5190e277a8c1c3e3001146060479086a2ff3d3485c90871d4245e68bc80089e9b0d247a6517d802202ea8bdc33d067e00928bcc3e30d6545de31c85f1093d45d619582cea2e7127c31c517188a211028b7c1ef0f4145b623f8123157d383e19a8e0ea2a71e8c3cd81d7041d295e303808f0692007c65f86a922a6295c28c516b81fa050242dc85b001945a6081806aa2cf003c20e516580360ee427351638cb600228b0cb1100d6457e00a817aa2bb11bc1f3515b8a8a435c274515982ea0982843c773210d455e00880bea2ab05dc7de868ca2a733242608518a2a30f6428b404b8bde012a175cee700f630bc60985990b36165c7a3816d05d5453e25287d9193145360f68210a297117c8a5837506e203fc154801b03a20b441668ce1022208e42d380e4a297117c0eb801b01f23dfc16781eb046e084438b81bca2931bc437681650375451e66788230eca00928a2c80b04be01845ae4ad586022b52762cc931f5e04047624a7b94f615fa8a1c4b917b229ee2be80d914f5450645088770c8e314289fc2fb0f8e203c0e88f6500820b4a89ec7c30dea245c708513b898e002289ccb83170a44de2a986d2a26b0a8400751338a6a2c02683c2fb1a0d44c62db88109d6b18e475a862ea25f20043ff89bca25b2cbc33f810109dd2dce5eb8b73225144ae2a384d8a253203c7ba880ca24f1b243f3512590222dcc4064daf8d5a36bc3575123801e105a0dac1b5004944862db880ca1232084848882282e31f1c0b8830904c5447e35986ad0d860f9a6b1c7751045137626e83090616358a26ec7c704c6447426e8b2f102944763e3806704c5446e17882ef003544665448814a22f204440682fd165d218621188609ac71f0c00d8b2f1ac5445617d8c66a2270cac142511187963262887c0e50036046c17d910d835a0b32885c7cb0f9e263a884c47f0049441e3ad875d0049152602c85489ecb0b4c166811b1ec9441616682cf0362440e06c801aa2031b1c3b083db0d6143fe38b86f0a1fb16bc2d5801aa1f712b42e88be48a6f12dc29b84eaa1f3019407e80ff1db21f1c27450f781ee039287acecf101e43ce0ed8262a1e3208c754828ca1df1f0c22e845f09d93106319863708ae127a451c7df1882228c13644058be6340441081fd069641bc08a8517080a18da876c5f31a0220841a28acb0a22145c2618090a1d707740ed8264a1d301841518d2e882b1b2420a50e794d21bba872c2fd05f60af400d8a8d08661602871c479097e161457d857d21c303e483450dfa1ba144c25b84c300d5437601880909a1b048c68650db8f8a1abc69890d983f6064a58bc53b162d435e2da85b9003543562918be4a1a716ac2c150d1a1a2293c3fa8a24a1a31fc43fd8a22a19f1bcc37681f70375433604a8124a1971bb43788661219307d40dd50c7854a34ba862c229053a097a861c9c710062882860c5b10b663b3c6574fa39f46203285fc3cb0a4e1f7453090bd98da13ea71ec7c50f86048471e50bb8cae05e2063c475071210f2025c433003616a4069857e805f2114421804b018e00ba85cc08d051942de11b8008a16b001404950b38eea20a2834c11920d142c607d8140a15f1afc35650ad81b20b4a855c74d1325222e445885ea15308341bc50a7823e010a241c6f709061e6a852c18d0049428e191822104e5428624f862ea13f20ac4ca509d8c06009284dc625027a34243d050998dee226a20ac4150832154c00750978a76144283cc3a120f14256474893d1039424e2108ac0a123048c19c908f8bee0092846c3cb0e9a3272845c5eb0049422614f8284a10f1dd4012500f8a9a20bc4158983132a1b4424d8f190552003c80748078742147c252863d17ca201c46f5085932a20ac4cc50838872420621d83e6a0ff0e8428f87d9094a18f41e586b9100e237c4838be510321a52403c8fb11a619b440384d0a0fb1b4424d854d1e3218bc154800f1da210741c08bb6a0f70e841e590798d72327283bc4a50a3e226a83ac981044225fa839c451087d2fe61488bf8a0e30a444b1506f823e0d2a836c0150b9941ae4e38707138141a601c80e29f9720947e58820a0cf1ae435b89f0a0cb26544c3899111d62612642c63d1909418e41d89d8a0c3129c4b7505f8d6e25e267eccfd13f6164450c505d862216142be80f908b6173282dc7ff20b3388c6204f4780a20a5c7a3505782020c5282ac2d502ba)))) (q (q (ReplayFast.packedGroup 6 0xefc1e18005125d402e205845507851b0e00b801906251a962008381077d084e10986c3245e00943529227238a402a913c6570d06489a805c6a504261b0c91780250686468415e8815065a07bc0fe800720164892907d1d9149a20e44f0500b8da21e8422a83bc8d4b084c361922f004a07bc0fa81fd16a212e4003900b0cae1a0c1db86ef02ce483c6508233234215f435280f701e6173c40a92311abe1b2c2a587e30a6a150c1bc9237a46a472e8e58978a46b27cc5238a41142a292c4ae89b1246701ec85f52318a060f9a917c12302362f6264bcc97132d48b613e87e8a41f12e4001920f234148ae2a18610a43f34ac90f8a38a4531f6c4b1500ba01647163309220a017007c36184b9000e000c8d080e32412005c366d20307791b0e1098007238a402c32b86831566489c01280df02461604650843303720eec37786c30d9a1dfa913c23703f2484e0d98166a3830d14012500ba38a08dc109800707820c441df801908aa10348e08123004a2d440d9832d06861b4491290232426402a912c97d12f6476641591d8a43f291c37c8a4aa4271f0c40a82bd0b0547068e0858101be00941a186d10c5e47928ebd1d7243d47160038003238a1f0c33c83c10622005c726857ca38b084c90986cf2389488e69d87fd139148860fe81f50ddd47161099213081610042068007072a0f0418891cd002e1a9400c802503fa1bb48e2817f16922d2c1a6521fa3c6293a90ec97d24331f5c3ed89aaa38b000c0718581004a07bc0fe8ae5067217b42fe85830f42357c251880d02fe486c8f091c302d21ad489c91c7238a486290dd1c914721f445025219939228e45258a4710021be490bceaf242b08844b15213800e0efc1dd86570d06005c22786a58d4a4736091811b0b011a96001802516a2038c0fa85830f8e059a109c2130d4a473420680210972000c771920f89d2482607a80e2a39b084c8e686a5241e4822908c015037d483e25c802100460d54905c657241548364c6899910622652905c2330f91482601082130d4a001c00183bd002e038c7715207905a25c2902c98d105a26628e6c6a5097218048e65203881a13a25b8c21b16e148064c88989132629844c24e198d66057c3e446a5800e1a9432b86831c3210b472951ff817a02fc07d806ea3fb191434b51fb9406129450951f9940219144ff51f7897e144270cc6a50d06195c1098021000e000c70c8e53002e038c2c085eb101a47d636591e5a3ba47928f9cad523e30a6412e51ed937612944dc51bd881a10042884e198d4a1a0c32b82130042001c00184fb1563038c00b8e528d4b084c0118021000e000c1e08311077e005c20680e309f619ce1aa8af706a113ee3008580842708dc8de84b9156246f477182bd102a12e41098007062e0e5435a86d10d8a0ef400c844f08aa3d8c352857d0b9e17ec2f58cc309f605a44be91e312f638648f088fd121247543e5867289f712e42be85fb0d8a330c23f85eb0b9e3d8c3688ee3057a205418b86b523da0cac439897b1b32475c27d8ebd1c3324fc40e882d1c313af647e89090daa475227dca1709f63af44d951ed8046083c3d051d5946a283451989eb07961de236ac6d512ed13ee66189f5149e285c5218a310796442c6a285231fba13ea661d1d51986285a8f1c7f10ff2291a8efc3610f410a8e1518ed8a3b728d43a68a32a37b084c00386d10d960efa352c6010eca46f2109c2370d4a12e455882370d4a12e46998ee3057a0364164800323b617ec369840d081e0ecc27482130035476e11b86a509723b8c15e80d90592001c001857d085a11d41de801b2266103420784e90427477c10951d3949e28542eb8a2ea39f473c5065119949a284c2eb8a2c8427008c01081df04260d841b2832b10e63f440344d338cba1f22352d119000e474c32b86cf0d060eec3528017089e17ec2f58f63207a128c40685cf0d9e004436080030d6a47b4699851b23de478c35a86cf0d82476c8f7ca13149a28fc52291e70e9a3b928f6d1dd23d727cc5258a15148e29047e4895ca3d30f2c4b451e7947e0f2c4f851d3a232001c1e08311077e115420086c923a617ac8ee880d23c9330e3eb8cc2a3cb292c8f1ca4f106228ba8f0cca5146a191451951df82b61f228eed1db149a20b451651db9056476a699c023004236841a98d3310e60aa403780bca3b720dc51851d9949a20bc4ee5043a086285a8ebc7f10fe62922821ca312086281a8eac7dd1985474e7b185c709011a968e986830cae446411b800707761a942278f630b02171c16486a302cd474e32b823719c547460cc8166a39f175c5135119846e008c00383410c02446432b86cf0d061b043e481990972059c1dd82c9089e160288cc601223212e48e6c57d237711e44105119800e180488c8331068208dc01183950d6a0f0418883bf003211542be8581237a103436487c3094612fc16491bb0332059c0b4817f227225ec8e391c5a38a472e41c883713a947263e587cd13f9471e8e391c9129a14944fd51c98a3a14844a951c7941627dc295894ea38b28fc51b8a03145a18f42cc8c8aa387470c3f087df141d470e4d187dd135544668e0842d223147062c082bd10291a963418657046e001c1dd844f08aa160424082c907d61a940b351bf8b3227528dec57d09720f041df8455080212028ddd16d0c5d) (q (ReplayFast.packedGroup 6 0x26bc92ec2211d5d485e01f920386222edc00282131cb313142c24d1f8c6e0d8c3f445339aae486c0028213098a1ad42c28123103e17f430085ed16a2009457286b303de0ce48e191e10f42487c8e589c91472281450a84a5242d084e07c811b01c500fe109803f1a3e14cc33c922124060ec49178e59256d480e29986cf256a347c01f8e3f255d15267df82628a6749749178d1f256a14cc952803f04264ac42a44e59a54a00222a4ce5b255d14ce95a925d245e12e468f803f0426008c0fe832d06860cf472c92031cb61034200840b0a9213a486e805d0a663ad430852b7954a002295ac213007e347c959caa51fe6002292ed25d1a3d4abe8b692038dda1bc43e182c90b0539660fe8a5b0011347e901922f007e396433c922104260ec495592211a3e0022901c03f1cb219e4910821324064ab609192ab9ab60092901c03f1cb219e41098ff30d9e480a68fc4c71a3e0092927c11b0012131c2bf52039c7e4aac1dd4e59a49e084c01f92af245e12e494c92ad000a0094771847f2412480c72c52ad842600fc957922f09724ab4958c3a900114ab672d858301c6005c00a8fdf219d396672c92ad07794a6625c857d0afe396c9049202a49f084c01f92af245e12e401181fd03ea07bc3668a5b1cb210cc004840d0802102c2a484e92412017c018805d17b214cc00d92990c2205f40ef924f1d694a6602f81ef03ea0ce4406817d25314abe18891cd0d9a0094548857d1ab611fc7f192ad8032432a955c019219d1b360fe81ab219500fe10986cd007e4aac1d8925f23414aae10986cd007e19e43678e3f1fc20024262858325530b1c3e452a7954a240c2be52a5804a11dc7f0c4c71fc100fe406803e987308bc61c4e9b84520a6474d825c807f00fc36692a38d964932950d24512f94a7e415897aa53b4a7450287d5132d4a763e787cd130d4a6e28c85110a7e3a8a947d23d251d4a5e13292090b054a3e4e58a49140e27d44cc8a43142e086c32288c8a47b4a545034e3f889e0e0c1dd403f807e1b3410983390cf22a449478a9b247900fe94786cd0cf2084c01f834d06a2008c5488ca1252e20542c180f71c7e038a94cc05f00ba0c3c0ef801aa52f00fc36686cb24494a564fa851f142d4a0637d8a10956329244fa8a4d142e290c1e584a50c8a1d0c637403f8d9a19e41098ab1076212e48d087c9007e0022558d28f0d9a1a0c33c82131562173c300881f0bda17f44068ca116a24a0435986cb0d9e2a443e48583007e48246a380f715ca08ec91bc265054e48da919ca0113ee26844f189ff129a48cc501529393a227344ec8a6113b94a3e0108ca123994a3610d82d905692ac61098ab1152215fc2be811b194249e6011834a95631b34341867904260d2491e84c5098e240c5588580a47b1f242bf857d007e240a366d23d0d9a084c8d080e1058e49e293ec74d103949ee25c87c8a4f312e492a490387060022366c80d247a48bc25c86cd120649e293bc22904c1397672e8008992f442c64b4e5d80623f1a481d27b0d9a355c91e922f062e0e5435a8e5d251a0d5401181fd03f207bc93b87a124fa173c2f4840b08aa331c7ef928f202e01146cc8b490fd225f41478c2d1d7a442c49f881d23b61b544818857215632e4122929185c22592855d0ab1321423637f908c985b291c4d88997142a29044ae874d18a630b440e528fa5021aca946ce5d24f63a4c91e528b9476293c50b89f51a96290c944c3cb19393976366923d245e39741aa802303fa07bc93487a0a50b00c40044e5da4f61b346ab923d062e1ad494285cf15ee103429a86c50a96330c9438a47149e2854520895d13e61d3440e8e5d127d4a1e903897ca50b12e43688e5b0af949ee366923d245e12e493d9279a3ca150c93c528380be0022940c40124e549fe0468008a4f748f491786cd06a249dc0f781fd004612e493d927d24f349e4274527d8c421e8293dc611192649e690491a0a4ef48f425c802324eb32842be527387020f9a938ca470e9a2902366d23d2342046c3668601103e17b4937d269004a07bc19c87a124d549b64f589a9146a28cc506923312a949ae8e5897aa4d3102c22a849c8d9b48f48d0811b241212e42be844f07061b32933c17d03bd49962528c6ea4c714a450552619522160c92fc0e1001148f691e925d8622084c548858301c20b1c92ac009070e1f228e2ca49149a471450b8a4313ea23e44828a60a47b084c91e880d24a9495e1148b96a4ab0c448e6925524ae24bc0128a910afa496e2f592598da2479292bc31115254956188802524a71804548857ca4a30f2c8a7524f86be18e291ec31104262a442c1923d003e24bc3648b7d1eee205291fd23f0ffa1fe44e2523f93962004524523d8622084c54885830afa48f491f924d92fa492e4bd9245905625e2904c033241148fe6ab921b003e24bc207840d15220c5c35a8347067217b42fe86c9247e292c4ef883d145d48fe00f83951a56490c5be923f2489492645887c0a48b470c8f091b316fa1fa43e480e324120a3c10b80f301764912921d1fb2486491e41c89cea48b1f0475788a7135228347778954a48747ec2529241907227426abcd5713922004523523f870e002291ec01f0da224ba91dc7e906c618e291cca3b140e27d45218807142d398651c8a471cc2292a913c7d712e947166a28a4e925f) (ReplayFast.packedGroup 6 0x2cf44ae52f9803e1dfa97bc0dd00114bd62c086310222038a979c82b135d4b8e2528eae85030a048d092e309d1422e2f7908aa5e326d418f899aa5df4a1428a41af8cc206bc37952ed8036017602e800894e714543e4808d14e54bae2be92e30b054ba650a8a4117ca27ca83accb920e94b9e142800903160092972c32313414b8e08e9208a5bf0f3427a4c2b9856207278fc9c9064626c2493c0c1124e3c7c05e52dd881a102c31752db93820c6c4eb52d79cb60ef422d857ca5ab272418d89dea55316b45db510984161e8254dc5a3176d0a062be92990042328213ad18d004900fe01f845b04ea4b542628383070e442492d82810d060ec43658c7f25b64b7400a8a9b004a0d4c67885cd0bd64aa2965d2cb0e921d1451e52cb947e1d345224a9b83de4b5a140c27525aa4424262925b070e0e0c01f92df0b4616b414092db23c90a0613a92d5098a0e1c01f92df18fe43f4272910924b60e041c1800715364b2c1a982ef05024abc0be9255854a097a140c03f25be43f413a92d5098a0e1c63f910924b60e0c1c08a9b25960d4c1068007000a0a0492a52cb83de1f24957828095370d0c9658a9b104211cc01252df84ea4b5488484c524b60e1c1c08383007e116c1e1900b0da21b2426292db25ba00542e392df0b9a4894196802525c317ac24052df98fe33c417d835325a24abc3e452dd951a006c2d491e4a5b7131454d92a8a5b30cf401252d5807e116c13a92d50cf21a0c72984b9259138067009132a5af0a043e452d5807e116c96982750782168c2d691e5066249aa957c22b255d4b4e36586d107794b460fa81ef03bd3c8619e82311e414b3e2c280f90b9944261c38383098a1bcc9108a5b05921614091910895370d0c54d52a9a5521612966c1b10de54b2e1a18345004a18043b28480a4b7048c92d52c9950e1f226fbcdf714194abe11b817ca55b1f1433092168a9308ac2a451f5a44206c437786f308721dfa599c11f00490ae64d686fb135d0a0616282b903bd09d601f845b050219e4341827524422ccc8fa86cb1ca6168c2d691e4a3eb001c956830ea37715ac376847f0efd2cce13a82810cf24884341803f08b63e4418786cf1ca6004425c85af09ca137c3e4891f195646ec19d8b32a3770d2c837811501763c727c8c56b103e1bb2599cc7b16660092187c4c5061d32ae3e48d3d1f210c3e002843b255d09d61408683007e116c18b91bb0b9e048c13a83ab195648fc36586c100224b2466191f50bd616a430f85a70c36009400d81f503de077c965830f06660d6c4be89791fa220ac61652cb96962b541a651f5824618440118351175247d2964c6cb024617ec2f4802523ea4b2419992b9a5724b2c516883313a94b2e418883513b94ae65188a4d107a278292cc5a9003548de09185fb16a200940fe86b299570a0413a83b107560e0400380052376048c01f85690b9e1a0c33c845b0bfa17b440f86010f922b945a8802524d208ec359833922de2b742e68103020a48da13ac03f050249642d185ad23ea00fc92c84df09ca16bc14083b70b4646ec09185690cf217f430087e9002232ac3e4827502463b7495c52c997520d32958ca05094a28528ddc03f2376001426292b0a58f040c0828262a3770a0401f92590b4616b48dd91f4a4df008493751bb807e49642d78281097219e492d87c918f616148dd8ca0a58b26ec03d8946a58748044ca52c1948e27cc50a8a4114c2292a95fc07b11454aae0fe8820a4b30a043418679007e116c729520386c618da8f9c22923e5345650189fb107a273a366c99711022572339c91f0f91103e50282db139d0a0601f8281081e048c2b586cd0ce6442452d4673850200fc207856b0d9a048c33985ad0b46116c1de86d123ca048c54d467388b62edc7f180072555103e01f85332406168c2d69259007e0a04299920307521394205840f081a116c73a8d1506760ce43394d158972345441081fd069641bc3f48115023602ec15585851a7a1b9463acc7500114aee17082db1305485e02180089a2b0d241a3867390da3454012453388b64aec1e14281807e14cc2d184df242e4afc0918673007e485c29985ad0b460a048f2527b95aa097a140d2bf0bf6048c01f845b1cea14cc25c84df0a2a00940fe85a324d2485c87e86d11d123f7c93d8281069945be0fe916ea57f485c01f85330b5a168c92c803f08b614cc95dc4b91cb64aec1de52bda57a28bc41a89dea57b20bc41689d4a5770014957526f80460d5290bc03f0a6616b42d192170246207c300926ea5731f2495c8c7500764ada95cc009013208b495bc0bb05554ad631d86b323c1485e29984b9007e485c00292b187064aba90bc5330972496c01f85af08b60ef490b92b10d92208423c858516fa038a958d25b00494abe1098584a4b7008408d8ca10b09485e01f85330b5e12e4011801f1942161407186c916f914ce01f845b06221a945db8fe307860014262840d042614cc2d385850246485c92d86738c22008c339525b8a2a1f241408bd51bb20d3290bc4c5000e00143008ae5241f203c5c0cecf18d114ce01f845b07863f8c5db900b0d4a0c441ca8533242e048c5c0925b00492e062e78d5724360c5c35a86d10d9225f48f09227241e292c7308b81148124e649c88f8a41f478490f8d572436483c8ee882b066617a44e38a3723f6))) (q (q (ReplayFast.packedGroup 6 0xfc2e793371bbe3f8471d80691e0618042fe8009046e34cc01293410366333c166926b22361b4c20683b30fd22bdc154897b2672062e4ca8a2d1426280c81189af1dce256a034c2150d4a203499b8ddf1c763f8413a803f072a1ad48eb8009046e34cc034922523ca171c2f585e9004a330c0d982cd22364d0464b921f23c21b4c20683b3234e0dac0ff818b12f625f4807882b146e47ec4d782191d5d0efe91e8ab080d308543528275101a4cdc6ef8fe1001208dc2c180d91c7600fc36586d125a60efc00c9367059a0c549b28068a6d3481c4bd5367836600949b2c5eb26c74a1c4bd51d18cf247429b0c1d902fd48ae4d68a11182625628e8cc7f23a101a66cc806909d2324c9155337807e085499b9261007e085499b86a518fa4d7e54287c8a6bb0b2c37953379ec615e46744c7d8f8a15e463e4ce5846e3392674c23719d14cce3a68976a20715f42bf844f2205484e4d6831f13b547ae06f82d4a27711ec23f86b2a14b08dc32e90a5242530c60d681668d4b085425c84c718620c449a7880d0d49443610c89628d4b12e489d8c31077e1b448f2913b098e30c425c910d077e1b4400485c70d4a0c4480587c7042a00fc9a992e1004a06cc16a857725b944ee25c8c31077e1b441e08019221a09d401f817f098e1f1c3e19333001130c625c84c7042a1b3c71f934f101a1f0c25c86831ca6115425f910d0d9e0fac71f86cb0f8e128c10a8275007e0e5435a913b266e171c8f2922526364b84012935503660b542bb86350c5e04fc28d91eb167b4a749608c31167947ae94e908523ca330c4be882b23d6280c509895b135e206c4405357947e20ac52153518c8a25d299bc6cb0d061f1c3e19333904a208c3008d610ef54bf610c9058a21b1b0436483bea0474ccc5014ce983720b5213ac215007e08ac99b827508b6139487e8fbf19d2152213ad33709720854115935104ea103427187e3077a09843e4801925f909d699b84b909d2017c0048215266e408c25c935126ae00fc274910d25ae396c13a897d26b6056c43992bca6b708ac3e44275897238ec274805f045618043e480092046056c13a887324d549b69368a36a21b017c033910ca6af4cdc2a18e7300be019c01f84b91f9e08549a8910d1cb60ef496b8e3b08aa17ac004822b004a06cc16682ed1d69443611583b31f7e006c8868008a6a308ac9a042a384560bb41515337a66e2edc3678bc4a66f085401f93371fc2408c9a883c1077e402c35280170da21b249ab800926b60bb4935535b84560b340ab9330a6b325c42cc8a00a6af3f84811822b1e064d4c0048f630b8e4b8401281b3059a0bb49125355804a062c909535381be17bc2c05351842a00fc34186cb26a221cc811926aa6a321cc8118f032449484e9098024a69f3d8c004534d8dda4bec3bf53378456113c1888fbf0d060b34623854901c229440d68902842b4d1c10a92a910194bd690a8964842b4cdc97a821526971b148f2531da63a024a9a4c7cb12e54cfe99f8970a68b35044bb533f8bae25b210ad2f5042a12e49a39337268a1b449698e5b002e006422d93430a6a15f42c18e3b1a8e18440018b7d00461d6c99f4c2da50e30b269fc0231a7d4d0e25c92eb09d14cfe0dd86f0a5eb08542a18e73268e2a6c25c93450da246f672d92ea8d9b25941918962842b4d1c99b83bf0da2479410a9347077e1b24368840d0782005c188900b176e486c99b803f072a4cfc8de8cc325ba18e42f5813f25ea25f43f4828f268628144d88f1f0d9a28529a1d075201e20ac4b28a031426256c1708ec2985b3c7c61652f5853e4bd299fd347077e1b449a152f598f60a1c98e90690b02160c2f584c725cd08569a383bf0da24cdc8f29347077e1b24368840d0782006400b831120162edc99b803f25ea1b0c10a933f25fb056c0bd52f5881a2d2210acbb706220f0400c80170d86085499f817b02ae055400186f325fa4bd42e385eb03fe00929a3d347233e4d1c3678bc510191de63bc8969079625b2558cab1140d4d1e3659345a66e49329a1d3372449312697d8f3f18914d0633c87c8a3d747ac919882b13e2284c28f91eea67f31ec9988263098e4baa99bd337193e2034407845b176e2a340ec86791ca54cde01f8f03266e4cf64bd933b92f24ce641b8970a66f2094587c8230c061804587527784520a7493b87c902b6249299acd3d2505498e3e789609b7336e44f2926313ed4cce525859914594cc6131825d054e01aa63dc7c70b0638ec63d532f878a1de2996c3e90a2d317e5208a15149628bc62f89f2a61b4aec9868980a65712fc2f4857ca6531e641bb5327936e0c6c4e64fcf8a8a3f3a992c47b07d146f625f85e923794c8e26382b6a64300e40044e099c12272a98fc9c9137e16644dc531d824204642c04e0b9c16281a98dc5ef0b02044431a4f3f88723cfa98cc20703bd4c5e07b8c7aa62b10e42f5857ca62715fc2c1860119414c465148b7713d14c3e50788dd12ad4c1e50888dd12b10ade0129307001107964f8895b135e479c64a41a5856e0ad40f281a4a61b0b944da4d1381ee344a985c7c9104631ec3c880f701e60dd2984c99f17ca26aa983c7c703160a32982c9ff13ee27ec86a89e2a6071f1c6b08a909ed304047b45301a5f6009297fc0251abe002297ec5ef25e94bee37681f70de52cf650a8a05132e) (ReplayFast.packedGroup 6 0x31fc2c280f901be006c966936d167a46ce2d38d6e967b03e4002806f0b8e00442e690972366489455880250902189c31580bb12f22cf49b7c82b12f94db67df822b26612cf65028b3d26ca2852934c82f13b545f624992e0961f0854587803f10492c3e03485a31ade0854034845b0d964b4c00286d11cb6168c2d690fd0b5e12e401f8585161e45f40718021003e49a43c08e89190545f68be8c82a53f152411581cd220545f6106911b06ea0dc41548ce0961f1b2c3688e5b097208542c2806908b63f7c96985a30b5a43f401f8a5b14ea4bec3ad8791039e00940888375190515a631e8b7683bf083488d81de842b01a422d82151dca2c3c2fe85689dcb1b0436483c28ad301a422d821504d215b42b4803f072a2c3c78186010c063b947f183c3078210340028007004a4a7c5468ba515ba203c3e487e9156a345416b8b81042e0a3c150896d262625e441e89491d86260a772cb0f0c02180c01f806910463aa43a08f0308b60854134856d0ad2173c1ca86b50cf21a0c36793411ca636e410b8005000e00943b8929f151a16cc5d28add101e2ad476e8d1500de0b5c5c08ee5261645f4039936d107a27444e690bd13b14db650589e9145242f63ee90bca2fb0a2c14787e322fa4c4c41e89d1139a25244ec84a51f914c4e505898d1d86254a985ca2b107a276a772cee514254a7e2e6926b002a03fc08280f0961f01a422d821504d200fc6b7929f1fc62c3c1e0529f80d2116c10a82691ade00fc33c8683161e394a6b7d1e5174a4ae2587c0070ad6169c30d85a90bd6187c845922500364d342e3929e84d31b2c36883c2842b01a422d803f09be13942d685a304d208542fe85ff190647949698005202235ba134c6c52526479210ac0690b4616b487e85af0ada116c01f930b161e49ac1348d991aca1b4c1d4821525aa446c0e58374a61701a42d185ad21fa15ac22d803f190647941348d3f041a1b447ef836b24d2184474481170f020dd4980c1cf0de54b5688d82d0a17b30fc1e590bc9dcb291451f91fb23ce3b92542ccb7130e1f444c7426980d215b401f83b121fa08541348a851d714a7e1038af706ea065c0e781fea52f07dc0f986b2a52718043018d6300492ad617d8ab484d308dc0d682d480d301a400284c507060e1c26782690af94a2e6dc89c913e6290450a8a2f136228141e585d70442453a6a3c5430c65133e40a85831c761f241608f7684d309a40348383070e09d42628005007e133c9458f032626180c6a38f77002a03cc93580f186ea03c4411528b84d24932700d1e11c0148e6152825ca02b11fc3be4e4d8bde0092267c26900d20e0c262803f0b0638ec06c84cf23ca49ac3008e4c9f9f289c41b8a369f3b4a4c4ed4e4d804a3af46b18c2d985a001c0be86d3074e2ac2267c069070613142c180d91c7609a41c38275007e3c0c2f585e9004a25f491284cf1c993cfe5018a13135e304c4ad4e4da44a475c1c38c7f198e393275ec22b05da0a946884e4d985a486c90f8387072a1ad43e48217253e29148fd91b1146d380647e89090cda4752688c2cd03d60dc2616c683075e2ac688d8f3f0035133e0028543202a13a2134c80d156209a436886cb00d20e0c1c38275098a001401f8e4d161e320c1c38381070613140038005075a1b2c61684cf2626180c98544cf9a22133c4be4d11853e3442616cad5054a3e747cf817b252d133e36285cf099e152c29a8c2c899f1b142e784e90fd20aa4267820b185a17fc7004c2da43a355c6164e4d8786005c7264d118b06344c6a34ab1901a09a40348383098a38ec558936299074af44be4ab18c02333c012428185824abc0ef4269901a01a41c183870bde17ac01292fb04d20a02497ca4713e6290450a92d50e9a30ac61f4281870613142f786d10d960a04497858285031b2c2a18280899f3da480a426980d20e0c1c385ef0bd6009497d85e9007e3c0c36286d10d96173c2628005072a1ad42c180d91a2218943118fcf243609a42679239149d133e90d91e1099a291c4f98a0514824c0450a44cd905e275c4e789d113b2201c4e64269a43618948eb8cc30b9e082c09f87a11a6e1d04754928b1906486c8f0897b1d7a24fc40e84cd0f7e133c36a8ab111f22dec134936ba6ca2794296894ea6cb147c290894a84d325b43df8268899f27ac5068a331f662552266d21b23c24d949b386d511f2240443a88551562129426684cf13ca134c4a74ab1956228029b3c9eb13fa14b44aa5365a436478498c86d511f221d44bb8ab1266f12944b6531993d627f4506925114653f3e6618005072a0eb4274801b202a08240a087a11f9e1d0464b897b2516499641789669a230e0c262858301b217bc2f580250bd23c0c36286d10d960e1c688921b0f9225f4160897b24ca20bc4eb89cf13a2276483f89cc84d337ac13493089a231b141c380070a860eb463f86390036065c3cc878f1a214c063a691d0a5bb05a48f952658bd60dd41058024a3a30f2c28f9264a2073efc166508d9e7e408e95782cca01f0bbc79fc1a926312ac650289f713c642344ff46a5894a2f921b5c47108fe1e8213ac4c51c763cfc9804069807e0854352880d00d22a942be9103089e4b4c41291e504ea4b749538ca11cb608dc69981ad00461a0c8e84275842a113c969803f244a00241778ce480d3085440686a504ea)) (q (ReplayFast.packedGroup 6 0x2aac1d1839b0d2a1a5c67383cf030e2ab40178a5ca87b12e42d68caca7c720849f1882491671cc42d8880c81df20843c788b2802703bc00952e3946627fc50789ed13561bfc1d0822125c54f9ea1193e6a8770f2c82c53e3a1c621f2870c57d21c216122b7c8a11ddd06be546856f0e4a06ba789c05327c5013603e804d1e2550e639981730d1950de4ba89770c8a25ac4b6897712c212949e34f47937e26e44c089b51e8e251aa1ac479087d50ce5088eef12b150c6003865518d150be2d38821284650bc2638c09104a3ddca18887ca85f20842d3942ea86311e42c0542f8afa11e443e8824a85b28345098fc3141e1d0c5095279804249e221ac021000a10d40718584a8570c647775429934e26844bf8be91289509e4c7863d132150964ee82d913294e2623e84792711508e010801f0ef5508676d86dd0b52508297bc585035e4bdaa10c0d30b01438e23e90e2a83f1f1433d825ca83b05d40044d498c8a352248bc439122d506e412941983fa462aa0bc43912593d061108f40a53347eca0389aea1ff4a6487f54159392281450a89b1094a088443a5413802e117c60853a1898e4e829a5c653269522ce2d18b13116618d4904c1112411504608a834aa81f11442c2540da7060092224c7f70891502e5ec88b30236482287fcbd9241222ca478c43911e115ae0fa90ff0ad63ffa299c53325315026684934aa78f20049e35407844223a2a02c341228d500ea0189eaa59f15b49675359a6b2291aa01ca3313fa1a94506540193fe27dc2b489e2a7ff008401187650696209a9fec82127f71e2440653f9897e17f49f49383104a1d9c9f98024a7eb4e0c9fa53f784420ad29fac821104a1d9c8c553f38bfa047c08d8585109a4dca9f8c5ed0b5204f431a53ef868635b400442758cbe10ec13a53ed8dde1f1416a4487802a121a9f5d38315c94fa62fe8820a7cf0cec3018826923b131448e53e594ea00229f1c04d14dd4f862d684b91022203417c8ecf08ba114c97588b2843f18f426a88d111ae21d4429821f27b718f49ed53df94d216cc9eeca8b10214f6e56c8a6f0cd9468671c91a0a7b306c47f44d898ffa36229ebc43b00114f560318e72a18343047d148f1922e450a2d0c82b1459004e00988f10b414f4e0dc8166a7a303ec07e825ea79f169424a862ea79b280c4158a04a337284c4158a149c6b1e8471a86f09bab37548cd883e986308dc61853cb846e0b4a9d5c79327562d726f2c1231bc94f260fa82cea78f086c43a4d0b85de446c92c8d0aa78310b49e08460a78b086c46c53c391a2306a84dc20b0eba426a608c57d182216029e0c78909014efe0d482cca77b16b45eb8fff101a2d7464d80f7234222ca9ddc623027e448a9dcc72f060a204a0d5cd090eba06aa9dbd11b065a0dd29dacc21276708e43e453b18972139a9d7c2fb03624b343e282d2a75b26ec10d8988a68f26fc10d898ca20b446c88248cb89324d1a214c8cb085140860b49020a723036492c9391275703f431a537988663d8a853c23926f2429c01253a98cbe10ec9a58f0108194e9e06c8584a15b08ac856801a966b12fc070823926f22cd416a85ff274b06dc0124d6d8cc208dc6b653a39ec63394219911aa74308e49bc5143a1fa450a9cfcecf10294d1e38c803f268d247632f891ca73b006c09e9376a68f1c6421990258b4a11822a0c4b90a824d1a0e6c1cd20490dee232837aa73704449ccc0f302814e5e04683d50011455600c9154a72b1d344ed4bf993861d344e2410b80be22ca015c221251a2fe4085802b15514df601085ef19453976114868d04c2195432b8e5c80c3018413248cf8c8e1a52426c519080e144a243c4b900ce4df21fdc84d119e0fea224c2e104360aca1fdc3f907f6112424348cb91960c92188c67f06214e4e88d9174a72329ec2c087c70dc60b4a9c7c9110dad45d61189174a71b43f45ec5387a70e27ca9c5c43f1fc14e261c98008a70f278c2cc89e8a70b08644b053838c022aba9c0c2c7086a16129bfc2fb15193fa611c8fe8a6fb43f4276537b898a15fc2be80d9085e006a9bcc0e1154a3ae4167858521fa496408284510b994dde92c84118c6a10443194f018eba3c0292cc5a524b14dce7ed8518a69710e43ad86eca68f168c27352cf9d7243f28d9c74d18dd41b621a8024a0bb00648364c2d988e0b4c0fa81bc961f20bc5234215897e161407081ad035200241ef840c80d30a94492403f842a00fc41280688d0718fc4b94069862201a422d8ee50b4616b49a5440d898a009406f85848623085401f882506222c3c034845b04d246ca188c06908b62c3c34183c1098a085401f83111e064172188cc2d161e01a422d868307860f042628005081a402c188821520ba16142d480e3022218da616cb0f00d2116c3418269078213148058fe3062239d410a803f20ba16142d480df00364b342e38481004a489475e8c2c8d07085401f882500d21a0c2d38b0f08b609a46b746838d064d1c1c184c5161e0854034845b007e4dcc78192cea6eb044c620537380d2116c10a8b0f0d064d1c2628383075609a4002803f0b0a03e4071801b0b9a0084088922518821f8c1b981d506ed4dc66a68e089d1b16a43148e8d00351a0e10a803f104a1a0a59ec7c70ae23ae2341c6cb0d0619e4587821500d2116c1ca86cf1ca638fc00284c50702) (ReplayFast.packedGroup 6 0x168c2a184e68e1325ec4618709062201a456b8c6128ae3c0c410887d284611cc23c9279155a4fc41528b4915aa006c608941f02ee18a468b868c98c32b5c46187090d9e0c443298c61168e3c0c41087710ede0fb448e8c8f06965084655868d098e5072630c8c300d220843b8876f191e472a56bc8c30e1201a414e8229173649ac56b903320822a44630545b898e1314a0e48c3918625eaa2cc2a527e708b4820470992f61c24a2c88c2957f20949f1882127e6413455f5459897e01a4369853d109a3f2c2885123a50a249256dc3a113e91c2e0e981d504c51c2656d897a802712943ee83a10a3e15a494489070e161c240094adb864e01a456d8735007e448c461544b8a9a2d2a891cf031042508c43e8acb08e61b4c89c854d2245471690d8a0713ea0e848e24adb95b625ca9bbc839139949768e189c7142647ec4f891e712b626bc3fb8c952532237a62fc3a124b92b6e193921b00d21ad4369854d11863c0c5a48b4b1042470c3a087710696042408a9377038225943fb89790e0e25ac41c89d1005e2672461c06925411756a2589ca864f515c4bd41c9945e285428e84a50fba18f452589f307420f2c2428bed18be2bfc2ea85d9118a230c47d890515b619b42b481c9064d515e034933aa8ab27ec41b8a02a8a708844cf5451904a2084a27c339067621b2a26d1e5173649aaa25c82b138d01a603489749b3f290c4168a2880d301a45bf897d1b3e25ea493c065054e152c4934d9fa896367c9034e9b8a6a3a6aa25c6cb2436481c36589730da22d1c368944992d2511e4b69445a0fe25aa9acc5511b413bd61108ef4a66722ec44253298aa22e128f9cb4b053a03bc2a884c7098a47cc81952e58da20044154813f0aa202fc31b8fd1023e4ca296ec51f0a4e2532810c13f0aa202fc7e8811f06e52d8e1d08b63042e21d447c88d115b6408426b4b638742097c12e804502d22d8a8f9cf8b23b705540044e7b9cf625b274dc4bf25ba144a077c29d1a7a08a493b87c91f8e197c942406992f603bc4be8069240d038e6d18e9b0b56160498e80e302362cea8e7cfe5142932763808c9d1a8b27d441689e8993b36e48f08c9d1476283483191cf1fc93276661921b074232746a28a1114564d64821c5d71169351690d86ff0e9a4a244168a0a993b410c5838d448e0327ec4168a0680d301a425c85a30a8618bc2738793007d01a603480ef0e021c0e5218a41105e2762380c6cb00d203bc36886b50aae2d1c90d861523c2330c8f991db142a293c52389f31472129428f83cb24e20e8464e86950e021c0c483801391a6004c60a51dba3b627d493dc82f1399476e8ed92099daa28ea8edd1f32436476c8fbc9d1105e285a8f9ca05139e20bc5034ed5905e275a737cf4112d91b561d086d4987f14ec4b64bdb800a0242299c9c11b12263a034c0ef0d961b4435a8b470a66367c4b6921b198647846ab8c3f138628cc51e89ff13da290467383a10dfe129428f829f1d5e210410b821b008a0a1c142899117b601a26cfc4b90b462c4c2a18d47241213a261fccc323c2355c90d8f41053e367c4e48a4f148e28144f99271187e129428f83cb120e3b546c480731676265a6cfc969053e47841e58e6f16ee241c48688bb12d6129428f88e91b3e13e2737c3cb23c22b0483184a50a3e0e8476a8073050e1b5410b8e6e9dab3b5427c818111be0a1410b88e8a1274b944dc45338da22d1c4b680ef0d6a1b443658b470a6647dc937829f155a486c66191e11aae49ec35a86d10d9603bc5a3853323ee424c3a08aad24de486c66186150aae47cc5238a0513e628e461f84a50a3e0e84483928911a61c0438184d10027004c26b51f7a3ee25b25a3c53b097e2d1c96ec5111fb643828fbc4f11c1e3d0467345338d961b442d18b132816046c2994f4189e2330c8f08d57243625f4999896916ee47dc48389c9140a3d044d851f796ee241c4b584a520fe23a44d482211381424e07786cb0da21ad493784931d26486c96e91f7142e330c4f28a15142227dc50686ff074238044898a0f14221bfca219079078a424c24051f78a7612fc5a391f708ea4382a21ca170e9a284296ecaad0d9603bc9378e9324360a7c8f08d570da21ad42788cc325ba49ee4e18a33147a27fc4f68a410dfe129428f83a11d5e210410b821b008a49ec4c852dd81de13c46618aad0d9649bc749921b23c21b4435a94431392293c5238a0513e628e49388c3f094a241c6c488fb132e4b7456d5443955a49bc74991f38d961b4435a944309e2330c14f91e1147627ac4fe8a35138247541e584a50a3e241c4868f2f1b1222ec10b898f09f247cc0399035a06a2b82a21c9691d26476c4b55441a1562662a1fc9ef0e9a27d28edd07f12f9418e8ed8a3a958328043a68a06955b008400b85a5085a3042077c6cb0da21ad441293f9270620843a0876701de2ab425c802506920cec08d91c30b0a10848318ac112d9418e514906314812b06560897a874724241d14ac1a3c22b049888b7727eb20ec4e64ac1920e24444bb8ac112e503be4108789007e03bc556c82127f24fd4365921b0e8247846ab86d10d6a470c4b68ce7155a2594971d21b12d608844d889a9133e359c1d0928899cf470c90d91e11aae270c51e92e314812ab68e18e7b079f21c455583a396ee25a2017c2210c7a129443887c11d5e))))) (q (q (q (ReplayFast.packedGroup 6 0x32e8e992e8805f00bc64f802f08224adc36584fb0b4e032a27dc8b31c3620944108cad101a131438e8b2f286a21f407b84fa81974adc36786cb0822032c0178e1b05ae18645d48311104a20843a086b50b0e2a3440581d91bc63ec4346887d15ae2a4431d87c508f243847e3828f054225e44b0947d290e1f74a425487a8de282aa42c96b290a26fc9d58a0aa90b25949d5946f907a27429d5c21b0faa129446c894b12b2200455f52b7805e1044a3792b70b4e302440681dd27562064186942f01ee51fa57fcaff28db275c41e8a2695ff51b441e89cd13a212941e5848515fd520e4c88987131e262483b89849cbb397451f53fd941623644a952b7a56e4ff4a40d47b12f151fe410880d0dba160297bd2f70f861bcaa3eca29107a2762a3dc967107a25c2a3cc983107a2632a3bc98f0df2264aa3acb7d28e14ff695b86d3082200bc4128821174a2f246f98d93067621f423c847328d22a3440581d727fa1f8c154800f082e10d65db84c508694ff63f483790aa6050a95bd46f005e1044410882503fa1b441258b7f17562abc00893fd0b6216cc572834b20de045408d947100de51cc3f192b6a8e71fa405c8554a8e3001426394350b0951be017841100d24304410882510fa11e4a3494672272230c56b829d206551a6412880d1966507aa33c5b1151a3b3c426c1db101d10460178411109a169c60488b3101a1c7459790eb81ee03f4651858108da18d2426c02f109a10427bdc7d512d530460468fc6909b2ea436592b88c33386c4598ece882300bc87586190b4e302440693ab03ba20645ef830d0e7203dc07e85810c6a10e4208849e903330242d38df3161a2adc22c931b1821186630c84bf005e2064368884d0a7a4384288838908ea4ae45d28d931ef5206601794670da5186630c86d128d2206451f46198c3225d2a36c9e90026282aa35c5531b4151a64b8883112f9519e5d5946592fa518e4b89457906a259a714ce7f09a120667148619805e1b4c30c8c090b4e4eac4064619805e1b4c5d58cc321d61ad4a2f946328ca32b440684a30dee206430c928f939642ae4df88351369186691f945d28ae330c4b483a121564a3c30c8a30a15718f41d0896d25123abc10d90aaa8cb2eaca30945ea8c7517c7ff94618b0e2062a2fca3b14d7275c41a8a26903336e4a2b945d12fa20644f488351399206631e83a112da305445a83cb11a22064535545d940e27ec41a89cea8af1f4c3e88986a89b169c604880d1d9e114c22c931b2825507e8e68c10a1d700bc03486d311864ae42a68c09279e3b3a461c069174a0a946f9830316ce2a3489c805f83b643ac02f825c864f25ac3e8897280d3468c546912480bf00d4035402f92ea25ec017831100be01a44bc8aad2671017e034802f0d9e230c065805f064e507c8e1907510421d0494e86b5289a355c83852bf93c625344d08a0107964afaa26c0cb23860c4478188210ede258432981fd062e1b3c647834b284204543468c4111ee15443798433093e25ac4b6896311022502a0fc8210e824a749178d5712c225b43ee89650d6a086c838ce7b12d225b48388976a8171f744b6522f904a2084436d04f069221b287fc551027e0aa462080211fa141c63228abe9627086c4b24abf9c462dda017c069005e032c4614541a0e2259a017c97b12e601a402f941f005e15048f28c9712f21c1c589896524d61fdc4b68d99104a0c5c55f858712c20b844048963128224dc4508c52962701a4017941f289a15062d18541081618d4589811121fd30761f58480957f48bc87f402b863200aa017c069118600bc065c4bf157d00be02f940b1186325c034941f12f625cc4b2907512f225ac4128821062e1d0492387070c7a470c35a87f712da129499c8eaf10ee21d42a693cf115a24dc47c939d183a07044b082e116e220244b1859f005e032c537541f80d21b4a428c85111d532263fb863d094a41dc43b8c89130950763fb898728020b8448389331011502e461806917364be64bd924792f220e44b351c5936e41ee3ee907aa32b491c501515584362582832d19b10564f344f891e720f13aae69d8eab208320ac51d4eab8c7a20ac3838a0713ea382c74dc3a11d5d39765098a03146e41dc4f84d17a38a28ea655ca4b147227cc50a801318c3292c3a48a4e9873008497c4709a0ca263a243c45f0e7d0e8e10381fe8217281c50b88d912bd038e5098a0311b2256a02fc70902160c446558c391956042c18880e30e1201a487e81771bc6017c1528ad680bf1c2487e810b062205dc6f18d570d9e3a6c25c860d090e038c03486b518c2017c0048655086a1a341f686f71b4e10844bc8977238619146a4874312260e8c4b64cab80d2042c3848311155a4792306c6570c1931860bb919521d61a3261cd40b1049042e38480690da6151c461810b0e6a00fc5568b4924d52b5e412882124f221f2085c4b91a7a042c01f83b307521cfc0ee81db18720022085c4b91a7a151c27384eb00be0024187882481c71c2425c829d0452318418884870cf6455487e801b1f5e042c273854b01c60c4c12e81751f8e0024217931c81c712e4114829d22aa43f4273854b02163ebc243801b15ae05d4346845301c52b5e114829d1f8e2b5c049467b8cf619dc72e4c618e1201a4369854716952b5e114801f066a06547554aad8972) (q (ReplayFast.packedGroup 6 0x179e0178c892386528c77a9075095e179c4c889ab12ae0b8458ec3230bc9179e8e1802f1912528c77a84af094a41d42f3897f1326250c1918f2f0a4201ec44f88df04da13e414783cb0fda15344c245e792c60b840178c89064625042f2c05105262c72257cd3b20ea27fc4c389a121262804560894d05c2314c149889f114222544558f2f127e3a7456f8449095e20740a6819f0bca179c52f4ef59a7641d44e58a07133226cc77a895f05c2153424d82931e622362587c97b161e4794587886d005e209441087e50fce2f2419c82a90aaa513c154800f20ea1dec4b0847308320e544b6929105520a3c4b58d9f9d862502587c86d083a00bc58787ef26de367a5dcc82d14851fbe83a86530e2a1a1c344839502d24fc43f78bb9128e26e44df931f23da26044cd829316092ee69e29205283e508441689a71772254aa10c82d13f5507e503899913662ee44af47ef8aa61fba9b7c86d161e4dbc9e2ca0b105a285a9b7c02f10da41d45878d3b23864a7438084a5240e4dba9ccc1fd0f014dbe518899914921664322887511a22fa44af8dc985521f9a587d4a1104921b64bd841d1b9221b458792e992ce47de417897c9deb330c5218a490c8a3bd2768c551054e1fb2587c02f1e0620845cc81fd23ee3b441a5486d961e48946e4841d005e1f9c58791f70fca3c0c2a8828f12ca25b41a4882110da4aec43e847308f225ac4a092110b0e4f144b052118c6a4e642c051f7805e1f942a68f03104207f456b834b0ca6508434386891c7e4842587cdc9083a00bc9748f5926de360c9f891f7161e2764a0ec82f14852c3e4b38cc312ca4a74587896aa7e3194c38a8e478d0e1a2471f8e46961f129495d8d3b2932258410d8be3112621d43228b0f14914dbe017936ea7d715443f24295a92e0a544a1536f8fce1f942a882aaa5d300bc78187e50fce4e0c2a88ae5055537264bd89751b92320a835c6530e2a1a1c3448e3f02ee05d48674dc9805e41ac6e487e51b061552820d03b0fc937266e4904124d54b8e64a8940a08300bc5c190409b9337244df883b136937268e1896b0f9a41ac20e926b25761fdc83a802f16fe20843b38765104a0d2c08d8eab0f86128c26384c51b9200245668173041e1e9437b87291946161c404893710ee49763228976a4b705d45665215a5f648467b886f2a0d7320c835926aa38b49e4414506b805e1f942a99041904a20843b28ae5104a107401787e710421d9c1a582ab1da3209401787e710421d943b38b7f03323b443e187c7098e13140048175159e48440b34ed18236496c2bf858508a210fc32a87c9049a1a2a755c57f0b0a114421f94712861388e4fd883b139d107620e897a968f147c25287dd0c7a388a428c4bf0a76144c7e59096883b1074a48853b1a99107620e9491243600bc5a38851146628dc7688eab17364dba755ca0d13d60f2c51b86bb13fa12943ee89c10fee26a41108eab20b2514451a4ed1946e3b448204851a9222d1c20e921b005e21444e189b920d617544dd88211da21d048e2485190a225d2644c5510fdd2ee611082e105263b0a428cb47005e2be431e9491168e107490d802f2386485483388510fda0a94154907524ba3aac78188210672480c2398c8e90a3419c8e1863d0fee1854017855124ba20ac3838ef51e06208419c8741191e11e423993f1283e161c57390752906507464482e110a22ee290ad491168e107401792a11da315343f68f031f320ce4901848f00492e6614e87e6968f10749234a9b84420a54a15441da922486c01792e9051e25ac20e829f20fa0a941548b4720ea470c54d89c1135228344c7895513d601ec17083f4953741d44ba8965090725b431e87f7238612949b294a4883b4ba4a48802f090612fc29d8513168e126c20e86370c5e03fc0898140890725944ba8973005e1f944b692e9090652442a6829d0542486c4b5828f0fba4faca4d8960890725944ba89730906353220ec49b173218bc05b8ed1083a0e0454d4d4d805e1f925d0c7a50f461c6c3c04483a3865244974896b005e25b490d851b0a9a1fdc2a8949f0c7a0a3c5d08ef51a9a48542414ba1851e486c7818b7f10420c5c3a0848317424b8a241c4a50c7a23a444f89071dde120c4cf544584361fdc28d9445294e285ca238bb8a94f18f425294a591d2241c2418968a88b278c4fb9445140d51263f6853b198615442a6897512e61fdc31e94491de9527e4a28221293d528e78194a1a7063fba77ace0b13ea285c4af89b307963bd2a4fc63d1296253c2528e239c46120aa4dc21b2576526c4e88949139a52761d08ec2a93718f410d87f729320144122889310ea20bc7055499905e257a9f5d3eb1e05525e1488293129152464bd9491267507265208a4b0d6e14fc2a981c8a92b275c41d8a26a92718f44b95491a6c620949c18fef291f25eca46c97126e720ec4b34f8b897e14f4012811b023e4dcc2c24bfb9aae486c41d89cf0b3226d44eb89db25762fea2d0ca2f0b4228c2551c22111d2227c55148c98452131c2628f8b23b62c42241c4a50c7a21c442983a10d7215a4464866d0e82120aa45c03301ea01aa269c9cd1292014426954898c7a52161d08e28a08726cc4cf89a3208626a295bc45f256d4ba601787e6a56f115c3d250e1905a272a6f1c97b19df20b44be44fb99de02e2208cba312e5) (ReplayFast.packedGroup 6 0x101629c8404a5330a944b04b478fa22d1a551c7e115452afe3ee8abea14f0384853505b8c8a416a440c7e11101381e3ea8e06a5131f74944510f802a4e42073d10f01cd201e3e588069cfb150c73e4c11846a3042948c625277519ee328867aa2ff4b946444d11865a3442616c22b18593a362d28e8ca2f31dd48bc4e198cba38628a5c01f22fd202e405914aa0f31f4483c50f5803243d283fc7cd20fd43a600a90e89d6f08ac75b4be38faa2f8a83dc7d120f53af61968ebc8ad31f742b441df8032077a947c019253d48de32d9236a49f048c92752578f864ab2918c4c5264548be1199354a25b202c8964b778fba2dda86dc00721b5389e3ea8e268a8b15149ea41ab802a06aa352c51f0d49488e3b893eea41f17e47cc51d98e5e3a228dcd2a515490c3e1878ff296e31fdc5b84ec583ba3b128b3c4a7231d303632e8c0ca1f7148c87d50d38972434a6d8c7db1b6145661569370852b0d5c14a48518bd22142875c6572871111e2d693b086f7111c1bd50858f864c0a14cc29924ad3ed640b91d89f5b11ec9184fab845a45627c7c2c1262d3de640b92229c2704447d5450b8a163e3a56bc3831ef11a5e0ee8fac83071c74709410b83061a5a071c751030e47f2050c715269500be01780a101c6042c56b8d932572364c2d3944d181220345ef8a6901ee03f43f285810c6a153421c849e9f171f0c2628acc9ef71f546c44f31a91615fa6d6d1c723f6284c4ad91191b593bd651b87d125313b0698789aa9d5727dc4e7894d1536268272cc4530e71367e0538fc699d714f428993970a21305e29f87ea975f3dec4b04ad781422b5c58ec5a7289a302440681dd10322f7c875830c95ff34b44b34ad781c6042c2a0c97112fa0f0641889788217038c050802f00d22eac1e087171ffe203c2c385a715ae0b5c65385411b061f9c147928f0426086c08545419ffe169c56b886d1ffe1c5c407806920ea169c56b8ca705ae161c5d582130a82042a1e0c0a1175601a41e085a7181220345ef8b5d01fa03dc31a849319450f06050802f0fca216c1e084bf194e2b5c656485b9c361c9c760880d0caa2a340ec81d5197a46e43d243c181c60284017885b0fce0a3c6c18bab00d20f042c385b10b662a345ae880f05ae07543ce8d190f0251d400f81fd03f6024c146821702175174109810b27fa20d44e888d91291216e050802f10b62bfc4368ad695ff2eac4068cad10222d7439684c501ee16046519435004611b48a94ad78b6216cc5468b5d101e07542f2486d8aa61f9242dc0a1175601a401786e585561f9a2f2c7a51a32127221ac9d1106a282a1e0c80d195a20445ae872d098a03dc3f283c10b02328c2aa847508da3ed2109c98d130620d44cc40e3814200bc3f3886d01c64304152829d15ad038e071922f0142209441080e306922b2c01787e7226a360c5cd87e510da216ca17887d0aaa11cc20c83950426386c16b8979290e10d44df883d136910d63f3828f12d6258410d8d9e8427208423c94690b6610d2071c0a1005e1f94436885b0a361f9c1478821104a07f418b8741100a155c1098d930696046ca3f85870b6216cc54685a7061e32bc53482d7039e4bdc3728ecd150a038c2a9897912d62ed457f947c81c72a1483a8d151642038ca4385e511b225122f2cd150bca2c744a44b21a8f2265258ec0e30bca20f44a94213814200bc3f2886d10b61f9c4128821285e2b5c43e942317522e941548bc906b611cc23c9413001e1554408841928ea084c72c92a890db0284410882503fa4e0c5d58ae5069621b408a85a71e9e2032436c0a1175601a45bf824b005e1f943f3828f104220940fe83170e8241d41a5811b10da1f0c2518ec11d5633ac026ca8523c2470c02689a1133a25fc4a289ad0c2f0b6430b404d950a47845d78b1d009a274460b8948963b26244a18993163a3bba026d1e105b22c842f2804d12ad2c8616c8a11129e185e9e3889317c501362f2804d12a625644aa8801278e414c46888930c2e37a46468a6f16412ebe4fb8987129a2ebc5004eab950a154c75589649d8322cc3938ecc9d57478483a91c312ee20044b6897508220f3a675c9b9137e26ec4da8981128e027c4cd4c1793b62ebe6298b1d90023b2a587cceb13ed21b69c18b7f195a161475585b10b6651d421f8b5d000e0e4490740a1805e0284594886c90ff3e543e4486d81424d8c01787e50bce216e41093e3104a41343b88f8a8bcf208441293830ece3e2a257c9630fbe09b220ec9690d7625e21fac4530d0d0286017886d15ce21b40178af9253a21b420e8b0f12f625b405091c30bce12bc4b29085005e322443f907505c2216c1708653191226cca0f895f072a1484028829300f61a1c70383f51db6161c4fa813d0a9a18ca43fca070bab20ac50144af8bce02842ea85e7014200bc64491c3095e25f484f802f191241d4170885b905626bc58e895a895f12bc50345e7814200bc6448f031f3220843f287e706720d8c2a6828f175e513c3a08965062e41d443e896108e6305c8e182e101c6179c46c895712b219149d545e7a57e27fa050c02f08d202844b644699912194c38a93f126961a1c2a6849b1d82459a050c02f2386528c64490751dea179c4e189b923da26044cd89c5128e3cbc2908051052601ec43f889f11be028403c81e709f211a443583cb10b5))) (q (ReplayFast.packedGroup 6 0x25523f7c82f14090136017804d12ea2fb466b8d2b0fde26fc4e5882d13911fbe3dd8bed19ae18f432291e50b9e2eac5718f1f1e321fbc70e4f1f975608f47c886cb27e2291c524882d14551fbe5d5823d238e3e4471786cb21c21fbc527895d13623c7c46e8c2518a5438652382e124553e4651c8f8d94763e064168a2695c72eac5714cd797da4ae45f6863d1906216ca2f4bed8c02180c5f688b719ae34ae5d48d9323c1335e32280250672208c3b88a47148a20dc5154bed8c0618045f686450c760094a4989770e3a1dc4910882297db49ac4b586030c02173c66b89650c8a18f431d8bed004a1d9c8c681ef1f0228e46958a269f031b2c7068a7d8f4629f43ce4d2b8c7a20ec4eb4cd78c76216c8f087591ffe1c5c7c8882297db00948c6834719ae2fb450a4cd7a31a0d1c11e92bb245610d4a4a4bed93be25744d882d9182510d69aa918c809b01344ba42498dee4e3a026c02f009a10d412485408b3f0a7c6be44358c02180c21a91c3053e0cdc57b802510463aa40f8828505160ddc11a80ab1a6d10d630186010492173c4b584351376271c4df802519ae0aa42cf8ba90fd227042a98bed136d335e11e859f1a8a37cc0a1459f937e20dc4e4443584921804301896b0b9e167c1548d2b086a335a695c2a91a5610d65d484349a5725c425282a90a3a34ac7f787e70fd2208c35a85530e8231bc1e589f29a57147425282a904361f5417087f70b3221d464c88371262479c4048e55004a34ac7bbc3391ca1167e30186010b9e08f42cf8df31aca00946a2cba51b262ea419c882303e20dd458683050d2e05fc229908516fb160c5be8f768b3f471c2cf8cd79416285441b8a128b3f086c3ea84a50b3e00947f7895d10463aa43b88d57148e23a460f88df136237ac14f8cd68b3f25c410d87d5094a1fdc43a88d10b32306c6aa44358fce44dc3f44249849222dc6614249975609244e489bf116e4382124c23d17564a742e782490b3e22dc78c8db91c3a086c6a28a4f086a27ca6a2c4a504361fdc64c83cb1a893c661548c338aa63c622cfcbab140a22dc38042499756173c45b8ae31866387471791c7043608f494e85cf094a3e044a98a31145e289c02887fd1b120b843e0887511be215c4688deb0492397c60d80770b3e29ba7c0c23d253a25ec252821b0b321fdc43a882d11a238d660d895e9867471c11e929d1866387650b8a0b105a2852619cc3312a628bc4d382e1182530ce10d8c33149e257478f89b10ffa0a4c8294c33894a086c3fb88e9105a237c5fdc95f11ba26ca571c701140922de30086030f7300942cdc33923190136a05804d290115ae5718822895324740044359a8d61b4c6c1412b98263874773404d92ca00bc2e7896b009a320c42d812b23960d6221ac3cb0ffa453a1acc85b047a517c71a8ba328c104ae10291c70255081621a8a168257320c3ea821b094a04ac4f089d51292275c3fe8d8900a21f0443a88df10ae234427b859b1cbe306c03b858714de3e04408412b894a1f5410d82d9013e0a5c5f188d91126161c9e388751ffe1ff4524409f92a620d44af404d805e25ac10d8bfb0b9e1804301809f009a472c4b685cf10b64d2a026c02f0b9e2fec10d896b0c02180c04f885b0f0608f46198a0b13a200944a782d903c21d9c8c6829702562f8c18b83470ad6224c44a89a3009a284453688a9116e1ee47c682b306b206140ce84a9040930ce42d86030c02086c2e7823d094a30cc0128767231a0c5c1a3856b133a525c0264c33a38e216c10d82d918661b4498b931e986708f43f382ab25ca1f5411e930f286e224a04fc7d5145e277c50a80250a3a1d9c4118317068e26c404f829112ba414c8e58d571866194c9aac71524414d2e4b993179c6a161c45a89689c6b2e8c3ea880d1ffe4c5c37b88f912d20e849a24c33942a009451c89f3094a1d9c1e583a10d721a944118c9911be07bc0fa8d5711f630cc71a5323933a307c4ed531fa806255446f889517c54c5e11e8fff286d4c3e16c821b17c6250242dc6cb10b61f928e5c6d110d912ae255929e97f72fec8e55303800a001c11d51bf88b212825fdc965100a320c5fd87f704361f3c2e7875910460c5c4b592ad094a21d447488d11126237c35291bf257e4bdc36885530fda0a3c15087f712c6414c4b852f7a7ea27a28dfc23d2576086c5f191bf18354b96827802497f708f495d87f704361f3c2e78bfb0d961f943f3851b051e388c95684a510ea326444983cb048a014495f8e0d12d14afe4a9883b12912fee3fb821b0f9e201411e8e23255a129443a893117f625c2956ca0b10762742815c7d520554a267e1891510e1206640c8ba48a9f153c09a86328b371f54029859b09a90bae28e82ea80271f440094aa38ffa2a8a440c7d51101304635c928881cf000c07348078d72201a464c4bf119119ee0018c108cf319e433d5179868e45e28a5c1232295202e4058cf0a1d30c0487452578e4a4eba2b4c6b90ad148de1f19236a33f197c92b4e5f8faa397a762c6971d892f2e8cf8bcaa5171da49f486591ea62d5c410860725154aa68d18be122494a963b488210bda19642fb882302464a2e5a886b3004a07d437a922108a6031a175c29305d5414e3f09052a2831f848a040138d7a004a015c7df005537063ff8dc09ef33de4945529f8fa64f6a5c0ca891701) (q (ReplayFast.packedGroup 6 0x15345c28eb4899b456440e893f10ee0884419899c86fb25b401785ed086a0df431e885a886b1fdc3fe8a4e86fb00bc2f69225243625ac01785ed1986173c1be8b990d6a1b448f98435099a24ba21aca4f1476201c4fa437da43625f44bd84a5105e275c4ce8807139a1b4476889490a420f22180c6531c9506ee026802f06fa06ec6958435145229045dc8d2b0602290221ac37d009a10d40dd8d2b0c7600bc31e86450e06351451c8a4723ca0a9445b4d45809a0df40dd87031a564794026837d037610d4381863d205e3e3264ec07b1a6922de38a80a10d961a1c308906b076a048c56a8f9e8e071914695802f0c02180c45b8fef0e06291a45bc02f0c02180c3dc933a886b06ec695802f131a10d44cb883713291c0e7288024837700bc0dd8a291322230c5208bb90603180430180250b3620dc51f41bb8e06230c45b91e512ca22dc461802f0b9e25ac0dd8611060238bc57c8af70d6a1b4428d855521d2351464e8a4f13e649c48e74301916e230c70e88c3005e22dc817921b12d6330c2e784a51b2240bc4b587cd0fee129445b8cc3005e173c57386d11b7225c42cc9043044232641e5882d13e906ee4b588b711860a9401781230242045c59d837306ee0c0456a82ff205e387490d8cc3005e173c25281bb1b2328bc52789b11ef214743fe83c9168f3c644ae41bb998600bc69f85cf168e1ad436887910f2a3d0421991b70de219840dd4b478f9a1fdc25287ed0a36364478c89710b3220b48218a3b13ea08845a34d918fee379c4168d909bcf26cc1e4895e9b3b235426a4d91934e0f244a94d4581de1f0ca0448b7918622dc99e48c39752230a610c83712f12ec62a98954916f22dc0174ad384424442381c02f131a10d44ca870310622662381c02f131210d44ca8987131a147425285cf0c02180c7f7802510461dc47c287031be635140a192991b211c0e41b899688d3085c8449074886b2eac4cb88b724090df64ba804d06fa26044df89b508d220f44e3437d86fa013421a8b2124d6430430c91e0886b10d438180691905216e9048a388e07320c42d9426886b191401785cf0c02180c5d887030c8a18eca49843515a6284221ac63b0d961f945c1851b086a2b4c4ed44358f7618ec0128435135a21e44ac4bb18c76509c4c98ad3886a00921bec97506fa2592234c9bf136a01a441d89c886fb01344b5837d005e11a42e78bb112c218648608229053a44e481988c928ce1f2493b881118422b4a65bc83d14252ec64b6897112c2186489c8bb112cd2fce4aa887913512ec628e84a51583258c4a0887991ba309454d446986fa49aa02ac87900a90df61be8c8300d2084a1e4c221266623721bec37d00d225821bec02f0c0618042e7837d0e0611a456083c917231f344bd4ac197e64102381c0250adf0d1c8c644698fa20f244bd92ad100e4bda1e4d1cb0da2471c3f3828f12f64ab495f84a507921d64411831712e21fdc41d899d0442414a1e4d3231076269c60f8a2a86fb26344c1883b132d0c6e0fd8822809b00bc026831b12ca17b42f585ef0b9e0df469583c914820b849ab8025141e27fc2e7823d0102082c4ab8c1313560a7c717833323c2426c1bb43c99a5618f4322896b12fa0f24925823d010225cc71786cb27e243821e4c23d0a9a3c7c1e486cf15ee32244bd82e110563cfa1e4ca39105628da1bec5ed06fa169c406856f079228fc5218429906627621e4c63d0c8a0f24234863d085115be42d8fff23c111a638e8a451066276a214c9d7106628da1e4ca3b0e3a29221bec5ed0e0617b411e863d0c8a0df4912842907921b2c9f8856e885328ec52486cb27e10df62f685eb0bde4894322863d06fa10a423487150adf49a4523446997220092214c63d07933b5451c437d804a28ec524871517210c6e4ba8965005e01342f68cc30bd617bc2e78557043611a42d3880d10221bdc0ee831b1752364c5d58df3161a32dc91f8e59088a116463d856f1582367450b89e5142628345d8944314222f9c1d0907911f23abc1be83c915fa243c40e842928593676252888511761a944b44ac18a9a18e435bc3690fd115be91f8cc313ee281c0128a0313fa2b0450086b70ade146c2a6855113c648cc85e829f066636722b7caf70c722684849813f103a253449f82930add0c6e661831b1bcd3e464e888331425379e4b58de71f22382c25291fb106627427c8c96b0faa086c43a88e9112624f44be8f9126b24564700ce0112f13e4698789669c031d2440e431b8b4e204411e880d03ba0c3407e86f70436330c42d8717196e48fc4b58f91226e285c4e889e5141a510c18d83a10d722074700893ea26f129444288e9117624f435289cd13ea50fc18d881c9f23153475f4469805e0134234897a9e3f020436880be88d317bc2f585ed0b9e11a49504b27942e120e4158a1288d31fdc11e8bed12d64a7410d8cc3010211a436586d109063c7c50644838906285ca2389e48907201c4b444698fee0b8410d8cc3047a02fc2418f1f142e253c5068e2f08d2268ca218323164e40aa78fc4a526ca221464c88bb0796500c6f5894b1c5e01ec4cf44838436330c30a94450fda0a7c24140bf8a9a126c0078fcc810304fc15485511e3200447e880c1017e0204012806f04160ccc7b44cd793a220bc50a4beda5d225ea5c8c6d109362e42571c9d717c6) (ReplayFast.packedGroup 6 0x4df471f87c307e924be06f801f04620cfc5dc82d51d724e84167808324b24dec98e8009125e05749be90091757005c18a45e78b4e302470e904705fa2a2422c8ab70c6a18bc9a98551028102860508bab0bfa00bc7748e4127f2179c3f24e4181422eac2fe802f24d617f44108d45104a3bd41a0887d159611e4720523d8caa002284fc6d315f1246e4cc909f132d0cce10583331235488e00b80150e7d3f9e11c80e1004a010c8dd81011fcd2eae5d59362a14f117c39d4b358a7a12fc288851307b20f545ff84bf00124a1459a832d214d48261968024975751945d58540a3e7008400f80df001210340de845125a9336604382a119b2371a8e7c22b266203648dd51c18cae40f28ddd3c905a539fe7ca8e7ea36f115c78fc7a50f3607c41074ea3a4ca25ea720c4bf253616125ffc2371c812de65bc8bfe8a5f12fc28885131e3e0f64751452b8a5e278c295894a8a5f14a4297894c9e0312fc28885131fb63c0289bc2a7182d44464df89fb13aa254c4c682d917c543a65138a2d13d22f9c51550e195c22d4459d441d883a25d2860c10300e13a8e75190738b0a41cc2bf500188360e1c800505fa0be25d2851d47713292fc61488bf0a13726a44d686f9135d41ae0808070a0830a444b044cf899e20542178a889e3f12fc288851307123c0675185849cff40f40044e25897e14447ed857c9c43077418a4ab983ba2ae26f1c45d078535169ef8e1c99b32d441444c498a7e12fc7128087200e17ec1c685149527194c62490530b05246e1bb837101fa050a050c0a112d9072673f8be88377522c059c1cd05a5028605081bb116e02ca078c6d115f102ce4b880a112362eac6f140a1923606ec050887305da0a9405983311d7a3db41b840b39236028446191e48143028448d81bb01e21504198882527ce208c3008ea90ef642240f887f312d625c419888250b9e3c7c15681c90552062c41b8997147226c4059895c8393147490f833110461d048f08a850fce1fa41b883770d6a0bc40a18fe50392154c9c388371cb91fce19882eb9016411a078c0a1123606ec6c98d451236364c8f240b38432129479688df11ce225444182ea8143246c050902f1236028415281bb04560bb412f887302ee41045a4833101e202cc71040cb88722a4a050c1bb0fe622dc48d87f3175206ec050896b12e24a74717851d19de032a5a3c2a90aa9032e25291d7238629044cb91d3148e26c410c8645110a22ec0658f2d168d0286365865301420c0438a8f010d124fc447b8cd90756446c7f4802500120cbc9d147f392d6246c5d487f314523c7e51f883714811fce4b884a50376246c820906b27ce0cc441188250c023aa484491c30b9e2ea494e851d12f620dc78f818b148a26bc10c8e550c8a1fcc8f38c98a1130a7c81b506b92362ea40dd8e0f2083246c5d491e488574104215505381b23b6a215ca91085539561548e54a0831c7c9bc4fef839a05ec0ec8fe88393072451c4ab98e7e121c55c4cd98e5233627e6c017002a1cea7e0d1e909f13e7e1158fbf1f82097c0bb948b1859388671087e68857194c38f843325f64d3462491bb08561614070934e9f1b1a3401f86889ef336e482491c69e9741244ab4f3d999e0d14a064e0f9c1e2acc300904a9c1f379c79e8e0e9e833ae40de4f3f9fd20022791c2310509233e3ee83cd119d0c0636583009e3f22dc4ca4ef58c060d144124e0f9c1e009276ac8b3151139be55980250c06209248dc91b290139464b88e4b907a25e270ec80d26fe203a6a2cd451566383c0128de79bce08e40708f229c1f007c30180df274233a40048df3887610326f3c771036e488c32f8d9188761bd26a2c6011e7a10e43b78ac71522494c2c2905d090e0b243784d2b99d2002261ec9af1e2630f248dc1bb1236339e7d285b10b662a245ae880e9237246c6414c618472343475c905700852ee6118905505192df632f8ff495a710e49d3940894bf007c06f857f0b0a1144691905d0b9a0b4c08190a7125e10fc00381bc925f10ec0dc8008923706ec45bcccf2706427466791c110491a4e01785ef0bd61d5446185ed0b9e1a4c45b9357148122de461897d2336216c1918221100e486c21a8cc3094a491451c8c610c7a425242dd2f31361201e9e68a068d27230c90d802f0bde17ac3aa85ed054a1334349802514821d4c67386b528911a4e01785ef0bd61d54349896a8eab0a9457b82291c1e0a143118f4b00491a4e01785eb099a230c2f682a50bde1a4c506802513ca1ae4737875384161d7484d837915aa232c67c4693805e17ac26688c3243617b421a8cc30b9e129442d88b70d4a237c47388e1114e24fc4038221064623a440e86470c921a4c3a98755214601fc03e8a5e900f26c440389a8916f230c90d82a5005e17b42f585ef13e60094a24820b0d6a3d0484d88cb15aa0de242dca3b247a27d44d9863d15a51c0e2a88fd080d301a44b244cd8da21332034c96100d2186401785ed17d913362a6849b0fda3ee47e6437d8a9a246a034c961005e17b41be89d9148613345208069106628fa266c02f0bda50721bec961005e17b466185cf12d60df403485a7101a20447d18cb31d9e478491f845912fa4b2c38184cd1f211c0e2d388111d9e2adc7d1802f0bde0a749ac88c916f913362529159103a24fc49e88e11dea1a9426687d113d6)))) (q (q (ReplayFast.packedGroup 6 0x340c55e8007004a2a061f5917c8dcb443c68441d383a6065c4be80a11f521b944bd492f905e273a48ec4a5157d1cee4e789d913a2273483d89d68e1328545028a41147241ec4f946e5905e27644e889cd13ae41fc4e7466b804234ac3c04557a4b24dea1d1cd4b2559081e24c862726f9074e05081970d96074c10385eb0bde0e8c01284290aae3c940f781f516be1e7439590ac8aaf155c06c948b0e6e4a3c00d8499171e2d7a2abc22b188e0b547df81eb16bd120e0f787a2874702841d181968857001c6e54387940e285c4d989991826257a103c1d3032e1b2c0508fa9040e0e1c011849306a64e841d1842b0b4a16a492c92e50dc910ae31a939b028215fc07e8cfe870f02840cb8207070e074c1d1842b004a120c2d285a924b2301c9724483954a120c8e7817502ee155a2e3caa5036606a42abd37b0011120e7df82f709323d7a215c3a308531b2c37243a38d964faa1c3c3010e2a38fc9d48bc50776126431785512421081e36580a11f52008400f87e5040e38743c085a90c4e1cdc3cd4207860239046958e3f178a47320e9c1970d9602847d4935917321f943f393f103a617ac2f7861b004a0cf41aa923d040e31cc7f343558a1648c2103c23118fe48f432a80e10e763f820e9c0a1032e4d643658fa9125e081c011849322a611e490885a50b52496439b87a503a632f456782ff870e0eea103c0a1032e3ea4497935925b24e8491e80932461065e0508197009a00bc03485eb0bde25843aa82070d26230c123c9cb138e20ac4e44207814201340348961054a00bc2f785eb0b9e2ea454993f3083a25ac10392351502120c54084a526ca20ac8f742078ca6081c12382ff03de48841bc813d1db50bfe329837306e204f40f881eb1db61bba123c3550efe2f041b842078ca62b5417f84330e3e433a0cbc0a1032e17ac2f78429048e187c2d29259004a081c9db42478142065c2f585ef085215cc1f685cf198618542ab90470746009490d880710b60cb475e8cab1a2e1fc48cd84a50b8e39fc79688df11f6234c44a87091cbe08640288c1305260e54474824705ae19ac93681b7123a339479f43a3814210a482381970bd617bc2b985cf0856422c75e8a81248a0e8a549c2a9027e15440088fd08e070aa409f8702885710a4215911b152608ac43982a51d7a05dc7b6825f00363b5607d837895270284214842b2236194c0cb85eb0bde15cc0088b69152615d421d92c8952710ac88d86530bd63f84549934d00da15dc76d813d020d2da615490208ae72bdc195829f0c460ddc79181ed004910a605084290b4e4892214c1970b9e3b545408573083a25ac96591e116d23e4428f84a523de3f942144f9f8aa23bce36987e49dab35149124d179486285c705929513ea293451d8be51fba23aa5d5cfe512e92da64f8883313992cf63fc89769503290c4fa8a4d0d760efa2b9c57324491cee21f8eb9175515ce76a8810832f155c05086150bce065c90d8807195615cc68b91d724d2330c20e86d315f22b9c42d919b094a478490f921b0e7628cc4c889ed04323a6a39dd2cb243e486c82945c78da63222245d29915021a1a0cbc573014249a42f38011032e16942e3832b21fe122c15293f31f3d171e050819724b216a42d292690022179c2b993a1167a4b9491e90ff091739ec5b44197814249a400885730bce065c197832b065a43fc24584a3152251645b4448b954a47042be906d0011065e55280a124d215cc2e385e709161cec7ca81968e770284552801121fe025466f84a30f8e2a4439d948b16d20a947d54b69a3ae4a744be8cc312c625d4965841d16d24b0c4c28943131224341e58ef296d3086483843a3a53a26c44cb821916d1065e55291c10f9215fc2be92a7032e08ac06f80d90596419400d8009074641b2832c01908a62a525b4d1d71482293c5258a4724e2191494d448b954a08c414f923d09163c8c5a084c5001205748da4573a4d202842f3857316d2155c30a921b100e32ac2c385a524b2446c9ec9065065e0cb401291f50f86198495d51f5900e47d4a0b86f70e82397441592aca0cb49649ec8ce5167a4aea5b4c557014218542f385732436201c6559269154a3fcc0048237213e216c5b48317065e0cb40128439269e160456386f7057a1d0423992ad0c6a04fc1b1948b1cfe097c8cd8881130a263c83d899096d32a947f980090372198411b85570142185490d88071956330c9d18b690dee1d04956935720a720ac8328a36a05708648154e7f9056256a2b9c0a124d215cc8298439085639fc3e3910524130cbc90450539fe62a949a790530b0115ce21586530b52496476d81b123ea4b342b992d4a5cb05dc9b652e1a4b229ea95dc0090cbe10ec7f985a5078624b448e938907d94ab65218a1713ea41ec51d529b942a28144f984a50d762afa39dc5811d720b5471f81b302ae00947d8842d0e75122e26283eb0f8e2a94050929b01b215ec54792ad25c2122c00d83bb035a05cc16681dd1f614ab63e392e7056e0a847a8529b8f8e2a94050858105aa2a440d9815d004a2ee4791846d012602a431a523da38248f463f4e7f9fe62a9473f52998d16076c34352698142494e2f392249a2f290c68b9067147532ae5208a3920ce32aa42dc85b136532ae6558a409a57390406f93a11a55390600f80211be5387606f93530afe) (q (ReplayFast.packedGroup 6 0x17b40178f0303a63cf40b941d3809a02842f6802f1e060d141a18ee910424ca4012847908e6484410f85a50b52496426392e482e7028402685ed005e179c78183451dd2208410a855115661dbc23c84732422496410f87c7098a2a442b88bc502e606b47d881d305a5087e2c280e1058e21fa10ac5ed1e060d041a188210fca0c440cc8ab308e618bc92c82150f862a440b98c30842b11e48e0858501c23e549c4412788de18da05fc3cb1e290206a1f89ec80d300642d28a7a809b028402685e90a7600bc2f380691bb22bdc7808b350a5d01a6050804d0bd200bc2f392250bd212fc29d8513212e329c3f287e91c4a3f6c36592590b0a08540348f01015218dc24987930f320e3414087c880d317a425f9097194e3f6c2c2853b200e31241c6939b092618da026c0a1010202fc026802f00d225842f582a5118613341be8693048d02fe05080810c5a049c78c86d1017e17ac6d9907c824f02843168081024e08ac43982ed054a3af47b6837d06f2097c0e6813f29160b4a093c0a10c5a02042a68127065e0cb401285eb091e347a093c3a30142171c2f7862d0102153417585eb004a049c39a921f15ee216c48d82190fca1fa435a803f051e0aa410f800f0b0e1d4c11b8239255e01b400486e5156204f47db47538bd61d4c6a78feb1fe91d4e9488417092a446c9db81eb0599171e31680a1010215349e7911b05d64e841d181270e6a487c57b885b123608643f287e90d6a4e7414782a9043e02542c38cdf0c5e123c01285c721190ba673f895c824f18b405080810a9a0bac1d181bb05d217ac01281b70ea61bdc0cb85cf1eb21ad457b885b1236086440387e9051e0aa4007821f0b0e1e043e287c7046e002421d85830dea0b040f88375024e232c1e29291072a25ec4be8e7f2336148425288591cbd232e48d885b198625ec4be8e7f233601ec2908051094a13f47428f5c8f0344145be849508ba3bc23a9c19727464f92174c0a1010218b47ac86b50a9a2bdc17583a310b6246c10c93a1279e446c8828ce500121fa47f98c4d051e0aa42c386f7043f201c94e8cc312f625f473f87f1164e4d5c415852111b201442528a3705d2087a316c0a1010213662a684d90c591cde08a863689073c9424183528e57191436c46e5892a10bc23046d5a3763fa485b466b843235ea316c97d0c57259c4198978874702846d9808085ff41ac8dd426993a226744a481ff894a3cb20e9cfcd1c4106ee2f78d2a832f08e45b540818142065c040804d005e01a44b085cf0bd617bc152902f0d2626ec4e189b9139626dc01289c10a3e1ae431e875317f23f92040c0a1032e074c040822b10e60bb4152825f03fe0cac81781bb00222da20ffc2ed14ce0dcc09f948a8103074c0cb80a11f524a740408317065e0cac1968269002225ec5698025211625ac24981ff0eb61b9456a81de83ff10448eb897d03fe51044658a11135a22044ac426981421b2c01284930bd6077c3948d190e561cdc92c813d1e9d077e24985eb0f4608341b292590c6902060cb80a11f524a740e982ff0046007c04083a312f619ac4b581df0e821d748eb841103ff47844b4878112ea1b5447c890516ee25b20efc19703a60bfc1d180a10046007c0408fa90cd625ac4bd83ed04164a7431686b504d2475c0ef86f712fa25dc465862b11ee06040cd81fe91971d344ba462b92d24784315878112ea2de436a4781941a12945068a33131e23f44d4462b947a284483d8a3483bf082c3d0849922364edc09e86250c56006c2e381de8cd70a7c2b98b412742024a316c20b19f21e8c9db862d0fc90e8e10580a10d962d7c9db813d0e6e33ec3f242ff832e02847d4929d03a60bfc3a08781150225ec845866b004a124c23c875b23ae232c35a87890f2200fc812911b06ea04f400d897703be066c4b583a311ef478447b89691226247436c41dfa046077a48ed1e11ace1bfc5068a33131e129447ec219157d232e0cb80a11f520bfc0e98781211619ac012875b23ae478423c849312f61d043948d190dee232c4bb88fd12261b640cd82cd0f8e15f474687e491fb330c48489731746500495688f792e62e8c47e48cb9a160da43f3478181421b2c9f88781092617ac3948b5f1a32446c67a87368e53083492c863506da1f9a17fc19701423ea494e81d305fe004439486b51502232c8eb8ad321164e8404a8cdf004a2b5437b8ed7152623dc88d82cd042e08dc004906d22fa0f144b5897d23c2330c4b48b8f141a28cc831891c971f25d44bb874d20f123de00c85a511ed2b562498e89007e49649bd863507d604f49e0801a95a745fc2f787029197232c88287c50f8e422c5698d2b00492a06118829f26b22d041428f5120a91ca605082ff1f52322457c908b27421ca404a8cdf004a124c3d1879b041a496439e88f7a6f610b45404729a11634ac01284930dca1e6a17fc0a11c5e1b2c64493f10e52126488d8ad50f3a0bfc10688f702f208dc1664ad58932446c39587370f2e496409e80d91ed2041a17fc6cb197a0bfc34447298f461e6c10687290e6e496488d813d01b2041c31a863906e64df403690dd1f1217ac7f348fd91fa25a2310c7a3095318843f24269836e232c56a826927da03842544ad58e3234241e180d9235612a2567cf5105a923f647e89090daa475255ec6270fc912a66b684a89527) (ReplayFast.packedGroup 6 0x1b2443fc3e71abd1ca61f192c88dab3d543b681b70dea15e421d8ab90da91c263089183042918b6090812318c1179e3088dff0429173654385c79e820b522d4c3811b9515c63b681b70dea065c9eb455783e207b435644fb83e607dc35641af80d200bc011913b035e1f2463f9026835f008c01087c7152215dc0c78ff680d300bc0d785e700d21f0c32d865d0cb2155c36285710b5213ec00445a980121d840ef93a08ae319643e185710d8a008c3b0849322a515c627d8ea080d306bc01780690aae1b143b0849303a61e8c3cd81d724b218d431785810aa21ca49cd4557835e179c926452f931e28344d48c5312a910b61d089e51836252a1b2c3e5212d082663f8192840f4d9460a41a9940e38d450b4069835e00bc03486c503520824003823717a2009406f9073097e1f9c3f2854d0aa2081c1f386af1816057416982d506b6045415586350b4a3efa104c1af005e01a436281a9152213ec004855711ee0824206838906c908263628209157a2eca1b2c42d005e01a436286ab042a1abc3b180df06ca08c4813436586ca0b3a216c02f00d21b1454881af035213ec47b80090aae075434b8abd0f490d9619f819283531b143ab8ddb02fa4b842ab84bf0a5d05f60d8871b0ddd01a60d7802f00d205f400381a9097e0d942b886c10d920f9c2d48025214a3af49b0842c8b5308dc0038003003e0cbc3be83a28ae31b94297c7e50a9a0f9a216c23702aa055c35988cb059906a6540817d952206bc2f38069005e10b4360873526b613ec0be800906ca155c00c900f05de009406f939309f60024360935b02fa179c39a85850afe0e2492c852f03524b44168442d80d206bc2f3802f15221b949ad84fb001223dc1c0838924b2103494c873506ca05f480741bb9bf228ea034c02f00d2000c003842d0d921e0425f83e70c5a00bc0d780690bce06ec2b8442d805e06bc2f38069085a15c21fec3fd0c6115c66958692885b087c0ddc32f244901a6548802f03761b040d785e700d24b842168571154a4f6401286971ea915c62e38009087624b2216ce4126bd06ee0d785e7005e2a4403492e1085a06ec1978364885b087c9d0870900121c8421d80250eda24b21b2d253035f00bc0d78ce706ca1f0c32e86591d42038455284fb0b0a4174011842d0b9913ee070891d15490d9601781af0d8a21fc2b88003000e08dc5e885a900421d845c68173172a1aac0c7815502ba45740088353013221cc3d1836506c20d743f682d309f615522d4c87f035e339c01786c50b512a4e00b8d208b53087c1978c828ae300bc0d786c5152215c43b081d30d5616141f0925e8ae306bc673887f005e1b1410f832f067e037c2d48585047200241c490da835f00bc0d780230ae21f0c32d865d0cb200240708aa50b0a1144549905d0b9b17340de81051fd12a4e0d785710f8600bc32e865b001203842c28aa508a219640118a891fd2340c6b74a5f8872297a540c2371a6600ba2b8c57123c9297e3b58ac68ae3297c11b87c91502411c2b88a7e950321fc52f802f046e1f240d7802300420d4c5408a93057a15c44084a9394fe1602540c47908ea303253fc2370b622a3454481ad835a0b4a52fc87f035e2a4446187c92702002248ed40f180d06be0d791e48b534d6c52f421f842a2d4456586ac835f00bc2d4887f005e230c10f8007046e34cc67181af119629fc36483e7123a4bfa53fc87f005e087c11b8d33035e232c3568b51123b0cbc95c48cb83fa1df20d7c23721ca06bc0dc881514fe0b4a10fc8c3151e230c3e48c7f058e15fc2c285b3043e00241c4852f03fa07e4359421f843e0022461c4c7276521fe017887f0d8a339c9d0891d097e3a845c687811196230a48ec87f19ce4e8401786c51d4224743b081730d560f84237800919da320c3d183670fcd29ee1d089e4923b339c9d0802f0d8a2474465823717a2009406f82cf15f21f9c15483692199232e67393a1005e1b144658009098a23dc82e91f3042a00941eb820b0ec629f248ecce7274200bc36288c3000e08dc5e883f5004a1d5c06f8eb9059e0b540ab815d0d5e0f9c48e8017020a328a48ec315201224741538095154d24766198b109187339c9d0802f0d8a232c00484c511ee230c1c4840d0b0a1d8c06c86ad0b9a07b422f84570f3d23de2be857f01be08541c4800891974e843848d09001203645488b149187339c82e802f0d8a1abc35580090ec63aa426281bd01be4d6c69182d0916f0f6c20a487fa572216e17591e490b344344b04793a3a628544d8895d1826265a3c0c2371a651d4e4c7821913511c266958f5500491b9635786ab03f61df2349c5c71ad918b697f85c78eda00922d4c6590b5216c46038ea08b5300bc5528ea08a5f1df419444cd9c2a28c21fac6ad031a05748f5802487471acc97f815d23d50df64bb831192fa0a063a28978848f1c9440a421f94d2313210ac6af1d521aaa050c65107ce028456641d388f211d435541738d5a11f435740a1a3b61aba026c5811946113c1fa402f809a02842f6802f1e060d144108acb1dd2179c0b9854d0fca1fa436786d11566123c3b7862f0c6e1cd42d4803f028202dc20b4173814201342f6802f116e028402685ed005e179c0b98f031dd221447cf85ed10421d041a28ab30ede11e4239921f24221cec3848587107239720b9c0a1009a))) (q (q (ReplayFast.packedGroup 6 0xfc7638734989b458c10a4c498b5616b47ef8735007e08525b5c197123a396c5e087e309be216c77a8fe124e63a8410a491d966a065c3c98b6b123a311e362875f16f21f9248ecb6b155a24725bcc85b1042208c301834b03f22de410f4c33871234c25e0c19717ea2f02618c3e70d55301e3b991c497f31dd44104bc196d63d1448e4b8f8cb61f225b5cb6b032e140c54e4b798d62196c7d64b6b832e0fd442d8e6e966b065c59a86030c022da60128b5f868e358a5a3c2331a652cd60cb885b164f506c4104b158d3e0a22577cd251b952b561c092d691e312e4300876f087223c42c2865f24bd23de02c84ea89e724dc49988e109e635a20cbc19711ee35147074ab58ede2aca47bc8f70a8617b46a648f78f262ad447b4ad38fce152c1554ab99cb619f43784ab5832e2dfc2f693bd0f26523a53fca8f12f519f672d867d0de9065e0cb8601287a1e4c9c184b9104211e42be85a324d5065e0cb8a7f0ef642744104aa78696207c08d858520e60014003839118d129fe3c993bd14fe523a552c8211046180c1a541978f2629fc0cb93bd291d2a3e41d8970950319f401f4a7f8972168c55685ed24e9065e3c9819710460d0c47b4a5f92f225dc3a18974832f1e4c0cb854b24d6111e7638446832f1e4c0fe81f7032e2484935492da6a225da490c4b90b5a4f844088ec71f0e13b20cbc793032e23da48ec79311ef327c935485b8c022d523dccf970f3d1e4e42d87b90f264cf2461d339147d21ce3678aee90b71fcc6ee47b98b46150c2f68f031e1e3d123cfc72900491e4e39493830f71167e19b859e8e53180c7cc470987ce085236acacd1b9605e400c83ba8d272a6c4ae462d83a60e2410a4625a2c22492310c9b923da26dc4e089c5074246c22ffc9bb137247b44cd8f2d128d09a613489ce8bf71db437a44cf81c23bd426745cd800e00941f387751abd15ce1538920899f03842678601005e0094281c775199905169e88144899f00bc07083f509072d5401243f5868642ca17fc457094108263b983e10d5506465aa8ab281c300bc03482090cb6197432c80e101be048c2bc40e1805e0bfc36283f515f206441fa82ff19ce00bc36282090cb2197432d87c500d203842fd8ea1004a0cf485c40e18c2234fc004847108fe03848dc85c720ba083c79086970f3d06461fa802f05fe1b14104865b00d217a42f58f5921160f9c3b181910d610fd601782ff0d8a082432e87c300d20fd42418ae70fce1f941548ea1099e17ec2828fe6899f184469f855503264402241c3f505fe339c01786c50412196432e865b0f8a1f0c0348ea101c2179c01187631a7e46ec24185030d622d4426745038a1e140c02182570fd5120e5498d23271502b632887c307ba14f480085150fd602b400743f5805e0bfc362806909060fd48454483805e01a417f86c5095217ac2418573004a065c0f58bb28ae700bc750820885ff0bfc2e680690ae617ec012832d10b515ce01782ff0b9a082432c865d0cb601a469f800923ca2e941798d031fd10e1e0c986b085ff173401782090ca219743e287c300d217a42f58573070e1b240088703012e3a840708fef004a010c43982fe8b9b173495c45e786a6171a2e6c0690bd600bc10487c51d42038401291bb244a169c5448577956e3f821c3c02f0412196432e865b00d217a42f58f5907ce0e1c5a888cb0d610e1e1c380250d620024267c1f3032d0e1e80a81f7032e0022104c0690b9e00bc0d782090d8a339c57384cf0bde17fc2bb87c715f21f9c68682a905ae0e1c2f385cd240915de03484cf005e0824362812301be007c63f85770eae33a478b4577805e06bc10484cf003e01a42f785ff01be048c63f8577207a15e22f3c79314091736380882d1416269c60989528af3007c2e645778d8a001c0c986af07ae2d3c2b8cb470fcd133e017806904121b141d184cf17a20092267c1af005e08243628069074608542b8861107c6087c2f384cf001115c61d18e4d07eb1d8c1058bb319f218949db43c388b60f0a104c1af00d2082409182eb0bde4792104c069005e0fd410484c5098e12fc2b8800914be18422b8c577097e13143e3802f0bd623dc5484209835e0fd46c98069005e15c42bc86c10daa082452f8024841300bc03481af07ea364c2b885790d821b540128d930d821b54104913a8af30e8c10a87290c2115c60178d930bd615c436086d5004915c62f5821f0d2617ac2b88e4c87eb06bc034802f249a0bac823832b065a15b4012901514fe11ec19441af80d200bc0d786c519ce0e8c1fa8bd10c4200921fac02f00d206bc36283a319ce0fd42bc86218bde320a2bcc21f0ae200921fac02f035e2a449ad8ce700d20fd400f85ef01be18b40048579071238ec82e8d23037a3bfa2bcc02f00d206bc1fa801f22961b1481f43f58d8a0e8c10f83f500120094267c4fb032d0fd636283a3000a009438487630aae18821d1c47b08fe1aaa0d7c069005e06bc46184cf000e08dc6998ce30aee23dc00f812319d21df41fa8eeb0745133e4618a8f244a06bc03484cf0bde4ae2267c02f00d2230c3e4891d001200945408611230648dc94b84cf156a0b44546892d1511133e01788c30ada15e4267839308ba3b92540c5a718122a247c7892d885e160a48ec0090e1208542d3838918123e3c2c148f7804a06cc16a821f03fa) (ReplayFast.packedGroup 6 0x129c2528a088913122420c4aa7944228b47a18a12954b33f42c48a22953b466c50b493b800a0262459c80d08b218e2444c47308fe18da42dc17510a312ec25e800890030a946b540c180ce0a9c2a590f901811ee610781eb03de0b32101c4a71449078e181880e838f203c40681898b763b3a0a5c14b03c6071c0c4888904051e7e32886c102e632aa3b6c29705ca164446c472982be1f1c3e281730d5a1db436e8e3b004917b63b7876907d116963298edb0d1a05dc0ba8ead219d10360c086b082b3281c56d8a3a809b056420685ed005e216c410941b0b4a0564017840d10b617b45fc8c71099e4a9458e8f031dc21ca4360804c8e53056420685ed005e31c42d28729232a21449218f03099e2fe41a592a5163a1e7c41087411aae486c90f87b9187a29144ee89af146e0b6c110863f180e21dc2108937239a161c40447b9881a056426785ed005e4a9458e921b18e21694394919510a2490c3cf8d571072276c4e8899d13ae1f84110863f10ea23e47ab8cec8e53103478185ed02b200bc5fc85a5099e3b849528b1d18e21e7c42d8d5710a2281450a89b1094a1f841108729009a0564267840d0bda00bc9528b1d18e216943cf89b10442214450a87e1140a12944ef8a4b148e355c90d8ad5147250543e088f9114e2f9c54d89f31bde25723cfc9c9138e20e44da45a5881a17b40ac802f10b62fe43cf43bb933a275c4a482211a410c3e31f8c5e809b2bcc328830f009a15342c285a524b213141dd92988e53281435a86c10d92486c90f8ad514723a6c4f946038e3624ec3ce4601868220922fec8e9170e09aa2d9d2ab1a0116c631f89d6881b0564206802f1ea61da44108601153910360ac840d0bfa208441281fd15f6009426790e2881b0564206802f10b616c401286030e5231c493545b19f2e358c3ba81f903de49ac3628ca0881b056420685b1005e216c5b445b18c062cda206c159005e216c3dc8159005e216c6a6840d0d8a2d3c638875f16f2180c552882316a207bc5d9857388061ac2206c159005e216c6a68d150ae6209441087410eea0d2c77088b3081a161c54685b30b623494a388c49154e519c184880f26621bdc3e382170b0a1084603930b107a27444da89d7094a20043e8863f2511301e8fd89c7148a28dc40087d10c7e21dc48986d6954f05640178d151a4a31243ba8cdf10b62c845428aa70946301a624cc3d107a35ba61ecc731425301e4b39075107a284c4e38a45135e28dca128801052218fc70387c11c52215c61e457382b200bc66f8d4d0b9e180c949834b1892357c60385731adf27443f0899c99bf146c6cb8db88ae7345460389d113b626d44ce89d713ba1f444eb863f044220042528875079223e44a4857319bd301e68a8e4b141626fc4d38a2b144e129440082210fc21f4431f8d2310ea15cc47c8c069abf345424585871a4a25e441e89669a4b282c4df8d25094a37bc6914d4d82b2133a6a5c83b137d351648f83d7082934ae963933091671b043288e1b1166013434b8ecc9a4b269c1108db91416269c5158a2714c612943f088010c7e1f44714440d901a204420691cc9a4327444ed87e11a423bba691ca0b134e28ac4ea8953144e1f84110880115361f44690c63f1d9522464fb89b913422c3c75587e11121346645d84f89a2f22ac9464b6b81be41ca35fc6510d7e1aaa57dc4bf023e046c5b58afa82bb05740c94d0b8c7623a267fc6872532429a67dc65d124933d6557918a919f233c554429b8452020c14d4ced99be276a531c9fb14c6289a673c651215d337e4e68be713ad17662ec8f0a999b200431f8c989957194488f4ca38d82194410a460182b200bc32c87710c0618042fe81f903ea087c73686f50d924202650cb4f0d6229f42018bb2989b08846264c738fc226ba634c2210fc23aba626c7e1193131260ac802f0c0618043608651043e358a245c81109162032623ca2913f627a43528a0a980f43a44fd4b6b96d61612383c70712f12f0634b90f28ceb28e433a8a40806b00d40044b6b88ea0e248394b3586864efa2e6c5cd13852bbe0b287c895ab291c31f8a3892530f5c1c9491d936e27042b489ba91e3282c2b48a2685370a6c1434793802202e233ecb2f003620540ec86888b9b26441708a40891732cc73c440d83ba3962194cec91021037606e9072861f19440e98ca10d0e3f34245403f8cfe00fa0cbc651076247049af415982b2151c6cb819684771f844b6415982b217f4104cad11f9644ca0acc1970f2612e459a81590cb21da4104830f0c02180c11d802524e64a5c6d5867d0ddd0c3e3b486592332301c18783e71cda38640fc832884770564104819709722a643b486590c02180c49485cd09da4bac01a93d68413065c25c8a9917fe379c11c88f100122a746f94159966a065c3c984b91782082432886c10f9210340ac83b10476301c93987090d5e007c813423b8c02180c384415989724a6434590fd049a056427680350475103625c81970ca21f24360878126b608e45774209966a065c3c98209188e247459a8197097231842068ad525ae196c86d87c8881b247463082091cb62cd40cb87930c02180c9398c49268600943ba8b788413065c5b58b4f123a396c0cb84b918c231341fa92d70cb608242064c4d923a318425c81970f02396c300860324e631247f08c4c98c3)) (q (ReplayFast.packedGroup 6 0x269201fc03f15592c3e2a18e72893b127400c820e95d300542e44a4f9a7231d2497c8f712a900c60aa80308fdf3a8435547bd93aa269c4a98a9b137d074e6198e9f03a630c239ec29d17e900c649280310c491c2e114829d1a7e2d348048b3b031e448c0028d368bcf196c2f346c3a8ae25f2309c93f114236c22f3c381177d16c62c3804d224a28ba279cd23137d1326362806915ce5192207c5d312dd09c64fd8a6318be1342059c22b1f4a0be44078b5d258e03e405942578aaa1f92034d2a900d106be138896280d31b145cc8069000e196c5df8389035e1d5c356819309f61bd20d7c6c5173201a4003865b04ae06bc4be42578d8a1d7c356819303f2381c2548826839b382c0268692835f1afc36287e50a86486c3f3828f17322ca47688ae723c606bc26782572562073449742578d8a1f942a18ae7173201a4003865b177e0f140d784cf1da2146c59488910d7e25ec8f1921b0fce0a3c0e6c8171c12259441784c8835f1b145948b9923c61afc3f2854324361f9c1478ed115ce1a4c4bd81af0d7e1b147688b2917321f942a6854300d2001c32d8bbf078a1a4c40b8cc723c6486c12b80050fce0a3c30a8ae712c607343a086ad0302064c2ab8cf90f3a1cf476b81dd26da4cc470482171d9609c20e6c51b0d2625ec40b8cc723c6486c0e642598b2225ba12bc0690d8a2e64003865b177e0e2c6fc87e6839b095c0e68bbb13ae25544f58a1b0bba0c7c5758c9484af273c18f8612839b25bc2c8927b074246744688b7b128232544b641af835e26a431f89ac835f1ef40e6882f035d0736909831f0b6106be4a48d2113ad01a636287e50a9a2ca4573840f00d206bc32e9038835f1b1435f8b9915ce2ca43f2854d081e01a4279875f0e821f9c12c824d04aa07346ed828f0a86146c768817b177e006438581db0c761f0ca1a87a5255212a4313921b23ae15f42f386c3035e184c12b89648d870b4c166811b1e49179e18b82cd1c1113ce35586b10cba064c80281ed03b61e72207c3e722ba008c66d40698d8a1f942a1854d0a362e645948ed10d7e2b9c6ed8069177e1f0c3e292a92436103c26786930d86331c8eb87ef0e821d843b184f30b8e179c18b811f0012010c022861312de2f444688afd1c1e25f2309ccc7134227dc5038b0f13f23d245748e0e89e7522c9cd826309e61a5c7a7811d0c251fbe358819303da07e40f98cf922051b0e362875f199e0e1a207c6c517324aa4573840f0ebe208441186b10bf207e41a5440f8d8a2e640348bbf0c76376c3f3828f0fca150c5948ed10d7e2b9c90d81af12ca103c12bce09247e132416d89b1149e285425282568993274425283ba835f259435f86c516521f942a18ddb17322b9c4b1897d1da21f9c14781af0186486c5df87c30c76095c26486b10326008c0f68bb3095241cc349cbbd15b627da264c7610ec613243f789ce89932b6c01285ef20e5095e91f8cc712ce08843e088a704ae335a0d7c9631c12331c71a81810d5e18ec4be921b247e331c0d7889f19ae38647558cd5044212949244257905e1a4a0d7c8ab19aa3892034c6c51bb61f9c14787e50a862e645948ed115ce000c116865d012a1aac357875f0ec23aa40c081af04ae13242f78069069a385413182d70d86301c70e80c31c9a3826704915925e139366638e35133a26cc41789b09c6b475c138889f11564fdc712ce19139538762f785810c52049270cc9b5105e27226b3cd67136109c66b892c504e13856a45806b01f60492264c6c50fca150c001822d165213246994e0f903a177466b4de19a5228225e8cf2b09ae2e4e4f983a1147115261d0884089e7098c2a482f509e5095e12b826306123b3c279c4991e3d095e12b831380d6040c40941af8ebe1b143f3828f0fca150c28d8b9916523b4435f8ae725521bdc32e822d0006486c8eb8ed726620b5c0ee8313035e25f466b897b105e25244ce89d3139e16442ee84f310111afe36286511726001c0ba87e50d7e15342a18acc8d7f2f4435f875f0d8a2e4c0ba8de10e4e2b9c6414bd18ca21b145c981750d162f440038ae70fca0ffc5668dd122ba0f9c66dc76122a52ef656d8cda97272e4c32886c517321f9c5de838107162eb46fcc24d0f9136a64ef8591139d2e4e32886c51bf22e643f28bbd1c1e151c2a683ff1b522e4a707d15d07ce381c0c9817297271b143288b99177a1f945c18df915ce15542018e0703262e4c6414e078aae2eca5dec651177a1afa6fcc6510012130c62e4df38bea14ec2894de79abe2db401090dc9bbb3ae482b82ce865316dc1944d25896e145428881211a4935ee6a690dc9aaf14d467e8d571abd35be3fc87fb143d06b611b81ac9ad71f4c1224d5f8a6a12dc74a8ad09aaf14d425b8d251a9b00840908b6d2265349686e809109d200142df83bc99fb12dc27591890062001456893250a2923de03d87e10a4a3d0a25ec54b097a23da67bc8110e4a2f82655c0510a5a135a650c08723fd31ce2a187e4945f33f45118a2f0b12281262fc52b13d214b44a94c498be2454261ec80f101a0bec5f04b638fa22d8a4cdc9cb1376266c4df898119ee251a603c1d3087d2e1e090860a96f3333452444898f8a1f1c1c943d3874e00941e9848896d30f541e9860b8c1601343084b3788be171257dd00b072611342368440954b2b6c55284d495b7) (ReplayFast.packedGroup 6 0x46c3c486df12ea157c1a682d30f8e08ac2c287e70fca0aac2a8854b016a170c083455f8fe20454091811b0e820c5c1978af520ea2594765893712622bf4454881d12e618f443b84a30b0a25844b7855f16e13b2e3f886f712c20b84404882d0b0e3d3c4b84af58f1a045457a4d7184423b2c6b8473b92f625f419a811502461e2c3a086f7105e320c7a786370a9a435c29d873a9f9b045409187890d2e3d3c641835b0fcd3f2e50c882d14493eee3e186ef08f21bca7dbc7c3098212fc7d8c6ef0dea114c21e4f9f9042208c6678fba9e63317c65391c69a5313d427c85d11a513ca622d84ea98f30cf479448c9951216fc7d240bd8a960a9c03280bc8e170a744648c7902ae49dc3858f3086a3008401183509f3727ec4df8a29134e1f4411094889f3313c48e18a3713d628cc4aa8a3513520f2c530807b1e75017e0e385511736208441294190ede11cc6598edf0c6a1a5c02f4f959296055c4db880304420f2447485dd113e27d454d89cd038e2d9c571830300bf16ec02f4f9193a2260c4ce8ee712913d567aa89909f1327c441e89cc98a3227c46f92df18a112ae47d88d309553e1e11b8f8398aa34ca796ccb3101d2a7e4c68a0b12a6306c54f8f2c9edf2d5c5598cc196ae20946b18cc097d725444a2895717d625627b2c64504321ffc0e44f5f944226bc51f8a4517d708643ef8bea9ebb08640e44f55930a1a944c44f458b5e00ba77bc5431e2a13a4715805c9bd700bc4ff8a1d1e36161c82391ae988f148477b8dea954b238446a86931b72311c55293049e8308a414e8fc7003e047c0ca90089e674f440a1439d8f9a129c2968f2b09a20e7402780491e653cfe0dc93ca9b9b191c6e64f3d8df635242ad88089e2f19740c68d610d59085628a82150a213c5686b91648b73019c2dc84e89e1f2f843178fa3101a116439c4f0b976e187420b41db804a064c89d417b83b605ea781c7c71f053c0651d8a270ba6286a5f7d1830d662d440918bee80bf32cc02f87389d33034c2c14c178b2246725fdc71909321e6a3b1d11b065e0dd23b0c2a9182d193e3e89488889715445a741a9839a285c0d48a9f17f5054e3b18761004903ae32c8e9880031edc22582b5056603ac0a983a50002211c5f28863033a193a77ac63f0c7a256495289569d6f270c4ec89ab1536255a74ac1cb042137ce4dd82211345336e2f9882698b730947a44ba199b618ba5c0c9e1009a274a589c4ad157d2b8e9078f77157b00942fb904a95433a5457345b3923a34042f985b3179a49e4542d4111881247661e8b2f0b7a0bf440844d38bba46ca1c8c8110b7a32ba1c7c23d150a073443a889312ce0e36987896a826b3ffc38b85bb0b7a2f842d3880f03aa073c1c8875d0eb600941c7838d157a4aa477a89991ffe169c4c585b7130e1c5c2dd85bd101e2f840ea81cf07221d5c4c8875b0eba161c5d087e30d961b444c78985026a25b42ee88b4826b00947348e710c6e04d49cd811300e2467c75b8c5a871f169c2db84a30d2614ec2fa8df3157a044c31b438d99ee2c4c38b8fff0b7616f42d3880f17c207540e783910eb61d7401287570e823bd416b85b70b0e4aa41478cf71cd22af45d086b50fc61b441c686cb0de62a1421e8005000e0e3c5c087c9054209e44be8df31aea23a43e08875120e215c4688975123a134c57189fc89a7500498784d2871b1c5c7ff85bb0b7a169c4078be103aa073c1c8875b0eae1d7477a8abd17421b4435a80250e820b5c2db858725521f0c33086530cbe2a141c68f01008a4bbc122889711262264555887510aa25b44b9896915425002780c65f0cc200247348e3d0c6e04d49cd8113233d2af63c78abc87231bc454187a10722124c21e4ef59ffe2f8438b880f039e169c3ac8efd1dd53bc6a4988769dd7203437786f10b76197c21e4bf3941a275c5f989c09dcb49e4411847f10493b4622e84e69d9b008c1a94ec98742252a75bc4c10a250be627384e908ba29420abc2f910223adc0ab804d1d8f16b40704eb785f2203c408845f185a08ac0018d2b195e006c75b803321e934ae00a81031ec1055e17c880f1022117c616822b1eca0744633801b1a56040c0ab8f60985b08ac17c880f10222bc4597873301f24b1c0ba8c2c9d570a944b34e9d9b5e0e2c3574c6992aa253c4a8894d128a251c1d087d1100631a274dc9ad17ce26a2690c9b713ca252c4f18d21133d3a5615281e306062d245b38e9b1d2a2f342a686d29d370c0c0f182a522720186597868100c13a567448373104a03fc6b24e8986760ce47b38f6f06f13a167bb904d1cff3e6c0124e798be616ca737c309101d39963ff8e649c931c743298e4899ef33dc61e4e5d94d22052726c589094e2c1267bca8b19ed318610d84ad019e01dc0238e9d10ca2262491c92318c138d614f8e25866e0a2a70ec2192665386634787e704aa203a70acc2504dd383e275845b1925382e08285ca893b29f424e9152842b143c09082149bf32d9c0f18dc799662cda621c04f09a9051615382291886371c08a81449a7f19446d58d37a1b21aba691c9b3142e281c4af89e113963486290887899f318bc31b8cdb81fe050263ac5b70a623e1c409474f884a1d3c36b4bbf8d2e041432f8bbe98631a5c082865f0d1a2efe22d83832602006a5dec4bb076213b434b868c969b175c2e889b3009a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x221442a827112fa25a4207921d23c248fc128897d10ee24fc704881d28ba52148314e8fa43a09446b986931a4634ac10b8885117609a46fdc83512e134ae9638d2b02b640b26f5cdeb12ad35ae4c994410db117fe8f08251247e41d443b8885127e215445d85ff1e3238244ba897d12e2207441a93948bff48fc8e394290bfe3b0498381a9197b0c8c93e47938f261552604ca0f0bba2872466ce8f14351e9683a8ef112e91c9e83a89611ad625ca0eac80d101e04143f2872700362c340ea87a50c4e17942a38dbf009a5192393c7e700324adc22b83671e3d1026365872708121f9c406880f020a07541b391b70035102639386cb0f4a1f94406880f0c4e4adc08285e5003610240ec8cbc842b14f436483dd14ca11fc10a4465930a2f9c4c3437b88ca068c44688cd003a178c1bd4bcfa34e39d249cc5f310421a8428b48cb9882005c07f90a086cb25e476489710a762bcc1b2897b105625f42f9928b0fca2d54465882086cb25e476489710a7624e401083e50be20d9428b84c316aa40441d7493992f23b244b8853b0fd237ec5798bb512e625a475f897d1066259c77d8dd915ee39a44b0896312ee1f4c10c87db0c7e1be43a287f9179e173c2f4896f1d6225ac25b85b709ce411c1ca8965268a0c8c49c4bcf92f239a44bb86f90c7e25a45e78c41026e0da486f8c090a6225bc758896a9d7f25e476489710a761f9457989730be64a2c75f88209d9320f4418896712fa23fe7cb8b5711fe3302465c97912e63afc4658971106225f48b68cc0919725e44b98ebf1d921a844bb86f90c7e1b244b486b50a7617cc2f4897d119625bc3fc88331056259c4bd8efb0fd20bac14f907512c61f6c758896b096e16dc69284e69d9314fc76a89710be625f44198ec89dab20f4764cd8712cd3afe35086c91d7e250429f85170fd202146ec80a9210e310495c4ebf92ee1b2435a89791d7e25c441e883112ce25f47cb8c8e9d7f25a4899896b0a5a026c1d089790df218fc84b853b0946130c62085171082044c028809116962582199c01f06652d0e1148287168638660898f32975f15bc5d74d9f92ee1bfc4b94d3f9fa2208a68ccd1917c134de09f8ebf22ad346618290a898ef23d44bb4c31841646925d7cb9b241e423a0a7c64911d2053c34c4b919d9225325b8cd370d552cde181881295d7204459b880e95bb0c2c7964327860635fc0f18caf0e4a30c202fc8bd00bd06267d181890721094612883268b6741348278c9084fb2ca429d827d0d9e16ca452c9891aee175c026899884a309445d747238e462dc21dfc15f1f0509465c883bf114a30d412848a5877e44dc57383bf04a22ca4a3d8e188f7b001c32b925a84a3094432b822d0cef05d47f3830b165e2b7434642519c3209441528c2d28f50ebe4be82539066259a128c3bf1df23864128867703c651ea128c3bf14b21f241178009045e09441d7825322d220421d7c265075e0c2c597880c84a31a04128880e875f09947678697075e1a32306c83112e10c4e12d8312899b103c4b843bf899a0efc40b8c2d1c321e0c95c8229053a0c0c57c829915ee097436086cf02ea367c2aa44cd899a0a9c306806186062b9c030880e8c1b0efc40b8c2d0c1a3862266c3bf1c3230b426688170c1b1e0c95c44cd92da30b48e383bf102e055c70c87830f5a1e9c3d48ba90b4a35cc30684cd12a6269c4df832315d62372306c8311c310efe4b683bf0d822e641df86c1185a2e0c5738cdf0c32055c3068d3f078a31dc3d687a712a61ef44d388a500f6346263bc7ad18ed183662a860c98ef25944b3896f0ba22b021dfcc2d02ae38643c183bf0b4a25f47ed8aa11dca2aee43e88210cf3048c30543bf9c321e0c1df8aa112f90efe6168f7904520a7401781571c321e0c3d385a517321ad43678679077e3f6c63b8fe7062e315416b830b1f8e2cbc039880d0b0e3b5455d8f4312dd2aee3d687ab0f4e2aec514931107963cea7a1c7831e86238c555883d1f393b563d787ad0f4e26dc4f489e713de17447a188e11b810efe6b983be9c3325e470c83269a5f0c0c5ae872f0f2a3b546974e199c322e4269ac07b1a6a23da5c8cb9112d5386670c8bae9b7f20346df880e9fd300542e24e198e4e1b2c56e8e188dfb1eac3d486fd033a1b627f3c80f10222cbc34092c6985b3f84184830b165e2bc65f0880c8b4b30b438e8fa315e22b7408285a49fc3203c408873317c1016e02d8008917b17dc45e4a859eae340429d85f31cf23dbc5ab827d15093f763288dcb0fce0aac6f78d3f0daa0f849394fdb904a208ca118fd188fe182a7e6d359053a2e640e3944b20661a04369427d9a0214ec2f983490fd2208413e8f4f9596145a766c6cb17313b2e61288f69b6b194c38a8db49c9303ec108c37306f207bc1084c318206431a5b8c6530e3a2bc44068105003607646188e528e471c8c4068ab708b6392245ec5f9004922be45e88ae96b30f9c8ae8b5895fb11ec090802495eb346444247f1832e372a215c1730d5e36bc939842a8ebb1e3c31c81170c5d15c6360857115e506a60d489988e770084766455f8e2e157c4bd45c384560b4a2afc7171a121c543ae87590eb600947e6811502361c6c2af87cb2392442c51d8067020e435c7c0455f8eb225f43ac87570e2e342438d87150dba1d743ad80251f9a1cec90e81150246) (q (ReplayFast.packedGroup 6 0x2a340458c6701122d7407c86970086100c2f3858703da1f944b68cc323c235cc34984151332289452487ff081910568f086931ade2584206c25111d2237c28d840d144e27f4a0181c917611036128896b110a215428d8c1b1c520e844a0855312d107b610b90750f720b3c1b087e6808710240ea87170e5e2f1c546808b1ae6319c34980890f1a2d7408180f90b0e2fd45a784c919be103410781ef03da07ac2ab86b11efe18ec3e187c50cb63a7c1e289c50086308c03984150f6a4eb427a88e711063d1c10d8212882b094454b8af5082910361478d730d260a7c1b082a9198e0bac83a89c5082a17f4206897c8bfb0a7c128897f1352269c6fa89ad171a2682206d07504a2103446e88df11ce234c47488a70886306c84985fc8887387c4c7440d928e25544ac83230c7e33346b883c508191056128898913ee282c4a78df70391022e0ea80890f2e1e345ae80ff01f21cbc6338a8d08121c5c5e385870e5a1bdc2788ca70fce1f942f3853f082a0a7c105836105d6258c576844311de022c7d686b10d5605840c94443938a41d4208896b088609fc5dd44438822110c4c78993131623d44c24443a3c209444b784a7039206a44aa408b91e6110c6828025024a141c04587ee882b1f9429f85e70fce100c15541639046048c41040898bce1f9c20481d50e2e1cbc5e38089082a092c2ff816323961a9c354c0250c161d9c41046a78e5e319c40b871723c22d7407f80f9151a1a5c26682ab16b625d4352c9c512ca0e3e4b687dd12c2086c1c744cd86760dd20b1c4150bfe092c04485e70fca146c3f381d50e5e319c2048717178e1a5c2c38b5d0dee15541508a7d0ece00940b189ab135226844d19077133d058e125840918ce161ca418a8d043225ac8e18817039a4784128858702c620941a289c5099a38a465d8d8e82c7173c0918163099917fe68d8aae899b470c8f08251138a23a446f896d12d21a944ba416381f23dfc1678163037910560ea8717081202242f387e50a361f9c3978c6716ba03fc07c8a8d178e1a5c2c3872d0dee100c90e8415099a0aa429f86931ae625f4a41896b1ade15cc10c8081063e259a2b9c9ab2086269a040d1e104a2425498c8e2907420202266c97d0fce0aac1ba85ff24de1f942aa851b099a15ca2ffd39914f915ce1ba8317276e1d8c0128d1b0ae6128c9da80910a3211bc56587a28ae735bc90e91e10472085c3a982d3033615cc40e8081288208644d5889b134115ce49f893d11aa2444a1482191ad5105690e8717081247843f287e70e5e319c1288b5d01fe2a345e386970b0e1cb429e85530d2635cc4be800f055617fc6b78375276e1d8c18b802509221e8c3a0847d212a106410b8fe31fe22eda201c1d50e2e10243978bc715f2519213fca2b143227a447a89fa847325f46b791e104a223a4442893d10aa09c40d490631e0220720d4c2511a5225aa0b2c9c3136e226c4dc40898bce1f9c0ea8b5d01f21cbc2048717178e1a5c0d48af902ca08e49a3808904961b0a044c2390f6a1efc10b81d50e2e1cbc546869716ba03e43f381a902ca27146c18af90bce10240bf87e5020603fc6338bc70e5a15545ce8d730c1210542b9827f07ae100c3d18bb302a61aa435381bf011204922b9c5550a360c5c13d85730e821e2c40e893f11c208145bc84f4882b272c10d89988473075438b872f0d2e2d7407c87e7035205946c18af90bce1f9408180ff18ce2a342048bc70e5a08e42aa8415173b15bc3af8c71173a0094494c123104510562aa8693138a05fc6b9860928be2a5c494827f07ae100c1ff87a31766054c35386a9037e04946a2808982ce0224004427f9dda10546ac86b11a621f0c74f827f008510563c58153082a04947f1827f0d5d24a628d8251062e09ec2b987410f1624a45bcc3c5082a3f8c3574a978d8628c43ec8a0a92531edc4e58b79142d1ede3db90948ae715cc3d142398e5e102438b8bc7049651920b2c231059e0cfc1698f2104f6054c0b286ac8353179c3f3828f0fca07545ae80ff01f21cbc6338a8d08121c5c5e386970b0e08e41558375062e06a4278853d049624a43a08153065e41d44e2896312e225f4576825112d64184694898f1e0237c440e8a9717d134a64b0897712822e3631f81c895db1f6c4be492994fa008c1f28b8d07c31ac432e81928353146c2aa81a90f46100c6ac86b10cba30620d4c693062e1d043af81531ae6331c1979075138a06a4128881d212a24fc46a88a1285214bc31f943284731f9428d87e704a214fc6f780af0d2634a43e287c7042e24a43c0823916e200241e283e114fa1d043af81531ae6331c3048125062e25f43db8d6f21291ede3db8aed1bed34a669480070cb61f241c58b709a532d6469487c30cba308c0044d298f9231545b849298f8a4c0c5ac8daf0d5607ec81345e78fca146c3f381d50e5e319c54684090e2e2f1c34b858716ba1cb4573829d02ae2e0c747881704963b940e685551a5611043e287c7045a08bc0048d290bce24a2694c9c523c234a24e2d12f138a200c50f4d29a386085c128888510aa22ec4b8896d12d646746948395078a1222747c51b0b0e132491f91e11d1e14f475f840f042e4b1c0b48ec9139608844d94ec9882247844b58a6b1976322a75fc20312d6129c4e988351431080e1018a06881f48748f0923f04a2) (ReplayFast.packedGroup 6 0x30d43f480570b9e2b4458080a509d213ac2df8e74840b000436886c508121a94264896d16e6355a0b2c5110a2a349409090dd09d505663528081899225b2021c0010d8a081c90e8219013e1f4c02b86a50da21ad420480811b2a08148f089c50962227c46f8d9912ca056402189f5142e290c86a8a3080870864021829303aa25b20acc001040a1ad46ca86c508121a9490e84b112ca366444f89c523c21b442a187e9051e25f46d8804300f625b2040c0010d8a081c90e8219013e1f4c02b86a5081208e40408e69138a25f4258893d12ca25dc65e89748103015c10c820700021b1490e8239013e1f4c35286d1081202042c38d7f09621cba040c40900021b1436886a5013e1f4c10c820700ae487411c840d1b7205640b286c312fa36046bf8080881b36e490e8667081a27d450b86a7148510366ba83230819199e8498a0682b325ac6dc921d04321f4c39788d30cce46746ba81588e5f36e446f84448d87000436286d1013e161c4b5896912da41dc4ba4081810225aa11cc6a500021b4436284091f52411c678880b0b0e1c5c3ca83171a3a0aa411c44b1a3c22714474444592d225b45f28974840f092c352805716561a4c00086c523861fcc2cd8219013e1f4c3688409040e0cec0128765155e3bf423884771b72476421691e1138a23a446f930506ab0d544b7442d8e2e432a103c24b0d4a2cac34980010d8a470c3f987d30da21024412882303da11fc30587890f221d6408b880d23c227141bb858710ea0aa4468896d12d610b4103409f881225ca02bc40912e60004362897512ce027c4b087d30c7a258c00086c500ae092c90e897d04321a9400086b5063e2fc4039896f0ff637ec29d8fa90fd2259409a89770e9a32f484a893f094624249978514817f08144b5409f92ce00043628057049648744b188a1127e18f412586a512de25f418f87fb106a20743a6897112ee14ec09a87e880af00043688969081225cc4b680010d8a25d44b1840900021b1436886a52386027c258854b040a18f483a84cb013625bc4b2896712c212b4401831920820b643e980bf0f4a21d429188ad112625c49468727048616dc0648057008a05b443d9017088a212a258c96b00021b444b4840912e61b0c7d2858700021b447d48db90d4a1a4c12883a1233a23445bd84b117ca25b2258c4b100011b0e35280010d8a1b44204896b12d21a4c4b9907504a2470c4ba896d0d4f147c31e83cb116a32642c38fff13891a9600086c5277a00ba04fc2ab0fd20004368851b013e15543498fa912da259c5608964813f000428d86d10d8a1ad42048543040a027c77286a902c61d043ac896f138a47842ff907505561a944bf8fa11346267c3e98b128d4b259c4e286a5137612b420646a592da12b4560409f8a36027c4b7420591922f5a04fc96712fa258c83a8205095a316404f45ff941a2fcc2568a1a8bcf18fc4bb44c9895a25ba21fc7d312c1103e264896f12fa103c4ce8835134d103e85584a7044225c42c4840e871f25bc253896a86ab25dc4b889690c7e1624a4241d586463bba021c947129e25644a5895704421d3455f40018812075438b8b5d00863e948928811060e1f942f380010a7a3d6c2a9838f102e48fca2f8355087e1f64102443f902e08144b3881712ca0944109945d0436129459c930e871f010c89287e703aa2d7440883070fca00042a982ab1eb614f42f38fa50e5e1c5c204897d009a15bc1078b9d12ce47844e2838f0d4a270a1c7d1e1087e0e3c4c8443f871a226442a894112de25c48b3896a8003179c3f287e703aa2d740218811060e44947d286f7000210fc2a8853f054225f42048ee50d52058c3a0875f12ea25b44b9896920f625aa21fc2ab072e15544be8efd03da15bc8c54397849625f2000c7e503aa2d740218811060e000429d94628003010c40881d50fca2d7418380010aa2518a1aac63f13b620d451540018bfe1f9c147804310220b5c89281d50e2e10242f38b3d102e09443f2851b16ba0c1c7d282ab12ee099c1aa8693087e263c50d89fd13822834466892b13d6275c6c2821b18c20e3476188d911260e5c4548b7b00024f1a21fc6930556099c128828f0c7e10fc4c289e513c626dc6e287d9261e086c59c43558bce1f942aa8043224a1f9c0ea8b5d10220c1c1558fa50e2e2c740178355211612a40f78bb28bff205c2f387e7051e1f940ea8b5d0086204418382d7224a3e942048e09264e4b6c6c194630a7610fe21f85fda2aa259221fc94112d625b4a4e896086ab360c2f381d516ba010c40880f71f4a1cb438b8b1d0bde00bc84584a90bd60d5470385830cb610fa2f3c7e503aa2d740218811060e150ca318043224a1f9c0ea8b5d10220c1c3f2854b0556099c2a185470a6a4ef439787170812179c50d8d8f141a28ec49589eb095a15bc10785ff093a1d043af91e108223ecc51945e7a77a179c4a0896f12e225f44b4896d0ba212b42b7820f0bfe12743a0875f08223ecc4ba45e78c76478431f8a490ade1d7c63883a3093913d63bc8976882b38f4750440d930226ec4e089c3137e26f44db85d1017d100e8e1897f135626a44d389a3133e0f2c3e98b4d19310eee4c4898d1aee260c43c894283db4634045c8bd104902261dd89b48087075439780890f1a010c41187e706c207bc10740438812075438b872f178e))) (q (ReplayFast.packedGroup 6 0x4e405984cb12fa020c352896f0ff63cc4362921d04a22214714885514c604d404f4139800200ac20482a502b5020e015829f0002029c407880d1cce0004015829f014e203457b84cb0d4a1b140418e05066636fc55b8457027235f4282808f0a0e00947b384810f220dda09cc40900021b4404680831c0a02cc265802b053e1b1433d815912fa1a940538cf11aea489c406858715ee146c1288317066a06a43a0910723c204e478085fd110a38a442a813514c504e66ba84cb04a2425440e9347127e24f446a84d10a6604d626583a11722279c8b38984814f1cb43ca8b0d1689020e35284cb0056081414f8af7016600043688d730c12155409a8139014e02ac04182991862009412581a90e5a1e545868378849700ac14f8c3100021b140598cc315ee146c2658251011a1a94368840905d60dcc1bb8b0d0f321e5455b880d229212042c391e1138a25f41e283eb000e065423493191c52453c53d4139826a00ac14f84cb0d4a00043628139101a36fc0d48457221235f209cc02b15ee000436884cb0aaa2d7409c80010f2a00ac14f84cb0da20044a398c9b06f106a601584cb0d4a203c4068dbf06ba32a209ac02b15ee000436884cb0aaa1a940598d730d8a330c28d829f04a2023400884090e821e243c881e319e2203c4068587035204d43ad91e1138a25f41258d7d062e0d7c40e9473127e01146ce424b8a36132c128807301560ddc18b9095103a400c9d641a983fa07ec61880ab051504d60128083066a35f2059c02b00021b14125859b01662e6c79a8baf0b3e1d945c340b3805600042048135055202cc0adcd2f03c502ce000802b0fe61a942cd80b3004a1d9441184cb1dfa08145578477085a2714206824b0da236e42e786c523860944046840920ea23a420188df00863d5209ac00100561fcc352859b016600943b2882309963bf41028aaf08ee10b44e2847104961b148e1808d0da21ad42aa87e916920d6c8ef9075013e204437b8587035209fa059c24b00021b148e1802b0fe6132c128808d0d4a1b440b1920f0f121d646dc81e3138a41d41aa809e8057132c128808d0d4a000436284090056092c18f81350166056c8e18ee5071a4aa42d88f31081a1aa44b9816307421d043ac84d1138a2344714890514da37cc2b48eb682b700ac2b78397005615bc0598135063e092c265808d0d4a000436886c50812173c45e8555169625d44b687dd04d502ce09a831f0056092c26580010da21b1435a84091f5202cc7988555081a25b43f482ab0c020d042e788230e822eaa09ac02b0496102409a8fa90166056c02b85cf0537209455783450d5104d618f802b0496132c128808d0d4a000436886c508120a6c1c693591b7210344ba84450e2e2714a058134888b1a94207c80f17be36fa09ac13512d9103635280010d8a102431d91e11ffe1c5c3ac8dc30dd904d62b784cb04a225d41e5840d0e8220842e78c99026a263c10d89c0881b1ad47f285cf072f33d4412438d8496023435280010d8a1ad4204805720ea173c4108b7f0e8247844e2896d157e25d214dc31f0056092c2658251011a1a9400086d10d8a1ad420493290b620a6c6dc91c31dca1aa40b187410eb247844e28973074213447148df311a20e34482856914390e36265825107423e6c71485d11fca26ac11089c2863f000436889688537468c89282a72652092c35282290ade45141078dbf08ae1e843b286a928320a6a0adc601054208c41a082870242451a015c0010da225a401586a512dd00ae265802b00021b14204838d063e0e5c14e8b4b045240cc33d862502b6055457085010f910f1e2c48970872f00ac954897d12ce00ac0ab86a51aea132c1c68f3100021b1490e809f011a1b44204840f1f46161c41a8f9a863f0e34015809f02ae023435280010da21b1435a897d078e0e5c9548d73063d0f1e26580010da22d2c9548554871b132c015809f02ae094404686a500021b4436286b5186a330c1c68397265235cc18f8a171366290c4e582210d4d0c7e2658db9106a0c7a1cbc4cb04a226744ec89e113a226d4110863d1aea177428f9250871b0004362802b186a027c04686a50d6a2d2c9ac851b1ae625f418f8589106a0e344e8431f9452282c31e83cb116a134c2c38fa3145500ae20489730d4a0004362897512de0234265802b063e38144be87fb0742094431e87d712ce25844a0852d00a2135c46888750bfa3ea46fd431f8d4a25bc4be80010d8a023435286d108120c7c7d48fa51ae6161c4b984cb1b7209441d084d111a22dec222438d916a20d44ec431f80021b14661802b011a1a94204896d0bba09ac9ac945f026a25d2135c9750a3e132c5f288df112a04d44c789c1071a275a09ac4cb04a217f4353402b8d4a015c4b7802b1d0e25f2015c0010d8a25d44b384090d4a25bc02b897312c6258400090410c7a0e84362921d09960944046821912fa1fec2f085d3063e1f044428971114e22c47d4853b04d625943f4802b026a25dc1e3842710d10236352808d071d0c4e4a684a712a1081600c80150b8a4ee20acc299045234bc1898b10811b1a94046820515ee14d4040408d840a368c00086d10d8a056429a8b4b19fa357c046808f072e16dc2988c7521623a421cbd463072e056211ccbd70f922f7c7ef420589461a9459582050102081e2a580010812) (q (ReplayFast.packedGroup 6 0xa56010835c811f14ec10382951652023c1a8917b07ca135a047c6c514b214ec65f850d011e3034280c40909ff22242398ba086a31b1429d835108cb102422bc11518810ba6174895e881f25041cbc961052e259a14ac53b09820a5428b808f072e10240008207096e14ec3f487e509820a5428b808f072e1024365897d051e12fc52c87c3081e00540bf922f088b0c7c417897a881f050431986370932172a204cc41119605021cbc53b040e0e5c3178633092645ac4089224872f14ec3f28207096e12fc1cb81410c6e124c22b86d30406172a1cbc5bd01fe18dc2499224863f273c4a489cd0a5a100a14ac3e908de008467c42078982081c18f8397052a14ec2f98e7910421024572847d09ad10262f990ed20de49e49964295894612fc25b8207063e0e5c18b84090002084c14a8ae5068216cc302840f10421bdc3a08967138a094468a8b2118be119450c8a2b137e4d1c22286452222225c449891511521b5c2ad928c88cb20f4232821b138d135e916851688cb20f4510895b138e50948b38b0317c511164ea8953137e4d1c16c80511d4a2f8a14ac2070812000459084b7063e12fc10984a305561f9c369824b12ce0a544b8883d08890a564b8883d135e086414a444594421ffc522442d92ee1ffc4b7440d92a2252c7588954881312fc25b8207072e10246658ae515663c7428d896f12f6388c95f89671a9634b441d8f0713191026103926a83db07b45154397872e2092201c9cf1292260c64389d2872f0e5c10384ff1e390f1e52c81b51f6d0e5e26184c1104a181c302850b056d0c7e18f8cc0871b2b941f28c0c86bb0f94048851686ab25ac7838940863f081c5ab8ae505561fa427f820705561fa429d928b1ede31c44b884bf096e0aac3f386c10c2a25e413f848b1b8e103a13fc83712f5081e47f8279040e12dc25f8a590f8e128c3e18971063e173c27f86070c0a1fa4012828f1eee0ce441181f71ac205a44b7827f140225644c989ad0432393213fc96112d61ffc128858906aa056ca148645043209fa1aac8d111b6215445c885717d63a2c61780c305aa41d218fc20712c62f242618207104a0cec04885170672009482688210eca3ba483a84b704f225c429584bf0982128c3e1831f12ae287451f89ff147a27b44c8815b13860a4c7838e4d11ae236c520816910a6215c5f3902b14660b5c566880f10221f8c744431f938a41d414a4299932a11944c741ed83da280214ac25112d6497413fc7df10ea23444b0894122ce25ba13cc4c3241e340429d85f3212240447a7420795ee13fc5cd420384f21ccc597873104fe1f0c3e38a59096e19dc25f84a30d82092c00087e9052a161c95c829f12e2080c51f88311485080e90e8251040635bc418895b140629144ca8207135d0a5613c8733165e1cc413f800110222c3495c427f80022f8440880fd22ee18ca13cc7c30f8e296425b8677098209e4406880f0b762f840ec8e5284f312dc26084a30f8620343f48587178a0a3c346816904d60a7c678907512e225ac4a08b0512c109ae00092b884972f2c11cc5a50e45084e4ec8a3f107a28a2101c251243a26cc5038a2512be080c52489990b123d92103c6451eb9081614a9497130507b64ac8a1f22ce264a0adc957143a28a48c78990817f08a4117918316e102362128860810719647a987691902048c3058ee51ab611ec60640438002150c73e87e88003000459580828057250c4c494411f650006021802b011a00045a5853512d5000605f8043011a381401580010da21b14204896b0a6a12dc3f48cfd1abe09e411c40bf805602fa046c02b017e2594015896b0d4a02344b740b38b9e2dfa046c0010d8a02cc046413994661f74506413593221f744c440b3a81625d2046c0010d8a25d420480010d8a0234401831f16e625b40218da30d6a02cc2b7813502721aa455785cf02b62f9445d89730c7a25840d4c7d3043622120adc527128104e62b781350796058c1a487410eb220948f085cf18de3ecc2918952826b3bf48c581ec8167102400086c5011a0c7c5b9896d0796010c6d186b512fa02cc2db8fff23c2250429384d312ed02ce05985230a4e254a059c93511be29ac31e843f1b12084a04fc3cb1da62f92021c0b30106027c021896c80af25bc2ee897c80871a944b780b30106000420486d10022010c04f892700ae173c2ee85d112fa25c441085b727f502ce021802b014f36644b5409f808612dc103404380862dcc041c02b12d5010e01580bf013e00ac04686a500021b443628409010626444f689ab13fe1f4c6ab80431812290c595838c810700ac4b5896300021b1436884091aae470c04f863d20ea0234352896f12d225b44b0894112ca0f2c293807b0fa6200c57a402b811a1a9400086d10d8a10242658251005602cc041921d0272029c7d48e6920ea47844e2888510aa04d44b984cb04a225a44b0815992820e846554135814e020c01580010da200446ec813f05521c0c2a8917f1a32048469b40a7827202cc00086c50106487401584cb04a2023435286d10812027c09a8dd9055235cc6dc80a719e2203483a858712fa15cc6ba8043132252244c24135813e04e4041802b0996023400086d10d8a3cc44ba8963026a41d410c904719e226142c39098826b00043628975013e18f4352896f078e102400086d1011a) (ReplayFast.packedGroup 6 0x264493822f07723b645c48260878f02f4153854b188a044c25e853701310ebe72d859d1efa1bb20edd0370682209441185f90bee3aa2041c6590ed23d4c9528c810106058c1a181db0c1611dc56343878d82360c57986c10ca238342a58b831fba36ec21542358542021c11a87c71716296211ac2a10a7e373c52a83e5070e048c11a87c519b10e1e3bb8386846b14fc52a83e51b9e048c66c8acb046608d45f74387a306143c65f41bb8246087a056c6c907ba02b46058a5903750d762a387e8856b28a470b8a30852f054c3584215840a25144bf8297133906fe55685a32341037625c80dd0b0a240c8c441bb842a2d4a06ec4c7000a008406e40bf80460e1a050c22d017d01ae03585a7014106be1bc8371022a3d9a070c60d12f101ae000835d005e0134070806b0142154457987e9170a0aa424541719bb209aa050c04d00021502035c0a100d60d7401781710d82194430c87e71c8a0aaa0b8c00106ba00bc026806b000a0284070848b1f26131c406881103ba39649758c5d19f649dc31d8cad0b9e4ae49958eab02e220cc0e68d2282e3094452689c71426256c4d791fb1545028603584c700020d74017804d01c22ea45d286f7196620445b38cad05ae2c3455b845d08b2160c71d8c7b018641a43e4836502e206bc663897d176a05c483a8251056e02843104171853e2c5457c40a18c760adc0b88af9014106be45b8f570c2105c631d82b70d3e028414f8288814339ec1288877115a33544b1406b80020d74017804d01c20ebc750806b17522e94659881116ce31ec16b936119c61f24262800901421b244be81af0aaa2bdc83a8170835f1f242628ce31032422c2f58d6110fd05c600089790aaa1fa4418828f13f6298c98940a180020d740178ea1075e0134070806b17522e946598c7b0f92131400484a310222c3422c8ce3060a2d9c9b082d704a20adc57c87e70fca3c5c6639075051e146c0df8167030202843728025078a4c6c4cd897d035e0f1c0b880c30b02173c3db8c9912ee18fc0dd41af84a2199c191881b1352268c2f3914e82e341d415a88ad114206ba050c0210746504a035c35d005e3a841d7804d01c201ac36080a1165e31ec33e88150d121f24a2d8bde814300041ae802f00d61b04750804d01c202841d18b1d25710286026800106ba0ebc0358171000e4ae401786c126563d5c05041719522160c07b8e1a80d700041ae804d01c2122c000806b002e32cc9cf406b875e0d74017804d01c231ec0358009098a2e3a035c35d00d600bc1d7804d01c231ec699817100361974671931d0946001c12882b7085a1ad43648445038e513437b84590b9e17ac2f78eb507ce438401292ff0a36331c7048d23210a1d045f98169103a179c5b2444586ba00bc02680e118f634cc0b8801b085a1b24251865d19c6003c12882b702921c2c704896b09e625f4a39828f106a0222216c00106ba00bc02680e118f619746718007101a116495c8f57289a4c6c2f58708878f268c6fb8d7113750ebe406800106ba00bc0268453075e1b0439c81dd10210ebe1d78c331d3e301a1d7c4790efa50d400f8ea10c590d7614a8c9e86a301344be42b7885a01344bb87f912f90a560268ec7099e111c408854b151215dc4904191832220920fcd11718ce1ccc7d3403984620d04300882308fe508c3bd90f103ee3acc16a82fd007203920d9c1f9033106ae0488dd9036606ac13ec00112f106ae0d581b312e225e434880910a7e2fb42608efd0be639e41f48025010a145a101c6cb0fc9069e0488011034d06ce101897103660eba103c7e50e461b4a101c1ab12e21e0c34880910a7e13043f482030be62094410827d10fa222423e820684fb17cc82685ed1882081e054851684071e0c91241b396520004542827d0da506ae4b8809112ea112c1b241a78a7e12dc26182a1194102460488971034e081c4be41a787820244000820726c5024610384b704a212fc26184c114b21f1c251853b04062ca457b87e9051e069c00086c50d96434490e897d12f602441f482950b9e17d401281b320ea0adc0b4817f003210f40d591e10f82215c4b28adf12c10ade83a8025243a12dc12884bf14b21f1c25187c31ac20f1c25891e1127a21dc4b288ad12c60c8c6b8881d030251040b3819b08910a560008b290a7612dc25f84c30a2e404408986330c6e12643cc8e0b173d024625b84bf098600842f884930122145c31b862f08fa0db409e85cb08be1e820d3c2030a761fa457b8b2909860adc5e686d306a2069c2f88294834f04dc52c87c70f8600940c68167252e069c2848be118820da4408435182fe4d8442642b78a76080c09b87e9051e2bdc10384b7097e130c52c87c706a225f44bd835d0be20ada1aec4b712f625f426184bf14b21f1c14a82b7804a06cc15b85d4826f008409b85f518810d4625f828f096e130c26087c701220d7428b83e908de480c31b83691c260b3c1a8435d897e12dc2618a590f8e17c401281b306a325ac4be897b056f20ac51089f112b626544e3852d1e0d06ce0d9832d05aa43dc166420396520d742f885f50a1614ec10384b7097e130c260840f040600044be8f1d056e45ec22242038a76081c1a886d30406135a1a8c35d0be217d428585090986130452c92ff22da32fc1a844d7840e48921aec53b011e3c721a8c53b1e39)))) (q (q (ReplayFast.packedGroup 6 0x734128854d0a36013438b87390fba00ec9608a47144627cc483890d1cca0f2c45d821b044213e44cb8ff9136100ee61f87390fba1c5c0188783028a0adc40b853b0a860734128854d0aa2146c0268823104a1d042e788bd0bee186c31181f103f6204440682d70dee00ec229923311be23ec0bc8c2d16ce17fc676907b1a4105e683a828b11d21914915403b902220340ee82d707da20942e787831046508c3a087dd12ca0adc40b81cd04a2146c02690091896122c5ef84c3088210740bc840f00761f8c145867f043643c4039850b09ee1f2468588de8cff09443e282170d160e5433f895912a2252c3a6c645162519fe7618a011f92278a145c9930c8a3e1201dc7e7050a0a2c33f848900751ce638b89748e531ef45b8403192ca00c43948717147d1cbe510859113e2291451b8bb50e5b0e8437f919d160e3502394c54d13e2150c5018145148a30fc3228729146e1ae441188250e82173c8e84729828a29143228c3f0fba15344f8855112b60134510854314060adc40b853b039a094428d87291cca1c1410d8a4b185a2652394c9f10d22237c4838be50b9e209c3a0841d16ed1c162c888d312663994112839d05c61c144044031828a00c44bb4723946a367c83b403180622cb44ba4031987e051415b853b0a8615342a886910fba1914391800112ca30fc2a888170a76150c0e6851b009a1ca4000825112f625ac4a080d900624f1c9e1403192c21f9c819900904522cec36580308e530a3c14e829f080625844bd85fd12de25ac3b689408e4719143ee8817039a094497a88851176258c390c9411e1225a238fcabf12d1022e667808a8e2f358c04545038322140c45e47158a762bda385c9630e163a4c57c8af70a6a4a1c199c6c5053e0ccc2cf8b9b1e6a11fc5c3470b9b46258a34cc5f51a851a5622d8fde83d31a640f486948e07333c6658c6a8dcb14d4150829d19f91b566d180bc8d8714d45a4459b8b36332c73f46a78fbe086459c902a8d4b06442388f9e8afb037c533447588f611d42be469fa2f23322290cc0d24fe0a0c32d86b2844714842c8807b192a2bd446f822311a60e72347c5b5192519ee1f1891e8cf322f441346778ebe406a08cc6770232000a33bd32102320392333c29f0fd918ce23b86788c5b150c5a746258cb219ca30cc29d0452063c30c462184522d1c3e4865b250518661428ae10127047c049461182d230022dcc543169212dc7d785b91d6a115418d460d8a96404a302c5471b2d021e29f8086886b10d40a245fba4fe357a250c3b7237e12845b0868f003242ea2f6c655250517ae6e98f751f4517a62a98d868bb348547c645cb8a961faa0e7c391009a2bc40e791871dd516ce7c982628b63161c7d144dd90b6137218dc49f08de17c458041b384a2234449884d5101228120ccc1b3063606622d7c8510f91027e31e809e8b4f1f7c62842078002081a015c02b1321021e11a80868073013401c45a584a22a920e4c7d503910f263f083c8898f2144263445389e2114a04fc7dd013d15fe0008fda89a71914269427184a209c22bdc91f14e515e64288ef68aef132c79844c5898213120eac22103a915d6322874e8ae71f44662455b8fc217622a2c06f0af114e652c92ee8a6f2a44953422f897208ba071c7df01c514ce52c8cea8a3f08c463c450d8ed2309a06dc4bb1c5503566c9806a80130354004406f81b6002202cc059001101060208008807700ec0044037806e0022019c033001100f601e8008804f009c0044005800a01ba072c00501c9025600280948007000c07240938006024a04cc003013114266aa89528a0f36a44e944ff89fe208207ec9e50fba27b2079c0fd01e63cfa216c42d0e3a1c5492644fb82b627fa279c5911e35135e2958c5f13f5131e36a83851b95131666485108987315490544bf9fa60252216c42d0e3a1c5499e44bd80c6152c05d4499906e282a229d1c31d824c2427b8be500f6252a21ad04f06922af2216cae30e3a1c5497c43fd95c64be21a6c83912f10966152821083a726fc4d389d512a621e450541b5828a0d141a18abc828b20944118771117904c6293887881b309644b540d7a35e27fa069c379028a0dca025c04d0e3a1c5402591e480db10d469d89c880971c8492c8edb0ca6012c0018005098e035c2bf93151dee17a42f7802f0d823d5c384404b8e424964329804b001213147f9843b21163bdc01786c109f617ea025c0d9009a3b6c38f806d009608b40ba8fbd054e0a9414e834d01a600bc0338b0e81a705d411686530f921b0478b8ce3097206d47c58095085a04c4092406d8e42496406c8edb0e3e194c52880d3161e00bc36087290f9215ec036876b227a05ca025c72124b23b6c329804b097212fc01786c1036a160421c86dd03a6318c6d584530a9a05540128bad02620ff20dac5ef0bd615d4036c025036a17ea025c72124b23b6c2c1857f262a012c36e85e9004a114c017854500da2c3a229c007031a1e7a036cedb01f61c8492c93150e3e1c540368e2d0a8645ca06cc0d9099d112e674916d158d036676d80d90e4212e487e8583087611165438b74885b00943b58b94878f14e462440c189e218542e880c1223105160f78f6c810f021c15080110cf605148ff422f80c616bc27440c1809a288205ec065054e152c00880c1188a02f408983c7186a) (q (ReplayFast.packedGroup 6 0x237c4bc89750fba06cc5cc829d04521b4c9f98fc700e63f02045cb931cc1004e5208223147d002e29d85430a9a154400588df12c6205c0e6896912823c244ba400b801614ec8e1802d12ca00c440b8543039a09442a68551002626844cf89451356022c4d6842d0ca62b8c910899d117a2dfc4d78839047226c2045c04d134a200c732870520ea30b44d8401392ea00b44b288170a76150c0e682510a9a022c0098968811708848e182b724ba23a2009c3cb0a76205c2a181cd0aa24b8c016855115c6259447388a712822a6c4b3400b8a76470c0168965102e150c0e682510a9a1544026800b13d628cc4d489550796088464a88df11ce12c44538a9b15c6275a005c53b238600b44b288170a860734128854d0aa2146c026861500260004045863d0016234c06b809d134226944d883a1182d027630a851b0a76150c2a8854d005a2594009808b001618f48e18817039a0944026822101da027425840d793ce267c4019406801700043c18817039a013446288df120e114c2e78b7f073a25a48e184530c7a09441e586b909f207a42358de1021a21bc1fd885d0016268417189b080170f2c64a800a811700048e18965102e0734128804d13da28744ff89571356035c40183a1044238a404591e111be02765bf85cf08a5004e0098974811727fc12888d30962467472f858701ae3e8c4c84013809a14ec2a8854d0a86094440b81cd005a259404591c30a361854833863d02a2114c2e7809d044207144748bc3100620844f389f90e82004a0e2c02d12ca013428d853b0a8615442a68817039a470c128808b20ce054404e822108a6173c31e8031062e227c483846b038a278c4f3894b1006177c03d8c531dde221457a8273130a0a3c42a83cd1f2a2aa40248bd0838b15a43a08820813b18f412889a1133e26944a283a10796200c27c81c5118a241c1fb83f90ad202743c28548838b0e8431e88fb11a623a44758e9b233a41d42d889b082a318f429d91c30a8609442a6851b11be238c47d88c7155603b44d0899f07420f2c2b483f70f0a19b2076c8e7114e237c0168965102e14ec2a181cd04a21544026822111d212c44018ae312a22a6c4e9408ba386430c51f89af03ca18f41109332805b00c440b853b0a8607342a685510a060d0c1a28341117a009441087410eca03b40168a37142628fc4f881e518da15a2016c1b50a0603b48f0802d00620d141a18025117a20843b2874108e60adc1a08331062e205c29d8543039a09442a685510a3601340458f9902a2055c61e86f719663b7c31a8587290607144ff89e313421aec47e41c5838a252c440899e838b0e8435e907b108205e6028895682a309445028a4113e6487c5c98c1081db00b448e897a811714ec8e1854d0a8618544f28a0913ee284450789a3142a1aec0ab8c3d123a262437b8bbb043223d2016c031068a0d0c01288bd10421d943a081b5056e0d041988503102e14ec2a181cd0a9a154428d804d011605e4483890d11760794920893303ca088c48888d3238609441ce86fb1e5e3524395937702a2079437d91c304a20f2c27c802d1bc2156421384231012211c8ca80ed038a218a111c83913b107960f28a1282f300c41a28343004a22f4410876512f21534281853b00620cc41a28343004a22f44108765036a05e2045c51b05163e742d4851b05163e7491991c3056e094404582e71072284c51f91e7148a28844ad89af0c8a088a145c90d1176114c13488391425022e91982b704a2022c483890d1266239448888bb08a63b045048a1114263cf42c8856481170d347ce4031902e14ec2a181cd0a9a154428d804d028a30fc01885031046022c41287412846173c45e85f70c3607ec0fb814f08a648cc4718aab0516055c1158ebd246a0b541668f9d01ee039400180410f9218ec20e85a923a220e451f45a9907227c2145c817039a20942e7845311c62aac46f88d3117648cc128804d00764b0c9608beb222e204472f8f9905ae0e84609899e8077205c0e6845311be234c45d923304a2013401d828b1ebe2fac60d85911bc2287c85f89e6829f08c456790f0807720140268a3f132227fc4ab80d7183623445bd8453107242244ec4031987e051440b853b0a8607342a685510a3601344b280310076053c38b897503670adc12887dd0b5206cc4c99201130e250c33f8984836709443ee85a9100a0adc10d82e10c4627bc4f1894b0c8a1bec2c8805110ea06ca311c2510fba16a431183cb20b625da2d4c2b71316279c10d86230b5119fe38289068c471e0c20e45a9943a50ec50f435592c20d544b7418d8856130c011801f031a1c242d48ca2898736f4215414f829e1ce2171c5910e59053e01d803112ca30fc0a282b7102e14ec2a181cd0a9a154428d804d0d221f74261814f08a6173c4138741073a0b8c4838a6112d10e764f789591e1226b2171c91111a6094432286fb1e5e1b641108225033a26944cf8945134216441ce414f8fba094446f88e31556053c53094531e5d053e4718aab11be24cc46987dd04a2287c4f78a0112b216441e586bb029e0e74171870f1011130e61f87dd0d2200ec0188783028a205c29d8543039a15342a8851b20120a741148b3b00e63fb40aa8f41032a008c0fd88270b9e1d5427b88e3155605e641c8f9c807700c43c18965187e051440b853b0a86) (ReplayFast.packedGroup 6 0x2c5a48b4b0fca1fa47ad932901320a3c923831700620362058c61d081613bc273824f0f86059c428403180161fa41479329009a25bc4a0896d12f600c425685eb016103664b28221009a0adc4b7894112da25ec256804301630944076409982a21012013c0d912ea009c00587e50d6a053c0d980d902a225944b9804d01323c3436980010162051466d82b7238625840ed899f134a26c44d68d670e1623d44b541dba38625b431e84c9035222ec3904099813225820e7c82724f2119204cc973004e002c3f4828f0fca053c0d980d902a2013430a86d30556073c04c85f30356336c58b8b7f062e01cc3e981db113e12ba0edcf730961073e026815112de002c3f484a3094e12b44b685f3162e14449ff80a516da13ac4b540998c7a1b4c000897b1786470c3e986b512ca25b443b887111d221d44b488ad10a62aac44f889307962afc5fe896f15be258c0f4816b02da259c18c831d251a03246cd88450732119c1bf402780161f940a781b301b205444b2804d102e1b440ed8823230e20840b18317004a173c2f983392386009c15b91e10916161c2db8251039a21dc4b0896f12ee259c16c8dc0804f002c3f4814f03b6208c0b19187004a0ce415580d9104217cc8e18317051e1f9435a81b312e60e440e786f714d21a5c074813b020218e4205841309de02ec4b5807312760264013897512c2258c136889d253d076e00587e50da20ff40a781b301b205440e280d712d9071615b800b0fca1b443f4828f0d6a259402692f91e1a25844b784f12386487c8f08c97095a21dc4388913155625ec4ba894112c625e44bb82e101da1d0c53b857518c20c8446741b382a2043483a4151904620841a188bc821b02742fe40d98a0625948aa80d90219053e8c381630ad5043641088bd16be258a06cc97300161fa44b0828f254a002c3f289770c7e2d3c4bc86f9009a25bc7ab89690d6a1fa42818965056e1f4c06b896d0fc212b443a8eaf11f20e641cf866f180605ac6cd80d9062e358c33c40d98fc21f0445880ed251a2504154896681af17cc41040b186720cec01288bd155d02761a081db0c02208c68082a10bf222f42fb81f7029d02262db91310086002c3f4832900bf2a2427780b1116500c615b8803036a2592016c15700162d245a58ee5038e000499488bd104211947878f570e4a1dea005c09d001600b44b9400b8112027400580d700d200c42a18347053a017a016c53b0a8600b44b2800b254a0adc06b809d011225ac0e386f700d2205c0e682510a9a022e4b68bb512c608842f387e119763aba044c00b0062022419c88bd0676120a044c00b01ae01a42a6809d176a4a9440b853b0a86073412885510a360134044829d045218644928045011627344e789d713b6141c39689de811725bc5da825112d62f4446b885301b22b540454089813a002c95280d700d2487c61f854d176a0adc016896500620c5c40b853b0a86073412885510a36013457f9279011204341e281510c761f0c3e2865d0cb606cc0e28bf91dc241bc4b59217008a25bc5e888d114da07944d4895504423bba0f2d21f176a21042a485a9172507162fc881f19a106ce3e2863b12ca205c0e682510a3601343f1869b19f6208402285cf0bfe34842a48c69079226820a8c04d0a3614ec2a185510a9a205c0e68031062e00b400592a501ae01a404e810d078a49e40a881c50bf206ca0e2d27906962d443ba86b2821b2bfc15b8251021a02220d9c031022a1f8c04e800b01ae4a942a685510a8614ec02681e5036607120f2c7c71f262bec31a83c322e20e4a0e2c7c9124a3c0c01b915f1f8906ce1168f8282a30c5c57f82b7102e0734128808924f2013410f801f02a21abc5b890271f05054612883c5021b22444bd80d990721cba04ec00b01ae01a4952802d006215342a1853b1ff61b043288c2d053a0a943949279043e06ec04e9273022a33fc31a40d7801600c406b8347069222f424140d781ae00b483a800b254a00c418b88170a76150c0e681510c7603644b19075056e043206cc00b254a0adc40b853b0a860734128854d0aa2146c0268945129e25444a68955172203643f08e2912b61644000895c82a3035c00592a5056e00b44b28031062e205c29d8543039a09442a881510ebe1b145fa86ad051e06040d98945129e255477a87e11ae106ce4b180310016035c0169075254a0adc18b88170a76150c0e6810c82a3035c016907500164a9415b8031062e205c29d8543039a25e406c8963021b04341498960821b25b412889770d0603b63f08fd881b3002c952802d102e14ec2a181cd0a9a1544026894b12aa3bd44ac86bd0df231a206bc00b006214ec2a1854d0aa23fec15586510d820ce4261409d97a6127a009c63d07422c2c0d4400b8a7625b4018800b068e22f400988210e82000421a82b7066e00b44b288170a76150c0e682510a9a15440268fcd083a02744ba87dd01ae252c4e689ef130a191410d861681af49742fe8abe813b09444ff89e313f247e44c3821b1625004e018800b068e0d240128435066e00b429d85430a9a154428d804d0026124c3b291530d6a1b2c4bd896b12d2367c8f0825112e60e84336890110aa03648ce401392ca205c0e6804d12d625ec15b8251013a004c3ee80d70b5220e4510895b0e0a291206bc9cd1292274c38289da813b))) (q (q (ReplayFast.packedGroup 6 0x483c15b804d06ea0b5c17782f1006225dc37d803b00ee1ebc10b880905aa24dc00180e511aa242402092c312da250478a8c1b12d500ee0058027011e22f4044901b03e24edc8d3834306ea0bc4177801d179a2b8c57985f315ee1f9436782030b9e48d40cc8b49009a161c04c92330b2228244f392dd007502660058027169200742bc874b09dd023e571800b003a1fa457982031042209443e836311110226005801d004e2bdc5a48ae3179a1f9436786b515e6080c2e785f3117a48d419c88230e8225d483a82b7009a25dc4b087cf12da020632284c90e3d01de8e186450df625843e78809126e020443b4027803a002c3f286cf0406009c0da8145086a10b43299279244222f42324027803a002c3f286cf15e6080c01385f300ee02240e794230a0102262f9801d00161f9436787e904060a740478699212e10242378cf880ef002c04e90ec804f002c00e8af312ea259c01382b7003a002c3f286cf0fd2080c026897912da25a44b78977128229841e584ad121a22ec64a8963053a02742fe883912f6002c3f286b50086053c1288741162500c6005801d15e625d2013c00b003a2bcc496401d803a009c00580310ebe1dd43b9871700a722f4012802108ad00c6013800b0fca00c441281fd00a61d943c787370049014e00587e5003a1b4a018c00b0fca007401388bd0ece1b4a016c0e5150d007600e896100a6002c3f487e50d6a01dc013802d117a1dc43ba91e1056e1d9c2fb85f9006225cc026932916963ee48e19247031225ec02181c715ba094437b8141011220445f085bb088202647e28bc10f8a1f1c10b88e91d5e227c1ca896d12f225dc1c98eb7078a4162044cecf0d2e22ca029c00b0fd201dc013802d117a07dc3ba881f0bee17e4018804d00a602249948fb904560b3416a8fbf05ee45ac07284950c7202661f78f0a811300744b04053803a01dc013802d117a07dc0fd881f12c2002c3f487e5265208ac16682f504aa0bdc86b80b11d69007604c891311da25cc3e9823d00161f9435a8077004e00b445e87710eea478415b876703c2173c0188741009a25d44b3896d12de25dc4bc87dd095a20e47e18ac50df225ec2128427084602cc156809d0112258c10c8871110a380c10c84ad02d605b40d1896b111a219c424801d00a6031403e886481672594245858717b902664b987d3047a009c01688bd0ee21dd48f082b7006201344ba896d12de1f74256808b021a21da045d10d10ed01de0058b49004e00b445e87710eea478415b81fb103e00c44b9804d0fca1fa47868af70d6a0a3c8e1808b100a1fcc021818912ca11a4128887512d6224c4b689611bd201dc37b880f060a2bc203bc87110a62214757866f1e2629bc4b78941019e01dc432408b8062009c01688bd0eea002c57b91c30fd21f9435a8f0d16921dc415b81f703e207ec3b3881f0bf21d040268817243e1cd404584690131022e00791e101161f1c10b8a87255e02cc00b813d276d02ce64b80e520262ac41688495074e0b5c1b48639082e13ac2c383c5039a21c443a8aab1262202433a408b859a0b5417880e500060104602402d804e002c01694510fd23d6c6cb808b104902660e2896c8117480c247887c805b009c41281fd011600c4005804d102e1f943f48f5b1b2e0a3c04c802d0166259405b843507220d2c8e182ab05ae04542a786370b7a16dc2098251039a02ec0228005111e00d401b87c90c7622fc83a887511261c9a05bc00b10fa508c93c935909fd02ce412802703fa0264016800b0fca1ad46cb8f5b0fd200c44b9804d102e06d41a08345187a022415b887d23c2470c1558acb0dee09440e6848f111218bc05b8be10b76105c89f8fe3072a1f2410b8eae81333d6c97c408b804e022c41281fd1665022e013800b0042123c4448cf901521fa2018c027001617cc3f4808b006200841ec848f078e222428880a904f233e2018c08b0be62ca40188b17104a09e45598ae5080900c60458b290d92002c0138031013239e40124099a846047c0a2408b8016009c59480310be6022c3ba877312724dd4012408b8016009c59486d3006317cc3b387650f1e009431b81151a01009e06b802700162d2c4b18031004e002c3f4828f0fca2d2c9948b4902a225944b9804d013202cc9528069039e173c04589cd13a625244e889db0a4e12b431f8c1f04a21f2c02189de811725cc0a8800b004e2d249948b4b0fca1fa4018804d051e026405992a5056e01a44b28167031203645098a151422010c37c8251011625aa06cc0272652059c0c4815112ca002c5a58031169225cc3f287e9009a0a3c04c80b300d2073c2e792a5056e088435a87e10262071c02186f704a225ac06c8ef5081904c64f9813112b906260268693008628542568a2282cf002c0a88027169600c45a4932912e61f943f4804d051e02640598069039e173c952896512da13243e582b71282036618c822101da21e431f852713dd02ce4b28221009a1b4c8e18a1d13da283c4ec8957000212b454d85271482227c43c87cb016612c204cc96504421a4431e86d312ce000418c897b0f962f0c4b7894112da12b407640319046002c0138b4b12c60544005802716922d2c3f28f5b0d924ca404c91c312e6491c4b2804d044200c450e8a0f1d6e2904256889f0086062412884b0806318f40a889650442) (ReplayFast.packedGroup 6 0xd2a0d2d265043a205c49988d30fee0b843e78805069228bc7e58809105a1c048ee84a70d8a0ca433281a51b3e1f646ed8a0b07ba37641384329944e19441944349912a3c341a4828f06970b843e7821b048a242c4b54349843a20ac1a3cbf512f108764b7821d105e22543e7821b068e273c4fe89ff0fae17543658e2f134220b44fd8c891652253434982931cca2b7c50081691b690d1e41784a710560c747bd863b12f20ca6253859112e624cc17087f70f9e202437b889511a61b2c3438689072a05a42688c8d0a360a3c3f6431d902e1f5c4bc921d146638bc4ec421d863a25d20d2c6ff0e221c4c45588950fee0b8410d8f7b043a19043348d9b034a389c445431d8fee1f3c10d87d70c7a0e3c474431b8752404c2754311952214dc6ef85828613190c112887485cf0b8c88a8dd285c74f7440642d9952204140808e990876485a156c5a301be17bc5ec428b800e19840f0428183b2040400d427b953a17744158a2284f309e42a68b4884f309644be8ae70d9200bc925830304e70c9c56e8aea80db4344267806c84c720c4130ca9f13f509666d9854084ab1b3c58f41838ca6060c38e92150d0e2b5c1da83ab00463dc40f042238762111204ec065013905c60b8822284a702946af42239bb2320a10fc535169e1b0c67e4081896e14d4899851502420202103c6f7101107c602c84e883d3046c00141e58456293c0dc8a831e7d078637786f308f210f20edc447005d068e152830306e20de408a8f6b028501f629681a2806300c403e41c78046007c30583f48357393c46f88d3182901f63a0807d14be06ac1be81c71042208c091860b004611ec1f083a2839f28343e989888333282c4d38a19144e26340cc8952838f0df452f807d0e822084411834702461f9c012827b08f61ac20e2c68b02aa372a0dac2a90b9505461aa89648063054401841b3896e14d4649869509d506ae52f815100fa1d044be87e5196a20820d1c0510a9105de1558b2482db2b9c7da41458b9e425a05ec32b05d5017e2a187e90b6e0ca4898805f008501f60a88a5f06ca1b244b4897912fa002c3a0814502c6208430586c90d8205b4035817700fa055c05e8df91dc901f60a2806b12de05b44b186c112e61ad44be874102c62084005860b08c625b415b897112ee1f8425685230e8220842e787470df218fc4b087d30432221443a8eaf117623e41cc855b09ee19bc437807d1e0905de0a2897d0e82208c0b1882102da1b04005860b12da05dc4b8874110460c5c03589770346286c4aa89a91d9614ba0d1c74110460c5c03582b70c7e25844b7894112c606663e980ed895a0a4c10c80ec831323dc6128eee82ef008c005815715ba213c7728d651022203c12c82a503ae06ba0b6c97d0e82208c19b816780165202062c2291686031419a8f3282a30a044bb4145828a25da0a7c837105628ac0058a48828b25ec188814180164cea09dc4ad1aa104c62a18b48824f188493b410d84622df425c8c7f1c864acc92f851f0b063b8c012924f18f9036623b86f481af14ec26090970a2a17d45ed40d38d823692067c7f90e8a3f0a062c30301a6097205bce391bb9027604e8177167e13ac12f83b11f250276130809d04c902ce2e885d7170102c61db86cf0a8e107c20d846f094102a61e585271ad102763e28bbd1f25023e6338309011d026632b85ec811f17046338b2f02ee023c13187c51f260ec4346408f98ce05dc2e08b2f09ca1a3487585ec811320844118343199100b625b80530a76023c84b85150bea00b404490dd0d1d00b625b808f212e17d40058715005a014c29d8faf1cd642c431c91a70635023e29d8dd1096e014c0058099011e1c5434c90b1005a2f3c7d74099896e14ec73b408f80a6023c1b28de6811f14ec6e8808f096e014c67e8cb10d3a0f8c3a580350f91023e25b80530a7637442dc8b4b0b6a1b4c044869d00ed022625b853b212e14542fa8081a1ba2f6c1de84ea80ef0f8c8cb40539bb201064bc8253006100ee07a81188063002c4be40058a7600143f2402782020b4200ec6531c8d0016360853b002218540d5800b1bb200742898515235217c45b683e9000e009c002813b0c3e00c43468a9503b2204c9124031965e4892002c00b017618e40818005005b16dc9124027893e116400c8a94803b14ec3f48615035602a400e85cf006100760058dd90a761b049ac80730fd202a4052801d123a489200ec00b243a14ec3f4828f12ca38249128e630a623604103897d2596207449f88a11b62258a005c6150016007410187e50fd21b3c0139329005a06ac58b80a9007500b602082b7003a009c9ac800b040625e499487e50d9e2bcc4b6805300ee25d483a86b5009a205c3a1864501120204016897a8113470c12881cd079d0206890912d226101de00e800b15e625d4013932912c2007448e805312da009c9ac800b15e6470c02082b7040625e43f286cf0d6a01344b4896f12f6258c1e584ad0f9e4bf2029c97700830074013935900161fa415487e50d9e080c0da8145085a194c772922100a500ee2f980318a22049c620402d8e8625843e78080804f009c00587e9009a483c04788bd01120d0c80d81f7006204f41b482cd005a0b42018c027011e22f4044901b03ee07c41a1800b003a2bdc57985f31692080c3f286cf0b9e25e45e68ae3246a)) (q (ReplayFast.packedGroup 6 0x146c13b83b502aa074c41e946f1292274c03d8e1511ed05563d387a9016620f418c85db088e2862058c65104a21a1c94c868b0e62319c7d780b109da0a0440840b18ca2214425d81550c0a36ba04cc36f0ce5019e0338250811f0b6418582510162019e04780670131112612884b90b5a01ac71d858316ea3e3c6eb4447913e158468b43bb8c160094955882484ef0eec4bf40b184a20c2c35a800105b202c44398dd10fca1074328842b038a0ee426f8b0d102102c6128830b0d6a31cc00082d9088e003c058841d1ff60004328825118e6003c05882ab06de1f9429a842b04ee1f22223c2510d6a11062a587e485b30b64185437da0be25ca16cc25100020df416c442f92961af44bc437d8a8e2ed21b7c851096e063c1bf43118a86080a185c97b0f9e1ad41858ae712c10c2e12882d90a86523a16cc6b50fc905d612887c310a205d4345406784a2023c597830b00cd0ab612880dd901a203c2df8b0c80cf2cbc12884dd00ce037212dc063020d0266128939f0772094426e808f09da0264346825b1025037606e868509d9037688e806706f902d606e806b0169037e0268c82816b013405a844681bb0b6425c8e410876197c71d90fd03624b340ee8efe816b0b6400382ad01be0134197857d089202d45ec938d0b5a16ac17792d503a2072c188813301ba0dc42a387e30bca4792188c32f01be02d45ec85ab25aa115c9c640af815e029427540b588920cbc2be82d9000e037c25c811708ca38ec188842f09da139c220911b25aa00540e59013016a0dba232c117065e037c87e85ab25aa115e0e5876288930cbc16c80df097210ec71d90d321fa06c496a42d981be0b645ec85ad271a01345438eb9065e111e1568c8285b3111c54384b90246048496782d91c75111e54380df004212e45b5812305aa2bbc2a242d981be0b3c75c843319d20b6400d4441800e007c25c90fd037a38ec2768eff085e2a24080911b062910fe2a5882d12a510d64c484ad131510a621f8972883f00044028a3f0c7a02a220dc749106228a2209ccf313fd102e2df8c67161a1ccc407416f82de283a204c9e513ce13cc4a540a9946e000451c405792da015c4b0894112d2314c61280a8880b13241e5894112ee01ec293864515e90ff6615900c84f72a742ee827b14410fee03d90bc8167275405989d087f33d8c228828a841f1e848b7820e81270a24049828487ef002c4be83e11d450fd6296889a87df435c73543e1801625f4000862a87bb0004a4043cf9f1227a21e3c82305aa0f0e08e8fd0877b20f44eb43b5934e267441e883b135e00044d843ab8a8e1b4a1d3c6f508ee3ec21d1c04d1bf1097e08c85148147028c12f439f860608441bc8e6e83d707ac74a437986f2075c108439d904620849108cc887330bb41158ee91a2233220edc02f0a86076a0f7c6c7176607bc5964393914a26321c8c00b1dd220944109247068a1d94354400d9cae00321bfc7c31d390df604784ed07720ec476785b286c708c4889435184520c0c8f8434b8752139a159c3032471066e689811882df18f4506414f8f361e7435686ab0926126c2ab901903250506378819b18760aca023c8ab12661fdc17087cf028209c4023800b029e202437b8d9f06a220dc41d836906c605bc1a54369801628dc4eb87591d0a0ae20b7c14112660b843fb87cf029e20246cf86f7008e002c455821b06c6491c74281a5057212b43b4816e86c71fdc0a7893306a220ec023814105c21f3c4048d9f0dee002c455875905723a144b34351869a011a0a7c047001609c40a7896e82df230c31e816e869b002c4b8434b943220dc51042b985722082023c04712f90d26023897d04e2050445589330fee0b843e78805001628bc40486f71b3e0d245bf875910460c5c091844903361bbc378865f08ee009421e844d22dd0d263838fce8573208c18b81230892182c0cd84770de109c602383508283011c1a8814112dd09167a9945103770e8c0dd4141808e25f40058141029f162c4b84141912a24cc3fb82e10f9e202437b834902823fec36082448283225417087f7008e25f449987cf10121bdc1a48271029e0502138c6cb0fce0916344828f1d2d053e3dd893305c21fdc3e788090016239492388c30c8a192432389790fee1c3c386814f28a2366c2e78564834b12645094141869224cc17087f70f9e202437b8047028225f400581a5112a086c11e8245043a09c456f81690d121b2c15c8e85238623a44bc84ad09310d2649982e10fee1f3c4048047028225f400581a5043608f431d86510ca6091413882b90b36470c4748329895a25b215cc2b911861f7c47484a7095a515429a9281142509c62149246848b152c29f81cd238623a20d2c04712fa069400593388387208c2cf876f170d06960d28e2f12f10696005948c82df1f74474414d8fba27620a0c04712fa1f943658140808f49144178967240e06943168543112a0b843e7821b1d26366410e8245008a39cc44a82e10f9e086c10e824515be486445589330fee258c4a0897512de335419180471b9a11240e1814d1b3620fc2ca888710121c440b7421d92c60a4c4a041a5a40e25ac93281a5005e09c441583291912250444a821d06521fb429d854d0a36234c3e780511cf637f44b443298d8a25e2138d265034a00bc44a821d1ff625ca10ec28f0552) (ReplayFast.packedGroup 6 0x2c3af8c7100460302220c6d31ba10ebe7418372849b1dd46e88cc90d4244ca087c10f0366197c3308058821f09341d7810f14f10936005804d049a3ebc00c8451090e1bb497d876f199200940428ad087bf256c5168a13135e26541e8c8f7079f011c46f43c3803e0d142e343b98f02194436087f0876f0e845848670875703dc08c403b85ae0b6c862896506822d6c01d8b3a873328a4507836f8bae1744064c0c912f90c36186933f12f90c660c88d72861b25b40268d8c861727a44788a28835b0f7c66e40e78b7e319c2d68a8901ce06b216cc7c309d107be363875f03de454a153c80f19662baa140c2a500162c6c77483990786406a094c29d00d204a4994903284ef006410681b10516499a0cdc29f16820cac0cd917484d725f415b90d119ee35d2127c001054a0c0c1cf8fa301fe2baa0afcfaf02be324a126c4b70a6a3ebc65885c884670d042b79405024204745dc41bb83763202104c8230c661bb20e1ce851eee002c19b81c2837706ec7a941e78016000419b8b9b15ee208c7ed8cc90a0a07ec71a41d989122a1a0e9c22b181d008e011801f0c15070662a8d3c83470f2c269419782260a1a062c001053a03120afcd7b1abd04a62a18b4a812708cc049410ba5063d0485a406780ce042c0e9410f9a9a357a085c10b00ce043c97c412788b639d4040410f84a204c408580672679042e033810b03a640bc116410b80ce08b41288311291d0326026896e8183208424e847122a502361158ac71f7e3d8203fc22b037216ba03bc06500b2195454a40658a960a9c032406784a2019c2f580c880cf01fc03b80c10216023403380cd0afe0004128842902ae49e45a583ab173101fe03b80c1021602342318067019a15fc18b806b000200c440282510f5a1eac3d482ad1b321fcc05983370dee2594058809902be073c0bb8197084e108c2e880a111be239c4728911114e163437e86d90a5e217c0cf81a10fa621ac6cd894300fe04a4087410b80ce10a41288067000214d40668b492901030603380c1019b000412885b70a86017c898880d008607746598b851b320c32064c067085103064be800100ce2014128826b055a02cc058883102ed02ce6cc812680cf033403382510166000495c9191055902ce2db854318e63f84896880c811f3bfc3074067801625c4066800104a22f2c43980c90016019c762803100ee084c4b4808f12d90236005857f00022aea033c07712ea01dc2108449019209444398bcb03f2033416b880d0b0e25dc63381d90382019c0598535011a357c8d4868c811b094410485cf1646259443980770842143c6d380c112c2258c4b38319011a25ba060c4b70dca482c2fd40b3816603240008cb713a102363d787ad0f520232059c0770842112400580c904a221cc5e581f912ca033416b858712ee319c0e080010062019c3d787ad0f5213c42bf8317011e279c4c289cd0ba202366e08909011a1594457928c811f13c404787ad0f560f2c2918c6f018220f405940cd96620942064c251055a2cbc2e08ba6811b108c213808f0f561e9c0668d9b019202343a8810a80eb211443188c1108e0f4403a88a282eb006457441658f5a1eac6db41098096176204cc9930fa628d203bc0990d8210a404c825100ee05943608543021208b4894812783462d9c0eb8c668213094404c86c102ca01dc29a81270a861b14084815724d504261288535045a2bfc12893e10bd604220b2c0770a96094204ed28309d10196032809d1f56214203bc0770fd1049e093861910a101de04c86c50d921b04128828f054a0a74153817502ae4f842f58109096e05941408076821300c44b282510086258ca328ee50776042412681e7145a0c2c4ee41e7a61625c43d787ad0f4e20f44e980b313a223dc03d88df11ce239448888a70b1a1bf40f3808c849b254c725894882eb0264360822c813302640ba822da69225ea0bac22d04a219443f281750f923e4c1d8868b049a3fea0bac25109b605d2116c09903a7498c4bd40b1932a1f4c05440a182be065c05888f70fa6250a04cc099014210a20afc98b0fa6286a050c25101420a9c2e540a184a218140af809905021f24050815f01320a043e48f9304ee08b45b8838104a2074c276824f0fcd074e0af809905021f2412881d3049e13843f541d384a231cc0af809905021f247c98277045a2dc41c083c515ce13ac28d8aff02ae259400087ad079e0ed416c81d312ce0c2e0008e4a85b302cc18c82d9107a030216cca0b18ae254a060c0c114250a0612887c50cba196c941828121ea319a140c25109da3df4406417380461f24813817284ef057c04c8251024e0264214415f84a2057c302836e82ef289c3e9898c82bf094425b84b9013231cc3f285470a960dfc0c0815f0fce2b9c14781cf032e05dc4b8419793521f4c4bf41778f5e1e9c0bb87d3131634d44a14177931e2554058807b1c29057e12884b70fca151c2a58aff06fe0604639800112e2258c7258251096e12e43d787a71292274c69a89d08163286c49789a881330944058809902ab136c3f2409981321104128409984a202c404c84df0fc9026612880b10772194433e8ba704a2194405883b70762026403381770842019c128865101620edc1d88099042a0ee433e819712ca1f242248c7300021eb43d38daf12f206040af805d09d2))))) (q (q (q (ReplayFast.packedGroup 6 0x424051883712f2067ca0188df01df24cc45580ee81470424943897118420b5c150878302d6259417082db033e275c4c7833716320dcc11480a2821303f40ce851b030a0c34943804d12de1fd425389710b321f34332857311a2235445488b9126e159441b897902d6259407782db055e21d432791e113b2070c5bf40ef82d62594026896f0fea202437b8d9f10762dfc3ac82091e6a0ae43e180ef130503f60ce851b030a0c34943804d12de1fd425389710b321f343da81a10272042409a855301fa1ecc41b88d111aa25e445488b9126e05ac2b1880912ca108437b8d9f0eb2050209ad287033a06144b884cb0aaa030441d814c81830a7c3f386d1018104260c292870346076c09a82e5021205320edc2d7009a08a414e803b029a0cdc1b98e191631068e0ce81850aa603f40ce855305ae06140d08139250e1ec428d804d12de129c4b88599074220dc4bc816b12ca2e8c1708c8b0c2204d20d0c971106e06820a6c14d13a10686943819d0a360614026896f0996067c2aa83f10d9e25e40d08af91d9a05ac09a83971e0e25920cfc2a11bda25e20cec19f033906860d087dd1e9627b20d0c94f209227920cfcaf7250e05ac9438b4b009a25c426588050fca368420786d1030f20ec18f4185a50e0134702818715ee067c0b58577169606144b2419f830e067657b9246830b103c0c24187a50e061c2b78ccb1921061e0c392470a7a427a0c3c97118424a1c02682031d9a1b2c3f38e050a360a3c0b58965030b132c1aa416b846618020acc1b70329012e0178651099e012a0a2c3ff03890426170813712c9012e02581091c7e034a09bd01b053e18041b18b4108fe4142071cfc5002a3922067c4d7129625344aa831312a6162432740cd929a255431e840c80f303ec0a44041808201e4021408b90aa01f60ac8968808709f44bd404192f6010404580010086055c67b8c3d052a247402f86f712de033405e89cd13ba25244c189db13ae1af403e89ce819b0a544b78c3d0dee33dc48e80cd00be055c045800101c6033c3df82190ea6260c4a189851326261c14c83a1208e14b448085871851038e4d789ad12fe26a44a2899f13421af403ec63f00f9033e61e815701160004067828f040a1fa417990470c520de2067c00b12fa1f6c14a896f187a1bdc67b805f123a055c000896b019e26544c28993131e1af447a40cf923a017c67b896b001625f43ed829512de30f437b80cf12d200045da8c76819f002c14a896f123a022c4be80e3019e2832071c9d712aa411c2c38f1a819f002c4be87db000233dc01882b7123a055c0458b290a76024436987e905560bac09b8317065a37fc0c2404392f601044b3804301c625cc4b28043019e1c5483a8b290d6a022c00580d51cd20004360921d02d60e3c1288963012200c4005897d0ffa0c8c4bc814512e9061629d800b12fa425c28a85cf00e6313c40e414592ee002c4be864520b242541e2814482d7022c2db815e81c725ec4b380d512de0ca44bd804112ca259c02180cf001603544b7808b12fa038c5e6898f12aa27ac50689a90526075403d852718b504f63608c730319038e4bd804112ce010c00580d51cd22bdc57c851b12e625b436086b512de25f44b48977034625d2067c973054a2d24000839f0c5204f45978b36808703544b78e6912ca0004332804302622d245738efb054a0c0c128851b0d6a1a4c07180cf042e08841598b971342267c84d8169008a0eda071cefb15ce2d241528665011600041a886d3073e1864314817b166d033e35a851b0cca002c4be89650ffa331c06789e51bee2d8c4fb40cf8016331c35a851b04a20004018897d12ca1ff404585dd12ee25e431f86f911d221c484a816b127a245484980e31721010e0458043019d05ae33287fd1d5e4254191909a819f25944b58251001603544b78e6912fa1ff40458001094e033c4a1895912b62e44217821b0c7e1be475787d90fb6253c38a8944819f25a400580d512de19940008e69006225f40678b2906ca1b4a067c665176a1ff44bc896d0fb2013c10d89770df223d2027c52d094e094433289930886428c14c88f50a9223e4113804f019d038e3fe86d70db210942138423033e06840ce80e310ea23440b588450b26310a0b5c7fd064a29742f1909481c71ff411382b1108620742f18a5c819f243c43a86d70db208942138423033a29c203ec4a700f9022e2a887e905520f8203cc00b106625f2020c97b000215343f480790552010203cc97b0a9a01d457b800b09b101d6005897d07c201d418b82eb0d9901d6000897907c239a44bb80011eae15340ed800b04d61f9436787e9051e48741f08b491cd225d401891e10d6a25bc4be896312c225cc4a0842904321be403a881d212a0ff449f893d096612d40c381851142244442180790aea297203ac54d0fca1b3c4b986f912c6258410c842900023d5c0ed800b04d61fa4147921d12ea00c48f086b512de0fc44be85dd0bc225b422488f91126300c9a28ad9072a05ac22b896b071e2fdc1cd808b11d201d448989071bd2033c56280e306f5115e2db8fae8893243c43a855d019d087e29a821f024e1f92223cd090362497c378851f0872009201fc03f18e50f6e2a98ffc87af013432c87690d5a1aac1ed83d71f6205760f9815c818303040e1945081830cdc0058fda8047) (q (ReplayFast.packedGroup 6 0x2dec075907f12d903ae4b7800b12fa283c6048f4908a601cc09482292069004e011800b12fa20bc0098f0d12cd016e6c3898280272584011800b12fa023440287cd249603ac265802f12de25d43eb8591105e01b44b9896912820e8431e84cb005e25bc25380510a5a004c4b38e2912ca085c10c805b12c503ae5fa8023001625f4402924b02820a7c32c808d0046132c40287570d8a03ac5fd86ab02ba03f40638ac281fb1d5c32c829f099e03f20a0c023027b002c97440e384ca09740718f9282731f3446a807c824708744b0410992c6086443a88d100f903f63628b4f0a7603f45fa86ab0d5a053c76b8109000e0e240c9801f1c0e40c425486270b01042629d8fad07ce45745ac81df06ce0db4746863481fb19643ab80eb1bb6180c7089083158503be32886c1031902ae32886c116522be409e40a38016493204dc9a91e362552046c023001625f47ad924480b70a7c195819b050e0a14178811919d2147c0ca403b8046002c950402983d20b4a011d33b0136008c943803b23961b44653800f15ce00a4115829b199e016c68681231f7e0bd441183c7092e3c7c3ac81bd08ba001c6a784188053026c943803b194e0c343688ae70996472c8e38023005201344b784a712e225940468b7f0eb23b9449486a8811b1f3441d89d1133a25244ed8c1f0c8a276202dcccf05361b443548fd10922454a01dc09b099600ec02d82030d9640ea02dc4cb007636e4014802323860c34943804d12de02ac02d91e112c6028c046896481471fd425387cd12da08848f48c98811b026c94382812919016e01d9287013600a4026897109962dfc3ac882302461aa423b80a30e36342438c805b0382356c140937280b71f14330865f02f6016c788808d24f1028e5bf847108ee1d6441186ed0de20dac33081cb21920a04107403ba50e25c401d8e8526e500ee943870312ca008c014804d12de1fd425389710b321f3405191e112c608844ba87df10ea234401d40a3813640bca46409b92c2026c0118029250e01344b784a712e21f340778dd91d0a028c284916710aa20dc7af40a381464a1c07780290136376410e825512e2132c295804d0e060542077c0a3013600a4943804d12e2132c402924704061c0c653853f042a061a051d33b0146026c0118029250e01344b784a712e216643e680fd021203bc09acf7312e904263818cb881fb01344b787f50c7647847428b7f0eb2173c6648089073a208c0fa930d0dee1bd440484211d0103be9438783009a25bc3fa84a712e216643e681c910ee21d4456893711a220ec381896505c2202437b8d9f01de15cc1b440ef9b3e3a144a491cb1399028e04d802300524a1c026896f0fea129c4b8859912fe26444c787df106e26543818ca720ea2614294864e813725c441b80a3013600a401191c3250e01344b787f5094e25c42cc87cd12f22a3c07789a3141a26240b789d1043221d478c88d10ae62792077ca8f013625e405180290046470c1869287009a25bc25389710b321f3428e80ef01fa042487d88b511be1d4c4eb80471cca259480e872282131fd425385990f9a20144d58a3313b208642b983a111a2235471488b9126e18ec65285630eb2407421086ed0b9a081a07ec9691e32259a077c991131e472c45a89848157008c4ba40a392e2026c41d883712f21b2c6e48966813725844a084cb238e00a401191c3061a4a1c026896f0fea129c4b8859922ce234446d8b7b10ae3b0441d8269043a3c1c4b2901b1dd23f4404d81ff12c5026e4d182192056072416b86451bca3bfc508875903d5008e01489710b32008c04d830d0156028c05580230996026c8e3830d00524a1c02688052672062c5fa8677051e0542055c09b0046132c0558ae716921b242aa40ab81561b1492340ab8156008c265809b238e0c340149287009a25bc3fa84a712e21f34923875f0fca155441d83b5257e0f5c0f789d113b6275c352863f07922592055c6c101562b9c35f924681571944360809b061a008c014928712e2132c40280ab15e615c441b818b0ebe35640a28ce68157008c04d830d005225c42cc80a390763e4204dd28711fe4a1c669924680ab0efc60c403b92d215cc4b940239bde4a1c99d86c50fca2fd429f82a9004500a6943802900760a8402a833717ea491a02ad287005200ec02a8823046a0a847e88d830d46461202ac029250e01543b98b2680ab00a4943805516aa2b9202ac829250d00ee014928700761a7c94380290076026c02a882881371dcc3ba918115ca009465f8a5714b23d3433d851880ab2b941c683e514b2148428c403b80524a1c4b884cb0076471c026880510764be43af86c50e7a1f945fa8555051e07bc352840280770a7c57b91270aa900a601d829d033a0a3c94381850052132c2aa80c10a3601344b88805248e05ac41d840280774a1c0c28029099606742aa80c10fce1b449234029833a4a1c1508553014600a416b803b139a0cdc1b8933912f20dcc10580ab0b3d00ee026803b05ca2612014c971106e06742a980a3030a27944f6809b01fa146c1869287009a25bc3fa84a712e216643e684cb100a25e40cf816b13d6259431e80ef11be393c1e68109126e24c42d2887711720c24014821b0b1a375402a41099012367c41d87591e6a2732051c19d0aa6146c0c2830d250e25c42cc87cd0996) (ReplayFast.packedGroup 6 0x3e00780ad0281003e267801f007a051401c8805008204240ca800f015a3c8c1508256801f133c0078109867a0422007c01f099e00f40a28195015a08c4007828c807b3154721400f899e042401c83db001e051400f800104623d440948ce9059e1b9c54487c9007a142c1e986011871051601c809b02f500e601c80ad1ea605ea043cd0f15d500e605682e3100a010426780390f86198432f8157049600041ac90c1010e08c409486e70283208c0bd408785c608c490b80f914d232bc2e282bd05862adc14686f10212065201cc4cf003e08c43e48c5500720b8c04380ad868205ea043c231051a3c9c0ca8a69036e3dfa01cc4cf003e3154000824b0da62014020803d07160e14043803905421f8c89a90b5082e0b8c01082fe810f133c00f8c55007a092c000833f06b242d201cc4cf046204a40ac8f22803f007c125817b1ede00e200fc087015a02f4043853d015a201402081570002133c0a0814518fe2ffc32f853324fe15ec1ec818f003e0cfc0378bb8831f20140208025209e183a0a2c001028a29640dc815d22f60fe4084818b0efd05063928a8b02fe063c3e18a59098206e407e8ce522f63acc14183d90a2e05041d3418f951629a41188c7f17fe063632f86e100120b4a043c18d031e021a0c6c18d017b00e40bd408782ae069c63f8805008202f404384cf04622a645ff865f24fe203c6df82fd156e01c490b82bd05860a3479b86f0831f055c0d38c7f100a010400084cf0462063c34b82a715d61b8475d418f831e06367b7818c831f062c0bd418d830e25aa0c5c2e30071061e009818592f605ee4028041017a5192014c029059905e6273860d09d900e6000803882db198c2d7415d8cc2407a0a8d11701f22baa0a7cf9716aa323a0a6c40b2325051e0888374828b29640dc8fba81cf1704073411d99ca33a408e80f70005050623f8c390c1d04e608e83c281170cdc7128121011503ae428834b01d504a616682d505fa0462084c23103ee07ec28f82cd07560a3207ec23727a503ae42884e709d20ecc976409d90a20272066c0b504ea2a1c92f82d51dc64e9204dc6590375023610f815e811734fc5cd40238046010203ec771199101b608b8edd028e005c07d80ff0a96405a034c4230b1e158a02dc231016a12e45ff9107021a34e47a2844721f9012e0dc8ce515260a2a01dca530889008e00591f6803b25ac009c023001625f4417896700960074011800b12fa20ac04686150996016c01d8013094a47ec4f28bbb131201a407540138076008c02d851b0096004c00e8d9f001625f4415808d100a132c03687cd00fa25bc2c88961054a2b9c35a808b12d21cb44b9408b803a004c011800b12fa20ac5228bf501f901f6265802f00fa0a7c1a3407d8996133c4b2802f0016331c4b0806913e228dc5da8a45061e26ba01dc02300b615440258013003a002c4be882b011a2014265806d0f9a25e499b896d0fb200ec2c8896f005e133c3628bf512ca2be414783490116227c4aa81d5135100ee265804b0046016c2a8801d011a4cdc4b6800b12fa20ac4bc851b0026367c402806d0f9a033449b880905c22594267896f0bba00ec10c823f0482258c5e8829f15f2234446b8bf50d6a2dec429897515b2500a01dc4cb100a008c005806d0f9a004c00e8d9f011a012c02d8551266e033449b880905c22594267896f12fa25b43ec882b12f2146c03e829f15f22fd435a91e1007625d203ec96d1b3e026c2ee87d90f9a179c4b1807d1c52453c1f984088117179c04581a8819b23544b681391836255202dc04b002600746cf80230016023440284cb00da1f345a480cd12de164402d91e119861044a418f0d15ee04a202dc8050046002c02d897c819b2014011800b12fa492c2658b4f005d012e011800b12fa132c402853b009600bc02dcb4f2495012e0118efb0a76004c00e8d9f001625f4417882b011a25bc2538591009626144ca898f00b62d3c4ba83f51285012e4b784a70046023477d853b002600746cf800b12fa2014265806d0f9a012c92586c51912199c91481410212129c26580cc8283007400985e712e504a625384cb00fa03369b389550ea6014443a88d117a101f64b182191d6225a2025d1e112de132c005806d12fa104478689750fae00ec10c871512c500ee25384cb019a21d402888d117a201f49b3401d8046002c4be8805003a14ec101924a803b008c005897d105e259c33280130046002c4be882f10560234265801d005e0c744b7803b040640bc717851b0aa225b456d87cd0bba114c46f88d31e5604a40258179132104a64c9805112b1012e42c8e64803b023401186c1025202aa009c023001625f44028013003a012c817924a80970234011801d265205149b580130cca002c4be882b105e050418e84cb009625bc2c887cd100a3ed44e68cd713b20c042ee83cb072a06aa0a2c01d0026008c005897d0a763bec1018fb4803b004c011800b12fa20ac7188013085a132c046801c8283132c04680130096008c005897d105e20143608ffb15e60a3c28d85510a7604a405584030d82194c155842b04622dd40c784c68253008c005897d00d205b2009c023001625f4402801301fa01a492540fd92e60504573808d0da625a4075c4cb005e25bc2c880231df62b6c0058b490a360a94994808d12fa1f341d0919d11a2))) (q (ReplayFast.packedGroup 6 0x450c87e802508ee3b8c93082cb16f9009e00f8d6d004e00dc3e28d91150d00de69c925f05a9009e00f8d6d006e009c056cd3900660b52013c0ad006e007c6b688510f8a08ac54386f50706139c2a590131c72009a056c037003e3dfc05b801b015a07745348d09059a0b442e4822b1c72002c6cc9224815b35b45b786ef1f7e2a2488d87c50cbe00cc6ee4037815a00dc05bc45f08a21bc201bc01f015a3dfc6b68851006e365488d85c9059a2dbc2a18a871a12167427540ad803e35b442884e909da151c1118ab8806f007c6b68851003600dc96490e702fa167427684eb0a86172201bc01f003635b442887c50ca6341c01b807f8232172200fc2e7003d00de16c84ed0a8e2ae200fc07f001e007c16482c71a7200dc428925f0066002408d80b725f2342437880ad087a2b5c22884ec815b1cec23b882080ff007c16380370b5e196431d8d3924be21445ba8009264200cc16482bd001e258c6ca92090662495490e807f249a44ac6848ab904ee1bc475684ec80ff3654868897d192e25bc18b874122da1d6c568827b153a246c40e84ad0cd500de00f82c71a720b245ff8661097207a400b81e1006e365403f855f018d01fe5ff84b7001e00dc19884b91b2a43444be897b003e07a41638801241203e4079896f0946198469c82c901860c5c4b18ac7074e108423680df1ae6159c47688a1105a48146cc89531416086410e8eee806f007c1648bff09720b1c69c866103d2005c0f0811b001e02dc7d883a70e762dfc17380c6803f0c5c0078963003e25bc01b807f17fe19840dc8f3f096e0294056828b1ec605749108fbb089e11343a0916d004a48245598115152625f466380df00021fec6b9877f103a034c49f88a101fa06044b0902912cd02b600f807f1e7e02940dc8661151625ec056833105e2446c1af897d1506342422c916d0c6a20b42d040ad80fe3cfc54581b90cc2001c01b801f1c4202b46418ab30ede0e9c5bf80c7885a488a056c07f1e7e2a2c01b8e2101e62a4c00f80a503721984003800f00161cec21e8fb10896157c06f922310e6127a052c1b90d2e0fe2044c0a50fd101fe17380891a720b1432f807f015a1bd4379855f25f102b64bd808900fe10dc55992e8811301fc4288037003e2a1c96480890dd60b4c05682e712f604a4549843d08ee0e42056c2e70a6a2a1c42892c901121bac169807f006e007c0948a930686332406385108113047c173834506860094056885125922a1c03f8089104211c409b82d303621b8410792f88273138c78e4137823e0b9c1a280ad150e01fc4288037001e0aec3788e210d2e01740898097242d047e056885125922a1c03f800f0e7604a492b8c67026e009408f919f00ba29a472e82bb0de104de0fa91bb15161bc2094c07f17d9046609e897a815b2144964865900fe00dc00780b7068a047c8cf8c3900b200040568c8280ff214401b801f062e003c6ca833112f625f48688119088a4b2403f863b06b638cc3f48b230a8620b40cc4119866225f46ca897b241234e432f8437058a1bd48b6875b08e620b42d085431a3d01fe00789630662007c6ca897b065e48244288037150e111496482d30c7619640d886e10dd61b9c03f92171b32025c0d983ef021b44ac8ee40ed90a2032c04b854b1e52044a065c5351c1d01fe868896f062e01749428059003601fc238847b0196435c27080e78a721822065c46109c614e491d860880ff25ec8858ad100b6246c17480ed1539016e895848d183900de1158d3900b60bb492a8f3f006e4cd202dc01f02ae003c02d87c310a201fc79f8fbf05ee07948b680b7022a0d1406583f91ec6113464180df8a8618c2065cd0925f1016e1158d39001e2ffc9ad8c65266a485c08f805b016e032c0d882bb1ec1032e2e186f121de3efa05bca791e49016e37585c31f7e114422784ec803f003c02684b9016a2ffc02d8353003e07d42e18fbf0866434a02dc4b92412032c21c85ab21fa161488d81b122da0b4c3e28916803f12e45ff804d001e1cec02d8bd90b0610ec96481130cb2007c056c5431e39007e05a800f0c16007c0af405b809a0b9c08c401f85560d72007c231001e007c02684b9015a34e408686250b5a168c02d91e4815b007c0358231001e02b414f82a1053a039c05b8b0f01bd039e056829d003e01ac150829f001e013405a833d004a04a471c80e6825301ac0268ee30233168c64140e7961e320a056c00f06ba003c00f823109721f240568543155a2a043f540ad803e01ac4bd804d001e099c641870b23b9007e0568341001e08c4094801f01ce208c3008c6705ce11fc09c82fb166a0092073c00f003e214409480ad068204dc005823102ea039c082814120122cec08c82d503e6065454c85c681cf0d041188eb316b603e408c828d03e6065454c81bc803f04a4007823101ce007a0a0c1050629012e710804a825302b4094801f815a007c09b92f882530d04005800f104618040c582e7049a1dcc7e88b87197e452a056c0ad0309044e428854b03e103f607e9361048e05fa07ec66101f904264bd800106f902f60898142815b02f400782670e1602b48ee40bd900a320c056c023001e3a4c4b3401f8682007a007c00f007b00744bd401f965a05aa007c96b001e02f4007801f100a01041188039030e0d04411860102723f4201cc4cf1f0d) (q (ReplayFast.packedGroup 6 0x150c2a58ce106ea4be200ac027002e0054068910705ce1cfa00bc027003e003c02e8d390456005c36f82d103ba1a5c545803b075a0ec400d92d50e7e04043c48ad309d100ee27684e70202183200bc01f004e017469c8bff002e00ec02c84eb09da0b9c2a1806280b30eb402c801a80c7151c02d897b001234e401384df0b9210c40ec847d07da1da43ab91dc8077007c013805d002e34e41159013005a0b9c01d8d991905016e05b8a7480771d6401bcd9925f100ce416897a805b36641fb4017803e009c02e865f17fe00240078017005a0404081806301f60b440668815097e06dc374803707520ec42718033007600948b9875d18e500ee23f84730c6100ce019805b12f500de00f802700ba34e400481d9196211f42a1854707da00943b4809c805b007c013805d005a0e0c3748f7f09d900b600f802700ba34e432f80090de60afc0168547006e0b9c2868a790ede25ec1f6848909be041c08b8390806f0024007801f004e017432f802d0a9612fc2a18bff0de602dc69c82bf25f625f4304803b102a041c01b812f257900de4bd8543006d00ee26f80ff03b20494564402d97fe007c013805d0cbe1bcc05b8015001232c4274803b0752319c86b80ff12f600b4019805b8c12049401bd10723b900ce28687591de500b64bd8009001e24ec04a8121072246b44be82a925790026013801f001e12dc5ff802d006600dc004805c806f12dc29a8cb1002a005c32f83a907620e0c1c0808125f61454288822f00c6456c262808508fe183a019c02d096e2ffc013801f006e006c065803300b601765438c372591016e25b802d006e006c06580271a72197c1d6843104563ebc0d692fb2026435c012808515a201f40b84033806634e432f843126b900de01684b717fe14d400f81b1006e139c64980ad00b31f145438383259900de00f84b70a6a00b402c82fb0362006400780371d721f1454392cd14ea2efc1c485c90a2a035c05787e8806f007c25b8535005a016417782fb036200645ff82c1006e01fa02cc1b1059a0b443e28a87259a29d41c4825e805b12dc5ff8535004e007c36d806d0dbe1b7476285af26b64b241688059003629a46848edb00b601740ec84eb07aa0f8c71c802d021e05c202ec535096e0ea41c0802d0a2215b40ba405b8a6a12dc2738c93070238e4044851480b300547bf82f8804f007c0078d6d10a2009c0d881b700b21f14543805b0a6a0174036801b19620ea41d883810a2213140408e7102e101b622f8ed080bb1bb452d84311962006a02dc02700b20b2c54387c5003e35b405b81b703622144007805b0dda296c21884370036009465885430a9612fc4118609024a03fc07d84ec80b70b9c02c8a8700da0e0401381b7012e009402d82cb0f8a007c6b680b710a2003c02e84ed09ce150c2a584bf00f2031a02ec059150e01b41c08027036e025c01282cb0f8a007c6b680b70362214400790d708be017400d854b01fe12fc063c12510461822036c027036e025c01286e300b6016416582bf150e08ac00f81b1001e369c24483a9075a006c173897b00da137c07f8f1d002212f4090882925d101b6036812d04b501b60368f1c813b1824092406d8a86138c083806d1052519204bc097004e016c02c822b003e35b40d88851001e02744119464813b150c8ad8f1c812f016c00f80970002017c41192b8812f009c371805b00b22a1c115801f001e4be43e28d5d0206018c07d80970272122204bc47b08de20a406f946480b7007c6b68851004e06c402c8a870456016c80d8d9526c501762738d2708be1144376405b9b2a150c86b8c731b32139c27490130b3a296c3ca8f6880b3007c6b68027016e06dc0d88851001e34e42d78b750cb21bac06382cf00b2044c02d809d09ce13a40758fdf08aa4a140af83eb00ba2a4c80d86b7012e469c304405d803e35b42d78659001e016469c8113004e06c402d80eb02be0fac42884e9250a01745ba84e71fbe115406386eb016e06dc02f88231b2a18240a4809789020494012405b85ce14d44bd801f1ada009c05b85af0cb2003c69c80c70c7621445ba896300b6485c99a8ddd203625f404b896d0a8601ec21f40978a8614d428d80e680b7150c29a801f1ada009c05b85af0cb2003c28d8d3900b2044c063863b10a22dd40398097024203b202cc01f018e0b3c6b685af0cb218ec4288b751a72009c05b81b1020a319c86b801b08b6016c02c9217019613ac0398b870a3603b6414946501cf25ec186800f238625bc00f896314ce325c90287f5043225b4069c4ad266613da02cc027036e016c012801f1ada02dc0d88c6712f6031c16781050036116c86b85af0cb2214469c9335250a01642708ddd20361adc0928609021a33f202dc01f1ada009c05b81b118ce25ec06382cf020a006c86b85af0dd619644288d39001e00840699335250a13846ee901b01ce2b4402d91dc81cf11ec07340d390a203b490b40c7804e003c00f8d6d0b5e196431d885116ea34e405b896f0362258c00480330586006c7b080cb2386034c63390d708b625ec64b830d09d61fd428d85470a96031a069c01f1ada16bc32c800f10a234e401980270362002400d80cb23862dd41618f610dc218ec05b896f12c6044c16c88150a36150c2a3897b192e0c343fa80c792da25842568e1d08a502de0db81b1016a) (ReplayFast.packedGroup 6 0x240208023003a31cc35a87cf001625f40078963043200148e18003056e00b48f088711556491489584f4805b010400e8c73100a002c95140258082004c053813c8047008c01489610082004c098896a8047008c4b38005004a00044bd830d00260024001800f12c625841408b4915ce25f4380851b0d6a1b4441682a3141628a415a8a2b12a60fec4f440298046259a012c0050012000c012802923ca0cc47ed4029804a055c3f9920c804b008c4c1815725f1008e0118025000229fa012c0231ca1008646f90fa8023000401e4005802200044bd801312d60044000897b0e0625f441789670022329c0028009001e007e6ec808c8023004400f92f900be520200fc01d12f251ec008c005002214d429d801f12f6004ca2a401f899e000c17982a68023001400480030022201403581571bb20bcc82382eb19e201041538c67069e32cc25b844103a2007c18d802902d900464bd801312d6028c008924c803f12dc004800f04562a1c5ea851507aa0e0467e4011896e0014004800f1dd23664220860700222a1c5ea8b690a29004680d8ee9199207dc6cc8331050212dc16a82cd1c72032c88d4005805a00940168021003e0014267896f04a2002400182b7001e00c400884a7002625ec0ab82f30fe60bac678897102a209544be921d062e0cb404885d323822074681893f127a0b4c46a821709f639940f6402d800a0072010c0050042007600e80408043007c0028021004b000438193628043133c4b7800900060adc0078963007a055c10987df12c208644b584a712e225042c4925d0391007e00f853f0406014a00fc01f1bb20f7200fc005007900464b58005896e14d400880070caa0ec406d8cb1003e01946e586cf0d96001401281f900410096275801900da01da010c003006e172200fc535002212dc1d884eb196219549ad9012802312dc8e084b700224a1429a84eb150e4d046e840118a6a12dc0048ad10a2a11ec43983e880130024360801110e6194400f83b9096e0dfc0aa81c4802b254c4f48a0b00f6385400b40098042007c0088003056e003c4b1802d00021b144bd8c97001225f43ed9465240a20b40da8b4f004a374400a82191456289c4a98a0b0a3625bc31f807b01a5009600880b502a612e43c086c5001e44ac01287a314fa11bc05f402580222fd405a84b90d8a003c105820d06c20d9c7ea802521fa11d414b40098cee002201bc04d00d64792016c021004f03844be94810fe64cf2010c0110016017c316924c803f007c008813102ae18b497c401f82ae25ec00f8281054a2fd48ee401f82ae320c0ab800925f1006e46f894111ee25b200bc30d0276282a00ac5cf0631004600b896b002625ec0c885cf00823dbc66f8039038e1fcc001800102ae133c4b78251056e003c4b18193002a0a9c17e8edd003625e46f7801112d225c400f8045004202ec05c87e312da1f8401383c516e21ac420a8fd0804f16240d583a1077900862e7807315fa048484392b512da1f849c280d2803f129c2c484d511ae214c1de8be72615006e76e82ab1aa601c43f387e90d921e4a00bc96b002625ec0ab80010082133c001800f002e0bac1799209054e194436082590ae205cc3b08090802f25ac009897b0002010495c4015870e0aac7fd40098d8a1d7c66786a522a5000e00480410026000c4b54009800600f40048cf107b9002600481570002201400184cf001e258c37b8a8b14d21c7439280e9002e0b8c2c380ff01f200543e4808705a6128c52c83170dbe25e400d901b10422acc04185cf08c60424a3c947d28da08644b8896b12da259c28e82910956169a00dc4cf001e00b44be8d7312f2258c39d82110552098a00aca6905c603e438e8a8b0002003c3e3801f0dbe0b440fe8ab5004e006c010847f08fa005200dc6df0dba2a1c00184cf0efe023c00d40278006007c53482e301f22a2c36f82d1156a07f418b821701fe1c9438e80270ed600b69049464804f133c6b9869312de25f43fd874102ae0004128800f12c6470ca32877f04220aa42319095103a0a3c0b79427127e45046f5401f94d200245458017003e51944118821058a0364559401f950e0bac1629209086e1bd200dc7c707c629946f18488802f1f140c640158a22146429f8bd4801300245458a691e7e03e417140098006133c0dc83f91019000e173801b003e00544288ce90972339407b80030042030c052811d12de128c004802712f600b400b945100763d8c01b8d990e9500ee68491e4806f25f418687f50e82108456b856709de23b42a3890923ba20b43ab8301061500b600d80150972007c428811d0372074c4128c828037007c00a885119d212e467280f700060444052811d1a8d005e6748ce501ee012a00acbff002a005c013806f14f2441c173924c802b005c00f8d390cbe0b2c00a86f30706006c7bf8e368037005c69c82cb0cbe0054379838308622ffc02d822b003605e417385c88037005c69c82cb0cbe005437983830456150c275802d2025005600b8d3905820b2c00f80151efe117c5348d09003625ec0eb803725f200ec2e4804d23b900ee587814701c900de00f80171a720b2c00a8f7f045629a46848036802b34e41158017002a13b427380f50c1900561d683b1002a29a4684801b03ae00ec2748d39045600de01b9012807734e400b82c1003e)))) (q (q (ReplayFast.packedGroup 6 0x261c4c88993086a3c342ee8c730c8a1ad401540238032001c1f8802900062594011800b12fa00d44c38025132100d6005897d008200644b7800707e200a40018965008e237c4b684ad0bba00d44ff8d991d26255c2938452806b25bc005897d12da1774256800312ca010402388df1986001c1f88029079624d428d84fd00e600d496e813f0552455a01ac007001625f4001896507e200a4012cd991d26258c1918056804700644b780070052000c4b289fb131a28a45058d951b3212b44bd8953061a011c29388df17c90066009804112e2004c4bd800112f2004c4bd8019000e14a44b785890052000402084cb04a2129c1f88039004600d43da80371d0a37640f382a712c60b5c3ef8025132201441498ea6806f004c4bd80290002001c1f8909f238500d6011801912de1624014801312f6000402084cb094e001c1f8803900061b4c57c87e51b92258c83a8555004a3a144b091e10391008e003801312f600640148001099609444b783f10072000c11c841d0062079c83a802312da25d43a689768047008c009897b099600a400c823904a225bc25380010006079c83a803912c200c400383f1083a464c24285290b1201046ec8091043a2504582805117d207240b48ea711ae18ec16b89190f922bac407930301fe1bdc1bc8acd0f0e1f8c1008375099a0ce45ea8cc90a25008e009897b099600a400c823903ce04d200cc97d1062004c021400d802620c4054400792d2001c006896300520a7c3f38af70d9214f4060400d804600a4003800b006a006436486d1006e00345508b49227225ec28d8013061a0162006c007006e00a4005803b0bd200d4001896512e225b4186894112c200344b5403b84ce048c2f48028806f00a42f48035000e008c00c86d100523a1436491e10a7a2d24005804d12de094401c8975007a0a9c16b896b094e25843538940803321b458f8049006e205c0e6802915ce000c4b2800b009a09448e3801912f600043f3803b054e0b5c1ad8823008a27dc4fe894d1402362c60f404592da304c4a0403b8052002c40b81cd15ce00644bd91c7006e026c6bf80590b0e2a7c01d896c806f205c0e6802915ce002c1288039000625944c48393130e26346e4851d12860f2431d8443048a509a011c029000e002c026896f102e00d41288039000625943328e550d9e095457c8ae7238e07344b1801912f6464c011858712d6012402289891286264c60f81ff0c9a192c46f88d311ca467426a8069006d0126005830c808b25b4005802915ce205c0e68af912c600644bd91930b0e09844b5803b8256250200cd1c700062594009830d13ee25344c383cf11b9001e01a80070d9e3d6412c80010095001e01a804900522be402280531986016c017897d00521b4401d88050bd22bdc02084071ae6017c02e8019060a0c1c8a680631e72001c62a81610ce5018e014829f050e02f46254019900a0104014829f003235fc40983791966050c19a8196803306bc8a680191fd1017e402804100520a7c3e287c7123e35e45868dbf15d6204407f837880bb471c017869312de00a414f828505120c5c039805d00be3d2455388311415017e017803911be2384469893f1c02056a02ec02f12de094401c800312ca27dc20989870436034a02dc02901e209e2029c029053e449a024c03512fa014c02d897b002601247ad85d4809300d4024405b92fa00047ab80e080a7258c022897d005200bc3498053007617a403a91c71ae6016402d841f23c20c9c6bf858710622a7a02dc02f1ae61a4c4be800312ca258c1918221198e094401c88e9212a237c20d8dac80b300bc34982510072000c4b289f7129a104c1e44045808a014e0008f5b009725ec024c0130e010116014804512fa00ec2f4807501c1011629e8af7005100ee4bd8013100d00d601d8969006a44ac4be83c1008900d64b6912b12f2151c0148af712c644ac026896f1692000c83a88730c0a1fa41478e8512ea1f7c8f08031096e1f9435a803912ca10a44b989770df200d41ca8401190a3abc28a88f9096a12cc0398905121e29b413691fd0aea0c8455440358a8e00a45a488731b32181474284b7196213ac18d874b006a05b201dc0290006259401d804913d2002c0208e931b3204c42a1897d12c61fa44a59075130a0c8c1478047113e3bba024c34d008b00a489585470fd20a7c154897d12e201d4925403b805200ec4b4854715ed00ee0148d9912c618542788029000625944b48547008a03546ca87e90c0a0a3c0248317064600ea024c96f12c6000c4b2822103122502022c547005244ac00189650c2a13c44bd924d009a25bc5a4883707bd00ee2bf897c801b01ec3f08c131dce01442cb82dd05be003462340398006259440187fd019100de02483a4804f25b42918026805b011c4b040278a4a252a012c96f12ae1f7c067402380061b3c0c1400f845224940858fc6800b25b4002800b001e11040a6933c803f09fc4bc400f800a059a004c535096e13a47d7825302bd001629a800b04ce0004101897b003e5232001c00512da00940148027000a00b44bd80230f9e004c0078963043200248e18003056e25d44b5912b1b3225a4202804d19dd00960128970804f0094013402d8052009400087f30a8100960128023047a000c00e8543005a06fc739402d801225d44b780050652) (q (ReplayFast.packedGroup 5 0x5c4a9401b80062594023801a804b00a400486c515f2258c000897b0c5a366400c8007000625944be9205105a011c4a988df002d002e012800b25420102012c02512f2009e00c800912e200a414f8831004225f2012c541005225bc0158d95000641d44b180150012001c1f88d9900321a4401c8965029e03742e786f7196625e46b28971004e009400383f100622ed410e8007090a258c4b78029003622544b689410fc20d5c47b807b11c6239c48c88a70f0e3bbc1378201062e0dd416b814b0485006e4b1801b12dd00ae4b180291b320064003800312ca25ec0d2830d07be12b441b898d12a6011c2938fd6804b262421a894308860f22011c3af06ed00860148af9066e053c41186a3011500660048535169e0d9200ac02900121b046e88af912c608ec00383f1001200a405586c1036a3744579851b1ff60a3c57c8963000641d4328842b03020064010896f12ca05344bd804700360052010c989072610d44a187e1193a237200cc02900121b0457c800707e23744328842b0302258c7fd828f0156000c4b2804d01aa25f4663897b208a227c0239204801300a4004804d01aa00bc4be897b003200841889206804300a400480d5009a00bc4be80230042168c9b440238052002401780d5009a25f42a193688043002401784b9000e0fc400184e9237a139a00cc009003225c4017800707e200fc3698c7280330024026897d005203540194009803225ac004896f000e0fc401480390006008c012897d1b32009c01080011b2a05340f3803123c2258c83a89790056001435d836f02ca2c4a015c02512fa00a40108d9503ce258c0a691e10012008c00383f11b32009c30a896f0072000c4b283991322283c4ab8a33095a1f4c1e44021805200944be8d990046002430a896f000625944bd8021005a258c0158991141e0f444ab402b8046002430a802512fa00a46cc897b004200b44b1896f000e0fc40018965000a00ac87d4021801220dc30a896f0042230a016c02906662be2015c02d11bd0096004802500020f02012c03300110086003800312ca265450980470041008e014853515ee002430a802302e20024011897d2432258c4b785d30a6a001c1f88cfd1abe01cc019800312ca0c8c0148039000236543f48031051e184c40e40238a6a13c400383f100522bdc00289628013008c4b880190052002c4be802513fe3a4c90c8008804b002c4be87d7001200644b540098082002c4be853b0052001c1f8800312ca2c8c6cc8dd11d2600241478cfd12c641d42da81270762357c19192d300e609b4415889f008e2652011c01912de001c014802312e2002c4be80351312) (ReplayFast.packedGroup 4 0xa9401c8b630c7e002c418802901aa000400e8009049e2912005c02901aa0074004824f14550026005801d001225f400a80e08013002c01e8003002e258c0048029009a25bc00a800b000e0fc401c896511fe053c07785cf176a0064154896d0fc2006c01882a712d60b5c022898f009e250a00dc0290012053c47f8017009a002c32c87691ea6058c02a913b077500660148009029e3e5c47f8017009a0054005800707e21fa42aa8019067601541dd847b1cda00a4004814f11fe00547cb800b000e0fc43f4855500320cec1dd847b22da005c0268055062e03bc2e7869319be000c83a896312de094401c896512e20a9c16b92b512d616244b687e110ee38a46e083a1146900660148823004604cc7e840178052002414f88ff00410056008800b801200a4001896500323664005804d01aa25f44bd882d002a18b43628bf515f248145058953051e258c138889f03a90056014800b01aa25ec0268d99002a001c1f891dd18e6150c4918aac801700a46cc8019002a00e400587ab00ce073c64b910b0002365402080b1006202640bb80270142237c12482ac801725bc00480291b32006400a800312ca002c000862d0d8a2d3c57c897b0a36258c18680250136005c4c484351286110c60f8992802f258c4b780070006259402388df0036))) (q (q (ReplayFast.packedGroup 3 0x25bc0148009205e0014256800d12e50016014800b000e0fc400486d50d8604c4573833312c60a945fa8004801b00a400482a517ea25d4000897b0f9600a4005800707e2002436a86c302622b9c19989631692146c18682a517ea00e40018965000a18f41e58c4c801700440148009007a0c0c06a800b003a09ca005c00b007a00a400482a500c1002e0148009054a25ac009897b00022b9c181800b01c61a040f1400b803a001c1f88029001225ac009897b16921554000800b1d0a0e8a005c01d12d625f4005800d144d002e004801d005225ac009897b15ce03144b1897d0fb603544b784a7000e0fc435a830309ae) (ReplayFast.packedGroup 2 0x241528bf512ea00a400580090d8625b4002897d005200245a4851b15ce1ad40058131000225ec361830d054a2fd400383f10daa40bc0018963001e024c0c0809f1f01000e00383cb0052002c00486c3054a2fd4661897d1692146c098800112f60c34817803900062594110822d193220b431e8a26800b)) (q (ReplayFast.packedGroup 1 0x400f8009001600a409880b303c5000e0148009001604c44b8400180060134005897d00520024000813126d1000e014800900161b0c4b783290052) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1835067 : (runProg 6 (evenMask 217) (s1835067,get4 s1835067 0) p1835067).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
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
  intro h20 h60 h64 h84 h122 h123 h125
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3905 u20 20) u84 84)
  have u66 := (R (R Z3906 u20 20) u84 84)
  have u3 := (R (R Z3945 u20 20) u84 84)
  have u67 := (R (R Z3946 u20 20) u84 84)
  have u8 := (R (R Z3981 u20 20) u84 84)
  have u72 := (R (R Z3982 u20 20) u84 84)
  have u124 := (R (R (R Z4045 u20 20) u60 60) u84 84)
  have good : Claims4 f s1835067 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u57 Z3123 57),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z1163,Z4118,Z1163,Z1163⟩,Z1828,Z2422⟩,⟨⟨Z503,Z3437,Z503,Z503⟩,Z1360,Z2005,Z2580⟩,⟨⟨(R u70 Z676 70),Z3782,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1519,Z2200,Z2759⟩,⟨⟨Z898,Z4049,Z898,Z898⟩,(R u65 Z1670 65),(R Z2326 u125 125),Z2858⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u57 Z1229 57),Z4136,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1852,Z2466⟩,⟨⟨Z551,Z3575,Z551,Z551⟩,(R u124 Z1411 124),(R Z2061 u72 72),Z2626⟩,⟨⟨(R u71 Z730 71),Z3837,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1546,Z2227,Z2786⟩,⟨⟨Z1022,Z4066,Z1022,Z1022⟩,Z1707,Z2353,(R Z2909 u128 128)⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3318,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1275,Z4156,Z1275,Z1275⟩,(R Z1902 u69 69),(R u57 Z2496 57)⟩,⟨⟨Z579,Z3644,Z579,Z579⟩,Z1460,(R u121 Z2104 121),(R u124 Z2675 124)⟩,⟨⟨(R Z786 u72 72),(R (R Z4015 u20 20) u84 84),(R Z786 u72 72),(R Z786 u72 72)⟩,Z1573,Z2260,Z2806⟩,⟨⟨Z1057,Z4083,Z1057,Z1057⟩,(R Z1744 u66 66),Z2374,(R u57 Z2929 57)⟩⟩,⟨⟨⟨Z459,Z3373,Z459,Z459⟩,(R Z1319 u122 122),Z1952,(R u121 Z2532 121)⟩,⟨⟨Z625,Z3719,Z625,Z625⟩,Z1488,Z2156,Z2733⟩,⟨⟨(R u65 Z834 65),(R (R Z4032 u20 20) u84 84),(R u65 Z834 65),(R u65 Z834 65)⟩,Z1618,Z2291,Z2838⟩,⟨⟨Z1110,Z4101,Z1110,Z1110⟩,Z1784,Z2396,(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3183,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1193,Z4123,Z1193,Z1193⟩,Z1836,Z2429⟩,⟨⟨Z512,Z3501,Z512,Z512⟩,(R Z1372 u123 123),Z2038,(R Z2589 u122 122)⟩,⟨⟨Z686,Z3787,Z686,Z686⟩,Z1525,Z2207,Z2765⟩,⟨⟨(R (R Z921 u3 3) u20 20),Z4053,(R (R Z921 u3 3) u20 20),(R (R Z921 u3 3) u20 20)⟩,(R u65 Z1679 65),Z2330,Z2886⟩⟩,⟨⟨⟨(R u1 Z370 1),(R (R Z3263 u123 123) u125 125),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u121 Z1246 121),Z4141,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R Z1874 u5 5),Z2474⟩,⟨⟨Z559,Z3589,Z559,Z559⟩,(R u124 Z1420 124),(R u57 Z2072 57),Z2639⟩,⟨⟨Z746,Z3854,Z746,Z746⟩,Z1553,Z2234,Z2791⟩,⟨⟨Z1032,Z4070,Z1032,Z1032⟩,Z1721,Z2359,(R u57 Z2915 57)⟩⟩,⟨⟨⟨Z425,Z3325,Z425,Z425⟩,⟨Z1294,Z4161,Z1294,Z1294⟩,(R u6 Z1918 6),(R u57 Z2503 57)⟩,⟨⟨Z590,Z3658,Z590,Z590⟩,Z1468,Z2112,(R u124 Z2681 124)⟩,⟨⟨(R Z791 u72 72),Z4019,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1579,Z2264,Z2811⟩,⟨⟨(R u6 Z1076 6),Z4088,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1752,Z2379,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3380,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1334,(R u7 Z1976 7),Z2548⟩,⟨⟨Z633,Z3733,Z633,Z633⟩,Z1500,(R Z2166 u122 122),Z2742⟩,⟨⟨Z845,(R (R Z4036 u20 20) u84 84),Z845,Z845⟩,Z1625,Z2303,Z2843⟩,⟨⟨(R u7 Z1129 7),Z4105,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1795 u67 67),Z2409,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R (R (R Z3207 u122 122) u125 125) u128 128),(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84)⟩,⟨(R (R Z1212 u72 72) u84 84),Z4127,(R (R Z1212 u72 72) u84 84),(R (R Z1212 u72 72) u84 84)⟩,Z1842,Z2433⟩,⟨⟨(R Z521 u67 67),Z3547,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1376,Z2043,Z2594⟩,⟨⟨(R u71 Z714 71),Z3803,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1530,(R Z2217 u123 123),Z2770⟩,⟨⟨Z942,Z4057,Z942,Z942⟩,(R u65 Z1685 65),Z2335,Z2892⟩⟩,⟨⟨⟨(R u65 Z396 65),(R u64 Z3272 64),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u121 Z1255 121),Z4146,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1884,Z2483⟩,⟨⟨Z565,Z3596,Z565,Z565⟩,Z1439,(R u57 Z2080 57),(R Z2645 u123 123)⟩,⟨⟨Z769,Z3873,Z769,Z769⟩,Z1564,Z2250,Z2796⟩,⟨⟨Z1039,Z4075,Z1039,Z1039⟩,Z1727,Z2363,(R u57 Z2920 57)⟩⟩,⟨⟨⟨Z437,Z3333,Z437,Z437⟩,Z1300,(R u70 Z1940 70),(R u121 Z2516 121)⟩,⟨⟨Z609,Z3707,Z609,Z609⟩,(R Z1478 u125 125),Z2138,(R u124 Z2690 124)⟩,⟨⟨(R u1 Z809 1),Z4023,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1584,(R u124 Z2268 124),Z2819⟩,⟨⟨(R u70 Z1093 70),Z4092,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1768 u3 3),Z2383,(R u57 Z2954 57)⟩⟩,⟨⟨⟨(R Z473 u66 66),Z3388,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1347,(R u71 Z1993 71),Z2564⟩,⟨⟨(R u6 Z653 6),Z3749,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1510,Z2170,(R Z2750 u125 125)⟩,⟨⟨Z876,(R (R Z4040 u20 20) u84 84),Z876,Z876⟩,(R Z1635 u128 128),Z2309,Z2847⟩,⟨⟨(R u71 Z1146 71),Z4109,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1799,Z2413,(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),(R u64 Z3219 64),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u57 Z1220 57),Z4132,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1848,(R u64 Z2449 64)⟩,⟨⟨(R Z526 u67 67),Z3569,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1402,Z2051,Z2618⟩,⟨⟨(R u71 Z723 71),Z3829,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1535,(R Z2222 u123 123),Z2782⟩,⟨⟨(R (R Z949 u67 67) u84 84),Z4062,(R (R Z949 u67 67) u84 84),(R (R Z949 u67 67) u84 84)⟩,Z1696,Z2341,Z2904⟩⟩,⟨⟨⟨(R u65 Z405 65),(R u64 Z3279 64),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u121 Z1261 121),Z4151,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1892,(R Z2487 u128 128)⟩,⟨⟨Z574,Z3620,Z574,Z574⟩,Z1455,(R u121 Z2096 121),Z2650⟩,⟨⟨Z777,Z3880,Z777,Z777⟩,Z1569,Z2254,Z2802⟩,⟨⟨Z1048,Z4079,Z1048,Z1048⟩,Z1736,Z2368,(R u57 Z2924 57)⟩⟩,⟨⟨⟨Z451,Z3341,Z451,Z451⟩,Z1309,(R u70 Z1947 70),(R u121 Z2525 121)⟩,⟨⟨Z616,Z3713,Z616,Z616⟩,Z1482,Z2143,Z2722⟩,⟨⟨(R u65 Z826 65),Z4027,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1608,Z2278,Z2834⟩,⟨⟨(R u70 Z1100 70),Z4096,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1777,Z2389,(R u57 Z3011 57)⟩⟩,⟨⟨⟨Z480,Z3412,Z480,Z480⟩,Z1351,(R u71 Z2000 71),Z2570⟩,⟨⟨(R u70 Z668 70),Z3775,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1514,Z2194,Z2754⟩,⟨⟨(R (R Z892 u66 66) u84 84),(R (R Z4044 u20 20) u84 84),(R (R Z892 u66 66) u84 84),(R (R Z892 u66 66) u84 84)⟩,(R Z1639 u128 128),Z2317,Z2854⟩,⟨⟨(R u71 Z1153 71),Z4114,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1823,Z2418,(R u57 Z3116 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z3124 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1184 u8 8) u20 20),Z4119,(R (R Z1184 u8 8) u20 20),(R (R Z1184 u8 8) u20 20)⟩,Z1830,Z2424⟩,⟨⟨Z506,Z3439,Z506,Z506⟩,Z1365,Z2011,Z2583⟩,⟨⟨(R u70 Z677 70),Z3783,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1520,Z2201,Z2760⟩,⟨⟨Z911,Z4050,Z911,Z911⟩,(R u65 Z1673 65),(R Z2327 u125 125),Z2859⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u57 Z1231 57),Z4138,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1860,Z2468⟩,⟨⟨Z554,Z3577,Z554,Z554⟩,Z1413,Z2064,Z2627⟩,⟨⟨(R u71 Z732 71),Z3839,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1547,Z2228,Z2787⟩,⟨⟨(R Z1025 u5 5),Z4067,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1710,Z2356,(R Z2910 u128 128)⟩⟩,⟨⟨⟨Z417,Z3319,Z417,Z417⟩,⟨Z1291,Z4157,Z1291,Z1291⟩,(R Z1903 u69 69),(R u57 Z2497 57)⟩,⟨⟨Z580,Z3652,Z580,Z580⟩,Z1462,(R u121 Z2106 121),Z2676⟩,⟨⟨(R Z787 u72 72),Z4016,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1575,(R u124 Z2261 124),Z2807⟩,⟨⟨(R u6 Z1063 6),Z4084,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1745 u66 66),Z2376,(R u121 Z2942 121)⟩⟩,⟨⟨⟨Z460,Z3375,Z460,Z460⟩,(R Z1320 u122 122),Z1958,Z2537⟩,⟨⟨(R Z627 u69 69),Z3721,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1490,Z2158,Z2736⟩,⟨⟨(R u65 Z835 65),(R (R Z4033 u20 20) u84 84),(R u65 Z835 65),(R u65 Z835 65)⟩,Z1619,Z2297,Z2839⟩,⟨⟨(R u7 Z1116 7),Z4102,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1786,Z2398,(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20),Z3204,(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20),(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20)⟩,⟨Z1198,Z4124,Z1198,Z1198⟩,Z1837,Z2430⟩,⟨⟨Z513,Z3517,Z513,Z513⟩,(R Z1373 u123 123),Z2039,(R Z2591 u122 122)⟩,⟨⟨(R u7 Z697 7),Z3789,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1526,Z2209,Z2766⟩,⟨⟨Z935,Z4054,Z935,Z935⟩,(R u65 Z1681 65),Z2332,Z2888⟩⟩,⟨⟨⟨(R u1 Z379 1),(R u64 Z3266 64),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u121 Z1249 121),Z4142,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1879,Z2476⟩,⟨⟨Z560,Z3591,Z560,Z560⟩,(R Z1422 u84 84),(R u57 Z2074 57),(R Z2641 u123 123)⟩,⟨⟨Z758,Z3861,Z758,Z758⟩,Z1561,Z2236,Z2792⟩,⟨⟨Z1034,Z4071,Z1034,Z1034⟩,Z1722,Z2360,(R u57 Z2916 57)⟩⟩,⟨⟨⟨Z428,Z3327,Z428,Z428⟩,⟨Z1296,Z4163,Z1296,Z1296⟩,(R u6 Z1923 6),(R u57 Z2505 57)⟩,⟨⟨Z592,Z3663,Z592,Z592⟩,Z1471,Z2117,(R u124 Z2684 124)⟩,⟨⟨(R u1 Z795 1),Z4020,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1581,(R u124 Z2265 124),Z2813⟩,⟨⟨(R u70 Z1086 70),Z4089,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1754,Z2380,(R u57 Z2951 57)⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3382,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1344,(R u7 Z1978 7),Z2551⟩,⟨⟨(R u6 Z642 6),Z3735,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1505,(R Z2167 u122 122),Z2745⟩,⟨⟨Z854,(R (R Z4037 u20 20) u84 84),Z854,Z854⟩,Z1627,Z2304,Z2844⟩,⟨⟨(R u71 Z1139 71),Z4106,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1796 u67 67),Z2410,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z3208 u125 125) u128 128),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R (R Z1214 u72 72) u84 84),Z4128,(R (R Z1214 u72 72) u84 84),(R (R Z1214 u72 72) u84 84)⟩,Z1844,Z2434⟩,⟨⟨(R Z522 u67 67),Z3563,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1378,Z2045,Z2607⟩,⟨⟨(R u71 Z717 71),Z3805,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1531,(R Z2219 u123 123),Z2771⟩,⟨⟨(R (R Z945 u67 67) u84 84),Z4058,(R (R Z945 u67 67) u84 84),(R (R Z945 u67 67) u84 84)⟩,Z1687,Z2336,Z2897⟩⟩,⟨⟨⟨(R u65 Z399 65),(R u64 Z3273 64),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u121 Z1257 121),Z4147,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1886,(R Z2484 u128 128)⟩,⟨⟨Z566,Z3602,Z566,Z566⟩,Z1450,(R u57 Z2081 57),(R Z2646 u123 123)⟩,⟨⟨Z771,Z3874,Z771,Z771⟩,Z1565,Z2251,Z2797⟩,⟨⟨Z1041,Z4076,Z1041,Z1041⟩,Z1730,Z2365,(R u57 Z2921 57)⟩⟩,⟨⟨⟨Z440,Z3335,Z440,Z440⟩,Z1301,(R u70 Z1941 70),(R u121 Z2519 121)⟩,⟨⟨Z610,Z3708,Z610,Z610⟩,(R Z1479 u125 125),Z2139,(R Z2696 u84 84)⟩,⟨⟨(R u1 Z811 1),Z4024,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1585,(R u124 Z2269 124),Z2823⟩,⟨⟨(R u70 Z1095 70),Z4093,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1773,Z2385,(R u57 Z2955 57)⟩⟩,⟨⟨⟨Z474,Z3390,Z474,Z474⟩,Z1348,(R u71 Z1994 71),Z2565⟩,⟨⟨(R u70 Z661 70),Z3756,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1511,Z2185,(R Z2751 u125 125)⟩,⟨⟨Z878,(R (R Z4041 u20 20) u84 84),Z878,Z878⟩,(R Z1636 u128 128),Z2311,Z2849⟩,⟨⟨(R u71 Z1148 71),Z4111,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1802,Z2414,(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u64 Z3221 64),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u57 Z1223 57),Z4133,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1849,Z2462⟩,⟨⟨Z527,Z3570,Z527,Z527⟩,Z1404,Z2054,Z2621⟩,⟨⟨(R u71 Z726 71),Z3830,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1538,Z2223,Z2783⟩,⟨⟨Z1004,Z4063,Z1004,Z1004⟩,Z1701,Z2342,(R Z2906 u128 128)⟩⟩,⟨⟨⟨(R u65 Z408 65),(R u64 Z3280 64),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1263,Z4152,Z1263,Z1263⟩,Z1895,Z2488⟩,⟨⟨Z575,Z3627,Z575,Z575⟩,Z1456,(R u121 Z2098 121),Z2653⟩,⟨⟨Z778,Z3881,Z778,Z778⟩,Z1570,(R u124 Z2255 124),Z2803⟩,⟨⟨(R Z1051 u69 69),Z4080,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1741 u66 66),Z2369,(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z453,Z3351,Z453,Z453⟩,Z1312,(R u70 Z1949 70),(R u121 Z2528 121)⟩,⟨⟨Z618,Z3715,Z618,Z618⟩,Z1485,Z2145,Z2727⟩,⟨⟨(R u65 Z828 65),Z4028,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1614,Z2285,Z2835⟩,⟨⟨(R u70 Z1102 70),Z4097,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1778,Z2393,(R u57 Z3012 57)⟩⟩,⟨⟨⟨Z484,Z3417,Z484,Z484⟩,Z1353,(R u71 Z2002 71),Z2571⟩,⟨⟨(R u70 Z670 70),Z3776,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1516,Z2195,Z2755⟩,⟨⟨(R (R Z894 u66 66) u84 84),(R (R Z4046 u20 20) u84 84),(R (R Z894 u66 66) u84 84),(R (R Z894 u66 66) u84 84)⟩,(R u1 Z1647 1),Z2320,Z2855⟩,⟨⟨(R u71 Z1155 71),Z4115,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1824,Z2419,(R u57 Z3117 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3158,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1186 u8 8) u20 20),Z4121,(R (R Z1186 u8 8) u20 20),(R (R Z1186 u8 8) u20 20)⟩,Z1831,Z2425⟩,⟨⟨Z507,Z3467,Z507,Z507⟩,(R Z1370 u123 123),Z2028,Z2586⟩,⟨⟨(R u70 Z679 70),Z3784,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1522,Z2203,Z2762⟩,⟨⟨Z913,Z4051,Z913,Z913⟩,(R u65 Z1675 65),(R Z2328 u125 125),Z2862⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u57 Z1234 57),Z4139,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1866,Z2470⟩,⟨⟨Z556,Z3578,Z556,Z556⟩,(R u124 Z1414 124),(R u57 Z2067 57),Z2630⟩,⟨⟨Z735,Z3840,Z735,Z735⟩,Z1549,Z2230,Z2788⟩,⟨⟨(R Z1027 u5 5),Z4068,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1716 u2 2),Z2357,(R Z2911 u128 128)⟩⟩,⟨⟨⟨Z421,Z3320,Z421,Z421⟩,⟨Z1292,Z4158,Z1292,Z1292⟩,Z1905,(R u57 Z2499 57)⟩,⟨⟨Z584,Z3653,Z584,Z584⟩,Z1465,(R u121 Z2107 121),(R u124 Z2678 124)⟩,⟨⟨(R Z789 u72 72),Z4017,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1576,Z2262,Z2808⟩,⟨⟨(R u6 Z1065 6),Z4085,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1746,Z2377,(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z463,Z3376,Z463,Z463⟩,(R Z1321 u122 122),(R u7 Z1973 7),Z2541⟩,⟨⟨(R Z628 u69 69),Z3722,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1494,Z2161,Z2738⟩,⟨⟨(R u65 Z837 65),(R (R Z4034 u20 20) u84 84),(R u65 Z837 65),(R u65 Z837 65)⟩,Z1621,Z2299,Z2840⟩,⟨⟨(R u7 Z1124 7),Z4103,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1789,Z2399,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20),(R (R (R Z3205 u122 122) u125 125) u128 128),(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20),(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20)⟩,⟨Z1204,Z4125,Z1204,Z1204⟩,Z1839,Z2431⟩,⟨⟨Z516,Z3524,Z516,Z516⟩,(R Z1374 u123 123),Z2040,(R Z2592 u122 122)⟩,⟨⟨(R u7 Z704 7),Z3791,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1528,Z2211,Z2767⟩,⟨⟨Z937,Z4055,Z937,Z937⟩,(R u65 Z1682 65),Z2333,Z2889⟩⟩,⟨⟨⟨(R u1 Z382 1),(R u64 Z3267 64),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u121 Z1251 121),Z4143,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1880,Z2479⟩,⟨⟨Z561,Z3593,Z561,Z561⟩,Z1428,(R u57 Z2076 57),(R Z2642 u123 123)⟩,⟨⟨Z766,Z3866,Z766,Z766⟩,Z1562,Z2238,Z2793⟩,⟨⟨Z1035,Z4072,Z1035,Z1035⟩,Z1724,Z2361,(R u57 Z2917 57)⟩⟩,⟨⟨⟨Z431,Z3328,Z431,Z431⟩,⟨Z1297,Z4164,Z1297,Z1297⟩,(R u70 Z1935 70),(R u57 Z2506 57)⟩,⟨⟨Z596,Z3668,Z596,Z596⟩,(R Z1476 u125 125),Z2118,Z2685⟩,⟨⟨(R u1 Z798 1),Z4021,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1582,(R u124 Z2266 124),Z2817⟩,⟨⟨(R u70 Z1089 70),Z4090,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1760,Z2381,(R u57 Z2952 57)⟩⟩,⟨⟨⟨(R Z471 u66 66),Z3384,(R Z471 u66 66),(R Z471 u66 66)⟩,Z1345,(R u71 Z1988 71),Z2562⟩,⟨⟨(R u6 Z650 6),Z3737,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1508,(R Z2168 u122 122),(R Z2747 u125 125)⟩,⟨⟨Z863,(R (R Z4038 u20 20) u84 84),Z863,Z863⟩,Z1630,Z2306,Z2845⟩,⟨⟨(R u71 Z1142 71),Z4107,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1797 u67 67),Z2411,(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),(R (R Z3209 u122 122) u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R (R Z1215 u72 72) u84 84),Z4130,(R (R Z1215 u72 72) u84 84),(R (R Z1215 u72 72) u84 84)⟩,Z1846,Z2435⟩,⟨⟨(R Z524 u67 67),Z3564,(R Z524 u67 67),(R Z524 u67 67)⟩,Z1381,Z2048,Z2615⟩,⟨⟨(R u71 Z720 71),Z3806,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1533,(R Z2220 u123 123),Z2780⟩,⟨⟨(R (R Z947 u67 67) u84 84),Z4059,(R (R Z947 u67 67) u84 84),(R (R Z947 u67 67) u84 84)⟩,Z1693,Z2337,Z2898⟩⟩,⟨⟨⟨(R u65 Z402 65),(R u64 Z3274 64),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u121 Z1258 121),Z4148,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1889,(R Z2485 u128 128)⟩,⟨⟨Z569,Z3613,Z569,Z569⟩,Z1451,(R u57 Z2083 57),Z2647⟩,⟨⟨Z772,Z3875,Z772,Z772⟩,Z1566,(R u124 Z2252 124),Z2800⟩,⟨⟨Z1043,Z4077,Z1043,Z1043⟩,Z1731,Z2366,(R u57 Z2922 57)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3337,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1306,(R u70 Z1944 70),(R u121 Z2522 121)⟩,⟨⟨Z612,Z3710,Z612,Z612⟩,(R Z1480 u125 125),Z2140,Z2700⟩,⟨⟨(R u65 Z821 65),Z4025,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1586,Z2271,Z2824⟩,⟨⟨(R u70 Z1097 70),Z4094,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1774,Z2387,(R u57 Z2956 57)⟩⟩,⟨⟨⟨Z477,Z3408,Z477,Z477⟩,Z1349,(R u71 Z1997 71),Z2567⟩,⟨⟨(R u70 Z664 70),Z3763,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1512,Z2191,(R Z2752 u125 125)⟩,⟨⟨Z880,(R (R Z4042 u20 20) u84 84),Z880,Z880⟩,(R Z1637 u128 128),Z2313,Z2850⟩,⟨⟨(R u71 Z1150 71),Z4112,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1803,Z2415,(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3237,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u57 Z1225 57),Z4134,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1850,Z2463⟩,⟨⟨Z529,Z3572,Z529,Z529⟩,(R u124 Z1405 124),(R Z2059 u72 72),Z2623⟩,⟨⟨(R u71 Z727 71),Z3833,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1540,Z2224,Z2784⟩,⟨⟨Z1013,Z4064,Z1013,Z1013⟩,Z1704,Z2346,(R Z2907 u128 128)⟩⟩,⟨⟨⟨(R u65 Z409 65),(R u64 Z3284 64),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1269,Z4153,Z1269,Z1269⟩,(R Z1900 u69 69),(R u57 Z2490 57)⟩,⟨⟨Z577,Z3629,Z577,Z577⟩,Z1457,(R u121 Z2100 121),Z2659⟩,⟨⟨Z781,Z3882,Z781,Z781⟩,Z1571,(R u124 Z2257 124),Z2804⟩,⟨⟨(R Z1053 u69 69),Z4081,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1742 u66 66),Z2371,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z454,Z3353,Z454,Z454⟩,(R Z1317 u122 122),(R u70 Z1950 70),(R u121 Z2529 121)⟩,⟨⟨Z619,Z3716,Z619,Z619⟩,Z1486,Z2150,Z2729⟩,⟨⟨(R u65 Z830 65),Z4030,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1615,Z2287,Z2836⟩,⟨⟨(R u70 Z1103 70),Z4098,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1780,Z2394,(R u57 Z3013 57)⟩⟩,⟨⟨⟨Z490,Z3432,Z490,Z490⟩,Z1354,(R u71 Z2003 71),Z2573⟩,⟨⟨(R u70 Z673 70),Z3778,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1517,Z2196,Z2757⟩,⟨⟨(R (R Z895 u66 66) u84 84),(R (R Z4047 u20 20) u84 84),(R (R Z895 u66 66) u84 84),(R (R Z895 u66 66) u84 84)⟩,(R u1 Z1655 1),(R Z2323 u125 125),Z2856⟩,⟨⟨(R u71 Z1156 71),Z4116,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1826,Z2420,(R u57 Z3118 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),(R u64 Z3172 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1191,Z4122,Z1191,Z1191⟩,Z1833,Z2427⟩,⟨⟨Z510,Z3488,Z510,Z510⟩,(R Z1371 u123 123),(R Z2035 u8 8),(R Z2588 u122 122)⟩,⟨⟨Z682,Z3786,Z682,Z682⟩,Z1523,Z2205,Z2764⟩,⟨⟨Z916,Z4052,Z916,Z916⟩,(R u65 Z1676 65),Z2329,Z2882⟩⟩,⟨⟨⟨Z368,(R (R Z3262 u123 123) u128 128),Z368,Z368⟩,⟨(R u57 Z1235 57),Z4140,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1869,Z2472⟩,⟨⟨Z557,Z3579,Z557,Z557⟩,(R u124 Z1417 124),(R u57 Z2070 57),Z2632⟩,⟨⟨Z739,Z3841,Z739,Z739⟩,Z1550,Z2232,Z2790⟩,⟨⟨Z1031,Z4069,Z1031,Z1031⟩,Z1720,Z2358,(R u57 Z2914 57)⟩⟩,⟨⟨⟨Z424,Z3321,Z424,Z424⟩,⟨Z1293,Z4160,Z1293,Z1293⟩,(R u6 Z1912 6),(R u57 Z2502 57)⟩,⟨⟨Z586,Z3656,Z586,Z586⟩,Z1466,(R u121 Z2109 121),Z2679⟩,⟨⟨(R Z790 u72 72),Z4018,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1578,(R u124 Z2263 124),Z2810⟩,⟨⟨(R u6 Z1069 6),Z4086,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1749,Z2378,(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z466,Z3378,Z466,Z466⟩,Z1322,(R u7 Z1974 7),Z2547⟩,⟨⟨(R Z631 u69 69),Z3724,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1496,(R Z2164 u122 122),Z2739⟩,⟨⟨Z840,(R (R Z4035 u20 20) u84 84),Z840,Z840⟩,Z1624,Z2302,Z2841⟩,⟨⟨(R u7 Z1127 7),Z4104,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1794 u67 67),Z2401,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84)⟩,⟨(R (R Z1210 u72 72) u84 84),Z4126,(R (R Z1210 u72 72) u84 84),(R (R Z1210 u72 72) u84 84)⟩,Z1841,Z2432⟩,⟨⟨Z519,Z3546,Z519,Z519⟩,Z1375,Z2042,(R Z2593 u122 122)⟩,⟨⟨Z709,Z3801,Z709,Z709⟩,Z1529,Z2214,Z2768⟩,⟨⟨Z939,Z4056,Z939,Z939⟩,(R u65 Z1684 65),Z2334,Z2891⟩⟩,⟨⟨⟨Z391,(R u64 Z3268 64),Z391,Z391⟩,⟨(R u121 Z1252 121),Z4145,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1883,(R Z2482 u128 128)⟩,⟨⟨Z563,Z3595,Z563,Z563⟩,Z1434,(R u57 Z2078 57),(R Z2644 u123 123)⟩,⟨⟨Z768,Z3868,Z768,Z768⟩,Z1563,Z2241,Z2794⟩,⟨⟨Z1037,Z4073,Z1037,Z1037⟩,Z1725,Z2362,(R u57 Z2918 57)⟩⟩,⟨⟨⟨Z434,Z3331,Z434,Z434⟩,⟨Z1298,Z4167,Z1298,Z1298⟩,(R u70 Z1938 70),Z2511⟩,⟨⟨Z599,Z3696,Z599,Z599⟩,(R Z1477 u125 125),Z2121,(R u124 Z2687 124)⟩,⟨⟨(R u1 Z806 1),Z4022,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1583,Z2267,Z2818⟩,⟨⟨(R u70 Z1091 70),Z4091,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1763,Z2382,(R u57 Z2953 57)⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3385,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1346,(R u71 Z1991 71),Z2563⟩,⟨⟨(R u6 Z651 6),Z3739,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1509,(R Z2169 u122 122),(R Z2748 u125 125)⟩,⟨⟨(R (R Z868 u2 2) u20 20),(R (R Z4039 u20 20) u84 84),(R (R Z868 u2 2) u20 20),(R (R Z868 u2 2) u20 20)⟩,Z1634,Z2307,Z2846⟩,⟨⟨(R u71 Z1144 71),Z4108,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1798 u67 67),Z2412,(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3211,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1216,Z4131,Z1216,Z1216⟩,Z1847,(R u64 Z2438 64)⟩,⟨⟨(R Z525 u67 67),Z3568,(R Z525 u67 67),(R Z525 u67 67)⟩,Z1387,Z2049,Z2616⟩,⟨⟨(R u71 Z721 71),Z3823,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1534,(R Z2221 u123 123),Z2781⟩,⟨⟨(R (R Z948 u67 67) u84 84),Z4061,(R (R Z948 u67 67) u84 84),(R (R Z948 u67 67) u84 84)⟩,Z1695,Z2340,Z2901⟩⟩,⟨⟨⟨(R u65 Z403 65),(R u64 Z3278 64),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u121 Z1260 121),Z4149,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1890,(R Z2486 u128 128)⟩,⟨⟨Z570,Z3615,Z570,Z570⟩,Z1453,(R u121 Z2093 121),Z2648⟩,⟨⟨Z775,Z3876,Z775,Z775⟩,Z1567,Z2253,Z2801⟩,⟨⟨Z1045,Z4078,Z1045,Z1045⟩,Z1733,Z2367,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3339,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1307,(R u70 Z1946 70),(R u121 Z2523 121)⟩,⟨⟨Z613,Z3712,Z613,Z613⟩,Z1481,Z2141,Z2721⟩,⟨⟨(R u65 Z824 65),Z4026,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1587,Z2276,Z2833⟩,⟨⟨(R u70 Z1099 70),Z4095,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1775,Z2388,(R u57 Z3010 57)⟩⟩,⟨⟨⟨Z478,Z3410,Z478,Z478⟩,Z1350,(R u71 Z1999 71),Z2568⟩,⟨⟨(R u70 Z667 70),Z3774,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1513,Z2193,Z2753⟩,⟨⟨Z889,(R (R Z4043 u20 20) u84 84),Z889,Z889⟩,(R Z1638 u128 128),Z2315,Z2853⟩,⟨⟨(R u71 Z1152 71),Z4113,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1820,Z2416,(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨⟨(R u71 Z311 71),Z3257,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u57 Z1226 57),Z4135,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1851,Z2465⟩,⟨⟨Z550,Z3574,Z550,Z550⟩,(R u124 Z1408 124),(R Z2060 u72 72),Z2624⟩,⟨⟨(R u71 Z729 71),Z3835,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1541,Z2225,Z2785⟩,⟨⟨Z1019,Z4065,Z1019,Z1019⟩,Z1705,Z2348,Z2908⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3317,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1274,Z4154,Z1274,Z1274⟩,(R Z1901 u69 69),(R u57 Z2493 57)⟩,⟨⟨Z578,Z3641,Z578,Z578⟩,Z1459,(R u121 Z2102 121),Z2674⟩,⟨⟨Z784,Z3883,Z784,Z784⟩,Z1572,(R u124 Z2259 124),Z2805⟩,⟨⟨(R Z1054 u69 69),Z4082,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1743 u66 66),Z2372,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z457,Z3372,Z457,Z457⟩,(R Z1318 u122 122),(R u70 Z1951 70),(R u121 Z2531 121)⟩,⟨⟨Z622,Z3718,Z622,Z622⟩,Z1487,Z2154,Z2730⟩,⟨⟨(R u65 Z832 65),Z4031,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1616,Z2289,Z2837⟩,⟨⟨Z1105,Z4100,Z1105,Z1105⟩,Z1783,Z2395,(R u57 Z3014 57)⟩⟩,⟨⟨⟨Z493,Z3433,Z493,Z493⟩,Z1356,(R u71 Z2004 71),Z2579⟩,⟨⟨(R u70 Z674 70),Z3780,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1518,Z2197,Z2758⟩,⟨⟨(R (R Z897 u66 66) u84 84),Z4048,(R (R Z897 u66 66) u84 84),(R (R Z897 u66 66) u84 84)⟩,Z1661,(R Z2325 u125 125),Z2857⟩,⟨⟨Z1158,Z4117,Z1158,Z1158⟩,Z1827,Z2421,(R u57 Z3122 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1835067 ok1835067)
