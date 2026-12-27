import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2223197 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136904835915977) (lf 155653) (lf 155653)) (node (lf 55528088969251) (lf 3260715) (lf 55528088969251) (lf 55528088969251)) (node (lf 105015911276715) (lf 100066832859176) (lf 105015911276715) (lf 105015911276715)) (lf 62128917192777)) (node (node (lf 1302673) (lf 61030076833839) (lf 1302673) (lf 1302673)) (node (lf 8560118005452542083208) (lf 3490139) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 106115691372703) (lf 117661166649416) (lf 106115691372703) (lf 106115691372703)) (lf 53332287348809)) (node (node (lf 118209782210711) (lf 827445) (lf 118209782210711) (lf 118209782210711)) (node (lf 62125695688745) (lf 1106053) (lf 62125695688745) (lf 62125695688745)) (lf 11953940561512599404548) (lf 139103053766861)) (node (node (lf 14832345243) (lf 3416479) (lf 14832345243) (lf 14832345243)) (node (lf 105015642841255) (lf 1106020) (lf 105015642841255) (lf 105015642841255)) (lf 129206509478091) (lf 123710025179345))) (node (node (node (lf 73733) (lf 1630363545428901930) (lf 73733) (lf 73733)) (node (lf 30239724216359) (lf 3178809) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738221977629) (lf 105565196386356) (lf 35738221977629) (lf 35738221977629)) (lf 8855446076609906933904)) (node (node (lf 1319057) (lf 131407411994831) (lf 1319057) (lf 1319057)) (node (lf 129205167038635) (lf 3408231) (lf 129205167038635) (lf 129205167038635)) (node (lf 9371806279240076607646) (lf 136353804124246) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 123709622509721)) (node (node (lf 84628054252200188107210760) (lf 16980345020) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 132504104607917) (lf 12885991488) (lf 132504104607917) (lf 132504104607917)) (lf 98531217821735768159698950) (lf 69825498701911)) (node (node (lf 6375858207) (lf 3244303) (lf 6375858207) (lf 6375858207)) (node (lf 31339772715033) (lf 11275477032) (lf 31339772715033) (lf 31339772715033)) (lf 5436448837) (lf 1053968771877191842))) (node (node (node (lf 1630343) (lf 62129722712141) (lf 1630343) (lf 1630343)) (node (lf 127005338427555) (lf 3178821) (lf 127005338427555) (lf 127005338427555)) (node (lf 139101174472877) (lf 119858981978166) (lf 139101174472877) (lf 139101174472877)) (lf 14161584277)) (node (node (lf 7748434236364146507923) (lf 70926084202545) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11611234469) (lf 3441009) (lf 11611234469) (lf 11611234469)) (node (lf 106115691421873) (lf 138553498501216) (lf 106115691421873) (lf 106115691421873)) (lf 52233044189259)) (node (node (lf 50031738724379) (lf 17114710206) (lf 50031738724379) (lf 50031738724379)) (node (lf 1482805) (lf 16107217008) (lf 1482805) (lf 1482805)) (lf 1646665) (lf 140202833862871)) (node (node (lf 53330676293663) (lf 3473689) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115288719529) (lf 15033573472) (lf 106115288719529) (lf 106115288719529)) (lf 15906611405) (lf 131407277777063))) (node (node (node (lf 9887797121271134814212) (lf 1135039063399415980) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 89464347826474012186542088) (lf 3457357) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 35738356211743) (lf 128655343566906) (lf 35738356211743) (lf 35738356211743)) (lf 12617996333166656798742)) (node (node (lf 47830433718291) (lf 132506789224625) (lf 47830433718291) (lf 47830433718291)) (node (lf 4228243495) (lf 3391869) (lf 4228243495) (lf 4228243495)) (node (lf 5033746499) (lf 139653681234026) (lf 5033746499) (lf 5033746499)) (lf 999920078253801626)) (node (node (lf 981886983952629915) (lf 70926889525313) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 828761849185206420) (lf 12080701492) (lf 828761849185206420) (lf 828761849185206420)) (lf 128107668971721) (lf 9371950412022486253726)) (node (node (lf 1335331) (lf 3359011) (lf 1335331) (lf 1335331)) (node (lf 9150449853405433594024) (lf 98966247473176) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 14966989007) (lf 66527500755017)))) (node (node (node (node (lf 9518817198302440767492) (lf 136905372803241) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88253503491431971867082756) (lf 3260721) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 855787295844221098) (lf 117659019165736) (lf 855787295844221098) (lf 855787295844221098)) (lf 114912858317001)) (node (node (lf 1433735) (lf 69826438291503) (lf 1433735) (lf 1433735)) (node (lf 32438613270563) (lf 3408225) (lf 32438613270563) (lf 32438613270563)) (node (lf 105015911309487) (lf 126457259802696) (lf 105015911309487) (lf 105015911309487)) (lf 48934106505241)) (node (node (lf 7896026205551489900678) (lf 16712007896) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 62126769446957) (lf 1187973) (lf 62126769446957) (lf 62126769446957)) (lf 918844288368394372) (lf 15101304989)) (node (node (lf 12684861589) (lf 3547567) (lf 12684861589) (lf 12684861589)) (node (lf 855785096552530086) (lf 15704580202) (lf 855785096552530086) (lf 855785096552530086)) (lf 120410416439491) (lf 123709622460577))) (node (node (node (lf 1122437) (lf 130307900334251) (lf 1122437) (lf 1122437)) (node (lf 56628003266595) (lf 3506491) (lf 56628003266595) (lf 56628003266595)) (node (lf 106115557187765) (lf 123157382692916) (lf 106115557187765) (lf 106115557187765)) (lf 1728707)) (node (node (lf 1543675923) (lf 140203773452495) (lf 1543675923) (lf 1543675923)) (node (lf 837765199746654370) (lf 3539303) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 35738356162593) (lf 14630551642) (lf 35738356162593) (lf 35738356162593)) (lf 15101272265)) (node (node (lf 119309428007063) (lf 70927023726687) (lf 119309428007063) (lf 119309428007063)) (node (lf 8855301943827497320592) (lf 14362386518) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 118211393167559) (lf 52232909938767)) (node (node (lf 12819112095) (lf 3424531) (lf 12819112095) (lf 12819112095)) (node (lf 35737953542169) (lf 12215001142) (lf 35737953542169) (lf 35737953542169)) (lf 7315497029) (lf 13134568226422339960868))) (node (node (node (lf 79791760533807327459983364) (lf 68727060930661) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486285992611741450374) (lf 3211591) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7084401006900703232156) (lf 128655075131446) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 14832672917)) (node (node (lf 10182836931263069331460) (lf 111225898279995991999184976) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12685025453) (lf 3539313) (lf 12685025453) (lf 12685025453)) (node (lf 106115691323553) (lf 16107044964) (lf 106115691323553) (lf 106115691323553)) (lf 1558297154291458122)) (node (node (lf 10404224882845128286226) (lf 70927023841393) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103916265447603) (lf 16912523388) (lf 103916265447603) (lf 103916265447603)) (lf 99135754527527676485877768) (lf 122610245099727)) (node (node (lf 53330676293657) (lf 3195163) (lf 53330676293657) (lf 53330676293657)) (node (lf 136901614297241) (lf 15436226662) (lf 136901614297241) (lf 136901614297241)) (lf 5436465223) (lf 1071984270166999206))) (node (node (node (lf 1286277) (lf 1957999) (lf 1286277) (lf 1286277)) (node (lf 101716168335525) (lf 3211601) (lf 101716168335525) (lf 101716168335525)) (node (lf 34638576148527) (lf 139650460008506) (lf 34638576148527) (lf 34638576148527)) (lf 119311441748119)) (node (node (lf 47830836371475) (lf 1085498367919390896) (lf 47830836371475) (lf 47830836371475)) (node (lf 11879702695) (lf 3506557) (lf 11879702695) (lf 11879702695)) (node (lf 14161584323) (lf 138555109113976) (lf 14161584323) (lf 14161584323)) (lf 53332555817037)) (node (node (lf 2214830107) (lf 70926620958785) (lf 2214830107) (lf 2214830107)) (node (lf 34638441930775) (lf 12483354682) (lf 34638441930775) (lf 34638441930775)) (lf 8560262138234951729288) (lf 53332690051105)) (node (node (lf 11208532131) (lf 3211559) (lf 11208532131) (lf 11208532131)) (node (lf 34638710399003) (lf 109961363914776) (lf 34638710399003) (lf 34638710399003)) (lf 16040714443) (lf 62129454227529)))) (node (node (node (node (lf 1204359) (lf 1117024664621465768) (lf 1204359) (lf 1204359)) (node (lf 99517413531813) (lf 3424565) (lf 99517413531813) (lf 99517413531813)) (node (lf 855786745484361882) (lf 126455112319016) (lf 855786745484361882) (lf 855786745484361882)) (lf 132506252353743)) (node (node (lf 1695919) (lf 132507192090831) (lf 1695919) (lf 1695919)) (node (lf 10994520702001000833058) (lf 3514795) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 140200551866527) (lf 138551887888456) (lf 140200551866527) (lf 140200551866527)) (lf 66526963769369)) (node (node (lf 48930482233367) (lf 136904768684216) (lf 48930482233367) (lf 48930482233367)) (node (lf 91882494649641645491191824) (lf 11275378728) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 47834058006599) (lf 16980353181)) (node (node (lf 1302559) (lf 3178765) (lf 1302559) (lf 1302559)) (node (lf 855784546461073558) (lf 16644104312) (lf 855784546461073558) (lf 855784546461073558)) (lf 981897982156300482) (lf 1013431976714698912))) (node (node (node (lf 1105927) (lf 1071986469458690250) (lf 1105927) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 3375425) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 103916399665325) (lf 131953475846196) (lf 103916399665325) (lf 103916399665325)) (lf 14430134419)) (node (node (lf 10403094675) (lf 8855513644349823500462) (lf 10403094675) (lf 10403094675)) (node (lf 1053944579064422562) (lf 3457387) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 35737953509409) (lf 136354072559706) (lf 35737953509409) (lf 35737953509409)) (lf 14564270233)) (node (node (lf 6789122479188201341064) (lf 1720445434923434078) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12148170915) (lf 15033475168) (lf 12148170915) (lf 12148170915)) (lf 127007486173379) (lf 69825364451359)) (node (node (lf 14966579355) (lf 3277077) (lf 14966579355) (lf 14966579355)) (node (lf 66524816023593) (lf 12886089792) (lf 66524816023593) (lf 66524816023593)) (lf 13758980293) (lf 1612349146718330918))) (node (node (node (lf 7379382255801213173892) (lf 139104396091627) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26940786663461) (lf 3408201) (lf 26940786663461) (lf 26940786663461)) (node (lf 9298010295745849426076) (lf 139650191573046) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 120960373522580)) (node (node (lf 12147925139) (lf 111225898279995991730552880) (lf 12147925139) (lf 12147925139)) (node (lf 15906349229) (lf 3424633) (lf 15906349229) (lf 15906349229)) (node (lf 869299194305118384) (lf 128658296356966) (lf 869299194305118384) (lf 869299194305118384)) (lf 122610379350219)) (node (node (lf 102814874558611) (lf 70927023808609) (lf 102814874558611) (lf 102814874558611)) (node (lf 103915996995733) (lf 1187847) (lf 103915996995733) (lf 103915996995733)) (lf 119311039013063) (lf 140202699612319)) (node (node (lf 106113677910169) (lf 3359007) (lf 106113677910169) (lf 106113677910169)) (node (lf 101716973658265) (lf 16107315312) (lf 101716973658265) (lf 101716973658265)) (lf 6375989323) (lf 1908841))) (node (node (node (lf 1679517) (lf 62129856929839) (lf 1679517) (lf 1679517)) (node (lf 128104984289447) (lf 3424599) (lf 128104984289447) (lf 128104984289447)) (node (lf 69823216705567) (lf 123158187999296) (lf 69823216705567) (lf 69823216705567)) (lf 122609976631447)) (node (node (lf 84023517546408279781031942) (lf 1859763) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819226795) (lf 3408255) (lf 12819226795) (lf 12819226795)) (lf 15235342531) (lf 68725987057693)) (node (node (lf 6241394717) (lf 3195139) (lf 6241394717) (lf 6241394717)) (node (lf 1396146674501730326) (lf 13422878792) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 58829979623499) (lf 70925010313249)) (node (node (lf 11476983971) (lf 3375401) (lf 11476983971) (lf 11476983971)) (node (lf 1414164371881811994) (lf 10201366552) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 8781650092566125297862) (lf 57731139051561)))) (node (node (node (node (lf 1597587) (lf 59930564976683) (lf 1597587) (lf 1597587)) (node (lf 810742502202318980) (lf 3424567) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 35738222026781) (lf 138549740404776) (lf 35738222026781) (lf 35738222026781)) (lf 132506252353737)) (node (node (lf 270353) (lf 132507192058031) (lf 270353) (lf 270353)) (node (lf 102816082665643) (lf 3424613) (lf 102816082665643) (lf 102816082665643)) (node (lf 9371810785588751548590) (lf 14362116182) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 16711885015)) (node (node (lf 84626873552489231146975240) (lf 14020102025498287898684) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 132503030849705) (lf 12214902838) (lf 132503030849705) (lf 132503030849705)) (lf 56630687883331) (lf 53332690034767)) (node (node (lf 6375612447) (lf 3293453) (lf 6375612447) (lf 6375612447)) (node (lf 31339772813337) (lf 17046757502) (lf 31339772813337) (lf 31339772813337)) (lf 5436448843) (lf 15504007363))) (node (node (node (lf 581639) (lf 1071985919098699946) (lf 581639) (lf 581639)) (node (lf 100617059377319) (lf 3506497) (lf 100617059377319) (lf 100617059377319)) (node (lf 139100906021021) (lf 102266795671606) (lf 139100906021021) (lf 139100906021021)) (lf 14564352197)) (node (node (lf 12013723795) (lf 1974385) (lf 12013723795) (lf 12013723795)) (node (lf 7315267629) (lf 3285391) (lf 7315267629) (lf 7315267629)) (node (lf 96718788228421268288241696) (lf 126458870415456) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 136904298930329)) (node (node (lf 7969822190145161576584) (lf 14093889002892771967038) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12282388627) (lf 15436128358) (lf 12282388627) (lf 12282388627)) (lf 8486430125394151096454) (lf 123710025195727)) (node (node (lf 8191210140627843104918) (lf 3277079) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115288719541) (lf 14362484822) (lf 106115288719541) (lf 106115288719541)) (lf 14832771277) (lf 131407277777123))) (node (node (node (lf 630801) (lf 139104127639725) (lf 630801) (lf 630801)) (node (lf 57727649128457) (lf 3539273) (lf 57727649128457) (lf 57727649128457)) (node (lf 35738356244527) (lf 119859250413626) (lf 35738356244527) (lf 35738356244527)) (lf 1540282755513507910)) (node (node (lf 12147990677) (lf 132507192107185) (lf 12147990677) (lf 12147990677)) (node (lf 3288719399) (lf 3539321) (lf 3288719399) (lf 3288719399)) (node (lf 869298094524989600) (lf 139653412798566) (lf 869298094524989600) (lf 869298094524989600)) (lf 122610245066955)) (node (node (lf 120409073901723) (lf 70927023611969) (lf 120409073901723) (lf 120409073901723)) (node (lf 101716973625493) (lf 10201653272) (lf 101716973625493) (lf 101716973625493)) (lf 119311039013061) (lf 8265145767599913156766)) (node (node (lf 7084274890716363292816) (lf 3522847) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 136902151184553) (lf 16912621692) (lf 136902151184553) (lf 136902151184553)) (lf 7449862223) (lf 57731273498665))) (node (node (node (lf 385041) (lf 69826572574799) (lf 385041) (lf 385041)) (node (lf 128105521225897) (lf 3359067) (lf 128105521225897) (lf 128105521225897)) (node (lf 106115691405487) (lf 131954281152576) (lf 106115691405487) (lf 106115691405487)) (lf 972895731106496662)) (node (node (lf 118208171548823) (lf 991333) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040583343) (lf 3539327) (lf 16040583343) (lf 16040583343)) (lf 1613893) (lf 139103322218715)) (node (node (lf 85837127663781805736280084) (lf 3260675) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 101717107957927) (lf 14630838362) (lf 101717107957927) (lf 101717107957927)) (lf 12175256455500821782594) (lf 106390194929471084095471648)) (node (node (lf 15235113123) (lf 3506473) (lf 15235113123) (lf 15235113123)) (node (lf 105016045559963) (lf 136349643374616) (lf 105016045559963) (lf 105016045559963)) (lf 62128917192783) (lf 66527500509225))))) (node (node (node (node (node (lf 286725) (lf 136904835915945) (lf 286725) (lf 286725)) (node (lf 29140078370853) (lf 3457325) (lf 29140078370853) (lf 29140078370853)) (node (lf 105015911276699) (lf 102265856147496) (lf 105015911276699) (lf 105015911276699)) (lf 101553310987325458780586000)) (node (node (lf 1433745) (lf 69826438324303) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034123400) (lf 3178845) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 140200686117047) (lf 119860189937736) (lf 140200686117047) (lf 140200686117047)) (lf 66526963769431)) (node (node (lf 6715326495144419672198) (lf 2039929) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 62126769446959) (lf 139269) (lf 62126769446959) (lf 62126769446959)) (lf 13490495683) (lf 139103053766813)) (node (node (lf 10805813397) (lf 3449251) (lf 10805813397) (lf 10805813397)) (node (lf 105015642841239) (lf 15435874311) (lf 105015642841239) (lf 105015642841239)) (lf 120410282221763) (lf 123710025179297))) (node (node (node (lf 172037) (lf 131407546245347) (lf 172037) (lf 172037)) (node (lf 56628003282983) (lf 3359035) (lf 56628003282983) (lf 56628003282983)) (node (lf 68723839311925) (lf 109963242962996) (lf 68723839311925) (lf 68723839311925)) (lf 8855446076609772716176)) (node (node (lf 1450129) (lf 131407411994799) (lf 1450129) (lf 1450129)) (node (lf 102816082649251) (lf 3424615) (lf 102816082649251) (lf 102816082649251)) (node (lf 1581121) (lf 138552827412566) (lf 1581121) (lf 1581121)) (lf 136903762043081)) (node (node (lf 84628054252200188107194376) (lf 139104060407996) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 132504104607913) (lf 13422362629) (lf 132504104607913) (lf 132504104607913)) (lf 113812943986883) (lf 53332690001951)) (node (node (lf 86441664369572614550798358) (lf 3260687) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 66524279136297) (lf 12080021521) (lf 66524279136297) (lf 66524279136297)) (lf 6241787981) (lf 7315693605))) (node (node (node (lf 1122313) (lf 62129722712109) (lf 1122313) (lf 1122313)) (node (lf 127005875298467) (lf 3227973) (lf 127005875298467) (lf 127005875298467)) (node (lf 139101174472861) (lf 123157516910646) (lf 139101174472861) (lf 139101174472861)) (lf 14832836805)) (node (node (lf 1220629) (lf 70926084186161) (lf 1220629) (lf 1220629)) (node (lf 12684992683) (lf 3457393) (lf 12684992683) (lf 12684992683)) (node (lf 106115691421857) (lf 139653010145376) (lf 106115691421857) (lf 106115691421857)) (lf 52233044189211)) (node (node (lf 50029859659795) (lf 17114579134) (lf 50029859659795) (lf 50029859659795)) (node (lf 33538661720085) (lf 16643981317) (lf 33538661720085) (lf 33538661720085)) (lf 44535120453701) (lf 123710025162911)) (node (node (lf 35736342732825) (lf 3490073) (lf 35736342732825) (lf 35736342732825)) (node (lf 136902151184567) (lf 819217) (lf 136902151184567) (lf 136902151184567)) (lf 8707854109071898132676) (lf 128108608413863))) (node (node (node (lf 1286289) (lf 1080994218401956012) (lf 1286289) (lf 1286289)) (node (lf 89464347826477860678582280) (lf 3408207) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 69823350956087) (lf 131953878499386) (lf 69823350956087) (lf 69823350956087)) (lf 1540282755446259734)) (node (node (lf 30238650343447) (lf 1085498367919587536) (lf 30238650343447) (lf 30238650343447)) (node (lf 7449468967) (lf 3416479) (lf 7449468967) (lf 7449468967)) (node (lf 1450199766641705027) (lf 136355548954736) (lf 1450199766641705027) (lf 1450199766641705027)) (lf 990912328639266970)) (node (node (lf 981886983818403986) (lf 70926889394241) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 846776247694688404) (lf 12214255623) (lf 846776247694688404) (lf 846776247694688404)) (lf 8560262142083443769540) (lf 1843297)) (node (node (lf 2617548835) (lf 3457315) (lf 2617548835) (lf 2617548835)) (node (lf 9150449853405433495704) (lf 100065759117336) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 16040730831) (lf 66527500754985)))) (node (node (node (node (lf 1204357) (lf 132506789159081) (lf 1204357) (lf 1204357)) (node (lf 95119098552483) (lf 3309873) (lf 95119098552483) (lf 95119098552483)) (node (lf 855787295844221082) (lf 119858042454056) (lf 855787295844221082) (lf 855787295844221082)) (lf 132505178595533)) (node (node (lf 1695879) (lf 110621361574202983892762670) (lf 1695879) (lf 1695879)) (node (lf 58827831877675) (lf 3440993) (lf 58827831877675) (lf 58827831877675)) (node (lf 105015911309471) (lf 128656283091016) (lf 105015911309471) (lf 105015911309471)) (lf 66526426882073)) (node (node (lf 7896026205551422750854) (lf 16712007864) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 62126769446953) (lf 10200743941) (lf 62126769446953) (lf 62126769446953)) (lf 1630279) (lf 139103322218701)) (node (node (lf 14832345237) (lf 3383707) (lf 14832345237) (lf 14832345237)) (node (lf 855785096552530070) (lf 16107044871) (lf 855785096552530070) (lf 855785096552530070)) (lf 129206509461699) (lf 1013431976714764496))) (node (node (node (lf 1220741) (lf 131407411962059) (lf 1220741) (lf 1220741)) (node (lf 56628540137507) (lf 3522875) (lf 56628540137507) (lf 56628540137507)) (node (lf 106115557187757) (lf 12080414772) (lf 106115557187757) (lf 106115557187757)) (lf 1728659)) (node (node (lf 1812127763) (lf 140203773452463) (lf 1812127763) (lf 1812127763)) (node (lf 1053937981860438178) (lf 3359083) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 70922862567481) (lf 126458467762266) (lf 70922862567481) (lf 70922862567481)) (lf 16711950553)) (node (node (lf 88520954912905) (lf 70927023726655) (lf 88520954912905) (lf 88520954912905)) (node (lf 8855301943827497287824) (lf 14630469637) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 127007486189767) (lf 69825364451415)) (node (node (lf 14966595743) (lf 3490067) (lf 14966595743) (lf 14966595743)) (node (lf 31339638497305) (lf 12482723857) (lf 31339638497305) (lf 31339638497305)) (lf 7315628109) (lf 1892455))) (node (node (node (lf 79791760605864921497911300) (lf 62129722662989) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8486322024707362447494) (lf 3227975) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 9298023808194401697964) (lf 131953610063926) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 120960776290500)) (node (node (lf 99516071190675) (lf 111225898279995991999184944) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906250925) (lf 3252619) (lf 15906250925) (lf 15906250925)) (node (lf 106115557171377) (lf 16643981412) (lf 106115557171377) (lf 106115557171377)) (lf 1558297154291458074)) (node (node (lf 10404368998033204142098) (lf 70927023841377) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 101716973740197) (lf 17046683653) (lf 101716973740197) (lf 101716973740197)) (lf 99135754527527676485861384) (lf 140202699612375)) (node (node (lf 87045020344130017658339344) (lf 3244315) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115288703145) (lf 15704342545) (lf 106115288703145) (lf 106115288703145)) (lf 6376005711) (lf 1044962122311188646))) (node (node (node (lf 1417349) (lf 62129856929895) (lf 1417349) (lf 1417349)) (node (lf 92919941079177) (lf 3342673) (lf 92919941079177) (lf 92919941079177)) (node (lf 34638576148511) (lf 109964048269376) (lf 34638576148511) (lf 34638576148511)) (lf 122610110881991)) (node (node (lf 47832446984211) (lf 1085498367650955440) (lf 47832446984211) (lf 47832446984211)) (node (lf 12819243183) (lf 3539325) (lf 12819243183) (lf 12819243183)) (node (lf 15235326147) (lf 139654620758136) (lf 15235326147) (lf 15235326147)) (lf 68725987057755)) (node (node (lf 4093878299) (lf 70926084087873) (lf 4093878299) (lf 4093878299)) (node (lf 34638307581975) (lf 12885426183) (lf 34638307581975) (lf 34638307581975)) (lf 8560262142083443769480) (lf 53332555800657)) (node (node (lf 11476967587) (lf 3227943) (lf 11476967587) (lf 11476967587)) (node (lf 33539064422427) (lf 117657945423896) (lf 33539064422427) (lf 33539064422427)) (lf 14966972615) (lf 62129454227497)))) (node (node (node (node (lf 1335431) (lf 1080992019110232232) (lf 1335431) (lf 1335431)) (node (lf 774711505958748292) (lf 3473717) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1548349) (lf 128654135607336) (lf 1548349) (lf 1548349)) (lf 123709085556937)) (node (node (lf 927837191354318982) (lf 132507192090799) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10994736874783114616866) (lf 3539297) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 140200551833775) (lf 139651399532616) (lf 140200551833775) (lf 140200551833775)) (lf 66526426767385)) (node (node (lf 48932092846103) (lf 2072701) (lf 48932092846103) (lf 48932092846103)) (node (lf 91882494649641645356941328) (lf 12080021509) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 56630151028807) (lf 9298167940976811278492)) (node (node (lf 2214846491) (lf 3195149) (lf 2214846491) (lf 2214846491)) (node (lf 1515577) (lf 16912449543) (lf 1515577) (lf 1515577)) (lf 1053955576194228418) (lf 1013431976446263456))) (node (node (node (lf 73735) (lf 1071986469458690218) (lf 73735) (lf 73735)) (node (lf 88859811120685952352403462) (lf 3408193) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 103916399665309) (lf 136351522422836) (lf 103916399665309) (lf 103916399665309)) (lf 14698569923)) (node (node (lf 12013707411) (lf 9372026984762365821102) (lf 12013707411) (lf 12013707411)) (node (lf 1417261) (lf 3506539) (lf 1417261) (lf 1417261)) (node (lf 70922862469153) (lf 138553095848026) (lf 70922862469153) (lf 70922862469153)) (lf 16711884953)) (node (node (lf 7969714099905612644488) (lf 1720445434923434046) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12148170899) (lf 819205) (lf 12148170899) (lf 12148170899)) (lf 127008023044291) (lf 69825364418639)) (node (node (lf 12819095703) (lf 3162391) (lf 12819095703) (lf 12819095703)) (node (lf 66524816023577) (lf 13422362641) (lf 66524816023577) (lf 66524816023577)) (lf 14832738507) (lf 1612345848116068390))) (node (node (node (lf 7379454313395251101828) (lf 132507057873101) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26940786663433) (lf 3424585) (lf 26940786663433) (lf 26940786663433)) (node (lf 9298023808193998979228) (lf 105565599039546) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 120960776175764)) (node (node (lf 99516339658901) (lf 111225898279994892218925104) (lf 99516339658901) (lf 99516339658901)) (node (lf 8707709976289488486564) (lf 3449251) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 869299194305118368) (lf 131956831289446) (lf 869299194305118368) (lf 869299194305118368)) (lf 122610379350171)) (node (node (lf 120409073885339) (lf 70927023808577) (lf 120409073885339) (lf 120409073885339)) (node (lf 99517816152213) (lf 1105937) (lf 99517816152213) (lf 99517816152213)) (lf 128107132035271) (lf 140202699579599)) (node (node (lf 123705863954585) (lf 3408159) (lf 123705863954585) (lf 123705863954585)) (node (lf 136901614280873) (lf 16643981329) (lf 136901614280873) (lf 136901614280873)) (lf 7449731147) (lf 62129454243941))) (node (node (node (lf 1679533) (lf 69826572574823) (lf 1679533) (lf 1679533)) (node (lf 128105521160359) (lf 3473751) (lf 128105521160359) (lf 128105521160359)) (node (lf 69823216672815) (lf 12885721152) (lf 69823216672815) (lf 69823216672815)) (lf 122609976533143)) (node (node (lf 87421443301523) (lf 1728691) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040452267) (lf 3441023) (lf 16040452267) (lf 16040452267)) (lf 14161633475) (lf 12839492374438441746460)) (node (node (lf 4093878293) (lf 3219847) (lf 4093878293) (lf 4093878293)) (node (lf 11437260579666835849238) (lf 14362001415) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 50033081278531) (lf 106390194929471084095537232)) (node (node (lf 12013854883) (lf 3408169) (lf 12013854883) (lf 12013854883)) (node (lf 1414164371814563866) (lf 126454038577176) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 1712209) (lf 66528037642313)))) (node (node (node (node (lf 1597603) (lf 1630363545496281162) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 3473719) (lf 1368103) (lf 1368103)) (node (lf 68723839311931) (lf 139649252048936) (lf 68723839311931) (lf 68723839311931)) (lf 8265082710607389065360)) (node (node (lf 401425) (lf 140203907735759) (lf 401425) (lf 401425)) (node (lf 129204361732267) (lf 3506533) (lf 129204361732267) (lf 129204361732267)) (node (lf 9371810785588751548574) (lf 126458199326806) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 14564384921)) (node (node (lf 84628054144109948558278664) (lf 139104127525053) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 132504104607919) (lf 12482723845) (lf 132504104607919) (lf 132504104607919)) (lf 56630687948871) (lf 69825498701915)) (node (node (lf 2080595991) (lf 3326221) (lf 2080595991) (lf 2080595991)) (node (lf 35737953558569) (lf 10200743953) (lf 35737953558569) (lf 35737953558569)) (lf 5167996997) (lf 15504007331))) (node (node (node (lf 1122439) (lf 1941613) (lf 1122439) (lf 1122439)) (node (lf 127005338443943) (lf 3522881) (lf 127005338443943) (lf 127005338443943)) (node (lf 106115557138605) (lf 105565330604086) (lf 106115557138605) (lf 106115557138605)) (lf 14564352149)) (node (node (lf 14161207443) (lf 70926084202605) (lf 14161207443) (lf 14161207443)) (node (lf 7315365933) (lf 3342703) (lf 7315365933) (lf 7315365933)) (node (lf 96718788228421268019740704) (lf 128657893703776) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 136903761928345)) (node (node (lf 7969822190145161560200) (lf 1720444884026638398) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12550824099) (lf 15704342533) (lf 12550824099) (lf 12550824099)) (lf 8486466154191170060422) (lf 140202833862875)) (node (node (lf 1318945) (lf 3375385) (lf 1318945) (lf 1318945)) (node (lf 101717107974313) (lf 14630469649) (lf 101717107974313) (lf 101717107974313)) (lf 15906513101) (lf 128108608643271))) (node (node (node (lf 237573) (lf 139104396091597) (lf 237573) (lf 237573)) (node (lf 89462576903014139050622984) (lf 3162443) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 35738356244511) (lf 123157785346106) (lf 35738356244511) (lf 35738356244511)) (lf 12617996333166656798742)) (node (node (lf 6641530511650192507012) (lf 132507192074449) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228259887) (lf 3187075) (lf 4228259887) (lf 4228259887)) (node (lf 1597507) (lf 131957099724906) (lf 1597507) (lf 1597507)) (lf 122610245001371)) (node (node (lf 120409073868947) (lf 70926889590881) (lf 120409073868947) (lf 120409073868947)) (node (lf 103915996881045) (lf 11274616839) (lf 103915996881045) (lf 103915996881045)) (lf 128107132035269) (lf 9371954918371161194654)) (node (node (lf 8264866511433774596240) (lf 3178785) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 136902151184537) (lf 17046683665) (lf 136902151184537) (lf 136902151184537)) (lf 100949364644900102929465414) (lf 66528037642343))) (node (node (node (lf 647185) (lf 69826572574767) (lf 647185) (lf 647185)) (node (lf 6789194545579406164104) (lf 3391835) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 106115691405471) (lf 136352327729216) (lf 106115691405471) (lf 106115691405471)) (lf 999917878962077846)) (node (node (lf 118209782161559) (lf 991285) (lf 118209782161559) (lf 118209782161559)) (node (lf 8781505959783715651750) (lf 57349) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 55530236715075) (lf 14832853197)) (node (node (lf 10805813403) (lf 3285391) (lf 10805813403) (lf 10805813403)) (node (lf 101717107957911) (lf 15033171975) (lf 101717107957911) (lf 101717107957911)) (lf 12175328513094859710530) (lf 106390194929471083827036192)) (node (node (lf 8338730055520019054755) (lf 3522857) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 103916399648939) (lf 138548666662936) (lf 103916399648939) (lf 103916399648939)) (lf 53331750395977) (lf 136905372803303))))) (node (node (node (node (node (lf 548869) (lf 128108608430249) (lf 548869) (lf 548869)) (node (lf 55528357437477) (lf 3178801) (lf 55528357437477) (lf 55528357437477)) (node (lf 105015911211163) (lf 105564391079976) (lf 105015911211163) (lf 105015911211163)) (lf 101553901283135817486237712)) (node (node (lf 1695889) (lf 69826438324271) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034107016) (lf 3318163) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 140200686117039) (lf 123158724870216) (lf 140200686117039) (lf 140200686117039)) (lf 53332287348761)) (node (node (lf 7895918115861830975622) (lf 13872528070709319761976) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737416605737) (lf 1187845) (lf 35737416605737) (lf 35737416605737)) (lf 13758931139) (lf 15101305037)) (node (node (lf 12684894365) (lf 3482023) (lf 12684894365) (lf 12684894365)) (node (lf 100617327796375) (lf 15436144742) (lf 100617327796375) (lf 100617327796375)) (lf 129206375243971) (lf 123709890961617))) (node (node (node (lf 303109) (lf 131407546245323) (lf 303109) (lf 303109)) (node (lf 56628540153895) (lf 3391803) (lf 56628540153895) (lf 56628540153895)) (node (lf 68723839311917) (lf 117659824472116) (lf 68723839311917) (lf 68723839311917)) (lf 1761491)) (node (node (lf 1712273) (lf 140203773485263) (lf 1712273) (lf 1712273)) (node (lf 129205167055019) (lf 3457383) (lf 129205167055019) (lf 129205167055019)) (node (lf 35738356260897) (lf 139652339056726) (lf 35738356260897) (lf 35738356260897)) (lf 119311441666201)) (node (node (lf 101715094462613) (lf 139104060407996) (lf 101715094462613) (lf 101715094462613)) (node (lf 7084346957107568115856) (lf 13422862408) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 118210990497987) (lf 69825498701903)) (node (node (lf 10805829787) (lf 3293455) (lf 10805829787) (lf 10805829787)) (node (lf 66524279136281) (lf 12080783412) (lf 66524279136281) (lf 66524279136281)) (lf 7315529805) (lf 59930162274341))) (node (node (node (lf 40134926082057) (lf 68726792478821) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875364007) (lf 3342661) (lf 127005875364007) (lf 127005875364007)) (node (lf 139100905971885) (lf 12214632502) (lf 139100905971885) (lf 139100905971885)) (lf 14832836757)) (node (node (lf 29138736029715) (lf 62129722499121) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906218155) (lf 3482023) (lf 15906218155) (lf 15906218155)) (node (lf 106115691389105) (lf 15435874404) (lf 106115691389105) (lf 106115691389105)) (lf 51133398212635)) (node (node (lf 50031738740763) (lf 140203706269886) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094074917) (lf 16644087928) (lf 4094074917) (lf 4094074917)) (lf 99135754527527676485877828) (lf 140202833862863)) (node (node (lf 53328528777241) (lf 3522841) (lf 53328528777241) (lf 53328528777241)) (node (lf 101717107875993) (lf 1187940) (lf 101717107875993) (lf 101717107875993)) (lf 1695823) (lf 131407143297191))) (node (node (node (lf 1417361) (lf 1135037413930401964) (lf 1417361) (lf 1417361)) (node (lf 89464347826477860678565896) (lf 3539279) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 69823350956079) (lf 136351925076026) (lf 69823350956079) (lf 69823350956079)) (lf 122610110882003)) (node (node (lf 47830836387863) (lf 1085498367919587504) (lf 47830836387863) (lf 47830836387863)) (node (lf 7449600047) (lf 3441021) (lf 7449600047) (lf 7449600047)) (node (lf 13356277955) (lf 138554572243056) (lf 13356277955) (lf 13356277955)) (lf 999919527894007962)) (node (node (lf 981886983952621714) (lf 70926621089889) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 846777897163456660) (lf 12214919222) (lf 846777897163456660) (lf 846777897163456660)) (lf 7969930299079227113608) (lf 53332690051161)) (node (node (lf 2886000675) (lf 3227941) (lf 2886000675) (lf 2886000675)) (node (lf 1531963) (lf 102264782405656) (lf 1531963) (lf 1531963)) (lf 13893198023) (lf 57731273269289)))) (node (node (node (node (lf 1335429) (lf 136904835670185) (lf 1335429) (lf 1335429)) (node (lf 99517145063587) (lf 3375413) (lf 99517145063587) (lf 99517145063587)) (node (lf 855787295844155546) (lf 123156577386536) (lf 855787295844155546) (lf 855787295844155546)) (lf 123709085573321)) (node (node (lf 1433759) (lf 132507192090855) (lf 1433759) (lf 1433759)) (node (lf 58827831894059) (lf 3473761) (lf 58827831894059) (lf 58827831894059)) (node (lf 140200551866551) (lf 131954818023496) (lf 140200551866551) (lf 140200551866551)) (lf 66526963769417)) (node (node (lf 1253401) (lf 16711876792) (lf 1253401) (lf 1253401)) (node (lf 91880723694654925561987088) (lf 10201636888) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 47833655337027) (lf 139103322218653)) (node (node (lf 14832607389) (lf 3178761) (lf 14832607389) (lf 14832607389)) (node (lf 828762948696850582) (lf 16107233392) (lf 828762948696850582) (lf 828762948696850582)) (lf 129207314800843) (lf 8302034753247350751392))) (node (node (node (lf 1351813) (lf 131407411962027) (lf 1351813) (lf 1351813)) (node (lf 56628540203047) (lf 3277117) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115557187741) (lf 126455917625396) (lf 106115557187741) (lf 106115557187741)) (lf 14698602707)) (node (node (lf 1234000593027235859) (lf 9372026984762366017742) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 1053944579064430763) (lf 3391851) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 35738221944865) (lf 128657491050586) (lf 35738221944865) (lf 35738221944865)) (lf 15101272217)) (node (node (lf 101715631349909) (lf 70927023595583) (lf 101715631349909) (lf 101715631349909)) (node (lf 12282405043) (lf 14630821978) (lf 12282405043) (lf 12282405043)) (lf 127008023060679) (lf 52232909938719)) (node (node (lf 10671579287) (lf 3178773) (lf 10671579287) (lf 10671579287)) (node (lf 66524279119913) (lf 12483436602) (lf 66524279119913) (lf 66524279119913)) (lf 100344827939109294114947140) (lf 61029808136231))) (node (node (node (lf 110512261243017) (lf 62129722662957) (lf 110512261243017) (lf 110512261243017)) (node (lf 8486322024707295297670) (lf 3342663) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9298023808194401697948) (lf 136351656640566) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 120960776290452)) (node (node (lf 10268876947) (lf 111225344864161882050265136) (lf 10268876947) (lf 10268876947)) (node (lf 12684992677) (lf 3375481) (lf 12684992677) (lf 12684992677)) (node (lf 106115557171361) (lf 16912449636) (lf 106115557171361) (lf 106115557171361)) (lf 1558297154224209946)) (node (node (lf 102815008792731) (lf 70927023841345) (lf 102815008792731) (lf 102815008792731)) (node (lf 101716973740181) (lf 17046741118) (lf 101716973740181) (lf 101716973740181)) (lf 114912455614661) (lf 122610245099679)) (node (node (lf 87046201075363972919820304) (lf 3277083) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115288703129) (lf 15704662122) (lf 106115288703129) (lf 106115288703129)) (lf 7449747535) (lf 1071984270166769830))) (node (node (node (lf 1679493) (lf 69826572574827) (lf 1679493) (lf 1679493)) (node (lf 128104447402149) (lf 3359063) (lf 128104447402149) (lf 128104447402149)) (node (lf 69823216705591) (lf 117660629778496) (lf 69823216705591) (lf 69823216705591)) (lf 122610110881943)) (node (node (lf 47832447049751) (lf 1085497268139327664) (lf 47832447049751) (lf 47832447049751)) (node (lf 16040468655) (lf 3359103) (lf 16040468655) (lf 16040468655)) (node (lf 13624729795) (lf 139654889193596) (lf 13624729795) (lf 13624729795)) (lf 53332555816989)) (node (node (lf 6241361947) (lf 3162371) (lf 6241361947) (lf 6241361947)) (node (lf 1396149973103861798) (lf 12886007872) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 8560262142083443753096) (lf 53332555800609)) (node (node (lf 12013838499) (lf 3260711) (lf 12013838499) (lf 12013838499)) (node (lf 34638576050203) (lf 119856968712216) (lf 34638576050203) (lf 34638576050203)) (lf 16040714439) (lf 66527500738633)))) (node (node (node (node (lf 1597575) (lf 1117024664621220008) (lf 1597575) (lf 1597575)) (node (lf 810740302977712260) (lf 3359031) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 35738222026805) (lf 131952670539816) (lf 35738222026805) (lf 35738222026805)) (lf 132505178579145)) (node (node (lf 1187857) (lf 140203907735783) (lf 1187857) (lf 1187857)) (node (lf 10994736881380318609451) (lf 3375461) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 140200551833759) (lf 119861129461846) (lf 140200551833759) (lf 140200551833759)) (lf 15101272279)) (node (node (lf 48929945329673) (lf 8389500989) (lf 48929945329673) (lf 48929945329673)) (node (lf 132503030849709) (lf 12080685108) (lf 132503030849709) (lf 132503030849709)) (lf 56630687899719) (lf 1826911)) (node (node (lf 2214846487) (lf 3244301) (lf 2214846487) (lf 2214846487)) (node (lf 35737953558581) (lf 16912539772) (lf 35737953558581) (lf 35737953558581)) (lf 1053962173398221003) (lf 1013430876934635680))) (node (node (node (lf 188423) (lf 1071986469458493610) (lf 188423) (lf 188423)) (node (lf 100616656707747) (lf 3440961) (lf 100616656707747) (lf 100616656707747)) (node (lf 139100906021045) (lf 138550545711156) (lf 139100906021045) (lf 139100906021045)) (lf 14698569875)) (node (node (lf 14161191059) (lf 9372026984762097385646) (lf 14161191059) (lf 14161191059)) (node (lf 3288703019) (lf 3539307) (lf 3288703019) (lf 3288703019)) (node (lf 96716463925156082222497824) (lf 139652607492186) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 136904298930377)) (node (node (lf 7969822190145161576596) (lf 1720445434923302974) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12550856883) (lf 1089636) (lf 12550856883) (lf 12550856883)) (lf 127008023109831) (lf 69825364418591)) (node (node (lf 14966579351) (lf 3211543) (lf 14966579351) (lf 14966579351)) (node (lf 66524279021593) (lf 13422960712) (lf 66524279021593) (lf 66524279021593)) (lf 15906480331) (lf 13208364209916567142438))) (node (node (node (lf 237585) (lf 132507057873069) (lf 237585) (lf 237585)) (node (lf 57727649128487) (lf 3457353) (lf 57727649128487) (lf 57727649128487)) (node (lf 1564735) (lf 109963645616186) (lf 1564735) (lf 1564735)) (lf 1761367)) (node (node (lf 10537345173) (lf 132507192107241) (lf 10537345173) (lf 10537345173)) (node (lf 1433647) (lf 3473785) (lf 1433647) (lf 1433647)) (node (lf 869299194305052832) (lf 136354877866086) (lf 869299194305052832) (lf 869299194305052832)) (lf 121510733439179)) (node (node (lf 102815008776339) (lf 70927023743073) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916265447589) (lf 1187975) (lf 103916265447589) (lf 103916265447589)) (lf 128107668906183) (lf 140202699579551)) (node (node (lf 123705863938201) (lf 3440927) (lf 123705863938201) (lf 123705863938201)) (node (lf 136901614280857) (lf 16644186232) (lf 136901614280857) (lf 136901614280857)) (lf 6375989319) (lf 66527500755045))) (node (node (node (lf 918828892453732484) (lf 62129856897103) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104984289445) (lf 3490135) (lf 128104984289445) (lf 128104984289445)) (node (lf 69823216672799) (lf 126456722931776) (lf 69823216672799) (lf 69823216672799)) (lf 999917878962176198)) (node (node (lf 100615582834835) (lf 15168323762) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819226791) (lf 3473791) (lf 12819226791) (lf 12819226791)) (lf 15235375299) (lf 15101305051)) (node (node (lf 6241361941) (lf 3227907) (lf 6241361941) (lf 6241361941)) (node (lf 1396149973036613654) (lf 14362402902) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 58829979639883) (lf 106389051217826615441096736)) (node (node (lf 15235080355) (lf 3424553) (lf 15235080355) (lf 15235080355)) (node (lf 105016045559987) (lf 128653061865496) (lf 105016045559987) (lf 105016045559987)) (lf 53331750412361) (lf 66528037642281)))) (node (node (node (node (lf 873787397950718084) (lf 1630363545496281130) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 30239321546787) (lf 3506487) (lf 30239321546787) (lf 30239321546787)) (node (lf 68723570860085) (lf 100067638165556) (lf 68723570860085) (lf 68723570860085)) (lf 8855378520966094717072)) (node (node (lf 663569) (lf 140203907735727) (lf 663569) (lf 663569)) (node (lf 102815948431523) (lf 3539301) (lf 102815948431523) (lf 102815948431523)) (node (lf 9371810785588751483038) (lf 128657222615126) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 123709622509769)) (node (node (lf 84628054252200188107210772) (lf 16980476124) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 106114751766697) (lf 12483338298) (lf 106114751766697) (lf 106114751766697)) (lf 98530627489893313900199942) (lf 53332690034719)) (node (node (lf 4228112411) (lf 3162383) (lf 4228112411) (lf 4228112411)) (node (lf 35737953558553) (lf 10201735192) (lf 35737953558553) (lf 35737953558553)) (lf 6241755211) (lf 15772442819))) (node (node (node (lf 1237127) (lf 62129722712165) (lf 1237127) (lf 1237127)) (node (lf 127005875314855) (lf 3547567) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115557138589) (lf 109963377180726) (lf 106115557138589) (lf 106115557138589)) (lf 14832787653)) (node (node (lf 12013756563) (lf 62129856946257) (lf 12013756563) (lf 12013756563)) (node (lf 90673421238059478307651620) (lf 3375473) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 96718788228420168508112928) (lf 131956428636256) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 9150593986187843141784)) (node (node (lf 1269787) (lf 140203773386943) (lf 1269787) (lf 1269787)) (node (lf 12550824083) (lf 15704563818) (lf 12550824083) (lf 12550824083)) (lf 8486466157489772093574) (lf 123710025195679)) (node (node (lf 35736342749209) (lf 3408153) (lf 35736342749209) (lf 35736342749209)) (node (lf 101717107974297) (lf 14630920282) (lf 101717107974297) (lf 101717107974297)) (lf 14832738501) (lf 128108608643239))) (node (node (node (lf 368645) (lf 139104396091565) (lf 368645) (lf 368645)) (node (lf 89464347826477860678582308) (lf 3195211) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 69823350956091) (lf 12483067962) (lf 69823350956091) (lf 69823350956091)) (lf 1540282755513507862)) (node (node (lf 1237015) (lf 132507192074417) (lf 1237015) (lf 1237015)) (node (lf 7449485359) (lf 3219847) (lf 7449485359) (lf 7449485359)) (node (lf 4765294659) (lf 136355146301546) (lf 4765294659) (lf 4765294659)) (lf 999920078253867210)) (node (node (lf 837756402579759250) (lf 70926889590849) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 846777897163571364) (lf 11275395112) (lf 846777897163571364) (lf 846777897163571364)) (lf 128107668906181) (lf 9371954918371161129118)) (node (node (lf 8265006124671624773776) (lf 3244321) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 136901614182553) (lf 17046839422) (lf 136901614182553) (lf 136901614182553)) (lf 14027448523) (lf 62129454243913))) (node (node (node (lf 647215) (lf 69826438324327) (lf 647215) (lf 647215)) (node (lf 8560118009301034123428) (lf 3440987) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 140200686117051) (lf 138551351017536) (lf 140200686117051) (lf 140200686117051)) (lf 999917328870719638)) (node (node (lf 100615985488019) (lf 1024101) (lf 100615985488019) (lf 100615985488019)) (node (lf 1450033) (lf 1105925) (lf 1450033) (lf 1450033)) (lf 55530505183301) (lf 16980353243)) (node (node (lf 10537361557) (lf 3326211) (lf 10537361557) (lf 10537361557)) (node (lf 105015777091751) (lf 15033491552) (lf 105015777091751) (lf 105015777091751)) (lf 113813212455107) (lf 106390194929469984315408416)) (node (node (lf 1351717) (lf 3162411) (lf 1351717) (lf 1351717)) (node (lf 103916399648923) (lf 139648178307096) (lf 103916399648923) (lf 103916399648923)) (lf 62127843418185) (lf 132506789404873))))) (node (node (node (node (node (lf 286739) (lf 136905372803273) (lf 286739) (lf 286739)) (node (lf 55528894308389) (lf 3211569) (lf 55528894308389) (lf 55528894308389)) (node (lf 102816351084699) (lf 109962437656616) (lf 102816351084699) (lf 102816351084699)) (lf 101553901350691461298487312)) (node (node (lf 1302663) (lf 69826438291535) (lf 1302663) (lf 1302663)) (node (lf 1400875) (lf 3375457) (lf 1400875) (lf 1400875)) (node (lf 140200686117023) (lf 13422592072) (lf 140200686117023) (lf 140200686117023)) (lf 66526426882121)) (node (node (lf 7896026202252887867526) (lf 136904835801273) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 62125695672361) (lf 1089553) (lf 62125695672361) (lf 62125695672361)) (lf 13758963909) (lf 16980386013)) (node (node (lf 14832378013) (lf 3514795) (lf 14832378013) (lf 14832378013)) (node (lf 105015642742935) (lf 15704342535) (lf 105015642742935) (lf 105015642742935)) (lf 129207314784459) (lf 123709890961569))) (node (node (node (lf 565253) (lf 131407546245291) (lf 565253) (lf 565253)) (node (lf 30239724199971) (lf 3440955) (lf 30239724199971) (lf 30239724199971)) (node (lf 95509714816837451367415836) (lf 119858847760436) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 1794259)) (node (node (lf 1204243) (lf 140203773485231) (lf 1204243) (lf 1204243)) (node (lf 129205167022243) (lf 3506535) (lf 129205167022243) (lf 129205167022243)) (node (lf 35738356228129) (lf 123159932829786) (lf 35738356228129) (lf 35738356228129)) (lf 136903762043033)) (node (node (lf 119307280507029) (lf 2089087) (lf 119307280507029) (lf 119307280507029)) (node (lf 8855234388183685070992) (lf 14362001413) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 127007083520195) (lf 69825498701855)) (node (node (lf 10805829783) (lf 3326223) (lf 10805829783) (lf 10805829783)) (node (lf 35737953542185) (lf 12214255633) (lf 35737953542185) (lf 35737953542185)) (lf 6241755205) (lf 6778560549))) (node (node (node (lf 79790579942186610048679940) (lf 59930565189677) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6715398561535624495238) (lf 3162439) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 139100905971869) (lf 126456051843126) (lf 139100905971869) (lf 139100905971869)) (lf 14564237461)) (node (node (lf 10182836931262867980292) (lf 62129454063665) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11879686309) (lf 3506545) (lf 11879686309) (lf 11879686309)) (node (lf 106115691389089) (lf 15704342628) (lf 106115691389089) (lf 106115691389089)) (lf 52232909840411)) (node (node (lf 50031738707987) (lf 140203706269886) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363464596172608667668) (lf 16912449541) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 99135754527523827993837576) (lf 140202833862815)) (node (node (lf 53330676293661) (lf 3162395) (lf 53330676293661) (lf 53330676293661)) (node (lf 136901614297257) (lf 15435874321) (lf 136901614297257) (lf 136901614297257)) (lf 5436465227) (lf 1071984270166999238))) (node (node (node (lf 1679505) (lf 1135039063399170220) (lf 1679505) (lf 1679505)) (node (lf 97318121824421) (lf 3178833) (lf 97318121824421) (lf 97318121824421)) (node (lf 69823350956063) (lf 138550948364346) (lf 69823350956063) (lf 69823350956063)) (lf 119311441748167)) (node (node (lf 47832447000599) (lf 8892402629997261095088) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879702699) (lf 3473789) (lf 11879702699) (lf 11879702699)) (node (lf 13624713411) (lf 139654083887216) (lf 13624713411) (lf 13624713411)) (lf 1810525)) (node (node (lf 1286173) (lf 70926621089857) (lf 1286173) (lf 1286173)) (node (lf 1499191) (lf 12482723847) (lf 1499191) (lf 1499191)) (lf 8560226109437932765320) (lf 70925010329693)) (node (node (lf 1306066984232058915) (lf 3162407) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 34638710399019) (lf 105563317338136) (lf 34638710399019) (lf 34638710399019)) (lf 14966972619) (lf 66528037642341)))) (node (node (node (node (lf 1597573) (lf 1117024664621465800) (lf 1597573) (lf 1597573)) (node (lf 99517413499043) (lf 3391797) (lf 99517413499043) (lf 99517413499043)) (node (lf 846779546229620890) (lf 11275108392) (lf 846779546229620890) (lf 846779546229620890)) (lf 132505178595529)) (node (node (lf 1695903) (lf 140203907735787) (lf 1695903) (lf 1695903)) (node (lf 58827831861283) (lf 3490145) (lf 58827831861283) (lf 58827831861283)) (node (lf 140200551866543) (lf 136352864600136) (lf 140200551866543) (lf 140200551866543)) (lf 53332287234073)) (node (node (lf 31338296188951) (lf 136904768684216) (lf 31338296188951) (lf 31338296188951)) (node (lf 91882494582086001678942224) (lf 11274616837) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 56629748359235) (lf 16980353229)) (node (node (lf 8117414157133615939732) (lf 3227913) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 855785096552431766) (lf 16643981319) (lf 855785096552431766) (lf 855785096552431766)) (lf 129207314768067) (lf 1013431976714764448))) (node (node (node (lf 1613957) (lf 129207851638955) (lf 1613957) (lf 1613957)) (node (lf 88858040197222780681601030) (lf 3350935) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 139101174472891) (lf 128654940913716) (lf 139101174472891) (lf 139101174472891)) (lf 14430134467)) (node (node (lf 10134659219) (lf 9372026984762366017710) (lf 10134659219) (lf 10134659219)) (node (lf 1053944578930204834) (lf 3441003) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 70922862567457) (lf 131956025983066) (lf 70922862567457) (lf 70922862567457)) (lf 16711885001)) (node (node (lf 101715094446217) (lf 69826438225983) (lf 101715094446217) (lf 101715094446217)) (node (lf 12550840499) (lf 15033171973) (lf 12550840499) (lf 12550840499)) (lf 118211393151171) (lf 69825364451407)) (node (node (lf 12819095707) (lf 3227925) (lf 12819095707) (lf 12819095707)) (node (lf 35737953443865) (lf 12885426193) (lf 35737953443865) (lf 35737953443865)) (lf 14027432139) (lf 1612349146718330950))) (node (node (node (lf 6198790635083801870468) (lf 110016824868412175078228012) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1384489) (lf 3375433) (lf 1384489) (lf 1384489)) (node (lf 9298023808194401632412) (lf 138550679928886) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 118761350267028)) (node (node (lf 10537312403) (lf 111225898279995991998988336) (lf 10537312403) (lf 10537312403)) (node (lf 15906218149) (lf 3408249) (lf 15906218149) (lf 15906218149)) (node (lf 7121298999747529801888) (lf 17046683748) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 122610379350227)) (node (node (lf 120407194837147) (lf 70927023808625) (lf 120407194837147) (lf 120407194837147)) (node (lf 103915996995749) (lf 139271) (lf 103915996995749) (lf 103915996995749)) (lf 128106595147973) (lf 140202699612367)) (node (node (lf 106113677910173) (lf 3490077) (lf 106113677910173) (lf 106113677910173)) (node (lf 136902151184565) (lf 16107044881) (lf 136902151184565) (lf 136902151184565)) (lf 5302214727) (lf 1071983720075411622))) (node (node (node (lf 1417373) (lf 62129856929871) (lf 1417373) (lf 1417373)) (node (lf 101716705222823) (lf 3408215) (lf 101716705222823) (lf 101716705222823)) (node (lf 69823216705583) (lf 119859653066816) (lf 69823216705583) (lf 69823216705583)) (lf 122609976631495)) (node (node (lf 84022336846697872777953286) (lf 1859795) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11745452199) (lf 3383707) (lf 11745452199) (lf 11745452199)) (lf 14161600707) (lf 68725987057741)) (node (node (lf 4093911069) (lf 3187075) (lf 4093911069) (lf 4093911069)) (node (lf 1396149973103861782) (lf 13422362631) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 1663051) (lf 70925010313297)) (node (node (lf 15235063971) (lf 3309863) (lf 15235063971) (lf 15235063971)) (node (lf 1414164371881812010) (lf 123155503644696) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 16040845519) (lf 66527500738601)))) (node (node (node (node (lf 1335443) (lf 1925227) (lf 1335443) (lf 1335443)) (node (lf 810742502000967812) (lf 3408183) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 35738222026797) (lf 136350717116456) (lf 35738222026797) (lf 35738222026797)) (lf 132506252353741)) (node (node (lf 139273) (lf 132507192058063) (lf 139273) (lf 139273)) (node (lf 96218878664867) (lf 3391845) (lf 96218878664867) (lf 96218878664867)) (node (lf 7084410014100092207262) (lf 123159664394326) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 14564384969)) (node (node (lf 48930482233353) (lf 68726792364093) (lf 48930482233353) (lf 48930482233353)) (node (lf 106114751783081) (lf 12214255621) (lf 106114751783081) (lf 106114751783081)) (lf 47834057990211) (lf 53332690034775)) (node (node (lf 4228128799) (lf 3260685) (lf 4228128799) (lf 4228128799)) (node (lf 31339772813353) (lf 17046683655) (lf 31339772813353) (lf 31339772813353)) (lf 1679437) (lf 15772475619))) (node (node (node (lf 319495) (lf 1062978719843958954) (lf 319495) (lf 319495)) (node (lf 127004935774371) (lf 3473729) (lf 127004935774371) (lf 127004935774371)) (node (lf 139100906021037) (lf 139650057355316) (lf 139100906021037) (lf 139100906021037)) (lf 14832836819)) (node (node (lf 10403111059) (lf 9372022478413690945710) (lf 10403111059) (lf 10403111059)) (node (lf 3288703013) (lf 3309933) (lf 3288703013) (lf 3288703013)) (node (lf 96718788228421268288241712) (lf 15033204832) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 123709622395033)) (node (node (lf 7969822186296669536392) (lf 14093889002892771967038) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12282388643) (lf 15435874309) (lf 12282388643) (lf 12282388643)) (lf 7896134315035445444742) (lf 123710025195735)) (node (node (lf 14966841503) (lf 3227927) (lf 14966841503) (lf 14966841503)) (node (lf 94300641405253634983526424) (lf 14362001425) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 14027432133) (lf 1612349146650951718))) (node (node (node (lf 368657) (lf 139104127639757) (lf 368657) (lf 368657)) (node (lf 31338833174537) (lf 3490121) (lf 31338833174537) (lf 31338833174537)) (node (lf 35738356244535) (lf 117660227125306) (lf 35738356244535) (lf 35738356244535)) (lf 52232641372183)) (node (node (lf 12147957909) (lf 132507192107217) (lf 12147957909) (lf 12147957909)) (node (lf 3288719403) (lf 3506553) (lf 3288719403) (lf 3288719403)) (node (lf 869299194036617376) (lf 138553901154406) (lf 869299194036617376) (lf 869299194036617376)) (lf 121510733373595)) (node (node (lf 120407194820755) (lf 70927023743041) (lf 120407194820755) (lf 120407194820755)) (node (lf 103916265447573) (lf 10200743943) (lf 103916265447573) (lf 103916265447573)) (lf 128106595147913) (lf 9371954918371161194702)) (node (node (lf 123708011454617) (lf 3490079) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115288604825) (lf 16912449553) (lf 106115288604825) (lf 106115288604825)) (lf 7449731143) (lf 57731273498697))) (node (node (node (lf 253969) (lf 62129856897071) (lf 253969) (lf 253969)) (node (lf 128105521160357) (lf 3539287) (lf 128105521160357) (lf 128105521160357)) (node (lf 106115691405495) (lf 128655746220096) (lf 106115691405495) (lf 106115691405495)) (lf 999917878962176150)) (node (node (lf 118207768879251) (lf 1024121) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040452263) (lf 3506559) (lf 16040452263) (lf 16040452263)) (lf 8338874188302428700867) (lf 123709890977997)) (node (node (lf 6241624093) (lf 3252619) (lf 6241624093) (lf 6241624093)) (node (lf 105015777091763) (lf 14630469639) (lf 105015777091763) (lf 105015777091763)) (lf 58829979607107) (lf 106390194929471084095537184)) (node (node (lf 12013887651) (lf 3457321) (lf 12013887651) (lf 12013887651)) (node (lf 105016045559979) (lf 131951596797976) (lf 105016045559979) (lf 105016045559979)) (lf 62127843434569) (lf 62129453998121)))) (node (node (node (node (lf 1089541) (lf 1630362445917274154) (lf 1089541) (lf 1089541)) (node (lf 56627600613411) (lf 3522871) (lf 56627600613411) (lf 56627600613411)) (node (lf 35738221977645) (lf 102266661453876) (lf 35738221977645) (lf 35738221977645)) (lf 8855446076609906966672)) (node (node (lf 1187977) (lf 140203773485287) (lf 1187977) (lf 1187977)) (node (lf 129204227498147) (lf 3359079) (lf 129204227498147) (lf 129204227498147)) (node (lf 9371810785588483047582) (lf 131955757547606) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 136904298930391)) (node (node (lf 84628054252196339615170568) (lf 16980476092) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 132503030833321) (lf 12885426181) (lf 132503030833321) (lf 132503030833321)) (lf 98531217785703672605851654) (lf 53332690001999)) (node (node (lf 4228112407) (lf 3211535) (lf 4228112407) (lf 4228112407)) (node (lf 66524816023607) (lf 11274616849) (lf 66524816023607) (lf 66524816023607)) (lf 7315497035) (lf 15772442787))) (node (node (node (lf 1368199) (lf 68727060930667) (lf 1368199) (lf 1368199)) (node (lf 100617059360931) (lf 3490115) (lf 100617059360931) (lf 100617059360931)) (node (lf 139101174472885) (lf 117659958689846) (lf 139101174472885) (lf 139101174472885)) (lf 14832787605)) (node (node (lf 14161240211) (lf 62129856946225) (lf 14161240211) (lf 14161240211)) (node (lf 11879686315) (lf 3408241) (lf 11879686315) (lf 11879686315)) (node (lf 106115691421881) (lf 136354475212896) (lf 106115691421881) (lf 106115691421881)) (lf 1794139)) (node (node (lf 50029859676187) (lf 17114710238) (lf 50029859676187) (lf 50029859676187)) (node (lf 6863008549520194945170) (lf 16107044869) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 8486466157489704943750) (lf 123710025162959)) (node (node (lf 53328528793625) (lf 3424537) (lf 53328528793625) (lf 53328528793625)) (node (lf 136901614297269) (lf 15033171985) (lf 136901614297269) (lf 136901614297269)) (lf 15906480325) (lf 131407277777095))) (node (node (node (lf 630789) (lf 1135039063399416012) (lf 630789) (lf 630789)) (node (lf 89464347790445215167578120) (lf 3342667) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 35738356211759) (lf 126456320278586) (lf 35738356211759) (lf 35738356211759)) (lf 1540279456911376406)) (node (node (lf 30238247673875) (lf 132507057856721) (lf 30238247673875) (lf 30238247673875)) (node (lf 3154468903) (lf 3375485) (lf 3154468903) (lf 3154468903)) (node (lf 5033730115) (lf 138554169589866) (lf 5033730115) (lf 5033730115)) (lf 999920078253867162)) (node (node (lf 981871590655615122) (lf 70926889525345) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 846777897163571348) (lf 12080021511) (lf 846777897163571348) (lf 846777897163571348)) (lf 128106595131529) (lf 9371954918370892693662)) (node (node (lf 8265006124671490523280) (lf 3277089) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 7084382990303170461848) (lf 92369177608216) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 14027448519) (lf 62129454243881))) (node (node (node (lf 9961593105864873607174) (lf 61030076833871) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560081976655523119240) (lf 3473755) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 106115691372719) (lf 139650862661696) (lf 106115691372719) (lf 106115691372719)) (lf 1777753)) (node (node (lf 118209782145171) (lf 1024053) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737416622121) (lf 1089543) (lf 35737416622121) (lf 35737416622121)) (lf 11953832472922519257092) (lf 14832853149)) (node (node (lf 12684861595) (lf 3350935) (lf 12684861595) (lf 12684861595)) (node (lf 105015777091735) (lf 819207) (lf 105015777091735) (lf 105015777091735)) (lf 120410416455883) (lf 123710025212113)) (node (node (lf 29139809902627) (lf 3195179) (lf 29139809902627) (lf 29139809902627)) (node (lf 103916399583387) (lf 98967321215016) (lf 103916399583387) (lf 103916399583387)) (lf 62128917192781) (lf 132506789404841))))))
set_option maxRecDepth 524288 in
private def p2223197 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x37400280e71b3536c65828afd07860e3c240847f0125365647d8b12800b0fac10d8111021e066c06e805b004a00840008afb164e001458b80f1136a25cc4e481491b062d0c6c38b131b5e283c4c089f31b2a09926d7c02500460d1c20a8dab963e36a634c8d9f878624326cac21b1b3e36544c58da908aa12a41c783c3163d367e17e81bb1b3d36a617e81bb14460fbc6cfc413095a2c7c1e184d89af3142c6c44a4b8a8e1bcc4fc4005964e0fac10d8111021e066c06e836b044a088459b8d9f1b062d0c6be8b2305fa2c9c59b81bb00b62c0c0138021000a000457d8d7900fe267c4d0897312ee272452581490a42151c527898b144636a41f74d7985fa06ec01280231af2293c528898b1302288c5078dab07de0d1c58d8b131b1e2c7c2148dad879e13626d5c2fd037636a620984ad163e13646bbc3cf1b2128062a386f3930e295a1f5c21b05be2804379822507d62a0e3ec8b3287d72c5c0cd8d7707d6043c06e80250046008413289f31302283c1a38b131b0e362a379ca0103360b7c6bb83eb0436044408780dd00ba016c581800300022bec6d48b170466279c4f489eb13da25bc4b9897712f62a0c4e489ff134226e40a5829300fe03c42ba87290de6364e6d08d928ee329c45698af28de7017c02d80250046008413289f113e627dc4c58981130a29e45078ad50d920d1c5898d87168624143b888f70de536a659b821b0222043c06e80e7164e367c6d08b431b4f35f459187f1166536961e7890a9b47242434f8b2e9b431fbc5994d9f964e2cdc5818027004a00840028afb04ca27e44c38a571b3a2c8c6bc854700fe14844d08acb149536762968d889403086c06e8a011b372c5c6c18d929b332c8c28a85469b2f1ca428d86589b2b0bf40dd80250046283456683471626361c5a18905096623dc58f8b47077235ea6c9cb431b0e364658989011665282628587ae9403016c0cd800105be35dc1f58a010296095410d8111021e037407382251412362e6c18b429b13189434b86789b0723e45994d7f912a23aa504cb27166e0bf46bb83eb0376017402d8b03004e00940118021000a2bec6be8b23141201fc4ce89a112de25dc4ed8a05149614842a38a5114a626044c18a0f15160d1c5898d8f163e073418883cf0c0235fc6c0c7151ad9282617e81bb00ba016c58180250046000c6bc8a5114a626044c18a0f15160d1c5898a091b1e0a4c58f89fd079e25bc4ed8a05039a0c442fa87191aff362c6c04d79804e00846bf4a098aea0bf40dd805b1606009c0108d8f163e35e4504897b13be07342fa87190a96293c529898b130629e45458d810ee21b226c0c3cf0ee61bac6c44d7b887e13626bcc05d1606009c010831110de17dc2a58a4f13162aac5768d791186206a6bcc5c505fa2c1457e805d16062c7c18883cf10de34545a584d7090e12140494a0184aa0b7c10d8111021e037402e8b0300062bec4e389c9139a25bc4b9897b133e26d44f48a0100fe0a4c6c08b131af62c5c6bc8a9f13162b346c38b431b0624126c3c32d077e0e326bdca0513b6095410d8111021e0374013802101ce08945938b371af62c8c6c38b431b06241456a898514aa35fa6c3cd871b1f07241858b2f167e1a7c6c6c7fb1211361e17e81bb00ba016c581802700422c7c0e68311079e17e42a58a5313062b046c38d8b92be362626c843f168d35ee50289db0a5a35f45a18d83120a2b34568898b13062bb45608d87061635ec59f88690ffa1f326c3c05d00b62c0c58f81cd062217e443788c9107620fc5a38d85887e247a6c1ca0513b6017402d8b03096607344b283109b03086c088810f01ba009c012802300420d1c5068a0f1316260454f8a511af2039c1128b27166e23ec5a18d7d164635fe2a385c90a9535f629688010d461f2c47786789af707242598b2f1a2a1a745a587410cf535e6001800115f603c4119851b10fe1eba6bbc05d00b6000c00081490522273455c8a009aeb2bbc54f4d738b7a01d26b8c18d0e2616cc2e088369adf1ae44864d538b66354a6b6c6250d3219da6b5c2d70521296e52d8adb148135762f68d5c9ad322ac2f680929acf0a9c41c4d65907a20726b1c23710061f2a6b0c8451035357e5778aaa9abb0be40494d5b8f3600726acc86b1971355e12e8d55953e2bbc4f84d538b6a24726a8c491091e024a6a7c89b127d353607680eb1a89352e1b687b11a93286c6a3cac515493516115822d1a1f343c0044d43831a102a6a0c15b0dbd34fe073836e9a7b08941b64d3b905223d269cc79711e934de38080749a6b10e468d4d3386760cf400e4d31906620e416885b500e934be45388a5012534b64cf8d2b80c2264e4b989929a5308ec17d4d2790d61ec24b6c96d001134963ce858f106d348e004806112da2b6c4c84d2186da2b3468fcaef1429347654f87ae9a37216442b80749a3316343a786dc9a2f0cbc214840a9a0723c46814d1588da24ca689c52d0ce934462c484f69a1f01fc4b88add133d34364cf807e9a172bbc5664d0989d6139c4184d078c5e18c400e4d0581f619e2681c23d0f95340606b864e99ff23e46394cfd873e33ee47c8c4499f330ec67bc3b1180133d667a8c970d1a320267ac6830d0e3212679ccf3199633543e98ce299e733cc66287db199133ce3ea87e719a533c664c8683196d33be0ae800b00e9) (ReplayFast.packedGroup 6 0x35f4591868f1a5d35f610d8d7d1c1137d6251854d8a9a37d2706c98315a1271e56d89c69c172b445698a349b0319fc1ce84a30a9a2d0c484890d1bc6262c5768e05167e255c6c089349c0b1fec4048e05166d378e4f88de28a9b19fc0868b050d221a4c5978b230c4a1c1c325864d0c4a362433b854d0e861e540c181d89c132cdc4068e05844a2c3a700c80d1b6537f63488d2f9b2a2cba20ecb17073a00140118021024626ec4c58a15083a1154697836c8bb324d42ec89329bdb1b9c20989209a5f360c5a186991bd910764df8983151628d44de8981141e26ec4c58aab142a04f46fe8d2f168e38244df8983146a26f44c08a0f160a2bf401280231c020d1c5898e050972115c58d832f1282250c20882f3083938164b18e049a5f34bc704cb4b1c0f118c1b64d2f827a2c1457e8025004634bc4a0894308ae1d543a98b1b01260bcc2068413086a0d1c5894dfd83360dac6fe4e05965e380e3a089429c03104c211841b16262c6c6ffc32f081537f64df8983151628d44dd898b15da2aac02d8b0300022bec6978b4b1b062d0c6f6869f165e256425d893512660b642ec871b1bf701fc0a5899f15ba27226f6c9c1130a27dc48689091bc7378c58783d31b21378e3e88025004208941328b3706161fec59f4d2f960a2bf44a0894310d21c543a087550ea61d2c5978d2f01262cac59d889d167e25ac25d877b0eee2314362881a800b037400280e71bda378a6fcc335085e102a6f1cb1f162e06ec6c18b431bc636446fbc3c31216007c21f832d1b0e0d7426c81e904da0b1c1094df591ee2d1a6f9c98b15da24d26f8c43f0772134a6f7c335071537b60e48b2f000a039c58b8d83168636446f5c3bf1bcb1aac4864de3968e23f45994de184c22c3a6efc985146d37766a387b29ba3151c5878515047a2cda6e4c32d077e0e2a6ddc98513ed36c63a48ae18b1a1b92002cb27000a360c5a18ae1163e36ae6c78d909b4714143254d8f879e36f2683c8031b8d2b8659381bb01ba2c1457e81c9165e22f45a58ddf1bc922f60cd805b00022bec22e8463029203c44e48add1369096e44a8940839b1c3c48e410f95c62b82002cb27000a043c0cd80dd00b6000457d8d831686073459b88bd161e368c1b68b1701e226d44b989c90292096c58f8d91160a2bf400f8d871b7e091412184811a0e024c29a86990cf1096e1f281bb160a009401084a30392363c597825b1bbe37844f98b131302283c6d74da3917a2c3c6ee8d90917b200c6d141cd9b062d0c59380050222043c0cd80dd00b6000457d88bd162e03c44d989b5136e25bc4b9897713b627244d08149029607345878db1165e07246d54db1804a008434f8de9162636bc507898113e624243e88260839b0f9459387ab1ba22d2c5828afd00b62c0c1e38dbb163e073438d8dc90b8a221c6d8893b04722bb4049898b090228346df8daf162537265818afb00fe222449d8af313062a8c3d887d1121536ee25181c9165e378c6c848bd804a00841b68a15131627c445e8b0f1bae098245ec36d143626145528a1513162a545278027004a00846e487b11b762c7c1ec890b101a20245918b33167e152c45e87a89b7707245978dbb1665379e34c890e9ba337446f34de18d3e2bf400f832d1b0e0efc1c58245048637826f4c3bf1219379e0dd8afd1bca2cbc0e48b1f0786120c1c5838f09ae0cdc17482489bcb1a7c3a087930cee19ec31785df1212154c29c4de38d3e0f1c57e801f065a361c1c58239046a378624e8d070e8619da6e8c3c703762bf46e88b2f03922c7c241838f09ae09c44854ddf8d3e1d043c9867b0f1e177c29685b912121fec30e4ddd804a008450a898b13e2096c1308d8f0fa2369458f4ddb8d32376631286789baf1f443f28b231bab1a8c4844dd388fa345a6e8c69f0e821e4c33b867b0bbe18bc484880d0a71373e4a88dcd8e3624d26e5c7150ced36fe19683b907153656312869514a31d0433b441d8ea61d5404943eb8c4e372a002c0dd0336043c08880051b7e039c1f587d1162e2c3c20e8b4313d70f1c485441d800a36fc0738b17161e086c06e8d9487d72c5c587821b037600940118d8316860f1c6c3838d071e2c4c19a8455163610741a38a0f130229441f589eb166d0fae1f580270042200c681850b0a4e151c591441d960a007c209841d082a2d1c58f891f124213642e0831d0e2201d24f5c05b16060094011800300022bec1a38a0d1316288c53683ef05be08bc4f489eb12e625dc4e489a10296365c03f4dcb8dea1b7a6cacdc11b2937263e88da39b462c7c6e3c3d9121537163aa889d0125370e22080749b830cb41dd838c9b7f2c9c0028b0f1b062d0c5998dbf1b762cba6dfc1c9163e0f646dec699121936ee34f8901162636e61e9890c9b6f142c33c4db593da293a6d9c3d3121d368e0e48da29b4f1a7c4844da1929e21cc48289331b272b344f6caef15d926e6568897b95a62b0203ec74b0cf9001610d80dd000a01f40738d93162d0fae57e801f06720cdc00e407d800a1f441f5821b021e066c06e805b1606000457d8b271b422d0c6d38b1701e2361c4da89b713722c4c4b9897712f627244d089ed029236bc506898b144601f403f82e107de105458f8a838786242a03ec00315f601f454182329b4f086c6d08b4301ba08946d38b369b371a6448440058436)) (q (ReplayFast.packedGroup 6 0x2cdc3fd8801167e2c8c4a48656941b28340e48dfa941b008c0108123137627044c5898514f227dc52a8a0d162625dc6bb8413168e248437386ab0dfa2cbc5958de18e2e1b2a32bc027004227c44fc898b130e2bb452b89350cae151a6bec9b5162d35de2118976942723c44194a0982b61b92252cb27141212924e4c3931219153622a8dc8894b2c9c34c84a51aee2c7a252c0dd02222c9c0128023004218946b686790e2a24342f58d7d130a2704509812303922cbc6ca8b4b0a9a12942318347139135f648487d10c4a19e42858027004227dc52a8547164626d46f08d7d162d1536285890915fa385c2a64dfd89ca14e22a6c9090fa2009c0108dfd0a9927264e48b169bfb2424400880d136a2cdc5878b17044a37f26f7c8871261378e1df890e9bbf1c5449a49c9877e2c4a088c9c90221375e0ad84109a5f10fc49041118222362a4fdc98913f504460888e1f163d04460888d2f162d36d656989f49a5f19fc4da4111964e19fc06e8b0515fa044422a836b08c62d2c704894312822cdc3a087550ea62cbc049868f113a2c8c59f8d890a1624246da880d161d0446089811101ba375c5a58d2f1bbd375e089867f01ba24246eb8957167e381470c4dd7822619fc06e8de30cfe38626dac0250042375c185825f1aaa1eca000c0011b15001642d8d808007120c6df4001800a000c4e480e7162e037400084551b922c4c6da8b1f0786288c1c78b1b07d2242c4bb83ab1b8a2c3c4c58a9f1bdd36d622a813d075225dc20983e916362bee19a840a8003000c0738b17000a272406e8afb072600045a58a01163e120c6e28dc9071e262c5898a9f0756242c6f78b0e94030e4c013802107520ebc5898b0f1b0e08f44858b370fa220345918def0a2a2804553400181ba001400180e7162e272457d83931b6a2c7c6e2898b153e2bb40008b1307562c3c525c90b1a0e1f444068809166e2c8c59f85150f0f21cc3d740018336037400f832d1b0e37246f4821b08fe242c3e88def161e389459b88010ff6090c5918b3f000225544a48b2f168e37dc21f878706ba249416782128003066c0138025004224d400086571496097a712cb0f04362bf401280210f5636641248a5703d2261c1ae89f9087e097c5a38001129637ee3558b2e9bdf1f4410d823d101a2cdc59185150f6537161c98a4f1ba22c4c1d58b0f1b8a242a6e8ca95149e27c401380250042361c6f4821b12161f446e28b0f04be366459b88010ff62c8c5998b3f0a9623143d44d99804e00843578d989b8b1f4401380211a0e20346cc8b369b6b0e4c013802107520ebc5898b0f1b0e08f44858b370fa220344048b23167e14544ab88730a8e36d44994daf90e61f4c3d84d838a2a196257dc0210046048c555c9c1130a27dc52a8a0d1b21288e23b8dee941f08f43e44a0d804e00940108d87077e086c48587d11bc209846e88b2293e70cd4246840a80b71c8449a400180b62c0c0008afb126a24cc399872b05ba37ea4e4c0e7162e19fc3458b43136b37a46c849738ea622f6454893e883b14b43e340039b06016c0cd800115f610741b380f1136a25cc4e48149164e001406e8b43000611541f48dc9162622f45048976937b24c44c0c9ed150d25de01280230042048c1a38e21137922f606e841d1686000c22a8dc91626000402d819b15f60d9c07889b512e627240a483e9136e25dc4d08b27160a2bf458180250046008433f8113068e283c4c089f3121a0f1c1e18b0f163e116445e807f169617147048b371bae09941858b3f04ab25046e2894280072d0c02d819b00022bec20e836701e226d44b989c902922c9c002800304aa28261c98dbc91870bd4049429393062a2a12ac0230042048c4de8981141e36bc589805d8d3237a2001cb4300b6066c0008afb083a0d9c07889b512e627240a58149136e25dc4d089ff136625bc502800501ba19fc0898d9f0cfe2d0c593805d1606000c57d8b1f1bd22c4c6d78415141a283c4c5898114462a7c5558aed14660fbc25c84b505ae01fc14985750cfe01745818e251696382459b887f1036230c18786251bbe19e412a8a089c4b1cbc441893a9b57086c6c3441d964e10746d58b1e8b9b17344984de1804a00843e8880d1bc1388e1e7890c9c432b8c5074dab9b56362a6bec6a31af9387e6c5867f1aef35dc4864e098cfe18946ca8679165e14b47044e1d95c62a5a6c0c85d00e9270e68f89f0933f2a444e1454d926a2c8c5008af6883b2c5c5938005033604f406e8b0515fa016c581801f00022bec20e8d810a9a115445e845f08ae2d2c58d8149139225cc4cf807f0b8a25044a187410eaa2cbc049868f05e62c8c2088d890a4a34ca2a6cb170a9a2c9a6fec909100e20047098b3f166e21cc499454d873a15345a58ddf9bfa2d0c33f8025004236544848b2f0fa21a3c5918807101a2cfc587896b04c20c2c4fb8ddf097515362518e1d0a9a2d0a70ec67f073a386270dc8071211386657e8d6d0c4a242438a86790bd6384c49a8e17929a255c4ac8b47167e2cbc40387fb0e0e14e4272864a9c2b21f43db4e1395e6260c50c836c9c23141c3254e0f942a37d65778a309b032c9c20e867f162e0e7406e836b1bea2d0c6c08b471a5e2d2c4a68de39ada243448487151be6378a697c67f1a5d35f66be89089c131a3c5914d818cfe36045a58d2f9212) (ReplayFast.packedGroup 6 0x1c4c76086250d32242446a8f051e113c3e7388f0b80ce2c241a4835711ea193c27585089e1324243fd8bc9178a20245d088070fa224341c9808301022d544a084551e122ea424b82251e1619e44808ba51b160cbc0818f0d9daa23d2785cbc90a161ecc552898514360db2784c08516aa0dfc1bb867911ea13c429c4f0580ce1d2c03187410e26029405180a11e0a23a448d84d9178a3c1c5ea83cf1ce13c1e47c8bc49e0b1d2c03180670e821c4c05180a1127a135421f8f03974a24045e24f01905a104277fc6a71b152bee5d68afb17513bf605280a311d53bee05280a30ff623aa4c1caa313062bcc4984ef98106019400d879d107223d419a82a89def0cdc1544ef5814a027c779c52d10021a8c2b54ef18d46243a777c1c90eed3bb63e8880d1dd72e84774c2250f613b9e30087729dcb255c2318e131c093b8e5798a1995a62862770caf31dbf2b4c5514edd90a222da76dc7971061261e7478987158d3b6653a8ed79522287276ac01700321e82769c4f109d6159a6adcb5516121e646ad429385262b42768c207068d3b3e18582629d9b0f5409d4ecb9afa2b32764c08100c602fc0af4ec781ce1972762c08116aa02ec0824e5d810a020c0328941127e247c48e8ec507ee0aa40fb81f91cba20c2762c08500ce20d441986d109ea1642761c90d097e020c04084351bd2125a760c0a50146223c42888e89d7f0f4c1e78ba1176225ac75ec30b11953aee0f788f49d73028c04f83c71ca93ade43689309d6b18d40ae4e0992b23822759c6fd0db93ac61e3838c93ef27dc5ce86b31d0d3abe209892293ef27dc74d4ead87a6242a755c7d10ff63a845e44ea984861f3a753c2430f9527de4fb864512413a960e48a0c9d47218c4914e778b261b926e6c45d1b9927de74389f71ced39963d088f493ef27dc3558bc093ef043474d8655018602045aa806312022e941ad80d1086a10fc322815d020a27dc5d84989931228ea4fbc1c90d5e2ed44808ba514aa19fc7328ba113ee1c5438b8e5b1779399603380651cca218c48e49f78fe201141d78123137627044c5898514da27dc32e826101ce086c6c38ba89d43145474fc87d0f5d3a7639089309d3723f45ec4e998c02257c4694e979a7e2e7274ac3bf065a0d72749cbc112d63a4630088c89d1f25ac30088d29d1b21f43d84e8b87721362744c3b51209295652a8e8791f22f52734ce690a8d3a1627d850d0a8d3a0e38a86dc9d03039c73ec45706dd39d63738e6989f2194252ace691742081c5d281fd0f4e39d473b867f0d5e1aac3598bb517822e743f8804511fa2f6473d80c30c8a39f41ae843f17620ebc0e481231382261452a85470a9614543008bc917a239fe3fd890a9cfb0d444904e7b86ca0d8421f8435065a2ec45d68ba9075e072422b80e706de048473cca1515de26ea73ace751cef1a645dc4e7587aa2e741e78bb1077e2ea448383930cfe039c35786ab176a2f043f88045039204844dd89c1131626145368a550cba197c2a587210a2a18045ee8d7f979235fc5e84e7383ea09224bdc97b137d39a60fe80a3013e39a45e488f917aa200c14283d31ce324045d2497195ba25c2737c86f1a5b34b403f4e6d81ce197a734cbcd1cd22f4443587d303fa19fc051809f11f224043d38bd5174a0f4c35786990d5609ec5da8bb91782086c28a86010f62195c2a24e6b8a2a18044648abd1a3b2bbc68e4e6983fa3992733c1c108c212ea732c0a3013e23e44808bd5174a20241e982849cc7105425c4d7f814a028c6bf4991932201824b7c7150f2125b64b7896c9cc313645d84e5f8906135a6d8c62d1b61397647a84f31c9e1b5448e493785160a3c36586c90282051c2bb85711a4511364ab845d126d112e226806f0895396e31386de839b39646e1885b03993966490891f0e22001272bc0b90205395611e82829b87110c6e14e5387820e22728cccb11721fa4679852d191d393e6a985909c9b24fc4a184871ab9392e00d85330f8e1f2c44c82469c7b38f47258c070fd6321a725c7f70fd2303a724cc990fa6326a71ece3d1991391e5e8895517b9391659287f11669390e22189209c8301140914e3f8d32329271ecc8d0fe2305271dce3919121fc46084e398fae1f646034d378e0634da71bc483128538d621f835e9c6714ac3e34dd98d3637626c0c1870b823602718c31d050938be5628a549c5b090c1c64e2b912a1f22714c46d00b5389e59d8845166538961ea890a9c3f1e5c3e34e1984360e3270bc98b14da19626fdc88f127d36465a18dfb1b2138263908e0588c624d26fdc001161637de3598d8a9ba31c8402d8dc58ee219626cccad314e1362e1ea890c9afb2bbc5364d77861609923dac21b0f692aae42e8a57888a247a500c447088a28024edc5150f5d17364d98adb13b5172e2e585cc949719241b14a0190b601d24d3c317099d25fe197842906b900060008d8a894b0dac25d411180fe25fc4d340019b22037425280e7162e00041c9811114022c7c6e2898b121a04345768dfb1b92120c5a5848108aa0cb4582876300b6252c5a3843f1bee0d7c0c181da941b18043bd4657953e2bbc52740019b2212940738b1701ba00040888d7d141a2c7c1e1890b0fa200840118aab024606ec0128dbf1b0e374422a84830436262c5a58df7153e292c5a38b0f04c227e44c38a571b32))) (q (q (ReplayFast.packedGroup 6 0x2e840e4830b040e12f451a8a3b15a628f44fa8a11152609941a381150eed2bee45c8bbd0e362f140328067123e20ec4318f1d08aa118c22e8afb17522eb476483351a76102278ec955014a027c78e8bc90fa621cc7a489350a162bd45628ac31192232c300830b176a2e84406856a9e3b2554486890907261f444008803176a2e841858e8f157a2b0c5778ac515da28dc02d8e0509762ee45d481c91e3a2e727a4c7d30f0e3b8449a4ee78d023b9a7a3cf3917493d1605280a310762114473888d17993d06349890495f71154231845d15f53b2e76589049e6f21b47948eb69df3142c32c4ef7958a2b0a6bfc7dd1af71a046adc5150c021512699c6250ce90d3e22e89328327064c1a786ab17a9342e439851515a337144984a9781ce0e747638463151f3b641b749a19d8a37222a1c0a301420f3c6bd434f869e064a253c9a100fd0d3e47b870717b1064e33f8bbd1316028404f806300ce1b9c5e087130c8a064c1a781310d361ac4359839317722ed45ea87170a862f746bf84a7120a23ec4b48ba5079a2ec2253cad115a62a2c7858bd1094e24fa2a1c6b317aa1a6c5dc87170d622ed433f86e712a2150c5e887f31cbe3c2a2a1c6e70e2e254433f80a501462a3c3e88905178a2b3c5688acd15c62b4c5778a9715162bcc5368773126219642a1886911d220ec4288a550f512a3e05280a311d621a45e289310fda0fb65768d0b12090d3e5e086370cfe262c3738b9d1e0e2f543578699176a2ee438b834f17ba2a3c1f68bdd0cfe02940518bc90a2a19645398a75158a2a445528af71a663bf447488511d562f32699cbdd014a028c0508083010a21a445b8931127621444ac845511da2ec45a8c90709ad0fb638b867f014a028c3738efb0ff621a4446890b11da2f3441d891b178a2d445d48ec714de29d45718a9114f62ab457b86cb103a24ec09e828707da11542068bac96a30efc7384a8f97ba1c5c041806516122d545e88e470c021dcc5458a89151e2b4c5718a9114e229ec57b8ec70cb21b244988eb7175214542b78869179a2f243cb8ef911ea20e46998ef6869f1a645dc86af176a19fc49f894310d2129c5e88b511ab60d3c5e48ed78a2a3a5e32c8a731cf72b1455287ae869f242c33f806500ce227c40187b9178a218c5d088f5123e01144808ba5069e39ea6adc4550d322ee433f8d5b17623cc45d48ec714ea3b5c74b4d5b87261abc5da860108aa1a645dc867f039225ac3ba8f37151e2ea4548848d077e28e45d68e6317492d4634c8bb90d5e2ed433f87d10fba1fdc4858bc91742341c1e38bb1175225ac79b44a790d222545e485150cb229cc5628aa50f5e1f5c5e2419381ba356c5ee8f410e3619fc5a880950dce043434d86b10d662ee45da8bd512a219745378a6d14ea2b8c5778a9114f62a1c5668af70d963c2c3bb877300b624c45e881690326172c43482e51dfa01fc3e889a3120a2ae425389df03953d066ad8bdd0e36037433f80a5014602840408b550dce2e747a08bb9021219745368a7515de2a445438af71e8a2f547a389591c8e2ec41e184d709b2115448d893b10d223a27a3c0a30142016c3bb845503923cbc5d84f45814602844a8805b0eee23ec22a81c9174a2ec421f83b9099d3d0e23689351dc60dba6adc63713161b9c7a18bad1e82356a730c1c912d21ddc72fc293120935fe3e887e10fe635fa6adcbb90e2e398471b8bb11772037433f808116aa19745368aef150e2b3472f8943070623d46ad8b9d020a005c00c8f449ab719fc35886b301ea2ed45ea8d5b12d224143f08bc89e8b07243bb896b127e2f4444a888f0f41397e543867f0726397c5d88f45173a07241d983af0eee2f545d0896b121620245e84f458d663c42730cbb90e2e037433f8b510146028404a808116aa2c145d481090d621acc094865d176a2f545378a6d14ea2b8c5778a91144a29ec5438a1d1e162f447608bcd126e3d141f7836f08260e7c7304f458146028422a845709ae2ec27a1c98b1286037433f808116aa115423e848d17622ea47a08bb902121c5c359865d17aa29d41cf8a91143a0dba7a0c6991e213cfe5488a8e9e7b02045aa80d701a2040a79dc6251a253c7e1978f1e9e73028404f83d50d663c6279bc6b30d562e745e08f3583923b1c799cf2d0eed3a5e1c983db1d2d3cc605180a109063cbe1e184d69e5b35f4543498b9e46262c04280810dfa1c1c3ac4f2b81022d5409280af02053ca64648f2795da3c965778abc9e33035c09d498b93163c64791cbd91e4323f45e24f1f91fe2e9278ec0a1013e03ec78dc3c902713c6604280810dfa1c1c3ae4f1790062e8272fc0a30142397a78ac86b0f5d3c2e4b286010d1a1dca782c0dd1b6d3bd609e86ca942b11544a04985930a20ec5618e8e93173c145e8806300ce1d043a58713178218943738f0717aa1a64486890907261f445e28901174a0f4c6c583bf1c462e845ce8ba9176207244b5830b13162f2477a8bb51e161804347891f0efa20ec4c3c987151d262e1858225142a262c4f88a31157a097425d87a308aa3c4c4654a15942a2a7c1b687b108aa3c4e43489409e1303441b14f0580c6019c3a0874b0e2602940518f05123e23b47848f119e0e2f52787c0fb1bb13c263128699100e24347878bc49e0b2f147828e8687c30f8406b83e29e0b018c03387410e96) (ReplayFast.packedGroup 6 0x14fa29bc0410a6d14ee020853a8a7b010429e4539808214e2029c03b00a5188e05286228c37029430d461f814a187a30ec0a50c39036e01580da864f028c193432581460c92195c0a30655076605081d8809f00ec02741df8142077a028c03b00a135ae15a8d6a83b702840ed4d5d80823572081c03d0205041601e8104821300f40844107807a041a125c03f0495091e01f8246821700f4085432981460ca210cc02d0431077605081dc849b00fc1264249807e0922284c02f0a11085e0168216842700b41094215805a08527ddc0a11f753dc62d88f70a00f1a2c7635005866a3ec2801c1c9075212e2800c07308a53ffe2c688369ffb3c9c4994ffb8bde17844754ff991ca178c4764ff788aa24ca7fac58d0f2e22844184ff38b1a17c27f8c3991a7d2ac65628ab09fdf013409d4a1195a62842556cae315593fb60bd84d29fd706c42054d81923e36044904fe990a6215403a4fe7854210224cec99d00fd3f9616282aa9fc715242a584dd0a013f8617282e306d93f7e39389349333018454289989fbb1cac32c47898f1223b27edc8e50b7623aa794c9490c023ca474e4ac395862b145464fd981ce0e641b88ed90cc13f5e717854892e325c40044993861a01844c98a069427284c2044a439596290a7eac42f123d3f4e40686bb12213f46406890a9f9f07cc0f884089f9b3c9c4654fcb8dce1dda7e4c2c108113f1e11587b09f8b21f44984fc3854e10227e0c5250ce93efe3a589469f7b26ec0904fb98a163ee27ddc1a502f6076a7dcc5f30ac93ede404890a94e32b4c538865c9e4b232454fcf25153d3bc64068ef095472bcc43987d315453ed6406890e9f67162c27b4f0d821e2afa430c411081205fc698485f90be01cc43040bf817e3c32523cadb148d3ec611e838895472b4c55187b09f5f1fac75e4fad88da0fc27d5cd1512663ea622e8c3a9f4f090c1c84fa580e201bc4314fa38c4e1bf44908df59cb61b74168817f1aa601d2547c0e7151e3e7224dc1b3036e35b224cc49b011a1262536c39d03923b1c25c8df514d93e8639a89349f3f3ca468a4ea78f363a9a7cec0e70d12197a7cdce7b12653e665518ad315e624ca7cbc11f023a0724606804519093e5629b85df0bda239a7c9c2f305553e46388870f00e93e3e385870d00e93e3638f877b0b9219627c5c07100e611227c2c3c9121935460db849c954b180443587dd107e2322332c5bb0c3509563328d5104aa00f401f808701122c045b08d87154a39640c9c43f03252a967c28255170a00f401f8d5116c2361c5b28ddb16ba08947398b710fca250443487b1154a2b1450d8d9b11aa247c21f843516da2da47c4c39b1f0f115c1b64ddb90123ab26a8c901170209567bf866504aa3dfc3328d510d32376a7c2cf7f0cca22547a48d8d0ff625043aa866b0f9a230e01f88c29f0722747c0c48f12813dfe3a98d4e9efb0c6444e88ea9bb7376c33286251cb23dee015802f0c9d39ce3518e1a9bb71994739889b113a376c0498755128606cc6b64f6985921122739cd9b0cca250449f87530eaa39cc3a088071ed23dec24980931bb700f40208dda9ef7125c17588e912363db47bcc6250d3219327b4c8df0c363b0e2dc891c9ce7121422084430982024c580800500ea24742dc88e88ccb028c0528115123a2f147bc8f69127e250477d88eb101239c408a8921010602045aa85431d86125c483866d0cca0cb41c68e7311e93de608a8921178a10d47384f77892a1d544a14f75836619f27b9c17f0dc5267656d899c9ee3139c2c94f6f99621abc6414f6d805606240024a01966a28046154f6b805600bc3284f6991aa366a7b3c89517a13d9624683909ec7150c5d24efd900e3bf27b0c30b11a53d7e44f893e9ebb0cd447a4a9995a62a627adcd990cb1045608a86fd1e4526fe56989be9cf739ec57a4f59905e1b92529cad314a53cee34b8f3a9eaf03441af4a1f947a287a7aac50b01ba19f27a9c82f08213d46439886d17921e5c5e64f4f8102018c7a6c0bd02b93d2e00c8533020619f208acbc5022a3a1a7a4c895127d3c766a38a729dfb029404f8b55010a15ac2b685030a7d3bae6c989309d7f0cfc47a49f5814a028c434887d11d221445e64193886a125a08acf230e0e2f045e2819313161b9c08a8bdd1286242449f89f511aa3baa4facbc517a227d44b58afa93eb24fc4a1890d121227d44348bc51d7e20ec775c91f1d8639c275fcbc917a224243e8890d178a3bac77e8ad315823afc7384efd954624045d28de91dda2ea2775cbd10fa22ed4409860107b20f744648bb1173a2b0c0e4868f158a2a343be49f597a221a43e88455178a01940338801113e2ed45e688630c0220f448f8413097e2ec44b589f511923b7677b8a3695db2bbc57689309d9324dc40e41159e461c1c5e08bbd0e36249c0c986e7022a2f4469d8d8d17923b245d8895912622bcc5768ad315de2a8c5438edd1dd62ea478e890c9dbb02940518083010a3bf476e88ec9dd71f444048eea9e3b0f244848b9d100e07245da868f0eed3b2679185431e0534ee05280a310d223a477d8851179221f45e64115978a045457dcbb11477150c738411592aa2ef438d8bc515f6104c08a8ba908c638145768aef146224344fac393097212dc0e4830b173a0f745d041159bd224344848ba507260f241e387d1173a)) (q (ReplayFast.packedGroup 6 0x1acc7c2509d828e348a844c6b32111426e3008548a13320044845097813a02643bd5095a10e1c443878d1b2127370c48f50918d762432847ccb719321c5c6544bbd977a00540088013147942361858b2ca117287c1b6508987b62432764c9d91abe3b22423c195015605a40a442bd908e0af2843c91d1242110c68d5085866e0922841c83b123917360ca8141028e072c2e680ee949b072c4be89de8a3f00e42e7851f001300245265081984e1c5c612507f9a1a280c2bd507ba0f641f4653872b192d41f638d8721192941ee6618ca50e2e32d214dc29b106941e632784e50cf141de3a98755002941d62f085eb0ad541ce82b84f10cf12186153886091cf17fc2fc8d2c8ab315642ae88e6a0e3036421e835ea0df039c330506da0da30041da8be2a0db0e941d18bdea0d731244228c44a0d306c40af50678356076a832c2f305ee07ea831c2410f9d418604885e720bf20e45a982a8a0bb1fbc730505b8bd6179c27b5059810e022c3ac5057808200f433c505597ee2fcc5528be8a0a706d408450518bc21882827c6891d8d41360e48778a0972fdc7b08bdea09317ac29f503b9f5240ea823c45d08da30ea7d4c93520723ea2822cce1108a333a821d03918963adc624504190d6206a81fc1b102b940f64fb8bc4a077314c7028c38a02b405466d8845199140e62368934a06f18040228548a06b17bc45a9033811a1d7a818c02d00560d823adc79f066223d23abc75b011e1d5a817c08b010e1d7a816c6290f3a23d2815c1b5020940a676c8370a04f409c814868d0d262fba814cc850d222fa2813ccbf17f21a3c64750258a0e15926fcc5030ac92e366fc8b8ca04706d408550218f321f1a6accd591975407e3f587f51995407619888f503de0d7280dc35f06ca0cc41094053813e014a0f3c21d04020a3c1b881e71435406680b8c01073a2f7a80bc3af07362f8a80ac83f1092331a809c00b001a0cfa808ccb70d222fc2807ccb70dd632a2806cbed01ce31026fccdf9192e1a2c5f7500b8c9e062c3254f4b866618ac47a4b7593161bec5ba4e4b81fe0e2a6fcc6830d222faa6d0ca910d062b4a5ccca3d0dd62a425cac4e70a0a2e025b8c01706662dc25c8c7c90f9e155440a4b8d997e32843428bf8971300b40158364970b010401f87ce970320c45a9886696fb1f4c6084b79988a0f245f84b758da21bfc5a9807496e303445b6c36106be2da6166821296cb189c2c785870da214243254b618d5e2d76400890e96b3115c1cd84b696ab163c27b4b5390620b1441c4b4983920ebc25e4b2d88ae0e6c112836d1623383c25b4b018ef22b0c4694afd8f32392a577c7db1b412b8e3178f4a95bb252c74e47878fa61e1a00ecb4100392b4e5948ad295972c845654ac596322b1255ccb4915712a465988a90950b2d145424a81969a2a0253dcb3d14f529e65928a7894eb2c5453a4a65961a2992531cb3914c5298659a8a6094bb2c4452e4a3f963a28fa51ecb2d14792b6e23b8df881272c240494a2f961228ba515cb07145500ee014803a80632bfc0184a25803e2892029c02900a5013e014804e80a300a40284049812e0122023c097008d012e04b804a809300cc02440478066011a025c0330095024e5808092802b005404940138026024a008c011012500765c6801c95a72dd400e4acb96da0072562cb6500392ae65ca801c95232df400e4a8597220072540cb99003929ee5c4801c94f32dc400e4a7596c20072532cb590039298e5c2801c94c32e0400e4a5d96ba007251fcb69003928f65bc801c945f2d5400e4a2b96a60072044c0890039021e043801c8083010400e403f807e007201dc03b003900c6018801c944b2bf400e408b8116007201ec03d003901865178060801328bc004407f950a01fa4cbcab9132d25f655c897c92f32ae44bc4975959625d24f2cacb13c926de56589b6935f2b2c4d7498f9596263a501cadd14b927fe56e89fe93fb2b6c4fe49e795b6279a4d9cadb136502b656980ac93c72b8c53d49e195c628924e7caef139d26a657789a893b32bbc53c41a3947a068a4ebca3d1455271651e89c489c72a4427149ab952226aa0bcca9102f1266e548899a93ab2a4454049d3952229d22d6cac50b590af656282bc83cf2b140f345db94ca176a4e8ca630bb516b653085ac89c728fc27142bd94060af20f3c9e303cd273e4f081e6834727640d149ab93ae068a4d4c9d1034526964e981a2934727540d14179939e05e2056c9a90159266e4d580ac80ff269403f4997934601fa030c99b00c126564ca806092fb265c030400992fa00224bcc979001125d64ba80089acf1e7c6b34e4b802a392a6a6c0351a99351601b8d449b0302846c04f9580823e5205fc0bd017d3d2e00a8f4a9c9b01047264aa592be2a9277ec6af1df93f4e1ee8fd29f4f0cdc7d34d69808235a2188c09b06210c3e04d830e8627026c18941cb8132072a063c023018d0c3604d830c8413009410440f1806a03c2077c03501dd08c601b8230845f00dc1174233806e08ca28ec0390a39148601c85208a3f00e428f44ff804e13fa280c0270a01180e04e86029ac71e6c6b1404980420122023c021008d032601180c88c0f02743034605813a1812025c021009540261e7897e8ccb02943324dfd808237f275cc8031d71395e01e8e568c430294310453f8082) (ReplayFast.packedGroup 6 0x3c006800b127e250c17c86ab092e2cc404781b3236e2b4c351867d0f7e14e28dbc1c9127e21a41ce87d1001e003400580e706de286c50c8d47146a12e44b58b411e92201c8db8a62a44b077c0ec8783244706a44a1521f921a00ac014800b1ade487c3539023026248860d581dca43f24fc4a182f9092e06cc0d48130a43b2564390903aa43725ac77351a38d2a468a90cc3d5242f035c1af486580e201bc43252158cbe3e7678e87b28953089407385150fca01147ce8a7314ee36ec4e28a1f04c604842548372a427146428d8d0ea423111422380749ae7247c48e8445088e35ca907c43708723e4403a920d8b7e2472905cf730dfa248448e8437087216fc03a52098c3215aa903c4e50a7d48160738bfca4072404667520188160b0c20851ff883642328fecdff081e0bc47f251fb86161fd446851f986de478c230899c96cb189c8dc86f522961b7c5b286e2a3831c1c48e892105a2470403a85bb0f161e5426691f7835607628e0c185031247028fac48d081113fe2cd84fea3e72f040098011152147c632a87b304360e241c68495020947be1df8388a3cb00e469591e4a3db2a7c46551eb8ea622a44a351e9835a040a8f3c7990f3629ea8f2c5d5034234328f1c36f05c20dc28f0c50d0cbd477e11e83c70501417e478905ea3bb004c00a803c9bdf1cbc6f751db805600bc32951d98cf217ac6fe51d78d261a2465051d58d56367a8e9c72f126147463958c98a39f02bc06d51cd864223a28e5c7070dea32ca568c8790a222b428e4c7e7181d471e09091c5938a29da8e1c2c9064d470638386530f2a1e3c2f085b71212156c30e51bf85a211228decf790c9e1c148ddc54f09ca14228dcc6270dea193286fd0df21e146de4ed8b24a33f0e9c8cf51b59dbe276a8d9c9311d6e21cc66851b194ce180a220d0870e1a11028d7c033006e2dfc1038260a35b027404d88d088df11bc8d5c87b1265469e8848207178546868d391a0a35300ac01787070ca5469e05080a513161e528d2c707234718943264441a10e43b42208f8ea34302840528792a33f11748cf90b11269467e20a90c2a33b31d479d8c6ca2831fec48750c5875e4502290c68f0a41290e300868f21ba43143bd86f122dd14062808a431329466e18388d285c70b741718262a3330ebc0e484baa32f087c3d8519589ce464e2d88508a323452c328518f88ba44ea8c6c98f1329462e4c48a92a2f345e42a245a98bfe16a446451898a1a19620bac1c702ea1dda8c3c6250d2e192a8c2c69b0c99460e31386fd0c9946062d886e2a2ff1894313907a9cf7221c2898e7b1bdd45f604e88e6a2f719848bccd7d149d2d7635d8b5c9e3703ec3538f1a9a271a8c689517793b22a1a8bac45d215f1054857517388ba24d28b8c77b218e45be0df8d2ca2db177c30f516b9ef2452c72d49df93be1b728b4c635067223d28adc6ed22b5459e22e9165882a400a8b1c5eb0eb905c634086011dce05c43bd51618bfa2104464515f866e45763cf88f4a2b7050436551598f2e189c37e88f50dba0ce419b858f1709455e0228546a2ab452c37149df83621b8a4cbc1cb132e277a8a9c77b0b461dda8a8c2450f9d453e27c90f0a29b037408f514b82fa02c406d514982fa19428a3c3f1228b27845194521808a1524290854aa13700e4019909b16dd450e2fa85110a91450622e913ca27f16bc30d513d883644ee0e484b8a2732e940088015002629d289bc6250c9d44d60c3813aa267004c52e513180262a12897cf3f0eed431637790c4a25b02a432e512b90fa3352894c5f50ef5449e0618f78a24b1a643598bea8003008c0108001023d448e0ff8d22a24302ac32e511f8e6637146f745cb8e4a172a875c6fd123a248431390eb1be9447661888731859446e617886d186144663fe841ca22f32e488ac87d1975444e65e886d197544460f882a89b97285c578836f126a03746e5510f98fe115c628510d8d4e3e12885c6a50a5a19e2884c09701360992883c2dd05c609722e5c5cb0ee544163519098a20721cc63a5101999221b466350ff98ee21b463c50fd97e23264872c3db21c943ee46588c90602239a87cc79f053e20ca87bc0e717bd43d60d584d4a1e70054008803ea1e301142a550ef909617fc46450eb8886370c6a985bf0dc643ac3284df5924237d448e50ed9a36247a7d1c5e71ee13dce37e8921123a0b443138f6b1f463dcc0c480751aa61b8c875c0b1207d3dce16886270dfa3dac32686510d5e16fc284807509ce3dca874c86d1a29439e4eb8af8a1cb1a9c48650e3997221cc65e50e190e6345286fce2f13814376300868f0ee5436e38a80dd1ad943665908bb118ee247c49087111a35148626e85209e6f20f43008f36a1af180443688c8a1ab2f1c5c18d2ca1a71fe464350d1808a072409050cf8c4a1a6c866c0fb0ced432e111821f1a1d43264c890c78dd243162fd8772a1870c2c25b423381f60e2a0f1c26504c6078c11950c186162d2285fc2251d1942f666d8601191542ee79f8772a173289c53e893707dd42de7968ee6a16b1dc449850b380b6400c858c98915f142be18583a7096d42b61ed8910a15711b41b750a995e224c2853c5ed0a6d42961858e8ea1470c04468447188e211bc69650a191e20e2a4d8cb4517aa425466e497992f226c215ec205082e0c1414582bca13f)))) (q (q (q (ReplayFast.packedGroup 6 0x2c8458c8395003e003c006800b0972398c2099288a26f1a6c89b528d80da4a345865291854a1042947d18d008d4a3634d8f7aa5171eec47a5289881628fa943c2f9093d024e1bc8b211632007c034800f001a002c22a84571286250451f87450e8e1cec0495285854a123c20852838846253425b52818556103a230c39508c203b41b751238406448a93fce0b097149f639985110cb1398e1ca84571cc546a64368932961301b4586800f001a002c8d48b08a4e31c5449f51db834e042a834c803121d01b6007800d001601b49244f6b801e00340058f6b173101b6005800d001e2c24007800d001601b49364093a0d2024c179841080db0de4590806d1662072458c8395003e01ac034800f001a002c32a868501ce49c451e8717152e19745a68a771b32287c545836f08aa115c4a18941147e17bc834875908220234155888f104e007448e896b1f9501b6005800d001e49a4584402f80d200bc015806d0c9e476c3138712a4f7047c73c8370a4f3347c5435277900e244293ac2470f9d49ce441899c88eb11d4071836ea4e300bc01586fd24df189c32852358e3624d43658455027a102a516c97d1459391601780290fa248d472251a98d5a46a2936cad324d71a647bdc6251ef52c7658e846d0e4248aa934c6ab23513dae3138f6aa4cf0d8425f83628af3137c2bc5265943e0dc2931cb0914e948ae342922aa4b7131c3c7525587b635ba91fc0ed0cb90de692a8b15001e00340058379150a003c006800b24b648fa92ac00f001a002c9248379801a002c0078379003e00ac0169254a4c346a455c5257844a495c6a5525f88fa49762178408a4b7007c015802d24b310fc1b15257803e0e4c1cb9031162949561e78360a4a723f455c525188521022927c6dd1731493638b8ee682df12ec0b784b6a4971a9433b4eaf90763aba924c8fb15090fee1fd82a8a48f48fc5424ad18e662b42922c73b1285490e38b921aa48323e4542523f91ee2ae291ec2a510653dae3738f6a803f003c006800b003e48ee542923791f22cd291ac6190ad948ce0db81b1081948b63a28d4ea44f1d1c0495223a442488c0ee521f913a226c049516d8d3e388a83fc7c70f962264123401fa45a007a809c6a719df0f744864b898616097259ec30b16b1007e005800d001e007c91d8ab8961323fc55c401f91e6007c7b54b078a2a3c5200fc70711e600bc015801f0c9d2bfe09d81370703069c0ee401f8cfe0e0400f8b4d16522cc4005800d001e48ec55c8cef24661b9c37e86af0d6628f45928a6515fe298c28a8d8314de29cc6cc89e31a8e2a2c57986c90ade2c244aa8b41121623c4007800d00161f4474b8e9f10d22c1a584c8f1001e00340058ee712622d04434887d160f29ec428883095ff33bc5838aff001e0034005890b0fa21fec4018b35003a29744aa86011dce2b440228a8b15122a1c5298d9913c627b48788e850cba1b2402d89311d6e13f407282e520fd0e06594801f169a2cc4005800d001e48ec55c8cef11e63dec359867f14ca0e041bc47b5920229d2255c56922da15b21c0c32d079e2c6454b8b20803f002c006800f003e0cbc1bcca7512022cd200fcb292466002c006800f24762ae425588f3003e25042f78381113e22ac44a8093036a3dec35785370f6a0de448587c1071d0de64788379120e1f2a3dac06b00da2c221c0c00b001a003c91d8ab9003e25044348b29246612ac5988cef11e6298c1c081b51ef61abc33f86b3164a29946c18a77143e1ed458c9013244e039c1c983d306e2089452e47b58cfe2c946c18a731a8e145459e890b071e1f443da4b3d964a145433f800f001a002c1e38a5d1c8a3a5a1c0cb29001e002c006923324762ae4255801f128217bc59e401f965248cc005800d001e48ec55c84ab166233bc49e81b717120e04531801f167b1bf43ac401f964206dc49e8455163a1b9c47988f1160e2bfc007800d003e002c048874f20c2125c51e8b3d065a3dec3578a750cfe2c9420a8d831b3242e21c0c1b711e2487c04885eb092e0e043e7521f91e2003c04982f50f921f3c4008536895701ac036893f12860be491a84ab113e22a444a8093092a2c2690f8863123d12ae91a8b1d12862e24590893f05f211545988cef0dce23cc5838aff001e003400f800b14c62c2451e8f7b0d5e19fc3598b2514ca14546c181c91b322a2c90d87771682223c44d8b3d012642e424a84ab151e2c6291ac943127e0be4035806d09220fd4049891f113622944314cef91e6003c006800b0e2a1c8438b8b4d147a24fc4a1923505f22c242488403247a024a584c93f12860be44798b0900d601a40369237092a024c677923d8bd21b9291bc943171224fc17c923711e6125c90f808f035e247c45888250dc92e2623e84832026487c5c4523b91fa2cd291cc47d128548d6479800f00da1c543908b4d127e250c44f88a9115648d291bc8f3001e01b449f8dfb1286227444d92358b26024c0d786e4a46723cc7b55231909200725c4c3cf171148be2f386e2a43f48bc034800f001a002c8098349243e489c532522f801a002c21f842f067d48b647986991ef5489e8098b1d1632003c006800b1712243421f867f1642115c1ce92270e2a48ac34c8ad2a457039c1b78a1d13a63b1a914d18b0971489e58c9013171210fc5908b1d08ae104c485890d11e6) (ReplayFast.packedGroup 6 0x21c3838a2f0e1e424c0ee8acb1522022c94f861f0dfa28f4373801d007a010401d8717255a29e494c86af0ad6203452e830b026629940e48685075e1ddc5498989097a104c48f50938016424a956c00b123a1bf451e870715221c5c373929f003a23c401f8041145e1a043008ee715162a346cc8ef71b06298c3e587cf0fa2200c43488d11192298452e883d061629ec84a8acaa55716c42c843fb85860fea930c2c906511f6e00588f1007e01043e887db24c14aa634c9056a53f4a7c48e52a782fe057294fd29f14c14a9653a92a39202298294fd29f0f694a8653188690f9d4a7e0058a2f1f22111472c529d8e0e247294dc90511ee23ec55c8a751b020cb4565839f1589488e0059222a53319243228564a52f0b04154523d801648f2930c7cb14c536069308d81087e34bc48f923b05964a362e08862a4c310fc490800b087e498426c8a2f251a43b46c08087123e170443182cf06ca035c38381daa51b002c517806f1f2234ba936c43f030e2482935c18309a949a60c381da9b033604930c3cf249148ae0c0815e9b0328bc21f8d8106460c8448f800b000a48ac80d4d81801610fc6c084d8a4af1e5c3e75249a44e2a1291ec86910e62e14531523b801628bc68d84470e22248291bc35f06c60f4c109522b83162482913c8f914c1488e33f8da111e6415a220c00b0881487e3908772a3e3184c2e145d58cbe175432e51078446441c3d84d23840a080469151df81ce04728dbc8070d6a2422897c6b5213140c635a92769ef720244884f6b8f2e228c91e4e45913e250270cc1ad02092d363958eb6968b235c3c84b418fce241259cc7ff141d2cd638b8658805314e433e401f828a116c0d1400f860a081412e400d9dee3eba005c00b001e003459a87b50016003c006801f166a00a41df9240966304041c84b2981ba3862592c72b0cb92c863958934963b1c5c32e401f966a0034005800f003e1ed258ccd4723e12c5628a9214803f007c8184b0d9006477a584c6dd0db317bc4184379914a1d3c4a34199832e066449a42e185d60ca212cc1d90f25024e78e865e80db0bd4124406b821e28ca017c6d90b2100b6241894080570b8416c84b680532cd4007800d00164904017867f161a00a458a837916422c6400f802b001e0034005802d06c20d8c1e983d508262974532806b003a0c2c12c845508ae118c0368a3f169a2cc404981c912d62ae44a184bd1ed61c548978a3884b3003c006800b24da0de4590800f001a002c0148b15003e00ac016836107a62974035801d06160f54532836308262c3458c80e706de286451a84b5096e07244b08b3124d22ae2035c00f001600340148b15003e00ac016836107aa29941b18b0d163201ac5a68259157210d49358b29163a49a45984259801e002c006926d04b200bc3908b3884b30de4590894d1632118c007800b001a00a458a801f005600b41b083d514ca0d8c209802f0cfe2c347028af315f236644c484b903922cc434f8ec7165101ae00f837916422c64035800f001a002c12c845508ae28fc4a08f831286487c44782ab0362104212cc00f00160034936800f001600345848a6300522c5400f802b005a0d841ea8a6507a62974017867f161a0de45908b1904b22cc435a84a916490966007800b001a2c245318b1900522c5400f802b005a0d841e98a5d044a2c341ea8a6501ce0dcc50c8a35143a267c1b18413005e19fc1bc8b21039212d4090825924561c5449f886924ad2c260178b0916731aac5984b0996322c3400f802b005a00a458a836124d62ca4007800b001a0f545328b091ef63d22584c45504b5024e00f802b005a01a621a8362805f00a458a837916422c6400f802b001e0034005802d00d2115c51f809306c610d4017409380d201b658c83791642118c0498b4c80d32c340148b1506f22c8458c801f00d601a4015800f001a002c016806d06c20d8c5848b4507a6297459c8ab9089e258c4b0894d16622d045a68d8d1c8a3e0c531925710d224fc3a292269673003c005800d003e00ac0168029162a2c34036836116122d141ea8a6506c6104c1bc8b2116322ce4598895912d62d345a0825512122ca48db8f7b8e2a48aa59ccb0924d22d12584cb0d00da0de4590896916112c360148b15003e0e4c818406d80522c541bc8b21003e00ac007800d001600b45868a1b1432351c51a9237168a0d841b183d307aa104c52e8a65097212dc18581c916822cc40368e45001e002c0068d8d14c61ecc007800b001a3634531926b16521454484880714f12c36007800d001648ec58c836f00522c5400f802b001e0034005802d06c20f5453280e71ef62b4a584cb31001e003400588f724c101b60148b1506f22c8458c801f0056003c006800b005a0d841b183d30826297425b822506162ce46c68b4080530de45908b1916122cc49118b4d12b2118c0368b0d24922be44c48028a4932c649468b2906f22c849118b4d161238245984b0da51a2ca45848b3124462d341bc8b21252a2c62036c00f001a002c924806d0d662c3294aca1915e63822949c30b25131804468402996322c240368b0d06f22c841ca8069005600a41b780dd026606ec0ee81a9034a4a22911c06d161a003c006800b24461acc9245223a51a2c240368b0d06f201a401580290016488c099810b204606cc4a1528986f2)) (q (ReplayFast.packedGroup 6 0x28bc06892f89c8f1f7474847db82b61b8a25fc7db17ba24344848115097e020c0408065010a019c5e28f0317a23d447908bd9123a20ec43187971c8d3c0e484811511de019c78147db9212045447780670fb62f44781c8071dda192a3edc7db1e453bb627585089c8f4be45e28bc911720f3c1e983bf17622e844098ba91f5e2a7c77647db9172243408a8083010201940338921123a218c41189411e060efc0c944bf9e422f647838bd5022a248448e87db10a2208c5e892f7121a46845e08e4712d6250425f8bb0a5ef1f6c5e28f2117b23c1c5ea8115123a21445e88083010202143558bc112d64bf23edcf2117b2045448e806500ce1f6c4314eab8fba4b1a3edcf2117b23c1c5ea8115123a23bc3ed88d5121240f43578b190ca11f6e7908bd91e0e2f5408a891d11de029405188eb100e1f6c3258b1989d641623edcf0717aa3c845ec87db17ba09545dc8d3b1792028c05288eb100e2ed428a87d1127e1c544a08ed5178a045449088f10106020433f8907120219645d28a731e722c640c94d3b912a3bea3edcf0717aa04540338d3b0f32363481e88ef0d5e1f6a69dcf2117b23c1c5ea8d3b179a249c5e28115123a20ec49088ef014a028c041808100c602145e48ed5116e23ac3e88807176a4bdc5dc8eab15422ab4480881b174a15bc21a8f3902ba2e7437192c70e562ef297bc0830102021497b8bc112b24bf65d892fb8a864be64809138a5ef1a7c8d052f58d564682979cfcf048d02ee05d80b911e90286050809f01024bba978c8ff227111ce239887b127149f66be927ca5df04ec09c80af02154bb606b864ca5d715ac903856ca5d311dc974817d1a2d4ba61dc835ea5cf110c4c552e5901227aa971c435065e1022970c83d1035464e6849192a5bf30e463490bf18c14b7657c8989096d4b6e1c6806d07154b6622b8b59228a0fba96bc2a7106d4b461b0835d03124b4296ac32f06ba4b4e218843300e94b4616880749577044455d52cf86760cf456251ab85b646aa966c8031b654b2e1e983d5009d4b264ea8af6a58f1a2476b52c58c4a1a6432552c38b82063403a52c1865e485a95fc921123a10e400252bd9316111c49052bb84761f2295cc755256f121c4a152b5915612144a052b39752004c008801515890b7619883332551066649985d903320b7468652b198fa319c7c38c4ea55f0ccc3cb8331170a0cb4197905f0b6a13b43e387cf048e4ab63ff8866804f009c01287a8a5431f243e3852704860102917c627245e396a94fc0bb20554a6e5ce8013002a00445325249872a0db2920c18901b5488e6118c31184a1f7428a8e97242321ac617520f928640ac1c84f1f822a3c7a905cafb06da0dbc11280e717e53a4e5ff8c2d183a30c46108c1f18522cb6185896b16592bee69e8c9a805f086c5e28803179220345da880917a2241c3e8806500ce219c0178e9315f500be08a880900ca019c4318867124209b440189070106021449f89412416483c126801b03e61e7c0f88839005e23d2907c06500c6120c2468448a417020c0408193046a0cb41b0920b0f3a0344517520b8c7623d2749c83b10d21ec476f8ac11bca3a4a8eec0a3013e09fc483827aa3830c246964d738106020404286270cb21c5c5de400b801635ca8d9c00b24154566005920ea1e7002c90850ed80164772875c00b21d942560059094a127002c8e04df5801637d2843c00b21e541ce00590eaa0af002c8ac502f8016421a430c00b10c1022600580889fd3002c8174b7580162dd2043c00b010d00f6005803c8117002c045403f801600fa7c8c00b20ad01060058040970b002c5c24f8f801641ca78fc00b1f2139660058f8e9b87002c7f44d3780163962002c00b0009073600581cc9a6b002c6e14d31801634da03ac00b00e9346e0058d309317002c68d47b5801634d2237c4ed0ec6262c040808511e614cc3ac86e31e9e0ff478f892117b10a4e0c68181081900363da800d08de23cc92486af0d664164490865103120a4a82cc5bf0a111f6e28486508f6b002c006846f11e628bc32585bf0a121ed40028d1b0fb624823dac8f3001a193453080d90f69239e39589308fb70b4447988631f4a141c32586510d620a4e1a880da801b2984920800b0e0e2a442378a2f1236396400e86fd007a01041498a791b1241644738a3d15a61c5c38890ed14f6298441d808901161abc4849099101a298c4588a5d10d624fc4808a8114ea46cc6c08af5001a2b2a149c00b08de28bc530891b1cb200743838a910dfa28f4373883b0fd20a4c56990590e2e1f6c473c96b12aa2b2c5408d811c6e48e419f47db80161a0430088f1007e01043b98a8b151a366477b8d8325422322149c00b11e600f4020867d20ae4aa438a867f150a25947858293253511be00588f3007a010494f801d123a1b9c3838a9121262a144b287db24464a6c56b8f3f08de2b4c33e8d890e2a3c2c53c446f8016424c542929f003a1f6c48e870715222594911929b15ae3cfc5668d7d13da022c387861f0dfa28f45178f9105661b9c01e8041007600c45158a250caa1c5c82c8b1d1e161ddc3b98a790376065494c92ad14ca07240e28ec71596239c56283351c6e28fc2378a80a55b1ac40995093923a1c1c548870f253e0074517909315964aa44b592ad15a54aa600588f325514ab6005891d0e22) (ReplayFast.packedGroup 6 0x39a2032c0651d35020623e894080cb02545e880a117ba04547608921013e019452a806780ce23e44808bd5174a4cac1ab890c80cb018c5e4809517a2027c5da87d701422f7408a891d10763b048d08bc10106020404287a911f213e45ea806504aa189c5dc8bbd0eb21c5c49f8869258d027e04f86af1d0d027e04f89091d0d027e4038e86812b3a6c08a88f917aa39c46978bb1005f46845e0896b039202845ee8115123a248404a84131076018c5e487d31172020c0408435175a00bc5d4819308ae250425c8869146a28dc50c8ef71a7e3ebc4648bb9174218041e98ef1176900be0508bdd00c6043425f832d077e37a447a890b013e361c01782698d5e204a04ac10d097e0e4c485890d012a2ec41d483af073a2e945d08ba9005e361c19688f5013f19a47624095810602040428f31087e2ea41cc913880c73a1c031932d1769018e0318e9a80cb192c81e865080c723e45ea8063013e222c5e889a1176202545d08803022a02845ee84bf00ca019c490890912162474431889f1c8a24fc3e487c70e2a19ac1348f51177102568d08bc112d60724300868f012a2c141d7804506161e9413189f91b7636d44cf86f3146e2b0409190f10a922d248cc88d311a205cc27e82bb05ca47924d0ce9b11f228ec5ea488b81422f7469d8e86813f02845ee87ed0fd22f5469d8bd080c702845ee84bf04364cbc5da80630fa21fa47b387c880c7086c25f809f0f92018c3fd8e868a8746845e086251ae62ee2031c0631d0d11be55d888a80c72f445a08ac123422f049978bb5043612fc04f87c9022a020c040808510062e842a1846f00c625ac4af8bb125f62f62237c0a117ba20ec4d08e5d17b1018e0508bdd043612fc3e48803174246845e08bb50c021f3c0428f611762018c49f853708de40b22a1d1a117822f44300806500ce2f34431883d12024ccc5d28f611762150c74d4b41a3422f049978bb50c02086c25f809f0f9e142c3e48eb917524cc43478a531c1a15245a080451e2e2f5204fc0a117ba3ae45d49331265e2ed410d811523422f0425f8065010a019c4348895113e2f445e688630c0220f499988c9158238349388b4117422f544018f2b0f96027c00d8536a66746845e0895f123a2f62938c04523422f04300868f0106020404289bf14a6366470690f1168213e45ea92c51772039c58e811f177a030c9374eb9a3422f049978bb50d1e04540508bdd00ce23e45ea8f311d722ec45d081c90fe20ebc022927110d2225444f8bd10c0225ac18588d1158226fc6da812304ca030c52a932aa4e34cbc5da88f917aa3ae45d080a117ba3cc45d891a117821a3c10d84bf0f921fec5e8896b24e21e925a0c69112ca2d02998c39d07420e945d88ba11a0e2f52997c8f917aa4cb63579098814302847434f6390f22342050c0a1176223f44808f6317b14cae329864d0c521422994c37113860982993d0891c46036a031c11500c6019c7bc8699258a43947118509264b006406d53239b3e43940815321865a23d23d2c7f1008a0ebc0e4830b0c021dec5458a8d1b6a294c77b826521e21e947474f479e8e3a1a98fc2b9057612f22d5c5ab0b4a1df2894c72522514c761df890a9e8b08640fd4f398e3624c2538c32d23dd02860508e9a934321245e887fb1e89028e0f48212814302840518115097e020c040808511ea26845d68921086a4be24d0c0a10102020c49384a307ca127473888f917aa3ce431289a08147020c0408085065a4be2050cba901422e840519319179229c4743531b909a264298cc39b0fb208943d88efb9552287c7034a7181462ea40508ba10736118c8d08bc112b23d1c4998b9d15e62be40e48a19131234fc25d8bb906161a646c68bd093eb29c457940a39d362ea40508ba108c646845e0895910d2028c57c898911f22f544fa8bc91df62f441859199173a3d1e4808f4693eb21cc4fa8bd081472ea408a8e710102020c04291a117824c5c5de89591c1238145dc871501453d3e4368ffd1f5d028e3168f4e813f028c04f806504fe0a0c1e98216a62f256438d8e04a62b13b429c40a181423a1a052c851123902860508bd1010602040428ddb25f102867438ba923422f040528bb50c023cac5dc8681262a2e7435983dd01414c56390846312b207246f98f3d950e1dea795c1150146027c041806500ce4b1431286991ef2142400d84e50cf23cac79e890f042e200c126827a814b04545d4846323422f0425f80a5013e020c0408063010a1abc700880d227215ac48783950a160f745ce9313177218947bc80db016623d2989c7210d0a34fc76c906ea62346d4579530f8e56360a986c0451d9d4c2e0cf865ca3830c0c8e05085871642141c753098a2a385c52753078c6623d2982c0e50e6a19726a0c6351a814c0e23381a2a6031fdc6bbc045075e35da7a7c4bf0dbe23d41978f4e884b109425b52ff865e0d8a97ec86d069d4bde2318d3ea5eb163c36e51dd861612f28d0cbc525ea3a1a7a8c67f097e020c040808510063ae48ee87c71752064c10d850b1fb244e2139c7cf0f8e09cc40a44b189623a3a791c1bf0eed3c8627885388a7f13c429f4f11907622fc4918413096d12fe25f8f109e07086c13f4a2f82b6103a25fcbc5097e04540418081010a019c781903d0f3e1e745174f079a8e2bd456e4f0391de1abc7768650945f))) (q (q (ReplayFast.packedGroup 6 0x23cc107844506c54f164558940a78718949e0c8f919314efe20781af02bd4ef647980d906c510b6216842b00e94eee21c843700e94ee62b88d2ca76f10dc78f43e186ba0f841b153b588ee0e229d9c39b043a381a9d8d3ab18654ebe0af8075035e10dc9d6c29d08114eae47c8c2aa75323f447f8c2a8107033404152e7a5ce303c3f18cc4a5cf1f543f78c10805f00bc97352c3805e4b0a965c02f25954b4601792d0a5ab00bc96a52bf805e4afa726c02f1c9911060178440801700bc00551b3805e46ca8acc02f22b143ce01790f2a1d700bc8755095805e4252849c02f212537d60178df49ee700bc7b95073805e41ca817c02f205d21860178860802700bc0094011805e004200ac02f002941de01790769cb300bc72c4dc3805e370a500c02f14013db60178f6c9a6f00bc69b4005805e00120e6c02f039934d60178d349a6300bc6984d69805e35a2027c02f009d014601780509abb00bc6ae4075805e01d268dc02f1a35262e017898a8f6b00bc3da522b881e10240d7922a8a5714ac3e653a799662c8467653a5805e2ec40088015002601043e653a3805e1bfc37d8074a7431c5c6c1539f91e618a43158361041a00f29cec0d7030a061c90b88f30c994e6e1668216a73300bc879891f272f0b3c1b15131805e00548985393805e4e4c3aa875300214e5638a8942a72700bc3aa8753002641dc5425391928240f41c8538f91de4e362df85c10ca14e2e673846318f14e2633990529aeb35d49a64f9b90e61f747cd53878f1e1e4c2dc861ca70b3c546a4836e8aa71d04701893f05f2125c90881a90cf6154c3c952d3805e4b4a9c1c2cd27030634227537f85a20b3c1b2537d8f321e6c52e537b805e262c4195133805e0054899505d805e0e343e5905d0f914de678688c880cf17a431686e500ce1b749bbc18123d14dd69b986250ced4dce05781029fd706dc7f5537188c611b463e900918cd17d628985f50a914dbe47887cb20424db617b8246a2f345e432f4a518d3e29429b5c64d0ca21aa42845369805e1c143848074a6cf25ac185919917f60f543f584b708262f5c5c98b47044a4d9c9608c66a6cf25ac73384b702de0db420b8a1b1dee351c3d987b10bae21dc8be8d0d11a6212c69553658d02360a9b1c6fb0dc54d864ab846312714d7e64c87171cc148ee0178011002a48ea9aec83710620bcc154535b805e004c0088015147d4d6641888350f3e0bc41545357805e1c0438190f321d54af601792bd12394d56629895318c94d4e47e8c2aa6a30f64486534f954e274c34087211b054d3611287e50f653dee1ec8f7aa69714543448b071e3a19829a4c5e509da16429a3c0ff072129d619e833b14e94d1600c8104a68722ac4a351e9835a47a29a0c18303b14cfe41f8c2ea67b054c207533b8a5219d299cc87d185d4cde615933591fa30d2999c495092644e2998c5fd09fa1512997c487090a44e21bac46d06e903ce0798086a62b18743c54e538472394a97dc1c122f94bde34f8674a5af21f498c529781ce4852938c5b30b25495e1ca8e7ca43b240462e52139842307c20d8e92a42306cc24b51fb8dca1b740c0815ca3eb318c4248c5ca3d302dc0ae51e7805e250c82e893ea34b0e7422b8efca3431f5c3e98c8ca1db00bc00890eca31f30c49088c2ca2cf1ebc3ec87d31829453e10d82fd04f9450e2ee85af0c3d44f611c8388a223062422950d7878e10440f88248a1ab06d481e50cb892641e2862c753210f229449f5079914e2502831c2f9116141860178013002a004455c505d8366357281ec2f717613fbe0808676976300bc5d844a98d1212a27c7c4a324393d461d88f509e230e7497b4e618d22398254dc9551535392e19c8e4a915f00bc0be8074915b22b404888ae917722ec7884a6d8d0a29b2691c0251a4512a61cd84a89ecf00e49094f518d2241727a3c03721953cc64358eaa9e5725648624f1792b2463a77ec9632279265e04c8996972b13ac5ca4ef18c5241e2762cb3721a939861d98e60934325844d04ec192ce47ea75cc95922cd3a6e34091428a3f138428f4e878bde4182738c8ef1f1d2c1e3ee8b069cd321f44994e5d8f36418a71cc79f25ad38ce44f92569c331a548d244ff89be13fa6b9c33523e934ee177911097bb179498a43fb83ee0fea5ecc1eb252d2f5605b91e897a31e5c8f34bcd805e004c008801514c52f260178013002200545654bc59c662ee25e0c0b71c312ee60178011002a004c5c24bb5982e08f466a48c3805e230a5d8c013210d00be0178bc4975b10bc4904ba98772120c1c44ba588da0db25d0c9bf1b6a04845948260973b118c11292489683189447a4b058e361bac3b949b99372241255dc045075e0992279c4f30b212a6e3908eb6952b0cd4246838894ab19843b8805a94770cb407d83bd071928b600b80da93ef1fdc86b49a188362cf2445c0d707a20d822a1c463249112fe0f98246884f499455442bb94a6453c96241159dee3d82050c6831639027e0f58212812b10d44914085945a109a041c6b10c9901f606b836280cf18b403e4065846a0e22031c3d10d62035c7f7402f805e3d1c5ce402f81422f748d08bc100c62f240328a95153635f437988fd11f224045ec8bd5174a04544908d2f176200bc5e88ec104aa3bf46ed8bb9176a019c5d08e390d0a145402289f70a86) (ReplayFast.packedGroup 6 0x240447f8ccc9e5742c479554ffa02a53fc6665507aa0e54263cf94f6aa0f0234313801b002e51b40ae94f100e25416a728508aa07123c2488012aa032524a4c54ff99be20f467254fd981e33146638c451cd253ee77090bea9f324d449994b510e652daa7bc2f905e220caa7acde9093153ce4c48e8ca9d71254249801284f309e4a75855d011e189c00b922f0c9a53c60be815ca9df30b46128c29186e30c4611934f29bd53b62f488e899eb33d46478ca10d0232faa75c08f04f2006c00b850900e2057491754e99852252c61b54e799da337c4c18cd6a9cb157432654e392023322a70ca9f1549537e6168c25185e2c1c61141f38f9e07cc47a54dd9972317c63a8c2d22ca2fcaa6dc62d0ce953569fc948b87720d7275dc55d0a9e19d213cc62704f20cec00d94d5100e142403985b10b6e3aeca4554d98a2a0e845475117a22e3b7c47e8ea0a9af5314676548b8c4e1b742f7922f07f2248ca4590092995445e57989351276252c88b548b90120244a454ea1998e32646628ea1190d535691794d387f2248ca42d48528eb23dca3a54d1898a23a2a67c3cd242d532e9d494bea25744ac66e54c1998e21f466254b3a87a33aaa45c32511d109e619d82790c4e525491783f91246054c202948b002e53043a485e70e7238e4a65855d0abe2034283864d296601d2a66c2251305532e40994ad275253261e993d6a95b3244a568ce4a98f0f4c1ae54c591fa333aa61c8fd1991530619d82790c4e48bc1fc8153080a006c00b86dd0afe1794284807527da15742af880d0c9a52ce75d94b2a97f3334a5ec901186952ee6768ca30e423302a5cc8fd2923524464c54b799721c8464d54b599ce327c3908cbca967024404782d306561314264847720124bbc06d54b199b231d465c8c9b182233445f98a9b295f42c474654ad99da328c66f8cc119ae4d3c58354ab993e339c6698cdb294a52a643e8e96a94f339c669898319b5415682a8bf4a94b334c28a8c8ca947331c4c18cc4a943333ca4fc901186d5276a4d8ce7129632f2a4dc94912be330aa4ccce7129a31e2a49cca10e4232fa13cd22f07f2248c0a984050c4e0ceca49850700ea522419d94951022082c169827925aa4ea2a4bccf1199552563cd88f4a927203c40a879b046e07ec1069486a9231c8465b548b8e9e522aa47c96112be31c2a46c62711e9522e31386dd0bd224faa44d47519d1521ea4293ab91f64eaaa42cccb11fa33a291ed23d10e621b45e88a62a90723dc8985481865e452aa3fc01528fb4184a3dc8fd14c14cf6197883310a6370c969933ca8f306cc0d68410a8ef06b405b810aa8eb23e466654738dfe3de2a38c207074e098297ac63325e911a6234846b1a1950c60099430a8df16dc2de879480d30cbc034546d8c4e48bc7b886e2a8d716f49fc54698e2e1a0c32c5467913e251a4dcc7f307620c2c4dc5465a786518e34d92eca8c31a6ca2e80d70c9a16f478f90f328bf08441b2528f838e0724947545d81ae44da97dd2fb097526e64b3868d13723a3aa2dc8150f9942760a0909ca8b33cec6ce87550ea643b2a2bc79b0f322b12a2ac339066e0032a29c1b1066a10447f582c30555514660c944197f6339481b8cc0a68f1d543a99347048a51044788337288a1f3aa20c245072251043398e5ca68f0ce40088245268d4a8e95191388cf703ec350867b1c0624fc24a8d5ca89f22744a0533b8d2e4ceaa26c493092a0052a25c64f2016036a093c651024e192aa24c8050a4e340aa23c745127d14ae454852aa88b14cc02054438202502aa20cb3107224d1ca059415287600f2598c495166150fe21184b8a86750bca19543d91f2333aa1dc5330f9d50e623b840aa86f03fca0a543585d623a2a19c1b70bde0be4a18c011002a2a02a17c5ef036e0be4009542d8902230c19683b908fe43b41c6542b91462284876542998fe259c673542791d6238c165832493cb27944ca54098eaa040424a808d1f4e1f14a04867d0c62021aa12c32d07763ec2a11c5330a6a00440205421830a0762a0fc0150022004c569541d865a0eec9fd541b98da25a464b40f1815203c2705c41922f915f62be85f10b6e13da3fac98d00951a4634887f51c163a32a0cc28305020b1c1945417865a0eec89e54158f361e6401e5413a0b21942a08c2c7064d503e35693690c9950362498388a81722a445590eca81341dc317867ca80f14a433d4e0b9c162412a02c48d128d500e2e0940309aa13440c383db00ea0b1420684091f76069419e86f902bd500e2e082cb00ea0604149840b05ce0cec1938851055550061ec84d109a60c740c38074a4e7221493953ff890e25029fecf831282226c87653fb847a0e329fcc43d087601d29fbcf79258a06249fac5bf00e94fce3138e5b0dba054c2c38074a7e338946c586bb10254fbe1e483c7009d4fb634c8d329fcf10dc7f353eb8e0e24829f4c80d0d5e0f1c48753e787760cb496853e5a7ca2f9c1cf8be2a7cb0ecc1d28c3aa3ef1e548fb878aa7a734dc9e993e29c371abc70d53e3923e24749f0c70f21e54f7e16182aca7bb124c9a153d9879e3792746c96b27b1260e43e89831d194f6e41e8c9ca7b30c2c8cc53d7841a0d729eac921123a4f4e42d90f2a7a34f2c65153cf984a240464c50a78f92429c3e553cd91fe30929e5c8fd19314f26162891ea78f)) (q (ReplayFast.packedGroup 6 0x9e6a3e9511098655849239573222e09e43e891930a06494e9298a60a3275444ab987150c4e11548ca94830dc621a42f79433080a005441b8a7923261e5c5e6893b15e63b7c4ed945b283d51f6a8884c32ac2491cab9911704f224f43a78d09123a51f2923c6270986445c13c82f905e253dc923948311e2056c2c39195081e1574969864d019e01d421b94caaaf323fc6185561aa22130c88b827925ea350472d808914c2022c1fc89232a8323f483054e5900e200445a5483906220d447784050dc5491e17c8d090111464e00892469a3306bc04386350dbd130e48e84c3222e544431394871a320064008922f0bde53c4a7291929a33130c13c91172a223464250849d0c4e55042ae85032ac2022c7f491d5290555068ca86e302ba01c40378eed26b934662618279222e54443138d192a81464e8c995790a11521e31386dd0dbe4654a7894e4898709e488b95110c4e024417c82f105d655dc68491930b0e02242ae854f0ab6020c32694f101a202bc0678e5b1b1201d4a43875f2afe203410a82d3098647daabfc6270c9a0344abed3ab2af7332c4808c32aa0331141d28bf0a90f034417582f1090a2474a808215101a521aabcc07326b155de17c829b26b155d65628ab9150229ec00e8a5d14c62524a968e699dc239a2913cd41244e1b72ab9c0110bce1f6e31a87daaae34fe4784c3331e11555e6458c1319a23274aab8bf4aadf337c6278cd7217e306296fcc5f25be300aab3c6230be1446e88d8c36aacb317c4398c6295f730fc57d8c08aab332f465c8cbb188654b4606550181a2033c22582d300e95266a4c950112c231faaabc51522ad00060008b0aa8a35144648555599c220fc673554f98da31ac63a8b0718f1534620a83f0a98b31dc7348c74a8ff024424b511784f2189ca88911728da056c1fc84031246489c36e94c508f211f4a3f94d12a0b553c7f4547f8e9251faa62c627222e09e4a36815b244e1b741fc892308065444a629505093e0224aa7c4eb11e9552610894caaa4b21f449d5505891e5494a3f54c589121234a6294d18e7251faa62c627290a23d42758fe928b71a647c852279ee2139c0455117923a544431382792a0a516ca6891170942552491394850d56555a913d511222e1284048875f290a559c7bc5117aa2211fcaa7911723aa489a88bd54f0e2a544422a84f90fa25554aac855d0c8e52141e19565100652b488b94c4aacb541ca7f94d7126a2bcc57a8a991dee55940fe94cb2adb0cb41b05559aa225562ab3d4f128d955963d48c87198e303c65b89f71991555623f86272ace5582aa7d5110c4e553ca4283c32aaa1574a4455558c4e542c3268f7109ce4654045880d067202bc96d554f8c4e52144009488aa17189caaa86e0a9a35414a8894d12a16128417c82eb2a92553caac5339a67230b2aa9cee31275542ea2d94d123aa5212a68d5052a225344250809105f20baca8554d1a8b65414a8895532aca191cab3875f0bde1784a689485101223a419084c12ad7406ca65531190fa4c4449d556991fe53a2ab3c47f0e921a640089483a9064182ab2cd9f290955863a4801500223e42aa9c627290a201ca44d1950db9516ea8295110c4e09e424e849905f20bd4aa4955328b61cdca4486ab299619346c392ed01a20412a44c0912ab6189ca449561101e4ea42ae85030c9a558e0688088aac31f3c3cc93a928da0224a7880b7237250742ae8814aab7153caa2545b81221d7ca2d955b101e204caafc6992abb0f1c486555b8a9e140c6c480ff0111516ea2d86992aa1516ea4495590aba19ac336945b283a4ea2aacc6272aaf51b4aaad4f10c99554ea889505093a552417582f901221264a85954f290a55466f494caaa9f1e04474554d91fa552e62e8c73199e303c65b8bf11e573cac8b955498c4e0244aa3cf710db955162728536aa87337c43e8cd6aa1754cc47455058c4e09e4a3681af2a0a1c543a7893d0e761d2c46195332a16550600a953f802251f2a85c1af29e20bac249848511d2542c27285030a0a13ac3e7880f26561acca9ed53b2a31523ea478c7912c632f2a9dd4c311fa54e66438c45198e331464c951517e1542e04480bd2a72193405f867f0aba1acc483880316da542ca5f953b291e538aa9dcc3112c23082a85d50b186230ac6118bff185230843d28be0aa7302f4a438f4b0c9a02fc3dd855d0d7a516c28494c92a6954de62e88f918c954d61e8835eaa67156c2db861aaa0b51b40d794f10c4e1b742d884e72a09489e39c9226aa633e447f45275900649d2a97c0110039489e00a8011244e44c2a96c2251a4d54ae4a88cbcaa530cb471a552799ce330c4b28ceaaa4b1d3c36e95238c6618d4045552187722db2261c4c30f29547e9538922a9e302c4a78551d99ca31f44b58cc0aa13311464c8d3f17e1541ea4e8ced19ca255466054d3811a0244a86866d0ebd53260388073089d09e613c951100265424a8382792a22004ca3683f91246189c0a9833b05d60bc417c94d32992532aa8dcced19ca255c63e54c9a92a006ca8d94c91026141c03a820f05a5546e40388e90b6e1422a69d50729a651b2a83c2792a22541c00955199922337c66b8ca319ca2feca8a8c4eaa2f338c66a8c8f19ba31346508bf92a2b039c9a555138cd614daa88c1b7035e396aa87c30b18e554361bf890caa17) (q (ReplayFast.packedGroup 6 0xe2401e823f21d956de8588f16ab6b06c4a7855b391f25662ad8cee1127556be5f5868717d156b6633846d189d476e09d8b7123b604daad5c55d0ab61e2aad1cc6719ae337c627887d1a29567e370878d034a542aacccc5d08ba31caabfd1950a1216f436e554998ce117463e553f90fa0d3aa82cc6108ba31daa7ac20718694606a428fff8dfa2472732c01102b9282636e9487011e3dc236bc7a1289e004a311c45718e5100613c89331dc2100213cc27910e621b4668440192662bd477b88d119a632344ed8c9e84f3334c43e8cda80db01b436b91810c66491c27584e509ce006c00c957f04f216f437a86490c861bf49d185030802188c5048e65002a56747ff88ad295a17c4a82832f27513ffe7ae927511ea17bcad54e6585f20bd43e788132a92130ca65440180da55fc36b863309d609e47ae93a30c92460492384e509ce006c4048e651ffe127c215840129ea0854a72c3cf06bd100613c93a300da55fc36b863309d63d748c0924709ce139473286f51ffe127c19086432b3a006c00c84012a0a567a7ffc80905d623d4a7a84009ccb123ca9f95a5127e178c00a4a098c665694ad146d79cca09e42de957f2b5201b48dd85090c4e1bf49d1855b10020a847ff959911e21e7c50486d7081e4b4ca654a09906a0be4a7285ef1412022a7ffc48f092225747ff559d8c4e4fb4ace8678ab57100c3724e6584f216f4abf806d0a12189c32486fd27462004a65832f0986083c73254f5865e53d2ad4c8070a11569e17882eb05a5567e31986e5080a0fe416988e12b3d4a0624483352501460627584e70c6620dca7b8d09080a1b940db9180ab4b123c3a78014ab471b9420188f4ab430a8441b559f85a650d446e85f1002954fe2478491002a1d3c44d85f09fff3ffca9f559d8e9243b2923c1b7248d566e47a833d06763e42a7ac33b04293fce478879f29e9256e4ad8cc119d225a463e495d8e9e22947f9495b92b631ec4b18cbe92b7256c4ae8c70a9b71d2ca6d44c3865e130aaccd4f7054220cc41b858d1169565e0d990ecab2b312441f8c4a880310041fa82d2ab272b7462b55919c1e3a32909d2131869445e3199116ab1f23d43ad8333010d445e00c858f222d562eac5958d197a255c638558d92aa256463c558b9986339c4b58c7eab13338c4aa8cbeab0b254c4a78c78aa370cc41998f90a9335264a8d557585d609eaab8c18b031a0d8aa84c08f2a11556e1dd956caa1b315c0738be4a9bf537c61854d599be32446518cd7160e3392a41c4c70f25516e19694d48d2332fc671896b18f512861d9869085bb0ef4ab6406d84f20b7403681b70da255dc2508d09230317bc00a44a185ba09e403686d12aee06dc9d18fff0dfa1bd48c085bd09421d7c24e8fe90bde20d45ec95712995128637e81b70e9e54fa036d18105ba09e42de91bb2ab615742ad86270dfe192437e93a30a06516c03695730942023c04681b3035e539487c808701820ccca6544a189324e8c31384a105f243e4844958480db5624a42880d1002543417c94e5093a3ffc2c69483078601b437291e9071954367f990f92a1a1274830942d27515436a7b957701125434aba5589a2be534a7ffc29f00261e7c7ff5585ab0a1282a90c32d2a41534e0d981af010e0ce4060545b84f20b74aad850327461bf4324855b0abe15742de91bb29a6121c242945b114a5442a69d3a30dfa189ca699573101a24fc17c8497242224340d481af02660f7c372875b10563d2c0435587ab0e319c63e8c35165b1054596558791fe484aac2d4f72aee0224084957591e21b5c06054f58182021aa69c4950926516c45294eb2a7d516e7f990f92a7d460616e82790b7a46ec8c081b70da21d24abb801521da3624284518184f216f48dd862d0c8619d216ec2790dea190ca2d94f5036e55fc16e918087074ea4a5642ddaafe53d40db827928b64e8c37e86430c921bd431385bd23761d24461867921da0be41c194d3093255d428194cb05ba0f3cac1d3f906bd55d68dd8eed0a121f3c47a80190036204c19f83d904224fe41b24383a9ea1d240db82790b7a46ec31386432afe19e487682f90dea54cca2d93a3100e4734776948d07061262a1ac2f9286953d6a2d827927461bf432186490b7a11543e8957f2b06140c403880d1002532ca7a83cf27f22dc41b2835f041e0cb4aba558384f2556e2de8627232a556c2845581ab0233044ac8c7cab0325344a58c70aaff09e4ab9c6fd2909556e00c9116aa130244250545b84f21bf49d186430c921bfc37a86270b7a1b9ca2d81b7127a1d2c3a7955b118654cca4295092ac30054a88c01120c251ee009947aaa13243422a82f105d6124c24288e903ba542400c801b0a0613ac47a87cf067e0f4c4095509a9fe0e4c284855f101a2004a8887a11daa07bc08582d30266104c596948f12322b9447e8a192a112cb66338cc1189e31f466b8ce5165a3062a88c8f52ac23d2c05c9510aac3022408583312a2304cc1ef545b8c4e09e4a2d801909ce445aa2dc627248e09e437e86ff0b7a14248c9945b290a200449f85e90dca02fc0ae5483866e0ce4045547d99821a0c651545ba48e3dc40089117a22e1b92923c08f035e3dc4372519385f224fa8c0c75f012212746cf84a0a22f06040d7815c89874b4c1b142798986189c13c8923086e10e41fc918100e9) (ReplayFast.packedGroup 6 0x2574ae18095065e01b49d691950a1255fc9b186d71ffe3efc7f44fff8e9214e47ff8bd50cf13efeae184f912ba0254313962b25da01b432693ad2afe1c548ca86d71c723efc40480d10fa252dc6e494d72c9207bc804958129fa4b5caab88fd1832335ca668c4eaaaf322c65d8bf50d1e322c66893092aad53f66228c7308c653f2b24c32f11e93efe6dc88128daf1c5431389df0c9a03449768095065e3efc3a788f51ffe494c04a8e390dae54f2a9cd53919914eb606880d9275958dea4a9252ac57570c35591b901a2036403686272c42257404a93ad232a1424abf89df0b6e1ce4929832f00260a8c204842923ed4eb6197850725a601d49d69252ac4f0cbc21494ceac2731cc4228c76ab87257404a9484ab7323e466e52d7993630246368c9d25ae30faad7c6010a2a45e27ffcdc9077e584cadc48b59062579c45a495d9ffe25728c0d59929f925768c0895d299620048ca850900e216f4ad788030c4e521c3238907292a2db2a88c9f7198d52deb09810492bb46044ae94b7299540ce0489032a96f201c8ca95a900e216f4ad788090c4e52dc1e7890d0c8e589c1b054b78b7a01cc8ca94c9290e191c483901a9d775604ae195932b7640ec43e94b692bb54448c0806d12ba532c8ca850900e216f4ad7881307a63aeca4386470d6657a413a84d720ce3eec37054878c4e571c32650f991fa32da75dc0710b7a56bca64835f0c8e24324aed4cb12ba141c8c0880d079e4fe45b88ebb0c924e8c1b2820f24a53aee2ae86270c9a43e4b1b495da99602fca8891812a0e20342ae8de912ba590c313962b1d76521ab21ccd7199a339460c8c7d189e21cc98c5487aa0e2574a43962baa0e4fc4aa65487a96e58ac5314ebb8e2a3aea87cc5070aba189c32680d900ea03442a79511017e521c87c875b2ba143e67f4903521f125764ae8cecaa23460437a951110024654b215647a9c630c2b22c2450711590e31386ab2b8e46e2a88d1810d5646e437a95112b5201c42db8795121a04b49b391f6aa23460435591b90dea189ca889641a32a571aa88d4cb23021aac8dc80d10c4e1bd428380bf2a2258daae1caf32ade3b7c96f88fd2c7d5446ae1960b0eb60224a88563f988a11b4a7e563da94a327ab1dc8ff186230b45ff8be1183a089443983a108da384c68a563997fe3ba460e56378c4e571ca368f712c6b023ca78531387424c4aa85c61d011e1784a85495d98d233646738c1b18fe47fc62840bfa30201b44ae80bf1002465428480710b7a189cad788f50f7225024aecf73230102fe0369181017e15744ae9633921a4d9e1e794caa43b487460f482b905623d205fc627232a1424abf807126c61d443a7903f1cca41e405f495d80da46049b3895d299558c6662962f920230b29b3c627100e56a44a1919500e24d8c4a087510e9e2274732495d8c4e25748ca8509102601c42de94c907a656bcae3835e92bb4914a8e86270aba20344ae8c67199a330466b8ce5183231f4b1786492c52313c7c484570736286451a9366ac5f189c504864d0eb6034455c495d901a189c531895d0c9258a4b15962d91fa3312b15d4c311fa303c63991ff188958a619683bf2ada589e47a81ef16d9298e47e8c5c92bb20342ad854f0aba189c504864d12ba1d6c06895ef14ba02240438acb14c600746e491ff2565545662a8c5f18c6315c5f28c392a2a3182b12cc7508ae311aa8ed48f2a392cb65968c7cab5f23cc37189df1e99536e65f8c8f19d633d4650949300b61dc46c14f89844a3e227dfd4db1f7e17b429c4d5b99ae328c6728cc11ab63242ad1d0b1069d5156a2a88f4a20745cc8818930aadf55bc77095a2aa7f32e462d953f18e1475ead791d70d163202b11cc5508ba31aab10c6ad25d9587e49a950510fa585ab0ec6772c3717ac29c55cb907e232a821d0432b963182b0cc0b700794cfe99f8c30a21f443c634561798be117463a5613836a584ab0ac46318a5524ea498ceaac2706b437055e3abc624c2ae5ceb718c5564eae5834f18ce564c62d4b098b1a2c2236cc58d0db1584622e960f98b61c8462b5103a20631e2b06c32d07760d72ae1d60b0e7a570c36f560b8b1a1ce436e5609a07a0e3ab03c6df0dc61d3c7b856059972276c642560399363b1c5f942b991a20ae4464560198ea477460855ff9812327c8ee8c6c9fdb05fc7f655fd98ae30fc636845715f557ee61e8d83188d57e6479823f072149ae0c4926a944f425c5df49e59432289a104c9e5041157de63c84571895543ea878c0eabeb240466555f3845a03ac7b355b3ab6650f2af8c79f2bdf02bc01e55ed87c62db2af5c8f9189957a61e58360abcf20c41798836abcb317468a8c44abc7578c4398c4b2072318aaf1cc5f2072311aae2c20b03f5570e04688b52b85521e36e858d0c9a521cae295e1811a22d20abc157010d577e108835cabbb23f462255db862e134213bc35f04ee0d8a504ca0928da56d432655d98bd23dc2aebca0928da19343a894f0abab314c2318c38aba7135426883cd24d1574633c80af1f21573e3cf829f106d570e0a781572b8601d2ae6d3192565572e63f8c6d1d3a31c2ae4c67911ea03fc3cf803cab8f1b74ada86e2ab8b1b7ca4388af0162570e87c8086ab83328c66b8d83192156fe22b8c4eab7b23cc1c88389077a4a7aaddcc9d1976541402d55b98716)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x465437a86fd2746192437f862700da1f4437288dd1ffe47a40ae808f011a54cc45b91cd29ae567475d4fffa996356e261832f0582598246ec73d100e465431380bf0dca0e0c2de91bb27da20240298eed2b521bd437e93a30c921bfc32186e700da1f446848d252bce5684434889111ba0b0c160801523d2069426a81330f06532c6f4836507263ffcaa688fd2922356a7ffc7831982328c67687211ffd408e4228c729d9b32ec4b58c76817f02fc39e83830b7a01b432186490dfa1bd48118ecd0e961d343c195072b5200649918ef0a04720043fd85092a76541a766c3830dea1bf49d186ff0c861cf405f86d30b7a01b4766890d2cba547484483d920ce204c281895d204610b415f84d4acbb59b4ad44ecd87061bd437e93a3017e1cf436885bd00da1e0ca8390330642201c776965d2a661d7c8e681ab116e1354367c2c3106d0ff660a8cd318960894a5340bf817e1d2c39b83830da61b3c036864327463b34281895d24020ff419e95309d9b0e0c37e86430e7a02fc3a686cf0b7a46ec2848eed0cf2006476688f4aa23530c6725221981e321ca888cb6a06b55e46725023885a1032766c90d06f6040c1ea94ca817f0e0c37e80be8db3240461240bf8db201b439e83830b7a02fc400953b0a1102fe76686d907064e8c321873d00da1b4cb3880bf0a06204c6dccdb929951b661c186fd244240cc1c185bd23763b3439e86cf0c924e8c811801b09d640d440186d928e649d4b1494ca8db348841c193a32046140c39e90351006014c27586490c863b3438a86e700da342469286d910d20a8416182bf0ebe06d40d5813309aa4c469888ce7198632946678c9318fe306c5fe86810f494c46ac98af71e7e55346608c9119463b9c6725035a4420e0c9d190230a063b343e89035262259cea56966f91fa5944662502387061b4c0369022a6230e0c3688d09106a0a844ae52218dea0e0a811c95d07fa480419e8fe89d9b1cf41c186cf0b7a01b440388092b52014c00c86430dfe192437e86f52cda408c3a68ef1299658a4711810324423b32811c3830e7a16f440386f50dfa4e8c32486432b52006440487fb0da61b3c38a806d0fa259bcb3894cb2c52408c7119310ace3587c900566f87061cf42de88070dea1bf49d186490c8620240298eed2b521fec36787150dce01b43e88d091a4a1b6443488dd05420b0c160875f036a06ac09984d5299658a41b2839329ae3ffeac98af315ee286476f8f3f2bfa575c7ff9667a1f23302aebcc55180e322461e8f8918d53ffe34089db0eee3ffc63a557385e60bbc3e7553b8e9e1d449e28014aa57253ca95551f92ca31e239ed57307051b5e79f8ee687fb0cec14e841087071b5c00c863309ce13ac1fe83830e794a9e459959d24e91cf627386330db9195e355878e87fb248c37189df11ea0ff495343838e7a1b5c27384eb2cb2547c319801900da599c1c1874f0ea20054281874b0ea21d3c922871509f21f44aeb867f0d66241c8158941278a40f432b838f2a750e0eb33873d0dae139c27596590706547ab35c3cf06b90e0e27584e70c66006428183830c661aac504559d9b92532aab5c6992b3951ce2f788b287071c5437189df2b8e282481f92a728e61acc483806f11ea55ac4018383295a0cb4a9d554f996e257c6645327aa9e31da470c8fd190d0b9e20482e709a11cf648e806d0dae006431984e72a3e13acb2c873d11c24c9c3fd8809100e1c543e8966b0d661a6481593112cdb1d3c3a88941113a0052988d4d71d763724988566b8dae18cc27384eb2cb223845045311a9ae4ea49885327ac66241c3718fed207d238648e96668f0756046768cc312c631fa39ec91d0dae139c275873d0e720054af3806d2a3e1cdc38a96670f0649143fd88070c6600643e886ab0c9a4c9c3ca88e12cd2535c988894d2adf23f4639531199be324466b8ca32a924c423c1c73d0c660064ab78783264f18cc00c864d121a060c993812d03b155be39b8715248a1aac326879511c259a4a6b87fb1012201c3e8958515e63b7c75088fd299637a4ab75669a4d64c9ab33c6d70c6613acb32c8f52c3f0cbca6555c3926221f4b2d551f8dae139c31980192b86521437189df2a3d188e3118c5cab0b587c4985429a85233ac671895718f550a6ac29428acc7598c6758c7b12b232fab31d66312a625446385663998625a463f55c38dae141436b84e70c661b8c0a994852b8601d2b30d2d308114b5e49a965b1d6e4b5ab2fcc4d08c631ea67cccf9073e0e8c602565d8bc217bc474565b98ee381462456598c66277c58495e70029595e6149655920232dab29c95f0039594664c8c87199e3a849a78cb6ac9f4d3c4ed564d9246532ab25c407106d3d4e44789408db723c436d8f529f870cec7e14fbf86763efab1bc279126158ae624846318ed570e21b89229f9b3adc4368fccaaaf17ac2f787cea9eb1e6c19d88f4a99b240461746d78dae2474a654d5b99b2306c6498ca518a231fc2548bfc8caf356c32b94d4a96f53d460c53ad99ca21b467652d7a716312a8eecc7508c6311a7ffc1c917e53f2666d8c7723ba304a7dfc2a708211b5e4ae806d065e1b5c2de864927464b4c7e484c28daf189c4ae832f012a570c36b855d0c8e241c8ca836111ea1f6c0f792528daf25743138095065e193406896370c4e193406892ed2c56) (ReplayFast.packedGroup 6 0x14543408e96ae7f33b434c8d6d27da243406e850b07263a7c5548a1f21565544627563f8fa25b2440388092e66237c47e8ccf198e317465b894b2c7e532c6f4869929223a847708fc491bf5b2431386f50d561e2c32588df00d95ce600c8102ade7189c37a83eb0d56195cb79864ca98319d45ee8f0c8def4ce461b46e1a982333a2bfc08f00e21bdc2bf86e0ae675b2440488070fa2250cb729323127e21a444e88d500da189cb7886fb0dfe39dc24a8487035e1b942b7973d2e72315c651973312b95cf6662973b91fa335ab9cd73711fa3174b99967cae63286476f9730ae6f319c6488c1918fa5bdc627573592c631aab99caa115522ab450f97211ac25b7ab98c9db2bad5cbe4b389691979547ea8f8c7080cf24fc0338942ae5b25a463a406780ce418a9bbc6270dea1b72786c6dd26ee1b92698c41b1d7a3c3448c46d59a621b5442c95ce9abf357c55e572b890a121c684572998c6300c75e8c52ae4f17a42c9572599a65c8e63c8c4b1f123052b90ccd118ee31247c48c12ae3f327469f8bf4ae3b32ec0e48bf4ae37326464f92e12e33326c4358c9ea8ff023ca3f415d811e00642c4815d0dc95c5e43592e0ae2b05fc03a571384225832b88cc79082a30c2b87c08f011a22c2b86c2d106c5019e2f68066ae1716345a95707ae0e250ab70c94305f25b82b84c58d17015c1e17c862d2db615546ae806721d95c1662e841b18e55c0e68d82c3089d5c060d481b3027148c6008801324622982b7fc3cb041a0d92ac1c3cb2b055bf64588946adf712142439060adf30c7426756edadda3352b7bc5152deb3e246a4934ca39b12448e68086ade70694a7856f19cb649bc0d794f0addf396ca78926eaa371634a8d48dd9b862372b76cf8918994ff619a93fcad3b2f1cb4e8bb2a7fb12349fe9390add3004c00a8a60adcb1d2cb7496e487071b4c1c156eba4de2db41b0820f27455b766398cb719323114b6e8bf0add318b4b6985552646250c44e9596adcf023c048889b092e251273bce65002a39dab72c62d0e965b4c9918943113a5b6c01456e389262502b70c49520c15b6e3a581b3035e5b6c37256df981e31cc7c48c44adbb07248ef56db8aaa273ab6cc7512daf4bc483056d5891e218404456598f3a163cb2c4f5991de056c7ac8a2e94d701bc53556d38e9624fa5aac63316a95b4607b803cad9f351c77b88770f620b6446556cd975a41cab64d4852d92332cb65d6c727555b26a4288f9120230ccb63c6fd0c4e248448e843521e616fc2da95c724dd5b165798a191e215b0e4c587032d831ed449056bf85de07c412656bd9dc21e1ab5dc15b01155ae65568d64ad6f163c04456b5955a4b82b59c61f0ac928ee316832d219a28ec11987490e9a230a9abd3572579546e5a993f2a8d74dfc9d148b58c4e5ab406b965f116a4e8a352c6a528ba51ac281951aa8d75174b56946b299d5ac615381faad5f060c0c2835e9f833f04a8d513f91d244fc41a56ad8d624bb245ad37f11695aae28587b2ad2f214cb4b56a98676103a87ac1b721e93ad6178840a8dc31b7475a86e0ad4f0a6420456a58dfa34dc052891d000a3db40bf946d24dd36de07d8db6a3e700548f956a38796084413d4df58dfa189c6fa56a18c4e192a032c33700c95a7e60f917318415a7604e8097176e14542a44153866a11dc2168152ad3710c4108832f06b95a660458592808f011c2a556978b0e38e2b4ad0f3124121863cf833b10c1473619e91ccad27221c28d87aead23122c2448d08a7e74e8c9f9568f865e4b4c0a9568d8132026c25d5133802244cab45c5c90f5d185630a85c2ad1343cc491568394ce18120a9c40b0812054cb41568781ba04725aac79d16a95a1611188890f615a0e1508074ad0300e401b87b2884b0c14212409f8582027ab3fc1a502f60762b3ecc0f1dd23112b3dc6950c9559e607f8525008159dea16838aaceb0ec41d98bdeace7317c43e8c60ace30344937525799b632ec85e88c88157534492b819b01563512b36cc631a2a312ab30cab115e9597e3588d0081eb03d401e4d018c4e34022aac67d0aaa19da8f4d53327464642535c62701b247a2303c11114d6181a062c0c51e8d181e2a385490b42181ab2ec6270dea5882ad4c42b058a1022aa6caad103550e619a9438aa77597c6755533a746396a991c74f1a9d4c46648851519454b3e21b8d30a54f122c24480129df7089477d90be945f0cf451751e9a74619428e6c15b07063502898c7910ac21e3a684c01122611a1e00980150022507c3438a78940b0cd496749cf97ba19f2014c01521da00a246ec58d112220c239ec64b0ca2035c35e4383a4024e8a188c99d140a0c420ffc1ff043e273a05fc3cf16d901b605f806d128622d439e88011006014c1c185bd0dfe189c8ca80bf0dca23748f486490c86142400c815d034a04cc046808f1dda006c8dd93ed0dea1bf49d187fb0dce01b48e68d091a4a21a416182bf09aa541c98894bb11fa524466751cd8ff64a9a8c0c633002a05643724fffa302333a75dd047221d25766048c9b1dd230fa45ac0bf00da250c45a48b784220d8245ac73d017e0e0c2de91bb27da1bd445b86fd0dfe189c3e888dd12ba006427384eb0a061b940ae808f116a59ca46ec3830b7a1bf49d1864900da3ffa45bc73d017e0e0c2de91bb27da56a400c88071012)) (q (ReplayFast.packedGroup 6 0x22e4b9753f7a5864fda974c43325d153de44f96d30f2e39144b9893f0eaa53da555caab1cb24f52bbac89f127e1cec3cb8745128206dca7bc8c30f9e2ee4178883929ee16d49a4575180425e02521c95f148543ee8d690fa9413282432545538d3a154a698c9611a614b5e49392d6ab27249cac9419981360662a70c7ab29c12c461ca8b109ba31a046e851ef807647ba795c94b1e554ebe9d78162ad9f0cc4a4a47a592d61e92849c6ab2125447e28d911ea8a71f4cb67431181360c4277dc3a71df50b9e23c82e6a51f0084947534791564d1a0f9c79b03e5500e04694529237246ca0149f792aa27da9ccc073273147f619791fca463005491856e985f25ba2b42c7d92d09356e0398d5a9a3306dc68c4ff391de3fcaa30c62528c14cc63f49330a6df006c9b7523b802648ea582c94b16093e3e1f28f8e9f8323cc7e04a3b877a28ea352c6250d495b5645396d4ad470c74b51572f8f565d4288bd11725e956960db95a4a7ef0b449fb40838c56020a754c79b1d514cee312933aa8cb1954a32467b8e8219ea9d0c68127414d8e3139362a5d30cb49744ebb87ca3aeab50c4a32ee954a637e96a0aa3f5cbca8f5513877254a28ebc90323ad50ce2f595128af3166c2bc529f927a50ca53ac32f14e919c6338929ea557139c95552c385a24b0abcdcd2b13223434bcd896caf43026404d84bcaf3f019411a849328315e7639181c10eed5e6e43b822984521ec2bccc22d0f615e5e3908fc4af2b125473b579388aa250ab01d603188d5e462da8862acf31a8c33b96790ce95e3e353890ea9f7339c669827929f53fe64768ff90c355e366148c2112b230da4e7d7631861019e2aa89092f1a24fc0338943218a229c4e7578d927e250c991889d139d5e2ebc587e50fba3052bc5cc8d0fbe301abc4cc9b193e30243ef9754af0f1ae4bb857858d720f544885775aeea0e745f0578390762322bc0cf6106124a3abbfc3dd12155df675c90b100b55deea3f8946aef32f9c22b8be29dfb3bf4bbbce0f1d014e6e35c90ac9d030e74740478986460a0c14281e92736085c26c82cf0f115dd61ca839917cd273e31686a3005206bc0d989cf0dc95dce1668074aee30f74487576f983642ac600576d8fca303a2aad6c91ee61552bb5c90118615da665c896b18e95d9ebb2896b2ca95d964808c72aec730844b58c28aec330ac41e8c2eaebf30ac5ff8faf18415c9e00c86352e4e1b92baec2cf123d5d6e8588eb89f0b1aec7c25759920230a2babc30b107a3f327a7c83d1e9d567e47f8c2caa17542cacf45558aaa5cf2a70cc311852308ca6f94e1185d5d564ae8d4915f55d161cb83ab17c52c4658892488157115c0554b2d965a319ab98c01114c115562aa94caacbf33944398cecaca333244398cceabc3023caf04fff8b82219a45bcedf2e6225722aad6c911be3ffc40683d32ca222dc2aa8f0dade2250a2aac8df1e1a3ffcb2896c9101a0f4c45b85550df64e8c108965f2d6559b6043808b011239dab2fc90d27f219141b248b78c4e5d522aad6c90c4e1d6c1e98555101a29ac45b965f24a55946b648fff101a237c3e8966d10be01b4ba797452ca223f4a56566dad920f4c406862711be59b4baad1952afe01b436e850510ce19249bf566dad922034ba283d30c4e29acb2f966d116f59c419980d1116e4e8ab2fcb5502ba14f27ffcf0d2d92237c40986af1ffe597c71196b3928624fca3f9062acbf189c3ad965f00da141c281886705a20b3c7849252acbf189c3ad86af2e9e597c325864f009e1bec06891ef222e250a8f7c04101165aca7ffd6c911be3c343e891ef10be01b4ba795071ffe0f3cbaa55e5abca333a7ffd4d71ffe23f4b215755ad92237c40997538d5e2432ba8c27910d633828f7c8df1026189c8f7806d0a0e140c43382d1059e3c24b36c75b24a547be46f96c910261abc313864f01a21d6c929902d069a2432786c32d2d920efc31388df2cda155447a975110be3b540368a6b1e1a1e840fa81ef1b0e47bcab6849501ae0412786c32d11ea057427a944d1e1a3722ba8c943127e432c45296e8acdb59b4ba6c6af1bd159b6b36885f00da5d3c3e8974d00ba52b2ba7c6270dea1aac325574d80ba23f4b28566d865a0efc313875b2c7e40b4406957f24a659c406893a3042255b2a97c0132a5d53ee66d8c15189653ecb3656db9b0e372410d84551cd2349a2aac62d2d92237c2aa880d1286019c49f96db218a0be401445558c5a5b2446f88130d461554ba5d1e70ce95d1eaf78b6cae670b1c1648362ade71ad46f456e9892a40f48768d86aa970044b74531383fa030cab648df91be5cf2932c0e724c9237e46f8dfb29ae237cb648dfb1012201caa58c671922189cb7997451982328c28a97330f06532c3138c192c7e422462795ad26262feab99c51519823064a65963f2e66313aaa5c8df2d9237ec403880900a6189cb7997452e8e1e0c47e94912996552cb1f91daae93383c7c451db81ae0f5435991daae8f5b2440388df2e8a5bcc313880911fa321c62e8c0f196e326428a94cb2c7e42246228bf108da4c4aba2c69929815d0e4808c1eae7f1ae47c24dd18a2a3742b99ce291dc24d32a60c62d298219dab1fc3bf0eb60cb4b1488f525b61e74af748dfae7a237cb9996c9100e1f44b1f8c6719da337c6488cc12a865cfca5d8ca32e83) (ReplayFast.packedGroup 6 0x17a42f28ea8b1470a7420758a1afce230c6ae87c8b13f21b441e966190365984499589d8f321e6c929589b807e01043e54d118a623442c4ccd071235625e293936ea227444c661589588c6384a802c3c720095f9e3e5903d0f8d358e40185371ac65f9ac49c63300364bd491358918bd217943e3588f8f9217b43e557e78a6e00fc3e548498922123ca8197e1140a0054aa58011179a4184899801d10922584be14b1187aa35ba211c491091e115489c95032fc2281400a8011179a4184899801d08460c2c112896116215efe89e90ed2fcd44f61e3913ca7371ad47da939b2f7d6236c338bfab11706a43c9588991fa6032c43c435124162163ef8ebcb10752646768ccd19ca31f460c8f4f19bd620666b8ced19ca313c5ce8c192cbe286c3ef82251a8e1ec2c3fcc3b12ae312ac3ec61323ed375e19e8dd6aedb08944398e129c7738ecbb68c86b01332646438cc5188a60246075787a99a331a3c4c8090f125e1c028576daeda3312b15cc73129a53f2811d06b2c56118c811587ba5f2552ac3cc325057e0b242045877859e085ac3acc2511fe328ac39caad14dd61c647e8c66abb70f64aed52eb87b6075c975586f8d7233bcc1c586d993e255c636586b991a255c63557e7866a0f1cbf388c3071561a60288284b0cf23f45f8586584f224ca254cca319ae32445fd8c190952313ac31c08d011e4602c30cc2d11fe335ac0ec31b08fe6072a73c07100de219a5e5ccd71832313c11294e696772cec5c38bcb1a59617e5998b7f178634b27dbc3d91f6d246e48d8bacb03f03ec1e4981f04656176676984d30b73b8c81d585998b631c46218f89181961366338c7d18323e246275389901261327acc62d065e23d48ae804102b63d643a69389002203041ab8eb59d6a103a5ceccd7186a31f460c8b9d189d610e47688e305da0c92ae1c845185d457619d915ca3bb570c8ee8934b04b18b433a8677304a14a4c2158238c5a19d433b8bdd3045615e62788ff18395646ac88f88b0ab15ac2b485b70c3d5c96b928c62a633314c6018c5d263230e2c29c3d52f1d58561b790ab2c29614678b8be0b09f2034c26c3dd2f1d6106c208c76b097119c8be5847b08e361ac24cc552526300ac23c8c31b9161165d89418af175e2c6698c110fee3222c21cbd524e31b9493886deb08332ecb8e90bd0ef55a5e13c969715e62bd476f8ef722ce31d4c1fd83719a160f663a898318ed60ee65d8cdb19162fd43d28c12b073204c484513d866a122489e4e699cd23a7ac1bccd3182260d641e8faeb067334498c8c12b0630e541cd8bfeb05f240460e582daec230c2c15c39506dd60a66228c49107a312ab4bd69723ba5a5c7e2962ab04f3bdc50d58258c5a19d433b84ed30472f543725821859a0862b61c2d108a54b3eb6192ceb03f230c1c6581d89ae13440c281da9c27384c499581b999e594456e581988fa10bc5d687012803500448d55238b1a548c37158179f064c8cbf8941eb02333b4aa19810b02b31f466f8c4f183221acbe14fc998ee5c747e4580f891a0192c06ccc51992333c60787df29f95a5e13c8938a67b0cbc3cf82a7301e4cf4448801302b2103cb4b92d29eb3056c4778f59301a1b92c09c7831261604666b8c7d199a33b460c9319189d603e44982a5267928be04f8213059a28bac06c58725a5601e4359806b0175f9463558098a2a4d32c03c7df2a5a601654f8ebca513383c1b951cd8fba4a227b2d28506f247345e64a059762005487692b3140a3d92c01cf8326465f845e48751128560069428379239a2f22bffd20105555ff622f830309755fe630097f8aff70cd41c457f9a3822342bfbc5190f5d40de28a90368feb1fd409057f597ee3e0c99197f125355fce6188f83264644e4bf8c7512fdf12444a157ed91963b7425e48c585b6231468681970ef55fae0748974838b07143bb57e983821deabf3c3351d615f964358601160e1f7479257e38606232ab98c039006a00dc90a52cf923a4b3c48f56d5ae624734aa59285adaa0cf40ad9284a39b05647df91ccae63123ca818491002a5cc28e6c08d0ea246048e657e1891e12445e45771901a5dc28c0c58f23015b5645382a52daa1e74befc58f1071435e19a838b21ae0e42beec38b07220f1c12455f3872a28646cc846124920dbcaf98658afb724d4498845510d22182983c79d260d51ee008801528f54bbeaee8c4ea5d71ae4977491192224b2c9754e7983920e747408e7923bd5f664c497d79d1a2f82beacc052a5a30eabe9c3d31fa15f465f88c452f9f3b1c76c8e80af9b0ce408257cbaf9243b45d88d86af93124ca275737ae6e328abe3c21b14e15f1617b8940af871f4c7d78a9f1dd13ed61ec8fb4af831f744ed57bf809e4baa3c4c3d90f123deabdeced91fe15eee64e9079283d1996475866511c95ee641d954caf6f298c6335079890a41e2bdac3db2f671aec93b57b197fa3b1c62857af890a513abd6c011002a004c53c57ab90125dfabd4c01900360cfabd3c5bb0c3d5cd6b9a8c84af4b2fbc4b18be6af47325c4b18c6c8f1f1adc0e9878eaea325acba84a098c4e2822a7cc92729f1564eac09592a75f005c9d747a58d1e1e92947c099251d12864b284a0a68f124c9a35403836e500a48dc91b1fa945d64ab9174af031f5c4ed552d8fbe54b27f9c79d1fe551861e89460ae5f))) (q (q (ReplayFast.packedGroup 6 0x164c03388df2a321d449784ebfadca366a45bce1b2d4a164c45b92e51d7e250c4a087150ea221a45e6929b2f5a507c89986890a2a1f9474b4ebf892a4184be592f0916f386cb5288b90b2622dcbf88a05302e5fd45e690612f5a63848998ddb11fe5fca6ebc36f1c1e50fa45bd6a50b26483c0338627141222dc6ed880912160e4c6eb89430ea22f2494d91f320c2507c959935b08ae3bf26ebc497127a06bc37292710032006c27a8ebe916f019c2c98a0910d25a9470d920f0c4e38eca8c8dd70ea2250c2aa8455248e06bc48596f10dca0e4c37386fb0ade5d5430d973d2a7a22dc51a8aaf1daa422c41d906b11da0bf4a1a8915096d50d6b9a97a512c66384606508b9036551c4b18cba9baf2f3494d97ad283e4accc709132941324fc4a08751092d164e9078dd72d4a4aa4033920f1bae5a9470d8f832f922274b69944f05d619944049519011a189c2c988f51daa4064a1a8a090cfe54e44328f4d2116030c47e95db996e2fc46228c5d1cf23262a9cc6650c4e23a4036861b0ca216bcae35435ad4a546422a86e70df6576c30d883b28693b5663a8be718da31ac60298e11875164eb5288092a3211544788ed529c254e42c986e727461bec30d943510764b0c167835d0726576eaed97352f465e94b03851511fa2a3c62256079972258c63a55dbaa8e2b9476f959d91fa6022aa3c91911fa5c12a9ecae515d63b7c45b89892c0a2fcc63a8c5f234a311a2c9c6270c961944ae3890709ea02242c994c9203954e6b5294caaa335cdc66b54e1963201b2907c6270dea5d3c39d95469baf019c6eb893f1282123c2498f73241e1acc6778d8b2b0d483e24784931ee6019c42f94e10d5e2424486920f101a28241ef835706b2569c9d14dd79bae1acc95492b7a36654a2954c6b31b16532a907c9090c4e460c792864e9baf0bcc17c86271bae490490788f525521abc484890d10be01b4a25834d0c9d4aa617c82f31bae49044a1874b205656744a1874b24824aa2907c08d05f240f41798dd72482250c3a588f1241e4adc935808d05f240f41798dd72482250c3a588f1241e53863a592a8a56f14fc313804f10be4aa4357985500da1594c5f864aa483189c37e96c7124246cc9208650a5531c54a9e4dd792861d2c38a80671bae3dcc76a8f4b22d241cca8c926b8d5e496e4068908a117189cb03926ea0e70f7c134c90d04d2242a06dcc7518e2602c636406780ce036c2c4c74f1179036e03392b520e64adcab04067a0e61624c72908901b61d3c91c8e37128624fc033855508aa21a44528da5121624241c983d90d5e5e245708cd7183232446278b51b1c22fea570d59f11fe538206dcae101b64adc00890791da92b8695b862716a21d3c91c8ae096a3422c06d90730b12639495b90892bb6637c24295391286250402787150e960bb429f925b0d5e6154b348b50a4b7204c6d29518a0e76064839508b81b642543cf879d24a5162637a86ab0e76491492d8de481b74adc31388f50b12005c19d80db00261d3c570c93f0bd247ea06dd2b70b122b8431388f506763dcc1988337002e63948448485248a250c4a087150e960bb4845926b01b52b8683c80130e9e421a2c4c62711ea4adc2c480bd15c24aa43a7922f127e1becb9352a98c4e4adc2c488f5017a2b8419e8f73016645a47a5801931ca42240089271090a1c543a5873b12820bb4845cb5112121abca8c4b518c4e2d44792c85f00d92d46328864f24d22d42570d07900221d3c5704589a56e189c792874f0116162491c91fa9e4b189c47a98e5256e4224aed908b212a41e400a8bcd20c24aa400e8ad331ce2ec401d8a5d07b224344858de524621abc3e891f32f5a257c3008f2510d2250423e833f20be5a8c2c3919514d601d2792cf2513b5639e9599089253600549548ad331ce6384bd658e78d5e552c71192f8a06f1a143ef9036ac1321a44ed55dba56e38dc24183c30e9625048159608a117639495b908921160f644868de50d321abca9c801525362f3445892b3283e5eb400e8a7b127e039c38a934aaa730f6424295db062e250c26b818520cd422e31388f531ca4adc844908b090a022492289430e2a1d2cc7388131b4a0cfcc0c9519aa3254e4b17890129c1639e84485030d5e388ca25508ba266005494d8bcd11624acc00e8a7b2a5a250411283a11552115484558e5a56e42249918e1b2f5e3edc009913321da005400897ad25360104ab58ad3319e2f34c7198e11589638e24183c32109638628a82250742039c213934cb19f1fecc6758df802a004c3d052b78ea24ada95dc8a325755c264509708b1bb14dcbf34fb1847a0f1c82e8fb0b1b7319cc6cc8ff183d635e62a8c630fee300ac6ad89109da5f9ac69c8a3107100fe020803f0112626c3e68797116563461b68c4a82bb1b9436e818102b9633e44a93a4b19b60ec63b58cb98fa30646488cc10f4a2feac64c01b002614dc4558e5cb18f0f545ae58c5891e4f12c61d6af03b963062479342b17f16e430f58bd943260aac5dcd530fb562e60468087067a5ffac5bcc7d08c6313ac5ac5eb0bde1f1abffd7ff082162ce17682e90f911e063c08908b1630bbc17987c8b15f30acc56cc99188a3fc45f858ab85422154419588399da620c62758a9991a21b464558a7a202333ac41cc7d08c6620a800c0712001629641e8c148bcb) (ReplayFast.packedGroup 6 0x47ecaa5929b179247cc899934b2f5928163e68799286525ee0148f4902ba454450292890cfe189c01494f51bca019c71e93332c922dc4197879917a24df4a2b96eb1522007453c8ad314ca2b2c530830b0736030c4b58601008a039c41e88d312f6047a999c02931821624bf8987aa51300a48f4c80312152816014862720d254a4502964916e262728a8c6b30da22816a9494ca82bb00a431392f102ba1e5c44f8d3922d23d745c2858f2196417a0aed2890052189c8f49195140a05743a787512a8a45440389363266639928a8c5091dda47ec455915082bb4654abf815d289a250a502d1950c4e00a497883671eba1e64776957f0df61d3c3a887db011228128f4c3bf078e0f24313802925e2019cba793dd0b124ccc8f487150ea247ec008929b179247cc89997ad2a96633c9a551e980524ccc2c4862723d2250c039806f2f294f761b380290b125fc49998a04a513189c014909f1bca4bc4033928912161d443a7871510061fec99991fb25362f248f991332f5a552c008934b8f4a0072999c49327894a2601493dd25114bc619b9494a59f232cbaf89012a1d4a9611e9418a51300a42c48943127e5134a7584952dd200449525245981a302490d8c06a40f481cc2a523197820e42908c493128d483e1d38bdea3d3189c8f451fb8e9e1d4400a51b589ca55fa7b2c6271ec92a7e54f98849ecb1d3c452858d2a361b943ce96ba9dfb07740c181870c993afe6118901190d375e5f08d0192022fc2570d7d32995282600c801b067e40b2415c6d129951cee066864e8da31acc31392ed01ae0f54a3586b307aa3404036890e8b2755bc63e442397ee312c65e8c9f18c60de6bbb91a486ef53fc77e8cd68053164c1bb80291ee6108c86583c7121615543a787512ac100a61bb924724d628242c980670c4e5fc4967928522ba00a4922894312820de4c008f652a3a47cc38a874b10d2004494d97ad002a0724347941f003a1f7430091b515161dea014c5930c4e457494292cf2fe20ddc923926b1412019c22a86d1127e4fcc43488a5241e28145e6801125365eb400a802922722b4c00e87dd1fe2286c6a389da8da31c543a5874f0e765694bf08a05179a004494d941f2f5a47cca8e801d0d0a072428a860120de14f6796877a88473dcca6592111ee60ddc504859300ce189c3ad97d307a63ab44868de50fa21554a8e874f0ea214f4570894110d2229c8308bcd00220054a0f97ad23e648c4735801c86ef164c211836721960ddcbf8848d06f228121bbc6270b26108cb1f90cb1ee60ddc4a183792db10ddeb1f90cb092a1b4449f8555114a242c0088377105647ea368c4950e9e5b5a211c5930da25fc49428dd708460de489c89012da9108e6eb85930da24b3c504806708463afc49f44238e9e108a6ebc5930c4e1b448ae9285259e5fc45048067065e40b49f88dd7248a25041bc98011eca54744348a0520c2004489996d524625f0c00e4dd7a50a5fc475f893f0e7654746eb4ebf90d222944244dd788aa1d2c3a797e1140a4a6ca0f8bcd002247cc89990190392039c00e830b044a4a2425d46d18da21aac39d855512111b4603386d114123dccac346d19ee6019c504951d2422164c313875b1d7e1b446eb92cb2122013a908cd9b0e9624fc34c970729813afe4a1894106f21d44453906117922f340089133002a4d6c95991ff00391b4631385930eb63dcc504806728fe375c35789090aaa1d4449e849705e21b44325864d172a558a368d3a30df61b445ba861f106a23c429f856525860b3c5254dd780ce51fc29e8a090b26019c313881312122b8449f9117114e55fc24b92112de2563c0d786451fe52b86313875b00ce1d4449e849705e22b846eb8ddda32a22dc41a4dd796aa59c40444ae1a7461b445ba8645106a23c4167970c9413164c03396a52646386c75f888f1bf625043a8873b08aa28246ed880925ca242448586650d660e4c18c929b20c2507c5e491f322724acc0e480e712c6375a504c593111e250422a8dfb0ea23afc70d932300ce014c5048f8327fa605cc018a052f5a2f348998515044a1f9457091392492377450d4ae1a266476cc70929a9413164c44789411bf61d4499196a51412124cab04a098b2637ec39d8e1b111e250499196a500ce282417882eb227e370c45b8a6b299522de8ca8b191071164e03386270b26023c048874f2646250c49f8df51aba21a42f185e92ad61b7437293a30dea22dc246840307f2101447a8ae1241e532a923c6b319dd483e1e9969a95c337d442f832b05a607bc10a87a127e2013c57086af1bf12b86b9e951d29fe036c5708efd99ca60546664ae1af162b849e540db98f2036c63b4ae19dfa43e47358bf715c2336a77ecc8d187a321cbe18c0695c35f9462598e1182922de2c9874f1bea019c9918627127e17a436e86f52a3a023c04889431aba55ac43496b30aaa4c74484890b0d5e0f1cbc58ae119ca31f460c8c911982535454f92928b27019c2c988b7116224fc4a096d30e2a1d4400a80110026507c53d8efd241e1acc6778d8b256e108a907ca05179a00540088013003a21ac033929b2482039c9a58a790d5e242440688489dfb019c87688c31ee6125c8308d8711fe4cca45bc59311723afc45b86b31b163bf4bf897f321172404aa54efd9d7e22dc35989091b1633bc84f8e1b2d4a)) (q (ReplayFast.packedGroup 6 0xcfe63395bf067d558e2768536aa8f3b74746554593c25342a9ed409166149c60ac9270aa7331d464492931821492e07c924aaa3f616465c551b90ee5e62a81c22504c509360f4824c8bab26544c889750baa03ac8f154d58f362db297dc16f25f5530616082aaa8d70c2442188caa87f20f4438828d1d7a357c6b250a390e2428aa1ac843060e232a2eac99d12da03ac2ea46238c463112a19c1c917d11fbe8e48ce30fde33228e4d01f2392305a5bacae919c633243f68c8c95d32dd45748c8ea47f316c621845718e12dd63f38b748e471c8c91f4cf7873e33da8b0d1612ff14f76b4691c11a56105c25b53a5882e34aa9cbc5370f9d4df63cb88032575114626884d7085a4fe4168818508a11f863f08c890fda33129add82f18894d2ebb28c209ccb18042888e8f1cca1dea6fac9211bea2472295c23d0a554cce1558d72a647124c11f83370721469e5d191a7173d4a16b6f8cc48fdf1fbc60a5275999232dc5f88c0f2a1e2d246395263a5864e5a8fdc7af19ad477e66f8ce52082335a8dfd5db18e546d6b8781af128d46ce24796a694b707241ce91de8da706fc8be40298da600a4b6394848da700a4369957a8af313fc52d8578a3235a2487993968da75b2c36945a783f223d22d0c5a70b421dca8c0c52709ed159e408804f0acd45464828ad7133e23e4b6e511798aa3174bc08c569f03189c36f914b24dd3d9664b9781196d3c9647c8cc49e1b084413f4e779cee334218fc31f04220a1273bcc9d19165e0466347e18faa1f846434e6583824702707c0d706c90a8e19d80130546540c2044df59f4a46fa348d51f0d2134468ac89209773180440d8d5f11912dd63f98c8695d31fa46654ad399ca337c9708ccc95232b4c3e64a799dba2cf2502cc6b187a2cf4603482b98863e1c63847dbaa9623e468447518f32344400a474f99ba332c4228ce88e971fb43f78c068da700a4a42458999fe31ea033cc87196e26e4607402980ce1abc84c8028867f33046278ca31832319c5fd830b1d02383c8cc41f79bc6532a033c0670e9605766b691e727d9019e01480670c4e05740fb8797113e0cfc369874f0ea216245dc95452ae622dc41946d3913e1e5ca338e77222e14dc71987c703e60bd493a458983ee0cfc01486271a72227c3cb874f0ea22dd4c648bb90ca2571c05996b6867f00a43138d39113e1e5c8ae9285067a3d945c291fb230107de0ae802900ce1624415858903ee1f6c0ae80290c4e299436991b52afe006400d879911ea4dbc1e9833e8da707dc5328589232a057401480670e9e1d44aa297e70da63bb4a36948700e239944558a048b1300a42c48d8d03ee29942c4890894cb01b48d9885e8da71bec37e8eed10be01b4bf34589805207dc3ed89070b125fc48d98a79115655820fbc15d0052019c36981f710571fec44a8a05121107de36987db02ba00a40338627105654a4325864f10be4e8c53286d107ba03342258a91292a07dc0f682d30656024404698c895230cfc47a879924c52996313882b0c961bec327900b0da61f6c0ae802900ce299473b8a912896452c00c92709523189c1a680d111ea52543cc966c94cb189c415864b0dce54a4369974f02ba00a403387151f022992535c23b0f992996211951d29fe38f4548482b8da65d3c3ed815d0052019c313867f0d66241c2c48f7329fe54742118a0510d222ac41586e70ca2030c53287511e192996959941f179247cc94d8e7926b528162c4893f12821d4424b82f5140a6282415ca6b15d11b4e01486d326461fec44a97f114f11b4e369802931821624bf88df52ac11b4e3ed815d1e4a54a441586270c961b4c9d1864f005253d4ba7806714ca3e06401890894cb0f7c1a680d108623ad45324f258ea21d3c313802929ea5d3c03386b3120e29e4455893d1ad20044bf388f114ca0e0cbff83d3232129e67c093a492f70cbc26184310582103a3edc97b005239fc3ed890b1ee63c923edc62712f600a473f890d0c861acc6f294f5244e47a4313802929ea465403386430fb629e24bdc02923d225ea574cc7d1982313c6518c91199a319c5fd86010fd23a04c1388c894d7551c5738ae915d63bdc79f898914d635866388c7318d61fa47484a6ba1f229ac30088c90efa1fa45b8c1c917e129ae61e8be9234a31524bdc0291cfe29ac4bd8f0d12f600a473f8a6b16e238f4033815d22a2379431386e70dfa53fca8e84230b26250c49f81af10d21b942b78d611832337c6668ebd248b357c9704d619c7a551c5738ef715623af492b8d61181d40fe22b97771d192dc6033802902ba39dc31396ef0dfe1bec5b84e7791525dea5b8ce7715cb22ac49f4ad38f3214da535ca6b1219108e672842318f12a46944954715222ba46388c6d0dae31aa548d54721f22b9c5748aeb1dee3cfc4c4924506163a3c61e89a118a929ae033802922a21d3c3a891e931921c544bd8de515a629ac5b8903f14ca0224b6380290f3222ac16a867f02ba019c31393c505ea1f3c27686e30dce4e8c15985932a3a53fc71e8a9120322b94944d8cb19992b96aa390f915ca2ba44df8a531e7e000484d87770ee607040e3917c95a73dcca654a91884633924bdc02912f61d3c3a88a911f06633a548d15112f600a48f48de50ea21d3c0148a91318a0042548c627005253d40338a79b18a29963a8874f0e2a) (q (ReplayFast.packedGroup 6 0x466abe3c4552f8d630e1ea832d1e3608cc0d498c2b1ef23f4659536da6da1f2ac7ac78b0f2663ce0c381d890ff15d443f881ab1e31ad47da58efa58606343ce85bd09ce1b3c03a58ed87965a6ac75cbbb00522f6ac74c7210e2e31440148c4082d7071c0b584bcae0b33dc3468904a17742ec57b4f39988e31444aa88731e7140deb829036b1cf0c2c3ee8601008a07243be8a8b151a36d45298ef71d9e15243d691ccb1cb21cc3ee8f06b1bf1cac6854f079e0e276ac67c6ab2371186e30d8073064963268228029313928be197801701a218ac517864f0c9a48dc2de984380de1c4ab2dc935126240ecb2d845510d20cbc3cb8861205a3d2c5c24f098e762fc2517ca2f1e115cce14683eea74b10649d2571d99da1c6c65956c5ae3a31da565cacb17f55a6657994579b324dc647e865d17e2039c622498193023812989d31302454bfe6388c4317de3a0462d4acb98fa2b2c627524f98e230345f783af1f2d481664b8ca30dd6325208ec11d212f0efc73f507f836629c27f4c8ef0c6618d4c4d8237214d3ef647e8c4e823b376c08e4acb99da52ec5654f95ad8a3822565d6c51c090476373910f0ff636949ea811d005239fc48488951c360e4c1ea8d9b0cfe0d245658c7118862fbc64b8f9514ee287c7408c5b1f06096c49f9427092217843ac4f959d8e1c547a44acb80521486375875e884b47e44c8434997f630646608c7d189e32cc6488ca303921cec02280e7238d04766c687fb1b4a443c37393d50f0619fc35986990d5e0d247ca8fbd2cce1abc359867f084a31fc6288c1b1c7e2ff464992052032072402281211376347c7408c69023a4bfa212c6eb1e121a64359842517ce30ec6028c6d18de0e8407387210c4e148481d8c5315e628648554521865e23d4a4a8799159510963758f090d321acc80c8425187e30045f18c4128ae1c843138f2b2c9230e2212c6ef0de21abc34c86b30cfe0d0421293ca801301140e489bf1432294c09093b30a9243c429080df09ba0022212c4631c121c845798af715f226fc50c8d991e7e262400090971e222f7c5ab8be9276610948c48995135e25d406480eb224202b27dec78317f630646608c7d189e33b4a5d8ca319224dc40e4839d008a039c6f98fbc9f2b1a6435787fb221e1b9c9ea8f9500361e64314907f09ca19441a988f49f2b1b9c7ca88ef0f2e1e6c10980730a1219440688ab91fd25a649274f95a14e028c0f482c7059e3e5483f434988261abc88787fb1b4a242c1ab834906aa6324b9990591632006c272907eae67610c03997331ff163263fd890b0726369488786e727aa1e0c328926f22fe599c34c86b31206633c3758cb530b26322c67cbfb18fa313c6768ca326e229b2c21d8430b6e3fe477698b30649632633f8f6f196a32545f68c6f1816403402289591be607247de55d5881e10240d79286a21f1fecb784ebba21e3aecaea58bd98a62534633506ba0d6313a822d04519d9628e499893b0e566062c4ecca91966211465658599882118c637582797d6325c7778c6cb033328c4a68c6cb02f3aec1b6581588362462a69c6390c8e534ac05c8091b6560263a0878ab00747646fe808f26e56006676965f1261175e5208a45133a01842eb82b8a2234804888840aafeb1c1c68857f3830a06940ee57f19c0a118cc5e8af2afc3310c38d8c40af975cd4a655615946227b451a8a192076436cb0a561b8c4a19e433a81b52c355e96b869372af47318c62e878718bd5e660da93729f573eacaea8932ae4f1a64057972723b15e566148c711886118cc1557778dce4b12baac33b3145577eaef8074ae6f24046105155a3061bf48aa51d98d3218948ec57358d3218949358d9b121a491c40183d3078e02bcb9391d9a3b235b2b93c6990c4a586cb86c08f036a37f49f6561ba6e6040c32680190e1e1422a25c8091b3502be312864f289602bc00c8d6d2c3619e239dc0e70d0a2c721c0c6b30c561cea09dc6b3027604dc329818707014c6e425931aae0f248442c8e58ae0b293c6be93a0ade31aac48456efaf9e3142902c6b3240a38fab75c50f0a26343a0e2c6ed0389155e2ab8052a80f1cfca0356e9923e247421b8e58adcb141c32956dd8f2e3ec64018fb0abcb629caf256d9836a1d621ebc8f111e613da085c6b1021601341eb80d7026d1d7e47e8ca88a47149429187598eb200a43af410b8d4a042a0e8cce319aa349c66e410b82160cb435883d701ae4e7c32795830b7a5ab2085c6b107ae018c06b939f03a2193cb56810b0b7a0cccac156d7a7f2517c03a56d59c6a5212b69c01902155b3617f845923315aee48e85bb0f294e762f185ef0f25477e1e79070a38b03641ea86b3273a04ea6abc39b044a355c7744a81923e24744f4c70b21e51c7e197835f25aa036428bc2cf00e904760618517023a471458e4517996a189c068964929ea1e645404231846227a44f7897100fe1c7c28b86588b4300a462c45798af2477a0cbd52b2a4d06560cb819506dd14062d08500ad6f34bc9d556b38df25b32021c0430a9559c66338c6312c2314ab36c39d17f159a647c8cc8aa5f0054a975211914e4842b29c48d128529ee00a8011002629eaaedcc05076a2f9aadfc011002a004c8f998cf2ca64182ad2d54b0022005400995879b024be2abfc96b269501ae20d89a100d62462ab5c8031d59) (ReplayFast.packedGroup 6 0x1abcbd6403f802a004c00880312f5a29843d5803f0ad61d8c3ac8b9d28f62ae449f88b10fce2314324800d1e3e4e6497c48c5a57a4be23f3c041007647bc2b288571d8500fe01897ad0026004400a8b9d003a50c401f8bcd10e600440098015173a00c4bd6803f179a00743f388c4807f200401f48c58ad6507ca18872112622bcc76f856b283e5fdc3908013002200540c18a2b144a43b45d88931223e2bcc6cc865d0f6235345628d87254500c62b5941f0026004400a8b9d003a00c45e687dd118a50c4439964e918b004c0088015173a00740188bcd0fba18042b587630eb2507c0c18029177a1c5c9d08a731b323bdc54587730dce2e6455c893f123a21a4bc140318026004400a8b9d003a18042a0856b283e010401d8bb114c21fa40188a5d1006358c01f87cd17a200a44348d07107a2ef4464984515820f1c1ee8d9925661cec94d40318026004400a8b9d003a010453087e90c0215ac3b18759283e060c5158a2500622ec473888c5286200a47198bbd14f61c5c41e87a5179248e451f8e9d14fa2a2c560915b0ef6431c46498f9214606fc7374e9d80522ef42b5941f0026004400a90ed1b32240439d913900062b12462ce71008a004c0088015173a007453087e90c0215aca0f8183145628940188721247a3e4446290f109fa3a7457a8af71dee3cfc15c88d102e21dec180916e918b1c843f48601149e38bc52989ed151a2b0449c8171057243bc46888c91a5623127c8d27d149e3a6a738d29b00260054008824f254615ac00a8013002200ec876984723b536e61e18da189060e3a2b5c0150022004c2b54b9d802a004c008947b15724f4c951456b8d3215aa3b0c6b51739060e0c1929b0022004c00a867f0fb6362c9514183830654bc0088013002a19fc3ed856b283e010401d86890d0a5eb45ce91f28307060c3ed867f1219060e3ed81832f5a004400980150cfe15aca0f868925360f54951456b8c4a3e420c1c01500260044929818311721f6c33f8013002a0044020803b21da15ac30993eb145e424c9dd90f31a6a2a14224456b8ec219fc3ed9099179a0054009801103062984935913321da01046c4941f0ad647cc3ac8685127e4a6c43490891f0a0f545e492b322720c2c1038d568ec319fc3ed92b721322f3445c818324d644cc00a80130022298448490ed00823624a0f94310ec221cc6d091f30d0a4a6c8448f852b9a2f226d0c707226256ac329812d2125060e00a8013002229840c18bc92b0e55820c1c18325361f6c0098015002201048768de51b1247cc342941e8307128c3ed867f002a004c008803b21da04e409b81831bca0772684ca19146a12ea5cec80724112a1606a81d5026528be9f5870705a22472309c61320491a1e383864c8ad71a1c5e6856b1a121f54aa5456b8d0e2f340098015002215ac00e87e78fa6552a2b5c013002a004402090ed0fce5eb46c487e72f5a19fc00980150022010401d87d10d0e2f3453087d914ba15ac30c91f3283e3f4c342929a8fcf1a1c5e687d72a951a1e3e8867f00260054008868712122a12343c0111762004c8768015008219fc3e88a2f0d0e00743f3954a945f39c43e5468780260054008804100761a1c6d086190ffa15aa09dca531b323a6c8c48d0e81070d9c66096ab070233b45178af314323664041813b2712362c5ce408399da020c403984f30a62e72517c36719825aac1c08a2f0106201cc2994be945f31f46608ced262e32cc66b878306ce5aac1c08c911b724e245178c191436351c702871527da4506285934c9b7331f46608ced1c12328a517d3890da22e7209dd4bb027657024c0c3d31cfd0e066609905189e18946dc8a2f25121fec8a0898107021932944c7ab1832195463e8bfb073a33b42318cc117262d1c6728e8d1b36441451a87d119224a2434786010e4a0022b55c6990d666412a38c515269e1e1a57ec5eb0a52608a517ccd71982641434c8bfb189e31f46768c19044a28bc61a83df173a62044878a1b0fa2201c6dd8c91199a0114a384a2f9982641466b86990c4a1e0c666981115fa0cbc8ae902d145e2ae4068947d8c9e48662de8f7895fb30643ec8c4f044a6174c26871514364fb46a396aa945f1a6431292d322ba28bc55c49819982641434c890f0c4a2fec373878319da31f4627947d2432013c57e864f0b7a142479d8ef30e2a17cc4c0904ca8fb0f4cbe58c4f1f6e0e4c5fd8ca31b1a1aac6609905005232cc39d8a77143e096c94ac4551a7d48663fd838107a65f2a1c0c38101a2532a1c0c39317f6313c90c83810052386c4848895196619fc34c86ab0f8e1f2465183491982142c10d83cf0e2e3f6461a52198f321e6c55c43818186313c60c839317f6366c4848ca30cfe1abc35580e7192252ec022811f24f626ec10d8d7d0f96142c8374083b20a328c676872118fa25643b180831fa60e02126c24d05090e066278c7d19da4a545ce413b99461d8c63e8ced12b21c84c82947d19d21a0464894cb010733b406b83d5318e020c09d804d2f66590a041c083318e335c1ea80d70a06141c55c833124320d84969820d30b9020e1ea80d70666020c1c0921906c216f40c69772b20b1d8c565cca30f062b2ac81cd4d0f65640600280d91c3163fe51889ed126a52ca30dc6650c36509ac7ec673036a5f9ac7dd8b52fce06d433c58f99086))))) (q (q (q (ReplayFast.packedGroup 6 0x38ca3e2cac3119d1f0e642871b192518d66678cb70e3632a2013c0271665114623d8408863f11ec00e4317a88a1f3c04588c284fb33ac65080411961099e31a8633010d022e0db8f74801b003401785c11a5e022a11dc86d19c5073e47c8ca8811752144018da4811350b4a124087810e0222017c3cb20e24fe4aef400d879623c41988333001a626c0e7802f011616fc43296d701ae0d4c133408b805e00340e78333066223c4c4d88f30796217c191808b0b6a17048c0865101ae0d4cc34408b805e00340e7885f06462194199833111e2626c47983cb27f25b5c03a80d7063e01448c0845131a900be00681cf06660cc4478989b11e60f2c0e6802f1f4a08ec43196d7059e035c045423b8b8234ba045c863063a0a1413e80510476149c8c087c7312222cc0148594805f0f2c2df8fa510c65b5c16780d704cd00361e587ff001a16fc045802f1f4a5b5c3248d2e805f2b14017408b900a16fc28487ff10be4ab45ca802f0f82035c02896a2801b20143ff8333066223cc478800d00e616d42e0865101ae0d4c0288d2f10be0c5c1eb958f0113022c044801c862f1ffc42f83cb0f861efc13d8317255d003640188050ffe0ccc196832f06620f2c9fc87c510be3e94431800d2dae0c7406b80512d461f0c3e083d7104a228cb64859491475424268482591e623c4014859520b624fa3e2c803005e03644c5948488a313640d48450839f00bc1a9833111e603644c580d701a21e5c1e5989b04ce073c03a831d050a01442939181104a1f1a133c5bf0a0601d40288e30839f1e5c95d88f300e616d495784f723021f140288280805f1e5c4518267257600bc9c681ce84cf23cc31586292bd20834c4d41cf87964dfcac18867111a4aba017c8a307964dfc3cb898b005e215c78f8e3506ca5bfc38f88f3066600345ec86510a06139445b87cb1142099c81e81cf031e06bc26748a3a12a228c3ff83cb26fe1e5c7ff8867170a16fc4508651003a3d2c47986292bd2083404348a3900a1ffc1e5937f0f2e0244451823b25663ffc43385bf0ca218a43129396a5674dfc3cb88571e3e38d447987cf237619425c2c7ff07964dfc3cb8fff10ce4abc2df95e90ca2083431586291709053e0a786e293cb27941f7424d90121acc9728051049a0a0a44cc899112e0072951c72b19653fd640898bf0ad923766d8858d0e9218b436e818111421e5c7fa8b5311ba262c7ff529b98be31d46238e8117e54a2665b87eb1819499665487eb1815494e66687eb18312c268ca86dd13be1d6458485bf2e1148f6ae394810dc508ce1de823284b360246ca87410e12040412c523b81b201d2915c74112894826c79878aa3e7035c3568686a3df2c843b88b249b8b1cac6e28b20a2df0eecb4d8f1f012944e60f28d64a26731fc0148c6e8a57124c24a852b003944c669d8838a23f1d543a9801ca1db24c41728934a16b1a0c3bb5087803a1d1484350a388fa246a845ca3f1b4941d639594a8a0c331444738c3e9f23304c1e38c489dd7125400e470d92421c348754ec3920232a2474c7070149184641a8d1b11d213d430885909d3b247441988350e161e742c84e71993231ccbe88c5c9cdf51fc4a085ef1285360678f863f278d358e78f807512462f462df864a979b4e6478f4bc98122127a5dec6770d463c825d8c3bf06bd2e765fa8c4917331a1479a4ac581b2262a55ccbf319a632e47528c8894f7192c32685bf115d29d621a892114f61bf453a4a7b886a247c49085c1065e005c53d90eb00ea47f4058939894f701bc0c5923694eb10d448f8921065e48ac1628f1e94cb0cbc0af8eb5093e37fa530c32f086a4efc9714a5d8d3214b44008f3b20ea6152277d0a709de1f2a51fc3cf1b0a10fc7118d2f27e228fc35a8812947f28fc2698943030e419a51fc487090a49a426c82cb064d28f60e4868f0ef92836643883d19151f8e77589048c0f011430347db90d662120c1c22515aa351c3f187b080772974b744031857e09fa00ec0110fb500564c58922802725945064011830600540098011173a00742b5941f006228ac5e68a3f286225544ab894910e647cc5e48ab9007663c4bd687dd13b62a9c4e9930f2d6628f201dc013002a00445ce801d006228fca18895523e6255c5e4913300764754562403b8026004400a8b9d003a28ac5e687df006228fca188949157225548f989571792110453d8d81227215aca0f803b06ce42fc112839725d62aa4932929a947f28fcc3d4a5d8f6a5c1a51fc029145600c40098011002a2e7400e90ed0682611c51f8bc912d625848f98ab9150248ec7f288b11282125c0c98a752456248251fc0310026004400a8b9d003a3604830895f27b247ca515c031002a004c0088a2b286228fc5e4908b227236049ec95be947f28fc0098015002200c45ce801d12c22ae44b591f3211644e45889092947f004c00a801100622e7400e896b1bca47ca515c013002a00440188b9d003a255c4a48bc92b4a2ae2512c2251c2500c601891f30d5628924d2c145037a116c39680e52a8a2692512c013002200545ce803123e629848459139162224348499540918b267c4e981210cba06ec38a93868fcf2d945324041964a1cac85a403f844a109c3d84031973a004c00a8011008200ec3b180312f5a00fc5e688010fce615201fc0312f5a1abc01f47e78062) (ReplayFast.packedGroup 6 0x303460d8c0718121c5cbe4832531e6186c43488951c764b1c6085081ad4a4f544808c37184a30a48408be118465f243f8832531e6186c4348895258e30b28ebd1d7321e2404c28ccb719326144639590f924e309c612978d164161464ac805aa3af0f7c1b3839315f226248eb8901196e31745bc8eb918e5475e6148c1f30a23082060c0c1010d2d1648486ab0f0a0014c6a892108864afc9728b45121219fcbd593d52d4a512c8eb907b321b24047384b45921219fcbd598d527aa4afc9728785000a24840c28443005209545a2935b243a3df4480897c9efb3094614908118425f3c5f04b459efa2d1449f4f7d9d4e1e047be590ba89e64267538942b20f25040db893eb20b00743ac889d127d63ce7fd8d4e81fb06dc4a0403d81fa00f2c6ac785317f217478f51d187a60d7a7fcd1d1195123b65ff8901181d1e1648e891f031a24243878075059223b43c286af1ff1475e61b8be11842309c60f8c25183a1cacbe74d138d4620042968d130bde475a7a7c9571e9d5d5e197843500d2103c058817d14c10a463f5883d1d7a2afc55692e10ade2af44f689010522309c31394cb1d6e1bf4741429192023d3c232846716be2e8c3f5883d1d7a2b0447c8c33157e2ab46b292e1153215d468689ff05225d5c47e87a90e3630d427c96570e0e1cac9628c24852308141008290b137119cc2f5315a70e01c40c39314b10324045ff587b9286121c00e581d811a60726f8c32d071637c40d392b2b0d3304c4228c0ea77f170496193beb0bb593c4a041d783ae1adc3ca5855991a322cb1191a8b09f1c1c4924e0b88b2116c20b8e0ab09b18fc49158478616072443587db2fda2afc5648aad131220741f38e8ca6db4db43e3584588ba37348589198930f261ca0f4f5983920e747ac58119e7e507ac04c7171e6954269218ac325251b4e3bb86d30ee5273621f8924939710640a083f092fb423c7384289888e54220a5c3f107de44840a589cb139a25d4144897ca17742ec8b94f77a18a432c7bb801cb00330948408721005230dabe8c0e707423b1c76c90aaa26b034c89a50098fee4022bd9d51f1a925562964d2c90d9150cea198c6a9e6b25ac79a57ad836e1d62bc1c957069d5dce1e78b60ae13039c814873aae0f051c1f856ff86620ccc04356b390860a2c40e56ab81a65aaab57ce5912395aae1de835e9d4f1d1475356a98d86507a949c7f725255a8e54d8f2713ed03161d58121023e06fc062568b92862504b87964f8bde1d62a98d41f03921b043bd53759e4e3ada52ac72101ba2952950ced90e750c9e26984d905d60c9a914c7172f9d40269498f27069d3d66914941e9d4f1d1c00e49db93b63b844734dad87e21b345e4c9d514510cf619e808691b3006c3cd90a691af048409180a9018d22464488893003922ce00b8ea7254217b4459488d8352069c1c8444b8fa621d4b4588c8887b023c5e4408390aa370c42888931122223446c888f003a06bc0d4843d0896235c0414911865e103a041d485299603640c793691b5a020a46bc8511b86224c446888f1122007421e81a9035e235c46a885508aa23f49d49485198a333c06c849b031e32649b48cb71296374464386af12212bf66a48ee888972354a42931d299510f646a843d0902122c225931d290910f6a658433087a1262041c083189d299647788330bd220da14dc32f05362bf43cb8b40853723741978091054a3ad4204848905f22f54532836306be3d6434c829a9eb323bc317862d177b20cc41c85b50b210a6e048832f22ba23d433c8213116e1e747ac80730b220a6a532c32f1d6a0a94204848917aa123c04680b102fa29943128699205a35b439b915d2a612bf61978bbd06ba0d7c04f8409081e06bc57e801c977b237419783bf2012027c15383630c6223d43ce80872bde02c42059375003a06dc5de808aa6eb023c862849ea0131024207954b035e431400e4afd816205f40af86250d321d24b1f937491bb0cbc8048429079e027c1af840908a2103c23b8479003a02c40be8bd502be189434c867911ba2bf2318c6310c5e021aaf4c93f12823e0c0db801ca01b196432f87172019577e47792d306ae1934ae6c5bd0c9d4a462449290ab7f03540c6864cab570c2c3f5825cab4b4eec38792beab1f22e43b18c7f2b164a4aac3c08f0122127285bd0b72741560e35789089a07340c9fd4b07a57a27a438640939992321c6628bf1198e311428a8b0701ce024aab0c8e11921552e2078409035e127aaa2c87311cd5506646896b18d554be4e98b1caa133e9448f548192e65204a54c491091e0072a40c97312864f143aa801ca8f7229c88f547395861dca93cd41f24f20dbaa0fc96b283d50c66188be11852273c6108c23283f180451e4dd5901a3752a00c42d28014efe20595a9030201d2067c0cf010d350697a8d41010d4e36c008cd6a5f3336463f8c5118363e2463452eb865a0efc96d808d0366092453852b3ad5e076a957c2a72d51082e621903918b500c610580312b894ab6293928d8a06158a120c79b048241943e451d78cf263f433a5131a3ae32845fc8689191d416e326926325191c2606c87090c993dd68329473116617b433a4e3197fa21b45fa4bd99cb21e2c95e891d0b76218a5c2c01d048e555a45bc2cf0425228ec5a97e690cb2ff45f6804117d520963cb889f2262)) (q (ReplayFast.packedGroup 6 0x1a649c494ad015d62ceaa1989591fa1b82a56c69930153ca67e2991b1d3d3c1ea7f94ad04f255847838f2919a552b6670989519cd15e6bc694cb0af25e3442f974f00da36ce3558db2a29f23fc99b4579af1a532c2bc978d00523d5cb3398b327a223f46648ccf198a6394be98c868af35e3401495071eae53fc6768cdf199a339466b87d30af207f4a6583d3316652b4a5d880d1306453c7e64579af1a3d5c01486bf0af262cca65591b8e2a142c9f6457999ca333466b87d319be33b4b3394ff295a4f442a08a9b15e62bc454c8edf155a1ea4b498578b1670f4c6de4f5790063ab4c8c4a9191e23d5cc6a4329865202441768a913165645640183c732296466bc694cab22f30842318c36b1d3310cc748c3ea0d34b34a654d1387ba41a220ecd13083964565868e55058e085ac89c1ab09a56446478833386620cca934c4d909a206a493450a598fe330c60d90a51925643e6308c5b18c6314c6018c5510da46a47939292ab7746a4add590b8e2a1e92c79c3c720d163563cc879b010d62ee0388fa52d11625664997e519b161460c482cd06b61122bc6cf7324831bf495b89210d664eecc5d9240aebb0f748f45727993a2fd4950971eadef250c45e8ae509220072b77c77b1e5a3b1ab52ca752d3d50065d68fd508fa1704a0040b7866a1234b2989410bde5c3c458939105e635cc2088439016e057a125c2f504955a764399894ac731eac6108bff186e4474512c463144958be10c98212eb94ee66178c2118623d3c6155209a73a178c90452bfa57e4e1e0d493869f6323cc4778fb0a41f4c545f3920f17c14c5698a83ab0752301298acc21075e2ffa95fd387262a0762924d165215e2f7a916c96b18dd44366728c7d17f63304a0f8c909df72294453801c9baf53ac29a8ea89a9f32dc65d883d197923a6657871b07f9235638d8fc486670cb4199944526d91bde2ba93b88c23327c5f58c970f4a30222fdc7971c8a227c7af81b70eb239bc74385eb1d510dee05286ab21262432192d58b212a336c4aa8cba814b0734052425597c2309437b92c6814b0954052805d257e0954052910d064a201c3fd86990c4a243405791d906f63bea17fcbe50d1e316a052d2bf014a31749e99742814b5a949e9969f27a60c943fd9631064a20243fd861127a64f3c12a909f100e1f4428a80a52f9234dc20988d5245a64142e2889b1a9e250438a84552492360c5378a7314ee278c7178d47138a2624b4e8dd711d230ac6078c73196e01141d589a50392456c2a484b50bf60bfc182985e91d314543d9890117fe2c4c6108c29008a0ebc0e48e850246048405488e8a4931a246eb522daf92235428a9907092a21a44a187151d2e4b1c3408bee91ab48b4775990a814b0c9440487fb0c224f4c9e78255213e5a9440387d129421cac46a8707014a375c96386e112021bda5a2c90117c1235646a86810d122fba46ad30f1b322bcc5a2959930a1214628a8f9d1b051846192880727a63afa12ac325100e202402992492c7221448ed8ebf2c720c944048851257e58bc12a8c0f18ba311463996f719310956b1c83251012201c029924910a2476c12a87152c5e5a9430888d52f0221a449f94a10e565a7aa8fcc0b0e56306a46ac3251012201c02992492c7221448ed96a51552287cb4f9639064a20244038053249221448ed82550e2a1fec95f872b0e2e5284a8f893f0e0e235448e5639a1124922b17d24921120c943fd8807198a4924404805310a2476cb174851a49218944285249a7a6492299cc6990e15492692483250ff658bc924982f064a49244049881064a201c92495a5064a201c3fd972726722f84b0dd8e118494ce64809249864a201c3fd8809181e321c6628c4517e25c9cc708c98a0570e2c1c4902b002e09227bec901184d3bee69b88f51f163bb2542cc9b13063272474c0e51e8d214635983251dfe243412a87151ada34cc092864d0c9e1c3c8dd470b8cea19e4b0d81b526e6193a308cc9912024f4c6124255ad4a0c943fd88090fa22a1412a88e91856303c6228c731952331466782251df6118c9248cc7143202944288af3123e4c5c49d818d196e21a472c870b05860b2430848e9864a1fecb178a8504aa23a44808325101230dc5ff8c1d1842118cc188d3c91d30c943fd8a8504aa5a9440487d1143628646a38af3120230dc6138c1d184258e498b933911d230a2542c325100e3afc95f83250ff620245428c0f18ba32646228c732dee3312542c6d9064a1fecb18982f064a20243fd880700a65a947be86b3257e2a1428a934d31015a7e7618c26950b2aa450f8aa713a614549b286632a3e03743838a85000a2472ad2c90118453df6192880907be243433f86ab257e39c4c178e71243a24047be52bfab4a34da8ebcc6917fa5bbc63f4b45a0f624045ff8ba316be2c4c6138c251852307c610978d17c2308cb4f9845008a1fc45798af115ee0bfc1828a531b32278c79f8e9b260a456c8638d2c8f0b11b469f44439892318460997d117e90c96484890b168a1e1400298d51242110c20993d5257e5a9434c86ab0d660c948eb95992e6e1174ba1508198de117462c4325968a63549ea890b0f0a0014490844312121acc1ef83670d561abc34c96a510ba42048478c99199e2de464397c9064a63cc30d8869112a38ec9638cc4a1035a948408bdf1816) (ReplayFast.packedGroup 6 0x31a438d887312aa24c45798edf15ea3bdc57b8f3f32ce1bb462997a30a161f4c8778d9916362eac5b386bb18064c64b94830b2d0a465c787884d11a2315c8be8995163a5fdcbf5596798a6317c63488730fa625548778b1b17562d9c3bb87730392071c0e085f917ca470435d88cb18062134b42917cb2cb388c90e596398a631844358c5d107a300c90e97c3077e30e24f4d95d0e1a240460f89e92579655ecab8c66b1b71acc4875207814a61c235dcc5f18a631a49aa98db18b235bc62d80a532c22bcc76f8c6310e63174bd18daf0a16086cb9a8d6f07ba317c88b804d0d7620342b49207012250626b7c3dd1add636e368978d31b528961d38a24b2c31c6c0c2595fa1165d0acaed95d2a6e49541bd595daa6e1c1c0528df52d5f2c441bd4e9d8e1a00a4b5782c3288e3a72cadc5a118d1612e631887326aa300c3f5830b09462c6c5b3893115e62bd457b8af91dbe3bdc79f89892d0a5ca446881c51d1a2134c254fa188ce3e82cacc87b08ca24cac5ec7150e42433c62b4f238e4e3c8a9aac4a3317a4d544ab9957814a318acaac7eb0616399c0b792fb133a4c6c7b057338f321e6caf7446992ea25c425384692e6550ae0da942ab2a720fc436871b26eb4dd4748461d8c3a177c39f8d32b2a3142c38a8d32b29f379434c87588f7b1ef412198e782c623d2c5cccc10c023392bcdd6812f3545864b59160a6131a0498457f992d65fe212ac255185958561b39614a5f725ac97d4349a0320d229a7d34f19d902de01480b6b09325acc245813924e604a6bbd78b1aed57ee32a95faaddf1a14b77569d92ae5a72924c96b249161164ac9844a177256485d5855b0d661527acc96b1eb13cd63428f34b02f0294b45550992d65422ba3c96b31cd39ae3ee8e6aab930344ae44a3f814a28fab82c9692e095c061b39816a36b06c48da543f8fd650fab55d6ff2e8d41de3179076904b227c412546da8da5b22b3cc62525ed48f6479923ca2ab189c8aa4dcd92b23732009c68d00253fa63168fe894b71a1452d55d182aa62e2949c96b252539e63428e78ab9f18c4ae8522784ce489a849c0a52125546e31397008c5718acae75449865a5aaa3a8c7d32a3518ce3198750a52318c4b3c4edb866a4a42119c32d04651b5644f8eda832f240c0cb462b8daa099a19cd44901a1058e314833881a30cdc0b1408781a2021a0a8c151010d05560aa808681ff03fc04340cd819a021a065c0cb010d056e0ad8086817b02f404340b38166021a05cc0b9010d02d605a8086867318ac04340b18162021a0b1c339010d029e0538086803300640b1415f8032057a0b2c01902c9041e00c8106802f005c0af594d802e0592081c0170205041600b81049aef30445f98c8919a635dc63a4b89875e2e22c73c3af31cd652e904893eb2932fdc5f38bdf215e2f92ca3cf271d214846048808d0eb24842ca2ccb319821c5c6514e479c8e32d29c6d71d2719391e6578cab194e320c4398e46b2871c5c300924d0ef61bacc9c594199ca33b466b8cb319222fec65195658d12637a0c2c931220655920bdc18502f64abac9fcd6b17ed5db6605976d195562dec5b8cecb27b645c60e5077a0ee19d2bf7d11f2fde004283cd079327643143aa8010b27741e449f8943114a121c0085939998231f40e48bfab26f3a4475e8c6a817702ec08344a9895231f2c04cc8519062fa461e8c6b0dd6580e3429808abf7580cafd865d1b06039c5f45087a19612548435935879e0c9a80cd01917ce30141d08c3aa3ff47fc61f593398b6310c6388bef2f9e325a8ffcca31936315c60491ff18d964c66468c8519022fa46358f35187964bec958491091e421ac96ca0518a964ae4a18941114e3a9aa6ccc7518da2f9c6028c3b29b231aa7a5cf4b205a021ac94c72b187e118c63659279b324032c69ccd318be32ac6088bf318ea32e41859844b03f1a24be7557399da319c6278ca318325f445fd540789b2607c26952bbaae6634a8b4d16922be021a5e2d2bb17890bfe17f8c549c97392c0328086a69f21cc6608ca319224d3cbe0433d86760cf25e2c01d11422f1234ec69d280d29860c58f1f0dfa03441608a60a96b170426984d1030e0b2c03a54458caa1d8c38b9445296920963cb8b531049635621f800d123d6286478838d03ea4b6ac0fc2eb28215e3e06b8d2f079a4f8c9bf8f1eae03035437f864cab9f18a43878f1f10b2573c14f8a650b2151160148caea82b471403a512780a63bfc8ed42dd81ae0b72885c0fb23b142468ca8b9520b220c22abc3db212104e631280fb07920cd468281390aae5e3a875cf5f086e1ed480dcf1f12393d7e490871121d538b6223901a82730e2c09c81372e0203540ee4d6b999210741ea976a9abb1e5c44f8e452eea3d7c2fd9907091e2e143ac85e71acd1076359890c81ef2004885841d01ee5052522d8d50f7603dc33c46738dce449a18bc3c901f60c5c4798e2d0c610c5e1e486a7219a341429a8673036e0c5c478981e8ce7392c33943178d4e341429a90cd036e607c6ae833706720c5a339d4450ce63e9a520c1b7314127f65208a4513fa26740308d6b0e3a456aa36c579102522be31393a30c961934a368507115d649606b8afea22b445465c59238d5615e4c90c8091211445688a8cc2b23f20241ec8f7b06461abc12680910cc964760e3877ab237))) (q (q (ReplayFast.packedGroup 6 0x315423986b317ca175c6298d2f2439175e340860100c227a40e4877b2dde2a3461c8ef709ba300c280c3c723d113763fb8f6088e7018462d802918b21bac633932d18aa1b9c48e892127ee315c38b88b9121231744018c0332ca314c2fd87a51bea362c5f2434380c24cb41a18c5308e6319c8448be518b65e3462c871b0dce40bc63089171806255445c8b1b17563154c6b82ff0c0201142eb90f10a9213e426e92c518ae5a8c54d883d10862bdc79f85008baf21b462c871b12aa2bb452744738686314c62d86e70dd6316431385d708e61acc32696410c95175e489806126ce2d82239cbe518b61bac62c8627122e300c45c86e700c22c6c5d58b6718aa635c17f8045183e30e41d0847318ae543478c85d718c221a43cb8a4324de030cae3927b0b1e163410d93969487018462d86eb18b2189c3cb891311721b9c58444738742011430089550dce3de496280c309f243c45278a591c5e27b44e289fb151a048c08f876908e624c449a887906d6290c1838262983f315462d86eb18b2189c3738c1f1ef259049624c1f98b61bac62c86270dce018462b8f1918c21e5c8b4915f25ea163c7438c1e9e3320fcb514c1f93be1d6248bc34318a6341c03045d78e4227d456e434380c20d0c9968c548687128c62d895500c2180479e8f1906865d742eb8917222e1a049038c57062e3bfc61c98312c29245e4aa8b1b17562d9c8438c5c8baf150462d88b900c20d0cbae895518060c2c5438a9313da262484f8c1e86873c6479e8c5b0c0215042518955117201845f2805105fe07241a188031b36315c3908f950ef630e454383c713da4a9454d937d18c10d0e300854112aa22e458d8bab16ce300cc6b98491ec2011443d83431526296488b8549210e175c7f14343875e011418581c9138a27ec4c4812326022d2498f8343122e021278ccf3d18b618042a0895511721b9c0308b1b17562d9c5608abd158e2b2452989ed1e7e2624903911723823c645f281c90ef61c5438d872118b2315c34c92c522d64fb427c92cd0a16635c2a24f198a82316c030975d0d66014c60f83c9317a1dec62e81bb1e325d0a60fc0612eba300c35984a3124e316c3738c391d76449c1cd9317183e643c25b8c592506104ca8d801518cd481e2a084a318b62554493806105fe1db4340975d18ae300c18b8eff061630e475d983109753cf662d8f3d18ba300c43c87250a8201843f498490f4a2af45f289ed26c230e418b8c570d0249f279ecc5b0e4a18042a0895500c2200cbae8d9b17ca0bfc62b81c924fa3cf288bc7272fd1421e3f4860123825fe4469887b133a4c6a19cc3392db940ceb7f88f4a057421cc954f1b83763c6a799c0ff23b12896439895714493cb635990ac96533f145798d991dbe19845948e1498bf1bac6fe44b39e5a4e82030cc5f18ba01842598f3325ca318c9f48c550fae0f1c6f28c5b00523164923890d17ca1a6462b871727424b1c7988a7710d231844c488fd1282319c22a84831ebe3c3c6298413183e27a48014f33896631747998699120224341e98c1e9e670184259926b18aa3ccc6298c39248e2f941ce8c5f18ae543428a86890cbe29cc53b8d47143e445c434929512813cce25980610052316462e90891f6e0f64935890d1bca1a6462d8c570e2e545484a9870896731742598c5b1e660decc384f338966316c62e8b112e8512ce6b784b29bfb1c5c79993a08967300c030802918b2317c63184b318aa204c4848d9b0d66315c81b8be48967317435784b317ca362cba144b39bfa1abc2598c5f18ba40ac6f49742a057318c357890d32c6043462e83df30e23c3e7af93e1257937f662e8dfd18aa1abcc254dfd98be01846b78c6321122f94601802918b2150481b88131b36315a259cc5f18ba300c3ec806100523164259867f0d561acc34c86af18b62f9462b8c5513d21c5c6298851258e0894434802d187112ce2598c391aeb37a490e49e992c625accab44b398ba12cc62d920718ba0184631895f12d6319ccaf8c528967317425989e932ca59c2259c36718ba386c78780611c36317c601890d072631743ec8be5309631540228c5f044a0d9c62998e118ae18943a08d950cea5b9c06e850b1bfa35d432789f11376030c13184b302313c3e89397429adf481c62e4a63a0663544815406198ba481c5318c6700c21aee7b98c5880c3317c5318c6718d2318c4398c5d0fa65fac33f8d6f18b61c6c03089551262367c84a8af315ea318476f8ef7107a4b7c7488fb518a901866348c5f14c6319cbf58d6f18b61c6c35f8c6310e631743e98b1b17562d9c629935532c22bcc5788af51dbe278c77b97a321de142ccb486bb18064c64b94830b2d0a3c3c426883d11a2315c2fc876b2fee1b24365857b14be018409f8110b2d331a4629935518b619fc5318c6718c621cc62e87d317ca0bfc3428c572e6a18949f68d8926325ca40278101107a1d7463085e132cf37e4ae457eb98d2298c63397eb18b635be62f8c6310e6659c1bd8c5f2e7e35bc98c59678d566592c25ce232e855fae6348c5f14c6319c631887318ba1f4c38d895512622bcc57a8edf1dee5fac84a8c61107a3a4462a86af1b3e3ed496f57eb98d21c6c62f8c6310e625544988af31dbe28645318c6718ba314cbf58be530965cd462b91171e224fa461c57eb98ba318c62f8a6318ce) (ReplayFast.packedGroup 6 0x244c47b874f11c61d84b0948e3a7520c6c4348913202a225482288f70e9e45b4835846312662be44c48e7f221e0e4c1ea8f19122a44ec62c45df82b6030218dc9130bbe405447b874f0ff620ec47185f3243e002490c831b202a244c47b874f0ff638949d4431b9226411478c901511ee1d3c3fd916d20d6316418d86691b4a366cb098f9527a10c6e62c8f19122623dc3a7916d202a0d048178f3d0d1e307cc4e8f5706360f7c73f502f922623dc996874e86373c6480a891311ee1d3c3fd916d1e7a1a3c6cd8e7f1ade40bc18d4c1fa02a244c47b874f0ff645b48358b051516366439d8c1ea43f487c90c8f18a43f244c80a88f70e9e1fec8b6906b206219a46d28e251b36584c62c837927a1177e80a891311ee1d3c3fd883b11c6487400490310cd238942ef8c58a43b5bdc2f095e88bbf405448988f70e9e1fec8b690310cd236942ef8c1ea433405448988f7221e1d3a903cea901fe0e1c3cc87cea1a3037407d90d118b147d644c88c30f9945b6489901511ee1d3c84b88ff0cd142fe3a68749003940c61a093a8983f366c6b74add998a211466848e5814a532a2efc0a520d6443c78c83792c25132e7718e28863740543fd883b15ba226418d88e311ca02442ef84c509964bcc3e64add9226405460f904520d635bc07384c10ff6023c23d9031003623643cd853704361f1c1b8886914322bcc56e5031811a244c83590150ff6091cae8879926da1f24285886920de1dc456e4761a02a1fec6d293a88c334054887916918b2331480a891323aa1aac8358f7b30d218648b683cf1ade40c4c708f3c8c33244c8fa904522d240543558f7b009e61a426091d520d631646628cc7107642fc6b798e11e7a201c30c8761273617b447150bf844a1aac6cd8e73015e1f448ec90bf01ba109a8fad0150d563decc34891323aa41ac8b48c59198a4f6470d89091e7a638464c87412cf202bcc0191bb22d71c147bc51699206244c3a7916907aa4ea28b4c913083a1d3a18dc899003a0c6c47250df8a66034278ccf19196d40be32a87211e325242260c4c129093c664228cba9adf32744228c9889833c646b784c129fe5ed47f1d09f224d3c669d48f189e7b322c4228c869e33532c60c8d6f098253fc78c906b07461d3cbda91269e33130484f94849d1711fc240801c9aeb0cb4b3b4d6f898235d460c8d6f18f935d6260986911fa31cc6b7c3b107361d3c84f906a89831304c348c59075e584c6b7906b09823164c3483ab0cd20ed43a7839329fe20ec5418d9f1cfe1f44403867f087629c46e4821b01ba35d4422869919a2327458a8c8a9aeb1304c348c59076a1d3ca7f83ab1ade41ac5418807190e0e4c73f8cc50cd220ec21d8dc901ba29c410d8d9f0cfe1f4434c8b15193119a6ae18c2a887711fc240801d1b3e0cb421d44c19ade41ac1c994ff107630645fd83ab075e0ed461a8c7d0e9e0cb46f48d75285a120421dc43b0cd23a54933945b0982182c322864729da170a334c32d0426028c0f78d87020a19a447a443b865a10ec1908e8b23aa4aca6bacd6f20d630645fd83b50e9e0eac61a8dc901ba29c410d94ff263a201c6488de90cfe1f441c98e7f19ae1a6458a8ca29adf35bc60c83a117f535bec3483a118b32fd44228bf0983f225404041ad983e06b400b4c1fac3206b40af4b69841e0d8a5b3c5bd0a1127a682e83888e631ab432945a18e62119c49a44a5a9ee391424185fa85ff1ae448440618f2e45a2004d21d00c22da4004811faeba0456c63912680135edc1bd8009079e314c1e992cb07262da461c81151ade318a08acbe518b607244f48c03022a018445c830b023e315c52e8c5531ae0bfc022941f15162a4c4df8db5131204842528ece823f3e54b01995a80132f945b48c39022a018473f8b6118c631546f28c5b05fe24348f486991806315ca86811f18a60024b0185a0823f01845b08c5523d2300c0228b6918720e84486869918ae317462d8e7f16ce00a462c873b14ee271447e8121023e319c0dd80c3087e501c1b24b6798aa318c62d8601022a31a44aa921f0e425edc543909513da410a004cc6918720e843fb8c5b0c0201843d58b1b16ce314c75d8f951d1a3cf40048a3496d3018460f8b690c822bb25b4c061077e427c60f832d06be55b46ba8699122e55ac5b44d75877e55b4196835f059a2d8496682130036245c90c8508983f427c0308de90d32307c48b816315da1942630c3bf065a0e246c381b32689245e1df832d0486245a60fc061077e2d8462a8e7f18c61aac62d86010d32315c33f832d022a19141af956d08260b349d18f1f18b2319c38b895f0ee62a2408791f512312c261d78ece95db0cb49788a4391ea1e6404349178712361c1a1c1b3020904561a186ab1aea0452377c75b010d045661c806106861aac6c68c630dce44bc484890d18aa1f444018393180648748938e2317ca314c02286bb18ae543434486ef0ca6030c06c837b023e47dc6339671138217cc8fa81148ddf13e437786290a1201c42db91f68ddf0114384864d23ee030c2f990df023d1aee3558e230c4a4b1438491f70baf16dc30e43438686318c0528c6700c20474c6c44738d664c921a1cc5b08e631a42eb83430dd231643778f7318cd175e37886ed0d76319a239cc5b0dce01840148c590dd6319c48e892110764fdc62b8717265a)) (q (ReplayFast.packedGroup 6 0x3ef4b5781d48aa707543558b111c4600fc2a988fd06f631f22a9c1d51622487c2a9837b1945154e0ea8b11243e44ec00486ab1bd2154c711803f121224341e98e032432443c868871506f63244c0f8bfaa43f23f401f5219902645a6052973a9c071eac40980a50eff23f4a8c455392821aac0ea8de9162200fc47e855306f6313a2a9c6ab03aa24244008b11007e23f42a9837b19ad154e58891b711fa154c1bd8ce48aa744ec3558e231bd224243e8890d07a620045888553072623f449f8ea705e2092ca3f84550e2a4b2c0148e0322d208949058a1b143a28646dd8d4713a628d43d9850b160e31f46518bfb06162e2476780e703fa197408b84b50826156c2b28df925565bfc41c83630f3e021a2adc77f0ab6194c325834d11de07ec0b151698d5624341e98f0f1831380e701837b1831380e9058a1b1a8e54b41bd8cde8aa744ec2a941d583aa1aac48689091c0645a41ec88e5102547b660e916d98462f84b0d8bfea2d3131c4728c2103aa308c7ef8c1d1c0644ec00486ab30de2f8486887150e82607c61250d1928a51fc95f41d58d56242489d880729962504a239907003a12140ea8e9d8e0e37d20eac6ab121a3dac7ef94cb1282641ca23801d090a0f7c484870d1d3a262c96181d50312434289dc941127e123c753510b91fa337a7efd447320e5b8c00e4e0392823f7cbba86ab098e3634a6594470e0e4cbc6fa453992024cda263c901007f131c4a08869098e14e43558909121a49546cf87d107260f645f88c45181e380c7f78c99198a039c01f44c78a721aac2428487003a442c9ce84c71219442e29c8961890a3a9c49f45398a72239429c86ab12c23334484837b27d61c1c51790451bea1124bba81d501aa61bc868c7950ab6194a822c70727d60dec355890d2fea4eec329812d2d7525869d485398d56388c6f4890d18e631141e98c0f2d5e333429c8cc912c241147ef992f198a331c21d9806a08b5abc66686ab1c4631cc29c8cc912c2411448683d3181e37a46228b1117e20024a3f841b1342423451a8cc5143244bc74092bf0e82326229cc6ab121a0f4c6078de9188a2c445f88e231b1a46dc6628c8731c214e464c5045a08a250a835cc0f18e6543c4b089a11dba232a822c6ab1bd23a9cb578ccd325610ec48683d312121f447118c7312823fbca278869198a3324b3e950f12c247b2458ca750d56388c6f48e6f150202945888ea7127e4afc5ec912f10b222c2461d47f092e230c45587cea05f20fc3ed5023ae8a2f841d08c1ca02b3e0cc844fefa78a64227efd6f7318a3a9a7b5c6b524b53d5e34f8d9e941f200c50745e58f2e0cd47ae8f6b02c638e415385e5254e0074a3c8fa69e7b3af4793cf2711cd3c6636283f09c4f577471391d51506367c70d8fb70fa21fec34c966f1b2b1fec1e1981d31c638dc01685ef2db114e635589091c36443c51d8d950e825b9c9f685392e72126c0d3922b11b61e4a782c4f92eed389e84f95dc9af323fc6114d6f81ba35e221dc91311ee1d3c80a843b1c363cf2396c72d01ca197262cd11f2676492c00e4c1f87a26492422c4671fbd1d86292928c8e7f1cfc99d46698e863fba21dc9130876521230cc5bd1dd913061de921688774ea430c8d6f0d324054c0585410c3235bc48984c1313a19a48b4843b0c4a0c6c37386eb1ef24b1478c980323b25e6497b443ba0620c6c2a08e3b30d2244c334906b0982627430c8d6f0876584c3b08e27202a21145bf8bc32c56411451d80090c463e2420d96f51432654485c4a3b9f063dfcbf746698cd237a49d4461780e2185c2de91f68cd3186434c8d6e898318646b7854106361a642608669121a1a641e483bf015d19a618d86191ade13042a09015323638ec21d89130052411447e962a898320ec30c8d6f063619a44898029208a10ecb09894d098228ec81198b3126528ee34c883b00da244c0fb46699b4e01b4ba744c195e6307c4df86191ade0c6c34c85410876584c4898f192aba61a426086692216476462c868f21a119a6489843b0c3235bc34c8af3183e557426098691e3226fc31696130c9e030c47f8669147631640e4868f1c81307e30c8d6f202a512c21d891300524114811906b1dbe28643b086191ade1a643169869098208949a68f0506e52ca6355806d12111866489861920d61d84594986931c245a462c4b29a02a376c9d446198ec210ecb098913183e3d5c78c89631652627462f81c90c312ca64898f571e3240bc21d961312c623fc33483bf065a307c3b0851500524114594903191fa331a817c7210e2e63227abc8ff1bd619a260fc6890c33427c62c443ba752244c47b874f202a0f3c21d8f3d0d5e49da21dd015122623dc3a78d8f1ade15044718c590d12244c47b874f079e18645398d471216405448988f70e9e150447187611b1e35bc28a83cf10761f4440487b330d2086c112906b087629c2471d09f1e5a20248934619922623dc3a78d8f1ade18646c187608f1363c43c44619922623dc3a788e30c323c62471c91311ee1d3c4719045202a0c6c41d871b0e4262746b790e51ce6366c34c806d15bb388c05748e3922623dc3a78029313a238c78c8717206235bc6c7866891c7244c47b874f0c3323f430c476186362b722b5d7af1efe4ae42b5431ba02a244c47b874f0ff60c6c44a90450ec2252cb788f188ec3) (q (ReplayFast.packedGroup 6 0x527a15dc7a719c2339c93e98a7107a200464988031836014c001978d196a1f44889860120622ff43478df1194a38fc6cf8c7f214a0c2c4c38ac10dce0aea6f8c7171be140c63598d9f238a527a6f8cce7183604343d28c7f0786527c460c32d1be2482424092b28f4f3384673927d314e20f44008c931006306c001978d196a1f44628910b118249ec889958b206242246528bfd0d0201141d0873b14e63bdc6dd8e2f24961e9c132510ba21649ee0018ce724fa629c40088030d562434480911b224e424a885cce119ce49f4c5388011926200c60d887110de000cbc68cb517b62d2c5cb87d122261804818907b194a1a04480911b224e2ff4bd88a731b323bdc54598f922e140c641e949f0d321894649860118363bfc5fe870b008a1a3c285854914a62b0471190a48007000c01498a7206223f49d65031800600a48854003800640c2939c6891649251634491ee840b257c4a48cbb007e3382001c20524f6200c93987d110d2000c6598ccd19ca306464893ad10de21c401f8cc1317242245fd80450d1e47945458ac12572230495f8ca3297a251462783a10e7629cc6dd8e2f04ca1e9c87852bf8d32388ca5e52b9807e33048448bfb18322f5c5c98b4731f245c494acca3251b1a64b1951718d1e1c5c0b89170a3cb42245fd803f198233346cc8901186a388c34c8ca3128a238639d8c4e800749cc4708205251a000c47e908917e1000ea8880030ebd25161e7894480074794086803f11fa4ea4aa78cb71c461bac34c8c99211e3b9c5458d99163a4dc406e8002a3cb00fc33f868f1c46595a4a2c4830006245c4a281b5268a5aaa102c205007e47949d68205007e4a3647e98a6a3cb00fc885d10b314d08161029031a062337a102d511299649ec93988030fa221c4b3382050ecb3064290c8fd181d0816a8e94ff00a614845a38bd7196633346488c7d0c0213745608ac7159247146da8a531e7e2624c658bfb260244347468765040a1bb437491e528a11486290956f06164a34c33898711c14a3602991c587aa1acc8e29924a5071a3cba3527dae5e336293dd51124ce49ecb169266a4f721ac8185277991221ac6455273aa22200493390311002499c435962ca4cf335c672886b19bd496e57696289a835e34a8846db866a4c1c36d4d19acbe335a36dc6271eba457c6a0815b1db61b8c917801d1a321b6a317c69f0c5e4bdc33c87432e7134566218cc322263452925c6010fee27dc8788bfca4571804582521f90da4b8290cc8f30c95482621f940706b9479e95a9908a3a716844ce927323a53c1e71e8f06a37b452c88851338e2e1c84899516b9226526401f948e95472a8caa24795a1e2152427c850b20161e54327514daf1a164a868c5150d1241ba815c6272d1e4cf42c388530df61b8cb2c815aa02b0cbcc6786270dea5d3c1f59495312602c25d8c32d17613ef6061914c9ed7300461e92931875352649f8941091e447a46dd3b10ab70f7c5ff8d4911b630746108be116c2308c2ad8029007e39fc6138c291862273c38b8f5783923a7630096ee8ab72f8460e8c2116c2308c34480e7186e64f47ca8e9d185247bc355910f184e30c45b2855b18553a764ab8e7f186135261ef9753183a2ffc1ef8c2d17c2308cc7088db9b7a3092424c69f12191e4e6a48d3c8a7330844938c3112ae14e2018c23700611876312812d0d3e212497b86790e8618742fb937322d51876312884925ee1d0c35d8f570f2618723cad325145a573a30ec12d0d3e4b148d193410f2a51bc30e48499b362124312869f2379212634f890d1b361aec096884909ca19248dd905900e251bc2db91f7099a5932424c69f0d76189432587938e0e532a35dc625025a1a7c6cd890d0d7637a41e98705102617dc3bfc7bb0bad17de312869f25ee19e43a185dba6e65ce4284864e8baf14cc819412d8d3e362c34f94cb121a1a7c70c8707025a1e542eb92c48ab73d3c61745538312103229ccc21185a3074c189638898f17dc43785110aea1ca42ed41d5993a5c64bc4403f83aa00fc4558ea70a722c4426386ab1c4622a488792bf128500fe29c86ab121a0f4c4848de91c46131c2a981d5007e204c052889d1136236c753801d0f2606a480a877e8a73131c0ea86ab0a72225445588a91fde3a9c00e808f270d14e60ea86ab121214e44a182f90ab6226c46d988b0039156e355890d1212131c0ea986f10260f6495f808f241114e626381d51d4e2274c37837b2995131e0ea85391d4e229c44e8849098e156c74e94ca8ab7131c00486ab12121f447b5884903aa14e475388ab10d200fc5888de911fa0dec70144c7898e21240ea85391d4e0bcc17b893d007e411499a86ab121a2424588832f081210c41aa843326d2156c8fb48b1801237d43738936909349541bd878f8d5658ca29cc1d50d5614e4c9d890d236e42644a194830c1a418a29cc1d512860be4355890d236e42647b58539116221247de902b092e0f7c383878e9f7b1aac831970f28fe5cfcca54849a08a14e63558f6b213246dc4a181d510d200fc7de884909221834c7a8b110a713ef635589090fa23dac84c91b703aa250c434803f001243448158fbca1a3418ca658de928fd3ef647e8e0398fa313c66b8c1915fa3e22528c2f92b2d154e3a0862514a2479c97b41d583aa1d0449f41d5807e154c35581d51bd2) (ReplayFast.packedGroup 6 0x562c4018c15075e01145e78b3f1716220c4428a4b193e2c04072899d135a04ec4fc8dbb1b6a267c79f8a37060a07148638b4911ae107c4c8413b8172064c442886d1716220c5e7993f00065e3415d82791006305440098a9008a0ebc34781c91602039403f89ef01c203741b3871b124e2cfcc5387ab0fa2078c182813b040224041308dab22350c165458af306092c068e38b24949702e413c89271006629c3d389598c4a496a0c9c0b919b6255c13c80032f1a0aec49398a71002064c65d86ab0c3a243464e83930e564114004890122e6446c57983d51bd228645fa87851891064e05c82791006128c001978d1002249cc5380530ec6064c8e287a79202446a182c71b0d1e256418291d3038a432215dccaf10da32b20c9ccad0e36633205cc1930ce2000c43482bb128200fcc83893f01721d64525947f14ea1e9a525c1930172292c64d80030ce2311c15d803f197221a44a08455147e463c5ac8a77143e3fc45804b59af1a32ac39d8b01a1122fca525c0b9032619c400188690576250422a893f0e2a00fcbc68a4b0bfe28fc8c788c3160235644358a1d193a31244e98b58947f00fc51f83d31a5e361492386d896b35e3465693650e76322c2ab8bf496030aec0c98a4b0bfe19c44358c4901723274434894108aa3fc48448bf494970aec01f88690006641c49f80b90eb2064c338894108aa5e34251947f14ea463c4618d5910d632b462483952e4e292c69e92471825292e0c9800310d20aec4a08671007e641c49f80b90eb2128ca3f8a75231e5e3422a88c310d632746ac8715143a274c9b28c8b1202442a461d93f195e32f477e8c9e8173064c15d8869128224fc88f84850bfe429405c8eff1be117fe63c8c7710d631d205cc1930576000c4348941127e447c24282d51a9200243a9867108aa1c54c83803f2f1a1f44461880d0d46013c48683df05124f8c312883b2f4e4fdc4908d630dce0b3c2ff8b01182a312cb9282251436351c3d9850b0aca36246fc8a4b020602e2580cd5910d6304c5fa9591189117fe6698cd1166e2f1c5c18cab19725da45f98c47182221bc0e4830b1d1a2c045198a310bfe278c5ac93a51a1a051407189a896b324dc96c48c38006064cb9a88128f7735644b58ab910d66102337d2771919064e338800310d20aec49f88010266447c0c98c871202308c77f866f1cba18c499c419390d20aec4a0893f0266447c95a8d490ce2641c0c9866f11861e644788e5d10061eec45fc08729a91eee0018869057624fc099911f0ce2064c3378e5d0c623bfc40089070e1519be299866f0f7640ca0c9c00310d20aec49f8133223e4ad416a8d490ea6200c3388715320e00fcbc687d11bea1b9c0c986991e3e2434159839326b622fc5898c2f17fe30a4613976117462d7c61097630616180426e8b01157e071c0e089e30dee1b2245fc003001221a44a08455127e1c5401f87d12caa4bcc4b584151d8612dc45f8b589d870024bc68a35146636d44f089e3234e3b0c48083ef198e2dfc59988b0a5e731cc63b883d16b324046078c732a1e25ac20a8e8f1dba2d620c9cd6b07be653c48641339002200c338800310d20aec4a08455320e24fc01f978d0eb2064c75f813325bf64fc6578cbd193e30c477ecc4b1bdb5ef439d4193a24e064a099c801100619c496f912700065e34b4f867126b61f4400182bb10d22504c83893f0e2a19c44018801007e1d6404885c50dae595c96f85eb00a611546f68cc7181e30ac4389089072e31cc4b592f306de0db406e821b0f9e23bc3cc879b0d663bf40668132a5e718043408a1b143a3bdc4e98f3f31f21c8c0b890c730bd37b600182bb10d22504c83893f0e2a19c44018801007e1d6404886d72cae4b7ca6688691282115449f8715310220f4300803f1202422420e8c212ec60e4c18584dd158e2b2479f8989243637b425b52df80060aec4348941320e24fc38a86711006200401f875901221b5c0c9965724f721a44a084552f1a49ec6548bf1188a4a84c5752b9985e304c6568c49072e5c9a93dd8812f1a408c434894108aa2404925cc2717c23074904c73b1db234fa36ccf1f25861b620c9c091007e29d414481931cde419c490891f326a0f3c36c46d780a600fc6408c990dae18446368901184a34bc9f18193079e3c7c36cc2cb24d11b5e64c91db0db119c615d909f10d2000cc8396e3003a17144a0848d001224fc88f84830e2a00fcbc687d10dae4fa440183c7121a19fc3d393e3107619c410d826d27ce165c90492771ab2492c59b8bc7170632ac63a976919362fcc0e48ab915122a3454989e31dee456c74791c1003f039400f524b90d6214464e5209991a334c4288c9e8ce30cb47588c610ce204143d093208f4f37c485246d7800621a44a0848d127e5b8c88f848308aa1c5401f87a72216482436b476f94e629dc6cc8e2f131242e42a4876f22c91b5e0048c73199232dc64c8c87185637d4924896b0dce1b5c51c5209927e641cb71801d0bd6204c92d8ea902c5442e40090a5998a331c4358cc88f4f000c43487a710025d346f8c901231d1e9e49f99072dc600742f58941091a00242418455007e1f444098ea902c6496c6fa86e72b4a37c43d39031920260b26f8cc15180a30345ef8bff283e462c92447a7aed65cdc4808be10616261cbac42bbb14e1e9c15d86ab1bd2))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a34649866f1471091e6618ca520f6528453a8115048d2d666d294a0800702e400196f09483104c86045ff877e4ea2295c091011a1d64c6040b981724cb42ff42bb8a565092123cbfd0d0a475a065c93f1482250205cc6d710d2000c15d85ff16b202e46ac824727a21b5c4348003057617fc5ac80b91ab2091c6f880cb1c4a52fa065c0031be2032c47f8e251851032e6f885ff1ab2032c47f975d224e308a065c869057617fc36b80b9005235640018b59048e164c6f88d630d021c5c375924315162a246cc89e30cba196447f88fd0d960374285813d0f9a1f1c81081f5185623bc47880cb018137c615d86d7017200a46ac8b5910d2000c2ff82472a3a37c46fcccc11922313cca28bfb32723a726f8c0b900521d7c4348003057617fc5ac86d701723564123951d0052602487c86810e2e37b4a2b8a8a884b039c1ce84249bdb1a04ca14d63aeba449c47f8c26848f00a449f890912821c5422a81b712161d641c980910bd662d473787cd11e21e6c53a82472eba358a6d5c67f1ede2fb46f68c6e9ac7595c33f93cf249624046548bf11b56358c5498a770e7630ec61e8ded92d63a926d5cc2118463074bb18f569ac7262450f8ff1187630f44b581c920061804209877b123e24845448fe50dce278c77a840e9ab321a400185ff01722c3649f8941092606dc485801d06fa17ac3e6466f875e01143fb81c90d1e18044cf86f31e7e048c878941f018639d205cc00301724c7433746118792636a05cc0b91926356460d80530dae562c63f8c51161a2ff48e28610961b0e6c15d87f70616444c5ac80b9194a1a0430081c9008a039c58681212f1a27046768ef72aaa3a626acc0b91926444c5ac82bb0c021b5cac58c7f0bfe000c434975d00a22ff40e48a0f18a215e4586cca520f65bba507cb0d141e08f41e38e5511e20e2416382e08daf000c6e380031e5a1b5a5e3c5eb127d2d9e043835e8daf2d6405c80030dae2d9c6d28c36917f23c43cd8799117d2d9e6d28a83184a30a493d94ca8daf02e400183411202333c65b8a8329962d642ff886924f624fc95a89410e2a4ffc36b4b3f98ee322c65d941f17e9186631286991ef218643274b0196ce193a337c0b90c23184461b45ff8006366c58082bb0bfe21ac05c927d10d2250422a8003121600fc6ac8029193a19bc6d28a8307b24ae2337c00312121abc15d80b924fa00fc2ff886b1d9a2c04b628029195a2fd4434893f0e2a000c4858d590cde42f481b96ef1f212c0600187bb8d6624222ffc00312121acc05c82bb24fa2c040019267121219fc434894108aa24fc38a890b320e00fc6ac8bf3167e17fcbb487bb14ea0efc1e98e6f18221d6474686a314723cfc55c47bb97e602e415d927d005232ac4348b0124ce250422a803f1ab2463c3dd80b71a92311c6f68c9a8f7702e415d927d007e21a40018d5912162cfcbb485ff121219fc4a08455127e1c54a6e8a391e7e1abc3dd4b3f97e600a465583931282115449f8a83090a0f64623911f1822326c950920a960323f485249ad93aa28723d3c71717310aee66d80b919ce21a400182bb2a211dbe06e813d01810aee01f893f320e0aec6d28a75263a39bc6cd87588577242433f894108aa24fc38a890b320e00fc65e8029195e64fc5e78b3f171630c46cd8c9f0eb2230c2f58483091a0df41e38c7900121f3460a841519a61abc64694a52f164e84022876e8173000c4938279017264fc3d38ce52f1a0aec4d68c4b16022d6464f80e70e56197453b8a1f2de2444c7ca90ff121636941c9911b21563fc4631845531312d660018d9a9603000c525c67f121127bebad8dcc935b02e44938003263a538c88d4883810e2db23d3c0b9298519ce09d948c88873e843b89304860b270c767413b8f321e6c04340b990da02e466f88fd220102e64368279124e000c43480b921fe5bc4889813b1c620c1422183c727d2283c11e805111e21e6c14082830712645410882e08887000c436978d017243fcb788927222604ec718830505761c6c22186af1bc6446c308c901314d110e43690ff30764402182cc491f2a366c64e413b924e000cc6d83d52236240488040b990da000c5418c49124e09e4484867f12160f6c1c98d072f1a0aecb788d9b222641ec64e972708aa246c22140038172249c09d90ff2112000c718993e800702e413c8003027643fc844978d05762004c548927314e200c182886d0c22327439586890f4e0f0c8ea86728f4f3274844978d088629d4c4c90452cae115495c4611817204ec87f89270c22629a182c0b9027643fc49398a7060a184634c8e230f4d0c1605c8279100262a449380032f1a0aec09d90ff1006305418298a7211218441e1867391821e9a308cc9f017209e440098a9124e000cbc682bb027643fc4018c15060a444c347871b18965f446318a753132446c22a88c2860b475430e90451896327c00481e38e56064e34497d08277000cbc680b9057609e440098a9124e629c401819310da64fc60a813b0d5618748228c9f00121cac34497d1189624046f4911a827702e413c8803032621b460a993f075e2004c548045124e35ac25180032f1a0aecc5391132b161c6c34781c902764b5c6258af315ee3e544df8f3f0c22048c3398776827702e40c9886d327e249c88981c904f22004c54868f00065e3415d871b0946) (ReplayFast.packedGroup 6 0x15c03d805500b23b14c2f80a5179e21cc3ef809b013a2d2c4ab8baf1c464e1a1d6c8731695025e03b807900ae01ec02a805901523b1404d8097072e540a054d39b119e093c19680a926c204545e940a981524d845e942018a06192a054d44f1736233c02b807b00b201e402a807726e22cec127809b013a22e400180a9175e511c10088cd0fa21fdc7968bb28403233c1978bab065a2e9c22b8b9b2dfe2b045648a1913123a047468bb7177e14cc31740a9a6e222e400188cf2dfe136c1a083ad00ae01ec02c807900aa01dc59d8b4f0136025c04c8b03013a369471187d10cfe617c41e9109119a080456089bf0246048446b80a912f10eb6467939d17460cb45d383ad07422e6a1d6c8cf273a2e8c19683ad17a60e4c1278b5d224d0eb61d683a317460cb45d348cf80ae016403b807900f60154c2f933d26e2015c02c807700f201ec02a985f119e07f49f091090fd62f3c0529366a213015c03d805900f2015403b8b3b013602748848db5158223f45eb80a5179e000c41e88cca7c3015c03d805900f2015403b93711676617c46781fd049e026c04e839327c21f443fd8801179e000c5d9883d273a23345d18ac11b6a23f45eb890d083a1aac5cd8abb07422ebc4608ba6a8af1c6c7e6545197ae02945e748cf919e4e6a9cec90117854bce4b1894d25e5233e9b08bd3273a0d841ea88cea73b035c467cb9b275a4d845e9945126e2029453a9457179e2eac5d788cf075e2b244c4968d285a4e72a28d451179e4bdc5eb9457175e516e4ab896b25e5515e21f966aa8a302943fd910f1b4a2f5c5df8963175d513e5e780a52759233e02b807b00b201e402a8077167622e4001809b013a233ca23c83d178550b6209843f2f422ebaa15c07b00f201dc02c805500ae23f4c2f4fed9fda06b2a03c3a709794f9e47f8ba2a7c30e4c485539d88ae4e729d8c955048d4eb602b805900ee01e403d805526ce617a9cece95174d4e6e02b805900ee01e403d8055272f4e1cc2f537180ae016403b807900f60154c2f9371270f24045d1537180ae016403b807900f60154c2f88fd1e1e2f5a9b3c8fd17ad4d8602b805900ee01e403d805511f2617a9aac5030c9d4d063cb85330f9e19d4a158678a67b23e45e9430da3560c3299cccb31fba328a8fdcced2a8647ea99ad6ff005d4cbe12394b292ff0f2c4bf4e1180ea4da47085155aa5246548aa4f73a1d63dca123c24729413e0638a94891f01091ea6b80a51e1e091a8f3c4f90ca525868f3896111525caa687cb8f1686343a4b0c9611281285641a8287142a0fba98ccc9f12be325a982c341204630041cc8bde9e870e647a152f792be2524979cbdb007e2efa965d3a3070648045ea8d6ca543140c992864ea4fb40b4043527b82b6103a913c267244e3e8c3715277865a189c69c526d838a0384bcd52679e7636740da8102a4075b4406051d78c9a193cc778508a3a75b0448e414f84ce06340c4814f0b1e03028e3c0cd0c9d463e00d879f19c1446e37e8922a217034447a4f999262107c4994465ad0a22242328f98a20f4f447fc872b31ed4326b33863511fa5c72819ccaf0e3632f27f2cbf718f2312c7408c9e883f64a4c2c4203a86a107c1018ac114220d1a7c8cc1517ee312cbe88c9e8ad3142c2b44f57867a23d2796c32d312e5bfa793c6850fb236d46cc8edf166a2c7428c80e116b2348c8834efd8d462432761c1052d553aae4fc917f0cdd3a7674e87829ceb39d48728e9d814a562a74cc12523b139d687287829cbb204c6f34e5583920ebc0904add8d32363456e45db8c4a1a649f68679036a176a71fc0cd0c9937c6161883484970cbc8168df11e960a9c430824b03f538c60d780169be30cbc3cf95df010e0d8a6b1c32f1e960a9c68d92ae99c320cc41b85e90b212d2e79388d085eb1024aea954b05ea1f22507c4090916122400e4247a9ae333ca4f82470d56362c1bd8247a9ae330c67380032f1a091c66c8a0f1696306c93597351926329483d8cb58fba5d025a5ccd92f1a330c67380030fbe2d2c652907b196a5d046494cb599c2000c2ab8ce718fe562c66786b3107a2404be18c371bd231425a5cccf12023bfc61b4a0f848e33640018ce72f1a2ff45078cb51c7e528466c8ce718361f7c6618ce114ea388c5a58008996b000c673978d17fa283c60d8cb5198640dc64986af240630dc53a8e2300122ff46618ce70fbe33845a5cc7f2b160ebc667883d308d283e93597351926329483d8eaa848f5e3465a8cc319c2339c00182470fa2200c4008c93199e180441e8a0f21122d2c56088cd05fa1344a4f4b5981ca038468744d1879e10fc26884d9035249b40ed4b4ba1122ff46618d99120230dc1e78e23118238fc39d8c50941f330c67382471002324c3008ccf1006014c60d87d12f1a32d45ed8b4b172e3384001958b2b1e240455f8ac7186e2ab479f8a75238a3594970800917fa0a2c14685751be245c46524247af1a000c5ac958b18fe330c673824724d6366cbae8c9300a2329483d8bfd0c020724b778c51078e283c72a82ed2549091e6618ce71836091c3088bfd009e37c46b18163122e52826b1c61117fa358c64986af1bc652826b1cd6318fd37c663f8cc319ce189452e8c931ac71fdcac78d598cde2b1a123cc1b18fe330c67382471bce1894a508a7530a64b2c75d8bfd14ba)) (q (ReplayFast.packedGroup 6 0xdd45c1803700664f643558b6b259a2d6c1d78b7e967700e41038b73006a19845398dbb0cc60dd45c1803700663f645b18b3b16f647543558b6b31e60ea45ad8b7f8fee3b3a59dc039040e2dcc01a866114e638bc33185410fa9196e3318541040e2dcc01a8039005200fc5bb8b7b16761a0432d8a731c5e1f5684d86a78fd22dfa103c6a716d6081c5ab87d516b60ebc1ba8b83220a2dbc5bf87f1006e00cc34c86251b1a2e2c30e8ecf16f619bc4fc47d586ea2e0c3e3c8031b351a9e1ba8b831a0e2d6c34c8e2316be1a9c6d48b628d4f0dd45c1910516de2dfc3f8820716ae0eac8d789f11a3e00dc01a8370840f0dd45c1910516de2dfc01b8033006a0c5c3538eff16c62d7c6898b5b072e1fc4103932886eb289c1ba8b73006e00d46cd8dbd0fa20e4cb408aa913f6287c1b88b63077e0f1c5af91af16b50b9e214832f24720b9c88f4427884e1eca1bac7c706ea2dfc3e987d71716386c5b747c786ea1f545c7466397160294424437586ea2ddc01b803500721f1c5c78b3b1f3a198a59dc72b0e2e091c01f8b7a86eb0dd4513c7c7171d1f563ea8b7e86eb0dd43db8849972623f45bf47b78d564ada1bac029172e212401b803916f61c845138a7314ee36646a38a1f15162bcc70a8b870f6e2e2c0528b931676252c5ab805b0d0a11541ba8b6315062dac8b981c900121ddc37386da86eb00a45cb8037006a00e47ec837516be40ac0044b3b8d6618445b190ad1c122daa3dbc037007221cc3db4a2780522e5c5bd8721116b00d401c866290931f1c5c78b7f10922e2c05288fd1725212601c80370fa22dfc3d98aa713a61f1c5c7803510922dec01f8b9711fa2e4cbc68b3a909300e401b87d10f662a9c4e986f310922d7c3e38b8f0f5600d451397310cc61a1438b8b5716ee0f5445a4b4f92aa24c259dcb770e56198a513cb6f0d02426a424c90116fd1f1e47c8b7e83a7035c0318979009a0f440e996ff065a5b4c09b4789865a08f4a1283bb283a4174b99835e888332645f88e6d18890f76c008c28875b02340478a0f2a95032e65780a5196102769a48b8081374a8c65140999006025e44f87970f8e2f1c065407b998232cc63e8c4f17f6580c6514079866a5b7203bcc711f6e32f202cd3372fa65582010c05500424634025405780aa00840198d2c80ab4eb49b08bd300aa5e345dd405588822edc1ee807700f2015c03d805500b20264762936117a6025c5cf809d1736026c5ed803f177e49ac3428bb30966289a04dd36117a602945e7807700f2015c03d805500b20264762809b0fa62f0a04ed36117a61acc04b8cef173d026e2208bb707ba01dc03c805700f6015402c80991d8a026c04e83ac88834eb404b8b9f26c25cd45e943dda6c22f4c04b8b9f07ba2f5c0528bcf28b62ebc1ec878917b625545df844110922eda220c07700f2015c03d805500b20264762936117a60f745eb80a5179e516c5d7878917b625545df84411676025c5cf98f117665e345dd872b1e62491c5cd4789812e2e7c9b08bd307ba2f5c0528bcf28b62ebc1ec809912164e7451f8ba287bb4d845e98097173e4bcc97b8baf1f6e2f3a04cd36117a6025c5cf880301323ab41ee8b4f17ae4bcc97b8baf0f122f3a5a7c099169e4d845e98097173e02946838bcf12ae2eba1eec099169e249c04b8b9f26c22f4c4018dc71d39026604c8bd726c22f4c04b8b9f2ad64f9a04cc097173e4d845e991e9169e025c5cf936117a6026c04c839307ba0f641e38b9b175e2e9c23184bb146a28647889735176d2d3e04b8b9f26c22f4c4018099013a2f6c01f8bbf17525d744858b9b078e2e9c6cd8bb7169e5bba5d4d36117a600fc5df8097173e2ea46838bae97534d845e9945b12c651425aec79b238d13be47784ee944f2efc38b8a26969f1c5c39098ea92f325e4581c88b041a058a4bcc0d711160844a0748d7866a4ed2467c32d087e522a317c0dd023102a61968ba8812f2f0c99e807700f2015c03d805500b202a4762942b17ae02945e787df0c5e2efc01f86ab17b621cc4678d9f27b22e9c5d18225012e35543d848cfa8562f5c3178bbf014a2f3c01f8bdb175e516c467462fa8562f5c0528bcf0c5e235cc75462f8c5e2ecc03b807900ae01ec02a805901523b14a158bd7014a2f3c3ef824f013602749cd8fe3173640dc4bc8bb70d3218947118baf28b64a0c33786e7158e28e47bc88d1285a036400a800292f318bc5d9942b17ae02945e7807700f2015c03d805500b202a4762903707420ebc5db8ba71b522eba317c0a928562f5c0528bcf049e18bc5df897917b62c0c4b58baf21164e6a581d42b17ae2c0c052800300f601e403b805900aa015c7879396960750ac5eb807700f2015c03d805500b202a476280a5179e1f7c12791ad158236d476f8ee9174e3e145cd86af1bd2367c98a91a692f318bc5df942b17ae02945e788d792aa233e5e1807700f2015c03d805500b202a4762942b17ae02945e788730fbe46b455e89ed15823b7c6d78ee904362e9c9c38ff714e118bea158bd7014a2f3c03d807900ee016402a8057007e1ad45ed985f0c5e2e8c53a8e23160e5bcc5d78b3b1d763d3a317c6b528562f5c3178bb7121a0e4c054805700b201dc03c807b00aa617c76280a5179e1f7c10391090e1a4fdc94e462f807e2f6ca158bd701524adc5dd807700f2) (ReplayFast.packedGroup 6 0x2e345ac827c928b039c6388c8508c625127bdcc731f2a32da4dec873137a43727b3d2ff192d3d1e94d8c9a9e4f0d6c1ab82849387270c6404ee1920233126d3c4551b4d3b266128c2331c22f82736cd1f1a79399615b83109cb325b44c84e2b999202946664e15933a2642512ccc518e6303c5128c2a9c173024a8f8bff17be301c7f88ed921a12d465a88c189b6720246d94e09b1c2321a5a8cca316a232426a6cc091a9a302c6088c1517be55946034dc79912326c6558bf301ce1a240204da7ab621ec26aac75f1965353660a89491831343e60c894b18190dce07383a106e5015602a8d0e949b015493648b180aa2932019c055006622c25acc03300aa2d626a2c03300aa3c9a212c05500661092696c03300aa45c24fec03300aa27f2234c03300aa11a237bc05500661bda695c03300aa421a691c05500666552689c055274934360198e0a818b01540624bdb80aa4c6a369c0330da5052e019805502952f5e02a803322452f4e01980552dd511be02a803308dd2f3e02a9902846300cc02a82308c0f00cc02a86068413015410445d5806601542ea4bc780664f725e2c03325f52f0e02a80331cc92efe019805522c12eee02a9750976f0154af94bb380660154bfc4baf80aa5e6a4c9c05513252eae019805523810c460198310815701540554ba98066015484e408580aa02125d3c03300aa3b220ccc03303312e8e01980551a452e7e02a803323f12e6e02a8f66972f00cc87d447180aa00cc23849978066265a5c9c03322f925c60198970971f015401990b892eb00cc4ba496d806625b25c5c03300aa3432253c03300aa129a4cec05500662672088c03300aa044203fc03300aa01fa4ccc0551331265602a8994970f0154695499180aa26425c1c0551e8d24de0198055126d2e0602a8d4c96ff01546a24b7bacce164c5bd93d0958b2b148c14b7b9f2a62325b9cf9517c12dae638913318d92d8e92b8cd10fba322a5adc431299529667709780938731ac7ca8be891273b7c6cc90d12f022fc2191c5070b850936c8f8f7b07b20c8c44986af04991d2e61188ff19211d0633f92ed17191a863a590d3181d199e71c85b3231d078e0f1948504d2078c099820f1cb24af433394290e8224745ec88631f4a1a84495c5bb244a1e4234fc1af329909a60f18133041e07a4106833126d209a4787869f28524fac94e843521e6111c1aa98510b7616fc32986a9102a1ab433f92250f6e1e4446c87152a2e23e473847b7871a2d6c1c4469f84d2199e555813286870e341a183888c2f4da491d936a84d352140f1c133041e07a4106801b007e091c0f18269293246dc71d80530c2e1a7cc0c866723b612a44a68c6f18ea2f9ca6c8c6b0e5624ac963469f8d3e24341ac93692345185eb2e974f0d56185c28446679b0e29c4b9f834284d300fc12380a514ea1edc00489c330da199c409986b2f0a4c74823987f29b2255c13446678d6a396458380a5162224341aa86669387396458380a51dfe289c34f8da706aa204c333c9251f4a61f443141e3826600fc123820f041a443c8978b11293261ac53a8b071cb20024bc681e30d3e24341aa89251f4a218c29bc5bb23ed078ec36891730fe09a44ab8c6f180a078c5f34269b27e30540f18cae826707bc0f48a591d3a09a4099951d16d62d8cb03413384d2296405281332ed2334a099ca59014a3a7419881ef11ea199c4008b6f041a014c3e8802914ea0024493820f03d207f400d8b41238a3c7c78793e30266245c80c8921107639bc5ab83550a6e24343e7867f115600740c889c318e231e46378c0518ee2f9c63680450e76039c8998a6f2652278c556822122b6206c70e803300aa009cb5986f693872d5c0048e9d0052270c5bb8cae938725ac6068c9716e6270c97f4b77b27e327c9148cbc96e725ac9808bee96df5504642466783de07a400d87cb1212623c333932d0a6d2dae74e951d19ae2d8e3fd8e2a916b06c4b2742698662296474e81ef0f56083c0f4820d168209a4a8e8e1b00a647145af88b509512d7e6c38a7116b712540824b57988630ec4b58963189602946274b3b99725cb466a4a598d224f4c4ad4a57a9d60e22134c0a51e3e24841aa8268944f242c48686a3102522d6ab7884992c643e23eac9ed1a3e40ec97c46a79072179c5de46639e76196e95a911e8a8f20143cb8bc48a8706b433c4327887e0c9c1ba8a5689b30f3448186b101ae097cb6a4207adfe23cc358820686eb1364165832684bf5bfc479820781ae4d5201cc7f31d2100de21a93ea806b0cd421a84c08067289c1ba8b8300664cb45b74033840e2dcc1ba8b83006e00cc33180350d122d5c84486a72eba2dac5ad830b007227c4767825f074e0e6c0fe8b5f05ba2d8a01cc20716e600d43448b570d022dec8448b6b0cb62e5c01b8d1f00721cac5bb86d116be150cb9f8b62807335f410388b516e500d61038b730cb62e5c331854106ea2e0c01a80390a8e2d5cbae8b5b0fee1f545bd872122f6426a3eac8490cc6196c5cb854716ae42245b589570d66081c5b980352e7e411495b8ebb23de2dda2a3c65b172e081c5b98033007204343ea87150e561c845bb8b7b2e9e1bd431398cf09f21a9c2a38a5913f62dfc8a586de8d4f1a9c33147d5840e2dcc3318541006a00e43308a731b7638bc59d8b5f16fe1f545bd4b7f8cc6))) (q (q (ReplayFast.packedGroup 6 0x22c64c8e5b0d7e019c383908f19e2366432c84e11432181466483a3196e05cc63989691e3e0acc9d5870f21e61b9c5998ccf12a63c3c5788af7198e278c79f85710d96486c85a9121190e06ec0e3820700c626442608c0f12da4ecc62243a391f2019c3838cb702e631cc4b4808b19e2396c35f908f19324eac3738bf112560ecc3d38a8b188a4f4c8438cc882e7019c38388f9011633c472d8c991e3e4eac38790f3039a33240b98bf1196e25944818d8505960b3c93488cf07260f2c62291c91d961cea0b9c06727561c3c8798f1f01ae0f349bf891e811723e40338707196e3c7c159870f0dce4eac72d86bf12061814664817301161284667866301ae1a94a309513190e2dd46078c4507462802331c8f9196e33244b28b332756240c5f890110cc6231c196802f181e472474448c797e233244818c45074a24145ba8cf323923cec6ce802f0da706d472b4663959a2b5c4f68f3f21da071436944a191f21afc9d5808b0e0e32dc66489650e1e43cc78f86e71666240c84a88c71b0a5e3c663883b05960b14167901124d25d5c1c98c5d140224146438acd0cc642945d3408b8c4a1c1c78f87150c6a38dc7268d852f1e250c33e867501160b3c72b864524b105ce47c8605199218940338707196e3c7c15993ab0e1e43cc38886e71cb61afc4818c7312a21c542e886350e3a231c503817301ae44dc34d86750cee1394b6896ff16d105ce47c8c73181e0ec4664950f1206231c65b89650c4a2ccc47d88f717e240440e484a1120a115456a8ad715b2251c77b899f1e7e19bc4c4886911961df464392750b3e1a5c686808502e65a1c33b4a0791f232dc4b286252756093ca30821117e24044b0683b3039224146228ad715b2267c79f8989283e5ff4643899d0d2e3f044c6867706c6012c7de495191f231cc6648cb70d7e240c4a889532966281c5f88e61118f231c8e44a078c4a4eac47c890301ae44dca308c0f23920ec45008c8718b2081c281808d23662d041b1816103de480a500c9651e161a3472f495391f232dc664896527563adc7878cc692a323e465b89650c4a4eac5788af713c63cfc3658f0b125604f464380d7226e081c2818363041e480a495ccb717e240447774067ad6e019a463c7d116ea33cca2c852d115629aa302d3d32755019e30288f918e6019c48e93ab27a65a5447c8cc912ce18949d585bf2cf64172302c8f918e64eac033891d1cb623ec3608921140243cc664896711f233249d5946517e20ecc31289030b7e40ac3258c8716ea1a547a08cb730222b5a033c91d2756396c35f88f91206019c38a8ff9211e52cc5178aab1a5e4fac5ec90f3088e1ab44954067a756621c03340ad924e21a4b2891011ace33143cb81631eb9019e9d588f91a5e31cc033896727a63322033c8f9275602b46978c73123a20ec72d89211e1e4f4cb4a82890826331c66485970b7e16ec2ba860501ae194432988f316061ac435680668c0b23e46648c73120652cc62e8c9916662fc42d38e710766254465b8605118d25465f88fdf23ee48943548791190e4a7c7538f31278a3312463ca7d146a07248ad84b9097a116c5d5460591f233246398c99275636647068b1d01ba1fe43028bf11ce20ecc84347f99992240c6438b751b0626e44828cc5181e0e7ca0e8c448c0b240cb5682071fee2c0c8e48904861f081ca9a40c983822eaa056c8f9275602b495e8cc6815b249c47c8c5d1932247459993ab1cb623ec48185770aea15c40568a01000a073455581672cc631ccacc8605196e33c46e68417061e47bc5798af113222fc450c89e1289203a4622814517520e7cb808227133902b672d85710aea15dc40b892711f2317464c891d10762ccc9d588fb1992629c4a78eb715e62bc44f089e3155a5acc40e8937051a0a3c36287f9021a231c4c8899501d225b44d780c90159231e0bb8d2f1d151fe664c8b3317e2169c5ac804087e70a341478b5881d3264423883f3051a0a3c4ce80e912d9181647c8c5d18e6254c8b98af113c62784acc8b331cb63a2c1f786c5126d0c3e4a88e5b0ae215d447c8c5d166631ccacc83b3039237345798af115ee2be470689e11e7e262448287770ef612e425d86c5082e344c46383f3140e29a4146830f0ff2181284dc6b10ca5421e4818d991c1a2c7448280dd19e650748e4505d999232dc481946517e240440e483b32056321c5ba8e5f002540ae28391869fef23cc1d983b117e22c0c6074fd983920ecc93f8f409e1b1e7c41b4573942e28644f089e3146a0fc41f7915b096e0ad45d5857317513a2e62e8c732b320fc487391729cb751d4b6581ce96b71bd4a8549a782b6489a11dc00304751a2e04883c11d16269a1c1c33507060072310c20d12fd169e5f8868b193113d63e88f0d0d410566310885f0b85053e313808d02b2053c00d85a716b60cbcbff81b70dca13d447a4b5ba9965e34b6445a7829e189cc31858f0f3a277c9d182a12b420b44919438389165ffa092c129024a193a0a7c15900520cf42d3814f1cb654cc37e9201054211ec5ad83ac829f169c19e8627036e06d41c1814f13bd169e313833d011e49c40db81590822169cae8423b847633720a7c159081648042c38fbf029e01d26d3c38d0716086c6d3487790ee5f8a7cec26702b61b8a7c2ccbf1942524c38b8029196109f66508b4317f2) (ReplayFast.packedGroup 6 0x18fcc268075058a07ec11b82431a5e0f8208bc5510c7a018c47a86251942189c6588163290a332c00585970e1e090410d823703e2090c60b9757189a3194765865301ae2fe407383a106e2285c50d8a1d143227846dd89d3146a1cec65f8aab1a5e338c63d83e106163b3c22b8413096a045c1f886c71d8d3b2e0318c4d182e189465086271962058c0f08b43001619fc31d925906c60d8463d841307260f8c7c384570d5a1ac450b8a1b143a3e1464789e11b76274c1f8800f23122ea2120c07311ea058c2a882410c7a1894313862900c615bca428ccb03f6429c22193e310ae3b2c156863b00d13b2e387865301ae338c3e5850b0f9221a414380731942215c2dd8cdd055a15b46b2843527d6013c557960d197e2e34c9345518c7a23d4312862902c6521410681e9041e1f243e590a71e3e154432980d701b20d6c0278075309a16ec2b645518a16058c1078f1f00c61894650856f0cfe15443548f850cb229cc77b8eb90b865a2275cc86902c6083c78f8063041a305c3128ccb1076190442d8ce31a5e31ec1348fae8c833c7cb4a463d91ea18943148163290a18f432081e9214e3ace28396948c83190403186271962058c0f086250ade52146658b4324b20d8c034836118f6104c8798c650726165c2df850719e2236461b8c4d043607c460b84571f0e3c3450b8a1b19ba278415e857717520fc2744d2631e3d396e1478ba89bf3569cb534b73983a2dcc6124dab97de325c62180e72f2934de3ac801d2326250a5cfc67f00c628d45198a31147226fc50c89e11e7e0004b8f83f11b561b145d34ac5986257dc46147c58f8a1dea3fcc00908ba3ae4ca445d38ff23012005c5d30fa2018c005957b014a37e43d3c7d12de21e9c65b89131c565cd49e7926b190e1f743008cc52eba124c5f88051322a311468387f5996e31cc7bd896b0392091cb778029211d1e9e3e880a5120230c43f4814bab06308a005c5d30fa2018c72d8ccb001632840a58ceb00524f4c6588ce316ea33cc80f91c90fd263543d382bb189a04dc2e393eb0d521fc6879844730f9171e0318ca117f2039c63d839d197e3e143488b8d03921cecb778a770b8e271450f8b9f0fe904de06b83d10d620134b56939f026d1e9e63d86e70e1e1c1c8798cbf0d221e241878c4d0f4e2fe230ac7992301052e2e9856f00c6396c0a591c919c6332c60b87f1191e110c8798d3688871c3c42d85070c29052e03185d31cb63a240058ac5082610d4879844718ca165c387876f0296110c5ba8e8b8d5261f2221caab0ba5052e0318bf918f611744938ca1168632fcb318f85171a072402d844315e62bc457b8d9913c23cfc32c83f10eee1384362816d02951dbe3b7888b91e62c0a3b7c0d718f611743878927194247cc3a08651197e598c7c2850500b65bfc5798af1111636644f0820d0cba1dbc1f84ac580c6174c72d8e890016328469b8e5b18f6249c3e88ce316ea33cca148789189a54ec1878bf91f2a3c4465f8a190e0e1aa4579892323522c8466e8ac519610c3e06b830e9d13174c0318e5b1d1247240e68ce2864300144928f1f064249a2744ce5b31aa07346794e519a262e2a005c5d31cb6018c0058ae9a7a6338a451ccbf0e2a1c6c7598cb08017189472d87d1117247247288ae919e61a5c79d8d9d036a228cb99854711e2193c82d800a96fb3a243f58b7c9d1330543ec8cd29cb71f4472d89089cbf3dec6224e5b8fa202943578ead1c79174e3e885d3290a532c7568d21a90a1f446908df9ab0638f2690d4cb290a37e469087d1023a386c71d411d91fa0f545f883cf18e6311408e910f196e258c7268d9b1931393665b8c731ef61e9c1238029195137e63e8890f0d5e38ec73f8e3c9a435214a6587d1263933c60b18625048613ba674c36d06de087411080eb01da015262cd5710e2530de249816297ef14545474a6b92c63e545cc8c370dd600a46134a0799021fdc64f495391f61fdcc048c8091f72fdc64f8caf11f6312a495cbf31956311c47dc6eb0f4d198e3318c84918f32043f28c9a8ff331ac3fb8c788d4b321460687f71979198e3f28cb88c0b4c5c7718e068ba7018c67485d319ae532c66687d30fae1f64a888c9118321abcc0545d380c633a4a658ccd0ba61abc64887f10fd230644c095108ba71f4448444a18caa37e2249c23711b1018e47b88f900c633321d1c4931dd5096634a8258844f306c6e68c028337247448f870f1a6903a62b896b3126e1b1407441738ba6173c74b408b95822a2c3f9801301923a3a033c1890891018e72d86bf11f2240c9d58b3300ce1b9c3878f1f0e0e43cc1598cb7011632648478cf102e631cc4b483a301ae1814664819b14fa2a2c365921b216a5e743b9813d190e06ec0e38b93040e018c2608c0f239233dc4bd8c45044224143118d20833723e43028cc90746019c3838cb702e631cc4b4808b19e2396c35f908f19324eac38790f30dce240c706819b13c62a2490d90b5190e06ec10380630982472467b89048337128447c808b1932019c3838cf11cb61afc8478d990cba037432c84e10b9e383450c860527560e8c06b810d196e05cc63989691e3e0acc38790f30e221b9c2b786cb027a44844bd8c5d22b6066c2cf85710ff2331c103898b0daa54d426092848337066c5998ba930be26444d980ef073e089c7c344a191f2)) (q (ReplayFast.packedGroup 6 0x1bf478f89ad05963c0a164c39326b6247448f870f0dfa3c7c69a89ad059a0b2478183de89b71eec08b433392460b4c78f4331822e389408b932d16e6136c5cf88f50666136c08b8b73173e23d4b7f814b06624db427285730ca20d34485457389b6045c5cf88f50ae60d34322890e8ae7045cb7884db2f1a2dcc5cf88f52dfe052c198936d09ca142c6d2864f0cfe1b9c80c8a750012029400580631e1e4f8c001883b0ae62dbc5ab85d1326639c4c66882b17ce2c7c63c8c6f180a2e9c3008045149e1522415c0a5105517465b584571d4a25ac61b4573814a000c78f82b30dce4064004800b00c615cc2e8908f16d663a422b8ce9190a3a9664b8a8f17dd33a661b8ce917d630246408e798616261a674c457201a1c5c5398a77181632b45958ef7131250fc6914c37a88a327a2b9c009014a64ccc9887890ae62f3630094731d212e7e478879b0f32021c5e6865120b224725b9cead022d18fe5f58c6d1d4a32020a5c4db022e052c756925a8297045c6cd814a868b30ac6188c2117c22ffc6118c270e361e920a5c1170c22136c97884ef2de2595c54180a5068a30ac6188c2130022f845ff87a5029513bec8a93e900a10d16b789657122624047158a8318e625ac3088bf1014a303c48486af190e19bc4fc8a3926020d1493a44db822e136c9968cf089b7189431381172de218fc35786b309de086c26d890b1b4a0e4c9e7935b2cae26b63e58901184e5c245f047cb97e218f407390288e8325547cf44db8c4a045c31f86af186e1acc26d83df1215136e31281170c7e1abc61b86b32032058c27781e9043618ec31b867f0c4e18a447988ef2de20294005806314ea0d8c004841321e6165c787891d000620ec3a082471cde63740c883050f12136c3e5882b92d62ddc06547cb8c4a189c5f38c6f2e1231b2182d019197a32144158bef18e23034022830489b7029400180090d661abc33f86250c4e018c3c484db0ae7032c5bb8c7889b74064312800b09b62dac7c38a1b14323bdc51a8e913259136e80c816303c2189c26d8b0b17ce5de45f685731f0d136e312862700161f2c6378c6b09b631b23e5c6250c4e115c53681c9173e57fa3c4cc451876312c5f18c0131d21e9461e4741a0321894493904722fe562c49a99331f22384c57a8ef71ed518fe48481168c7b32a47848c448aa32dcc61044db9d220d2c39d411780c6045cabd434b9dee29ca08bd485022e23c43cd8799010e0b041a581170f361e6404388f1290a04a426d81e783ce090604390f304820d8a26dd485022e1e6c3cc808709b61e221a9c7990f3623c41de80f527f622fa094c06318f632843cb8cdd0f361e6404388f111de31341a991f31f0a04a46328435258201a4a9a8393182e084c04f88b71ab6103c93d892308aa04f42a8412980c623bc8f98f85189a32843cb8cdd0f361e6404388f108ae04a409e84db15220d8ca9a8393182e22dc491911b0aa31b9c65885770aea1b2c4d68ce889b743cc0f3d38f27c504a622b806311de47cc7c28ca10f2e33743cd8799010e23c42b78b4301820374094841321e61c3c9b18741196219745378d9913c23c645c7412981ba018c3cb8cdd0f361e6404388f111de332c5a18a9106c654d41c98129182e084c73e864d2306079c1598a170dce32c44f185770ae22ea4365435380c6313463d8ca10f2e33743cd8799010e23c44778b430ade2fe426d80c10212414c0d986e52ba232c463284571d020d4c50e8a190d8e1b144e98b8f1d8e104c9f58b8c89b7018c63d879b0f32021c09e835318ca10d40a8806915220f8c1088f1f00ea4e3c491435380c62fe46268ca108ae3a0450b8a1d13c2274c1f8841327d63e145c68ec68697045c3cd8799010e23bca42834b0ca2193434b8b1927c50d2e3cd8799010e0c764788bcc8583496471a83cb04834e641094117a90a018c08b84b504820b04650833304221902160d485022e12d4120833105820c74b44800d116d0c76a4282c1022e0cb425a90f327d61954120835306965bfc38896d71e5a4dbc28584e506390b0632a8063290a045c19684b521e64fac7c28241189a5bfc26d832f18ca15bc63d84572d2a1bf478f8cb105820b3c1088837182e3cb49b78cdd073633d428585750cb23b6467444b5adfe23cc2b7870f0a0a194432583d72302035c1a8853306cb4fac35e4241822e5bfca4290f304821f2c28584e50a4e14cc9f5831d80c63284647832f18ca23cc6658b43001632fc7c2873d19ea196437386fd1e3e29bc5398d9919620acc4f18e2f1516456c3658145063a31ec0e68ce30c024cc42a48775116263540228c16863b19646cc8a8b24362ba2120d48521e6018c08b832d2dfe23cc2b7831d06ca0904650853306660f5c1e885030e16190cb4a4241822e521403193eb043612d463d83cd0796090225ac6551f0a32fc1c9832d189a0cbc63296ff1f0e287450c89d315e63e3c675802919621cec5fc820707a233d477c936e863b018c08b832d189a0cbc63296ff0ade521406180d701b22fe403a84b5194228bc65f831d1cf231ea25ac8f30a660f5c28186470e150c7606c8075022e0d3406b96ff11e65214031856f0482003418e9689050a19248c0805084832fe41968c4d065e319460b8f2d066612fc8988ca11f0a4ad4be88cea822f521447a81630aa2045c8798363277a) (q (ReplayFast.packedGroup 6 0x97c09482ad11e60cbcb7f84b50ca213948799689104a0b2443142ad960623d2094c14b0d361acc1a9812884bf33acb4a8921082610d43b78c648483035c3878f1f21e60d620b2c32d0981052e08b814b1056059406b82ad25da1c3c78f90f30482097c1acc2c906ab4f4c40a42c987a2517a120c82b02ca0ab4976870f21e6045c0a58241299e23d45228128855b20ac0b280d702c618a49e38f1f0ca63acc82c93e28483035c1a983bd065a1304a8988f521e6111c581870f0ca6141c029881515562bfa0b2c14b022e018c0b28ca10c4a1dfc33c8241065a50dc47a4241822e052c0318165194218943bf882b0e1620ac08b814b00c6059465092671e76367440281b526e6395c5b682c107c505960a5882b0caa05945c691310e0e34bc3f893eb10550596164882b0296018c0b2832f086a09044d38cb1055a2482158c48d246227ca156c435065e1954373870f1e3e1c1c65f8f85163a29bc4f186cb027a103c158897a848320ac0b28435065e1954031814b17f2313412086e70e1e1bf478f8707196232fc7c2873b14de278c365813d2eaa25ec0b18a42848320acc43816585921954031814b17f215bc4158c650d3e0594626818f1a5e31ecbe787151f0a2aac5178bd8831f018c6268cb118ca19545fc87071f0a5f3c63d818f31aa305a0c7c6e70caa018c3838f85197e1cec53789e30d9605148ad8a77143e5f3c63d8f1f05662d0c1d091e30dee26c20b2c063029615bc415869f19620b2432a8bf9022e0cb43de81650dce1c3c78f870721e632fc7c28b1d1b322a2cb89824107120ee463d81c90eee4f4c348416582ca5094a0e81b313f10596415856f0d3e0cb408b87bd02ca09041c8838913f2023444682ad152e23bc0b181fb06b20d5410786531246063c9fa4a9791ea5ccc32649f9820a4d144bec163010e1932120c82b0ade1a7c19681170f7a0594120837f036622fc08298e684830cb408b87bd10560e344be824082cb0cb45e0941d02ca0e4234fc6fd290d0b26031814b17f220ac08b80dd01ce313419687bd283a0e441c683b918f625f41648241035e0594a78918284830904477816303f60d541078914848323d43cd8799010e03020b2c1af0d3e05840b2807104810b2622a80630296305c2b7882b19965a442468ceb27a6338c7a78cdd0f2e0b224d3c6270dfa54a47ae8d390f361e644d3497d9056027c17882ad086a01a415889159e3e2482158c435058a0a74c2680870f323d72156c09f065a24541b180d9055a01d4162984d1a7223d43cd82b0855b01cc38780150559245678793de905752140a5c14b1219064e12393d10012064c47e8bfb192252ec344957283272fc46078c45190e52440c945d7a4b6245c0b1414b822e1fec401880107260f3c1df83d5029629d4b638f0f27c620ec1a586250e162e7c2eb434b800600241bd80630f120d2c5b78e9d1cde34dc0c888c5122a32f463c868f105524565b7800b1d9a24546068c71194e0c145978c9725fe48fc2b8857504421a24be78a1717161b1c4f08d1307e124564b58c6f163e2dac636873b01ce29bc53b89e3155a287c8ad96b323c61bda462cbef17ce25acc9f434b8f12000c005834b17e22fbc5858be72ef264fc5f68bdf17d22fac5fa86810c023a4438b9509061615c42ba943f15921f14376898903822f1c5c5434b869632f464f8c3718f2323434097ce869723146408c83190e301c6358c850e760d2c7d748c5801615fc3d18c97192a31b460487f58f4a1b0473c47898f12310a3d1c68901ce1e8c6388c6f1d220d2c58e47a39d02286c77b8e911d7a30322bfcc45094232620a5c3d5077e0f3c08b83930ff6200c400800b0ade5444450814b11fa2fc46078c4518e6321c022833127a2039c34484a1007e091c7888a97143a1c547fc88c5202a15fc5ad44a1996e18043fa433191fa321c6398c0f17e2189430e83308297045c3fd83cf114254441ea88031002002c6668bfb18fa3064648814b0c4a18743d1414b822e200464883cf18fa0efc62783d517f61fec450951127a2052c3448627094200fc123809b152d2286a4c803f2a39052e1ea8bfb022e200464893d10d120efc62780e7100630641e78c7d199a1feca88800b0ade1e8c01f8247316e620c54b91ef0f2e592404d91cb290d045e08b814b12111e8e66098b90cde2b1c4fc8f610f464c02198ccb70cde18045638a391ec2245493a414b822e052c198890b0d661a6435586af0cfe0f3c1df83d309b6047456580290691136e1df83cf0d324f4435986ab2a22547436b8029048e136c47e8e5f17e11b5e34c93d10d661aac35784a111fa403c5f88e4d1889152e47e897c89b74c7456543318296532a164c8a11071052e08b800b12260294b78814b06624d6cb2b84db1b364f3c484890b265a19fc1c98051059220ec194978d1a0e425436b969f135a3afc38b88ed043a17445378a7314ee366470e8ef71c5e287c0138b730c023a44466895504a60c1c12385490a96428c270859b00122ea45a2846b032a03b40d14b73986224047154b458c0215ca2e8d69f26b618f439d8b448ae7002c53e8ac122b6233416c83070ae6240458986f7185d15ce59986f7198d0ca6b7896571b364f3c485932d00a20b241c9935b014a0f7c24998770ae624841688329043626b47b9857886530ca413f4573a6b6) (ReplayFast.packedGroup 6 0x216a4280632d8e55ea019c063010a55ec04281171002200c3fd94cb025200cc33f86ab0d321accb2b93cf2f1a5a7c0ac8717015a43acc8688da815b021408b93a90ff62dcc4008ebf00661aacb2b860102524d2c4b58699279e1acc40188ed29961afc0ac90eb094a091c0338344806700cc486406792020c2c005856f169602b40049599215e42c46e640338252021408b94cb0ff6200c400856f00ce23c4479814b07be063c01996570e0e41146fa4033810a045c2b794cb0252019c47888f3100620043fd814b07be063cbc3800326b64adcb4f934b11da4ea45b9800b0ec6080c490891f1e3e20ec162896b1d7a2b0455f8abd1532278c55689ed004e207498b824704ee00cc38a8717272a2b949e7849b092d09de478833b29025bdc29592331709080ea658413040600248ac93bb0e1e192a101c76311da079c480883d2ec6308453c975e83cf321c639896b167a3b74949418f9ebe43acadf898b0d9e11220a5c8f329964adcb4f83c901a20cd4849965702b23d7c7c591d703124c92033c117010a532c95b969f02521fec401880102960f243de90932cae05643cb8f5f21d634e4c7398211f1607ec14f862b00ce4caa0acc8ed27522dcca6580032f0e056441d8a0d107a247c5f88c73082625ac9498edd21810566476800b02b224046438bf118e6543c300868f039225ac4c386c10f8905666158c2317c21fd4610414b822e0214a6592b72d3e0e4c094880311da4ea43fd8b731002002c9ad83df02964f3c0ac81630c5207840c7891d124220ec82c841305a2194c06181891316112403a80031d7e41142cb96570e2e180434097870aee079c5898c2b2ec63084baf8bcd06162b0456486ed0f8a36d450c8d991312070458e84b70baa0dac00741e78d02180438b8901166631cca87896b2a124a4c3e282030dda2b040e08a191b3217520c7c163279e5a7c47693a916e6532c37387070c56595c0018ebf2a124d2a0acc8f5292a1e645ae80cd1dda1c3c326414b8c4a291447a4129810a045ca6587fb100620048448159029624346cf839302524f3c312928b0e1504a69ad94cb033620ec844837b2cae4254bc688ed27522dcc32a85d102523afc5398a77175a4efca008ef7143e115412389f72e3d052e0ac8117010a532c844837b2cae5e34b4f93a90ff62dcc40188010cfe241c34c814b279e1ef41c4838d08aa120c06e824712aa47ba0acc1170ff60214a65909503363e94844837b2cae200c40088f111e60564483814b28aa4c9436c86511242141469a4159a996422484a8d9f02b25ea447990591f4a193c51680b28253532c84a800311da4ea45b981290c023afa0acd4cb21124254bc688ed27522dcc19e8fd51236500441d8fa508aa11ec12393251cae3bc49e78ebf2d464ae20a5d65729964254001908911da4ea45b989070d324f3c75f860102523f542178bad12360dd426492688253532cbc690890ba2366453b8a1f20464d6c4d6969f0e2e4254004819b107615cc0a280ed08d606544d14085822e15bc0a58129010a200448388030ff61aac34c85d7031e056419781e703264f8c120c4d11a5e0b2c78f41e7adfe241c40188bf0d321aac95a84bf03ce1f3c9ff893f0a62653a0f3d6ff0f7e22a41eb8d370a0a121c9fc99131285056634c85d7117e1aac47a98e723be18e431b863b1a5e0d7c1b093f90852027c0c9815910be227c68d41599e1a170c0ac90511179063e0428117100604a40a586990bae241c45f86ab0ff620040c7832f14ea5234a8e86d72a21063e34c86ab031e5474a88819300521b5a0c7d0192d8e3c3c9f1883b069502160a581170ade0214312877f031e5bfc1eb94850c861414b4a418f810a1894b67806302961a5c6478695022e1dfc0948bf90cfe23d4a4287990f7204ec1608c7b03ce063c65f8bf918f6072462695ed073a1ffc67186910c021dec549898904ee104c21a84b908ae31920f3c063197e18942b78715114619f467580dd01fe00a49e98947189a32c46718455073a1b0493c418f8c4a23d43cc94852d9e03fca0e8354810b018c0948bf91686052c33f8341022e1eac0058ca1290a244c665818f11de23cc0b186270c76078465881e70f7a544c63d8365182e09042a087fd0d52338c5c88cbf1f0a1a441858869096a29cc53b8d991dee262454588d121de3af47468b49038a21346868084896b197432c80e10a3d0d96106955a83cf052c0c7863b0c6e058c47988ef290a018c650812917f2045c62681e715561aa4697881518f6083411b806906c607ec6328413050e3a0422b89e483cf018c650812917f23134073818f0c4e32c4a42814b0c76058c9e386370c7223cc477856f022e32fc35e873b0ac21ff44028a7314ee305c77b8a1f07420dc410d8b910c82170c75c836124b20f8a0c7d4850252052c2b7818f0c8e04ec47a96ff06a246041b2418fa90a063c19688f50f361e640f3818f065a5214094814b022e20141dd86bd06be1c1c1acd0f3055b19442df93e2831f5214094814b022e063c40286bd0e0e4fac32890f30b7e4a72120c6bd155620520c7c063194204a45fc8c4d01ce52140a5867f022e4f4cb6393e3102a15743288e89065e063a094c14b0d6652140a586b30d62045c12083550252097e21f800d124504a608b806302961acc34d86b10ade09041aa87ff01ae))))) (q (q (q (ReplayFast.packedGroup 6 0x9f6a42843f00c600cc66a8ceb199621cc1018085196232fc38d893115e63b7c3c384e10b9e142c6d78af51dee2bc45568055001615bc5fc834b124620ec7489453191e0c8c42b902b19ba44e413e4323a66a0c8c017434b80c615bc373870f137a4cd40178c8f0647140c1eb420391725214031820319d650a44aa8159197d080ea4293e300aa018c1018c7b07960c760ac82699a5e5e3c36c420380c652147878cdd11720a249f180550066335425186910e0e5a542df85bb029647cc3258bf90d521a546478ca1244a25bc798414b91e6058c3128b0323ee18ec354922506ca25bca8b4055a90a018c0198cd5182e015447788f302c61894094820318f60c749e98ce3064609a43488f0f27c62484b4a8cdd0b7621ac0a58fdf05ba5c3c83294211d4e1e42191c063290a4f4c671820318f601543128ca111de305c6658085196200cc66a856f06aa0c8c647834b2f022a9c76f89d315824e847d78cbf10764a721aac063040631ec60b948527a6338c185805502521894650816303c223cc6658085196200cc66a8b43001615bc879968927d620ec65f8f8506aa052c46584c115822b1c5fc8b8d1e7e0ebc0e48173038a454c6a2435582525a2487988ef10d221ac66e88391316027c9de432380c652149e98ce300aa23bc0198cd50ade0c8c1a5c86910d6337442b88308647141c031820318f6305ca4293d319c60c2c019881119aa002c191883b0b76232c5608edf0f5e142c2b186b10acd0c8e0318c17290a0c749e98ce300aa04a41018c7b0296141c185816311e600cc66a800b0ade248c94e85c3082632fc2f9860911a22b045648edf13121ec4860821b17f20ef452b431d80c6080c63d948500aa04a43128ca1182e0214658803319aa002c2b78ceb063a43cc1a58ce328520c2c43982c11696276c41d85f30646323a1a5c063040631ec6759485063a10d4632845d21e60154312803319aa15bc55584432cc6536a18ed48500aa04a449042c190e63cf2101d48500aa34bc094cd8102c501560318c17199652140428cb1006633545a1805511e204a40e6843f299e338c5fc815904061b9c78f82b3058233ac0cd89b10db20b142bb857510d60e4c1dc925f189a3194112952d15422aa44f08aad143e359469e8371051e11ac1f380df08d10b060318cbf290a07346718ccb010a32c40198cd51686002c2b78873114625544988af315e22bd476f89e31dee3ba43c391970d9643bc62684e1027a2ea4a1c8c6484075214697812882b31c1c697412980c6305ca428203025224840318ceb18f652140428cb1006633545a1856f082610d4632845d058232fc4518dcd15e227844f183f107de1b1449b8158858331ec675843518ca11742098aab23e6338ca148bf910e60c2cbc183af25b904a6101948500c600cc66a800b27a6338c09491f327d64a7487984471e1e16fc2dd8cdd0c9621ac14fc67f0d521a549128c8f19421e4438a8ed68253018ca4293d319c6080c63d805511e2305c665803319aa002c65f869102520a7c66e883d10d61f6c5608abf15922a6455689891aca0a1c16080d717f20ebc8609847082635cc63242c18016018c32884f90f5207f416e836314822fe214fc8f1182e52148af879d010e19445b683bd17f20a7c20990f32182141c51c866f191d0a7e49188b706c504a6101806318f601544788c1700663354626814b044a21ac0948cdd07c61e7c3ce88828407018c63d805511e2305ca42803319aa002c2b7870f1e3e1c1c879820327a6338c348830b053e31341f081fd013e0b3c6ab886910d620d466e429f80c652149e98ce30e0e32fc38790f30dce01544788c17010a32c40198cd509822fe40e49283191e0b0414f8f850eee2a2454989e313121b2c8608e8d027a0fa44f98c64853f521438790f311e2130402793d30e0e1a5c14f42c1a90a1c3c87988f10982013c9e987070cfe2e3414fc31d0c923fd413bc7532675080e03194850e0e32fc78f82b30e1e43cc3738c7b00aa23c460b8085196200cc66a8b43001615bc67596631146080c14f8bf9009e07241d7904d0eee17cc2cc867f171a409c13b8c4d058233742bb887d11aa260c5798af1043e3b7c4f187af0d96142c09e8ba9253225ec63242c191e2457c3ce808701fe572406086770a5206c43ae429f8982485c626839304ef08943024055a6420152101ca89150e278c4f6923522e6319202ac063290a2ba4a4280551e3e018c0198cd5182e34bc63d814b031f21ac0accf0f19b9052e0318c4d290a00cc66a800b1dd22aa450f96ed310e319202ac063189a305ca428085196200cc66a814b031e31ec0e68ce302b22a845548aad143e08940318d2f03363a244d8978f10764dfc19785770aea21ac5fc881d072631941468d3d06e20a3c0cf80df00a9063e031803319aa52146658c4d044a0e6c9e98ce302b22aa44fd8a1f2b565bb40fe806918c90566031803319aa0894005856f031d052e031803319aa521460b8c4d145e01cc112800b0ade035c5fc93d319c6052c63d83e302b22aa40c7cee903a221a45a9415999aa313411289fb143e2e24b7681fd25aa31920a5d48527a6018c06b8bf9197e02146588033001634bc84a819b0db207441a68aa71682274c39d8ca08253002c03196ad25da323c33f869b19423e1442841178c4a4612056c0733085) (ReplayFast.packedGroup 6 0x2434c862500061ebc3d8850b043634cc33c8715036a0374881875d15e6561c50c8a712e423aec80c94fd2faa3d3cbb74251809603a403386992e6a091cbc680a50006244c019800b16e65e1cb4f965711da25542ba85710e3658dc5798af51dbe3bdc12883231b3e4d6c77496308647595c4aa978711da58dc57a8ef7286a2be44c492cf305a20f46628c7329462fc493a82231d1a1084c4d4251af0e244c0528b730d321894b9a800321ca4b3c41e8cc529fa36dc3d740e9814a1c1c355904527d624741bd82d11f4a362c844844880cf012c123978d014a000c019800b00c641ec07483232b1658dc5798a9914323b7c0338a752fa600241a598d30f5e1ec42e784e106aa32f4c9f8c9f18f2032cb928c150392611434283bf065a0ebc128825317410d56004824706aa32b463b8bf518260c2cc228cba86ab086c004824706aa53f475d90192faa20f47a780272ede57f45c08c0086ab0efcb6d8a7118c206cc761434bafa609a605293f080cf012c05280332c6e2be44c48af51dee2bcc6cc83230d5e5e34001891300162dccbc3969f279e595c1a5810d2ee223b49679435305a20f45998a25198a31cca7e94a32a1e2de4111917500ce0e9c10d800904d22f121a5d65700965e34b4f9787122602945b980030066002c2e893e911da4b3ca1a982d107a2ccc6628c7329462fc493a82231d1a108423386f686471abcbc680a51226155c7118d9f16e65e1c9e796570ba225543b88eb681d3012cbc6907b048e02940018913001603a40cd883b04822dccbc396571d7e25549ba4241a1120902074c04b2f1a41ec12380a5000600cc005958b2c6e2bcc76f8ea1264e08bc480829f29be29d400480e9061f20f473b40e9801641ecb1b8af31dbe3a841178af51dee43bc5788aad13c627846cc8a9915ee391c92b802711963a4446485770aea456ca35881d13222eac49b8c81051e25b40a2876b01d244b44cd429fb27e323434794aa84ff1cb4526426988aa5fea117d605192d08a69638c8c840700fcc0b80a51a6e418cc83413f971e3b7c09f86cb17925342025c063009655ea0c7c1c703822efa09fc5710aee002c0a28ba902821bdc4408228810b0b644c94055b28e2352025c063290a2ba4a4293e3027e0154a42804b079609a2025c83b00c604fc65f820300aa332ca428085196200cc66a800b18f6012c06b83d128c24dfc6508f851e3e04dc6478cf50c0214549d08a731b324c2477b8a8b0a924cc47478bbb0ef5012e0318c7b027e32fc1018055199652140428cb1006633545a1800b17f207240c7854100961b9c3888f1f2586262c15982112e260b1466e8c4d2eae15dc2ba857110d60e74b018c6508ae05e413e8fc7051e5ae45504179883205048a384b88097018c63d818f0a8204fc65f8bf90392080c02a8ccb290a0214658803319aa2d0c005822f0a06141cb7f90f30096195431286971682193406180d9010e262c03a81e103de07e480e8cdd05665c4cbab83930aee15d42b88c4d18ca115c5d4827d0dda10640bc8a2907e109f65c38995149225d428e80df2709012e0318bf918f632fc45c824f19423e145c685c7189a0eec025835e845f15040318bf918f632fc45c824f230e32847c28b8d0b8e313402583650413058c328404b80c6335400581731076093c06180d913160824025898d045e07145458a8d1b32514c396899c845f012c4c6806319aa337443585711172002c010822f28d629cc5608abf0e5a3b7c556899d03a20b7c6b2420980c6335466e886b0ae215dc626800b02e6072445c824f168608240e2822f138229cc08d872d01ba2eac6e088cb04362b0476f81d0845f018c66a8cdd10d622e45a1800b1dee351c558945328d607446b2899103ca279c117420980c6335466e886b11722d0c0058a8b15122a344df8edf155a514c08d81d11aca07945ac418f80c62fe441d813f197e080ca428085196200cc66a800b191e409c300814b151a3bdc0c788c882971804a98413f827e22e402a948500c600cc66a800b0e0e4fac94e815921e6111c78785bf0b7633740a5886b23e60a7c325413f840622e402a948500c60214658803319aa002c675887304121c1c0ac8c7b027e15044ed880f1942189470c869528c2192c3848bf900a209f4491835706b63c9c14082e924c109f62df90f300ea0844b8982cb189a09fc1ce821b2d3904fe03194850412056463d87070ec600cc66a8ceb10e6080c02a8ccb010a32c45a1800b0ade323c354813717f209f441d830f21e60c8c281813f1942189470c8617010e0acc108971310b20b140f08c4d2a763374bab89331cd215dc2ba857118ca2bc428e8ba913c229246898fac827f21cc39588e715e62bd457b8edf027e1e1a191d1870ca648643258ca101b223bc0b18aa300ea086c16295c4861f1c1c09b86a900e214da13ec7072d12141c8f8413f89c2173c77b88731196514c46483090b32180c5338a69148e26745c3851d027e06f423380e513550826031803319aa33ac439820300aa093c6659485068202146588b43001632fc38d893115e62bc457a8a991dbe278c5568ef71b5e1e1c87785cf04fa31ec78793e319ba20ec7e68d6528d63a44a29828703ca27f427f87a903fa0824bab915b18c909f60318cbf19d6015466594850066335421f827d061e518464794711941)) (q (ReplayFast.packedGroup 6 0xc2c1b54375865e0a9cc73436b88364b62154c0072552012a114c8ff0dd64cfc6988c2080bf0f54c6d85070abe5052003c04b00660294003909500be35ac6fb8229055200fcb9f835584d2091a154c0330096001c02f8df7045223b484a934b014a35acb2b896b21d63d7c84f800908264d6c749908d1dc109a69ad853912022892114c04b248e017e0258007014a244c02f8f0f16e5068e05297352fa658f202fc04b06f6001c84a88170066002c02f8455027e3c3c9a581a312d6091c4a0894321d63d7c43488a70e2a0024209911f08b2116c9e7822912022f8461681c90d0a4b1c0b98e971d7e2e2c270926b140623b4907857b0616212cbf642298066012c003837b00be3c3c09f81a3048e11544a18941114e447c9e79095269643ac004845b08b23d7c209871510d225ac40b800b185633145f892c7075207243428ebf02e63a5c9358b8b09c2543c50197ed0b3e15ea0d1c04b000e425487581798012566422e9736827f3c3cb2b405f800e3c3c02f40e98d1e18fa031c6852bf5017e025837b006658c402580e9027e001c84a8817014a244c019800b0ade595cbc690eb1ebe5a7c00484131f16017c0bc82471282250c9ca88a7114a447c00e861f2db24f3c0d181b11076018c48e89010dce3c7c6108be1139e2e6416192c726b620dc75f90a10a7e3fcc9f7929882f32554499405f80162bcc5788edf13c21ec43d783ef07e2173c27082df03ca051c0a28b8b140625c402f857a827f21a44398941048d03a6074804b000e425405289130066002cbc6837b027e091cac588731266068c57a97351dee4b3a09fc04b06f6595c0038f5f21d65e3484a80a5122600cc005856f027e641c0bc93f7131621649618d3703120244a3f8229107223bc3ce864d0ca21abc82c42298826002414383fb1a760aa41f7810513c23ac451988ed045224049248c7284535f5c61041799be24d6209fc869127a05740d140e98096001c84a80a5006615bc41d8063120230845f0837b21d63d7c48e96572aee1b9c78f82c3106a019c452893d074605749ad93cf30023cd2033d5e10939018e2cf804b000e30ac84a8c7317e20ea4599883b102e244cbc6837b21d62474b4f965700123c7c4b581c902f20acc4cc8ab7109d001e02580a5122600ccbc680e900c6001cc0b845500ce0a8c114883b27c6247c48e826916e65e1cb4f93cf2cae60b420986e7001220f442187171666331409f8c7285471acc6c592471ad6107484f978711da0e4c9ad826dac6209463c9952c8453019c019804b00c6001c10185c501d2605c22a978d014a000c489800b034629d4004947f1bd24c7433f86af102609441368cbd327e327c61b822919a509b602586af0cfe000c019800b06b60a8c5b5835504da32ac38b8cb886ab320c38b8c8484db0cb428a978115422a9c4f089d30cbe03746e0826d298e104c1f886c7194e25ac73542a380160a8c1aa435b8d5e19fc64b8c95224a31b4640896b1d222b0c0a5435598ea322465c976906472ae416acac31d210a8e0058ed71d2e2dbc6418b23190a31ac6458be909c215c40e482a328d62324465887705aa2a4c53b81c50e5a2e4a16ac9d7003e272c5d542a395822afc5638d991dbe2ab479f865d0e5a5acc5264251998a32648478ed7190d068e5b9969f279e595c38b8251120233146398bf112d64b1c0d18c8684a3595c4e78c2117c230b49638ebf034749ac4769547259d019e019804b00c6001c10185c501d2605c22a978d014a000c489800b03364224a008241090620ec0048b732f0e5a7c9e7965726b615dc2b887170ba229bc53b8e1d13c62ab450f802722b65acc40e98af13220a341478901133a2ea45f080ed037e068a003c04b00c603a405280332e6a366c0ae8813223e001c2ab819b090a4fdc7d2894120ce0bb426a4007809603a40039657122602945b980672ec625acbb24067809602940318007017a37d437380092f1a5a7cbc3891316e6057438a97350006002c128806704fb20f463940bd82ba1d543a9911f2f1a02946a4848f05e609a49fb8fa505461034204815f017909a648f8253a76e2472128c04b122602940038b732e6a23b4185978d2d3e5e1c2b8857501d2595c031815d223e0b5438a8dbd000600cc00580091bea1b9c78f82b300ce60b441e8819082a2ccc66292d9027e2de422d8b4930be28cc4f1915a80cf4b3c5608abd1532009c5d3400780c6012c0ae911f05aa00ccb9a80a51b36204c2a087151b7a0e4c34c865501d25e34001800b068229d471193e31dfe37a4004883b27ee5ecc49086e71e3e0acc033811912d6001a08cccd31896305457e972280cf31bc58f8c3b21b231d46028ee91542278c55689371039001e0058067000e331459b8cd1306e031e5d38abc800f001c6638c132f863122003c00b0aee15d42b88251161e2f7c6008ba70392115c4dd81790042265437b827d135e038c00380c70231094675e9847157a2c2c5d34067995632b4605984717d9018e02580e90066019cb9a825104d2012c05280e900ce1a641288e232b1629d400486252e6a091cbc680030066002c03198d3064632f4c9f8cdb18f2032ca7d9033182a0724c2283af13060d3c1df832d2c52094c5798da7018626fc3174323ab16002412380030646351c57a893112665e0c840871b18e10c8e123958b31a6) (ReplayFast.packedGroup 6 0x12c1df80332e7a1104154800b0ade23f45f88c870686092c65b803f0d561aec71182472ca24f4445089db258e32a438a93768497544447e8c872e7a532c3b1895f049600a4654900f07524f44259924c87531d8c47e8029201e321c31286991682388c30c8c73283e2a3477b8aa508f6331a125d51112be1d8c47e8c872e7a532c12383a931ca189c9e888f51bce1864125847b8eb649f21a1c8fd17e2532c19683bf2e7a11ec1238deb196e1a3c4a5848527a218946c794ad2c7e23d4b148c730eca331cc5080c30392011406e811b138226ec6a38342890b252c3908dd12f8e214223dcbf129960cb41df973d005200fc9728cb71b7a1a3c9e8908f033e21440b1821b0f6d11665608abd1dbe0d0e4f68f2880cf019c45283a2866f0cdc1a1444399ae3244651994510a11106025806b000e110462786af2aa1110602586af00d6001c47e94cb1bd231120cfc32d077e23d4b1498a1033e0fee04392eb2689067e08281f520fd01ae003806b29950446b8691d880d7012c0cf8007022201ac15480332a225cf43b283d32fa60fec47e8bf1190e36f4639839d06ce15fc9e8803f17ee118c12343fb8096001c03587652fa60f4c019973d0222067c1b382a917f631f4648839d07f600fc35d98b717ee4f421fdc00700665cf40cf9511009622841b3817300521b5c48643e98b7a46ec2ed43e79ef24b14061968723b105ce4868699269d04460cf806b06ce0aa4003804b0066128c9ec83cf2a225cf43b297d307ce2fec6608c910222091ca83934f0d3205ccc11874d0e2a26f43738f79258a4dcc8ec41738066067c0038d192a0e012c12395111982180466682a917f62d1cb9e806b001632cc864938d137a2bcc57a859d0dda3b7c77b8751239a0ae44c94111800e33041548bfb19221a3c0cf95110c0200ccb9e804b001600a46598dbd27a24c44ca280e70e7648548bc8f3102e63a5c6cc822d09be166c2bd886914be02044a08111001211540df814513450f9eb9e951127b223f4aa78bf1196e321c3478d8f27a21454c728441048e36640148a8b211e403c86e43a991fa32dc31a900f1379092e6438cc728da654c654419f80d6001c0cf804a840b23fc6108be1184a6004535419fa996376c3b24167a996602c3b2406b8552001c025803300d6059c0cf88fd18e6386c946973d17e238249e8419f97f631f466b8e1b1922638494a416780d60aa41278007009600cc0b3819f040a2fec63e8cd7074208941d48ca331c2092c64843a986ce41e41238d191c26532c46e95ac840b01ac47e8c7311fa067c0b3824f0552001c0258033040a41e4123973d044a532c5f896510742384c23688dd0011081600380332e7a23fc154824f06ce001c0258033040a092e3579632840b47b44098da4833f001c025819f11fa54444af8949048e00fc65b419f8096001c45082a90066002c5fd8cd7044a532c711867f0d321abc98892971945059e1548007009600cc005800302ce22840cf8bfb19ae0e841128ee91552287c1b880e72529067e45088ff2a22257c4a48205048e00fc65c8bef18520e8471182510d321154b454167800e5444005804b0006092c7748edf15822aa450f8aa1021e3874112806b0552001ca6594ff004e232446582fd060e0ea447e8bf118e60e849ec8d3d06e232dc22a80dd033e039c5cb86f127a2059c48c8d6d20ce104c26a43a998fa4f64c5c8c9106d71abc711424b800e00ccb9e406b800e012c019800b094601ac12588a100060cfea88973d29fe6014774424b80d60aa41b39017000e012c019800b0496386c14dd73d044a0d9c80b84a3049e0a6c5548a1f1f120dc40048a3b27a212a4073986685375cf41128367049e532c77487b310d2142c49f8941036e0a6cace84a88537189434c85db147619e403994c902064dcc72b923684975cf4112824731662bf47034119927e186c2f0942680d701ac1548367202e128c1278007009600cc005856f29965cf41128119142e286c4f08d471dd21ecc434850b049621544298dc301b20a6c19f803f1bf6386c4a08e6f0bb65eb219fd4cb053600242518367048e118c19f88f12dfe20e41eb82870a060fbc2ed841b09510cfea65829b001240b419f841325864fdc1f78287107223bc9b5864d0d5e064a19fd23706c607bc04f883885370cbc6b392d3246d092e2518367106220d4478879d0f3e0a1c04f808706c62db4209829b048e118c1f78009054a092c26183f730f2241c7ed429b882620d450a894107ee002208cc2251a7a381c22a8f53048d01ae1548367202e128c003804b0066002c2b788a12996544418581192e7a0894b4e8247005200fc36b806b106e3c3441a88ef11e21e7404388690c9a193c6ab85bd03fa3162035c3670946405c112969d048e00a436b803f2996093c41d806b199a5f0c434883911de23c43ce879f010e22dc1b192c30c9901ae41d94cb0946093c47e900f17e201ac726800927a24fdc14d4119800e544418594cb0096128c450824f06ce0aa4019828707520dd408c8009058a219c1b58fff0b7e590c9628247007e0cfa1d4c24f013e0a1ca88830b2996128c45088f10f3a1e7c043836316da104c96c80092bbe241c26d4119800e532c02584a31142093c1b382a90066002c2b7883106ea21a40048e03050e128c127836711fe156c1ba80090232))) (q (q (ReplayFast.packedGroup 6 0x142c719821b0e6613845848c7c8e67306461a94b707560982384c7090c321e743cf80cc8e131c2484881111df51c2601f80290af64b1403985b31ffe20c4af388a5223e007407c8d6c845323fc5ff822918511bc604889468d9f023424897fe8d8f1bacb3346c5986e32f2360c17f03591aee313963e8d3f1fec08ec11d1cfd1a0e65c863b193519b600396608c771c8438b82470052032a163c63b2972091a078c0452d9a0b1c078463b8c7643e2320d379302918ee01480cb0e2e4f2a31bccb9197a303454f95588c5f5bdc83d4373865e2004401948d0c4e538409d88bf120e193a111c22310922daa111c62f0c6e088c6d29568844718bc31b82471296325c39a8733125224b4a4d89132a0e41ec38a87d10ff6201c46f8809197232146878f65211214545538aa917de1bcc50f86890c0e088c1b998e91c4e054c03993f28c6f4f2c317802901961c5c87c462f91ee3e12315c8f9190d184ec9b8e91180d14be63c839f18950f361e68e0e889332147b28cb883af14bc7d9412b8e0e062416880752d7616ec3c581ab0b7e192c3148163025650846978a2c82571e2c0d5818900ea075c06b812b0892184c89d8d692091186e06191e68c131c3c78f86fd27764ebcbaa460591de19321e2c3c501ea0e322b9d3c10d06159e47c8cb6809b01341e89135183d0b1e4db84a685070a04163828281971d7c6598609195a15cc6578ca90ace302c3028c6f0b3a00fc653896b000624046138a750012032c41e830b11962b244c48ac11dbe185c620952d08ae32ac746811517d9185e6f4931d213e1abc34c85d7102518263af8cb31e1e5a7a302c59d0ebe32ccb4f85e5807e09061208d8489c364ec6d283cf1c460b9c35788131c8a121c270994e85cf0f3c01f8dd324720b9c45a80808b875d248d240cb8ace240c93280cb1a4232ca2cecca9120616742b08ca72d3e4f642f285c30ac2329c1238567181632a463790811e9e32b438698f68bcb35542f2843f2d3d17962e18561194e091c2b38c0b1952240c63790811aaa032c7a78cad160e3df22eac3c3144611dc7f694388b8732a4b5298f68ac332a448185610b3b032cc7b4561995263dc1238567181632a44818561212a32b441e969f1c461a647b796a31929158663785611882170cb52859c8b9f0cd453a87970bca639c42c8243054e3d122e3c30b0ec61e947558aba8b87159c60583af213e2fb22cec247210200242b08c410ace302c637830b12aa49946548b2b0b3a32ac4398465069e2bd457c8ef713126214468884d1789167612389550ec6159cb4f909f17da16748bf925a8ac331bc12389550ace302c1b3839b08c61584b4f8a75022a00245f6903f1d1a585464a459f908a42c4733459d98de159c6058009210252bc8b9459ba58a3de48ec9091172a57c22bfc98f094d05ce96281731ef113be7d892f109dd15ce2b98ca88acf159cb4f457b8c4a1a64962900b0e2515ce05298f68acf5f4c64183d3195236f48f4890d1216376c64a8cab0d5632bc6539471048e1d7c6598f0f195a000c51f883d245a39aa2b1c869127d158662098592ed9156e76f97c08a970e747468e6d146114fe24689410bde5f249fe81b50362435a033d6531bf6019a17bc03f014a120c71b8d9f12825a2c88f866d05ee36e229ec6010a6d019e865893f00ce250a29bc53d26c914ae4c588591e3e49ac5048163019e504a28fc91d123e06347c5844905862824670451d87ae0cf227fc32f24a10246048808d0eb107ce27f851d212a248448f85c110c60b2c87a92b50a3e258428e964f1282120c3ac85eb2af6003409481f3170a23c409d8e888a3b22f428e451f92e64e4c28ed72b128513fe27f978f2af513fe490891f212a13fc9f58483189a115466e8cd519c61b641c98251182e0f2cabd44ffa7d652d466e8ce319aa21ac0148cb1197e57d461983cd07720f2c5fc8c4d182e1f7c7748aa713a61cec650894112865c3c88f82ed2ba513862f385eb1049065ea9381972b11137e59d9769014a334a26dc8730fba276a26ac3a11a7913261d087851dc643a225fc46d2aa61e1225ad15b22ee0712259d1191e7636743fe889731f9125ec80984e891f145483a40f183920ebc72a80f102451216146828b0ded09b605289130d5e367c711890d213249ac9ad8b732f0e0e4c476846d04d90ddea7f951125de0ddc47e906a888723f48078c731952258c0e48dfc8883257c5e64349907e2f321a1cc3d17d23204642837918d50aa6b3393d12ac21a042a5834884eb02941df88cf09a209d4460424b94321e120cfc0e7143236647888c6b24e631ba031c0632bf61a045f44173af4a4762035d03921b642aa025d127299500ce34790f1149e38bc4f68a8d160a4e32005c8ed2cae3afc9a5900916e5001e00580330096001c154806b0882532c97783bf04960d0c0b98dbd19222fec660868f29960efcb9e93d1033e52ec428821b1b0e318419b8ddb2d55067e6488bfb19821a3ca65802925ca110c0cf821b16be058a0b9c0070882092c64882a917f60d0c660868f299601ac977804b077e00ccb9e800b2a2205cc0148cb3090a4f4422193a1043636640548a8b114237b2242c0070096532c035805d25dd05cea8881732e79021676f8ef71b5e0ae404291cc8687001c03592ef299637ac025424b800e532c03592ef065a) (ReplayFast.packedGroup 6 0x335c67292a917f633b42a099410c3a3304c5c90c9006502fe042807b255200b405f85413282050e4098d9a817f021460c802d199a33b466b807b18fa1194672830b0b3a1f4c68c92a917f62d1c2129167232e02fc65191072a8a2d2c16096932fee2be42d28b5900821a143018a67133a25b40a181bd260510966768cd708ca339418587d31a32351c76f8af515824e346f785a11f5e23444ce884b236102fe312802d19da558435792a9010a306463e8ce50616590c0278ccd19ae1f4c68c850b1a661c544988af51dee3ebc46894ff0be6659a042cae1010a01ec954802d32821a6430e955d07010216127802d00f616746668ce519ae1f4c68c92a917f633b45a384a307b23f4464899410c3a3304c5c90c9271a26f45798af50dda1ba4042407b80f6558493594cb183210940168ced00f655843578627199a339466b87d31a324aa45fd84a90d761d6c6278381074208947748aa9143e2e94633832f205a021c05f44a9884a00b403d95610d5e33346728cd70fa64aa4ba68bcb0e2a6094a5d4425ae9e109442f8b28884b01ecab0974f0a06633c31386ef299501ee3138ccd19ca335c3e9802d1a324aa45fd854100f6599c30e86f52e9e328c8ca86891d063b5a03dc54119ae00b43b1807b0d321094aaf9838884b00b42a08cd70ec601ec34c92a917f61a3c6728601199a33b40b986e70df6176c2858787154e3cfc3b9871530450a6e8668d050e2a142cb5e893081231e5cba786f50c4e053cb058f5709ca5f9a03dd34f19c900ce2b087f700663c144de402d80f6560c016407b805a201c03d94ff1002335c4068c1919ca02446278cdf2a5a0a6c550407b805a203460c8091189e12a463e839b100e339418588a11002335c1128ccd0fa200fc660807b084a4fc45fd9939098a229c2a5911f2f25131663e89411a92115468492b0884b30646728c7d0616313c66b8c35296e2cb46ab88691a9101ee016880d012212a440388a11002335c6668ce50fa200a4065803f2552328cca28c19189e31f41cd822519822d1c5fd993900f61cecb7786ed0b4629cc53b85f91b76287c0078424895300b44068c191002335c0488c4f044a00fc6608029019641e465184a9121a27241ed970917f512a6357802c889f07a4124418991de0cb40148e9506c20624a649703089e4b4445282c309e620da14dcaad0233001c8204111891a2182048c02d100e203466689010c2e30d2016c111005a376ca65402d805a044404881191e92096c73f96fb098a3fea08cc29b19ae242c54183db16a2313a048cc19005a00fc6608c910536328c3408029328a04440488cd72b821f945398d470f7612a4be496090231024601f88951e92024408c402d807e3304648829b19461a04014994502221f4440487fb1832333466b95c12622214453b8e97043608944e28869189e00b463e8901186a0efc6c380dd05ae10745fd42d7808a395214dc11105ae15ac14d88691136227400e911f12865b8424880091b361f444048e028207040cb9c96aa8537044416b856b18fa00fc49f8f7f1282447c1d182eb189e19943e88809183233344808c351dfe0a6a2b5c7fb112a363412d893f1efe1d5433591f485af15ac088c2d70f5604442bd859b9b7a366c1ec88128af704449548ccd05ae339464887e9007e33045fd868f0052032c5a3994519464b1c9d0885110d221d47898a6f14e6020424189e31c5e00246278d7b09f6001c3668145028e2dfa088c2d7007e330464892a917f61a3cc5c8029114264e439a8029007e4aa4c9c88a118fa0b5c3d58ce5192233343f48cc117f61a3cc5c80cb0c4a1d4408888c9157e2b1c5568f3f283e1dec0a586e70e2a2b4c0b992c527da457c2728f328223189434c803f005220eca7f857b114a229c00e911f02224fb496280af17ba3c84056875b2c924d722bdd4ff107600fc014859b0af6189434c87528ea300fc05c886900521a64312859b015a3ffc3a887538b7a16cc057864f10621d6c3ce80868ea300fc05c8869005215ee2bd8eed21211cd666099450a6e328a16bc75119ae339464892a9199a1fa401f8cc117f61a3cc5c802901960b5c63e88a10e6a337c00194ff11922afc5638aad1e7e052c97047358ea21b9c66b92a9199a339401f80290f2e026444f98cb21224b14ca242d797f600fc660802901960b5c66f889f0e6a29cc3a942d797f6341c60c8045007e330401480cb0dd21bb46728ccd0fd262e45a38817107a000c16b8d65155e2ab452991e5157e22a4455875f119a0074651830706021d6216bcccd107a2fec6838c19008a00fc660802901961ba437687e9168e001c9708aaf155a294c8f28abf115222ac3af88cd003a328c18382d70eb3064474d8e148ea3335c6728ccd0ea2337c001875915621dae00392e08eb3335c3a8800319be00fc6608c9125522fec34798b919ca00a40658a7314fe2a348868d070eb222a445596fb0ebe651465187750e7606ec62783c31e5e134e8e184d28ebf22ac6cd911f0f7e4fb23acccd71a0e333401f802901962d1c04091e500122abc6b292e1051e0a2c2b8857717524afcca286ca8ea74ad44a0893f0906447c627873b19451d469548bfb192200fc66080290196227c39a8a73151a443483c8081194612944704735813230640228ce5199a1fa401f8cc10d1e62e46dd8e2f0a92)) (q (ReplayFast.packedGroup 6 0x594c46b8a230bde435210bc813094a37d20ffc02d014a2dca0fbd241085e17520bac02d03ee00ea096cc4917c630f47988c4680770dec35c8b11121a0f6cbc6934b014a35ac01d86b9121a0f6c1c9973f025a33bc5889045007e16741238957014a3aec4808bff02ea30941858c2f0e1a2c8420992dc80771ae448683db007e029409682ff0fa233bc6b58b11048e303ca878c731856255c01d8009233e4adc7fc403b807e091c01d96e92482331c41d8ff91f9907de01680a5225e1ad4484890d101a07dc58883db2e7e35ac052803f06a907de1bd802c82eb21b440b93b91856308422e89570521026e63b8c79187631d41288c04810b001c90f406190d2387c001403390f60884709402d805a386c019402d8066324404d869912122024648809b25520214019806102e6040c0168c1882071a6456e83e9121100b60428c4f00c2335c11292a917f60e84648809b02e61a640168ced18fa0e047038705143617dc6a3914081370214627806119ae4aa45fd8ca30136638460c409b810a00cc954802d1f6e202448486ab159502160428cc11bd6532a042c03325522fec04d867f0d1e021464840c59b860a840ad88351db6163400e409b8ec6018466b802d00664aa45fd8ccd19da2d1c04d878325ca367c5418e1b0786306434c87d119224c4465194bb008a385c4dd8a4f1d0a17d40818a731a8e5a143d9821b043e0cdc5ac80c5186a361c091cc612d55040e32c8ca281371d8c0308cd725522fec666810319461a646cf8c7d3272557460c87d9075e026c6488175008a086c0fb8aa71552267c4fd81230e66098406183bf03fa55b20fbd2a917f61a640168d9f2aba306404d8c91008a31f40308cd7199a1f643128ced0f661ec428595430cf2037416b89c11b7658fc399409b8d32026a0bac10319461a640168d9f2aba306463e92a917f6324402281750e2a5c749f68d6d01ba39544e08e2f1a8e142c648806119ae333460c87d90d3200b49548bfb22ae47ec27c86bb015d05d69548bfb0206328c34c8d9f18fa1d8c016955d18320ebcc9c806119ae33b40fb8fc5126a05d466f41f795e62bdc4df8f3f1f960f9a0bac6991b3e189403092a9005a33b422a954914e20cd48ae80af205a3cca081c763199a018466b802d00664aa45fd8ced168e195439081030d5e324498887d71cf605d463e8fb707863064c0e80451c2e26ec5278e851eb62bcc02d8455210a03743308a731a8e1ecc10d80c514e230d20bac06119ae333408186af19221f5c0168ced0e4239ec32a9311255201440198bfb168e05d460c880903fe086c0fb41ff878e195419b82830502085c6c38a7108aa29520fbc06119ae333408186af19221f5c0168ced0e4221420bac1c90fae1c841d780451c2e2a1c4f889bb149e454c16b81231d0a0384072817517062e8c1304103805a33b43908655199a018466b803325522fec5a38d9f18fa557460c87d908ca0ebc0818a8b150e36d476f89ed1c2e5a4cbcb805b1f4224c498887ad19be2e2c403800f13fe378c61a954913da0f9419a97db205a029c14a81ff1735040e9548bfb1b3e31f43b1802d2aba30641d7806119ae33343ec993919da1c8432a87770dce026c6489311008a385c4dd8a4f0246186c8ab409b8066021640381f680c300cc0308c4f212e532a03dc99d2d05018601987fb06ce01846d294be80c300cc88787fb255200b44848699159500ce01680332a0e1e3ca4c4033806601843e380610d3200cc954802d009e01ec048861d010a0e02048ca5d1e763bcc4008780810b31f4672925318321a649548bfb199a00b4648861d1982171c6f494b680f701846d4806100664aa4312869929960f3c6f3877f0c4a34cc33c81b502050186030878f00f600cc954808500f630646728c7d06160184355802d19da328c01992a917f6313cc4198b701ce1e5c048880119221a248f78cb30c4e2d94b24830081231e5c01698b725522fec60c8c7d075e1aac6518ced121e0f7c180832f01220dd404d82f51be6104c51884b68603205c01698b7189e31f467692a917f600247408a1915e62c84b2d93a723961c5431398cf25ea5b3c043407b80c21aac834803280c300cc0308c191006341c954802d13d62b2a030c02d297600cc67292a9199a093c030932d31950186127802d29763304651803325522fec676890300c221a411d879700f6189c0428c4f0742039c05f8c67029e3d5c2c78b9510720a9431940bf899642aa042c5d7299501ee0198903005a33b465194bb00c208ec3cb8ce510f221ec434824f25522fec6608685199a2d1c2ce875700f6313c1e18b61192262e40429339163a142c06e8ea902c6532ca908d75010e162c2be9566810b1fac5398d991dee2a2c696884d233501ee651802d0b3a1e5c12792a917f6330434294bb19da0d9c073957323de115443081632cc901869548bfb00c2313c0738cc10d0a27d4016893119d901866728ccd0fd64aa45fd8cc10d0a00b46768033168e0f0c5b08c91317201ec31389313172339466687eb19822fec5798af514a63bdc87894411d2213e428594ff16aa018203dc6850b3a239c5a58ad115ee0c1c1808f3f1a5900ce05f8ccd00664f64a5e4033805a00ccab086af017e021460c807b199a339466b87d31a3233049c68af31dbe3ba46cf8c4e8067021460c802d00f6) (q (ReplayFast.packedGroup 6 0x17b657a8ef70c26595a2f1c7d1121624241e386af1c7904be35f800312061bfcac583671f322bcc57a8a191dee04bc99683f525be158c71e975d315e36ac3f489c28ac719b492b43f5ab16118c6b0938a825f240c37f812f08c64d2a097c9030dfe1afc1b392df04d21afc1b392df2cae240c37f80032b163e6457a8ef715e62864935924716c653bc6e389c3315a1f4c02a4093814a1b9c5d6891302ea29d4481893f23a62474b2989212dee250c83185e31f4a04b420993bb07ea11542f685bf02ba595c2b1812f24d6491c39a86530cfe1d443a1809319311d4626f8c7517e629b464d47438cfe24049114735945a4c94399c7a131cd04be0529073014a10743598653121204bc81288128ac702943738bad122605d453a87150ed21d9c31d978d01961bb4374871b0e3a1c6437f891d2ca62484b7b8563107604b420993bb0b7e4b1464f8b6b07ba2c9c5d58e49072a5fb2390c00918c91c3622b8e63228a534237fc24719d515c62bb85711cb1089e1138c048d9f3c7c10046c190e25f8a256cbab11950ad610d8e32833311740cc84ad170e0ad41f746b981ba39f235ac0d72a691a1e95a88bd30f5133e214832f06c60d7c1e5821284670cb41dc82331b7e133c08092b28cdf0ee419683888c131c44304466b9f863efc0d8817f002d19962f795e10eb919860d886ce8af7120c6d081b50af518ce3cc944d0a621f3a28fc6931c8108060b182010a3d186e0b1820112f9180e6be91890a2a34743308875179d17d69f5929d0d5204ac34345c7866a283c17cc6c1082106de17c81b70bde007218fc479063d073e23b85c68197032c0e78cb08bab3cec6ce91a30e864dca2e3cdbf25d206b468b410b82c6368c4be404d82161ac402681368b4b33640148caa8b470cecb58452b906e20ccaf085e92079147e0b1864b0c9a141c067807488cf21c45c54421adfe3d2a0d5cc452bd604b6977842118a200fc62181ab188e04b46008c450fb217545f18b17014a312c23386af121a0e4c28f815d0e2a14ac61d85c707be0c2c0e48a751e1e4f8c61c800330524fdc7d797ed12422b1c56486e71e7e26248268d0d1d1914ae23386af0a55147e2108c5108ce1abc4868c45035604b42ea85a507be29d478784879cde080a233c0a518961084628803f188600a462081ab188e04b460085d517c630f440990371b3630fa210d5dd189e05d40528c4b08421a6435785a2884306ac623812d18023114aee8c4f014a312c0ba8c43124e121c6208f3915e63b7cb428af913122bdc79f97e112aa17545f18b170a3e1b9c78f82b30a5630ec3198e8d2182413453a84671726108460e45a59c4660ba28fc51f0a57388c9ad451f8356577462780a5189605d46218927090e310479c8af913122bd477b8c4710e625540968c01188a1f642ea8be318763af475790c0890f5774bc68c4e864f040c0b941ab988a147c61e812d18020c9c62587f7090e171c61d81ab0a5617545f186990c4a126c30e8c432bba19bc2d287a5189e28e4c1487150e163a343cb94670a66566c75d451fa20a06aa243c1ab1b1e4d6a0d5c5f5025a175428f88b903564cb43c441ab988663a42ea8be3187e1a140d5851f0c3622e429584871e2639140148c41025a30049968c3d0fee180c62786eb2b2a2f32319cc3b18a204b460085d517c630e475d94af1f51186eaee8c4f18a2147c0d598e9188604b460085d517c64d6c53a85a32ee630ec75d94af2075168e45c8c43187e04b460085d5187a1e2484a8c4930525a8a28fcc4b064f02943fd8c4f023a615a0d5c1ab0a3e312a0d5c5c7188614ac09688b90b4625546278c51090e250c0d5935b079e0c9a295c51f189614ac2e385a3189e05d4621895518a2180e2f2935a8b4725244af8c51007e310a295d32d187a4d6c295851f189604b460093d91886363c61f95dd189e425462498290bca5a8c628453da47a168a295c5f5265a147c625812d180231143f58c43187617545f18c3d0f121e9434c86250e2a169433b98291cae34e228fc0a525dd04b609686030a3e14f461e451f825a200c3198541092657746278d072ad65e3430d879721d614ac28f461b988a1fa42fa863331d217545f18c43187e1a1430d8601025a341c61d81c90ef62a3477b88b9000660a47484633ae6a4bba30dc5f5025a341c5ab4603989602944c09856825b04b462185f5abba05d229ed7d326b504b697785d517c65cd461f86850ec663a40528c4b188e04b461d85c726b60724be9853d187904b6b9a8c3f014a312c2ea83d9212a3f4409645d58d66362c9ad45c798762d5c0ba803f129a31422d2c6010cde2b1c7b045a38b1e1e5c97a926f1d0e139495d801c8b3b0cb469c458b95be27642bec0070d9115eec2e8e368ac3256c2b086908ad74f4cabd4561a7a655f22a5d6752bb514fe8b48cc489e723fc0ba44cb8e2e42d203fc07f141513168de864d0c9e16f438981811a85031619a814f0c4e457444886db205a1bfc06293a289530a9c7e19001231d1096c91803f048e6194b1b8463220e4bbc9f4861c87cf3de486791cf1ad90e06c708cc486f76244ab143558ade38e2183ce31081d03f673780fd32090c0631e8c9885ff4d1c88f42f5915222aca2183a3003a3e9ca0486311662437c33e429587460a0e6eb85350c62481c33e42818a7e594a10fc0810786) (ReplayFast.packedGroup 6 0x4e601e802d014a29d40fb8149012601e400181f5279e05d4b2b8f1f05661b9c12380cb07ca05a4907813883eb00f40168335025e639c049879900f2058c0ba869903e905a61f28247007a00b40528a7503ee05240498079000613bc0b481752cae0cd409798e70f32058c33f8685279e07d607f8d6d0cf2500c8b1416997ce2f7cc9f8bf505222fc209cc71b11ce2bdc4ea86c90d963cfc57989bf008200043bb877302d2211c2cc89c71321024e01e802d01261a6487585628127557401e802d02ea04bc09c8163029207dc53a80a50196091c19a82151026184490781f9205a07d416f8f1f0eae193432580930186452c06795ef1db60054bee841308aa0fdca7c8ddd15e62bdc57c886914223b7c79f8989089250c493a8ed1180a30248598bde83f30cd4c738a750f4213ac057856282730cd4c73816303ee29d405293e90d5e0854367806f03ea1e8495081390ac507d621b885905420b4c6fc832a83b730246409293193d04be19a803d005a18240a481f714ea02940ba80cb048e07d403c94f5000645fc3128fb12cae076c0fc8c79327e327c49881c90d0a2bdc79f812f0eed07e60528e3d210602e20edc03d005a07d4a7a879b00f2076c05288011166623c24498b10b8e57e20fac1db066a00f40168609029202940ba80cb048e07d4b9a93e9078e41ec3ab8389066e0a1c95386111ad62bcc57887d11dbe278c0fc915f054e024c77a834683f300b4052824700060f9c1878ea083eb00f40168a7502ea091c06596570e3600f401681f714ea4d2c0ed803d005a29d40a48247014a0a1c0fa837d03f223b20facaf51dee2bc455683350c1229d449181f510b21e7c10c85a286fb0cd421c83f9035a0e42143d7db2c6d07e60ed803d005a29d40fc879f255e60842d141f9807a00b40a481f714ea02940ba8247066a58dcb2b8af115ea2be45568ef7131207d420981f9082211549dc9003074e430cc9f41f9866a07e45a0856283eb0cd430481f7014a248c7d2828683b700f4016814903ee29d405281750196091c19a821b048607d40f8823511ea45fc31281cf03b65f6c2958af10f6a278c7e192af070e0df409e86cd0ade20e44348da72c61076e0e7802d014a091c0019637307a528ca538a8515ea2a8c77b983e839f00b40528b7d1c5633143ef8c0e834f069c0ed403d807a073c9d4448b8c4a0cd4816915d01fd00f63a187351226032c1239581007a43242c996670dd6427cc3381c909164f44342877715162a1c6cc89ed164a23fca7c80dd0a9a4cda245c3350e6a1d0c489803d2192599c84f85cf205a189434c8d9b2b924574aae8de9102614a494884c509161d7201ec735048e1d0c065803d21f21c6c2e7c0cb048e244cac0845915e26254498445993c60b5e375857c85831a043478bea807b4ea41df9753007a0b0442992d30e3d00f619a902d0e861cd4477879f0dde58fc30c91d10eae14ec96982d7007a5efc44885810c1617c216bc3351b920fe406042c1866a639c47a837514ca4a9c2e38dc880bb091c065978b05821c6c3758913213e5604b1b8af71e7e017459f8cda80bb244c123958101965e2c160871b2c6e2bcc76f909f1d3e142c22c86250d32017433c80dd05ad116648982472b02032cbc582c10e3658dc5798edf1d3e2bd477b8d4d0eae4c9c81785ce8583244cac08cbd18e232ec65c8c0d107e40bc1608459192d0b5e57989bf11fe30845ff8be118461a3c16b47438e864ea205cc0b90bda1d4a3a1c3bf213e36f4ab585d68e6b23fc47e8deb18550a06246825b05010e0e047808d07050d1e53287b5081d0b7e3128f5d22ba1e7407f961d2b9105b68e980b68293244c0ba81f71d3900961a0978d0196195455689e309460294001891302ea001c48096572f0e206c84788411042210c36686c902da26444e38cb51d7e052401286850eda2fc47e9950f280e303a0a4c7df0f4e23b2012ce970a36617c14682df0292349c78e91208047008c0128346850f0294001978d066a244c0ba892310760c1c143881d18ee336c668988516c64fa46094307860e1022314c01b0c52639c27585e38c9611cc3284563816e5e3419a81f70ac63c7c3888609086e639c48f87a1058a103c1d6815e8ac75e344898175016e41ec05289030dfe07dcac596370bc6427c001833514ea2474688883b1f4a1d0c3ac85ed0ac6115439a40b7814a02da049c6e71206024c37f80a5122605d45d6958b0d7e29d403c875120f61d643b38ebf2c6224c4579855b279d1d9e4398ee122391d6605296468ea30cd48168625258a457479945cf8a1652949f68c9e80f301e42e743e7814a244c53a8b73014a2eb4489817514ea1d4449184390eb20f9c3a94759814a000c48186ff122605d45d6958b14ea2bcc2f68edf2e6a1d9c48187590dfd1d46052800312061bfc4898175175a562c53a87510ea62bcc2f68edf0ed21d6627787588ed3244c0ba8751014a240c37f8a750ecf5d743accea1120253ba3a9c00312061bfcac588e7279d1d4631292c516323d72097c9030dfe029448981750dce2eb4ac586bf14ea474c48e89211a22000c41d8fa527ee41ec097812d066a427c2f187430ea21154b238735279e17b4473473589de0f1c39a806504111d4600189030dfe562c2b189388e871abc99687350ca5158e57a8ef70006562c48185630dfd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e4066840b10c2639c3cb8163205a020c04e82a50542063478f936900ea00b42de80c5002204bc06080b50c9e03cc33f86af016e01e468b94ca825f020c03c886105423c7c0168163205a04ba0b4c4cd1219031603c886101060a8478f802d019a102c0c6807502c640b401e808f018a04be377914e818b058c06280c0819b020c03c8861205a0a8405883ff246e033478f94ca819b01e443098e7205a02c404182a107fe48dc414964c813b0a94150814f27e64e8c00e85e7245e3e742039306810701e44308083013a23c4bef833c813b40b40ad8410810701e44308083013a40b40588410813b0274041807910c2058c478832f067a20e4273864b0d664c948a58552813b020c03c803d025a1b9c149816900ea0334168898b1b861024206802d0e2623c419781ad229600fc41c809d21123764123949911fe645c09740cd90c2284c41992d3277610b4478879d01624442041c0cd010605a62e085b31069020e03c80cd0526020a066c07910c2058c0bd864c810701e4430816300ea020c7ab937b31562e54328864f0d561c4a041c07900ea356c4788fe7012501e68758079080a020c0b18403205a02c4c73803d035e05a4066818102a2056c0b6843d007e1c4c2c0938f10690606302817b8ca21abc6ee416d82d200f403c8405080640b4041816302b602c40a881af019a639c1fc816d106a4e3c03a82cf06c6532a0b6c591255616cc328416980f2100c041902d01620fe484a94e52995049e84a94ca810701e4201902d080a45743cf86271c6201c46708169212a020c8ae8625007a05a423e8627212a091c01680791c62100c8ef831f094606040bd80cb0f3e40b4202813d08aa04b46b386a70ade1774093907b0d9a29f44f18a1915e25f6c4a4894b29d2422403b8bef192e4c1469f416980f210148ae8627080640b43cf8e3100e233840d7803d019a2ef4353843d1bf643aca7341539842308c9498bfe8107020ca734149854e4b0c333412f8ade032c47f8c250e564b245904079a1d601e404940c582c602d408486b32b9a04e205ac69928f901e6197902d00f210a4a7292af016a1bba03cc079019629d40168455007a031447781630c4a0dd4957841325a610cc6b18869285e03340d48491048e628c578810f13c604443338e390ade16bc09382c70d8e1b22093c6ab0f190446016883b1b8617042dd88a1123223f4a88900f0dae1e32062c32f205a00f48ae96490dde03040d980c5019a044415083f7246d04464888835271e4b4a066cefb250d0316417891125a616cc2d8865080f300f40148627029e4574062849f00f20bc448892d30b0e4d8a062c627063e548c2c686fb27461b9421682a1036e103c478970a80f343ac049403d866a00f40148627029e091c03c902d0db6457c37e86f50df64e8c062815b005a054c150949d2ade599c9008edb081e427c22a801d08264b4cc468db1266e42cc9e84093a75200b203cc03d2f1a00b42ff97531b7a00f419a862711ea01e4355974f29c2243a03cc03d2f1a00b403c86270126496c9d44093807a5e34016802900f238ecb374079807a4fa41e3890b1012200ca36403d866a00f42468079078e44f4c07838b01265ffc0d6806f02fe4cca049c093005a00f410f848d066a01e41e3838b301e058c80293e9007e40b4245961901ea57bc4f980cd01721932066c18d0e2616f432780b98cfe02deb33988d27a25cf42219560812700f42468079200a43ac05b4079807a123419a8079012602e44a096531e3e43ac2f78661086e46cc51580b68173024c0b18079007a123410f803f066a02b405c818d022229c46e481ad08220bbc1248d392ffd02e624683351ae627cc0c081ad07220bbc1248d390555024e03c803d0502123410f803f066a182405680cd012602e408889f3236a060400b4111831a114a05cc03d091a0cd453880b91b9103367e1879f054e35c203cc03d091a087c19a8079019a049c0888fc31f7e0a9c77d817f28f23724b6184a8824f00f419a80cd205a01e4246821f007e058cc7381391a7258fc8de84c51ef2194435792111dda092480082b0819b00f4246803f066a0334c73812f024e03fc27592c4824f058c0a49619178213ac093414988224804bff8f930de104be01e833531ce058c03c848d043e00fc6e4838b079246f47bc865109d6594c4a095d12c9d033601e80790502123419a8093019a0e449918fcf21ae05fc8da8016819b00f403c8281091a087c19a80b9152a29c41e491bd019a3de408240cdae1e06d4a0240b983e20be47e74093807a00b4246824314e24ea203cc48d007e2504b29816d21d61d7c454964f2db23e9ca01403d866a00f40168a75025e639c04980790f3204d4066813902d2452c05c8923081e102c1629280817300f40168a75012604d4066812f01720cd4c7387990196029403c8003048e05240fb81f5279e04e40b480c3241e239c57c898915e628440ba96570eae104c21b8fc924ea1b3c71e834507ce3b44c5240b9807a00b40498a75026a033406580a500f205240fb81f502ea1abc71e891d107602e4b23416982c63444328413982c61acc71f4135aeba13ba066c03d005a1c44373817503ea41ec052809300f2000c19a812f31ce1e640a481f714ea032c12393cf11ce2bc44f186cb027a0e0c0ee8139079203d406686b30269) (ReplayFast.packedGroup 6 0x5cf41978e01075104260088003005a091c0849666822b5cd40168699324218742a088ff00b1020e53a802c80f3020c03c883b002210ec48f802c821f2bc4058c9e30af9020e03c883b002210ec129802c80f301e4472810f00f202c4008803d025a000c08a8149029a5e34065815528024cb40419657279e38f475f81510d02591c3008ac1158e2b245e68a991b323cfc4c486e70dda009c39d91890cba1964391877b1242247468880eb0a1614442098439086e5e4428e86290272236c480863c8273107409c839303c225d44ee84a703960c0c22f84b682ab00440a6978d02920454001810f00f202c4123907b12622bd477b932d02a338f475f96471d22595a0a4c14901965e340a6c07929950526a40807929964cb44898247022a0044001810f00f202c471e81492cae1c6c49885ed16e5052631294f50d3202c401e891b21ca126c23c94230e15045608780b1007a4cb40a481150c4a1a64a408e752b16541c48d870b0a6a0c7a0a4c0292f1a541a08ac0b1021e01e448181150dfe052485194ca8293273cbb394e2822b01e401e89272b16541cc4c845525be2554b2b4111a75205d2087c17500f24ea2067cff91932413c5f84079802229d4197802d00f21aac21d80cf019619cc8dc40cfa65a004453a807927b2443c450803f048e00f4096810f25ae2bd477b802d019e2bcc50c956f02223c44c9f4111807a04b403c803f048e00440588a75005a443c9ec80031142043c96b8af51dee55bc231932d1c7a3af43368c12821f1afc03c803f048e4f64887803d01621eac00887150e56043c57a8ef7019e44148ce8ff9083e32746048f4f193d033e53a807927b2443c4508011000602c40678c6d1812327c5038ebc819f033c03c410f807a01e401f824714ea4f6488788a10022000c0588115009e3e64048861c80f329d4016832f002201e41738429079e091c73f8a9100065274a4680cb021243e401641098e361164854407994ea00b401e80b1022a0cbc008812d00f2091c3c1869f00064cb4088810f0196189c0a78373291a53d46cd813b0f3204242ef4111997632f46388c0d0d4a20fc2318ffd1d79043e53a8079005a00f43c1869f048e004438d92d708b22bc203cc0b1007a045453a802d065e00a40658079114204440a4810f0dd60044001803d025a0b1c0a688fb02a220fc5ce8c9c82a323ec22c8a6f157e04bc4a98612829b174c6358c7718f22f9c34783488293044453a8079114200440018029019600b401e80b1022a04b4882843b058e11645378abf060204bc0a48c6d0e762f9a0a4cfaf11f504be5ef873b1811044653a807911420044001802d007a02c41978cbb197a31c4606830b265a04545f78cbd025a1a9464295cb1582366407c810f968204ec06640f9858e413c64b40b190063ab405840d58196116437588fb151202da058cd070161033e887861c819b1a6431280b50c9e142427285da816f1dcc3bb8601286502c6049975d007a200c194409d993a327c64c8c6d190225ac31f883d0fd20b52041c7150c5d01e63fd88951e923e0caf4921d284e39fc47585eb04de1f32008d0eb005a4ea404e80cd005a0b1c0418627019601e40b18fbf1f8605fc00b81a5027a104c33582a7002221a401e84ff25a6250c123981315e2043c4f1811106aa1b3204ec0790106058c7df86271f8605fc00b81a5029219ac32b4083819a004403c915d016e027419e8f5702a202c40ad8155105a3bec2048083019e41149b48d5b0125033e06780d50e1e532a06ad3bb0e25033e123803d025a29d46ad84cf1bee2dea041c01122ba02dc04e81551df6091c7ab80b1019a00f409681390ca2181435586af0a1201cc0418a75099e2dea04ec0b700f240b43ce8407019e20dc273809d0526452204ec0b7205a101c3ce80cf106e139c2c2915d013a0cbc06a85e321d61c4a067c0b7205a101c1978079019e0a4c4c594ca819f40b419780b7019e1944325817d08e5033e28280f91316033a07cc011016e01bc0a6889121d6219a04ec09d1a4903ce47f802c81ab40b48228175065e453a05bc079002205a405b902c819f587c81640cd802201e401e862522ba033406780d502a205a206ac6250d32402c03780710f3a140c27384e50bb6579c33c86752a360354a07907701f217bc3ae40cf819a18948ae801100f2033c03a80b501e604bc0b4c33d1e023d5a097c62522ba03340678075016a03cc0088869205a1e742828585065e4b1428e81d72bce4d8c9928f1f26d2142c2928533003a03e46b6871528f6091c73a866512624e245798e3b1dbe1ebcb9e40f3816240b43ce85852c95033e03c86250d32033406784370862024a067c2a108121034478833d2b4234942768542819b189434c801100f2208c41393f72c921034066898b01250336037829314f503162e08bd08023004405bc32f010743aca65401180f22184041809d054a0a840b1803d205a639c3cb882f019a102c0628139016e25f4325864d04023bb42db95ef02e614ec0679001010205a4008946f0ead033e03c886131ce1e5c01e80c5205a04e404182a1016e08040b9853b02c61934af780cf0c963bb42db80cd105e02741529045128242543ab81df002317c40dc8010816f43ac35786ab0d3219fc03c8861205a031409c80cd31ce1e5c041809d005a4ea468b80b6818b)) (q (ReplayFast.packedGroup 6 0x1e634c8c6b1c4635e201ec36702e600f400181032add00f634c82250f622aa450f837101ba47640578e232add00960df80e308d605141b88a1913450046008811500590046012814d0212020400880a52f1a2eb4a00891b0006032c373824720f61154087893a804b0534084803d025a020c012808100f200446368c7718ea23fc6388c05005a0e5c0528c792faa09446a3845515ea605c54d8246829b020c079814d0d5e1acc0848025010201e400880a502d20f645d686d91fa905a66368b6b18ee31d463c8be71e6231aa0a6c02526a25d94041411591fe020a084c4f30107020c0ba80252ade0424041803f048e020403c8011007a04b492a93d9184a30bc61686ab2de24d443e88bff044a260c38a872b019646e48a583ea8213020c01f824702ea01e401e80811292042492a93d9185a30c48db8fb723d90426041803f048e05d44a4802500f200f40408c79184246dc6d98b111da9020e0418079007a020409681091f6e04546168bff1c3642247644115814a00b4040807900220b9c6d287d1100e59ba084c025229a0094638807918ea02046368083014a00b416380cb1c3605346354083804a020403c8011007a04540848c7916d631dc63a8c2118e229d4016883f01b65f4c8a697d50106032a084c1150022000c0408079007a04b40b4824702125e3453a80cb184a30a4a7788e70aae2bcc5f08d990e7504260b4811500224cdc0bd81090af2032a0bdc3cf02f6243c01e8079010200b4163801102d21f441fe8003048e58dc5798edf12ba55640bd8af51dee36640969627009e060421d810910be623446480cb00da1a147dc906e830301e4409417b805a05a404080790022599c9e886af1e0d05b60f594c082d3020403c801102d904560408079002204540b4950702db11f4b454169822a29d4a008c29276230c208ac025184229d445040258946009402c811502d2228453a89ce82d3045401284a300b201e401e8081025a029401689632c0e325c6148e1b1bb6449c6428c0d31c22fba08ac11502b7029407941158682009425180591d3a00a40408079002200f4b458455118625acb2b4059807e05d44a68246804b0164052802d11fa0092041c45915410166041802500f202040088003022a056c0ba904511fe10949e88a5900b1056e040815b02d229d49e7416981024f440adc025027229d4b2b8011022a15e40b4815b010600440018e6b14ea49ac75f4169810201e4008803d025a240c64f8cbd327e35ac47d8f95005a1bfc53a981708aa4b7a0adc025002205a208ac011004a056c08a8169a9fe29d4818411580f200945be80110006020c01e8081025a18dc08a8c9f0d8a3054c9f83fd1dd21a140738029019654bc55341158106009401e812d2f861d940128083007a04b4be18a7511d9020e012808100f200446688115000605a43418cb902da16940bd983712022afc6168459010505ee03c8169004a0044668811519a620f49358c890fd201e465c80810d06334c0088003193600f46448e9115823664923806282db01e40b48cb901021a0c012801119a20454669883d0006326c01e812d08c658dc7ca8f4f15ea2fcc6088ef71fa65dfc64487d11d2105a6012815b91fa05d208ac0790a7d009603c8cc51206009437f803f0052032c0408115014a386c01682c7193232dc643814d88b229bc9d041159206009437f803f0052032c2518115005a02041638011000600f40968cc7193210ec65b900f199211647358e4d1542321c5f8952d0d5e5dc46074115807e00a4251808100f2004401e812d14ea605c22a92df198e3264615839504a2303c9359247190e12845f840258102326401280791989009601e812d00220454016817508c6029400180250cda331a012ca7500220294c16883b00225e34065808100f200f40968463014a53e457c898915e2278c5798a1914ea4b7c493907b120660ac230857d1b221b9c4918413004904560a6811482ab24ac64d414f938632120a6c0110875045601e812d08c6249c03c8011017b331c370866c810301e4008803d022a02040528a3b005a091c0a780bd029a3484a7e414f810202940168a3b048e253405e8c73029b02040a4c0a5027323f401640bd810239cc03c803d016b43941934081822a00f404080b5114236f453a904507be273cbb38d6a816b020409c802d14ea0524b9b8149016a00440018115010204e40168a752cae5e340658079039e00f409680bd048e1c6c474853930664c5cb4b97f1107a35bc2f640bd802204e405e802c8293004408a8081027200b403c803d017a603209cc0810022000c08a8079007a04b448988fd18e633246078cc50fbe0cfa05ac081022a01e4008803d007e62240ba40818d32045403c801101025e3453a90e5085e2eb448d8fd51e3e126c7d286250b360b1405a92a1060e1cca040c78f0102541c0408109019604e4b1394ca8273053c008803d016a04e4c1288af0e9242fc2158299063e102209cc14f016a01e401e817330464b2c3a4831e816b189403c803d065e0cf472b86790a4a139405740818c4a01e401e92392112166c3aa8081067a395c29186788103020491c911f05e6422423e82e70c4a1044204914b016a10b208ac69926a20454b9a802d21f25cd4954973500f20454a2580110af2032c016916b02121a64a65988d2a22) (ReplayFast.packedGroup 6 0x50e01480cb0e2e25ac0a1802d0dd642dc3a5414391725e2c01480cb1d7e25ac45c87170d024e8430090b714e614dc3738ef70392247441d904a822b012c1df8a2682230c2c008800912063a345a4845508ba104c53886ff1d2a5f1422741038096014c01e8011001231d465c8c1119a65da464486010616040c08a8143185a630c0888bf315162b041d78e8d03921a3c51e8b492d9a137422d845d263e16ac55c81770b4a1c647624143807a5da46088cb918ea00440048415074e4304b008f1b17e5045651a9631022336d44df81031912304401e8cb918ea012c02998c3077e2fcc6bb83af03921a3c02293128207322401e804b19a65da46088cb918ea5e2c00880091206589408186ff102633140888a371dee58c4a9c985310d22fccc85893e82230c2c0088009215e4664616985317e5040e6088c75025a0e6c00880092c4a012c669830b007a5da465c805f22ea46646168bf31026614a02fc0112c29012e052973d009636f202cc8fd18e632dc6078bf10c6a3caa025c8e50caa00f41df812d004a012a01ec011007e05d4489805f00b22284887803d236e1aac47f8c75180a31ac4868c2107260f541df812d1d7634f476a8a1b02e6351c382934d0a1617da041c5151b89017e008800902ea00fc12386ab00be443c01e8909121a0e4c0888deb07aa04b475d808301be28645798fa90e2a155447e8ff881bf0044004812d241642ac87b95fc80bf017c06f811102ea244cbe9861d27a1037e02f86ab00220444be98115002200240ba8913007e091c355805f02224b342c997d32ac2032c06a8689327e23f426d8cc481ab11745908af31b32244cab0930f2c59017e0ba956f01be035402f8e3d0c3a00440048175122600fc123845d0206050c065814d29960efc196909f122e2db40438c6104364f2c5908af30eca5584c468db5261905360a180cb0022002401f8175048e117402f861d122604b49e588ff16424d4c5798fe3033e62320a1c01100be1aac08ac62723721bd4b20974e81ab05d4ab7817512261d940ba891307360ebc096909f3119017e35581751226004408880d50b2614841cd83af025a623419682dd0982035c9c182cd00be194a06ac175122600fc12380d516c2164c00880092a22040e20d845d0a4223f41858cc5096e5944ad140d581aa037ea61817481ab00fc0088111077e04b41ea800902ea244c12380df279623f43b280d518e5037e008800902220efc0968175122600fc12396150b26268429040d591fa26845f8824b1469020e6de803d1ce6443c0ba891306ce040c38293a9224e17dc285973d1226004400488fd0eca5584b7a8c72809702941b3808300964062041ce9d014a091c1b3804b014a0044b0a836702e61b9cc4688b900220024236808318e231ac602868f0fca089426a80451c26286c50e8889110e36ec79f826104c63c8c7324083814a00b40088009234a599a01ec6ab324100961b3803f004a00f40418c0901aa093404040d586ce00f404180d5212a4f4206ac367007a020c0128c09248e327c01f8c9718da3204014836717d61a3c06a802d1e1e4f3a06ac96b058e0352041c03f0052004483c86250d320204041973501be05cc05680cd1ffe062c3248713015e16cc3ad86ef0f3a4d7206fd7350e1100f60128367007a037c07e8c0682130a2c72d40fd8d3236f46cd901307a6040c1f480ae81bf037c2cd80df0d3203f4b9a983882071a64312864d258a3a640b940fd81be00fc01480cb005a2284ab790f9005a1bac016800300220024a7f981502062bac3ee898901f9040e0088009302a2b9c5758ef713123a4407ed1a5327d037e34c80a502cd00f6012803f1902325c604803d014a3edc6ed97ab040a00b201ec03f192e32740148367002200240018c9f0fba180401e8c6d12d602d40169205107e190205ac011090d00f6604803f07b242244858beb27a2605c51f8455184a0e6401e8c9d193e326441e803f192e18043ee8003164e00a40658d4b045a08ac07e836f01be038c05a8bd310fe15d455689d081fb327450b8aad000e5c6a05ac22b045a1f7406f80e317a62dfc78a857709f6138c553403d807e0b1c0168a3f279d009601f8367049e009438a803d016a422407e82c717d600b41d080a5302e11540ea40b5807a009438a803f016a03f634c8d6d27da03742858225049e272471d8426816b093c1b38011001231b41638457073600b405281d4807b009438a824f007e0d9c0088009327637ec04186c5192e31b4163896b211a02d40164025849e00fc1b38011001200f401280810106325c6368c9f12d642348ff80b588263d7a041c6993072020601f80111bf6223c07e90c51282189434c911f05e20bac6ee913f2016370a012c03d102e08941278011001200a4065803f06ce128c84a908920f200b45f58c81240a325c46383a1008a009404088b9111e4ffc4a097bb08aa171457d8a1b1b76351c1318261056e0c4417187b08103325c98c8c9f21ba1164544403d849e00fc1b38011007a00b405280030102605c101845528fe5e24844908b2045020612780a5028501e61b38cbb247e094201ec03d007e43e201ec01100124f2c04085c3007a1f9403c40818d32093c1b38081307202d447f8be7224e3082040c011001200a40658f8908b2285a01ec011001204341d085c30079))) (q (q (ReplayFast.packedGroup 6 0x2409087970b3a5b3c47a812d1f525bfc5798af714323cfc7f2815b0dce3b9c996814e82b7163c31389df0a79048601e80291d3a091c03080110af25e34a7f80032b264cb457a8e3d1dee184ca88407980f23c3c0908011023e195401e956b265a0aa2090c0790f2e047c32a832d122e3d2a03cc079023f427c08f407980c201e433f8685259a2f9c5fa8bdf027e64fc0908bf0828f1cecbe78a6f18ee059c63c40798caa01e406e8147283a175a0a3c0790196018431d8655007a0044004812d01ce2f9c5fa813f16ee39c4ab5812117bd050e20d883f0dd6162c48c413f828e39fa090c8b912d620f40018faf0177059c55f4079aad619542eb80cb00c22c7453b8a1f14de2ab40088009120604b480c90ab1cfa0dbc37f8c7708aa096c63c80030ed631ca030c03d002200245978c7102b604340308c0d075e050c09f8cbd00f2325c0bd83bf025a48fc97f80e7142e287450c8a1f13c2267c4e98a35134200b40cf8029019602ec73781771a6e32ec001819127c64cb441d8c850d4a0c14022868923c2131c3d1821d0442048425384af2e0e25d20cfc14302f60efc096803d027e32f4008800918e20184606815b021a01e464b92ff143228d44d0802d15e648fc1238e9d207256ec9ab907a80f305ec09f814302b604340d288a1033e00440a183bf025a00f409f8cbd02b631c40308c0d075e32e47878078834b00440048143077e04b401e8061181a31c409f8cbd02b60ebc0d28cb900f2423420d8f0f005906960a1815b021a067e8828625077e0636066834d031704ec47a413f807a04fa0a3c0a5005a0efc34f4143807a050c09f8cbc828700f465b8143048e051c64b8011001231c422e8e9d02b6018460683af165e22e41859289031665642ec8fa129f22e2c4ce818d146a2b040b78bc717b63d842fe8b61190906360a3803d02863a741238011001231c422e8c97031624d4163802d20f601846068cb71e9e32ec45c94f90e2a0d3c434815b021a286482b92fe8317018401e928918e2303400880090286091c1858cb7028e325c22e8e9d02b60ebc0868af315f236d450c898912024bfc25b8c2908262ec474a81fd04ba086c6c38c61066e57ba0a3c011001200f46388143048e117474e815b00c230341d78b2f196e051c65c87d908ca062c65e90e306165e0c5798af515f23b7c77b89890f0e621446884bb02de2f6c2e481bd1339062e77e804a828f00f4b2b803d196e00440048c710286091c22e8061181a056c0868e7f220a32f43528147060a3d3c10d8cbb0d32189406693410ddd051e0308958828736f40ad803d18e2018460683af021a004464b81471cfe2d8465e86a5190a01140a1821b1d9e27c468f92ff196e24042eb8c288287051c73f803d197a01845b086a502b6325c0c6818b0a1638cc0018cbb190a050c014810d0022002465b9657107a048c3d1812c831b0374073812d071e0e341d180d1115218ca0c5c03d192e056c5b08c850d1231c40308c0d075e0434008865f14e629dc6dd89c5143e4c047cb92ff03fa030cab69656828f00f465b89011852051cb334187865a2db41fd92da828f018405286170175050e030815b021a00f463880111b7a242c4868c970fa219fc3578c85028e02943fd802d1972088cc9988510286086c091cd8716be048a0a3c90d0d5e00f46de8c97121600440ad8061021a32f40a38177196e32ec00189011852175c97f8a1702cf001cb5a41479026018601e80612e6a599a030c03d00c204fe052966680c300f4030815b027e0f1c0a390f9005a4fa4485890d196e19fcb2b8c971972321428a87d10052032c0088009124e32f45978f0f27c619c465d8203045e20ec2e28aa1154e2ab44e98d652082197c2bb83f2828f01840088009048e00f4638845d1d3a53e45798edf21c604fc9f48448827f018401e8c9702b60434008923f25fe2864579813f048e3a74a7c413f82b60434008803d192e4bfc50e89d3025a018409f80bb005904fe47f80f918525f4c64240bb807a04fc05a4061807a325c0ad810d18e22cbc00880091006018401480cb013232ec48485012ad619fc096923f25fe30a4c9980e7142e287420a89a50e5227844e983ef07e249ac1478147190a47842344061807a018401688ff2ad630a2030c03d192e091c008800918e2117474e880302b604340528cbd00c25e34add80cb15e6286497f83c731e619fc8f78dc501ba142c6814061814a00f464b824700220024638845d1d3a200c0ad810d0f2e059c19c854709324bfc05d8a1915e62c841a79173019621a403087150f92149c11b815704ce06e436f818703bd059e9be8797014a00f464b82471d3a200c0ad810d18e2004400480510926062c09692ff128a28640658af31fd20d3c0b388f48317200c1e392a482cf1e5c052801110d201841bd905e82b700f45f7818b2eba00f40b3815b1971062e0b3803d17de05ec7f198c7069506068ba887321625e0a0bdc03d2cad05dea7b85fa82cf00b401e90f882b700f45f79247014a1eac01e93f12cad050e01e9657007a050c3418c11191230b45f9814d02b6334a0a6c7a51989050e0088009028630246128c8117d6231c20a815b193e25acc3a830b250643043738a37130a24720a1c143029a059cc9f815b17c1059e01480cb039207fc340896318bd053664680a50e95) (ReplayFast.packedGroup 6 0x1e6052804b805a4ea400fc01f00f2012c1a580d28097007c01e91c5248e014a00fc04b07a636f400f40599abe053a00fc04b1bb6026c02c807901020044123804b01d2561457b8f3f15ea3bdc5798edf1b320444030803d00064c9c2bc80cb013a32245f48c8d190e3204ab08a0d2342112c342801e813b0b0404e930f157103a6030803d058e41f406fd78d0059020604d804b0222016403c8061007a00a40658ddb02d2020401682c70dd611645448abf20aa07243bb868501b71a3c640408180b2012c6ed800300f200f40888029019605a404d808107a60184c0b83a31d5a24342e287d10cfe4f8c41d80b90c76007c644832319a502e60018061007a320464c8c9d193e0d6c9228e90803f0044004863b1d2e068c28a8be91646322c64381c9096a001c9708ab3156a2ab479f801f157e454c256409b8096044402c807900c200f46ed8ead000622845b788c50fa205a426f896b193e1b1496340818096016403c803d01023a746ed80b511410206088805900f2026c01680a5016a020204dc91327a20044004806100f204b402c804b022210ec01e809b1bb6036a04dc91306f2623202ec0290195012e088807900c2037c016805d0096026c01480b901d204540aa8c74822b00f403080790222037c016805d009602e4096809b0052032c37582c702420092074c9631da902e603c811100ba012c06f802d013600a401e80b91bd1026e03c81111c7601e402c811101be00b402e804b007a59ba02ec0df005a016403c80610022002400188a1022a091c091805d0d3236f46f48393025a3aec709809b2c2a08948d28bde80bb048c01e80df022a01e4008802d00b2044407483bf065a017498e8a630aa9048e08a82470222016403c803d0022040c6699617296104560888079007a045408186830299045606f802d00c200a406586eb00f204444508123077e045463c993f191a07243478dfd1cba327a08ac0df005a0184375811100f2016401e8133022a05a46408c0925062faa099c0df005a018437588a10222195431d819f216e04be3428be8824700b4030802901961bac450803d0022002409680250caa18ec1a190b70845037e088805900f2048c09680df016a1954012810281bf0044091812d20320164bc680cb022201e4052978b0006018401e82471d3a3aeca7d871b1c26026cc6980df0faa08940b98a8717be301c373941e8247044403c80a510264c72088c05900f201840088009024631d46628bf302225894be98c110a7e33440018cd312d6551cc1a411180f2048c5f997d300f23314b9e8079182201646688c7500c200f405284df0006334c088983682475d3409141119dba0442091d7d300f201640309019024630146078c131c3630545be896b026620f4030896b00b2000c09680110012115c03c8903000e19b409792e10dfe459c55780b50a16286435c8d8882670164001807900220ddc00441239c36001c096807900b2000c09781231dd21f7ca88412f80b201e4008800915422aa45568a1f2e425c94b8b96de8247244c0528003039e3ba2036cb7118e5016602c86af1bd201e402c8df72fa601b47878061007a004401682c701d200a40658e1b0dd6228421191ff0243048453e857c824304b40308011001228646cc8f47025e1cec7c48be681d300f41638e9d01bd01b6312806d00b25f4c03c963e80db37dc02c86af00da02b6b7f8fc10a4a1b4c6c4406d80b21abc312875b0c3600f481686ef0c9e3c3c07480ad24c601b46cd40e980224e0491b40599e1e016206ac873030a2bcc57b855b1e7e0352040c0110012091c03c8061007a04b475d89c329f22bcc57a8af715f2286477b8f3f13123f947a388730fba020444980d581d22faa040c061007a0044004863b0e4a1c9c5b59491164e2fac877812080b337dc03c803d002205ec02c8e9d1142376c04083bf2c7e061c099818880b305ec6fb80790022016406a81a501020efcb1f8187024607a40c441a581aa00b4030802901961bac01e82c700f20044004814d034a37a40968343084642dc012414d80c231d46088c8919a605345f941a58cfe0184375819f18da32048928c9f250630220cfc0610dd600f41638079031a32345f48c6b180e64c405b918b0221063603086eb216e317c63c81c9327d03560168029007a01e41e980b912190166016803d02f60b1c00880091bee01e4030824700b20f4c4868ddb0b264f4433f81852ac2035457b80cb1e7e3504c728ab882f701e46de8d9b07a6012c4094059805a00f416380791bee037c35d80590059037e12380111d764064c2d80de81a7035c35983d531b600f48e28011040e157c90b83612706194a064c1c7019101be03780d31c59059e08e8ac3016d04fe33a86d30cf1047671e8613141a1804468950f107a633203cc079023e441431286991b7a37a40c64079823a029403c8061007a0044004890318da327cab58c09027e1bfc0bb8003023e4cb430b8beb03b604b4564845729e5053e40e8485103504fe03c811d2ad6302409f811f17d504fe6368061014a327c008800906166114bc680ca82430e740e4896b2ffa394478b411d80f200b49e58d9b10061f4408e932d1dfe228401683312a2101661238011001200f402c411d805a1fec84b811c80f304fc03c8029048e00f474e86270022047c030863b0caa)) (q (ReplayFast.packedGroup 6 0x2fc7728bf115e62bc457c80ed01d636644f0898907de00ac0f28fd3190e1a0411888730ab5016602f801f00b230aa02fc00b025a007cb50801f00663f4c611800f00bd016600f800f184a002c09680110012115c01980611206016437f802924963f4c611805faeba02e461640598016007c0078c2500f230c401980610aa23f4c61194712eba30b2019c00f003e0044005812d00f2018401e800900b2091c74e8ebb013a4f3c476934b1ad618ec714839b061600cc8cf8af515f2167c5898c2b1dee26243f58b3d02de105c5c98f631a45016600f934b00b201e400f800f00220024005803d00522b14065806112d6017c58983dd18562ffc47e802d1aba000c6fa86e700cd017e03c801f001e0044004800b007a00a4562806112d604b420a805f167a23b202fc059002200240148079003e003c005803d158a018451c88ff1e7e00b46ae932d279e37d431d86e71dce3afa02cc09100f2007c008800b007a1eac02c802d11fe484a02cc059001604b43d58011001200a403c801f001e00f456280b51ebe104c9a5908d11d901660058011001200a403c801f001e00f4562957f00c1003e00f934b001e002c02c87ab01fa0044004800b025a016400786550f560094123803d1d3a115c3128699003e01e403098310a72017c6e584150ff238844f08d6b00464384b4e8a0515e63e6c50c85130a1e02aa02cc01f012e30b4be5801f1856003c6118079186200f44e7800b025a0044004845700c260c45ff830b11fa00b40358b3d1cce05bc209978d01963d7c0088009003e01e46188b1300c2000c617982d00b24a4a035c00b025a01e403080110012240c51a8a371462286477b89ed252601ac0404097803e031c04b88ec818f003c03c824f0206538c005812d072a0044004841508ae003c03c8061120625ac8578a35146228644f6890100d6079c040c6ff29ee000a007c01f2f961a8c484800f04ee00a4005812d00f2007c00880091002532c9a584571b7a05741ef911f0546229c5048f5f1282393c9fb9576801f002c03c801f048e37540078801275209a45b9400f803e002c1238dd50c4a01e46f383df1ad603dc134400b8016003c04082ff05ea0a544a3408181020242007c0c70102003c048c01f2c61003e00f8093001601e418b800f009e024401e8e9d048e1a6400f80610022002406a80e10006032c38d8345023a2af44f6844d2ec9038631286990f2e34e4885853326820e1433c40d5803e4552063c079003e591a04bc01f2f95020600f94cb00165cd448986250d3202040058079003e018401e80110012091c74e8b73269623b40bc8873030224cc6158af905365f62040c91300165cd434c8079003e00f400880290196427c7bb815d1bea1c544da86e70102025cbb389ce812f01e4001801f0022002401e88ed00ce025c4808c73082a49d204bc0b11465019e6108c2b185e60b406398348017007c00593e9012e019c61180b980c2007c03c8c310c023094340803d07ba273c61085370392491c5f0406780f2007c030806722d655fc040c079003e2dca033c09700164fa403c801f00c200f400880091206019c6b58c79327e5c446468c9f0d8a036c04086ff0052032c0c68b728103117485940678016491c04b800b27d2007c03080db0102019c9e78ebf0c0214dc480806c80cf002c1e3890b0fa22434014800f27d201e4030803d0e2a18ec847806727b602e2040c0970016003c9f48079003e018400882470102038406586fd0c4e03a47c080d481d30044004806117d231ac64096232ef903860088009048e01e4030871b01aa2fa44f78c6a812f002c007801f185a002c770800f803e04d2005d09f003e4d2c04e809700c2007c0748be10d0a072403c8c3117fe002c61687df007a273c589863b241e00440048029019612d46158111146a28e46da8d991dbe3cfc6cb872d166a19748a9851901c22ebc5c1800e82230c2c030803d002200247468b4908aa104c20d802d1ebe605a074c061012e18ec00f800b022203a4476411180f2018401e80110012091c74e910321621fe2074c097003e483c00580790052032c68094e300c225ac0088009082a18ec00f81c90d0a034c4d28977096a28d451c8db51b3223fc79f96311b2e2cd40e791530a3219740708bd717062e2204bc01f279d002e99680110012025c123803d1d3a01e400f8061299638f4489809d1ad64f3c31d88ed02f2002c9a58ebf233e0c2c49a88790c021a045898c2b15ea2bdc77b8f3f11a605c488b884b1a55027600f94cb12264f3c0088009048e00f474e8079003e018431d88ed02f22dcc9a5919f126a52bc5f04097a65a427c04b87d100f2007c01e8011013a23bc47981630f7a05dc07482172c5e3c7c0fd82c32791027604b803d0022129403080db0fa201e400f803d002203a410b86e7279e18ec04e40db8136036c5f540e980f2000c00880090052032c00f803d005a08a481a409b8d0204ba04bc01f0c2233c403c8011012e242433f809b161a22a41d193951bea1b9c04ed34b00f2000c00f8061007a0274074816729c503a603c806112d6538a069c96b218102765ff8c2317c230c46ac8152813701e400180290196007c030803d005a40d445082c70dd6059a040c03d1d3a091c00f8011005a0024030955d27d21a6447f8c21185a308c612845d1ba1) (q (ReplayFast.packedGroup 6 0x5e3484a9089121a032c06d88ed204600fc123907b00961dec0dd804508aa016404682452c8a5f341c740458066003c2a0800b2112036c300909507262434bc680cb048e012c3bd8003008a1b9c811836709460044004893915e22bd44f08ef71d2220ecc1689250756104c1f885cd10c9016626984d68097000c0078a8d150e3bdc4f68e9111ce60b41d59124808b150406d86010ee62f34543982d13da0eac4738bea807f00fc005403b812600ec355800f0a8238f400590950006001cb2b9787008a20ec0cd40459772003a01fca8309061a1c4a087c10af500ee476800f0a82002c01f94cb212a00ec480800f0a82000cbb08c2f0176054201fc00b007e049c663403f801e150471e881700064ea459980331932003c005802d02ea5e348448d9f196e032c5f8812d0c020c040228a731b321f2c77b8e2f1516088415c8e9b1a5900ce00f800f0a82002c00880090caa1a643128d8d0c3a4ea401690952e6a42246cf890d000638f40968393007e091c236804b1b9624cc5568af3000e595c5b988ed2f0e294c9708601006643f2025c00b0d32007c01f8247001e15046c6861d2cae2554b23403f8cb61a1a019c68f0c4a1a6400780450f29007ec8c80330ec6003c2a0800b1206007c01f86ff2112036c02580a5212a605c17b800308aa04b496f9631004a1f7431d8ed6809700b4acf801f00661d8c481803f0dfe002c844802d0096017c02c812d1f6e003c2a088ff22d9017e019895f2af1012e0658033005a1bac00f8763058e003c0058903007e1bfc844804b00b2567cabc90b7279901660058a8325ca3652025c903007e1bfc00f800f0a8204b4015801f025a032c019802d0dd61d8c163800b2112003c2a080631b3223fc5459861249a3b24abc8fb717fd00fe00f8033001e0044004803f025a11b4025802d11fe252c6128dd11859012e0088009007e04b4236801f019600cc38d8763001e150400580a5212a422496f800301b618044aa8b4f1b8e2bccc6f87dd1b3232743a0883d019d00fe06580330e36249c00f800f0a82002ca6580a5212a2a0c3e8803f12aa0a7a01fc00b29962a0c3e8800f0a8200cc3b18927014a007c84a94ef01961c6cb1b8af31dbe240475040338066007e34c800b003e367c34c800f0a8202bc0b98649019900ce065800f001600ccb2b803f048e13cc61292550e565bc43e88254807b32e400785410016128c33187dd00ee3032019c0cb001e15040058011001200cc01f824709e6309461692550e5647543558be1025a4d44344846d2fa2382a019c00b18524254079402380160f0c1c581a71e5d003e00780230066002c1b594cb0016091c0088009212a09b2019c6af0016388c9e786af0016388c7da88ed0d5e002c6cf812d1c364224711932d121a0e4c83c96310006189448487d11dd208945548a1f06e203746c485250a9e402c3278a2d01661cca011c00f1902002c6c78ebe801f002c0078023190a05d49ec8d7880474cb4357800b121a0f3c011803f2cad008e0058e1b0d5e24341e18011079e04b41ed83d907260024123802302ea58ec4a494c280470044004824708da002c65e8cb9181a599c12890951975003e005800f00461abc6cf40238016003c3b1956121122a0c13a8ebe801f003c00fd0890015003e09687630caa002c00880091206007c35780232f1a4254711890d265a0e4c019845508da003a019c0cb025a492c9048d0080471abcb19800a803f04b400f8011001218ec4818c0701362fa407383a10046032c58e97d114de1bfc0198459005900ce00585e51d7d008e008800900525e34123802d129602fa00fc011001218ec3b1800b1f6e0f647e8809b17d2039c00f8c230046032c014978d048e541c23689f51269008e0058fb707b23f44646801100122c746cc8af30046091c4aa8e288047002c1ec8fd11a0e242c64388fd147e00b200fc0e700163edc3b1801100120e6400f873b019600a4bc682472a0e02fa00fc3990caa002c0088009120629dc47f8a1f005a3fc43c290951a0e1154007d8170dfd002e0198023001649ac635400b801e008c636806100be2f9c342800b025a039c01e8b6b00f2004400f8e9d11425e340658b1d1cde29cc69b8d47320e21a40258c752f0239c2025c0230016017c096800f18da2f9c0308685007a2dac01980790022002404c814718e5007e03c802318f201842a0800f18da017c5f38685001604b4073801f007a2dac61080110012240c7a186ff0052032c0258b1d14e636647378ef7151634dc05b99070dce21a448e883b1d221fa4639402380be008a015c0251935008e011806100f2007c00780110012002c01e890300561bfc0148ac512d6032c02c8415025a115c0198beb2006072451c870d1e7e49ac06d8c812d5218fa011c00b025a01641ca8011001210540338a110046366450c806108ae00cc31d8ff106da01ac02f8bf300c608ac4068a4b176d01ae019975d120600ac37f80330132200c0088009001604b422b805900ce286401480cb1fe2018431d8079003e003c01e8ac512d62fd40a183290059019e481802b0dfe00440308059001200a403c801f001e002c01e8ac512d604b422b8a3522ca340402fd247006500ae02c8901001604b403080792b1a01641ca80110012105422b8033049e003c01e8c99199252445998f7b1c52) (ReplayFast.packedGroup 6 0x25ea099c47f1ca504be3ce81d6825b201415d41278f3250ea091c335141d048634b8760823f0f2cb6b411d8b4e00f208ac52f00cd0446387902a82070cec30440fda836016207cd0110079000e001912a81ef000c2b040f3800615aa076c0032af903ae00187ee81d3000c7c240e78006228a070c00303e5037e00195ec81b7000ca1440d580062dd2067c0032261033600181d0818f000cc7f40bf80061a4205ec0030e9d02e6001873c816f000ca4b40b58006065a059c0032a6d02be00195b88157000c1f040a9800633d2052c0031769027600182728137000c813409980062e3204bc00307c5024e0018c168123000c65f408180062d0a03cc00318f501de0018cdc80d7000c62640678006338a030c003191d017e00186bc80b3000c650404b80062fe2022c00319a900fe001880e807b000c665403b80062052016c003102100ae0018cf280531e5c790402580062e340268cf48047058c0438b0112f9007e00193e5189a59b463d401180065212007c4551aa2569c41d943d11f202f2005c0030c4a193c1af836309d607bc10896d101fe0f8a004c5890007240c005801f0056008c00180090dfe341c2704009807a04b40058003212a00b400f80110046047c01d802500564f640078009124e11b4a83893515e63664022803f007a04b4015800b0006425400f93d9124e541c0128011001211b449a8af71e7e2bcc6cc802d0052032c00786eb0e763b9cc9f403f807a04b4015800b0006425400f93d9124e541c0128011001211b449a8af71e7e00b401480cb0046047c01d800f0a82325c64f80db245500f6001801f0046047c01d8797122e0cb4c7340038046007cab5801f0046047c01d800f0a8200f406d802b000600a406580251c7a00fc01694ff0dd61104a88403f803e002c9ec8240807b002c00f93d9197600ec64b8023023e2fbc0158cbd000632dc01f812d1a0e00f201fc00f0d1200943b598731d8d00f600f8023023e00ec2eb4029803e0094015800b27b200a4bc682472a0e00b401e8cbd007e000c4988af51dee23f402f403f8052003c123803b0016007c9ec803d192e0044011811f17de1a24015978d005a541c012803f2d32082a01ec03d0056350201ec627003e00f4196803f00b223d201ec03d001e180400f80110046047c01d854101b600ac005978d27b200a4a838247004a0024096903915ea2bdc77b8f3f0ee61b9c025805f80165e34016802b003e4f640149507001e150412380230af20c6c9104059804600ac005801f079e15e445f404b8c4e007c0088023023e1e5c47a96cf02b65bfa01fc01f24ee008a01ed78d0271008e007800b003e4f640118cb90056334c3008011001233143f4803f005a4254844803d00b2000c6688247025a20f43a0403f804658b201dc00b1b1e007a012c00b003e363c38a80230016007c9ec86830d0e002c00f93d9058e037c83d40238056003c2a087ab0046093c409800b1b4a007a011c00b003e008c01291251c4500960118025048e00acc9f800b003e4f64007803b01965e34368802d31ca2fba01dc023004a091c015993f0016007c9ec800f2112388c5f7867f12aa637a012c00f005664fc3d5800b003e4f641e7802901964224711803d1b7a2fbc892802d058e257c37590b6804704343d5800b003e4f641e7800f0a8200ec01f8da5004a36f40968c0901520cb4241827123be008a01fc03b021a1eac015800b003e0f3c0078541048e012c9e88de71026002c00f87ab00760434123804b27a200ac9ec9507007e599caaf810d0f5600ac007854102e61b9c4de9510809700ac005801f27b20f3c00785410022002484a8da509a201646de87d105fa04b464f8c9708da18044aa8400807f002c00f93d9079e00fcbc68dbd20f500fe38a800b003e4f641e78011005a0b1c6f38555219100ee086800b003e4f641e7800f0022002432a86890a2a00fc123803b08aa11b4096832d14e20e2c10d80dd0cbe36645798059005a0b1c015800b003e4f64a838247001e342c65e804b0fae214202cc00b003e4f6413a8da4809700acc0d802c807f003c344800b003e4f6432a87ab007a00b41638d8314de00a406589e305ae002c00f93d90f56599c01ec01f001628fc6d2403b801e1a2432a87ab0056002c00f93d9007632f401e803f2aca342c06582c701bd00fe493802b0016007c9ec800f2a0e0c94bc6848f019500ee493802b0016007c9ec800f0c764d946e88d992a0e0c9457995248057002c00f83cf1cfe0294b9e800b003e363c05293d10056002c00f8e230cfe36943e893d9014a00b46c782c7079e39fc007854111c6376c01d812d030e0cdc10d88508077003c005801f1b1e4f64052854111c6376c0088367032500ae005801f079e39fc007854111c6376c6d28d8f27b23654096802b02922fc41c08c0e8057002c0078541003e238c6c793d91b4a376c6ca812d079e39fc0154033838a11c200fc01f007600cc014978d005a00fc8879568807f002c019978d005a00a401d9089001e1504a4e96f10d561f9cba74033801642240198007279e532c9d480a5212a05d45b980032f0e595c01f85d114de5ee40cd404581f22fba01fc03b0066007cb2b800b0786240c4aa803f0dfd00ee00f800b1a0e2394b23803b07263794b2b803b0726003c2a08e3d0066007c00586010126))))) (q (q (q (ReplayFast.packedGroup 6 0x65c04340038c4a007c0308079065a0e4c05780d901ae012c02883af0126040478f8003086a45bc80e835d002a08148fe8115811a057a080c4452e25000e03c86ff0e42117400f80af01ae012c1d7809301b20cb41c9810106ba0054b898205041a01dc05e807502161a54048871b025e04541c4958714a2049c001866c822b086c08a80a4825f0cb4a0e838d008a086c08ac7d71305040603c801f015e035c02583af0126189437f832d072643ccc2881150c961a54048871b0172021c080941d071a011410d87d7130640b403b410181261bfc1968101028e0e24a0b821b014a00743eb8983025e01da0a3c3872aea127205cc2350172019208ac32d0c8e14140858e4b046a02e61c6827b03660bac24e40af8c4a0cb41c9956d06be0b3421a90f3088e3c7c08b864d0ca2012c28283af01260d9472580ff29a6058406040438dfe00f403c801f065a0e4c32a80250e56010433f80a9019e1c1c4bc82dd01ae00d40b2865316da024c04f872121e646548b985bf15562bd478680671dee02bc11d983480831954196804123de115422e8721086a00d46ff92e306be0d745e0817d013e2984a0e80150005009637f8655007a01e41c9819b02ea009406c80d700960ebc04980431556019c05c872103a611742b7989f00ee00540bc90f28173066cc43404381ae05d40cd805f017246540e980cb2d3629ec04a402582ea066c00f832d07260d641af401f8726007c06b81d128c2051c44591f3045200941238f1f0ca2465405f824100f201ac02c87210086115c08a86ff046247bca3b80ca822b0904021801f03a251840a3806100b2222c8f9809100f202fc06b82471e3e194427c8025046e4f4c32e811501aa29cc6cc8ef71c5e2a2c6bf8245008902fe9e980be8087007c0e8888b01ae091c78f8651045e43cc28296ff01ba0e4c1b0820d018204f4209946123e6009411b8229028e01ac048805900c21c8407b836904621bfc02e93d3022a03541f88043145108be00f81d101ae08ba123c44505910916030860100ba49343bd86e70962194441d80bd232a1b52021c6010de63cfc926877b0dce06ec328813109f2010a120ccfd001108de0748b6b073e63a2118c393003e08a40e8888b23e6518406b800919fa01ac0748e0515e22784390822b045f0b2448a422b882643cc7d6870f027a194428296ff06c208340604229886a4b020e8c1d119f201e20e1c175033647ccb5680b927c616fcb4a41a183424c2a08cc1c31755011e023802b120a2b3c55688f91992331c662811910764a74a7f404780ba159c31596691e4a026c015890515aa38bc56b899f00023cfc77b804711f24292112c09100f2019c03b80bd008a012c030886b1d222afc5638aad1e7e052c820422380f2019c03b804508ae21ac6a540558fba015210bc19b02ea1c5410b42218a06185210fcdcf0433066c0ba952b1bbe085e48e892105a206940d18d532e2908569f580b4841763ec33a4205adfe4f5c043420391e21e7c3ce8b668403533c479962083ff23cc9eb816283f3032c0d281b11e99072e4aa8f3680ff1c9c392892f11a20ae48d5807f039507de34b918728ba14b479d804f0aca16e42f0861e83eb2bc4003954c83e7006c3cc85330c6213da0c4c1890f1907c615f83152a9507563bd86c307e1067e36491770eed063e0ea818e831b067c0c641938ade06920c6c19300e905b64888eb502d90236046816d028506060c68181003907ae48f891d032634d20f3c1b102c1074e0d295b5019505fe7d18f712c6a068a079cfa30b624654aec81a32d1215640bf8f68817b074c07980bc83cb074ca3480a10e2e00ac8528cc7198a2fc4bfb88431082146c13f415d91f205720f0c9232c1a084478f41d798f209f463b41d5874622a417f828283a701dc033883d0079063e17f91eb128e4d0ca9e801c81171a344b48601323a022c437803882931ba40ea40c9908621040e3818f170e119a02bc68d12d21fcc4828ad71e7e004c0e081490dce1804c8e805d218e2b644c48acd1afa2b5477b892728d214445e18bb308de0b9445d40478c021a344b38ec11192234418180570a26074c38e84a7131e075c06481c90b52011a0ebc77d0b5607563768baa80af18044b388d106060ae4760868d0a9215142d4928f00261df438e87190dda015a0e9c6010ef6431c06441d199ee01ac1cd8092839f1e6c12189e883970c34189417182e222b20dfc6250e1501564aa8054825704ac94e414b92d6052a0dbc67b04b103f604c80fc815b1a5c056407380e646420a3c147009906b635f875c80331afc00c40178d7e005a0afc6bf02bd06a635f859482c31afc0b041a78d7e1d5a065c6e30195069636e80ca83471b7c065415782ae032a0cfc7030195066e37e80ca832f160c06541938e02032a0c6c74d0195062639c80ca830f1cdc06541858df2032a0c0c749019505ee2c780ca82f3161c06541778c5a032a0bac627019505ce3cc801b0a664db20b8c79b1ee90156435805482df22e45b1412b82564faa0a5c68f029505a64ab8f3c823b047473840fd81fa609a0b3c09b249d02de05b91be82bb02fc93a40ad840e02b20adc9691fb1055605a8d1482a70e8c9c841518d5238420a6c3b50a3d00e64b2803881a303441e241498fe628020a3c6b703a5050e22883ac8273001c6d6413580e6) (ReplayFast.packedGroup 6 0x115c040804b23ee1a54354805900c23a0450b8007151e2784556881f0a1a04241f8402380e21bfc9e98067017a01dc01e806b00f2000c048806f0dce3c7c094844500d2043406b8247012603ac18580230a82081c358807d0c9e07f427c87a9153a38744fd8989157e09947338f610d8201242fc857e8047019c049830b01d60174035806100763a3c5608ac71dbe3cfca96924d008a0164b67869b02e6008a034c06f1e3e111415981290dce024403886ff27a6019c02e806b00f2000c025960300b201a434b80ad1682020c005802b013a1c5404a409dae9619da005c6970016367204ac06b00f21c8422b8067039202040228223045a02c450b8a33151239f425c877901c610645c9408384ee46cca54911f28b25bf2034c04b00de3c7c15981290dce024403886ff27a6019c03b805d017a00f403580790102018406a82250c02507c04a898715122a34438886f0616278c049821100d21c8422b8f590afa106438e86f7175613f42d64069865e062c034406f80e21bfc9e980bd00ee01e400198bb0106035c0378207015e01cc03a406f80ba01bc02c80e901224f4c033803d00d6020403080d50c025f9402280bb10d221c4437809d082610d487987210b2e115c09c814502822e2c5d58bc71dba234a04ec06f01ae4f4c491809d11de23cc0b1888b00fa006c0f4803b214d027632880d10b7e41642728075013a4dfa05dc0bb1d21020e03886ff27a662ec048806700ba01ac03c804b0392020c02c80e901321cecb778a772f9e18044e2872100c2296c21a832f018601cc1af836300ea025c10685070411020e04880790096072403886ff27a6019c02e806b0006020c4908413086a43cc25c8721022228cc51c80610136278479f860103aa3d62068cb190276194204ace91157e2b1c5568f3f02964b82041c62500e21bfc9e998bb00ba01ac03c845508ae1c8421a832f012a102447a82c500ea04449c780d502760892038c0bd00ee01ac03c846300e208ec3364071955601ac03c809127aa1b9c0cd93170e36043a005c13b001501be3129462803f0e2c9a2970f036a251a001c003003e01c2029c70f00be01bc085403580a6017c326401f806a1c3c041801f065a0e4c16e80d702ca036c07d820d0ca2141407a80c12fe604c413580d081b7000c00483b111f2303a057c5072135020e001808323e623e47fb8c728107000c04183b319fd020e01f800280e333fc1d9803f91f22fc201ac003003e0cb41c990f302ca0d7c1ae80d900ea08442a54003803e0cb41c98079000603dc012804b075e024c08080830726007c03c800301ee009402583af012603ec080832d00e205449f580352ada02bc9e988f51fbe04ec01f82ed24c102be001804181ee2aac06d403581ee1c1c21a9851241a1942012c70705ba059435681e3021643ca001c01f065a0e4c02080dd00060b740b282cd004a028c1c640258006035c00f816505ba0b3478f811700b2111c8798035021a010406e832d06ce0e4c1a0824f026e03ec10683b70ca2288428289b3014e0304077819102c20174012400380f2007c196839300960ebc04981010006020e879807501b20d7a001c393003e01e402583af012603ec0808f1f065a020c1af80530ca2193421a85bf0e42000c02e929d015e017a041c083003e01e402583af0126040448a4083810610d4390985100e20e4c00f807900960ebc04980fb00820374a0e81011e3e044c196883b1eda16d44c580b903a5033622e866c817301dc022806710d600ac038804b01ba02041c5838d05c2086c01f811102a20164074809101ca033425a8aa1155a053a01fc051007e0a12041c01f00f2012c1d780930202406a021c32d01f623d2001c079075e024c01e86ff08ba010c02c80030171010e37f8061003e01e402080dd075e024ca0e80450226020c012404180f2007c021804101260ebc02582dd01ae059435882cd21e63c7cb7240a59242354c21a81d280830e4c00f80790086008437f81011e3e04dc19680fb00a603640a88075022201640378099010e01040cb988703a500860808f1f065a4f4c096802b01f6014c06c807502220cb40808f1f01f6014c061812d008a4f4c033805d026e012c127854100b201bc2fa809101d2026458e81c914e629dc6cc8ef7138a2a2c0e29153010e046c816802100ee21aca35405386be194428390f28087007c196839300c2010c9e980d500ce014c04981011e3e03ec47a80a501ae51844bc83530ca2016404880a9008a13e4ad740a5803e010c029809302023c7c9e980d500ba01e4196839300a202940c780af007e0364bcf8075010e042c81686950449029600f805301264f4c06a806100b2033c093821b162a0292093c393003e01bc028832d01f623d40808f1f27a60e341c4940d036650649a2803f0f7225f47ef805e81f718940b1888b00df08d419b4053a7a6019c06a805d00c201e400f832d0726093c1d780530076012c16e80d702ca01bc1668213015e43cc78f81ef039e016447a80450a2a03ec329867f0d5a485432f809104ae29cc3008fd681f718e42df929d15fd010e01e8079003e0cb41c9804300b2189400188f50172024c45f98a1075e03ec02540b98336189400f832d072651840288921086a43cc05c865106ca465428280ff034a0e3411c818081730cb4c2881d30172)) (q (ReplayFast.packedGroup 6 0x14240318567012e0024b82862a812f3aec56689ed1b9e4cba031c32f0986045409a40338d4202a44828acf159a278c4f680331d7602ea019c1351ab604f422a80b919860424365401992423c7c094870f03361c1c37380210006026c00c83672e261a844828ad71e7e00cc776856700c6132c7ae809680c700c42b3403380062484383809b00423c7c00c97130d42241456689ed065a0d9c094871103361b9c019864f06c6017c1078655012e3d7409a808d00c603d204bcad913122b5c4cf8acd13da1a8404d8567044e025c6498c7f17fa31a4730871d0e3203c204bcacf13c61c6c2be4063865a0d8c1078f5d026a356c04687992c32115424494230cfa1c540318dcf016d018e49a8cc28067008400189210e0e026c78f80192e261a844828ad7133e2b344f681290336030c03180330276020c04b80ef2879025e6618c8518e2445406d89328107191419681290e22066c0818a61010e0d742788d330cf2500c1bf815f1bfd00ce00c800312421c1c04d80211e3e5c4c350890515ae267c00082b30252066c3738f5d010650f404b8ad71e7e2b344f6809b1b9e1c6c2e580e92c462f9c62990c70065025e66180e918e1020e490819b0e0e039499740638006026c01086a1120a2b346be8ad51a8e2bb407b8100806323e4036401992421c3c00c80310c86025c284403180322484383870f1e3e066c01080030062014406696ff00c6020a066c363041e042a031c1f30352023c2f38ae280a31c3c78f8103021d00c6001802112421c1c0cd809b0036006478f864500c6020c028813b037e14ccb7f8087041e02ac3ff803080c7248400180210e0e066c04d801b317e014478f86e7065e07c453080fb06660204b5f8acd09ea27b42b3806323ba02de63f8e6117f9018e38d943c80370354997890515aa2b3477b89ed25ae1c6c8898d4f18860fd4499401992421c1c38881df01361c3c78f819b0dce008400181a7019a018c05b86490a12006c08384e5021e126400c81b91132044c08490210fa200fc73080088217042c1b1411399860254638410f865e130c085c21101bd02de001802112421b9c383819b00c6017c094864f018603ec05b40638136020456a8acd15ae351c6be8f3f0202042403180fc82131c5c38d8ca48203445422440b791f202da07dc32f027604a447a40cda65e033400440f791f2321c64c93a1198903d60af87a081df1c6cac240e995ae267c56689ed01d2561449a84552c46509406d40e9959a27b42d08ad7133e2b5471788b901361c5438d87c30e5e32ec5f78c5b069e21a488a8885167230340b38f550c0d03960b2809b0042000c06a8905159a27b4c2a800901c7038c10f871b1b9a5664a8281cb18c5038e62d9113069d02ce3c68715287a02be05980e315e6383405740e3a2e643fc49840db88ba316c6018be503920532068c0d5120a2b344f6932f01a231dc6368b4d18f103460688c9d193e4bf462b40d18e562c848b99505169a318a066c0d5120a2b344f680d1019901be06b86ad23e601bc32940d39fca318a068c72b25ad033664e8c3f193e118c8d440c7959a27b405dd43d0173373c5908c96816323e4a7e40af920a23e45f88693190d025e27281be812b026c2b38ebb1b9e1c6c5798af115ee031c4df8a1913c63cfc00088f90afa2fc46438c4500da317437491291f0e11d425c84bb1a260b645c540838136020456689ed265e3aec6e791151f5502063f0890480433c3c01040798dde194202dc45d2b6e016a01ac0d7015d008e196862508f63862010c023065a01e4040800300ee02f401086e70e0e066c78f870f0252024415984452e260594049804b03924f4c03380eb0616261c030803511ea01c407480990eee067c5448a8d1526278c77b89890d961b04746819d02d61bda038c1652e26013c196869704ee063c30f802d09563b4c3248b690f4100d603c80bd00421c1c04880231e3e11149e980672e2603ac049830b033601dca2b86fe8043008c010803501ae059435690f30ca616fc5404035804202f40118079006a019c9f590f3088a111c03886a90222141c0a8865300b205d41ab812b01f61bfc04980eb047605a2038c0230042012c01a93eb086a1c8422390f300ce01dc196806100e20164041929d1fbe16ec8fb92250f221c542f787471e62054ca058044810702f403b80790dfe08ec0664071a1e6189434a80c5150100d65558021817a01dc011832d0122008406b83bd02ca045c8798059015e01849e980672fca01141a988f5008600ec6784021812202f403b80790102000c02581c927a6019c0418921082610d4879872100e2044437f805901d2026402e803d096a008404980eb287e034c04a8a371462025c15e8b93028a03944d44021800601e4048804b27a6248421a80710dfe008c02e808321e6044404c8721088a02f419683bb01f604b401a802130a202e204bc45b1a1a2e4c06982bd146d02563bd8ac31ec1020e9e9806700960244011832d00f2000c0308921086a43cc03886ff00ba00f406a8225031e03a402f87a50216024cb6783bb01f501c6390841300ce08ec78b8a3113da113438d821680df13a482c40239e1e008a034c36306be083404b402380d6000c03b80bd00e21bfc02e93d300461c1c94e93eb006e6574c5d841321e6165c2df85bb0092035c398404980f2) (ReplayFast.packedGroup 6 0xfa026d5f718c500fe004809b01aa2414013cad91312009c2b3402d91f2188a013c0310971006e00793d300ba002c879870f0b2e111c21a84130042000c5408f0f107616ec00e995d23ee06ac06a867f0d2a24145678ad5159a38744f08aad1a8e347c01380d30036115422b8fef264d006e1f783f12e3e0a2c146814502821bdc4c8899d10de206a007cf0f001d0066879870f086a05d40bc81d3002d003e00590f30042003c026800f001610d475d84130042000c00c81130036018c04a80088037026c482803f159a27b46e78c9302b631fa00cc0030042002c21a90f30e1e003c05d86251d76006c42d84990b2e111c222841300a201a4b6782af00321944079802d0a0a07e40d2815701be060444c83191a5101a63f0809b01022b5c4cf800115b2262456689ed159e278475d856700d2324c63f815b17f901a649994c52ce612dc25c81c70331018e64987ed199d01460ba808f0c99006e00d804d822202ea00dd32f0136035400d89051b260862007c00b003a2aac007401da1e61c3c2238e8a801f002c21a8ebb21e61c3c209802100060354007801d0c4a1a5432585b7265e02bcc32871515f21e344c481bb0972002200ec0d5019e025c482400f8016003c3128e1900330d440c5400f801643cc38784350042000c0078175014a005e0ba870f0559003e06780d080173c3c00c80210006003c02e93d327d6005c06b81650d62081c026807d03fa00743738f1f02520acc107864f0a06029c0288b4100161e82028c56701d615cc48288f9159e2b5456c8b3318e6331c64c8c451992303ca8789e31b7626246f0871704ba05ac364821d0ae1007610380d7006a248c0398862802f003c9f593d300ba00640108017003a0cb41af83bb01d624843738f1f0e1e04a447a807111f22fc4639935f196d013e0508566803b005c00793eb27a6017400c80210006013c00e8f1f0e1e014406696ff0a0601a41eb86150a1600ac0568099120a2b545668d471a3e35f47b380d300c63d1a034c06d00b9018ea348f15193900760278923003a1942027c8f300d2058a00ec5070a06218cb7f80cc802f003c9f593d300ba006401080d912421b9c78f870f02521924322801d002e018c04e401da7d64f4c196971311ea013c09d801c802f003c9f58099124204a438780c327a600640108003002e017409d96cf11ea021c197822100db06a42f385e92ef5005e0159150801f0064010800f01ae05943588207002e1ad403e809f12421b9c0cd8f1f0252083c327850300da020cb688d9d265e4b9c0584083a87a03d405c406d88aa4b8c75d400f8032003c00b892103363c7c094806d0d2e193c28196ff06c6033410780ff1b1219dc0608529036206b2036c9211e3e066c3738019001e005c01080db2e2603ec04c800711f232dca48806d033d01d647389310e36325a016c0cb1f46068a00bc7070d52186c3268653278e141c5558ea2801f000c010800f0032036405b811100ea005cb8989210c92013c01680ab01ca2b344f6832d0336189447a808301d100b634b80ef003b00b425540178032003c05b89210dce066c0788021003a4cbc055801701eb2bc44f188f90afa1c6c65b40ab827612ca00ed8bf01b2044403a8697065e040c5308df90156021c40585250242183c00e8feb1a6503c600c80d9022201d4010932f0ace1c6c4a840ef8d2e189429681f70276201410540e9802e50f2072d2e7120a011e47c80f8802f03bca9f8cba801f036400c80b7022201d434b862500421c1c24b91870c36140c10796ff06ba05c4023801701ca19a439f801d047e0a5c0fd800b12460b2c17d837f001e19da072c49700420064383943d0baa3aec13c800711f2331cb30883b1245005e14e97550286005a023c707230e044403a86970c4a061c04780472eaa06945ea869d1ee102de00c802100064fac04c80e512421b9c0cd8f1f0e1e04a432486452e26013c07880fb016e03a448287d111f200242b68cb7292231742f990ba81d302645668ad713da35f479f80e901ea1ff42b48fdc816f00849f5801912421b9c0cd80e51e3e5c4c07d80990e1e04a43248645009e03c40018103010e03dc48287d1016e4b9a07bcacf159a2b5c4f189ed1e7e03dc07a40fb998631fc6678bfd183604247a840f781721cac22a86cb027a37fa07acc97021203f2078c32d0956062c01640e9ab0a02e4b088b6a81cb4fac06dc021017723e49978bf11cbe326205bd2ad0442183c0d44097959a27b447c95e4811f05d40e9817f0c95011e14e97550286048cb3f80170c1a062200ccf0f003100a60f381610cfa023c0144019924204a438787111e3e066c38386e700424f4c023801928ba1a6c28484e50cea018e38a89508033248400c93d3008e035c78f824700760594387870701aa04a4388819b0dce008400180a9120a2b3c56a8acd15ae278c77b8d471a3e35f479f856700c602dcb67809711e24db42859469193a32646408c6d193e302441e89b8812f5b3c06b93d3012e485a05bd3272e4a57f492195d6812f23d47768799024a030409e81e702c206bc4a388691bc2076c6364063865e4e62023c92127a6035438386e70042000c04d890515ae3cfc47c8bf118e6321c65b941f199100ce02380088033248438787111e3e066c38386e70042000c00c80d702ca091c350803328ba))) (q (q (ReplayFast.packedGroup 6 0x24142368acd15de27b466290391b9e52440bb879711ea5bfcc88817b0a6600ec0f9855d027d0036b348cfb01da0cbc004800320da03ac00580b5000223e4c538cc701f2303c4828ad5159a351c4f6952d12663adc6628455292213fc04f92590c4a062a004d0950001000e0058047000200640018009033600340288697002a2bc455680ed087e097c49182791076001c47c881b198d005600580b52086007cc74801d2c1d0036004819b0032005407640098006006400580ed00420034b34800911f22bcca488c4517e232646cc9006801b002c00680150dce03d200ac001087e0f2c10181ff002a03643ad84210a061942006c001087e0f2c1018021001602d403a80b910d224bcaf18805001a097c41887110e1e450c08f93350c8a4ab2010c001022202b40174003801602d4000842f01da0f2c84a98ed12fe188419781ff1c6a3c7c001816d011a021c838825f02be00ac13c81a511f21c546228bf1074a1f8a00ec46d043d0066000909501da000421f83cb03fe035400580b52cd2006447c95011209006606a824f001602d400084a3159e2b545668aad1dee27b400e90432bca007c10f871b00fe42f40cd8018803f055462d401d959a27b456a8ef700020f2c21f80b531da25fc310832f1e3e05b404684cf010e41c448e825f02be20ec13c801702dd00264a790430e5632740048c56803700040c28d2e80333adc90f87150325005e75b91a90e2a11540d295a92f2100264a7886d0011004e34a8e190c4a1c1c00089cd119e03640628516801f1a54312870700022734062864b0baa142429981be801703b40ac8000801343a48304003af222472000c0ed000202fc0048003004a002c00c93ea8013000405f870727d65a5401a801c8007000405f87071e1e000c005805d27a64fac01b800f15025a54144841332ba20ec2dd8597035600240248076801300244b3966880170104000c0030042002c8798445088e1c3c00080d7006a519400b93d3001e004c19682dd077a006c06e93c101aa02a44828acd1afa013c02e401b87160e3424a80a303ba09ac09840138042000c00590f30e1e000401a801727a60354a32800f0152241456b8f3f159a35f468f8ad51dee2b3c4f1805d021a165c21a801b163e314c6368c6b18f231c45b58c3b28d218048ad8013032a14444cb88b11fc20ae200dc0210006002c879870f000200d400b93d301aa519400780a9120a2b546a38acd086a104c00d8817004648fc026801f187e115c62b401f9afa017438b801f08ae2c5c61e93a100ad008e010800b21e61c3c00094652782000c0058413004243cc3878001006a005c9e980d528ca003c054890515b2262425c84b7086a006c5668d7d1a3e01742cb8567038e0704a34802306060c2447c985f0a22321a011c50b31a20ad4a52401f80ba1c5c58d8c63187231543018056803700b4a3293c1006a0354a3280a9120a2b644c484b915ae3cfc5668d7d15aa3bdc706805d0b2e159c38b9469038223e45998c871992331c28880c90115005e00480030042002c879870f000200d4a3280170152008c00d8acd1afa27b41de832d086a007c0638455004e04240148ca522e6315a014cb1d01ba0e2a013ccc308ba316a00dc32d0102006c1a998e68047002c21a8ebb21e61c3c00080350042519400b80a901ae000c00f932f01722bcc5788d991c1a278448286a111f20f444458cb71932311462e8b1d01ba08aa00fc00b21e61c3c000802128ca070a00bc00b21e61c3c0008035001f01bc48e4001801643cc0108003001e0cb400b805d27a6006400081110046063c04d803280030024005800f002e006404c93d3065a43cc38784130042000c01485070086241456c8989007e0084005800f002e00642b380310006008400590f3002e01749e9800f003200a40218099120a009c2b38ad7133e000422a8ad913123cfc5668d7d0a820cb42cb8413097a014c9e195ff11ea0eec0968065003e1e82029c2db03421c5c2658f8d0ef6052403d404381d604b401540278042002c2098017001e00640018026807f40b403c88ef02ba0eec02140298016003c00b801901324f4c87984130042000c06a890515b226240ae83bb00a5006619690f30e1e111c5408fdf0b7e16ec0db91f7244a1e443a287470746054c81e95bd268a0414af78650802f005c00590f30032044421a84130042000c00488f9265e2fc465b8c9900b6317200cd3d30031008e312832d088e10d48af902d0dde23d407f80290181006e040890504861f4446c4019802e026c007832d001643cc21a802100064cbc06a89051e1e2b545668ef713da615400c86250036038c63c90ff18e2075c01c401b8e1e02949f1938f11e9006600b8f0f0136002c879870f086a0084001805f01a2014200bc00b003a2aac005843500420064ad980168033002c879870f01aa003c22384350042000c31286950046192c33485b703b202ca00bc00b21e603542cb84130042000c0678905159a2b5c56c89ed133e26240008017003200fc031801b18fe2c84636401b896e006c25c4063920a2b344f685d9265d00fe5f58b2117f9006e0de81188033339c5908c9e802f43cc387843502ea005c00c81d3032e021cb679865265d003e00d800f27a6002c87984350042000c01f811100ba159c47c8c990e2e047201fc413005a) (ReplayFast.packedGroup 4 0x15bc556921e801700f4033806101aa072a001c00101da34bc38380150002000c07690952f1e002c1c983b9003259a447c8cb7198a31148528c0f12ca060c07240198002002c1dc8d851a5e3c7c16782cb025210fc95a86872d9e43d45c288f102760d8a00ac00101da0f2c005c001063a3612001c003265d001e1e694cf03da22da001d669000203b421f800302ca0024001800101da0ee4467832d087e002c05a800701d623e407c8bf1198e303c1da8905159a27b475b91a9292211541198389001b0ba4a0840078012000c00080ed0772233ca89832d087e002c05a9713041a23e45998cb701f2629c6638019002a524464c8eb715e62bc457b80071b323b7c5568f3f03fe00bc1028f1f10360794006819703a500566628cc70002233c106843f2e26544c196863102660aac00a802f1e3e04440f08c8710765e4402a81d280335094a0e8089047a1204b9995ef0a621f3caab93450bd218c40f986470ce90056000847724b9003600083c1085e11dc56d83351f76497434596f900ca0aaa001d669001a000c00580b5000223e465b8009314e579457a8ef701da1364643803910763612006c0010006589c07640038016000c075906d001a005447c80b501f20fb4af24015acd20034001906d01d6002c05a80ed11f232dc62280f918ba)) (q (ReplayFast.packedGroup 3 0xe000909501da007c000843f0012005400c8005033605d410a800300ce03ac491806b017a01dc37f886d000e002c0258023065e07d400b402380ee0054049819b0e420144264869700b1007e00081cd003900660068077007a024437f871b0042019c05a80191d6d003600081cd00050026000800901da0cb41dc8001087e533c83883208013007c001803d002a02440338001016a1bfc076843f119e002411d807700322a6c499805908aa08cc006866e800b00140004021839a000200fc0ed003b000c000843f01c100665788aad010900160f5885d000a0634721400b800600f4048806700c2002c74880e7157e) (q (ReplayFast.packedGroup 1 0x7437f823b0e0e08045d6804b0e420014035846d07420944022800f00b21cac25f4005800210fc38389cd0402005400988cf07720b3c45b80a3066d) (ReplayFast.packedGroup 0 0x220004001801501da10fc583801b001a024c03b802100ce))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1600 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h58 h106 h114 h123 h125 h128
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223197 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2681,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z849,Z3522,Z849,Z849⟩,⟨Z1465,Z4033,Z1465,Z1465⟩,Z2028⟩,⟨⟨(R u71 Z301 71),Z2819,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1001,Z3739,Z1001,Z1001⟩,⟨Z1566,Z4103,Z1566,Z1566⟩,Z2228⟩,⟨⟨Z519,(R u58 (R u57 Z2955 57) 58),Z519,Z519⟩,⟨Z1170,Z3898,Z1170,Z1170⟩,(R Z1718 u42 42),Z2363⟩,⟨⟨(R u70 Z668 70),Z3331,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1359,(R Z3966 u114 114),Z1359,Z1359⟩,Z1881,Z2466⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z2726 u49 49) u61 61),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z903,Z3581,Z903,Z903⟩,⟨Z1493,Z4050,Z1493,Z1493⟩,Z2062⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2844,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1039,Z3786,Z1039,Z1039⟩,⟨Z1586,Z4129,Z1586,Z1586⟩,Z2256⟩,⟨⟨Z552,(R (R (R Z3207 u122 122) u125 125) u128 128),Z552,Z552⟩,⟨Z1204,Z3914,Z1204,Z1204⟩,Z1772,Z2388⟩,⟨⟨(R u7 Z706 7),Z3385,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1383,Z3982,Z1383,Z1383⟩,(R u6 Z1918 6),(R Z2537 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2756,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z937,Z3632,Z937,Z937⟩,⟨Z1522,Z4068,Z1522,Z1522⟩,(R u106 Z2152 106)⟩,⟨⟨Z417,Z2868,Z417,Z417⟩,⟨(R u70 Z1089 70),Z3828,(R u70 Z1089 70),(R u70 Z1089 70)⟩,⟨Z1615,Z4145,Z1615,Z1615⟩,Z2278⟩,⟨⟨Z590,(R (R (R Z3259 u123 123) u125 125) u128 128),Z590,Z590⟩,⟨Z1269,Z3932,Z1269,Z1269⟩,Z1799,Z2414⟩,⟨⟨Z749,Z3436,Z749,Z749⟩,⟨Z1406,Z4000,Z1406,Z1406⟩,(R u70 Z1951 70),Z2627⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z2801 u114 114),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z975,Z3675,Z975,Z975⟩,⟨Z1540,Z4085,Z1540,Z1540⟩,(R Z2195 u59 59)⟩,⟨⟨Z478,Z2904,Z478,Z478⟩,⟨(R u7 Z1127 7),Z3874,(R u7 Z1127 7),(R u7 Z1127 7)⟩,⟨(R u1 Z1653 1),Z4161,(R u1 Z1653 1),(R u1 Z1653 1)⟩,(R Z2326 u125 125)⟩,⟨⟨(R Z630 u69 69),Z3279,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1319 u122 122),Z3948,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1842,Z2434⟩,⟨⟨Z792,Z3477,Z792,Z792⟩,⟨Z1423,Z4016,Z1423,Z1423⟩,(R u71 Z1993 71),Z2655⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2691,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z866,Z3548,Z866,Z866⟩,⟨(R Z1476 u125 125),Z4038,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2038⟩,⟨⟨(R u71 Z309 71),Z2824,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1009,Z3759,Z1009,Z1009⟩,⟨Z1571,Z4107,Z1571,Z1571⟩,Z2232⟩,⟨⟨Z525,(R (R (R Z3099 u122 122) u123 123) u128 128),Z525,Z525⟩,⟨Z1178,Z3902,Z1178,Z1178⟩,(R Z1742 u114 114),(R u106 Z2368 106)⟩,⟨⟨(R u70 Z676 70),Z3339,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1370 u123 123),Z3970,(R Z1370 u123 123),(R Z1370 u123 123)⟩,Z1889,Z2479⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2733,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z911,Z3595,Z911,Z911⟩,⟨Z1508,Z4055,Z1508,Z1508⟩,(R u121 (R u106 Z2098 106) 121)⟩,⟨⟨(R u1 Z370 1),Z2849,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1051 u69 69),Z3792,(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨Z1595,(R Z4133 u114 114),Z1595,Z1595⟩,(R u106 Z2260 106)⟩,⟨⟨Z563,Z3219,Z563,Z563⟩,⟨Z1213,Z3920,Z1213,Z1213⟩,Z1777,Z2393⟩,⟨⟨(R u71 Z720 71),Z3405,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1387,Z3986,Z1387,Z1387⟩,(R u6 Z1924 6),(R Z2564 u49 49)⟩⟩,⟨⟨⟨Z163,Z2764,Z163,Z163⟩,⟨Z947,Z3644,Z947,Z947⟩,⟨Z1528,Z4072,Z1528,Z1528⟩,(R u106 Z2161 106)⟩,⟨⟨(R Z447 u42 42),Z2880,(R Z447 u42 42),(R Z447 u42 42)⟩,⟨(R u70 Z1097 70),Z3832,(R u70 Z1097 70),(R u70 Z1097 70)⟩,⟨Z1621,(R Z4149 u114 114),Z1621,Z1621⟩,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨(R Z601 u5 5),Z3266,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1296,Z3936,Z1296,Z1296⟩,Z1824,Z2419⟩,⟨⟨Z758,Z3443,Z758,Z758⟩,⟨Z1411,Z4004,Z1411,Z1411⟩,(R u7 Z1965 7),(R Z2642 u123 123)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2806,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z979,Z3690,Z979,Z979⟩,⟨Z1545,Z4089,Z1545,Z1545⟩,Z2200⟩,⟨⟨Z487,(R Z2909 u128 128),Z487,Z487⟩,⟨(R u71 Z1142 71),Z3878,(R u71 Z1142 71),(R u71 Z1142 71)⟩,⟨(R u65 Z1675 65),Z4165,(R u65 Z1675 65),(R u65 Z1675 65)⟩,Z2331⟩,⟨⟨(R u6 Z635 6),Z3283,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1328,Z3952,Z1328,Z1328⟩,Z1849,Z2439⟩,⟨⟨(R u65 Z821 65),Z3500,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1431,Z4020,Z1431,Z1431⟩,(R u71 Z2000 71),Z2659⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2695 u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,Z3566,Z882,Z882⟩,⟨(R Z1480 u125 125),Z4042,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2045⟩,⟨⟨(R u71 Z313 71),Z2835,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1025 u5 5),Z3763,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨Z1576,Z4111,Z1576,Z1576⟩,Z2242⟩,⟨⟨Z534,(R (R Z3104 u122 122) u128 128),Z534,Z534⟩,⟨Z1187,Z3906,Z1187,Z1187⟩,Z1751,(R u106 Z2374 106)⟩,⟨⟨Z686,Z3372,Z686,Z686⟩,⟨(R Z1374 u123 123),Z3974,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R Z1900 u69 69),(R Z2485 u128 128)⟩⟩,⟨⟨⟨Z88,(R Z2747 u125 125),Z88,Z88⟩,⟨Z921,Z3614,Z921,Z921⟩,⟨Z1512,Z4059,Z1512,Z1512⟩,(R u121 Z2106 121)⟩,⟨⟨(R u65 Z399 65),Z2855,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1056 u69 69),Z3806,(R Z1056 u69 69),(R Z1056 u69 69)⟩,⟨Z1604,Z4137,Z1604,Z1604⟩,(R u106 Z2264 106)⟩,⟨⟨Z574,(R (R Z3232 u59 59) u61 61),Z574,Z574⟩,⟨(R u121 Z1251 121),Z3924,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1784,Z2398⟩,⟨⟨(R u71 Z727 71),Z3417,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1393,Z3990,Z1393,Z1393⟩,(R u70 Z1938 70),(R (R Z2616 u49 49) u59 59)⟩⟩,⟨⟨⟨Z189,Z2781,Z189,Z189⟩,⟨Z952,Z3653,Z952,Z952⟩,⟨Z1532,Z4076,Z1532,Z1532⟩,(R (R u106 Z2168 106) u122 122)⟩,⟨⟨(R u106 Z457 106),Z2884,(R u106 Z457 106),(R u106 Z457 106)⟩,⟨(R u70 Z1103 70),Z3860,(R u70 Z1103 70),(R u70 Z1103 70)⟩,⟨(R Z1635 u128 128),Z4153,(R Z1635 u128 128),(R Z1635 u128 128)⟩,Z2304⟩,⟨⟨Z612,Z3270,Z612,Z612⟩,⟨Z1301,Z3940,Z1301,Z1301⟩,Z1830,Z2424⟩,⟨⟨Z771,Z3460,Z771,Z771⟩,⟨Z1415,Z4008,Z1415,Z1415⟩,(R u7 Z1973 7),Z2647⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2810,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z984,Z3719,Z984,Z984⟩,⟨Z1550,Z4094,Z1550,Z1550⟩,Z2209⟩,⟨⟨Z500,(R u121 Z2943 121),Z500,Z500⟩,⟨(R u71 Z1150 71),Z3882,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u65 Z1682 65),Z2345⟩,⟨⟨(R u6 Z648 6),Z3319,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R Z1346 u25 25) u59 59),Z3956,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,Z1860,Z2451⟩,⟨⟨(R u65 Z830 65),Z3508,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R (R Z1451 u25 25) u61 61),(R Z4025 u114 114),(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2005,Z2663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2710,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z897 u114 114),Z3575,(R Z897 u114 114),(R Z897 u114 114)⟩,⟨Z1484,Z4046,Z1484,Z1484⟩,Z2054⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2839,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1032,Z3778,Z1032,Z1032⟩,⟨Z1582,(R Z4125 u114 114),Z1582,Z1582⟩,(R u106 Z2252 106)⟩,⟨⟨Z548,(R Z3182 u61 61),Z548,Z548⟩,⟨Z1196,Z3910,Z1196,Z1196⟩,Z1760,Z2384⟩,⟨⟨(R u7 Z695 7),Z3378,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1378,Z3978,Z1378,Z1378⟩,(R u6 Z1909 6),(R u121 Z2528 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z2752 u125 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z929,Z3618,Z929,Z929⟩,⟨Z1517,Z4063,Z1517,Z1517⟩,(R u106 Z2145 106)⟩,⟨⟨(R u65 Z408 65),Z2859,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1073 6),Z3823,(R u6 Z1073 6),(R u6 Z1073 6)⟩,⟨Z1610,Z4141,Z1610,Z1610⟩,Z2268⟩,⟨⟨Z578,(R Z3236 u59 59),Z578,Z578⟩,⟨(R u121 Z1258 121),Z3928,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1795,Z2410⟩,⟨⟨Z735,Z3427,Z735,Z735⟩,⟨Z1402,Z3996,Z1402,Z1402⟩,(R u70 Z1946 70),Z2621⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2788,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z970,Z3660,Z970,Z970⟩,⟨Z1536,Z4081,Z1536,Z1536⟩,(R (R Z2191 u41 41) u59 59)⟩,⟨⟨(R u106 Z466 106),Z2889,(R u106 Z466 106),(R u106 Z466 106)⟩,⟨(R u7 Z1116 7),Z3864,(R u7 Z1116 7),(R u7 Z1116 7)⟩,⟨(R Z1639 u128 128),Z4157,(R Z1639 u128 128),(R Z1639 u128 128)⟩,Z2313⟩,⟨⟨Z622,Z3274,Z622,Z622⟩,⟨Z1309,Z3944,Z1309,Z1309⟩,Z1836,Z2430⟩,⟨⟨Z786,Z3467,Z786,Z786⟩,⟨Z1419,Z4012,Z1419,Z1419⟩,(R u7 Z1978 7),Z2651⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2814,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z995,Z3733,Z995,Z995⟩,⟨Z1562,Z4098,Z1562,Z1562⟩,(R Z2220 u123 123)⟩,⟨⟨Z507,(R u58 (R u57 Z2948 57) 58),Z507,Z507⟩,⟨(R u71 Z1156 71),Z3886,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1693,Z2358⟩,⟨⟨Z656,Z3323,Z656,Z656⟩,⟨Z1350,Z3962,Z1350,Z1350⟩,(R Z1874 u5 5),Z2459⟩,⟨⟨(R u65 Z837 65),Z3514,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1457,Z4029,Z1457,Z1457⟩,Z2019,Z2667⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2682,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z856,Z3531,Z856,Z856⟩,⟨Z1466,Z4034,Z1466,Z1466⟩,Z2033⟩,⟨⟨(R u71 Z302 71),Z2820,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1002,Z3742,Z1002,Z1002⟩,⟨Z1567,Z4104,Z1567,Z1567⟩,Z2229⟩,⟨⟨Z521,Z3052,Z521,Z521⟩,⟨Z1172,Z3899,Z1172,Z1172⟩,(R u106 Z1721 106),Z2365⟩,⟨⟨(R u70 Z670 70),Z3333,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1360,Z3967,Z1360,Z1360⟩,Z1883,Z2468⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2727,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z905,Z3589,Z905,Z905⟩,⟨Z1494,Z4051,Z1494,Z1494⟩,Z2063⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2845,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1041,Z3787,Z1041,Z1041⟩,⟨Z1587,Z4130,Z1587,Z1587⟩,Z2257⟩,⟨⟨Z553,(R (R Z3209 u122 122) u125 125),Z553,Z553⟩,⟨Z1207,Z3915,Z1207,Z1207⟩,Z1773,Z2389⟩,⟨⟨Z709,Z3386,Z709,Z709⟩,⟨Z1384,Z3983,Z1384,Z1384⟩,(R u6 Z1920 6),(R u58 Z2559 58)⟩⟩,⟨⟨⟨Z141,Z2757,Z141,Z141⟩,⟨Z939,Z3635,Z939,Z939⟩,⟨Z1523,Z4069,Z1523,Z1523⟩,(R u106 Z2154 106)⟩,⟨⟨Z421,Z2874,Z421,Z421⟩,⟨(R u70 Z1091 70),Z3829,(R u70 Z1091 70),(R u70 Z1091 70)⟩,⟨Z1616,Z4146,Z1616,Z1616⟩,Z2280⟩,⟨⟨Z593,(R (R (R Z3260 u123 123) u125 125) u128 128),Z593,Z593⟩,⟨Z1286,Z3933,Z1286,Z1286⟩,Z1800,Z2415⟩,⟨⟨Z751,Z3437,Z751,Z751⟩,⟨Z1408,(R Z4001 u114 114),Z1408,Z1408⟩,Z1952,Z2630⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z2802 u114 114),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z976,Z3682,Z976,Z976⟩,⟨Z1541,Z4086,Z1541,Z1541⟩,(R (R Z2196 u41 41) u59 59)⟩,⟨⟨Z480,(R Z2906 u128 128),Z480,Z480⟩,⟨(R u7 Z1129 7),Z3875,(R u7 Z1129 7),(R u7 Z1129 7)⟩,⟨(R (R Z1661 u41 41) u49 49),Z4162,(R (R Z1661 u41 41) u49 49),(R (R Z1661 u41 41) u49 49)⟩,(R Z2327 u125 125)⟩,⟨⟨(R Z631 u69 69),Z3280,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1320 u122 122),Z3949,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1846,Z2435⟩,⟨⟨(R u1 Z795 1),Z3483,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1426,Z4017,Z1426,Z1426⟩,(R u71 Z1994 71),Z2656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2692,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z872,Z3550,Z872,Z872⟩,⟨(R Z1477 u125 125),Z4039,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2040⟩,⟨⟨(R u71 Z310 71),Z2832,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1013,Z3760,Z1013,Z1013⟩,⟨Z1572,Z4108,Z1572,Z1572⟩,Z2233⟩,⟨⟨Z526,(R (R (R Z3100 u122 122) u123 123) u128 128),Z526,Z526⟩,⟨Z1181,Z3903,Z1181,Z1181⟩,Z1746,Z2369⟩,⟨⟨(R u70 Z677 70),Z3341,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1371 u123 123),Z3971,(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z1890,(R Z2482 u128 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2738,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z913,Z3596,Z913,Z913⟩,⟨Z1509,(R Z4056 u114 114),Z1509,Z1509⟩,(R u121 (R u106 Z2100 106) 121)⟩,⟨⟨(R u1 Z379 1),Z2850,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1053 u69 69),Z3801,(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨Z1600,Z4134,Z1600,Z1600⟩,(R u106 Z2261 106)⟩,⟨⟨Z564,Z3220,Z564,Z564⟩,⟨Z1214,Z3921,Z1214,Z1214⟩,Z1778,Z2394⟩,⟨⟨(R u71 Z721 71),Z3408,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1389,Z3987,Z1389,Z1389⟩,(R u6 Z1925 6),Z2594⟩⟩,⟨⟨⟨Z164,Z2765,Z164,Z164⟩,⟨Z949,Z3645,Z949,Z949⟩,⟨Z1529,Z4073,Z1529,Z1529⟩,(R (R u106 Z2164 106) u122 122)⟩,⟨⟨Z450,Z2881,Z450,Z450⟩,⟨(R u70 Z1099 70),Z3854,(R u70 Z1099 70),(R u70 Z1099 70)⟩,⟨Z1624,(R Z4150 u114 114),Z1624,Z1624⟩,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨(R Z602 u5 5),Z3267,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1297,Z3937,Z1297,Z1297⟩,Z1825,Z2420⟩,⟨⟨Z760,Z3445,Z760,Z760⟩,⟨Z1412,Z4005,Z1412,Z1412⟩,(R u7 Z1967 7),(R Z2644 u123 123)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2807,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z980,Z3696,Z980,Z980⟩,⟨Z1546,Z4090,Z1546,Z1546⟩,Z2201⟩,⟨⟨Z490,(R Z2910 u128 128),Z490,Z490⟩,⟨(R u71 Z1144 71),Z3879,(R u71 Z1144 71),(R u71 Z1144 71)⟩,⟨(R u65 Z1676 65),Z4166,(R u65 Z1676 65),(R u65 Z1676 65)⟩,Z2332⟩,⟨⟨(R u6 Z641 6),Z3284,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1339,Z3953,Z1339,Z1339⟩,Z1850,Z2446⟩,⟨⟨(R u65 Z824 65),Z3501,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1436,Z4022,Z1436,Z1436⟩,(R u71 Z2002 71),Z2660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2696 u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z894 u114 114),Z3568,(R Z894 u114 114),(R Z894 u114 114)⟩,⟨Z1481,Z4043,Z1481,Z1481⟩,Z2048⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2836,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1027 u5 5),Z3764,(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨Z1578,Z4112,Z1578,Z1578⟩,Z2243⟩,⟨⟨Z537,Z3158,Z537,Z537⟩,⟨Z1189,Z3907,Z1189,Z1189⟩,Z1752,Z2379⟩,⟨⟨(R u7 Z688 7),Z3373,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1375,Z3975,Z1375,Z1375⟩,(R Z1901 u69 69),(R Z2486 u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z2748 u125 125),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z924,Z3615,Z924,Z924⟩,⟨Z1513,Z4060,Z1513,Z1513⟩,(R u121 Z2107 121)⟩,⟨⟨(R u65 Z402 65),Z2856,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1057,Z3808,Z1057,Z1057⟩,⟨Z1607,Z4138,Z1607,Z1607⟩,(R u106 Z2265 106)⟩,⟨⟨Z575,(R (R Z3233 u59 59) u61 61),Z575,Z575⟩,⟨(R u121 Z1252 121),(R Z3925 u114 114),(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1786,Z2399⟩,⟨⟨(R u71 Z729 71),Z3422,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1394,Z3991,Z1394,Z1394⟩,(R u70 Z1940 70),(R (R Z2618 u49 49) u59 59)⟩⟩,⟨⟨⟨Z190,Z2782,Z190,Z190⟩,⟨Z957,Z3654,Z957,Z957⟩,⟨Z1533,Z4077,Z1533,Z1533⟩,(R (R u106 Z2169 106) u122 122)⟩,⟨⟨Z459,Z2885,Z459,Z459⟩,⟨Z1105,Z3861,Z1105,Z1105⟩,⟨(R Z1636 u128 128),Z4154,(R Z1636 u128 128),(R Z1636 u128 128)⟩,Z2306⟩,⟨⟨Z616,Z3271,Z616,Z616⟩,⟨Z1303,Z3941,Z1303,Z1303⟩,Z1831,Z2425⟩,⟨⟨Z772,Z3462,Z772,Z772⟩,⟨Z1416,Z4009,Z1416,Z1416⟩,(R u7 Z1974 7),Z2648⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2811,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z986,Z3721,Z986,Z986⟩,⟨Z1552,(R Z4095 u114 114),Z1552,Z1552⟩,Z2214⟩,⟨⟨Z501,(R u121 Z2944 121),Z501,Z501⟩,⟨(R u71 Z1152 71),Z3883,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u65 Z1684 65),(R Z2355 u42 42)⟩,⟨⟨(R u6 Z650 6),Z3320,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1347 u59 59),Z3959,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1863,Z2456⟩,⟨⟨(R u65 Z832 65),Z3509,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨(R (R Z1454 u25 25) u61 61),Z4026,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2011,Z2664⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z2721 u49 49) u61 61),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z898,Z3577,Z898,Z898⟩,⟨Z1485,Z4047,Z1485,Z1485⟩,Z2059⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2840,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1034,Z3782,Z1034,Z1034⟩,⟨Z1583,Z4126,Z1583,Z1583⟩,(R u106 Z2253 106)⟩,⟨⟨Z549,Z3204,Z549,Z549⟩,⟨Z1198,Z3911,Z1198,Z1198⟩,Z1763,Z2385⟩,⟨⟨(R u7 Z697 7),Z3380,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1380,Z3979,Z1380,Z1380⟩,(R u6 Z1912 6),(R u121 Z2529 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2753,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z931,Z3619,Z931,Z931⟩,⟨Z1518,Z4064,Z1518,Z1518⟩,(R u106 Z2147 106)⟩,⟨⟨(R u65 Z409 65),Z2861,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1077 6),Z3825,(R u6 Z1077 6),(R u6 Z1077 6)⟩,⟨Z1612,Z4142,Z1612,Z1612⟩,Z2269⟩,⟨⟨Z579,(R (R Z3237 u59 59) u61 61),Z579,Z579⟩,⟨(R u121 Z1260 121),Z3929,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1796,Z2411⟩,⟨⟨Z739,Z3432,Z739,Z739⟩,⟨Z1403,Z3997,Z1403,Z1403⟩,(R u70 Z1947 70),Z2623⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2793,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z972,Z3661,Z972,Z972⟩,⟨Z1537,Z4082,Z1537,Z1537⟩,(R Z2192 u41 41)⟩,⟨⟨Z468,Z2891,Z468,Z468⟩,⟨(R u7 Z1118 7),Z3866,(R u7 Z1118 7),(R u7 Z1118 7)⟩,⟨Z1640,Z4158,Z1640,Z1640⟩,Z2317⟩,⟨⟨Z625,Z3276,Z625,Z625⟩,⟨Z1312,Z3945,Z1312,Z1312⟩,Z1837,Z2431⟩,⟨⟨Z787,Z3469,Z787,Z787⟩,⟨Z1420,Z4013,Z1420,Z1420⟩,Z1979,Z2652⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2815,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z998,Z3735,Z998,Z998⟩,⟨Z1563,Z4099,Z1563,Z1563⟩,(R Z2221 u123 123)⟩,⟨⟨Z510,(R u58 (R u57 Z2950 57) 58),Z510,Z510⟩,⟨Z1158,Z3895,Z1158,Z1158⟩,Z1696,(R u106 Z2360 106)⟩,⟨⟨(R u70 Z661 70),Z3324,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1351,Z3963,Z1351,Z1351⟩,(R Z1875 u5 5),Z2460⟩,⟨⟨Z840,Z3515,Z840,Z840⟩,⟨Z1459,Z4030,Z1459,Z1459⟩,Z2022,Z2678⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2683,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z858,Z3545,Z858,Z858⟩,⟨Z1468,Z4035,Z1468,Z1468⟩,Z2034⟩,⟨⟨(R u71 Z303 71),Z2821,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1003,Z3756,Z1003,Z1003⟩,⟨Z1569,Z4105,Z1569,Z1569⟩,Z2230⟩,⟨⟨Z522,(R Z3077 u59 59),Z522,Z522⟩,⟨Z1174,Z3900,Z1174,Z1174⟩,(R u106 Z1724 106),(R u106 Z2366 106)⟩,⟨⟨(R u70 Z673 70),Z3335,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1362,Z3968,Z1362,Z1362⟩,Z1884,Z2472⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2729,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z907,Z3591,Z907,Z907⟩,⟨Z1496,Z4053,Z1496,Z1496⟩,(R u121 (R u106 Z2093 106) 121)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2846,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1045,Z3789,Z1045,Z1045⟩,⟨Z1590,Z4131,Z1590,Z1590⟩,Z2258⟩,⟨⟨Z556,(R (R Z3210 u122 122) u128 128),Z556,Z556⟩,⟨Z1210,Z3916,Z1210,Z1210⟩,Z1774,Z2390⟩,⟨⟨(R u71 Z714 71),Z3388,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1385,Z3984,Z1385,Z1385⟩,(R u6 Z1921 6),Z2560⟩⟩,⟨⟨⟨Z161,Z2758,Z161,Z161⟩,⟨Z942,Z3641,Z942,Z942⟩,⟨Z1525,(R Z4070 u114 114),Z1525,Z1525⟩,(R u106 Z2156 106)⟩,⟨⟨Z424,Z2875,Z424,Z424⟩,⟨(R u70 Z1093 70),Z3830,(R u70 Z1093 70),(R u70 Z1093 70)⟩,⟨Z1618,(R Z4147 u114 114),Z1618,Z1618⟩,Z2285⟩,⟨⟨Z596,(R (R Z3262 u123 123) u128 128),Z596,Z596⟩,⟨(R u58 Z1287 58),Z3934,(R u58 Z1287 58),(R u58 Z1287 58)⟩,Z1820,Z2416⟩,⟨⟨Z752,Z3439,Z752,Z752⟩,⟨Z1409,(R Z4002 u114 114),Z1409,Z1409⟩,Z1958,Z2639⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z2804 u114 114),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z977,Z3688,Z977,Z977⟩,⟨Z1543,Z4087,Z1543,Z1543⟩,Z2197⟩,⟨⟨Z481,(R Z2907 u128 128),Z481,Z481⟩,⟨(R u7 Z1130 7),Z3876,(R u7 Z1130 7),(R u7 Z1130 7)⟩,⟨(R u65 Z1670 65),Z4163,(R u65 Z1670 65),(R u65 Z1670 65)⟩,(R Z2328 u125 125)⟩,⟨⟨(R Z632 u69 69),Z3281,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R Z1321 u122 122),Z3950,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1847,Z2436⟩,⟨⟨(R u1 Z804 1),Z3491,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1428,Z4018,Z1428,Z1428⟩,(R u71 Z1997 71),Z2657⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2693,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,Z3563,Z873,Z873⟩,⟨(R Z1478 u125 125),Z4040,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2042⟩,⟨⟨(R u71 Z311 71),Z2833,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1019,Z3761,Z1019,Z1019⟩,⟨Z1573,Z4109,Z1573,Z1573⟩,Z2240⟩,⟨⟨Z527,(R (R (R Z3101 u122 122) u123 123) u128 128),Z527,Z527⟩,⟨Z1184,Z3904,Z1184,Z1184⟩,Z1748,Z2371⟩,⟨⟨(R u70 Z679 70),Z3351,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1372 u123 123),Z3972,(R Z1372 u123 123),(R Z1372 u123 123)⟩,Z1892,Z2483⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2739,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z916,Z3602,Z916,Z916⟩,⟨Z1510,Z4057,Z1510,Z1510⟩,(R u121 Z2102 121)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z2853,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R Z1054 u69 69),Z3803,(R Z1054 u69 69),(R Z1054 u69 69)⟩,⟨Z1601,Z4135,Z1601,Z1601⟩,(R u106 Z2262 106)⟩,⟨⟨Z565,Z3221,Z565,Z565⟩,⟨(R u121 Z1246 121),Z3922,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1780,Z2395⟩,⟨⟨(R u71 Z723 71),Z3412,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1390,Z3988,Z1390,Z1390⟩,Z1926,Z2613⟩⟩,⟨⟨⟨Z187,Z2766,Z187,Z187⟩,⟨Z950,Z3651,Z950,Z950⟩,⟨Z1530,Z4074,Z1530,Z1530⟩,(R (R u106 Z2166 106) u122 122)⟩,⟨⟨(R u106 Z451 106),Z2882,(R u106 Z451 106),(R u106 Z451 106)⟩,⟨(R u70 Z1100 70),Z3858,(R u70 Z1100 70),(R u70 Z1100 70)⟩,⟨Z1625,(R Z4151 u114 114),Z1625,Z1625⟩,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨Z609,Z3268,Z609,Z609⟩,⟨Z1298,Z3938,Z1298,Z1298⟩,Z1826,Z2421⟩,⟨⟨Z763,Z3446,Z763,Z763⟩,⟨Z1413,Z4006,Z1413,Z1413⟩,(R u7 Z1968 7),(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2808,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z981,Z3716,Z981,Z981⟩,⟨Z1547,Z4092,Z1547,Z1547⟩,Z2203⟩,⟨⟨Z493,(R Z2911 u128 128),Z493,Z493⟩,⟨(R u71 Z1146 71),Z3880,(R u71 Z1146 71),(R u71 Z1146 71)⟩,⟨(R u65 Z1679 65),Z4167,(R u65 Z1679 65),(R u65 Z1679 65)⟩,Z2333⟩,⟨⟨(R u6 Z642 6),Z3317,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R Z1344 u25 25) u59 59),Z3954,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,Z1851,Z2448⟩,⟨⟨(R u65 Z826 65),Z3503,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1442,Z4023,Z1442,Z1442⟩,(R u71 Z2003 71),Z2661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z2699 u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z895 u114 114),Z3572,(R Z895 u114 114),(R Z895 u114 114)⟩,⟨Z1482,Z4044,Z1482,Z1482⟩,Z2049⟩,⟨⟨Z315,Z2837,Z315,Z315⟩,⟨(R Z1028 u5 5),Z3775,(R Z1028 u5 5),(R Z1028 u5 5)⟩,⟨Z1579,Z4123,Z1579,Z1579⟩,(R u106 Z2250 106)⟩,⟨⟨Z542,(R u58 Z3176 58),Z542,Z542⟩,⟨Z1193,Z3908,Z1193,Z1193⟩,Z1754,Z2382⟩,⟨⟨(R u7 Z691 7),Z3375,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1376,Z3976,Z1376,Z1376⟩,(R Z1902 u69 69),(R Z2487 u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z2750 u125 125),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z926,Z3616,Z926,Z926⟩,⟨Z1514,Z4061,Z1514,Z1514⟩,(R u121 Z2109 121)⟩,⟨⟨(R u65 Z403 65),Z2857,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1060 6),Z3809,(R u6 Z1060 6),(R u6 Z1060 6)⟩,⟨Z1608,Z4139,Z1608,Z1608⟩,Z2266⟩,⟨⟨Z576,(R (R Z3234 u59 59) u61 61),Z576,Z576⟩,⟨(R u121 Z1255 121),(R Z3926 u114 114),(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1789,Z2401⟩,⟨⟨(R u71 Z730 71),Z3424,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1395,Z3992,Z1395,Z1395⟩,(R u70 Z1941 70),(R Z2619 u59 59)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2783,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z958,Z3656,Z958,Z958⟩,⟨Z1534,Z4078,Z1534,Z1534⟩,Z2170⟩,⟨⟨(R u106 Z460 106),Z2886,(R u106 Z460 106),(R u106 Z460 106)⟩,⟨Z1110,Z3862,Z1110,Z1110⟩,⟨(R Z1637 u128 128),Z4155,(R Z1637 u128 128),(R Z1637 u128 128)⟩,Z2307⟩,⟨⟨Z618,Z3272,Z618,Z618⟩,⟨Z1306,Z3942,Z1306,Z1306⟩,Z1833,Z2427⟩,⟨⟨Z778,Z3463,Z778,Z778⟩,⟨Z1417,Z4010,Z1417,Z1417⟩,(R u7 Z1976 7),Z2649⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2812,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z990,Z3722,Z990,Z990⟩,⟨Z1553,Z4096,Z1553,Z1553⟩,(R Z2217 u123 123)⟩,⟨⟨Z503,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z503,Z503⟩,⟨(R u71 Z1153 71),Z3884,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u65 Z1685 65),(R u106 Z2356 106)⟩,⟨⟨(R u6 Z651 6),Z3321,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R Z1348 u25 25) u59 59),Z3960,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,Z1866,Z2457⟩,⟨⟨(R u65 Z834 65),Z3510,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1455,Z4027,Z1455,Z1455⟩,Z2016,Z2665⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z2722 u49 49) u61 61),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z900,Z3578,Z900,Z900⟩,⟨Z1488,Z4048,Z1488,Z1488⟩,Z2060⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2841,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1035,Z3783,Z1035,Z1035⟩,⟨Z1584,Z4127,Z1584,Z1584⟩,Z2254⟩,⟨⟨Z550,(R (R (R Z3205 u122 122) u125 125) u128 128),Z550,Z550⟩,⟨Z1200,Z3912,Z1200,Z1200⟩,Z1768,Z2386⟩,⟨⟨(R u7 Z700 7),Z3382,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1381,Z3980,Z1381,Z1381⟩,(R u6 Z1914 6),(R u121 Z2531 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2754,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z933,Z3620,Z933,Z933⟩,⟨Z1519,Z4065,Z1519,Z1519⟩,(R u106 Z2148 106)⟩,⟨⟨(R u65 Z411 65),Z2862,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1079,Z3826,Z1079,Z1079⟩,⟨Z1613,Z4143,Z1613,Z1613⟩,Z2274⟩,⟨⟨Z580,Z3257,Z580,Z580⟩,⟨(R u121 Z1261 121),Z3930,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1797,Z2412⟩,⟨⟨Z745,Z3433,Z745,Z745⟩,⟨Z1404,Z3998,Z1404,Z1404⟩,(R u70 Z1949 70),Z2624⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2794,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z973,Z3663,Z973,Z973⟩,⟨Z1538,(R Z4083 u114 114),Z1538,Z1538⟩,(R (R Z2193 u41 41) u59 59)⟩,⟨⟨Z474,Z2892,Z474,Z474⟩,⟨(R u7 Z1120 7),Z3868,(R u7 Z1120 7),(R u7 Z1120 7)⟩,⟨(R u1 Z1644 1),Z4159,(R u1 Z1644 1),(R u1 Z1644 1)⟩,(R Z2323 u125 125)⟩,⟨⟨(R Z627 u69 69),Z3277,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1317 u122 122),Z3946,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1839,Z2432⟩,⟨⟨Z789,Z3471,Z789,Z789⟩,⟨Z1421,Z4014,Z1421,Z1421⟩,(R u71 Z1988 71),Z2653⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2817,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z999,Z3737,Z999,Z999⟩,⟨Z1564,Z4100,Z1564,Z1564⟩,(R Z2222 u123 123)⟩,⟨⟨Z512,(R u58 (R u57 Z2951 57) 58),Z512,Z512⟩,⟨Z1163,Z3896,Z1163,Z1163⟩,Z1705,(R u106 Z2361 106)⟩,⟨⟨(R u70 Z664 70),Z3327,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1353,Z3964,Z1353,Z1353⟩,Z1879,Z2461⟩,⟨⟨Z845,Z3517,Z845,Z845⟩,⟨Z1460,Z4031,Z1460,Z1460⟩,Z2023,Z2679⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2690,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z860,Z3546,Z860,Z860⟩,⟨Z1471,Z4036,Z1471,Z1471⟩,Z2035⟩,⟨⟨(R u71 Z308 71),Z2823,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1004,Z3758,Z1004,Z1004⟩,⟨Z1570,(R Z4106 u114 114),Z1570,Z1570⟩,Z2231⟩,⟨⟨Z524,Z3098,Z524,Z524⟩,⟨Z1176,Z3901,Z1176,Z1176⟩,(R u106 Z1730 106),(R u106 Z2367 106)⟩,⟨⟨(R u70 Z674 70),Z3337,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1365,Z3969,Z1365,Z1365⟩,Z1886,Z2474⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2730,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z909,Z3593,Z909,Z909⟩,⟨Z1506,Z4054,Z1506,Z1506⟩,(R u121 (R u106 Z2096 106) 121)⟩,⟨⟨Z368,Z2847,Z368,Z368⟩,⟨Z1048,Z3791,Z1048,Z1048⟩,⟨Z1593,Z4132,Z1593,Z1593⟩,Z2259⟩,⟨⟨Z557,Z3211,Z557,Z557⟩,⟨Z1212,Z3919,Z1212,Z1212⟩,Z1775,Z2392⟩,⟨⟨(R u71 Z717 71),Z3390,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1386,Z3985,Z1386,Z1386⟩,(R u6 Z1923 6),(R u58 Z2561 58)⟩⟩,⟨⟨⟨Z162,Z2760,Z162,Z162⟩,⟨Z945,Z3642,Z945,Z945⟩,⟨Z1526,Z4071,Z1526,Z1526⟩,(R u106 Z2158 106)⟩,⟨⟨(R Z446 u42 42),Z2878,(R Z446 u42 42),(R Z446 u42 42)⟩,⟨(R u70 Z1095 70),Z3831,(R u70 Z1095 70),(R u70 Z1095 70)⟩,⟨Z1619,(R Z4148 u114 114),Z1619,Z1619⟩,Z2291⟩,⟨⟨Z599,(R (R Z3263 u123 123) u125 125),Z599,Z599⟩,⟨(R Z1290 u25 25),Z3935,(R Z1290 u25 25),(R Z1290 u25 25)⟩,Z1823,Z2418⟩,⟨⟨Z755,Z3441,Z755,Z755⟩,⟨Z1410,Z4003,Z1410,Z1410⟩,(R u7 Z1962 7),(R Z2641 u123 123)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z2805 u114 114),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z978,Z3689,Z978,Z978⟩,⟨Z1544,Z4088,Z1544,Z1544⟩,Z2198⟩,⟨⟨Z484,Z2908,Z484,Z484⟩,⟨(R u71 Z1139 71),Z3877,(R u71 Z1139 71),(R u71 Z1139 71)⟩,⟨(R u65 Z1673 65),Z4164,(R u65 Z1673 65),(R u65 Z1673 65)⟩,Z2329⟩,⟨⟨Z633,Z3282,Z633,Z633⟩,⟨Z1322,Z3951,Z1322,Z1322⟩,Z1848,Z2438⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3498,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1430,Z4019,Z1430,Z1430⟩,(R u71 Z1999 71),Z2658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2694 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z876,Z3564,Z876,Z876⟩,⟨(R Z1479 u125 125),(R Z4041 u114 114),(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2043⟩,⟨⟨(R u71 Z312 71),Z2834,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1022,Z3762,Z1022,Z1022⟩,⟨Z1575,Z4110,Z1575,Z1575⟩,Z2241⟩,⟨⟨Z533,(R (R Z3102 u122 122) u123 123),Z533,Z533⟩,⟨Z1186,Z3905,Z1186,Z1186⟩,Z1749,(R u106 Z2372 106)⟩,⟨⟨Z682,Z3353,Z682,Z682⟩,⟨(R Z1373 u123 123),Z3973,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z1895,(R Z2484 u128 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2745,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z919,Z3613,Z919,Z919⟩,⟨Z1511,Z4058,Z1511,Z1511⟩,(R u121 Z2104 121)⟩,⟨⟨(R u65 Z396 65),Z2854,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1055 u69 69),Z3805,(R Z1055 u69 69),(R Z1055 u69 69)⟩,⟨Z1603,Z4136,Z1603,Z1603⟩,(R u106 Z2263 106)⟩,⟨⟨Z567,Z3231,Z567,Z567⟩,⟨(R u121 Z1249 121),Z3923,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1783,Z2396⟩,⟨⟨(R u71 Z726 71),Z3415,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1392,Z3989,Z1392,Z1392⟩,(R u70 Z1935 70),(R (R Z2615 u49 49) u59 59)⟩⟩,⟨⟨⟨Z188,Z2778,Z188,Z188⟩,⟨Z951,Z3652,Z951,Z951⟩,⟨Z1531,Z4075,Z1531,Z1531⟩,(R (R u106 Z2167 106) u122 122)⟩,⟨⟨(R u106 Z454 106),Z2883,(R u106 Z454 106),(R u106 Z454 106)⟩,⟨(R u70 Z1102 70),Z3859,(R u70 Z1102 70),(R u70 Z1102 70)⟩,⟨Z1634,(R Z4152 u114 114),Z1634,Z1634⟩,Z2303⟩,⟨⟨Z610,Z3269,Z610,Z610⟩,⟨Z1300,Z3939,Z1300,Z1300⟩,Z1828,Z2422⟩,⟨⟨Z768,Z3456,Z768,Z768⟩,⟨Z1414,Z4007,Z1414,Z1414⟩,(R u7 Z1971 7),(R Z2646 u123 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2809,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z982,Z3718,Z982,Z982⟩,⟨Z1549,Z4093,Z1549,Z1549⟩,Z2207⟩,⟨⟨Z495,(R u121 Z2942 121),Z495,Z495⟩,⟨(R u71 Z1148 71),Z3881,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u65 Z1681 65),Z2343⟩,⟨⟨(R u6 Z647 6),Z3318,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1345 u25 25) u59 59),Z3955,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,Z1852,Z2449⟩,⟨⟨(R u65 Z828 65),Z3505,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨(R (R Z1450 u25 25) u61 61),Z4024,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,(R u71 Z2004 71),Z2662⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2700,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z896 u114 114),Z3574,(R Z896 u114 114),(R Z896 u114 114)⟩,⟨Z1483,Z4045,Z1483,Z1483⟩,Z2051⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2838,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1031,Z3776,Z1031,Z1031⟩,⟨Z1581,Z4124,Z1581,Z1581⟩,(R u106 Z2251 106)⟩,⟨⟨Z545,Z3178,Z545,Z545⟩,⟨Z1194,Z3909,Z1194,Z1194⟩,Z1757,Z2383⟩,⟨⟨(R u7 Z694 7),Z3376,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1377,Z3977,Z1377,Z1377⟩,Z1905,(R u121 Z2525 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z2751 u125 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z928,Z3617,Z928,Z928⟩,⟨Z1516,Z4062,Z1516,Z1516⟩,(R u106 Z2144 106)⟩,⟨⟨(R u65 Z405 65),Z2858,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1069 6),Z3816,(R u6 Z1069 6),(R u6 Z1069 6)⟩,⟨Z1609,(R Z4140 u114 114),Z1609,Z1609⟩,Z2267⟩,⟨⟨Z577,(R Z3235 u61 61),Z577,Z577⟩,⟨(R u121 Z1257 121),Z3927,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1794,Z2409⟩,⟨⟨(R u71 Z732 71),Z3425,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1399,Z3995,Z1399,Z1399⟩,(R u70 Z1944 70),(R (R Z2620 u49 49) u59 59)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2787,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z959,Z3658,Z959,Z959⟩,⟨Z1535,Z4080,Z1535,Z1535⟩,Z2188⟩,⟨⟨(R u106 Z463 106),Z2888,(R u106 Z463 106),(R u106 Z463 106)⟩,⟨(R u7 Z1113 7),Z3863,(R u7 Z1113 7),(R u7 Z1113 7)⟩,⟨(R Z1638 u128 128),Z4156,(R Z1638 u128 128),(R Z1638 u128 128)⟩,Z2311⟩,⟨⟨Z619,Z3273,Z619,Z619⟩,⟨Z1307,Z3943,Z1307,Z1307⟩,Z1835,Z2429⟩,⟨⟨Z784,Z3465,Z784,Z784⟩,⟨Z1418,Z4011,Z1418,Z1418⟩,(R u7 Z1977 7),Z2650⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2813,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z992,Z3724,Z992,Z992⟩,⟨Z1561,Z4097,Z1561,Z1561⟩,(R Z2219 u123 123)⟩,⟨⟨Z504,(R u58 (R u57 Z2947 57) 58),Z504,Z504⟩,⟨(R u71 Z1155 71),Z3885,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1687,Z2357⟩,⟨⟨(R u6 Z653 6),Z3322,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1349,Z3961,Z1349,Z1349⟩,Z1869,Z2458⟩,⟨⟨(R u65 Z835 65),Z3512,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1456,Z4028,Z1456,Z1456⟩,Z2017,Z2666⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z2725 u49 49) u61 61),Z35,Z35⟩,⟨Z902,Z3579,Z902,Z902⟩,⟨Z1492,Z4049,Z1492,Z1492⟩,Z2061⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2843,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1037,Z3784,Z1037,Z1037⟩,⟨Z1585,Z4128,Z1585,Z1585⟩,Z2255⟩,⟨⟨Z551,(R (R (R Z3206 u122 122) u125 125) u128 128),Z551,Z551⟩,⟨Z1202,Z3913,Z1202,Z1202⟩,Z1769,Z2387⟩,⟨⟨(R u7 Z703 7),Z3384,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1382,Z3981,Z1382,Z1382⟩,(R u6 Z1915 6),(R u121 Z2532 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2755,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z935,Z3629,Z935,Z935⟩,⟨Z1520,Z4067,Z1520,Z1520⟩,(R u106 Z2150 106)⟩,⟨⟨(R u65 Z412 65),Z2863,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1086 70),Z3827,(R u70 Z1086 70),(R u70 Z1086 70)⟩,⟨Z1614,Z4144,Z1614,Z1614⟩,Z2276⟩,⟨⟨Z584,(R (R (R Z3258 u123 123) u125 125) u128 128),Z584,Z584⟩,⟨Z1263,Z3931,Z1263,Z1263⟩,Z1798,Z2413⟩,⟨⟨Z746,Z3434,Z746,Z746⟩,⟨Z1405,Z3999,Z1405,Z1405⟩,(R u70 Z1950 70),Z2626⟩⟩,⟨⟨⟨(R u6 Z260 6),(R Z2800 u114 114),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z974,Z3670,Z974,Z974⟩,⟨Z1539,Z4084,Z1539,Z1539⟩,(R (R Z2194 u41 41) u59 59)⟩,⟨⟨Z477,Z2897,Z477,Z477⟩,⟨(R u7 Z1122 7),Z3873,(R u7 Z1122 7),(R u7 Z1122 7)⟩,⟨(R u1 Z1647 1),Z4160,(R u1 Z1647 1),(R u1 Z1647 1)⟩,(R Z2325 u125 125)⟩,⟨⟨(R Z628 u69 69),Z3278,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1318 u122 122),Z3947,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1841,Z2433⟩,⟨⟨Z791,Z3472,Z791,Z791⟩,⟨Z1422,Z4015,Z1422,Z1422⟩,(R u71 Z1991 71),Z2654⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2818,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1000,Z3738,Z1000,Z1000⟩,⟨Z1565,Z4101,Z1565,Z1565⟩,Z2223⟩,⟨⟨Z516,(R u58 (R u57 Z2953 57) 58),Z516,Z516⟩,⟨Z1168,Z3897,Z1168,Z1168⟩,(R Z1715 u42 42),(R u106 Z2362 106)⟩,⟨⟨(R u70 Z667 70),Z3328,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1354,(R Z3965 u114 114),Z1354,Z1354⟩,Z1880,Z2463⟩,⟨⟨Z847,Z3519,Z847,Z847⟩,⟨Z1462,Z4032,Z1462,Z1462⟩,Z2025,Z2680⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223197 ok2223197)
