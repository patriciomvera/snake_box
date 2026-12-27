import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit013446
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 6 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 6, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 6, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 6 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit013446
namespace Q7.Orbit013446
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
    (ports : Ports p a b c d e len = [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit013446
namespace Cert013446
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
end Cert013446
namespace Cert013446
open Q7.Orbit013446
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 6, 36, 56]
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
end Cert013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 6 36 56 = [0, 1, 3, 4, 4, 6] := by decide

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
end Q7.Orbit013446

namespace Q7.Orbit013446
open Cert013446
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit013446


open Q7.Orbit013446 Cert013446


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
private def s2478430 : Store4 := (node (node (node (node (node (lf 155653) (lf 106114751766673) (lf 15101321435) (lf 3424585)) (node (lf 1140957193) (lf 1859779) (lf 7047258185) (lf 3383707)) (node (lf 102814874558611) (lf 15906480325) (lf 811091) (lf 105564391079976)) (node (lf 11611185315) (lf 15101272277) (lf 1157564759124410592) (lf 16913031292))) (node (node (lf 4630585349) (lf 319511) (lf 8302034753247350751392) (lf 3359067)) (node (lf 10403111059) (lf 125908377182341) (lf 16040960235) (lf 13422878792)) (node (lf 990879889489084564) (lf 6510223433) (lf 974951) (lf 13423181896)) (node (lf 6912548903) (lf 6241869851) (lf 3162383) (lf 17047347326))) (node (node (lf 1122439) (lf 35738222026781) (lf 15772442787) (lf 3457381)) (node (lf 10537345173) (lf 128106595147973) (lf 139104127590573) (lf 92369177608216)) (node (lf 53328528793625) (lf 46734814781461) (lf 8389615675) (lf 116560715481146)) (node (lf 102815948431523) (lf 68725987057749) (lf 3490077) (lf 16644882534))) (node (node (lf 95118293082253) (lf 1581121) (lf 108203214782563847118798918) (lf 3506545)) (node (lf 10330320810210796666888) (lf 1679555) (lf 7449976881) (lf 102265050841116)) (node (lf 123708011454621) (lf 990910679573217428) (lf 141304358887647) (lf 16644571200)) (node (lf 401455) (lf 123709890928797) (lf 3326269) (lf 401455)))) (node (node (node (lf 1204357) (lf 417827) (lf 140202699612319) (lf 3195211)) (node (lf 10805715085) (lf 55531042054213) (lf 136904835916005) (lf 10469212167)) (node (lf 981871590655615122) (lf 15906480269) (lf 2023651) (lf 13892911144)) (node (lf 125905692598437) (lf 16711950553) (lf 3252619) (lf 125357748158536))) (node (node (lf 10000375941) (lf 1581209) (lf 9445746396616225063072) (lf 3318163)) (node (lf 46730922074131) (lf 1630279) (lf 15772442795) (lf 15033171975)) (node (lf 1302559) (lf 1728595) (lf 17114783975) (lf 15033794656)) (node (lf 1035923583082487942) (lf 14967087323) (lf 3326223) (lf 16644735060))) (node (node (lf 1122313) (lf 1423172670715281436) (lf 59930162274341) (lf 3408231)) (node (lf 117108525670533) (lf 128107668906121) (lf 1067481769849749676) (lf 13087473688)) (node (lf 35736342732817) (lf 102762089264516544363790356) (lf 14020088513050675347516) (lf 16644522042)) (node (lf 129205167055019) (lf 68725987057693) (lf 3408169) (lf 17047683198))) (node (node (lf 918828891648401540) (lf 12953460897) (lf 128108608643271) (lf 3252619)) (node (lf 10330573015638421438472) (lf 1925315) (lf 1657385142991847472) (lf 109961632350236)) (node (lf 2617548835) (lf 14967054535) (lf 140754603065566) (lf 13423370312)) (node (lf 16040468655) (lf 139103053717709) (lf 3408193) (lf 16040468655)))) (node (node (node (lf 1335431) (lf 1466515) (lf 106389051217826615441096736) (lf 3342667)) (node (lf 14027071633) (lf 97926090784102505085681668) (lf 136904835915945) (lf 1409159)) (node (lf 85837127663781805736230924) (lf 909391) (lf 1859763) (lf 126455112319016)) (node (lf 15369347237) (lf 136904298930389) (lf 3350935) (lf 14227767375))) (node (node (lf 13221666949) (lf 2039961) (lf 6778806307) (lf 3440993)) (node (lf 46730922074117) (lf 8486430125394151096454) (lf 68726792478821) (lf 15436144742)) (node (lf 10805829787) (lf 1745107) (lf 16712130793) (lf 16912842876)) (node (lf 10920940892388331929636) (lf 14698569883) (lf 3424537) (lf 126458870415456))) (node (node (lf 40134926082057) (lf 532511) (lf 107598678058756990325784612) (lf 3539303)) (node (lf 1237015) (lf 8560262138234951729288) (lf 8523735143) (lf 123155503644696)) (node (lf 53330676293657) (lf 102762974726248130400518164) (lf 14020088509751603462204) (lf 13087801408)) (node (lf 95119232770189) (lf 123709890978005) (lf 3522857) (lf 95119232770189))) (node (node (lf 647215) (lf 1597507) (lf 9076870068535266394278) (lf 3375485)) (node (lf 14563942553) (lf 5436448781) (lf 958563) (lf 123155772080156)) (node (lf 11476983971) (lf 1108004269683425430) (lf 141304359002305) (lf 15033983072)) (node (lf 1450033) (lf 9298167940976811344076) (lf 3522881) (lf 1450033)))) (node (node (node (lf 873787397950718084) (lf 1466517) (lf 12986944727638820388896) (lf 3424597)) (node (lf 10134659219) (lf 117111478853765) (lf 1117020816129425576) (lf 12886007872)) (node (lf 121506572230797) (lf 1958095) (lf 8389566549) (lf 12483657786)) (node (lf 2751782947) (lf 136904298930377) (lf 3178761) (lf 2031823))) (node (node (lf 73735) (lf 12550815898) (lf 15772459235) (lf 3539297)) (node (lf 10537312403) (lf 99135754491495030974873608) (lf 139104127639781) (lf 16912539772)) (node (lf 14966579351) (lf 1728659) (lf 1153058410315186392) (lf 13087752250)) (node (lf 1342104577880973346) (lf 68725987057755) (lf 3195163) (lf 126459138850916))) (node (node (lf 6198790635083801870468) (lf 1040443) (lf 1044961022799544484) (lf 3408241)) (node (lf 1253401) (lf 745551) (lf 140203773452463) (lf 138548666662936)) (node (lf 123708011454623) (lf 121510599237829) (lf 16980476124) (lf 116561118134336)) (node (lf 1062946280693907620) (lf 121510733455517) (lf 3408183) (lf 1062946280693907620))) (node (node (lf 1433745) (lf 811075) (lf 57731273498665) (lf 3473789)) (node (lf 10404369013426501156891) (lf 14027432133) (lf 974931) (lf 138548935098396)) (node (lf 1351717) (lf 53332287332425) (lf 141304224751841) (lf 15436636262)) (node (lf 4362477609) (lf 69825498701915) (lf 3211591) (lf 4362477609))))) (node (node (node (node (lf 286725) (lf 864788446912512144) (lf 17114603743) (lf 3457353)) (node (lf 5435957261) (lf 1613893) (lf 7047258153) (lf 3408255)) (node (lf 120409073885339) (lf 13758931085) (lf 811059) (lf 13087604776)) (node (lf 125905692565667) (lf 14564368585) (lf 1157564759124213952) (lf 17046683715))) (node (node (lf 4630814725) (lf 974871) (lf 9445746397716005191840) (lf 3162463)) (node (lf 14161240211) (lf 7822338331541218279556) (lf 15906726115) (lf 1105999)) (node (lf 990879889489084556) (lf 5436416017) (lf 17114800375) (lf 1409103)) (node (lf 6912598055) (lf 6376087635) (lf 3211535) (lf 123159530176596))) (node (node (lf 1237127) (lf 68723839311931) (lf 8634112179769926238370) (lf 3506533)) (node (lf 10268876933) (lf 110514274869385) (lf 130307497500845) (lf 11543969816)) (node (lf 18143888220177) (lf 51133264076821) (lf 8523833435) (lf 123157785346106)) (node (lf 129204227498147) (lf 53332555767837) (lf 3522845) (lf 138553901154406))) (node (node (lf 95118293049477) (lf 4362575921) (lf 108203214782563847118798886) (lf 3539313)) (node (lf 10330573015638421454868) (lf 1794253) (lf 7315726417) (lf 105563585773596)) (node (lf 123708011454609) (lf 972894631594852500) (lf 1153061708850118878) (lf 138551351017536)) (node (lf 7449485359) (lf 139103322218701) (lf 3277119) (lf 7449485359)))) (node (node (node (lf 1335429) (lf 417811) (lf 9371954918371161129118) (lf 3244363)) (node (lf 10805715081) (lf 46734143692805) (lf 128108608659657) (lf 10470088732)) (node (lf 981886983952621714) (lf 663631) (lf 2023635) (lf 116559507521576)) (node (lf 11342749829) (lf 16711885001) (lf 3260675) (lf 16644636744))) (node (node (lf 11074117765) (lf 2040001) (lf 1859683) (lf 3342687)) (node (lf 46731190509587) (lf 12027628456416746422278) (lf 1941613) (lf 15033491552)) (node (lf 2214846487) (lf 6107603027) (lf 2089207) (lf 15302230116)) (node (lf 1384489) (lf 14832853203) (lf 3358995) (lf 138552693194836))) (node (node (lf 22541666164741) (lf 1423205656265465914) (lf 107598678076773038304280644) (lf 3424615)) (node (lf 14295474325) (lf 8560262142083443769540) (lf 1957999) (lf 109961363914776)) (node (lf 53330676293661) (lf 102762974726248130400632852) (lf 14020088513050675216444) (lf 138550948364346)) (node (lf 1053937981860438178) (lf 68725718556749) (lf 3424553) (lf 139654889193596))) (node (node (lf 139271) (lf 17248559281) (lf 131407277777095) (lf 3449251)) (node (lf 88520954929301) (lf 1925339) (lf 1657384043480219696) (lf 10469629980)) (node (lf 87650737709102135901454371) (lf 1108007568621060294) (lf 140204243271902) (lf 1597519)) (node (lf 11745452199) (lf 121510330736797) (lf 3440961) (lf 11745452199)))) (node (node (node (lf 1335443) (lf 12550824099) (lf 12986944728738600517664) (lf 3277139)) (node (lf 7674638256168252833928) (lf 97926681079912863791333380) (lf 128108608430249) (lf 12482723847)) (node (lf 88521223397525) (lf 1712335) (lf 1728691) (lf 16644374568)) (node (lf 125905692565637) (lf 123709622493337) (lf 3482023) (lf 15033172047))) (node (node (lf 13221798021) (lf 136352328122520) (lf 7181492323) (lf 3473761)) (node (lf 46731190509573) (lf 1646665) (lf 8389501029) (lf 2031623)) (node (lf 10805829783) (lf 14698586323) (lf 17249018089) (lf 17047060606)) (node (lf 10920940888539839889416) (lf 999920078253867162) (lf 3473689) (lf 16644833376))) (node (node (lf 79791760533807327459983364) (lf 1040449) (lf 107598678076773038304034852) (lf 3506539)) (node (lf 1677910035) (lf 8560262142083443769480) (lf 7449927727) (lf 125354526933016)) (node (lf 53330676293649) (lf 121510330785989) (lf 140754468831452) (lf 109964048269376)) (node (lf 130303739125925) (lf 139103322218715) (lf 3244331) (lf 130303739125925))) (node (node (lf 9961593105864873607174) (lf 565315) (lf 9076843046387410583718) (lf 3391869)) (node (lf 1269787) (lf 7315497029) (lf 958547) (lf 125354795368476)) (node (lf 12013854883) (lf 1108007568620961942) (lf 141304358969569) (lf 15301640259)) (node (lf 3288719401) (lf 8265136760400524181660) (lf 3547567) (lf 3288719401)))) (node (node (node (lf 1089541) (lf 1351829) (lf 141302345490593) (lf 3473749)) (node (lf 10403094675) (lf 125907571875973) (lf 1049465172316979368) (lf 1597447)) (node (lf 88521223348365) (lf 1712209) (lf 7852564565) (lf 12886310976)) (node (lf 56627600613411) (lf 136903761928345) (lf 3178765) (lf 16912449615))) (node (node (lf 188423) (lf 12550750362) (lf 15369789603) (lf 3375461)) (node (lf 117108525670547) (lf 99135754527523827993837576) (lf 130307900350637) (lf 17046683655)) (node (lf 1318945) (lf 14698569875) (lf 8523849851) (lf 109963645616186)) (node (lf 1342130966965370923) (lf 68725718605909) (lf 3326235) (lf 16644866148))) (node (node (lf 1207006482650996740) (lf 1040431) (lf 1062975421309026468) (lf 3441009)) (node (lf 18143619768341) (lf 876623) (lf 1076488969238724782) (lf 139648178307096)) (node (lf 123705863938201) (lf 121510599237781) (lf 2089087) (lf 123158187999296)) (node (lf 1062946280693907596) (lf 139103053766813) (lf 3473719) (lf 1062946280693907596))) (node (node (lf 1433759) (lf 1614019) (lf 7047274569) (lf 3506557)) (node (lf 10404369013426501148690) (lf 14832771277) (lf 1007715) (lf 139648446742556)) (node (lf 55528088969251) (lf 53332287332377) (lf 141304224751809) (lf 2031683)) (node (lf 3288670225) (lf 69825498701855) (lf 3227975) (lf 3288670225))))) (node (node (node (node (lf 9518817198302440767492) (lf 1466419) (lf 15101321375) (lf 3490121)) (node (lf 3288473609) (lf 46734412161093) (lf 57731139051561) (lf 3441023)) (node (lf 102815008776339) (lf 15906611405) (lf 679987) (lf 109962437656616)) (node (lf 15369281699) (lf 16711885013) (lf 3195139) (lf 17047249022))) (node (node (lf 10000343173) (lf 1396180759026647062) (lf 9445746397716005126304) (lf 3244383)) (node (lf 7748434236364146507923) (lf 8412634141899923931268) (lf 15906726059) (lf 1695879)) (node (lf 990878240020267148) (lf 6510223377) (lf 16712130791) (lf 1695916)) (node (lf 127005338427555) (lf 6376087579) (lf 3244303) (lf 125358553464916))) (node (node (lf 1368199) (lf 68723570860061) (lf 1876069) (lf 3539301)) (node (lf 14295441557) (lf 128107668906183) (lf 139104127393965) (lf 102264782405656)) (node (lf 35736342732825) (lf 51132995510293) (lf 2072701) (lf 125356808634426)) (node (lf 129205167038635) (lf 68725987057741) (lf 3506467) (lf 139653412798566))) (node (node (lf 112710479093893) (lf 4362575905) (lf 108203214755541699262988326) (lf 3359091)) (node (lf 10330573011789929414664) (lf 1925325) (lf 1657385143260479568) (lf 10469531676)) (node (lf 8265006124671624741008) (lf 990909030104334484) (lf 140754603131118) (lf 139650862661696)) (node (lf 11879702699) (lf 123709890863261) (lf 3350935) (lf 11879702699)))) (node (node (node (lf 1597573) (lf 1532083) (lf 1843297) (lf 3260747)) (node (lf 14026940553) (lf 55531042086981) (lf 128108608659625) (lf 11275395112)) (node (lf 1286173) (lf 647239) (lf 2023603) (lf 123156577386536)) (node (lf 15369314469) (lf 16711884953) (lf 3285391) (lf 138551887888456))) (node (node (lf 13221601413) (lf 1384601) (lf 6913040483) (lf 3375457)) (node (lf 15944596496389) (lf 12027736546106338197510) (lf 7315742821) (lf 15301640199)) (node (lf 253979) (lf 5704933395) (lf 2023655) (lf 15436447846)) (node (lf 26940786647049) (lf 14832853147) (lf 3375385) (lf 139652204838996))) (node (node (lf 22541666230281) (lf 532539) (lf 107598678076773038304280612) (lf 3457383)) (node (lf 14295408773) (lf 7969930299079227113608) (lf 7449960551) (lf 10201194520)) (node (lf 35736342700049) (lf 102762974708232082422267924) (lf 14020088513050138345532) (lf 139650460008506)) (node (lf 1053944579064422562) (lf 68725718556701) (lf 3457321) (lf 1053944579064422562))) (node (node (lf 647185) (lf 17248559265) (lf 131407143526599) (lf 3187075)) (node (lf 10268893333) (lf 1053962173398220994) (lf 974965) (lf 13892812828)) (node (lf 11208532131) (lf 999917878626533526) (lf 141304359002361) (lf 14228676692)) (node (lf 16040452267) (lf 139103053717661) (lf 3473729) (lf 16040452267)))) (node (node (node (lf 1597587) (lf 12550824083) (lf 12986944728738600452128) (lf 3375445)) (node (lf 1204243) (lf 117111747322053) (lf 136904835899593) (lf 12483354682)) (node (lf 88521223397517) (lf 1695943) (lf 135255098540210) (lf 138549740404776)) (node (lf 15369281669) (lf 136903762026697) (lf 3514795) (lf 15301640271))) (node (node (lf 7231862348606289805445) (lf 1531963) (lf 6913024035) (lf 3490145)) (node (lf 86321931657363) (lf 48933703852101) (lf 7315693645) (lf 2031751)) (node (lf 10671579287) (lf 14295916691) (lf 17249018073) (lf 105565599039546)) (node (lf 10920940892388331929608) (lf 1810525) (lf 3490073) (lf 138553498501216))) (node (node (lf 79791760605864921497911300) (lf 483375) (lf 1062977070778040516) (lf 3285391)) (node (lf 2080579607) (lf 8560262142083443753096) (lf 8523735087) (lf 126454038577176)) (node (lf 106113677910173) (lf 121510330785941) (lf 17181941996) (lf 12885549120)) (node (lf 130304007577741) (lf 123709890977949) (lf 3309867) (lf 130304007577741))) (node (node (lf 1187975) (lf 581699) (lf 1908841) (lf 3416479)) (node (lf 32437673631771) (lf 5167947789) (lf 958515) (lf 126454307012636)) (node (lf 15235113123) (lf 1108007568218308758) (lf 141304358969537) (lf 15302418532)) (node (lf 4362477615) (lf 9298167940976811278492) (lf 3195205) (lf 4362477615)))) (node (node (node (lf 872488965) (lf 11946721428) (lf 141302345441441) (lf 3490133)) (node (lf 12013707411) (lf 125908377247941) (lf 1117020816129196200) (lf 1105987)) (node (lf 121506572181645) (lf 5436448841) (lf 8523800679) (lf 1409091)) (node (lf 3154452519) (lf 9150593986187708924056) (lf 3195149) (lf 16913129596))) (node (node (lf 319495) (lf 102816283967642) (lf 15772475619) (lf 3391845)) (node (lf 14295408787) (lf 99135754527527676485877768) (lf 139104127639725) (lf 17046757502)) (node (lf 18144022470681) (lf 1744981) (lf 8389615723) (lf 12482895930)) (node (lf 96218878664867) (lf 68725718605853) (lf 3391773) (lf 138553766936676))) (node (node (lf 86321394720901) (lf 1040415) (lf 1062977070777794724) (lf 3457393)) (node (lf 13745439023113) (lf 876635) (lf 1144045712696787118) (lf 92369446043676)) (node (lf 106113677893777) (lf 121510330671253) (lf 8523833455) (lf 125357211287616)) (node (lf 1062944631225090188) (lf 123709890928845) (lf 3506487) (lf 1062944631225090188))) (node (node (lf 927837191354318982) (lf 1630403) (lf 7047274537) (lf 3539325)) (node (lf 102815008792731) (lf 15906513101) (lf 1007699) (lf 11544100904)) (node (lf 55528088969221) (lf 48933972287513) (lf 141304224555201) (lf 2031811)) (node (lf 4362477585) (lf 12913153249393756454942) (lf 3342663) (lf 4362477585))))) (node (node (node (node (lf 1106053) (lf 483379) (lf 17114587355) (lf 3539273)) (node (lf 5436088337) (lf 55530505183301) (lf 7047028777) (lf 10201653272)) (node (lf 120409073868947) (lf 14832738445) (lf 111830139851395718072385586) (lf 11274936360)) (node (lf 11611218085) (lf 15101272265) (lf 3227907) (lf 13422420040))) (node (node (lf 11074084997) (lf 1581225) (lf 9445746397715736690848) (lf 3277151)) (node (lf 1220629) (lf 8412670172895966150788) (lf 16040943787) (lf 14228185172)) (node (lf 990879889489035404) (lf 941365585509941392) (lf 2040055) (lf 14228488276)) (node (lf 783718705347707014) (lf 104576584825608357357961242) (lf 3260687) (lf 126458065109076))) (node (node (lf 1630343) (lf 68723839311901) (lf 64328745918501) (lf 3359079)) (node (lf 10537312389) (lf 128106595147913) (lf 1135037413930598604) (lf 105563317338136)) (node (lf 53328528777241) (lf 102762974726248130400632900) (lf 14020088513050675347548) (lf 126456320278586)) (node (lf 102816082649251) (lf 53332555702301) (lf 3375401) (lf 16913465468))) (node (node (lf 112711552966797) (lf 1441187618913386528) (lf 108203214782563847118569510) (lf 3391859)) (node (lf 10330573015638421454856) (lf 1794243) (lf 1657385143260479536) (lf 13087506460)) (node (lf 1335331) (lf 990910679573102740) (lf 140754603131102) (lf 13422362691)) (node (lf 11879702695) (lf 139103322218653) (lf 3375425) (lf 11879702695)))) (node (node (node (lf 1204359) (lf 1466531) (lf 12986944728738600517712) (lf 3293515)) (node (lf 11879587985) (lf 55531042021381) (lf 136904835915977) (lf 1409031)) (node (lf 85837127663781805736280084) (lf 778319) (lf 1859795) (lf 125355600674856)) (node (lf 11611185285) (lf 123709622493385) (lf 3326211) (lf 139651399532616))) (node (node (lf 11074183301) (lf 2039977) (lf 7181475939) (lf 3408225)) (node (lf 46731190542357) (lf 15503794375) (lf 8389501035) (lf 15301927012)) (node (lf 6375596059) (lf 12470404363979179180050) (lf 17249018103) (lf 2031788)) (node (lf 10920688686960707141640) (lf 14967070875) (lf 3408153) (lf 125359358771296))) (node (node (lf 40134926016521) (lf 532527) (lf 107598382910851810972958756) (lf 3506535)) (node (lf 7822122132367603810436) (lf 8560226109437932765320) (lf 8523735147) (lf 116558433779736)) (node (lf 53328528744465) (lf 102762974726246480931749908) (lf 114852565098911132447113276) (lf 12885450816)) (node (lf 97318390292645) (lf 68725718491165) (lf 3506473) (lf 97318390292645))) (node (node (lf 647199) (lf 140750441808032) (lf 9076870068535266394310) (lf 3219847)) (node (lf 14563877013) (lf 1679437) (lf 1007733) (lf 116558702215196)) (node (lf 15235063971) (lf 1108007568621060246) (lf 141304359002337) (lf 15033172035)) (node (lf 16040452263) (lf 139103053652125) (lf 3506497) (lf 16040452263)))) (node (node (node (lf 1597603) (lf 1466533) (lf 12986944728738332016672) (lf 3391829)) (node (lf 82814444134824463330082835) (lf 125908377215173) (lf 136904835899561) (lf 12885426183)) (node (lf 86322065875085) (lf 1827023) (lf 8389566565) (lf 139649252048936)) (node (lf 1368103) (lf 119311307448473) (lf 3547567) (lf 2031695))) (node (node (lf 1105927) (lf 12550815914) (lf 15504023779) (lf 3514795)) (node (lf 10268876947) (lf 99135754527527676485877828) (lf 8389501005) (lf 16912449543)) (node (lf 14966579355) (lf 1794259) (lf 16712016089) (lf 12482797626)) (node (lf 10920940892388331913224) (lf 53332555817045) (lf 3522841) (lf 139653010145376))) (node (node (lf 110511187435657) (lf 483359) (lf 1062977070778040484) (lf 3375473)) (node (lf 711652314142883974) (lf 647245) (lf 140203773485287) (lf 16644243480)) (node (lf 123705863954589) (lf 117112149942421) (lf 17181941980) (lf 13893107776)) (node (lf 792728653582860428) (lf 139103053766869) (lf 3359031) (lf 792728653582860428))) (node (node (lf 1302673) (lf 680003) (lf 7047274597) (lf 3441021)) (node (lf 50031738724379) (lf 7315496973) (lf 1007735) (lf 16644276252)) (node (lf 8338730055520019054755) (lf 1777753) (lf 141304358772929) (lf 15435874371)) (node (lf 35737416572945) (lf 1826911) (lf 3227973) (lf 35737416572945)))) (node (node (node (lf 2483101701) (lf 417831) (lf 9445746397716005191888) (lf 3539285)) (node (lf 14161191059) (lf 117111747289221) (lf 109412288176133265261609002) (lf 1597575)) (node (lf 720662262378037388) (lf 6510223437) (lf 1040503) (lf 1597612)) (node (lf 56628003282983) (lf 6376104027) (lf 3326221) (lf 17046683727))) (node (node (lf 581639) (lf 102816283967642) (lf 15504007331) (lf 3424613)) (node (lf 86321931657349) (lf 99135754527527676485861384) (lf 139104127590605) (lf 85772107743256)) (node (lf 35736342749213) (lf 51132995625029) (lf 8389615707) (lf 13893058618)) (node (lf 102816082665643) (lf 53332555767885) (lf 3440925) (lf 139653278580836))) (node (node (lf 95117487743109) (lf 11732696719620588290078) (lf 1892455) (lf 3482023)) (node (lf 48929945346069) (lf 12175328519692063703106) (lf 7449976913) (lf 11544002588)) (node (lf 123705863938193) (lf 990910679573217476) (lf 14093884496544902529118) (lf 126456722931776)) (node (lf 1062946280693858444) (lf 139103322218709) (lf 3277117) (lf 1062946280693858444))) (node (node (lf 1187857) (lf 1728707) (lf 57731273269289) (lf 3359103)) (node (lf 120407194837147) (lf 14832738501) (lf 1007667) (lf 102265856147496)) (node (lf 11342749859) (lf 53332287234073) (lf 141303956119745) (lf 16912449603)) (node (lf 106114751783085) (lf 12913288357382577569822) (lf 3408201) (lf 106114751783085))))))
set_option maxRecDepth 524288 in
private def p2478430 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9d415542ed8d3e0bb200bc01705d9003600682ec802b005417640198ee2006232ec7810031195636480188ca71df400c464d8ea2006231bc779003118a637380188c471dd400c46218f0a0062309c7030031183e38f80188c0b1da400c46038ed600622f2c69b00310b9e173801884fb09f400c427184e2006213fc27f00310b86170801884f709ec00c4281850200622c7c5e50b1d17862f285e08b7717942dd459f8bca167a16fc62905bd001632a80048bf719a42fd45c18cde17022c2c66f0b0917d633785f48b3b19bc2ce40738cda01ca2f9c66d0c4517462f985d08c0319ac30045078cea141a2e2c6370c0916ae32f865c8b4b197c32645a18cbe180a1d3c681074d025e34080968a0f199c283449f8ca6127a1d3c621074d0cbe309832e85bf183c16f416b8b8a05aa04bc5ab012d01ce2d080728b17169403940058b1600122c7c58f0009097e0fc825e90eb00ec45048618a3621d2412c3791111207e412881e80ab00e402a48558a3621ea425c52d10a9068e29081a2906b0e2c43043ff8a32212a1fec20f10690cbe13b832e852709cc1494327861e0ffa189c30f07f90a46139829080a700e402942ad807e0ab2155c03f055507a618c81e8854709ec1514059808201620d4c313064d035e02180d6808b01140d444db8632136a0d3c045034d102e18b840a854b09ec15244dd863213720b7c28102dd110e1408442856309f415848bd83da22f2429c31710a5028602180a091c71344470c42d08c5237e451854a91bb14b4157846e8b4f169c03945858b0a001246dc1c303b11996340866491b3070411b48d7838605da46ac3a90acd234e182830703b5234644d854a919f071411b434186820d1a466c4d70ac9142e26584e886e70684268846686db0db428583728bc714b4157837284bf07cc0fd825f0bc601ca2d3c6550b4d232e1d68238854f09ec15343418a020d0422848c98506029c1a748c787560ea41b548c585fe0bec16548c385d60fc2460c32109d522fe06883f706dd22f625381ca9177040409045f78cd217da45cc0d301c922de294843f0a2922d623287d70b8d22ce2a088b18792152a308c61105bd22be1988362909f088407044f589ea213a456c20d043921f6073886704cd217e216847910be21f422648ab86620e0c1b048a986c6144c10e48a78c621062452c51907820d2a451c4fd0695228606a80d30b11227e0288321057d22761fb8374913721441a548998fea13aa44bc20103fe01f244ac6410895224e0a384189057151c320c82b0c81208e1bf88828c1b0dfc30645b5904616d22dbc517096615222d8c66b0b61165e2cb85b68b47168c0394891826e042a447c48f0a71173603381dc8b27164c2e647d58faa06da2e5c66b0b9522360c8821c91170c0c22d4889815e1832442c8850f91221e2bc87b68fab1f542e54885845e1c5a441c3210831182e30582de9103173432f85b28fd303a430bc7e90c2d21fe262873290fb18f42e4487b85121204229487986f605440714877878621ca43ac4510a020d32439c37905120d22306c1470c1921c624a853890df0df4306c05101d1163616f858d0c1921b603381de90d718dc2da486985361162433c7d50b61219624383210579218e21b852d055e122c23948618a4a123c42a485f88f206840d8485d82a21f6c2a445e38b4e19542f1485b811e01f242cc437052e122c22c41e9811e07a403e485784720ebc2b54855855e20bc287847290a704dc1d7840a90a319dc30cc66b0c31213e27f854a909b0a5c22a484b86560eec1a7484989a21392423c2af06e9182621d84568b83182416f45958b2a1702422c56d0aad210e2b78841880614ac2b3483f84b21d9241ec33106c120ee129874c901b0f0420c4647901a191a41cc5230ada14e241bc1c103b120d60c0821c90670644418c4c108ad16f633a85bc8aa70c0417f8552905f0abc2968370905b13f42a5482b8cbe19e2414c29708b1209e00c882584f609f416848238c6e19ea2e1c5970b85208632c863d8cea18f240fc2d305a20be4153481d8a560dba2dcc66f0b71206e20c87fd8ffa185a3eec7dd0c791db6260855487371db400c439787360e5c3d44819866a029231fc66b0c7d1ce639c86950031205e118822d0e25205629284890a7104d63c681350aa9204e21d8458902304dc084480f88761452406c6810cad202e26984cd101301cc16f85a30cde1822403c2eb07e920161f0836090030e44400480387da155a400c3df06c11f6e3ed82668fff17bc31ac6370c6919ce33987fd8cea18ba3fdc0d10ff30cc41b847f7866214523fac7d90cb1192e335864a8cff1a0433f413589821c82050c1350142035a3f9c14504cd1fc6198836e8fdf0ccc28a47ed8342118a3f5c33106d51fa633a85ae8fcf0f342a546658cca141a02ac07300aa168433685988fcb032c10e47e38a42118c28182248fc301840ef45a98bfa164603985910b511f7e1e484128c3b165430e47dd8cea17a23edc5e90fb319d433947d78d02191a2ebc6810bad05be0b784428fab19ac2f54589800a01cc2c2866f0b45161e00285890b0d1f4e32f86408fa30cdc1ba45f18b2e17c23e7c6750c2d13ce00282df0b0e19a4305435182be055c03e42e985d200621a4c34909e60d420d1c1a309a6118a1e3c31f078e10623e6c29706bd) (ReplayFast.packedGroup 6 0x8c4362480184a61d34291856d0aca12842aa449185061d244d487450a2e1d2c40087430e7626b44d58361076a120424889b18af615b441d873489230c842928539092208ac11886ff0e6a1b14028815106fe0afc20c89af8b4218ca47fc1f911fd26b63a489a90d2a0ab4293838506d60dc41b0813905fe0a94004823101ad12fe39f84b9097e1daa4d4c9a9135608742898211041e0d8c150873893570e143a449a983221c623eac7d504cd269e2898360934b0fa43b5489b8a3202bc1e6889b12b1268e29383850fd526862d880e88c9b19d4326899f842623624cec6350c9d16760fc81a10a4216b42d985d70fae164c0d181b5009a21d4112899104a2168a096c10f022204b402d859d0b45266e2018568933321ac31a80e3117e104a4cbc5011221265609980d6932700c415240ad809602b407449918412082c2c2498f818a22b24c6c29708b2143c1b1498b8a8e14f429f861093131f6c2a8496d86420df40288519096625b414484fb0896246415f49878a4206842318985899615924c1c5b10c61259628b84b312c926060bc81ae92c3146405783cd12c225624bfc52508e611bc4bec1ef034d25ee29383890a711a761448485089614041a3400b8a4a10dc239846f09b2069c005816d121e1a7422c495f8dea031c4af4979817208724bbc51906f60f044b0854692eb168430d47f383f21fca4b7c51912b219cc4b749738422083c314497186f60c940a7880c81eb03d409e810e92df0df419081471019202e27584e7064a0c7c405496d86f612cc2418051051214641e0832112d7151c15f86010ced25a61bd88a492cf095c12a858a92cb150412181f910b9258e19d82110a29258633b861906911dbe3c9876e92bf1bd405c862081bb066406e822492bb086c0ef495b818e02e41cd49598a8209143f3412b825603924abc42f0895182e30584310b0d255634486e51011254e11081b492a3170449e494f8d761e0c404476f8d521dbc404494d83ee0534133414182820354073494b8de202e4063801892930f2c4a3c4b70a8d25160118292927710c449d4773886e122c22b4277923e09dc40447238e461a3c38e88088d5b1e543b986ad1011250e19b8514908f14b4423494188760a02494c43b08b5163e025817d036d05a60db8169036912b64928929096a1702224c4b5095a1124308858f065a02a41a6479d8f3a005c00680150c9924fe026814301d124f612e825b0b4524ee0bd844c927301340a680e88363065c0bc81b090db06044368016803f06c400f81b4926f0edc2094935886a119201cc03b0072039a499c30b062213a2498c27f05021452179c2f30691008e0258023036d09de13b8273069924be19583b707f20e9a496c311061e157a494c92508a60a342e047098e1224a2495c4c10ab124a60068017002a180a40cc1f902a220641334905828e0f0c1908904924f134428e855e924b12b4217844c92470cac1db834a80f7133c25684e680ef01ec03b820291eb1d5c47a492188ea113442a842d0ea6123c3af4769801a1da248fc03b0072039248ec475092a122439d874709a21e0248dc0af0786245c41249198c7a17fa48bc5af0f9e21ca48ac151028a1bc2489c52711d51e0619084e90cc6196c33085970f01241648284e892230dec05783c30695243e21b848908ad2436009800b019d20662f786350bd618042d88818920b198431a841891e310dc2d085ab09d613a425584cb08aa11bc14182a9056d1dd63ba88f11209242629081a108f22422485c6010cb524262168464920f0e2c43849058f8e08ac3b148f18eea23c438187488ed700343b548f18eea23c43b082590f9215c42ab46e7801a1b9a481c3f907f62022480c04d029e03a247fc051090e06da47ec0e901c6013443a48f18eea23c247dc04b0365025e19680d3012d1e16006878491f30cb41a548f78af615b43b248f5802e0054006862291e715ec38d48f18aae23be2bd856d107d23b606380b90c5123961b683710ac22392475c48f11d30e2c29c48e7881a160a472c50f08dd229e063812691430c7c404488987ee0aa41b6487b8a4a223a40cc1510ef91e1600a80170bc91e0630086350efb0dec0288487064221bc15f834508311a860a383c306f61a84412477584c21dd41194779849a1b123bac24d0e96155c3b8c56d10751dae00b80150e711da600b80150c251d4612687408e3f01441bf88648d4f0674353470384561cd2373c017002a18a2364c57b0af21d6a35cc22b0e351abe30a862d06921064141831b05a91a9e0cc88748d4b0a2c1a446a1864216c445345a9861a16a413a469f88b2115c34ec30105451a6e12687188d2314a426b846e8d1707d4343c4af10111a0610a88cf002919d610a8101047119be1b6836f0a5a0ab2336c4390a2919ae10a821305cd19a6182830106c9199e10a88188cbf12cc387465d8aa215241de83cf0a7a182a329c3ad0ca6084c11e46558a260d92329c2e7020e085411e4107820e0b9a00cc6ab0031193635c865c8c6f1a1c32a46298d6a194a311c6990c990e6e353839a8c431ac431b46138d1618a2307c6af0c45181635e86208c071a3430945e58d22183a18ac6a10c090bb635282ec85631a8c3014037806e179213ec04704f909c634e8270855b0c541584275861a09d2155c30d055509d613a82ac8557)) (q (ReplayFast.packedGroup 6 0x1a4c39b80e701d2034411082f90a061d1c23e8435085219442324503855e2392271c9ab040a002c39d82530e9a008c3a1837b02a2148c37f874b03ee01344b886390b2e10a4073847d01a21d1c1c582af11ca244a248c98104390e864d5820500161cec129874d00461d0c128824f0dfe1d2c1b486930e6e1cf42ee863512e205441bd83c10bba18d420c81690bb6164c2ec87d90f9e168c2c885f503f20c7c4c584b3095e138c2e0894507460d1a18ec37b0a0a08244c882f900961fa44b4421f895612cc304874482d305440a6c37b0782104a011c5230732008a005c1f9001503e619883850a4e268c3fc890302720d841d4840a8017121c4d5820500160dfc3a1897b0ae620ea06dc0cb1009002e0058741070a094c3a685231356014410286ff0e9614e42b9874302a20c842ce8429095612cc31c87450e3210640c8849108ad002e4d580510dfe1d2c34987370e7a093c12982510e9a053431c86630016168c191897109d21d0c26585731335002e39e87370d2626ac028814d0c72181c129874d040a002c0da85cf10d603e406d80e702a205a206dc9ab01b61df40b4c7430ae625ea07cc523135621bc0a887430712008e2b98538801716e439e87370d2626ac028814d0c3e181c129874d04a20cf415981ab0dfe1d2c1b481a10332088410f874705f203942d685b30b2623fc07c858502fa008c3a282bb0552002a07cc32d012e0d2c1d083cd01f10536128824f0b2e174421481b502d2053411085a301ca0be605480b10b0908164d586ff0e960da434987370e7a11d41028747091e122439d874500a212cc0fc824f04a609443a685030dc216743a182f90e820df414485a5063a0c8c2d185f90b2e17440da81690b1e08842c28695815203922fcc2890c3e191434e8957077620222d2c4eb12160afa2cec1f900a20dfc0a8832109d6152633184298b2e17444a980e685f3149439f86950ae60e441f080cb100a0d9c199856509ae13643b5835105f210a2281c1f9028a091c4c487f3077a0f3c2f485ed0fb216ac34584eb0646202227fc991044908160d0852108be11d44d5869503f2081439d82ad00a206d42e385cb0bae196c129874d0a92140c11280d109fe132c3fd874308060e241b64549935607e423a81a1040a1cec02881b50b8e1f5c129874d0a42118c26584ff8a4614cc2b2420583f20684290847513561bfc3a583690d261cdc39e82b3092a1d14259842d10be05e40be817b0b3a093c12885a50bb619e42fc8225040a13fc4c885490b460994026821d014e03822fcc1a10a42034c43a8585009a17e40da82ab1169169624a8745085a1bfc3a584b303f20684290847506d2164c3e985a50b5606d4225846509d6012414182a9063614dc16649198896246415b49c18a7e152a4dfc7cf068d21262a387f5109126f61da8360913322642a849b9889613ec2a3468b895e26e20fac1f50d1620244dcc53d0a9126d626a84cf101126ce0a387de92eb25d415f49b1876a0d7a4d2c5470ce6103a471c47711c5124621d850f0d2a0ed41e483c10dc21d041b0849101760a024d0c28308952476190841692070dc41b581390132035a37fc9b10dfd0a9e17f82a68ffb1ff41a348f186620d7a143c9030b520a1c15b48eb887a1452474c3d706c122862a1855e911f0c9445047fb8642121c27447718a4a0e5444746ff84561cd439f85550e32155c25e84c50ed60ea4129874d0a46159a362c64708c1185e29388e88a6305141a5861701c50da61b487410a361d1428c874b0a62130438c453186d21d0428c874b0e9226c41b487410a3215543a54491854200bc22e436989220da425fc0bd019a1ce2248c7490ee21a54248874b0a2e1d142448495055a1cec47586ff0a321d041b480c50d8a014429380cb0dc2029c1158735048e05143f985eb0b6203a407083770ff512463b885330ee223ac37f84910e82146c3a28489092a1d1c39d84bf0e8608c4298822b0d8a26e439a44918e3215542ab84bd09211dc63b889b50d891dc63a4891d11d61bfc1b480a70ee21d2c28c85170e821d1410d80cb087608ac37084590e6a091c0a282970fe61cec2f5805113411dc648e822b0e6a1dc447586ff03f2149c1b480a70a7225ec1c2838b0e861d0439d81510a360c844dc848710de1d143a388f10b6524763a489a50e82247439d837713661d2c28b8745137710ec0c28828936708ac39a87710a72148c41d49a58a320dec3a587430af225ea48ec37d06fe1d243a0874312f6149c19885790e96145c3a2880f841e203a475c22f0e91068e0d1887489231cfc1eb89a486d31d244d4874904621b143a4822b0e6a26cc3a3825309221d043a485250a321d2c28d8745123a06ac3a6856d0a72159c4758369001526ce24887410a321d2c3a4822b0e6a26cc3a182530e9a148c4dc873b0a361d143a485190e961d342b68906937311f40fc81510f02132c26889b70e99247624887410a321d2c3a4851b0e8a08ac39a89b30e8611d424a873b136a1b140fc81510a4e24743c0874d099626de2b68564936b08c43a449b389221d043a4851b0e8a14643a58579097f155c2aa83d3097d26b61ef85790aad12461988490910306dc44080e6935308bc37f44918e921244400c38506c512463a489a90e8a145c3a5873f09220e5414a836107ae1dac40087029357) (ReplayFast.packedGroup 6 0x15cc3da49b58f5a15b43d547d1880e1f424d5c5210f8526a61f488f488230c841bf871f0c02051c208489f85060dfc44f4879866221e41b8498d8a1e0d4c22d40dd81ba0daa1cfc419073e0c9a22ac29708aa2392458c3ed0ab2264c1af84c5054913b627b84ed1161256e198898c862f0c5c4ad4943862e250a388c3170e21251618b894482630c5c09843fb862e0fea436c31710d9003618b800c802b0c5c00a4681862e1a0244bc317112d005e18b801680fb0c5c03e4351862e0d424d2c5210ebd266e08f8127075a042a48ec3171196005400682ed126122fe07188bf1239264e1af803106c126461eb83e90dcd154e1af83610aa6264a4bdc7d3089525a64bd8968931b0e0c3e6498b805a13e4151497989061132431c7c10f16218c3dd479d8f561be41f583d90f39164e1f683d707d2164a02ac31d0f550086010805482a7054c0fe8266909300cc152483b895e20ea23dc32108f60f0428c853b1091045e08b81dc8f330e544c644b7896e153218bc3170f31238e25b83cf0a991e8601e82248eaf091c3f945698342238a18cc185032a0cd413f431784561d5c18b825312f21e8218bc52f04561d5c18b83190ad2094c3d049818a320a24259834712f721442a3417182e2069a4bcc317063215aa4bac191115925b601481de92bb082c069822492b70fbc1ed801692b3123c46e49578a32145c3d2404583ce01124aac3c10b65254e241851702fa0a3c496495183ae05dc0f38202869b01441be8289036a17243e7863d0699253e3dd84b30f8d25260d085b2928b060c0ee871189761c424a1c4c5097a005a49ac1810fc91c4626180168e1f1c3c241847d0f711c3e38784770e2124be24184870f1124b62598452921715b4483c555060a155a482c72f0ae61cca47fc6bb0ae61aa247cc7650ae61d6a034c121024a022403448c385ca230a403c2e5100d23961ca87cc919f08344674543815223e226fc54307f2157c26f840e91b70a8432a48d1822e257245ac1850439039e0a7804d01cd22ce0e48236911f1f3c3ec84be9117040c11c44a5894a08da43cc3310fd6240c09c86730012035a43bc10302491156287845490b7149c29c483b8a3e20ea298c0af0a611a4e28d8692889312044b640978152025a0fac1fd03e9111e2238448907724b44a846418a2e1902405c93310151e0624387808a631464298482d86fa2412256c51b09590d3628d834c897f146425f4821862226d20cec30b111d00f601e819c8e07143c38145b38a2e16ca376c37d0dd9087e28c821e90371e7c4a7480d8dd62552402c24511650da624583688ffb14644a440978416025a3bec4bb0ef91fd610889788b53150c497403f807e16a23f4c0cb12b51e1629389068d2310f434847258e4a1e12373c7990dcd0ab602382ac8efb060c46d47398f42003439c4531879a14c23b5c1bf046d191e32384668ed3142434f4749937e17fa3a2c1c504791d0e04680588e830a5c1b1473f897a155239ec4ab0a991cee11886da8e731e8400b80150c091cde19887a889ab13040ef42c586ea0b141b743fb8542116c2ac843907ae0fa4006428789020c841bf853b0966151c4d286770cf219ec1fd86010b5618d42728419099e13540a782868e070d7c1b0803101320a0237fc975068d1bb60a383c3103602bc43b46e182020492362c0310545104631884108d5f0dfc19085508d3b1b1427246678202199a320c36306c20a0c1da844b0c821532339c36306c20bfc1524551828e0f2420c86730a9b1544277854c8d2712cc1e084e70fea151a305c821089917f630780b90de517e628c88d08beb1cc42b687328bbb0d841af80bd04f5176e2168477089916ce259853b0b65173e28c89588b67151c28e85b28b730844302417382e6084431145b389a219c43eb842d08ee118a2d2c1510b11167610682388b271bb43b441318262216a2c4c05106fe03a2281c52b128513e6184888a89c70a6445444bf9146151a1a6c34d085f140422543bd885e182a1d1c4d108c50e861de89c086d310dc431897d11b90c7e3a4800b801626a218ec331070a0d82169c15104cd088e2b98840843f1f643e783c1105a25a20cec19d03321622102c98301cd037609c80d68047175c3eb822508ca0344154837080171c0c37f874b040a002c39d82530e9a008c3a180dd0e820e5410f83b507921b84065883c843f094c3a68523040a26ac005873b01ba1d041ca81f900461d0c0a886ff0e960da439f821f04460d841b1829705320a543a284b31312091c37083d90ed60b4c28a821d087a05e442f874685a7083c1088738843f0da410d80cb097e1b8410f8293848e2622111c335044622a438c818f03021ce2111c3350a260a6439c821d03021c6206ec9ab040a002c39d82530e9a008c3a1815104a2093c37f874b06d21a4c39b873d06f60f0427185a30b2217d406e84f90a42088c3a3838b055e0a4c073804905a60b4418d82830ffa203206ec1f90d261cf4128824f09c616442fe87370dfe1d2c4d5820500161cec129874d00461d0c0a885a3063a17d41d083c106f6148c1b482ab071614e414985930092012c06e887911fa1abc06882210fae140c3a3847d1269037606e82f8852718ac1e0837b02a216bc2d887cf0fb218c40b48419064e0c7c1d1892313160d1c05884b30525164e1c585231356))) (q (q (ReplayFast.packedGroup 6 0x13bc30f85970b8603a40888085003a0bdc09641af8b6a13f4298414d938228e201cc24f04a200e206fc21f0c5e053201cc25304ee0dec27b89c1147200e428c80df141e06bc0fc82670bd21f64301868b096e1c8c404899f04e106be129852706f60ddc4e08a39067a253402681f70bd616c42e580e1044206d40d7847502f214e4241847d13860d0c4828728868708344af84370d3e267c1b440df84a609dc1bd84f7138228e401c820d0a320d0c0fc82670bd21f64301868b096e037a1a1c94d009a07dc2f585b10b96124407042778072270451c806b0a3207e413385e90bd61f3c3ec85b10c061a2c25b827680d724e4433894c8073094405389c1147201ac01c83430d5219f42f881f904cd1aa610685190c06152c2a6853d09eb12dc354403984a6270451c823509ea19f42f8859704ce00e412f44f5896e180c03580a7041a146427a854b0a9a14f4354c723111a12cc35644f58782094c27a84f78d661aec35488ff108113d61e086030a32094c34580df9012206c3b782230ef501ae05880a9041a146406c806b138228e44a685e70bd2175c3ec860314760df406f83430a9613d427b853d047208dc25b8225014205c40cc81a109e61d9c3bd4a3b814e270451c894d0bd6172c0fb804d041a21f4248c221092128e636e8675141b05fc50649c1845e2702301c5190c0512de1e584b68c0714fc30149cd84f211424c9c43b13cd01061ca8040811b264c1af829513990166287843f0bb9010624a829705a20b2c020808d1152033402c48b1845e1c2a264c53506c1084e19889bf07da22c4515855911e2084c22084c8946f0dd451ac0a107651f9610687e49467033405e86288bf30eec19585f88dc31cbc37b8a0f11161b9c45683e500ce1b843f34a3188ca10d42c34461819a02f400c4433886611823fcc5270ff11fa64cf87e912e928ae5158360819303240934a2f8b5a038a516c30b061a28b22eec9930bb928b620b89af057928ae1af8993017609ea43cc3850a4e21e2514c99f0fd1289e019827a9447250c2ac4a1193d202224ebc0cd017a18da254c4a902ea110a4e0ca110e5d23860c388ac8e93003400b89308d3f08744f2869e859b015c166448d816a288a217c28d096a10ba0c4c48d03110d061bc8340890b148447042878a2e0a1a1a6c48506990ade28d82b68683146c1a043bd8a3a1d2213cc279077913b612384ec92fb146c4be48e188f223822b4c51d0ad124b628b892c88ab125422a49b7891a2702381c0430e0524d629589d6919b148c4db43038a5223320f5c20f126900b6181802c82e307ac0b84189886e0622512c501069d05260a482669423061c5084a23824e018c3144a218946110a50fc2310da9287611886c29437031c50cc18f115927de370806713ed16d60a280af0b6a1822506ca0d115909ce13982790895285e11886cc92bf267c4af89748b6b16d4071442f885e0d3a50ac72f0fcf063c0c086288c13146412387e68c070eec2a5417f8c06061c0bf818b0bc9180e37e818f0302180a19dc301006902960c286088113040404486e1014a019c19d89f6942706ac1194317823a0f6c18b894303860772508c20d141e0872476c8ed0ded283e39787770ded17f6395899f0bf9282e28d8a0a8c1702c43054777933e23b2376c3210dd91d9e3b388350eed09c637280b9018e09c2506c6dd0dfa267c05c80c70c05228e106823689df13bc4514a0b890a0d0217ac2f50259282611786c0940f131447a4a0587de0f6c47a460b809603a22fbc60b09c90a462fb82909407155c48388cb07e52806146834893ff10e422b4941898a156224fc86b093d23a624a845d08ae0a6c4a04319852e0c6442c48a9852e22a418cc31906c513c60bc88ac88a70ccc474444f889e13c422944c9860213224fec43f042527ee24a884c8427084c28a49e987d60f644fb47198e62090c38c474989a227a215bc48105121d2415b49f986f2220a4fbc21502021d1400a49f5833a13a2470c1a111c120de0c0883693df087439783fd031e18a240fc81f00660b424bec17d13dd20862458437106500b601682a488df14ec3fe882082db11cc237816d12f927ce106851492f7186c27d897a93e3063c10e49ef851e11424f6c2530ec121ce43987a893d719cc0198362858f0b1c15649e98fae19fc23184fb124d26a61eb89a88b27164c377493787f224da439c51b0f75015e0208056827f04fc0a4858a86830a2431e87cf068221ca05bc0b7018618a24f3c0bd019a24c24f2c03108b11f6e00680170fb5278e018845a93c312ec22d49d7880e15aa0c9c2a10326116a418c9d70ded06260c4883093bf130c25d86e693bb093418f47db802a18da276c14b0fb613b22f9c00d002a005c30740bf8e5212f44e840b5817e02d4314459b8be6166a3ffc7ff04cd015e02b807c93b7147c3b248b1866222c24ecc4bd0dcd2226068888893af0f6c1f786e693ab240c1b1466d8cda273a092c3eb07b20052044c121024a04cc044816493a70fa41eb873893a3005400680170031273e150829d139b0bb44e5c015002e09ea4e4c015002e003431049c7853a130c22e49c585320d9a15dc03f057525a61e08968937f010c023837087cf1edc1f386fa91f326fc47c49c38f7e15cc3d749c1886e062422c49bf8afe15d43db4887937e221c3e549bf8ada) (ReplayFast.packedGroup 6 0x10342ac86bd067a098406c824d0e9a167410688cb0142214c09886fb07e60c1c399822f133e1c5c350878f07160dbc19c827f0212063c03b81de8263083409840df8ab21edc06f83d307c6090439c874d119e1cca048c253006601fc089888706f6054401d87cb0f3e09341278251063e16742ac80f3076a053437d80af004302442df85bd0b6218642f4862f01d20d240a987f30041053610687cb026308dc46583ef0e72071439941138076094c3e440df87ce1562048c145015e043a03fc253007609343a680330f960cf4048820d0b3a280c081890700fe1552048c253007609343a680330f9608342ab89070aaa0f4c03fc4a50e7100ee01d8075841a277201dc24d00fe00ec03a884304c60cf413080d9063e167411b8a03014215b43d986f70a561cbc0e281bf0466061c06f821d0136033c01c8031004a15ac26584db105a1e2c42382af0926024206fc4750a56061c10e809b019e00e401880250ad6136c4db87bb09021e2c42382af01230ec4167806505f60bf42ac407f849a14ac18f8075041a02442b680d904c2284c086814c80eb00cc3e3852b0076036403a807f0df209043a58731041a08dc11c822f133e06fc0e287150d421e340b880a1106a136c2b580390672026c28a888d088501fe126874b0e62083403f408b8aca155c46a890701161552048c5650aae241c2aa83db011712840324085894e07b426d406585da019203fc0370c9900ee126803a80f30cac1a54065802a1d2201dc03300760dec18f8075041a14ac42180650ada1eca03ac7b504461f1a01dc31f00ea0834295803b00ca15b403c81510f6501e601d852b041a01942b6826101b208cc01d852b041a01942b680750356167407987b30f2e093c12889c1015e0f0c03585bf0b7a16c430c85e90c5e03a41a48153004327e4010403b80ea00cc3da815104a2093c3bf879b0d6e083406c8237047203cc05087c7045e05c438a881903f200ec3c682d30b1620d42f385eb0bf626ac3e187d7012e16c4155847d0342182c51840758066088c420856f0f8d01ae1e1810e80cb08dc2b38565120e155c20384a7002e247202ec9df0e5d00ce4ee8033061e1e5c02e879302a201943758247015e037a032c7970a4e1a8c16d82d905ae01c4037806d041a19d4391899f006e24c202ec25304461e7a01cc3af102100de06389f0806700e4123825300661ccc37d899f0cea286c3024033806600e412380370a461bda01bc039006601ac12386df041a08e401b809b111a1bcc05180d9014209441278237038a1a2437282630a3227040a686f7115a05c40bc8515085605bc02e84cb090612cc34985f70a7a14fc0ce405d8aca14cc29a884b08921ba201bc2470dbe083411b81bf038a08e44cf8613031e099413189c1029a1bdc45681710062009401b8109075e0ec442b85670a2a132c299853509b61e0423682d10dd100de37b80d9014204dc2b584cb09b61e0441a86e880670364106803904720284128824f046e00cc0df81c5133e03f433a888b00d6091c4e0814d02e200dc44688ad02f2063c0e887e70a4e183c1e0837b081a098406c893100ea0bb40b2812700ba159c2b283f702d201e43178a0b0629017613e85330a6a23142248314806f05344e080d901420f041068271018e1ddc01b8527126201d417682ef00ba031c05380650bfa01e418a89170b4901e641a84da80cb0984261820311a1017629380a707820dec28c856b07ee05a431c862f0b2e1f3c447893912461a1a019c20d007208e407e867501e608dc035840d048e09942a2833d049e09440328079117a17940e58007018e0214461807d0e56017409380910e5e0834293808b0066087203cc68f0022059c0ba807d00fe168c39785270e3a1a3c17c837b041a053428a8329114a185430f80970b2e182c2c24065841a08e407e8675111608dc206826101b201e40e381c903da05942f28725018e0214032872b024e0bec17f808b0a4608740c5823281171594123820d029a1cbc10e85330a6a009c22482d50e4101ae01c8247041a094c11b806b0d7a1edc39986fb133e07140df888b0cea181439c835103c101ae01c824700d61bc411186f680d7083411c806b01b202841068239022a044c07e8675111608dc13081af133e07140df81f70d5600644e881650262063c045833b0fc107de1a880470806210420e836c835f1ca429584030ad607b445e801106a101ae01c824704a601aa042c0c7032a087201cc253007204ec0a2815100d7083411b806b0f6e1ccc37d899f038a222c33a873903c21812035c20d046e02140e281af00d507861f28067114d06be4cf820d0a56088c37886ab129619d44f8893080d7083437087b28077013413385eb0b9601ac43e80a7092100e601c81af0bd200ec0f08266835f02bc0d7403b807202bc0d785e90076099a0d7c3cd0b7a06ba042c729120a210201dc25104a608d401c803b06f613dc12f8039079a02bc042867d0b8606be087812d81e61672042c03902fe07c41e6810d067a03642a68085095604b20bfc72f045e1bf2096c59d0136033c0bf896c810b00e4304853d079a15343018251041a07f427a403b879a02bc01d82670bd21f3c3ec84ef0c1100ee0d7803b079a02bc096867d0cee165c2e1861901d204441a48085003a0bd2096c1af00760f3405786090a9a)) (q (ReplayFast.packedGroup 6 0x11c02183850ff1001e00780070022129424886368677117c254408588be0212034c33b00d10be617c80688683117c1a041cb839601a202cc05900d116fe43d80688b7b117c5104189831201a218cc31900d116ee4fe8068858f117c163416d82da01a22dac82100d11696475806886070c0c034458388be2692022c45f008915764ac80688a97178c034453d908e01a2298c8dd00d114b63b880688a5325fc03445258ee601a2285c90f00d113de348806889eb244c03444db916e01a226cc85900d1135e4178068898b205403441a5834a01a2157c2af00d1130e26c8068897f135c034443f887e01a224dc45f093511ae23580688913122403444b98a5201a225bc52d00d1123e24780688917122c03444b188be136a238c47100d111ce239806888d311a4034416f88be05ba221c45f088510f621e8068886f10dc034449988be1262156c45f0559127622f849c894b004400780070736008425244a78512146c1bc83c1130225ec1a344a58d3208ac35a449184621ad21ddc3bb00f111b60c8843913c1119619281fb09d504c633d8643026111263ff888285a70f0425984be847f14fc2fc422383f20b4a034c2230f8100ae171823f020600ac03440c381860872111c4a50ebe088c25387a6844712c4232820d0d620cc428a84490f86088c099872c889312943af82530f8a15b42ab890b0aaa0f5c25189c884471ee4252875f04a61f1411886d504461ec40a8844903f2145c259846d09221bd41e4829288db12943af84b108ca1ee4259820d06621454254822f0e1e10ac1c28641048e087411e86f50e5a040423644b1894a1d7c1268746894f008450f44a584561f021dcc53f0772151a013c027012504f606a813d01c50d5e1e1889282d30ccc1ab8168892718fc1d04491819603043d380210da911b60c781810c41032603180c888cb149c3e0444982fe1b52219c4950f311076388892882d3143c19a816904fd0e8628b84b30902112a17cc52911d50bb61d7889083eb068423e846482931a2c1d088e3101207d40a440eb81d602644ca429585320a544e5427787ce1c6a046c50f08820232109c2ed002e003400a827b04fe0d7a0cfc4d3033e119a027c04f01f307ec0da4089811215e413b4089811215b413b408981f2125c24a808881f320e407c822f135a022207cc0f90a1e10e44d488e481f30a5c4268829097200bc4d48366811303e4044870081f308c415680f881131d6c3a982310d8e0dfc3b283850662149c028825901f21cd415488650c0e18042e285970c620be420e86e30426160c044441d8c1a051c05389bd10450be621b82f887b7130c25d88f486d30f342a3867b015e18741a440898cc2022438d83690ec6148c19084870eba12cc4c284e486d315542ab876d07ce12f44d4875d07b60da2044c71b0eca02241f7c2590e690226293840d01b20acc10680890eb203e41c28331055a14e423485148113083420680d90d421b8c4cf80370c461fd405c8101011206443a28a050eba11243b143e7897a281a1dfc20704ae1e821b6c0b10d490da63ac891b0dc50d462ae8664868b08bc38040018dc60914000412f813608e207dc8950a8d020e0fd81f3101101ae29e84b10a8d00060a3837b079a02bc28c87550e9e0d0c31784190fbe0d1430f86190b8619dc03581110b9e180c2a5812f01060bc429e86110b3e16ec07d800100b50d16057837b079a14641a189110ec2051c1bd862f0fbe0fdc1e685af015e0d1406880e2868b149c194837b08320dbc1c583210ea50d0e28c87cf0fb2237a1a0c237010a159219dc52d0662145410785dc862b133421942f98eca149419889f305ef096418f42f584a61eb401086da859f0e54293887084ef155c2aa890707ae12e447a402f805e02f431181810e3509c61c288f084cb1b242aa425f8fae175c268847d03421f8a05dc0bb04bd098e05e88ac83fb094c479872e821312040a583c3021227e20fbc7190e35072e42c8185032a09f20bfc02102fe072c06d81f70e16071e2b6890b0aaa155c25e83d70e11036e4ee81f7039607f406d817e826708340e3897481b7083438a868d0a4e098406c83850662145413180db0dba088c3868271048e04cc1324271841a071a132c7050cbe1aba06dc10d0196036c12f8a0c84c708344c9897484bf0854508423f87b221da11ac4bb13fd04ce1988527070a26fc18e8363100e0bfc14c83f5080e0eb433589a3026624d210fc541063d04ce28a823f08da06fc26d40d78142035c099811e83fb008438581f7845e072a0f6c4b30f49078626289d883971c4c0bf852b00421ea435a81870393093418f820d115a071e4cf89e6835f12cc357419d8642142c2b2418b86fe22fa0b8c3bf076e0d144e641698e22116a0b2c3291139054e19b840706dd053631e87d90263151c089c4fb12f104261a0862e81bf0c5c2ac40918966262203fc505122100ee1df8a0080670cdc2038a36804301fc129803300761f2c04880d90042044c293857901be09043a687330b3a083425284c510a6028439c83370a6a0dba06fc2530076037a010c253006601fc089888702120f0c057837b02a2094c01d879f049a093c128831f0b3a03cc010410984a600ec04880df8df6094c019803b0f96093418f820d1116129443f8738812300cc129803b0f96044c293809101be) (ReplayFast.packedGroup 6 0x267c39a820f0302055c0af807d037a075c0f482b70a1220fc2b5841b0ac9045e00a80df0e0202e40638623133e1cd40c081670e9e03043638697014e045c1bd82d70ec614642a083c10ec20ae419689770a8e223c14186770b5e18fc12b82551202168c2c2895305161d743a9843b092a116216bc99f062e0b6208bc0b9018e188c4cf80c107aa0b6420083d5066e0bac17180b9018e188c0c082d7087610fc19d83b3098e045a16cc5450ee90b5e05c80c70c46083c2818765133e0fba165c5270ec10ade08d82b6857314644b442b782ae057c03e81bd12a101c608d81df00e2077206fc33d01bd0ac621d843f067611042e6801681bf12ac05c80c70c46060406080df0ec612cc3ae892905620bfc15185e50ec10ac60c0892905620b8c15185e504650ac621d899f041e060415b807703ce042c15842b78efa21b2158c01709f21734038812283cf235c0e181e703ba018410140df8172031c311818101bd01c603b808f00e10636037822f0ec101be060806f00d901c60de807c80df030401080c7017218dc4cf877880db1b0c010871a802b1e5c00a8791045608c40374015802a1e1c3cb818d00da0dfc50b406d8f2e08c43cb86cd00e200543c38051090e00543c38797031a0c3c51681510c1500563cb8a1700da03643cb822f0e0e005415882b70f290ac61988797052e125407d80cd017a086c40982b0856f11e416b40158f2e0e54293822f06620abc26b80110132004c18e83a1087a231c00a406d8f2e0e540c6806d0f3608bc38385810eaa094c3cf81f909da1bac065831d07b214842478294831b06343cb857f0ae60ada0c6c06d0f360c44185818d0f2a1e5c1c882cb08ea12cc27286570cc6196c3eb85f10c0208c4115822f0d9a1d5438384850eae14b437587870196014415c42cb90b61e5a15bc75504a61e7a0c6c797031a0c441868391045e131429087070342119c3eb8657126607e4305418d831a1e5424084770f2e14b43c3418d831a11f415b418d88ea06343c38487056f0adc383418d871e072c14b84d906320b44165818d032a03143a142d780da1e6c188830d061612cc23040dd855e0372036c2b70e0e0b5c036879706220c34185822b0eaa07e429081a10c8e13a216bc47d00d90ade117879680e308bc383406d80da1e5a037c75500421b32036c4f70f3e0f3c3c382db05b20b5c038806f00da21142b683b5045e155438384ab08221e44243860d056e1ab4115875500420e34366460d86fa285a15bc51b05120c3418582b70a022462208c3b505b60b6416b807100de01b4187830d04620f7c1f686cd08222032305c22b0ea913de12985810ea90a56157833109ee0a541b143cf8b021d543cb8253091e1e7c11888390d9a0e541e7458184561e5a213c3df0aad004e2478012826312cc098402b87b200aa1c6c56d0719067e23e819e809f121c027406b8a2e01aa206c40d0b010e76206839c87eb10341fa43f3881a0fca1f8c40d07e1102e206840a8033109c00c442188420062212c4250031108e2118018883f107c00c416382c600620abc157003105660ac80188803100400c43d587aa00621e9c3d300310f461e8801887030e0400c4387870e0062202c4050031106e20d80188807100c00c43dd87ba00621f2c3e500310f8e1f1801887c30f8400c415b82b600620afc15f00310e4e1c9801887bf0f7c00c456f8ade00622bfc57f003115de2bb801887130e2400c4391872200620b0c161003115e62bc80188ae715cc00c457d8afa00621c7c38f0031005600b8015001a0ac215ec4b7055e11ca15cc30d06160af415c8377050622ba1ccc39900311186216869c879f00843c843a1870a10fc287848f09ae0abc4628702853b0cc448141138c7a044a149c0cd1431004e29382af0a52004c008429185120d3c28083a0839312dc1578902803300643d940bf88760a0200cc60b00321e8c010860c80330e14307829d0f5e08ac3ad86030e1a148c00c40bb848e07e425985170fe626242f485eb079e18f43ec85cb089619742c7829080331ca405f84b30eb6145c0fc824d063e03640e48461115a063c00c8335017617743788915076a0a4a0e4c18103910a761c2829d0c1f1edc129860d84561d6a14ec60d091210dc198860f06c60a741508613041e084400c46138a060be44e8460f866210dc10d821908b2140c17c89ce8397072c05e83188c1b036430782ad0c19183e1988495052e0d8c10d881308c1183619885231346010c4818407042219b41b14603835605fa05fc7b30c061d6c12988870f6a1edc422890b0aaa02fc1eb87a30042182e11886d08c0708ac3d940c3831e030a2fec38309ad0e361c684c482d3208c4d7871e800f001c0b44069800e01a214ac007052917e60038a268267001c09941c9800e07222fbc0071455016600380588bbb001c2ee4319800e0c622f2c00711d1178e00388a88b8b001c4f344a9800e24c2083c007020d129e003889684f7001c13d4281800e0a02173c00705cd1296003882685d3001c174427f800e09fa248c0070ca50b8600382e088bf001c33741e9800e07a203ec00700f90dae33484c684fb10dc244845881f70e541b140dd87060daa023c00704fa09fc06c8021073618a42938043870a004606e8370801f0f0428c8481051212cc25384fd0a0203ea003c0070d6a)))) (q (q (q (ReplayFast.packedGroup 6 0xd441b1828304f627a4005824d0ec61c043ae8483125a12cc2a0851710550b86170833506c619cc17f83f505d61454221816287f708c436343f983f21122170c2e105ce0fd21e2c2e105ce0fc21d1c3c5128d066e21a819b07450f9e2938385066227521e7c147015e0d5c4c180e287970f0428c8546877f147c12e8197007a13fa16dc2890a7612cc4c085470a02124c33b41b185b606c4285434d8782146433c86330ffa151c20784af069a0c9a102c147040a02b2188c4b311810676188819c8443088407c813b00dd0d1e2cf811c86831dac01543138c922614242430987821f3c31e87d90a860ee418442f3834225540ac42cf87f2228214cc347065a0cac0ea41738a2a05cc239429586fe1b5a145c32309d50a1e49181d4815b0f244494071815a01c20fec299019a0d8a0fbc33107020d820fac38f050d04de09b828a83970d943348849043902ee050845e80db157c12e831280830f2c179402b8e5e0f3c06c83e703fa1cc416783fb0aea1c6c03683bf01761c9c37e80410dbe032c0e5872b0a2e12cc1a089650e420c7c1ca87e5005614cc0bc885f0529072e1e780d9059e1cbc1fd857500da1c9c02086df01961c6c1df86fd01760f9c0a881fd03961c841bf848700a207d43f2869a83eb032c0bc8185032a22043ea804701a2199c0fb41cb872a178a020c3cf059e1cbc1fd85750e360efc37e80d900da1c9c05d83e702a207f4398824707921d5c27685e70bd217bc3eb87d90c6a153441184ab09661c843958041072a27ec15481cb085607d21fdc72f059e07f41f3822b11cd0dce23e837287df24044c18970859f1cbc35c83e7079e1cbc12983bf0e66149c37e81f9059e01441bf848707de121c0fc819c87df0f3c1df86fd07ce05442a44341879e0efc37e848703f20f9c0a881fd0e6212cc18888c0859f0f3c1df86fd0e5e008439382530a4e1ccc1f381fd0e621c84167852d0e56259418f820d068107f62a281fd07de1c6c12983cf01b201b4393872f0e662114485855507ae1c9425088cc87df08ac39743e78e5e08ac397871b04a61ccc158c573056105660d084b3090614ec2b485b30fae192c1da86570d0a05621e7ca1d0e5d07f6397873103fa17d21dfc2530c061cca1ccc3990b7d0e861138712873716f428a421385d20b9c17083f504250e3628489e50ed10d0e1e6834286a30cd413f413f8b0e04fa097c43106a1027604e812e869b055c31343178f960c5c443430f8f960acc2228579061d0c5e44288f7062e0c6611882f4862f1ccc0648321090208c436d805106fe0c5c3038639057e208c14183b504e10c5e1bf805103f210a2188c37f00a207e42408548861f0e441ef83310aa50c3605388ac842b085411c810500f90c2e059828f144a25f2184c06b1276151c27d844b12fa0a340ea42fd91ee051639f89d30aad04ee0be88fa819304ec17e82310db60bd40a286fb07c2032217ec1510e7503261c881eb019217dc19a860485bf064426083fb0ab2274c236835d111a0ff42dc42db891210dc23840f9809a03e216cc141036e06cc0f981fb033201bc34a803c85af144c10880108597143c2944033918e00ca0acc4d1124e13941fb831b083d00660ac8405003100e601c872685730644292409b886e14944c5845a807300e404d42b7890a202c2668082807300e43a84163896e0abc4634143824609740cb80830286013442781b4811705640b1807c807300e4045809b8eb208ac3d4408b84a61eb201cc7a9041a2364291822b0eb208bc385820d0ace08e415b8039006e19d41cd403981161eac4ab87a50ace1bbc01c809b0146087428a8179046210ac36781ed12f21f743ab42b78fd225d404d8038856314ac2018566808b0f4c1f1804485170ebc205428786660f443e640dd896e0cc406e4279818a0ff2034c05900d1007600e82f100b507a62f783f70c6a105205dc25303f205fc3994015802a02ea041c0150105079e00a83be829300540a44171802a05c20eac01509e5070e00a8278827f005409f41bd802a0a1a01ec0150079068e00a81a28353005422341a5802a259a0cbc0151279063600a880882ef0054256415f802a0b7a0abc0150b19048e00a85c0823b0054308411b802a164208bc0150b4d042e00a85a280e7005403940df802a1a9a060c0150b1501c600a88fc80df005443a404584a623d200bc0c100da01bc0c680150e0202e40638623133e1cd40c081670e9e03043638697014e037c08b82d70ec614642a0801706f60f0415c888f12ee151c19685af050619dc12b82551202107431f85a30eba254c2c240178172031c311818101821b1c4cf80df00e20b5c3b181170ec21cd42a08519041e0114165811b0562005c0e181e703b1005e4cf801710da019c085411b8e02267c08d811d002e0c2417e812305da109429a8420823b0f6c3ae8483133e1cd417281c3088212840bb851506520e240eb8061023a06942ae807d03521014210411d840e10b42c1850704b219243b288f9130d046e0ea810b80ee042c09140458e02029c08e83e511ea070c220894503ba075c0bb875d094207c40cb8045069a15743a94071822e037c05c80c70c46060406086c702360dec09d899f0e6a029c03883e707b61d8c3ae85190a820f0415c800f0ec2151c19487530cf60e2c29389988237046c05c80c70c46) (ReplayFast.packedGroup 6 0x9fc138c3a5063d09961158759045e1c041fd8765046209941388405002e086c2628871055a240c287809f066e033c1ed89e284e308ac3b2822f0e020fec1328405088e0bda132c51905e616fc3a9837d05b501162ab8045083609920acc22b02860564213876282b308ac3b282f704561d94117870103d61b8c0a1839107fe101416586770c7e0564296853908ea0834149827105060a94016892d060205e427881dd03821712138c33104e216941e883dd11e90ffe12c8133063d0b2e29d8391028612cc28b81590b6e151c12283b5063e016410682930a2a0ad62398350828715e42bf8433063e083415a87650ec614ec0a18759072214bc19881330a2a101421584b30a2e0b2c2a383b508521772165c22f0e02120c10686770c7e113423985c509e1050e2bc857f056a1d8c3b2853b08660c7c1178701041a146429985350a5e050c22388ad09e20ff4202818f0966120c311827f0a8e19c433b87d70c7e15a4226885508561d4c157816c84ff0ed41e686e3111611da0a1c9db0a320cf43b2853b045e1c0434b874f07f608c410680a7002e086c371890d079a0b2c202827f0a2a10ac21b847d09a21fb432886490b2e17443e787d90ffa151c25584af0286117414183fe84ff143c04f89e504fd0b2e1e680a70a3214ec38084b30a8e19c433b87d70c3218fc2b482910ea60abc16581c8856b0ad419e8318856b15fc219831f045e094c38b81f90a4e15e43e58783019208343d6839103d608c437d86db048e1fcc19881330bd217ac2f68515080a18f42d885ab085612cc28b8483002a190422584eb00a2029c15a80e8886715fc1d243e387fa0d441b3c18f04390cd6219845683d70e441f183e1019607ac289833506ce17e410e449185ea1d621f1c3e101960e441b0402b87c600aa161c2c30055123626a802a8913238401542fd85fa00aa064c0c900551216514802a890325040154193832600aa0a2c145005511de4fb802a84f309e401542df85be00aa061c0c300550a4e149802a88e723640154007800e00aa1edc3db005511c6511802a83c30784015446d93d200aa11ac235005504ce099802a838f071c01544618e8a00aa01bc03700551156246802a831306240154449938e00aa223c9750055110e446802a886b250c01544338e2200aa0f5c1eb005510a64cf802a884b20cc01544218d0200aa20fc4a700551076469802a87fb0ff4015406180c200aa02fc05f005507460e8802a839f073c01541c5838a00aa20dc4bd0055105e25d802a83a7074c015406380c600aa0e0c1c1005507760ee802a83b7076c015406780ce00aa0ecc1d90055077e0ef802a830306040154187830e00aa100c2010055105607383be815302a445c4411906e00aa0dfc1bf0055075e0eb802a874b093441f439f883a00aa167c39f082d020e1678082868f083c45a42f1841a27cc19d823c84cf15b42bd86db04a61b1a0f4c76d005506c639f802a832b12ac188845a832306542458868810311b4015401194120f24363814b048e07e40c886cf00220ddc1ca80808323091c0a582670bd21f6401583c90a9a12ac2f786350f9e14642e7860913f20c7c27e86cb032225d424a88c908b900463638247029607e413385e90fb200ac1e4854d095617bc31a85ed0b5617ac2e585270a8a07a40d886cb002211520d8c2b30642121c3fd841509960fdc3f582ad036107a6293885b092a125c26286cb0d820ab419081f904ce07a43f5410f848e12cc28b898903f22822040c4490d9500760a3886b0b2a18d40748111021e104c20c8081003a0bc41d2834683c713ac0f184e4881f12bc04189f4880b1efc129875c87c71f9c45687e7106e077c014862887a70f4c1f186e687f324ac01543e7898200aa1a2c5b500550ae615c802a8307060c0154311832200aa121c243048e087418f86f7005619d43f343078a5a24ba177c011005507fe1a885dc82ff00840bf41f380421b4a0c7c18f005505360d08483027603e428b84b3127601bc0f984d309cd008e2908022806707fc015400b9412149c36c83b500161b4c0a6824d02f20c7c019802a8017149c01581910015053628b81f90966120c42f852d0d960c440a6865885cf0dfc0a883f8858722b4149826306b6084c0e0849107ea0c1418381dc856f1f6439e417f84621b4a0b9c2310d7d004620280110a4e002e019824d001503de0bf86c08023101411588e70a4600cc0058011068900ce10688ad11b21712008c22b11ce08c43638763080a00443ae803301ee0ea41ec86e3048a05cc25586af0ea60e540fe8433092a02f4414843b05cd05ce2858173055a268a07bc22b00660f6c28580f702e710cc05e85e481ef148c11882ad070a0b5c33683e680670ccc1ed898c80231014008851306aa0872008c22b0ec612cc2a083b50a2e151c33b86010ce21f5c24188e70a4608c4363840501ee1b8c12281af0ea600441ca81fd0066190407d842b085a1fbc2478173041e084416184a4806702f4173820f09b600cc154890881ef08c436380cb03d61fd4311853503fa0d8c44f8752802308c43638763096615041da85170a8e19e42d5867d0b8619c43eb84830e9e1a5c37183f5048a051c0d782ef05fe1d4c1ca80fb014e02f408780f501ee0adc1578010880b08ac1da8179030e063c0c081910436085c297853505c2)) (q (ReplayFast.packedGroup 6 0x150c056c93b0b0e0692032c2070e02010c47780558aae155420d8a050dc6246c30b87528087120c1bd85370a66155c2aa841b04ee28141d486e3015e051c48d8753091e10b40d082c500460344517402f802a0fec005875907fa087410886230a1a1444456831f046208bc380802f0ec607a42998424805f00bc3a98051090e0c841bd86970e9e0f0428c854112de1b8c03180d700860a0c37f82bf065617fc30085a10fb218c432d825704aa1ff42a38971069a11bc207404384fa116c12c82ad07b61f443b2402f892a21a2005c0550a46002c00a8043076a019405380cb06b608ac1fd802f01be1b8c16182ef0ec608bc0a3831f10b61c0423a80590ea614b443885830eba032418940658456019411783fd00860ed4005801507f61c0406f876301b60384221821d07c61d740bc818f06c603ec28b81310c460ddc3a98635064202b409286e281c30194289880081b7005406f82e505d60fd4400851301b5037e02a800b01c1019611783fd00860ed402a800b002a0a0c1ac822b07f61c04032821d0422188c00682a10ea61d74497837f0642014415f85ff0c7a1f6406f876301c315b42aa841b1351037e28b84b313710196005805506b208ac1a982830a4600540bc83110bf227ac3ae82110906019417787630a5a24b431e83128087010c18e40898caa0f8c1b2404380aa211411885230016005405380cd017a032c10c80890456084c1fd87630dc608bc0a383c90e0201643a983310392010c3fb405980b2208a044c0cb014e002c00a8377072a08ac1fd87630dc61d4c190822f028e02b438080599306162202ac05500b2155c29a80890432269a044c05500b2155c29785350112037c2ee40898016015402c85570a5e0bf423887ef02ea096411b831e80b308ac02a800b07ae26a413b85550a5e01641fe820f08820d5428a405981c208ac02a800b07ae09dc2aa8535011214bc4d482fd046200541a886230422169412c805881c3002c02a82fd05260bda02ac22b00aa03840c38311001600543b28763080a1c04473802f070a0c744f583b5129214b202ac00b002a04dc11787e5131e22b4161822b0e021b8c1fd8763028e0f2447383850a4e14e4198835f12060aa41608054826f08ac18f800b107d01560b4875280170e14005805504c2083413840558016094c09b831f0526015413184730c09015614983310016094c11886db002a015429383110302011c2ee80bd08da0b8209bc00b04c20e9202ac00b04a609842a282df028a101418b878f072a003402a80bd0c0a04dc199835508e104de005825304c20b7c2028545028a0c5c3c78395001a015405e8605041e08c429380150a2a10fc1268059863e0bc4050813706dd0156129800b04c20b7c2028545028a0c5c3c78395001a08c4133852708a60ff4023805907d20934210831e801b03340c784e2801701541078211046204cc005856d0aaa211448583d708360032005c055041e08442938513046204cc066800b02860e1429c836303fa08bc150849a828701541078211046204cc066801505de14d44d340e1831e06041a840558662015206dc0cb07c5023614982b480ab149c02a851480cb15b42aa884512160f5c20d806480ab002c02a808d01b615540f483fd0b79036e046800b002a110c1fe821d02de063c17282eb05d20c741fa824d08da0c7a046c52700aa08c40058015017a032c2e28181011a010c16189dc811b155442283d7086901560058527002a15b41778055017a03142e28043870a143c02182ad011a101c51a815280ab143c264400b802a01542a280e105de002c188827d06b21312005c0550a8a005407082ef0286002c37983d907d60c0c2f9400b80aa151400a80e105de149c118800b01b607e40a1830702a214b44b2831f041a0a4c21484a908da0674374414380aa151400a80e105de08c400580db02a214b41da82470286024628b81f90121050e17387888267011c31b40e181c210a44ee40e181c20e142ee40e18a4e144c06fc3510b8a0d9a02cc3950bba144c1a885c51389015619e80df00b2090407086f90196015406f80590482038400a833d05de0c0c3ce40e1867a15b42aa8803108a106c2c940df8a4e0c7c106829308e60d442d280df108a242c1eb806481bf0c7c149820d08e6149c2e28351002a037c29a82ef06c1037e00a852704621b640a8831f02661ef411780f70a5a0c1c3c681f90339016611880590db2180c06f4059846208bc02c81c681bf08c438a8059870a06ac293833d002a037c2b682ef0db201640a882230bd617bc02a85b10c6a0cc400980a703161e3206fc4c510b614b4293887908d61592064c7d90c7a145c21684b31342081c2a082450a0e153c19489b0808b053411240158562005201bc1f30eb900560a1822f046208ac01b825301920bd438b86db072207ac42d86fb08ea00543c780df098a1014022830e81bf149c17a82ad09360934188831f053a22b2022c24700a2094c3c181f909661d5c12687d50bd617b418f817902fa16c42e585ab061a06d427580e10646037a00ac03704a6050c11882f50722216c23a81eb0df60cf436d822f0e2e149c3c180c904560acc4388399080a10b400a84270f9500de2938389028608ac3b280450ec60564132875904561d9401b820d05ed00de11583cd0dc6005c1fe80370c46) (ReplayFast.packedGroup 6 0x1d844ee808f042e014c0e8823680a7023c50a8675008e033c3dd881700ae1f1c0298479014a24ba029c08f00ae1f1c012c02504521d8410d82170486285433a804702f20cf406788730f76205c359877b01b207e4259889904a2093c0328091010e01cc2e5863f0b3206dc4a9885500a5015e06481db037e08a44f68049011e285433a8047042e063c0bc833d019e1eec3b0822d0aaa15642b782a702121e2c2ce88cb01460414210807d00ae0bec04980f1059a0b5424c8469097227ca064c08f042e073c11b408f8192023a012c3c1076a0f340128046811f08a406a407783be01dc0f28203039a023c17282eb13360fca06dc1c10479035606a831e81af08a406ac24d0ec1033e114876113ba0c44064c8ad085202da059c127008d02ae126898f063d029606780c909721acc3bd847509061eec21b82290ec207e406a8167030a26ec05284590f5212ac1418519079a2624032880f0c320ca41a7824f015602cc09f40d584521d8424187bb016e0934223831e819f091c06740c98192000424187ba81930004064847508fa000421b82b3088a218c29881ef09ba12840d580a5034d033e11487608197105c0c940c9890e1e2a05dc3d9008d02d620080bb076500960ad8024816303ac0fb409f80021d8204cc00113d90256065804681070cc41c1874080370a5c0fa801a80ff000438940658bd619dc1278251029101560b08046809708341fe88ad020e074c11e404980021f22023c0010ded010e08d862a8083031405e80cd008e275a01bc3310bf900c612485e1023900be288845a804b10a405a88bb08a9006e0c1839e802f03340c985110885005610880bd088500460df81d880170cb4055834a80070c441f3845a800308ac00580010072000c0538015002e00441fd874f0d2e1b8c1bd83c3028e006c3b18519045e1c0401285270eca01643a987850c2e13d43ae847509660c2418940258022005400d876307f6002c00080390006005c11787010dc6051c1e180a7004a1d743c280590ea50096380803907f60dec259800f111e1d4c324856909e9006e00580010072004400a83fb03d21d742ab8003002e1b8c118890d120e15541f983ab0dda1d4c29384f504320e6a008c2310022149c00580010072008417a801b0db1004600580010072000c00b80110016000401c802102e500462a280150016000401c80210006005c012817f04620042012c3c1004208c401740018006002c00a82310456010c2b680010d9e0fec36c801707821afc008802f0da5000600a800b000608ac10d8533008615b400087ab045e1c2c0128759046200c4377848513b900c63ac810d019e093404e831e804b1d6401880c70dde00dc1e482470eae1e942f482b708b90006021856d001608c411585350a66000c11780a7002a008400b837b0e021d3c34b87630dc60f0428c80010d420c7c3a9809d019e00c401282d105aa0aa4157831b0a4211f41ab83cf0c5a18e431780d50fae165c3e7888f033e0c54480804107760632021c00b046208ac29a85330a5e08bc00180a7002a0bd44ed876509221c041fd801706f6243437183c3028e1a843a980430c46026404f84d706e22664268847d03420aa4327846680870dec018802505a20b5415482af06360dcc4ce8356800300840004037828e03643ac849104a6180c07b89b50792091c04840138ea615ec3c64003845608c4009800b006e0c440014037806e1e92001c8ad063e093400140118db2004435f40138006002c00988b104a6002c01c8445136a07b44ab801504621b3c4b2831f115a0ff40bc818f008e010c12386750ddd010e0fc822310ba044c2f44013800608c400a801307820ff4010824d063e22b40c78133005e19d435f402f8296043a009c0130042149c11886d904ce006e422890b0aaa106c46a87da8027002c18c40038016005411883fb0e9e1a5c3ac83fd045e1c0400d81790622063c01b86230a36120c00987630006185430f861b0bae1f5c33f85970ba21f4c492802f0eca276c12e856900ca0124227858f096a1384041402f80161d6428d801507f615b42aa84ab12420152001c00b0eb208c418880370a3600541fd80030a4615b42aa8845083609dc502805507561b8c03f804280070254241875902f20dec3a7876513b600bc31d86450bae1f5c12d85970ba215a40248003009602c411080e4809302541bd86970e9e105416c80d100a201243a94065812a0dec34b874f05120a3c3a9841501a201261c5833909ad00be24187590a3605e41bd86970e9e2494024802f0c62196c3428065051a032449d80d701b605dc1db84de81b71a5c0cb40d784120664241851b06f607ec192814f01f213a420c85c7067e04ba064c37b0b0a075449b814f032d019628d8925089e218422884b502e210c414c4049851e02c4430402f8c9615a42e585b1090605e43ac837b0e9e0b6402480510ea6123c02a8535055e207a009c01507f6002c3ac83fd0036063c3118231062200dc0bc822f0a360f0438081310c3a003c3a984b307160ce401786770c7e176c4bc842b002500be28d837b09660f041698547015e15043718675063d006e00a83fb00161d64117870107fa0dec34b874f046222b418f821d0a1a144c1088623003600bc01b851b090601943b183c10a8212cc18485470c5e19dc4b886190c7e))) (q (q (ReplayFast.packedGroup 6 0x18d441180370f15013600087a900e612cc28b8245100a06bc33b878b0c7e013410e897307060032026c179042e05bc4bc4047828e0f2406c8045814e01643c587a90e6e0e0c0e440418002017c0b4818701da060c013800f0f521dec020831f011a228c106833b00ae1452020c517040e0114402400f828e0f2424184b300021acc3bd8517015e0dec007810301e21e2c2d7862f0cb2015c07180e90fbe0f1c06883f700a60c7c451804909960214273853d035a0ca406b861d1221009e0c180ed008200040c3816900be011c01387a8808f02540588001012a0104056826d00ce09ac03983fd00be05a40c380ed0306013407d8545008e012408880fd023a073403084c703b5011e04a806700e6000401886e7087a1454108897305da018c023403181760ebc09040278a8a0cf4018831f014a009a018c261090612cc1e080310c5e25c4000837b0d661dec28b8541079619dc30c863f00b50136000804d0f52001404a831f016322b42ce8101012501360d0842d090612cc000877b0a8a098419e83c10062176432485c9027603e405880f5063e009e013804c81eb12cc2a08207008a0f2a058c1a10a422574000877b11da02940b3831f0346079a056c0010d661dec0c180ed0082061c130816900be034c18f80ad0f5202540398005016203d41378067083e1b9c07f80bb02360eca07ac05f02d2061c02080ed03060004069831f04c21dec35980ad000a052c0a4815d00f9001600087a9012a081c2a0848309661acc3bd85170a420954022854707720ed4044883d05060ddc002404583421484338867d0cee19e42eb85d10c7e16ac02240ad8a82120c259851707820dec1e580310cee18bc30c863f12e2016e2a1895301590016103842d0342112c31d86450bae19942cb85d104ae257409d8005065d014e1e0837b111e18bc4d98517048a20144b0823f0cfa0a3c2e180f500a60c9c2cd805a8063145c31e82730061043e08a823a81fb043c088811d00fa1b9c05d81748067080420f803301fa08540b98046830f00040c387c6804f08040a48026830f01040c2c109120e155c0d880010dce039e1d480e6825f03ec0974183808201fe113807e830306c4418855682ff0f0c057800b050d05d607f83b282e7018c3144171800226442d2835500e505be215842d01f614520aec11102b903de1138040816303ec08e812680d70104092838101620f741e8806b0dcd02c601780f70162108a0b4c0410263049401780e780ae04ba020c131013e039c02089dc809b08340264131813e012c010c02101db009404740318fb200c42a640e7804a03ba035c0fb02610136073804d00f900c63ec863d0a2e03b42a3806b051a14fc2a0803082070dec1f7402780c202cc023810302020fc420e802703820f120b1c4a3094214c208bc02d0111039e106834081a708341a0804d083e01f40a4826e80cf050c03380b2809b03f411c4005822e039c02680d3000a06640bd81b280bf00043dd402780be0c1417d802703bd0106020848880d30e0c034816302a901062148040805b00b4059416186ba1b120aec0fb024d056e00087c682b3142410d838d06ba116209bc383026d055601b815501b903de198838100ae00bc07b845e8273071411b4137866200dc06e81c90272114c09b4155827204da095c37d00a204ac437415382021182098c11d005e04c208fc25b00e1043608683f4808f047c02341218242011a0a8c3e5008d05361ea804682970554023406180c2011a031c063008d031e063804682930574023414587da011a05cc0b9008d019e033804682870fac02341038206011a08cc119008d03fe07f804681fb03f40234115822a011a080c101008d04fe2ad840c826f156c20541338ab61372024c56b009104c62b18048825f159c02441278aca0122092c5770091047625f8048823710240244113880e0122088c4c30091043e2b08048821315c402441058aea012207dc4b9009103de1c187f081e3146418440ef800208ca015c001005501b628f806c81db145c4dc40eb8a360c2a072c5190521038628c836881bf146c21740d78a2e04c2029c3c300a5035628e819a819f060c19a40cb8a421fb2064c51d06e5031628682d6818710dc0c840b78a320eea055c37d06d902960008a0e814710e4065408d841a0232049c001142900960008024812300043c5408f80021b5a043c0010ef501961f4848080a702bc0a38110809700043d4402f88060122012c04b004a1ea4062827900ca0c44221805300ba00ba032c0250f5203140328393107a021c1ef87c6810f012c01287a900ca03141c9883d07ba1b9c1f080470f7601cc11489ed00921d8440b8545048e253c241824d0c820c7c216820d05f101ce28983e280cb08a43b089dd009600943d4898f142a01943e381e10ab20fa4210406584521d8401287a9131e285433a8047029608343dd80c5102e090c1e48090809700943d480c504521d8440b82eb009601941da899107b21f1c02382470296033c04887ba80cb08a43b080250f520314171833306ca0d841cb827900a60a940c780aa80a70054150862880970ccc1c983d106c10096114876113ba009411489ed0092014c0f0820d0186012c05b80ed01de070411e83b1075e207202bc52b0091009606b831f0f8e033c3dd88170906009404740538452) (ReplayFast.packedGroup 6 0x2c2a3885100f1017e24380af06fa01441a4861f0c36096c2cb85a1025624fc15d400b890e0df405783cd0a76038444782850b5e1964341825b00160212019c03300b7089c4f6404f8afa024a021c2110172027a004c12300120752005c53b05ba12bc267805b00da097402140098332013c0cb40038012002c02f81850005017e04a80088017002403089ec8013009c3d4800900421d82004c7c7044e002438980270f521dec359806501da0dec02f878b00a21a842438321008e0c7c034867d0cee19e433d85970c0216ac31a81410e3e0afc141807b03c6002a034c5410642121c028837b012e14641e0802700ca0f2c3fe84ab095e01ec034828303be0afc37f841f0c020cac0948631024609544b8810a80cf00fc01b8283095625aa02fc09701da03ec01387a900ca017c0398067007e25cc255805d050608744b180a70c5225dc214821e8013089c38980270f5203b4004878b04b21a8403ac31f008f02940204009808e019a001c02700ca026404b8003013601d403482ff02c20a8c0ee83fd0082002403b4071814e0102019c0470065018604c8555004e025c034826b00e1011e032805f008d00ce25b806500be0abc0b68060804f000401380330f8d022604c80890166000a05ac333070202d2019c09700ca026404480330167026400a855904f60d741fe40278a8a000401340b1831e00fa002c0bf0009028e0ac8004802f005c0024015802a0012041c0830009006e00d80048143203c00240038006001204fc4430009026e1a2800481330f9c00240978622001204ac1890009024e0f4800480bb0174002408983260012043c44900090206067800480fb0204002407b832a001203ac3f9000901ce061800480e31234002406b83ea0012034c09b0009019e15c800480cb10dc0024007800e0012030c5250009017e245800480ab24a40024053846a0012026c69f0009012e09a8004808b256c0024041888e001201fc459000900f614d8004806f115c002403388b60012018c43b000900b614b8004804f03b43e380270ec201d4002809901f60c4410e8a33019a001c40740278742003c016802700d500b60078027005a28cc21482f6805b00141a38015088618a400b88db07a20172013c0d9067a051c1e48045000a020c3c5800501b20a541a38437002a111c314831f06420a8412281950aa1003e0028095068e005422186290146236c0138030801709d401f85fb029e18941674005810e002c025800f000200b400287c704b20c7c149820d00ca167401e8236800b003c04c8001000a00cc1e4805f12920e82016c001005a00dc3e3403d8852041c0e286e6806f003c0198025026e0cc425b80dd041a16ec0b88060805b000407686b3001e00cc00283c900be00b40de878a805b00cc034800e800b003c04c8087000a00dc0a280950aae022413688ab00590016002807e806302ec373400582b603b401b8031001600cc02f8005063e00f40204031806e003c076803105ee00f60a5814900fa0254039820d007a22cc1b54031812a00043598033001e017c018878b037a0ed408b4041812a019c1fe80010526083404b86290176054c373403d8296052420f807d037e043c0ed40378096002e00080d700660134076803d0786051c057800f00be246c3c5805306f61acc3bd831f008200dc0bd803b09de002a01dc61f0b2e047a005c05f02f605f40578033028e0f0c1bd851b001e002c01d817f0352070c2c384cf0ba6096c0dc849f00e1014e02f851b0066003c31d87d70ad212dc157837b0c8a190c2cb861d0c6a038c1a5841301a2059201bc05f090602bc019837b001e05dc01b861f0b2e24040cb403780be120c28d8925015e00cc1e1837b006e003c12980eb001600ec1a5817f0386055c0af85050332177c2ea825b049606ec00e816a8083017c28d8033001e248c0208614807b003c129809f006e1f1c06e803d04da060201ec20d014a27bc04b8153106100de0008033001e14ec2a2894f079600cc33880250dae0dec007804d0782097428f805f0a3619dc30c85430cf216ac31f85d70d661dec2a2894f0906096c4a98465127600f40378052806700dc02580250002003c129809f00f6015406e820d014a025c0a8814d0dce0714214815308c200cc049811903ad025e059812100c60404214862880f7000406e80b1009a1b5c06380af0d661dec00783cd0a76017c28d8547090619c433b86790c3218fc2d580eb01be039449d878b070e167402f800f0fae15a424180f30142025c2a584d700f60fdc19483a681bb0c7c06bc259001d031e2a2894e8163003c129809f015b00043e3857d03620f4c2ab408d831e031c10e4085927e247c12d813d031901ee007805f03aa161403d81fb032d00de0078037013101862ac808d0b8a072a01bc229001e0bdc0008061001e017c2598085071e14ec28b804d041a02b41da83d107ba151c373867108c21f5c0508569006d02b6214800c810b003c17b8001011a0a4c1c08673085228ca030c0010f8e15f4213405b83f60a2a029c22504160efa006c00d03fd0136007825300fe027a009c0130f15011e2988163057a07bc0994041825a16a2018c15500620372013c09502860a7c044400f82d203b40138147030e0f2402f80010306036400787a90082011c026831f0b3a22b4050817901ae)) (q (ReplayFast.packedGroup 5 0xc84006807f0356002c00080ed052a1274003400d8002003a004c00300fe06ac002800b055a041436b878b093a00243d4839d0d4203140058097004e0132004c00300160014082878b064201fc0d5849d052a1b5c00780078006002c3c58331000a015c02882ad040a03441ba8113012e014c04386e6800b0094003807f015a00240ad80010dae003435080050f51002600582610026012a003c229012e000c03f801108fa13440d580150a76002c00080ed001a1274359877b04b2014418f820d0082029c00387a9009a0df41e6842b0196194432485970ba21f3c3ec888f015202dc05587fd095e0022003c0030002002c15683811466033400389030062020405180b4802b00541e4807f002203b40a3825900b201c418f4015802201fc0d580030a8a002c0008097004e04fc24e8037095611ec007803880230244005c0010016004408485550aae039c0f0401180160264049801f05ed003612c8074800b02640448015002e0012005c22b0f8e002c00e8130801700343d4800b079a146400e8003044e1c4c12c831f08fa134429d83870036195c33885470956007c00881f1083e13a418d80188023007c04b826f011609a4008401f812e22b413581df082200a404e86288037000c0d0847d0fae097c1de88890191003600e806b005a00341ee801e801b00741c7801b0019007e03e86e6803b000401287c7003e089c36b87130006002c3d481a10a421dec35980210006015c3bd847d003a0c7c10680410682027409c84b1024e0124135802b0226017200ec003015e0dec1e482450b9e226c1a1867b0a02192400e84cd08c500860058003015e0dec28c81a10a42051c081847d09a2008406a84630076265a010c53b015e0dec28c83c90c92192c3e787d9111e1a1449183a31075007e005802d06620114041838303fa02f40028a3312e6285402a8305021a0eb428a805704b2036c18f400b8002002c023831f04b204c2005c22900421f1c1d080030dae0acc04b80470086009c18f85410016007c1fe821d0c5200f40318035058e0b24062401f8006011c18f825908fa081c2a0852103420f0428c877b0d66029c476810302ce00bc30a861f0c32175c3eb85d10cee095412b82250a8e030403785fb003e0aac2708466805f0dec452832900ae0282005c097007e00dc0058283095625cc4bb80a7013d009e0218511006202341404021801e1ea2001c0010005002e01e80b08007000c3b0802700421ea2001c003001600bc0058003024a04ba005c00313da013c01282f70dae016c38987c70a76009c3d485190ef61acc001806500661e2c1be8047079a02bc02f828300f6) (q (ReplayFast.packedGroup 2 0x3dc0774001804a00140988003000a00040c287c68007000c0068009000e00e428c807f034200140058091011e000423f8825073a16b42d780570f9e244419485050a02008a006c009000e00e428c83c100fe00441bc8321000611fc0d5800b0002025c07680d3004e1274028831f0a82019a003c0030022) (ReplayFast.packedGroup 0 0x250002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478430 : (runProg 6 (evenMask 217) (s2478430,get4 s2478430 0) p2478430).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h27 h31 h43 h56 h60 h64 h90 h92 h94 h107 h120 h122 h125
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478430 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1222,(R u107 Z2409 107),Z3654⟩,⟨(R u7 Z335 7),(R u101 (R u65 Z1704 65) 101),(R u56 Z2659 56),Z3881⟩,⟨Z631,(R u101 Z1937 101),(R u57 Z2926 57),Z3984⟩,⟨(R u90 Z895 90),(R u107 Z2250 107),(R Z3311 u120 120),Z4100⟩⟩,⟨⟨(R u1 Z39 1),(R u31 (R u27 Z1358 27) 31),Z2483,Z3733⟩,⟨(R u65 Z424 65),Z1758,(R u101 Z2729 101),Z3916⟩,⟨(R Z701 u94 94),(R u56 Z2028 56),(R u57 (R u27 Z3014 27) 57),(R Z4005 u22 22)⟩,⟨(R u27 Z926 27),(R u37 Z2285 37),Z3382,Z4131⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1503,(R u121 Z2532 121),Z3780⟩,⟨(R u90 Z478 90),Z1847,Z2797,Z3940⟩,⟨Z765,Z2126,(R u57 Z3112 57),Z4056⟩,⟨Z1054,Z2341,Z3456,(R Z4159 u60 60)⟩⟩,⟨⟨Z287,Z1606,Z2615,Z3831⟩,⟨(R Z567 u28 28),(R u101 Z1890 101),(R u56 Z2863 56),Z3964⟩,⟨Z800,(R Z2166 u122 122),Z3245,(R Z4076 u60 60)⟩,⟨(R u31 (R u7 Z1137 7) 31),Z2368,Z3604,(R u31 (R u7 Z1137 7) 31)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u57 (R u27 Z1250 27) 57),Z2424,Z3663⟩,⟨(R u71 Z362 71),Z1726,Z2675,Z3897⟩,⟨(R Z647 u69 69),(R u101 Z1941 101),(R u121 Z2936 121),Z3989⟩,⟨Z903,(R u107 Z2255 107),Z3322,Z4108⟩⟩,⟨⟨(R u65 Z66 65),(R u92 (R u90 Z1432 90) 92),Z2487,Z3756⟩,⟨Z444,Z1765,(R u101 Z2745 101),Z3925⟩,⟨Z705,Z2064,(R u121 Z3036 121),(R Z4010 u22 22)⟩,⟨(R Z968 u91 91),(R u101 Z2304 101),Z3390,(R Z4137 u60 60)⟩⟩,⟨⟨Z141,(R (R Z1521 u22 22) u26 26),Z2560,Z3786⟩,⟨Z484,Z1864,(R Z2802 u120 120),Z3947⟩,⟨Z772,Z2139,(R Z3180 u64 64),(R Z4062 u60 60)⟩,⟨Z1064,Z2345,Z3509,(R Z4166 u60 60)⟩⟩,⟨⟨(R Z296 u69 69),(R u92 Z1649 92),Z2623,Z3854⟩,⟨(R Z572 u28 28),(R u101 Z1899 101),(R (R u56 Z2884 56) u64 64),Z3968⟩,⟨(R u1 Z814 1),(R u107 Z2201 107),(R (R Z3261 u95 95) u125 125),Z4080⟩,⟨(R u71 Z1165 71),Z2372,Z3615,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u121 (R u90 Z1271 90) 121),Z2457,Z3670⟩,⟨(R u71 Z369 71),Z1734,Z2682,(R Z3902 u22 22)⟩,⟨Z678,(R u37 (R u7 Z1974 7) 37),(R u121 Z2943 121),Z3994⟩,⟨(R u90 Z908 90),Z2261,Z3328,Z4114⟩⟩,⟨⟨(R u65 Z70 65),(R u92 (R u90 Z1436 90) 92),(R u57 Z2497 57),Z3760⟩,⟨Z455,Z1814,Z2758,Z3930⟩,⟨(R u71 Z733 71),(R u121 (R u107 Z2093 107) 121),(R u92 Z3087 92),(R Z4015 u22 22)⟩,⟨(R Z992 u28 28),(R u101 Z2320 101),Z3434,Z4148⟩⟩,⟨⟨Z161,(R u31 (R u27 Z1559 27) 31),Z2565,Z3792⟩,⟨Z493,Z1868,(R u56 Z2811 56),Z3953⟩,⟨Z777,Z2143,(R Z3184 u64 64),Z4066⟩,⟨Z1108,Z2356,Z3515,Z1108⟩⟩,⟨⟨(R u7 Z316 7),Z1659,Z2642,Z3873⟩,⟨(R u92 Z591 92),(R u37 Z1909 37),(R u57 Z2916 57),Z3973⟩,⟨(R u65 Z849 65),(R u107 Z2220 107),Z3294,Z4090⟩,⟨Z1182,Z2376,Z3619,Z1182⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u92 (R u90 Z1317 90) 92),(R Z2461 u64 64),Z3710⟩,⟨(R u65 Z415 65),Z1753,(R Z2695 u120 120),Z3910⟩,⟨Z687,(R u101 (R u71 Z2000 71) 101),(R u57 Z2952 57),(R Z4001 u22 22)⟩,⟨(R u27 Z919 27),Z2266,Z3351,(R Z4127 u60 60)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z1496 u94 94) u95 95) u125 125),(R u121 Z2519 121),Z3764⟩,⟨(R u90 Z472 90),Z1841,Z2784,Z3936⟩,⟨(R u71 Z749 71),(R u121 (R u107 Z2106 107) 121),(R Z3099 u122 122),Z4052⟩,⟨(R (R Z1044 u5 5) u22 22),Z2332,Z3443,Z4153⟩⟩,⟨⟨Z188,(R u31 (R u27 Z1566 27) 31),(R Z2591 u122 122),Z3827⟩,⟨Z546,(R u37 Z1879 37),Z2850,Z3958⟩,⟨Z794,Z2154,(R (R (R Z3209 u94 94) u122 122) u125 125),Z4070⟩,⟨(R Z1124 u94 94),Z2362,Z3574,(R Z1124 u94 94)⟩⟩,⟨⟨(R u71 Z321 71),(R u37 (R u1 Z1678 1) 37),Z2651,Z3877⟩,⟨(R Z623 u5 5),(R u101 Z1932 101),(R u57 Z2921 57),Z3978⟩,⟨Z864,Z2234,Z3302,Z4094⟩,⟨(R u56 Z1200 56),Z2385,Z3644,(R u56 Z1200 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R Z1233 u120 120),(R u107 Z2414 107),Z3656⟩,⟨(R u7 Z338 7),Z1712,(R u56 Z2660 56),Z3882⟩,⟨Z635,(R u101 Z1938 101),(R u57 Z2927 57),Z3986⟩,⟨Z897,(R u107 Z2251 107),(R Z3314 u120 120),Z4101⟩⟩,⟨⟨(R u1 Z45 1),(R u31 (R u27 Z1360 27) 31),Z2484,Z3750⟩,⟨(R u65 Z431 65),Z1760,(R u101 Z2732 101),Z3919⟩,⟨(R Z702 u94 94),(R u56 Z2030 56),(R u121 Z3026 121),(R Z4006 u22 22)⟩,⟨(R u27 Z935 27),(R u37 Z2287 37),Z3384,Z4133⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1504,Z2537,Z3782⟩,⟨(R u90 Z480 90),Z1848,Z2798,(R Z3941 u22 22)⟩,⟨Z769,Z2130,(R u57 Z3117 57),Z4058⟩,⟨Z1056,Z2342,Z3458,Z4160⟩⟩,⟨⟨Z290,(R u31 Z1608 31),Z2616,Z3832⟩,⟨(R Z569 u28 28),(R u101 Z1891 101),(R u56 Z2871 56),Z3965⟩,⟨Z804,(R Z2167 u122 122),(R Z3258 u125 125),Z4077⟩,⟨(R u7 Z1139 7),Z2369,Z3610,(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u57 (R u27 Z1251 27) 57),Z2432,Z3665⟩,⟨(R u71 Z365 71),Z1727,Z2676,Z3898⟩,⟨(R Z651 u69 69),(R u37 (R u7 Z1962 7) 37),(R u121 Z2937 121),Z3990⟩,⟨(R u90 Z904 90),(R u107 Z2257 107),Z3323,(R Z4111 u60 60)⟩⟩,⟨⟨(R u65 Z67 65),(R u92 (R u90 Z1433 90) 92),Z2488,Z3757⟩,⟨Z447,(R Z1787 u43 43),Z2753,Z3926⟩,⟨(R u7 Z710 7),(R u57 Z2070 57),(R u121 (R u107 Z3037 107) 121),(R Z4011 u22 22)⟩,⟨Z970,(R u101 Z2307 101),Z3401,Z4138⟩⟩,⟨⟨Z155,(R (R Z1522 u22 22) u26 26),Z2562,Z3787⟩,⟨(R u90 Z485 90),Z1865,Z2806,Z3948⟩,⟨Z774,Z2140,(R Z3181 u64 64),Z4063⟩,⟨(R Z1072 u69 69),Z2346,Z3510,Z4167⟩⟩,⟨⟨(R u7 Z303 7),(R u92 Z1650 92),Z2626,Z3861⟩,⟨Z573,(R u101 Z1901 101),(R (R u56 Z2885 56) u64 64),Z3969⟩,⟨Z833,(R u107 Z2217 107),(R (R Z3263 u95 95) u125 125),Z4083⟩,⟨(R u71 Z1167 71),Z2373,Z3616,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z1279 121),(R Z2458 u64 64),Z3703⟩,⟨Z386,Z1735,Z2683,Z3907⟩,⟨Z679,(R u101 (R u71 Z1988 71) 101),(R u121 Z2944 121),(R Z3996 u60 60)⟩,⟨Z909,Z2262,Z3335,Z4118⟩⟩,⟨⟨(R u65 Z71 65),(R u92 (R Z1445 u91 91) 92),(R u57 Z2499 57),Z3761⟩,⟨Z458,Z1818,(R u56 Z2764 56),(R Z3933 u60 60)⟩,⟨(R u71 Z736 71),(R u121 Z2096 121),(R u92 Z3096 92),(R Z4016 u22 22)⟩,⟨(R Z994 u28 28),(R Z2325 u125 125),Z3436,(R Z4150 u60 60)⟩⟩,⟨⟨Z163,(R u31 (R u27 Z1560 27) 31),Z2567,Z3808⟩,⟨(R u27 Z496 27),Z1869,(R u56 Z2813 56),Z3954⟩,⟨Z778,Z2148,(R (R Z3205 u122 122) u125 125),Z4067⟩,⟨Z1109,Z2358,Z3521,Z1109⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u37 (R u1 Z1666 1) 37),Z2644,Z3874⟩,⟨Z599,(R u37 Z1911 37),(R u57 Z2917 57),Z3974⟩,⟨(R u65 Z851 65),(R u107 Z2221 107),Z3296,Z4091⟩,⟨(R u56 Z1189 56),Z2377,Z3620,(R u56 Z1189 56)⟩⟩⟩,⟨⟨⟨Z35,(R u92 (R u90 Z1328 90) 92),Z2471,Z3712⟩,⟨(R u65 Z418 65),Z1754,(R Z2696 u120 120),Z3912⟩,⟨Z689,Z2011,(R u57 Z2954 57),(R Z4002 u22 22)⟩,⟨Z921,Z2269,Z3372,Z4128⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z1497 u94 94) u95 95) u125 125),(R u121 Z2523 121),Z3775⟩,⟨Z473,Z1842,Z2786,Z3937⟩,⟨Z758,(R u121 Z2109 121),(R u57 Z3106 57),Z4053⟩,⟨(R (R Z1047 u5 5) u22 22),Z2335,Z3449,(R Z4155 u60 60)⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),(R u31 (R u27 Z1571 27) 31),(R Z2592 u122 122),Z3828⟩,⟨Z547,(R u37 Z1880 37),(R Z2855 u120 120),Z3959⟩,⟨Z797,Z2156,Z3211,Z4072⟩,⟨(R Z1126 u94 94),Z2365,Z3577,(R Z1126 u94 94)⟩⟩,⟨⟨(R u71 Z330 71),(R u101 (R u65 Z1692 65) 101),(R u56 Z2653 56),Z3878⟩,⟨(R Z625 u5 5),(R u101 Z1933 101),(R u57 Z2923 57),Z3979⟩,⟨Z868,Z2236,Z3303,(R Z4097 u60 60)⟩,⟨(R u56 Z1201 56),Z2392,Z3645,(R u56 Z1201 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1235,(R u107 Z2415 107),Z3658⟩,⟨(R u7 Z340 7),Z1723,Z2663,Z3883⟩,⟨Z637,(R u101 Z1939 101),(R u57 Z2928 57),Z3987⟩,⟨(R u90 Z899 90),(R u107 Z2252 107),Z3319,Z4102⟩⟩,⟨⟨(R u65 Z63 65),(R (R u27 Z1365 27) u28 28),Z2485,Z3753⟩,⟨Z436,Z1761,(R u101 Z2736 101),Z3920⟩,⟨(R Z703 u94 94),(R u56 Z2031 56),(R u121 Z3027 121),(R Z4007 u22 22)⟩,⟨Z956,(R u37 Z2291 37),Z3385,Z4134⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1510,Z2541,Z3783⟩,⟨(R u90 Z482 90),Z1852,Z2799,Z3944⟩,⟨Z770,Z2135,Z3158,Z4059⟩,⟨Z1058,Z2343,Z3485,Z4161⟩⟩,⟨⟨Z291,(R u31 Z1609 31),Z2618,Z3833⟩,⟨(R Z570 u28 28),(R u101 Z1892 101),(R (R u56 Z2880 56) u64 64),Z3966⟩,⟨Z809,(R Z2168 u122 122),(R (R Z3259 u95 95) u125 125),Z4078⟩,⟨(R u71 Z1158 71),Z2370,Z3613,(R u71 Z1158 71)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u121 (R u90 Z1268 90) 121),Z2435,Z3666⟩,⟨(R u71 Z367 71),Z1729,Z2677,Z3900⟩,⟨Z652,(R u37 (R u7 Z1971 7) 37),(R u121 Z2938 121),Z3992⟩,⟨(R u90 Z905 90),(R u107 Z2259 107),Z3324,Z4112⟩⟩,⟨⟨(R u65 Z68 65),(R u92 (R u90 Z1434 90) 92),(R u57 Z2490 57),Z3758⟩,⟨Z451,(R Z1791 u43 43),(R u56 Z2754 56),Z3927⟩,⟨(R u31 (R u7 Z719 7) 31),(R u57 Z2074 57),(R u121 (R u107 Z3039 107) 121),(R Z4012 u22 22)⟩,⟨Z982,(R u101 Z2311 101),Z3432,Z4139⟩⟩,⟨⟨Z158,(R u31 (R u27 Z1554 27) 31),Z2563,Z3789⟩,⟨(R u90 Z486 90),Z1866,(R u56 Z2807 56),Z3949⟩,⟨Z775,Z2141,(R Z3182 u64 64),Z4064⟩,⟨(R Z1075 u69 69),Z2348,Z3512,(R Z1075 u69 69)⟩⟩,⟨⟨(R u7 Z306 7),(R u92 Z1651 92),Z2632,Z3866⟩,⟨(R u92 Z575 92),(R u101 (R Z1904 u69 69) 101),(R u57 Z2914 57),Z3970⟩,⟨(R u65 Z840 65),(R u107 Z2218 107),Z3291,Z4086⟩,⟨(R u71 Z1171 71),Z2374,Z3617,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z1280 121),(R Z2459 u64 64),Z3707⟩,⟨Z387,Z1749,Z2687,Z3908⟩,⟨Z680,(R u101 (R u71 Z1997 71) 101),(R (R (R u121 Z2945 121) u122 122) u125 125),Z3997⟩,⟨(R u90 Z910 90),Z2263,Z3337,Z4120⟩⟩,⟨⟨Z87,Z1447,(R u57 Z2503 57),Z3762⟩,⟨Z467,Z1829,(R u56 Z2765 56),(R Z3934 u60 60)⟩,⟨(R u71 Z742 71),(R u121 Z2100 121),(R u92 Z3097 92),Z4050⟩,⟨(R Z995 u28 28),Z2329,Z3437,Z4151⟩⟩,⟨⟨Z164,(R u31 (R u27 Z1564 27) 31),(R Z2588 u122 122),Z3823⟩,⟨(R u27 Z499 27),Z1870,(R u56 Z2815 56),Z3955⟩,⟨Z787,Z2150,(R (R (R Z3206 u94 94) u122 122) u125 125),Z4068⟩,⟨Z1118,Z2359,Z3524,Z1118⟩⟩,⟨⟨(R u71 Z319 71),(R u37 (R u1 Z1672 1) 37),Z2647,Z3875⟩,⟨Z602,(R u37 Z1912 37),(R u57 Z2918 57),Z3975⟩,⟨(R u65 Z856 65),(R u107 Z2222 107),Z3297,Z4092⟩,⟨(R u56 Z1191 56),Z2379,Z3633,(R u56 Z1191 56)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R u90 Z1339 90) u94 94) u122 122),Z2480,Z3713⟩,⟨(R u65 Z421 65),Z1755,(R Z2698 u120 120),Z3913⟩,⟨Z696,(R u56 Z2023 56),(R u57 Z3010 57),(R Z4003 u22 22)⟩,⟨(R u27 Z922 27),Z2275,Z3373,Z4129⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1498 u94 94) u125 125),(R u121 Z2525 121),Z3776⟩,⟨(R u90 Z476 90),Z1843,Z2788,Z3938⟩,⟨Z759,Z2117,(R u57 Z3110 57),Z4054⟩,⟨Z1050,Z2339,Z3452,Z4156⟩⟩,⟨⟨Z284,(R u31 (R u27 Z1572 27) 31),(R Z2593 u122 122),Z3829⟩,⟨Z548,(R u37 Z1885 37),(R Z2856 u120 120),Z3960⟩,⟨Z798,Z2161,(R u31 Z3226 31),Z4073⟩,⟨(R Z1127 u94 94),Z2366,Z3578,(R Z1127 u94 94)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u101 (R u65 Z1698 65) 101),(R u56 Z2654 56),Z3879⟩,⟨Z628,(R u101 Z1934 101),(R u57 Z2924 57),(R Z3980 u22 22)⟩,⟨Z880,Z2238,Z3306,(R Z4098 u60 60)⟩,⟨(R u56 Z1202 56),(R Z2404 u43 43),Z3651,(R u56 Z1202 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u57 (R u27 Z1248 27) 57),(R u107 Z2420 107),Z3660⟩,⟨(R u7 Z343 7),Z1724,(R u56 Z2666 56),Z3896⟩,⟨Z644,(R u101 Z1940 101),(R u57 Z2929 57),Z3988⟩,⟨(R u90 Z901 90),(R u107 Z2254 107),Z3321,Z4103⟩⟩,⟨⟨(R u65 Z64 65),(R u92 (R u90 Z1431 90) 92),Z2486,Z3754⟩,⟨Z440,Z1763,(R u101 Z2742 101),Z3922⟩,⟨(R Z704 u94 94),(R Z2060 u120 120),(R u121 (R u107 Z3028 107) 121),(R Z4008 u22 22)⟩,⟨(R Z964 u91 91),Z2299,Z3386,Z4135⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1516,Z2559,Z3784⟩,⟨(R u90 Z483 90),Z1854,(R Z2800 u120 120),Z3945⟩,⟨Z771,Z2138,(R Z3179 u64 64),Z4060⟩,⟨Z1060,Z2344,Z3508,(R Z4165 u60 60)⟩⟩,⟨⟨Z293,(R (R Z1632 u28 28) u64 64),Z2619,Z3835⟩,⟨(R Z571 u28 28),(R u101 Z1898 101),(R (R u56 Z2881 56) u64 64),Z3967⟩,⟨Z811,(R Z2169 u122 122),(R (R Z3260 u95 95) u125 125),Z4079⟩,⟨(R u71 Z1161 71),Z2371,Z3614,(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 (R u90 Z1270 90) 121),(R Z2456 u64 64),Z3668⟩,⟨(R u71 Z368 71),Z1732,Z2681,(R Z3901 u22 22)⟩,⟨Z675,(R u37 (R u7 Z1973 7) 37),(R u121 Z2942 121),Z3993⟩,⟨(R u90 Z907 90),Z2260,Z3327,Z4113⟩⟩,⟨⟨(R u65 Z69 65),(R u92 (R u90 Z1435 90) 92),(R u57 Z2493 57),Z3759⟩,⟨Z453,(R u107 Z1799 107),(R u56 Z2755 56),Z3928⟩,⟨(R u7 Z720 7),(R Z2086 u43 43),(R u92 Z3085 92),(R (R Z4014 u22 22) u60 60)⟩,⟨(R Z991 u28 28),(R u101 Z2317 101),Z3433,Z4147⟩⟩,⟨⟨Z160,(R u31 (R u27 Z1558 27) 31),Z2564,Z3791⟩,⟨Z488,Z1867,(R u56 Z2808 56),Z3951⟩,⟨Z776,Z2142,Z3183,Z4065⟩,⟨Z1103,Z2349,Z3514,Z1103⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z1656 u94 94) u95 95),Z2641,Z3868⟩,⟨(R u92 Z588 92),Z1905,(R u57 Z2915 57),Z3971⟩,⟨(R u65 Z847 65),(R u107 Z2219 107),Z3293,Z4089⟩,⟨(R u71 Z1174 71),Z2375,Z3618,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u92 (R u90 Z1316 90) 92),(R Z2460 u64 64),Z3708⟩,⟨Z410,Z1752,Z2688,Z3909⟩,⟨Z683,(R u101 (R u71 Z1999 71) 101),(R u57 Z2951 57),Z3998⟩,⟨Z917,Z2264,Z3339,(R Z4126 u60 60)⟩⟩,⟨⟨Z88,(R (R (R Z1495 u94 94) u95 95) u125 125),(R u121 Z2516 121),Z3763⟩,⟨(R u90 Z469 90),Z1839,(R u56 Z2767 56),Z3935⟩,⟨(R u71 Z746 71),(R u121 (R u107 Z2102 107) 121),(R u92 Z3098 92),Z4051⟩,⟨(R Z996 u28 28),Z2330,Z3439,Z4152⟩⟩,⟨⟨Z185,(R u31 (R u27 Z1565 27) 31),(R Z2589 u122 122),Z3826⟩,⟨(R Z540 u91 91),(R u37 Z1873 37),Z2843,(R Z3957 u60 60)⟩,⟨Z788,Z2152,(R (R (R Z3207 u94 94) u122 122) u125 125),Z4069⟩,⟨(R Z1123 u94 94),Z2361,Z3572,(R Z1123 u94 94)⟩⟩,⟨⟨(R u71 Z320 71),(R u37 (R u1 Z1677 1) 37),(R u56 Z2648 56),Z3876⟩,⟨Z609,(R u37 Z1915 37),(R u57 Z2919 57),(R Z3977 u60 60)⟩,⟨Z859,Z2223,Z3300,Z4093⟩,⟨Z1199,Z2382,Z3635,Z1199⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u31 (R u27 Z1352 27) 31),Z2482,Z3715⟩,⟨(R u65 Z422 65),Z1756,Z2722,Z3914⟩,⟨(R Z699 u94 94),(R u56 Z2025 56),(R u57 (R u27 Z3012 27) 57),(R Z4004 u22 22)⟩,⟨Z924,(R u37 Z2278 37),Z3380,Z4130⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1499 u95 95) u125 125),(R u121 Z2529 121),Z3778⟩,⟨Z477,Z1844,Z2796,Z3939⟩,⟨Z761,Z2122,(R u57 Z3111 57),Z4055⟩,⟨Z1051,Z2340,Z3454,Z4157⟩⟩,⟨⟨Z285,(R u31 Z1577 31),Z2594,Z3830⟩,⟨Z550,(R u37 (R Z1888 u5 5) 37),(R u56 Z2862 56),(R Z3961 u22 22)⟩,⟨Z799,(R Z2164 u122 122),(R Z3232 u64 64),Z4074⟩,⟨(R Z1128 u94 94),Z2367,Z3602,(R Z1128 u94 94)⟩⟩,⟨⟨Z334,(R u101 (R u65 Z1703 65) 101),Z2657,Z3880⟩,⟨Z629,(R u101 Z1936 101),(R u57 Z2925 57),Z3983⟩,⟨(R u90 Z892 90),Z2241,Z3309,Z4099⟩,⟨Z1210,(R Z2408 u43 43),Z3653,Z1210⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478430 ok2478430)
