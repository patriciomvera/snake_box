import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2106016 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359067) (lf 155653) (lf 155653)) (lf 8265006124671624773784) (lf 140200686117023) (lf 108203214782563847118798918)) (node (node (lf 1302663) (lf 12214255623) (lf 1302663) (lf 1302663)) (lf 1384489) (lf 876635) (lf 1144045712696983758)) (node (node (lf 30238247673875) (lf 117659019165736) (lf 30238247673875) (lf 30238247673875)) (lf 11745452199) (lf 12544200349672429731860) (lf 69827243663455)) (node (node (lf 981886983952621714) (lf 17047249022) (lf 981886983952621714) (lf 981886983952621714)) (lf 855785096552530086) (lf 6241869853) (lf 3375401))) (node (node (node (lf 1409392645) (lf 3539301) (lf 1409392645) (lf 1409392645)) (lf 15235113123) (lf 106115691389089) (lf 7047274537)) (node (node (lf 10805715085) (lf 1835015) (lf 10805715085) (lf 10805715085)) (lf 8560118009301034123400) (lf 6241755205) (lf 974899)) (node (node (lf 6715326495144419672198) (lf 139649520484396) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3288702993) (lf 52232641470487) (lf 17047486656)) (node (node (lf 8117414157133615939724) (lf 126458065109076) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1531963) (lf 69825364418591) (lf 3375413))) (node (node (node (lf 188423) (lf 3359091) (lf 188423) (lf 188423)) (lf 125905424130211) (lf 1859779) (lf 16040960235)) (node (node (lf 14161191059) (lf 10201194520) (lf 14161191059) (lf 14161191059)) (lf 59926672416805) (lf 778319) (lf 8523800663)) (node (node (lf 10330573015638421438472) (lf 12482895930) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 417827) (lf 5973401685) (lf 3178765)) (node (lf 12819112095) (lf 106115557187757) (lf 7181475939) (lf 3277119))) (node (node (node (lf 92919001325701) (lf 3506557) (lf 92919001325701) (lf 92919001325701)) (lf 56628540203047) (lf 98531217821735768159698950) (lf 7315693613)) (node (node (lf 5704491029) (lf 13892812828) (lf 5704491029) (lf 5704491029)) (lf 8707709974640019669132) (lf 5704933395) (lf 8523833451)) (node (node (lf 1269787) (lf 126456722931776) (lf 1269787) (lf 1269787)) (lf 20669825044) (lf 6376104027) (lf 3473689)) (node (lf 10625473221738958618640) (lf 34638576148511) (lf 13134550210374361710628) (lf 3244363)))) (node (node (node (node (lf 1335429) (lf 3211615) (lf 1335429) (lf 1335429)) (lf 2617548835) (lf 140200551866543) (lf 128108608413863)) (node (node (lf 1695919) (lf 12885426183) (lf 1695919) (lf 1695919)) (lf 10920940892388331929636) (lf 1794253) (lf 7449976937)) (node (node (lf 47832447000599) (lf 139649252048936) (lf 47832447000599) (lf 47832447000599)) (lf 16040452263) (lf 121510599237843) (lf 14093884496544902529086)) (node (node (lf 10477894764999764770828) (lf 14362992726) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 855784546461073558) (lf 12839352759550854397980) (lf 3506473))) (node (node (node (lf 4630814725) (lf 3457383) (lf 4630814725) (lf 4630814725)) (lf 55528088969251) (lf 12953526449) (lf 860201)) (node (node (lf 11879587985) (lf 15435874311) (lf 11879587985) (lf 11879587985)) (lf 10994736874783114616866) (lf 14027432133) (lf 811091)) (node (node (lf 18143619768341) (lf 13087719478) (lf 18143619768341) (lf 18143619768341)) (lf 4362477585) (lf 103367511432038939215151126) (lf 3252619)) (node (node (lf 2214846491) (lf 126458199326806) (lf 2214846491) (lf 2214846491)) (lf 94905178124557991190806554) (lf 140202833862871) (lf 3506485))) (node (node (node (lf 1237127) (lf 3506547) (lf 1237127) (lf 1237127)) (lf 125905424130181) (lf 6778691653) (lf 16040943787)) (node (node (lf 14161240211) (lf 15033630744) (lf 14161240211) (lf 14161240211)) (lf 97318390292645) (lf 1827023) (lf 7986667575)) (node (node (lf 119307280507029) (lf 15033909306) (lf 119307280507029) (lf 119307280507029)) (lf 3691405331) (lf 123709622509781) (lf 3244303)) (node (lf 12819095703) (lf 105565801365676) (lf 106993846205060452603936802) (lf 3408193))) (node (node (node (lf 756688309476966532) (lf 3408255) (lf 756688309476966532) (lf 756688309476966532)) (lf 96218610196643) (lf 5973270597) (lf 130307833233612)) (node (node (lf 117108257235091) (lf 125354795368476) (lf 117108257235091) (lf 117108257235091)) (lf 3288719399) (lf 14698586323) (lf 17114816731)) (node (node (lf 50031738707987) (lf 1695939) (lf 50031738707987) (lf 50031738707987)) (lf 11437260579116744491030) (lf 6376087579) (lf 3195163)) (node (lf 123705863954589) (lf 69823216672815) (lf 125909316706469) (lf 3375445)))) (node (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (lf 6644129827) (lf 9371810785588751483038) (lf 1071984270166769830)) (node (node (lf 2214731789) (lf 1597575) (lf 2214731789) (lf 2214731789)) (lf 101716705222823) (lf 1794243) (lf 1657385143260479568)) (node (node (lf 87421443301523) (lf 11543273516) (lf 87421443301523) (lf 87421443301523)) (lf 35737416622125) (lf 117112149942421) (lf 17114816751)) (node (node (lf 88521223397517) (lf 15302516836) (lf 88521223397517) (lf 88521223397517)) (lf 101717107875993) (lf 123709890928845) (lf 3309867))) (node (node (node (lf 13221568645) (lf 3244399) (lf 13221568645) (lf 13221568645)) (lf 2751766533) (lf 1597507) (lf 15638241449)) (node (node (lf 1543675923) (lf 85772107743256) (lf 1543675923) (lf 1543675923)) (lf 102815948431523) (lf 13758931085) (lf 2056419)) (node (node (lf 18143619751945) (lf 117659958689846) (lf 18143619751945) (lf 18143619751945)) (lf 106114751766697) (lf 122610110881943) (lf 3350935)) (node (node (lf 2080595991) (lf 17047486590) (lf 2080595991) (lf 2080595991)) (lf 138001528610971) (lf 8265145767599913156766) (lf 3424567))) (node (node (node (lf 1677795333) (lf 3449251) (lf 1677795333) (lf 1677795333)) (lf 1026915284114751620) (lf 125908377247941) (lf 893035)) (node (node (lf 46730922074131) (lf 92369446043676) (lf 46730922074131) (lf 46730922074131)) (lf 130303739125925) (lf 5436448785) (lf 1777849)) (node (node (lf 101715094446217) (lf 12885450816) (lf 101715094446217) (lf 101715094446217)) (lf 12550824099) (lf 123709622509721) (lf 3358995)) (node (lf 1318945) (lf 35738356244527) (lf 15772475619) (lf 3547567))) (node (node (node (lf 95118293049477) (lf 3539327) (lf 95118293049477) (lf 95118293049477)) (lf 127005875314855) (lf 5973352517) (lf 7449960495)) (node (node (lf 117108257235077) (lf 100066832859176) (lf 117108257235077) (lf 117108257235077)) (lf 4228243499) (lf 14698569875) (lf 1144052309766652090)) (node (node (lf 87421711769747) (lf 14362894422) (lf 87421711769747) (lf 87421711769747)) (lf 11437512784544503480342) (lf 16846135515) (lf 3178785)) (node (lf 106113677893785) (lf 96114251522628260181950494) (lf 1062977070778040484) (lf 3490133)))) (node (node (node (node (lf 1089541) (lf 3391845) (lf 1089541) (lf 1089541)) (lf 15235063971) (lf 175926223028272) (lf 7047274597)) (node (node (lf 3288604689) (lf 14227767303) (lf 3288604689) (lf 3288604689)) (lf 6789194545579406164104) (lf 1679437) (lf 1657384043480219696)) (node (node (lf 118209782161559) (lf 117659287601196) (lf 118209782161559) (lf 118209782161559)) (lf 4362477615) (lf 990909030104334484) (lf 1148555359906676926)) (node (node (lf 121508719763613) (lf 17047347326) (lf 121508719763613) (lf 121508719763613)) (lf 12953526441) (lf 1008927827197329612) (lf 3440941))) (node (node (node (lf 13221798021) (lf 3441009) (lf 13221798021) (lf 13221798021)) (lf 6778363941) (lf 811075) (lf 7315742763)) (node (node (lf 82814444134824463330082835) (lf 102264782405656) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1053937981860438178) (lf 8707854109071898083468) (lf 1859763)) (node (node (lf 10330320810210796666888) (lf 139650191573046) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 864788446912512144) (lf 972895731106496662) (lf 3514795)) (node (lf 6375596055) (lf 9224227824150620029082) (lf 15101321377) (lf 3359035))) (node (node (node (lf 2751668233) (lf 3391869) (lf 2751668233) (lf 2751668233)) (lf 30239724216359) (lf 954875284410613892) (lf 7315693613)) (node (node (lf 46731190542357) (lf 105563585773596) (lf 46731190542357) (lf 46731190542357)) (lf 6936768500368374268044) (lf 114912791199888) (lf 1040507)) (node (node (lf 7969822190145161576596) (lf 116561118134336) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 20669939748) (lf 14564368537) (lf 3277079)) (node (lf 18143888220177) (lf 35738356211743) (lf 1876069) (lf 3424585))) (node (node (node (lf 1187975) (lf 10470088732) (lf 1187975) (lf 1187975)) (lf 6715398561535624495238) (lf 12101532535097922191368) (lf 69826438324327)) (node (node (lf 954846693886673028) (lf 13087604776) (lf 954846693886673028) (lf 954846693886673028)) (lf 7449600047) (lf 51132995624981) (lf 208915397443676)) (node (node (lf 120409073885339) (lf 15302418532) (lf 120409073885339) (lf 120409073885339)) (lf 101717107859607) (lf 14698569883) (lf 3309861)) (node (lf 123708011454621) (lf 140200686117051) (lf 1892455) (lf 3424599))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3490139) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8265006124671624741008) (lf 105015911309487) (lf 108203214782563847118798886)) (node (node (lf 1433735) (lf 12214919222) (lf 1433735) (lf 1433735)) (lf 26940786663461) (lf 12175328519692063703106) (lf 1076488969238724782)) (node (node (lf 47830433718291) (lf 15033761832) (lf 47830433718291) (lf 47830433718291)) (lf 12819226795) (lf 12544182333624451366932) (lf 69826975227967)) (node (node (lf 1286173) (lf 14227767375) (lf 1286173) (lf 1286173)) (lf 855785096552530070) (lf 6241820749) (lf 3408169))) (node (node (node (lf 2483134469) (lf 3359079) (lf 2483134469) (lf 2483134469)) (lf 8338730055520019054755) (lf 12953575609) (lf 860261)) (node (node (lf 10805715081) (lf 1835143) (lf 10805715081) (lf 10805715081)) (lf 8560118009301034107016) (lf 7315628109) (lf 1007715)) (node (node (lf 7895918115861830975622) (lf 102266795671606) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 35737416572945) (lf 52232641372183) (lf 3162371)) (node (node (lf 8117414155484147122316) (lf 139652204838996) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 11585104751532957909034) (lf 12913148743045081579550) (lf 3391797))) (node (node (node (lf 319495) (lf 3391859) (lf 319495) (lf 319495)) (lf 125905692565667) (lf 1613893) (lf 16846266603)) (node (node (lf 10403111059) (lf 13892780056) (lf 10403111059) (lf 10403111059)) (lf 11068532859376786292772) (lf 909391) (lf 8523800631)) (node (node (lf 88520954929301) (lf 13893058618) (lf 88520954929301) (lf 88520954929301)) (lf 417811) (lf 48934106603545) (lf 3326221)) (node (lf 10671579287) (lf 106115557187741) (lf 6778806307) (lf 3309887))) (node (node (node (lf 92919001391241) (lf 3539325) (lf 92919001391241) (lf 92919001391241)) (lf 88858040197222780681601030) (lf 963883583311200390) (lf 7315497005)) (node (node (lf 5704425477) (lf 116558702215196) (lf 5704425477) (lf 5704425477)) (lf 8707709976289488437388) (lf 6107619411) (lf 8523833435)) (node (node (lf 32437673631771) (lf 139650862661696) (lf 32437673631771) (lf 32437673631771)) (lf 1499191) (lf 6241869907) (lf 3490073)) (node (lf 10625612834976808796176) (lf 69823216705591) (lf 13134568226422339960868) (lf 3260747)))) (node (node (node (node (lf 1597573) (lf 3277151) (lf 1597573) (lf 1597573)) (lf 2885984291) (lf 140200551866527) (lf 1071984270166999238)) (node (node (lf 927837191354318982) (lf 12886007872) (lf 927837191354318982) (lf 927837191354318982)) (lf 10920940888539839889416) (lf 1925325) (lf 7449976881)) (node (node (lf 47832447049751) (lf 100067101294636) (lf 47832447049751) (lf 47832447049751)) (lf 16040583343) (lf 119311307530437) (lf 14093884496544902398014)) (node (node (lf 10478164982626875818004) (lf 1835087) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 106115288719529) (lf 123709890978005) (lf 3522857))) (node (node (node (lf 9463472261) (lf 3506535) (lf 9463472261) (lf 9463472261)) (lf 3020202019) (lf 12953526433) (lf 15638257893)) (node (node (lf 14027202705) (lf 15436144742) (lf 14027202705) (lf 14027202705)) (lf 10994736881380318601250) (lf 15906513101) (lf 811059)) (node (node (lf 13745439023113) (lf 12214460470) (lf 13745439023113) (lf 13745439023113)) (lf 91880723694654925561987088) (lf 103367511405016791359471638) (lf 3285391)) (node (node (lf 2214846487) (lf 139652339056726) (lf 2214846487) (lf 2214846487)) (lf 105015911276715) (lf 123710025162911) (lf 3522869))) (node (node (node (lf 1368199) (lf 3539315) (lf 1368199) (lf 1368199)) (lf 125905692565637) (lf 5704818693) (lf 16846250155)) (node (node (lf 7748434236364146507923) (lf 125354526933016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103915728511147) (lf 1958095) (lf 13798732086115580952630)) (node (node (lf 101715631349911) (lf 125356808634426) (lf 101715631349911) (lf 101715631349911)) (lf 12550856883) (lf 14564384981) (lf 3260687)) (node (lf 14966579351) (lf 105565801250972) (lf 15504023779) (lf 3440961))) (node (node (node (lf 9887797112474236461060) (lf 3441023) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 100616656707747) (lf 7047094343) (lf 1957999)) (node (node (lf 117108525670547) (lf 126454307012636) (lf 117108525670547) (lf 117108525670547)) (lf 4228259887) (lf 14295916691) (lf 17114816699)) (node (node (lf 10404224882845128286226) (lf 14227767363) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11437512784544503578662) (lf 104576584825608357357961242) (lf 3244315)) (node (lf 106113677910169) (lf 69823216672799) (lf 130307766132901) (lf 3391829)))) (node (node (node (node (lf 1597587) (lf 3228003) (lf 1597587) (lf 1597587)) (lf 11208532131) (lf 9371810785588483047582) (lf 1071983720075411622)) (node (node (lf 2214731785) (lf 1695751) (lf 2214731785) (lf 2214731785)) (lf 128104984289447) (lf 1925315) (lf 1657385143260479536)) (node (node (lf 100615582834835) (lf 11543371820) (lf 100615582834835) (lf 100615582834835)) (lf 3288719405) (lf 990910679573217476) (lf 17114718431)) (node (node (lf 121506840682651) (lf 15435874383) (lf 121506840682651) (lf 121506840682651)) (lf 12416639145) (lf 123709890928797) (lf 3326251))) (node (node (node (lf 13221601413) (lf 3285391) (lf 13221601413) (lf 13221601413)) (lf 6778331173) (lf 565315) (lf 128108541542568)) (node (node (lf 1812111379) (lf 92369177608216) (lf 1812111379) (lf 1812111379)) (lf 129204227498147) (lf 15906611405) (lf 2056403)) (node (node (lf 48930482233365) (lf 15033876534) (lf 48930482233365) (lf 48930482233365)) (lf 97318390276241) (lf 119311441649815) (lf 3416479)) (node (node (lf 4228112411) (lf 126459138850916) (lf 4228112411) (lf 4228112411)) (lf 138001260044443) (lf 9371954918371161129118) (lf 3473719))) (node (node (node (lf 22541666230281) (lf 3187075) (lf 22541666230281) (lf 22541666230281)) (lf 1026915284316102788) (lf 117111747289221) (lf 7315742821)) (node (node (lf 1946329107) (lf 94568469331996) (lf 1946329107) (lf 1946329107)) (lf 103915460059277) (lf 663569) (lf 15638143161)) (node (node (lf 119307280490633) (lf 13087801408) (lf 119307280490633) (lf 119307280490633)) (lf 12550824083) (lf 14564384921) (lf 3522835)) (node (lf 18144022470681) (lf 35738356244511) (lf 15504007331) (lf 3227975))) (node (node (node (lf 112711552966797) (lf 10200743943) (lf 112711552966797) (lf 112711552966797)) (lf 100617059360931) (lf 7047094341) (lf 8523735143)) (node (node (lf 117108525670533) (lf 102265856147496) (lf 117108525670533) (lf 117108525670533)) (lf 7449468971) (lf 8043744303020015894674) (lf 208915397443676)) (node (node (lf 102815008792731) (lf 1835075) (lf 102815008792731) (lf 102815008792731)) (lf 101717107957911) (lf 14832853147) (lf 3244321)) (node (lf 123705863938201) (lf 106115691405495) (lf 1044961022799544484) (lf 3539285)))) (node (node (node (node (lf 872488965) (lf 3424613) (lf 872488965) (lf 872488965)) (lf 11476983971) (lf 175926223028256) (lf 57731273498665)) (node (node (lf 5436088337) (lf 14228185172) (lf 5436088337) (lf 5436088337)) (lf 8560118009301034123428) (lf 6241787981) (lf 1007735)) (node (node (lf 100615985488019) (lf 15033794604) (lf 100615985488019) (lf 100615985488019)) (lf 35737416605737) (lf 990910679573102740) (lf 2089185)) (node (node (lf 6936696433977169445004) (lf 117661971955796) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12953526425) (lf 1008927827197264028) (lf 3457325))) (node (node (node (lf 7231862348606289805445) (lf 3457393) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 6778298373) (lf 1614019) (lf 7449960547)) (node (node (lf 10134659219) (lf 105563317338136) (lf 10134659219) (lf 10134659219)) (lf 1053944579064430763) (lf 1695823) (lf 1728691)) (node (node (lf 10330573015638421454868) (lf 105565599039546) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 1466419) (lf 999917878962077846) (lf 3547567)) (node (lf 6375858207) (lf 9224227824150619963546) (lf 8302034753247350751392) (lf 3391803))) (node (node (node (lf 79790579942186610048679940) (lf 3416479) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 56628003282983) (lf 1026932878448541828) (lf 893005)) (node (node (lf 1677893637) (lf 10469531676) (lf 1677893637) (lf 1677893637)) (lf 8707709976289488486564) (lf 1728595) (lf 1007723)) (node (node (lf 7969822186296669536392) (lf 117660629778496) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 20669939732) (lf 15101272217) (lf 3375385)) (node (lf 35736342732825) (lf 69823350956087) (lf 55531981545509) (lf 3490121))) (node (node (node (lf 1302673) (lf 11274616839) (lf 1302673) (lf 1302673)) (lf 8486285992611741450374) (lf 12101532535098593296392) (lf 110621361574202983892762670)) (node (node (lf 954848892909928580) (lf 11274936360) (lf 954848892909928580) (lf 954848892909928580)) (lf 11879702695) (lf 51133264076821) (lf 208915397443676)) (node (node (lf 102815008776339) (lf 15435874371) (lf 102815008776339) (lf 102815008776339)) (lf 105015642841255) (lf 9224371956933029675162) (lf 3211559)) (node (lf 106113677861009) (lf 106115691372719) (lf 61029942616103) (lf 3473751))))) (node (node (node (node (node (lf 1106053) (lf 3277149) (lf 1106053) (lf 1106053)) (lf 8265006124671490523280) (lf 105015911309471) (lf 108203214755541699262988326)) (node (node (lf 1433759) (lf 12482723847) (lf 1433759) (lf 1433759)) (lf 57727112241189) (lf 1695949) (lf 1144045712696787118)) (node (node (lf 30238650343447) (lf 125355600674856) (lf 30238650343447) (lf 30238650343447)) (lf 16040452267) (lf 12544200348022960848916) (lf 69826438225983)) (node (node (lf 51129237069845) (lf 14228774996) (lf 51129237069845) (lf 51129237069845)) (lf 828762948696850582) (lf 6241820701) (lf 3424553))) (node (node (node (lf 2483200005) (lf 3408231) (lf 2483200005) (lf 2483200005)) (lf 1351717) (lf 12953575601) (lf 7047258153)) (node (node (lf 11879456905) (lf 15301640199) (lf 11879456905) (lf 11879456905)) (lf 1400875) (lf 6241755149) (lf 1007699)) (node (node (lf 7896026205551422750854) (lf 105565330604086) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 4362477609) (lf 103367511432038939215151174) (lf 3195139)) (node (node (lf 8117414157133615890572) (lf 15034138710) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 11585104751532957909018) (lf 12913288357382577569822) (lf 3424565))) (node (node (node (lf 581639) (lf 3424627) (lf 581639) (lf 581639)) (lf 95119098552453) (lf 5704884293) (lf 15906726059)) (node (node (lf 12013723795) (lf 116558433779736) (lf 12013723795) (lf 12013723795)) (lf 11068532859376786292748) (lf 1712335) (lf 7986798679)) (node (node (lf 84122774184073) (lf 116560715481146) (lf 84122774184073) (lf 84122774184073)) (lf 3959873587) (lf 5973401625) (lf 3162383)) (node (lf 12819095707) (lf 103916399599773) (lf 7181492323) (lf 3350935))) (node (node (node (lf 684626317392527492) (lf 3359103) (lf 684626317392527492) (lf 684626317392527492)) (lf 88859811084653856798556166) (lf 1035941177349128326) (lf 130307900350637)) (node (node (lf 83418980732527781374738436) (lf 117658213859356) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1433647) (lf 5839151123) (lf 8523833403)) (node (node (lf 32437539397651) (lf 1695811) (lf 32437539397651) (lf 32437539397651)) (lf 34638307581975) (lf 8255152219) (lf 3522841)) (node (lf 88521357631641) (lf 69823216705583) (lf 128108474425541) (lf 3342667)))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (lf 6644080675) (lf 140200551833775) (lf 1071984270166999206)) (node (node (lf 1187857) (lf 1597447) (lf 1187857) (lf 1187857)) (lf 10920940892388331929608) (lf 1794255) (lf 7449747505)) (node (node (lf 84022336846697872777953286) (lf 102266124582956) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 8781505959783715651750) (lf 119311307530389) (lf 14093884496544365527102)) (node (node (lf 10478164980977407000588) (lf 1835215) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 106115288719513) (lf 123709890977949) (lf 3195179))) (node (node (node (lf 10000343173) (lf 3539303) (lf 10000343173) (lf 10000343173)) (lf 6778298403) (lf 12953460897) (lf 128108608659625)) (node (node (lf 7674638256168252833928) (lf 17046683655) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 96218878664867) (lf 14832738501) (lf 679987)) (node (node (lf 18143619768329) (lf 13893025846) (lf 18143619768329) (lf 18143619768329)) (lf 97318524526761) (lf 103367511432038939215052822) (lf 3293443)) (node (node (lf 4228128799) (lf 15302656100) (lf 4228128799) (lf 4228128799)) (lf 105015911211163) (lf 140202699612375) (lf 3359031))) (node (node (node (lf 1630343) (lf 3228023) (lf 1630343) (lf 1630343)) (lf 1026915284316102818) (lf 6778560517) (lf 9224444023324234498218)) (node (node (lf 1220629) (lf 126454038577176) (lf 1220629) (lf 1220629)) (lf 97318390292621) (lf 1712209) (lf 1908953)) (node (node (lf 119307817394327) (lf 126456320278586) (lf 119307817394327) (lf 119307817394327)) (lf 12282388643) (lf 119311441764505) (lf 3293455)) (node (lf 14966841503) (lf 1564735) (lf 15772459235) (lf 3473729))) (node (node (node (lf 95118293082253) (lf 3473791) (lf 95118293082253) (lf 95118293082253)) (lf 127004935774371) (lf 5436399625) (lf 7449960551)) (node (node (lf 86321931657349) (lf 139648446742556) (lf 86321931657349) (lf 86321931657349)) (lf 7449485359) (lf 14698602707) (lf 16846250171)) (node (node (lf 10404368998033204142098) (lf 14228676692) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11437512784544503578646) (lf 14967087323) (lf 3326235)) (node (lf 123705863954585) (lf 96111964126363120197550110) (lf 128108474179749) (lf 3424597)))) (node (node (node (node (lf 1597603) (lf 3309923) (lf 1597603) (lf 1597603)) (lf 11476967587) (lf 1581121) (lf 1908841)) (node (node (lf 3288473609) (lf 1105999) (lf 3288473609) (lf 3288473609)) (lf 101716168335497) (lf 1925339) (lf 1657385143260282928)) (node (node (lf 118207768879251) (lf 13892943916) (lf 118207768879251) (lf 118207768879251)) (lf 35737416622121) (lf 990910679573217428) (lf 17114718399)) (node (node (lf 121506572230805) (lf 15436734566) (lf 121506572230805) (lf 121506572230805)) (lf 12416639129) (lf 123709890863261) (lf 3375405))) (node (node (node (lf 11074183301) (lf 3375473) (lf 11074183301) (lf 11074183301)) (lf 55528088969221) (lf 581699) (lf 1925227)) (node (node (lf 5570207763) (lf 94568200896536) (lf 5570207763) (lf 5570207763)) (lf 129205167038635) (lf 14832738445) (lf 2056371)) (node (node (lf 48929945329673) (lf 125356540198966) (lf 48929945329673) (lf 48929945329673)) (lf 106114751766673) (lf 999917878962176198) (lf 3449251)) (node (node (lf 6375596059) (lf 139653278580836) (lf 6375596059) (lf 6375596059)) (lf 7010609527555859234970) (lf 9371950412022486253726) (lf 3506487))) (node (node (node (lf 1677860873) (lf 3219847) (lf 1677860873) (lf 1677860873)) (lf 1368103) (lf 125907840311429) (lf 7315742765)) (node (node (lf 5704425491) (lf 100066027552796) (lf 5704425491) (lf 5704425491)) (lf 130304007577765) (lf 123709085556881) (lf 15571026104)) (node (node (lf 6789122479188201341064) (lf 12885549120) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 837769598262853778) (lf 15101272277) (lf 3178773)) (node (lf 35736342749213) (lf 69823350956091) (lf 15772442787) (lf 3375433))) (node (node (node (lf 918820095555379332) (lf 10201653272) (lf 918820095555379332) (lf 918820095555379332)) (lf 127005875298467) (lf 12101532535098593296452) (lf 7449927727)) (node (node (lf 702645114753925252) (lf 105564391079976) (lf 702645114753925252) (lf 702645114753925252)) (lf 4228243495) (lf 1744981) (lf 25502367852)) (node (node (lf 102814874558611) (lf 1835203) (lf 102814874558611) (lf 102814874558611)) (lf 105015777091751) (lf 16846151899) (lf 3277089)) (node (lf 106113677893777) (lf 106115691405487) (lf 1062975421309026468) (lf 3359063)))) (node (node (node (node (lf 1409359877) (lf 3457381) (lf 1409359877) (lf 1409359877)) (lf 12013854883) (lf 1441187619047604256) (lf 860263)) (node (node (lf 5436219409) (lf 14362001415) (lf 5436219409) (lf 5436219409)) (lf 8560081976655523119240) (lf 7315529805) (lf 974947)) (node (node (lf 118209782145171) (lf 125355869110316) (lf 118209782145171) (lf 118209782145171)) (lf 3288703017) (lf 1761367) (lf 2089153)) (node (node (lf 8117288054694580748428) (lf 15034122324) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12416524441) (lf 1826911) (lf 3522861))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (lf 88255274378863047984037892) (lf 1630403) (lf 7449960491)) (node (node (lf 10403094675) (lf 10201096216) (lf 10403094675) (lf 10403094675)) (lf 1053944579064422562) (lf 663631) (lf 137454121795762)) (node (node (lf 10330573011789929414664) (lf 12482797626) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 450611) (lf 999917328870719638) (lf 3383707)) (node (lf 10805829787) (lf 9224218816401005428890) (lf 1859683) (lf 3440955))) (node (node (node (lf 84122371432581) (lf 3441021) (lf 84122371432581) (lf 84122371432581)) (lf 56628540153895) (lf 1630279) (lf 892973)) (node (node (lf 5704458261) (lf 13087506460) (lf 5704458261) (lf 5704458261)) (lf 8707655931444491223180) (lf 5839167571) (lf 1007707)) (node (node (lf 7969822190145161576584) (lf 15033958464) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 169328146415636) (lf 1008925627905638552) (lf 3408153)) (node (lf 35736342732817) (lf 69823350956079) (lf 13134568226422340206660) (lf 3539273))) (node (node (node (lf 1433745) (lf 11275395112) (lf 1433745) (lf 1433745)) (lf 8486322024707362447494) (lf 12101532535098593280008) (lf 140203773485287)) (node (node (lf 954848893111279748) (lf 13892911144) (lf 954848893111279748) (lf 954848893111279748)) (lf 12819243183) (lf 51132995510293) (lf 25502253148)) (node (node (lf 120409073868947) (lf 15436636262) (lf 120409073868947) (lf 120409073868947)) (lf 100617327796375) (lf 1810525) (lf 3227943)) (node (lf 123705863905425) (lf 106115691372703) (lf 61029808365607) (lf 3490135))))) (node (node (node (node (node (lf 1204357) (lf 3162463) (lf 1204357) (lf 1204357)) (lf 1335331) (lf 140200551866551) (lf 108203214782563847118569510)) (node (node (lf 1695903) (lf 12483354682) (lf 1695903) (lf 1695903)) (lf 10920688686960707141640) (lf 1679555) (lf 1144045712428351662)) (node (node (lf 47830836387863) (lf 126455112319016) (lf 47830836387863) (lf 47830836387863)) (lf 12819226791) (lf 12544200349672429617172) (lf 14093884496544902529118)) (node (node (lf 51129505521685) (lf 14362001487) (lf 51129505521685) (lf 51129505521685)) (lf 855785096552431766) (lf 6241755165) (lf 3457321))) (node (node (node (lf 4630683653) (lf 3424615) (lf 4630683653) (lf 4630683653)) (lf 2751766563) (lf 12953575585) (lf 7047258153)) (node (node (lf 14026940553) (lf 15301927012) (lf 14026940553) (lf 14026940553)) (lf 10994520702001000833058) (lf 100344827939109294114897932) (lf 1007667)) (node (node (lf 1253401) (lf 12214362166) (lf 1253401) (lf 1253401)) (lf 3288670225) (lf 103366625961301253300994070) (lf 3227907)) (node (node (lf 1302559) (lf 125358687682646) (lf 1302559) (lf 1302559)) (lf 11585104749883086422042) (lf 123710025195735) (lf 3473717))) (node (node (node (lf 1122439) (lf 3473779) (lf 1122439) (lf 1122439)) (lf 125905692598437) (lf 6778626117) (lf 16846282987)) (node (node (lf 14161207443) (lf 117657945423896) (lf 14161207443) (lf 14161207443)) (lf 11068532859376786243596) (lf 1695943) (lf 7986798647)) (node (node (lf 101715094462613) (lf 117660227125306) (lf 101715094462613) (lf 101715094462613)) (lf 3691405347) (lf 5973385241) (lf 3211535)) (node (lf 14966579355) (lf 106115557073053) (lf 6913024035) (lf 3375425))) (node (node (node (lf 756683911430455428) (lf 3383707) (lf 756683911430455428) (lf 756683911430455428)) (lf 88859811120685952352403462) (lf 5436399685) (lf 130307497500845)) (node (node (lf 86321931657363) (lf 15033663516) (lf 86321931657363) (lf 86321931657363)) (lf 3288719403) (lf 14430150867) (lf 17114816747)) (node (node (lf 50031738724379) (lf 1597519) (lf 50031738724379) (lf 50031738724379)) (lf 65425170161703) (lf 6241869851) (lf 3162395)) (node (lf 106113677910173) (lf 69823216705567) (lf 130307497681093) (lf 3490125)))) (node (node (node (node (lf 1335431) (lf 3342687) (lf 1335431) (lf 1335431)) (lf 2886000675) (lf 140200551833759) (lf 1044962122311188646)) (node (node (lf 1140957193) (lf 1105987) (lf 1140957193) (lf 1140957193)) (lf 10920940892388331913224) (lf 1925327) (lf 7315529777)) (node (node (lf 84023517546408279781031942) (lf 105564659515436) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1450033) (lf 121510330785989) (lf 14093884494345342271550)) (node (node (lf 88521223397525) (lf 15301640271) (lf 88521223397525) (lf 88521223397525)) (lf 12953526455) (lf 121510733455517) (lf 3244331))) (node (node (node (lf 11074084997) (lf 3359083) (lf 11074084997) (lf 11074084997)) (lf 3020234789) (lf 7121298999747529801888) (lf 15638257833)) (node (node (lf 1204243) (lf 17046757502) (lf 1204243) (lf 1204243)) (lf 102816082665643) (lf 15906480325) (lf 13651140118577370775602)) (node (node (lf 48930482233367) (lf 116560447045686) (lf 48930482233367) (lf 48930482233367)) (lf 106114751783085) (lf 103367511432038389123694614) (lf 3326211)) (node (node (lf 6375612447) (lf 15436873830) (lf 6375612447) (lf 6375612447)) (lf 138001528610987) (lf 140202699579551) (lf 3408183))) (node (node (node (lf 1122313) (lf 3252619) (lf 1122313) (lf 1122313)) (lf 1026913085091496068) (lf 55531042086981) (lf 1941613)) (node (node (lf 1677893651) (lf 139648178307096) (lf 1677893651) (lf 1677893651)) (lf 130304007577771) (lf 663629) (lf 1908921)) (node (node (lf 119307280507017) (lf 139650460008506) (lf 119307280507017) (lf 119307280507017)) (lf 12282388627) (lf 15101272279) (lf 3326223)) (node (lf 8191210140627843104918) (lf 35738356244535) (lf 15369789603) (lf 3522881))) (node (node (node (lf 112711552868493) (lf 3506559) (lf 112711552868493) (lf 112711552868493)) (lf 100617059377319) (lf 7047012361) (lf 8523735147)) (node (node (lf 117108525703317) (lf 94569274638376) (lf 117108525703317) (lf 117108525703317)) (lf 3154468903) (lf 14430134419) (lf 16846119099)) (node (node (lf 10404369013426501148690) (lf 14362001475) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 11437512780695877238806) (lf 14832853203) (lf 3522845)) (node (lf 88521223381137) (lf 96114251527134608588390430) (lf 1062977070778040516) (lf 3473749)))) (node (node (node (node (lf 873787397950718084) (lf 3375461) (lf 873787397950718084) (lf 873787397950718084)) (lf 12013838499) (lf 35738356162593) (lf 7047274597)) (node (node (lf 5435957257) (lf 1695879) (lf 5435957257) (lf 5435957257)) (lf 128104447402121) (lf 1053962173398220994) (lf 1657385142991847472)) (node (node (lf 100615985504407) (lf 116559775957036) (lf 100615985504407) (lf 100615985504407)) (lf 3288719401) (lf 972894631594852500) (lf 17114587327)) (node (node (lf 88521223348365) (lf 17046683727) (lf 88521223348365) (lf 88521223348365)) (lf 106115288604825) (lf 121510330736797) (lf 3391789))) (node (node (node (lf 13221666949) (lf 3408241) (lf 13221666949) (lf 13221666949)) (lf 3020201989) (lf 680003) (lf 7449976939)) (node (node (lf 1812127763) (lf 100065759117336) (lf 1812127763) (lf 1812127763)) (lf 129205167022243) (lf 15906480269) (lf 1859795)) (node (node (lf 48930482233353) (lf 126456051843126) (lf 48930482233353) (lf 48930482233353)) (lf 106114751733905) (lf 999917878962176150) (lf 3482023)) (node (node (lf 4228112407) (lf 139653412798566) (lf 4228112407) (lf 4228112407)) (lf 9224227824150620029098) (lf 15101321437) (lf 3522871))) (node (node (node (lf 2751602697) (lf 3375485) (lf 2751602697) (lf 2751602697)) (lf 30239321546787) (lf 125908377182341) (lf 893029)) (node (node (lf 1946361877) (lf 102265050841116) (lf 1946361877) (lf 1946361877)) (lf 130303739076749) (lf 123159329751244) (lf 2056315)) (node (node (lf 7969714099905612644488) (lf 13893107776) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3422855189) (lf 123709622493337) (lf 3211543)) (node (lf 35736342749209) (lf 35738356211759) (lf 8634112179769926238370) (lf 3408201))) (node (node (node (lf 9961593105864873607174) (lf 10469212167) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 127005875364007) (lf 12101532530699875680264) (lf 8523735087)) (node (node (lf 954848893111279762) (lf 11274838056) (lf 954848893111279762) (lf 954848893111279762)) (lf 7449468967) (lf 51133264076883) (lf 25502367836)) (node (node (lf 120407060603027) (lf 15301640259) (lf 120407060603027) (lf 120407060603027)) (lf 105015777091735) (lf 14967070875) (lf 3178789)) (node (lf 123705863938193) (lf 106115691405471) (lf 1062977070777794724) (lf 3408215)))) (node (node (node (node (lf 2483101701) (lf 3506533) (lf 2483101701) (lf 2483101701)) (lf 12013887651) (lf 175926222913568) (lf 7047274537)) (node (node (lf 9731940489) (lf 14362402902) (lf 9731940489) (lf 9731940489)) (lf 8560118005452542083208) (lf 5436448781) (lf 974931)) (node (node (lf 118209782210711) (lf 126455380754476) (lf 118209782210711) (lf 118209782210711)) (lf 4362477613) (lf 52232775721031) (lf 1843393)) (node (node (lf 8117414157133615939732) (lf 125358553464916) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 864792845495894168) (lf 69825364451415) (lf 3178801))) (node (node (node (lf 73735) (lf 3539313) (lf 73735) (lf 73735)) (lf 95119098552483) (lf 1728707) (lf 109412288176133265261609002)) (node (node (lf 12013707411) (lf 13087473688) (lf 12013707411) (lf 12013707411)) (lf 1417261) (lf 647239) (lf 8523800679)) (node (node (lf 10330573015638421454856) (lf 13087752250) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 483379) (lf 1777753) (lf 3227913)) (node (lf 10805829783) (lf 9224227823600260169882) (lf 6913040483) (lf 3522875))) (node (node (node (lf 92918464454789) (lf 3473789) (lf 92918464454789) (lf 92918464454789)) (lf 56628540137507) (lf 6912925767) (lf 7315693645)) (node (node (lf 1946329093) (lf 10469629980) (lf 1946329093) (lf 1946329093)) (lf 8707709976289488486540) (lf 6107603027) (lf 1007675)) (node (node (lf 7969822190145161560200) (lf 125357211287616) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 169328146415636) (lf 1794139) (lf 3424537)) (node (lf 35736342700049) (lf 69823350956063) (lf 13134568226422340206628) (lf 3195211))) (node (node (node (lf 1695889) (lf 11543085063) (lf 1695889) (lf 1695889)) (lf 8486322024707295297670) (lf 745549) (lf 140203773452463)) (node (node (lf 1237015) (lf 116559507521576) (lf 1237015) (lf 1237015)) (lf 16040468655) (lf 12544200349672429731908) (lf 2089087)) (node (node (lf 981871590655615122) (lf 17046683715) (lf 981871590655615122) (lf 981871590655615122)) (lf 7010591510958326464662) (lf 6241869909) (lf 3309863)) (node (lf 8264866511433774596240) (lf 140200686117039) (lf 65428391780391) (lf 3539287))))))
set_option maxRecDepth 524288 in
private def p2106016 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d3e082810113ad2d361198b4b867a0d725a4c255070927c622489f0968f1ab42804b458fea1e02534cae30f0f29a43c34b438df62d063f88500967f09541464b378c622cda59ec6f5146e1a6259dc26b14952ce608486c906d92cde32b89b4966b18c42f94b3388be18123cfc335065e022a195c32b0f3e01da598c6f514f720742ee4a6f8de6207653d881c8ec729bc3b147658cae1bd23afc8510ebd1cee39d87648e8f1d1c03b49d393a6177a597ca1502811eb61a283cf02121b241b6873d8f5a1cf43e3841a965b117c2df860093a7274c1af49c38e7a1b2408489c296571f2c3d88af2965301cc17047378e6e1e1a593c2710701276e35a80110176276c1c28307070527664ec828e8f0b21443c249d993b21e12592c11d07092c8e3f084829427076c20d47618f0e20f43b047eb94261faa590ca630f0527c62df85dc908316fc26e86c50a0627c43f4886710812c7e08c8538963b1cdc40e8b1b8892188c2f14b1984aa0a2258bc39d162b154c36a4b138892297a588c11907052c3e12385f0961b151c02c8140961704641c88382961318b42f84b0781ba140a582c30f085d2c0e1358380960311442fa47e3900a1cae241872b0fc52bfe03982e295fb0c0410d82bc95f720443b14af993b21d7a39ac7a50f4e1cd439b885d103a1bec35185de95a3172c3168ad095ef2b64124829f0be217cc257803108b128160f68a0495eb04641c24af38d8e09741b54af1863e1974577c6df079e1bd4576c9e508312166020804306dd206640c885915d7177c35186f495d3186c12e828894ab1a9c3508a5495cb1af41df84e915c92b9e1db83b50dde2b960e1817e95c703741b047f590ce1fd2129c34b07e60ee2126c24d0012094a570c57302fd0fc603b83f10f831d2c41987c095bf18c4124829e8eab02a404540e58006039439188530ea92b76228851295b7139c07481150a2a16dc29b4ad98492115c2f94ad78b4e13b429a4ad587b61062506ca0d0f712b4e4f68ac295a309042f8486590ca219c3d04acf93ba215a566c6470d792b2e138860e959303c428b4ac7867e0d62562c8550e492b0e36c86f495830cfc1af8abf93da1bd255ec85110b92aee320868506160c141db42058d860f6c339861f13790806100807b0409025604a8093083911d623c809708e91c3e06e854706b61ab4281470d8e1e1a6c3864ab98dca0e8a55bc6a30d4e178455ac9d306b12ace0f881f312b929f639c835f0d4e1ab437b85050fe321743f6c8510fd91ce63d287a90e6a1ce442e87f114f92ac636183e306d92abe35386f6954f2a9c0458173080a0ee2553c2af154d2ab626f857f0a092aae33986908fbf1f7c2414aa9868a0f3c1d24aa788060eda205c4090816022a552c25504452a8e1f1896295430ac41de4a9f89ce1452398c7310fc92a76339869694e70fd45394a8b87720ef40e08a8a95370cb40454a99880e0e0a54bc26f08060dfa527c6b70a291006516885687ff0ffc200808a9047293c4114a9587e60e0a549c26f01152a465058502951f091c1514a8d86a60d4400b4a8b8606022a544c5e1150f207439b87a706c12a162e585ee9477107c3d1ca5b06c11cce3d1873314752a0e207838295031bac1df4a7f8dbe1bda53ec5050d4a1bda533c2c714ce1bd253dc83d10bd09a611f832d04d20a7253cc26b14ef0d341c24a7586ba274c2f044b785b20b6c25b807494e70fdc0454a71903a20f43f74a6f90222182536c2fd14d707040454a698e6e1e9a3b7c73b0edd299e42f879b907a1e6a532c83714c7216c40c4a6189d2145252fc4dd0a0529762c286fa8ed321543b4479790b61e5a3ccc7a510a21e6252dc9c10f911e3642a878c92db25b400b481b90a2206a49fc93f110e005a52cc99d0e36268a52bc5fd0e112956519841894a71ae42f94a5193ba1e020e3c1c702fd293e4338834949b01dc241874710aa1f7a2cdc4950b35292e1c083850392048a524c6b70a1617ca523c9df06d929162aa8a438b261452520c9e5083d28fe36685ed0a2d28f62ac86d494771f2420f4a3989ce14e251bc9e3106d28d6516883494671c2450eca1d10c9209e42888268f6f1cec3db4a318c6217c2517c817145b219c4324a2b904e21444354a299046180a513c5cb0c5a1832512c1c301860482511c1db083d1f3e3e787070e7621c2510c86b0f6321443d847f990d621443fc4a1f89d21af250ec8670f8d286e1ad87ab8e761eaa50cc4e70a69285e09e8a158f46284e42d875c9423193c37a4a0f8d5e1bdc4208a0d90ce215a505c9eb0f51282607484eb0a29281e2c286f6940b07f40454a0390821aba500c6c70c061aac1b749ff80da0b8a3a7c0770e621d3a4fec06d011527ee117835893f308e41ac49f7843609fa4fac4430a0527ce119835893e3137435749ef86b627b64e3885c93d71ce43f849e9867e0d6a4f3c41b13cb1f244f1c85b10b12786433882293bf1f1c4eec8670f59276e00b827b01760e124ecc8510f95275e00180770e4a21543a3472980061c9e394872693ab177c4e9c7a713a320f440e49cf867a0d6a4e6c73b0f9d272e42d87ea9393000c2418727109e1f824e3c7350f49271636f86f493871eb41b649c190b61e8a3cfc74510a61e7a4dfc1f703d2022a249c493002d26f612e86030d560daa4ddc2610cea180a4dcc31f0831) (ReplayFast.packedGroup 6 0x195c482411186a613ac088817b01952376539808b02e60ed245fc6fd0dea16042c386db164505f62b986ef02fa227e1a883bc91371acc28b489591a208cc4744891867a0db2447c33d06d505f6377849102fa0d4c1de417d82fa1242446c013109921e635d835110eb10ec28c4777855e0ac4406808a80eb00cc03a47238e461ca43bb8b230cbe08f2433c957056a002c4ab82b1056a004c422485b878a2a3242ac00d13b5214e1e28aa690a31b7c560484f8d922fe200bc8a3002d212643a8848908f220c423484591162112426c89b12d9210e44f8842907b22ac41e483b90f220ea417c8a7105d20a64578828902321f44084497912e125a403c895100d1f1601e87c4887b013421e4431911e10c2425c04b13ed118e263846288cb131c232480d912e2032230c4bf086a118224bc891092d005600a84968017002c24b40138026125a00bc975002d212645f8016908f24a400b484592a6005a421c971002d20f64be80169077237400b482f92f2005a414c981002d204647c8016901b25a400b480792ce005a3e2c88d002d12462488016887b10f400b44318862005a21fc43f002d121e2438016887710ec00b44418882005a397c7c50e5d1db63e2876c8e871f143a14077901a01da001c80d00051b2e42786ca8ea3213c3a8477d909e1df23e9c84f0fa51f7e42a87de8e4b2154392474590a61d123b3c8530ecd1f46429880681731f4405c478b8fa21e2a3cec7d10f391f9e42887e68fb321443ec475390b61d4a3ddc85b0f751d36408874c894f204425347fd90221ff23edc8110fb5205641e883a902720f4414463f90ce18fa2b5c8670ad51d2643387488d97213436546af908e1aba401c8490d5d200642586ae8fcf2114357475390861aba31fc82f0c7d172640a85c88ea3204c2e4456b900215aa3a6c8030ad5129e3f384a681731d4c05c47498ea202e203bc74d00ed1d163a280768e5b1d2403b40038e5a000a397c72f00052ff63208684951b12445464a9387222a4a4edc01313b52d3e0208b4e95ef002c57b4aa786962a9a5aac43916a92aee2658aba95b7155c56d4bf98a862ff25c7c34b070526ee36389ba952f0d2c54b4ab1868a2ac2133c04304cd098e0218262821b01040864265808609922e4c4390b9119ee261867a8b4713042d145a58982169202dc03f00b511860228460821f01040874459880e2fe2033c43b08b1011e023806680cb011c03244d9898a136226bc4c509ad048e0248122824b01240924121809204824fbc30113ed09f6025827c84f7012c13d468389961a0a13cc04b04f109fe025827e8b6713242d944f3887e13ca22dc43b08b51a0626586808d0b132c342468789961a1a2ebc4410bad16d626485b48b6313242d84463887a118a232c43d08c901a60238068860b0c145c74a25809228925f7c4c9098a2fba601c4cd0d2d300633985bf0c052ffe5a986f697fb13740848528958b18dc38343bb877601da3abc003158a1d5a5dbc585176d2fee335871897f31bac38c474b86860d04118872887db1c2434983170e0e1a4c0dd83270e960fb25fbc25502120dba392c72500052fd602f829897e71eec42d886897e30a9432782da97df16ec4c647e184ba0a2a241c4830b921f84427881297db0acc16d4beb90c60e943dfc7d10f7d1ee643387b894db02a45364be98702052c1c44be78b9e088a5f2c6ab0bbd2f8e08e838297c312ac0564a0390ce280a5efc2b1076d2f7637683b697b70acc111476b82da1c9e00187270ed51e4e29b86b70c191cc615484830e621e4a5ecc85d0ded2f5e3838bd58b3a14d25e9c11f07052d1e5a3835a896b12cc25a82de97a31bdc5e7c9ed06c12f36024804b07112d065a086f6957b046429d437f957a022c1a5804900960dfa55ec94315792f2e1a58bc9878a2f125e3c34b178b1bb415a83b6978722cc11988ca9783091c1714bbf8b42167c5264bbd80ee1d1442987709777091c2fb4bb98ce625325dbc0e1172520ce12e86730c0d1f0636c86f68e971f0403b43bb90661d2a1dac3bb0d6a0ed25dac23312392ece259859897630cf45794a8d8ae62ebc0cd807115192ebe2b8857307712eb6036819a9453219c5144bab86ba1e1c1444ba9888617da5d3c1150a6d2e9626e85009747132c263861095270e0c1c0811715251e9636c87a4974319ac38443fd81fe0e1a1fdc3fd07f6022a5cfc239045e24125cec33d13f5103e206840f01152e6e34e85de973313742954b97892a16625cac5cb0c152e4e3d2835a957b221c04547a58f4a2af437b4b9181fe167429b4b8f8c920ae25c6c23f05620b625c5c2b104452e2619f835e970f1b643854b8580da07bc0d2472390a61c8c0014b8381fe14aa39fc84f0e7d2e062e986bc96ff0cf406b8b6896fb14e429d84ed0b652dee4db86c712712de64d586c912712dde2a7853696eb278442b4b7393c21e025b8c35b16df282c2804b6d939a106a5b5c0d716c11f963f2848296d30d6c50a813896cf08cc312828e96cb09541c44b63827e2be420f4ae98b7e186c5748b210bbd206642d881896c3050450a835a96bf0e7c36a4b5d867a0dba5adc383052a0e22535c38507060c1c53542538dda094a5acc6a70d561bec5abc81d0bbd29c626e85410892140c53885dc96ab17142e389c8967f013c59f4b538d4a14025a8c33d06b1)) (q (ReplayFast.packedGroup 6 0x1ff44154d1b944230d268cc3251861345e121824b092534562e5860e93b3276420f4a378d76145237cc6f9146e1a52689c7e710b93446505835a9a1f152c50c4af981b628ec20f801f15f1342e1808d0a97bf0d445ef4d0d86a605d41dc4cd79672335c4274d0b84360ae2684c33d07b60db2683c7c70f961f344f0875f102a18040a0846d0d2d2a564e089cb0e1d2a461a58a948bc308cc2f086ab0d522a441ae45e184661782682c8130f65340e28985151a0300dc22d4cff913612b46024cfd89c613944e44cfb823228e215bc2b7044533e61a6834f08750d26083810313ad0d1e1a383490e4933de35b851699eb1b743f24a4194821bf2679c2330bbd33c638f8948997f251465f894899df2b0c676ca370d25330632b823315c61e9c4e089c7102a1f2442e8cc0997f0c9430a86cd0d9e1c6c4a786d919da252c315894d00b219cc35f84cd139a1e2c3d58ad508320a3449183cd04aa0e0419d8c26899b20fc43886970e0e133465f4ced8db218540684ceb8cae1bf2674c9d110be1bd2673c6f5146e1a42672c6570466338e37a89ed06b1314e36087f5145a1494629870699c331bc4f68a7e99bf183c305830904f133762ee86a909fd02de1d280b719b70e8c1d286390edb05b43b687e49973137c2bf8cb90ded336632e831d1679335e3fe87b499ab246c1e388e699971c7c4d74a238a86297a31dc325144508d631d8a0282c7058c0e9818a81a3151c02c865708921bd442e885f0fb21fb440d881508f211f411485e3199617746588045086a133c11a86a909fe140c2bf80d099a70d141f18af3144230fa65cc85d0fda13fa4ffc98b19710cd619a89fe99830c94660869289c313842814cc5996e3312668c59d170d333e1e9841b03520e92666c1ab0279332e2e085dc87c30d1408283e099931aa43024cc784aa0e022e1cb230b861ca264dc87711b6293263dc7df193631ec5264cc5862a29340eb83df08350c5618a83dd0831330e2e982750c19330665b86f50dfa107c20c86db0dba160c0eb82f9149932fe2ce85ba995b32b42174cbd8c6e293265dc8ad12fe293265cc8a112e6293265bc323196b077c20f47e38fc616221b2c365074906c60d883a49967160c32d86f2875306dc0d883a890b321644404cb1897a130c34842298b8608a2646cc5b191a2932657c98f12ee22945264cad93fe0fea60bc36b182e0db2655c1df0e5932a62e785f4994f0a3c104828c992b32543064ca584ce0a32631cc6305190f861f0836c81a303444e44ca387aa308a650c4cd0b7522364c2888c83b3014c0ec8140993f09543014c9d863a0c944874c9b87d60fa43a34c9992d22c8a114c2290bbd2d961e68b64992f08946184c9584aa089414446718e4a1ca43a386711645324e020803f027d324625e84c30d2d323e21f84410d79128628084a10a05323621b84330a05322e0eb83d30835322618a83d10831321e0eb81b90275321626f85610a01320e0d681af0e15078e5de81e29903130c260870698ff10dc21c8a0298fb1b941f28c7b8cee1c22639c8fd18e531e6335860c98ef21b4409860098eb037462b4c7380160054009881088e71a54239869298e30f5461f4c6f867e309a62ec32513d20f5462e4c6d8efa099a635c59d18d319cc35f870698cf0bdc1334085810a01ec19c4c65946a1a4a509ca5b06b12236005888c903f0f5450945e18bc2208440f87ab13d60d743568b0698c7095407f838898c31e9c39b8c30985f255c6174c5f95c628545864c5793d20f5462b4c5d94b6106241dc00b10752ed61178bb498b7010401f813c963b2c743d34c59845e30c2399c73313d1315e52d841a988b311429c43fd879a09541fe4c5580b22d9a629c45d0cd6182a628c22f1475313e1ee83df0e59186e2df861b0bbd31361c083850392312e05d81229893076c4734c478fea1d6a532ca650d25311608f85b30a69310e183827a9883172c31585f0987f1b9461a4c3d8c16183c18486849877035407189c88ff31c1c3fc85249873193c3358692986f1b941ea8a1d8832287461ac6bf0ce61c2241cc7d9107130ce2df86049837002c60d4c3180b218a41474c2f802a004c0058844985b1b0c12c867706d630ae5108708985330743e489c113f5309e06e835a984b27043e48c23864a1062610c63d183f000c3c882a8983b0c6c20c4c1b802a004c49f483b802a004c41d488d802a223260bc259182d3066084895a982f095c5a74c15863a1a62609c7851071304631585cb181f17cc2f884af00cd2be657c8140981b1b0c1b54c0b8cfa182a604c8fb11ee275a092c1c301860492603c3c500da0b62602c6b30a292fe64d6822d178b25cc4c588a113ad2b0618c865114990a5612a836f01fe055c14a8158954f1d3c40748078cfa174432644318862201c4eb4a9786660cb41bf4a8d869608fc13583850702045c201808b00c60ccc14c411181d2044c0888155152e018c0454a8187e60f041c6842f0f3e045c5c7439786620e5c21749f788ae00e433482e293b70ac45ee801493030d4c5e2801292fb0cf4448835b13821eba4bcc6ef0af525d62e686bc92e30d2c2038a8092db0d4c1a8849092d30d041a1872892cf259c25a82df096214624b3c4b3095e14624a9c173080a0ed2494c34b080e23e637583b680bf017c056432f87820cbc19a88dc82f7) (ReplayFast.packedGroup 6 0x3464a380d11acd24fe32b86231679034656d88b9110a24f44a080d117ca252c4a4871b0a9e253c36a839311e60c9451f8419196e18ec62788d7127e251406e8cf310c61eac3a5c35b0e960d82679c6d9197f2b0c37b8cb30ca215fc6624a6994d2346249fc32509ce290c07980eb127e18a469185cf19de193c32e85f11a9e243251fc0d11292153c36a839311e61c6c4a7841515b628fc45c4be59292195c068871b0a9e253c36a86d915860e4c42e88f3103618941198be519c903460688d6098ef195c67940d18db203441e68a7711e618bc318894d129630d43c4c6570f1129de20a8adb11720c9420c8a3f8f9635543c284cd844a3462068c6cf0db2221c06884650c5618bc304894b11e628fc1c040d195b622e436686cf0dfe1b6420a872114ee0474068838106761aec1a68535127e16742dc85b7099a23cc3178631129a252c33986bf0cae1c1c3c4c4011585133665f8ce50a26115c4a540d195b622e436686cf0dfe1b6420a872114ee047407f86150172095406889451432139c2dc85b70a2614540668037127e09ac13a88f3129a016419286730d7e04f439d84cc81a3185406888f30c5e18c44a6894b0cae2b0c40e89f081a31b6430a805901a20c94146894b0f061e243c5862b13c62bec4a686f7027e19cc35f857d03a2133253bc41514ed2b6e1ca89490e3e1c6c2ad894f0daa1b6456d839512921c7c49d855b0daa185438d894f0db202e4442893d12821b0467d894d08be19cc596894b0c6223cc1928cef0ca234e432d8839177e1fe438386a918ed20e602b84d3180220e434b4d398ce60f7412d8b75986a28ac3034b2d8cae2cb45ba8ac299f7252438d894f0d820e5438f893b0ab61b5430a86d90172221449e89410c5618bc4a588f30cae0c945618cef167a215c42e86770cde134c26787f5145a206c5df8b8707be2934271852508ce35aa086c0b10219300630e845f08f52f5e08c8b1f0a761aec38b838281fb185c60040b992921c6c4a786d91ace10545eb88b9017214fc36a80fd128a150456dc947023229de53b85390a761aec2d58383070a0c1c2084a77910e1194304862b0c5e0e144a588f3147f0cec67240fd8172252429f86d517ae22e444380fd128e2b6c08c84e719f634ec232893f0c1229da07ec0b91ace252429f86d50c2a1c6c4a786d9082a2f5c45c8885127a25043608d6d0cae196c328865d12962434318862b11e62534192867308be28fc6aa8d6f062a03f430084d3104e2efc69c4a3f9a9e13ac0748a3e9adf1aa42de8d67017214fc36a89490e36253c4438d6d0cae252c31888f317ae22e4315894d08be19cc19286510cb6193c3608615082a250c442893d128217d46aa845708320c5467c83cd07060e0407f8113022e095449f860704e620ac04587fd011a2efc2974d6d8c2a35b44a586310c5623cc4a683251aa135b6561885d1036215c4f086150db22cb44a6862f11e60c9459e84711ad708cc2f14b2d8d8219cc5964d698e2e14da6b3ccf11275358e32b894a97af02e429f888717ae195c32e894b121a1b5430a86310c5623cc4a684650a8e01642a28945128e252451c8a1909ce1c7c38d811d0b7216dc49d894f1a9e145428983250db21afc3398d55006e10642668cf9079a1e2c6b14cf38b7e33ca6b2cc4f051a329c6364bd799e22f5c49d4d63998e0a325ebc0b90a7e221449e894112921c6c4a786d91586215c6af8a2d11e61b5436c853f110e18bc232894d0a8e151435f8673128a2f5c4a340b9817235864a781358e362522099c35b019a145205cc38f12760e5445c839311e602e41928d5d026a04cc31489d89abb0d84097c7a70e6e346205cc38f12761b644a0893d110a0e4c47983951172357c37a86f7094615f43278d5d129614fc1128231044e31044a689490d7e19cc1928d550ca2187c20c841f196e331462781d1025e04cc2b1856712d21ca405c84cc9abf215c4318a2d139a1eac65b83151ac208c41138d5f06b61a844b4872d189e320c20d4d5f819e04cc3948d5e9ac30d841ac80db026625a46afcc4f08353576442893d128208cc6ad8863139a1eac1b0835901b604cc4b4841b196e313a6adc6d90ec935662be86f69aaf2d9c146894b04ba18ac4a64d558f9a20543e489e30f8e28b449d8325110a24f44a086d915861bdc32784a30ca2195c4a58c41129a187c35f8673186a1a5c38383dd07be15842698a4c9aa72b0c1ed89e69aa319cc6774d4f8486092c49f4d4d869a09d41c44d4b8a7214d40e580bb02412e865168ba097a730d4351860096fb14ec29c8b7d0d7607345e94d4988be181a6a3cc411a6334c42f747458e8a1d040354d45844a2b8a6a1c5330c1d2d2619d8b489a7f1b8469f4d4189ce144a69fc6e3149934f635486009a7703c428b803102b534e643587069a6f221c2324d3585e20fc262fc0dd18bd186e119861a9a67183c1098cde9a6300e403340fd81fa1a5a697c41d13be2242237c46f0d2d27ce52d835a90470cf44f940fd9046180207bc0f7000e03f2696c31d1861178631384490bc134ae06e897c96331cdc58c4d298bc620843c58c308bc3151c06e85e08fd7076c28087eb0275349e50187a096570c941ed8b2b15a93496221870e9a4719ac3398cc31299311e2948c470275348627386bc97af139c5eb4d1f85360a7c05280649a3b))) (q (q (ReplayFast.packedGroup 6 0x74c4a381350f6a075c38f893a8f6b02e44918135020a153c09a80b912460cf45b48b7f019a037446b89450b262a7a0e9c0b912460cf405c89230d9204d40828d8d0eb6319459c87b50ffa363c09e813f019a074c0d7894911ae335c294894509b629126c7c5450269319605c8c651245363605c8923026a277459c8c6587b20fac632893a9b17117c2964d899012169212bc25904ae275a6bfc1cb0241355e3d58d0593c633061ad8cc10ded221e4438d6698cb1c744a74c398d8e04242a2845f0ff614ac35686a906de341430247fb8d8e1ffc3fd87b710260dbc355860496df352c2db8514910f0c944434b5f8d5a14aa2d9c4e70a96343c51c8d4b039614542b685b2910f18a405c8281026a049c20a8d57110e25141cf8b6f0da9221e09a8d57082a02e414081271872252438d894f110e251c2a78b5e94a3319438448878172248c36186d9026a0164443851d0212118c528825504ba253430786110b7a172c335894b0e12195c224886914c61772528c28d14a20dc261cc0b91872248a6abc0b9124630e46ab4d638afe29326abc325026a016430a80b91246355c19287850f96106269bcc350ce6319265ec33d139a1eac3db8d7f083130ae361860f0c1609543358c2b111d2cae4f18782880328b461a4295880230d2142c5591b0d04d645c828511e62cac09a894f1a6e0a546b34bb98c62358a14ac39d0172248c36186d9110a24f44a083db0832106c14a86311772252c3c48708852b074404c830f067a1b0c36c8d890dee2b0c2518d8b0f420d641ad8225019a0a6c14a87b110d62e1c3848c830ac20bb465e4d8b89461b0c36c89dd145a223c5c3870919060bdc2b08cbc9b130cf442b886313ba1eac447835904aa089414d4d878c621b52595c8b9050a23cc6c38b2a977318bc5dc4d87873a02e449186c90d8e251c4a685531b0b18bc36a4b2b8172248c3e389dd1656223c6788c3912752cae6b380b912460cf43e489c106b20d6c012820918722caa6c1c6dd0ded2cae3e389dd0172248c442893d12820db4058872f165635826c0c65b0df92cae3e489e30f8e28b436c8b870e122b0c37b85610c6e128c3f2428591722cac1cd893b0d9e0c941424d7f86d60a0c1ac42858172248c142841918730f6c6b042858172248c19e87c90f9a27044f1881510460d641ad894b044a08c4113828518721a6c36386f5129a35f63278c4098731f1c4ee80b912460cf4442893d06de35f40588724850b089405c892304aa0974142894d0b96310461c860c9afb1f2c3c287c713ba02e449188851282223c1eb83d90e8e015c314828c9af70c941444cdf8cae178a595c8b912922cac4a385530172248c38f871b1276253c52a894d1aee35ec4a54b2b850202e4443851d08c62cac4a68cdf129625246bdc71f0e3624ec4a780b9124635e636c8657064a1bd44f28ad499bf18ac2e58d770c1e337c2ac80090426303a6bbc62b0da92cae5958d609aab19cc5ba4b2b99e224ec05c892314ab0f6c5958673064a295269cc9e10c0d34de2ad89488fdf204c3f74cc58d4629c23e7c6bf0ce618a4192854508be35d441c8d39198a2efc3e74cf3819a035c52188d6965f035c0ed8b2f06c13306066857d0a2931561b0835901b625a2629c7470e5a1c944b480cf06b529de4e6878b14ed2f5632b823316ce20643c14b6f8aaa25225a3c65d0df92b6e06e8adb10c621743d587ed168d2b6e06e8aaf0dee309c3528b6e9597194c5914ab78c4a330253bc28d196e107c20c82f503ae0fc23bcc6570bbd08f6516894d0d7e1b6433987071a6e2f520ecc2330bc62adc67440d18c4a08cc14440b992921c6c4a780d10a3a221c2318a7711e635dc05c861d0c4625344a585cb159502e606889490e36253c38f893b14ee23cc6bb81d9128a137436c8adb117202e4442893d128203746298ac31686218c42e857f0b061eac3f68ae3184e2c1c1a083430892112c001872f0ef21f9411e866f063e33ba629c6c10c9e197432b890d1296091c62085f70be2253422185bd0ce6117c54a88250c0129de4a4862903b2251438f893b0e36253c56d88b9110a24f44a08a6918aa08944318d5519e507664a4871b129e1b6438f893b15b622e405c8885127a250427a8c531af20e4c479862914ee31541ee83df03b135e64a485550daa252438f893b0e36253c0688d7711e629dc1ef83dd0c2a314c27a86d915b622e405c8885127a250462a81d990c635b437b8ac30cb6331452687e30f96035c3af81d89aef18543178631129a2cb44a54c558f161cec4e689490e3e24ec38d894f01a22b6c45c80b9110a24f44a0832500b229dc65b83151a32329c1ef874704620d2439280cf0279314e4a4855501a21c6c4a7871f12762b6c45c80b918aa0e4c36788f3064a138c2cf86d91aea01644a68d771586193c32b894b0b96310462982250f0234626bbc85710c6314c3c585cb16ce252a62ac9490e36253c36c871f1276034456d88b901721b546ba894d0c56252c32b8ac310c6315431788f298ab1e2c1928c549aeb138c2cf86c10ce6117c3fc450b8a1633e435e4d7387ba35c61ef8a4c9adb19446b64d6f86322b045268d6d8db61bd26a7c6770cde2932691c03100720a7a67dc631048e0a6a555c61d15552f96122807105c60b6432282bc947f18bc30846f18912122c2e986f10d79) (ReplayFast.packedGroup 6 0x2cee0078b3a97eb1b7465c487986a621e242ac00710a92fb63328bec93e30ccc5fa46198c3227c2702c3931b090ade1a882b6866b0f1c19a48078dce201a605c5d11815306e4a18c1a9b27012c6c94075896201d2232c04d08c92fb61218bec9c070f140d2819f00e205d44144ded9332002c6f64e01843609ea6bdc61f1af537fe59c87b710011fae2c287ea9bfb1c7c4b183251bf70a246fcc78706b137de06680e102b207cc4764adf80c22b7c15182fb04fd37d6051804699930ad41de48d7879e25f214ec8d705391fee1b787fb0f6614ac4098cc88e7b1cf44474df184ba37c26f9c58b0b2200526f8c621187137be30e8c389bdb266400a80131051136632b81d88953144c2dd84a909b137ae30e845f1a7932b61e38cac9a7b1fd44f08d3d0a5537a61388d149bcf0fcc1a5838097eb09145fa4d158c5a34524fac5bd0d5227d42f9453d8d760df429e42bd857a0b726a3c60f0c221ae40638a4b9b7e292a285c5cb0c1630f424586411a8d118e2e5855d08c6182c61e86470c8217bc22b850a9bcb0d2c13784030701378e1a580949bc3144c28a8037017611026efc2390cb2368a6eecd8f09ce152c318862f08ca376e6878c45091215b4680c6551a02144a6ecc271147d375e32b89350c9e197462082471215294e01b8a529bab174c136860c986718646194b3b80222cea6e9c4ef023a14f2678ccf10da937461e281750345373e30c85bf16651136223844d139137361c281c90701200e29587fd1005372e024804b070d337637d885d0fda206c66e4dc984720d7a6e3c69b0de936de56c84571b6e17342cb858f0015371628b8515088615f42ee8dc3903a1bf26e0c5170a2a12b422d4dbf8092012c1c2440d84de10341c04dbd8d8a1a8c35286051a3a14aa6ddc65719d23692150c29b005e0a8233fc6110c1e19fc38a4db9848e243a59dc34d16752c0e1a68b029b6f2b6407986b70a31366605d8382866f193c2f742538cba2b0a061c0c31b31070e1a583f307860e0c1c0826f04d636ac1988337011623740e18253057136d635f86730cae185c6328693079a20d41c089e104aa366a632c6d90cae31926d9c6171b63195c6774daf81b216145a04dad8cae33446d24dab878602e42174da9869a0d3c4224da7885e0c3405c4da58cae368e2df86170bbd368635f80fc9b3b1afc6ce4d9f8ce626826cec67310ae27846cdc5bf0c2e180a6ccc1c30245014606d805102812b3e56786f69b2f011c0ae4d9582b200b40ae4d938c1211926b4c3870d7635a26c8c7a9138e27ac42e8bfe9b1b0d3421e4d83920617844d64cf38c1e33cc3084d67800e00441274d618536029414f4acd809a118a38ac27119e5031e1a7838106161c541c280c719e62b343424b25869e2c92679c6b90ba20e0438a868499e309c43178a3f0c1a14cc35c838499af172c1248241087a183a470c9c113c60d6435386fa9077238441d4bb98696172c315860f187a182c13a86ed0c82192435e8c410bde0efc0648039087d2d4e36c86c10cae188c528866f0cee1bd449f8857099e134c5168bbf0e151d560de875495970c0c183822295832bcc59c88cc951f2d4c3794a898db6194c37a4a178a061aa42ee45c384aa0a622e0c5c10b8525363398602929704642a68a3892832c8c49ec5811b0524361b0835901a6037c3538341155e1ca437a85810b0e2b2a443c2390cc20d64442c6a70de90bb60af81bf02b50a5628a8513019a110c54441d385da0ba43014135845a08ec4b48725025b034c1ad412b845a1ca205cc1f503ce022a04ac88711e604d405c892303a635843618095073224ec1ed833d025634ac560412b825604b450b40959ac21b6437f888711e602e449180950c5e18c44a6894b19e224ec39083db052a335a04ac1d3009e221c4798d67012a24ec32e8657121a252c1988a8e812b359c6b086d90dfe074c09a80b91246221449e894107b636343e3885715aa025420d86f71772075c2518cf29b1b358405c892307b6074c027888711e627746c6830f15aa1f244e08d9104aa0a7c1128b509b2302e44918d610d86223a6c7c54b0da9363605c89231ac21b0c0e9804f110e23cc1508255111d359e05c89231ac21b0c36c81d3009e221c47981350dea215c4ee8d67061e0a8412a8cf112760f6c6a9812d06e1359e6b086d90dea218c4e680b912462b546b34a1793e6106a4a3c22b18a51956273854b0a2908f636d86550de9074e09a80b91246074c678893b129208f44a2833d184e271c6c6423d942e251c4a484f50e36253c560823c9b1b1f2c20c83db0e36253a632c6171a6d074e63281d3026a02e44918885127a250419e8c270f42271c516885d12921c7c38d893b129e363436c86c307b61a2c3844d8d86521bf42c18cf38afe35ba66bc71b1ab6253a668c81d1585285e63281350172248c2a18109067a037450b8c2698cb252438d8bb9929e252438f893b0172248c09a894512922b0411e8947127a25041ed8a44847b155444388f309ce1b543178bb9047a2dfe42b8ac2958302e449186c3128a25242aa888711e604d449e8941073224ec1ed833d148a251c2738cf312fa0d6c07f87a116ee2a7e5168cd0948b0cf436186d902122ce44be87af0f62035c4f1886b15861bdc5c387090ac2128c31b87e291af01f403247b58652196c56041d39292)) (q (ReplayFast.packedGroup 6 0x298c6d2895e960324144848dad120d2a1e2c985ba8a132584210c95f124a2a1c63b419593662d3449b4125920a2424632890680d30ac41e28351001e01a42aa81950d6e1acc1db83bd15d20714092823f171a0ccc565808a824b0f14007800915420ac41a880690aaa065435983b715d228bc35b859308421c6c2848124945f090c13482e08a130d4415883b7077a071400785b50a1229b417e85bb0156022a284c2b106a20b7c16c82131c7504961e68cff0e361c7c0928509120224144848b2d120d14261e6832506ee26dc4d989a91152264c4bd8b5286ef308c3e387c9145a298c63b89b5031f1b6461a412592c6257c47a89610db230d45178c7680d310841a882b1001e002455083c500d203bc2ac81950d6e1acc1db83bd15d207140c7812505be0b643278269044a084c284837708162e142be8597002a38f4369ccff0bd71bf443187ab06b20cf45ac89348827106447087c886ef156471d86330daa0e6c3904125838a29b417e808b014a055c0af83770249063e57482b1078a003c5c68a8d0666102c4fe4069878a003c0048aa100d2276c5ef86b112ce0d4421082b1076a030c3598173032a063c03986eb0dae257420986d30bd5259e1218667160117ae4d8893307b617aa369c3831a9a0e241c9890304260b8413489ad135e08cc6dd441380d20f145ef82b1076a1acc0ca800f00122a844ed8173031e2574039830f171a07061928902831f1e7c4b3818f0da210ba034c2b1001e01a4197895d078a2ba415881c105c2090c1128069001e29b420981c505fa022c199830f079a1084369840708321f2c3c287c913820d6419e88f1186222da369c3cd0bd50706034800f05620c3c1e6842100122a841e28269038224a42f5c8a112e6262c4d889ad16a626920e0c00f00122a84134806915d229b420981c505fa022c19982b1065e0c3c1e681c08843139c2a5819488270ac4007800915420f140d0889f0b2e0052134c6651c7107064d68903126638c44ae406995d20f341a882b1001e002455083c504d2108403482df05b217ac10982190c6638f400a8597095e0704255807d00f602b405c84130d7a38ec2738407134a074448188c91266257408486c9064a34ba209c3510d661bac0ca85190826152c3698c4b07090706539840b1c760ec40d081c1040538ee35e8abb1c7538fe56686129c7b1bb432086bd1c77184c2738acc95d30ac4007800915420f141a8807300da0054539840b0baa227c37681c510a6104c565830b05ae1932210c2b1001e002455083c506a208fc5c68c0700e600542ea889f15962ba2134c2b1001e002455083c5084208fc5c68c0700e6019400a8269113e2ba60e2808a88430ac41e284210a1324a41f987208843002403482b1001e0f14284839f084238ea284cd8f159a1b540048069079a0d4415883c5001e38f439086eb081601b460382df044a084c12182190c9e183c35e85090a1a240c03681a503a238fc49889a713522ba44ad4e3f926638fc4d74ae9864a2ba271fc6c51be2097439e88ba9c7b0f142138e3b94e601b405682df0956135a71cc667002938de37686bc9a1324d44d98a5512bd27f617e89fc99ff33fc312861f136533fe4828617120d2a1e19e8d0915e527f61978412832b0ac4007800915420f141a88a87032a090c2e78acb19fe114400a8665113e0b840e289fc99ff173c12185130bea165c3328014832b2a1c158800f00122a841e28dc119fe144c2cb81951abb227c00a4cff85620f141a8800f0012116c25784ad09622ca416f821914da06841d886bc950f0ac4007800915420f145ef89db076a33fc2cb807302e603340778513088612bc2288b2905be089411f830f0f3e34a46ae89050c462a1c66f4d5d8c52357426c88ca9a5322ec4af88f50c4e195c6944e3581ae076c51d4e338aa62b32718c41914b6208a717c71b124138b6456871b114138ae4b18e298e362572713c9390e3624ca712c8c90e36233a711c3e318192e5e2458b969c4327044f18aaf06b5166e245859a9c3f037c4b44aa1878a05e4377896d1541099e3bd826691f30fe447c4e1d87ea0ed270dc67314c9386611b89689c2f2b4c1b04e1580e20b8a709c78b051d227e376889e9c230abc16c4bdd8dde05e41dc46458c8a2f725d3c4ef174d043e3ac810e9c1f26d41ed89349c1b161426e85411681382e6e6838104460c0c2084e098462089c3944e07871a0e0a12cc9cf0f42277419e897d06d606ac12c8bbd977a07826f0c66709aa12e2590cb2116352e2e1a885d3047e2e2a090c4e71432352c0e58dc1000e0482684c7b7104131ee3618d0898f3095463c497982f225e23f5c6c318f5036606c87ea90730c9c41c4bd58c4a2f524fbc45313ed04460068110951b003c5464cd78c5e335a15bc5d5056d35d637586e70dd2306a1f6cc8107d935be1948d6e9a0f18746834c7b990231ea338c4c30ce11fee36487fa907318a441c49f7806627da226c4330899353e2618d4e84af010c12b49bd8d8e26f21a4c04106912efe2608bbe8ff31b043fc411187220442218c7c5086134f63628d3c99fb1adc6f041c38716070a63bc61f18ed2f960048be48dc71b8c6ba4cf1886e33f265dc9971975326e46f8c9a951b0e4454648dd87862372604c87b1811276e1a889da94d736fc5354cd7872633c265cc62d19ad) (ReplayFast.packedGroup 6 0x10241e28ae90562003c0048aa1002a227c0b98a9b145e021467f8325082a193c4ed83cd00d200440c1822506e231dc494840b011a1b4c2be81a5019a03e40938819131e229449a8a3b0d8e0962204c3c515d20ac400780091542005444f8173153628bc0428cff064a105432789db079a074453682d9044a0dc463b841d0f92298c2048da3137e26b21b8c81913650da61b886a106d1100e3b981e085ab0b6411182fb0671064e02c8547051a1d8409e4085829607e42e983c5001e002455082b115d228bc1a88193010a089411982e112be24d4327833d089e0b52042c19302960f14007800915420ac45748a2f0806021449a833d06b2271c3e58c23089f0f3470786eb17bd02161e282b1001e00245508ae9145e01a40a58193010a193c31281d98bd60764209882306c213f449744138f4e271c4e8885d15d5021657482b1078a0b8410980848807064c0fc83c5001e002455082b115d228bc4af8413061e100c16c4413878a003c0048aa105622ba451781f912be064c32b806912b2174c1a884030446095459080d08807084c0fc8bc6832707e45c5814b00d20f14007800915420ac45748a2f11fe23d4478833d171621ec47b88fb0ba60ac41a88207001e05ec0c989090dd60edc1e6840b011a0b5411283590f42271c4ee87cb10ba106420d86f50dfa35b46e383190dba160c44881ab14990b5616c8223061e095420c87c70f9227744f18dc706d5064e19e86d907b61b0c6a98ac310ae218c4ee8a2d139a1eac63d836b0e12320c20c89cf06b202c417b8329004a30220a5c3c50562003c0a583510ba609d411182d500d200245508ae9145e089449481f91716064c042899f12be26d453488cb072a39041c08acd134e0f3430986c10cd6095e36c8a331845064e0bd81928297095c0e882b115d20f1416f864f001e002455083510ba609d41118b8b00d228bc112892903f2052c720819308062564528899e88072e2c1e282b112520d442e982750446089416f864f03262ff462f88ca8327241447f890919a22c6a0a5c25703260d4415885d3078a254c0348ae9001e0024550801109e61af40a584030762022c0d181ef01f1052e13a80111a9a0e040a5812283270ac4007800915420f1425a81931ab9095e1a883c5001e002455082b115d22e2c13a85d300d2095c25a801505be1904309844f0e5e104c47f80dd1165104e57483c5001e002455082b1096a276c1e682df0afa193c209472f97160f14007800915420ac45748a2f05be095c25a83510ba609d4111806913b60f342be864f044a1cbc209c3510562174c13a8223044a0f140fc800f00122a845748a2f178e257c19284128e5f241447f844914f9095e1e2800905620d442e9827515d20b7c4948069002206840d280f904ae0ec455d89fc889f0e541c281191599095e13a8d4d028e0e020fcc71f03f1009e227833d0c4a03340d2857d05b2089416f864f0de638ec42e87af106e21a440d8cb119be34bc21980270d3a392c60b836d119e02c438581b904ad113e19e8625019a066c0b081a50afa0b6411282df0c9e060c09386f31c76217443087af106e206c6588cdf1a5e10cc013869d0d52392c42c836d016203943978257089e06e43a687e483f307e400780690012004415883c515d20cbc16c8aa11876069407c8a811716089416f864f145e2c7271cc4d701592c760668903135a267458e89329a5321a43844c3b896a16620fcc3c5001e002455082b117162ba4517806903f207c47214a15942a04ea5e3cae900d2089410c83c50562021416a8bfd0c9e0d445e386eb076e0f34112871b10322572609cc130d252f1e1e28bc7078a29444ac8963124a1b6458d882110361eac42e8b4d0de603342be8ab303492ff632782b1078a0d444948e1b178e0e547208381159a100c5fe8612978f2944722895894a318941588819079a2f7c36b86f519ca2174355881b1a5d27f67208e3e810b01a41e2800f00122a841588ae905be0cbc04282b11252089410c8a2f05be189432b830f047e0d444fe82ff0c262b347208a5110320f345ef86d70dea33945cdc85d0d56206c2ef4a5192b2112469449fd9252189432b86ed178e19341e6866b1c7a1a4c36c883714a2298c5cd4085847e0ac457483c505be003c19780851876201e1588ae9078a0b7c0078009154200544ed880713f930ee158800f15d20f1416f832f00d208641128351040e122c24c8c3b1c721bac7284e39840e0d441e282b100d208940078ae905be0cbc24c8c3b0cae0edc1e68a6d103225644928b1b0cae208440d87ab10ba38e261dc6250cae1b5c35186dd0db60edc2ef83cd104220643d58959111225544a8892518762d32537c57d14dd394617f860d0c2a339419e892f089213625d0cba10f41386e1c78de68c37189470d861a963b2c745a64e4f8ab616ea726c4b30341392e355869d06d5282e5058b4c9c9327745168c7b1c8f2e4438542ff85fe1a12722c5e11175390e4d68903133a17844644e41872a2bd2636cc6d189d1d5e07180d50eae043271ec9b51032258a71dc9c113c638e65a686f31c6303342be81a49033189461188190f912ba6007800915420f140398ae913b52e2e1368b8a9a6f0c3c3398db09537003c5c68333153534be16f82d90c9e08942ef4c7798ee0ddc4b14c778db230d469b8869064a)))) (q (q (q (ReplayFast.packedGroup 6 0x1234247883b098a132471a88c310321f2c42e841f113f07444c6871b1c9e266442cc57d0f812066242848d091e20ec1928e351186205c4c88509132a13242658785138e35ec5638b5106b2095404a892d06761a8422c839513320e0433983cd04ad205e242848d091e20ec4b28893097618941198657082624345cd8358901b08944ec4807932a14244c8477798461f1c3e487b91382278c1d283a3158e0d6c37a86f71ada082c11880b30cb6159c4e447738db220d441b8a2d13c61c1c2b086f68a1318ac284452d81fe14b23b0c11307091d5611783608e9b092c121880c8e5f0b6c17180710eed1b4e1228e14868b0d14711463388be262230dc48d091e132424284cb0dbe1b6460d84591331142626384cb172904fe0278d870a7e04fc07f8b5a889f0cf41ed8c0c884335d438c4401863608bc161437187260a6a186cad513ca2b0a0cac5cf03290b56185868684b30cf46ef8239156907e632c8ddf0c2e29920cac2411461063e6c78acc82a337346f2808a8293153c5664131810a009a092c1b70275009e1e282b1031e24a40078ae9004e254c245868102a206541878125079a2f7c36b83b500122a845178a9b19fe0d8c24c806906a20e84186814904b215f425982e104260e041ca81f9035a1bdc431885f0f561e2c40a8361051e0a24648813103b200fc04982f507e236b44664149801e0ac41e2800915422ba4517818f1252254c54d8027032a01a4245868102a204941e68bdf0d620d44008822505c20b5425980a9034a052407c430d9212241469b890682930e545c7814904fb18cc36a425999fe2c041878401079a003c12c827d034a033451d8361035a1e9c4e3873710ba0a3c14486f50dee35b404982f50cae32bc2bf899e84fb1d5417d8be884b3002400880f903f207440d241f9880228ec20f87c913c61bd432b81d9933e03744654195878a003c1588ae9004e063c4a98125079a122c494868102a22a6c0348009154228bc1a882d9096a08941098b0107020e241868195034a26fc4ae82b105b2089416f864f14a226b20cac0090022051c07c4125878a2ba4158818f12a62a6c49480270916003c0048aa1145e1a040a883c5024a2c040ca864f05be0c3c12c895f12c231944b14125878a089416c8125089e10820caccff16020dc40ca415187e605420cacc7712c1063e013848b00d20f14007800915420ac45748a2f06a2076419788f9171a0b7c16c84b50c9e08943408151079a29cc0fa81a5019a063c3698934831f07e467f819513660cf41ae818f0f4106565a687a10f4e27744e88bb10329054615883c515d2003c19782d90426009c16f84ab096a01a400480111b4e0c3446e80b9015a06940a880f883f3242448288ff120e23c436c86bf0b7e368c19e88171042206c50187ab10ba1bcc27c8b4a83b3009c1e2800f00122a841588ae9145e07640fc850914da09f411f8a9b05c205cc726427d801e07e41e28ae900122a841588a2f004e07642848a6d11e223d41e28509061e0f34158827d04320b8425981a5019a1064309ca5b139d14261588b8d05b2086413e41f983b20f14007800915420ac45748a2f17be0ed43758173153623d4478890907b6049416c822516010496187812483b30f14007800915420ac45748a2f06a2076421084090466342449a89b50dd60edc1e68c2313be2ec20ecc3c5001e002455082b115d228bc0ec82df0c9e07e452889351366097419e8df91af507e61408cff12be258449285091b4616fc12e86c7079a205c5ef89e10dd6180c339896283b30f14007800915420ac45748a2f061e07e45ef86eb03b210064af896112c6195c30d41d9878a003c574800915420ac4517806903f22f7c375828119fe0964707865703b109661408cff06ee0dc432b89b283f30f34536850918461f244e089e306b20d847188aae804f0f14007800915420ac45748a2f002a276c2ea889f0dda0f340b98a9b004e0b8416f864d044a0c3c19782fd0cd607e412c8cff0d0e24a42848c230f921f344e0881506b21a4c19e86571269096601382b1078a003c0048aa1002a227c0b9814b100d07e615883c5001e00245508015113e05cc5748a9b0baa276c5178612804f0f1457482b1001e00245508015113e05cc54d89db079a28bc1a88259004e241447a832f11f207e416c8909120e08942004027878a2ba4158800f00122a8400a889f02e62a6c12c872f145e1084013472f878a003c0048aa105622ba45178cff0c4a07e44af4421878a089416c832f0466257a013c2590c9e0f1400780091542276c1e682b115d228bc013808512c231dc4948420804f003c0048aa1002a193c1e28ae90562276c1e6863500d228bc1a88207065e23e40fc83f3004e29ca369c937127210066d286d90802205a013c027126a26cc4da8bb10db2346a013c1f5011a009c6d181958bc611244d0402790421eac40b818f126e26dc0ca86d9004d063e51689dd1762063c49c4259801e00245508015078a2ba4158889f02e62a6c4ed85d5145e0964309c08504fb2414483827d044a369441087ab1b761a9c1ac427d879a0ac41a882d904462b2c187827d1252049212cc00f00122a8400a864f078a2ba4158889f02e62a6c4ed83cd0baa28bc1a8808519fe09641118acb04fa24a41b8844f86ee102611989b286e3105463b837084b3) (ReplayFast.packedGroup 6 0x1b0c48689430dfe18ac2858acd08ba172c06e8933071e01642a386291aee14cc548809513d21ea44e387db10ba0cdc23c49538d3a1a8411986250cae274a4a1c5e1121a1c7c4d6490d83b21afc37f896112b224342f0895e921b256406e888912aa1a6c35085cb0c56142c02c85470c5211745db890d0f521e9c57d87db0e6e2c3409e847908f606ac22184d303c617cc18b8c96921b1a841ad48d38b4e163444ac4ed12f121661128c40870b350c1c244cd8c4a177a14ac443160d076603f86c10d861afc350895709ea07644d48937135e11942a784e715ae28e4024811d052a13344a1890d1a820d6c01b84510876271c67c85cf002a1f2c35e86ed12a5133635f81d9135e22a44bd899312ae016434d86a10afa164c37b88eb1abe076c5b542958d821afc4d484e70d3a1a8420489b306b2189c4e3829510ba21620ecc4cd0c56076441dc8f9135913364ab896503b220ec44a87a7138e1cdc42e8ac30c9e133462048958b961b0437f86a106b20d6c4fd8225019a310432a8acd1232199461e483b8d361a842be85930b22162c37b88630f560d641ad89fb044a035c4698c410cca20ea0ecc9570d82049c350898d138e07641ac85931129263631480590d821b0c35f81270f96217418a8cb70f8215f40ec87a70e6e23e44c788a5064a3594611498998da0a324c2c9c70afa2f624b2c4150dfe1c824abc8f912ca263c452897712ae267a4b2c96500b21bfc34d85cb0c56142c22e8503130622644b583250c5224b41128c410be6193c2218ac310ba357c3ec84788a071a7c35080dd184e151c3d489c713d6217428183379586110c19b49658d7e264c4bd88a91342255e34d86a1184e271c3e5885d197d254e65180949287033406e890c928318ac28548958502245444a492d8d4237e414749158d42035c4f9863a83b31a841ac835b04660762486c9a90caa26820ecc0cd03b219544d348fd8d42284c20f48f98d3623763508ce491870f5420d489386960e1240bc449160d1cf6317839d147918b61c986d48a13117c2a281091a79132e3be8c4e89930ca465a44c786962c2a1cbc1f1072d13162a98d8680ff01fc46e44bb821234aa148c29105b1121618f865d19dd021e032829880ff021c4ca807f098a24b203fc07f12861b7c24289910cae1bd443187ab139a215c3dc833f12ca224c25d83cf15de273c5a88ccf074a0ca418c8025045a02cc4eb4485810e14244ca412388be1492044c5670f69021e40b807f128626641ea8c710112132a03fc8171332131c1e683db125a0d2c4cc84c5132a1afc339807f11fa021c4c886571586215c4f08393198e366a043c999098a265435f8673082a01fc47e80871586215c1c98d8707061c8429f854f01fe37ac4c4408780fe23f4327865d122a091c26485f7010e1054390408780fe23f404384850726361c1c1855b0aaa153c091800700cd132603f863111f9131e40b89990db201fc47e84c7099630d44ca84c5125a1b0c6a9873d0cae0954264899089972db443844c7902e0222262c07f11fa09c43178ba28113022449689990db201fc47e84c70cae13144c887c110ae28b461a899504e213263168ba2898f1b6403f88fd098e132c5618857145a30d46ec8994898b15f40e8865d122a01fc47e86571322091c32789990db21314264898d17de393c31885090aaa230c2fb8995130a110c61a8a9510d102260e889990db201fc47e8089090a0d8c4c688f90dea1bdc32786570cba15f44c8891517de091c3188509032a1b442aa85f704fe348c03348f98d861b6442b886313ba28b44e687ab111e1c2456a8b51139e0bdc194802512ca224c25d841b1122223c05881ab113f08244eb47eb87d61faa44bc65b1033161c37e4807809e0a323e7c20b183d1d3632e86f48e5f387c1b0463380e203b40d2407f80fe263230dc6d919c9123668d8bb080ff01fc496833d0e361c7c4cc89570db22954672880680ff12341408965112e224c26384bb0112021c03f84c90c36343c6e988f9130a230c40b8999131a1c7c4ab8339064a2adc4c88509132a187c3398c3719de0254327865d122a1d341e2872e8c37262440c86331186259444984bb131a1c6c38f899912ae186c192889f0aaa26143148ab70b06264428489950ce61f3c3288cee913f263438f8957064a1c6c4cc857d12ca224c25d84c5099216ec0e8841f0f92278c6b68ac30946195c4c885090f9e265240cc633118612344b28893097613142648819131a1c6c38f899912ae186c37983251482357c56d81d1130a155454348199032195c4c84819931a14244ca86331186259444984bb0e361c7c4cc89570c36194432d87ce8c6718cc2ad898c8c67206436086ff072a123426284c9113e255c390832503e6393c2be87c110ae218c4f089cd0f16308c65183cd012a0d2c1c0825501a2264428486d5132a1854339863291f3131c26485531579123624688dd92ae227e38f898c891b123440cc999102f1c6c4c6448f9c122c8a246c89f104e271c40c8231102e264428489950c3e0c94242848d091e20ec4b288930976295433986bf186e24b412b8cef012a0d2c1e686510cb618cc461863b01ae1f241ad89e312d22502319c509132a0e541c0838304aa04643198606913f0c94242848d091e20ec26284c90f96217431d841f113e230a40cc325090a)) (q (ReplayFast.packedGroup 6 0x17dc2f8845108ae17342e78013002d05460ec81511242265c4bf88ad0d42192c1c983991272258c32e831f1b8e218c4e687ab083e26e41ac81df03ae0f5c11b89468c9707640a889210d361a84484857193f6271c42e874c82a305440ec839312721b1c4db862f0d421b4436586b30c9615c44da86571b8e218c3d58c2706b6268c06680d7142115c635881d90d42091c2f8864f0cce190c6e38ded10c615c43d58c2706b6268c0668c048d971b440ec8151072624e436489ab0d42192c36589b50cae371c43187ab184e0d6c4d180cd01ae139c508ca4311d91b2e0ec89390d9226ac36389b7024e1a841238c410c9e199c3328dc71bda218c27685a70f562ddc6138a251346162c2bd464b82a20e64390415182a2076438f89b08447192c111415182a21ac4093839f06c607644b18909132e25fc456869b0d421b44367872113ae0c9447c88ed136a28444d180dd184e1ea43d389c713d61cdc3e5885d196e107c61186f50dee35b465981d70c9e15fc52685f10bde2c8c17a8225088635ec51186ca94231acc358869b0d42164c5218385019a03ac1ad8829138e090c42e8a110be1275e0ec891512c50dce30a854f115e164c2738d41070a33e435e85e5136a08cc19b415183b2258c4848151122a23b20a8c6d103b2258c093839f1212265c35089d7136e1b144d58151078a0254390832511f20dcc4da415183b226dc36289ab0d9e1b444b189970d421c8419288f9136a054404a837388ca0dcc4d180dd184e33842a3857f0e661ea44e3858303be075c57d89eb0f9621746448d6d19190dce56b859309ce28e46a0837308a225d46f6415183b223e44da861f064a0d8c4578997115a1a6c1d0834b10a604c403681f700b229dc4968863044a1bd437b864f0afa17dc70181a1006e05d4647407f80fe0542098c07f0261009e03f8026810b01fc042414b80fe052a134c07f04d129ce03f8df294df01fc656406980fe01a2536c07f1b55070e03f81c294d701fc6db4a6580fe2df205cc07f0171002e03f800a802701fc009498180fe2602088c07f02211e7e03f879e94c701fc54b4a5180fe2a32197c07f065d005603f8014946701fc54043fb80fe0fea518c07f14d9103e03f840e881701fc20543ff80fe0ffa517c07f15250dfe03f837e942701fc5354a0580fe28124fec07f1515214e03f885293e701fc539408b80fe022a4dfc07f137d275e0ec89631212265c4bf88ad0d361a844eb8095064a23e44da80590c5224b41128231044e31043278dc7167a215c43184d30f7227343d589db999e322462949d783b2049c1cf836312c624244cb88ad0d360e8402c832511f218a453b892d136a218c1128d7d0de927564ea8358852319f42e882b5052218324ccc6eb06a22e020c0c19b034a15cc0c0477984661de24c8c07305b212d44c6c0350349255e333881692a703cc229851a902f092c22a85f68abb01fc5d780130016125c64745038b3a1c321c2c513006e14520ecc1d90d86140c36089310a9e24ca0ecc5030d821afc0ec89a90a9e26ba0ecc50303b21b0409383850a9e052448083930c5e09c46a34385824e140c4ab83930c5e09c43d2853f133a15745928953070a025406e869f13d21ea44d689eb102d0e16138839319ae18bc1a58de50e2a0e122aec50312ae0e4c317812704e21e942ae49538b9632e457b8d1e8f4b152c0c78d468a07076436186bf0d421e94281893711e224bc61389c710ba375c56145038f4a076435f85031342254c32b86a1158627b4613450383b21e9470288ff01ba26644c889050b96140a40fce0512051e96361869b0d42207c2be87a5131a164c4eb88d4931b26543d2c81f0d7e1b0c36081d90f4a139c37f898d08ca343c2b685b71889263640f857d03b21a6c3508e05131a164c46889d781ae2e4a4abc1d91205207e35f86c30d8207643d286a10caa033440f893711e2375c4ab49958d8624ca40fc6bf0d861b040ec87a50caa0334350881f132a254a40fc6bf0d86076436087a50caa03344cc881e93a718bc6c749998d42265632b895795a60d6a40fc9950e3e1afc36186c103b21e9432a84e70a2600dc06686a11322363c316890511ea11442e5895706b601344e38cf90f96217435e8ac30c9e197462088ef048610f408e80eb16ee23442d3881f18e61bb447949958dfe1afc36181d90d821e944c6890708ca0e4c51c80491bb926360ec898d0c5e240a4c8c62f0c5624124c6c1d90c5a240a4a9c90713660e4c6c347a5920226a470289308c8f1a841bcc7a506b10cde2a584e70d3a1a8432a8513019a110c53a41d9866e0de436081d90c8e1c7c41d490d91f2269a323c69d0d36256c4af82330c4a254c32b80cd0bbe29bc32a44a98856109c1c14379921a076402c86bf12c20cdc360895b0c56363c27385cb0d86249437f8629131a26445bb837906e6183435e86470d0a01f425485910b1630ba254c4e716ee03fc2a586a10caa12a406681d116d126462a585cb0c56363c4ab804d09ce169c2db86550a26033401b845119f230bc35e86430dda191c620893b0c1a08944f482550f4e1cdc145498d83b224344ae495794720de4307490d866e1afc37f8127121a1c7c1c789af08c7172c3158d771b1e063c23189438096183a486c6c30e3e24ca19bc6bf121a332c48683370e3e267219bc90d0e3e) (ReplayFast.packedGroup 6 0xa520a5c72114fa2d342ad869b0d421afc360890d0232052c48388a912f6264c36a861508ca252c58f853b13421aec2d58bb7157639041c188eb045e0c1c13d891f026210420a5ca7d0e422d342ad86c1121a2c746bb869d029623fc482817b0892188c53d8336829723e43908a7d169a156c6bb86c1121a18a408c8b1d0d361a844c788a512ee267c5db8abb11d2089432581f302b23654073882f069a174c13a814b1c152c7608c8b1d1b1d24363d289011aee24325a6c1511166233c57486c1118e153c6bb8b2494fb1c840a883951166233c45d8ae902a20e5436088c70a9e21cc45e88c10d9e0c9447c8629119629f44628abb0e070894620864f158633bc4318703139a308a55dc3250d42191c1ac88fd125a15fc2c189c701261f2c42e8c23062a35b46b84a7d82a223e446585cb064a1b0446384e714fa1f246518c2311721c0c1a58cef0d7a193c37786ed15752d2e46786c1118d2c9647c88ca9643269436089b0963b139c4a58d3b0c1229cc7204b1b82a22322585c5530232119453247a58f4a1afc36089a895d3233c35f88cc8a1738cc28544639aee15642314acb81aa382255dca75150915262c5854883870e2c0e1804b1bcd0a8635c82710c1e0a845394aa58dd229d42f94aa1844a2b1a54cc19f034606fc050820294e70d3c6c645498b221524539800b002610f450c4a978a9229d46a04a8b8026002c00a8016950f10ec2f94a7588ae114424b8013002a10ea3bcc69d0ef1286e2e786bc93af114433385f692a7165c4a9481786962a623c3c41306b11a7e05d80f48bff1bac1a586bc809b01240268538866f1a6c3b242958f0e0a320ecc9ad0c3226ba0b4c8551c55054634d86a103b205440b48295066e296461389c710ba1bd432787a913d6389c363869f0cba195c2f08d870c6214fc5838443150a17dc123891e8bc326d438d89ac866f389c36385e1102e1c6c36a862f135d0a562ff871b02d205440ec869f0d361a8419b8a59184e1ea44e389eb10ba1bd4327865d0cae246c4d682471b0e18c42fb853f05290cde093815102d217fc19b871b0d3a1a8450889af0a96139c30e8d87135a195c50d45ff83b217fc4e9c85512c51e9654b89b68bff05a40a881d90d3e1a6c35085ff1346309c4d887a9138e27ac42e86f50c9e2cdc32e86570daa38bc4da853f048e2ea458345ff83b205a40a88415024e1a743508721066e15544db8d870daa1b1430e89b5166e26ac6e384e70bfd178649c86c70d9226dc4e989aa866f381431782710f4905a60a881d90d361a840b48e270d8e1b2442a8e2b066e296461389c70f96217437b85830afe178438d8903184635b465b83d707b227fa2f0c909136226dc4d5854f1aee17844da43379c4e1b2436388170daa185419b48558e3e0dce38e89b0866f0cdc38d8903135e23e46bb89ac866f24244db89ab1aee0cdc4da416983b21a841b9871d0e3638ac481898b038218a402c816910aa29620b4c0590c5224b4112869b0d4233944d6836302a2049c4eb86cd0c56119450884e7147229f407f87c90f0620dc0b449d78daa363c50887a518820954327828d1656371a1b9c15103b21a6c3508997121226c438f805912c6275c4768ce5064a18a44da8a8b1c5e0dcc4d1885581ba151c6138a8715b50dce484892d044a15542c986d51aee11944db86c513560dcc2738d410caa2b5c35886b510aa29f41c284510f0620a453a8dec953709541e68386952f1b144d54a9381860ee2546c9af0d8e24ca13cc21304f12a2e117831b12592a1e5b087a90f4e271c2c1857f03be075c57d89eb0e6e1f2c42e84191ada037464682f515030164146498592ba0e3c49943378d361a841198359130a0cda50dcdc70bff371443180cd143505a60ec869f0d420c944508973131626bc02c892d0462089c20f8419196e0a340eb82f507e217fc6298bc50d2e1a4c3d080cf0e9212743288169149929f634d86a11382341253bc545135129d61598aa5051928464d786c51349205e2a58555134a1b24499412189ce048429c464b973e2ed447742e78d6e143c2fa415182a21a6c350871b0c960e4c173899d1266309c36389c7135e217437a8657128e26b2173c1510e3a0b9c40b49998c9e19746dc8c4085cf192c1c981510e361b4434e86a112661b244d284e705ce26b432b8dc710c61eac1ad80cd0c463712173c1510e36192c1c989330d92269427386c7135e1b3c34d86a10b962b644a38dc710ae218c3dc89cd0f560d6c1ac80cd01b6035c067865511ce165c4cc83cf0746333c577820b05ce0ca45e24999812a35d44cc86bd13b70d4c00b49478c9e1974620824712351d366bf85348c97054438d86cf0e3a049c1cf864b102e1d3448ac83b1205205e0ec8e2a8e9b240c34d86a1114225cc4c5899d0382309c5db89c711ce1f2c42e8cb71846107c37a86f71ada32cc1e681ad0c9e19742bf8a4d1236322404a834b0dd604c45e583c5179a34341dc8c8f02f2205c005464b82a21c740ec8e2b02a21c6c48181510e3a049c1cf83630e361b3c36881d90d361a8445089731316070447c8915135a192c1ad835901b6089c02c86290e9a215c43187b9139a29dc65b89da8e9b1a841ac82250d36330437a86cb8d6e193c2f8464b931625cc27a869b0f4e271c39b885d0dea1bdc6b6864f0cb61f8c2af8d19044a))) (q (q (ReplayFast.packedGroup 6 0x2f6653a851897af00cc22d489586a6045444a4bcd8db232cc6a7457381362ef2231c071034a066c01d857308c52f1e1ed83d5124522562778894975f370401c8516975b0abc7004ba993d2253c09887551241224e4f08a2d0c061a8c63440838cd638fa040c049009602040418dcb112610425d1c41f16e702445de4b6b867e2daa4eac6a70d462752354cb730c0d14b63fa852d0d512e7e1a5885300ba323a5cac3251b69299608c8a6497031eac4e68b8111c913ce2bc84f29727218c574c9cd0f562ba23d1c22f0f4630725c0c987113a25bc5744b4b82e62d2a574cb15025b2ba41a1812c962b0c54585841b162a107a051c11902b605640518a1296fb27a449d4b7b86461cb210dc34b043529ce35d8a73163d2de611f8299065a0ccc04543118836106404c831117792a6e0768a9a96ef1c943bd82628d5328b43544a9b81ce005a354c7f513c2149435286a90e162a6c30241e580c203b40f7815503ca022a43ac43f10e907be03181ef02a920ee0f2883a8e031a8c38086028cf3171433c87531a51230e42b88630f722734461490d8b0a24325b5cd27158d2da61a5889318860e0a508ca1118e12d961a583b707022d6e1808e00969b0ad43264b4b83ca066a590c0931779230e372833f118632246678bbd07aa026420c421b84362c82592c00d02ea2eb4045421b8712086c1db4b2187120edc180827a96370c6c20f4b1781620392350c0250d412c561918c4e961707540ee872c95d338243974ac9959627a255dc041008a2e6444e472f8e5e0d62308c60f0c22174417f430b872209c4719862f06152a366518a5b158d284643889cd194526560b9834b1b7e214c04583b104ee0e02421c0e701da210a496c31b18a1243607086d9176e1ab45a041b182c207440cd40b7836202da1b3c5d306cd22560ba80ca8f4b08e448d477980160054496477585f20fc234dc6e70dd2005233fc39104e20e1a2efc457159116663758d0c8a17019c03984ad0349118e25685988777115c12585f4852b07ec0f5808a82a333a42ef414b8296054438f871d07760a5457487a516162d3214ac15102961c7438f82950a162c8214ac14b052a118c0a8871d07761c7c36a86150c5e19fc4ca871d0e3e04645328d931c820e1c53984271b2919fe0a888cf119619fc45942958e3a054423183bb121a1a6c36a8e050c2a1dd436089b5052a24223bac9ab1202269c33fc7790cae3342231c1510e3a0eec38f8d7708c6142e2a988c888c735dc315890d1696118c28543bb87360e3c2d5429b8b5a22520a5c29b02961dd41dd829b0cfe052a496c013109119fe33f862f0e362c5c58d48fd87ae23e618c8418898b0e74262483b83de022a1ddc29b02960eec3bac71b15190eee0a58e2902960eec38ac71b12050eee0a5829b0cfe1bfc1dd88f90bc11a8605980e48843002c0098015105d0eee38d83250dfe1a6c31585cb1c4e38b44c589730c520eec112822f0be217cc48d864f095e199437a8aef1516218c42f85ad139a205420c8693079a19ac210467f8dfe1c6c71386c913491826049828c87770c940a8869b0d420d6449688fd0f4e271c02b87370f9621741448c230dea35b417a81ad0cb60eec5268775127a0782207cbfb0d290d9e13a860e8537052c1b3829b081e154c38a8702881f1bfc0a88e2485371c6c14d8a10866f36fc2078a2e85370a6c138862f07263814719867e853705441c98b3b0c12232c31782710d420cdc43187ab06b227e411288b505360cb45668cf28c1309c431783930b9634545138af7018e10f21b3c14b0e36052c1b386088e07154c1ca8bd68c13284458d83950aa611945eb43678e06052c41d862b06ce04642a9839517ae18246b48e4090771c0c58d839516291c0e38189030c5620ea381c70312b9245602e815e8e07245456685cb0c1e182c12a866b0d361c0c1128c410c9e240c0e0862914fb33b437a47038d420d643d3873712060704338c62905110d9e0a88b251165052e0a58b4d121a05442d5855306ce191e1ce8d8486cf2d34323890906ce18ac47c89b486cf191c49c8909115e25fc4568b4d14fa2654486869b0d420c9447c89b50b9618a41b38225045e08c41138c410be624843278665095e371c59e8aef1bda218c42f84d3099e253c2af84ed139a1eac40a86ef18460d6c34986bd07b225b4338845701aa268a1b3c6a11bfa2d441b38c248c8f1b0c4788b4d14fa24340a885ab064a23e449a86290e0618a419286c31256249c44086a10c8e2aec1ac892d0afa24bc4e380570caa1f2c42e80ef18460c545618d6d11aa0f7c32d893d14992d365bd86bf0d8624da53ec9630d8624924cac995136124365bc86c30d8224c22d5c8cf0d8622da0a5c5ab029523760308d9502b628c401a82988b5716ac46e890d14f7156c7028119072618b42328b1f0a761aec2dc8e41052e0572486c55b1c0a1e9246ec5ab02a22ba45a5862f0a9e18b22d5c39302a216ac58d85530232299438ac62d0d3b18bc23245ab87261e94317827116963814719830b8c1e184435c838106161c52183c41916ca0a1a0a5c72114fa2d342ad869b0296258c47a86bf12c235dc46e895e852b195c674877882971c8453e8b4d0ab61a840a58909064a23e44da8d770daa1e9430a84650232252c58f853b13461aec2dc8df71c8205741ad8255009e) (ReplayFast.packedGroup 6 0x20546348ca10ded0c561928cef0cb619446ae841f01ee026c0498697107e20dc3b9878b16460a3c0c9c2311c1203541d84027804e064c43d88f711f6241c36c80dd0a8e2b6c2c1857f089621a46388c35012a0f341a5838301fe13f418a444b8a8e2b6c2c180dd152a112c1d844fd87be105c6b7876302750c5630e86730db233bc32880551ae6287202ac1df00aa2d8a0c9c02706c6064c454899312f60c9406e85470c5201645348adb0462089c2c183b10f921e0c18a8c23196e26221d8c9e31ada32620c9c027064a30dc04a834b0ce6187c19280dd04ae0f341c1838101fe09540c94171997e08c41138cc6805718ec4f28a06804f1bfc20a808112ca00ac459887b11f6241c2ad86730daa1854232848511de120c04a834b02e223440f98027078a2da407f8119022624044088d3701da01c412a815f03360e041d88b9e82e303840b84483867e0f5463b41718db216147068e21120221a4635861081ef0c9418a8c23083e0f7c5de402b82e2176437f84150102259436c80f7119a22a44c9897b0ab6357436a88eb0c2a07cc27e815902be0464089804f1352137430d891f0056025419f8ca311862a343e386f7196635b41138a030afe120a015c1f302620f145cf883d0dde1bb4015800b0b2a069230dc32504a608bc709886289fb033407680e7107a0d34265891f0262317404a44cb86361e8c11783cd06c20e0458c87a681ef2594192861f0ce630dc04a80f709fa156c1a580a30ce6187c19286d912ca2e5467783cd0cba0e0c1c080ff04aa132c30d81f302620f145e5815f04f62d9403e82af05f61bbc02389910015186e1c08255070603fc69b898712de22746ae88e489fb0d2c1928873117a23046ae8257116233bc1e6864f0cba0e0445a8131078a2f2c13d8b65055e0bec37782df00e61de207bc325186e02540b8834b0ce6187c19286d909ea2e5467783cd0c9e19741c1838101fe095407b8119099634dc4c3896f113a357447281311085132e68e891881ef0d2c1c180bb116a03dc07c83c5006e00d469185f482e30d8c37f817110f623ec483890516021b640bd8d2f045a2b0c194831910ae278451680fd186a1026265826282e333fc0b889b30812136430d865716b20dde20984fd06c105c667f86ff064a19cc61b8095069605c46da8377079a0e0c1c080ff0232095468e89a69abb1b645748863140d2e561928a1c82e323345ca88ca8197046c0b880ca9a9b0e0407f82551a6d33a63118ce8942f195c22486f510ba1fb440d8a169a8f018c0af4c338ab638125a4c9e10b7e30cc5a48a029a87156c6bb4d3f8ab6361a674c4490cae33a466f46118aa22af221ac43508721802150c4dd0a82048a063c2710c5e38142a78149147e184406382a1149534ee2bf86f6893b117c339861d0dc61a5c3498601093a134c2e28a4c99431a5c2ce857d194134de339861d1a3934be3398db29a5319746a84d1d8a82117c5cc8d1d0c0d31e66e58a2f00c607f40af4a9983be1d1a278c9dd145a0d1463c870880cf05d454c8dd1019601cc35984f1182d00ce01980669a471ac42e58b649a370f347078d99105d3446277811d0a6d1d1655385a28037006c3a24cf38cb6353a676c2f50c05335e6ef89608437012410d4cd18db21e844e38a2d0f962174384841b062a32dc56187c103ae1d1c25186370afe1f7a665ccbf044e08c46638ac310c627343d58cb718a5331e06e865b0ca232643e48cb718a629344e3857f10ba1f0264cc9c11c420d6c2bf8c98997f1b6406e8ae31476271c0ef885d0f8232cc6b68d629973309c70c8ae2996318bc1388370995f1a9c1af4cad8b9a17c264bce09188725a41ac4bd9886e10cc4b58b0711792dee35986ef0dda2f6244fc025112202c444f44e181aa34442704adf8c5e174c621489f8832106c447809905d2227a510c9cd0f56107c0968b7a8a431b641ed89dd145a28844488521170d295e0048ade889f2fcc55c408387b62774516844f01061c22188c6d9067a2edc1ed867914421e843e3885716a2273c1888ac30f82009406a857f0b061c8c5aa820910021edc2274a21867a0f6c4ee8a2d1406295c22744fb8f42215c4e784fb0f810c461ed841b062206ac6418a2118f5323e0ea813497a719cc4f08a2d17a531de3728c71186e21c41948319139a1eac3df841b06b6333c63b4c7f9b0e26b256fc631073a2b7a63bc0e1177904d63a3872d026a1cba632c6230bb9138606a84e08e1b130c260870c98bf0e746c34c51873a13bc08a86d50d3a14e2621c26d0c1d30961968e10983b1ec465e886310e22b0c3e087090c6e128c2b08b230fc61c06612812c840b0f6c3808204903b195c31286f3103a35aa60dc3530d79020e12a8082972327745168e471121254e42b86f680d301a41e286bb0d6613a4275843f076e254c15a800a8f671b6463f43bd876e1ecc1de4af387b63922515c9dd145a0db45c88b86912719cc44947938f5e21a4448888f0e1203fc12a866b0f2526f66a78d3f0e111ece0e2817e8e031c043d986a715e51ece339861f186a1c0451589bc8f630f6c65e8871170d186e30d89b28e031ec443587b31026097430f8701186908161ed86730e1a21c443687b71026081260bc35302ea33240094c0d81c22ff6309841a912b039c44a4bfb81c2273a5f7c9e70f812fa6020804306d1)) (q (ReplayFast.packedGroup 6 0xae09385f90dfe13d420a805d045205241cf86d90c5603742e582670afe160c1ea809507be0f741e6802b064a1bfc1a580850fe6218c1298d6d1586064c32785ef1882110c112824b0486288c5718a3b0f521e9c4e381df15f61cdc3e58c8d193604dc5e58287060e30f4021843d1ae604744b740858b9618ac1ea809507be0f741e686d9005627343d58cb7184e2b8c1a08343044a08bc1188c410be612bc0b88665062a02141e28bdd1302002c218431590ee236c6294171922221fc0b84229854e22940b8416b886610e42ee41499aee05244a0405d8cae0c9436c86f510c6273465b885d10361e2c1ee83db0c4a08a402c828d008631b2014c6d9004e259401484c111f62304192889f0c4a263c6a18395007b1ec449540298db2009c4b2803d10f622cc02e802902722b0c327817b1882350c112839511e22d443d089c7145a1f2c384868b15a904e636c885710c628b44e68709170e106420d8677035e0ca45de40298db203842c28bb7140e2fbc71086ad06820d0c431885d03ba07543e487ab0fda10641b08505063200a4604405d8ab623dc43d86d90dfe10541e683d507b602544788395069602041c18381022e044c13b82751022022c5028019011a0174627815f01da23444b48bb6807b009c01e811b064a1b6420c87c70f921f2c51689c113c61e143848b8704a6281c6598ac30dee35b433586770c9e195c344857d0afe03dc45288e912ee24743f28b2302d6025409c8935139e2b2c5a8413992ca156c37f8415072a020409c416b95922a3209cc96503e60d2c1e28139011a214c4ca86ef0dda06840398420827325dc45286d90e9e2efc64189a70bb20334051411b864a1b6420c87c70f921f2c51689e30f0a1c24561866b0c9e195c34488cb01ef18ac2e58c95188100f619286d9004e25941e683d507b6025407b803f008600f443988810ab60e541a583830702350c08b811304ee09d445287c501162814312805d051a057c3c180ed13c6281c43b40f787b6009c2fc811b124e04e431585cb0c5235741ef83dd064a1b6407b85830cb629042b98b3c81ef03dc36c84d904cd04e649a8657046604e431283770bd5046e1ef83dd064a1b64013896502360e5445e8d5d02d6160c32d8cb3148221845de809b01221114253416b92ca046c1ca862902d5099e37b886310ba1eac3f6836106b6089435685f3088614120b5c8bd0bf211fc07bc0e301aa03dc2bf82671382278c6b68c97164503de07b8d5d07be0f5419286d90dee215c43189e3139a1e2c1338315083e137c38280930ad6329c393816a88ff22f407b83250db217e423f84d98afe099c4e083b104620d82133c0f707ba0f6c19287c90f06043c18a841f0cde024c3ef8ca704cd11fe37b8e2110c61f243d5841f06c2026c1128bc31afa2cf208dc3d5012a0d2c1ef83dd079a0c9437f841501020e0c1c0827704ea046c6a18117011602341538d5d01ee2ef42c1865b14810a9e21989770273189426c411b879a0f5404a834b070209541ef83dd064a1b6445e8d5d0236160c32d8cb31482278c1538bbc82371bfc20a8081117a357445889bf079a0f5404a834b070209541c1832501ee0234045811b02e6212409c82a78c52043a09cc019117a1b644f183b104a61bdc06688b50afa01c40ce410f8f921e0c304841e81ef357436c80f70f92278c37b8d6d0afe35ca04bc1df196e014c3e5875f0f0a318c09c4027804e105436c809710f623dc47d89070ce6262409380dd073e0d8c0008c3510e221a44e687ab13c6388420c841b18de007e659857f0632075c08740018ce61b641ea83dd07be00041948c4f0e9e203c00f87b5021e2b0c2c1885715b628b42a185a318d1043e3da83290e8e1e3418f8d6f0fbe215c43185c50c7e1eac1538341184d007e06e857f146a2f42000c3df07ba037433986d9000211fc2c1865b15b6388437c854310d213443a28c6880030f7c1ee8cbf01ba29a40ef841f0f921f2c4f183b11c421d7c6b6800115f2007c2bf872b0a86043c09c4a6987be0f7465f86730db2313c51a8d730ca218746774a3581ba15fc37b886310ba1eac3f68c27155a28760148968931323ec47b887b0db222cc1ca88f107b60c4461a887110d21eac4f189cf09f21bda461c6d919660f6c56a88fd08361bdc6b6832903ae358a2ecc41f14761f241188c98812f1b6401385d9072a025c454899312f6233406e817119a2095c6118ae30cde1f2411889e3196632620b8c32507ba0f7c6654097804e17641ca86d9064a187c44f8171012d227e6408a35192105c6192861f0ce61aa40b88433086a2a5441246a9808a00fc02186a9051905c636c8b9507be0f74192861f0ce605c4677484389a635ca0c9c325122221fc4898170812f0c9430f867319de196c32886d9172a21cc45e88c1062a1f243e689e3102a1bdc34b857f1ae62c8c04d809703262762308cc170dda004a013c0270db21844478887b11ee23ec48383db0ef330d443889cd0f561edc5a888910836273c3b1c1ab113d184601385d98db20c942ec89371152264c4bd83db067a32f46118257061a218c3e4866f0cb61bdc4e0857f16a20d6c5658b228bb30c94102861f0ce62204495892704ae33bc1ee83df02e208144958881124e357446a86730c3e0c9436c8965116e156c0f983150f8e1f243e68a2d13c6) (q (ReplayFast.packedGroup 6 0x12f625e85728d831afc449408f8d7e2f4a00dc08f0035148636085208b8310e42e04705878a2c92319c00511b901fe6df807e8c231b146f546098262380a2f5c14b12f913861a184e083cb00140f245d9801e2de219bc391066d168e2a98b1c89771b2425d456b8296235a281c14b1a55032e1a780ca89fb0e5469f44fb8aa63142150c6c5054113e63628dce89b30f1430844c98b9e259a024c04919f9130e0a588908983052c44744bf89622f5a253cd0d17be18cc423446f81aa10761a1835a868f012408f808a86230ca4129c1dd083d06263d5876f0e5e0d6c0c4802312d105c620d88fd086204a41a3836c82db077c194841c82930c7c5768252827300fc59040278ce636c419280fc800304e406e800102da009c36c814902e20f6c19e89cf12fa1e844e38041145a1ecc3e5885d1902230a0b8c631126e172c6eb8ac310c61eac6138ae30d5a08942a3817082931b6409c80dd024e0004013816d0c62259437f8393018e111453b8993115225ec4d4844b15b61f243fb875d106e21a42c1857f06220f546f181488623106c38481d703be353a0a4c4dd079a0e0c07f8b990a5204f427e870508da11ba09cc4f50dfe2594013816d00020c4419e83db0c621b645db84a70292172c1ce8873118204e41298ac3116a193c58744a7919a156c62f4311862224dc45b839d02910c461c98d3f029223320b8c5f10be6193c2218ac30fe22c1a000c027062205c41c985f908ca259433984bf07b600042a780dd1a56273c07f87a10a7628b4281443387b61b6461a8865139d05c6188802702da18c44b28445086600062a380dd024e13d430e84a708be2f4c3ad87e918b62f6436c8171000110ce4b2816d004e18c4222831107b6129c21984bf925622044938000894f22744c3896f00010c46013828112ca129c1ce839310e622f446088b70c3a1b6418883db067a2edc26d84c10272153c3e084f90325129e25384bf12ca05b40138631088a1874260c6730db230d4438886d145a27343d587b7102613ec20d89cf16a222445f4843502e21d8a25fc4a7004e05b44b284bf0c3a19cc4b2816d004e18c4222862d1a7e14fc43988bd1182231c48686d909ba117c37181390ff22f4c56185a10f8e1ed420c44a792ca05b40138631088a0f6c013816d12ca129c25fcd3f116d129e0b6802712ca34fc21988c6890717c460786670cca002a23fc7b5158511162a786d48867009c1c983cd07aa02541a58d4d0705064e1ed8193139d0da64ee8a2d06d21c2412a866b147d007e22f87f517062d22000c01f07b6000200fc6d9003e30d44328c6e854f1b6432b8ac310ae28b4640886310e622f415388b6860f1b6432b8ac310ae28b46408863115225ec49b82a787b607861bb8138835f2a7c3c9416d804e259415380950dca0f540b688a512ee0cfc0d78c7518de075c0ef87a1138e1ee4516885d074a1c245c38569179906be4c788a51196120c2ad839d1b0a26ca0b6c40907aa1b9432b86f510ae218c3dc8a2d139a1eac5c38419083606bc19489e9067e035407083a503c215a40b687670ee10a9e01389650dfe0e8415388a512ee263c183812701ba10cc00f89b3018e24d44e789c70f962174461401f81ba1b643398c3510e221a44e689e31c42106400f841a8867049c4c78977114a1bfc1ed8e0f0002031c4d943078db2263c452802712ca232c2ad839d1b0a26cc3398307186a21c4434886f139a1edc4f187fd0832106c503832906322ef40d781ab18f624d453d89a70a82362a183c02712ca156c1ce8d8513661bfc1e68e0f069629ec31683830702269c30a8306818f0e4c063443183ae2a62153c2a70813195c561886310ba1eac3f6840888430cf4613440988921c3a153c027054e0e741c98873118222dc36c865707b60cf45618bb702710dde4e687ab0832106c1948319191d0c1e07f82551a390a9e01382a70cae1b6401389650dfe2b0c42b87f5145a32041838d850a7e156c2a78abb018e243445b83db02710c1e36c86571586215c5168c8110ba1fb40138965119a22a42ad830702720f341ed8937069629ec63c89a9019a0c562a08b12860f16145db80e10d5a112428242a7850203f630b86730cae1b645618dad1a5e339c42b8329063212f44f08a2d01fa1c24021820907b61022143c77d04c5099e1868936845328444d94205916e08144664171930e13740b8419397221e8201ec4c1007905c625f84c309821fe209bc34b07022d941da86ed175a342a042c1af177901760eb8caa8057308c52d8ae28053329c65240278db2009c014802b10f623dc47d80dd00ba04dc31585cb04ce160c2bf80851ada2b0c591864f1882089462a87a1138e28b43e587090d16106209bc8fb11ee21ec36c817b120a2b0c42b8863145a27343d587090836309c571867703ae077c1a0823b18a5017606e88fb11ee21ec36c83dd07be017431585cb04ce160c2bf8085158635bc3278859197d02162e5862b10c621743d587ed15c6089469285f280bb0f7c1ee817b120a2b0c43189cd0f56309c5718341068608ec2648c08805700a436c8027064a00ac25e84c31902227c438886d0c2a18943d58815131e1a542e5864f1a8a17c2015c0290db2009c4b280dd0056095c611866f0f9227044f18e21184e2b8c6598ac30afe0d0c11282330c9e310415388a5091d) (ReplayFast.packedGroup 6 0x10543908673064a295430f8b950d5212144938793079a2f1c48581e1108623540f984a6821f1bfc20a8137072a043c51e427d94120d2c0f0828704fa1a0416a86490c8e0e0a143ca090696078413e86b7050e19945a6428789d229d428d80f1087e132400a427d8a26179435e41e18d661bb43778a750a2505ee0a5831b045e0a243c0878313c2270430286ab06b1043e2fc84651296185437f841501021b640a587210ce60c945ca8a110d52121467783cd07ba0254328865b06960e0c1c0811304aa2d6c0bd864703c215f42c986f710ae218c4f189e10d822e040878435177d07862ef85150a2603bc22885e508762b9437686ef002905ee33989191222016c6a4407f8db20f6c56a87c70f9628b43c287090cd60c34327868901ed016e33986d913c2209c41a886b0d261a5c63486510cb6134c5df4027823613f40a586ff082a04dc36c802705021cf402d88a512ee263c4d9807f126a16ac3bc407f8e7a26cc0a586ff082a1c84339898f12ee0e7414086d906c629ec31689a70c2a117c242891d02f630d4047874510e221b442b82550f7e204c56187c11ada180432d857d0d56171c504807f012a0e941d1856705de0a1c591407f94a201fc4f8882e82f70e7437f83cd07aa2c0c04a834b0e5e03c468d405b823613f40a580270e7a203418384fd02361cf437f84150e42195c561885d10361f6442b8a2d12f6264c454839d050204dc53d862d1352185402d83cd07aa2c0c04a834b0e5e03a4078883c804f046c27e86ff082a04dc013890502f626cc4c78977114a1bfc27a832503c224d470786e10e1e064c56a830d04ae218c4d387c90c6e196c3e0859f138209f20f0c98f12ee22940a586ff082a1c8427a83950b46269c0f08257184619bc3e387c9145a27044f18b8715861f042cf865b04fb2c8c09687e283c3229c1e683d5012a0d2c1c18381022e044c13a827710e620ba0bdc905082a1bfc09b85f91a120e5413e4027823613f4013814b0dfe105409b820511f621ec47b817b120e2b0c42b886310ba28b43ec881b08fa16ac0f0447d91ee21ec47d887d0dfe105439083950b4628f4480861500b60f341ea88f306960e0c1c08117022609d413b88731021016e36c814b170e1c245a985a10b3e19dc34683290f661cb4223873f19be08ec02d84770a3e11f2439ca05011603c448a47939102249c0a5803d0db215f42c986f717262352013c5f9029633fc01346478d6e1acc0348ae489fb105437f811b026e052c00084fd125e191c0a580010f26317c47f48658c9e2b0a3c9c6d907b6052c000896b1306226460e46cb94b604b2323c14b0002105437f8137133e052c00084fd125e1b2c4d08d790c8e23fa365ca5501f913f60a5800112d6260c44c86ff082a1c841ca86d90d96267c27e8d430daa23fc4d08615142219cc5ca8945090a210c1e6834b122e238c1c18381179607cc09883c502262d6c13d8bdd109a0bec4c8888c8d97052c00086ff082a1c843c98c330d951e4e0a5800113421e4c406c28101f91e4e0a580010d9723fc102c233040904de2ad8720823721dc08d88b30296000446286d9026e232c318862d116e0f6c0c988c7054e2774516852109821c2446682550cd6289a153c33d0db21e8442b8b5119822b0c11286ca826f21dc08d8137054d064e36c84e703261e4c2be895283271b640a584e70caa03340c942a782960a9a3f8c857198104de4598e0501fa233208dc8770502105409b839f11922244432814b02360f5445c834b07ba0f7c1e685cb0c56000446287f1118222f443986ff03ba22c400d88b517960f1461e8bdd152e2b3200dc629064a1b6432e822f19b2186c53384cf0035077631483df064a2ba44218863127a2b0c679864f03ba015c4068c4090cb052c00088c50fe2233431086d90502230445e8873172a19cc50883cd090a22e445a8843116204c444788650a29210e1928cef0ca2196c574883f10c61a5c49e884291230a044658bc30409223e1e286b3043601a23f8c6d9118222f4439857d0b261bdc5c988b0840b1b643128ce50cae1aac5ab8ac2826f052c00088c50dfe105409b82050e4104de37f84150e421b640a5813702362e5446641378296000446288770daa185414088c1117a21cc1e683d511720d2c1c0838304aa223c4658d77119a119433987f1116a224446380c308be04dc30383c5105a2ba4458489189ce286456b811d0b6e195454b8385179603d2447c3250cae03445958ac290ef052c00088c50aaa2322437c9431771219607580f3109121862cb88598b1e13622d5c6ff07b6383c47880fd0e7a24da102c8b70aaa08144668d771af2232a102c6ff0b5617e410240fd8d7e03f2407c4a319b51fce30f87f18ce612123f4cd6100fd010e02280430c091ec632f85dc89e705d41d680f9006a301a185c14b0001032606484f281330c2c70240858832106c6118329063223ec43d88f3177a0214372833f0e162fcc66740858836106404c80848dc31b0c3d846798dc219e212bc14b04ad006e01f801a8493092452b407f869601fa2d1c3950b451f1625d8a448f671c344de43698d860da23c9c14b15e5020e0a58082827f0e4c09f44a7878a129a3b8c6c91bfd1d9e1a68e0a8ec7187459647458d7e3552397c39118f119e635f86788e4f052c5b5470f829632f22b9c3e91859)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1eac65b8c4f0103315470480cf0e9501e61ee83cd0696052c00088ff00b225ac4c18899082a0c94314851f0c36089448b81dd11c62f2c09883c517ba2234333859500e62ca46208aff055e2d6c19c80ab01520e2403c84b9034a02ec04041dd8c52052c000896b130622640ee8d9f108508160ed80d717f905ae2288514828303cc0d24045879a0f5423e8094807f009c0a58287024e1bfc20a86d9007e152c2738193009a011449a8141120a381431687211366119430a8a391a1e19cc08e859d0b6e121438386551a820e1448e8871019a03d421d87ab026227a404a4141808a26b4143803f0a96064c0228935131e25dc45284e7009a1bfc0a0810f11d2115452180cd0f4624741918131045202520a0c0270a96064c49a898f12ee2294273804d0db2052c09383cd07aa02540a08bb508fa23a4574886310e22b0c37b893d094615f432a838501ea02bc6888e090b3a2b14591414187ba01644c78977114a18a4192851e808b0a1c01f854b09ce01340138193024e1bfc20a8141061a1194102872111e21a74440892712561b640a586570b461794561823b045a215c4318a2d0f5605ac022870911aa19ac6ea845482d70f7c1ee8c5282830a1c01f854b0dfe08140a08307103e11920a0c5a3050e00fc0a082050a961b640a580270dfe1e24385859d1a1e1194702887b11ee192c19188d10e1a01120a0c205004e152c2d1822d047618da07ec4431a8100fe14380270dfe050401f8977131e269c2c48905135a0e4c4d388a7131e25dc36c814b004e049c37f8555018e18b44d9861508be19cc1078485012a24741a58de501fa0f342028b75011609546268a4b13e213ac6e040fd86961514453847d070623a407f81db01ae18443ad813a807f0504143802702d600fc36c898b01fa269416a852081fb0f6c499403f8b4608e411d822d0c8e00fc07e42d5886e10e4493833d0ee103f62d18239047608b43238acd0db22404498898712de227432b80fd05aa2b0c4d4872910ae04041b446478aaa1b641e683db07be0f745e3892b124e2204441890b08fa235432b85e5158627b409a416b828205ac01385a3047608b4323803f1349191e1ea809506960f3407e85ab920626bc1c98b2682d7050414385ab004e168c11d822d0c8e00fa022c22d047608e40ed80d708361f244e089e306b62b0c544893d06861c8a01fc5450db2052c32b86230bca2b0c42b886310ba28b44e687ab0fb2206c38687090e1610640b586770d1a16846298045007e11ea323c22d0476009c2aa863787ba0f7c36c814b0cae03f43118ac310ae218c42e8a2d0f56206c640816b0bca314c4548e0510f5179619484d3127d16ae2aa89011c0a03f44d445a38cae188c5618b9b0f0d162649a8e0f0f8914863e2893282830a1c10289a7135a009c2a2898f12ee229436c814b09ea05040878257184619bc3e387c9145a278c3858ac30dee167c32d87e2828315540138059114e263c4bb88a505020f341ea83df07ba025429082310c9611f447481db01ae05045b0875f12d21f2c58a45218aaa0164453898f165e23a423e801b1239147e4ec828f00ba1e0c4e08c5488fb01a423e44fd81d603cc00b44a796be2ce223ec13108ab164c52184518a260e14075843a8647139c0268593148635041c280eb0876116c67c81310de10c362a58120860f152c2738dda85df15144d242c18ac2138c2924287804e049c37f841502961c840008899130625ac4cf828711fe03f44d0862f058224bc1ed87c51336153c0d789cf16a2033c06d822d0e520b5632b830d1aa60c6402e41af8db2052c3d089c1035d0b0637f8415018e1c82143c14b000208144cf418788ae061a13ec32304a5061e078851a823719cc30e8600821f1b640a58ae910c621c456186f7127a1c2425186370e022c8a042c0390875020622a8486804f1bfc20a811b026e009c62f802709fa105437f811b026e0214040810f11e2241c1ed862b0b961b640c98acd1855043e20a86ff026e0c9437f84150e42043c2be879315aa27943e0410f8dfe13d4087851d159a00f431585cb187a182c6998641188100f60a5803d0db20c94454897b126e099c1ed86e115aa194432d870f0b3e1f24591872b10c6270440286f7025a1622087c14b007a1bfc20a872100fe139c0c98655124e220449b80ef1a8623540a38ae90a6e21c42ce81dd170d01fe19289a900fe24c2040c6ff082a1c8409b8395147a350c23289071152264c4bd894b135202042be85930f822e4c4754081920e25ec4c986d90dfe1054040814b09ea043c12b8c23029219bc3e387c9123e1ee451689c113c609f45c38ac30dee02542cf865b067e27a41d281850fc5043e4c989070dfe105404083cd07aa0f7c1ee809503c209f45b2891f0796060c00d4085823613f4013814b0dfe105409b86d9021e21f414388f107b60cf40c989010a421e843e3885716a2273c56a841b15861f0466082250582061c32786b709d617d447788d1010a115c098843a850f23dc47d887d0bf21bfc20a8721072a28f42328615129619cc480848508be23bc10788f3069609f42c5859118e61bb44ba866509d6345c173420f8ce6121436c83d5067e31c4047874510e2215c3df8ac31ada1f041d283a30cb6159c10782ef0e61043e08d84fd004e1bfc20a8137021e052c01e86d90dfe) (ReplayFast.packedGroup 6 0x21746b6821b041e35bc65a89fe853b1b7436d829c86d70374431885d0f561fb461381dd14450da66b6865110ae218c31f87ab0d56309a183cadb0b0603741834323835a06dc623430d95b6160c06e81df06520c1e57c841f07621f2216acd6d01ba2b6c022858305390af60848a14854f35b410d829d949a35bc65a4267801210341a3833300be135c255848b0579071e2bb81c684bf160c12f406b85e20be43f2872b0e86202c14385a50f2a1e5c3fa88370a4a1a54235869280470bc417c854309ba197442b886310ba217c3fa879d0fda205416282c30d2a1a4c011849f00d61d043e8826717ea288c23585a50252149a143c2c50586008c035426785f211ca12fc6630df9095e717891a8453083c5448a4d0b06197c37e421b8b063602107c6dd1a75077650e8ae283271bb466441899ba201cc26c4033896200ca0b8cd310be105be19f8d2713d105b6394896904560d620a4c36b06da098412f8b4e821f1efc1d14103898627743e3816d0f5e270420d85eb16a223f40eb80cf01b62fe2054c1310129025e52d8b1a810735dc232407f863e08e471a40798dda25d2022c57f09be2d02000c00112c9010e273804d1472343c622811d0ada15d46a08385087633e450d403f934a24cc6f889ae807b1bbc53a401b8b8a1802000c001007e009c09386ff0aaa006c318862d007a172c56c8079012a2f1c04b804509ce064c026892b124e23540218455083206541368dd5061e0904320804b853a1a12022c6310b962b642aa862d0db22b340228adf1a2a30ac2c98847009613ac0b540798c62172c56c85550c5a1b6437f80a900f201fc04182a681532b340c4835306a210f203fcadf187a211c3768170807b00fc0008555003618c43168027024e119403c803c808b235446d88df0f8a239201ec027008a0f5401e4045808a24dc4c9897b0f8a26a2022c6d9186a21c44348a2d139a278c153841b08322b0c4958927110224c40eb87b50a8a1b8a01ec02707b624ac4938881110624dc498861d0ce612144858247008a00f446a40798aaa139c5b78d0e807b035c0ed86730c3a052c2a2803d19de107c3278d070b7a17c201ec3dd07be0ca462787470ed2040a00dc0010aaa00fc0138127082a006c04a8079073e35dc01e4079812e01e431583d50296155436c86ff029201fc43e88ef11a2164c0548acd09ce195422a80cd19862e844f440a98b9618ac2aa8367187a115433284eb1a2e310204bc1db01ae315a03fc3d518462a343e4822513c6219462040798aaa00f2021c33f07aa052c36c87c70f921ee451689c113c60e945c389e9158629fc0da8569019e203a01ec33f07aa052c36c8097030600f4483897b1152308c54687c70f92089c11887b9145a27041d28b8713d206d42b480cf0ed500f619f83d50db231c4054887110d2139c6ab401b8002155401f8415004e049c00d839f1aee052c27a804300f2241c49b803d032601fa03cc6d9172a02a40c988f0808700042aa803f082a009c093801b073e35dc0b7846507420f6c4788883126e01e402180451215006e2aa86ff0696006c31585cb1aee0624566860f06ea043a0c4c4e70d7a1bb40f085b70a91043e2e5862b10dd006e232834b004e155400d8149012e164c0f081dd015222ac48f8131078a214c22a806d03ee13ac0d280f3087d02a636c8b95186a23ec43d88f7120221c44348545139a278c371841b08322b0c0eb87b4812f025c483899312f622a408788ea812f1b645ca8c3511a221c40ed8b6c803705bc232834b0742155401383df07ba025c0c1859303c206240ee80a9120e264c00d891e83bb139c56b8975152d06261e68045078a086a0b7c61d0c52241a054c3dd07be052c339848511de244443f891312320c94054805b0a8a20fc24e4097879a11941b18043120e264c4bd88a911d60c9406b863b012e1f2462789c10259010e1ee814b09ea1b64339816f0f8e1f244f08a2d1382278c21a8c8118d22b0c3e08d6d0cb6158459187e30efa035c1ad86ab0682180c021812d04c505be1ee83df0db2077447d887b11ee23440ed80d7083e0ca462787470ed2040c4808d0f0b3a31a443489e31c4224f42c38d6e8207035c0ed86730a8a1b8c3da8ac310ae218c3088189020605ba0eec67302961b64192863b196e1aa444f8cef11b6196c32880a91ae6218c43887c10ac231a20b8c4eb183502ae08480aa81ef1b0c27840ab93ba1fd42534079864a19743f9826680031bfc20a8721007e009c0938079012a0f540a5833f000222644c1896b015623fc31880f7125e1f144cd854f15e205c448b89a1048e172c62084830c9e13b45158b7e81ef18c40a5800112d6260c37f8393018e11144d0899b0c3a117c10740ab87aa02aa03cc1270296000444c898312d601e431880f703ba24bc3e282051336238c0a48917048e05c44d085cb11a6120a0b8c14b0db230d4219887101b627343db817083bb18c400086d90dfe0e4c06384451342266c30e867308be05245ba891704aa091c3f440f78c62052c000896b1306226437f83cd07b60f7c1ee892f06960e4c063862d070211141c189a10a7e09544cd80ff0c3a19cc22f86e31a7a181c42b847f00b501e60a5800111fe02ac1ed8079125d02ae0a580010db20c9412b8c230c522e5433587c90f9626844f187851586193c07b40a9939a)) (q (ReplayFast.packedGroup 6 0xc7c311823908260a6a0bbc3930e361054093863114d6363c59d88a309fa005c18684eb069e032c37586e90dce103404582bb1516165c0bb430d914613f400b84eb069e032c4ba840d01160ae40bb82c58b2e163c545417789d6146453a817712e20f24015429b847219844438c5510c627343ce841f08320b0c178805c840725a41ad80cf02d903e610186ff01f20254713871b053503e637f8e2701f20aae38d891a81f30e8438d82ab01f226e40948612855722844c5897303be075c1eb84170e8e1e3415e87a7138e1e6c3e5885d053b08f432e86fd0dea0a7425282c5058e082c15542bd96a208ac5a8823718a503e607c89b885372bc448d42038dfe389c0fcc6ff03ba1c6c4b9898b1142246c32e814b067a0c7c520841f0afa1f1c3e487cd13ba27044f1881516a2273c6b686f5045608dc06680cf0dba195439489c9134a20c424d820302121a6434a83d706de17ec33d41dd8dfe008c52c41a3857a273a095c41b01f3277c26140d9847604aa063c2690be900ae0d180a1033d008e0ee800113620774000802b0002077401180f9135612ec49c80dd0a8625fc4cb88ad024e031c4db83dd08961f243ae841b0832321c06c40f983ba000407c802b921203740ee800112fe265c4568023184607e401540f985360774000854f12fe265c4568127072618b407c830c8537077400089390842271c3e580230a0604140ee800112fe265c456829a861b031c6c38b37136a18644db43078cae188c53886a3142d0c16653828d04b60d2216ac65703b103e601188211036273442e80f8850f0cf419f892281571b2405541dd8e3625cc4c588a103ba112c3e441dd9142262c4b98023083610640eb8319050e01744e387ed184e1ab40ee8547160d05be36f816e81b30c6406c836b00b90a9e395880b0b490a6e47e828684af101c1c04203863e197420c87c70f9227744f18885167106064f386f481f3106c20c81d701b3086c1078d6e819303244b8406f92920f3c499406b89be140202fc2030301008e000805f115a265c4bf82a70002017c4d880dd029625fc4578997115a253c07c86d70dda1bbc6f6849901b20d8c03789ab09ba150c191830d00d62d046d7804505ca0be417582f10afa23b44df8369060e2c8c011836b12421d9437a8131078a01cc4da864f05a901be2a3805f000226c44a780d90a9e0d8c07c86ed0dde37b406e897f132e22b41868adb053615f42c2890911da2adc0378257136a24840e8866702620f1403982d583420ecc0ba8b29049620a207cc00100be0f344a789b101ba052c4bf88af132e22b409380f90a3a13742a1832305aa24e41a5830d15b601ac2be857f0b06161417282eb11da0c1c4df802312422f2c42983c50c1201ec5ee8c4b0b6a37b41c184d50da216ea011c2eb0a86137401142d58002017c0a580dd09ba150c1918997115a0f5c19e842102122dc43d087a90afe1fd457d884f027616940ef8aa681f3017c00089ab0a8e000402f89b1079a253c2a780dd12fe22bc4cb88ad09ea049c06c836306960c3456d857d0b0a23b414d8909156e01bc12b89b5124207445e583c510a618240368bdd1a1a03e401b8de11bd90a6e56d8583129e0d2c1b180dd029625fc4cb88ad079a0e4c6c38b03164e0e0c1c089b5136e047412a86170b7e20a400c83b1104a1d7430181250ee90366000805f12fe265c456893907ae0f6414d842080bf1c6c02f86eb01ba262c4b988a1129227a41e883d30535017e38d805f09ba150c0a580dd131625cc450832301b21b7c1e88c6f138e1f2c42e82d481b31c6c1ba814b00be13742a180dd064622844b988a3131614741b183cd12920d2c0358adb05ca161447380d9120601bc48d8bcb10a60f1403d8bdd151616c41ef871881b30d2c093839301b22c0c40b87190186072c4b883b90b620f1424a82b881b30d2c09383931606205c07f80c301b225c41dc88e7078a0c1202fc71b131625cc450805f054f0f441e983da8537271c143c85d07a9017e2a3805e84af0c9420f8a3b03f31f2411889e304360ec2037c65d01ba000449682a703ae077c69a405f8e3602544d28adb0afa1614473825700be0a6c545405f8e362b6c2c288e70b0615f4450897313160c341ba80950696269445180dd06c60f3400083df0e3216bc0fc891b10a601bc09883c51a1a005c00c83b10eba04941f882eb060e07440d28037006a017c4818ab7135a199c4ab85f50d9e348a02fc06f0726298c36984ab00bd07e638d88a112e6262c186837506c60f34000831f0cba0c1c0eb83f105f20bc415389030b560e4c0fc8383135a14c46c342578e362b6c2c288e70b0615fc450897313160c341ba8095079a000431a8bcb16461f943ef825719721d0c18f865d0f4e0c1c3cd843105e20a1a1efc71b15b616144738375012a0d2c45089731146262c1e6848b07be246c4298131078a01f46868683002e17e42d58ab7135a18ac4ab43df8e3622844b9898b061a0dd41b183cd00020c7c32e830703ae0fc417282f10d060a9c2fc85aa854f08bc200879915c501ae56d857f061a0a9a011c65d004635b4035432383760c8a1eec44b0fee0a82153c00107e20a9c4e38c6e87b731bc67089c70afe0a9a1eac20f054f1f2c42e82a6871321746b74125835a04921bac71b12660f641eb8421131625cc45089c70f96) (ReplayFast.packedGroup 6 0x3d4066822504260d843d389d10482257c311811e827f03bc1e5412b806a211407580c3019a08941b087a7138e274442e83cb048e257c32b862315d503e61f283a305e61c22061c0cd044a030c1b087a70e6e03e447a81038256040c46c412b806a089407780eb1176211461882431939040e066822506c2271c42e893d12ba03341128361138e21746b687a70e6e1e84516814b006a22244aa89510aaa1c6c4b18ac30db21f0432e84a30afa243c1218845018203a405f8513117617a461886bd064e0c5c34581e1149a1c241f3893a81f303341128361138e2174123890f0cba2b0c71540c381f200d4112895f020609341278d670c460334061813112760cfc065835c818703d41ca8925067a030a081c95f01f208941c98102823f00d411280eb108a08fc10c8217121e19646ef85e312c2110c56f860d159a139c2a58d410d7a164c38887208207249419e8623018503e611280f90206091c066811f12be188c6c289610cae36ec2098cae820703e40818d87023f15544ae4103921e040c07c8035044a094400880f5019a257c32c873d12c2377c410881b0f562174442835e820703e401a80cd044a03ac422824112be1964081841306c1040e30a8617031e2b7c4b040bd817a02fc0c940f9823e03e401a8225020621142e78243042a085c487865d025603345e786f4825723d406686a70db21b7c1af896312761e8449486bd143e0edc4ee892509ce14341de83cd12b635dc0778ac08207033411280c106c2271c42e810302531b640b4411f81f21b5c35980cd044a2f3c081c6f70afa25742aa86d50bda144a07cc8f5006a08944af824d049e359c10a8219042e03e4098893b067e1b7c67240f9819a03e450f83bd1276195c42840f98c4a1b5c32b8765082621741af881b0d561332065c6570825030e32b8786815b152c6a0408993c22774339861f04ba2802033c33d176d017e13585d880ab0f3420b840e80a3004411081c7077d0136101823718a9012657888fd1372107c21883d903be1e3415e8799053901061a58131078a2f2c0b585970ab9006638a81dd003201040248393024e2cec38d80950dbe0cfc02882bf024e228c4b9898b1142013427e8055135a195c2f287650c461e1c431823b045a27343d58c8b18a60f4447c40558726091c31889d714d6361c19181211a3e29241a780cb002605dc57e826f0d7a163c0458519066601b42f382dc809301040ee8019012a1c6c02882bf082a049c024804d9892239c4b9898b11420a42024c3931b1e1a7468787171606152c51c84e7009a361c38d816b0afa07e40668baf0a2e370425f803100be0664133837d13e20a6419683468083077400c83930e36052c0288415024e0e84375834b080e379440b8381164e2c0c12a80410692030c1008c4912e20ee415a82cb05a61a0c22c81cb06fe16c42448a1f09ae16f42eb80ad027e1d6c4f085ab134a187459940418726101c581834b164e205c38d854b09ce361c2ff80490bae2f2c2cd401980a20afc07c8019012a0a1c38d8933079e1b7c020805503ae077c06d80cf025225cc4c588a1134a130c10687af13ba0e8c4e089e30f8e0d646b688fd0f9d01061e7812b008204244c3896f03b501561e7856b00820424082898712de022200cc01901f21c6c47380d7189224cc4d282ef034500660ee805102620c342aa84fd0aaa14fc1e28023082a049c14d893312e6262c4508109067a0da44d68067003201c408186570c461e1c1eb83d9045a01545fc8c53019e13943d082ab03621d2202ac32900a9019e1e28131023e005c2cb835300cd0da6123863113ae29ac08f430d83ba03e4028830d0e360da21b5c3c500e200ec4fb82b505b10da61e281311266228c4b9898b1142269427e89ad067a042432b8103079a0f5c1ec859900d2005c28a80190afa1bf431188630f0e37143d5822d0d461794629430d882a049c123863113ae29ac38d811f878a04c427e801706a6216403340f983ba014415f871b01f2047c04a429183b6035c18641218cca32b208fc93312e6262c450806f0dbe076c0eb8089019a04a432a84c30afa2b3a07cc12703ba1c6c028811f189224cc4b9898b114203e4473411f8a96047c273854b009a04c40b5859710b2163c1e286cf0646048421e8465048a002c03882908647091c5358441150d047e6c78d870d3a048202fc07107260da438d832300be16bc08f8a83070e09c4232853c86d30d3c5f143498dd60d2c2038817078a2a4a191c07d06662f92186c9e907a607e439989c70b0e16041c442ab942a273a106c08901b60cfc36f814b0f7a1ee44e387c710ae2b1c20c86f506321ed462984e3041a1f9a044c33f0dbe27a40fc87a1138e1ee43e5885d074a106404486f483b70cfc36f841b0f8e1f243dc89c113c60e8c1d289e9158e29fc37a820b0c7202cc2b380db0e4503e606b8205139e0f644e387cb10ba107c49e87b5103235ba03fc0d7139d014638d890301f21c6c62481dd03b601fc473891b05de0c7c20f87c90f9627044f1875f192625cc4c5865d00a20aaa03fc3930e361bfc2a58d8711ce246c03f85e085770d843d389d11b490aae10188be83f329fc4f689e883b703e415586ff1c4e076c0fc42ab8e36239a14dc99d0a9626920bbc6b1154903e615587150cba03e40ee81770e3626b44b9898b1142))) (q (q (ReplayFast.packedGroup 6 0x27bc3b24153819a0cec35d80bf06be005c2b6834d043e025449986df02a626742ac81f9053e15f44818513092e361c22d84bf135a12bc6dd82e10f49054e1af856d012a1b7c05f8017069a24cc19d80cd0296161c0a986d50c2a0a7c4818d8709ae26b450b85bf0eca13dc689429f8dbe273c67289c7135a1f2c23283b919a605a20a9c4f506be15b404a86df017e005c1a68933043a0cec35c80cd0a7e154c0a989a5053e240c18a89ad0d9a303a14fc29f086e18c44d684491081161e1af856d012a03340fc435f86761ae406680f101da00dc4ce88e70b0a0d7c4d685f50c9e27bc37e435f8676112439c835f0466240c32b86230b0e14fc2a98cdd198a26922c3c4d71b8618622c0c53f0aa62e944d2415b82b237d40ad4343800226c41408018868310144a5401d845e26e458d89fb042a0d8414782f5035a0d041a18093003a2f122bbc3d303aa106a2bac8a112e6262c6298bbc842b0c7410a456d86a2276a18cc9cd083e08bc18c456b822e022a2b2c93300de2ec22aec22f063a31843aa43cb87960f641eb83bd10c635b449e889704a61b2c59143bd8f5628840968b0a873f1bd436f80950dfa159436b86a71ada267445089731316232400c8281064a0e7c20383bd1236010447388bf0c76296c040404180d201021dec973131608bc4fd8e350f4e1f8c3cd84a5058d0ac62a58d8f0d3a28e20aac011056204c41de4005800a05521a3c005068d0dbe002836e818f00140634329800a0ca2095c005025506c600281b08a93001441d4085800a0212020c005008105ae002816a80d300140344295800a0a5229ec00514dd14c60028a6c8173001405c4527800a33e2290c0051a2d147e002896c8a1b00143cf443b800a10ea220c005088110fe002843e82fb00140be432f800a0cba1fdc00507f514060028a308817001420543ff800a0ffa278c005145d13be002885a89cb00144fe4493800a27ca045c0050115124620684390be5121e08b855902b10f7e2a584e48017008c42683df000a008c4268127087e121c21d84910926145c00580f50b26005a272c74d0a710e262c280e107120d7c3d489c713d6217454743898d4e1ab45a1431594160c520dac31d03690d1e2fc838884bf097c1a342d58bf20b5201fc5f9007d03de07b8346835f06bc1a344e39baa0d1a04cc099068d1366593834689af36141a344d59bd20d1a266ccb1068d12ee56f8346849317e412444b98bf22da2258c5f916c912ae6998346894f25041a3449f944e0d1a24ec999068d126e4a3834683b317e40ec44998cfe0d1a1b3c367068d125e39e8346890b17e45ad447f9c0a0d1a23ecb8b068d11ee608834688e730f41a3446b950a0d1a232cd77068d1166620834688ab302c1a3445195a20d1a13bc277068d09b6136834684eb09d41a3444d8cfa0d1a222c5d3068d09c61388346887318ac1a344378c5e0d1a21ac5f9109509ee2fc827a84ff17e413f44338c1a0d1a20ec60f068d105e3058346882717e4343440f8ba20d1a206c5cb068d10162fc846487bf155400b406b8afe01aa007c4d30d2d003602c87e0800b0f7c445800f000a003438f801687bf003c002800d000220a438d801687bb152c51c43db80362efa059c7b9145a1eac4f480b306b10f562c185c087971c3c61188630f920f2649e8d6d112e27040968b22868f26bc38f871b068d0efe5ac841306bd0ee61e78c22871b1b941554155871a10bc187879f022e055459f83868767024c23d43b18472188c0a843898736386c54883f3069628cc1e08b5b022607c4573437f9b22273a1bec2451849011636e804486eb0d4413582571c361c821b7c0b902560abc0c882de86d30cfc1d340c789d214440634347936e00044b04345874a283437a414180e20502194c3c502560682191c2691951031e35b84eb018e10fa18cc78b139a1064144828f035a0bd409c42178cae3192010c65d12c61b6437a88630f161eac117831d14ce0afc444895106b20d845a8834106860084392877b0c5229f410b867318cd033e067841c84bf172c584423d847a097c1078b22861b13b429a8ad70b5a1c82179c14b067e1b9450142d389de045429c42cb9b2a365a15ec4e509c633c422687b0816703e40128ab9074a1c2431e820b0166307a155c0f9004a0f8c558834515721c24058820918410a7612983d9027d094e6b6893d112e29346b78252802b0cf436f8aef0eca215c43187b9139a0ddc66781770835004e084856a8017125c00a800b002610ec21f85128523009462941518f0e27543558150850f154c72086bb163d099e33a825b0c0d094602b832705190936349867302d108861ca8119102d08663338665185d085e4878c9d042b08bc144420d88be1fea101c0430b65080607984570a3507763108a80807b1bb401e41db864e0c5c52641cb9396278c5ff41c7835a04e20dac22f067a09746fd41b1826201cc036807113e621d443c819997ba26020c9c3e7074a06d4385417786520c645de401b8cda006a09fc93d0832106c0ea8d6e82570f1405c82af1c39047e3188bba8207243c64e8c58819700044d18023119d030e065895f018623d4066822506c21e9c39b81028197030c47a8625019a089406583608187030c095823f121e09044af80cd044a0d843d389d10c5e335a061c12b002200d4061823f027e) (ReplayFast.packedGroup 6 0x197400c803512660e54093814b131625cc45089a5159a150426e80c90dea215c431885d0fea27844e687ab0f161fb400e861d08be0a8400d852b01fe06e440b8949067e280c2e3875700d61284153401d89aa240c0b4831d0c520072064cacd134a1b7c4a4834b102e095c07f825502fa103421c845504ee09d42ff82b9019105f630e845f1b7904be097891a803300d448d865d003205f41d889ac82fb1974464817d0c62240c117831d18621e0c4e089e3110a27ea0bec65d1266232436a862d130a0e3c481831f00461c841178c3116560e7a00cc6cd123600644d6812f8c4603ee11c865d02a1006648d8035119224cc00c840d0cba03ec28e8acd09aa105c20e89030cd6095418e86291826085207dc6d1081a19744d2829b0a960374011895d02d21c7456184a710c614cc3d58a9112922e24112822f08f6240c1388af6803314fc48d80350cba2324499814b12e6228430e86d100320894117890302fa2b0c3398d5103b2215c42e830f053627843f6837101ba27d464f40198da2187429f865d1192006414d80dd00460e24428895d02d2239c4a48d5103860c7448140198c3a23240a589731142117c0ec89b102d2006409780fa83b3117c30e865d0db22b0c3398d5110ae339c189832113c214b426783da81f710541a18ac70e42240c1ac894902f60cec12a825680ab03842c28b70806b0cf448d865d006a232402a89ad047227e43d389c713a2217456189b101f600640dac71d12b903ee32e80fa80ab232432e833d00aa0d643d389c70e6e2174561817d1a5a240a0bec34302db21544ae40559192197419e814b044a08bc48183430c6225741cc88551586215c43189dd0f560d6c61380d7133a239c6c78a6b134a2fdc68f4035824e246c32e8035131625cc4508055120608bc5ce831d0f4e271c3cd87cb10ba0b0c1638ac305e205a41ec83cb16e62c6a07dc62515d5015648d865d006a0cf41b1898b12e6228407d831f07b20f5c02a89ad047227e412c87a7138e125c3cd87cb10ba2674163841f012208a202ac31f073a049c32e898b114218c46c38a3d0a7e267402a835907121e9c4e3879b0f962e8c1634055873a361c3188a3d133a38cc29f84150e4201bc375822500aa02bc270844309222cd412485cf088101561158237063e19744c5897311421ca45e2823d09a6218c42f89cd102a107c02a86990e261874206841681f70e7448d865d006a0cf40a5898b1142257407d89ad10aa18c426286ff0db22b0c1f583e9134a215c431885d145a1eac0a9867318d2167c1ac835b046e08ac51e899d09ba03543f38b55178a160c19084d10df1054e1ce84970287119471984a681f708e44ae80fb1b5a215207dc95d092e267438e89b101831b646744035818213040a5833d06da246c07d89c70f9626e44ae891b01820cf40a5836d098203ec4e3885d006903ee0a58973114227e41ac89fb06b626b411b822b120602c4001816d0efe03ec4ae88550db219745618857145a1c2461a867704c903ee318898b12e60d0c464839d147a26e44ce87c913c608f2060c9dd0f8e246c06089b912b9030648d87af13c600d632e8ac310a900be473849303ea0fdc1fa83c3026201b407d803503361c141d68017180e12d40178e38806b03ec2be88e702620fe44d886d9092602341f98933079a0f0c54d84fd119226745cb814307560ebc01a83350c9e12cc5d986690de615bc42b8a2d186a103435e4035867a033436c86c312e62284112803506ba005c3d087a9138e02ec06089dd145a27ac42e836d16722e1c38486f3037226942ce8cf30a6e14fc6424143980e30ec01a817c81f7239c249806d026207d41e181a506522a6c27e84f281d30cbc28682cd02e60ca2054c5850df9016e23280a91206054c066814b114225cc30f80fb133a03c407480170b9e076449981b51236132406384050d7a2c7c36b869b134a26c43908347012a0cfc02d825517ce0e0415283cd089e30d202dc67308be1d1430383cd07ca381c02d814316090766232861f067a0a7c12e89cf012a1e843d389c713ba1cdc42e8bb1042a0f3448d8bdf0dae35640f040fb8152240c232861f02a603340a5840501f6239c2c281d912660cf412e89cf176e0dfc71087390d4611a4412860483b3087c20a80010e42076404a8929090a095a10fc95d02d21c7436c8a651c1a269207dc4051206187c066814b153603ec49981b5123604c404a86df03b21bfc00086730e42299455989a508be087c32788510dea354442b82831a71087e29e83350a1a045e08b82ca83b31b7c19f814b12e6262c4d881690e0626944f481f909ba1e844e3857f0b0605bc3dc87f50f9617141508ccf054d06d630f865d063a3544265816881f7187c19e829f012a04c40da891a8153087c4ce80a91536239c2c28d8709ae26b432b86fd10ba206c0ec40a9933a0334008800901f6361c4d684d70b7e195c30b86d50d3a29c430c89a51042206c4e887ab10ba02a408c8933067a372448d8131138a0252054c14b14f214e449984db067a1abc6e486df0152246a10fc15318fe03bc47380e901e2005c26b80cd114225cc4c5821f0d4e1b5c36c86df02d202541ba893304b20d6c48d89c717be1f2c42e83cd112e04fa10fc0e901e2005c0668dbb0472246c1358933067a087a135c26b14f237340a2805e843f)) (q (ReplayFast.packedGroup 6 0x7fc0de8169076a356c56189ad19f610d424d4087802a257400c83c1066207ac14a81fb084e05a415786d9076a021c4e3885d0eca2b0c4d6864f048e0b6a043c019055e00544ae83c1067a0144473833117f6273c1ac899d019a089461284b700ea001c0bf8ae10af2146200ec01512ba00641e0805111ce0cc44b988a1073210bc0b483cd07e6124c36c8933011a019c4ce806f019a035c4648559003901be36c814b139e17ac3d089c7145a21743858709127a1bd40dc8cf280a3006400a895d0662060c1e38051129201bc1cc802f085d01be00c8131078e02e4095817503220df400b405180a2232400c801512ba0cc419f806f0f7a1ee44e38857184e27a456389c5133a033411280af0cae02a44d6406f803200544ae833100de021c057c427004d021e19f8051119225cc4508087138a215c43189dd13c228b43d58c27019e27a4563899d01b6089405489ad045a000c3bf822d044a0cfc0a58019002a25741988281057e25cc450816918fa0e3413189331b421332054c051003200544ae83c706620e64318842f14d60a8c0fa8064810f006400a895d078e0cc40548019002a25741e383310c9e1b4c02880b903ea10ac04386571359021e12382db0602021a037c33f0dbe01444648019002a25741e381830662262c4b980cd13d207e44e3885d138a193c25186d300de03f40cb82e305be08fc12382a5002e26b41d18369015e194c0d985670ed903f600c801512ba0f1c19880a9873210ba037c4a30c9e0cfc36f8019078e060c4c58973079a0e8c1d282a50c72159c16f87e3016e01b428183fb1265014600c801512ba0f1c0c1833115660e5c1e6802f12921b7c19f8027019a2a6c4f4823f0f42271c3dc885d07462fc44e24027867e1b7c1e68019078e0afc4b988a1004e01b41ff83fb136224cc028857d033e05840e28345074a022c32787bd0606271c55082da80a30cfc36f814b14fe07e41bc885713ba1ee451682aa804f0cfc36f81a5033615f40b08beb14fd005600c84150686232400a87210dd6009c02880ef078a015c122806100e20dac5a58c250666022a02bc019078a04c42b6801702ea2184015c02b09ca067a028c8e7004e10541a188c90e4200544c5897311420e7424b8a3d0ab2185431889ad0cae16fc0a88225047608b40378051066e24cc02b885710c627844e687ab06ee26ec18883d90269015e19e898b12e622846b6893d112e015c4e4826101a60d6c4e387cb053901461a188c9002a009c1ce8a3d0c2a18c44d68657092e16fc0a8822500de08b411d855911ce0064199806300a20a6412a805680df156435d856d06be371202bc5bf0cae262c4b988a11ada24f444b86f50dfa2724353857d01a60d6c3d087a713c2274427c821701fa2692028c34311920e740318027082a1c8451e86150c6226b432b8151044a0064199829904aa01f424b840511ce0054375898b12e6228442b886313c20ddc27c83cd134a131c68782b109f610d413f805115c9009e20a834311921c8400a899d073a042c01388e701c21614054886310ba1eac3f6881b17f60d6c2c089330676361c12b827105aa26b2013c3431192005400c8131078a2a6c01389a5112a005c1228056804f042c20a834311921c841ce801500de26b40138d8680df26742a084dd021610541a188c90e4200544c588a1060e188c22480e301aa05445fa822500de21743f6881b09fe0f5410b4027933a150400c813115360f141ce814b048e01bc013885701fe053c0a687f508c62e6422f847a821710541a188c90e420e744ce80150032193c32b89ad048e13146c38195023e269429f805511ce0f1454d8027029e0534231850a80ab137407080550d4e3832037c99d0dd6006437e80a90afa239c09883c515362e142058d0d002e015e030807108c630942a4402780320f1409881ef0816166400b81e500e2309200ac02700de24cc4a4833f02960d0c464839d00ae1b7c00c898b12e6228400a89ad098a361c31889a50a7e15644ce8bb709ba0434327865b0936047c2f8845f088616f440184e117ea200408587bf19b5043636f8aef068a06040d48176802b195c00a4027821a00641a188c9004e26c41ce89490dbe27a43d489c713d6217437a87650c9e26b40358d87023e269429f85590886297c4ce410d8686232404c802713620d8c4a4833f02960e7436f898b1142043430a86310d3a26b438187651b7616fc4d2885710ba0094116845f13c2280c40d801b0579043619f814b0dbe23244c58973114228f436a899d0a7e154c4d2845f09ba043442b88630f721fd450189cd1732171c6678756821b137407180d5067e052c36f8d6d041e086c5aa872b1392200440187270eb2082c3df83a90219032657e82dc81070d3c3b0405792921b7c00c8247135a089456389c710ba1d9201ac2b50cca0b8200ec1fb1a8d006600c803512660e5448d814b12e6228409789ad003a1bfc02b853f1c66154c2ac84a703b2269202bc65d0daa361c232861512060c746a8401d806a24cc00c812f135a26c403589a5123619741ca81271316228400e899d0e3a28f44ae86150c6210e418f890308be08bc0bd825504b6020c3d389c70e6e1f2c42e828f18462c6c4e2805707e207540e34083845e27ec563833b04ae2522035c3950aa6020c381401d89ea26c409789ad1236) (ReplayFast.packedGroup 6 0x1743a78081138e217437e86f70cb633d2001c015120600644c58973114226740018949000a26c4017895d0046070446480510796239c09883c51536014c3e487831846107c47e83cd07b2074409c8bbd0b322d9c0468017135a01c41258b4b034a00d404584ef15160abc5d98b2880a727044f1846f16a2083c10d8d6d091d0146017895d0296267401188c9002a070400289b100062524481898b12e6228449983950442205c4d280ff00a21ffc431820f043635b4591872b10160154029841f0f922704237806b8e9638240718c4280ab25cc4c5899d005e25740288863041e086c6b68b23000a26c400189490696101c01188c9072a0e0412a80150382240c4508c230f921f2c4e0878508de3824338405389ba06b42d285410a51014600289b1000625241a58407133a00bc4ae802311920e541c082550442269400a81c1120625cc45089cd0f561e2c611841f08de06b431482510a820a2402a8e09080500be002837280530f040f380b90a1a3842002c0031292267400c830b12ba0f04002802900d6239c017805100a60dbc217405385920cba028c00312922674185895d00d60064473813100520f0400a80530a1a0cbc2168173059a066c54d88c900a211646c1405180d6239c00c8003129204c44ce830b12ba10b41e0832f059a14340b9819b1536232406681a7061e00bc36c80151206262c4b988a10c3e121470d8933067a15cc12e8bab0462089c028406b82962674185895d0db2000c4a48015120616145db80e100ce1aac356806b0f8100a60a5899d0616257436c800312920054481864f0052239c2c28bb701c2019c52e86ab0d5a01ae710893310c621744128e1b0f561fb412a83610a0a08941198443135a124430f894c80532674185895d0006252400c8029059e0cba014c003129201ac00c856d00e22674185895d0306001401783c1002a10bc2988ab3055e00a4464406b800625244ce830b12ba060c00c8005005e0f0400a8bc917ba2ecc54580e90cce10bc5598d83119100be00c8425005d0016001894900322674185895d07821b644c2806711ce04c43678423085610a4002806b0ada005c5ee817517662604039832880d7000c4a48019078201ac03882d9056a0abc03a84b3176619a45ee8a5309dd01d600c807107820694194802d02e605e40458be1151501ae00c8003129204c416882d7076a05d40bc801717662632002c99d06162574214842b08461b3c36c898500ce239c1cd88c90006252400c83c1002a014c0028019026200542b68017049e2f245ee81751a1a2a2c35880730bde12b40d0405380320f041718aff00e215b403a405180a2014c146878101121b0407f859d039d014618581e3169e02243ad8b0c80530b64002c24b1b05000e01488c9133a000c4d8830b12ba1b7c00a890300320afc4b988a107360cfc6728bb7135a239c66a81f1028601443148cd310c601bc49987ab0f160f344f480cd000901464b9898b133a000c107801512061b7c6598d6d114226c40a5833f164602a43d087b9145a064c0ed8c7d13fe1e9c40a8ce5135a00a4464830b12ba0e6c0a1862909a62a72014c99d000626c418586df002a240c4c589731142151c02c862902960cfc5db8ce101ba112c5b08c6f0b0615fc3ae878310d2320c3d089c7027a31f43dc885d01fe078c4e2832704a202dc0148255079a24cc4c28386805318a463787a113ba052c1f087a70e6e1ea457d87b901ba0cfc618823100b2151c09e8ca7051a04043b583648007005402881c1010e1b7c19f8015120626745db88a100a2000c014865b0436160c520885710c61ee44e68ccf191212f43148b3c8007267419f86df010e23240288015120633944d6814b00320afc4b988a1090215fc10784df03f2283c42b886301c603543dc87f5139a1eac1dc8c89158e24cc1138003183e17241d3806b0ad20a844d24029933a0cfc36f8bb7010e23240288015120633944d6814b0dfe262c4b988a1014224cc0358629134a13740148d6d0ca2215c11a8a7c80530cfc36f8b230fca1f7c3be880901521e843d389c70f721fd439b87cb199e322420f874f0b4a024c150802881532b1c2378e0881430cfc0a583b9079e291c19f86df07720f3c3e387b9016e2bba043c99d004606d203ac019026201c403680170926066200ec333065a022a00ac015003a014637f8168803b26c402888e7003a252436f801905020afc4b988a1067e2edc4ce807510ae218c03789e10f560f8c1f289e9158e24cc06b80df01a6232404389ad045a2ddc6d08496810f00544ae838b050901d602888e7003a252400c801512ba0cc453f89c5127a225c6b68d5b0c9e26b4123825f010e0f8c1f383e5126627fc1c5808d023e18c467d807502420322043c33f0dbe30fc43887ab0f7e27a40c283a480df0cfc0a586df10ae02cc431401d802a2574028801d00de0fcc1a5838b010e028427881fe814306fc5c74087802a257402888e703f6028446480d7002a257400c83c107160cc41f9834b09b2074470d81690952095407f808710ae218c4f0873b1b4204ec4d6853f1b0d021e00c8d5b158626b43278bc080df007402888e7002a24cc04388c901ae273c4e3885d015202344e789c710ba1e845168973114205a449e88971ada01bc36c87ea815300544ae839900320f0402883310926)))) (q (q (q (ReplayFast.packedGroup 6 0xfa45df400587c603da001c005002a240c00689ad000605a2006c6570c4a08cc0a840038dfe005c002895d0032003c4a483c10296000c00a8903131625cc450840d004a239c01787f70eba1e0c3eb883710d210e401388c901ae00fc01d802908e6063c4c289cf138e21746b6800d158500a605e80288077000c002895d0872009c464840d0db2005448188a10caa26941778acd0c5200ec02c813d082e042433583ec807f239c001895d004e232406b86ff0afa166c3e0847310c6063c3d589cf130900960018017001e2524002895d003210e401282c510c200a62908120804b000c00c813109fa0f040d88b7b034a015c1258028802f00140b48017119200144ae800f1292009400a89030c3e052c37f86d90ce600fc4d680430c0e20b4412882b0f16278c3ed87fd1ada1bdc37a857d0019010e00184f508ba117c4d2829b0405005e002895d002a240c38e89b1002e26b401fc2331b59005e002895d00061c744d886730db20e6c0078949004a0054481861f00320f040a580170afa1f0442b89e1145a31a42ce860708ba343c22f89a4804b0054481825504ba386c49940178006156400c8a0903c2061c00b856d0486055402d8a60801f052c002895d002a240c4c5897311421b7c19f8ce5135a00943d087a90f4e271c3dc8a2d0fb61cdc40a885d1ada1bdc37a865b0c5200ec38e89b10ce631f463481930ac2076c00789fe801b257401d8405002a240c314865b0296262c4b988a1024e01640068231044e010c2a2845f19e200fc295868f09a60c12021c00309ea269414d84e70caa010c6a5400d802a240c02c895d007618a400184f5001a30c4499868f007e269414d80438e3a010a01fc545180100ee00a89030c52193c001840d08b210e4112846b004e110c464805918620a2c347825508ee117420e4025802a240c563822500061b7c19f8ce5135a009420689e9019a00144ae80190872048401388c901ae239c1628655159a1c742394027873628f2012c01512062b1c11389e9004a052c002895d131625cc450861f004e00bc069883710d21c744d8867318fa30fc1f38bc5064e003a013c8e7002a240c30f89e9019a0cfc0a5800512ba000c00c803b05ca0c5c12d80b9004e143401f878103ba0a34464804f0ab20e6c176403f8dbe1ee451680f906e500ee4f4801512061b7c19f8ac7044e0094002895d00320afc4b988a1007602d401f871d13620f9c61a806f10e235b43df8c1f157100fe4f48003002a240c36f833f158e089c0128973114213d401d80b501ca016426d861f000a01745e28985064e09746f8828d053634143c1403b93d2000c00a89030dbe0cfc5638227029600144ae898b12e6228402a805d07360e3c4648291007e134c2a584e70076330202ec0151206001402e893319a605b202ec9e9019a000c00a8903158e239c002895d0032262c4b988a10e3a26c402e88c903e2121c286802680bb19cc30f8227004a052c0678291064e134c6a886970cb619443b989c880ab27a4066801512061b7c19f8ac711ce089c012814b000a257400c82bf12e622840d3850d004e2acc46480cf0e3a26c433983e70cf21c2460f810f10e1009e00c82bf000a257466a88e7002a240c013842f02d2334c4c2403b864e187c42b886310be280c3c588150111001600184f5002a240c4c589731142070400289330076252436f80550306052c19f8ce5135a01741e883d300e6107c03a8783106e021c42b88630f5627a45638025044e15d465b809b1192039431482510ab20e5405a869708ca17f45014087802a240c01d894900aa01d441b87830fee0704039841f114225cc4c5805d07a60f4436f833f19ca26b40a58183000613d400c82bf1ada1bdc37a857d0c9e196c3f185670ac6158431480870f421ee4501836904220aa43c787910ea201dc04d808984a217f434b40878006052c27a8015120625cc45089e9158e03340128225044e195422c8575134a117c65b8b170a5d01d601d8949002a0704039841f03a222844b9898b12060014499805500ba0f4c1e880030dbe0cfc67289ad0296060c27a89c113c627a45638d6d0dee1bd40668025044a089c327865b0aea1f8c0468cb70ac623243a985bd0bea115c0238559072a057a039c03b129222844b9898b002a240c02a805d07a21b7c19f8ce5135a052c0c1800309ea006415f87c70f921ee43fa89c113c627a45638d6d0dee1bd40668025044a089c2be864f0cb6195422c87e3134a159c2b1856108be0da429780b1183d017619f86df0eed015601d8949002a240c4c589731142239c028c02f0f9232242bb83bd10c6094a01dc005126600540e080031206262c4b988a1074200044d8814b0076239c01787c9104a1e0c611841f0c7609f40d688c907e215641ca822105ea0be451e89a501a218544d68d4908c900ee20386eb0006006402085590a961b441a4402f93c60f22002c0150382000c4818019131625cc45083cb11ce00143e387c90f9627744e08785139e2d4441180cd044a26b400089b10c5200bc375805700e2115c248803b04ba201a017c363002a240c4a4856515de193c22c4005931625cc450801512060f2c47381c1000600641dc8c23083e23f456a8949079a0f640e889b102620f142cc8017028201c42be82c50c6a001409c8bd5135a092c01a4005996e) (ReplayFast.packedGroup 6 0x19d435386dd197630a44fd81ad012d00c603480750a3600c453080470b6a029c001403f9272052c4bf88ad001a26d403b85851346015c0b483250c5200fc0f887c9104a1e0c41b827d1846107c31d81ad119e048c1ca809080ef18a449c800d136a052c4bf88ad041201dc20a8325007e07c43e488250f0620dc13e8c23083e18ec0d688cf02460e5409b809185ea0be4232828d0d2e11b430340778ca2196c32e893903c225fc45689630422025419f86df14fe215c43180e10f721eac3b78b890462089c0b28369074a062c0c682f1035a02441f780770f85082649c81e112fe22b437e886310be27343d5881501c208244b181f90eaa084404a4209864a308c20f812d0d260be40be40e190c6273442b89e1127200344da814b12fe22b407080d71346233c2ac839508ca0d044d5845f01be05a4192827d1846107c01f81ad02450786017820902d20784140897f115a00fc0f88199012a1f2437685cd0696308c31d86bd079a233c2878645076e0e540a78485070108260c1828112fe22b40b480cb007e07c41ca8143012a1f241a58c23079a0e0c1c08113090a2b9a0f0c169050225fc456803f00ae02540f081f10f92308c31d83cd119e0e54258846483e327040f841ef849a1a4c17482eb098105ee5638231044e322464581ee825f08240c2404d82f60134097406b88de083c10d8d6d00d604ea08bc03b00ae045c25342a3862e05b214fc05d11b2000401d88ec8487088c121429d819a03cc0758ba9105106c606680d70362146a08fc11f04bd099e2ea82670c990a6e005884883130c0c17e8248805715f42c288d90056062210bc2690be1078e10b81e285330eec0f141898312078a00cc01903c500d601a81e2821f043c0f140418082078a00ec01d03c5031e06381e2852b11f40f141418282078a10cc21903c5040e15f810280bf017c0f1425384a6078a148c36b03c5048609081e2851f120c0f141318262078a134c26903c50a2e5f681e2851318240f142858992078a13fc52103c509ee43381e284ef26040f1427594a2078a138cb8d03c501b603681e284df0ab40f1426b856a078a133c2b303c5099633281e280e301c40f1426385c2078a12fc2dd03c5092e12581e284b30f140f142578f4227740d942538baa2f6a128c6d900cd093e2a684e71a8228241c2843a849b0bdc17c84c084930b640f14245848a078a123c3cf1545091603a801884870c8c0f141f193c607c211fc659182908f62b08154846f21740c8420b84160aa211ac9b50002257a114c65d19c5088e12181e284430c74694421f848e078a10bc4e904320b9a04dc09b0765085600288568427190420b41e9887207a2108c3c103c5080e339809c817b0be4676406f817a01ba0ffc6230cb208e42f141fd8dca00120c0c7ab139a060418888fd07b204d20fdc5cf06a21af20fbca250a6d04060808ac683eb1b6c36e813a813b1a4c04e869082eb0fb4349869105d6027604e817483e70d3450d41f1912e24f40968d6d027507be65b817283db103c71b41eb8c3e20ca0f4c40d082e11cc255864108b1079e12e81b2829f10e423541078db619b453e40e58a8a117c160852b01ca053c0838d8883c700ec02e81e283cb189c6b541e39242000448741db9b3a356a0ecc3850d3e14520e6c5d504461af20e3c40f0c9903260a78d88815f07640e38119072202bc0ed8a7315ea09bc13880c9011607342028abc8193018c064815c83b7071c05781d902320e446ca863301920dec50941d9838e154c08c83911622126435d8405163d073e30b85bf0cae1b7c59841c7807601744ad8001135502e606480b901150716275843e8387382409741c1881a17c20dfc735104506f603a89a2836b10e420684328367052c5ae41b180ea23b20d4c0ed01ce20a20d3c34d069e20a20b3c67313c234f404783fd0c0d01be037808a82cb05940b3818483431034002419b94b200044ac411780b62b32015c6ef02f200aa03dc07b022d066604480b31bd9014606b855c807f00fc0284053807e014a086c03f0219065e01f831882ef00fc0bb4193807e076a0c8c03f04a504fe01f813e809300fc0244185807e272207ec03f01f9060601f837682ff00fc2184139807e04e209ac03f026905f601f8b0a82f700fc5de4175807e0caa0b9c03f18a505be01f8cf082db00fc0f14161807e29320aac03f0fc5053e01f87de829b00fc3f24149807e1d3a03bc03f00ed04ee01f8b22825f00fc396412b807e1ed2091c03f07e1047e109827a823709c424f40f5830603d2087cbdb05660bec170806d0671042e2738d0082031b0c1c6400f8d86003a00fc6c5003d03f6363814881f3187412640f78dca03e2074c14b02dd0396362812281bf187c13340d58c520942068c6bf0235000e2dd8002819307f400140bd83d2000a05cc1ed000502de2d38002816b163400140b38b16000a057c551000502a62dc8002814316a400140938b6e000a044c5910005021e2ca800280eb164c001407383e6000a037c1f7000501a62ab800280bb1c7c001405b8a9e000a02bc5550005015631886d50087156c001403f80061c6c38f89970002255201dc71b000500be00689b48053033406b86550b1e23b2013c33b067e1af43778094804b139c05f8dc0803304c4034816a802f1d5447a4015886e105a007c7090e0e)) (q (ReplayFast.packedGroup 6 0x52c0f3852303d5008e000814b12b6139c687853708ba04640f58924803f003447a401381de0a7a005c013003e002c31189b4803f1874009400b8016268c011801f02a6233a005c0230026002c19e897f115a188c30e89b5092e233c0148225043e0d644e3803513a500a60098623136a1854011861d081a2b6401f8829038a002c22c849100520994321864112ea105c1a9818f129e0e645788962805300fc01180130c3a125c4678623136a18542068ad9001625fc456847314ea2b340c780290a960e644e78963138e01040cc802f053d00fe0098623136a1854011861d081a2b6424b8195048209b4271864105fe012a017c1c502d5008e00986291211004e01189a300160cf44bf88ad00ae05a4009829f005e233c02089c7139e0d64069803f0f92278c0f88d6d127a225c484813b18be03644da403f915a25fc0058041138e00bc46788fd007e218c0c089b518be2424192812d02fa107a020c7cb10ba00fe47e889703220f6409f402f80fe08144e383d907ae1f2c11b401382d2008c4d1805700160cf44bf88ad030601d4009894f007e0c7c07d802f136a089411782011212361c1ce88cf006a271c4e780cd03621454530865514ea07144d58acd056e12ec084854504aa083201ac31f0f96217402440138046268c03a818302d2015c005897f115a1b7c1e780410026145406680ef03f2273c2f588cf0f42271c08287b90f9621745548419138a159c09540138046268c36f816900160cf44bf88ad09ce07144d58207002600d44e087bb139e0d643508aa880270f3c19e8b3900261eb43d789dd01b6077c0eb89c10f8e23f40b9404180160f3c36f80750306015c19e88ad070a080427389b51356195c3b2810d1386215a01fc07502620964122816b038a03cc03881410a3601bc01c8188804705a401188cf001625fc45680410f9200d447e803f03aa0f64606404180160cf44bf88ad1382278c02989cf06b211bc10d820f1ada24240718185073a08b402a89b4806b0a7c467800b0f921ebc020803507b206ac261404180e61054021800b083e106c192831f079a091c484894f073a04c412c81a90512057c04380b500c209dc414403580161f2447e8837119e0a7c0398415115a05dc25e84190d320f3412386570cba253c4da813104b206a41448087016a09dc6f6827f105201c401a403f97f627b40c84023804605a200fc02313a5006603a829e8017006448489390726002c4678043015e01544da8099003e03340208de5129e1b7c6dd814b115a08ec1168357007d010605c815f02b2018c2b5403f88be16fc30b8657138a1b7c0e78857088e2784501801b02dd007e49c801912120e4c02186d50032242449c839300aa26d432b8031015e017430a843701f616fc0748a71129e268c6f2827501720444414806101e201da005c019121224e41c9812700ba258c065805708fe1b546c384050c2a2cdc4da80fb0b7e002c018801f01d215144a789ab0562343c273811d01260e140ec81310535002e093805d12c6032c02b8019121224e41c986d50c2a361c4da8b3702a2089423f85bf01f6033406b81b11b8a0a7c22186bb09ce13ac0e78b3b1496253c0058293052e0a4200fc5bf00ae1b5430a814b12fe00c400f86a70db60d6c3d087a7138e1fd44e8885d0bba1bf422184470afa039405689aa803f16fc02b86d50c2a1bd442b885d003e206c4d585dd1a1e110c04980ac80631ab43528abf06b5006649c897f115a00fc0b48031119e008c1928019045e197401786a70dea218c4e687ab0f3a26e458d8cb70802075c178804c805f19741ac82290f4e271c36e86db0f36217416386fd094a055200cc02f0046268c14f814b12fe22b4027801900820a7403480810caa1f1c3e4825913561fd44f1894f1ada2b1c4e282250462089c327865b08b205bc0724041853e00644bf80231346013c19287a7138e010439b885d0d6a1acc36b8d6d0dea196c02b8d1900b218a40aa816b0a260894146855f14ea095412940818046268c027841505020a7402b8201146e145428d8a4f14c213ac0e28a7504d209fc087828a80d3008c4d1829d009e0c944bf88ad012d010600c88ad12fe008c4d183250f421e9c4e387b90e6e1f2c42e8cb71846107c6b683cd035a015c020894f0dbe2714644865b02fe05843c6856706d2082c68c40198046268c0278069138e1f2c42e8c2314fe0f344a78057003101a601189a300d2196c027832512fe22b4040829d03ea1bdc43189cd012f05ec20f894f03a20a22034c04f0046268c192897f115a1bf4520886303a227343d5817b053a0a244a7404f804606f2018c169007e24e4034800d136a0e5420a813708ca0a7c140807300f6025c01881311052044c25c4031853e0e5420a813708ca0a04039807b012e18a41928127129e0cfc36f8031019a06a44f487330b9e088c3b387a10f4e271c12a87b90e6e1f2c667828d191204e2018c1a7050201cc03d814b02b6057c05180ff0226013c4d580311052117c4d185cf04461d9c2a0825517322d14146409780e60a040a5897f115a03b46ca815f01fe04644d5803108be268c2a08b990ffe1fdc3d5809593c601aa048c27304de2f9a03bc395026e057a034c169007e24e418d8127082a003432e89b5072a04dc3148465020e065c41f88630d321a4c37a84d3099e) (ReplayFast.packedGroup 6 0x1a5c12d84d302c1008604f809912be008411284910886001447a822f0872070410c864f02d22b0c431885d0f561fb4015895b09ba008c45d8543160d008e00288f5111225440078a2d0f7227741ca8925139e00f45fd80cd1276008c048805501020252015c09912be10e401082250382193c0b48ac310c61eac36c809f000a23d44448951001e28b43dc89dd045e0864248840d09ea13b40138c0f0066309c5db80371176008c0488395012e2494040803d1275008604c895f011e254404c895f0142271c42e8d6d0436083c09d87d3004222ec06e80050f5227ac3ed88f502d22b0c327814f0886288c230862900b2151c23c40218142271c42e87a10132257c21c800511ea0e54492833d02d200d456187c100860084327893b029e116402a8223010a022c01540a1813e2b8c1ac88bb067a0e54492409f8132023c4af4099803e0016023800512be10240b4403584a205a2002c09902d200d431887c1158615f42c2864f0bee17c42de86b70886000c45d80dd000a18c427a84050066027c4ad805b0c5a14e429a8d4b144a02a404b409f88be288c3f780d0813305a400188bb01ba00d4002863110ae218c42e89e10f561fb421089250c5a14fc02d89f50132256a01ac21f044a000c45d80dd006900160028047800622ea002c0dd000a089410f8035808e05a2002c631093a023c1c9840d0382124422184af006a08646178641082e00145664035924a151c06e8127139e1ea44e389eb10ba141c5838a23158615f426d895b00ea016c01a408f822e1192037c45f0fea278400d806e800b197408d892502d22b4c002408b811e022c422409988be034204bc19d053d02560cf829e812302d414f406d80da0a7a047c0ed053d0236079829e8117039c14f408781d60a7a041c597053d02060bc829e80f71bfc208400b889a002a03bc717001501d6374800a80e71b9c00540718dd6002a037c6c501c90086372802080570d4c015406b8ca2041a012c61f0441001e003802480d3000408140678c4a08fa027c6ed009d01061a581ec8077173402040038076000a029c9c113c60d6437e822500a5018e4e0809480c31adc28885f480ab096414f40538c9e0702000c0010076002a027c26b038d013668986f4809702840054049834a0a7a023c65d1c2d010e36c85708083099414c403f8b1e0a7a01ec33d020227a201ac0b703ee15ea017c08915b900a64f18d6d019e1bdc71086fd155e1a8c36e80db0cb60d640978604800b10845ce88bb098a23d2001c05d0016000c014802f000222246ad885710be205401a8925003e28b4001865700161b640a580050002026405785bf0c2e19cc6348c3509ba0bcc2d08174806b002c00080031ab6218c3d5882311ea217432b80430006001440d861909ad00be000839d0736007a014c0030016001411c80c0804701cc14f40038086000a010ccd30341003e3d0885700d5000e002800b0db213d4000800300ba08d421c814302a6129c206839511ea2b34492802100ce0a7c039802304320a3c007814f0446092c03e8085008e045407381568047103436c848909da02dc05a817112f2193c49d82151585003e20684390016000410c828f02e209e424586850369000e0058001000601744af4003880a001400580010006150402e895b18be23d4010800f004602a455e400f91ea1b6401a400380ba00140148585053e01cc2bf85830afa18740058673080a1afc36c800112a2222462f88f50042003c1ca802312b6137422f81670ff220d442b859d0b4235b400181931805008e1ca8c5f080a0c3408c828704320574165848500fa027c052811e801f23d44448951124a003c669802312b500a62028028801f117c3398839001d00a602e8c5f00161b64002800111ea0084014895b005e00d6492806719a60a7c011c023127500be36c8395163e2af435d859d014631a406681cb10d100a600088f51112254430e86730d7e1b6422f8839001e24941ca816712a5003e26e86730d7e1b6419e81eb104a209c4f1875310d632cc2e2800e804704c412c8073061a0b4c10c884501da092c0388263034a021c13d40058086002c000805d12b2001403a80ef1412145428d8a61146e30142218023046a061c53a8c5f038a23d4010821904fe094c13384590612104a011c6d90cae356c42b885d10be2784516881b102a079401140058016000436c800512be195c6ad885710ba217c4f08a2d1036205400680238002052c44488f5092e19cc2df861718d230d46ef80bd03760272002c00b0002001462f88f4800b002c00086d90502008c49d833f0052119421c840d072a24940f48acd048e001427381af0fe100a60058001004624ec36c8029124a091c24640298c3e002c3398001004624ec0108281053e052c44489510db20e541a0895b08be00a45048187108a173c111834d01221d9c05c825500f61d14303808b07ca0f9c412808d13c6052444b893d1ada0532014c6730afa022405987c1185e086442b85cd053227840478607079a09541c08083069a2112011c00b00020084140829f1112254436c81f10f5e2094434802308ca10e4206839503d22b340148093016e195412780c3042d00a627385df0a6e2e9c0a3843d0a2e00f40fd40238002052c339861f18d230d42ce83cd004600a4492839506960e0412a8d488053))) (q (q (ReplayFast.packedGroup 6 0x105c6b5843711e9005e00b895f08860024245800f000a066c3118ceb10ba006c40d81ff04d6006200dc6570006003c002819b10c621743d5881b1ad623d424b847f117601fc492401980aa116c68184bf011a00e435d8049049214041db4017800a066c001840f0886002428786bd12be195c0038041124a188c00b88f5092e05a445d8d5b0032218c3d5807e802f08cc0df400792be195c001840f12761b7c37d885710c627743d5801100160cec4af8003001e00140cd8359046623d424b847f086e138c45d892508660d5412a8007183206ca008c6df0006003c00840098006103c007800503361acc36b86ed0c8601cc49d833f0012257c3b2885710c61eac099857d0023207447a847f086e07f449240098006003c002819b08b2089406183790afa3012001c14b001e00140cd8951111200c400880090c6a005c36b86ed180a226c039893b0afa110c3e08405067e215c42e861d0f7228b43ec80f718d21674687895b08be2efc00184750a8a22ea004c011001e00140cd80090a36145c2748013811230ba004c0110012257c00780050336004c53a4017806200244af80050336254444480031176005c47a801b003a1014012895b1be2008c492401d802200244af800f000a066c28d85170afa2d1c00e40238a8a117c02c861f0c6a052c22184570a4e008c4ba87d50fba1f5c26d87f513c21eac0f88525047a00a2012c003002200244af800f000a066c27385390a2e25d40628457005d006e00b88f50c3e000c45d800912be17340078005033621743ec802500361014327865d00b217d401d84430046256c273853912ea0314017cda907bd0096431878b0f56000c00b88bb11ea00244af8005033608941ac833b12ea13ac034827e803721743ec88630f16000c00b88bb11ea187c004895f0b9a1254002819b00b201a410c803b0bea110c00d8da912ea139c4ad802388be151423c401b90be2054431878b0f56215c4ee88f50c3e249412e81ef01aa00d200bc003117600244af85cd001e254444486310c5a249419e80170036215c431885f13ba1eac40a89cf06b2036c11281210456187407c81ef064205cc07e83eb02d1006e002819b0012257c2e68631002e003c316892515b2004437e89c50afa24ec32a851512b60714120801b056d005e327865d043e17c2009c0b314c10046001801311ea1874008855f019a00c44a888891176005c3d087a7138e28b439b881510ba35b40b486d90ce631a461a81bb0326008a00bc14b06c20d6c3a586ab027635b4035866d10ae0a0c5144013800a066c001800f0012257c318862d019a24944e787a111761874202801109d2352c0b4895b0ce61422008c0050336005c0468087108a004c45d800912be00442e680c30062052c00789510032187401785f5166a090c2898d410c9e23d403484db12b6009411787810f0601bc470402f8012257c30e80050336005c0468087108a004c00886350186033401889510886144401789251b5207cc0e6807900e6095449d89e90f421b0411e81f8805f187420288bb000a066c4448363067a0f7c1ad895b0f421ea422f854518722bec3ed81a3015611d4092826102d9005e004895f00221734002819b0186005c22184570a22000c004895f000a066c061802f024218c447a861d080a033445d80f500b202fc05d803308be151423c87dd00f21eac5be4033800a066c1ee895a805f00244af85cd000a066c0618003117603d402880bf11ea18c42f886430d79005e004895f0bea2cd410c88f500a2011a008c0050336030c004895f001e30bc53a8011043201840174011802e00140cd80c3002200cc07888ba806700244af800f000a066c02888f5005e1adc59a40118012257c0078005033600440e2802e8023005c008800301e9005e002819b018600244af8013010e023404188bb108a173c1428b3511ea00cc00b403591ea25444448925067a09740d984c1139e0d640db80b1038500c6267865b0062217c40a8aab02d100ce3d3873700d100c632d8ac302d100b64e78924803b13ac00e402b8032146a00bc00f000a066c28d8513019a030c04686b7166a005c063401d84fe078a004c01f0012249419e86570b7e185c0a5800f000a066c00e8dc509b604a4026401d924a0cf400e4021801e00140cd8845038a021c6e0401d819a05a40a586d900620132004c2810cae16fc30b814b001e00140cd888900121aec6d4834b070a24ec2be86df138a37146dd885710c6217c066808d01e208e44f0876f102a22ec0b180f903a6080c0b44009801e00140cd86570b7e185c0048dc509ce0082004c393000a066c20280cd057608e400e800901760ac4010c95b0ec605a2004c00503360024422401d800a066c0618393005a05a46da81db061e170a004c393001229e458181c9003a017c0a280f516760194687807d00da01dc03d805504e1006e12a8dee801f001402b819a800b001447a89511112018c00188bb0a8e001447a805901ba0084202814b12a2222441287f70eba1f5c586813d005603fc01985830afe006c4ad805b0a76003c025401b8c3e117c150801b01be026c5df80c88067000c45d854715b500ae2a38059199a2c32007c547121a037436c86730296003c031804515b628b43ae8783106e160c3838709161a06ec01183270545008e30f81dd00d6) (ReplayFast.packedGroup 4 0x30bc01f801b0df9002e003800f000a066c005803708a62984617400b8012257c31184430006002c00884450042006c6ad81688023257c3118003000a066c008893b001a23d407d8295038a008435e801b1ab601c2008c33f12be188c32b80030296003c002819b1112004447a849708fe10dc45d892501f6271442b885f0036277440a802107c207bc271866b013900461198ab51ad5002e004895f0cae003c002819b146e02fc066884506a224ec36f8abf13d100260038003001e00140cd840d08ae29d427480270012298400880cd0c9e0d6c4e3885d1586271403a893b0a3e287a004c007000a066c0598a74800f110c00180050336103c004800708ae005c28786bd067615f4001843900a60064005864106f2089422c40198f5e36a44928003001e10e4207841708662b3412a81b301fe024c29b4017800610e4207800503360044320841708662b346908655017e08744224011800610e400780050336116406185150caa0714566845106ce12aa003c003081e122c221800f000a066c4af8657000e15f422d810b097e188c01c80110cd6002c324864119de356c187885d04be206c0ff4011959a000c20b8437003d001e4af865708860024001840f000a066c00b893b000e1b7c69086fb10ae2174008881b0016195c0018acd0c46)) (q (ReplayFast.packedGroup 3 0x4447a8641002900463118657000a066c003800f0a2e139c4ad84db0006052c4a888890022134c23884670a5614940dc800d11ea11fc49281ef026900463118657000a066c003800f0a2e13a428d8089185e004449d84e7159a33dc00186910cd6105c027843700ce23d2008c0050336001c007851709d2146c00980050336001c007851709ce2b3467b80030022005e4af84390426053a008c33f0dbe00140cd8007001e145c26d851b0afa052c32b86230df6215c431801b14061eac2ed8ac6801700140cd8007001e00aa004c6fd11ea218c23f87ab0059001e0038443000a066c004895f0cae188c005857d095a) (q (ReplayFast.packedGroup 2 0x22ec492841d0212273c12a82568013001c00180050336002c061849112be188c32b80cd001e0efc1198008801700140cd8007001e145c2738acd09d233dc28d8003011230bc00b80050336003c00180070016145c274851b011230bc2738acd0afa33dc3118ceb0036215c431885f13ba1fd43d58815001a) (ReplayFast.packedGroup 1 0x17400080050336000c003800b018612444af801f000e003c002819b001215f46a08acd12b6144c35b800b019a000c24b847f086e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2106016 : (runProg 6 (evenMask 217) (s2106016,get4 s2106016 0) p2106016).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h26 h28 h30 h36 h48 h56 h58 h62 h64 h90 h100 h122 h123 h124 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2106016 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3733,(R u1 Z5 1),(R u1 Z5 1)⟩,Z807,Z1589,Z2615⟩,⟨⟨(R u71 Z327 71),Z3905,(R u71 Z327 71),(R u71 Z327 71)⟩,Z970,(R u37 Z1885 37),(R Z2853 u120 120)⟩,⟨⟨Z496,Z3991,Z496,Z496⟩,(R u71 Z1167 71),(R Z2140 u58 58),Z3225⟩,⟨⟨(R Z651 u69 69),Z4102,(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1389 u123 123),(R u62 Z2339 62),Z3508⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3783,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u65 Z856 65),Z1638,(R u36 Z2657 36)⟩,⟨⟨(R u71 Z362 71),(R Z3925 u48 48),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1021,(R u37 Z1910 37),(R u57 Z2922 57)⟩,⟨⟨Z540,Z4016,Z540,Z540⟩,(R u56 Z1198 56),Z2183,(R u128 (R (R Z3314 u120 120) u126 126) 128)⟩,⟨⟨Z702,Z4135,Z702,Z702⟩,Z1447,Z2401,Z3563⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3833,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z894,(R u101 (R u65 Z1704 65) 101),(R u101 Z2729 101)⟩,⟨⟨(R u65 Z422 65),Z3949,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1089,(R u37 (R u7 Z1973 7) 37),(R u57 Z3011 57)⟩,⟨⟨(R Z572 u28 28),Z4054,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u57 (R u26 Z1244 26) 57),(R u36 Z2225 36),Z3372⟩,⟨(R u71 Z739 71),Z1528,(R u57 Z2493 57),Z3610⟩⟩,⟨⟨⟨Z181,Z3878,Z181,Z181⟩,Z935,Z1791,(R u62 Z2771 62)⟩,⟨⟨(R u26 Z459 26),Z3970,(R u26 Z459 26),(R u26 Z459 26)⟩,Z1127,(R u57 Z2074 57),(R u57 Z3116 57)⟩,⟨⟨Z599,Z4074,Z599,Z599⟩,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R u37 Z2278 37),Z3436⟩,⟨(R Z780 u48 48),Z1565,(R Z2565 u58 58),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3752,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u1 Z814 1),Z1594,Z2630⟩,⟨⟨(R u71 Z332 71),Z3909,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z992 u28 28),(R u101 Z1891 101),(R u56 Z2860 56)⟩,⟨⟨Z503,Z3998,Z503,Z503⟩,(R u71 Z1174 71),Z2144,(R Z3233 u64 64)⟩,⟨⟨(R Z673 u30 30),Z4117,(R Z673 u30 30),(R Z673 u30 30)⟩,(R Z1393 u123 123),(R Z2351 u48 48),Z3514⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3789,(R u1 Z45 1),(R u1 Z45 1)⟩,Z868,(R u128 Z1650 128),(R u56 (R u36 Z2666 36) 56)⟩,⟨⟨(R u71 Z368 71),Z3929,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1046 u5 5),(R u101 Z1932 101),(R u57 Z2926 57)⟩,⟨⟨Z547,Z4037,Z547,Z547⟩,(R u56 Z1202 56),Z2193,Z3322⟩,⟨⟨(R u7 Z707 7),Z4142,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1473,Z2414,Z3569⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3840,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z906,(R u36 Z1726 36),(R u101 Z2742 101)⟩,⟨⟨(R u65 Z431 65),(R Z3953 u48 48),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1103,(R u101 (R u71 Z1999 71) 101),(R u57 Z3015 57)⟩,⟨⟨Z576,(R Z4058 u48 48),Z576,Z576⟩,(R u57 Z1251 57),Z2250,Z3385⟩,⟨(R u71 Z748 71),(R (R Z1548 u90 90) u126 126),Z2511,Z3615⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3882,(R Z191 u100 100),(R Z191 u100 100)⟩,Z944,(R u36 Z1820 36),(R (R Z2800 u120 120) u126 126)⟩,⟨⟨Z470,Z3974,Z470,Z470⟩,(R u7 Z1135 7),(R u121 Z2096 121),(R u121 Z3143 121)⟩,⟨⟨Z618,Z4084,Z618,Z618⟩,(R Z1362 u28 28),(R u37 Z2291 37),Z3443⟩,⟨Z788,Z1571,Z2577,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3763,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u1 Z830 1),Z1603,(R Z2645 u123 123)⟩,⟨⟨(R u7 Z336 7),Z3914,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1001,(R u101 Z1898 101),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z520,Z4003,Z520,Z520⟩,Z1184,Z2152,(R u128 Z3239 128)⟩,⟨⟨Z680,Z4121,Z680,Z680⟩,Z1428,Z2366,Z3524⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3821,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u26 Z878 26),Z1659,(R u124 Z2688 124)⟩,⟨⟨(R u1 Z389 1),Z3939,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1054,(R u101 Z1938 101),(R u121 Z2939 121)⟩,⟨⟨Z557,Z4042,Z557,Z557⟩,Z1219,Z2203,Z3328⟩,⟨⟨(R u7 Z716 7),(R Z4152 u48 48),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1489,Z2430,Z3575⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3861,(R u36 Z156 36),(R u36 Z156 36)⟩,(R Z915 u90 90),Z1755,(R u62 (R u56 Z2755 56) 62)⟩,⟨⟨Z444,Z3960,Z444,Z444⟩,Z1109,(R u56 Z2027 56),(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨Z586,Z4065,Z586,Z586⟩,(R u121 Z1279 121),Z2256,Z3401⟩,⟨Z758,Z1555,(R u121 Z2525 121),Z3620⟩⟩,⟨⟨⟨Z290,Z3886,Z290,Z290⟩,Z952,(R u36 Z1829 36),(R u56 Z2810 56)⟩,⟨⟨Z481,Z3982,Z481,Z481⟩,(R u7 Z1143 7),(R u121 Z2109 121),(R Z3155 u126 126)⟩,⟨⟨Z626,Z4088,Z626,Z626⟩,(R Z1366 u28 28),(R u101 Z2310 101),Z3469⟩,⟨Z796,Z1579,(R Z2589 u122 122),Z3713⟩⟩⟩,⟨⟨⟨⟨Z35,Z3776,Z35,Z35⟩,(R u65 Z847 65),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u36 Z2650 36)⟩,⟨⟨(R u7 Z342 7),Z3921,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1017,Z1905,(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z529,Z4009,Z529,Z529⟩,(R u56 Z1191 56),(R Z2168 u122 122),(R Z3263 u123 123)⟩,⟨⟨Z694,Z4131,Z694,Z694⟩,(R u124 Z1438 124),(R Z2376 u126 126),Z3530⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3828,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u26 Z882 26),(R u37 (R u1 Z1678 1) 37),(R u37 Z2710 37)⟩,⟨⟨Z410,Z3944,Z410,Z410⟩,(R Z1072 u69 69),Z1957,(R u121 Z2943 121)⟩,⟨⟨(R Z567 u28 28),Z4049,(R Z567 u28 28),(R Z567 u28 28)⟩,(R Z1233 u120 120),(R Z2220 u123 123),Z3337⟩,⟨(R u7 Z723 7),Z1496,(R u128 Z2471 128),Z3589⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3874,(R u36 Z161 36),(R u36 Z161 36)⟩,Z922,(R Z1760 u100 100),(R u56 Z2766 56)⟩,⟨⟨Z453,Z3965,Z453,Z453⟩,Z1123,(R (R Z2060 u100 100) u120 120),(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨Z595,Z4070,Z595,Z595⟩,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R u124 Z2265 124),Z3427⟩,⟨Z769,Z1559,Z2541,Z3654⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3898,(R u71 Z319 71),(R u71 Z319 71)⟩,Z964,(R u36 Z1842 36),Z2817⟩,⟨⟨(R Z490 u90 90),Z3986,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u7 Z1149 7),Z2124,(R (R u62 (R Z3182 u30 30) 62) u64 64)⟩,⟨⟨Z635,Z4092,Z635,Z635⟩,Z1375,(R u101 Z2320 101),Z3495⟩,⟨Z800,Z1583,Z2594,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3739,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z809,Z1590,Z2616⟩,⟨⟨(R u71 Z328 71),Z3906,(R u71 Z328 71),(R u71 Z328 71)⟩,Z971,(R u37 (R Z1888 u5 5) 37),(R Z2855 u120 120)⟩,⟨⟨Z497,(R Z3992 u48 48),Z497,Z497⟩,(R u71 Z1169 71),(R Z2141 u58 58),Z3229⟩,⟨⟨Z652,Z4114,Z652,Z652⟩,(R Z1390 u123 123),(R u62 Z2346 62),Z3509⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3784,(R u1 Z41 1),(R u1 Z41 1)⟩,Z859,(R u128 Z1639 128),(R u56 (R u36 Z2659 36) 56)⟩,⟨⟨(R u71 Z365 71),(R Z3926 u48 48),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1022,(R u37 Z1913 37),(R u57 Z2923 57)⟩,⟨⟨Z541,Z4034,Z541,Z541⟩,Z1199,Z2188,Z3317⟩,⟨⟨Z703,Z4139,Z703,Z703⟩,(R Z1469 u30 30),(R Z2404 u48 48),Z3564⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3835,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z897,Z1712,(R u101 Z2734 101)⟩,⟨⟨(R u65 Z424 65),Z3950,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1098 u30 30),(R u37 (R u7 Z1974 7) 37),(R u57 Z3012 57)⟩,⟨⟨Z573,Z4055,Z573,Z573⟩,(R u57 (R u26 Z1245 26) 57),Z2227,Z3380⟩,⟨(R u71 Z742 71),Z1529,(R u57 Z2497 57),Z3611⟩⟩,⟨⟨⟨Z184,Z3879,Z184,Z184⟩,Z938,(R Z1813 u100 100),(R u62 Z2773 62)⟩,⟨⟨(R u26 Z460 26),Z3971,(R u26 Z460 26),(R u26 Z460 26)⟩,Z1128,(R u57 Z2076 57),(R u57 Z3117 57)⟩,⟨⟨Z602,Z4078,Z602,Z602⟩,Z1341,(R u37 Z2281 37),Z3437⟩,⟨(R Z782 u48 48),Z1566,(R Z2567 u58 58),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3754,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u1 Z817 1),Z1595,(R Z2641 u123 123)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3910,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z994 u28 28),(R u101 Z1892 101),(R u56 Z2863 56)⟩,⟨⟨Z512,Z4000,Z512,Z512⟩,(R u71 Z1175 71),Z2145,(R Z3234 u64 64)⟩,⟨⟨(R Z675 u30 30),(R Z4118 u48 48),(R Z675 u30 30),(R Z675 u30 30)⟩,Z1425,Z2356,Z3515⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3791,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u26 Z869 26),(R u128 Z1651 128),(R u124 Z2675 124)⟩,⟨⟨(R u71 Z370 71),Z3930,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1049 u5 5),(R u101 Z1934 101),(R u57 Z2927 57)⟩,⟨⟨Z548,Z4039,Z548,Z548⟩,Z1203,Z2194,Z3324⟩,⟨⟨(R u7 Z710 7),Z4146,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1484,Z2415,Z3570⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3841,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z909,(R u36 Z1727 36),(R u101 Z2746 101)⟩,⟨⟨Z436,Z3954,Z436,Z436⟩,Z1104,(R u101 (R u71 Z2000 71) 101),(R Z3024 u60 60)⟩,⟨⟨Z578,Z4059,Z578,Z578⟩,(R u121 Z1274 121),(R u124 Z2252 124),Z3386⟩,⟨(R u71 Z749 71),(R (R Z1552 u90 90) u126 126),(R u121 Z2516 121),Z3616⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3883,(R Z269 u5 5),(R Z269 u5 5)⟩,Z945,(R u36 Z1824 36),Z2806⟩,⟨⟨Z473,Z3975,Z473,Z473⟩,(R u7 Z1137 7),(R u121 Z2100 121),(R u121 Z3144 121)⟩,⟨⟨(R Z620 u5 5),Z4085,(R Z620 u5 5),(R Z620 u5 5)⟩,(R Z1363 u28 28),Z2299,Z3445⟩,⟨Z790,Z1572,Z2580,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3769,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u65 Z840 65),Z1604,(R Z2646 u123 123)⟩,⟨⟨(R u7 Z339 7),Z3918,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1003,(R u101 Z1899 101),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z522,Z4006,Z522,Z522⟩,(R u56 Z1186 56),(R Z2164 u122 122),(R u128 Z3245 128)⟩,⟨⟨Z682,Z4122,Z682,Z682⟩,(R u124 Z1429 124),Z2368,Z3525⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u26 Z879 26),(R u37 (R u1 Z1666 1) 37),(R (R Z2696 u100 100) u120 120)⟩,⟨⟨(R u1 Z392 1),Z3940,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1056,(R u101 Z1939 101),(R u121 Z2940 121)⟩,⟨⟨Z559,(R Z4043 u48 48),Z559,Z559⟩,Z1220,Z2205,Z3331⟩,⟨⟨(R u7 Z719 7),Z4153,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1493,Z2432,Z3577⟩⟩,⟨⟨⟨Z158,Z3866,Z158,Z158⟩,(R Z916 u90 90),Z1756,(R u62 Z2758 62)⟩,⟨⟨(R u26 Z446 26),Z3961,(R u26 Z446 26),(R u26 Z446 26)⟩,Z1110,(R u56 (R u36 Z2030 36) 56),(R u124 Z3098 124)⟩,⟨⟨Z587,Z4066,Z587,Z587⟩,(R u121 Z1280 121),(R u124 Z2259 124),Z3410⟩,⟨Z759,Z1556,(R u121 Z2529 121),Z3645⟩⟩,⟨⟨⟨Z293,Z3895,Z293,Z293⟩,Z954,(R u36 Z1830 36),(R u56 Z2811 56)⟩,⟨⟨Z484,Z3983,Z484,Z484⟩,(R u7 Z1145 7),Z2112,(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩,⟨⟨Z628,(R Z4089 u48 48),Z628,Z628⟩,Z1370,(R u101 Z2311 101),Z3471⟩,⟨Z797,Z1580,(R Z2591 u122 122),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3778,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u65 Z849 65),(R (R (R Z1629 u28 28) u30 30) u64 64),Z2651⟩,⟨⟨(R u7 Z343 7),Z3922,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1018,(R u37 Z1907 37),(R u57 Z2919 57)⟩,⟨⟨Z531,(R Z4010 u48 48),Z531,Z531⟩,Z1193,(R Z2169 u122 122),(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨Z699,Z4132,Z699,Z699⟩,(R u124 Z1439 124),(R Z2379 u126 126),Z3531⟩⟩,⟨⟨⟨Z87,Z3829,Z87,Z87⟩,(R u26 Z884 26),(R u101 (R u65 Z1692 65) 101),(R u37 Z2712 37)⟩,⟨⟨(R u65 Z415 65),Z3945,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1073 u69 69),Z1958,(R u121 Z2944 121)⟩,⟨⟨(R Z569 u28 28),Z4050,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1235,(R Z2221 u123 123),Z3339⟩,⟨(R u7 Z725 7),Z1497,Z2483,Z3591⟩⟩,⟨⟨⟨Z162,Z3875,Z162,Z162⟩,Z924,(R Z1761 u100 100),(R u62 (R u56 Z2767 56) 62)⟩,⟨⟨(R u26 Z454 26),Z3966,(R u26 Z454 26),(R u26 Z454 26)⟩,Z1124,Z2064,(R u62 (R u57 Z3110 57) 62)⟩,⟨⟨Z596,Z4071,Z596,Z596⟩,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R u124 Z2268 124),Z3432⟩,⟨Z770,Z1560,Z2551,Z3658⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3899,(R u71 Z320 71),(R u71 Z320 71)⟩,Z966,(R u36 Z1843 36),Z2832⟩,⟨⟨(R Z491 u90 90),Z3988,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u71 Z1161 71),Z2130,(R u62 (R (R Z3183 u30 30) u58 58) 62)⟩,⟨⟨Z637,Z4093,Z637,Z637⟩,Z1378,Z2325,Z3500⟩,⟨Z801,Z1584,Z2601,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3746,(R u65 Z19 65),(R u65 Z19 65)⟩,Z810,Z1591,Z2618⟩,⟨⟨(R u71 Z330 71),Z3907,(R u71 Z330 71),(R u71 Z330 71)⟩,Z974,(R u101 Z1889 101),(R Z2856 u120 120)⟩,⟨⟨Z499,Z3993,Z499,Z499⟩,(R u71 Z1171 71),(R Z2142 u58 58),Z3231⟩,⟨⟨Z659,Z4115,Z659,Z659⟩,(R Z1391 u123 123),(R u62 Z2348 62),Z3510⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3786,(R u1 Z43 1),(R u1 Z43 1)⟩,Z864,(R u128 Z1641 128),(R u56 Z2660 56)⟩,⟨⟨(R u71 Z366 71),Z3927,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1023,(R u37 Z1914 37),(R u57 Z2924 57)⟩,⟨⟨Z545,Z4035,Z545,Z545⟩,(R u56 Z1200 56),Z2191,Z3319⟩,⟨⟨Z704,(R Z4140 u48 48),Z704,Z704⟩,(R Z1470 u30 30),(R Z2406 u48 48),Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3837,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z902,(R u36 Z1723 36),(R u101 Z2736 101)⟩,⟨⟨(R u65 Z427 65),Z3951,(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1100 u30 30),(R u101 (R u71 Z1988 71) 101),(R u57 Z3013 57)⟩,⟨⟨Z574,Z4056,Z574,Z574⟩,(R u57 Z1248 57),(R u36 Z2232 36),Z3382⟩,⟨(R u71 Z745 71),Z1534,(R u57 Z2499 57),Z3613⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3880,(R Z189 u100 100),(R Z189 u100 100)⟩,Z940,(R Z1814 u100 100),Z2786⟩,⟨⟨Z462,Z3972,Z462,Z462⟩,Z1129,(R u57 Z2080 57),(R u57 Z3118 57)⟩,⟨⟨Z605,Z4082,Z605,Z605⟩,Z1358,(R u37 Z2284 37),Z3439⟩,⟨Z785,Z1568,Z2570,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u1 Z821 1),Z1597,(R Z2642 u123 123)⟩,⟨⟨Z334,Z3912,Z334,Z334⟩,(R Z995 u28 28),(R u101 Z1895 101),(R u56 Z2869 56)⟩,⟨⟨Z514,Z4001,Z514,Z514⟩,Z1177,Z2147,(R Z3235 u64 64)⟩,⟨⟨(R Z677 u30 30),(R Z4119 u48 48),(R Z677 u30 30),(R Z677 u30 30)⟩,Z1426,Z2359,Z3519⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3792,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u26 Z873 26),(R u128 Z1652 128),Z2677⟩,⟨⟨Z386,Z3937,Z386,Z386⟩,Z1050,(R u101 Z1936 101),(R u57 Z2928 57)⟩,⟨⟨Z551,Z4040,Z551,Z551⟩,Z1209,Z2195,Z3325⟩,⟨⟨(R u7 Z713 7),(R Z4147 u48 48),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1487,Z2420,Z3572⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3853,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z912 u90 90),(R u36 Z1728 36),Z2748⟩,⟨⟨Z440,Z3955,Z440,Z440⟩,Z1105,Z2011,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨Z579,Z4060,Z579,Z579⟩,(R u121 Z1276 121),Z2253,Z3388⟩,⟨(R u71 Z751 71),Z1553,(R u121 Z2519 121),Z3617⟩⟩,⟨⟨⟨Z287,Z3884,Z287,Z287⟩,Z947,(R u36 Z1825 36),(R u56 Z2807 56)⟩,⟨⟨Z477,Z3979,Z477,Z477⟩,(R u7 Z1139 7),(R u121 Z2102 121),(R u121 Z3149 121)⟩,⟨⟨(R Z621 u5 5),Z4086,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1364 u28 28),(R u101 Z2304 101),Z3449⟩,⟨Z791,Z1574,Z2583,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3773,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u65 Z843 65),Z1606,Z2647⟩,⟨⟨(R u7 Z340 7),Z3919,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1004,(R u101 Z1901 101),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z523,Z4007,Z523,Z523⟩,Z1187,(R Z2166 u122 122),(R u128 Z3246 128)⟩,⟨⟨Z685,Z4123,Z685,Z685⟩,(R u124 Z1430 124),Z2370,Z3527⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3826,(R u65 Z69 65),(R u65 Z69 65)⟩,Z880,(R u37 (R u1 Z1672 1) 37),Z2700⟩,⟨⟨(R u1 Z396 1),Z3941,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1058,(R u101 Z1940 101),(R u121 Z2941 121)⟩,⟨⟨Z561,Z4044,Z561,Z561⟩,Z1222,(R Z2217 u123 123),Z3333⟩,⟨⟨(R u7 Z720 7),Z4157,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1494,Z2434,Z3578⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3868,(R u36 Z159 36),(R u36 Z159 36)⟩,Z917,Z1757,(R u62 Z2762 62)⟩,⟨⟨(R u26 Z450 26),Z3963,(R u26 Z450 26),(R u26 Z450 26)⟩,Z1115,Z2052,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨Z593,Z4068,Z593,Z593⟩,(R Z1282 u90 90),(R u124 Z2261 124),Z3412⟩,⟨Z761,Z1557,(R u121 Z2532 121),Z3652⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3896,(R Z295 u69 69),(R Z295 u69 69)⟩,Z958,(R u36 Z1839 36),(R u56 Z2813 56)⟩,⟨⟨(R Z487 u90 90),Z3984,(R Z487 u90 90),(R Z487 u90 90)⟩,(R u7 Z1146 7),Z2117,(R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64)⟩,⟨⟨Z631,(R Z4090 u48 48),Z631,Z631⟩,Z1372,(R u101 Z2316 101),Z3472⟩,⟨Z798,Z1581,(R Z2592 u122 122),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3780,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u65 Z851 65),(R (R Z1631 u28 28) u64 64),(R u56 (R u36 Z2653 36) 56)⟩,⟨⟨(R u7 Z344 7),Z3923,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1019,(R u37 Z1908 37),(R u57 Z2920 57)⟩,⟨⟨Z535,Z4011,Z535,Z535⟩,(R u56 Z1195 56),Z2170,(R u128 (R u124 Z3297 124) 128)⟩,⟨⟨Z700,(R Z4133 u48 48),Z700,Z700⟩,(R u124 Z1440 124),Z2382,Z3534⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,Z887,(R u101 (R u65 Z1698 65) 101),(R u37 Z2716 37)⟩,⟨⟨(R u65 Z418 65),Z3946,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1075 u69 69),(R u37 (R u7 Z1962 7) 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R Z570 u28 28),Z4051,(R Z570 u28 28),(R Z570 u28 28)⟩,(R u57 (R u26 Z1239 26) 57),(R Z2222 u123 123),Z3341⟩,⟨(R u71 Z733 71),Z1498,Z2488,Z3593⟩⟩,⟨⟨⟨Z178,Z3876,Z178,Z178⟩,Z926,Z1765,(R u62 (R u56 Z2768 56) 62)⟩,⟨⟨(R u26 Z456 26),Z3967,(R u26 Z456 26),(R u26 Z456 26)⟩,Z1125,(R u57 Z2067 57),(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨Z597,(R Z4072 u48 48),Z597,Z597⟩,(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z2271 u100 100),Z3433⟩,⟨Z772,Z1562,(R Z2562 u58 58),Z3660⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3900,(R u71 Z321 71),(R u71 Z321 71)⟩,Z968,(R u36 Z1844 36),Z2843⟩,⟨⟨(R Z492 u90 90),Z3989,(R Z492 u90 90),(R Z492 u90 90)⟩,(R u71 Z1163 71),Z2135,(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64)⟩,⟨⟨Z644,Z4094,Z644,Z644⟩,Z1381,Z2329,Z3501⟩,⟨Z802,Z1585,Z2607,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3750,(R u65 Z21 65),(R u65 Z21 65)⟩,Z811,Z1592,Z2619⟩,⟨⟨(R u71 Z331 71),Z3908,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z991 u28 28),(R u101 Z1890 101),(R Z2857 u120 120)⟩,⟨⟨Z500,Z3994,Z500,Z500⟩,(R u71 Z1172 71),(R Z2143 u58 58),(R Z3232 u64 64)⟩,⟨⟨Z665,Z4116,Z665,Z665⟩,(R Z1392 u123 123),(R u62 Z2349 62),Z3512⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3787,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u26 Z866 26),(R u128 Z1642 128),(R u36 Z2663 36)⟩,⟨⟨(R u71 Z367 71),Z3928,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1044 u5 5),Z1931,(R u57 Z2925 57)⟩,⟨⟨Z546,Z4036,Z546,Z546⟩,(R u56 Z1201 56),Z2192,Z3321⟩,⟨⟨Z705,Z4141,Z705,Z705⟩,(R Z1472 u30 30),Z2409,Z3568⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3839,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z903,(R u36 Z1724 36),(R u101 Z2740 101)⟩,⟨⟨(R u65 Z428 65),Z3952,(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1102 u30 30),(R u101 (R u71 Z1997 71) 101),(R u57 Z3014 57)⟩,⟨⟨Z575,Z4057,Z575,Z575⟩,(R u57 Z1250 57),(R u36 Z2238 36),Z3384⟩,⟨(R u71 Z746 71),Z1540,(R u57 Z2503 57),Z3614⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3881,(R Z190 u100 100),(R Z190 u100 100)⟩,Z943,(R u36 Z1819 36),Z2798⟩,⟨⟨Z467,(R Z3973 u48 48),Z467,Z467⟩,(R u7 Z1132 7),(R u121 Z2093 121),(R u121 Z3142 121)⟩,⟨⟨Z609,Z4083,Z609,Z609⟩,Z1359,(R u37 Z2285 37),Z3441⟩,⟨Z787,Z1569,Z2573,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3757,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u1 Z823 1),Z1598,(R Z2644 u123 123)⟩,⟨⟨(R u7 Z335 7),Z3913,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z996 u28 28),(R u101 Z1896 101),(R u56 Z2875 56)⟩,⟨⟨Z519,Z4002,Z519,Z519⟩,Z1182,Z2148,(R Z3236 u64 64)⟩,⟨⟨Z679,Z4120,Z679,Z679⟩,(R u124 Z1427 124),Z2362,Z3521⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3801,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u26 Z875 26),Z1653,(R u124 Z2682 124)⟩,⟨⟨Z387,Z3938,Z387,Z387⟩,Z1051,(R u101 Z1937 101),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z553,Z4041,Z553,Z553⟩,Z1210,Z2196,Z3327⟩,⟨⟨(R u7 Z714 7),(R Z4148 u48 48),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1488,Z2427,Z3574⟩⟩,⟨⟨⟨Z141,Z3854,Z141,Z141⟩,(R Z914 u90 90),Z1729,Z2753⟩,⟨⟨(R u26 Z443 26),Z3959,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1106,(R u56 (R u36 Z2023 36) 56),(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨Z581,Z4064,Z581,Z581⟩,(R u121 Z1277 121),(R u124 Z2255 124),Z3390⟩,⟨Z754,Z1554,(R u121 Z2523 121),Z3619⟩⟩,⟨⟨⟨Z289,Z3885,Z289,Z289⟩,Z948,(R u36 Z1828 36),(R u56 Z2808 56)⟩,⟨⟨Z479,Z3980,Z479,Z479⟩,(R u7 Z1141 7),(R u121 Z2106 121),(R u121 Z3150 121)⟩,⟨⟨(R Z625 u5 5),Z4087,(R Z625 u5 5),(R Z625 u5 5)⟩,(R Z1365 u28 28),(R u101 Z2307 101),Z3458⟩,⟨Z795,Z1578,(R Z2588 u122 122),Z3712⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3775,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u65 Z845 65),Z1614,(R u56 Z2648 56)⟩,⟨⟨(R u7 Z341 7),Z3920,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1006,(R u101 (R Z1904 u69 69) 101),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z525,Z4008,Z525,Z525⟩,(R u56 Z1189 56),(R Z2167 u122 122),(R u128 Z3247 128)⟩,⟨⟨Z689,Z4130,Z689,Z689⟩,Z1437,Z2373,Z3528⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3827,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u26 Z881 26),(R u37 (R u1 Z1677 1) 37),(R u37 Z2703 37)⟩,⟨⟨(R u1 Z398 1),Z3943,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1067,(R u101 Z1941 101),(R u121 Z2942 121)⟩,⟨⟨Z564,Z4045,Z564,Z564⟩,Z1225,(R Z2219 u123 123),Z3335⟩,⟨⟨(R u7 Z722 7),Z4161,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1495,(R u128 Z2464 128),Z3579⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3873,(R u36 Z160 36),(R u36 Z160 36)⟩,Z919,Z1758,(R u62 (R u56 Z2764 56) 62)⟩,⟨⟨(R u26 Z452 26),Z3964,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1121,(R (R Z2058 u100 100) u120 120),Z3105⟩,⟨⟨Z594,Z4069,Z594,Z594⟩,(R u26 Z1296 26),Z2262,Z3424⟩,⟨Z764,Z1558,Z2537,Z3653⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3897,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z961,(R u36 Z1841 36),(R u56 Z2815 56)⟩,⟨⟨(R Z489 u90 90),Z3985,(R Z489 u90 90),(R Z489 u90 90)⟩,(R u7 Z1148 7),Z2118,(R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64)⟩,⟨⟨Z632,Z4091,Z632,Z632⟩,Z1373,(R u101 Z2317 101),Z3488⟩,⟨Z799,Z1582,(R Z2593 u122 122),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3782,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u65 Z854 65),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u56 Z2654 56)⟩,⟨⟨(R u71 Z361 71),Z3924,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1020,(R u37 Z1909 37),(R u57 Z2921 57)⟩,⟨⟨Z538,Z4012,Z538,Z538⟩,(R u56 Z1197 56),Z2175,(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨Z701,Z4134,Z701,Z701⟩,(R Z1441 u90 90),Z2394,Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3832,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z891,(R u101 (R u65 Z1703 65) 101),Z2722⟩,⟨⟨(R u65 Z421 65),Z3947,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1076,(R u37 (R u7 Z1971 7) 37),(R u57 Z3010 57)⟩,⟨⟨(R Z571 u28 28),Z4052,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u57 (R u26 Z1242 26) 57),Z2223,Z3353⟩,⟨(R u71 Z736 71),Z1499,(R u57 Z2490 57),Z3596⟩⟩,⟨⟨⟨Z179,Z3877,Z179,Z179⟩,Z932,(R u36 Z1773 36),(R u62 Z2770 62)⟩,⟨⟨(R u26 Z457 26),Z3969,(R u26 Z457 26),(R u26 Z457 26)⟩,Z1126,(R u57 Z2070 57),(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨Z598,Z4073,Z598,Z598⟩,(R (R (R u26 Z1313 26) u30 30) u58 58),Z2276,Z3434⟩,⟨Z775,Z1563,(R Z2563 u58 58),Z3663⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3901,(R u71 Z322 71),(R u71 Z322 71)⟩,Z969,(R u37 Z1875 37),Z2850⟩,⟨⟨Z493,Z3990,Z493,Z493⟩,(R u71 Z1165 71),(R Z2138 u58 58),Z3211⟩,⟨⟨(R Z647 u69 69),Z4101,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1388,(R u62 Z2335 62),Z3505⟩,⟨Z806,Z1588,Z2612,Z3724⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2106016 ok2106016)
