import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3539297) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88255274378863047984037892) (lf 581699) (lf 16040943843)) (node (node (lf 112711552966797) (lf 1597575) (lf 112711552966797) (lf 112711552966797)) (lf 1044931881915941000) (lf 778319) (lf 811059)) (node (node (lf 12147925125) (lf 138550008840236) (lf 12147925125) (lf 12147925125)) (lf 3288670225) (lf 14967070875) (lf 140204578824415)) (node (node (lf 2214846487) (lf 2031811) (lf 2214846487) (lf 2214846487)) (lf 3825639465) (lf 1013431976446263456) (lf 3440941))) (node (node (node (lf 4630618117) (lf 3539307) (lf 4630618117) (lf 4630618117)) (lf 125906229436549) (lf 1026932878448541828) (lf 68726792429645)) (node (node (lf 1695919) (lf 17046683655) (lf 1695919) (lf 1695919)) (lf 1053937981860438178) (lf 114912791199888) (lf 7986798679)) (node (node (lf 3825475607) (lf 102266795671606) (lf 3825475607) (lf 3825475607)) (lf 3691405347) (lf 16980353243) (lf 3416479)) (node (node (lf 12819095703) (lf 16913129596) (lf 12819095703) (lf 12819095703)) (lf 33539064504365) (lf 1876069) (lf 3522871))) (node (node (node (lf 73735) (lf 3187075) (lf 73735) (lf 73735)) (lf 88859811084653856798556166) (lf 745551) (lf 7449960551)) (node (node (lf 11879456905) (lf 16644276252) (lf 11879456905) (lf 11879456905)) (lf 130303739076749) (lf 14832672917) (lf 8255266875)) (node (node (lf 32437539397651) (lf 12482895930) (lf 32437539397651) (lf 32437539397651)) (lf 33538661720085) (lf 69825498701911) (lf 3358995)) (node (node (lf 1008894837821505680) (lf 138553766936676) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 69823216705567) (lf 1062977070778040516) (lf 3408201))) (node (node (node (lf 79174032212100) (lf 10469212167) (lf 79174032212100) (lf 79174032212100)) (lf 26940786663433) (lf 7315497029) (lf 202317522370608)) (node (node (lf 14161240211) (lf 16644374568) (lf 14161240211) (lf 14161240211)) (lf 11879702695) (lf 729175) (lf 14020088513050138345532)) (node (node (lf 51129505521691) (lf 15436611686) (lf 51129505521691) (lf 51129505521691)) (lf 34638307581975) (lf 53332690051105) (lf 3178785)) (node (lf 24741763391523) (lf 105015911309471) (lf 1071984270166769830) (lf 3473751)))) (node (node (node (node (lf 1597573) (lf 3391845) (lf 1597573) (lf 1597573)) (lf 99517413499043) (lf 1630403) (lf 1941613)) (node (node (lf 385031) (lf 704519) (lf 385031) (lf 385031)) (lf 58827831877675) (lf 1827023) (lf 2056403)) (node (node (lf 5838659603) (lf 12886376500) (lf 5838659603) (lf 5838659603)) (lf 106114751783081) (lf 1810525) (lf 140203706269886)) (node (node (lf 6375596059) (lf 17047249022) (lf 6375596059) (lf 6375596059)) (lf 94905178124558541550665770) (lf 7181475939) (lf 3211569))) (node (node (node (lf 78582687194285503361908741) (lf 3408241) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 8412526037914533249156) (lf 113263053914246) (lf 130307900350637)) (node (node (lf 5435957261) (lf 98966515908636) (lf 5435957261) (lf 5435957261)) (lf 1417261) (lf 6107586579) (lf 2040040)) (node (node (lf 3825377289) (lf 12214460470) (lf 3825377289) (lf 3825377289)) (lf 12282405043) (lf 16980386013) (lf 3522821)) (node (node (lf 2214846493) (lf 15301640278) (lf 2214846493) (lf 2214846493)) (lf 68723570860077) (lf 13134604257418382426180) (lf 3522875))) (node (node (node (lf 1122439) (lf 3416479) (lf 1122439) (lf 1122439)) (lf 100617059377319) (lf 1679555) (lf 8523735087)) (node (node (lf 1812111379) (lf 98967321215016) (lf 1812111379) (lf 1812111379)) (lf 1062946280693907596) (lf 120960373522580) (lf 16980599003)) (node (node (lf 102815008792731) (lf 125356808634426) (lf 102815008792731) (lf 102815008792731)) (lf 93091568007182266614972436) (lf 69825364418591) (lf 3408153)) (node (node (lf 2885984291) (lf 139653412798566) (lf 2885984291) (lf 2885984291)) (lf 11732696719070832476190) (lf 1062977070777794724) (lf 3539273))) (node (node (node (lf 24740957921293) (lf 11543085063) (lf 24740957921293) (lf 24740957921293)) (lf 10920724719606218145800) (lf 14832771277) (lf 974965)) (node (node (lf 3556941843) (lf 100067101294636) (lf 3556941843) (lf 3556941843)) (lf 12819226795) (lf 1794139) (lf 139105000063196)) (node (node (lf 85837127663781805736280084) (lf 1695811) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 93696104730989123407855638) (lf 12986944728738600517712) (lf 3227943)) (node (lf 55528357404707) (lf 140200551833775) (lf 136904835915945) (lf 3178845)))) (node (node (node (node (lf 1597587) (lf 3539301) (lf 1597587) (lf 1597587)) (lf 95119098552453) (lf 6778626117) (lf 59930565189677)) (node (node (lf 1187975) (lf 15301640199) (lf 1187975) (lf 1187975)) (lf 96218878664867) (lf 663629) (lf 1728691)) (node (node (lf 47832446984211) (lf 13893009460) (lf 47832446984211) (lf 47832446984211)) (lf 106114751733905) (lf 68725987057741) (lf 3195139)) (node (node (lf 86441664369572614550798358) (lf 15034081376) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 94905178124557991190806554) (lf 106993846205060452603936802) (lf 3473717))) (node (node (node (lf 13221568645) (lf 3506545) (lf 13221568645) (lf 13221568645)) (lf 30239321546787) (lf 5436399625) (lf 130307497500845)) (node (node (lf 3288604689) (lf 10469531676) (lf 3288604689) (lf 3288604689)) (lf 97318390292645) (lf 14832836819) (lf 2056315)) (node (node (lf 10330428900450144256008) (lf 125356540198966) (lf 10330428900450144256008) (lf 10330428900450144256008)) (lf 12550856883) (lf 16980353229) (lf 3326221)) (node (node (lf 6509830173) (lf 17046683734) (lf 6509830173) (lf 6509830173)) (lf 68723570810909) (lf 107598678076771388835266596) (lf 3350935))) (node (node (node (lf 1122313) (lf 3539325) (lf 1122313) (lf 1122313)) (lf 127005875298467) (lf 1925327) (lf 140203773452463)) (node (node (lf 82814444134824463330082835) (lf 11274838056) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3288719399) (lf 65426780905495) (lf 17114816699)) (node (node (lf 120409073885339) (lf 139650460008506) (lf 120409073885339) (lf 120409073885339)) (lf 12148162724) (lf 140202833862875) (lf 3522841)) (node (lf 11208532131) (lf 106115691405471) (lf 13208400238163494748198) (lf 3260747))) (node (node (node (lf 9887797121270329483268) (lf 12214255623) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 128104984289447) (lf 15906480325) (lf 958515)) (node (node (lf 3556941829) (lf 13087637548) (lf 3556941829) (lf 3556941829)) (lf 16040583343) (lf 6376087635) (lf 16980476124)) (node (node (lf 121506840682651) (lf 1597526) (lf 121506840682651) (lf 121506840682651)) (lf 104465887019174) (lf 12986944728738332016672) (lf 3424553)) (node (lf 55528357437477) (lf 106115624206496) (lf 136355080077480) (lf 3318163)))) (node (node (node (node (lf 872488965) (lf 3457383) (lf 872488965) (lf 872488965)) (lf 125905424130181) (lf 15369609413) (lf 7315693613)) (node (node (lf 1302663) (lf 2031623) (lf 1302663) (lf 1302663)) (lf 129204227498147) (lf 663569) (lf 7852564533)) (node (node (lf 2214780949) (lf 126455917625396) (lf 2214780949) (lf 2214780949)) (lf 3959857203) (lf 12839366271999406604316) (lf 3293443)) (node (node (lf 14966595743) (lf 15436734566) (lf 14966595743) (lf 14966595743)) (lf 1126004372998078634) (lf 15772475619) (lf 3408183))) (node (node (node (lf 13221666949) (lf 3506547) (lf 13221666949) (lf 13221666949)) (lf 56628540153895) (lf 1477229060987322376) (lf 1067481769849749676)) (node (node (lf 9731940489) (lf 10469687324) (lf 9731940489) (lf 9731940489)) (lf 130303739125901) (lf 14161584277) (lf 8389615675)) (node (node (lf 10330573028833030750216) (lf 139650191573046) (lf 10330573028833030750216) (lf 10330573028833030750216)) (lf 12550824083) (lf 9298167940976811278492) (lf 3260687)) (node (node (lf 123708011454623) (lf 138553498501216) (lf 123708011454623) (lf 123708011454623)) (lf 34638576148527) (lf 130307766132933) (lf 3342661))) (node (node (node (lf 139273) (lf 3441023) (lf 139273) (lf 139273)) (lf 8486322024707295297670) (lf 1053962173398220994) (lf 7449976881)) (node (node (lf 14161191059) (lf 11274993704) (lf 14161191059) (lf 14161191059)) (lf 4228243495) (lf 103367511432038939215052822) (lf 2072701)) (node (node (lf 981871590655615122) (lf 1695936) (lf 981871590655615122) (lf 981871590655615122)) (lf 12148048020) (lf 1144036915530023070) (lf 3440925)) (node (lf 11476983971) (lf 140200686117047) (lf 128108608413863) (lf 3277139))) (node (node (node (lf 95118293082253) (lf 1572871) (lf 95118293082253) (lf 95118293082253)) (lf 1044931881915957412) (lf 15906480269) (lf 1007715)) (node (node (lf 12147925139) (lf 123156845821996) (lf 12147925139) (lf 12147925139)) (lf 3288719401) (lf 104576584825608357357961242) (lf 14093884496544902529086)) (node (node (lf 990879889489084556) (lf 15302418532) (lf 990879889489084556) (lf 990879889489084556)) (lf 855784546461073558) (lf 123710025179297) (lf 3195179)) (node (lf 29140078338053) (lf 106115624206496) (lf 109412288176133265261609002) (lf 3440993))))) (node (node (node (node (node (lf 1106053) (lf 3309923) (lf 1106053) (lf 1106053)) (lf 95119098552483) (lf 680003) (lf 16846282987)) (node (node (lf 918828891648401540) (lf 1695751) (lf 918828891648401540) (lf 918828891648401540)) (lf 1400875) (lf 909391) (lf 679987)) (node (node (lf 810733704834072708) (lf 139649520484396) (lf 810733704834072708) (lf 810733704834072708)) (lf 11215841098488869093392) (lf 14698569883) (lf 140204511707358)) (node (node (lf 4228128799) (lf 16912449603) (lf 4228128799) (lf 4228128799)) (lf 1531963) (lf 1013430876934635680) (lf 3457325))) (node (node (node (lf 2483200005) (lf 3211631) (lf 2483200005) (lf 2483200005)) (lf 6641602578041397330052) (lf 1630279) (lf 68726792429613)) (node (node (lf 927837191354318982) (lf 17046757502) (lf 927837191354318982) (lf 927837191354318982)) (lf 1053944579064430763) (lf 1728595) (lf 7986798647)) (node (node (lf 3825393673) (lf 12886392886) (lf 3825393673) (lf 3825393673)) (lf 3691405331) (lf 14832853149) (lf 3449251)) (node (node (lf 14966579351) (lf 17046683727) (lf 14966579351) (lf 14966579351)) (lf 33539064504349) (lf 55531981545509) (lf 3359035))) (node (node (node (lf 188423) (lf 3219847) (lf 188423) (lf 188423)) (lf 88859811120685952352403462) (lf 876623) (lf 8523735147)) (node (node (lf 11879587985) (lf 138548935098396) (lf 11879587985) (lf 11879587985)) (lf 792728653582860428) (lf 120960776290500) (lf 8255135803)) (node (node (lf 50031738724379) (lf 13893058618) (lf 50031738724379) (lf 50031738724379)) (lf 93089501971846011145191444) (lf 53332690001951) (lf 3522835)) (node (node (lf 1008911880453079184) (lf 139653278580836) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 69823216672815) (lf 1062977070778040484) (lf 3424585))) (node (node (node (lf 92368171745412) (lf 10470088732) (lf 92368171745412) (lf 92368171745412)) (lf 10920724719606218145828) (lf 5167947789) (lf 1657385143260282928)) (node (node (lf 7748434236364146507923) (lf 138549740404776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819243183) (lf 794713) (lf 114852565098911132447113276)) (node (node (lf 33537319477269) (lf 2031808) (lf 33537319477269) (lf 33537319477269)) (lf 65425170161703) (lf 53332690018385) (lf 3391779)) (node (lf 29139809902627) (lf 140200551866551) (lf 1071983720075411622) (lf 3490135)))) (node (node (node (node (lf 1204359) (lf 3424613) (lf 1204359) (lf 1204359)) (lf 125905692565667) (lf 1728707) (lf 7315742821)) (node (node (lf 647199) (lf 1106006) (lf 647199) (lf 647199)) (lf 10994520702001000833058) (lf 1958095) (lf 2056371)) (node (node (lf 3691241495) (lf 12080144436) (lf 3691241495) (lf 3691241495)) (lf 106114751766697) (lf 68725987057755) (lf 1148555359906676926)) (node (node (lf 4228112407) (lf 704591) (lf 4228112407) (lf 4228112407)) (lf 94905178124558541550665754) (lf 6778806307) (lf 3375413))) (node (node (node (lf 9463472261) (lf 3441009) (lf 9463472261) (lf 9463472261)) (lf 8412526040113556504708) (lf 1035941177349128326) (lf 139104127639725)) (node (node (lf 2214731785) (lf 100066027552796) (lf 2214731785) (lf 2214731785)) (lf 59926672416805) (lf 12470404365078690807826) (lf 2040024)) (node (node (lf 5972860937) (lf 13893025846) (lf 5972860937) (lf 5972860937)) (lf 12550840499) (lf 15101304989) (lf 3547567)) (node (node (lf 53328528793629) (lf 15435874390) (lf 53328528793629) (lf 53328528793629)) (lf 68723570860061) (lf 13134604257418382426148) (lf 3244349))) (node (node (node (lf 1237127) (lf 3441021) (lf 1237127) (lf 1237127)) (lf 127005338443943) (lf 1794253) (lf 69826438324327)) (node (node (lf 5570207763) (lf 100066832859176) (lf 5570207763) (lf 5570207763)) (lf 1062944631225090188) (lf 120960776175764) (lf 16980598971)) (node (node (lf 120407194837147) (lf 126456320278586) (lf 120407194837147) (lf 120407194837147)) (lf 93091568025196665124454420) (lf 105784551419033653416149022) (lf 3424537)) (node (node (lf 2886000675) (lf 16913465468) (lf 2886000675) (lf 2886000675)) (lf 11732696719070564040734) (lf 1892455) (lf 3162443))) (node (node (node (lf 24740957888517) (lf 11543830572) (lf 24740957888517) (lf 24740957888517)) (lf 10920724719606218129416) (lf 15906513101) (lf 1007733)) (node (node (lf 29139004465171) (lf 102266124582956) (lf 29139004465171) (lf 29139004465171)) (lf 16040452267) (lf 6376104027) (lf 16980590828)) (node (node (lf 85837127663781805736230924) (lf 1597519) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 93696104703966975552176150) (lf 106389051217826615441096736) (lf 3326247)) (node (lf 55528894275619) (lf 140200551833759) (lf 136904835899561) (lf 3277149)))) (node (node (node (node (lf 1597603) (lf 3359079) (lf 1597603) (lf 1597603)) (lf 125905692598437) (lf 5167947781) (lf 68726792478765)) (node (node (lf 1302673) (lf 15301927012) (lf 1302673) (lf 1302673)) (lf 102816082665643) (lf 6510223437) (lf 137454121795762)) (node (node (lf 84023517546408279781031942) (lf 12080300084) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 797232803100295312) (lf 53332555702301) (lf 3227907)) (node (node (lf 10805829787) (lf 15301640271) (lf 10805829787) (lf 10805829787)) (lf 138001528610971) (lf 15504023779) (lf 3506485))) (node (node (node (lf 10000375941) (lf 3539313) (lf 10000375941) (lf 10000375941)) (lf 56627600613411) (lf 5436383241) (lf 139104127393965)) (node (node (lf 5436088337) (lf 13087506460) (lf 5436088337) (lf 5436088337)) (lf 97318390292621) (lf 14564352197) (lf 8523849851)) (node (node (lf 10330573015638220111880) (lf 126456051843126) (lf 10330573015638220111880) (lf 10330573015638220111880)) (lf 12282388643) (lf 14832738461) (lf 3162383)) (node (node (lf 6509830161) (lf 125359358771296) (lf 6509830161) (lf 6509830161)) (lf 68723570745373) (lf 13134604257418382180388) (lf 3547567))) (node (node (node (lf 2751537157) (lf 3359103) (lf 2751537157) (lf 2751537157)) (lf 127005875364007) (lf 1794243) (lf 1144045712696983758)) (node (node (lf 10134659219) (lf 13087604776) (lf 10134659219) (lf 10134659219)) (lf 4228259887) (lf 103367511432038939215151174) (lf 16846250171)) (node (node (lf 102815008776339) (lf 1572931) (lf 102815008776339) (lf 102815008776339)) (lf 12148162708) (lf 140202833862815) (lf 3277083)) (node (lf 11476967587) (lf 140200686117051) (lf 13208400242012120989734) (lf 3293515))) (node (node (node (lf 9887797121271134789636) (lf 12214919222) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 128104984289445) (lf 13758931085) (lf 1007735)) (node (node (lf 29139004465157) (lf 11543371820) (lf 29139004465157) (lf 29139004465157)) (lf 8781505959783715651750) (lf 8255168603) (lf 2089087)) (node (node (lf 121506572230805) (lf 15033172035) (lf 121506572230805) (lf 121506572230805)) (lf 104465887019158) (lf 12986944727638820388896) (lf 3457321)) (node (lf 29139809902597) (lf 12953567408) (lf 1925227) (lf 3342687)))) (node (node (node (node (lf 4630585349) (lf 3506535) (lf 4630585349) (lf 4630585349)) (lf 99517413499013) (lf 13758931077) (lf 8389501005)) (node (node (lf 1433735) (lf 2031751) (lf 1433735) (lf 1433735)) (lf 129205167038635) (lf 6510223377) (lf 8523800679)) (node (node (lf 1543675913) (lf 16644472884) (lf 1543675913) (lf 1543675913)) (lf 3557187619) (lf 12839492372788972978204) (lf 3326211)) (node (node (lf 10671579287) (lf 2031695) (lf 10671579287) (lf 10671579287)) (lf 1126004372998078618) (lf 15504007331) (lf 3424567))) (node (node (node (lf 13221798021) (lf 3539315) (lf 13221798021) (lf 13221798021)) (lf 56628540137507) (lf 1477229061658427400) (lf 1135037413930401964)) (node (node (lf 10805715085) (lf 123155772080156) (lf 10805715085) (lf 10805715085)) (lf 97318390243469) (lf 14832836805) (lf 8523833451)) (node (node (lf 10330573028833030733832) (lf 12886425658) (lf 10330573028833030733832) (lf 10330573028833030733832)) (lf 6863008549520194945170) (lf 1826911) (lf 3293455)) (node (node (lf 106113677893777) (lf 139653010145376) (lf 106113677893777) (lf 106113677893777)) (lf 34638576148511) (lf 130307766132901) (lf 3227975))) (node (node (node (lf 2751602697) (lf 3473791) (lf 2751602697) (lf 2751602697)) (lf 1384489) (lf 1679437) (lf 7449747505)) (node (node (lf 10403111059) (lf 123156577386536) (lf 10403111059) (lf 10403111059)) (lf 7449468967) (lf 1777753) (lf 14020088513050675347548)) (node (node (lf 981886983952621714) (lf 1572950) (lf 981886983952621714) (lf 981886983952621714)) (lf 1499191) (lf 1843297) (lf 3490077)) (node (lf 12013854883) (lf 140200686117039) (lf 1071984270166999238) (lf 3359063))) (node (node (node (lf 112710479126669) (lf 1572999) (lf 112710479126669) (lf 112710479126669)) (lf 8560081976655523119240) (lf 1695823) (lf 1007699)) (node (node (lf 99516339626117) (lf 125355869110316) (lf 99516339626117) (lf 99516339626117)) (lf 26941055115281) (lf 14967087323) (lf 14093884496544902398014)) (node (node (lf 990878240020267148) (lf 15435874371) (lf 990878240020267148) (lf 990878240020267148)) (lf 31339772813353) (lf 123709890961569) (lf 3309867)) (node (lf 55528894341157) (lf 12953452704) (lf 16040960235) (lf 3473761))))) (node (node (node (node (node (lf 1204357) (lf 3342691) (lf 1204357) (lf 1204357)) (lf 99517145063587) (lf 811075) (lf 16040943787)) (node (node (lf 139271) (lf 1105999) (lf 139271) (lf 139271)) (lf 32438747504683) (lf 1712335) (lf 111830139851395718072385586)) (node (node (lf 1237015) (lf 100067638165556) (lf 1237015) (lf 1237015)) (lf 97318524526761) (lf 16846119067) (lf 140204511707326)) (node (node (lf 6375612447) (lf 16913031292) (lf 6375612447) (lf 6375612447)) (lf 34638576050203) (lf 1859683) (lf 3522861))) (node (node (node (lf 4630683653) (lf 3285391) (lf 4630683653) (lf 4630683653)) (lf 8412526040113757855906) (lf 6912925767) (lf 59930162339885)) (node (node (lf 1187857) (lf 92369446043676) (lf 1187857) (lf 1187857)) (lf 1053944578930204834) (lf 6107619411) (lf 7986667575)) (node (node (lf 2214764553) (lf 12214362166) (lf 2214764553) (lf 2214764553)) (lf 3959840803) (lf 139103053766813) (lf 3482023)) (node (node (lf 14966841503) (lf 17047347326) (lf 14966841503) (lf 14966841503)) (lf 68723570860085) (lf 59930162274341) (lf 3391803))) (node (node (node (lf 319495) (lf 3375485) (lf 319495) (lf 319495)) (lf 100616656707747) (lf 12175328519692063703106) (lf 8523735143)) (node (node (lf 7674638256168252833928) (lf 139648446742556) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1062946280693907620) (lf 120960776290452) (lf 17114833147)) (node (node (lf 10404368998033204142098) (lf 12482953274) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 93091568025198314593337380) (lf 69825498701855) (lf 3211543)) (node (node (lf 1335331) (lf 16644882534) (lf 1335331) (lf 1335331)) (lf 69823216672799) (lf 1044961022799544484) (lf 3457353))) (node (node (node (lf 92368641532038) (lf 11274616839) (lf 92368641532038) (lf 92368641532038)) (lf 10920688686960707141640) (lf 7315628109) (lf 202317522141232)) (node (node (lf 1220629) (lf 139649252048936) (lf 1220629) (lf 1220629)) (lf 16040468655) (lf 16711950553) (lf 14020088509751603462204)) (node (node (lf 51129505521685) (lf 16913006716) (lf 51129505521685) (lf 51129505521685)) (lf 93694038668630720082395158) (lf 53332555800657) (lf 3195173)) (node (lf 55528088969251) (lf 140200551866543) (lf 136904835916005) (lf 3539287)))) (node (node (node (node (lf 1335431) (lf 3457381) (lf 1335431) (lf 1335431)) (lf 125906229436579) (lf 1859779) (lf 8389501035)) (node (node (lf 647215) (lf 15033171975) (lf 647215) (lf 647215)) (lf 10994736874783114616866) (lf 1712209) (lf 1859795)) (node (node (lf 5838725143) (lf 13087703092) (lf 5838725143) (lf 5838725143)) (lf 97318390276241) (lf 53332555816989) (lf 3162371)) (node (node (lf 6375596055) (lf 1695830) (lf 6375596055) (lf 6375596055)) (lf 94905178124558541550600218) (lf 7181492323) (lf 3391797))) (node (node (node (lf 10000343173) (lf 3457393) (lf 10000343173) (lf 10000343173)) (lf 8412526040113757855876) (lf 5436399685) (lf 139104127590605)) (node (node (lf 3288473609) (lf 102265050841116) (lf 3288473609) (lf 3288473609)) (lf 90673421238059478307651620) (lf 1794259) (lf 16712007896)) (node (node (lf 5973155861) (lf 12214517814) (lf 5973155861) (lf 5973155861)) (lf 12148170915) (lf 139103322218701) (lf 3178765)) (node (node (lf 6509830175) (lf 2031702) (lf 6509830175) (lf 6509830175)) (lf 33538661785629) (lf 13134568224772871192612) (lf 3277119))) (node (node (node (lf 1368199) (lf 3473789) (lf 1368199) (lf 1368199)) (lf 127005875314855) (lf 1925325) (lf 110621361574202983892762670)) (node (node (lf 1812127763) (lf 102265856147496) (lf 1812127763) (lf 1812127763)) (lf 1062946280693858444) (lf 52232641372183) (lf 17114816747)) (node (node (lf 102814874558611) (lf 16644522042) (lf 102814874558611) (lf 102814874558611)) (lf 93091568025198314593222676) (lf 105785658228184424664121374) (lf 3473689)) (node (node (lf 6644097059) (lf 17047683198) (lf 6644097059) (lf 6644097059)) (lf 106115691405495) (lf 13208400242012121219142) (lf 3195211))) (node (node (node (lf 42334217805837) (lf 12080021511) (lf 42334217805837) (lf 42334217805837)) (lf 97318121824421) (lf 14027432077) (lf 958563)) (node (node (lf 1946329093) (lf 12886310956) (lf 1946329093) (lf 1946329093)) (lf 12819226791) (lf 6241869907) (lf 16980590812)) (node (node (lf 88521223397525) (lf 1695939) (lf 88521223397525) (lf 88521223397525)) (lf 93696104730989123407757334) (lf 12986944728738600517664) (lf 3375401)) (node (lf 29140078370853) (lf 9371810785588483047582) (lf 128108541542568) (lf 3211615)))) (node (node (node (node (lf 873787397950718084) (lf 3408231) (lf 873787397950718084) (lf 873787397950718084)) (lf 99517145063557) (lf 6778560517) (lf 8389501029)) (node (node (lf 1433745) (lf 15435874311) (lf 1433745) (lf 1433745)) (lf 129204361732267) (lf 794705) (lf 8389566565)) (node (node (lf 100615985488019) (lf 123157382692916) (lf 100615985488019) (lf 100615985488019)) (lf 1466419) (lf 68725987057693) (lf 3252619)) (node (node (lf 10805829783) (lf 15302516836) (lf 10805829783) (lf 10805829783)) (lf 138001260044443) (lf 15772459235) (lf 3522869))) (node (node (node (lf 13221601413) (lf 3359091) (lf 13221601413) (lf 13221601413)) (lf 30239724216359) (lf 1477229061658427460) (lf 1135037413930598604)) (node (node (lf 5436219409) (lf 10469629980) (lf 5436219409) (lf 5436219409)) (lf 95119232770189) (lf 14564352149) (lf 8389615723)) (node (node (lf 10330573028833030750228) (lf 16644489270) (lf 10330573028833030750228) (lf 10330573028833030750228)) (lf 12282388627) (lf 16980353181) (lf 3211535)) (node (node (lf 10625756950164884652048) (lf 126458870415456) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 11658900734477227884572) (lf 130307766132963) (lf 3178821))) (node (node (node (lf 73733) (lf 3383707) (lf 73733) (lf 73733)) (lf 6715398561535624495238) (lf 1925315) (lf 1076488969238724782)) (node (node (lf 10403094675) (lf 11274936360) (lf 10403094675) (lf 10403094675)) (lf 7449485359) (lf 103367511432038939215151126) (lf 16846119099)) (node (node (lf 120409073868947) (lf 1597632) (lf 120409073868947) (lf 120409073868947)) (lf 99517749035156) (lf 140202699612319) (lf 3326235)) (node (lf 12013838499) (lf 106115691372719) (lf 128108608643239) (lf 3342667))) (node (node (node (lf 86321394720901) (lf 12482723847) (lf 86321394720901) (lf 86321394720901)) (lf 128104447385737) (lf 15906611405) (lf 974947)) (node (node (lf 99516339626131) (lf 13892943916) (lf 99516339626131) (lf 99516339626131)) (lf 1450033) (lf 6376087579) (lf 69826438225983)) (node (node (lf 720662262378037388) (lf 15033983072) (lf 720662262378037388) (lf 720662262378037388)) (lf 100617260679318) (lf 123710025212121) (lf 3506473)) (node (lf 55528894308389) (lf 12953567392) (lf 7315742763) (lf 3375457)))) (node (node (node (node (lf 1409392645) (lf 3539303) (lf 1409392645) (lf 1409392645)) (lf 125906229502117) (lf 125907840311429) (lf 8389500973)) (node (node (lf 1433759) (lf 16912449543) (lf 1433759) (lf 1433759)) (lf 102816082649251) (lf 123709085556881) (lf 8523800663)) (node (node (lf 3825393685) (lf 138550545711156) (lf 3825393685) (lf 3825393685)) (lf 3557187603) (lf 15101305051) (lf 3350935)) (node (node (lf 12819095707) (lf 2031823) (lf 12819095707) (lf 12819095707)) (lf 1126004372998013082) (lf 15772442787) (lf 3473719))) (node (node (node (lf 7231862348606289805445) (lf 3252619) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628540203047) (lf 1477229061658411016) (lf 1135037413527748780)) (node (node (lf 14026940557) (lf 125354795368476) (lf 14026940557) (lf 14026940557)) (lf 130304007577765) (lf 14832836757) (lf 8523833435)) (node (node (lf 1269787) (lf 12482797626) (lf 1269787) (lf 1269787)) (lf 1482805) (lf 53332690034775) (lf 3326223)) (node (node (lf 123708011454621) (lf 126459138850916) (lf 123708011454621) (lf 123708011454621)) (lf 69823216705591) (lf 128108474179749) (lf 3342663))) (node (node (node (lf 335881) (lf 3506559) (lf 335881) (lf 335881)) (lf 22542605918217) (lf 6241787981) (lf 7315529777)) (node (node (lf 14161207443) (lf 125355600674856) (lf 14161207443) (lf 14161207443)) (lf 7449600047) (lf 6510288983) (lf 14020088513050675347516)) (node (node (lf 1286173) (lf 15033958496) (lf 1286173) (lf 1286173)) (lf 34638441930791) (lf 53332690051161) (lf 3522845)) (node (lf 8338730055520019054755) (lf 140200686117023) (lf 1071984270166999206) (lf 3408215))) (node (node (node (lf 112711552868493) (lf 1597447) (lf 112711552868493) (lf 112711552868493)) (lf 1044928033423917192) (lf 663631) (lf 1007667)) (node (node (lf 10537312389) (lf 126455380754476) (lf 10537312389) (lf 10537312389)) (lf 3288703017) (lf 16846135515) (lf 14093884496544365527102)) (node (node (lf 990879889489035404) (lf 15436636262) (lf 990879889489035404) (lf 990879889489035404)) (lf 3825655861) (lf 1013431976714764448) (lf 3326251)) (node (lf 55528357404677) (lf 1597507) (lf 15906726115) (lf 3490145))))) (node (node (node (node (node (lf 1335429) (lf 3375461) (lf 1335429) (lf 1335429)) (lf 125905424130211) (lf 1614019) (lf 9224444023324234498218)) (node (node (lf 647185) (lf 1695879) (lf 647185) (lf 647185)) (lf 32438613270563) (lf 1695943) (lf 2056419)) (node (node (lf 3691175955) (lf 102266661453876) (lf 3691175955) (lf 3691175955)) (lf 106114751783085) (lf 9224371956933029675162) (lf 140204511576254)) (node (node (lf 2080595991) (lf 17046683715) (lf 2080595991) (lf 2080595991)) (lf 94902964506261946789871642) (lf 6913040483) (lf 3178801))) (node (node (node (lf 4630814725) (lf 3375473) (lf 4630814725) (lf 4630814725)) (lf 8412490009117514285188) (lf 98531217821735768159698950) (lf 139104127639781)) (node (node (lf 1140957193) (lf 94568469331996) (lf 1140957193) (lf 1140957193)) (lf 1053944579064422562) (lf 5839151123) (lf 16712007896)) (node (node (lf 3825475605) (lf 13087719478) (lf 3825475605) (lf 3825475605)) (lf 3959840787) (lf 15101305037) (lf 3514795)) (node (node (lf 1318945) (lf 15033172054) (lf 1318945) (lf 1318945)) (lf 33539064438813) (lf 64328208785445) (lf 3506491))) (node (node (node (lf 581639) (lf 3391869) (lf 581639) (lf 581639)) (lf 127004935774371) (lf 1695949) (lf 7449927727)) (node (node (lf 1543675923) (lf 94569274638376) (lf 1543675923) (lf 1543675923)) (lf 8707655931444491223180) (lf 118761350267028) (lf 16980599019)) (node (node (lf 87421711769747) (lf 123157785346106) (lf 87421711769747) (lf 87421711769747)) (lf 93091568025198314593337364) (lf 69825364451415) (lf 3375385)) (node (node (lf 2617548835) (lf 138553901154406) (lf 2617548835) (lf 2617548835)) (lf 11732412989545260630046) (lf 1062975421309026468) (lf 3490121))) (node (node (node (lf 1155085) (lf 11275395112) (lf 1155085) (lf 1155085)) (lf 10920724715757726105608) (lf 14027432133) (lf 202317387923504)) (node (node (lf 1946329107) (lf 98967589650476) (lf 1946329107) (lf 1946329107)) (lf 11745452199) (lf 16644833497) (lf 139105067180253)) (node (node (lf 51131384602653) (lf 17047224446) (lf 51131384602653) (lf 51131384602653)) (lf 93696104730989123407855654) (lf 53332555735073) (lf 3211559)) (node (lf 29140078338083) (lf 140200551866527) (lf 128108608659625) (lf 3359067)))) (node (node (node (node (lf 1335443) (lf 3506533) (lf 1335443) (lf 1335443)) (lf 99517413531813) (lf 1613893) (lf 7315742765)) (node (node (lf 9961593105864873607174) (lf 15033491552) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 10994736881380318601250) (lf 6510223437) (lf 1859763)) (node (node (lf 5838921751) (lf 12080242740) (lf 5838921751) (lf 5838921751)) (lf 106114751766673) (lf 68725718605853) (lf 3187075)) (node (node (lf 6375858207) (lf 15033172047) (lf 6375858207) (lf 6375858207)) (lf 94905178115550791936065562) (lf 6913024035) (lf 3424565))) (node (node (node (lf 11074084997) (lf 3482023) (lf 11074084997) (lf 11074084997)) (lf 1368103) (lf 4765294601) (lf 139104127590573)) (node (node (lf 5435957257) (lf 12886179868) (lf 5435957257) (lf 5435957257)) (lf 90673421238059478307602444) (lf 1728659) (lf 16712007896)) (node (node (lf 3825475593) (lf 123157516910646) (lf 3825475593) (lf 3825475593)) (lf 12148170899) (lf 123709890863261) (lf 3244301)) (node (node (lf 2214830097) (lf 16912449622) (lf 2214830097) (lf 2214830097)) (lf 68723570810925) (lf 13134604253569890156580) (lf 3326271))) (node (node (node (lf 1630343) (lf 3506557) (lf 1630343) (lf 1630343)) (lf 100617059360931) (lf 1794255) (lf 140203773485287)) (node (node (lf 5570224147) (lf 12886278184) (lf 5570224147) (lf 5570224147)) (lf 1433647) (lf 65427317907479) (lf 17114816731)) (node (node (lf 120407060603027) (lf 138550948364346) (lf 120407060603027) (lf 120407060603027)) (lf 99517816152213) (lf 105785658223678075989245982) (lf 3490073)) (node (node (lf 87650737709102135901454371) (lf 139654889193596) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115691405487) (lf 13208400242012121219110) (lf 3244363))) (node (node (node (lf 9887797112474236461060) (lf 12080701492) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 128104447402149) (lf 14832738501) (lf 958547)) (node (node (lf 3557007381) (lf 11543273516) (lf 3557007381) (lf 3557007381)) (lf 16040452263) (lf 6241869851) (lf 139105000063196)) (node (node (lf 88521223397517) (lf 704579) (lf 88521223397517) (lf 88521223397517)) (lf 93696104730988573316399126) (lf 12986944728738600452128) (lf 3408169)) (node (lf 24741763391493) (lf 9371806279240076607646) (lf 136355080093864) (lf 3277151)))) (node (node (node (node (lf 1089541) (lf 3424615) (lf 1089541) (lf 1089541)) (lf 125906229469349) (lf 11953940561512599404548) (lf 7315693645)) (node (node (lf 1695889) (lf 15436144742) (lf 1695889) (lf 1695889)) (lf 102815948431523) (lf 6510223377) (lf 8389566517)) (node (node (lf 86871553228934) (lf 125356405981236) (lf 86871553228934) (lf 86871553228934)) (lf 3691421747) (lf 68725718491165) (lf 3285391)) (node (node (lf 12819112095) (lf 15435874383) (lf 12819112095) (lf 12819112095)) (lf 855786745484361882) (lf 15369789603) (lf 3359031))) (node (node (node (lf 11074183301) (lf 3391859) (lf 11074183301) (lf 11074183301)) (lf 56628003282983) (lf 1477224662940811272) (lf 1135037413930598572)) (node (node (lf 82209907429036952849055752) (lf 13892812828) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 130303739125925) (lf 14832787653) (lf 8389615707)) (node (node (lf 10330573028832359645192) (lf 138550679928886) (lf 10330573028832359645192) (lf 10330573028832359645192)) (lf 12550824099) (lf 139103053652125) (lf 3244303)) (node (node (lf 106113677910173) (lf 16644833376) (lf 106113677910173) (lf 106113677910173)) (lf 1564735) (lf 128108474425509) (lf 3227973))) (node (node (node (lf 2751602697) (lf 3408255) (lf 2751602697) (lf 2751602697)) (lf 8486285992611741450374) (lf 1925339) (lf 1144045712696787118)) (node (node (lf 12013707411) (lf 13892911144) (lf 12013707411) (lf 12013707411)) (lf 7449468971) (lf 103367511405016791359471638) (lf 9372081034554964132026)) (node (node (lf 837756402579759250) (lf 1572943) (lf 837756402579759250) (lf 837756402579759250)) (lf 99517749035156) (lf 1008928926708908190) (lf 3375389)) (node (lf 15235063971) (lf 106115691372703) (lf 131407277777063) (lf 3227987))) (node (node (node (lf 95117487743109) (lf 12483354682) (lf 95117487743109) (lf 95117487743109)) (lf 792726454291169416) (lf 14832738445) (lf 974899)) (node (node (lf 10537312403) (lf 11543429164) (lf 10537312403) (lf 10537312403)) (lf 3288719405) (lf 6107586587) (lf 14093884496544902529118)) (node (node (lf 990879889489084564) (lf 15301640259) (lf 990879889489084564) (lf 990879889489084564)) (lf 104465886920854) (lf 123710025179345) (lf 3522857)) (node (lf 55528088969221) (lf 106115624206496) (lf 7449960491) (lf 3408225)))) (node (node (node (node (lf 2483134469) (lf 3441003) (lf 2483134469) (lf 2483134469)) (lf 125905692565637) (lf 15369543813) (lf 7315497005)) (node (node (lf 1695903) (lf 16912539772) (lf 1695903) (lf 1695903)) (lf 129205167022243) (lf 123159329751244) (lf 8523800631)) (node (node (lf 2214780937) (lf 139650057355316) (lf 2214780937) (lf 2214780937)) (lf 3959873587) (lf 139103322218715) (lf 3375365)) (node (node (lf 14966579355) (lf 16912449615) (lf 14966579355) (lf 14966579355)) (lf 1126002723126591642) (lf 8634112179769926238370) (lf 3506487))) (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (lf 88858040197222780681601030) (lf 647245) (lf 1957999)) (node (node (lf 10805715081) (lf 126454307012636) (lf 10805715081) (lf 10805715081)) (lf 130304007577741) (lf 14564237461) (lf 8523833403)) (node (node (lf 32437673631771) (lf 13087752250) (lf 32437673631771) (lf 32437673631771)) (lf 33538930286629) (lf 69825498701915) (lf 3490065)) (node (node (lf 123708011454609) (lf 16644866148) (lf 123708011454609) (lf 123708011454609)) (lf 69823216705583) (lf 130307497435301) (lf 3375433))) (node (node (node (lf 92918464454789) (lf 3539327) (lf 92918464454789) (lf 92918464454789)) (lf 31339370061863) (lf 6241755205) (lf 202317522370640)) (node (node (lf 12013756563) (lf 126455112319016) (lf 12013756563) (lf 12013756563)) (lf 11879702699) (lf 6510288983) (lf 14020088513050675216444)) (node (node (lf 18143888236565) (lf 15302393956) (lf 18143888236565) (lf 18143888236565)) (lf 34638441930775) (lf 53332690051153) (lf 3440927)) (node (lf 1351717) (lf 105015911309487) (lf 1044962122311188646) (lf 3424599))) (node (node (node (lf 95118293049477) (lf 1105987) (lf 95118293049477) (lf 95118293049477)) (lf 1044931881915957384) (lf 647239) (lf 811091)) (node (node (lf 12147990677) (lf 16644407340) (lf 12147990677) (lf 12147990677)) (lf 3288702993) (lf 14832853147) (lf 14093884494345342271550)) (node (node (lf 1302559) (lf 2031683) (lf 1302559) (lf 1302559)) (lf 3825655849) (lf 1013431976714698912) (lf 3391789)) (node (lf 55528894275589) (lf 565315) (lf 15906726059) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7d459cc317069128061d28a00950308bc1ba477395021dca59bc25114a52c5e2f58b16966b1b74599ca430ccd2cbe1228a529633043c3528368962f18544e14b0d83760f42580c4250ba12bee1f88aa9861e0c1c05149db8606276c0474a91836215ca406ca91101929be2718b0c93cf139435549d789c62c023a8c6950c2a1b723a5c83f0e951cae395875093a71b1445189890d16274c47289e713ae247a4f3c6c5131226944e689d311ca2c642f589c30bd227242c386c70d9625445548afb13ce29ba39ac735011d279e34c86cb0d8a254418c89a50d8e26244f38aa90d1218243198471120613240fd80e5164e16aa4e9c6c5139a274c4d286c71312279c55486cb12a2228c344825b166618b423889c30986132426d80e5085201744b38b17123e2bec5974b178d8a269445189890d8e1a2c34380f9020200541a886a903a22c5c2f64b338d8a26244d28a6e966327743e04b2f863207d41c08343165b1e3409d4b198d8a2c62595c4251653161c2e64b2793da0d2a592c0ff06a5274e36286c70d921b2c4c489a51552279c4e989bb034e2c9427289cc93a7069c4d28989036223144b389d307ea11e40bc819d02fa03540ad4b258d12160c23384c29647067c0ad4b2181020b2a392c7250ee52c7e16f82a2963b09341b84b1b83a2294a58cc6a9139911a623584690de12c5e2f1865705ca0bc41f94b15834e0edc1fa4771907e1dc2589c68b1623085c1a84b0f843a0d5a586c4950ae51f3e3e78444961704ec584c773105e1d32583c5b3160b20243b74b038d5627324e9c9d30de12c060d8805d02752bfe2f385c295fb02040be4afb934a26241d183a1118a240c4e986330de12be6122837095ef10642e347eb83de09aa3e8c7eb0e2f111438b87d095eb08d41dc836695e70b9c0ec82a68e9f1ffc3a747238f1e1e44391872510962034578c6e315df19e42d54aed87420c6450a4aeb892a10ea574c6a304720d9a573c10f13612b9604a830f07de0fe2506c3f307f60f745064ae38b5619e436e4a958d2a2a52570c23904c52b7e1cc83970daa066c0ac4add8472099a568c52115a11f6e42a87da845b0cc41e6839a844b0894003822c95b71a5c1d7834495b313fc0ac4ad78e7220943d64ad583322b4e06180a295a312b42644acf8432107c2e24a1f943e1e8a566c9f710892b2e30186928f97030c17280a28e1f1c3c3e584449593161c2d54ac790861c42562c49b0ccd2b0e35986dc95830c641d2834b157f280c36e4abd907e212a37fc5fb0cae0bc4175839884bb09740e3823e8dfb1bfc33986fc95771afc1c44ab98cee19f437d4ab793da0d1255ac91b03ea26fa559c69f077a0da2558c67d0dbd0f863ad80a302920f841cd475b85261d6a557c6450cbd1f363e684448eb70f7c1cc47278e4e1d6a1f3c3e507ce028a556c297073d0f461e783d09557150437d4aa383262a361cd839f032e2a8a390c72115192aa636386c908b12a9e429884494b70f6c1ee80a29027296c4094aa5879a0dca551c2e901452a862c985c0953f08241ab4a9d84120d4254dc3eb06e52a66238846f0dd12a5e36286e8952b1acc31186dc95271ae436f4a7f855e29fc36e4a91905e2132547c3d90e092a363fb857287a30f440514a8b84922a261ea8376950f1d6c3ff884e950b0b8c0cb80a295070c24124827e95031c943c8475d8e561d7253fc84d0f0720bc3c14a7d8612028a53dc6670b6629e641488099092202253bc20506a129d6196835094e712b42624a718e461fe2537c6eb0de21b1c4f3477f90921dfa536c30b041e09da535c62f0dd51de6421877894d30cac1a840e3895e038a405c83f101524fe49f88770029299e2f286a694cb214c3fa4a63865e0d4a530c36b14bf27dc3b64a5d833e05623d0c53b0f42135439587e494b721544134a59877a1bea52bc1350f2f1e5c42a874694ab023c222873510861f32529c37106ea068408b4a518d1a12cc2e24a4b89ca292a527c5350dd9293636286ea949714a42624a498bca1aa23fec7ff0ff9291e2b68a45908e21243fb4a4393fa20a2520c6610dee28fe4298826947b0cbc07c8352902f20fc40b4a3b8e561e8251cc5eb0b8528de403885390aa214a4ebc35106a603e44eb4a3586520dca519c6cb0d2528c62c985e70bb928be2a0856c945b14d43774a2b90b21e6e41f879a94532164513c83f0fbd28962568692944708e42e747958e561e523c6c78d10921d22510c3d90e0d287e42a8844906b20d43424a1d81fe0d5a50dc6a30b9e1a041b54a1980f20b3239ec7bd0e3b023c38e873c942f01e40514a1583da0d12509c3af142307ec1a24a0f83b20962506c1bb0145282e0dc81bf014528260728352940f07d41a24a0586321b8c1a38a0393c6212a500c319068d27fe16682c903a60a9a4fec849108d27ee40389f990aa204a4fbc8550f2d27d6002800f044d27ce0b5816900d6050409f89f18002023c38888430e691c5626d86aa80e305ac0b4807102821cbc389c0010e2a1c4a4f7c5ab13db1e444f5c82f101927a618b834693cf1484298845893cb00042228713107a1f3a4f1c7230f1d278635c86dc93bf1e5c1b449dd90921e324edc73310821e1a4ecc20f06a1275e10282150029115622a801493ab1a9408784df09ad274e292853708b1274611e86470b9d124e24985130ae5) (ReplayFast.packedGroup 6 0x1a7c1b34be580f20b0a5f1c68909892f8632785990c0d2f7e1fe87cd13e12ee618583f09697107c01d863505992b0614b8bc500252a8e19c8bb90021283e18b8881068e27743cc49898b2a1a4a4c2c339066e114a4c0c1510daa08b24bec31b063a1c4a4bcc97108ee0b244bac473099125c623a8471099125b619883e312d71b441cc4955860e0c3c48640e38672038a493c61511b924361e880a302920e5a478c337073d234e34484c691671a442644887914a07d445e4881862e0da243ec31706cd21560aa845290931a4419b8843880e1322420c959053600244ac8297053620fe008881e907b1ae4560483b81322a8a00ac88f002920be44f882e905b226c416482190e6208240fc87b103d206643788189007222c40147ff912e1ffa3f8c8630fe11f9e44987e68fc7228c3f147d990ce1f623ebc86b0fad20e63648b4a88b3221c22c47cd910a1f323d8c03f0f611026027840887fb21fc1fe4837809a283a214c487085110ae243842a8fa7221c3e9442788fe1004213445991021162009c01308b1002600484588023004422c401592ea0052417c985002920b64c080149043249c00a481f92aa005240cc90d0029200e4b880148fff25f400a47f1916600523f3c97900291f8e4c480148fb3234c00a47d791e200523e9c96d00291f364b580148f6321f400a445388a60052204c40900290ff61fe80148817102c00a444988920052203c4070029103620680148e371ec438d47af8f621eba3bec7b10ef91dae3d8876a8eab1ec43aa47318f621cc2222c7f10889023e3f8808e80031fc400044ab907a12aa3b4c83d0ed11eee41e87ba8f67210c3e6471190861c42394c8410e5103463d980d080531ecc01447778f661dda3c2c7b30f091f0e41f87c28e7f212439f41cf9092073a3d2c8490f4902de3ff80b68f8f1ffc3f147c58ffe1f1a3b1c82f10591d7e41788188e8720bc3e244f990aa13e2399c8550e651a1641c86848e8320ec342473f906e1a122fcc81f0bf11cee41085f88b23200c2c844f98fce13e2255c7d709551cde3ec84aa888b1f4c22241cf8ec6073a0c8c75f032103463a180d08e671d0406840b78e7e02da047c73b011d1ca6399808e8e3f1cdc04740298e5200a238cc71f0051000638c80008e371c6c00049f3874e27ca5b7c6a116dd2cf60218b3c95cb024c57243e186620f825a0c40516811c8e34a87228dff122c37f4ac18d2e2b02551c09f15452dee198837293a31a8c4e84a138d2a284a5a8c69716f52d2e2568b50968f1a5c5a54a018d2e280212ec04104b91d6e198875a953f0cb454f4ab3863e2aca121c045048508fe022823e8483011412044ab880612aa2c8c4050b211936241864c8a9f12042a7454b8902152a2a6c4810a99105e1ff8416884f011c21341138086044a56ac049168d1f2e24587ca953b122456a44a1865a2a72030c04900c101960248064890b1214250449f890a127a08bc04b022d283e1738a0e84af013412b46558916195212ac04d04a9096602682588843101c21046538916194a32bc48b0cad167e206859e8ab312242ac45578912155a214c409085110ae204842a80c701240314b8185d62e025b5c04916d52f763228bdb8b0e173a5ecc3d907f12b1e08784d4873b0e74047474580022b1c3a24bd7863a0c6c0f9871297ab1be433082f90dee19840c783010e731ce41e34bd3821e2512388c71100012f4615382c280bf017c13b4bcf8cbe199c321830114a91ea63d987a88f4721543d14a8581862a125e6c59703b92f2e34085aa979311ac062483590aa20d2402c0010b221c6c3d88804978f0a5c1cc4bc58da60e6214cc29903b92f0e3458706978313f427d870688ef11d423b82c8977f012c0268378977b1a2c1b84abd92862af25ddc33117731b4c14d8398976f05c41fb4bb58da617ec3824bb387620e944564bb187a61c222a4c5490a8e29523b0c08f0e6621043b04baf842617225d6c09501260fba5d5c64f0e09277e1db885513bd2ea635986de95af17fc161476590861d92412c2f906020f261e4873995ae023a1cec8250e710e5e1ce868b072d2e9e0fa88fa974b0c5c5744ba3928e25442a0894497430f4c1fb4b9f834e0fda5ceca5b01460c1c1fb4b9b86922e663b982628f1f1acc3c74b97820a13525cac3d707aa028a5c9c48b091224ac46b89990e120edc5744b45968a1c8c1a24b9183f607b446e4b8f862e28525c6c31114f92e2e384870709161a2c3018371049a19525c4c6750b552e1e198839a970b12543334b838b26176a55ec87701451e3e3c78abd0dbd2e0630282a096ff080c14b82c296fb0a5c0ee4b7b86320e941a54b79894a14f42694b778d661bea386c8410e1a00023dbc83d0f6d2dd6087813696e7041426b4b718b361a4a5b7c425086a134c538c7db0f7d1f7e53887de908f26c435289388e431c844234b6d86160fca5b5c0bf005a01825b4cb190f2e04e25b3c9f910892d9629a8b6389ce132a5b0c6b916bf145436f4b5d81de2d523eac7d508892ac63388ab096b70cac1ab4b5983ea09aa5abc58715c22c142d54b5582761e341a34b53862e0daa5a8c5210a0d2d3e24b843a969b1b4c1164b4b874a2a4a5a4c3550d22131a5a3c03100c12d1634a867d0d021b8c5a1c80d0b552d062c6858f13c92cfe18b8ada967b042c08389f09677)) (q (ReplayFast.packedGroup 6 0x1aaa6accd4f120e1a5c4a7894315a2355c6ac85311816357636386ea9ab7082c10f84549ab3132434486e89aaf250c313862d18152fde338866f0cd208e42128bf69aab164c2ef4d4d928e136c6a64d538d2213126a8c5311815353e1a98359147a0754110893e958f19bc334894517462b1a6a6cba30ad9352e26485bf0ddd352649086b9126d351e49d83ab19d20ea44578cf999f223b26a2c2ed05de1c1269fc2e71a7d350e34c81ff06912f1e19b8bc69a830ce40a6839a9a7f07641504d3d841e29a269dc32906e12a961988aa49a73172c2f64d378ebe1e7269ac4c3098a00e421048d391a611bc5f1405380a603b409d4cf38cfa1be2308c61119e534ce25284a713c930461998335080d2d5e086810913e10c8619083230e212b860f88ae116ae1db43388c109a631b6c35a86b70fa934be675821d06b21a3c197832d0b8e00e449f4d2d8dee28fe51f865e9a572b0c694ca430cc1349e3a587f89a4b1d8c3334a63927e32dc5314d238c7e1732690ca1503da1e443928adc9a3f34443118d1d93d6213436e4d1b8d3a150437b4d198dba290c32f4d178d2e18540fa86dd14060d12634c69d0fb6214c2698c690ded34561bf8cfa9a27280c5a34d118c46317a687c5df0bb6343617782549a170e2c06685f587120e2c2fa81450eaa1f52684c53b09a5341e30e82fd16692fde5fb836a9a0b0d4c1ac832f065a087411087d69a0722ac07d88209a030ca41aa4caf88fa11fc6578c33087533fe1bf892299fb0cbc196882c99f70ef418f8c4514562c6264ac4950db6212c426884f0f861d8c3fe8aeb0cce197c2b482f90602191464a4cf9865230fc1a980370412312267bcb9507e933d618f83bd15d228ac62043bb87760ee438f4a19861e2862679c58918bd33c61fa83fb061e296a57ac31f15e9332e18f810b199533be33f85d099db1f3c2c58712996b0d441ac832f065a32d2675c21d06a10e4618f839099d30e944844ce7877a1be21c8c3bd072133960d6810b02711f4632186f88a331f4428c4ce387b20dca670c1870715337e30d86da99bb0cbc4104cdb88fa120c32f4cb98b1632e266cc6410b99335e3ed84d68fd7014c3f541e183c208c41314cd586ce2ff41b44cd38b2e171a668c05303ee09aa667c26b038e09a2666c24304d1332e1dd83689993208c3264cc786520f641b84cc59342004c0048011105d330e36386c918450bee17d826a9983015c0d7813a997f08bc2e74cbd8d8e1b24612483f907e23b265dc3c507861cd265cc1e50b5532de07a8cb581f624fa659cc9f063e2492658c32906a532be23e84830cc932b63fe85709957102c206869299530be416c82dd04c616943304ca785f2199433382db0b4a098a652c47d090215c2651c7110ecd321e31786ee8e8b1afc0c28761026902de0d980b682271d1408947618d7e063464341858306061437d41b58ec206d2650c48309021bda64fc403080a20d205bc057060202da64ec6bf0a8a321a64dc6bf077e192437c4c9391ae324a64cc63f0bb9325e10d8358992b151439e4c938012004c00887d899230f641fa4c8f8ed2090a646c7630f21322e322869b0ded322630585890b55321e1e086fa990b0b6c1214a418c8a2902641c07d13fd320634e89ac98ff28fc3304c7d85e2195a63dc6c70c4e1bba63cc63f0e0931de1fd83f507ae2aa263ac3b7188131ce3c887250709308e4ac8c2298e3178c4cc4c078012301a5d3c1ed174d31be0218041026d31b63b9826a98d707b41c24c69884618fc2ed4b0b87022c2c5ac4c6790121f02632c8110b5d318e3bb872b18b92c6e354832910ee303458d4c618c5a189c612c9111849317e0f885aa98bb0ca4135826903be08bc1aa837501ca041409b4c5b8bf6195262cc37106ea068462bc0d3022d31564958013001200444104c5389aa31463ed8746989f20242d54c4d94f21982625c7fd1061312607a881e988f0bf44764c458d7e2aaa621c5930bca170a620c6bf186930fe1948350987b176c2ef82ef0cad30ee37b8a2909a529ee17e8619092a29ea61cc2e50ca92c6e1a986f106a200dc2dd8227001e2c6a61bc1df06a12aae34e8aaa986b1a6c32286f897eb1e4c3a78bf498671f0c4154c318b0e1742617c22f04cd302e0048c0a985b1b243764c0180123002607c99d11fe305460747338a7e151452a44a980ae06cc09d438580ba09aa036c3bb07721c7438f831f055e0ab4036806b070a0a1c14487d50e262cf425487329857014c133406985f601a41574c138012304a614c2fd04d5309e4e986ec984b004c00880091031308e00980110012207a610c7770f9120fe37686c90de218cc3158959182a004c41f4c1f983604ea60ec69f046a19241b38a2b0df130364a18c0c98371d0c3a64c0d982a303260cc32f01ea0d4a60bc5f7000300043bd828c982b1bb437886c70d9218cc0044c138022004c3eb4c1193ee2ba2607c6ed0de21b1c36486331801303637686f10d8e1b243198c0b8026004449f4c0980ba2baa603c01300221fc2602c05d09c62baa5fec23517f9300e3f7854a9803004c008882c97ff0a144f84bfd84622cf25fdc6090de12fe609b879715652fde3cf87c709ad2fd602e813697e70bf43334bf18cce2fbe3b8882a8e7b11fc39e842697db17ec32b4beb81260c4a05bc497016d2fa60f8826a97cf) (ReplayFast.packedGroup 6 0xdc41ec893a9ad321dc6b780f91ad137ae39a871f0e2225f407483469bc718540fa8b590ede27744048ddf97960d126a6c6151b21304649d894310ee35346ef8d4d0d5613944a3894509b6378c2da894f0d4e30444a883d907f20bd424a861d0cce2cd44138833106219f433986b10cf61f6c3ca87fd0e0e14ec6d784d5024204641a34a9b8d16068c54d4d4d9a9a23ac608895107b237aa608c6ab09ca251c4a286a91bc616d44a786b30d4e12546088d07119937ae35584e510ee37a65e183f30f96379e5478de58e121b3c2ab4d4d834e1aac27289471bc616d44a7894310ee36c445685151a9a0f641f98aa9178706540cc8bc29a9b13946a64de38b6a253c4a1887717660ebc49d88eb1bc331dc6d8c1bb036e2e546d84b3396661b926efcc7711d5377633c86da9bb731dc1f981bb172932fe31f8cbe9bb307d41314c118b6a253c35385e90bd6252c5b389488a8f12942a3869d0c8a109461d44b3896630443494dd7881e13226eac60d0d6a1b726e9c6490c8629525ebc34d17ae0d1a523ca470dbd35362da894f12a21acc3538d4d1ba3291436f4dcf805a00dc13e4dcd806200ec13e4d818b6a253c30a869d0bd2252c2c38495084a36026e5c5eb042609e26e4c495155d371e108807f059a0b0c2ff82a69a5f16d44a786090c3a18544758d2f12912b562f485e0943317ac18582130502286456a85c89b8b185459a4dc380b612646e08c330cc92d9e30a8b2b16ce2b0a6e0c425087536fe36d8a450ad136f63ef84d296531a6c3228b2896571a743228b2a9b7718544a44db9987e241a5e1cbc306e536de199825106f136d66b084d89b6732441ec81b71b632aa41f94daf892a15c22dac5b51275295e52b88809b1f1e7c3cd87c710b2363a65bc1ed04d51cb665b83528e531ca4396806e95030c545404dab8d7636aa6d6c645186a1bf435d87329b571af452a4da98a821ccc39e84110869369e53285709b4b215c42e885b10121f143b185af087a19946d1c1df00a2368617a82769b3f134c6cec67f0b99366e2cc86929b331af437b4d97821e365626f8b190d0613526c9c0ef13ad36460fa8ac89b1f135433d8aaa9b1b108c26c4d8b8bd21aa26c4c53b0e05361e24a86649b0b18643304d75862e281a6b8c6c9181b14843764b1b981a23aa2dac9e7128e1a9c43b86a9128a137c6ba8d7111d618242da89491636252c2f488cd05fa07c402e84951aa2248433388330eee0e141328381045e241c51e832914a5360e4e98a8e9aa3043c1bf8a4b04d6069c3b6876f07ea27dc40483b70b561a0458c4b1b8d5216d42e58d510bd916d66b885b5163535464a286a11ae2182435489e7128e17ac4a48587092a10946c0895113a61bb42908d510bf61c0c38283dd0aad36063228aaf1027204c2e64d7f87b619526becd390d5133de2e6881b102e1f1c42c84d30cf6346a53ecd7b19ee2e540db8a7d07e535ee0dd8d7986220fea3cbc36b0f2e04da6bbc42509a5355e17e838495332044512c77707091e8641a878a8d4f35dc48386970d32253c4a486a70f421a1c2da85951aa21ba23d0c9070d32252435386971636253a353c9070d32252434b894f144a2a6446687a11af2355c31784ad0d9223ac0f682fd0d4e1a4c06b893f083e00dc2e246a78d32252454c88cd070225342c986a71296136c2728945128e109402e838518422baa6bcc9070d32252434b894f1af216546a886f09af31e845128699129235e449f80d701b21a5c4a789430b821a4c20c86c90d8e302a6bcc41f006e17226bbca250f4235be07c8101127d28964a68a25129e1a5c34a890712920cb4106869706a2241a6b5c32d041a0d42512cd6f144a241c34c89490b2e2c6e6b885bb0c4e35ac6a886ec944b0cb46b88d75163625242cb820d1ad628946ab4d759ae230343158d5096371e8407f88ad1532233447582fd03e21aac4a284db09ca12f44a38b1b0362248402e8d7386fe043c5254d718dd61bc43638d509adf1aa44a64c5189aa314409a4d6d847219141b58d370b9d2a6654c894c9ad7250c36486c71aae2bdc6054d69865a2cba54cc7a10d5217ac4a48699120e03e40808a9914ea24fa6a8c9430a4235426b3c6c50d2535960d881349ac70edc3fa8853155535863e3881a9ab328ac61a4d4f8bd61aa25fbc5fb0dd52c2602e8a4b84d62c2409c47a18f42252434c890714961a441a94ac798fe346a54cc215040a24fa525c7a112921a644838695129e250c43b8a9915a213242988c0b149623341a9832f065a0d6410a845494971e844a48699120e292c65889209497253454c84c700ba1e844a48695129e250c56884c90a62302c3638a4b128e14d445681b1128a136c338810f06fe2fdc09c894b0e8e27dc3ed8b19158e0edc5d54a99929a2a643554d238e861fea54cc7a112921a544a784bb185a12ec3d089490d2a253c4a18a9918162dbe36386ec95331e844a48695129e1a644838a990d160d4a3d0c94d10ee353c4838697129e3564207841f1ac212b429086c91496131426d894508521e844a58945084a251c337866d0cd212545b784350a762e8c3df89f91a461c0a3d0c9070d2e253c36486710cde19a443b85930bca177c349822f03b6304419d892101be0df408785070f420daa6b0c9431ab210646058d4f120e1a5c4a786c71aae25343748d5f8976))) (q (q (ReplayFast.packedGroup 6 0x1bda67bc4250d3a13742a08cf70cf219fc61d4e25933a189c3168c0095a7064c5694e2380ba138c09d4e218d961b546624e1d92a20eac4624e1585d20bb40ee4e0d8c5e29326f6c3a707150cee009833a9b7b004400481029b7708e4702433b8022002422c833b195536561ec83f29b0307d418e80e9069134c6286853f0ad934be24a856899db16246764cd78c8a173a65acb4315292ef62878d8097470f645de8a8e96d719441ed8704966f068c2ab4a6385aa0b442e740eb81d60d1a504c1eb0e2521de0fa85b2815f06ec0574875866a0dc2057c1b7014502b605680af0ccd20961ec83f507e62f0c3e5472d89f62f046bf87028e43006c20b46a786ba25322daccef09a50fbe699883486bb2094466893b07de0d744a886a91b761aac26d85b5129e1a9c4a188771c3e0fcc1fd83db14b6069c5058d7b128e22b428a84950e421b92218cd8b061633c4107835106b20fcc1968b6b07b6096413b43ef966e24841f7837d120e24ec41288cd086223ac185820f06a20d64701802d00662e8a218cb3712420fbc1be89070b6a253c1d98431196a22b21aecb3712420fbc396835d0d3e20944668875102a1aa42f485eb1b7a252c5ed89488e5b2cdc490869f0b6a253c3598825119a1aa46de872d154e1be243ac9fd141110c641288cd0b6a253c1d983af115a241c102821514c50fbe1f7887508622114504c6a90e5b16d44a786b3104a23343538dbb0db910c641288cd1b16252c1f785b5129e21d43598a090d4e27e435485eb1b7636f44a48b29086234621f7c825119a37b42da894f104a233449d887507de241c1d78bb311d60c2c1f98e15076e36544a243ef8b6a253c41288cd127621d4359894310ee0fbc17a830b06120c4447580a31a5e0ecc45681b707ea0edc6f943ef8b6a253c41288cd127621d43798a0900a22cdc1f983fb032e0fbc1768a6d04ee23ac10282150766380c39648759412014441288cd166e16d44a7894310ee254443a893b1c3e0fec1f98a5b1af602ec4568bb30766241c475820f174729b46c58837058521d641288cd10ea1aac3548d8b1b76252c59b89210d46136c2da894f0d4e13944a28947021e109424a8b350cce19ec66b882690eb251441288cd0d5217ac4a48d8b1296161c59b89210d4636ec35584db05ea282402886a7021e3814212822f04ee077c2d588070fb637f44fb8a09015a2cdc4908875128234c458c82d307911ad60e383448c271ad430986dc941324ec5d18825119a383443b89431c3e254450483f5076e38843544ba38b6a253c41288cd1c1a21dc4a18e1f12a21acc18588eb06220c2405186a7034e06e40db8947115a387428a83b31746291a70fc3110612296c1fa8a9d0e0e1c243668d8b0ca9383641288cd14122cdc4908e1f13ce251c4a2810f0d520fec6dd81a7092a3832710cb3712421a7c2da894f0d6620944668dbb1b7a31fa70fc4e11289387626f89449c3720345614e19834e0fea70ac1bd07f5282670a8a089c2f03c407487109c2b0bd441288cd166e248449d8945021e137c6c583fb1296069c24a81391c27306c6e04e11876e0fca703c09500c1314e0d6854318a604e2698cb3712421a940858825119a27dc3ed8b19031e362c270894b084a136261bc10f0eda1dd44fb874f186d329e3f6854c986f04e40c18b18904b2094504c9e7128d20962da894f1c0e252c35485e5129218544a284e100ba2cdc490810f0d4a30dc1bf86a710ea24f44a084951c1e32a40d688250f3a213458c836b046a1cd41e486b30a8234b436d86430a1614443d94825928221d459b8921186e25143548e07129617944a485b5129e185465481ad06fe043c02e84e1092a383c353893d0e4a1d0c4f58763087a32e4333840f082a329c20887350e3a1c4425388250e8e211409b8d3101ca03a4284890711662822412c10f0d4a0dfc4fb87db163213542a0882499530dfc087805d09c2125470781390e8e1d343a589f70e4a1d0c3b187f9163210f432f8daf19521bd42a183c89c1f06cc1808e0d8272199c705c7630e9927c611a823113e138266938138986f25144f38b371242043c4a384df166e248418b89070d020c54703894b06fe1a9c524894900ba34bc5048749101230dc2d54a09941204da703cb3712420dfc11c89451c0b1a8c08784e1084a381426b86830cfe0dac69b85d09c0b1a8c3f287e114761d7c1b586810ba1380e196832f127d37e611c8df9186936562da894f0d661bcc59b8921021e1a944a38ba31556217c42e8a3b0f8e3652700c2ed04a937fe1b58dfd8d06135a6fdc6fb14ca15b26fcca2b06d931fe63f86f89867199c619843c9bef039c3894df586420daa6f9cc350c8a31fa6f8c9fd0edd37be5538c349bdb362c4a54c678b52319c21a4d698d6e2de46b486de9b7716d44a785eb1b7536f62f48645129536e62858d818d6e1b7a6b7c6df0dba119428587ce94e329c426c4d6993fa1f72608cdbd0ad114f62a1853d14a92cde6b486a91b0217b4608890719623044483832910ee28f459b8d6e9b0330444838db9041a08744758c11120e0ca46c0872d8e5a22b26c0cd69119a0bf42da894f076636026dccc111b7136066c086ab0b6a253c35384e5128e2cce24a8515166536066088d2f120d35a66a789491822241c35486ab065213944a289471b0225446b48d0104de) (ReplayFast.packedGroup 6 0xe044654e5d84ba259c6c589611c87279c4ae895b19ef191467b4aa7954e31026d3cda71555368e2cd82470bb92cbe0078b2e9b1305340bd4d098fbe1362580c5871601336610a81011a0131e624b843c9893104420a89e483430dd40d08370981b1acc37b4bf786fa24da447c9fb0b9909766a7827304ba257a2bdc8bd01f6397212ec57b04e61aac6c584e504ba38e46248a77147a0d64080881e84bb15ec13986ab09ca185426d8d8b111e25844ae895b0b0e1a8421284951b4639e431f825d19d20d7445bc6d107c61c1212ec5870d42257424a8615084a39e431f86950dba1ac433d87031b120974684488f86521aa461f835304de3a441ba83eb18ad09ce2bd86ab1d0a1394139486392320df449942738d562fdc6c582731322393449789b5111e10c447c88b706ba218c45d8d7b1d1522de1e98e7c90c70ecc35186b9063e218a0e7c31f0b0e1a8c11d828703d217440e788148d0b135c3e386848bf3190414485f890c7161c446898f12e6185434a86dd1a3a211442581e903fa27e441a880b0b5210444d3842519b234ca139c6ab09b6185460682731c8622dc53b8c191cc61f4a139c6ab09b631e430a8c0d0d2a362c3548273115622fc431837d1c3e3a2c45483fb07e6025405f8a7707a609641ae82770d720ea4738427398f21a546bd8e8b10e6225c1be886f04e60f4c1ae86b9075234740ef8e8e84e70fcc1398e8f81fe0d62745ca5b1cfb387c1f94c798c2a30347458e7d18f20fec1f9837d07b621cc05788aa9d17390c47a88b701fe39fe107835898f339fc73e8c791d070fec1f983db015d39fe024804d10d629b44374c799152218c21888a6981b39fc1d583b306ba1b441e98e3f1cfa0fca5fbc4db1a9e224c4ca893106fa245c21888fb0c3a387c1fd83f307b60f4c50580af06ba26cc45e83a91cfd15ee6a78bf7112626544e0857b1a9e257c5fbc6ab1b163a2c7478e8312b6248c5fb84e512b92fde4b085870d8a136c2ad8c0d17ee14ec2ab8db5034a31e26c4c4250d4204740948d8897ef1c1c38182f117ed3a0e4ad8e931d2909764ae8495084a1a842c3835b0fca1f843ca87430ebe370421a85cd0ba20ffc208863f09061904323822f0e0a3a0c1f1855712120d74274869906320d2c3d9876704b93a566c586c50e0e1c0c1f48bf69d27362c4b084250d42161c35584db0a7613944ae84951d2608bc2e8881b0f8a1f1c6e0812309b13a4e3628e83181a155a741c3eb1d0515de2bc857701893a461948e69146a2e2c0d18c569d1f3a2c4b24e8d8f8e203a745cd8b1d0a3a2c1ed83dd1d1a227c4d0893714b60df448e831107f629dc51e80bf04b220bc10a82769d1b1aac6a786c51c7e15ec37686eb00920134439847506fa21bc536863908ae17ec38185750aad36266e087bf0fb627e42e684d90c7e3622593c61903f62c9c5644e8b9d0a3a2c18483f29d17362c74586cd0d9e195438489e70aae06641fa4e8b9b163a2c35584db0e0e1c1429d863f1d1a271c49b8587135e36d63518425021e36d42e64e8d9c7e15ea745c09b113e1b143828bf797ee1952742c3d91d0a3a26025804d06ed3a161ec8e85013a2a2c7348e87866a045a742cb8b09120f643548b8b1b2a0c4413880a31d07068c1bb4e8189c639fe24a8e4e9cfb0c2c4358e1e9cf70ebc0fd834a9cf3204c32f457b8d8a362c3558d4f1c3e293437683fb07e611d42bd819707a60f6473c872d0c7210c419d4e7988ae17ec2ab87029cef1c1438181a50aad39d630486ea9ac3134c6b085cc9b4718542c38845109621344fc87c310161d8c2e8843b1c92199c1178da29ce7081410a840a9ce3077c68e4e6f898e131423784209cdb002c001800d103d39ae025804d06e9393e0d885150ae629143704c49841e085c10a820512ba207c4b0895f11da393c0ef8e491016212c30a86951a3a1b8435c851506ba31244574e6984920fa41b84d1d8c2a3474724427f84f200bc13f4e57842623b2597c333165d2be61998af899df12bc06984c88dcb33bc26b46e18dca19ac37045d9874a0ea447340db81b617620cdc331079a0dcc1b88249048a395c1858311014624340cd8b4d0541399e1178bda958f19145634e65840a08543f14a77865a29da731c0fb1cb139861de8c449cbf1a5430a8d2a9c371a5470d4e5d8fce03d445e4e5b8d960cac1cd4e59842a0d6270dc6151c36392272bc0af07e139061998e409cab1a5c34a89169ca70ef46204e51898a130c07c84069c9f0cbc1d9835301ea22ba726c91506fa24ba624ce39040a08541958c489c970f341f94c4998920d4a724c6950c2a2b22723c69f19761cd42a286fa8cb71acc2a08e471a36196c32c8dbe9c8f215c42e89fd0ffa1b6c32e856897bb1a6c5ee436f8d3a043c1de836f14562aaa722c92d06fa244a71dc69b1c75390e488837d125538e671c89229c830cd440f4e3f891612243814e3d8146296c1fc81990e0d38ee322884513f22f6a1b7c31f077a0dba71cc37d121117660cd81168acb154436787068abb15742b28d2c8ac721343b1884510a6191455785630ded10ae2ec842a9c6f2f2c1a54e358702233a719c8cf06f6248a718c333081138be002800f0451030613c80c104f938b61d8896496bf1acc5af4acb9596195a715c69713ba27f41a2867d0dc5301e45b8c069c5317a43564e278cf6)) (q (ReplayFast.packedGroup 6 0x2cee1bd8b3a90930ce4424405f861a017a39ec0470e7920ee049883a87df0fbc4704be18d9a2f82609c8f51825302e4a18c0a98032674600442b809a10aa710c6d31c41380e1958e029d6305f40bb807f029a1f8a6cec9a500123672757c1d904ad1d0658c8a3b0e813ab63b983449d571ddc1314497892e06cc21d8ea9983604e2753c29b073d3a9631586ea9d47043c26f8d649d43125421a4e9f91ca3a761bf8dba9d3732343334e998d3210540ff85ae9d23109427081350e8e1d243ed89dd09ae19bc1a34d9d934a004c00887e29907306453b8e630fc5119e2338484869b0ca41a9837501ca320a1a1c3430ce20d324a6c42510c71f6c4fc8d9d09ad10a603285d510c60fbc470894d085226fa6d4c335105910a64d6889b085233dc4e28da7849a12ca4a6c94d0a8226b24a6c94d09c621743fe8daf036223044ce889b14fa258a5b2c0fd105925364b18b6511fe32f44a68da7076e31144d64da7997a253435f8c8b138a09341b8868f19021afc64589c511361bdc31f84290bc532f61858e4a96cb12544b18a79138a09345b2894d17130f34198837096cb18640fd849509c61a642ad86bf06320e845b28daf024e32f41a583b70f221bec4f58b8896cb0e8418c861903f61a6440087f70f2a20244fe834b0b662a5407280ef081e272c5b288c0997b0c644b181a7024e0d2c3c8876307e20bd4333405f8422017a2eac0651235169607e80f7103112ce2f38d5487df0e0448d406590c61bcc1f785d50b4a219c0328cad11be17942598a66995b33dc46c433f8d8e189c37540659afa0192033c5ed0d51019646e86991c6a235c468886510ce235424a84e311be0cfc2848b9711c614d429085310d5622946498ddb097a12ec25881b101de1b1c2cc835d0ae61a4c18c83a310020ccc19a87950eba1f641a5816b03be2e4403388c7007a31dc05f8064972f125427186b30c2a1b6c6df884b109a213c2a287c30ec61ff432f85730c8619240d98da8867f1254271833f195a15a42a088d8867f237434c8e35092a138c3fa87f70ff61f6c429880913fa1d8c46c869d0a8232f4471861515860cfc1d285ab06ba19fc5cb8aa4997b23646ed835d188a0edc5fd8e930ccd32b646e8e3511a2219446a849509c632f43e18a2711b232b434e854110b615c43b181ad025e06cc0908da5087a13544718411094a374c37886090cbd369635986150a22142c6e98d2c997b12542718859195b234443288d511b21a742a08571034e06b40d98cad11c6376c1ae83f5076e3112656c5110a16374c6064c83820a04ca541ca8304920c24641802f04f116966c585d507de218c2d2895b0f1333dc4b045a5892a138c35485eb0b4a25ec44b8895132e26ac4cc89bd0d3a150434c8cbd0f1223f40fd8cad138e29f46ed88bf06ba06c407783ad063215c41a58795100132b634c849509c61acc6df83af152a34b4288850b1b8a213c17f87fd1ba6291e0d68dae8f131a644d585410d3a26644cb889712f6125427182a91b4a271c3598dbf148e34b4288850b117e190c32487b303361e241ae83a51b8a2b0c181884f036632b26d2c9ab0a82266444b8a7d1bb622fc5b6835d03620edc35f8da6997b266444b86090c2a18644e388fd16da31dc37886eb076e069c28486b11bf5169624a84e30d36191467b898d111626a434c8cbd135e29f445c80ef1bb60d7435f8319074629e447b8b6d076e1be442f885b1b4a1e543b1834b0b4a2aba53cc6191d1629e45574ddb879a1b2c74c4cbd8d3219143598615155e3464414833f10123922523c697036214541d88a4694a739ac52944b38b2610a42ed8c3d0c0617ec2e0841f096532560278428990702540308a8281830304030827c8bab0fbc2ea88c887bf0cc412483df06e117564898cf71b1624621f7c3ef0d51168e3fe8dae87df0e04488886f10da242402e84e310c60fbc2ea89171caa185464185150b4622a417a82fd1bb6239a2eac3810ba9320e3598495192a15046df45d58bca3a5c48c45a38702242443185a306ba0f3424a84e3122e1854333883107ea244c3fe81a70a8236ba2d1c6b3122221bc24a8e971232292448b8e550c2a168c6e283b70bb20eac1fa8db111510fbe1c0890904b6218c48e8e971232292448b83ef0d161ac43638cbd0d961754641837104a6349431983f307ea030c1894d258a621bc2641c91110de0edc1ea83d7172a168c304861911ce2aa464145d5922221bc17a82fd1d26239c1ea8b950c66320a1f7c38110c6242448e8e97123201742718e910c7e190c73a83ef076e0f341ae86bf0b460bf447386ed0dd611d431585a78a4230922d1c4950cce209c4298aab12250fbe52489171cea12547498c3308223a4c52489171cea199c4198777104e1aac437886d1216243c48984290d3a150474c835d0d7e1754347831506660cd42f18819045e005c13285a70b4607941f745d586e20dcc2ea81050d26128c25884d50dd21f843048d249d330cc411680db06e53a461c0849509c63a4441388310fb6214c3fe89130d3a150468d85710cf6048426a4e9799ee244a74ac5370de13a4e17a83f29d23125473a865e9d171a640fd86191591218e4318e67923639161be893490c71aa473e85e910c633dc7224da58b0e216c6d2875f1ccd3a161f983f5061202ba73ece71120a0dfc4644e7186fa) (ReplayFast.packedGroup 6 0x3134564436586da19dc1b2487d8f22278c4f5884b15c51fbe42b86f88f131e3409a43938d3a244a171cc4d1ae90b06172865683871b2c375417382e62c844e5829705821e241648609001a001c556833715d20b8c5be8393161a05cc0e18e55076e26fc4bf899b1132246c4b1896b079a0f444e68935014a06ec359869f06f60c5c60e88f10f32215c43e88810df61be40c68643073a1c743f78ac10db62144425879510162cec43b8025018e27c2560c18d133625fc27587d50a22043c2a548f193ba27f459d86db01ca14240be4393801a0a5c0b9839302e62f1c0068007155a0a5c3448397158225e40b688f112c50b060068007155a02041608ac096fb091c5be4b0d82e6238257dc6451cbd2bde16482c30c12077c2d548f1852e0e5c0a4800d15f50b8e14b82e3178e00340038aad15821a240b988f1072625e2478c173001a0a5c1cb814902da2bec4b14789801a0a5c0b9839392aa258a171c2c108de0b8c478819d001a05cc1c946ff937e18544e5439392c62aa41fd42e3801a001c55682970582070c0b9833715d22a145f282c303be2c341db839307c623844e282e312c90e4e1db89650726259a237c6cb149d0e4e4e286b3186a215c4048e4912bd0b8e71c890912be248c2378d4c82e7279c0b941c38416285c1654173801a001c55681c315822f1c343833715d20a5c1cb80db0d1205240b9839309b61b443698b2107060b8a2eac20b0c622bda171cc9510f225744ab895312b624244b289670f12125434b869d0a8233dc6db8c3d124617942f4831712be0b8c4678615172e0c0465481ad1b490e4e554897902da0fc2171cc9510f225744ab895312b6242446789670baa01743c484950d2e1a742a08cf71b6e30f449185e5062e043c4af861516b22e5c6c88c371b49070e590833715d20a5c00682c103860bd454282e312aa23c40ce80a3061a0e4c16581df04162574484896512be233c30a838107db0e1424a8bf08727070c00682c1150a23c41c9829712aa0fb44b68e0f066e166c12886fe9d6b1acc55545d59c6a175448f43ed801a18240e1829712aa0bd41db833715d225741f6895a91e30a5c0068007155a05e447885330025285e3148a1687db38e424a8667104e27dc484892307cf0c5c58c41c385820cdc14b800d000e2ab43548be500c60b2416186090b7607440eb85ed1dd2004c2998471038611ac04a8093018a02bc1f3839f0dfe05b41f184cb1db232542f1863f12b6136c0d388cf12ba125432f88330e56248c0878eb487cf0cdc34486d109920fb462b837483870f441f386ff072605e40cb81c28dff1bfc7734ee98bf63b9e64a85e285830a5c0068007155a0cdc040807900260f441f3859d11e21b4c0ce83e107da385417882c10c0d2f9614b800d000e2ab419b820316fe2f9404080130b3a23c470a819d0145383e4ad878992ba1e244b34b21801a001c55686cb0a6a1bbc583c6330c56004a574c2091439285e318801288df0c5c7078ae882e70a5c0068007155a0cdc58381730416165c70a846f0832004c31488f10596067450b446f8b2e082c26185c70a6618a40094173960e0a5c0068007155a39bc23784c30a6605cc478801288df0a5c19b800d000e1084238846f08e62c8416481d7150a05e41c98692960f0a5c0068007155a2f1c56083970d96234c2998081029203fc261840f08e2106459082c903be080c17a8aa9160d3b964f683429dc718542d94b07921225944af88cf1c6a1a5c30a8b0707093b863628edf8dd611d43764edd80b62d3a70bcec1026e385c39a408382ee05ec05d808297cf0ef45f34edb8d2e27744fe8ab1068d3b6671c8ed786560d4a76ac5210a623152769c0f312f93b463c68342955b054436a898515592e760bc807917393b3e18082f90e65352638887670485340e0ae8a3d01fe340c1a9832b19ba248410d82210076085447489311166232c2958535125e24dc6a4869507523b3624a8d0692d70f4c4b54ecb879e0e5a626c6451899340e1ac8351065a340a764c41f11653b1e34a862303e229fa762c20d06ad3b0e03f82cc99bb0cb466e42dd8df60b7437b4ec183663afe02b813891e31b4c4784ebd85260b0a75dc6d502a20e6a5e2c5ff17893ae60dd807502f93ade19683529d6b017409c46d79956115422986d69d6707cc0f187129d23082410d882e96fb0cdc2cd820316f9383e51d8810993308bc64c4dc393a614843744d9180ae383a2b1c69b0ac536061808dc29a430dec6904a7b83e229ea5a5c41b1695125e02c84968e5b1b3c3964d4d8d2e35326bac6991b21336e34c8d8099430dec6ba4b3b8d322cea31ec6d10d9a1b3c60546378c6e113431e406d874e01b25eacca117a92f3e66d8bce9c1f126c7074e3d8d423a4266ac37f19a9378e71f8e3c9ba71a5c6f14d21862e34825a5c0351695125e271849698930ffc6244db589c236d2396c4570e59371e2418dd294af0df452b4dc58d2a371229ec4810a7927c602289f09b2f1a946cb4d6d8d3e35b25abc04316ad290634d8a408a9312042a44d1f8d2a347a61dc69d18752f7e3d88bde8e67120439948638d42218a68ec6951a390dbe35f836e9a67001c6e345478d7a151a201c4031a652b0619b8ac09b030e046c04e7b8d2e39ea597c00d165d2d861d58b6097870fac5e14d758d3235d2688c6951a21)))) (q (q (q (ReplayFast.packedGroup 6 0xebc4764b839a8e259220ec63108392b0607e841b0995107610f841d0b912ab671688ae93b322bc4d2c3a30d4d268620784ca91eb23d4640499d8d16293a01cc4c3007213124ccc5210a62300247ac69d0d3626ac6c588f50d3a23624cac5e90bca23721cac3b1074a23041ca86a691eb23d464048839106275a3c7c78f068925661d28d1691eb1a741c0895911ea256c34f892d1352250e02e894291eb1a7447a89e7134d23d602e84e3132a0e044ac88f507021a7434f86770cd224b44d785351bb622e435380ef03620e8c5aa48f58d3a1a7c33a8669125a26bc4d481f51bb61a9c4cc88f50f2227ac5fd85aa933300ac1d183a10de21bb445c88f70c5618cc36484591bc1265634e895a8b47069c2d149918d8e1b24600498d85fa24424acc959190125a611787910e4a099a4acc69d0d3629244d5494383ea19d433986770cd2185468b85ab074a20443538777185e2e22297c10515490f8633a86690c32317a1cac02b079a2eec4c08c01010205cc0de852f02fa05e406a882d000600dc01682c3059a0e5423580c507c124ae23886f0922319dc3348ead04d523d633b8669068a07d44d448d78d961bba441c78d06911f4e4608535139513de2b6845d0ae1122e46185330a463312244c5350a4214c4603402b8056267223dc329162111462a08d8e8057263446b8d8b133200ac67b8ef6889f20247454447884a13840878862805700ac4d089a50d8a2b02139c4251d41027e1d689e8812f276431c406581d203c438d402b933a00ac0328ef6805700ac46b89590912122c4d2844f074a0ea4381891111ea1a2c4ec4065932225a446b402b91ae25a446b827311ae25643e98911013e269461b892b0d462e0c1db844f0d720c6422884470db2168431a86150d2e019404b8d1d0dba13dc0ef884511ea27dc3d1830b06ce0e24117828304ee0b1c0158060813f161c30a8697013e220c23d86b315861a6c3228e1b15f6211468c81fb13f2214c05a8a63191630d40c789da8fa71f4c4a149699b1626623e9c8d7040a085451e87d29287250c1a844f7863e1a8c2c386b90d2a1854441847b0dba3474422884b03d227dc3d1883510160da41c583890b52033c27b82891891250e46b86a90bd22664534894312d22654244848b0d160ca44958aad0d721a5430a8ac3077a37ba4b4cd4f11ad019646b806504e7353c4ca406592d2266413986450d361acc03286150d2a386c56181df108a29a44fc885312862f6c61a83bd045e0edc69d892a84e7235c139895880cb235c4ac806504e709cc4d24b838912122c384406580ca3bda4c8ccf71319113e22789a492d3362c46bc09f11ad1e7603082768c7b071c1b5409f813e26722f6c61b0a2e1b82227c451089e111c6058489091618f41e9870a890f187436e44619da60d0a12acd591749028633d8c8a813f25644f3848712561184488825b0142027c04b899104aa263468a86a714d20cac51e8b251db2070418983fa84ab01742718487125611844888969134a2ec471f894318e20c7c4c686a5021e09543cb81df01ca0d62243c46112221aa412d844f08a2111c4f38991090e301c0d8846112221aac61b89a513ce264426d896900ba26343ce854111ea36bc17e8c631001121e243848b183232c461f80fb0fa607446b581d70bc617b24b4cef712d20dfc4954969931a25a44d28c3712b125a62a0846112221aac67b89991706265424a84db089e1144223879d1dd223d460382fd0c3206c43338c4b1b5d1e7661f8cb101f23b62230c3810f3a2e4c3558efd08c213944c8446192560f141e1805d12561a7c18b84db12d2220c243847b0916263408785411d3a26645c189950d3207d412a822f0462178c70b85850e8e1d243ed880909aa32242d58e990b5e11842014efd931a256435584db0f3a0edc5c9825b0142027c77e8333066a045c1bb822f04ae2e0c4ca81f500ba099c3ba84e50ffa26442a08daf034e0fd277ec25b09b6028404f844706e60dc408b822f000a003c12b8b83132a10840fa805d04ce1dd42728cef0ffa264428485411a5d3be609b878d167509561b58a5f04cd07660ec82548f3b279c4c8898d172625a423d84df19ee01744cc8b83132a3be449583171632043c3cc879d0f3e2774392874f1676336c6268ce51d8203c44f84ef9972626344f3899119ee26645c1899500ba137c2a089591df2217c42e87770ffa2d646d78efb85ea386277cc98d1d6a31144d08ddb0d4d3bde4f38990972725644d28bb1128638fc36289a1074a1a5c61b892b062e0dec358848909161c241db825b12d2220c23d8d17132a2e0c5c9879913ba1e944fe89e9068a0e2c36e86df1baa008c06481e30c3613bc4f24ef58d66209c414885313fa1bdc27586de970717945c14b5d83622d72779c1ed06853bc610e8b5a9ddf13242de8eed80761082761c2111d8531c63438487091608bc11c8c7097cf0c7c5f34eeb9d6635ba774c0ff19613b66104821b0fa530de244848b186d383e3658398989b07d41bd8266974b0dec5d24c3787b21c225c1c48709162e0a5f2c1c718912e3e1bd8b8e976312242458bb096430c8c083836a961b1e943cc4ab783ea2adc6ba4a3988de28e2478c59711e12ba610382030c712b062458489155b1c0c4d24a3992ca26840068d7b07a23a12478c2071471062e0c5813486db) (ReplayFast.packedGroup 6 0x234c0728ac0856b061c4db849500ba139c47a89cd135a1a9449a83d90d42271426f86730cd226045ae8d07118223fc56080e51222115c314864f17c21c2c2ab8199033e05d40bb807f056a250c25b8988922324442918533180124465b184c508322442560c05d09be19dc33483470f261d3c3e2813709a230224c0c3b1074a0ebc46086a711fe05cc4c08bbb1a8230044168533158130de47a8187139a249c35289350d4227143628a8f0c9e302e3768edf0a4230025d8c87d06892e0e1288a52931b1b1429486ec92870ccc6d44927830e258a488c4ad180120960c388f51399153e71a825d12cd13d64128a8e899f19cc33b8d16830f1aac47a8187099e3c3477e8f090a9e3a62267c4cf11ea061c35485e905ca1aac1c08e711c6a153c46d44cf899e13d22a7c3d9192215e438387090d163c5a27ac1870d5217a452486ab1d0a279c4ae88db1366250c4dc44cf91ea061c35482e50d56274c74289e7186e2572172c9e71375061e47a8927030e0e04786825d1dfd061e49382e5030e156c47a86730cd23c247418f0d1d320f642678eff1a9e3b6424a86151b8a346417a863f1bce0fe2267c9271d3223d47868f090d560b9426d805d16ba3c0c1ec83f305ea24440f68ead1d1236ca0c3c2e5124e1aac4c68b831a9e097426d8ed9092a23d44e986750cee19a437586ed149e18242848f0301de06c45ae8347008201543c987910e9e1c9c3fe89eb026a05a42b585a90b5603340c384cf09ea0ffc0f587110fda153a5c1c92717060e0477f4b9f9a8a095a5c1c2e5124e1aac26d88f51dfe01745ae8f111e052d7633b866916b9263647a89271e190b9649388f5131a2e0c2ad8f091d060e941d886a71e061b441e987070e0a0fcc1fa82e5036e195422b85569707228c4b389cf139230bc1d886a3118a24e459bcdb118ed263649388f51e223c2478183a30d4e376c74c49279706292435485e90d56136c47a86730cd2263459b83811ce238d447288e3124e0f6424a8e9316692cde35486ab09b617a45248b83131a172c2ad86730cd22ec459b8b9f11c6236449388cf0d4a12544658b3507b23a4a5cfc6750cee19a40fa83450f2227ac2d5861500ba07d448882f512ca302c1ec8b9f1e092cde4af8f0118c60f6434586cf06e60dc42eb8b370e11263647a89d3131a0e047388e35186e23924c6c8f513a6172c4c68c631ab2236446786a5186e232a6acc6d90cea19dc33481f5068a1e444f585ab0c122a5c28486690cea07d433b83450f2227ac2d7841107fe0174488872504ce0b4402287930ffa1f1424a8301181232247828569035a14f439e4c6392be3c0461bc3d9151e1c1c2eb8b9d86ee0dc40d18e86931b23d44e988e51386363c02e81f5131a240a5c1ca490d5217a447a8f13173a0e0473888e51706238a5cec6a90bd229242ad8f13176237a41d283b1075e1a9c3688b8318c6356461b83d307ea2e7438381b70896155a5c1c3a50d4e1b445c18331151e3c5e73588249bd3227c4b28c0b07b237a46484de79786379a5d8ca490d5217a447a8967139e23944e1894317613c4e47a89d30dd63b7c3768f110c1214847898f171e360e0478c4f1b914a324c1d6862b118d3c6633a86770cd201740fa85ab10221e543bb834904d603bc17a88af1b2a30da78bc95f1e0222f478acddb13493c4e4628d9d075a18ac4814f1193a6293a783c0e5081e3c1a786cf0d139133162c982130b892e0e36c8b83198a0cc41f18b7b01b60e6a787c40f08793c3635089b0991f1b14381472f991e1cba785c6c50dd93b4e2988c229d333a647694f0992b61a844b04f078a12132a782c05d09c619dc3348b5501de3c141a289110f260c0417c874f0f8a1ff409c8c091b5e13440c6873c9e0b07d44438e5713813c0e45c86a1117d3c0649886a513513bfe46f86a111b13bf64da8ef78d42269a76cc9a90d4226f274cc6a31d313b4e49986a513553a0e74189ae9d5b23dc35088fc9d331a844964e8589ca269c352892e9d071a844e34e578d8a293a5d3cb91174e231a71fc53b1b5d12de34684b70b8d387e304861d1cae310a5c6c339002900ae0158b8c960f00ac5834a178056285a70bc02b1d0505ce015817295a700ac5694def80563a126dec02b1b790cee015833a833700ac0cd4a7d805629f2218c02b086136c60158db09bc300ac70f4db3805636ca057c02b015d33c60158cf098ef00ac63b400980560022008c02b002130560158c14954700ac5514aa980562aa24aac02b12a92436015890c802700ac0094b9580562e52542c02b1509296e0158a5a941700ac5054a0d80562832546c02b15190f4601583d0814700ac0514d8f8cea19dc33486eb14d618244e181f513df27bc1a24d5991d21a9447b4cc5867a1b143688c718d4e33a44b24c6392461a944ad4b718da20cdc5b84c2f92060ebc4e744ff82ea05f427f815a976b07d430a85aa88ef02041618477006e05f25cecbc717621c1c5da8501178215541cb839b05260ce460583b1186e2e740018c2f10e52e7601580af173930de45586a51171302e49b86a5135d2ed60158705178e2a8c60583b1186e2ed4001887308b21a8c32787fe986f22ac60386a30c9e22fa5dac02b15462f1c61b800900fe0a6c5da8955059130de4108c2f8d4a200a605c937198a1a8c32789c6976323d44234b9392ca)) (q (ReplayFast.packedGroup 6 0x29e34d8ed28033029c00c4ced880a33b243ec69510f92ade34c8ab6929b1a844a646c182e63ac22fcc6c10bf1295e0198a56941f00cc5074b8386662e0a662c6951dc52c063508b009103179c66245d58b2e17522bbc03311010b9e2948576806b11cc01a41d985ce076266ec32919b93cce18e834686430c841b44c318bd6085c0608c311e662b3a7b1c5fd0b3d2a0621287db16e62a027b0c62d18253d7e36386c9180d3d763198c549eb71f1421c4c3b88fe120c2408c3a9eb31dbc1334b5b84362d6a757c33106e2352c1cb86d31d5e34fa666cccf199931763a5877118b93d5e02e82689d4f280c1a14c659d4e1b4c008402980d607f402a802918c9373e01682769863373c060454989221522540c9f90b0e30c454088349eab086c104882c9ea708bc1324f518c3a3d3e3228d2a86db07c430c836c9a17342c4704f4d914a08543f84eeb842e3baa7a2c58718bd326664c820f040a08543eb4c99918e086c10487d8957327dc4298be719321be2532ca651b5d28a65148ab88a6f14dc7a24f4b94ee0d641a98215041e0cbc3eb4f498642335200cc0190e512c6e37686cb163516c620283ff0b6225da7a3c63318453d1631686ee9e5b17ac7964f43867a10a27a0c6cb0dd93c6e0878f1a9e7f17a412682789e7b16542e14f3b8a6e3ce631986ee8d7b1af429f86fa9e6f117c23285ac9e031a2436a86d31e013cd611083589e5717a42cd8f2a9e671a3c1aa4f318406091c13d4a959426280c54a4e999d3222e2797ccf712593cb62ca86270b851fbe3f783589e57091c2ef4f29860a3af2640ca9f06b228f4640478f8d2e1e3a43bc6970c2a1b6c40688769e4f280c4f445b586721a4a2d9c4dd084a16d22d6c5ad0cda16ca697c54109ba34ba792c5211e313c8e4c186b3193d3c8634c88769e330e6478c839e9e3f11c431c4f1d8d2e272a769c6451da53c6e22888809e3306740ac4ea78672053475380109e2f08e45ed4f1399e60d9a786c3571e0b0834110882c9e07083411087fe8aef14842bb4f018cea132201ac035084134362ef85db03a234326f3c5bb0dd528ce1958a32816302c46f34eff86ce0da408889f09dfb18fc11785e09dd7088410687d89d5f0a4c7574ed983f60d0a769c9f910a6173c33c8c8a8143028426a49ef8d3219f433c89ee9d5b25944768b931a3d3a6667b88be9d2733dc47b44618a423b4a075c461063a03aa741c5151db538c62c38d109bd3150426a4de7816a15c213ec22f04f936a60e385d09b373a2c4814d8f8bd62cac4d94d59840a085400a4d558e221d9c11f4843840a085440f47ef840a0854401473f8816210a13ec1df04f9133e74484cf06ed192e2c6864b0e7e1fba6a5c33107320dc41738eae9a53010c02384d889ff13fc0ce81749903086c00a44619d6611841a244b18a4214c42588c810d261164004801300221032160c5df0bc216641604bb18d2e2ec2685c205042a20b2670cce11a1532462918533184930de53b8353186e0d42640c6c71b35061e6a58c7b030d25162cd89449707003c5c14c7181f20404655439380660e4c48f4c638c7e34623dac3d91d121ed25d5c6cd175530de01b882c981332044e64b4396861b725f0c41f043e171a5dfc219040e20b25dac6310c5230025b2c0090022004c3f34b638a4619d2505c5e51aa9263624a8c66931318bc2e3494584a2177a47ac9890ce9211e1db863f0a761c22386cd290db919de423869f0d3a24b20c3c6c90ce900ce3868033030e258c47a89cd067a0fbc33b8e66924f03dc5b249118c9e16642f14825867a31c23dac6c509e90ad64d783a51289066e0cd804d171100ce0c3803305691c360c382b5935a1a844e2427f8d1e09342ef827f056900ce49388250066061c4d686a5126a19de12683d906e20ddc3458335022e068c383457985060b0a2bbc5311301159622f84348917122424544d18c5a2b02267c24901451276299852300210e5629885211b390ad619a8e308067061c47082b5124e00cc4c68187067a26fc55a89ad030e1a9449a818700ba0e5440884ce872b19dc33487950eee284c1a2826b11fe0bd41ca4033924e0ad44128033131901ee17783708067061c4d6818712fe266c352893507b21594019868b0d121b4436686a7180219d429384c30992136c0728a0100ba1e4c3c8874f0f8a1c9409b810509a20de421d822f0932099c13481f303c60be45ab4033830e1a9449a83d90aca1a844e285930cee19a45478b6b0e0e193c2a98c010cea149c03d88c101de0ec41a387930f221d3c3e28725006615e450584c30d222efa019c52708b61a9449a86a1138a22644bf85a1093a136c02e8137020a1344084843912220de44a188b30006005c01680330146105c2bb87b505ea333c38649118b2608bc2eb891080f7149c0de849d00f61a4c26480fd128501ee34884b5177e028c03d817c893b149c2c184c3093a1a445df80a2931b263415a4b5d8746230a560c0090022004c401498d830e23d44e6898d13952606008800900260052488c5c503be099a111c0090445234e6ea8eea8ceb107c20c84590022004c20346738022004c00487fe899f19d43348bb4896f165c34942b5830e249c4d68c371396061c27388f5139a26b4352893507b226dc25b8981056a133c4df44b791ea061c4e686d10d9a1b3c3538c01074a) (ReplayFast.packedGroup 6 0x81c4af86990d5a24ec18c834b0f2227ac745896112c6325479546ad8d5a259430c869912c621f41a1834b04ba1a047bf89668d5b1b6451c40d78cd20334484803701ae23b41d083af075a24ec45780f71472207a06bc0cd121200dc101881f01aa035c07b8aad13b21b2c1cf82b70dde148429888408cd32894356866912c61bb437584bd0b761aba54cc4bd0d5528963568669019a242401b81df12ca28945b8881f0416074c0ea88ed0c3a34c434b80e515321b72698c69701ca19f435986b90696259c49d878b12da0e644fb89231c660edc58c895a96e3036406b89630d2616dc3544a25819a242401b8b708d5b19a40668909006e28944b289630d5a2dc65b88aac8d5b1ac434480cd121203940ef86ad153321443ca8e3506851ab606689090d2e00dc36f86dd0d5a18744578a9911d91ab6284851512ba139435685bd09852dc65c98a9981ee082c40f4a258d8e1b246118531104b18b43784669919e0334484803712be08941148e2f03ae075408181731c6a19a435888250d922c1c46bc5350de1209649d831912ca209468b466992c61a4c25a86aa88b718545d840cd9fc236ac01b80f9103e08241a7820d03a623b44af80ff01ca116c49d80cd12ca235c3658f1902d7112c22b8638819b233c066816a88b7077c0728dab01fe22bc01b80f9103e083410488ed119e311c4af861910f2255c4a9845b0cd228944918cff070a01b61d3876d0ede27dc3bf8af5199601a4157873500da01ac7a44a25806e03e440f834f1f15116e0ef8dab006e03e440f820d04120d3c0e881d711da233c623895f0c32116c62c8cfe88b72a6456489611dce18fc3308a25106505ae7ef895c819b22bc0d886950c4614541d980cd0daa0e7c09e81690eb21c9c405884f1e8a2d7c4b08967095a2dc2066c8af076614543118695036221e44ab8f191f361ac43688c230dc6259c22d88511096213c395875d10161ff40b4816b00d6138c02e8d111a6204cc0668cec9fc312f435589629fbf279c4b14f9b8da63c626d5c0f91085286e17e8f9a8dfb27e44fb86450472286a169c6f70dfa0b4c6d54fdd81fa03dc40f46138c2635ba7edc6cb0d92056a571c62315c53f664af88ed03e2233a7ebc221041a102a7eac17d0326056a7e9c195022d379625784ad02b52e7e5248257173e02741778de4973f29245cf4fd1831a15da7e7c0cb10693f363628ee10dd61bb4315852119253f2e3f2881d1b3d3f262f48fc7849a2c7434785de9697043c71e403d80fe00f45a5829b05852d8e2638b6309893f1634b869913813cf63148f3c8f131e244f44fc39d4a302a6ebc0e51bad3aa620a80551d513f062c38fb69f7f18547404fbd968e3eee5018a009f7311d431d4fb78e0a3eb43834fb588020ffc7504fb38a66148c4c04fb18f9e1adc6b7497d92fa0d1c0748f8c9f5f07ec5644fad8a7618fc6da4f999f3227a2504c1ff14113eae07d80f50fc527fe4ff8079014507360e681c70b553ea650b85c69f4f05ec05d817694af043c52b4aef95de1b6a667cccf04d208dc5ab4f9d87c63e727d2c317063224826fec6a51bf91e8635c87a098af315c12b4ea99d5210e27d1c3e306e13e761988f9c9f4307ec0f689b31f3f353c46d4f9d8e0a1bb45e08edf0dd617ec65542eb8c0a0bac32a4cab88b200446554f9b83e2098a734c0951cd23a1c267418b8306062a7cbc98b1f2d3e6608787889d5738c40f88eab10212ed65da88fe858f17ec30282c694bb140452e4f9792de222452a4287864a0a1c55d4f958d9200427c2c6d31f091e8618c87a114013e4e0b988e89f2305cc3ff4f8f83f20d0a7c6c71312fa079c56d436786ce0da411e823b16793e2e0e88c58945f137c5174f89865628f47aa83509d4f1ea41c44451821e137c2a0845098af0ca462c809d05da315c51a4d978d2e2d7c0778ea694531acc3a8445188a22c645148d96986f0ca461b4f879a6e2caa7c2c5ff073d3c4e34486c70d923c4a7c1c31f16312cb645c88ab1d3a22fa3efc0ef165916be3ef8dae89ef150434c80ef165a0d0c02a87930f221d3c3fe89eb026a13dc6988571021233b421985ae965b2cb41a14f81820203e44164c37947a30da7bfc1fb19693abe1988eaf06e53df62f586ad042e340425f810101f210342e24f7b820203e400a4f758bca164c2ed8d0d1a1e170c2e28a51066e3dd27bcc6d50d253dde4d3892f1d3a26d27bac5fb0d263dce36a86749ee316342e64dfd821e37f255cc69f157137f64fb87db1bf92f5e75980e917ad3abe06d8eae9e3700cc78d4f6f81fa05f27b6c047008210ea7b5c0f701fa0052748ce91120137f66fe8b18807300e47284f698ae2348c21d4f6786562c926f8cdf115853d9627184e1134d3bf627584a509a532d634a8623196933ce08789f719e63bf41b24f178076101a789c6750985268607289a09dff14cc2918c649967011c02285d08c4318842d4493d927a1afc6594cf38d3e27dc4298cf3163132ae0048013195506060c081850cfa0da2771c85313ee192411a8f12805303b40144b678d2a2d9a1b6c2fd06d9192e35d864a98a7137c6294019808200622fcc60f0bf13b4e3518f169d631a9477f4b978d2a2e5a3a0c6a50e8100a620a80289bf31a6c6fc4d698a1635a22d9c6a10b65192e34d864a95c71a545714c53821a314a60ec3c31839))) (q (q (ReplayFast.packedGroup 6 0x2b7c78189d7187139a604e8e68952f2a5c7f14f27999612a457a873d18093c3e0338919142628547fa89bc9b0708447944d7f882e0094013834a9313084c4c44d3f82da21025a6c3fb07ea0c3c1e84adf80ce24643768f410de23ff44a58633074223f2478c8f109ba26aa478cadf129623c4033891907460e941d088bf138e23f407e80f704061ffa478c9ab138a2b7c4a580e500ce246447889bd169a271c35c875110a21e545228a009873019c48c89bd0d322a2e0338919036229145aa8f99068e0174499879311be1d3c3fe81351b5e041429d8541151627241ec8b8a969b019c48c88f1137a1a644e28adf12960c640728a45068e1e2c3c988530ffa25846138541188a2c5658a8dae91e312544e28adf129603944eb88bf01fa03dc3ff8a4511e2271c54bcfff0dd923c6033891906321a5c35c83470f26278c3e2884b0dba121c30488fd11e2082c46f8cd300ba3c3a522c067169a24624ebc9c500ce24640d8896113ae271c34b851516c2291453749d7836205740338d7f1b5e20043958a970852275c7fa4a978ab6019c48c89c913a62a5c3138c390e0a34fc1db8a57126530e632a8c3920060f6c1fc4d7f8a7615044e489d3152e1c1c38186271afd34fe6c189c8969b10a41c089c904ba237a56fcf2712663e444b08aa501a62e241e683311ff61ffc07e8adf1a7e036c5a64ffb879a2be47574f2780ce24647c888fd1e82271c1d7861d0d2e03941be89e91e4e278c4b088bf109603f407b8ac30dba1ffc4e48ffb066e2f12793c3ad0d2e3c9c60b4f919f2222fc154838301ca403c0d880671232225c1d885151356137c4b0901108520df44e489330da213d2808c06712321a5c76d8f990e9224cc297c52f0269403e58d89c69f2303f407b8f90a01b05cc44b8eff0a66148c3ff867300fe2762805c319074a0d124bec10f12f9365e1d88d96a0133bfc0bb500780f201fc04083d11a831ffc7ce8d409f1f02bc420829302de0b224becce5062e00cc760813706d603c407489f0871f0c641c746138c2625f40788f8e8fbf138c02e87dea00b1a241cc46b78d6e142c36d4ee38c3a2fca3f5c2fd0fd50f0e1e18ee294b31afc52c44878752121a801c095013a0702800c32b12d53ffe378862d1ff93afe0d78ebe9ff3042c0d481349feb353c46f4f0389b63fd2756c1b11bf5019e03389bd1ad628f47818eac80cf27142d08ff900cd3ff636486c70ce53ab675683589ff71ae4359894b07a62722588c32b162101b61bf876f00da20241f04ff9947a29dc3ff82151fef04041ac4ff58d56271216fc9e713890a8615882df05413fce1fd83f507ae00aa756c1010ffd12e625684b91d593fc60e88a529fdf18747404a1f8716287c36e4f6f80fe3dba7f6c84102f13ea636786cd0ce53e7636a86d30ce53b2e63d841f15a20022756c68d095e3ea42054c8593fa20240f88ae28c7b00cc18b89e91fbe046431e4bb18d2a18542d44b938c320bf434c825b1c6a00cc154887912a62ec462f88071022202c42987950eee20ac66d8aed14361fac49d8b930cfa0c6c18b87110ece3214756896712461b2c7ce4c858c320db46428bd49727096c71a86990c322ec462f881103da1e54576893b05522e4c7f683489763186412d8e3503da0aa43408ecb172725945c98bb09d970bf412d8e3503da31cc340869904b638d40f68aed1d960d227f6c3bf1e813fae0d887de9fd30cb41028a1c95e320244fe8af09e6703a47994aff8b262bfa591c5011645305e28a8c5697ff1afc1c58abb027e05045ff4acd959a2d1a310ceb50762215c4fe8b5e8bef129c252840318921882064c2d700462aec1c586f90bee07240648000818f0b5c01183bd15662f9c55d86f9018e071c60b4fe79f4a0d125aecfe717662d727f3c91d075622a27a1cf4311d93f9622c801300120044203840b0985118e31282af08c616b27f1c5351fc3293c37886890d921b1c2648971001210827efc023068237aa050c69d0fb6214c0504b438d2a2ec44f7868116852dce34884a316e60dd27cdc647046e174a02dc05b060209a2409c6451a561984336881299cf1afc6734f7383da098a190c3b706413dc635c88349e9301640d98138952b0ebc54a4a2781de3a8a0c8c543027e136451381909e8f0cc45294a118d3228427a2c25d1c693d0e3158f469d970efc6fecf411275223e0198587111e35d2423c10f0fb637f4431884709b1397651e881e99ff397467f88ce9c5f0d4c06b83509c0320347184dab8da63dca698c9111c022eaa635c30105f2295262bc61d07661b825e2c6d107320bac3824baf8da61a4a5ccc1ed062e0dec11c8b9915b52dc60b9808100f201fc1e8873f10922c1e75d8aa283130f041c581890df50aae1558664955b19047b84a25863207ec1d0834489ff0f445e24075800a0f4c52d807509fd276614d89550591210605782931d951ab62f58bae8cd323b46238c6a89ef0ca462b8c58853f0a7c1cc43bf81de14d445742d7877e0e2416b86f8845718c4314801084071bc437686c9160d035e0668909006e077c33480d70456084c101881f01ee22bc4b1895f10f2255c35584db097a13944ad895d03623efc4b28c271e8613da115c6690456353c4b1422b91da1ab406680370456003c08146af9d1627ec59546ad81ae19a40668909006e03940ef80f7103e) (ReplayFast.packedGroup 6 0x19a2efc5df00cd176e2ed80668b3f172c32945998b96167a2c9c59900cd0c4e2c98066856f172c2f7409b9492019a048c873001a000c0058015012211d4226844b1136012c04d80991116155c15b86331e8224fc18f831310ce362c4518655191d0c4e73685f51126138c18942b7801a000c0058015113e1254025809b0122222c08784e308f21824226804f009a17d444986370d2a012444b897b10ce0dfc02e886b0e921d3440487630cce197c17a863f0bc6161457b85ab054e0adc0fa8a6910dd012624a84e31136012c006800300163a7467b842510ce1f8c12e80488beb226c02589ab00ce3a742fa49ab9136013c0268a0a932f1aa444d409190e6112c04c855711160244433889b001a000c0058015089a026c26e8495114609744bd80670caa109438186c5113e012644d8d4f112618544bd806700961a940268049108e201c4138e4903be368433348a39136026c027804d1146195c67b8ad5112d25ee6c5889a90e7279c44d4091801a000c0058091103d116e0fa845a8123222c4d58893132e136c4bd844b1136012c04d809901220034001800b09ca00542ab8873063e2af41e986d10e0d21ce24a804b021e1a9402e837f062621ac3a3874d13ee1d8c1b483b70e121c1c31f86c509de227a435c44d001a000c0058139026e069c0d880e50fe221cc57e43138096043c352805d06fe096c04d809110d60c4c0f882fd161209ac0d3876d13be0fe24d5c89b0096222c74e88970bca1064550493387a624ca4bec37f1df125ee44d897d0d56226c4bd88970bca224c26d89e7009600341bf88a30d3e026c04c809110fe221401f80030016005424a888b021e150468a8451157a0f140e1889f0c2a2e5c6c88da4932f1aac44d497d8136113432b804f009a1784033897b80963a74445496b93da3a2a36fc5210dbd21ee0b2813888db11b424248738a4614cc22c462180ba2b72292c0f11a8513be30a865e809721cc0068003001639b4310896b12f621bc2778873009a0034001804b001621ec1d083a30fae1fc41ba868b1e761bb4752852508b121ee44d84ef12d61afc4bd886f063221cc026800d0006012c00589e70d5600541bb888b09b60edc2a08aab10be21743ca87a90ffa0e2c67b8daf10f6225c0af80e514923f8c3f8487b90de10a467b8347112e1a6452488928dbf14c422c46218fc60f6474444ef913e25ec437888b09de226a2facd4f10cd13be43d8873009601341bb83d911460edc4b583a506321a5c01986b910fe221400680030016279c00a86211556150442f885710ba1ea44fe87c70ffa0e2c36e86df09be13bc2328ce109aa129c52385f492f721cc0018cdd1cd525ae439809b01320244026800d0006012c0058abd06620de41e6881e8c270ebc30949618d2e246a4a5c0d5164503263d188530f2a2804064834492671b4438249198da21c14383891917020e641cb833914b92466007833714ba0e6a47ec6b9090d23c61d782df8c3a2b0a033c06705be26d2033c067148a271246fc6c51441234e42e87fd1a5d22fe35f80c6912b0d14424c6bf01911ffe34c8a1103f618645e54673879a0cc41cc429f89360c04333429d909e203c577406792c20a7414f89c70a62148433987ff117e06c4033891901de212428489c5112a1a644de8a6f10021e5439583431c46077c79688de912b27144d584df053e271c3ff88bf0362019c48c80ef10923e644998ddb12960c64545484980ce24643ff88bf075a0e8c47e894b053e271c365829d03863b7c31585210ce51ffe14f89c70a6a0a7214fc29d00ce246444b829f12c20ec41d283af117e252c47e8b4d02e2210214fc96100ce246414e8509053e22fc07781b11db618f63fb8a6e853f019c48c89c5092a156c7b289ab0d2e0a74284897b112a14cc291829f11fa18743708851152e1e544e48fa91e1e39dc33e8c62853f125403389190d2e0a742848033132e25ec44b8895166e24cc18b810f053e2114428884f13ee1e5439587fd07ce0dac1a28f4914de15a40c782d90c790a7e284806712322d1c370894b0c12403214ec9d7138e3e4414e894b0d720a7c4de875112c226ac781897b112e225424a8fbf1b8a22fc17a8a971c2e272214fc9c51fea25844eb89c7053a252c35c8067123227145228f9113561a5c781899712f6225c44a849500ba341c47e829f0f321d246c988bf166e25f4499429f8d721a5c4ee89fd1e66234c805429d92c227144eb89c700ce24645228f9113563c0c14e88bf0a2a03bc0d89010853b1ffc4eb89c7138a29147c888f1187223f430e829d1ffa0a7c80184731a811ffe4e28067123229144d58f03076e0f341e989331e36272214fc3371ffa3aec2398f9d053e19ca14ec9d7138e23c44e28a451f22019c48c8c3911fa18744d586971e0625ec44b889502f605f40a681bb015e0f447fe900310921ffc14e896b1ff5400e30e80671232107c4de8fff83f62d0a7fec9d7138e019c48c8f9111e226ac34b8f0312f622544598bc51ff7272454b8ac29873225c61c4f9193ae271c47880671232225c4b083b1074a0ebc45f894b11fa30e661c8fed02fa064c0dd8aa907a20fca61cc173112e401a56fcdc71a352a5e359884510a6346c42787fd0a8234bc6d785110a1606cc0d68dc693af019c48c88f1138a258454b88bf01de3d044a583191356)) (q (ReplayFast.packedGroup 6 0x27d47f8822699e7113c48a89b919e61bb43458b2499e714d44dc4cf1889e24541a98359065e3562651ca3d002a35647fb444f889e26da116c6cb1c960f3411683f514fb0c2453e4c8f97ce2acc1208107194531de18c83a3068931b6051839a98d30eb476c4b8d85fa3dca57ec337171926061d1834a897707b47cf444f93722bf425d82e718e223e46348d4f11b60e0463686870d92260433a862d1d2a170445d844f0bc931b602e81ed149e22ec07782fd18da019a634c9b312ba31a446d886f09760b9c63888f91e820d7419e896b1c9a261422788ba92d71a644b58a2498d312ec1738c7111f23d04634835c98e3080c60a86f10dda00543198f9498d301741c08699144a1e4439286af85fa2fa232ac10f156512ee3638ea5149e23e445d83ad09761ba431389b30caa236c077838100ba31a232ac6c709761ba431389b31d4a23e443786af134d12ee3638ea511f2293c45d83ad01de113c631886f11b6017463489b30c4e19542f284bb113d31a60fd83430f221c946384c638702316e43788da889f03bc1d68c5b1366318c1c086a911b6269c6c7844f1029318e0fd896b0685316e0778d4f11b630f61c08c5a985301743c8872518512bf64dc89bb13a62bf475282e71e152bf64dd89b9187a0d744e988f912ba2bf4621c38104ba236a57ec3a11cae22ec0778c430632318c4d981fb14221e4439289eb18d2325457e88db00ba31c617e8b5895fb3a2c57e4c69925e355c46d886f1f82269a631ce57117603bc6a788db18b707b417e8c7300cd310e019833d076e0f64355892f1c9a136c4d3810f07ce283c3cf866f0d321f1c26b89b3084a026a61ec9bb08de30f44ae83d3123130f60e18f0b0c560b9a61cc109026d2ffe5378d2318092f7e34c8fae969f01645a74b5f8d2e0ec45af46e58fb627e43724bc5879a392c5e0c3f505c20654061803c9757003c14b81731e312e66154863689ff22cc75c84fe8007000c7f94b95800634fa5a6c00316992cde0018b369707000c7c744b9800612e25b8c0031fd9276600189d895b3000c7eb44ff800613fa420c00310812b4e0018b709553000c78b4075800601d24ffc00313fd2a760018f7c8073000c01c473f80061cfa27ac00309e92a360018c708057000c0154a858006385a36bc0030dad29f60018ad294b7000c6f74a0d800639ca4d5c0031ca1265e0018de2930b000c53e4431800610c24aac0031b6124460018de0921b000c6d940af800602ba44dc0031ab5224e0018cf0910b000c63b48558006215243fc003130921ce0018aa8880f000c203440d80061032229c00308a5115600184548817000c205484780062552224c00308911f2e001890c8dbf000c5ca461380062a122fac00314b515b600187ca88b3000c54e43d1800628320c2c0031519028e00183d0807b000c0514031800603f420f803b006218dc554803c82270e9c5ff409986f627a2048c3130bca1712033c3ad1de5013e4908f93115501360218112809715140c2856c809303bc6b2403f81de0ec44f4400d877a0c7c4fb8b191005002e359861280070034005800310e60054026803f19ee200a01fc997113600340058003007e207c439801509c6125402685eb0fce161c02586a30fc609740278803021e381421280491f6e125c11e823b108e20bc1db83d30e8e1efc72b86a71b821fc402a81b11d4606440738bde809f024436686cf08b1013601f889b0bd2265a01fc8930006003400587d91006226c43980150122012c027804d092a0264417881f007e1f8c1bf805d0bea3a7408787e70842244434a861508b212b403383b707a61a9c18f86b9163225643cc879f103227f43a78b610db604dc35487f10a1203947778e8e80cf12b43678bc10e0a132431f80e50cbe382c09b403f801a002c0018873002a0264417849511261f6402588030d4a21fc442803f0d6633dc2a080670d2a18546df8d2d06fe043c228850b0a22190c3248d91078a295204cc04b001a002c00188030d4a1f644398015013226ac1bf84511a2a0edc35381c31e8211bc36f8ad90bfe0e5a4d5c00d0016000c40187d90096013c02687e313a63a7448886df0dd9224e0068003001621cc00a84dd1005172e17e8b9880cf224c4d5806685d7172c1754b7d9a62019a57fcaff00cd13de2e584f696d7172c5e24b2d8b96316a58ecfc700cd2bf67e4806695ef172c7574add8b963dda56ac5cb16592af67ba806695732ae40334aa199e6019a54bcda300cd2a2e2e58f6294cf2c740334a499b4e019a523cf3f00cd2916798806694633cac0334a218b963a62160c2c100cd282e2e58d4a896312c403349ed9a1a019a4efcb8300cd275e2e58f08939328c403349c79c3e019a13fc27f00cd27165d580669223244403348819102019a4a2c94500cd26f67738066932b265403349b59c52019a4bdcb7d00cd12ce2598066927f2dac033472d8b961cb2451cc3d00cd227e5508066912f36dc033488b95aa019a437cd8b00cd21ae634806690cf343c03348379886019a32aca6700cd094e12980668497092c0334247848e019a128c25100cd175e2eb80668ca31944033464f8c9e019a2cdc59b00cd093612680668bcb179403345e78bce019a2f4c5e900cd194e2e5883684af172c12b45ef8b96195212cc5cb04b1178e2f180668bc3178403345dd8bba) (q (ReplayFast.packedGroup 6 0xc0465d8cd4819712ec0658fb31dfe0a6c314889b108e0b12064c077061a236c03680c9030a26cc04d89b6830b18540fa8b42819712ec0b98f6b15a63c040be8185043e284a064c9b7061a236c4ae84bb0192251c03b806d019626ec36883d316d61c14383831515fa0ce4175845b072e26cc52e821f00fe2c1a065c95d0192251c21b830d11b601b434b80330d66191432589b3134e174c40e881510361ddc4fe87c50f8e375406586dc934f10944d3464b83ea386a21bc30d11b608bc11c8b89125d0326036869700ee0c3446d86b90632345c4d980c90f161e4c3c889e30fb61f14392884b1baa1b744db80cb81960c3446d806d0c3600cc03b898f12e6223402e843703e6078c4d384e1084a100c21184d70cba12646674437861a236c02e80cb00ee0e1432e89a7084713846e040cb861a236c3048077062620dc2f281df113e103c02e838504ce197411784370846177a064c9b7061a236c03680770d2e402c0ef86b90632345c4d980c90626078c500802301ca00cc4ae84bb131e25cc2f2883701223cf4304840f0cea10b42568845109627dc3e180ef00ba22ec5b180cb09b6269c64a843d0bbe228c24c822f121a2d5c1b5892e819301b403b8a0101de22ec18688db00ee0c64019895d01920be411b80cb0eda3d5a065c06d0d7201dc18688db097627dc3d1885315ea0b5c497890d13750326036807714020c3446d86b906321a5c80588bb03c6008c4ae84bb055225cc446864b01962d9c56e892f121a26ec1e08c350192217c6ea87a900022aea325c64b16cf2d9c56e892e96cf01b403b8a01061a236c34b900b1176257425d898f12e6223448689bb0c8a078c011869700663ccc7ef830109323d3c332861b0c1a3bd44f2464b80da01dc500830d11b61ae418c8697201622ec0f180230066257425d82a912e622347998add125e24344dd86450782192c37c80011d4e217a56ec30d11b60d6c56e4b07908e0b0a509c1b7015e21cc75e49158976020425d817300fe01e400a80a3160d01de4db830d11b601dc1c089148f43108c7ad430d936e284c45d87a100ee39344c2895c860b0c34182803c94273d943d084bb00da26dc03b825d10de24544ae89bb07620c2c32286b3142626cc5b389a6942701b403b89150d2e00cc25d82130bd6372c14089a7045e014421285d3102a206c4fe87c50dba10e4304840f0d591e864d38b9f128e26dc03b8915006601b46a78e551366284c45d898f111a21bc0778587084a28043d0878b0f22129425389f913d62c045568e4917ca2ec2064c3190d2e00cc35c8845019221425cfca5f173e257465e84ba973f01b450988bb07621a5c4ae84bb061624bc18b80ef13d21e2c4fb83f3076e2c644d34a13897625741858a13128e0fec25d8173015e21040a6816f1b060052540c14d2011284e4ae8a5b12ba12ec185806d1426245434b83a51502077c109900b1366278c4258a85137618545614a819502257425d830b058601fc03c8b8187f602bc176879c9503257425d830b05d202bc1fd40c786320e9435c8033168e3ef43c7884513ee1e8c42980c6830b12ec0b98afd002a053477f8fa7030a05da25dc4bb14bf2454509c077136d25b612b837091f30c7c7b847738ee60d0a3ffc3311f4512ee4db86ab11f212ec4db892f14263e84036861d075e1a5c3ff89b30bd6179446d838105fa3d3c1c289bb0ede1dfc4ee82ad15da0a0c4b689468fff01b430e83af14be2a045ef8c630ffd2a067d084db00da18741d786970066201c405884b158626ec6218adb13de28944d383150d06251c7d18a810bae22da52fc1fb00da18741d7887c94271aa44db44bb862e01b447c86970c3a0df44db84bb136607ec50987910e4a27ac5648d5718b512ee1be806d062e12ec56d87910e4a353c6ab88da932f165c20644879176028c03c817303763dac0be444f908e21cc159814916e110b634b83a513c10b9e359861d05fa191463f42b194d20f4c80086d107e61c140e982b1170101de03b8ca311b501de03b8add065228f41a9835114a607447bd40778d561aa403b8c95134e136c036844f13661a542f488db0c2a0174173859b13be24bc742810f06fe128447c82fd17d21db43b7877113ee1f6c404882b18be1a0433f836b09ae08bc2f1863f03e216b4216866285cf3dec1a94077992a269c26d806d089e26cc34a868f0d160ca4195832d05ce24bc1ae8f7b021e297c2f488db06fe121c4dd8b7d12ba01b434a810f0c2a0dfc24389bb00ba24fc153807706b2077c6a8407785ea0bf44cb88f900ee086c161448780da1ae4559879913fa121c64b88f894bf21bc433444f889e026a4dcc4af15b22942227cd4f134e109446d8add12ba0ca446d8ef700da3ba467588bb11f20ecc30e82fd089e0f6451a8d3b173e093c0078fd3022e2fac1fc444f80da204c4dd42e7865a0cbc00a406d936e1aac036844f122a26dc4dc84bd05ce269c64a8cb106a633c46408ed706b224bc19688db11f20d740ef8e9d021e2df417e837f13760e1452f8ab280db33cc45d844f122a26dc4dc888d12e6263c7a086ed0de20d7434586c70d5218241a9835118e216ec07281df11f226cc687892f147a356446d805d05fa01b41bf8be89a1f26e42278915136e1bc4376868b06a21aa42dd86c718e23434651ca77194534361a88353006e) (ReplayFast.packedGroup 6 0x21c1b34989810e31aa169c08705a5044e043811292af021c4f241ab810e06aa00cc087003124a60438cec924f021c7584739810e1ce2487c08713b523560438c48911b021c5cb4825810e36923eac0871c8d1f3e0438ca88f9b021c6d647b3810e35ba39ac08713e11cb60438dea8e53021c394471f810e3382201c08708050f2604383c88e3b021c5ab43bb810e0eea0dac08703691c5e0438cd48e1f021c65d46e7810e295228cc0870a31111604384448ce7021c387464b810e1c5a2ddc0870f65141604387d48a07021c38e439d810e0e72277c0870e69023e043808e89a7021c5fe44d1810e1f3a241c0870e3d12060438b4088fb021c59e4443810e27ca220cc951491088e4fb822f17ce2f4c1b54219813a2faa081c6c90d8e1a2c3438675020608642e3822306a2318210cc4410a62120410c44418d8e1b2410c85bb02061a2c1118c250de2266421fca9906a5086636386c90cea1a1c2e086a91c49040e36386c90cea1a2434382190b821714567862d0dce085c00881030991086636386c90cea1a2434382190b8e18b4373801100121324589810398c2040c0ae8442843317ac36386c90cea1a1c4c48219040e09bc10b86c71332077c36386c90cea1a2426480e513a61b2c345891b0d4e20b447f844301a60e9c1ba8e67126a0d0c1de878b13ee0f9c4d6422388861b1c3648675067a088c21f844088871b1c36486750d0e0cf42218223087e11f436386c90cea122419e8443044612062dd86f088ff0bf4639834288871b1c36486750d0e110c7af862d0b8210fc46044438d8e1b2433a86870d12122426484430b8217143168ae91a9e249a221c6c70d9219d4344848909921a1c21f844308fb38942e34443840e249a220c15d067a110c22088e088871b1c36486750d1214a426488251b79110636386c90cea1b2c34381b10886171c0ef89a50fbd10fe4e985eb0bca10fc2208cac88871b247124441887e1b2c1ae86c70d9219d44e986870882122467b84d10de11106271805d07020e8c48a8feb0e9a077c3b185c70c12372221fc52909ca3c4a111c6c90d8e1a1c2e085c50c5a18bc009822282cf140c2828692811b191c17b866481171ff4537408793361aa4339898b09ba021c4cd8481133e120c23f847d111a235402e84d3087617943e18993105613ba043c443088210fc046808b010e1cb47cb899b02ce243c352892913be192c658472d8886110421f808d0116021c3508f968c9728f408087cc8903262c4db86730c96264c2c38481090633dc4d186c51b6a255c27a89288c9719cc4c589b719ee268c4e98957149a1bb476f86270e5a192a4dbc48108fe11f44cd895710de1aac46a84db09ca01746578efb1ed122fe29486ec8bef1a7c45f43678d2a17da0d5c6a306cd06460d581908fbf0e043ef429d8c2a0a724d9c6b9143d19a61c0866885af1afc16b41898d7e06224d3c37d1f31256635c89588f130df43c44181830606021e1c69f0785263e0228d5492e71a54578495d8d423f2a4a3c3af1efd11463528450911b22342f442e78d360b9a4a0c4e3169d24be3508d76922b0e046c948f386fa289a46dc4e31e91235e1f48e6891771a7c67348b58d2e402a44dc69f14b1160634c8a2487cf0df41f3455b87062d720e0c55b038114e62ad853889cf156c273449f8ab6127a2abc55b0aad00562c080148aff15fc00a457d8afa00522c1c583002906fe0df8014837306e400a451f8a3e005228ec51d0029154e2a980148aa3154400a45278a4e0052296c52d002914ae29580148aeb15d400a45298a520052272c4e5002906f60de80148c97004c00880090f99121e1098afe82cf121c46a81670136264c0fa8381090211fc01989e7002a262c7b28c0512ae1efc3e487db0e561ddc26c8d93070a043c45a82fd12522cdc479448790de059e0b3899b067a0e0446a825d134610a422dc9e70029059e325801502ce266c23f847d0066226c46a84e300ba10ec3df87db13f2116c33f8486913700cc4cd86a9111b120c23f847d0bd6264c40ec6150b0e39e20b3c16709c2262a269c48108fe11f402e843b0f7e1f6c4fc84d282cf059c339c0150c97279c4cd416782ce1fd44fc87db090211fc019898b09a7134c33f845a82cf267c240847d0ad21424325816706323d04353464b8902120c23f80330f2a3f2c4c54167890211f42b48ca502ce192c0d888b482cf142433988b502ce05941a346738902120c23e80331e82250478888d70d7e1824696464b8cde19ac7888c3b131508061d78abe804727a41a28023040112ee1d68a10890f120423f86ab09b6134c4c5445b88fe120c2e6430d8bd217944728185138508a618a83190d261b5435340cb9056197a064c48f0a2215ca061ce8b10dd01de1de8ab880db3f6c01e80c302f1005600a8a5e802f04045ad401592ba0c3425d806d0db20cf406483b1074a22ec4a381731ed6032c00b848700622bf41148015122a284c5404031889e3dbc0db80af170600c414988b3200a132200bc4bb00da03241d28947076222ec4ae8fb30536211c00b89bb07a62edc1cb4017897601b406483a5128e0ec445d81731dfe00544ae8fb305361b4c339892f002e142418688db019626cc30a869700ee263c4b9888d0d661b6c4228851109627dc3ca8777101632e421bc31703ea00cc66d83850e22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xde17a801d11c2258c185802b06120c4447f83d7006e246c045811506ee04140d18195034226b4270868f048a237c4e6864519ee25344038e8b137e2efc06e8467090a18b42e3424586621a9c1d089cb1e3a18747a78b8b1399022e18588ff06220c2401582f5045e09b4138808b0d1e1a2c19886a7048a024e4e68093135909164c28a8f11822cb407785c3164e26fa049ccf715a5022e01983d7135a10940458093139a33dc32281b90ba620544048e8b137e091423384850c5a1722122c37303460376294857e8127338c0d188de81170f5c4e58f1d075e18747a789cd19c6068c5c5403791c2258c01580370652068201bc24504da3e04680401d92c623840498441003a18dc045824d006e17ec2fe89bc806f18dc4cc863908e200dc1ba8cef14a500de4a188b3006e373a045c24d00560c241eb81a106ee1a3c0d189bd11be2fb200ec8e101ba30fc04988ff088226fc235891b03f609fc533868b0116007427a89cc803b272c353891b074226fc34c81fb0632186400e408b937e246c0fd827f14ce1a2c37489bf123607ec23586a70632022c4cc89c5139903764708441137e024c47f846b0d4e09340ef82871a76299c57c891b062a1a4419a8943155200dc264808b139a03744e589c51331037628483a10c321c8c45a8e7b12e6049c07787f7118229bc295408b8d4e246c1d089bf0d32186404589cb003b00744228ac28117142436c82750a521f4c3c981b10115007642987a30de61a9c48d83a1137e1a6401986191132272c06e887d1cf60b5c0c482ff01de0072143c1df11c2110404988ff186e09fe23586a707b2273435f83b7137e186444c897f12360c6434c83a104ea1e2c3c887a313d60a1c1c58c890b5a26142088415157e230213ac91b0b0210a456941678b26181a06ec9bf12361a6435383190066273444c897f13960f545618b410b16211407880e90f46214c38982d70312120a049c0930dbe2db204ac1670a0d024e235824d00be250c1b883d9076e0dd4049809504fe179c18589ad165e2cf462c8c0901ba39fc48d827504ee0b1c56589bc858f077c35384e1139a1afc2c286870b260a9c16383d50a5a27fc37785411182142475643d5937e1a644e586ff0b56203421642c792f210846008ad10c6909d604a830b04ea02e416389bd0b262f42163c2c70cad09fe185824d04fe0dc41ec83d5192a177c2f08b718b26195a593c699164d2dae30786e68ed708fc3b5850496cf16ec653438d828604fc3734387870e19f41c64b639b36247a296c6e90a5a147c0084b2786322c9a312c4110c4a319a342c6c3094a1a124c0c31913012d7667b89c296b7115422984490a723f925abca2111892d4e4c288c4969f13ec2ab4b2787422c9a5a0c91b0d4e272c37f883c967b1154206865713792c4e257840a960f1b2c45f4b059d66120a466c8cd1ece229257ec1011d952bc611783611b1a1782574c3130b852b7607c81010891211e250884695a7000c56981b900560fca4cfc135133e04da4ecc64b1805211e51e87f104363fda420c9050f97340c45546c187f60fd42fa83d3061e176435344ff8c463ffa24fcd271b5d11de1bf81f11c622c14310446b849a2e22055c36105b203bc4f487930e9e3fe409b878901560f22226c6d9074a0ec46178951005e23121e7c1f301e22ce213ccd6b18323eac79a87e282e70c2c2f58213058a09e43298836818b339439a40318e463282017c46b08ee05cc018844d08ae31943f1829b00fe2c1c01788470a560f3c3e5849f01890f3e1e783f088ef05c4420446b82e600c4226845718ca1f8c14d807f160e2764554803709fd00c656e844f00622e542358d9d0daa05445b8807900fe21fc636446b82e602040bc814d02921f8c01b8477005a0b34149846b018a00f2018cadd089e05cc3608841170602bc0a68151079e1f8c6ce863300612b7629985231b3928fe4e98ea5072a1bb20fbc1f7185522de2f283130bb920ee0198b528e5327343558729139e274c3768a3d097a39941ac4729990623146a789c30d5613944f98fbf120634f470e46f59a9e2732340c5290dd1184645b8cbf171113e60518398822b0f5c08a83768543065c0e041138c8a28fc62040a9876e2ae2010c8530f460ea4359861903e20bf46838d1f1d8e0f843088cb908c616b469586810cfe02a464d80210312371c3948113157e143c37a84f883270cac1f983f5005620ec0c986d3072e29a453b82a095a71b7c0df8002957f05040a1895695730fcc1fa81b900552a0664a85da94ff0eac5de42e9859a0b1405d819705d1112e22584570c691fa60dc81bf0079146e28d86730fd1298618b803314c2313252fc3770666095a502c6b914090ba6174803c803b1ae41d0861903f620f46e28a7f003a124424c872894bb0ec428a878e94b32d341f981bf0145295622289570b223f3a524cb89178a2a92513c51f0a5a308a512c1d31551287e0a080e702d1284e0f6838105fa27924f9c61d13e30ecc740845a93cf03bc61e49e5870a308460249db86521a4a4bac08312ea05ea4ddc10318f614dc00847b78f6e13424dbc6c50dda3a9476a49a58c563d724d1c425092a1f143e38dc109ae136402a84a70a861c4c241499f815606d24cdc19907f1264e1bf8cf4931733dc5604087810e3ec221bc087086d002e043800a86cf) (ReplayFast.packedGroup 6 0x61e0818a2d0a6e14d448d8e2501fe2bf42568ad119fa061c50e4979892a246c16389bf05fa07c4481c61917e20e12463c91b118e240a03bc0770b61102e29a8ecb18f62b4426489bb0026102a4bac53508e2249e27384ca8b6314d44068fe080ef0cf42398e57120214d403a80f700ee309c7a0835d101a1bc452786090d8e16c403682250f2216045ae89a8844b1d8c6e4406d8a6a293c37886c70d92004c23c868b0d0e20347a0886f044a249c58f821903ba0b84036492787f60fcc70a80ae8b6303dc07e84490c7101de07b80fd105a240403a85b100ee293c2cbc6cb0206252203bc0e51cae0e844df89cd0206165c24a8a2d0c12249c470801d126a0ef4089824700ed249e0f682fd1d360d0a03bc6bf0bce272403b863f104e197a2d8c1c51cae14d423786a70b021e443b189eb0f16214c3d189f703f61a642d08bfb0b6224ac564841506320e840198899139a0b5c24a866705fa00746478934908700dc49a4473920201d423989091086258c7ee892712be14d436c8c27092a18645c98a79119e17a451c8a97127618fc2c08c8d0cbd249e29a880c908714d44218927149d24ae0fd85ac924f24ac66148438a6a13243448a4e88e714d4210c0ff084222cc592442181fe210c747803b08e628b423885bf084111ce01d85350d121b2c66181030d9225d423989f51fa9210e59280ff065e210c1ac490191fe2404527490381fe132445984af141a287224cc4990ccd240629a810310d213944b148ff8a6a06f445f8b070d121b1c36488ff002600447f2800909ca20b247fc5350de211a44b884790afe03dc591817891f71c0c38283dd0aad23de34385930dd63b7c31c48ef82061baa476c515152123ae2948b6e91d314040cf855691cf2cec6eb8f208c0b18142f148df8cbe0b5448748c781fe3fa41ac8c1915511da63b48482914f13244b88eed06ad227e2cb83370d2521f60d2855690d322fc37886890d8e3c7c26145f78bee22d2391c6610e46197a41bc1bd07f5152e37b86f9078a152a406c1030dd91fee5e083f2832b065401e47d797ae22d23c2c5f115011c8e05a890e81d717b41d88bbd01d6375426846b5845e2f6c126465b9e66263c18d86b48c6f12bc1948a0d06aa2cbc546462d8b262eba255c4c517c6132c2578a250731119e53486a686130df460287c90f2a0f3c3bb805d13ca2ce4133830101d21cd2150c3130bb6228c4f685fb106d075611c8d4d13f62f72099c6b30cb62b1a03ac8ed0542240423388ff00ea231c09988fb0c2a21bc749890312220fcc54283d3114e23ac1d58e80826723fc03a8d4f118d01d618481d511da23fc02e8467092a138c150890111de01d440087f70ff21fec47b872b10121f0c3b18dc1013623ec34a8615197210545c282f505f20c0438e8e1902650c260ea88ff061223b402e8467092a138c150890111de039401280750fea20043fc87fb11ee27dc39587c30ec6370404d88fb0c2a2e1417a830119620d4c1f988e9062a0edc1bf8ce5124d075602e8467092a138c21e87c30ff201d618482a11202119c03a85090a2a229c07f8c19164a3a3c0ea8aa9116501d6476830911ee096c2338a6f1a5e069c0d88903114e03fc5928e8f07ea34140ea8075044d0c2647688e706120c0425588e70702017412d8467092a138c150890111de21a447d8ba7030a176435385c90e921dbc3e08267087a08bc20a8b8911d23394313c73501d2134c4be45c98c2a1a5c4ee880913fa336c65c8f2119121adc46a44ab89560c2417a805d08ce125427188ed11ee3a4c74e8dc1120623a43e18bd90ff2069c71f807a8a5b08e441d44ab813623fa184c38100ba119c24a88ed0542240447f8309170a199430486150c7e23ec25587c90eee0e1413481df045e20dc11c864511d22e8c48144ab91fe0174233849509c62bac21e840f11ee10941eac5e5113d0c261c0805d08ce125427188ff106620ac3bb87c316b20e1421e88fb03be103c2968090854323b418488e70542231c53b8f4b147a04043eb42a188ce0f5445381b10612239c12d84ab000e138c08088f7192a32c41a983591dae23a434581df00760dfc74e810f1dbe2b44584800905ea2df41f983fb175a0a82255c25b0612239c47f84ab08ce1aac2e486cb13a613d447588e91a2a23da2e4c6ed147a12f475b87d687ab0c2447380ff0612239c4ce83528613172447483d50f6a240c2338a4f0a6a23dc34486c70d921bc46098971061203dc07e844887ab0f5446384ab174e17244748467114e06c478a87de87ab23fc2e488e910de0f543da89028b931724453837d08ce23dc29a8f1119f62c6a2e4c4ab11f6119c07785c9118e2cec3c9874f1229172647b88ff01de119c0d884ab11f61a6426f88f314ae269c3a583b707461fe41f98b1b1222142451789028957040c37686eb0a4212aa296cdc111ed13d61948d0c8957189c7b0446788ce139447f407b87b21c1c384868b0d9a01ec2f744678d5623fa1ebce790c8214f21eac6ab1d261392184ccf713bd00861d4869514522114428884b0f0a202c01040cf819e043c25542c791c228f453b8d0b1f020d6201bc963006e365400e428787b22a3c38480938d9e155a00ec8e1003a024c4b1427f99ee26b213ace3b145109b61d283f1079a1a9a122c4570bdd04561bb80dd9d0e0dc2045caa711f9)) (q (ReplayFast.packedGroup 6 0x7ac6a788c905fa01d4706891d036214545ff823f0135018e0f582f51212125426d85a1048a21bc46482fd00ea024c31f86510c9e018c45480af123a1b143768ee10b4d02be30a88ed1896197a031ce57192202bc1fb8f6f174217d41ee806313fe01e45e48634812709140f5890910de232402e82f509b6244c179844b120a39f40878093076e0f6c1e983d1120e22a418f81b116d1024e38480930e0909162d081eb05ea136c2c38913084a1a84122879f10361734531863f1afa244c484890b10da09741798905021e0c840d383f9076e0f4c1b4831f120d0c8608784971d52113c29d85430e120c84277444f9a1236ba225c3dd13361c22179cbd917860a1a122c913084a2424485886d0f8a3014464825d05b6241446b807b17b22f0c14382450aad0b6e21287c512821a84702810f047608f44d142a58d4210945568a63054907ae484849509b607ac4648d4f122e0bcc6a7891710de161c24a890b10da209c41587db13f21f0c4898dc1084a1a8458080591d422ab42e682db08220a9629e85a483d7125426d805d03d620ac15287c31b82244a0f5c1eb122e242424a82f388160bcc48e440b8c2a2e12179c6c51cea198c31f88fb0a423c2a152c1eb00ba096c484849509b620cc414882b0e5627f43e1843d081e244c15282f3123a3c2c290853111f6193c61243678346155a179c90909b6096c02e81eb10661cac41489fd092a20ac3e1843d081e245c48982a5127e20c43fe861511da22a405782f30ea21b8464286b90a1201d4353844f17410bce3608908854b245c48484950d121ac436886c5120e247472a86151b8a1b6c2ad85d90a12243426489051cfa03945ba41eb813607ac41587c3180a08fe212891283d724244898c951b0e18fc0f58e9d120a2a3c1438a9b00f507ae18985e50bb5056e1b0805b03ee11f2061c075166e22a205ac6090385025e17882ed0bb9022e29888b2804f0f4c5b68918800b185434a86b90db2096c2c3808b000a156c3a88845109a27e44298763004e191434d86f9193632cc1e08722804f1ae436c80050ab6347434a85870ea2211448f8033063207ac41a845b1142185434a87511096202c2c385a91a3a009c05a400584b61a5404580750616161c30a86b902ba001441b803306320e942168097108a212c42681eb03fe27e441a880b0ec632cc6e480b5892a346432083671361001612d86950116030c03a830b106e025c0ef85a1000a185435c891f016a209c6e440b5923e1a6c322883713f2214c5948bdd1936346c64e840b045e1e7204bc6150d72347472483a51016247c4158dc8800b122404b8007000a21bc2bc88191caa096c0ad808b00ea0c2c03f821115ae3b0a045c5870c2a1ae41d482a50c8a251c0458cb515f609d468c886d05b20ef41e081e9016a1da411f42a587521ae4225415b8af2206435c8e550db20e0c2cf815b00ea176415282f30897247c0fd8d1c85e7022c57d8275076e0bd411783f105e602ba0adc30b00fe08447618d330586112c31a809d15e611d40ad8277005a05ea40cc61504b61ec42068819081211540198319074a1f8c5148845109621343d1885310161d8c16b81890f6e3a2c32287228af3244454240978912398c60c8a770fce025c2bc882e8f6f17a445145798d72185434a8c191cc6096c6bd8a5b10de0edc2fa87291be6022c17a8c991701025e7318a771832112422a85350dda1bc434580968913122412d8a77118d122646088bd0186230c2bc88c513a6230422d8a4d0dda1ed40b584890bf623ea2bcc45b144221ba061c8a90c2a10b4425880b0af2030c03a45798af21edc12e88c48f6f0aa430a842d109a1d8c42288530f460e9418c803310c2096c3db45798c2a10b4426876310a21e5442288530f460e9435c83190066218412d84ff116a01d40ef8579118a1ede0c48c9b0e461914437457986161edc1f983b70bea0e2405d8578918f28f47a68ff70fe11ede1fa83fb07ba00aa3dac6ed1d4a122200ec7b516a61ed4394891f045a254412d80ef003a353c4e18a3f164e01d235ac0ef18d118165b189c2882f0ffc3db84168b63016421d80b3027113ce3ed84a5106a13cc49745a5884a24bc26c84a5021a1b9a29bc5370ae514fe29f8d988a6f13ac2b8442186521a3425784ad15b2170c2e38675083e115464a82b704a218145e640838f2a202471b407785fe2b12036c077084223fc04185371e2201b44c2886f06fa3cba036c6a9067a16c407b80fd149e1b1c29a880d0de218e469c806d089114de29b854f867a0fba29bc25b006e3912205c0a503760c4439e8c7507e1020e47f85350816231c47f840b0a6a14dc04189268a6f03fc1f7408391fe102c0418b251235020e47f840b0d1628b44ba891b01063bb474744218a6a14dc21089088a6f01dc29a8537067a38d471c89631e8a259c59784291fba13942654537867a14d471a853701ee12bc26289631e8a139421489668a6f0cf403a8537103e2cbc71c4537881e107c4af8537100e27e42d28033067a38e435a824d12c619142a745a5883e257c6e689631e8a17a44b38b2b12b514de30c892a88e721bc4674187845e20ea03bc90108e601dc0c3840b9e2216c407f80f70b4a3a5c036418780ee240403a818712f1020e0818a2d0a6a31ec29b80ff15fa102c04186750b7e053c50e832d0e7d) (ReplayFast.packedGroup 6 0x29a401c46d7836228bc6938ea28073116c3538a750dae00541a88e8f147a0d644238691020206c401c87e3105e337426d86bf0a2a1a7c1de8dfb0a82200a36bca7508b61a9c4b386d7065233fc4918cfb12b51b5e1aa810101f21b5a4ccc21b04122c4a4c7c689002e2464589447d8e3e11f41ab4985930a24da1a7c32f04360d3c39f49859d3a26ba23ec21b162500360a1835906a63b5c0ef821b0d1e0cbc3538c9908aa200c1bf8e9d00ba00343b6847c92f70dfc0878bf8921b20fc51388858d8e2432434c8850b851b0e1048aa888e311c423a84c280eb1b0c03a4015802a01d2154c2a910d105ae154816a91ef0aa447b406d855201b2302c2a90c091ed63da8074805f00bc03a4979934a01d24bac9b700e9255679c8074927f296403a4847908e01d2497cbe100e9246e51f807485d30ba403a42198552086200bc01700e924665d58074860b0c1403a44f5855213d2243c48700e922064408074897312e403a4913948a01d2488c97b00e92436752807492172d3403a490785523ee2356c6ad00e9240e15489f48cd30aa4334422b845601d214cc29900e9080e101807492030aa47ec48ff9f8601d247dcf2900e9235e79e807491933f3403a48c79f1201d2454cf5500e9228e778807491272c3c03a441d883a01d2442ca1700e921ce5e3807480bf017c03a45d58baa01d2436cb6d00e920de6e58074886310c403a482399d601d240cc2a9188d1f4660a80748f3b2a8c03a477b977201d23adc87300e91d665bf80748eaf2eec03a47218eb601d238fca9f00e918ee536807480f301e403a4295852a01d215cc2b900e90a461488074857f0afc03a42b3856601d2183c30700e90a6e14d80748c730aa431d42bd857a01d2315c62b00e918a631480748c670aa431c407f80fe01d214bc29700e90c2e1858074844f0aa411342a385520a8a165c2cb00e90b2616480748103020403a407d80fa01d2318c63100e918be3198074858b0b1403a42cd859a01d22cec62f00e9084610880748413082403a421b843601d210fc21f00e9083e1078074861f0c3c03a42fb80ae0bea193c2f10bdd0a662ce829882830edc75a40d1864e050407384a701a21f9426b419187760644241471d81de0df434b8a0e88df11bc03a470f83621f7a326c65f0b761b9c41180ad1b821932149c29300e91c060c78fd085870b0c03a46bb8d761f42226c44d12cd1b1608788b88d8721cc1fb40eb93fa03aa360c32d1d8918962eb8b9c891f123c31244f79f1613da343c2fd1b0919de30c8bf28a1b1b7c1f944a185fe126210ec6090c3a171c0b4c21d00e9050e250807481c3321c03a408f8746023c373877b0a1a050c36181690eae1d643d189e3071e0d0c0e4828c81ab038406a84c88c6b0ecc64242d58cce0b5432f45f9955222cc264868909f110ee21d8721086917d676b86a68b5316a445a80c70a16169a2ecc6b3063e0ef41d48ab3161a0e2a2d4c31714b9169e4f1884b0f161e8c4fb83170d660ef41d28b47085a2acc288871e8b3f33ec35342018c3a080456d4579844233f2105c20b00e915c60098009002210222adcd131169088e47980ef1da107de1bf835b03ee1aac0728c9500ba088c343868b0d8e1b2c1a8835d03be1b1423e867709b60dfc3b6877513ee1d3c3e28f2709c911f6133826b045e0bd42f18c7d07e5088e25e86ec83ef017464a85a106fe0d6c12d83531dae0d6434783150d160cb41978edf0dd6200c10d80750c720bf45f48b7d0bf61db44d886770446178a0f2c10f12de0dfc02d81f708fa079402e82668a7307c417e84951205031676080c4890b0bf47a8446f820629aa109c21300e904ce30a8132857718747718a430dc10676129803c802b005425082a9147a067415d81bd12aa3d9c6818e8f150a0d7464c821b0ab61f8a15dca99147a12841ac821b0892114c29c845a833b28f42508873060e184c22c81b9036e11bc1ac835304361a2c70187070ae10056449888507f62d341fa8ae510e60d740d2819d057615c429384e5090a00522b8ca3d09420aa4237835906a6326410d87e319ba156e68a880288df040425e8b5a857703fc1ac82bb02e9112e2c685f887a3150c0c185708727014c48d43698a22337a190c31f077a2aea150c58f0466335a029c05308b5097644280748187182430e8063943201d2029c063123e10a427184951212242c48983931d2e150412e8905013621bc48b88c900ba0a8448386bf0186247417988a9036215c43fa880110a61cac3bb82dd0df604e402983b7020a0ddc117805b04ce079438e42f3966e01b2061c2a1120e018c48f89091d2e0974482886f1192026c48b890b10da2234010851501850a86484825d1492241212ec91300c6247c214810f19f61a9c031891f092a138c34f835b121621b44898c951d2e11442a0886f078a2324122805d122e09743a3874d0e961f6c42987430ff2135421e8daf0cf6129420881b315bd0976031891f10de232402e849509c6242c43688db027206c4454846f123a209444642458bca0a820b9c17300e908fe34f83c50e1e1cd46fa41eb982215a43378dd08347183420b40dd912601d2057c1b11c1223b2031c6ab00c6139204ec3d900f61c04049855708ae17bc6a280dd1511024e1ec809d0346297c6714063921207ac17a8063150a22a2031c063122e))) (q (q (ReplayFast.packedGroup 6 0x78c38d87b909c62e1424a805d05f201343cd81ad019100be13c891f089a261c450861d0c361834017835d0f7a142c26884e3092a01743eb87930f8a37044d847d787021a5c3eb479b90a2212c3ca87c30f351ef613c891f06320e0422681850d2e261c4508b471f7a214442580f101d21e543e188b503c61c6c3dc84e3092a01743cdcd7f08791ca617e861d170910ce24a82ba85e70bcc4b3406780ce273c4e68279123e261c450843301d61d2448a845a886709e41c0891e872b137413940eb87621a5c4ee80ea80cf019c08186ed067e0e52033c279123e0e0403387910e4a27ac3b1891b04f2247c4e182fd0c3224ac33b843316b1019e13c891f123603bc03341bd837a009a122c9b1192a07dc122427984f2189e17289cc84f32734006872911ca0bf413c81b10c4e1e6c4e181f10d56136c27a893906fe2b9c584479b8f36273c35489d31bce0d623cdc6fd0019189e13c89cd001a189c4e786fd8c3a1b161d98e808c4f1aac25e8c2684f3009c07f89cd0e5223940138279138600342fa862700da273a313c09d0d721a54766461185fa187460b884d0ec62e122b2c9af1f06253a27cc6a703ea31da269c3ab15250c3e1d589e0804f009c460424385f2090a058ccd3052e0cdc6d584f9061e0b12026c4831d8202c40268edc896f0cb425b445d895e2b62182c4ad131d055630482c482a7071c4ab407d86720e641cd829302aa054c01e879d060a01f416644379dfa146422e8564861327f44048d110c46377206cc313020630fc65889db01b22b6201cc2ed04b1009e01c845b16ae009a01cc45b004e00e44574027813622f418488c3004e229422d843700a60e0429c88850916134c3da4437801a0cf422d809b117a009c452853906fe13d44204309886e22f404d8027114a0c24029800d05fa187422d8b8510561f0c24a805d084622e21b6c69506d910de01388a50612014c00681f105fa22c4430805d086e09945f4822f115e0dfc4208a49198e0d7401088c4886f009c452830900a6003417e87711056102c22d4309804e229431388bd110e22bc21b83810612184436287ff1266175c35446c5804e229431388bd07022ecc0c24611806635342c38807102227e43ca8611116a0d72184c627117a009c44388ab004e22941c088b110c2017422d8ad50d8a0c2453044378dfa231401388a50c4e22f444383810f3610dc455479b804e229431388bd070206145d98a49115d1bf646286b30c4e22f44578027110e229468e81d51766100c45542d38c8a1acc34b803306f60c5c11c86fd0a5a35b46fc876d104e21143cd858d078a016c6c3836910b23b3c1694627915e026c313845b0073009c452803915a9189e22d8b570135100e1e68af6809b133402643098c4e336c34c83cf09c60174118871b0f7a100c3a68ce506121cd4213810f11b5100e34c8627079e336c118871b0f7a138c24a803300ba1c943a189eb16b22bac21e8c890602109c20887350806314a313c4e3092a01743c987910e9e1f143928ce5087a31345ac84150602189a3efca1308dd134e36486f10c5618bc60344378d32009c452805d062e22c443086b30c2a1f7c27287e30f321dbc1c28267060208c43f8850909a63c844088795079e10da269c05d1162103c20a84cb09a622e407284e112f91fc630a86b30d3221dc36d841510a21e5421b47e38d32277440489fd06923c8478386da8fbf0c5c3598c1d0c2a017424a84e30b9222343a488290a1614446728bce804f009c4574489861624fa013c45b1a9e1224456886f1442009c462459f862e2a52263c1f50b9112760f88623076625ca073c0e7187110c6080892f0d1e224a15ec32f01f2224a143c343140207b401789508437221476a41f79d3e24e2071c98511c503760f681b1075a1f7a066cdab0672038c0aa88f4813b0e941d4800d00a5024e0778e8280f7003c19a896c807301ec04e8093050d00560b4859d0b8d00360668a99019a00347a58cb100721aa435580dd002a11bc4428a4d06a625d41ac8d3909b6069c77088c90a422d9415e831506fe07dc1f9810f00ba0edc5b440398b3e32c47a5871f019a142422d843112ca1f8c01c889306ae11f44af81df0436131c34a829d103e136c3fe849511da127445740398e3e0cbc01c881e8fc7003449188cf192a256c74e8b7c8d871b342fd87050e0606945a74431886200322cfcd5f019910c6526834f8c561182066c0cd026628f43618358826722cc23e84c8819b003478580cd02650ac61588a6e826704cc71742b19a4e388a099c0ff01f20404006845b05620d440a1884710461a9c74887e707563efa066c0ff01f20404072800d08b60cb41948cdd1c0620bc56e8453103e11543f8843107561ae43ec8ac106fe3a74751809b0e921f9c4fe8750801b00340a18e5d020200e610d8358801b00e448d8885028628f406685210a62002420486ab097a32c40068820819b00e448d845b028628f437886ed0fa21cfc34586b1100603fc1a8854109be211c15e81b107e6358c6d7403988b600e40ef8169043608240668015147a0d3c74887e70fc6114c2248455164a1a5460388030362145451787fd0539033601c89990412086c0b4845b12ce2594066895f103e256c09985090a2a1324457803519f2362467f859f124504ce26f869510f2254c099888c8073) (ReplayFast.packedGroup 6 0x1b4638480048aa7154c002464f8c9e00122aac55500090f961f2800487bb0f7400243db87b600121f4c3e900090fae1f580048ca3194400243d387a600121ecc3d900090f8e1f180048d9f1b3c00246cd8d9a00122d2c6d100090d7e69485a483ef0e9c0fb415b86be056a0c8c6a503211a86637899e80470c5c011454b8d3e152a1b1c36315e1080634b82008957354c25542a9901a0aa2279c6a109e51bd634c8dde8dcb1a6c40940938762024a066c4af01991b86202880484470df411140d18212034236ec3a514091b0e1bd8a60853b1a5414e46b58632256201fc37d007d02c610580b089f31a6427c42a18d360a8234ec20b10d11a461d8871c8cab1a8c51143cf87020f3a27fc3af09fd18861bf862082cf1b4c0b344b5841e12d2296c37b0a590136105804c8c770cdc48c4613801a231a174c61305d1165658989aa861b1654186430586560c1231bc00d115111b63448636817b02f4236462999fe258a313cadd12e1181e18989bc8c0b0a6c1cb45f79baa19f455886dd0c361462232c465168d15462a880048a6314c44aa452b865234ec3fd83728a47214c3d18319074a00cc44a8a008a3f010c022883b10e109de3b4824080730a0413b80390bd1059e14d816689eb0104022826688cb10b42328518805f03bc017443388662702262c393126a399c4f444b586160b0a23ec4c51aa611f2226cebb004d0e36345835682fb05f4013417782ee009a1c4c39307de1ad21b8cee9004d0d4650188b485ef1acc34b82f6861b18a449742f783da08020ecc1d90c0d0bce1d486a685cb12b436489da859f0cc47bc42c18a46009a143c63b06162bcc161427d875e2e3a13cc317074a17dc500427381f20404401426d8b1e36a2122c0f11f19089628f8c2c842325244d48655126106561b8837304a606520fbc3891bda0a141c641d7923a32dc47141d38e5225920e3c0330d3e241207fc21111f5022e07f802680db2384036832b147a3b5c7b3835102021f640e9808b11c63d043658f24811701b41c188cd001a071c4f8406d801a1a9c0fb82f505ee0bfc4678a3d048a0fcc1fd806d01fe040401387d9065a0d440eb81d10116238c22d8c17150e0892045c1970116070427285290551022e3558c59096a359c5d6406d801a1a9c0fb88cf05ea0fec0d383f3032e091446e8a3d038e0d641a98cb103be1a2c348832d08b62aa4264850904da238c036808b0dd6070431986c3175909b61d489730c79089643288d101ca03fc08080270fb206c428a81c5088507de0fb800d0d560914272822511c63c2c5268ee10d8618ca112c245001a0ea435c8224848b28f46b58eeb1fee1f620fbc00503ee238c00683a90d7e071c46c869d044a026c2128812844b23743558dc5092a13920fbc005001a01b401388d903ee1aac22d84f509b615040d888cb14ca39820fbc0050206026c65688be838f182430e861911c623bc46e418180661c040c08dae834733dc4d7418f831e1c8a070c26d075e1d6a061c2251099001613c891f000a0df40618279123e1a644e189cd000a0d6c37a8244818709e448f86271606136c4d88c95018603844e781a300a2246a0d1c005021e09e448f8f11004e06c4077878881c300140878279123e261c450844d034627a479980f101c1068e0878495062e1e2c3c989e313ee1d3c3fe884b10762c6446d8dd51b72066c16c83d10dcd03864e68279123e11341868005062e261c450834503be038441d879913fa37540cd80871f1a282475989c311ca0c4c46b87b68337186c28886e081c309e448f8987114208bc0e385df0bc21c4418985930ece270c32b81f5059e0902061c005160626c40878627092a136c13c891f0066261c450842505b6381424b879f1036213c3c9880f047608f455680c3139e11346b489e91e6603c4389872d12ae1ecc38085110cf63042061c9b1000a0d6c0fb82790dea181448d406382060382028c3ad005f01b4013400592ce0b944e7828709c61254002879313c61ff442582c0800b273449c802f11ca001412685e9150632542ef8b711115001606182f3050e00bc49c88e5092a138c17289cf04f2247c2268697006600144d884251ad2108c13980510252015409181a3004e066c0318951108a2d4413e86e483473a047df861b03450bce143849509c60b944e787c10f8627f43fc82c180c623b40134005939a0b944e78287005e24e44728279123e11342f58b1713863a0400282f281870a1c017893911ca125427189cd05ca273c13c891f089a14ac013819b00c62544425884d116a1f0c3b181df058200144e180c30bd6199c17a89b10502014421142c185ca273c017893911ca09e448f844d139a09341868a47192a0b02295c8ed01261fda031c52b139a0b944e7802f1272239413c891f089a066c4a886b9085a1d443048063138514ae17289cf050e00bc49c88e504f2247c34b88fd182e0bce4a8819b004d0b9649c802f006e2394437801d12cd0a462958026850f24e401788e515a6259a127c94b0afd019e34b83190d720802026c24f05222f32017c9cd12ce019c013893905e6273c1728279123e11341c08185138624e412d809b005e100c1ae402f80ce009c13c891f089a0e040c289c3013600bc34b898711420c6421688511096213442787950e561f0c3b187fd1e660a1c45a87d701e2)) (q (ReplayFast.packedGroup 6 0x1f043ed89f910122de42e881531c9108d621284951282108c29e811f0b5e0d7a00dc95b084a275c272849500be25943238233103a006a119c6470f7e1f0c4fc882b0ba60b44332401b92be256c21289d709ca125402f896509b60e542118c05081e006c08f88cf0466209c41887db13f21ff45bc8aad0192105a119c08d05aa1824356412592b610944eb84e5092a017c4b284db03c2049432388630f7e07ae4138395180a023416a840f119e182430a86ad12bd07860d68543089d0496272895b084a125c4eb849500be259426d895310f2140c3dc80690f8a1f1c3fe8175072a108c60284d709b2233c33786830cf6049440a89f913fa209c1b4843b0a7a1854320865e824b0714011895b084a275c02f896509ca136c4a98879155a09b429e841101920da44af812510a22a743ca8349121101a643c85030f72008c272895b19ee10944eb849500be259426d89531036213c418880f155a01a40f0893b0b4a0cc41f181eb0c36197c31f839b11d200120f5c43b0a7a29c20f0c6b9013a066c29e86e70a1607aa011c4e512b633dc21289d7092a017c4b284db12a621e449186291d3a043c70282db119e125c117823b047a1e7c40d884f10621e4c4078aad00d2257c61889090d2e15dc0f083c909de33a447e8765004507862bb87011a120f42034c5870c2a1a542058bb10d6e1044152853d0dce1f6c0d687f51b5d017e02f8e4300d21aa20c6c8530fb600cc087854109be063426a863f1c4d06363ed89f7021e150422883631075023e271805d03ea1a6407781b1122a2c2c15887490e96144c40487f919123b3c6d740698136257c03489090bd2233c71a81e1031a023c7a141e193ce14e429a81a189ca0aa20c6c90d0bd2233c03489091c6a1bc42848535077e04c60d882b080e314d458d406980be01a4355810309ca256c64a8cf70bca0c4c4dc85df1466276c117893b06de248a034c95f00be390c43788cf001a116c29c8629065238ba02fc9d300be233c034892300e2003435486ab0652116c098895f120234e430c84b113be1ba454685fd02d6340461189030c4e294c34685d70de504c64ad84950d56136c354805d013610944eb84230f7e1f6c4fc8131045e174c2d9863f0a761c0a098c32916e6316434985b71a0101c602f88cf121201c435584e50136256c21287de80e3257c02f88cf172604c2034c06907260034038895f0c32017c467890110320d6c67f83850ede1dd4404874f0b5a103c0c6895b00ba043c2708a4b026e03942658529036214d20c6c07112be01a41c9800d00be2404467861910320d6c67f83850ede20242d6840f0ee220ac3ba874f00ba274c26d84e512b612540878663026e18fc07287030e0a2b4443e407180d20e4c1ad805f119e274c355895b192a3a742f28313137212dc433406986b6017c4678e3300d2257c04d8dbb12b501a618b835b00be38cc46789d312a621e403881f5117e1bb43758131092a14d423086091032014425d85f30bf627bc3c587910e0a1e8c392878313d61d8c1db81e1171a118c03482ad0cc607dc11a828f0ef2332202fc05f0d51047629a86ec80bf1aac27289d30bd217ac4af811d165e017c1c9846d06522a343498355151616641378dc30c0206842ab8702823b17a42f5895f0b0e1aac272895b09c2274c4a98879124618a408e82db076e1e7c1f38b1907260c54717411d8e0e3eb4382405f80be0634355405f80e2233c019833d0b0e18a422d842909c6274c4ad842504661f6c4fc8b010b9a08bc31f87030e0a14ec1f183e907d6136449d803d020a0474593805f1c820dd2119c33d08b610a44038e8b026106364ad84e519ee06340fd8130831b256c2728cf7016a04c64e9883f069e1baa05ace8b00a200bc772408f8a4220fa038c25b1c6a07d434c8587011e01c44ee880909f202d42d5408f8a6a20fc0478d7510221e5429a85811bf9023e29a8bfa80e31dbc3cc81f504b6254c43c808f0c7e19144e987030e0a0edc0d28ba512460f8c1f48e35127613e401e80ef06322c9c1d18793014a2adc39386090c2e196434086e904c633440d88509046601c2047c76f03ea096c71a838504b620547698e350b0e00cc2e7825f0c2e182c304823710521a1c42b865d0602098404780b50d3200cc2c3895310f224ec27c83190d7e31043c5883519160f042788988811f03bc3fb874912a621e44e986810dd2070c0d88509127604c42b7818d011d097e49180ef10521a1c42b81f50d3200cc43c8d750cc2204412f879509f231dc1a4867d17aa0f8c58d875708c1028605087468e3b14ec31f86d08e17164c32789bc8e13169438344f7996230fc19484f6864f1c0c19387068bfb17ec2fe86090e1217a45404709919e240422d86f380ba206424a8c950bc608bc5f882648c9b0b5432641c1993e29520bac4df134505760ae81c082b305740ac415782ba055a013c175004d05e60bc802682f705ec01341b7836e009a03cc079004d01fe03f802681fb03f401340fb81f6009a0b6c16d004d06ee0dd80268a6b14d401340f781ee009a07ac0f5004d020604080268a6714cc013415182a2009a0b8c171004d052e0a58026829305240134147828e009a0b7c16f004d053e0a78026829b053401346578de6195a2acc6f30ab1001638580048e071c0c00247078e0e0012382c7050009) (q (ReplayFast.packedGroup 6 0x5744e0800d005a184446e40398ec61ca2016c02d001a05744e0861d14ee28f43f38e590d8a03ea016c039001a05744e0861d12be21bc01686b3015237ca016c95f005a2ae4188817480730bd4016c95f14ee28f410287e706b200b401c83f282bb257c00681a1042a0bbc17a82fd07e60fec46e819702ba29dc05f8039147a081201ccc3f00710bbe1778a77147a08147fb87e685df0bbc30488dd03420bcc3768a9919620d6449882f983be0aca179c9a9001a0bbc0b5860911ba068434586b113a61b1c2cb83531a2a15045b289311482277c56e42ef8dd61bc4345843e842b068400682150d160ca4197832d0dd624c42bd87e70c120d6472c81df11ba0b5e17e82b386fe0fb210ac08b06a5068600685290341081610a82050fcd097e2d283e504bd0a961ec8704851f0ee41dd8df708850a3632786cd03b2178a136c6cd0ce9098e1898ae90c72193c540426187b20fe212fc293073108de03c807f014621cc4178339029a31b211ac03305ae062439642338d161a2445341f7833e15620f5c03502f907861de81f683b7278c40586f483a70f4c383418f801215c40098011081a178a0bac3dd07b600f20a9c6cf0d9a2d92097c31313b504961ec870682471b3c3668c0082430bcc4e5411b8d4e0e841c9410d80f205e2084c07902f9035e0bc82b3072d00160028962806307d401840cd884a138421c40af8c12187410985c281232c4c34940698d2e1f243e0879513fa03ac2fb834680bf0b0453940258c8a211442689f910a61d8c4e88c8b031e30d200dc2970c7605441cf400f89c22dd2002c6ab00be136c272895b00360094087892310de233c02e8005072600340e98819105620c462e87c30ffa048460284cd1b5d001602f84e5192a006c43788cf092a259434b8381000a1ae404e86b512be1794189812501ae176c40f863f001e346425f860907a9001602f801b004a21bc467810512ca24ec00286090c2a257c09280d707aa207c25f80cc800b256c012810f1246041400d893b0662017c272886f119e043424a896510f202bc04883010e72046c32f863f00d2217c75a83e30b4a0014474839a80d3017c4b284e50036256c012810f124621bc467849510f2254c082810d021224ec05780910602046c32f863f09063acc1c0805d0eee099c034822f10ae22dc2e4895e8237209c42980688123139400d886f119e017424a84db186602445c240af89ca006c43788cf00ba125426d82f9025e30cc048c833081e1ddc08d40698e723ad41f18b7a804b006c239805f12ca01a44af869509ca00941c9800d03a620a44fe863511fa022c2fa40258122017402f896500d2257c30a84e5092a136c4a9887907021ad40fa8d91127617243a4876f0f8204dc09c8267087a009407481ad045e1cd47a389228123017402f896500d2257c34a861509ca125426d8879095e024405784c9081e10f453d87c1001a131c48440af80be2594034895f0d2a139428480af072600340e98309105102be257805d00d2257c00d84e5092a017c4b284db07021ad4057893b0a660b0419c862d18450246272805f12ca03e407b89091c5a3a02034c01b00d2233c09280d7103e003c25f809081af006c20f81230123035c0484125992a006c2f283130bbe176c272895b128a076c0e889230c522af404885c314a224ec20c85fb0d2633ec3678c228247006c272805f083e0244092821f1212074c5f78668801f006c2f28c950626176c2ef82ef00be003c2578867066a1a4c30186570d9e19d461183d50c62048c1ea412f803604bc4af85e5192a0c4c2ed863f09ca125402f896505aa19944e382f9119d04be272849500be259430a82d4824b003464a85e5062626e41ea85db024713242fd89068237017400d838116b209ac4af81df012101a600d886e804727dc3ed8dfe8037139424a805f12ca256c26d89d7084a006c01186470466218c0f5401b8036139424a895b09b6048c11b8dc08047046c26d84e512b6017c4b289d7084a047c011835b19ee12544a980690f7e1f0c3d187db13f225343fc84d709b22de4556863f11da1a0c33d84a70a76192c00287530f5a24ec6a3814507960e2a034c11b09b613944ad805f12ca275c212811f092a254c43c89410a0601a43dc87c702ea10ec26c858f0c2a0f5a08fc10d03c1046e00d895b084a275c272849509b6047c211811b0246078208fc02309ca256c67b849509b6017c4b287bf046e08d431f894c8237006c4ad842509ca125402f896509b625042118123025e01a43fe80c88037008c4ad842513ae139424a805f12ca136c4a98879024a0434084801b02a6257c11b894108463014281848300aa047c08d88cf0f721c4c21d81c501922a743fa8801121227e43ca8697063609b41a442378036256c086802306b610944eb84e5092a017c4b284db12a621e43df87c30fb627e44158b79155a08dc31f85cd0cbe174c332858f0c3626243b5423789ca125402f896509b61f0c3fc88ed13ae256c21287bf13f22ab43ed8b790f8227f43d1801b02120434011835b19ee254c43c82350dce141402c81b30eaa1df43d78f69028a0f2c29d80051276351c35c8387071619c419288fd051908d63e187f90f8227f4288819b0ad2351c29d80058b4a0f8c00241538212109424a85870c2a1a546338e790822105432082350f7e) (ReplayFast.packedGroup 6 0x255a1c4cad1116632aa1c3c59b0d250dde2738d3486eb01fc416437391be199a0a0c62f02810dbe29886eb1ae2050219dc00d11fd059e3278166866f1a344de4333881e142445942f382a23002018c03113a622fa127c52902fa093c0bc42df91c2279c1c942718dd63b7c2fd86328373221419d40a988e234d2018c005006202a40dc86d0848f091c7c041b987ea0fcc0dc856c806300c4002855300560fcc054c00502ea02a4018426b815205d2121c33306e508560de83f682bb1b34327870480630014001821508b623844e5803103e2090c49a83d902ba34ec117826b1c6220443bb82fd00ba0992135c329000a0f641b98d3b04a2094c7c087e91a020fe44818219022d057622d8215139600c412180030c4623841c983890f2227ac0ae42438486238212fc527180105662d2832b0e0e1a4c1cd85530aa212bc0ac4243935a0dfc001805d0d5e01741bf876f0eea12743a781108063116c4e5821500621bfc4708005126a06fc55a839307620fbc07783430f2227ac001815d9aea2384001869512fe0e4c55a83ef076203bc5a283430a1e145c3c8872513d632e464485bb0ece01741c2824304cd00c622d89cb042a000c01883930c2a057212ec10f1359061e74e89ac82bb2384001800504ba1a9c34a830f06fe26b412e86a7063e21144fb8b19076e0572088c10f001e138443d403188b6000c4e582150c2a23841bf8003062e0ec455b8695007e1e444f5878b13ee07d466285ab191200c465c85850a1e26b4470837b1132000c2f88c9511aa177c088818684bb0f4c17987e907ee09c438441d38b4a074a10ac005000606f410a829104ba022c0df817d08b623844e5893508ee17c464a8035099222cc34689ed06ad097610a80030726116c47089cb0a9e0ebc17e805d1ba5092635383150b4a00ea10ac005042306f410a41a5834224da0b5c6cd0bdd020e3f280830fb9054e3278702828318ac649402d89c22c2200fc5a50035000e016839f000610a40a04003803e05ac4e08003073e00b448b83b112be05041be89311d020f6430e886c828305ac4e08003073e145401689170362024c31e40b7834e032200fc8dd02d62704001839f0a2a00b448b81b101de0e041584003805a007c0018429042202da001c003016f007c01689170702237200fc25d016e096c124815302d6270400f89bf0c3a0694422884d10a61d8c6e48995192a2c740a089a884bb02dc001c15312be06f40014249816e08464af815307b208440dd81b7099e00f408b824910e908460018152816f007c0168917172223741cf816b1382187405b41a5805a245c0b589c1075e3f1416f4153926200b448b837d126200b448b816b1382007c1d78fc5006625dc448839f137e054c43786ab1352136c0cfc10f05b63814212881b109e08f46b4811f155a125c0cd86e682a705ac4e0802d122e187446e8b91016f0bf41f64073837a0f4c1fa403b87a60e6200fc1a5005a007c21480731292257c00f81a5034200ea039c95f06ea0cdc4a4801f12be069412e803b926233ec4d4401f92be00b448b801f03420df4498401f92be007c0dd81b702ea0d7a00fc16b138200b448b803b12920e944af81a51f8a00cc4bb889104ba24c410883f705ea0c2c3ad88dd02fe054c0728fbd14021444285878b0f261e444f189f70e4a212c57a8dd50dce141402b80b70e6209ac00f807282a7257c1fb830b11ba1d6c01d894902d62704016891705de054c38287070aaa067c5b289a902ee193c0878509159a14b2108c36f12bd00ee4af85a507a621cc10881bb036e1d6c01e829304be0e5c19c817102de05b43f388b300760b0a108c95f07ee084416085330eb62d940a4860486eb06ec0db80a306bf1d6c1f943379216257a10ac3fb07ea0f743ad4211842203dc07e87e681af052406b421182ee05f40a68214834b26fc19b895f129206f412e893109ca0a442be835f0a7606941fb875b0aa6226c5158210834b13940de82910afa06941bb436f87ba0dda19bc33712bd0d3e1e78716866f06f448542b987a61c1c1fb82718aa61d6a0b5c16b12bd006e19b801a821b0544086817901460ae41cb401d87b2274c152812500060074328845907e505ae1c389bf13520e7c437816b126233dc00e416b93520e7c016891706fa0ee44a4816b19f6274a0b5c02d122e0c5c1cf89bf06ea0d3c1b7816b0dda3b7c284853504e22d921dcc39f070e26a426f834f06de05ac01689171e821b2c08e847501de06c45b28a570bfe0edc1fa83f314fa0e5a1cfc45b137d0e561e98704870f2374016891707020dbc5c8837505fa0e14017877286ef1d6c1fd4375805a245c028836f869e22143178d7116c90d8e29486f0869f35741a74271836200b448b80ef110a1b1c22b89e7092a138c46e886f135233dc35482711c7a0df449882a5024a18fc29d894d0fea15aa138c9a9020a043c49883d9024a0ddc2ab827113350d3e1a78d2516c90d7e016837d122d0d3e36486ea864b1544092402d805a26fa184c6e712ae041c76042f38656097a0f5c08b052207ac09942ef8a6602040be421580fe1f9a102c1bb07f506fe1ec852a834309740db81bb0eb614320cbc1bb007905761f983f5060e1fa2054c1bf1af100b622d802d11ba05744e0800d015228f4045835306b217d41968aa9075222cc28484328153))))) (q (q (q (ReplayFast.packedGroup 6 0x1a2411984db0c4e26b4072805d12f624d47c58c3e830300144e58083030200c412d82de810700c417e80030c32125433388330e56020c1c981cf126a30fc658808b1f02138c0e8805d03620d320e7c003006206460f8861905ad020e0018619092a00c417e80190cce20a4404882704b617c40f8869905c616ac2c286790cfe26b42a084dd10d500c64e58019000a000c30c8843006e1a7c163839300621a640fd8051062e060473380ef068a020c3c987910e9e27ac2d685ab0cfe26b4270810f001e10bc26b4181837a0d8c1cd8b07132211a40c840319086272c44c897f07260144018407791a62aaa018c003092a006453c831703f61a6434f86190852138c1a281db13de1e2c3c987910ff220ac42c89f70e9e27ac03b82d5030216b42d587d5082a162c0188710837f006413882f10d8e195a0cbc01900060e4c733859e832311e4127413f97123b5c1288f8082670fec1f981bb014503e61ef80c880632c84083824111b61da200ec08b0a66106c0994019800a006409f800d003a06fc49a401d806203e400e8019027e06440cb837f036214540dcc0e505610666045819786b2064e51e86368323001400c813f017601b209fc13f072505d60d681b30ace0dca09ac13b026a01640878107073a1cda09fc0f9003a00c4096c00307623efa094c16f072d049e07e882c82370e04413882913ee147c26340f980320014062c0c507ea06dc1af40c587ba1d6c18d40bf93fa202434a8aee803b006400e800d018a272a05dc20f061621b41fd83d302ea0ba405d80bf096a17fc14340c593a6006419d40298b26193c2ee401d8006007448e8019000a00c401481f5018a06c407784e300ba1c3c58583a305ea1a9c1e983f2818b007448e8005000600c400c8029070207d434c8983113a069418b84e300ba02d407480f1135e043c36182310e261eac06287470e921d344fb89dd0e4a0f9c5038385076a0c041dd40b580ba138c001897d021e26ba014c9cb0052238c0d880ef06161aac4d784db016a24dc1ec83f2816b384452b401d80320014018800313a61ed44428d710a623094077869919560c5400e836f03ea0e04441401d93a6007443683d3037100ae27d83268053238c185831a803300ac17e80030c3200c4014869500320ecc5994019805200c4001869500560bf430c825b003200140458a3d06a617d41ac868b065a0ea435c8aa90e1a22cc31f831b0e0608645a7402980560bf400181f1003200a4002803101f202d44e586a90e2a01740d889af1ae624dc1ec8a351a76175c38286d10d9e0d9a05ac0050062274c13886ed016a1c1207cc005003200ac12d8029037e022c07c8b99147a0d4c1ac8c950d1e0cb4554828d091622ca015c11b003200a40188003005601b430c886f0d8a272a015c0190056001208dc01913a604a2064c1b7032d01be2d2839480330e4c00c80c901ba00c200cc0050236000c01880290726032407c86990742186417e812705fa18641d0825b03f61a6401983810b02076c3c587910f0227dc39289eb19720abc156846303ae286c3f582fb050a00640378ccb0e5d049e35c84951669032609f8003072607ec34c80050062064443288e30c320664353842d00ce20f4425884f10161ff4074812701e204b42d58495019214dc4944191805221bc09f8003072607ec4e583af040a1e444f189eb10962b8a09fc003072607ec01480050062274c07c83ad027e21bc35488d90446232c1ec82a50c4a049209fc393108603e41d6800303f600c411189ac81f3274c08e40b587ba2d3c3814029800600c400280b5045a00a412d813f01f2380460b413f800600c400280b5045a00a412d82fd037e1f2c11c837f1d5603e66be89ca805301b40c9806d00560e9c09f86a90d56136c0c880291f7e24dc1ec8cd915f234ec417826f01f234020c8cfbf130500a67df831f0d46161c44e89af092a043c21280d1039e07a4014866f13aa1f843a1875f084625044e880550e260642014c0d10052123c1cc41e98896205c556413f836218642c3897f1132272c4218695182e145435c831f108a21444268d1d13f21d743b181e903fa274450f8077051e1c444d9813f09dd00ae036831b062200ac0ba81b707e9064e35383d303250c7618f83bb03550c6e1f983fb037605d2116c005016a06fc4e986eb0c12000c116825b04e20bf46be893506fe2b841db8704845b274c05a81299dbe1bb4375806d14ee18cc1638a3d0d56115425e8e58816b00140018393016a3a2c405882b070225ac35385a5072a18fc343411b83321a9a05ac003072607ec00280b50c323a2c405884b0236238c1d7842d16861d443538e7d0d620f4c505411b8726000c05a8e8b10221e5400281fb0d32274c1388393054a0e54738811b1fcd02d60018005006202d41c986191d16203c40587c510960664353896b085a2c9c0948495084626ba0ccc5a507a60e5438383f507e606642b642058726210c4e580371cce2cfa05ac393000a00c40018205016a1aac26d831b045a03bc59386a686373a2c40787c51f6a00cc2c3880713f232cc40887950fb60eb40fd8699073e24b40178029084a0d2c556848f16f20c6c18e8956873f3a2c4088795075a0c5c1be8a10816b0e4c0fd80371cce02d2102c00513a609c438283dd02ea00ac102439b8dda1b643e943998d0a) (ReplayFast.packedGroup 6 0x46c35a86450b5628dc5ea40a98006075400c404180420104027c1990725010e0db81bb0eb6028c01e829302520b22020c3810042000c35a86a7008221c402781090086142401a81b703761d6c01e80a305260e5c0b7814d0bf20b0a021c00300ea223400c404180ea0064001861502360a7c0fa83810d660c5c60e815b0a16144405481810086010402286c28303000c66d8695079e01d400c83810d660c5c60e8033098e1e643b78717047e0d840f240a980321acc00186950f1606044fb851e806b00840bb817d029a01fc01a873f015213220adc0030c2a07d41c0815b017e1dbc27a418180ea0064001878b0f22214c4f587d5191216ea0adc01906fe1acc18b8c1d000607d430a86950d3e050436d80bf01d203c442587990ede202c38b823f1972056a0b1c24d0bd22a0c64a85df0bc2164c32b415f80061a5430a807500321acc24a8dbf0a1213242078035176205f42d1880e82870b0426440fb81f60fc202bc76709de015c1808ccc8283006435980030c2a1b6c428884b0f2a202c5e5834881af0fdc06b875a810305f40bb808100fe05340a88c01033a20b209dc081030101d603a8004826f33043a286e681531a24256863a80eb073c01080750726003409d80ed015224d209ac3bd063e0dfc02e84e1021e25ec58c87990f3e1e943a7838b02be04e2076c00d1962050c7c040a98032000c30a8021001a1a5409a837f01521a9c18f83bd061e2114073c9f7163226b2054c021001a0e0c182801701ce39bc0548f810a3a149c0ce801281cf04d41bf80190d3e096c2f8805d113225fc001869509b632544d6810f03a204dc09c811101ce3afc076816303522ea439a884513ee05020e8ce9d06fe006400186150d661a5401087470e921d3439583c3154220244fe8763078a32e436d817909de145c28787790b76371c14585890e7501d60eb8033026a00640e786b3000618540e883a50d4e01d41ad81db1a9a011e32288071016223c429882b008e2f520edc021079a1d5c0de8291026a096c22d85f103b60bbc179817683b7049c64a894480eb073c09a81d1074a1a9c0eb802100ea039407e80f703d60e040ed41eb809e208203ac1bd052205f40bb80790292028c03a41db8006006409a81d50d660c5c60e8615052207d401986950db22cec3c587930f22278c4fb88531e461d3c39289eb109632246628cb90db6103c79b851909d62ddc37b83c502b618fc41d86a1045e136c19b84c283af073c1d881d1800604d40e7825b030a116c2a741cf8042116c0c441bf8de206d66b88978833b1b4c31d40a9804211f4080859504120c1414b80a8832f0de40a3819c82f30c0424c40a98042130c0548035059505061b58365064608fa09dc021037a07aa09ac13b119e04ec010814111c600644708135027e139402988cb03220a440de85830afa02f40bc850103ed05062948d7102821bc20c8c0030d3200641d8803f140628a20c4c191139504ee010813b000a04d409f839303222fdc0c4419188b614a460741898042122435380190006272c49b886f077a26bc7c385648303388411b413b804200640018615000a0c2c09a813f0726071c09d8e67127e0d747d2886f013a10b4322827515f62114426804505a21e8c429876303121c8a09fc00d058d04ee010839302760e9424486a68037006c093817702fa05341ba412781ee049a00dc01b0eb21b543698081180104ee09a8021061600640018a29108a21443ca8489072627dc28f8019038e000c34a80211f4a1a9c49e83470a460edc0778214826b116c01b410981ee03f441040fb8212028a059c6150d2a197c68c88290682313a052c4e300b206cc60f8940804b138c24a8003062e00cc30a80190d661a5401085870c8a37240128d2d1a32209c41988290db61adc2a289f9106a1cac404856113a239241a08134810701640d9813b183610f2018c03d05260e5a016cbe7193609da010c02108b6006405286b300061a5401680310106125468383b30f96029400c86b3000600b434a84951a0e0ea435383b3010600141b6825b06520d4c61f80fb1712094411340a58042116c001802d05fa07c400c80050c3200c404184950cee209c41988291056214c3bb88090f860f84059893700ba3014132822f1a762e241db86df0d4e31140528113193a326c39e40b3800600b400c84950cee20cc3bb882710a6001417e81f104b6325405988f700ba099411785e30c7e09c40df86b10a56346c49640b389ee3cba041c019005a000c2148538806300b40c88002805b008422d802d00da00844378019005a01b467b8a77147a09cc3f7402d8042116c0018019005a0e4c21484fe805b00b422d8020805b00841c98019000600b4471849514f221ba016c019000a00841c9800303f600cc30c8051092a29e4437871511b210a42a081db13de1fe442c8b150df5008600c8005000625fc44c803101060db401086a703020e4c016813f126900b600c80030c3200c4041836d03e20bf444c897f00421a9c0c08393032e096c2f8837f070a1db43b78771192a26b41e186351056043c550802d1dc60f1405981b4832f00141598935079a14aa0c0c0310032000c04182fd06da096c1d789471cbe161431f878481070b1c0188843006e065a018c019139600c40418529030223ac58386ed0de20aa431986a70d16)) (q (ReplayFast.packedGroup 6 0x6343a3405b8032008400b8393038e013c4e586cb0a6201d400081b106fa03bc4d684df0a82043c36b8c510a12128c1bb404f80061a6400c800100ea2d7c4288795007d005e00c8021001a0b1c49a837f002e33d4023c6130d4d005e010800d126a0064163837f00ea011c4e589ad1a2a114435383b7002e1b2c1958e5b1c1e14c4439885505363002023c021001a226400c8075000214544468002806b1b9c184823100b500060028021000600044bf8035130618540018021001a014c34c840507fe100403a84e3131900d629a86f11ae2080c3e888850c5e00b600883fc804b00840068053124a0c5c00186990066006420283ff13063c8c4038bb0800300840d08025004214d400081bf06fe00640128001004201c429a800319ea00b41c986f10c1218bc31580850f16201c59d88e71e420394344840f071100b60108198800300940108047036a00940108071008e182400c8075027e10a41c9802d000221944378898805b00641de831900ea000c620811310be126c3ca8a3b0a4a06aa000c021004a01c400c83bd00ea04fc21480470c5618bc30483930632000c34c81c70db21254000878b0f7e1fd440388270a4a0b54016885f147600d2016c01900ea125432f86430cce0b542718021193a1af4027890f0a3602b422f8c78800301d424a84e300320ef435f8021000627dc3d1885319962f9c5598c9b113622ec35e86bb045e041c29d863f031e20e409e83910396000401688d501e2020a042c9f710a62f9c45d822f0c7e35c40c74047804a14d4378403597ce073464740258042009401a835b034900d60018035010a006434d86b3004a0d6c01080ed07260e0430a8d4d0d6a011a042c085006a01d400c86b300061a54012835b004203b41c98033070207d42ad8615053a050436d80bf0ffa03a4078884b0ede20a442b880b09ea2f5465c86490e22352402b82670256012a042c075006a0094010800301da0e4c1c081f5010a217c42b877709ea131a042c0030c2a00d4010802501da0e4c0fa803300ea006434a80850c863224606880b0abe032a042c025000600840768393006a0e0403a80190d6a1a9c1e68331030a00cc288850b0d660d6c32587ad010a2ddc16e83c702fe0224070408580ea0094001803507021ad435383cd066218542af8b89045e021417a83f1011306ec0ca408597e2376201ac025004200dc09f8053006600d400186150d2a01d400c86b30db6213c3fe884d0ec6212c3e1884510a6138c0258495009f01d4010857305aa199c0d98f6d121d00d60018025006e18540108075027e014c01980190d6600d4322855d003200dc32280030b0e01d4010813f0c2a014c01986b3009d00d60018025006e18540108075027e014c01980190d66138c01a85890c86013e02784951a59013e00c802100ea04fc01b84290006185402986b30d2a157c2b0865f1a3202cc419809d009d00d603a8025006e138c288850b0ce600d43c38084806b01d428585110ce61e1c01b8019004204fc21480030c2a014c052885f10ae217442d872b13fa1f1c3b18a29085a00d40ba86a7068214ba042c0030c2a01d400c86b30d2a0084042808910ca0c0c013849506ba027459a40a580ea142c28886730f0e134401b80030c2a008409f80530d2a029407480f1141224a401a8e8d0b55029603a85110a16192c3d680370032008409f84290006185402980330d6602945bb82dd01523eec21640a986b60f1c0d6849f0315029626887bb006e01d400c8021027e10a402980330a8215142af8561084e02a405286e681530b5464d8833009f1a9c395852e806b00dc03a8019004204fc21480030c2a014c0198b43013a1a9c2358aa5020a125401a881110161cac41588db08160b5418140358006185434a8075003216ac33f8de911b1009e1e680f90ef5009603a80210032009c09f8393004a24dc4e588e317ee02a4027835c804b000c0108027027e0e4c34c8019038e01d40128935119618542148035015224841d2842d1c36035e13a8afb10a207fc16887950cb500d6001861500ea006435989b50bd2136c64a8495125a28c42a081091a5a18fc2ed85850d1a057a012c0190042009c09f8393038e00d4001858706fa009428f8d37196500961be802500e901061608c00806b0084013813f07260df400c81c70006185407f803506ba10b4422885113ee1e8c42987950a3e09e201ac37d00ea00640108035034e06dc0dd875b014600f4149839702da05bc0b8814d058612ac26d804110ca23642a08451021e0f1406b40419222010206bc0750032000c44684951b5e2094400872b11b500d6010803501fa03dc08d80d711b2244440140d786fa008403a801908a20edc06b411b800618541be807500321acc34c811a806b000c30a837d00ea00643598699006a046e28486db108a27dc28f888c81ff000c30a8021027e0e4c1be807500321a6444c88e101521a9c1de80c7085a142c42285a70a4502a6010830b0265010607f873e804f010400c8075126e0dfc013804f99f626ba013c9370042272c0068053062e01d41bf889d00061a9c0278027034e010c30487cf135d013e010800d00a624dc03a80e50169009e010813b00ea006401381490eb60fc41db8451135d01060108041009e000c00c869b0b0e01d43598695070207d405488710c2a) (ReplayFast.packedGroup 6 0x22643598f1d01fe01c4058840f0d4e023c1d283bd018e015c3c58845079e3ccc2168dd50006186c28c89ad09da1d0202bc3bd01cd001e00381050616035c02b4017926a0044722812700c2005c0a48095095a050a00bc01711c2049c00880ff027201c4416840f00ee023e02e831711323c7401984e3092a010c21e86a70f7e1f241d283bd0b521e8c42987951092026200bc0ff020a029400b882c80ef0a440de817702fa053c0a38079017e1d6c01e82950589010e021890a80c303fc06b8109014202fc03b84070582053c07b817702f606dc0dd82bf007a025c1f94057820a2a5c4898e070cad005e07b812d020a035c05f830b01fe0294160814f02ee06dc0dd8061007a092c13d40118136258c4e58017072600441ec8d3b04a20ca4099837107663e0430e8d011d02023c0258b1302ba02fc12f84c88023005c1c9832902660dc41d980570c3a0bf44ef8f811a02077c04780cb162604bc7408c9500ba02bc04184c90a1214742938c570022214430187771ea605c2057c0ff0bbe176c12986030cad0006057800082e7265c000412f825e00020b8c607000102c6058800082db2c440004169886200020b2c2bd0001058e220800081b30364000400380061b8200ac01500010136026800082c3087c000415f842600020adc837000105662ce800082a711bc0004149976a00020a0c003087504f60b980008277121c0004139925e000209bc69d000104d6105800080c7018c000413390460002096c881000104ae5df80008253227c0004121867e000208dc4210001040e08180008227000c0e0410995d20002082c5e70001040657f800081ff0c4c00040f98966000204dc09b000103b6780800081c336ac00040db8456000206bc8d70001035623d800081973c1400040c19dd6000205fc675000102f620e8000816b175400040b39c4a0002056cd4f000102a60018590814b2b3c00040a18b8a000204ac5b9000102461038000811f0884000408988320002042c5bf0001020e2de800080ef107c00040758b820002038c5c70001016e2f5800080af30fc0008a3d1dd5013e14c86570bc5012e3678324808b326c269830f14fe145c30681370b76059402b8761027101060de817702fa036c03f80790dbe225c39f8335032d00b625682ce8043000418985c715d219d4146842b0e1500760008313125e02c46d58090802f005c4e540198d9e154428e84ad0129002600083130011005e4b1801907260074016800104b624d41bf83130042097400b86a700ba26b464a831f09c21a94020804501ca3e043cb820d065a08bc385860703ba1944151404580020c4c0228f050af227b425786930b7a048c29384c8808b00040208313071a0d5c67e841f1d922d242e3857502a6241a020c00102d201047c0810109720cb41c385d50245008637e851503620ac40728020805b000400e802d008a35ac7c0404580ba1acc49a837f00820ecc17e8045070a077c1ab832b0d4e04d44d640458ede1dd44fe874f18ae04444d6404180021b0415e8893105a10c4764851d176900b649a837f036214540dc893500ba00841d980408043000427186c106260af4451882d0d4e125420f83ab043a393a00ec001126a0c4c045801d005a0084090805d00820a440de817d02ee02f42bf85530aa22c8c6f2832f01aa09b4349404185fa187415984e3092a077c15d8c3306660d5a016c001003a022c49a837f005a0a440de8177135a04f408785d90d4e0cac0a68f0c805b000c49a869f0d66007430e82fd005a048435383bd18fe190c159805d092a138c0f782bb1866142c2888416805b007417e808b06560be41ab401d8002022c36082bd112620b41868ec9003a0102012c61d07662b0a010c001065616941ab845d0d2500660008313072623842f38acf042e33f41aa82470181005e1e981588013171420c826280071684000c021002e000403b8d71110a004c004802c8003005c4bf8021001a014c4c18025008a000c0fa800100ea00641c08d96802f005c0228021003203b41c9800100ea000c02580771ae22214009800900220e043d8808e8097000c0108019002e03b41c9804503ea000403a83811b2e227404740458042006407683930066000403a8003009e1914038805b0d6614541d88b5f15f609d430a8845109a213c02282d10ac6214c3b187fd00961c8a038c01900ea008403b8d71110a262a02dc07503460062027c019000a00dc01080ed0726058c02788e300ee35c44428c92809f00040968074802f006400080750006005c1c9804f00b610a404189370762061403840838042086c0df407180061a64000807500320ec45af80d71b2d016e0278017072600840388d71110a01dc00980090022016c4014077804218bc6924071800206444d7805b803201d400084df0a8223cc08780a0809f005c1c98019000201d4001804f10e210a4047893510de232a027c0170726000403a8003009e016c1bd81f500e201dc35383a30e1d01de00080751e8214240d880ef056101c6000807501de02d202dc0170726016c3538071003201d41be8cfb10de2362038c019002e0e4c000805b0d4e0ef41d186bf062e01d44d685411cc2217c42e87a90ffa0e2c03b84dd02c236ba02dc0170726013c02d807100421b2c437836e80e30df400c800100ea238c2f489af11e6))) (q (q (ReplayFast.packedGroup 6 0x3db4332808d0c3e183c17f87cd0dce1ccc0c18dae8093000434d8827106627e4429872b0b9e1be41b0804880b3000424a8645062e06c407784e30d36027c3c48b550f161e4c3c8810b00b2214c3fe87630a7e124c557808d16d501861558dc880bf09fc000404f875e348200bc15f0192005c0b788fa8057000422b802a80070564001816502d205ca007c00f0b4a1c82022c0370989010e00083d90b4a282a020c00101aa13da01cce53000100c61ec8215060e1d6c2a9812502d61b42016c8e905d60e5a014c32f01ea0d4a012c145071d008619883cd0899007e081822501661baa00ec103117d003e3f4800e803305440868017837606dc0518030802b040c37540118a6a018a007c5a50571000604d8001001e058c008833d02a60b7c00440118002003c07f839305ca02cc00a400f801e00040088f1d1396258c00b835b108607b41d78381000e187417e876f0efe27741568a1515da0a0c1244017801e00044b183d906b6210c1c080ff002e012c0a4815d0272300405f89430a4e02d4038805d003a1a4c264844903be169407280d30d4e2d444b48378802f00041ad88430702258c00780ff002e18240a4802d0d4e10b44288795140203940778042802f0d6c421838101fe04e44a1805d09c6125400e86930d62048c2d28017016a1a9c0ef8019074a1c3a00ec4ad162602d412881350532004a007c97f00020d6c0078163108603641c983ef02a600bc02881ed08fd00560818163023604ba007c00100223c744e5800f075e0d6c42183810c3a37c4003400f80020d6c4218011070222644e58f1d01fe003c3048149095a00b411486a7074a10b44228851109a1e8c42987950ec622d40bc81f303c608d2007c00f09c226b2007c00106b6210c02e80ff0272250c4e5801112c63c7400e8381113200cc00781df026a2c4c41680150d4e22d42ad878b0f261e444f1850910a61d3c392884b008a049c02040158d260d6c4218899005a0f34070879d0a4e1324677812706f203ac1178f58801f00041ad884300ba03fc09c8943139600444b18f1d003a0e0444c8033002a1a9c00780ef01d628043a4876f10ae278c4258044801f03fc038840f02720a4402080e501ee280400787a10f2500761ad88430702226401980ff003a18240a4802d0d4e0e94216884510a2213442987950ec6326c64e88b51e660a7c582401d86b6210c1c086b312c603fc09c894309c6017424a801703be04d458986931b2e00660938019099203b420786a7087a2cc445a40198a1213f4299855b18021b4c3534017892a0d6c4218899006603fc038840f087a1efc3e487c10f2a27f41b480150d4e0e9418c88b5140237546dc81f303c6044a00ac0ff00e204e44a1801c801f03fc0388407009a0944027400982060e6a000c0011396040c0908c0a8007056409c801502b2040c0b286ef080e130438f400192fe1b6400080030022077c0198e45126a2cfc18b825d0f161e444fb872506d608bc0048d5711c1002664a80f880070004008800302be24d47228f1d12c62384062805d01de00fc4d6878d001d000649a8001002239140018f1d002e0024470827d03da30a200bc963135a138412e8e450422005c01f80ef17ea2382004c1050011005e07f8105014a005c36784ad003214742a8887f0e0e141c1ee80df02ad000649a896300220c5c72280031e3a00040ef801f01ca0d243c989e30e9e212c0128021182e049a010c091004100960af813511c22454093401f803e077c18b8e4501fe008409584af00ce080435386b10b69007e0ef815f11c2007c1d8870e803f077c7228043029200a404189270a1214cc2ad8c0102ce1a9a000c01100063c74000801f0043238413e80390f21007e07f8105004a2a02000c4e31c8a000401083b1074a049c00f86a68043039424a8899006627a43c5879313c627dc3a787fd109623b46dc819b1baa049c2dd8445010e071400f80a90d4e23e466580cf11b620ec2bb82d909dd000600083b101890006722800111c20084077851502610086000804302920082000c0ff020a000400b8e810085015e05c82c28053058409a815f01fe27b420480db00ea02fc366864f03b200a2021c4e700bd000e0018004804b041407f8101014217ec0448638802f028406b80be8007000c4e5400783da355a001c0030022391400381df126a0c5c3598200800f000c0088f1d126a001c01f89e310960092003c0111e3a39140018935062e0ebc07f861d05ee2b0c4708845020a029408080a1011218e42fd8a97080e015c353814d06723e12001c9cb0022391478e86b3113224d418b800303be057c4708007076200fc52e80eb0f1e278c3a4876f10ae145c287884b1baa2b0c2dd805d02220e143f686590a95001e09a81611626049c00b8085000d005e09a81611626049c0af81df126a004407f80170522132464a808313d9005e44c85a900861a9a003c4c905820522001c011126a391478e8003076200fc077879313c61d3c4258ac30c1204ec470805d001e26b2001c9350022391400b800711c2000c304814909d212b4160807700c2103c26480e5011e1a9c2d38a00811f1b54094407782920b043048317037a0434353842d00ae2112030c05d062e3c7401984e3092a10f461987bf0f920bd418089f70f2a38441a74003800e23840e28011062e) (ReplayFast.packedGroup 6 0x14ec26c87e50fc21e543a189e9134210d2009c0010036008400b800900a6004c4d784251425008600480ad0026238a00dc00900a61a5c00b800b003602b4021835d11fa21343b18729000200240298697002e002c00d80ad00860d7447e884f0ffa21343b1884b0f8600cc18c86b9108a327c35584db07b20ebc30e886511b212545c2842505ea047c6b481e907f202dc326401b8012014c00b80ad075e187434b803300360bf40f68e7d07d9006e00088651196234446c84e31cfa067a00bc00b01890046000800b07a601bc01681d28017002422d80010012014c0088cf712de2224271842900c627744fe800b034600bc02880ad068607b4656401180020024008805302a619140d186b30d2e33dc24a802312de22242718429004a006c656805d00420d7415a8d190c1a009c3c58845116a078c00b402780020c64444896f0c8a00cc4fc8853054214fc64d8c9d1f2e14140d9806516a90086201800080370024029869702a6016c013830b02be2cbc54182b501ae0a9c0aa8d18802f1a5c04e8a011b72375403285048023000400480531e5e19140088017075a33dc24a896f1112138c21480ef00b2018c335866d13ba01240308342802f0004008800900a633dc4b7888909c610a403189dd13fa002c0d1801382060472005c69700150046000800900a6004424a84e3085200940a981a28023000400480531e5e0c5c00881a30d661a5c67b896f1112138c2148021056a004c00b8cad04aa307416983c5020e008c00d87470eda12a458286208037000411c8645062e27e400d858d0ca9008e00086b306d2186c061401b8002029c019801b1d9e07cc5cd40178002016c185815f002e056c1f882810ca6015c051401380020044004805319ee068c01082b511121a5c35986451e5e00cc07280f101d20d040098cad0c421db43b789f910a627f432a853f06d21202009c00100b60c2c0af801700ee03ec0ad83f101ae0b04176801304b10086000842909c633dc444896f092a002402986970d66191479783171a321824306861b027a32b402e823904aa307416983c5004202645aa878b03661ccc0534021820e00cc078811900361d1c3b687f50a6e00d200dc0010c8a27e442982a10a7e255a007c5cb00010026000800900360e4c01080370096096c1c082b7004603bc4f381530292272c78e83b1001e1a9c18c8a010f161e4c3e2800113f203bc02e8381006625fc44c89ad084a13845aa81a9035e2ab47cd8423019a140c248840f0a0a01d42c284f2804700dc1c0801d0062272c78e800705fa07b41d7861d0ede1dfc4ee8e2b055a2bb450a83430a120a0c353831501ca03b401d402180020e4c01080ef126a0c5c733801b006625fc44c800904ba26b421284e11c0a08f411d8023075a38f40d481af0a0613bc3f9803d1396040c02f86810d4e02cc06881e909d21c44282854d03f20154035841309b21f6c38c403d80020eb4077803312c200fc348861d0f16278c05586dd0fb6112c287851716ce1362011c001135a1384212825d0066054c0c48f1d007e1a443c583b70fb6253438e84d880430004004801d13960e4c00d80730d4e0e9478e8935062e399c019897f113209744d68e9d084a1384702823d042218740f48021008a283c71e87930306008a010c0011c0a08ec27084250d720e9401980f101d2008438987470f7e211437184370fca28ec2d8831c80471d3c3504021800200cc4fb87db0046332c26b84d9047612942a680650fe5006e004801f0726006c01b800912c200f400086450d6600dc02e8381006625fc44c802101d620543e088570dee26b421284e100fa108a01ec001075e1212010c001037a00dc12d82b700ba0e044bf8899135a13842a3803d01ca03dc09380fd02e604d40508137081e008406686a7074a01a201ec077052225fc0be808102ee01e403f86a7128600f460085f301ae11940ef8350807b053c0a58453009a00f200dc0090036007e00f89ca8037000449a801b030e238200dc961072624d4733897f0012006c03881bc803725847338935072625fc004801b00e30004322803f00e2111c3c5401b800219144d6810f09c225342a3884511e20c2c4bf829100361a9c1d28dd508c901c600086b3007e0ec43c589e313ee214c4258c8b0e0201c2018c031000101ce004807280fb36045568f9b0a9101de05e80b505de03dc2244071977a37542f689d8803303cc0384009872600640a98009005e0eb40d889e7006e210c73389ad00cf000418b8b4a80bf040c0e18f41009f00ac05940198726017c4e58f1d003200dc1c0825b12fe226402186a706320e94027884f0f26066c6ea8f33068a3acc043404f80021254271805d0f8a37044d640198002272c1c98f1d09c6125402f89351cce009400c88e100ba013c062402581261fdc476401984b6399c49a8019004a272c1c983af1e3a25fc44c884f0f26066c6ea80451e66091404340258002138c033401984b60064353807713961ae41c983a5126a0c5c7338f1d006625fc44c879f0f4e213c3c98ccb033637546dc80451e660d1428280650eaa072401240778002399c271893500cf22644bf82db1359006602f83d30b4a019c0a482c1003101c60fc898080cf21cc185815f059a01f403f8173080e01c2031c7c10fee20a442b80010d36191429f84951b92)) (q (ReplayFast.packedGroup 4 0x341d9861d05fa24b421286e4802700040088645000e004c0ef81930c3a0bf433088330eee1882009c0010022001c0098993008d004e000800705ce0ef4233401180121acc003806d02da02b43538935113225fc18f83ab0072217c42b885b0f5227f43b183210bda04fc30e828909420782007c3b30575002e0c380008013001c01480c101160d62003c00908b6002c00486ab09b6003c0038053002203740a94011800226bc24a805d1c262452005c0010012002c00886ab09b60f640078007015a014c01988e310ca234446c810302a612542128125054a14ec474863f170e25741ae8795036203bc0688013003226040f3871b0f72005c3df87f50282144c2b5401780021f6c4fc8d9e80270004212866d0cde3582008c0010022003c0038009015a014c07189e702a500460078007001202b402988e311b2232c0a983ad1cfa06c40778066801f002402980070a2a1a5c0d88a6f0fee00444fe8b6106b9001e0008009015a005c009801d037a003c00380e2801f00040048013037a005c00580ad07b2098410c811505c201ec12b81170485001e0008053075e187434b8033003607b40078925125a10942708381000e1db43b787750fb627e471587c5155a10da00dc00100a600cc46c88cb1cfa109408784e109ca0a442c1857d091a) (q (ReplayFast.packedGroup 3 0x260008003000e0024005806d002a040c37681211dbe3a740158ac08017000c05689cb02061bac02786ec801300240098515092a003c0048007001a002a009c009000e022c005800d05fa187417c83588013000c003806d02da1a9c00483ab1fde02ea008c26b1571000e0088003126e040c37681211da9000e008801304b6000c00e801581c60002001c0010c8a001c00b8001000e08e4322837f002a000a00bc0010472272c006837f002b017417e826917de361a009c011000e01b400980ad003d004e000800700da05b4353803910b61d8c6e48609002a0044003806d015a272a008c0010022001c00989350f96) (ReplayFast.packedGroup 1 0x140008041000d00060038001126a1f2c006800313e624da001c00302061bb40908edf00563152000c00908b60004003800b030e01b2005c0030022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 6 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h12 h32 h36 h42 h52 h56 h60 h64 h92 h94 h100 h106 h107 h122 h123 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3764,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z887,(R u37 (R u1 Z1672 1) 37),(R u101 Z2738 101)⟩,⟨⟨Z293,Z3914,Z293,Z293⟩,(R Z1022 u92 92),(R u37 (R u7 Z1973 7) 37),(R u57 Z2927 57)⟩,⟨⟨(R u106 Z486 106),Z4015,(R u106 Z486 106),(R u106 Z486 106)⟩,(R u56 Z1201 56),(R u101 Z2317 101),Z3251⟩,⟨⟨(R u7 Z710 7),(R Z4098 u60 60),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u12 Z1408 12),(R Z2486 u128 128),Z3530⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3809,(R u1 Z42 1),(R u1 Z42 1)⟩,Z910,(R Z1761 u100 100),Z2770⟩,⟨⟨(R u71 Z332 71),Z3937,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1072 u69 69),(R (R Z2060 u100 100) u120 120),(R u57 Z3013 57)⟩,⟨⟨(R u12 Z552 12),Z4034,(R u12 Z552 12),(R u12 Z552 12)⟩,(R u57 Z1250 57),(R u106 Z2361 106),Z3331⟩,⟨⟨(R u71 Z748 71),Z4129,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1505,Z2541,Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3866,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z940,(R u37 Z1879 37),(R u56 Z2807 56)⟩,⟨⟨(R u71 Z366 71),(R Z3977 u60 60),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1121,(R u106 Z2161 106),(R u57 Z3123 57)⟩,⟨⟨Z605,Z4054,Z605,Z605⟩,Z1305,Z2388,Z3401⟩,⟨⟨(R Z806 u76 76),Z4156,(R Z806 u76 76),(R Z806 u76 76)⟩,Z1569,(R Z2588 u122 122),Z3653⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3897,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,Z976,(R u37 Z1911 37),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨(R u65 Z431 65),(R Z3996 u60 60),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u71 Z1161 71),(R u36 (R u12 Z2232 12) 36),(R Z3182 u64 64)⟩,⟨⟨Z656,(R Z4074 u32 32),Z656,Z656⟩,Z1358,Z2439,Z3469⟩,⟨Z865,Z1591,(R Z2645 u123 123),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3776,(R u65 Z23 65),(R u65 Z23 65)⟩,Z895,(R u101 (R u65 Z1698 65) 101),Z2753⟩,⟨⟨(R u7 Z312 7),(R Z3923 u107 107),(R u7 Z312 7),(R u7 Z312 7)⟩,Z1032,(R u101 (R u71 Z1999 71) 101),(R u121 Z2940 121)⟩,⟨⟨(R u12 Z497 12),(R Z4019 u32 32),(R u12 Z497 12),(R u12 Z497 12)⟩,Z1213,Z2329,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u7 Z720 7),Z4102,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1469,(R u57 Z2493 57),Z3546⟩⟩,⟨⟨⟨Z61,Z3827,Z61,Z61⟩,Z914,(R (R Z1813 u100 100) u107 107),Z2786⟩,⟨⟨(R u7 Z338 7),Z3962,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1076,(R u57 Z2083 57),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R u12 Z560 12),Z4039,(R u12 Z560 12),(R u12 Z560 12)⟩,(R u121 Z1265 121),(R u106 Z2367 106),Z3338⟩,⟨⟨(R u12 Z759 12),(R Z4141 u107 107),(R u12 Z759 12),(R u12 Z759 12)⟩,Z1509,(R Z2562 u52 52),Z3596⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3875,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z948,(R u101 Z1890 101),(R u56 Z2815 56)⟩,⟨⟨(R u1 Z392 1),Z3981,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1126 u94 94),(R (R u106 Z2168 106) u122 122),(R u121 Z3137 121)⟩,⟨⟨Z628,Z4059,Z628,Z628⟩,Z1312,Z2401,Z3433⟩,⟨⟨(R u1 Z817 1),Z4161,(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z1577 u32 32),(R Z2593 u122 122),Z3660⟩⟩,⟨⟨⟨Z261,Z3901,Z261,Z261⟩,(R Z995 u52 52),(R u101 Z1933 101),(R u57 Z2914 57)⟩,⟨⟨(R u12 Z443 12),Z4000,(R u12 Z443 12),(R u12 Z443 12)⟩,(R u71 Z1169 71),Z2276,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z675,Z4082,Z675,Z675⟩,Z1364,(R Z2456 u64 64),Z3501⟩,⟨Z871,Z1597,Z2682,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3783,(R u65 Z32 65),(R u65 Z32 65)⟩,Z902,(R u36 Z1724 36),Z2760⟩,⟨⟨(R u71 Z319 71),Z3927,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1050,(R u56 (R u36 Z2023 36) 56),(R u121 Z2944 121)⟩,⟨⟨Z509,Z4024,Z509,Z509⟩,Z1225,Z2343,Z3319⟩,⟨⟨Z728,Z4119,Z728,Z728⟩,Z1473,Z2511,Z3568⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3831,(R u65 Z65 65),(R u65 Z65 65)⟩,Z919,(R u36 Z1825 36),Z2798⟩,⟨⟨(R u7 Z342 7),Z3966,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1103,(R u106 Z2144 106),Z3105⟩,⟨⟨(R u12 Z567 12),Z4044,(R u12 Z567 12),(R u12 Z567 12)⟩,(R u121 Z1274 121),(R u106 Z2372 106),Z3380⟩,⟨⟨(R u12 Z771 12),(R Z4146 u107 107),(R u12 Z771 12),(R u12 Z771 12)⟩,Z1519,Z2566,Z3613⟩⟩,⟨⟨⟨Z141,Z3879,Z141,Z141⟩,Z958,(R u101 Z1896 101),Z2850⟩,⟨⟨Z410,Z3985,Z410,Z410⟩,(R u7 Z1135 7),Z2190,(R u121 Z3144 121)⟩,⟨⟨Z635,Z4064,Z635,Z635⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2411,Z3439⟩,⟨(R u65 Z840 65),Z1582,(R Z2618 u52 52),Z3666⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3905,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1003,(R u101 Z1937 101),(R u57 Z2918 57)⟩,⟨⟨(R u12 Z454 12),Z4004,(R u12 Z454 12),(R u12 Z454 12)⟩,(R u71 Z1175 71),(R u37 Z2287 37),(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨Z682,(R Z4088 u107 107),Z682,Z682⟩,(R (R Z1389 u92 92) u123 123),(R Z2460 u64 64),Z3510⟩,⟨Z877,(R (R Z1653 u92 92) u94 94),(R (R Z2699 u100 100) u120 120),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3789,(R u1 Z36 1),(R u1 Z36 1)⟩,Z906,(R u106 Z1755 106),(R u56 Z2766 56)⟩,⟨⟨(R u71 Z327 71),(R Z3933 u60 60),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1056,(R u56 (R u36 Z2030 36) 56),(R u57 Z2955 57)⟩,⟨⟨(R u12 Z547 12),Z4029,(R u12 Z547 12),(R u12 Z547 12)⟩,(R u57 Z1242 57),(R Z2351 u42 42),Z3325⟩,⟨⟨(R u71 Z740 71),Z4123,(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z1495 u94 94),(R u121 Z2525 121),Z3574⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3840,(R u65 Z70 65),(R u65 Z70 65)⟩,Z926,(R (R u36 Z1842 36) u52 52),(R Z2802 u120 120)⟩,⟨⟨(R u71 Z361 71),(R Z3972 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1112,(R u106 Z2152 106),(R u57 Z3112 57)⟩,⟨⟨(R u12 Z571 12),Z4049,(R u12 Z571 12),(R u12 Z571 12)⟩,(R u121 Z1280 121),Z2379,Z3386⟩,⟨⟨Z794,Z4151,Z794,Z794⟩,Z1564,Z2579,Z3641⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z3883,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,Z969,(R u101 (R Z1904 u69 69) 101),(R u56 Z2863 56)⟩,⟨⟨(R u65 Z422 65),(R Z3991 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u7 Z1146 7),Z2195,Z3158⟩,⟨⟨(R Z647 u69 69),(R Z4069 u32 32),(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z2434 u107 107),Z3454⟩,⟨(R u65 Z849 65),Z1586,Z2630,Z3703⟩⟩,⟨⟨⟨Z287,(R Z3909 u32 32),Z287,Z287⟩,(R Z1018 u92 92),(R u101 Z1941 101),(R u57 Z2923 57)⟩,⟨⟨(R u106 Z476 106),Z4010,(R u106 Z476 106),(R u106 Z476 106)⟩,(R u56 Z1189 56),Z2299,(R Z3233 u64 64)⟩,⟨⟨(R Z702 u94 94),Z4092,(R Z702 u94 94),(R Z702 u94 94)⟩,(R Z1393 u123 123),Z2468,Z3519⟩,⟨Z881,(R (R Z1657 u92 92) u128 128),Z2722,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3773,(R u65 Z19 65),(R u65 Z19 65)⟩,Z891,(R u37 (R u1 Z1677 1) 37),(R u101 Z2740 101)⟩,⟨⟨(R Z296 u69 69),Z3918,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1023,(R u37 (R u7 Z1974 7) 37),(R u57 Z2928 57)⟩,⟨⟨(R Z487 u76 76),Z4016,(R Z487 u76 76),(R Z487 u76 76)⟩,(R Z1203 u32 32),(R u101 Z2320 101),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u7 Z713 7),Z4099,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1447,(R Z2487 u128 128),Z3531⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3820,(R u1 Z43 1),(R u1 Z43 1)⟩,Z911,Z1765,Z2771⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3938,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1073 u69 69),Z2064,(R u57 Z3014 57)⟩,⟨⟨(R u12 Z554 12),(R Z4035 u32 32),(R u12 Z554 12),(R u12 Z554 12)⟩,(R u57 Z1251 57),(R u106 Z2362 106),Z3333⟩,⟨⟨(R u71 Z749 71),Z4130,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1506,Z2551,Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3868,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z943,(R u37 Z1880 37),(R u56 Z2808 56)⟩,⟨⟨(R u71 Z368 71),Z3978,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1123 u94 94),(R (R u106 Z2164 106) u122 122),(R u57 Z3124 57)⟩,⟨⟨Z609,Z4055,Z609,Z609⟩,Z1309,Z2389,Z3410⟩,⟨⟨(R Z809 u76 76),Z4157,(R Z809 u76 76),(R Z809 u76 76)⟩,Z1571,(R Z2589 u122 122),Z3654⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3898,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R Z992 u52 52),(R u37 Z1912 37),(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨Z436,Z3997,Z436,Z436⟩,(R u71 Z1163 71),(R u36 (R u12 Z2241 12) 36),Z3183⟩,⟨⟨Z664,(R (R Z4076 u32 32) u60 60),Z664,Z664⟩,Z1359,Z2440,Z3479⟩,⟨Z866,Z1592,(R Z2646 u123 123),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3778,(R u65 Z25 65),(R u65 Z25 65)⟩,Z897,(R u101 (R u65 Z1703 65) 101),(R u56 Z2754 56)⟩,⟨⟨(R u7 Z315 7),(R Z3924 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1044 u5 5),(R u101 (R u71 Z2000 71) 101),(R u121 Z2941 121)⟩,⟨⟨(R u12 Z499 12),Z4020,(R u12 Z499 12),(R u12 Z499 12)⟩,Z1219,Z2332,(R Z3263 u123 123)⟩,⟨⟨(R u7 Z722 7),(R Z4116 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1470,(R u57 Z2497 57),Z3563⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3828,(R u65 Z62 65),(R u65 Z62 65)⟩,Z915,(R Z1814 u100 100),Z2788⟩,⟨⟨(R u7 Z339 7),Z3963,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1089,(R Z2086 u42 42),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R u12 Z561 12),Z4040,(R u12 Z561 12),(R u12 Z561 12)⟩,(R u121 Z1268 121),(R u106 Z2368 106),Z3339⟩,⟨⟨Z762,(R Z4142 u107 107),Z762,Z762⟩,Z1510,(R Z2563 u52 52),Z3601⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3876,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z950,(R u101 Z1891 101),Z2817⟩,⟨⟨(R u1 Z396 1),Z3982,(R u1 Z396 1),(R u1 Z396 1)⟩,(R Z1127 u94 94),(R (R u106 Z2169 106) u122 122),(R u121 Z3138 121)⟩,⟨⟨Z629,Z4060,Z629,Z629⟩,Z1313,Z2404,Z3434⟩,⟨⟨(R u1 Z823 1),(R Z4165 u60 60),(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z1578 u32 32),Z2594,Z3661⟩⟩,⟨⟨⟨Z264,Z3902,Z264,Z264⟩,(R Z996 u52 52),(R u101 Z1934 101),(R u57 Z2915 57)⟩,⟨⟨Z446,Z4001,Z446,Z446⟩,(R u71 Z1171 71),(R u37 Z2278 37),(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨⟨Z678,Z4083,Z678,Z678⟩,Z1365,Z2457,Z3506⟩,⟨Z873,Z1598,Z2688,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3784,(R u65 Z33 65),(R u65 Z33 65)⟩,Z903,(R u36 Z1725 36),Z2762⟩,⟨⟨(R u71 Z320 71),Z3928,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1051,(R u56 Z2025 56),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z519,(R Z4026 u107 107),Z519,Z519⟩,(R Z1231 u120 120),Z2344,Z3321⟩,⟨⟨(R u71 Z733 71),Z4120,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1489,(R u121 Z2516 121),Z3569⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3832,(R u65 Z66 65),(R u65 Z66 65)⟩,Z921,(R u36 Z1831 36),Z2799⟩,⟨⟨(R u7 Z343 7),Z3967,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1105,(R u106 Z2145 106),(R u57 Z3106 57)⟩,⟨⟨(R u12 Z568 12),Z4045,(R u12 Z568 12),(R u12 Z568 12)⟩,(R u121 Z1276 121),(R u106 Z2373 106),Z3382⟩,⟨⟨(R u12 Z776 12),Z4147,(R u12 Z776 12),(R u12 Z776 12)⟩,Z1520,(R Z2567 u52 52),Z3620⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3880,(R u12 Z155 12),(R u12 Z155 12)⟩,Z961,(R u101 Z1898 101),(R Z2853 u120 120)⟩,⟨⟨(R u65 Z415 65),Z3986,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1137 7),Z2191,(R u121 Z3149 121)⟩,⟨⟨Z637,(R Z4065 u32 32),Z637,Z637⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2418,Z3446⟩,⟨(R u65 Z843 65),Z1583,(R Z2619 u52 52),Z3668⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3906,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1009,(R u101 Z1938 101),(R u57 Z2919 57)⟩,⟨⟨Z457,Z4006,Z457,Z457⟩,Z1177,(R u37 Z2290 37),Z3211⟩,⟨⟨Z685,Z4089,Z685,Z685⟩,(R (R Z1390 u92 92) u123 123),(R Z2461 u64 64),Z3512⟩,⟨Z878,(R (R (R Z1654 u92 92) u94 94) u128 128),Z2700,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3791,(R u1 Z39 1),(R u1 Z39 1)⟩,Z907,(R u106 Z1756 106),(R u56 Z2767 56)⟩,⟨⟨(R u71 Z328 71),(R Z3934 u60 60),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1058,(R u56 Z2031 56),(R u57 Z3010 57)⟩,⟨⟨(R u12 Z548 12),(R Z4031 u60 60),(R u12 Z548 12),(R u12 Z548 12)⟩,(R u57 Z1244 57),(R Z2354 u42 42),Z3327⟩,⟨⟨(R u71 Z742 71),(R Z4126 u60 60),(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1496 u94 94),(R u121 Z2529 121),Z3575⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3841,(R u65 Z71 65),(R u65 Z71 65)⟩,Z932,(R (R u36 Z1843 36) u52 52),(R Z2803 u120 120)⟩,⟨⟨(R u71 Z362 71),Z3973,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1114,(R u106 Z2154 106),(R u57 Z3116 57)⟩,⟨⟨(R u12 Z572 12),(R Z4050 u32 32),(R u12 Z572 12),(R u12 Z572 12)⟩,Z1282,Z2382,Z3388⟩,⟨⟨Z798,Z4152,Z798,Z798⟩,Z1565,Z2580,Z3645⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3884,(R u36 Z160 36),(R u36 Z160 36)⟩,Z970,Z1905,(R u56 Z2869 56)⟩,⟨⟨(R u65 Z424 65),Z3992,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1148 7),Z2223,(R Z3179 u64 64)⟩,⟨⟨(R Z651 u69 69),(R (R Z4071 u32 32) u107 107),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1341,Z2435,Z3456⟩,⟨(R u65 Z851 65),Z1588,(R Z2641 u123 123),Z3716⟩⟩,⟨⟨⟨Z288,(R Z3910 u32 32),Z288,Z288⟩,Z1019,Z1958,(R u57 Z2924 57)⟩,⟨⟨Z483,Z4011,Z483,Z483⟩,Z1194,(R u101 Z2304 101),(R Z3234 u64 64)⟩,⟨⟨(R Z703 u94 94),Z4093,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1396,Z2474,Z3524⟩,⟨Z882,(R (R (R Z1658 u92 92) u94 94) u128 128),(R u101 Z2729 101),Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3774,(R u65 Z21 65),(R u65 Z21 65)⟩,Z892,(R u37 (R u1 Z1678 1) 37),(R u101 Z2742 101)⟩,⟨⟨(R u7 Z303 7),Z3919,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1025,(R u101 (R u71 Z1988 71) 101),(R u57 Z2929 57)⟩,⟨⟨Z493,Z4017,Z493,Z493⟩,Z1209,(R u101 Z2322 101),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u7 Z714 7),Z4100,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1461,Z2488,Z3534⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R u1 Z44 1),(R u1 Z44 1)⟩,Z912,(R u36 Z1773 36),Z2772⟩,⟨⟨Z334,Z3960,Z334,Z334⟩,(R Z1074 u69 69),(R u57 Z2076 57),(R u57 Z3015 57)⟩,⟨⟨(R u12 Z557 12),Z4036,(R u12 Z557 12),(R u12 Z557 12)⟩,(R u57 Z1253 57),Z2365,Z3335⟩,⟨⟨(R u71 Z751 71),Z4131,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1507,Z2560,Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3873,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z945,(R u37 (R Z1888 u5 5) 37),(R u56 Z2811 56)⟩,⟨⟨Z386,Z3979,Z386,Z386⟩,(R Z1124 u94 94),(R (R u106 Z2166 106) u122 122),(R u121 Z3132 121)⟩,⟨⟨(R Z621 u5 5),(R Z4057 u107 107),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1310,Z2392,Z3424⟩,⟨⟨Z811,(R Z4159 u60 60),Z811,Z811⟩,Z1572,(R Z2591 u122 122),Z3656⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3899,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,(R Z993 u52 52),(R u37 Z1913 37),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨Z440,Z3998,Z440,Z440⟩,(R u71 Z1165 71),(R u106 Z2261 106),(R Z3184 u64 64)⟩,⟨⟨Z665,(R Z4077 u32 32),Z665,Z665⟩,Z1362,Z2446,Z3489⟩,⟨Z868,Z1594,Z2675,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3780,(R u65 Z26 65),(R u65 Z26 65)⟩,Z899,(R u101 (R u65 Z1704 65) 101),(R u56 Z2755 56)⟩,⟨⟨(R u7 Z316 7),Z3925,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1046 u5 5),Z2011,(R u121 Z2942 121)⟩,⟨⟨(R u12 Z500 12),Z4021,(R u12 Z500 12),(R u12 Z500 12)⟩,Z1220,Z2333,Z3317⟩,⟨⟨(R u7 Z723 7),(R Z4117 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1471,(R u57 Z2499 57),Z3564⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3829,(R u65 Z63 65),(R u65 Z63 65)⟩,Z916,(R u36 Z1819 36),Z2796⟩,⟨⟨(R u7 Z340 7),Z3964,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1098,(R u121 (R u106 Z2096 106) 121),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u12 Z562 12),(R Z4042 u107 107),(R u12 Z562 12),(R u12 Z562 12)⟩,(R u121 Z1270 121),Z2369,Z3372⟩,⟨⟨(R u12 Z765 12),(R (R Z4144 u60 60) u107 107),(R u12 Z765 12),(R u12 Z765 12)⟩,Z1517,(R Z2564 u52 52),Z3610⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3877,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z952,(R u101 Z1892 101),Z2832⟩,⟨⟨(R u1 Z398 1),Z3983,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1128 u94 94),Z2188,(R u121 Z3142 121)⟩,⟨⟨Z631,(R Z4062 u60 60),Z631,Z631⟩,Z1314,Z2406,Z3436⟩,⟨⟨(R u1 Z827 1),(R Z4166 u60 60),(R u1 Z827 1),(R u1 Z827 1)⟩,Z1580,(R Z2615 u52 52),Z3663⟩⟩,⟨⟨⟨Z267,Z3903,Z267,Z267⟩,Z997,(R u101 Z1935 101),(R u57 Z2916 57)⟩,⟨⟨(R u12 Z451 12),(R Z4002 u32 32),(R u12 Z451 12),(R u12 Z451 12)⟩,(R u71 Z1172 71),(R u37 Z2281 37),(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨⟨Z679,Z4084,Z679,Z679⟩,Z1366,(R Z2458 u64 64),Z3508⟩,⟨Z875,Z1604,(R (R Z2696 u100 100) u120 120),Z3752⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3786,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z904,(R u36 Z1728 36),(R u56 Z2764 56)⟩,⟨⟨(R u71 Z321 71),Z3929,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1053,(R u56 (R u36 Z2028 36) 56),(R u57 Z2951 57)⟩,⟨⟨Z531,Z4027,Z531,Z531⟩,Z1235,Z2345,Z3322⟩,⟨⟨(R u71 Z736 71),Z4121,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1493,(R u121 Z2519 121),Z3570⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3833,(R u65 Z68 65),(R u65 Z68 65)⟩,Z922,(R (R u36 Z1839 36) u52 52),(R Z2800 u120 120)⟩,⟨⟨(R u7 Z344 7),Z3969,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1108,(R u106 Z2147 106),(R u57 Z3110 57)⟩,⟨⟨(R u12 Z569 12),(R Z4047 u60 60),(R u12 Z569 12),(R u12 Z569 12)⟩,(R u121 Z1277 121),(R u106 Z2374 106),Z3384⟩,⟨⟨(R Z782 u32 32),Z4148,(R Z782 u32 32),(R Z782 u32 32)⟩,(R Z1524 u32 32),Z2568,Z3632⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z3881,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,Z964,(R u101 Z1899 101),(R Z2855 u120 120)⟩,⟨⟨(R u65 Z418 65),Z3988,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1139 7),Z2193,(R u121 Z3150 121)⟩,⟨⟨Z644,(R Z4066 u32 32),Z644,Z644⟩,(R (R Z1338 u92 92) u122 122),Z2424,Z3449⟩,⟨(R u65 Z845 65),Z1584,Z2624,Z3670⟩⟩,⟨⟨⟨Z284,Z3907,Z284,Z284⟩,Z1012,(R u101 Z1939 101),(R u57 Z2920 57)⟩,⟨⟨Z472,Z4007,Z472,Z472⟩,Z1182,(R u37 Z2291 37),Z3231⟩,⟨⟨(R Z699 u94 94),Z4090,(R Z699 u94 94),(R Z699 u94 94)⟩,(R (R Z1391 u92 92) u123 123),Z2462,Z3514⟩,⟨Z879,(R (R (R Z1655 u92 92) u94 94) u128 128),(R u37 Z2710 37),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3792,(R u1 Z40 1),(R u1 Z40 1)⟩,Z908,Z1757,(R u56 Z2768 56)⟩,⟨⟨(R u71 Z330 71),Z3935,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1060,Z2052,(R u57 Z3011 57)⟩,⟨⟨(R u12 Z549 12),Z4032,(R u12 Z549 12),(R u12 Z549 12)⟩,(R u57 Z1245 57),(R u106 Z2356 106),Z3328⟩,⟨⟨(R u71 Z745 71),(R Z4127 u60 60),(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1497 u94 94),(R u121 Z2532 121),Z3577⟩⟩,⟨⟨⟨Z87,Z3854,Z87,Z87⟩,Z935,(R (R u36 Z1844 36) u52 52),(R Z2805 u120 120)⟩,⟨⟨(R u71 Z364 71),Z3974,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1115,(R u106 Z2156 106),(R u57 Z3117 57)⟩,⟨⟨Z599,Z4051,Z599,Z599⟩,Z1288,Z2383,Z3390⟩,⟨⟨Z800,Z4153,Z800,Z800⟩,Z1566,Z2583,Z3651⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z3885,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,Z973,(R u37 Z1907 37),(R u56 Z2875 56)⟩,⟨⟨(R u65 Z428 65),Z3993,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u7 Z1149 7),(R u36 Z2228 36),(R Z3180 u64 64)⟩,⟨⟨Z652,(R Z4072 u32 32),Z652,Z652⟩,Z1346,Z2436,Z3458⟩,⟨Z859,Z1589,(R Z2642 u123 123),Z3718⟩⟩,⟨⟨⟨Z289,Z3912,Z289,Z289⟩,(R Z1020 u92 92),(R u37 (R u7 Z1962 7) 37),(R u57 Z2925 57)⟩,⟨⟨(R u106 Z484 106),Z4012,(R u106 Z484 106),(R u106 Z484 106)⟩,(R u56 Z1195 56),(R u101 Z2310 101),(R Z3235 u64 64)⟩,⟨⟨(R Z704 u94 94),Z4094,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u12 Z1397 12),(R Z2484 u128 128),Z3525⟩,⟨Z883,Z1659,(R u101 Z2732 101),Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3775,(R u65 Z22 65),(R u65 Z22 65)⟩,Z894,(R u101 (R u65 Z1692 65) 101),Z2748⟩,⟨⟨(R u7 Z306 7),Z3920,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1028,(R u101 (R u71 Z1997 71) 101),(R u121 Z2939 121)⟩,⟨⟨(R u12 Z496 12),Z4018,(R u12 Z496 12),(R u12 Z496 12)⟩,Z1210,Z2325,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u7 Z716 7),Z4101,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1468,(R u57 Z2490 57),Z3545⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3826,(R u1 Z45 1),(R u1 Z45 1)⟩,Z913,Z1791,Z2784⟩,⟨⟨(R u7 Z335 7),Z3961,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1075 u69 69),(R u57 Z2080 57),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R u12 Z558 12),Z4037,(R u12 Z558 12),(R u12 Z558 12)⟩,(R u57 Z1254 57),(R u106 Z2366 106),Z3337⟩,⟨⟨Z758,(R Z4140 u107 107),Z758,Z758⟩,Z1508,Z2561,Z3595⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3874,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z947,(R u101 Z1889 101),(R u56 Z2813 56)⟩,⟨⟨(R u1 Z389 1),Z3980,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1125,(R (R u106 Z2167 106) u122 122),(R u121 Z3136 121)⟩,⟨⟨Z626,Z4058,Z626,Z626⟩,Z1311,Z2394,Z3432⟩,⟨⟨(R u1 Z814 1),Z4160,(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z1574 u32 32),(R Z2592 u122 122),Z3658⟩⟩,⟨⟨⟨Z247,Z3900,Z247,Z247⟩,(R Z994 u52 52),(R u101 Z1932 101),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨(R u12 Z441 12),Z3999,(R u12 Z441 12),(R u12 Z441 12)⟩,(R u71 Z1167 71),(R (R (R Z2274 u76 76) u100 100) u107 107),Z3192⟩,⟨⟨Z668,(R Z4078 u32 32),Z668,Z668⟩,Z1363,Z2450,Z3500⟩,⟨Z869,Z1595,Z2677,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3782,(R u65 Z31 65),(R u65 Z31 65)⟩,Z901,Z1712,(R u56 Z2757 56)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3926,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1049 u5 5),(R u36 Z2022 36),(R u121 Z2943 121)⟩,⟨⟨(R u12 Z503 12),Z4023,(R u12 Z503 12),(R u12 Z503 12)⟩,Z1222,Z2339,Z3318⟩,⟨⟨(R u7 Z725 7),Z4118,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1472,(R u57 Z2503 57),Z3566⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R u65 Z64 65),(R u65 Z64 65)⟩,Z917,(R u36 Z1822 36),Z2797⟩,⟨⟨(R u7 Z341 7),(R Z3965 u32 32),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1102,(R u121 (R u106 Z2100 106) 121),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨(R u12 Z563 12),Z4043,(R u12 Z563 12),(R u12 Z563 12)⟩,(R u121 Z1271 121),Z2370,Z3375⟩,⟨⟨(R u12 Z769 12),(R Z4145 u107 107),(R u12 Z769 12),(R u12 Z769 12)⟩,Z1518,(R Z2565 u52 52),Z3612⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3878,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z954,(R u101 Z1895 101),Z2843⟩,⟨⟨(R u1 Z402 1),(R Z3984 u32 32),(R u1 Z402 1),(R u1 Z402 1)⟩,Z1129,Z2189,(R u121 Z3143 121)⟩,⟨⟨Z632,Z4063,Z632,Z632⟩,Z1322,Z2408,Z3437⟩,⟨⟨Z833,Z4167,Z833,Z833⟩,Z1581,(R Z2616 u52 52),Z3665⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3904,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1000,(R u101 Z1936 101),(R u57 Z2917 57)⟩,⟨⟨(R u12 Z452 12),Z4003,(R u12 Z452 12),(R u12 Z452 12)⟩,(R u71 Z1174 71),(R u37 Z2285 37),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z680,(R Z4087 u107 107),Z680,Z680⟩,Z1367,(R Z2459 u64 64),Z3509⟩,⟨Z876,Z1605,(R (R Z2698 u100 100) u120 120),Z3754⟩⟩⟩,⟨⟨⟨⟨Z35,Z3787,Z35,Z35⟩,Z905,(R Z1737 u42 42),(R u56 Z2765 56)⟩,⟨⟨(R u71 Z322 71),Z3930,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1054,(R u36 Z2029 36),(R u57 Z2953 57)⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4028,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,(R u57 Z1239 57),Z2349,Z3324⟩,⟨⟨(R u71 Z739 71),Z4122,(R u71 Z739 71),(R u71 Z739 71)⟩,(R Z1494 u94 94),(R u121 Z2523 121),Z3572⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3835,(R u65 Z69 65),(R u65 Z69 65)⟩,Z924,(R (R u36 Z1841 36) u52 52),(R Z2801 u120 120)⟩,⟨⟨Z360,Z3970,Z360,Z360⟩,Z1109,(R u106 Z2148 106),(R u57 Z3111 57)⟩,⟨⟨(R u12 Z570 12),Z4048,(R u12 Z570 12),(R u12 Z570 12)⟩,(R u121 Z1279 121),Z2375,Z3385⟩,⟨⟨Z787,(R Z4150 u60 60),Z787,Z787⟩,Z1553,Z2571,Z3635⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3882,(R u12 Z158 12),(R u12 Z158 12)⟩,Z966,(R u101 Z1901 101),(R Z2856 u120 120)⟩,⟨⟨(R u65 Z421 65),Z3989,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u7 Z1145 7),Z2194,Z3155⟩,⟨⟨(R Z646 u69 69),(R Z4068 u32 32),(R Z646 u69 69),(R Z646 u69 69)⟩,(R (R Z1339 u94 94) u122 122),(R Z2430 u107 107),Z3451⟩,⟨(R u65 Z847 65),Z1585,Z2627,Z3701⟩⟩,⟨⟨⟨Z285,Z3908,Z285,Z285⟩,(R Z1017 u92 92),(R u101 Z1940 101),(R u57 Z2922 57)⟩,⟨⟨(R u106 Z473 106),(R Z4009 u107 107),(R u106 Z473 106),(R u106 Z473 106)⟩,(R u56 Z1186 56),(R u37 Z2294 37),(R Z3232 u64 64)⟩,⟨⟨(R Z701 u94 94),Z4091,(R Z701 u94 94),(R Z701 u94 94)⟩,(R (R Z1392 u92 92) u123 123),Z2466,Z3515⟩,⟨Z880,(R (R Z1656 u94 94) u128 128),(R u37 Z2716 37),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3805,(R u1 Z41 1),(R u1 Z41 1)⟩,Z909,(R u106 Z1758 106),(R u56 Z2769 56)⟩,⟨⟨(R u71 Z331 71),Z3936,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1067,(R (R Z2058 u100 100) u120 120),(R u57 Z3012 57)⟩,⟨⟨(R u12 Z551 12),Z4033,(R u12 Z551 12),(R u12 Z551 12)⟩,(R u57 Z1248 57),Z2358,Z3329⟩,⟨⟨(R u71 Z746 71),Z4128,(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z1498 u94 94),Z2537,Z3578⟩⟩,⟨⟨⟨Z88,Z3861,Z88,Z88⟩,Z938,(R u37 Z1873 37),Z2806⟩,⟨⟨(R u71 Z365 71),Z3975,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1118,(R u106 Z2158 106),(R u57 Z3118 57)⟩,⟨⟨Z602,Z4052,Z602,Z602⟩,Z1299,Z2385,Z3397⟩,⟨⟨Z804,(R Z4155 u60 60),Z804,Z804⟩,Z1568,Z2586,Z3652⟩⟩,⟨⟨⟨Z179,Z3886,Z179,Z179⟩,Z975,(R u37 Z1910 37),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨(R u65 Z430 65),Z3994,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u71 Z1158 71),(R u12 Z2230 12),(R Z3181 u64 64)⟩,⟨⟨Z653,(R Z4073 u32 32),Z653,Z653⟩,Z1347,Z2437,Z3463⟩,⟨Z864,Z1590,(R Z2644 u123 123),Z3719⟩⟩,⟨⟨⟨Z290,Z3913,Z290,Z290⟩,(R Z1021 u92 92),(R u37 (R u7 Z1971 7) 37),(R u57 Z2926 57)⟩,⟨⟨(R u106 Z485 106),(R Z4014 u60 60),(R u106 Z485 106),(R u106 Z485 106)⟩,(R u56 Z1198 56),(R u101 Z2311 101),(R Z3236 u64 64)⟩,⟨⟨Z705,(R Z4097 u60 60),Z705,Z705⟩,(R u12 Z1402 12),(R Z2485 u128 128),Z3528⟩,⟨Z884,(R u37 (R u1 Z1666 1) 37),(R u101 Z2736 101),Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
