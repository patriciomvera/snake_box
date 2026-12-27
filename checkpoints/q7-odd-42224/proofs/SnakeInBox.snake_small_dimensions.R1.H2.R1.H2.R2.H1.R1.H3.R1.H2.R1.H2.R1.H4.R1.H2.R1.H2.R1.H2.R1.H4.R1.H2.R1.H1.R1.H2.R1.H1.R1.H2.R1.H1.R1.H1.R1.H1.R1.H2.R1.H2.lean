import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2313460 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1597596) (lf 57349) (lf 57349)) (lf 828759099600830600) (lf 1695823) (lf 13503516619794991923246)) (node (node (lf 1187975) (lf 15301640259) (lf 1187975) (lf 1187975)) (lf 16174817457) (lf 9076798001593970114710) (lf 68727732019293)) (node (lf 13745439023113) (lf 35738356211759) (lf 53332690001951) (lf 3244303)) (node (lf 106113677910173) (lf 97926681079912863791333380) (lf 15906676933) (lf 3309933))) (node (node (node (lf 873787397950718084) (lf 109962706092076) (lf 873787397950718084) (lf 873787397950718084)) (lf 59926672416805) (lf 132505178579089) (lf 132507057660081)) (node (node (lf 2951695242168969035784) (lf 126457259802696) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 30790016876566) (lf 6376104027) (lf 2089087)) (node (lf 972878685320454280) (lf 140200686117023) (lf 8265145767599913156766) (lf 3277089)) (node (lf 8265006124671624741008) (lf 98531217785703672605851654) (lf 1892553) (lf 12214919222))) (node (node (node (lf 188423) (lf 13893025846) (lf 188423) (lf 188423)) (lf 3154468903) (lf 14698586323) (lf 2056419)) (node (node (lf 10403111059) (lf 16912449615) (lf 10403111059) (lf 10403111059)) (lf 466999) (lf 9224371956933029675162) (lf 141304359002337)) (node (lf 1302559) (lf 292766964886405152) (lf 123709890961569) (lf 3195205)) (node (lf 6778298403) (lf 14564270217) (lf 16040943787) (lf 15033491552))) (node (node (node (lf 10268844169) (lf 123158187999296) (lf 10268844169) (lf 10268844169)) (lf 35737416622125) (lf 1098997070630109380) (lf 2056315)) (node (node (lf 84022336846697872777953286) (lf 139652339056726) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 67074370387994) (lf 139103053766813) (lf 3195139)) (node (lf 12819095707) (lf 565315) (lf 7181459491) (lf 3195219)) (node (lf 10846928735012479320070) (lf 5436448837) (lf 139104127639781) (lf 13087473688)))) (node (node (node (node (lf 286739) (lf 14228357204) (lf 286739) (lf 286739)) (lf 10994736874783114616866) (lf 909391) (lf 140203907735727)) (node (node (lf 1433735) (lf 1966147) (lf 1433735) (lf 1433735)) (lf 12282388627) (lf 123709622509769) (lf 68727664771132)) (node (lf 252215324504653832) (lf 69823350956063) (lf 105784551419033653416149022) (lf 3178773)) (node (lf 123708011454623) (lf 125908377215173) (lf 60480052543558) (lf 3309935))) (node (node (node (lf 2483134469) (lf 117659287601196) (lf 2483134469) (lf 2483134469)) (lf 3984766962290204688396) (lf 132506252353681) (lf 1007699)) (node (node (lf 10805715081) (lf 14227767375) (lf 10805715081) (lf 10805715081)) (lf 100617327796375) (lf 6376087635) (lf 69827176546366)) (node (lf 120407194837147) (lf 1144019871287591070) (lf 53332690051153) (lf 3227943)) (node (lf 6644080675) (lf 8486430125394151096454) (lf 1974473) (lf 1105987))) (node (node (node (lf 1237127) (lf 125356540198966) (lf 1237127) (lf 1237127)) (lf 7449468967) (lf 1744981) (lf 1859763)) (node (node (lf 46730922074131) (lf 117661971955796) (lf 46730922074131) (lf 46730922074131)) (lf 532537) (lf 68725718605909) (lf 141304358772929)) (node (lf 6375612447) (lf 141300197744817) (lf 9445746397716005191888) (lf 3227975)) (node (lf 6778298373) (lf 12175328519692063703106) (lf 68726792478821) (lf 15436144742))) (node (node (node (lf 1207006482650996740) (lf 138551351017536) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 106114751783085) (lf 52232641470487) (lf 1024123)) (node (node (lf 100615985504407) (lf 138553498501216) (lf 100615985504407) (lf 100615985504407)) (lf 499757) (lf 139103322218701) (lf 3260675)) (node (lf 14966841503) (lf 1614019) (lf 15772475619) (lf 3178845)) (node (lf 15503581351) (lf 7315497029) (lf 132507057823917) (lf 116558433779736)))) (node (node (node (node (lf 1204357) (lf 15436316774) (lf 1204357) (lf 1204357)) (lf 128654404575394) (lf 1958095) (lf 8855513644349823500462)) (node (node (lf 2214731789) (lf 17046683715) (lf 2214731789) (lf 2214731789)) (lf 4026990612) (lf 123709622493337) (lf 141304224768221)) (node (lf 119307817394327) (lf 8523341871) (lf 140202833862875) (lf 3227927)) (node (lf 106113677893777) (lf 125907840311429) (lf 495452590436827174) (lf 3219847))) (node (node (node (lf 9463472261) (lf 16107536428) (lf 9463472261) (lf 9463472261)) (lf 1062946280693907596) (lf 1728595) (lf 2056437)) (node (node (lf 7674638256168252833928) (lf 15033172047) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 9076653869361651925158) (lf 14832853203) (lf 140204310388927)) (node (lf 88521223397517) (lf 35738356260897) (lf 53332622934096) (lf 3326251)) (node (lf 11476967587) (lf 40136939708425) (lf 7315742819) (lf 1695751))) (node (node (node (lf 40133852209157) (lf 139650191573046) (lf 40133852209157) (lf 40133852209157)) (lf 16040468655) (lf 50583239802948) (lf 16980549845)) (node (node (lf 5704425477) (lf 16107864148) (lf 5704425477) (lf 5704425477)) (lf 106115288719513) (lf 68725718556749) (lf 141303419248833)) (node (lf 4228112407) (lf 141300197630113) (lf 9445746397715736690848) (lf 3195211)) (node (lf 11611185285) (lf 1925325) (lf 68726792429613) (lf 16912539772))) (node (node (node (lf 95118293049477) (lf 1695811) (lf 95118293049477) (lf 95118293049477)) (lf 132504104607919) (lf 51682885648406) (lf 1007723)) (node (node (lf 118209782145171) (lf 138553766936676) (lf 118209782145171) (lf 118209782145171)) (lf 8389140541) (lf 121510330736797) (lf 3350935)) (node (lf 53330676293663) (lf 1613893) (lf 59930162520101) (lf 3342685)) (node (lf 1368229) (lf 15906513101) (lf 139104127590605) (lf 126454038577176)))) (node (node (node (node (lf 1335431) (lf 100067101294636) (lf 1335431) (lf 1335431)) (lf 59926672416811) (lf 53331750363153) (lf 16175194321)) (node (node (lf 5435957257) (lf 116561655005256) (lf 5435957257) (lf 5435957257)) (lf 1499191) (lf 977398781112287384) (lf 1153060609606975708)) (node (lf 972865490711134344) (lf 106115691372719) (lf 140202833862815) (lf 3244315)) (node (lf 123705863905425) (lf 8412670172895966150788) (lf 16175128805) (lf 1278087))) (node (node (node (lf 13221798021) (lf 12214362166) (lf 13221798021) (lf 13221798021)) (lf 3288719403) (lf 6107619411) (lf 2056439)) (node (node (lf 5570207763) (lf 15435874383) (lf 5570207763) (lf 5570207763)) (lf 9076653868811560468630) (lf 16846151899) (lf 9445881521099197104318)) (node (lf 990879889489084556) (lf 292768064666533936) (lf 123710025212121) (lf 3309873)) (node (lf 8338730055520019054755) (lf 43985364615176) (lf 7449960491) (lf 14228185172))) (node (node (node (lf 84122371432581) (lf 12885549120) (lf 84122371432581) (lf 84122371432581)) (lf 12819226791) (lf 121510599237843) (lf 17114783927)) (node (node (lf 30238650343447) (lf 125358687682646) (lf 30238650343447) (lf 30238650343447)) (lf 34088887336986) (lf 123709890978005) (lf 1157564758318907584)) (node (lf 10805829783) (lf 1153027620231053472) (lf 7181475939) (lf 3342667)) (node (lf 1368103) (lf 1925315) (lf 13429788191944845393964) (lf 94568200896536))) (node (node (node (lf 918828892453707908) (lf 14362001475) (lf 918828892453707908) (lf 918828892453707908)) (lf 106114751766673) (lf 8191327264458147414166) (lf 16980599003)) (node (node (lf 7896026205551489900678) (lf 139653412798566) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 4362592311) (lf 53332690034775) (lf 3326217)) (node (lf 53330676293649) (lf 55530236715013) (lf 59380406698020) (lf 3318163)) (node (lf 1450149) (lf 13758931085) (lf 9298226494919463764140) (lf 11544002604))))) (node (node (node (node (node (lf 155653) (lf 13423050824) (lf 155653) (lf 155653)) (lf 1400875) (lf 663631) (lf 13503584176538449985582)) (node (node (lf 1302673) (lf 15302418532) (lf 1302673) (lf 1302673)) (lf 16174686353) (lf 123709622509781) (lf 68726792364093)) (node (lf 18143619768329) (lf 35738356211743) (lf 69825498701855) (lf 3260687)) (node (lf 123705863954589) (lf 97926681115943859833552900) (lf 9003074083391570215076) (lf 3211631))) (node (node (node (lf 1089541) (lf 11543371820) (lf 1089541) (lf 1089541)) (lf 59927477755949) (lf 132506252353737) (lf 16174948529)) (node (node (lf 9731940489) (lf 16107765832) (lf 9731940489) (lf 9731940489)) (lf 279253966913847318) (lf 6241869907) (lf 69827243663423)) (node (lf 1269787) (lf 140200551833775) (lf 9371954918371161129118) (lf 3178789)) (node (lf 1335331) (lf 98531217821735768159698950) (lf 16175112393) (lf 12885426183))) (node (node (node (lf 319495) (lf 116560447045686) (lf 319495) (lf 319495)) (lf 4228243499) (lf 14295916691) (lf 2056403)) (node (node (lf 14161240211) (lf 16913129596) (lf 14161240211) (lf 14161240211)) (lf 4362543159) (lf 1810525) (lf 141304359002305)) (node (lf 2214846491) (lf 106115691389105) (lf 141302345474257) (lf 3227973)) (node (lf 3020201989) (lf 7969930299079227113608) (lf 15772442795) (lf 15301640199))) (node (node (node (lf 110511187435657) (lf 125357211287616) (lf 110511187435657) (lf 110511187435657)) (lf 35737416605713) (lf 1098999269653364932) (lf 8523849851)) (node (node (lf 84023517438318590189256710) (lf 125359358771296) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 532541) (lf 123709890928845) (lf 3219847)) (node (lf 14966579355) (lf 581699) (lf 106993846205060452603936802) (lf 3227987)) (node (lf 10847144907794593103878) (lf 6241787981) (lf 139104127639725) (lf 109961363914776)))) (node (node (node (node (lf 548899) (lf 14362574934) (lf 548899) (lf 548899)) (lf 96218878664867) (lf 1712335) (lf 140203773485287)) (node (node (lf 1433759) (lf 1966275) (lf 1433759) (lf 1433759)) (lf 3825508373) (lf 123709622509721) (lf 563017030879117372)) (node (lf 252219172996694024) (lf 4228309039) (lf 105785658228184424664121374) (lf 3195157)) (node (lf 88521223381137) (lf 117111478853765) (lf 60480052543526) (lf 3342703))) (node (node (node (lf 2483200005) (lf 123156845821996) (lf 2483200005) (lf 2483200005)) (lf 792728653582860428) (lf 8265082710607389065360) (lf 811091)) (node (node (lf 14026940553) (lf 14228774996) (lf 14026940553) (lf 14026940553)) (lf 105015642742935) (lf 8255168603) (lf 69827176415294)) (node (lf 120407060603027) (lf 1144019320927797406) (lf 53332690051105) (lf 3309863)) (node (lf 2886000675) (lf 8486466157489704943750) (lf 131956832239816) (lf 1597575))) (node (node (node (lf 1368199) (lf 126456051843126) (lf 1368199) (lf 1368199)) (lf 7449600047) (lf 51132995624981) (lf 1728691)) (node (node (lf 5704425491) (lf 123159530176596) (lf 5704425491) (lf 5704425491)) (lf 466969) (lf 53332555767885) (lf 141304224686305)) (node (lf 2080595991) (lf 141300197744801) (lf 8302034753247350751392) (lf 3260743)) (node (lf 10773348923200854310916) (lf 1695949) (lf 59930565189677) (lf 1966087))) (node (node (node (lf 95117487743109) (lf 139650862661696) (lf 95117487743109) (lf 95117487743109)) (lf 132503030849709) (lf 47834326425623) (lf 8523833451)) (node (node (lf 118208171548823) (lf 139653010145376) (lf 118208171548823) (lf 118208171548823)) (lf 1024061) (lf 123709890863261) (lf 3285391)) (node (lf 1318945) (lf 1630403) (lf 8634112179769926238370) (lf 3195229)) (node (lf 15503646887) (lf 7315628109) (lf 139104396091597) (lf 117657945423896)))) (node (node (node (node (lf 1335429) (lf 1966236) (lf 1335429) (lf 1335429)) (lf 128654538793122) (lf 1712209) (lf 16175194349)) (node (node (lf 5435957261) (lf 17047249022) (lf 5435957261) (lf 5435957261)) (lf 3758391316) (lf 119311307448473) (lf 141304224719085)) (node (lf 119307280507017) (lf 8523341855) (lf 123710025195679) (lf 3277079)) (node (lf 123705863938193) (lf 125908377182341) (lf 16040911047) (lf 10200743943))) (node (node (node (lf 13221568645) (lf 138550008840236) (lf 13221568645) (lf 13221568645)) (lf 1062944631225090188) (lf 5839167571) (lf 2007267)) (node (node (lf 1204243) (lf 15034081376) (lf 1204243) (lf 1204243)) (lf 9076653869361651925142) (lf 16846135515) (lf 9445881521099734106334)) (node (lf 121506572230797) (lf 35738356162593) (lf 53332622934048) (lf 3178801)) (node (lf 12013838499) (lf 43985364631620) (lf 7315742763) (lf 1105999))) (node (node (node (lf 40133852274697) (lf 12885450816) (lf 40133852274697) (lf 40133852274697)) (lf 11745452199) (lf 50583239802900) (lf 16443547861)) (node (node (lf 10182981044251920580612) (lf 138552693194836) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 12416639129) (lf 12839366271999406669900) (lf 1157564759124345056)) (node (lf 6375596055) (lf 869299194036617376) (lf 9445746396616225063072) (lf 3244363)) (node (lf 15369347237) (lf 1794255) (lf 59930162339885) (lf 17046683655))) (node (node (node (lf 112711552966797) (lf 1597519) (lf 112711552966797) (lf 112711552966797)) (lf 12953460909) (lf 47834259308566) (lf 1007707)) (node (node (lf 118209782210711) (lf 139653278580836) (lf 118209782210711) (lf 118209782210711)) (lf 68723839311917) (lf 139103053717661) (lf 3178761)) (node (lf 35736342700049) (lf 46734412161093) (lf 55531981545509) (lf 3211615)) (node (lf 1450151) (lf 14027432077) (lf 139104127590573) (lf 16107372568)))) (node (node (node (node (lf 1335443) (lf 105564659515436) (lf 1335443) (lf 1335443)) (lf 59926403964965) (lf 12396644407632502292496) (lf 16175194289)) (node (node (lf 3288604689) (lf 117661166649416) (lf 3288604689) (lf 3288604689)) (lf 34638307581975) (lf 1008925627905540248) (lf 1153060609606910172)) (node (lf 972878685320454294) (lf 106115691372703) (lf 140202699612375) (lf 3326235)) (node (lf 123708011454617) (lf 1630279) (lf 1892581) (lf 11543085063))) (node (node (node (lf 882795696314450053) (lf 13087719478) (lf 882795696314450053) (lf 882795696314450053)) (lf 3288719399) (lf 5839151123) (lf 2023651)) (node (node (lf 1812127763) (lf 15436734566) (lf 1812127763) (lf 1812127763)) (lf 1515577) (lf 14967070875) (lf 9445881518900173848766)) (node (lf 120957017759898) (lf 292768064666533920) (lf 123710025212113) (lf 3326257)) (node (lf 1351717) (lf 14564270279) (lf 7181459499) (lf 14362001415))) (node (node (node (lf 9731907717) (lf 13893107776) (lf 9731907717) (lf 9731907717)) (lf 16040583343) (lf 9003002018649834406084) (lf 16577781975)) (node (node (lf 47832447000599) (lf 126458199326806) (lf 47832447000599) (lf 47832447000599)) (lf 67074370535466) (lf 139103322218715) (lf 1157563658807279808)) (node (lf 12819112095) (lf 9445602264933327044768) (lf 6778806307) (lf 3178833)) (node (lf 30239724199971) (lf 1925339) (lf 132507057873125) (lf 100065759117336))) (node (node (node (lf 253969) (lf 14362894422) (lf 253969) (lf 253969)) (lf 132504104607917) (lf 9076798002144061571222) (lf 17114816747)) (node (node (lf 7896026205551422750854) (lf 16913399932) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 4362592303) (lf 69825498701915) (lf 3195149)) (node (lf 10625612834976808763408) (lf 55531042086981) (lf 55531914428452) (lf 3342687)) (node (lf 1515685) (lf 15906611405) (lf 1957999) (lf 12215091254))))) (node (node (node (node (node (lf 548869) (lf 1278031) (lf 548869) (lf 548869)) (lf 3020251171) (lf 647239) (lf 140203907735787)) (node (node (lf 1433745) (lf 15435874371) (lf 1433745) (lf 1433745)) (lf 132504104607889) (lf 119311441764553) (lf 68727664902236)) (node (lf 18143619751945) (lf 69823350956087) (lf 69825364451415) (lf 3293455)) (node (lf 106113677910169) (lf 117111747322053) (lf 1892455) (lf 3244399))) (node (node (node (lf 1409359877) (lf 13892943916) (lf 1409359877) (lf 1409359877)) (lf 33538124849165) (lf 123709085524113) (lf 9445818464107209818288)) (node (node (lf 10805715085) (lf 138551887888456) (lf 10805715085) (lf 10805715085)) (lf 105015777091735) (lf 8255152219) (lf 69826438225983)) (node (lf 1270064574955216914) (lf 140200551833759) (lf 9371950412022486253726) (lf 3260709)) (node (lf 2617548835) (lf 127008023060679) (lf 1974501) (lf 12886007872))) (node (node (node (lf 581639) (lf 117659958689846) (lf 581639) (lf 581639)) (lf 7449468971) (lf 14698602707) (lf 2056371)) (node (node (lf 945853788618670227) (lf 17046683727) (lf 945853788618670227) (lf 945853788618670227)) (lf 3825655833) (lf 53332555817045) (lf 141304358904033)) (node (lf 2214846487) (lf 106115691389089) (lf 123709622460577) (lf 3342661)) (node (lf 6778363941) (lf 876611) (lf 9224444023324234498218) (lf 15301927012))) (node (node (node (lf 13490135177) (lf 126456722931776) (lf 13490135177) (lf 13490135177)) (lf 1369121227842879504) (lf 1098999269854716100) (lf 8389615723)) (node (node (lf 84023517546408279781031942) (lf 126458870415456) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 4362575917) (lf 139103322218709) (lf 3227907)) (node (lf 12819095703) (lf 680003) (lf 15504023779) (lf 3277139)) (node (lf 12282290339) (lf 7315529805) (lf 139104396091621) (lf 10201194520)))) (node (node (node (node (lf 9518817198302440767492) (lf 15033663584) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129204361732267) (lf 1695943) (lf 140203773485231)) (node (node (lf 927837191354318982) (lf 16912449603) (lf 927837191354318982) (lf 927837191354318982)) (lf 4093943829) (lf 119311441666201) (lf 68726725247036)) (node (lf 252219172996677640) (lf 4228309023) (lf 105785658223678075989245982) (lf 3227925)) (node (lf 106113677893785) (lf 125908377247941) (lf 56631426072614) (lf 3252619))) (node (node (node (lf 4630683653) (lf 125355869110316) (lf 4630683653) (lf 4630683653)) (lf 1062946280693907620) (lf 8855378520966094717072) (lf 8188084306)) (node (node (lf 11879587985) (lf 14362001487) (lf 11879587985) (lf 11879587985)) (lf 135802505322647) (lf 6376087579) (lf 69826371108926)) (node (lf 119857371906203) (lf 1581121) (lf 53332689952801) (lf 3326247)) (node (lf 6644129827) (lf 1646665) (lf 1925227) (lf 13422362631))) (node (node (node (lf 1630343) (lf 16107618358) (lf 1630343) (lf 1630343)) (lf 11879702695) (lf 46734814781461) (lf 9224480056518695862450)) (node (node (lf 1677893637) (lf 125358553464916) (lf 1677893637) (lf 1677893637)) (lf 4362543129) (lf 68725987057749) (lf 141304224686273)) (node (lf 4228112411) (lf 141300197695665) (lf 9445746397716005191840) (lf 3342663)) (node (lf 11611185315) (lf 1679555) (lf 68726792478765) (lf 1966215))) (node (node (node (lf 95118293082253) (lf 13422362691) (lf 95118293082253) (lf 95118293082253)) (lf 12953460911) (lf 52232641372183) (lf 8523833435)) (node (node (lf 118209782161559) (lf 126459138850916) (lf 118209782161559) (lf 118209782161559)) (lf 8389107757) (lf 139103322218653) (lf 3293443)) (node (lf 35736342749209) (lf 1728707) (lf 1876069) (lf 3244381)) (node (lf 127005875298467) (lf 14027432133) (lf 139104396091565) (lf 123155503644696)))) (node (node (node (node (lf 1597573) (lf 16912711804) (lf 1597573) (lf 1597573)) (lf 1417261) (lf 53331750395977) (lf 132507192107217)) (node (node (lf 2214731785) (lf 13422420040) (lf 2214731785) (lf 2214731785)) (lf 4026826772) (lf 123709622395033) (lf 9445872513900345131228)) (node (lf 119309428072601) (lf 69823216672815) (lf 140202833862871) (lf 3326231)) (node (lf 123708011454621) (lf 7822338331541218279556) (lf 131407143297191) (lf 10201653272))) (node (node (node (lf 11074117765) (lf 139649520484396) (lf 11074117765) (lf 11074117765)) (lf 1062946280693858444) (lf 6107603027) (lf 2007251)) (node (node (lf 1543675923) (lf 15301640271) (lf 1543675923) (lf 1543675923)) (lf 9076626847213796245654) (lf 14832853147) (lf 9445881521099734106302)) (node (lf 121506840682637) (lf 35738221944865) (lf 53332622835744) (lf 3244337)) (node (lf 11476983971) (lf 40136872591368) (lf 7449960547) (lf 1695879))) (node (node (node (lf 9739988966106397196292) (lf 13087801408) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 12819226795) (lf 46734747664404) (lf 17114783975)) (node (node (lf 1237015) (lf 139652204838996) (lf 1237015) (lf 1237015)) (lf 12953526425) (lf 12839492374438441861196) (lf 1157564759124345024)) (node (lf 6375858207) (lf 1153027620231119024) (lf 1859683) (lf 3260747)) (node (lf 15369281669) (lf 1925327) (lf 68726792233005) (lf 17046757502))) (node (node (node (lf 918820095555379332) (lf 14227767363) (lf 918820095555379332) (lf 918820095555379332)) (lf 11879686289) (lf 51682885550102) (lf 17114833147)) (node (node (lf 6715326495144419672198) (lf 16108011622) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 8389107757) (lf 139103053652125) (lf 3227913)) (node (lf 53328528744465) (lf 55530505183301) (lf 59930162274341) (lf 3244383)) (node (lf 1515687) (lf 14832738501) (lf 139104127393965) (lf 138548666662936)))) (node (node (node (node (lf 1597587) (lf 11543273516) (lf 1597587) (lf 1597587)) (lf 59927477723179) (lf 123709085556937) (lf 132507191877809)) (node (node (lf 5436088337) (lf 123158724870216) (lf 5436088337) (lf 5436088337)) (lf 34088619008038) (lf 1008925627771322520) (lf 1139548161054703836)) (node (lf 972878684850667656) (lf 140200686117047) (lf 140202699612319) (lf 3178785)) (node (lf 123708011454609) (lf 56630687899719) (lf 16175128777) (lf 11543830572))) (node (node (node (lf 1105927) (lf 109963377180726) (lf 1105927) (lf 1105927)) (lf 4228259887) (lf 102157552558725185994768402) (lf 2023635)) (node (node (lf 5570224147) (lf 1966159) (lf 5570224147) (lf 5570224147)) (lf 4362543159) (lf 14698569883) (lf 9408965512754617893054)) (node (lf 120956816408716) (lf 292768064666468384) (lf 123710025179345) (lf 3350935)) (node (lf 3020202019) (lf 14564270277) (lf 15906726059) (lf 14362402902))) (node (node (node (lf 10268778629) (lf 116561118134336) (lf 10268778629) (lf 10268778629)) (lf 8781505959783715651750) (lf 990910679573217476) (lf 16577781943)) (node (node (lf 47832446984211) (lf 16107880534) (lf 47832446984211) (lf 47832446984211)) (lf 67074370535450) (lf 139103053766869) (lf 3162371)) (node (lf 14966595743) (lf 1153027619828400288) (lf 7181492323) (lf 3342673)) (node (lf 56628540137507) (lf 1053962173398220994) (lf 139104396091627) (lf 105563317338136))) (node (node (node (lf 385055) (lf 15033172035) (lf 385055) (lf 385055)) (lf 132503030833297) (lf 9076770979996205891734) (lf 17114816731)) (node (node (lf 1253401) (lf 17047617662) (lf 1253401) (lf 1253401)) (lf 4362592287) (lf 53332690034719) (lf 3162383)) (node (lf 10625756950164884619280) (lf 55531042021381) (lf 486444291670442020) (lf 3309923)) (node (lf 1351817) (lf 14832738445) (lf 69826438324327) (lf 12886179904))))) (node (node (node (node (node (lf 155655) (lf 1695900) (lf 155655) (lf 155655)) (lf 7181017131) (lf 778319) (lf 140203907735783)) (node (node (lf 1302663) (lf 15436636262) (lf 1302663) (lf 1302663)) (lf 12282388643) (lf 119311441764505) (lf 68727664902204)) (node (lf 252219172996694036) (lf 69823350956079) (lf 69825364418591) (lf 3326223)) (node (lf 123705863954585) (lf 125907840344261) (lf 61029808136231) (lf 3285391))) (node (node (node (lf 2483101701) (lf 116559775957036) (lf 2483101701) (lf 2483101701)) (lf 3984766962290204688420) (lf 132505178546321) (lf 1007715)) (node (node (lf 11879456909) (lf 139651399532616) (lf 11879456909) (lf 11879456909)) (lf 105015642841239) (lf 6241869851) (lf 69827176546398)) (node (lf 87421711769747) (lf 864796144030826654) (lf 1843297) (lf 3211559)) (node (lf 2885984291) (lf 7896134315035445444742) (lf 1876169) (lf 1597447))) (node (node (node (lf 1122439) (lf 123157516910646) (lf 1122439) (lf 1122439)) (lf 4228243495) (lf 14430134419) (lf 1859795)) (node (node (lf 1677893651) (lf 17047347326) (lf 1677893651) (lf 1677893651)) (lf 4362543129) (lf 68725987057755) (lf 141304358904001)) (node (lf 4228128799) (lf 141300197744825) (lf 141302345441441) (lf 3211591)) (node (lf 55528357404677) (lf 876635) (lf 1941613) (lf 15435874311))) (node (node (node (lf 7379382255801213173892) (lf 16107700288) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11879702701) (lf 1761367) (lf 8389615707)) (node (node (lf 100615582834835) (lf 16107962464) (lf 100615582834835) (lf 100615582834835)) (lf 8389140541) (lf 123709890928797) (lf 3252619)) (node (lf 14966579351) (lf 811075) (lf 15772459235) (lf 3342675)) (node (lf 12282355879) (lf 6241755205) (lf 132507057823949) (lf 13892780056)))) (node (node (node (node (lf 1106053) (lf 15302099044) (lf 1106053) (lf 1106053)) (lf 129204227498147) (lf 1827023) (lf 9372026984762366017742)) (node (node (lf 1187857) (lf 16913031292) (lf 1187857) (lf 1187857)) (lf 4026990628) (lf 123709622493385) (lf 141304224768237)) (node (lf 88520954929289) (lf 8523341879) (lf 123710025195735) (lf 3211543)) (node (lf 123705863938201) (lf 117111747289221) (lf 60480052314150) (lf 3187075))) (node (node (node (lf 4630814725) (lf 126455380754476) (lf 4630814725) (lf 4630814725)) (lf 8707655931444491223180) (lf 8855446076609906966672) (lf 2023669)) (node (node (lf 14027071633) (lf 14362992726) (lf 14027071633) (lf 14027071633)) (lf 7010591510958326464662) (lf 14967087323) (lf 140204310388959)) (node (lf 119857371898002) (lf 35738356260913) (lf 53332555735073) (lf 3309867)) (node (lf 441375855776923683) (lf 44535120453701) (lf 7449976939) (lf 13422878792))) (node (node (node (lf 1122313) (lf 138550679928886) (lf 1122313) (lf 1122313)) (lf 12819243183) (lf 51132995510293) (lf 16980549861)) (node (node (lf 5704458261) (lf 126458065109076) (lf 5704458261) (lf 5704458261)) (lf 12953526455) (lf 68725987057741) (lf 141304224555201)) (node (lf 6375596059) (lf 141300197695649) (lf 9445746397716005126304) (lf 3162443)) (node (lf 15369281699) (lf 1794253) (lf 68726792429645) (lf 16912449543))) (node (node (node (lf 112711552868493) (lf 13423370312) (lf 112711552868493) (lf 112711552868493)) (lf 16174686383) (lf 51682885648454) (lf 1040507)) (node (node (lf 100615985488019) (lf 16107995236) (lf 100615985488019) (lf 100615985488019)) (lf 4362575917) (lf 139103053717709) (lf 3326211)) (node (lf 53328528793625) (lf 1859779) (lf 59930162520133) (lf 3277149)) (node (lf 127005875364007) (lf 14832771277) (lf 132507057627309) (lf 125354526933016)))) (node (node (node (node (lf 1204359) (lf 17046929534) (lf 1204359) (lf 1204359)) (lf 26941055131685) (lf 53331750395921) (lf 17248952559)) (node (node (lf 3288473609) (lf 13893173320) (lf 3288473609) (lf 3288473609)) (lf 32989107224596) (lf 1008925627905638600) (lf 1153060609606975724)) (node (lf 828750302635278472) (lf 69823216672799) (lf 123710025162911) (lf 3195163)) (node (lf 106113677861009) (lf 8412634141899923931268) (lf 9076870067985174806694) (lf 1277959))) (node (node (node (lf 13221601413) (lf 105565330604086) (lf 13221601413) (lf 13221601413)) (lf 1433647) (lf 5704933395) (lf 2007219)) (node (node (lf 1812111379) (lf 15302516836) (lf 1812111379) (lf 1812111379)) (lf 9076653869361651826838) (lf 14967070931) (lf 9445881521099733975230)) (node (lf 87971467575436) (lf 35737953509409) (lf 53332488618016) (lf 3260721)) (node (lf 15235113123) (lf 43985364631560) (lf 8255299691) (lf 14227767303))) (node (node (node (lf 9740205138888510980100) (lf 109964048269376) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 16040452267) (lf 50583239688212) (lf 17114783959)) (node (node (lf 30238247673875) (lf 123159664394326) (lf 30238247673875) (lf 30238247673875)) (lf 4228358187) (lf 12839492372788973043788) (lf 1157564759124213952)) (node (lf 10805829787) (lf 1153027620231119008) (lf 6913040483) (lf 3293515)) (node (lf 1026915284114751620) (lf 1794243) (lf 13429720636300764741676) (lf 10470227992))) (node (node (node (lf 918828891648401540) (lf 14228676692) (lf 918828891648401540) (lf 918828891648401540)) (lf 16174686381) (lf 9076798002144061571270) (lf 16980599019)) (node (node (lf 7895918115861830975622) (lf 138553901154406) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1564735) (lf 1826911) (lf 3293449)) (node (lf 53330676293657) (lf 55531042054213) (lf 59380406698052) (lf 3277151)) (node (lf 1368201) (lf 15906480325) (lf 8855504637150434525356) (lf 139648178307096)))) (node (node (node (node (lf 1597603) (lf 13087637548) (lf 1597603) (lf 1597603)) (lf 33538393350181) (lf 132506252353741) (lf 16175177937)) (node (node (lf 5436219409) (lf 125357748158536) (lf 5436219409) (lf 5436219409)) (lf 34088619008022) (lf 1794139) (lf 1153060609204256988)) (node (lf 7969822190145161576584) (lf 140200686117039) (lf 140202699579551) (lf 3244321)) (node (lf 8265006124671624773776) (lf 98530627489893313900199942) (lf 1974503) (lf 12214255623))) (node (node (node (lf 73735) (lf 12214460470) (lf 73735) (lf 73735)) (lf 7449485359) (lf 14430150867) (lf 2023603)) (node (node (lf 5570256915) (lf 1966287) (lf 5570256915) (lf 5570256915)) (lf 3825655833) (lf 16846119067) (lf 141304359002353)) (node (lf 120957017759884) (lf 292768064398032928) (lf 123709890961617) (lf 3178821)) (node (lf 55528357404707) (lf 14564335817) (lf 16846282987) (lf 15033171975))) (node (node (node (lf 110511187370117) (lf 117660629778496) (lf 110511187370117) (lf 110511187370117)) (lf 1450033) (lf 1098999269854716114) (lf 16577650871)) (node (node (lf 47832447049751) (lf 138552827412566) (lf 47832447049751) (lf 47832447049751)) (lf 67074236170266) (lf 121510733455517) (lf 3187075)) (node (lf 10671579287) (lf 1597507) (lf 6913024035) (lf 3162451)) (node (lf 56628540203047) (lf 1679437) (lf 132507057873069) (lf 10201096216))) (node (node (node (lf 9961593105864873607174) (lf 15033983072) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12953460881) (lf 9076798002144061472918) (lf 2072701)) (node (node (lf 18143619768341) (lf 139654889193596) (lf 18143619768341) (lf 18143619768341)) (lf 8523358271) (lf 69825498701911) (lf 3211535)) (node (lf 88521357631641) (lf 97926090784102505085681668) (lf 59380406452260) (lf 3178861)) (node (lf 1515657) (lf 15906480269) (lf 69826438291503) (lf 1278019))))))
set_option maxRecDepth 524288 in
private def p2313460 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xba4435883500e604fc1a8818d046a1fdc0dd89fb859627de067829284671a7c348868f0cea224c46389870cc223f4366886b05920a3c4fd81bb106a01cc09e8233120b048c10182de8d3f19d444988c70cee18c440b890513ee1a7a4fdc28f038a27e62d288f293ef19d444988c7130e17ac47e49f58cea27ce2d288fc93e3043c10049ef9326229a4f6c1e505611d563b786eb87921bac3aa49eb80e608d20dac253036a084a4f4c15f025d279e07682b493cb010402182a093c7198c4c549e18af2189c3434985930a1a5c1fa898693b313744ec49df85ea0a3a4e6c19704fe27324eec15d13b702b40464709801a034c36e878f0e112766220846293af03a404649d5860a0ce2137c26f0119274e32086b492e719d44b949d18b52200a4e7c28504e202324e6c2d506b51d3e056825101191b7e36f874f0791272e171828e9393155c2bc49c7853e0a7406e81df03ba249a4e2c7910dc1270e1d585a1074d27063318686937f0bac14a49858d361a642ee85eb130926f604b8095067d26ee2d785b50aed26e60b184bb0a4526de2198470936b0ed404c83b29367033c14849b18cde0b6a4d7c8d10d96232a4d6c18d031e21824cdc273133526ae187829e8d371a6c318869e935313cc4c749a7874a12024d2c7510791268e2d0886493431964159499f85d220624cec5a911cd1bc614386f0933707341004999899a115a4cbc2d3023926561618340932716a447e499189e619444c7c43f08bd26360c78118931713fc355498992fe200a4c3c677130b19e41ee49838ca224624c0c423092a154a4bfc5a9102525f618f8321011925ee0f3808c92f30bc43fa497785de0bc441949758cea1a524b9c6070d691d2e3c3874a92e316a43e6496f874a196c23e496d8cc61744343496b8cd21a222cac5950d7925a64ad885692cf079414382b492cb0c7432c86b492c70c6c1a9496185820a4a4aac1e712aa0c644afc63f056d25760f28287055d256e2d4886692b3093c4abc15b0119255618c82ae92a716a4418495184da02324a7c5ed0d2d2536220845e929710cc22a47178e1e1e4438b4947928e2526139827710cd251e40d82811061251632785f30d2d21de43b80209287155c2bd49418f7222ac046493f8886031249ec5a911a124ee249811c9273225444f4937861e1aaa49ac07f07921bfc3c88750923f139c22f491989e61a62487c43f08f922562d288a28e0f057c06080f48de713fc29946f185120082373c4f30d391b8e21f84768c37110c22f405780fe015c37e878f0de511ae3a6842180fe1bc438341418dce229421086071142247c30485fb08d60bac41e82c1051e0bdc41e82c10f5e225c175814105220c84015808d011e225443687ad053e0a7405a81df03ba003437085a50dc6227c37f87470aae01fc2c480df073d11ae210861b123e20f416086e7114a181c45086090bf622543d686b70cae19a4175828f08d6215c17c8687053e0b6c19d81450436243a235c2c105d60a3c148802b11360d6448c866905821ebc44b889510da1eb42ab81c10b12162c31681df087611ac006829f0dc20c3437186ff00fe023c0468181100524ce03680b092630bd4497c1c5051d050617b82eb0cd220f416088950f5a215c1938141121e24b616d868704320ce248fc6e7114a10843048659123e1ada494c235046206c4109492182ee0cea48fc919063a215c44b87af064a0234173866905ee247c16d828f0d0e0ce410181bb038a171c12f8821100601b411746e7884218243d78897125218bc32786b7113e247c373883d063a0c9442b808d05c60a3c0dd8921038a20844018283125701b411a46e7925218bc35b891f0c9e227c210860711420bdc32888990c6a1ebc44b886f07521814373889b12121202373c91f0aae0bdc44b886f08660a7c14e862d01ba077437385c70d36241440146e7912a21b43d685790aee07241bd800d0dca1b9c3a986710ce60f22494c4210c261a5a493c00d00fe1b843c886fe924b0034491c6e70dc924862f685e51042071444f491f85920b0442b831d1079242606a829e88431084452890910421acc32a88a10c5e1a5c2e385e5113e24762ab81c50af1245e1bd8907801a0f24372878d0ea51086359890910421ae417b863d0f5e225c437891710ae0c8418f808d050a19a417682db05ba1a1c34482030246171c2618625120e130421083dc923719a434349178f5a21b444a86b30d720bdc32b889b0cb220f432a88a11212208448b89198b4a227a48bc2f3058617442ab85790aee1a1c34681c7037e199433383e7053e0f2406e8759122b003437886ee921324242f688a50b8e244e33482eb0d0d244633482e70d0d2426359862f0cb220f416082150caa228432b889b0d720bdc44a87ad12120c7c42b8911121e037c14f49098d661954450862f0cb220f416082150d720bdc32b863d0f5e225c484808d02820c8442b8911112a1eb4487491185ce1a5c452490f853a0ce419d81df121b026c485c07f04ca1bf43c78732921320f444d82f7011e09f43128413084210a444e8697114a19a4437889510da1eb414e829f03be077406e80df00fe169437f889f0dc6155c370862d001a10cc2348023113214c41cb84c308c5241e30285c50c761aca1ecc3d90041241627084f507b9240e06f8303053d24063d082c30f49) (q (ReplayFast.packedGroup 6 0xe821cfc045073d106e201841a81cb010407240e38082038a3a7c4110e9d26e620789dc8e0f19444ec439586d20e52033c04700cd10b6205842c8857102c215442f881610ba07bc04901ed03ee02480fa81eb012407a40f9809203e2308c4110c21148e2078522872f0da41cb460f8822183a2b5c36f0ad5149620785248a43103c29043ab86d60eaa1d3c36b074d0ea61b583a88dcb103c4dc45bb80921c1a0d6c1ad0dca16ea562c31d0d8e0d6a402c5570b1516ee2dd82cb05821f5c3fd8465099a203456288128ea714542a645bb8f2e1ffc40284650b761d4c26687fb102e203418e8a310d920d6c06782d10fad2b4621989c581b611c24acc7130e071c0c03f4949801a271438746e5835a29dc4ac894905760b2c54f83530fce1b924a4c95912922b4c3f34949929206b453b8abb0dcb1b94547463b8c7618bc2c1494992b2252456987da92932b544ac8ad1035a0d644f286d112911b86370800c95a30bdc4f28a3115a2033c3ef4ad595ae2794567846510fa22c456a4ad7959e211a533c5c7045926fe030899a92b306b43ac8aa2929322f444485ba841f083c1164905899a1a123acca7705ee04ec091866905d60b72056c0ad12b106b64a481ac8ea70bac56a8a6a835b06b43ee873185962b4a378c6630d091bbe07882b28dcb01b409f41ad835a2b3c4d687fc835b1ff456b82bb05d619a437787a510b2214c42a87a314ee1a2434384d10b8e06b426486e501a2032c225862d1472219432e81eb05621bc40e887528dcb171c17586690dde1e9442a8a77137e06ec3a986f10e6201b4372475380e21b92398c1bb0b8e1e9442d897b0c7618bc31c8a6706e215d42c188628dcb04e4482822e835b19a4175868909a21a1c42c88530f460bdc16e82db094e16cc1e487310ea60344065844b0f1a18b437281ad00191cc617b82eb0cd21e9442d885910a6085416d8687137e080c2e385b30376069c11783c900da1d64544873d10d61cc4354824504111b7600681cb0dba1e3c3914ad788ca216442987a315ab134426482eb05220344065844b15a916562ca82b895ab0bac334862d0d0e0a3c0d485b1120d2b4e0678a309527145421184890a91248e2668a93146d1bbe56988368c3b14642a7861d0d7116ee175866905820a44232844b0b7618b2135c27d04d602322ddca3101960344175828f03520034372878d0e321bbc39e87590cd21324268892307920c342dd812505bd2b4e43382eb0cd20b0442c88530f46119414884c909a20344065844b0c5a1a1c14785711472218c2cc8864884f018c2134ad1858211942648922959f1334232492385d619a414f82db05ba28c414781a70176052c0688751824a003449187188e6f0f2430087510f221e0a390c7370f0e1c82566c4f708ed2b2e32f80f305652b2632286b6896712cc25786b6958f012402587d50cb20ae22dfc5bf0d6e079c32282b094f7012453d4ac585a22b0e368835c958318243124abf81da11e255ec6050d692aee16783529573018408b4ab78b4a204a55ac9e902312a96552829e9567141c2828934956311342284aaf905a2ab62d2883095532aa403f4aab8a620ebc237417b80fe05ec554c6fd0f1e1c72195c08501060caa553c0cf0fed11fe032812088f311e431e847e954b035408d4aa385aa0d4a381c7870e052a8614d84729267171c11a4427884e24ca54fc2c105961f6a1ccc36907312a760b58358953718142ef862495330b041484a978866114254ac16501892a4e3148684889b18ac226857a92f70acc15880e912f52a46076811a896312c42578476951f0c6c18c808c951b1b2429d8519139e18924a8c27f12a116fe32c86b90d6e104432285bf056207ac3084a8b822e0aac1004a8986460c940464a8781da047a542c88b07b917e62d285f88d77018405846b98d7618e435c4a8385aa0d72540c5a910ad29fe2d2886294fb18bc3594a7b808e045a53cc5d10d1929de261846494eb1a24314845094e710cc2394a7180660802537c27f06b929b62d288e294d7198c3444a6981aa13dc23d4a679296115442f84310cbe193227cc43909f211ba532c6630d55298e3c786dd00191d0e3c6874294c308ec14e4a5f858220da52ec0d508e51bd63c686f494b718e431785eb0d292556167895494b311f423f84450a45295e139835480eb0ff403a4a5585f20cea529c2f110d529463ac83c8949f0b8c1484a4d8c7a116a4d4c651090a26a2525c4f308bd292621f848508bd291e26e84c0948b139c247845c948710641db4957856a0acc12c8956948319a4173868888cb0bac4b5445d88ba18d42324a3f81aa041a51ec639056128ee1bb8454947315742af8906946f13342294a358c52114a519c0d901ae249a518c2eb0521282e1bb8a0a945f036c14f4a2d873a1632134c27904d2023237fc6ff00fd28ae165828e9453155c2c44a2785ee0d6a512c1c514470b244e54a2182c604ba50fc5f513d528762d488a6943707ac1584a1983e20ad250bc43308a5285636688fc94270fe42c149f393e623ca508c0f10569283e3a983c8941b167c47e4a0b8aae15da504c0ed08f9281e2958106940b05dc08349e9818227a2501c57b0c561152500c37708ad27fe07682b293fb063409f498784e608d2348c0cf08a908ce33a88170d3e1a4434786751126231c4c3823305c6) (ReplayFast.packedGroup 6 0x1c411a85bd845616f41094bad83b2163a5d5c0b501c12ea61b8857695932b241594ba785e60ce24e9c6550c0e1b144e98596974b09a41aa4acb88f211f452c864b02d22b2a5d0c66b17412e8e219846e974319b449a4b9f84be08025cec62b0b112e6e26e845e97330e2c2304b97873a16225cac67909ba1a625c9c6430d2d2e460c88a6e96e32dc43594b8f81aa13dc4454b8d8c96117a5c5c69f16712e26334884e970f0c0c5c2c17106752e0e0e4829284df0a0c1374b81860a0a7a5bfc749141d2df60d2858a93af138c20f855283df0b4454782b1056607bc4eb4b7b887210ec4834b79850e0a241b44b778a2a1b8a306c60d0d692dd63318b73860a1aaa5b8c5fb0b112dbe13d835896db13fc3534b6b8aee18ac2284b6985b60b742d981250e3629425b3c4c90d1116d62da862c96cb0c3c57a492b899a1a2213cc27912552d8e21b845496c313dc5324b5f828a054c299414385fa050c19d4b5d894229925adc4370c59050e0a182dc96b308fc39b430d81b20c325abc62b0b192d56302867b0d652d4e507855b12492d4613d81ac967f2cfc1a94b4f861e1aa25a6c30f05c1175e2eb878187921e025a5c43508a12d260b98340968f23bc47186c511e51d563aa84d293430c744d04b458806101c2984b4386ca0d842284b4193ca1e7a4d3c65b134d2cfe4958a8e8c3b0d6430e89ce967b05cc376430d861a0a7a59dc8c3003e005400e87e090ab22ac42a49d98cf219dc3f3801513b12ce632785e50d292cde33b867915452b865988ae0966b2a8c2f58866966717b42fa8a84966317942f88a85917e2a12570c8ef116e17ac00f801515c12c8e2f68b22965f20c42f2882c903f207c40d4b2d862e0c5437f4b2b82a2041a4ecc7e70cee19e44ec4b2985c60b72593c4c50a6500fe020803f02152c9636088fd0d9623aa360c6c10d7e239a591c5f311dd0dbe1b6836f0c992c8620184070a692c7e1f48456963b114c1f3845496371b843934b198d9e1b344734b1786ca0d8422a4b1582da0bf419d4b13942a21ac35f8866942b1b0c50a4b118be6193c34e4b0f886a12842294b0d819e293a585c4ff01c92c264a480e4960b12b45824b07828e05243554b0581761d42581c36506ce18b257ec66f0a062bf2580c2ff0d552bfe21a84c508a52bf618986aa95f719dc2f0869c90ab005442a4af986ba0d5c18d82689547216c55149c3802a270a57bc66f05fe262a3d3c841003e005400e87a695eb19bc4c5425184a21842579c91515e313142658a5095cb106420a8ae495df1bb43a483a095db155c2c64aeb86ee280a574c52b08ad2b9e2f6869a95cb13ec281893495c7209441885eb151b00545464ae1803a1df256fc43708a52a8e00f801d002a1e4240fc6990cf21a6c2fa85e310b62a8c00f881e95bb12b40924adb824604ea56cc07f0f12180256bc5b915ab0034397820895471a6434d86770cf217d400a4a8d803a007c3b54a478176049438b80e293b3007c00e87b89387007c00e878690ab007c42a446b89ee1ada07dc40508d60e8a060c15f018203ea4d2c6310c86117a284c66314ca0cec19c868902921284284809b08421dea449c35f0eca249a447c2731545222e23c847b0cb60ea2443c3f908c5220e1fd83f708c521fe02d80b090f713ec27f8a510dd61c1448a855b0c5921de329858290e7048408b848701f521be31b864b08c5215600e879890770da4231472394c624943918a0f0b9e072a40fc01d0f2100863e6802090031f0440f47e18fa220023dcc7950fc11e9e3d087a68f231e943c847998f7221da3c7c7bd0f1d1e363e4878c8f0f1e643c3477d8f8a1df23bcc7d50ef11dae3ce876a8ecf1ebc3b347b58cf227623d5c40d13850f763da83dc8ecb1ecc3b2473d807a1cf21b5c04d06d50d7e3d4835e875710341d543a7881a0e9a1d4c40d07510e8e20283a2874310141d0439f880a0e7a1d1c36307450e861b183a0873f0d8c1cf43dd8f560f7200fc01f07b9005600a83dc803b00741ee40219116008240fc87f0041200644780208fc31f8401047a7907600823c8c85500411e3e43d80208f1b221c0104787900200823bec88300411de644980208ed7207c010476790de00823b2c87300411cf63d3802087af0f5c010436b86d600821afc35f00410db61b68020879b0f34010436986d200821b7c36f00411cee39e873a8e5b1cf4396471b8e7a1c6a38ac73d0e291be639e86f887931de41e4407f8ef201fa006c77900191bde3bc86f68dd31e1c37447258f0e1c9221ec78d08791ca63c687288e231e34388470d8f1a1c323a4c78d0e911c063c887008ec71e444d246e18f221b823b0c7910ed51d063c887408e171e4438546fb8f221bea3abc78f0ead1bf63c786fc8ac71df42b1443d8ec610f23afc76708791d5e3af843c8e0b1d9421e47018ec210f21e4c757079101fe382807e8dfb1bf403f46ed8e0201fa006c6ed00191ba6374800c9473103c546497b85a625ea519c04114651cde204873693bb0d9c51c498586d2261202bc03f00ad26fe16a89be93b3110452349c386d6270a0f0c04303c1038602080e083c7010c0f1443d86ca10f22b1c3670ac5180e204860287030d841c0460188121802286c4070a19142620385088a17101c285438386c20e0a1bfc36106fd015601f8054874701141d143a1808a))) (q (ReplayFast.packedGroup 6 0xb72533c3fb0276048c0618c4d109e0bac5c4827b05be0a3c34382030376299a5c5c2bb1461030e061885107f604ec5c5884f1712048c40c88410f42318c15d8c5e971721043d0885118c60aec363881907f62e2c25ec849038a3172061c0c3050a1a8425e884f0d9a0cac1ac44bd87f6206409d86a1097a198c0918c5f85ea0b7c147821b0d0d12f6061828505760cac1a9434786ee2fda061c81907f61e84420813f097a0ffc1a3884f0186318c62f4c7585020d4a62fc2ed10a216944b68848818712f41fd813f07fe0d1c427881905da030a1a3c6cd1861030e15d83fb027e12f41f983ff07f20f3c09d881901860584639866907be20e436386d110a2211c63c892b0862210c21f884514d613fc263846f16da31a44b68bcf0e6e21241ce85a31079030e33482bb0f4221044e7808d025e030c1a383590da231e44234347868e096c31244bd87f604ec091813f10321e84420807718ea273c25e835905ee25f44288c5f0cde0b7225ec8410f4202344e783fb027e00c401b803502761b3436386d1109e2144423866318ee1e9c25e8c5f18f20aec1a98259040131e6495884308c6194c498884898ef0fec008813b07b604ba63ac3fb004604ec0918819107e1e7c41c81630252058462f87a70b5a31bc428866f18e61b34368884f108e0a041a982bb05aa1f6c1488a6b018e133c2638a0f05be08144924c7385020d62638c5dd0d3531be36386050d71318e3638c1918c606044e74c6d80e208d2634c6ab04961a9a632c07f0f11318e1ae8357050a25f255ec67b15790fee53b884f0d9a13b427a83fb09c21e9c632864f1092318c0dd81c510320a0411682790b8210ae31285a90855318e42786cd18d213cc4218c63133e09ec3a74c69909e13cc4218c650c9e21243668c6d10320714631818d18d20a3a631cc630fb531b642784e107f613d43d384f310861e84420827b18da2f7c09a820d046131b613d884f0d9a31a41ae8291019e0b543ed4c6b8b4a2122632c6cd09c213d41fd8c650d2d31a615d8c6785020d72632c6770f4d31764cf828e87f70fec62e4c63953e27da62fcc5f18c30bac4274c5f98be17b44cf4c5f8d9a00443d088410d3630c427087a7133e09ec0388231041a2f7c09b8b6f02c204ba62ec4e118b717743d34c598b9e133c3464c5785e20a3a554caa902f917be2f785df1675315634f865109ba1a5255cc2d5157121ee581887a961b0b1c5864bcd899a29aa43dc40710f50cbe1978bcc97d32c845f4461d8da21872611c36118452b962038ae498a70afc14f4ab3880e2aca449c73d112530e61678c388e7f0d8439f4baf80262eba5bdc36516f5255e60a895698a30b041474be18bde2f825b3c66716cd30ce31f8c32980f1b1c6034c138cb2304a504c65f141103ee02280fa95c72ccc571495f8cbe257a616c65f18592bee3278afa9667178c5994c4f8bc22cc2597cb23165d31363668ae6951b209454647ab809a1eaa1d5c04d07550ea602683a898970ce41a082fb02f21bb261fc8c7002a30fa624c2ef1069311e2ab83770af531162f1869698871364271801e98830de40e4857a987f231c00f801d0ef130f62f1869a973b2e742394c3b8be608d21ddc481077611ea61ccc2f17222a3a61bc5e10d2d30d62618a009867192c1548480874f01341d34c3189ea1a6a617c35506ae09b45ef4c2d888e03c42404c2b883205e429b4c298aae28b2613cbf91781309620c83b898470dd41bc8906984313fc4c5862908dd307e15a8165056130760b484809837198c3534c1986ba0d5418f8bde973f06ec5cf4c1788c2117c1fa8396982b012402582b49827079c19182b093db0a1c4f64c118c8e118a607c2eb05d220ca606c3070bfe1aa2605c2f312d9302614382890f21301e18f86090d69301659686ff0a061aaa601c411081e1aca600c17906660b6c0d38239124d261632785e5130a1a5c320858297ff124c22e4051819a01440864bfd8a2219f435b41ed850e07b415a4a11850e0daa4e1c2c70675257e1448a10900f201c4e142af92be0aba4edc15713b5284e1ff8a12841f177c1074bfb946a1a125fcc6650b921a1a5fbc4550c5615da5faca0f0e0a19ac3164b538ab22d4a5f9c64308c50ade16a827f04da2a3c04680e9056d24ee073893a97e303b432f8487121d2fbe261869a83df19740f74bed8c0a259239fca630e7e0dfa5f5c2d301d2047a5f4c23d0a6e14cc04f81550dd92f9e11f823b0b1525ce35f865512e52f960e0892497c707141324bdf83222f7a5f0c27713d52f7e0c0808c97bb04ec09b83fd00ed2f6e32786988e9f0634541415d863a19641ab835502ba1d3a5dccbb90d0d2f6630386550d6605a435a40998132025429a4bd796ae11ba5eac12909811a2e22886290d152f4e0de8bb497a306941474bcd86020c0c21086fd0e662f3426384cf14a209945e7c6650b9a1a1a5e6c6fd0e661a2434686650cce24d42ea8264979705dc1a04bc983820a3a5e3c39d08e9142e3b9850a978b131c2678762976f2edc3444bc3898e199c3444bc18d121a1c1f584c7141d2efe17b816b06a52ef619c8341170e0c040bc8934977705ac08b4b7189ee2dc25dcc6270aed2ede261845e976b1bfc3708ac9818e0a420aec15902ba2b225d2c19103022a3c5d24bb3860e0c2449a4bb18866033c51b4baf83a2) (q (ReplayFast.packedGroup 6 0x4720fbc1f7023d2d662d78b5899cf0b8c4354c4381fa31fc14847ab8f56165a305c4d9188515a630585690b2d339617582e310d1338e17187fc82bb1b0c33a815c99c30bac46f4cdf91ca33762cf88e699b7168442b4cd990ba0bc44694cd785c6217238bc14b0e2d33562d288f499a717842c14cd18b4a23b2667c59f11b933364328ccb8b3e219a664c6bf0d31331e2778cbc998b112446184de9987079c0464cc189c21a62508c2891421310e27184831886005400e836b0dc532fe00a801d003e1e3a65ec01d002a007c400438d87260e341ee8cbb803a007c1b44cb9803a007c00a878c996f194c27785f112e924663618918996b14bc2324cb387161172658c01f0ecd2cd643385dd166932be35f8b38995b0124026847c99572a2435b86b50a3e1824046415d82ba2592654c04900960aba653c69f1231329646584ed1011328e34c85e309c22152650c1d905ee0aba64fc4ef1545327629086b699071dec28643cb8796320a4a8c3cb12a131ae1e58c6a98330f2c60c4c438796310a59fc3cb167d276e1e589da856f0f2c15b4c2f879630ba4c2c3cb130930e61e58c38974b0f2c5d24acb87962b2a5efc3cb17bd07be1e581ee84df0f2c137461d8796187257cc3cb15f100561e58014803b0f2c00e4269879609a200fc3cb003d2a3e1e58a8e815b0f2c0564a8987962a224bec3cb12f925ee1e5897a84d70f2c13549578796255a52cc3cb14b1273e1e589ce811b0f2c0464c9791ee0bc44324c7798ee213a25ac137027e12d40974c8b92ee21a417a881a94a7294c47f4c5383821c8a502c0cf058e2812079c3cb12a20d2407982ae980720dc061c0c30ff52f2625c864c93ff031c48a47178176049438b80e48bd32cbc41985e911f527561c4845c918f14cc1f1853489bf234c40a84f109be2cea461c4f309ba13bc40348bf85fe22da45dc3770d2122de171833a91670b0c17c8338915f0634447489787620422438c0c7019a245242dc2730359210606d8c52904b0e7423747b1834a249a2fcc2d1031a0d4a208c4ff136d1036038813e8803035423a43d581ce0ad21e9c65f13fd0f2e20688c3080217e445f86cb07a60f541e58807081713b434d4401904a22fc2fc840b08223284459885b117e103446187b110820b0c35f8401118d1ec645f88c31166225c46382c9080321c43d8840111572bf44e58a4f05c60bfc33782dd00560ce419d80b71801225e32c8c02904b22fc42d88250592169445b87e7838a272a206c85b081a209416488bf1262322a206c85b059222fc5208897081a315c0e48c8a881f03340868027052d103652782f1193a231c64883eb0986085445f88710f6210041e983d50816103c1e5840d1156032c06784c9100e1f9c0c7854b091622bc64f8a0f0bae2f24492440d85e232744638c9113aa2104293840d0eaf128417f8a64881b198c22483eb117e21c420684010eae1f9c5f888af193e1d523abc3eb10e2100406384d30eaa1da42d88c9f0eae18b244bc66910b60b2445f88b314820bc42d2859f0b5222dc45d8897192e0a42650c2770c49275643887b1080232744638663060a275435586a9138229ac19d85af047e0fac2508b07013624d264fc5b10b5e172445b85a30b32225c5cb88ba993b17e445f840b081e104436286250d72326e12f82f7067132660bc8420990b0ddc53a485b8bf222fc205841110b616942cf85a9050222dc45d88970c4a155c36386d10d9a231c45988c319320b0416588410fce0aec331840d081e321431688af0862197c0768480993332645184c6d83a231b264cc66308ca325e263855710e21ec420089311882325c5fc8687051e18b40e080b90e45325e341828d1391325624386e2990b198c4c582f7190a0d4a5dfc4ff13162efc2994c9386ee15fa648c2f1138117e645f85f907a62ccc2f78c910b8e246a648c8bf0bf20f4c59982eb0bdd323e05a82a0991b098c49a4c8b8b4a22da643c2bd060a0a722fcc825117e321c1ea83cb0bf132261668338990f22fc1e983d5190e2b82601c6750d7e300a643c59f1176171c48e4c8587a60f541e5818d100d320e27a84e1003d320615e828e98ff233406787ee8e3f1c7c0be4c7d85e22f32534ca690d5531ee5a180cb0dc1252606880cb12922eaa63bc2f1106d31ae2fa85e3003d318e09d813d014a01da630c30f053912f62f986790d3910ae32386350882160c2d3839487f7033c22940c981922b7a061c84d1082030c0c887a1085625f4428834b032a211c0c687db0302273c1fd82cb18d6213c626869b0bca12f440c442b87f631dc40c8c63085631840dd82bb051d31866268c6098ef08544cf83fb0186318c1a78c768857030c631834f07f610ac40c899f18ef0aec63d8c77109e1794497884898f71a6c63b884e8857030c631834f032a21043d08181139e06445ef83fb189a213c5c482eb17c231ec1168257085531ee2e3868698f319146034c63818621043d08181139e0d54366884f018606343d088410302273c0ca884718c62144635c66f0fb620fc3cf883905d62a7c1488a6b019a031c2638afd051e27040dd85c718d608b440c8bcf037a24945e04c6b8f3e20e410182df024a1c6449281c118d531de15d893118d5317617a896c94cf0bd44e040c387f604ec09180c3189a213c1758b8904f6299c15d835305ee) (ReplayFast.packedGroup 6 0x18ac21d8291051e163457bc02b034a1c22565cbcf0d1226765e286fe8a531c7c29488d4932f311c47945298a521c7c50645298e3e23ac40b82d30faa23143e980f1053203f447c8a1111c210cc4cb804f00ca229c1ce846f14e60edc28080d50a5210642298bab02361c4c6a782370e05265e38f80f110d6205c50888e1086623e41648cff01aa11cc1ce89ee91af13fc1698ca08e3f2b2c66e8acb10c230740788a111596235c472871f10c20b2403282d31a9a048238fc0f115962184465899d0a0e10cc16482d3053203f444e839d08e603545d68997009e0edc57b833b1a560274388871e95ef0b8c430499d85a632844ce889c95970b4c0788af7199e2b2c6654ccf90ca333c42f82d309fe32844b44a4b8ca2292a667c0f114212bde0788d1b15962bdc6674acb83d6197416980ed1596257c4b38ce906d53596023811c9ac7169436c4d1b81e2284468d4d6186e215fa508c2d314210ca60438089065232a26abc4ff19430e7465048ad915a355a650c40119412b2e0768aca993f137464f4aab88662aac54b4a118cbe03b456580a9023a0ea402f8a108153197c076811d023602a44ab4d5f99c60a426a9c65109e6269434e4d13813e14d2624c86919ca2f32593c4fb164d264e3258a11141109663e18881116a344c52741ed8f06180a078c25910d623ac0f680f111c223e44c988d50926229c6ad82c911f2235424988a7073a1f5416980d501ce03a408984730c5616340ec8d5f03763124147877905de354c41a4d5f8faa080413788fc98930b240dd81d118920a3a6adc2c9073a13e440b839d118a22443e980fd19fe013c1da83b71396293c1f0802f1ab6357621d80b508e5356e4ee8709034a16324c9c25910d607b407884491326125a6a9c1cd0402099c13a808c99ff0b4c6a3811702d605fc45bccc305ee22da078c48d07520b2440b82d30cbe03b44b387d501e2351c3bc82e300ba348408b808b02d633fc6614d2f801e0174690826703a22f5e0f3820084b3096443081ed11ca0b4c5eb80d501da03a408988d71aa6124c46589b70a0e218416487bf116203f433782ff05c622fc6068d2e9ab30cec19c809b04c22aa26a9c8d710c21f0444e839d08e618ac2c688e703b209bc1008d4b8376288a5ebcbd7133a352a6a7cd471a9d352e60e8496975b0bdc3528bad055d33de370872703c1307622482c90f7e21f407e866f05fe0b8c51182dd149e0b6c0d38cf697af0b2424683a905a6197c4b380f11a96200212cc1ed04b22f5c27b84ff10be197c076848d075212043258c1d0ff92f5e12c81ed10ca2f5c06a80ed10be354c42e8493178e215a6a9c9b710bd328623786290c561aac650858c97af09640f6886505a6354c42e84870926217c42b839d15ea0bdc15781d917ad354e12c84491aa6256c24b4d5385a6197c4b38d4505ee32a415782b303ce0a243c887fd1a4301746904d4f82fe023212cc25901da346e68d840709fe355a12cc2591a9e124c49e4d4f84b2346c6a984ff1a9e202a6a9cd1b09fe101c27b81ed0752354c6abc7bb10f2355616488aa9a2700ac17182ff0cde0b7445f8d130671354e32f84810c9630726a7c487101135360b588be90770db441d4d4780c2353a690c11719f305fc67c40f1851203c212cc2591a42123406a8d4d1a8d163e1cf858e9a8f26dc6a34d51977614ca6a7c18b022d353627f8d478b522372690c259091a348403282d3022e1234169818b02fe330c17b85a91a8a13fc46e4cc39952330c157425983da351c224849701da0b4c12c8289050e1e1c1648d4b85c6017417f8d4997760cea12cc2d30892125c076865f05660ad412c81e503da0ea40788d470f0e017408b815b0651351e224849701da197c1d48c1d0c96120427b8d1a9a8b19bc3554d1b8cde2c0260ec0ed0cbe0b4c60a82b3056a346c07881e504b2045c02e806106da30740464d438a560cea6a0c09d02f534fe327869d0d32179436c4d3d882220a269dc39d100534e6020804508e934de31786391a3d018e02380629a6b12d40b081369a670b9c698c6691255332e42f866f1a6507b66658cdd05c607b45064ca78ca2329a0f6c2c90b4203f40f684970892166c57b8d309a6713fc0f5865d13161a9c17b85fb056219243d54d318f7621e446c866f05fe272c52782dd038233de0158cf683db0b2416981eb01da257c68281ed05ee0cec0b581170b3e01740104d2f8672026c5544d2d86122e12695cbab052134a627f8ba295df10145774d2786c6308443c4d258082011453987ba9a4713fc4c58c21152e14c4335866d07420f845bf4d2195ee202a68fc6990d3a17b436c41ed8cba07b2558c3771562280268ec1710a65346e088818b12ad03c622380f1018a1b946164d1985a603b42438bf10752019408e4d17928a20ba68ac3b5136a0152689c0b7180134462778cfa9a1f03b4243811a99f7005400f8cfa80b301640c581189a1b194c6864d0585a63412686c39308c10ade0f582b69a1701b425a4d098cfa146c35e4d07890219e42914d0583d60aba681c061023d34060cb8185011933fe17b833a99fb121c4c84cfb803a1ee267cc18b011933de05b870899eb005400e801f0ef933ce279845c884f09f40c5842699e317cc2c14cef982a2a244bd4ced85ee17ec675c4f70d7130060b88c0080c7018c0464ce980ba)))) (q (q (ReplayFast.packedGroup 6 0x8ec3d842598676026c11f8b071551037e07880df108e218416183050f7e22c407e829f190e0b8c12c47378ace334a12cc339067608ec04d81451551037e06f825901e220dc39b88690e8e0c3c4f147478e8e0c3c42f843f058221a433189270c5e29a2493c86910be10fc53b845e915b0714628474790d2121c249885f10ae13fc3a389e28ebf19442208b9a8e8f1d7c666473784b203c439b874710bd1d7e1ce847508de0a6c5ab474796ca20da39bc0df090e09644c887fc8e2724543af425981be03c412c8d4f19ca1c4a392c5a911f51c4e22480fd057a0a446958d410f9e1c4a12cc2e30e6e096406f844901e203f43928991057a0c141488c8717022d043a58d2d06760ce464080b50ffe05e411d81a50056249a39bc0fd01be112412c848705c61c9618282bd13ca0a446938713990e2e0464080b515ed09660788d4e81bf03c406f82591086217446982f1058634aa2acc25f0671096606f80f104b231221d0c07103a2283212cc259057a31f444687cf118222aa12cc83718fa213a0e5c93d1131037e6aa83a10396355418782c10f46214c42c80fd053a0a7c12c84ff1a52262c06f86ad1346161c335824910ae21945d6859b15e2218c3968ad9034a078a12cc2c1053e0a7407e82591036156440d82c10f46214c42c87fd0a5e218c4118959019610dc4e389610ae61c0e337862c8ab30b040d281dd0ab2336c43242599ae2217a0edc5031a39072e6aa82c3060a03c464381cb1a4e22b4182874b054613fc39b8747120634a43568179073a092450841cb9aaa0b0c1828259039618bc31a866f14d1072e2338d5505860c1412c80fd0e4a072c4de81db098634dc68f86430cc229a20edc3050e96321c5c082a316862b7c5af80e312b21c4c0ed8703162f05e419f809f0a6d26f606889bd12c11c962338d5505860c143a582a301fa1c942d38d6f1ad1208e0688b828e4b0c14161874b190e2e044118d6f105a27bc40e8821138e2f140e4872490472c5c261830505861d2c15188231a7e2e843308b02962f0c14161874b05462d0c5d088228e8f0c1427f87471a521ab42c3829c84b3355412c83a190ba1edc43a88a9057a22aa12cc3a11aaa09641608b17092e217c694830f13452c5e16087a310a6216407e8467091a215c2ac857d10c60ddc0e081c9138e25644d54a0d928e08d24e3c0cb16c5256648a86e90dc21c4c071807d00f62d7c602866b15e115f629787fc8ab31e8c42988590526034406587fd0a5e218c1bb8ab10ab215ea297c5f30afa138427a8aa30cee358c4a2425984b2125c1d68d55060a0af44f28d270e96169c4ac8961137a14ba4acc2bd060a1d2c69383ad13ca0344297c8ad0e6e1d1c4818179138d096624684671aaa0af418283a101fa0a8c0e5874b144626f412c886d1155096615e8c8717020c1410a80fd0a5e2564065843708aa0ddc12c452f86c60d845a18b17051a0cec29783b2937b072412c4959860a1c943a5c409080e1ab2392c30505461c9403e807b0a0605c45af8b73067e19ac132873b15e11c96071870f0e261c44370874b03b607741d186ed137a290a0e5c2bd190e2e0418282150ada17cc4ac81a5141a0a445c380d10196038c0e587250e252836151828d0afa130c56f8b5f08ae038c0178a0d0e1d256664382bd17020c14151829301a2032c2be84c3168a2d7c071870f0e2631ec0ed870302f20cfc66e85368afb358c34d43a19aaa03f41d0885d0f6e21d441382bd05de0a445c08c81016a06f40e187088743355407e8d6b12b2216442987a3058235cc24b885f075a13fc69489b701be03742d38863038a0a4c06889a3062a2eb426584c5089e2d4c4a1857d0742172c5bf49a389fe0a743568587134535ce1878d7185820a7c23387a310a603f41748291051e034406581bd0dd21c4c57e80e292b3256424b8305057a279469385a9117a2e824acc46701fa25646b7c2ef057a0c1419d829102e2034406582a31702320407181bd038a1c3c44086e092b303f44ac8d6d8b4a166c47a495988ce169417782bd060a0cec148817102f2032c1518b81190e038c0ef88bd12b135ae6aa882390360af4411879b1ad320744554d67905e167c4184d5581e235526adc5a51099355641b8d4f907e20e43cf8d5497430bbc69683390676098413186ff1a9e132c2958ba10d55353e14880d118f635360de828e94d329a414f4b8f971e1aaa6a1c4f30ca22cd434e4d41911a198c581473789fe0b0c1828b730c5219ac336829d120611bc35685350492161c20bc6010e6e1e2c20b84208f030f943c04d2b8cc60c145358d4316e5348e219843701c52b7e0658ade9a3703ac23c4d138bba215267fc5dd15c5337604f890a999f05e4131833e8f031e042ec4cc789ba331a64cc17119310a8e02080430545332e3288d3f15f6190c33c838d08c5307601b839695e70fac2508b528ab3156c2ac8af2978b250c56c4bad8a6635042984bab8136344a56cc3770afe2ac42bd83eb098a189c2ac855b053a283c35482490e52078a3a3c4671a4e34a44c58405074219ac3368d230e8e132c3b14a1196e61ab43358b4108122b62506cb430dc210dc14f80b508a527be416837710411c7e2c386ac8a53305c01c846081e31c7c43580f10a52339c50688eb089223e450888e113de0b2444887d301fa0e746ad80d508e6) (q (ReplayFast.packedGroup 6 0x34fc12c84ed0a4e0a8c41388d1135e2b9a151c17d059224bc466425982fa0cb466c817d11a6198c17f8d3f0a4e0964164872084b305f4469896d119905f617f8d3f0a4e0b2412c817d109223bc407873311e21b2c2768ae7105a0b94151473385e21cca3f3c74b06720cec04d8c1514c22aa2151c2a30e960cec60a8d588e670b24293866305461d2c53286a91ad20ce238ec57707d61142284c4c91695096616482ff1a7e149c12c850902fa1f0c45a88ef0d960b4c407818f09da2b9c41682ef1ab20cec0a48145136e2a4446c417d8a12096417f8d3f0e3a05f439982ef0b521f9a399c2c9089a1ccc3f3444d859224ba0bec6cb05920ddc4e3817d0817102c2e3869b0986115c228828d0899102e1bb8c93051a2fda0bec6cb0a4e260420587ff0f2e05f24c0c28f038a1e6c40e817c8fcf1b2c401840b10411cce21184950d960ce419d825f02d626042a884db09ee1ab42fd8cff0c491c7617f8d3f0592149c44487cb05c631240bec33906760a3c04d81c103920714531871d0e6605f403e82648a1309641648d3f0fde1fcc36587d709da2b9c3f387d884b30bfc12c87c3110222d428488f084b30b2417f8d3f0a4e0cb4672874b0672358c3e7866f04b21aa26b4c23f1741358e164866305e225b4390c6a906720cec11f809b160e0994390817c9abf16a44524d55802e003c3dc4d4f8b52227a69fc6a1065a037452987e894670a7414f81df03ba28ca69bc4430041333632186770cf23332695c677191934a624085bb09812d664e08a6b07d612845ac4d27898e34862ea85cd14a11d6e60e84628dfb1bf43ad841a9a3b0bcc40c4d099756242a5c7c66f171e26aa677cc1d08b9339e250846f887211ba66ec39308b9336e01c836899a706f4483440b8bda102a666c38d08b5316e2f58c5a998f307409c4c6b98d61a72655c3eb16d12e6e02280430b191e2e63089b10d5209242dc8b9b0c021cb43c54c7b8b9e15da2e1c8df01da1fd22b5c5c3036e15aa62fc015003e0dba031c063078530560a2829e973719bc5cd8c608297052c14f4adb95b60b72548c48b15212e8619d833901362e8215ec1c305790a2e146828a940b09845024af381a231ea203c40715e530063348c5e9233196466347b18cea246225ec64f09790fc61f783f10d350af617787b085170a2c15e4a0585e628123a3c2f30e8d0cd619a8c00882f102420b45a3982a168a579c36715e5165632c85948f030b1c62b440388061e025a9c36716a50d3632c8caa81e70d340794cc9801e3482663c2d319dd0ade32e82b688570f3c21540ef851203ba577c04515dd2e662498b98996319d466449198ca2246225ec4e109792ae60cb8ab8991b139466347378c9e1cda643c6571a1115a632a85688bd315b42f445ef8bda17ba60ec3f9183931f60308200918b193c4624c4981960a42486c90d11f530161b88c04921b222445e87cb05fe142617386630d520b245298527121a0ce411f8508921b29ac26484d10cc60b2453286a906720cec283823f140a243260dc32d19c930162618a9693cf197c4f34acd82da2b325e2c5f115192ec600e801519612eb633b8679100d2e860a48aa8967b05b459e4b9b85b606ac0f1412786c20d9c2bb40ef81de049c0624b8180c204825bfc5a911e91c9639288a496c7122c55f4b57886620925a2c5a90fc52c2e2d287ee9437197450d4acd82e61bfa529c6a1065a112406f4a11834a3182506c02f08ad268e1738a6a920b172434248c589ea268a31dc2e50675168e60f826f040115f617f833a8ae713d4297c5eb0d35037e06e80df10ba14bc4348a0d10ce06ec4308a110fba217426689b305ea198c067885310b224142e38bb115fe28dc22b885f08620dc42ba83e910c6175c31d85af0b32168c60d849d07522b32297ca530afa037406f8861142221743ee80cf0f46214c42c8d5f0cde0c3c188831313660ba440d852f10c607040e485730dc21c3c37f8175021a23140834af7848e162a56cc5f51545294e06f885d141b037450889f70fb9268e2f8869c8afb037c06e8a1110ba1f744d980df10c2217406e8a11141a268c3ee80cf15fe219c0dd87a310a619bc1748afd0d56206c4a3852b0bda15f4116810d10c6080c01381c10ae61d4417049a381ba1f7443080cf1422219c0dd87a310a60a442298457019218a401786ab0a060ba440d89470bda15f411688630406070417089250e32268a2b9cb5b0ae6271a48bc1c1122d284616587dc941b037c06e87dd13ee2172502cbcf191926f621e862c934710d421b812489ab24943b684d493230dec22b495989ea17d434e40df81ba037c3f68b0d119522a62f688e681bf0b2406e80df01e20b8c4ac88a9115525664ac82c91365256616480dd0fca22aa462cb0b01311a4633684fb0d5503c61b2836110ea1a443ef40df80821edc502879281bb037c43580f110a2037452982c311d6231444887d3124f0a445c38c8105f20af23a3c2c3170e2f3c6468bbc857b00ac14f80b50e8d037606f881701be249c46a8ce701e2214443582f9057a231444887d312b2264406e4959857a231444887d3090e037614888e1053e240c64080dd00561d1a493c0df10d623ac0788851057a231444887d319ce0a445c38c8101a2032c17c87468f6306f437086ff02f2098c4ca4747857a0ce419d829d0136) (ReplayFast.packedGroup 6 0x37744678c491a6623dc33a86bf0d6e13dc2998bab09861bb459c8be511d937761648a4f144600ac40880fd117222143e384491bb623dc33486890d0e0e9c26784c70442175c2d885b30c5a0b7c05c812501a61c3438c4ddb8cea1afc2798ae71672376641781c511d9375e16482909bab30444764dd383760a3a493c2c9117222143e389269b6f36dc4724a9d8d7e25d2342c667098e1a1249bc66f126d188e1ac8bdf0c12189435c84f70826188c54e8534828f13a426d8dd1186e32e206cc0d9028e0a7a6e8c6790cee32e2561c1951585373e13683549b9b239436888f49b970d741ab831b12a1335666a88ec9b930bcc2e88bb89ac3171c6b0478d99921e326e3c2d318fa1e346e2cbaf00ba2f5a63ec2d3050e079463e89189b870b4c07382891a8e24626e0c2e305f22e1c1454cab917222142dec66905ce0be4161829f05ba050c34386890176129c655427984d2023403685bd04f136fe17588f69b6f1b2c47a4bff89ce2042113ca310d120fac113844b1b6d0e261c484f317fd36f657d83930e0e0052693c6891a4e1a1a6ddc663184e36e65f2878099db0b141ce8cec877b117c1de84629b6f16c43164a458712291248fc43f0906247a113cc49044d36d616582eb136636ce334846517f21a1c1f587550ae236c6251862c98f7019424382d301da04720dbcbcf036e2d9c5074a2189762882611c62d188210ec21c8b7b184631ea071c2a1053a054407140b797a600ac4d882dd0d5216e40d380b715a932ee5e9802b061e26ac63089b10d5202d40d28ad6949b18bc526438587160e1465d460d8cf618326d7c7a505e21f426d6c2eb1029116e1ee801f002a00741b4836d08b536ae32186790cee118c4418015072d36a6015828d1769369e39581e294bb192c2188a5d05692e3e1878b8e969f19bc5a74da58d6a09542e24da38cd218b26d0c4f7178d367e029817502152b662f18ad89b3b33941474ced81b628bc5ce8ced08e9037e06f886a874308541d049058cca24125acc66314ca1aa45ac83389b371fb43f287df0f2622aa6ccc4ff08e93446688869886270c4c16e814f0d55344626e8d109b2f1b344c24d87979e360e3468d65899e283a608c1c505d20a3a43bcc1110ed0e9e3348d33139628c434381c903821c242b883a69ac71a7c33a80de9a3b13cc34d4cd3819e2174632c4f30ff92f4e18882db048a1aa25c4cb13194d17de1e783db0bed10065e78bc08573196435a864508020ae2565c3771406032c0688d791561274e0248d64925b16943e6415997f22f3c41640f782b203da460c8691036218c17685d11235086633482db02860ce434382390432242a41cc1991a020372012c0251182347440c8d63107123064bb8025125a23043628830907f0f9c2bb4753881231943014025804a1d4c42789d311d11d4e01287531032347441cc84717960984131883f0f3e20e45c48aca918323044154753804a1d4c41589d392ee230617c89208ea70bcc49643a7817218b202bc5a511e100966c38753118222343e78833109e25dc02b88df004a05b40b98291019a28bc640830117a5015e30588fa804b237c06d87cf111a23041a0810b020e0cec47d826304c2009417b83030dda015c1d682a1074e07644e988f7073a0774239843b12492a4e6c181c30f011d4e6c3875312ee2a4c418892d10992a4e549881910522e9e17c88409527149c5868669125a20e441f88450b5220f45e786890d0e17442ea88490eaa1664673839d109524b633482f9125929561808261174d1d4e30589770ea62954426475382d61d4c27388128c17145432b8b7716aa182c5498d6a918f05dc179834104c609844908bcf118e1bb44efcd83019a28c2463c17702aa051c463853313be033406384c719a536562d288d095972c545654d87961a234c41382f30cd21a1c46885a51b0d328e4ac8ca30d2d1bbe14486ee9b27021413a8bae8eeb027c0728bab0a6e1c4425087750a1936460d38d8f894e1d423a9c4830ea536361c685829b17035427b84749b1307c44af4d8791a617444664d85941e199c5e04caf8cea32ba6c1c291018e09626c0c667099e241a6bfc1a50db935f62e8891c96ef120c5bb4be583922f925eac51d17a935ee408859f102535e626584c5089e2d2a69ac0711a69347668e884e9aef2ccc57185dd106135d635f894e80b7016c0e8803a897312e42924d7384760ce26b8c5a9114135be427864f109135ae2cf83a89a53111428d8d28989f313c57085dd11dd35a60ad832695271b145494d638d8a21326acc6bf15cd351632b86bf0d6e1ad427b851b0c0a14cc5718bee9a7f068409f49918bd613d44ba4057812e015a308c959132117062e082570c2126461ee899099ff0e744524c5f85f2213a595c43508a5264600e8c5e8c331afc30c86b489d7205427588e88453132c4c84147828e2caa113cb67120d06de2688c1480d306dc32640298452089c014806899b319644f64c158baa1a325fbc4f715a12d2e5a9857a840b08144d8474b89da1d2a554c2010b52019a548c377068e1a0c22b474b8d962b9a390c2c91a7e149c3a582ff0cde1c823a5c2c91a7e149c17f83390e96098415187cb17423512531c2a3121929862d287f2930309644b6c0d103860a5a399c7f3054716940be4259924a06f44ef417d865a05f466b817d1012))) (q (q (ReplayFast.packedGroup 6 0x3c00b819b0bbd187617586690f5200f400c8d5505960a4453580cd018e0b6c16e83131b2217e22cdc1470fa2187433482e70f7a00646aa82cd002e003c3448687010202240438b0d12821e843d487b3007a0a4456489cb019a166c40088ab12420bdc56387cd0c6e192c2d4849b176d166e007801700321e1c1f580810112021c4a087a90f6600f42938db50f8a166c522807f0f5e0e74673875513ba16bc2c4461d8fa2012c3d0804905ce011c16489cb03760b4c1008c9b055d051e3e886690f42013400c800f002e0bac30e8799028e1e44586879514c61de449587c10a2a2d8a0a3c7a1009a012c02487210f2a0b4415a82af0c960bdc18e814709011c861658019002e003c30e8ad30f31187617586690f42022402687a90f6600f400c800f0092005c4878bf1087e120c6aa848110020b2c51584f7037610043438689124e1dac2e383eb098e18743d287cd0bae09ec2d682130459187633482eb05961ea43d9803d0802050c4908bcb05f63422305cb0d0e41177e4f188008bb70b4c3ca44e3859e1e82200c2f50801051e5b087d480ff01fc432814705aa379403fccd505922dfc45084e300fe23dc334832d192e051c45c87c71956212c3438d190b92236c4e581c10ae2308a271c07f11ee0cb464b88b9110a1f1c46784d98cd20a4434380d1051e070411341ff852203440658d7080ff07fc03f8db683ff136416481ff1baa0b8c0a380fd00fe239432786970d3e374439084e90922333226cc8f5059207fc2f28dd483ff23d403f88e5105e1d2c408414783fe21940a38dcd11ed051e47a8cd103fe219417881470fe201fc45c88851b6628aa0ffc8f500fe239426c84e303fd13660a388cf00fe2ffc47241ff80fe23943688c7300fe23940a388cf0da207fc47c8de10f920bdc26c84830aa6275c2a684290a1e2a3c65c884b18e219bc6df878a89b3236c48f82f70fe23784517891683ff01fc47286d1028e233c6f087f103fe0bdc18e884b0c1628bc46d41ff80fe239426c81ff09c7065440844d980fe23940a388cf1bc21f2427284e309b236fc65c860518de28e42ed85df11da24bc41741ff80fe23943e4861c816307fc05841478fe237840678147146223da548c0cf152226ca0a3c07f11ca1fc458688650d9e37840a3864f1bc626ca0a3c1470fe22c3443280cf123e23b447a8c4d105e07144b08917859e212a0a3c07f11ca1fc458688650d9e033c6f088b9110a1f1c26184e909b632e42d6814711da0a4c22b8b2b15be072448b414780fe23943278146923f23d448f88f71bce01fc6df84491bc222e444285f91b66334248fc91f10ca373647a8de100fe23944e588110e9616946ec49df85fe377248fcde700fe23946e6891f1b7e194427289de923f01fc4728dcd123e09cc408819506b9247e6e68de71bc21fc403f88e5110a1f243e3882f1bd20334063881118220a3c47681bd0ca61b84393891f11b637ac61c884a9bd7210406d82a10616078a6f4cde1052128fe51f89549bcf379c4674dcd80fe37326f3c7f1161a379643288f500fe23941408ac31021378e03f88e5028e277a6f0c2cb0fe12a1e03280ed150e25546804ddf8cb219d418e86c30d6d32ee3378cba9bbb19bc05b46118ca218442f183349bb7063416a8065091a04826e3c383005a00bc14a499d85fa0bec4ce846499e3074c67841119a0204444aa4bf395f6194c25e8b11071a2fca6c0c0d1052135c612c81b69a2f2f945074a87891a2a1a4efc6990d3637442fa82e9105d01fe03f88f48f1b1b0c4b245f985d60a3a03fcd7100fe21943c685f90502334417582e9102223dc417874f15ce1fc426184f3119e033c50049cd89ba35da2fcc9df11ee17e442582c10f1a01fc43282811a2e1fc416a82c10f920d541ae819712fa23e433789cc9a2f334403f88650522033c40888cf125e13cc626882e93bf17e442582c119a222e444287c713be1fc45158291039207040638925184e2fe46c0846493bf20443c6807f10ca0a043a7478d8bf2212c03f88650d9a1b1c47b88f90582198c3c689cd861e1e2a3c6c07f10ca1b346df45f980fe219466888b9110a1f1c2fc87f10f1a1b3436388f711f2198c175892785962b246138be514551e3603f886510221f2461c46e7838a28aa311c2cf05021b1c5628659139a340463c89188bf3204403f8865059e0a040c68ac511f219bc2d483a90bf20b3c17b831913161aac46d84f70cbe03b461689670f19158e21f848708bd10064ef8400880f1b1c13d862280ff0b8c03f43358ca21b9a03fc07f0a4e0cb435082c901ba1fc417f892080ff249c16488b9110a1f1c47c807f0fe22c340bb8ac91bae233c19d8341019a08f44088b151446376c47b8669118e119434384cf098e242c5d5809702161dd4234862d0b62101c2eb407f902203f416488b9110a1f1c5278a2300560cd41a0833902e205e417d8c4b00fe1c3468b88cf01a6376c00480b911ee19a434383a70c5a16c42b14d178592293c511802b110a1f1c6248d3317ca249447b88ed037a19d435f8d16866b0b245278a23005606ec4088927109622e444287c704be377c0b88ddd119e3124699833511ee19843148de111da24bc4178dc31b8d378635f864f1672264426184e108a232e41b887369bbf288c493884b0cb20b2445c88850f8e0cec17b823d05fa) (ReplayFast.packedGroup 6 0x5c2998a6b09ee1de432b8480882f1f3405b82c5159211243d487b3007a133c2638681124e1f142eb85990b6216bc03f862d0e0a162c0ee86e887f72b243d487b3007a1a14343868d0cca133c3e68a0f17ca166a1dac4f30f0d0c5e32b8d2882070254081810992e21272081c0b700323554162810901fe2584081800f002e20040a387bd012a0134024843f090a1ebc18b84810cb6195c03f87d5061e05d405b87a90f660a74519802f07720ed4296871e862f00646aa810901fe003c00b88010f0e05dc0b580b7003235541628291010e105c18b4109801e005c00c88011aaa1e1c0bb80b7058a025414f83fb093a04240828291082e26ac3ea44178f4a1ec40b7c2eb0fa1042600c800f002e20046aa80b7058a0a7c15083fb0f5e051c1238095093a1ef421f878702ee1e940b7817502d6021c026804902120334063889303ba1f2407d865b09020c5c3d883b7196a1f421fdc019001e005c4008d5505ee1e1c0bb87a502d6051c3de80b7058a02542428799159e1f4400c8017001e1e6405b808113561de411986570d861adc1ac8a2104e62f720a3c09508ce25c424d40d9939200bc2bb4095812a00640a38d55001e005c4008087009a012406c87bd08f213dc299816b0f0e0fec32b831687f7013400c800f0092005c487847d0f3210c41fd43178dca148c257813a81b302dc00c81471aaa0b1406d80d9053e0be405b40d98102022404380d9128200640a38d55012a003c00b88010f4a0c5c3bc87870f6211943e84329819a2e0a18bc0b7058a28bc06d82a1048e1ea401e84ff1b320c5c379853108e205d4314843916da161c3e4841715de0ebc4dd87cd0b321f120cfc39d00fd036600c81471aaa02540678a16812b02dc00c81471aaa0b1400780171002130c06c87bd012a14ac2ef8611033e18f422f83288c231ef451780b68bbf130c05b8019001e005c4d28799099a2b443e884ff0465067e00c800f002e20040a38d5501b21ef429580950986067c4a68329819e1e620cfc019001e005c40081471aaa03643de852b098602040cf85df065204fc34e83ff07ba178c03b45df8032003c00b8801016e051c6aa84c301b21ef406d80870a42067c17b852b011202043e884cd0bbe1e1c4a0879108ba0c143bc86b70d7a1b6c302813f07f20f720cfc0b70032051c6aa82c501b2021c29082f7001e005c3de80db010206844d5819e8bbf130c0448087010200640078017099a250422f843108e213fc0cfc779033e1f32295c0b7058a025406d84c30112021c04087a90f6600f406789410ca2194c22e87d10f8a0dc406680c7099e131c4988b5305422d2c2bb81a50b921c8a0cfc6c70d6d0366026804901b218bc31a847c81b3130c00c800f002e200406c8799161a13343d287d10c2232b431c85de81b30134024847909ee02dc4878657126e1f5204ac4c3016e0b14044808701021ecc01e80db01b2067c0848107128202542958471053e10c421d82a1048e1bb422f80b70f5200f432987c517ca258230ec04d009210fc487862f08bd1846043804d009218f43218a590bb71b0c34c419f95a2036c5034147808e012408c8019002e003c0cf879910020134023804902d6176c299853709ee104c23c87bd152e0dc41e187af06ee051a2edc019002e003c0cf87991002130c26584cd098a1e1c3e8818d0f220374308844f0bb632bc3e645db8032005c007879901a2032c3d9803d0f8a2d2c00c800f002e07142ed4611816e006400b800f05820a4417785db8ed635643e6419f8032003c00b80470092067c06e8787031a04620cfc0b7058200640078017033e0a443c380470032003c02480170bb604620cfc0470032003c02480170232067c3c385db831a1e446d782ef14961d7c33a876b0c9618f4308419f808e012408c89d3010e02042ed82d5033d176e05b82c1051e011c02481190032003c00b88010f521ecc01e818d1b821e422cdc5a50f89138e65887cc828f24b43e240b78f42051c32c87d50032005c00784e3016e1e42271c7a1028e19643ea866f0092012c27182af05ee1f34194865f0f7a262c3e0828115850ca600c800f002e1e1a10bc6390c5e1b344a741478032003c00b87870f42166c10b8019001e005c3bc831d158e18dc65481470d8619d43d8861d0f321e7417483288b37085c0a387a1009600640078049002e166c174876b0f0e0b3c15a86370c8a176c30ec9590d32311427083dc8b37085c0a387a10b360b3c2ed804900960ad43228019001e005c4c187868b3700642cd861d0596355230ec7a10092012c10b8019002e003c3cc8329055e0ad432586450c6e051c17b8a7b033619bc00c800f002e200430e898b0f7918763508087009a01242408523095e177e34c85db8d9a1f322cdc7a10092085c00c8017001e1e6419480470b361e5408b818d0f0d166e00c8017001e26cc3cc432980320aec16889b31aa9085e3d08019001e005c3c8859b0d4202de19482bb05c60bfc33787a9007a0a444d883391396085c05b459b8032005c00787910f42012c02380490b360abc17b82e305920ce45cf89ca8b37051c00c800f002e1de42cd86bf0f99166e00c800f002e1e443d0859b0f322c342ed459b8032005c0078147194e1e1a0a3c7d10b361e940a387a10096012427182af05ee0c743ea87bd008e012430e81170032)) (q (ReplayFast.packedGroup 6 0x1ef63d487ed0f7a239a142c2d505020a141aa83190ca91f062d0835a8f7b0a043a7880c8c470c7431147b385a22b12142c2d106ae0d7414285a08f5f193c61b47a991d21ea458c886086930b541a485950f5703a415747a9919623a45298b248f4b0b4c03f47a19b860b4c37282871002364c63682670f3b33243cac0e901191b961698dc31826246437280831a151e2e07681f30b3e0aba3b2c0db13551d5e4e380d116a518ee19689470c751d2e0298a4284ff09fc35d47378b2a0d4a390c5a7114515fe0e2857e801f003c5a8471f801e372a385c00f150d044600781108c47003c3114407801e101a13cc00f04f11b9e0078838870b003c1c246e5801e33e236dc00f171d1b3e0078cda8cbb003c42d465b801e20ea0aec00f02b90ade00782b68cab003c680434d801e0d32079c00f01e518ee0078c188c3b003c59f4619801e276a308c00f185d183e0078c388c0f003c5d245df801e2f7a2edc00f16f107be00781ee84df003c137436f801e0dba2e0c00f15f109a6007826886d3003c1b443d7801e0f5a1ecc00f07b10db6007836c879b003c1e645ab801e222a0d6c00f035916860078a8e815b003c056459f801e2a222cec00f12f9166e007897a84d7003c1354599801e273a2cbc00f13710236007808c8b2b003c4a8453d85960ba429e82631691164e17486e68b0b0e746b6456b91de23441b883830e0e1cdc1ef8a848ad30ba4334868708ca30042538d208a7b0ba4165828f037a0a4458a8da905f60984644450380822c22271c503160e14ca23cc00f057a1ee419683cd07ae0f6435080dd08f2194427144798f3210b6171860a857b0af43f082cd08f10af6232800f05e2130c5868799059a0da41b5842d0ef220ec22e862f0c62194c3be89310ed615a433384c70d0e20042e3802116ee123c362878f0ece339c1ce8081057a1acc135853d0c4915a6007835f0e7a0b341788ac9161a1e64261883b0ca61df46dc8bf90eca359400782f1161a1e64261883b0ca61df45fc836908ba1d941af8801091e1d9c3aa83750b9e2ee22b2cbf9159224c4344868d051e0ca43338c5288f3003c1ec8b0d0f3210b44618b0d0f32194423c8778885b0cb42b28b0d0f3219442164565961a1e643b2873d06be1f842b286530efa32441788bf90b9e29ac5648dbb0eae1d522b2c00f0fc22c343cc883b0986268a295c2f10521138e2938491191a116a23cc6750bb610b63c88b0d0f3219fc00783d9198a20ea15ccceb0571105e331840087f7182418f86b884a3161412843f38b0a15aa1eec5850b8101fe50d807e856f0adc03f43b79a0a01fa1dac59500fd0eae3d5807e8753269c03f43a592e601fa15ecbd900fd07be0f7807e851725bc03f41e983d201fa11dc3a500fd07ae0f5807e833f164c03f416f8caa01fa0a3c65b00fd05162d0807e8207197403f40b78b3a01fa044c59700fd021e2c2860e8103181c03f40518b0a0eaa026c5850b55012e2c283a8808f167c03f403d8b3201fa00cc27306b1005e2648b2a801f00640078017007a1e940238786807b02dc16087a90f6600f417182f90093288c527828b053e051419d404780a2065402382eb009a1b3c3e840478032005c007804b0f3202dc1608047009226cc0848794809b065400c800f002e021c04082eb05d212d43e8876b00e613b43a58c3d07ba04ec25d854f0a9a0efc044404b8206003c00b80190f0e112405b82c100a2149c026804b0f521ecc248848f090635543d787bd01b62e9c51789ab0f4a0bdc3bc87b10d921f4467686690bf20bac3e48687037636cc2b486550b8e1f145fe86530aca3632081c051001e005c00c878709ce02dc160861d0f7a040c6aa80db174e26ac3d28779032a1b242a68a210275040e0238049131902561b983b881130fcc21640518032005c00781030f3220040288acf0fa1014605b8299028e240400c800f002e1e443c3808902d601443ce82f90c75014604a8051011204540b580b70532240400c800f002e20043c881030f32012c02387b3007a08540b7829f053a0cfc11d825f040206ec0e989610f8a03440658d79162e2d7c485416f80a202240b58019001e005c40080dd010e0bdc3e682150cea35646ba86bf1a8a13843178c9c811302dc14c89010032003c00b88010f22040c3cc87a90f6600f4044879d05de0a44624828f170e0a2c18082bc811301440b780dd0f9a19d405b82990112021c6ac8be104ee35d435f84e107ba18bc54d83270c3105be0288047009207ec08b4147801e005c00c878700a20b54028818d14f5042616a81168207040c05b80510032003c00b8299010e011c3c3818d05aa21ca081c019001e005c40080b70582025402884870f7a1e4448184930f5e112407e87a90f6600f408187d11b5e0a44147828b00560c04084899502f21bfc376870b0e52034c00480b51aba0a841ce81e2821302dc3d487b3007a0cbc20c80970f9a0edc2cf819e8207014406e865109c600640078017076901460288109012901460a387bd012a1214007805102061f342ee85eb0bca0f741cb8706820719440a387bd087e006400780170f9a0ed4043804d00922a7434e86391a0d014608180191aaa051c3de8095090a1ebc05b82c500a210fc007801710021ea43d9803d0fa205bc51583fb08f21a04200841688f3013400c800f0092) (ReplayFast.packedGroup 6 0x19bc5e943138cde0c4a380c26515951976196865c8087010c67b46f985aa1e82373c4f317e51b6616a86f884ff065c13f46d7859e1c7a369c6bf13211b4615f89b28d9719fc60d43fb8d8e0fea364c0850dcd1b162498cb28c3311b465240dd8d9a0372293c5270da5164629386d6892f149c24b449d8a4e12720d0c5270341126e293849a8acb149c36c442f8a4e10ba291c5270a45148629385208aa31544385454b8a961c2a2a7c54f0e1515362a6870a8a93152438545538aa61c2a0ccc1990e1506760ce870a8307060c3854187830e1c2a0c4c1890e15143e287870a89b7136c38545418a821c2a0cdc19b0e15120e241870a8a8f151c385448b89161c2a244c4890e15125624a870a8a87150c385453f8a7e1c2a2a2c5450e1510a6214870a884b1094385442388461c2a29dc53b0e15145e28b870a8a33146438545138a261c2a288c5110e15145628a870a883f107c38544e989d21c2a20ec41d0e1514e6362870a89cf139c385418f831e1c2a0c9c1930e1513b6276870a89cb14e438544918da21c2a247c4910e1511b6272870a882b1b2c38544098d921c2a0cac1950e151016247870a81bb1afc36580dc84cb22f402382650aae22d42d288bc84cb1014204858880f705dc1638b21007e0bc41a0892100f61a34344853717d2159433383e51526175a03dc177058e00fc1788b211bae03345648341124208f426784c71b0a1bac1e4890713ba2a4c3c087770e721e240d282650c0601ec04b8bab0b22042c236850c880319a4511891316062002184c8890f9622f4200415797f2360a06fc415099e14da06ec3090e0221a406f8c650c321c0406f830910d2194406e880d0c8619dc59b846319c6220c1fc82e90d3604fc09e881b0db2055c13587ec901b1c04184886901be332c43180dd0eb2194468f8c111035186606e87590e020a3c184886901be1ff427986511996218c0e2881b1a3e19dc33c8b3715b201cc3f6813f027a099c30c47018e02203440b484782ee22fa380c309108e1c2c06e87590e0205dc45f88fe908f1c04586870b02ee03743ac880d11aa19442798847106a329c36c8d1f0bda19dc33c82e3187e0d0412f87ec908f1c0440688910e1605dc06e8759164200fc29e480d8e161c040bb80dd0eb222fa3f6c07309e624a4042808b1a7d1f9635285328eeb05dc177834104c62c8401f8dd7019a35345da47018e1603743ac87df0f261f9445587f6861303743f683090fee1d646cd44ff94d6131c2678d2d14090c26184836506ce1c0c44843098e161fb40bb80dd0eb22c8401f82f115920d04490823d161a1dd43318a6b060a0c2420b8c911b76131c267890b0bae2eac04b85b109fe042c072870f0e0218b23bac70b0fda05dc06e8759164200fc463880d0e161fb40bb80dd0eb200fc59082f115920d04490823d12162eac04b809f021614dc26384cf0cd2288c17c891310021dd42d884690c59203638587ed01ba1d6417882fd12411fb606e867f10d633943ac88590e16214c3ee86630f4610045648a6b1382131c1f587ed10ce20045fc8a7e9003345c2eb47ed8eb219fc6ce475985960b243ee470b8eb21c2c16587ec8e171d6438582c1108d1c2e3ac88610eb20aec406870b110a222c43e818d06a6216c2d0880103ca26fa445c0e71a8e370c0468cc306320372442c87d101a1c2c3ac82bb011605fc0748cc9110a20046e1896301b9221607481cd12ba31f418d80dc90fb1c2c3ac827310c30b2443047c984ea099c04647bf81ce28623d0c65503ce27c44aa4759901a1f243d087590fda22c443e8db50bf1094e0e9822d04a608042d380668eb31c2c3df8861135a22bc3ac87a090e7048c16e486594ee04fa42dc0111a691efe47387a10cfe306c458887d0f7e29b426cc4d91b66288a415c1b5045d0f5614483d48e2b36d451140898bf6022237cc1971701141e2ab80468007141417a8bcf1382175450787431a421c5437c8507073a20ac070800307070e0c68a482b873a2e742ff8ab31b8e26d2385c82b19bd0b46168870a905720ac47387a11afa29b241dc24b0c0520e616a818d06b507fe17a81fe8f9b301c04647bd82de020435a448581021aca145c48505151e8647487a10f7a21843e688390cf2137441d88e31056071426e86790ca2239c58c86951097171c4e48046907721844738b19167120e63de87a111d2218458c88e71072260c40648398cee32f42f58c31101920be4a180468fe31b3c538445985aa192c31e84590fe2048403088118b42166a3f8c63d0c9619540cb83190b351f5632a811e8f9b1e8447487bd0f991f4663089ab03c6035c58d47cd90c21f1447347c798f6012c5f847c58ca21b342f68c4d1a561a5a3dec2c9065a1e8447488e70f7a20ac177880d0f8a03743f687bf10fa22c429e47c589e632bc49788e28f7b20342f682e305920cd433c8677197a374c5f047a98bf606940d4858a8f43232c3de886114a623ac58687ed11d21ea46b1880d0f8a1f1c34b869b0c6618bc27084f5197a239c3028b550d6a17140b487a1064f095419347c790c220ac3e3864f144a238a3e4c8e30b4a239a3e3cd630d2d1f163de886111d21f144718a25115220aa3e2c5e511cd1ef63de88cb0f5223a447387c5108e183c40647c5819e25840dd898511c607144158c4d0986115c2d483771139))))) (q (q (q (ReplayFast.packedGroup 6 0x154a292c3cf083e153c0b485248ecb0bac3fa421b84361f5c162876493631244639447f891e11b430d4305892a11fa10dc305102a0b043cb87ff05d60c3c2fc8a31122626c410d8ddc860b03f45b2881301ba0c140cd87e785aa319a182c2c10f2e2d943fe830519c61f9a4f1c04711f5277604e817b0a65276e47d82d518e9275e1368654813b027429949d3866a204a049c06509260482048c091012614d204ec09d0a61273e248819b06b526fe1648305009106261678b190dae25740c489b98b2a0d524d3c2cf0502269c4d6c49106a9269e248895c933f03743e9869f143a269c4cf886b1306235434d8697098613b432788f30e0207144a3874f154e28024cfc99f134e287434f88910fa6329c34d869711aa130c276864f11e60ddc3808457039207042288c2b0c5218ac21a8970934f28742e385e50bda23cc41a81c5194e324c46a49a38846063c24a8552933f0b24160886b0c1e21424cec0dd0ac926463328687131b16c42d78b96930f0e746ae87088f8312443e04985873a155c1bb8b5714e630a42c489b502a609244dd875283db1bfc0f649819416011a077c0e71a8e03bc04641b7836e31244c0497d98922d9c3448a750d1a19941f4828f03fe20024b9c65108da1a524a0c66f15aa24945a6871915b901ee03d89408f530b2417182db06720cec5118a4f159208e40d388c7005624923d0c26f0c4901ee46882c905c61edc43a85a5119a155c1488a23182200ac0e088270b5222644b9807b13be235203dc2c90b4a2334608882714460b8c14887b710ea1a843d084d917f201ea3d0c2e3162a031c015855711a61e8433a8d590c3230ac0bb87a9067525ce40487b710ea05f438488d5017218b4330866911a6328c31b897292f70be402447a98f6e21d417b82f905f6210c32086590dc21ea435a497390121edc43a87e90e121b9405a884305f20a7a4b8c2e3028618b405c87510dc20b7c16e82430c811e860e288270986234c3db8875187a1a6c2e385f50aee21541f3849f09ae1db43b78be50dd602e4338862c8327064c046448989121e823f6c4db09d221523d0c4230a2a1e841fd87ed0aa1246e176891a92df023c46d41c7838e0de42bd49638d3e1ad24aec5a1033a1b5a4a8c35506ae06242ca494f8642165217ec2fd1709250602388d0920f145423b40a5846a08b4052815b82b6241a135c26b0c4924d60c4819d011924b60dc8b38924f17ac689491f859a24823b4c4d70dbe1da2442c6c11109245e21485508f8310a42a287c0921710a4312490784aa0232480c6570a2a1ada38bc4690e2d23165f285710c5a02e414846018f0a1802443c3eb0b5e175a442c6190d31121625d852282df05bc24247bf98c6221c09e440183722bec462801c8147028c100437f86fe1d0c1fa420394fa1a5a0dcc1b90802073c101440183aa06e2101c203110a19dc33c89f508f20f340dc81bb0c7219140e9881b05d23144515828f106e1f7415d87be84cb0994200415784ca055a47cc2651b0913fe13284fe90030994400404984ca012226cc26509b11c5613287148007099400141ff84ca07fa3abc2650ead23de1328d268b7b09942de422784ca089a2b4c2650ad1105e13284168a7b099429e48f584ca2672476c2651b0d06de13281b691d7099461148e984ca36d210cc2650431239e1328d7891cb099469048e384ca241a37ec2650df9236e1328a32919f09945d948cb84ca2b32463c2651679230e1328ba0917f0994485474784ca1d1a45ec26516a522e61328c9882f709940bd48ab84ca22aa45ac265189522c61328c26915309945fa48a184ca2bc244ec2651781222e1328bb490b709945de432f84ca0cba42cc26516f520461328b688ec70994596475584ca24d22ebc2650bad1c8e1328754879309941e446df84ca1b7a375c2650dd51bfe13287628ddb0994528442184ca1082320c2650dfd0fd61328a0e87e30994376439184ca1c8a1c3c26513b90ad620f85528407080c33c86770b4a2a12101c8591b2a06e40ea81cf079a18e43228203019e074c0dd85a503f60ad4418884d05d23142101c1b9037625840ea81cf079a074c31c864505260a5415d82cb133e080c06e82b583e20ad407387f2840706e40ea81cf079a216c34d83f109860ff450b82031b121faa0dcc88b0c82193c0dc8d97070e17c4509898705d220c21c3c6790cee1904327801d003e00541b482e90b0617cc54641b98cf219dc320864f0ada06e400e801f002a0da45708582837306e41c3888b0c9e190450985f10b060fb4165820314c10e1e0dc82c11ab5080e13f82028373190432785f10b060e441fa83ed070e284c445885913ea19e42d281b9186204f409f85df13d20d3c0c88351031a2554033884d0402076463041b98cc2190c3228641112609fc10181b90ff5080e31c8645102106e64d5830f18c2035416e82db03b2048c10181b9018a0f32449c80913661f5a445c5a510ce22162d2885913ea10b4468487d8cf219dc321801510c313bc23144799546007400f801508f1216e33c86771661216632786770cf20e3432188c308c512de25b8bc8897f12fc097480d8fb22c3440d47ed831202323d0c425033a15423c4c19b02351e06214859c815f153405785488eef1454359473988da1a6238fc4950336154a113c2eb044d003e196800e8e17) (q (ReplayFast.packedGroup 6 0x79c32a82d303ed0e2632a82d30db21e5408d434985a60d2437c820100c20ade2d08352854f1b3445141f383e6044416983530b42018454541f383e60d220f7c4af0a41041632983930cb5040e0238145020607ac08288dd054e1e940f782f7063a23f43378af50d5217ec1d585550c5a10cc468848f0db10a9e45181051ada23bc46e82b703d60b4c31b864b05120a1c010802300ba08040dd803503a220c4174829507122344294811106a60a9c08b43898f9610cc1bb80cb08a2204c26188e7032a04fa082c1eb05a6279c076895f050e25540108cc91025016602a886705aa024a02ac2c900b2234408288fb0ca20154236811505de281c42683890fe6123c23f83e311ba0f94451845f125e23bc66e830500410f9608288fb00aa016446883890fe604541648a1d08da123c4ea43e380aa016446883890fe6041447d846d0ca2158a1c4c11511121f2c29e411585c604543f9805911a2041447d805511121f2c1c48d770cf21ce459281a18cde06821c4c05911a2041447d805508da194444487cb0d3a1a6c3308b2503430bfc3d4411580aa0164468848f00b2234408288fb00aa11b416488890f96288c527875f134a35dc4b989df1649015608288fb00b2234408a81b900aa17a44e9405587121fcc0d0805510250686164805911a20b8c1c487f3022a35b42d388a307c6041447d87cb141e0f943e388dd0342288a1f2c7cb0592016446882e307121fcc08a8d6d0b4e228c1f18a0f020a23ec4268c810342237467e881287c72e1c0b8884d06761f1c0a88155178e23721c4c10511f604540dc82e300b22344164888902ee270c1a0823d102613cc17e8b110eea20c20d0c6f50e8615b40dd81c30ad6161468a405585920b8c08288fb022a06e402c88d109e62c444188cfd11ba0e2445180fd0ada1f2c1a0817102f2288c45a86f50e8622243e581bb037a070c492856b00aa10ec14883b9016a14b4238411591de0b2460883e311de281c4268831020a23ec02c88d105920cb444487cb102613cc4558a2311fa06ec0e481c10cea0cd46bb875f08821c1c5ea87c907ca176c5d78d93006610340f381a1022a08021f2c05911a2041447d82c9140e21344098a4f106219d419a8d770882127c32c82e30ca222243e586e50c9a1fcc2aa8177159218b44b883410dd21c1404b8bab08d2042a1f1c2e30cc2041447d805911a20f8c2e389d287c70b24477892f020a23ec02c88d11026189c33088ef066a35dc5d4870684bf16340a241058cd21f2c44482c905e2041412f838311dd0ed6462828e87071a1c2e4828f118a227212fc25f05e20996164828e84bf19a4390805911a2194c2b6810505e2222434484c3098e133c3438d6d04be1fcc2b188dd13220e7444e85d70e861bd40e1838284bf0bc41648687020a1a2426784c711121f2c1848dd71592033444386dd070e2df2082c265076a016446882f11112041434389c10cce199447e868d0e460f8c1f385a71146012c1d9839d11ba0886241843f0cae241a082c5c700b2234413286530ada0ed440984e704be1fcc17882c911121f2c5648291051e03341c982210dba1754082422189ce068c2af81a507ca1634202848311460e7446e410584be1fcc17882c900b20ed41328ac905220334147856d11121f2c43886dd124a1d343a2875d11ca08846e38667068232243448173118e03fc08284a30942106c125824708e20ee42c743938ca607541c9887687cb34dc22f43b584be1fcc4448d6d0e2a23ba1cac3e907ca0eca12fc25f00b22344273881284bf016446882650ca6097c451848f19ba186c22f85630cb6237418283951099061e0cc818701190e5644485bc860b18f41698d6d03ca0e7452e426585e20b2444487cb09b223ba12fc813031e0c141698a071099089e221836c80b30b2444487cb04be23ec17881b700b1017e266897c80b3097c48688fd140e213432c88fb161a1fcc699822711ba122c28a80ed08f6190c58687f3140e213411388dd01da097c48688fd0cb223ec699848b0a2a11ec3258abf0ace204c0c783950042046402c805f0b3e012c1da422784be23ec33482f1059222243e584330a5625f411380cb09a21324316856104c9159e12f8813121a23f45868dc30fe50e5612f88fb11121f2c0d182278cd20b2429580d1044e244a12fcb0d0fe60b2444487cb1472286c52188fd164a204c1ca88ef0ace20c4503884d05c6288c17e86e5189206ec5f288b505120a1c169825f1b8a00822b3c395144a23ba1cac2c91472286c5218b2511121f2c1ca82ef12da312425ec2ef059228ca1cac64f1472290c40988fd0cfe2c343f984491062281c2f484bd1622256442684c3150a288c2b381bb0b06169c1b8839505a62a5c6c98c6d0f162372521c449085928e65868449046606e40be4a3394460bf40de8925141e22d250dcb0d0fe6281447e88130592286c1778a330d2e1a64270892f189d28ce58687f3140a23f440982c91436193c50ecc1111dd286e4188a07109a28746bb8a1b0d2d2876503884d1062138434c8a1b8c6e1b92502cb0d089205f43058a050ada0bbc59786968e73194439c4a198c5e096e35986b70b3e096c6b44a139ac21a52507c26304c20fc2503c8890f9625ee16182e312f50e2e221838b06d92816328864f02f927d62a7854d084612624f8c4050846) (ReplayFast.packedGroup 6 0xb4c03c80510f1e202c035807100b606c2074c1cd01d106d60d988d9038a0084132885e83670084059885e83630b4c3ce41978042217c171802110be238407e88790f76044617f866f059222ac355870b118502ce2d2805480a3017403080510f1d021e16482d3102e021c47080ed0cbe259c3bc805d1992351c08b808b02d622da043c2c911221f4c07e8299073a021c52789cb1aba00ac0de86e10e121c3c5ab8a7302a60382043c0fd073a0b2444887d3149e272c6ae802b022101e6164804d01fa02cc144807912321f4c4488087149e272c015881702062384088c0e7034a1b744c2870882070a2416989e7088e079c07740e7945a30a42af86dc810f0b241448079123230444f9407980c2039c16980790d92045a03cc0610592039c14482d30cb2040c159404d809a008442b82c901ce0a241698079010e229c32c891905660184081c2e305ee3522043c28901ce24fc091802110ae19bc17f8b2880f3008442b80fd00f2229c44a817c80f3370c401406b84ce2f5a028c28712310136451802110ae03f449c85a5009a01443b380e9114e05f403c8087089a01aa074c28718fa0a0c48c40878042215c164886d0f5a24c4410827718fa229c17f808714450146026802110ae24e42d280fd00a2229c0be8079089a208413b80e9114a32442e38c6d100503a606e88210bda347440140879bba293a03cc2ef05e201ae4018821114a13cc06e8ae680a3008442b8051104209dc03582f1100622942f68c6c80d7008442b82c905a60174028882104ee08040f38087113607642ab858b0bf61964350886d0f5a03f403c889900d6047408b848f02d60e9c19d88a505ee03744b1406b913617ec41086590046155c43687ad01aa03a415482ab011a01ac01d8371071e0a3c2bb89bb0382171c11783f3020613dc238843b022210e41c880150a42229433d853912e5044643687ad093e12dc32883911149040e32c86bd0cf606d203cc1e70cb21a8403c80d5055626dc27b86bd0d72198411985391256229203cc2d300f1021e16980ed00f3332440140518042289442b404d8042215c0dd80510ece074402640518376008442b81cd009b2084177802104ca215a010c1fd004203b41f24021836200840fc80e705a607cc090818d009a07543c3404d80420b4c090818d00f204440fc80d5020607cc0dd804d0b52188c0fb880a809b008436c82d3024206340b5838903e607e407381b10d9e01e4088810300a209fc0cb8595009a0f0c209842f079e0f441e681d1010e14b43618537099a2052043c319010e084412e41b182220084081805104fe0b4c0cb859500f211240f98013036206cc0e782ad0b520e2436c83191826097404383d1073210bc1e142ad83e6073c0d8802104fe0b4c0cb8595020601341568617024219541a5825c855b07cc0e78103050a01320fbc1f71aae265a0fbc411114d044601082d3006b066c0904021806a106c010403580f2112415681f3039e044413f82d3032e1654081804d092a0d4c17b831d07562372010c11104fe0b4c0cb859500f2112408181f300420adc0ea8035077e125c214804c80431e3c13f80790206008406a8a73073a07da010c78f05a60abc17b831d0ef22bd44d38020806b00d443f42ad934e16a424b427f83e207ca0cbc31b0f5501e608181f305a607c403c82d10b52014413f82ad092624ec0cb83c306921b642d0842f079a0fbc52689ec8693040c168805109260f0c169893b0336109420e85a10692150c52689ed05620f641eb863708b507e616983fc832f0b4c49d85a703e607c40fc83710d9e06c422c8197063a33620cbc2d1020607cc0dd8469032e19542d0825d0bf6250c47988d90cde2db2234c2d3012511661698468855b24f403c427f80a200e446884930d8a11a436c83c307de10ba03cc1f303e207e408182d3055a1164257807903aa00d402683e50c4603b446a88c91aae066c4e781210b421f0435d407983e607c40fc810305a61e640d981cd039e279c02688c90c4623546ab819b139e12442d0860f085201e413f44af82060b4c14480e712be268446488d51aae269c46844598836116429284af0ef2188c010452d8cb20c7431182d30b7e0d6c290819a895f040c0f981cd039e013431184ae8a4b116420d810300962fc415681f30a4a1e3c0e681cf1052013446c8c5d11be1b34307880a8a4b0b4c23488d70205116615682d307ca11a408181f303aa013431181d108b212be4798835050a28546be88fe88b3040c0f981d5009a074401c802300962fc40fc81bb05a603f46ab87bb11b220a42ab8c5d0b86250c4e486510d9a21f41ba85c70b961a5433782e90e06116414a80b90a5221ec0888a270d5511a60cd848f02410ab60f98899083611a43b381d5055911a60f981cf0559106e07383e4855b07cc0fc82d3083618bc31e83e50a520ab408883528837040c0268623114e012c5f8889b03e607c416983d508361d9c4f682f70b421b6457a848e883707cc081804d0c46229c44f803903a2208462e88a50ca221f4366898310050ff64aa87d487cb0b4c4aa8655022d07f60fe81f280f301e41fe852487c7019424a811e87572bd447e41f383e61b5c4eb86f886930b4c1ad8beb0b2907de1ec83d7079a1d9c2d48a8483e70d240f381f305a603a42ca865505560d4a0f9c1f30692))) (q (q (ReplayFast.packedGroup 6 0x154c24184b905550ace23689350852153a155c9830ff10aa640e879b1066303c2fc8ddd146103160628833106203740d1860f0ff1031641881f1106a068c413832d0cc60aa42e38021128e0b3c023895310420acc414839d0556355c576856d0922076406242b383460b3c32f86ef13da26b40d1867f03aa20743cd8c0f08ca0e0c261810510590ab6248819509ce27c2155c81d073a26341ca85d70a0a11ba154c1f1106a0a0e33f8c0f138109d658c873884bb060409741f19062209c12e81f084cf1b1c1fd89350a9d07c60d1827f151a09d40f8883303aa099c416838d0bce17e423281bb098621da133c267008d09fe363867b17d9099e2ab81f11066068c0ea83df04cd09d60f881a30d8e0c740ea86310ca625944168605151a0f7c36387bd0aae20cc133cc0f0cd220743cd82910d0e172431680b90bf21194251880084bb209c0d186c70cb20c7433e86b70f7a259428d85fb1052099c329882d0aae0972133c65903460c74363867d0d6e144428d81f1106614742cc8c070966110460786690ff22edc2ef83bd0f66126a0f8c1a30d8e0c7435086751bbe0e944b285fb0c0a07c4416855704ce146c414825d972e0972133c6511aee2a34277869484cb076440281ea8473162411c858c84bb16a4410423984920782117cac917a2010a0f8c83501ba179465b8c551519068e40d879b05c6068c413860b101a008c117823903e2208211cc80d004610cc40d82c9104620743cd828f038205146248557122a18b433986710dda0dec38e422f905a169c41681a3104e2034011881b05c60b2440e879b104235b41478a4f1892034411c41a390360b8c164881d0f36068c3ec8023045e20cc132882d0b4e20846b6852b073a0a3c015825c84cb206c33482e3059220743cd838309b108be0d1822e84bb357411ccd7f01cd08be40d82c9045e20743cd88ab046720d432881f8845f1f64236848f134a1ce40dac0dd1061068e0d1881b05c60b2440e879b045e06d44e581c1006e0bdc17f88350cb219d436089730d6e14446bb403785922c5414880c7019a1ea433989c3067205cc4458751006d06d60d1822f08da206c41681b5105a0b8c164881d0f360a444e58ddd106a32bc41841b583720bdc17f88350cb21b044b986b70a2206d2117c1a310360b8c164881d0f3605dc4558341106a196458a89c305ee0bec33a879b106222fc06e846b1755068e40d88330cd20b8c164881d0f3617e40d18653105a0e0c47441a385c619a416486870b8e17e429587f9103a1e6c34484c3018e033411784d9105a1b741c981a3034e1dac16f844302461efa117c2c90d121a1c40e879b0706131c41686dd1ada06942af88870b15084632186770cf20e144308a8c83fb0e2c22e41f98cea20c435f8cb1139a1a5a0fbc46d080a25cc4a68d7683e714e448041f1930a359a0bdc4fb0cda2c9c634809d09c605ea0eac2cb0365073e0dc86970d3213840dac5e1178906ce01087d8832f123c3c4412d831e123c273854c823b102408e411f8922047649a835a8207192c31e8443087e03dc15940ef8906243a051c1d3014630ea076c5ad11c503a62e485cf1001031616782af06b603dc0ce80110036075c55440a98a26153a01cc03914e1021e28884db0a9d01be0cc8b8080b72c7458786ff0a1500de11c82d8804700dc076865f01521234011804b03d60b4c4b3895f018a0daa011c0370046021c14482d312be079c0374023810e00dc076865f01de12040b4808b05a6259c01183d70a461e1c6a3859e804700dc07682d300ba2eec0118037010e0bdc02d80e881df00dc3258635088e197c16980ed12ce190c1b780c580ba021c17b802300b62eec07440a985a600dc06280a881d30b2419d40c5806e03b41698ce91325022e04380370cbe03b4169848b0116264c4f381e703d603144ab808d07c605a40258abe818b01840cc811e811700dc24580ed05a633a2043c0370cbe03b416983d30c96021c245847b0236145c0cc8cc2810f022c01b80ed076e155c16982af03b2008c3e3856d0b160f4c325858d07362824246804d018a0ddc4dd8c47186613dc1b18b9b01fa05f432f86ef010e31044e381c10a3e245466188a100c23542062c03705a603b41db82af0f8e079c32f86ef12ce0312045c023006e03b41db87c705a60abc0f383d30c6e192432f86ef00b6259c04580c58f323324404408b811633241af873d05920da41ec83d7079a1df46988c491b022cec25e8cf10ed5022e059880e804700dc169865f01da259c01080230f220a244af86ef0152079c0f5848d009601ba011c0210f46016c07682d30046017408e848b091a121c42b885d018a021404581e71986093c10081bb03aa218c1bb8ab1052a271c47340c580420b4c0768cc90ff901be16980ed088e03bc0628c2d02c212ec096405b85c60b4c32f80ed12ce00841748ce31036040c697879080a3267450240378042217c17181970cb2008442f82d3006e006c14381e500a223746a585a2806f06d402d81b3032e19641698829006e0a241ea891900c209d407481f100dd03a6008839712760e62037c3d107ee01bc415403780b61b3c1b4882911ba016c01b83710366236413b80470aae24cc2bb405b832e196416988dd008e16a40da882901d2016c0f881d107aa1e3a02dc19701d2065c350802110be) (ReplayFast.packedGroup 6 0x2c640fb42ad854a20cc4108101054a20cc155c4f30ff10aa61ed8d76854b2abc0628819058220743cd82838cc627042e485cf051e29ac46285711b620fd200bc017104d07e62db85b483e32b7c3708af3141a25820efc4230aa106ce0628819103a1e6c4bd4137961a05f2053c4150e7100f616a80a7031a00f408d80eb01aa031440c82c1053e0bdc39b40a7831a00f408d80d50242031406080c510320b0414f82f7027604dc1a984f1014e06ca01ec493104200f426184f3039f119441941b58582242408b41b3806201da0d1c64f039d058e0b18484833f19a41758382831310fc241845e82032ab408040fb849226ec57283b90766014c2c380fa820320b401e87d9018a206416287f90ca20eb440e879b12f6206c3d88835061e31844d58b4f126e28bc1248829087e1b6c24181850202118c1b883b913762b920c2c2c518c209244d580d706520c344b081a5128217f43e840df8c6e2e3201ec03d106102de35a81690a4100f605b8829018a206401e865103f220d45b2848f082a1d7c6bb869a807b031440c881d0f3620cc01e882d0582303c12f879b018a206405b8829106600f441682c1181e0a3c06f883505220eb429c8025804a1fe206fc1c10cc627045fc857111d500f641982eb018a206416080b7105203f4224881d0f3600f41ce8c510522357401581b2816f02dc32985628173037449640b79062121c1d6818501be11741b88c1d072e00cc05c80b70312067c0c687f8833f0b5409040b9875a121c06f8833131e11741b880c510320b04317843f0172104c1d9839b08ee145436d8834830b121c22e83cf075a037c4198487087e0dc460e83f707da269422f862f017202dc4188189030a16ac37180eb009616640cf8624830b06240d18523030a058c09c87f88347147c60386d9011906260628819058220cc40e879b1036322c29589bf0ff2009441a40b7818a206421f8487105a037c419845f058218bc4d28449103a1e6c0d1818909ee20c417586c7051e2fe41c180b71036189c3148049048e0a920c4c0c510320b0421f83ad0b561b8c06a804b053e0bdc0c48830834716444fe87f88313020435e40b9831202e40da854a8173031440c84f70a2a20d43318b730171062606288190a92154c27b8515033620d45ba881a81bf121c21f8a4b0ff102e60c4881a816f070406288190582209c40e879b017202dc06f82908173031440c82c1075a0a8406a8047009630a40d18828816f031440c82c1103a1e6c148802b191e00f4416815903820e0c5f286670722055a012c0471042031440c82c1051e00940158017104e20743cd804b03e220a432b80b701be077c14187d90e12158c24380b50172194c22e890f0dc60a7c416815906e203ac27b82f704de20e440d8557054b18b433385770b9e1a0437688b90a650a0e01580c510320b0440e879b018e1b7412fc6690705037e160828f0056323c1508709124a03fc06f806f11f21a1c2ae85af0b1502de0e080b683e300ac0628819103a1e6c676839d1aba06ce38481a501cd009601580c510320b0400b8827103a1e6c2738539008e0094410804b03660bdc14e829f034a035405a81a30e1233b44144025818a20641608024836700ac41381f104be26940d281a9120206ca012c53909ce19fc06282ad1346206c01287d884bf209c0628819103a1e6c0f889a5120220a4676898683e3031440c8483091e20a467687d8836728b441441a38cae03ba00bc017018a2064160867f106206cc0f8883508ca112c2668539181e0a3c0d281a9053a18b40d182f70cc21ef20f8c1f1002d0936225862c83e3031440c82c10cfe20743cd8c0f03ab32ec2fc41b38366134423241b3802e032c40e80d10f36249403784650896132431683f50b62244a0d1c0cb01a21e6c22584d109920e1c6d1406f8cca199c1fa4017802e248c418806f106a005c141406f818a20640d9882908660754037893503360fec3ec84f7138901be0d988290a721124062881900de1f6450b84c317ee27d2037c1d5050214e416a835b0b3a01bc24a81a283ab19fc0628819103625dc54c41b38a72005c28a81b3101a122c5fd84c30a9a06d60c787f8836714e424481a39042005c1a380b78b4a20b200bc1a3106216a405b8449036a005c40e81b30bae15b40be881b0fb20b544a3883113de2664248819b06b902de05b84cd103a1e6c00b81b3133228dc50b83f50bae0ddc1be856f086e1d244108925073e097c062881903ba051205bc0b70d0228d205bc81d106a005c0d983f50bae15b440e879b016e20844f78a3b140610dc5f240b7818a20644188539103a02dc2ab85bd103612243168433105106d60d18017106206cc40e85d7018a206416285a9152220820d1c5c9155d03160d182cf018906ce2688b1e81e706e45ed40c5818a03cc0d185a103221fe2079c1a30dae068c062831d106a0bdc41886cd01e50626248883081e7068c0ea82a8818b1fe40d181b31066057441a81d5018a07c43ec80cf036a0abc06a810702d60d4c1ab818901e634f20dac1a3036a0d541ab824d0bbd07c601081a28367068c0ea80c505d60a4406781b2818b209c0f880c512a620d40d1866f0b420c6c18c82f703aa0aa4418859901ba0aac4c586ab1ace20a427b804b087e197c24082a50ff2177c1ae42ab81ba11b449a84290566)) (q (ReplayFast.packedGroup 6 0x19020f4c5c1002d076e1ce8b7116ad074e13d8016839f167c35b41cb849e1ad20d1c2d50346195418f8dce838f0f0403341bf85960b043eb80210ff5068e1ab894f06b9045e21f811682b30cb40ac8011002e060e17489b282bb0b3c0ae81830327267c40b4183859e057447e415983720b3c13981d30be62c4461d81350c39055e2ab81c70aae15ec1ce89b518520e742ab8589049206fc014839d0aae2e6c2c48577076626ec2e9885903961bf20aac5571736112430589848143120c37140998aae2e6c1f8872908421dec3aa85cb139206fc0f08c290b1617f42864029805209842ab813d05920bbc19c402983060dd41bb83610aae2e6c01485890b160ebc1d881550e4e024429b814f02ae135c164876f0dd6172c4e481bf03c2064c0eb822502b2028404c8640832702444ca8b8704c619020abc5d105e627843a381bf03c1053e0a7853682ab155c5cd818306c20ddc1ba8157005216241d781550c5a064c37f85cb123905563b081550dfe199433584d70a6e14c40b888b91905064e25484a30a61055625584a50a6100a62ab8b9b00520f1c164815502e205e43a984fb0cda2c020aac155067e075c19d415985ca0cf20aac155078e155c5cd81590ea61a943518db10a6505662ab84fd0a6612946d84155985610640a7c4a10a6900a61728028813305541818535075e08e2048c17102f21902014c18306c20dd40ac83770aae2e6c0c985cb0aae2e6c0c1836106ee0dd40ac81930b7217f40ab8379139206fc04886fb0ec2135c6158029013205c40a78532813330ac5cd83610dc217f421083f10ef61ca428685330a620cdc19983af04720a7c05e81f881232e6c393877303461434320809104c605e420c80990141068e0b881a304720ebc29a814f82aa053c16c41a385862e1a0c9c6ff0dd6064c3c1876f04c6180c26b81db0ea9056610a856d0ba2302c179868502b207b20abc18306ea0d842ab8b9b073a30a42c484f90492068c2e8874705e627240ab81bf0e5208e20d1c5571736060c1b0837706ea0e742c484f9185209240f485cb139206fc1bc82050a02073c12486411856135c3b681a3124908161ce882508ea10ec37080430586240c14d8ccf0c8107a637f86eb0dda1e0c3b788b90c06135c3f28c2083af088c10f89c8839f068c37041cb88e6054c41241a3887607e20c9c6ff0dd61bb43c1876f1172180c26b833d1856233a0c1c557038a15ea0b1c4c508a105362288437086a238a09ec24b15ed04be12381e0825b08e468a86f70e5502de30280b716a9045e24186da820306e42768b1080b323b412c81c3051d004e0c181928023004c00880590202215a084c66f061e0b72080c2a70465016600984f300b202e44c1405984ea004c00b86cd0b4e23bc02c85930fe501660c680588173194432186770cf20e1423140838fee2d943f540778d9a0b041658843050a1fa2009c1cb0023005c008801310ba01dc42180830c1d01de03b80838d9a234203bc07705aa1fa405c84e109ea215404180bb8cee1eba05cc07705aa1fa407980838b26233203bc7b710ea18445c882f70b3a2354018819506ba0a0446840318cde0ba44d582dd040a1aac57e828f017612b40e187508027217400982cb0fd1004e01082c110850046008801302020aec1d68031153e183c36682cb0fe500c632884f319fa27f40c680210276030455c811700ba01dc1fc808308c6190c19a401380220aec32884f3075a219c06e80b910c60b043ac8837004600c40238d5710d61a7c3698a9d1b862cd461484410e0e2f540ec839704de004c3f840318ca213cc096818f091e11fc5108cc719e5006e1e382070ce20b7c16d814d0ea1004610887b10346194427983ad046600c419a86430c7206e433c89a508c6307409f813d13fa06042ef8191069e0d440b189e9093612fc24080110036012c03381d703d20802018c3ad010600c42c084f31b7a2bec328870708c6100400f836c8107194427983f707fe220c22e89fd04b900c61d682330d9a17dc32884f3039e118c22e843f0886126c4fe818d027600c403b8083025d00c60c6813b0bee00c44f48108839f0eb427981ce8467194427980f30d3636ac4c14211834613cc1088233130609d606e886684672cdc33a83f7133a1a6a108c65109e61c1c23186431a85068e08081a31306105443341b385d20a420d1c1b910c6304400b41018ca213cc58c82750c8619dc33c8101003e007400a865a820313cc34d86511105005e4a9882104661fe400b8101104d005e00b80cf04661fe44a988210366206c41886cd034620b415285c7007b30d434d4017846606cc40d87d90422254c11987f90366206c01e88271042005c0d1882d13de102a152c0cf068d0406279810084bb10fc24d4233981e005a076c1c101d900961878024818b208c06789f703822cac064822911c5009606782c1053e0ca4149822915fe035c0e088e30cd61aac0c286a8802f03144198025002d03160d9881b10621b344a387f9018a20641608025104e06cc40d874f13661f62108c6cd106107de6bb8696806b125401a40fb86e203ea0e7cc1d072e04f409f801104b9009641885a9018a20641608291042220cc0fb88350366206c41886c7004a130c0e78211846607de152883305560ab415288330ca2031440c81b310360844524882916ca) (ReplayFast.packedGroup 6 0x9c47d80550596219c2ef8195032219a418480950fe60b2c02a886704da009444487cb002e0bac2fc846512262f0c56484cf0b8e20041d08bf904a623ba013c0550d4200944338b130bbe0c7c3084025812a1fcc15d8113059e21340af88d1049223ec0138345069e177c0ca80250cea02ec34d80f30d3223bc31789f70c1a1adc0e28ae309ee146c56888dc804b23ec06788890f9623f40d98017004a06e44774027849223ec08980950fe6057c46880cf059e213415d88890f9606cc00b829304c223f44d58c61169e24dc06b81a5030a1b744778027005e0404574810c84c30aec08980950fe6057c46880cf0366005c12488fb0d860064089824911f602543f9815f11a20b3c42682bb0b3a02ec079813f11de01b400b80c585d222b205dc8890f96130c27684f509c22a142d680bb018a23ba124c0950fe6057c46880cf171506ae17a8a2b17860a440de80c710e2239402c415f8892044c167884d065a057c0088b890ca20854139866f061e06ac130834f11ba1aac12483350cee19e454281fb143d092627b843f042a1944279867f0bd22ccc3da8129025612d4524875a83570d246bb833e82bf23ec17582bb012a1fcc44487cb02be005c0cbca2b036615a40de81c313fd057e08982eb059e213404a87f3111209cc0af84e7032a04fc09d840d00e6048c2dd819711ba10fc241818908ba194c1b8839711de0a2c4748942832f210408482f711fa10241ac415f822609cc10a82eb0cd20b3c426832d057602543f988890f9628ac1488689178606ec06384c3099e0c3465d891311fa171c4088801074208b44f582f70b5a2fe454288ef0856194c6b685a708be0f74643849a812b025416a811380aa219a04ac05510ce063408988fb012a2c64276874f06ae04ec0b08594812b044c47d805510ce0cf447e8021109a0b0444487cb012a00c61878030812b01544338021109a057c08982c111f60cf447e8b6511ba376c451848711a2063407e88890f96005c45782f7036a0a7c14e8691009e19bc5a78afd126e092452382e1035616e457282090e5e02541e4411380aa219c010884d031a057c33f835f002e251c457874f05ee06d432e811300c223442ce8527032d0d7e02a886700422134160815f01fa22243e582f503fe0a444688493090e24c414788a311ba23bc0e181bd0e1216146ae415f80aa219c0c686d90236057c090435183fe0d3632e801682bf017402a88670042213416080d5031a0a7c17b88af06a62f740af8594869319e4660433f98621a5c33b867915090cf636181a284970924125829c866f008c41b4333887e120c32b851508f50c9e3eb80db10150c2e53b87fd1346215a041c333066e005c0418651064e0c2a041c337002e1fcc18187db061e19bc13e86a101060ccc36685ed0d2e18d454f8a69126e13dc19e433786060ba419b433d84fa127418187db0d42020c4d580d507750cce19987d6866f2a7c497433393b21fcc36685728113318435481d901110c2e6228d1085cb0b943ee43038fe60c0c3ee86cd06150c9e36687f28617183c3eb430385ca010e3fb87f30d7e16a402187e2855716841aa427d8fe6105413e869b04aa1fdc15587dd189a005c07987ef04df071442542558cea105413e83030bba18144ba86330c5e17145aa86b504aa1464046826f12150c0e13e8303060f18bc6584303882a19d413e83030d66184c34d4303882a13dc28a85110a321fac67d85eb04f61fa42198303010216a441287e28607107c3d0427d89da1f5a10cc2f905860b9c19d88b3013608620fac2ef051d010e585830706061fd4021804703ea1f7401480170bda19d432c86b50bf628a41ce87eb04fa0d32183c3030fea010c02381f50fba00a400b85ed0cea167c13ec27d0fae0cd403682350fd206ec623430380861e4c3ef8307063a0c0a183c0430f261f7c48985c70ba2005c3eb840706071d640cf411d89861172021c659008e0c2c183867b0cfa33ec20f80430fea0c0c23287dd09860474133430b863a0c0c3ee43078d6a24042fd82050fd50c0e02182b98fea1e4c3ef82c905e21362021c0470aae196435082990f261f7c33a81f50fba0ae44b987e906ee26143f585151202271c2bd8c4105921acc17b81c10bf6162c1718d7300850ae6023827f8b8e17b448e8016840b0e7451441f58cea011c32c831d1bbe09fc3c685fb03ea33ec28d84b30fd632bc1ce8a290fdd07d62f58c310fad047613f804709ee145428885190fd633ec2cc841f023a1fbc2f38625040a0c0a08ec39d063a155c18182b903ea079c08e43038bf62e5a172c7df0f260b4216cc2b30cc613fc47b88b906810aae19682ab0eb20b62155c2ab12f10b6615587f50cc61e4c3ef82b305fe230c35542b38cc630341838b5885570acc4ec82ab0bd61fca155c73308da0aac34d42d185c6044215bc41516710ace3f980a70e650ab65888016855710543f942a786160a7412082d8850b2b9c00b427b8ca213bc54e427585d60c3c33182dc84c328545b28b1884bb09ec2f680a506a9093e211871e848f007c00a801d06d508ce58687ee844b1fac58688c8837306e44a24223844613a42754223967613b4403421f85aa066c204835a84230e743138629154228b2103c2f3178629543a384cf18290816315882483f318c431985e3064e17120f6cc69013a)))) (q (q (ReplayFast.packedGroup 6 0x1ff416482f10f2e1ffc55b880f057a1f5c62c8bc30526130c05a8681076902d655b880f0ffa0bc45fc82491af6155c00788090ffe1e5c2bc80d90aee1a1c5f2837106fe18a405a845d075a121c0ed880a814b2adc40787fd00ea0bc45fc8d7b0aae003c3ff80a5016e15dc34683e70e4502de03a80a5156e203c3fe82c905e22fe46bd8557001e1ffc2e788130e461bb437f8a6b0d121cb439d8783102e315c330809b0a72070417b826d120216a414c8210814b1ff41788ab7101e35ec2ab86671b621a2203ac81300ea1fec0078809102a19443fe82c91af61ffc3cb82e300d203740a9881718aa1a7c54e81850cb2331455e80b705ee1f1c052833a80eb01d43fe42498ffa0906164852a83c7270433186a914ca128444341db9a7611ca0dbc28b07e10616360897282a7068416840a582ee1f5a03ec41f0491016e17c829d03c601f41538241024a19cc16d400f9af6003c671800f0ffa016c03ac7ff0f2e25ea02dc97f014a205403a87fb001e1ff458687d70046200c02d800f0ffa0b24224860b102e1fec32c80a5102a28e458687ff0f2e10cc69d882503b629cc280855f12920a4202dc00f0ffa1124305897f001e1ff458687d70ff6008c21980a5102a205c360865914721ffc3cb88031a7620940ed8a7302a6157c2ae894900b5029600787fd1222003c3fe82f1014a25aa0adc2c9036d0296340800f0ffa1e5c00bc4c909a20b2429580cb01a20e1c126400f837e005c40a84491b5a19a4449892b033602940078812814b06fc6d688150ffe1e5c0db407581ba204a00bcab71026203c03a87d7014a0b3c36682cb13ee06ec0e2801703d10296409880f0ff60b0405280f39822052a052c4c3101e204c03a87d7019e115c1bb89d080eb0a04366802105aa1fec1608c1100d2052c0c2833d06ba0cac0ad80a501e6019c03a4193835222f436e40ff9a1a2e642308529183a023a013c9f9004e064c47f88910fa60b2c1758ac905262f942fc40278b4a23cc0c988ff004e21ac4488714804f009c0b589b1032623fc4d3885105d60b2c01382f7053e03fc17641838aa6153c2878498804f009c1758059832623fa013c2cb0306064c47f8ac9081e2f0c44887d3004e244c23285f9099e20042e489f8804f01645e78259004e22720c1c18311aa08b616589b2830727e4184886b0922164c11688ff102e139c0ca818305ee19a456d43099122205c4cf871511fd0bb61658290857b2b246dc829391623164037428b85e62a4a13dc43d07e909e63508c5504f6097213bc7e3161a2262139c7930f3e00843d1409b8aae0ce419d8be701362f8a136c83b025e162a12ec01f04b90846401880b0ff6155c5cd821111d509ae32785f109d225d2134c4db1545085610a88cc84c30aa464f425d803a005415e87b883fb07f422f42338aae076a10ac23310c5005e12e801683f307e400b4011842a0042035c06b002d094e10a8c0e849309ac00b40a5814a005a11ac6e5002d08c63e48016845b1f1400b422b988a005a007c00f002d085e10b80168033006400b420f99e2005a106cc6b002d082e10a88c083a3364c00b41cd9aea005a0e3cd59002d06e610a89768367109c00b41ad8bde005a0cbc20f002d061652b801683072dbc00b415f911e005a0acc269002d052e6268016821b06b400b406d80da005a084c20d002d040e105801680e301c400b410184e6005a07dc929002d03ce118801680e701cc00b40a38bea005a04ac22d002d023e11a801680d317b400b406783a2005a027c1cd002d00ce13b8016805f195c3bb4025804a204a013c5d504b201ba012c113065a009404a87f3005e23ec0138195163213b4079835d11de164c4a34027812a1fcc165802711fa00bc47d832d004a22243e58afd006621341878c61169e24dc34881d9009e06ec08082e9051a005c4a38185040223bc59185a701460e84033404f96ca23741658c6111121f2c147829305d2033c00b88d10dce13cc328843f135223bc23180fb114500ce04a87f3059600bc47d832d004a183c0ac88ef1822005c4a380330526033c46884f30ca204340b585df069625540f3810301aa118c0858371009e250c100899b00fe0a24367403380660cb404a87f30596009c47e802f11f605644778c11128e005c307802503760a3404783530c3a0bdc2d0831b06321a4c3478b3315ea01b413c88dd04560a1c32f844500d1023e0b58a3f0bbd00ce04a87f30596009c47e802f11f605644778c11002e2bf401288890f960a4456489b30e160a3c46881bb1bba2f94279865105ee0fc40868103011e177c231845f00d600cc0e3402f812a1fcc01388fd004a22243e5815f05d600bc5158bc314d6130c08080bb109a005c303810c82030b2c14880c7019a0c3c084814b14221d42017c02502be00bc19680950fe60654080894706b9057e013867f0a4e065401788d109ce23f404a87f3004a0bac080810d109a04ec091810882030b2c4448100821b0cb400b894706a604fc03685a0805f025439887f2804f009404a87f3004e00bc4688b0d10ce0b2c08681830c75043635088890f9628541a888fa805f044c3d8802f11f50406176866912361a242e685d51802129c39140bb85960bb40cb402f805e0bb404a87f311121f2c1658196805f0cb40138025002e251c1a9859d00da2192013c0950fe6) (q (ReplayFast.packedGroup 6 0x27dc008402f803e004c20a82670f0202b200fc14909b6050200ac013002a10540d14015802619d40c2841504aa00bc00a893500c616a400f406384aa00bc20a8013002a24d40438149028100be33a80130292105420f8429084616741d281f3005e14ec26d811f1bbe2ec467687a6805f004c214859d0cea105454e80ad0c5e14643e6401f84ce154c28a8498802b09c456040138cea1054009802f030a0054274826b083e296c15a8085023a063c28a85fb0102061c2d48215036a155c350801f0f4621744c2885e803f2e5c1124015815e19d401781850026052420a8aa3003e005400e825d10aa0da41b5816109ee145428c8cbf02de2a74317806317622d5c02340638846063c031416f808e052405780131546097400e801f002a0da41b581610a3214ec20a8675005e05bc0c780631762061442a851503b632fa0c7c609039618920b7c1610a7600bc28c84150d5e1e820b0c149015e02140a0c67f0445021601780130cea105404240af805e004c33a84150a22136c042c54d015e286454e402f805e01a40e280470b8e2724017c5eb0bca004c0a48675082a33d428884db0a9a02bc183825a8027052433a84150026145428884e5167200bc2f58069166a32fc12e8495091e2ec4493818f008d00be00984e5082a1a6a009c1490cea10540b78013083e10a4211853f16720214017848b028202b418386b30bf618543048a9d011a18d40b084c1197e081467a418f831e33d2056c6750d6e1ae4317861512e9021632c81ce805f105433a80130a7e151405685fb005e0212056c4150cea004c29f8b3902de108c025841f029202b44318aa310ae155c5cb831710bd02b633a841502de004c211804b0a7e107c0a4825d062e004c20a86750a7e1514042c9f50c3e0612009c415029219fc0ef86750026105435b86b90c5e15043098974802710540a480ad010a06fc0eb80130a9d06fe0568415029219fc0df8b0d04fa06640efc54f010e088a0edc2330b4a33d20dfc0ad029210540df848f03321fb42a741bf829210540df82790fda1a6a0dfc0ad010a10540a485eb04ba021c009c013001d02b633a8415015a1ce40a640ad829219fc05684db044502b620a80ad161a09f403c854e815b167c17b8675082a05bc0a48837037e218c0eb854f04b602b432b86b10c4a217c2e3884104fa1254505885683af136c2748aa2837f052433a8415056e09ac13441498cea105430285dd0292080a0dac27710ad063e1bb8156829b01ec42e41498bba181420a85190f4214642ee8675082a14ec2148a9d011a18cc3178da4823f136c2748cbe823b10542f584e90c4a0ad452d81cb0b2d04161b18ba310f103ce1858866816b0bcc16c40758ada005c224813700ea215c2b68449026e256a03ac3770ada112409b87a310a607144e38c470afe280c2bd85cb0ba603443ab86270ab6053425089250d4e31a430040598b662b52013c3710239005e00b802680230bbc0084017802e0164012849100e9005e012805900f2005c3f3886a80eb21ac00bc01711221f4c4bd406180c206d202cc02500ea0162008c011001d01d600b82c111221f4c0cf89f2802f27cc00b80b511fe01d443582c911221f4c0cf40d9808e009205bc5a50049005e00b80b5801e267c0124017802e009a045c4e7001d01e60c7800e802f2144010886b11fe02d447985a711fe2144010886b016a23cc334808b05d61f4c4538d6d0d12130c00b868711aa171c247865308be01e41828104816b0b2417588910fa6136204fc1870242046c030879480eb214401080278fee009c0124029832a003e409807500522054366800f1012194404f86970d321774662409f80522054366800f101219dc5d68cc50a5d01d63cb87ff00ea2adc407809f102e02961758282813f027c55b880f00ea1ffc3cb819f156e203c03a8029001e202440a80a5198a03ca052c675001e202432880290d8e2adc4078075182208aa04fc0750052003c40480a50ff6027c17b831f0b3a24d414f80d5016a0ccc19340b5891e0b54681409f80520a0405287fb043e027c27b851510160c9c23a85a91a76011a04fc0290d8e2adc407800f10120fec35c89350bf60204514809f101634ec20281de814b00a40528659063a0b3c08f8c79182502961408028813f0884244804a8133082416f4075837e00a63fe82c90ffa2adc407809f102e01d460588150052204c20a80b5001e202404c86ab0cc21ce204ccd7b013e205c05b85ff005202940b587fd156e203c03a8c0b102a204c20a800f0c3220244f888030ffe13dc0a4854d0906123c40587d70436055c282817306ea026205bc029014a05ac3fe8ab7101e027c40b8075181620546bd8813082a003c30c880913e2200c05a85570d5a2e5c27b880b0906153205ac7fd013e0bfc40b40a58ffa02946718340814b1ff455b880f013e205c03a8d7b03ae15f2014cab7101e35ec3fe802900e9027e03a8ab7101e35ec3fe809f005300a44c4409f813e01d455b880f0ffa003c40480a5102a194433a8884814b0bcc53c409f8986027c03a8ab7101e24746bd409f902601d455b880f001e20242e385d1102a194454e4075956e203c6bd85570ffa1ffc3cb82c900ea0bc45fc80a505262f0c62c87290dda1bfc39d8783016a29ac14781c1013604f413688b910b614dc04f832e816b) (ReplayFast.packedGroup 6 0x4c6098800e83471a842b241a18d42149a0cdc6a10a45005e35e8016832b1acc00b41938d6e005a0c7c6b5002d062635c8016830f146400b417d8812005a0bbc321002d05be18f801682db0c8c00b4163864a005a0adc51b002d054618e8016829b182400b413f8c0a005a040c081002d04de3638016824b1afc00b41158cfa005a085c67b002d041632b801681cf196400b40e58cea005a071c4e303d9006e1e2801a80930b0c02440e185e6056a066c2bf035502de1b38192813f0b4c04f40b386c20dfa04ec43502c5026e33186a8812f0b2c54840518592014203bc07700ad024601b8cd280f70b8c6404055859a015202dc1370065015e019885c80ab0b1441b405185820cda027c24515ad00de0598036807f144400b4037806e00fc1638c10807f22043e1853d006f2c3416382e3009e015c01b87c3110223c401f8ac90cd22c545278a2308ca244c06686dd07d6069c16f84a709a6049438d8770807f013c02b803711e20b1c3e182e31102375c0668ac902ee0d04490823d178619a417e8a2305f21b740b781a70352025c5d582df0c5a1c5c0854037809e015c01f888d0f9e0b1c1718291019a031c58a8a2303821b8401b870f0e4e0be417d81e11196222c1a0809700aa042c07285a9111a1f3c45280e7008d013e0078b0d006603f4196801700b601ec273809100a2013c33c8479014601cc0be813f0a8e354a048c03f0f9e22340d0407b802e0b1c423405b91021f0c0d0801680af2c3401980fd0cea014602d84dd00a2015a02dc05b04ba028c27780578ca2015c34a405b8552194434b805781ba0452028c0690229013e33b82a9066a00cc02084ed085a2c9434d404180660b2402b8051009e288c02081c500b62d0c44084c302d9016e01982ef189225b45a084bc8083288c027803300ae014451c80410592053403d805b0a66027456f817101221e7c17180b717ca1cd41f8802505f6026c02340b79ade073401240918a6605c456f8531013a2c345a080b71b02038414e830101220fc43a0871117ca038c5558a9707c20e02070c171016e06940f88091060235ca05bcb0d051a0cc4229829d053e348c0d281f10e1d016e02d805680f700cc02880e11685016e01980e100a1013e5118057059201040dd815100f600cc586805106060a6451c800f0046013c2338d39136e041405b84c3142e25240e0805a816f00cc05b805082a301ec019805102e214cc070c4c3016f071c012407b80662c3418182ef01c202dc0b8833b02a201ea070cd39004502de5868303016e0d8c5d18022816f0bbc624896d161a0c0c14c81f5037a1b8438780e100f726dc0114057804a053401982c91836272c52782fd1892360402b404185920534020405194720cb40288016808313dc020405b9b860b4c01182350c9218dc02d877d00ba074403d405b855a3014107404180660b8c3058017149e360462482fd13960094020805780ae22343e782e3161a07045f2800d0e321cd439580b7109e0be404d805a816f22343e787f50532008c4a480470b5210cc67f84728083272c0dd82e31b0231240078b0d147203740c3892f031232bc2618b43097a010405b41898f86220425e418780d2071c0e682030c5e182430286b70796084c17b8559012905b66578024829b34cc01940b7808a1e4c5a08a73004500ce05b803280f701ac0d84033919a2894466807b0fd20364012814d002e061c019816d108500ce019855705a6008c027879900ba019c10085a903b228b444c404f8cb20b4c027828703ca31f460f8230830f00940a6801702da210c169865900460a241ea891903b230a400781b3113105b643a87b712f501ee0a6801702da234c01286bf00f505b601f88cc829b05b40a680b7181623320b6c16d029905f60518c3082e7004c012414d829a0cb466b414d85fe05cc48f832d029a1a840b982a30ac905ce196814d135e234a0b6c67f030e05f417382ff10ea1edc19d82b302e605b445f8c8882fb19bc173868905fe21d40be856d03c5061e196814d0d421b5416682a2830b14e400b416f858e06dc45f403f807e0d841b3857716061a04520403f82de0b1c1788177007e0af20c1c6630c5905be38a81618cd22c0a0a4cbf90d121a1c2e785711b621c8a0a0c515002d04ae0078129031a198c010884905820b54477828118ea1d3c17b849116ca2f3446c88cd14d610fc24384c314d218bc2b14129802e068c36388ee823f191451e411d989e1a5a08cc021109103063e1888106ba0aec1a840af8502124400f40ad81820462054c13f001d029e270800e8113221c64840878cc62db2042c63d0c8e19bc044407585d60754518401581160622009c00f002a105426d8013032a01d4211854f097604ea03ac415002a136c33c80130d3218d431781950d3601d404281830852188409d8359097604a409585a113ea03d46b5848080eb004c0cd82d50026005426d84150d360d742cc86210151004e20a80150cf21ce420a801509b624b40098017005e01d409b807a810b005433c80a680eb217403a8284805f218c09b88cc802b0054007841509da31c200ac015082a19fc111869a803f066c5414015808e09fc5704013882a052400980150b8e17ac034801f005e1464288859915c20714042827d0336093c3d98bb118b622b46498010810b0714031c2cb051e))) (q (q (ReplayFast.packedGroup 6 0x23bc5a389f1056a153460e83970282003c02e80ac80c30634477813705aa0a041ad805985ee01840bb403f919a00ce01888f1005622043e181fe805700ac01b87ef006600c447888810f8600fc0b288490046198c17180870d122f0c044403f80b200ac01b87ef00ca062c0bf808d007e05b451181bb1986043c0354065805600dc3f780330082016401f8065005600cc02088ef00b200c44788669006e1fbc17188810d122f0c2678093008e244444f898d0bad019668788d880b300ac01b87ef05a600fe01880648057218c08c803111e200fc3318863006622043e1805905d603e40c6819103021fbc0468237034228ac34482911786133c01581f1018e244c11780b7110e162c02340f9806223c4431803f01f2130c054813b00da048c13a88490b42028a07cc03111e203461758a6a80b300fc431803111e222043e18059031a1fbc1758a2b052207c442482cf03b100fe43181ed10c600c4478803f05760bac0ec8849057e04ac3f7403f90c601640c88181011a05640bb818d0fde00c447882eb007e28ac0dd89130b8e023c04a813100e601c408482570206076c67a811f03121df40c7815b0c7e03e449f4059806223c4175866911021f0c06887ef14561a24148802b0986031c09d812312260b7416f8243034e0162068c03111e20bac0958862807f23340198031159e23c2019c8810f8600fc0a98b47006502ae1698b810b35028e0808aba807f07ac019c8810f86028c01b87ef00f200cc045848f036a15342a989a507da02ac068884902a600fc67a80e7031e04fc47740ab814600dc3f780790066022c247854d0aa622043e180d11092054c0b48079007e05b4046806d01562ad400740d1806223c40a780a28067028c01888f1006619a408b8849006e1fbc164803111e20b8c3e18023086618b4120868901a2032c26484d1016e0a3a08bc031029e23c2051c8630052006443180a312ba2122051c86300520474466808b01460bdc16088ef13e203d43f78841022e236207ac08b091e03d208ec86300620d3447840a385ee00c447882eb0cd205dc43981be8063028c01888630396010433f811101ca19440eb811c81470374477403180621b3447740318062212416786d7032206042d089b88063028c09481cb058222043e1803081470b040d4819702020aa405181cd19ea1fbc0eb8c42825304a4466819703ae313a094c12902ba2122094c1290fde1b440d4c2e9165e065e0cb8651039d065e47781d1119a06a42d688810f861fbc63f88ef00262fbc0cb89fb037a070c0648aff08ae238c1b98d4e832f23bc46687ef0596073c0d4814b026606ec4fb413383a618d431b8197012a023c0848135026601b4038808d06b22a541ec41cf835219dc34b41a9839e06a467a41cb802623ba027c04f039507b609b88ee83d7218c24888ee83b307a40c0819102b20aaa0cec19d14dd05d60b682b0829f1f0c10c412180a21d6208fc15101ce063a08dc48b030e346a00bc017006e1fd200bc5570ada044417b888d0f9e03f408d898518520e740ec8a290bf6005c427829b03ba0b8c239843b18821c2454c401781ce0b4c08f82af1b16005a08dc02318bd019647888810b7a2122029c071015100d60c689db006a2294010884f05aa1f3c17b829f01aa046c029870116ca234c24388de806b008442782d500ca00d45b288df091a0634090400d801a1c9207bc8a50b520682006c8f1022221a444687cf001a08b414887f5051e00840e281f1109d00361478175001a119c44687cf11e207241d688d3029e1fd456481c1122a1d341d1811110d207d43a5870b0626222a006c175029e1fd4478811110d222343e788df001a213c148828f0b2607ac16781011bba0bdc03f82af06a60a2407b400d9592314442080db0652070418a82a1001a369a0a7c8f1022221a444687cf0042053a0bac8f1111a1f3c0f6814f909e2a6449781f1051d014e05788fa802b155c1d68467002a1d8c02981f502ea1064612814f03e507d60458483005203be67780a8802b119c2ab8c41075a012c46d829f00a603540fa80ef0c5e00520fac691184a07ce1ba88a883e30c3c6ee41ed91e2155c620811110d222343e7829900421fd456481ed0e160c4c14781c10a06222c47d8d9f134d07b62ab8c29172e17fc117411183da00dc171888d0f9e044207ac0f5036907b60f688810f86054a0f6c05b065a044c0f681c501ba19440d581f104de1a520f8c05b0c86118c1b8882e83db0374196806903cb194434b869b03ae19dc277847883bf19443af820c82cb0b8c4df40ff81fe305a07acc1d0151007600e82470282041423b8481091606240b281df02a203d20f1c141020a0652050c141020a02820bbc17702de02320f0c2c914bd077e12e8aa283b704540858cf483af19445ca41d58ca21374509870683a30a040e6411985960b0408c87ee839f029c34d41cd85aa06341ae41a983521a6a0e5c66f05c22c1435541c790ce004c43441bf80da003a0dbc4f701aa0ea20dac08b08b906ce10682268337207c130869682cf11f40b3819a836306a40538aa2827305340c7400f8272003a09dc13b001d05fe0bf800e83030604007406d80da003a09ac135001d01c6038800e83230644007418b8316003a0c6c18d001d06ae279800e80e701cc00741a989ea003a099c133001d) (ReplayFast.packedGroup 6 0x5dc00c4043820200fc0fd81328083008442140318062036201fc35506ba06440bb40318062000c01f8d7d0b261fd201fc003000a00c40e28063065a010c0628c028073039450a816f027100c60028025026e074200ec1dd035d001601888670062007401c86510356001400181c501ca049434a81d5166900e6018886700ae000c0028031038a16a442b8c47008d007600e8031800a2894001401d8416001600d8005003a009409280e5009a1944020400f86ee02745b584cb001d0076002801b000600945898069008e00c43ee875910a61e8c072801d0d36015c2618091036227dc00b8aff045203240764031804a01a458980e5006220dc19b80e708ce00e402b8651009100e602387a3130a2a02018c025053201a458980e5009a1a6c31781b1027e0192011c03910dd005e1be81c91285002e2ab81c103ba06bc16b829c800b00c401b80310036000c00287f5004a002c427802305920b8c0238d5f0aae1f3c00b8b9706760ce411f817902e222fa005c025111a1f3c023803f002e357a002c0310036000c03382c9004a001400582e308ca1a04022805f85260a3c2b888c50f5a2e6c0a240458b5221b2005c44905c60a3c34686870392133c26386270cca02cc2bb40078f261f7c0cf40059222112401282e308ca01ac0008363000a002c1b08367025a011a000c29300be1bd438680450002001c68a80d30aea0a5a035c68113ca2c0c02f40679a66015a018c01b000600c407e87590075017e3418681070500c601287dd006221a467286690076048442987a30d12133c1498bf90e1a16a442b85070c5a310442c843b0382034c14a403b90d2214c3d18ce504bd00c64348947021a062c0bf808d00be0aec0f081e702da00c41578c09021e01c403380390075017e43488530f46339402f4065831e06540b481f8809b1a5c34c80a71aed012634a8c9f027e063c0ca816303dd00ae082818e803b19440cd401b80360074015817d12a100ae00e801b02fa06740bb401d80360124015801c80930aec0018c1100360d0c1a2817700da009421480b0803b05f400e402b8502009200ec02906b1006e0b9802b006e000c01582b9003605cc01580490006015c00e8b0d005e01340354049803a015c015800300de0124233802300c901be001802b00921c9446f837702ae0362032c84f037222b2024c02b0092000a026c3771b91012601285d1038a324c2d487ad10da038200ec02b00ae2c34001801d00de00ba01fc2e300910076001802b009a019401f848b028200942d4801d00f60534040808d0096046a032c04d007e015c0a0848b0d9601e4032854d0986321203dc199122d01960128467004616a441e87ad0431013602b8b0d009a1e4c1128025008e2614032406f961a1e4c3ef82c905c625f426484d1189236045fc828f0382238a035c02500cb16a413b404d80ae019469280250b52008c0128047130a0132032c06511be0b8c01285a9114a05540234065859200941718b4118922fe45b380650b9e16a4023806f130a20f4436806a80df211443c806b900201ea032cc49024e0a3c346868717ca1344037403181ce01aa015c17300ca00c400181c5005501964ad806500fb01e407a4065807e015c0e3803101e6000c2e8898110cd00c60e380310116019415d81e10eb2039c247809f01be01ae0f3817480cb00c4224805d0005018651780db05ee06246d0804680bb19fc4298ce50cd205242fc401b80360092018c031007f061401240318062015c3ac8079128e0432018c00310ce015c01887dd0067025c540403190ce19fc42987a3061633941bb89c70a120a3c07483770a12003c268868a803b00c42458141020a078c321811508f606b400e80eb00f900c6085813f03c500be13e87f480571f746728a2a8037022c03c818513e203d2007c377068e1d5c2bb40038006046400182c910c5000e007802b006223c444087c30036000c0178863004200ca017c003003600ac01888f111021f0c05a4003801e000c4d388ee800700c4478801b001e0a6401588810f86218c017803708921fbc03c802305a6024c44f88ef008e000c6504033882e1fba00dc00f005600c447888810f86006c01080bb0fdd006e01988cd001e00c4478802b05ea22043e18863006e1fbc01182d311de011c00d8093113e0e744b58669028628c42fc8c011aba070c0de8d8e803700c4478802b05ea006c4318bcf11021f0c0b583410676098c47a401b801e039c01f8863003600dc04587ef00f2123c06f809f02da02aa01fc0e702fa00a40a882cf06b60a042ca818703260624322810b04a201fa00dc8cd005600c447888810f860384431400f801e00c44788849005622043e1801b019a1fba007c00f006223c401582f51102006c3f7803710c600a401f844911de29ac53389b107d6173417b8b5d0e4500fe00d87ef006e218c014803111e2233447782810922030200dc00f109200c4478802b05ea04ac44087c302ca218a007c8490582212401888f1005622043e1800f0fde03343f7803710c600c4478802b05ea22043e1817d005200fc04588ef13e2227c62881c3037a2b2412c801b008e1e14025805d0142236202ec0db10820e7441d8b9c807f1fbc01888f100560bd4621400f909200ac0308863001e2124440803111e21f0c103400f807e01e4247808b036a)) (q (ReplayFast.packedGroup 6 0x1dfc39580e30bb221ec00480c7008e155c07b87030aee08e405e88968043000c00c800b002a0014009866f0532007c2ab87030946008426b87690eda17f4394858b0d522db40978009137900861f5883e803300640018005002e0b2c2ab8b9b0149006e00984cf098e001433180030b921a0c1da83f48033007c005400d8026001c00284fb0d2214cc17b816b0145002e00b80030052213c162800500260ca45b287cf003200340018557002a004c002830f13561c0c00586910035006600b8003004200a442782c5000a004c1948b6511be10fc3e78015028e19bc1878b4f18c226ac49b80190d22092c06a80d709ee22943e884810ab606941cd8579137a0e542d783f48053005c165801d9682000c165801c8043005446987b7002e210c1628038803b02940024017803a00cc00e8005002e000c2ab8007002a004c01087f50cc60b3c0ec81a10eca29ac26384cf0e0600f45fc86eb07921cbc01580290e0900ae00480bf013100a600980051aae2d12010c021003b001c00a801d00521fa40d5814b0fe500a600e8013005e00b200ec005000600743c987f5153e029200ec017005200140038013031a030c5b2801d0582237c16a815f090e0bdc552401d800a198c0018013031a155c5b282c10c5a2d04141802b003a03bc2438ce08057001c0018013000a2d940c6801509861bc448285cf02be0bdc14f8691017a09ea014c01500561fa200bc017005200ce01083028053005c00fc00700260014167801f03b1005e00980050006005c014802f0fb62d943f58147010500be32881ab000e06340548053005e307438384630c8606ca017c6510356124c05c81df03f900a6023801511a1005e196801700521fd454f80388053004c0038029000900ae01680128053010c00fc0470341005e13982c116810056224802b002700540098057000e04040148017057601041ae4017800a004c00a801711a621d43db8034802f005401f8013800a005c00a805b0026001c0018025128e043403c803305c9005e002801500b6071c009c0130052001c1a64013800e000c01281d30922007c0178013019e280400b4013800e12440e9801f005e033c0018013054a005a009c013111a1f3c1f585a9114a0ddc57584550382072421a843709a9010624888d0807f004c468403d862217fc04d403180da168200ac0250b5201f400a8031089200141728003006e1d6402e4015804a02bc0188025002a00f44d38a9e807b1e4c3ef8039800a00d60528002802b0cb400a82cb000a004c00382991682350403a4031804a001408881c7015e269c2d480470006004c3fa884f000a22942ab81f511be036c1ce8b9710821a9423a402d8056015c007804110ea1edc00182c1033d00ae00784cd01a20012007c025000a001c00788d300ae01a40a582170d9a011c261802b0b52012c24e8031005a23245b286f3108605ac16781e8805b12c401640318c6a2e4a016c16708ed003e01280050006016c003802d006a0eb41bb809d138e00e424e80f1007a300c16781d901ba1f3c3fa800f019e22ec4a5804715d608a4018843111be012c400865f0bfa11dc27b86a6807b001c002800310d20b9403480dd019e00f201cc00306ee009407e8273001e171c01c8021180500e6434833701ba2fbc54b4035805a001c002805b004a25a460182cf03b2037407b40318cde0012016c02d0049003e0078002805b011c1608003000a208c14c8b41000e155c3378c61169e0c3c5818b5b13562bf40ee804e80571b34021401d85aa0634049401b81ae1c4a00cc23b061e24dc4d58085036d005e0098d5e8023355c5404007800e001462e8002800f036400380030022164c0174015934e300a008c003000e00940028111038a006400a8c03002e27242e380110fea0b2c129800c80231b34008869b035601dc1474017838a005c4fd87f4802f27ec1814015800a000c2ab8111038a0a641608b65139225844a185d3005a0d845a0892f043a005c00887f511be234c063801d0e7e1b8437489250029005e1608003038a27dc00b4019800a000c088886905ca272406e85c713f6079402b400781b200940028111000e008460180af0582000c07e80050222071400b892f002200d200bc003038a00144a18361002e155c5cd89c90b96174c4b088ad0196113c10e817b003a238a003c0050222000c0e288690026037400380570ca206ac2b1885f16ca20dc4e482d30b8e355c34a80b910ad001e00181c5188e2a02002c031000a00ac00d8019000e000c00282cb007205840cf4039859e2d02003c031000a00ac00d801900060aec00382d5000900ae0158137004900ae080803e803300ac01c8019009a001200cc005006200ac01c80590006278c47d81010fea0b2c01f82cf109e22341948049003206440c0808d029a06242d488a500c2237c0ad81fb008901660188005005600e40c6802105aa057c02c884e807300c40028a1501ca19440eb81f6805700c40028003007200ac026c13711f500ae0218101007e0b3c0128047109e234c3fa80cf059622344fb81bb0392011408a8049003205ac0c08191020e023406d814d0056237a024c2f712de05da022c1ad011e0254036807302ee2cec00c810903020232021c101039900e600280310202039450a8025009a01a40a582170072010c07d806d026a) (ReplayFast.packedGroup 4 0x250b4a0014004800106ca0d9c42981830221000600a800900ae004c0038005001e0024002800d00023244005400180120034005800300260b2400a8037000a0b8c3318a6b0002017a005c00902260014009800b008e005c15d87590022014200bc003001200ec009400b802a002402b8013000e0014005800f8cfe06ac3288111103e03740d1400b801e000c06c8557001200340098005002a015c0058c910de20b9441b8b6510be15dc2438026801f002400680030b8e03642ab80050cc6004c00a8057000e009400782e503c22d0400d8a6b05c631dc4a38b6510be18b421f848715020eb4620804b09c6005c09e89dd09ee325431780fe802f00140098b65002a0a7414f869103ba02f4389400f8012002c006c005022221a2005c05500390026004836706ca1c0c0024009801219fc0098007001e00940d5814a801300140098019000e002c00a88d300060404167866f00422efc46f865f003e00242d685fd09be1aa413282f712be0ac44f680230fc10026001800b0032007c2ab8013000a001c16781d9034200840068009002e15dc1ba8d5e802f001c08080130006171c20183e90a6e250c0b581bb014600c40474009800e002c0028013002e006400a8021001a000c1658329059e07640d0866f0f9e0a6436f83c90dfe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2313460 : (runProg 6 (evenMask 217) (s2313460,get4 s2313460 0) p2313460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h26 h29 h44 h56 h58 h59 h60 h64 h74 h84 h90 h93 h94 h116
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2313460 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3967 u14 14),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u84 Z1017 84),Z1958,(R Z2829 u56 56)⟩,⟨⟨(R u71 Z319 71),Z4091,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u84 Z1226 84),Z2222,Z3166⟩,⟨Z548,Z1558,Z2389,Z3385⟩,⟨Z787,Z1735,(R u116 Z2579 116),Z3816⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4005,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1089,Z2053,Z2901⟩,⟨⟨(R Z360 u136 136),Z4109,(R Z360 u136 136),(R Z360 u136 136)⟩,(R (R (R Z1365 u25 25) u59 59) u155 155),(R u37 Z2278 37),Z3211⟩,⟨(R Z598 u74 74),Z1589,Z2430,Z3472⟩,⟨Z809,Z1788,(R u116 (R u84 Z2683 84) 116),Z3906⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4040,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1141 7),(R u121 Z2096 121),(R u121 Z2939 121)⟩,⟨⟨(R u65 Z424 65),Z4128,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u60 (R u26 Z1398 26) 60),Z2325,Z3293⟩,⟨Z705,(R (R Z1632 u64 64) u160 160),Z2474,Z3633⟩,⟨(R u26 Z873 26),(R u116 Z1864 116),(R u101 Z2742 101),Z3926⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4072,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1184,(R Z2167 u74 74),Z3105⟩,⟨⟨Z514,Z4146,Z514,Z514⟩,(R (R u29 (R Z1473 u25 25) 29) u157 157),Z2365,Z3319⟩,⟨(R u71 Z745 71),(R u37 (R u1 Z1666 1) 37),(R u57 Z2506 57),Z3699⟩,⟨(R Z938 u20 20),(R u37 Z1906 37),Z2784,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3971 u14 14),(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1046 u5 5),(R u37 (R u7 Z1974 7) 37),Z2841⟩,⟨⟨(R u71 Z328 71),(R Z4095 u56 56),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u121 Z1277 121),Z2254,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R Z570 u44 44) u140 140),Z1563,Z2404,Z3412⟩,⟨Z794,Z1752,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3824⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4009,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1100 u150 150),Z2057,(R u57 Z2924 57)⟩,⟨⟨(R u71 Z365 71),Z4114,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1381,(R u37 Z2287 37),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z629,(R Z1603 u93 93),Z2437,Z3501⟩,⟨(R u1 Z821 1),Z1814,(R u116 (R u84 Z2692 84) 116),Z3913⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4044,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1148 7),Z2117,(R u121 Z2943 121)⟩,⟨⟨Z444,Z4132,Z444,Z444⟩,(R u60 (R u26 Z1407 26) 60),Z2335,Z3300⟩,⟨(R u7 Z714 7),Z1641,Z2482,Z3645⟩,⟨(R u26 Z884 26),(R u37 (R Z1888 u5 5) 37),Z2758,Z3930⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z4077,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z1210,Z2183,(R u57 (R u29 Z3112 29) 57)⟩,⟨⟨Z525,Z4151,Z525,Z525⟩,(R u29 (R u26 Z1505 26) 29),Z2369,Z3323⟩,⟨(R u71 Z751 71),(R u101 (R u65 Z1692 65) 101),(R u121 Z2525 121),Z3742⟩,⟨(R u84 Z950 84),(R u37 Z1911 37),Z2792,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3975 u14 14),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1074 u69 69) u93 93),(R u101 (R u71 Z2000 71) 101),Z2855⟩,⟨⟨(R u7 Z336 7),Z4101,(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R (R u26 (R Z1311 u25 25) 26) u58 58) u154 154),Z2262,Z3187⟩,⟨Z579,(R u29 Z1568 29),Z2411,Z3425⟩,⟨Z798,Z1757,(R (R Z2620 u59 59) u179 179),Z3868⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4013 u56 56),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1126 u94 94),Z2064,(R u121 Z2931 121)⟩,⟨⟨Z386,Z4118,Z386,Z386⟩,Z1389,(R u101 Z2307 101),Z3255⟩,⟨Z680,Z1609,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3525⟩,⟨(R u65 Z843 65),Z1822,(R u37 Z2706 37),Z3918⟩⟩,⟨⟨⟨Z156,Z4049,Z156,Z156⟩,(R u71 Z1165 71),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2978 121)⟩,⟨⟨(R u26 Z460 26),(R Z4136 u56 56),(R u26 Z460 26),(R u26 Z460 26)⟩,Z1426,Z2346,Z3310⟩,⟨(R u7 Z722 7),Z1652,Z2486,Z3663⟩,⟨(R u84 Z902 84),(R u101 Z1892 101),Z2771,Z3936⟩⟩,⟨⟨⟨Z290,Z4082,Z290,Z290⟩,Z1217,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 (R u29 Z3123 29) 57)⟩,⟨⟨Z535,Z4156,Z535,Z535⟩,(R u26 Z1513 26),Z2373,Z3328⟩,⟨Z768,Z1712,Z2548,Z3749⟩,⟨(R u116 (R u84 Z1000 84) 116),(R u101 Z1934 101),Z2796,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4000,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1080,Z2029,(R u116 Z2891 116)⟩,⟨⟨(R u7 Z341 7),Z4105,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1341,(R Z2273 u124 124),(R Z3207 u94 94)⟩,⟨(R Z594 u74 74),Z1584,Z2418,Z3445⟩,⟨Z802,Z1763,(R u116 Z2674 116),(R Z3898 u14 14)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4036,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u7 Z1132 7),(R u57 Z2076 57),(R u121 Z2935 121)⟩,⟨⟨(R u1 Z396 1),Z4122,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1393,(R u101 Z2316 101),Z3261⟩,⟨(R Z700 u74 74),(R (R Z1628 u64 64) u160 160),Z2462,Z3550⟩,⟨Z859,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u37 Z2716 37),Z3922⟩⟩,⟨⟨⟨Z178,Z4068,Z178,Z178⟩,(R u71 Z1172 71),Z2144,(R u121 Z3038 121)⟩,⟨⟨Z499,Z4141,Z499,Z499⟩,(R (R u29 (R Z1468 u25 25) 29) u157 157),Z2356,(R Z3315 u124 124)⟩,⟨(R u71 Z736 71),(R Z1656 u94 94),(R u57 Z2493 57),Z3670⟩,⟨Z917,(R u101 Z1899 101),(R Z2777 u56 56),Z3941⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4087,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1222,Z2218,(R u121 Z3137 121)⟩,⟨⟨Z544,Z4161,Z544,Z544⟩,(R u29 Z1554 29),Z2383,Z3359⟩,⟨Z778,Z1728,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3756⟩,⟨(R u116 (R u84 Z1009 84) 116),(R u101 Z1938 101),Z2804,(R Z3961 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3968 u14 14),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1023,(R u37 (R u7 Z1962 7) 37),(R Z2830 u56 56)⟩,⟨⟨(R u71 Z320 71),Z4092,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u84 Z1227 84),Z2250,Z3178⟩,⟨Z551,Z1559,Z2392,Z3386⟩,⟨Z788,Z1737,Z2592,Z3820⟩⟩,⟨⟨⟨Z35,Z4006,Z35,Z35⟩,Z1091,Z2054,(R u116 Z2904 116)⟩,⟨⟨(R u71 Z361 71),(R Z4110 u56 56),(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R Z1366 u59 59) u155 155),(R u37 Z2281 37),Z3226⟩,⟨Z599,Z1597,Z2432,Z3488⟩,⟨Z811,Z1791,(R u116 Z2685 116),Z3909⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4041,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1143 7),(R u121 Z2100 121),(R u121 Z2940 121)⟩,⟨⟨(R u65 Z431 65),Z4129,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u60 Z1401 60),Z2329,Z3294⟩,⟨(R u7 Z707 7),Z1637,Z2475,Z3635⟩,⟨(R u26 Z881 26),Z1866,(R u101 Z2745 101),Z3927⟩⟩,⟨⟨⟨Z185,Z4073,Z185,Z185⟩,Z1196,(R Z2168 u74 74),(R u57 Z3106 57)⟩,⟨⟨Z515,Z4147,Z515,Z515⟩,(R u29 (R u26 Z1501 26) 29),Z2366,Z3320⟩,⟨(R u71 Z746 71),(R u37 (R u1 Z1672 1) 37),Z2511,Z3701⟩,⟨(R Z940 u20 20),(R u37 Z1907 37),Z2788,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3972 u14 14),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1050,(R u101 (R u71 Z1988 71) 101),Z2843⟩,⟨⟨(R u71 Z330 71),(R Z4096 u56 56),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u26 Z1302 26),Z2256,(R (R Z3183 u58 58) u190 190)⟩,⟨(R (R Z571 u44 44) u140 140),(R u29 Z1564 29),Z2406,Z3413⟩,⟨Z795,Z1753,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3825⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4010,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1123 u94 94),Z2059,(R u57 Z2926 57)⟩,⟨⟨(R u71 Z367 71),Z4115,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1384,(R u37 Z2290 37),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z632,(R Z1605 u93 93),Z2439,Z3505⟩,⟨(R u1 Z823 1),Z1817,(R (R u116 Z2694 116) u124 124),Z3914⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4045,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1149 7),Z2124,(R u121 Z2944 121)⟩,⟨⟨(R u26 Z450 26),Z4133,(R u26 Z450 26),(R u26 Z450 26)⟩,(R u60 (R u26 Z1410 26) 60),Z2340,Z3304⟩,⟨(R u7 Z716 7),Z1642,Z2483,Z3647⟩,⟨(R Z887 u20 20),(R u101 Z1889 101),Z2760,(R Z3931 u56 56)⟩⟩,⟨⟨⟨Z285,Z4078,Z285,Z285⟩,Z1212,Z2185,(R u57 Z3116 57)⟩,⟨⟨Z526,Z4152,Z526,Z526⟩,(R u29 (R u26 Z1507 26) 29),Z2370,Z3324⟩,⟨Z758,(R u101 (R u65 Z1698 65) 101),Z2537,Z3743⟩,⟨(R u84 Z952 84),(R u37 Z1913 37),Z2793,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3976 u14 14) u56 56),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1075 u69 69) u93 93),Z2011,(R u116 Z2886 116)⟩,⟨⟨(R u7 Z338 7),Z4102,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R (R u26 (R Z1312 u25 25) 26) u58 58) u154 154),Z2264,Z3195⟩,⟨Z581,(R u29 Z1569 29),Z2412,Z3427⟩,⟨Z799,Z1758,(R u116 Z2626 116),Z3895⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4015,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1127 u94 94),(R u57 Z2067 57),(R u121 Z2932 121)⟩,⟨⟨Z387,Z4119,Z387,Z387⟩,Z1390,(R u101 Z2310 101),Z3258⟩,⟨Z687,Z1614,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3545⟩,⟨(R u65 Z845 65),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u37 Z2710 37),Z3919⟩⟩,⟨⟨⟨Z159,Z4065,Z159,Z159⟩,(R u71 Z1167 71),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2980 121)⟩,⟨⟨(R Z462 u14 14),Z4138,(R Z462 u14 14),(R Z462 u14 14)⟩,(R u84 Z1428 84),(R Z2351 u14 14),(R Z3311 u124 124)⟩,⟨(R u7 Z723 7),(R Z1653 u94 94),Z2487,Z3665⟩,⟨(R u84 Z903 84),(R u101 Z1895 101),Z2772,Z3937⟩⟩,⟨⟨⟨Z293,Z4083,Z293,Z293⟩,(R u84 Z1219 84),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 (R u29 Z3124 29) 57)⟩,⟨⟨Z538,Z4157,Z538,Z538⟩,Z1515,Z2374,Z3351⟩,⟨Z775,Z1723,Z2551,Z3752⟩,⟨(R u116 (R u84 Z1003 84) 116),(R u101 Z1935 101),Z2797,(R Z3956 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4002,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1083,(R Z2035 u56 56),(R u116 Z2892 116)⟩,⟨⟨(R u7 Z342 7),Z4106,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1358,(R Z2274 u124 124),(R Z3208 u94 94)⟩,⟨(R Z595 u74 74),Z1585,Z2420,Z3449⟩,⟨Z803,Z1765,(R u116 (R u84 Z2677 84) 116),Z3901⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4037,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u7 Z1135 7),(R u57 Z2080 57),(R u121 Z2936 121)⟩,⟨⟨(R u1 Z398 1),Z4123,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1394,(R u101 Z2317 101),Z3262⟩,⟨(R (R Z701 u74 74) u94 94),(R (R Z1629 u64 64) u160 160),Z2463,Z3551⟩,⟨Z864,(R u116 Z1852 116),(R u37 Z2719 37),Z3923⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4069,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u71 Z1175 71),Z2164,(R u121 Z3039 121)⟩,⟨⟨Z503,Z4142,Z503,Z503⟩,(R (R u29 (R Z1469 u25 25) 29) u157 157),Z2358,(R Z3316 u124 124)⟩,⟨(R u71 Z739 71),Z1657,(R u57 Z2497 57),Z3689⟩,⟨Z928,(R u101 Z1901 101),Z2780,Z3943⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4088,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1223,Z2219,(R u121 Z3142 121)⟩,⟨⟨Z545,(R Z4163 u56 56),Z545,Z545⟩,(R u29 Z1555 29),Z2385,Z3373⟩,⟨(R Z779 u14 14),Z1729,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3757⟩,⟨(R u116 (R u84 Z1011 84) 116),(R u101 Z1939 101),Z2806,(R Z3963 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3969 u14 14),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u29 Z1028 29),(R u37 (R u7 Z1971 7) 37),Z2834⟩,⟨⟨(R u71 Z321 71),Z4093,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1228,Z2251,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z557,Z1560,Z2394,Z3388⟩,⟨Z790,Z1749,Z2594,Z3821⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4007,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1093,Z2055,Z2909⟩,⟨⟨(R u71 Z362 71),Z4112,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1373,(R u37 Z2284 37),Z3231⟩,⟨(R (R Z621 u5 5) u14 14),Z1598,Z2434,Z3493⟩,⟨(R u1 Z814 1),Z1799,(R u116 (R u84 Z2686 84) 116),Z3910⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4042,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1145 7),(R u121 Z2102 121),(R u121 Z2941 121)⟩,⟨⟨(R Z436 u74 74),Z4130,(R Z436 u74 74),(R Z436 u74 74)⟩,(R u60 Z1404 60),Z2330,Z3298⟩,⟨(R u7 Z710 7),Z1638,Z2479,Z3641⟩,⟨(R u26 Z882 26),(R u37 Z1883 37),Z2748,Z3928⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4074,(R u84 Z187 84),(R u84 Z187 84)⟩,(R (R Z1205 u20 20) u56 56),(R Z2169 u74 74),(R u57 Z3110 57)⟩,⟨⟨Z519,Z4148,Z519,Z519⟩,(R u29 Z1502 29),Z2367,Z3321⟩,⟨(R u71 Z748 71),(R u37 (R u1 Z1677 1) 37),(R u121 Z2516 121),Z3703⟩,⟨(R u84 Z945 84),(R u37 Z1908 37),Z2790,Z3949⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3973 u14 14),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1053,(R u101 (R u71 Z1997 71) 101),Z2847⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4099,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u26 Z1305 26),Z2258,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R Z572 u44 44) u140 140),(R u29 Z1565 29),Z2408,Z3415⟩,⟨Z796,Z1755,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3854⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4011,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1124 u94 94),Z2060,(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u71 Z368 71),Z4116,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1386,(R u37 Z2291 37),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R Z649 u69 69) u93 93),Z1606,Z2444,Z3506⟩,⟨(R u1 Z830 1),Z1818,Z2700,Z3915⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4046 u56 56),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1161 71),Z2126,(R u121 Z2945 121)⟩,⟨⟨(R u26 Z454 26),Z4134,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u60 Z1413 60),Z2341,Z3305⟩,⟨(R u7 Z719 7),Z1650,Z2484,Z3651⟩,⟨(R u84 Z891 84),(R u101 Z1890 101),Z2762,(R Z3932 u56 56)⟩⟩,⟨⟨⟨Z287,Z4079,Z287,Z287⟩,(R u84 Z1213 84),Z2188,(R u57 Z3117 57)⟩,⟨⟨Z529,Z4153,Z529,Z529⟩,(R u29 Z1509 29),Z2371,Z3325⟩,⟨Z764,(R u101 (R u65 Z1703 65) 101),Z2541,Z3745⟩,⟨Z958,(R u101 Z1932 101),Z2794,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3978 u14 14),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1076,Z2022,Z2888⟩,⟨⟨(R u7 Z339 7),Z4103,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R (R u26 (R Z1313 u25 25) 26) u58 58) u154 154),Z2267,Z3205⟩,⟨Z591,Z1571,Z2414,Z3430⟩,⟨Z800,Z1760,Z2639,Z3896⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4016,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1128 u94 94),(R u57 Z2070 57),(R u121 Z2933 121)⟩,⟨⟨(R u1 Z389 1),Z4120,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1391,(R u101 Z2311 101),Z3259⟩,⟨Z693,Z1620,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3547⟩,⟨(R u65 Z849 65),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u37 Z2712 37),Z3920⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4066,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u71 Z1169 71),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3036 121)⟩,⟨⟨Z493,Z4139,Z493,Z493⟩,(R u84 Z1437 84),(R Z2353 u14 14),(R Z3312 u124 124)⟩,⟨(R u7 Z725 7),(R Z1654 u94 94),Z2488,Z3666⟩,⟨(R u84 Z906 84),(R u101 Z1896 101),Z2773,Z3938⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4085,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u84 Z1220 84),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3132 121)⟩,⟨⟨Z540,(R Z4158 u56 56),Z540,Z540⟩,(R u26 Z1518 26),Z2375,Z3353⟩,⟨Z776,Z1724,Z2560,Z3753⟩,⟨(R u116 (R u84 Z1005 84) 116),(R u101 Z1936 101),Z2799,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4003,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1085,Z2048,Z2895⟩,⟨⟨(R u7 Z343 7),Z4107,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R (R Z1363 u25 25) u59 59) u155 155),(R Z2275 u124 124),(R Z3209 u94 94)⟩,⟨(R Z596 u74 74),Z1586,Z2424,Z3469⟩,⟨Z804,Z1773,(R u116 Z2679 116),Z3902⟩⟩,⟨⟨⟨Z88,Z4038,Z88,Z88⟩,(R u7 Z1137 7),Z2086,(R u121 Z2937 121)⟩,⟨⟨(R u1 Z402 1),(R Z4124 u56 56),(R u1 Z402 1),(R u1 Z402 1)⟩,(R u26 Z1395 26),(R u101 Z2320 101),Z3263⟩,⟨(R (R Z703 u74 74) u94 94),(R (R Z1630 u64 64) u160 160),Z2466,Z3613⟩,⟨(R u26 Z869 26),(R u116 Z1858 116),(R u101 Z2736 101),Z3924⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4070,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1177,(R Z2165 u74 74),(R u121 Z3040 121)⟩,⟨⟨Z509,(R Z4143 u56 56),Z509,Z509⟩,(R (R u29 (R Z1470 u25 25) 29) u157 157),Z2361,Z3317⟩,⟨(R u71 Z740 71),(R Z1658 u94 94),(R u57 Z2499 57),Z3696⟩,⟨Z932,(R u101 (R Z1904 u69 69) 101),Z2781,Z3945⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4089,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1224,Z2220,(R u121 Z3143 121)⟩,⟨⟨Z546,(R Z4164 u56 56),Z546,Z546⟩,(R u29 Z1556 29),Z2386,Z3382⟩,⟨(R Z780 u14 14),Z1732,(R (R Z2566 u58 58) u178 178),Z3773⟩,⟨(R u116 (R u84 Z1012 84) 116),(R u101 Z1940 101),Z2817,(R Z3965 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3970 u14 14),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u29 Z1032 29),(R u37 (R u7 Z1973 7) 37),Z2837⟩,⟨⟨(R u71 Z327 71),Z4094,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u121 Z1276 121),Z2253,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R Z569 u44 44) u140 140),Z1562,Z2401,Z3390⟩,⟨Z791,Z1750,Z2613,Z3823⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4008,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1098 u150 150),Z2056,(R u57 Z2923 57)⟩,⟨⟨(R u71 Z363 71),Z4113,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1379,(R u37 Z2285 37),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z626,(R Z1600 u93 93),Z2435,Z3500⟩,⟨(R u1 Z817 1),Z1813,(R u116 (R u84 Z2689 84) 116),Z3912⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4043,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1146 7),(R u121 Z2106 121),(R u121 Z2942 121)⟩,⟨⟨(R u26 Z443 26),Z4131,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u26 Z1406 26),Z2332,Z3299⟩,⟨(R u7 Z713 7),Z1639,Z2480,Z3644⟩,⟨Z883,(R u37 Z1885 37),Z2753,Z3929⟩⟩,⟨⟨⟨Z189,(R Z4075 u56 56),Z189,Z189⟩,(R u84 Z1209 84),Z2170,(R u57 Z3111 57)⟩,⟨⟨Z522,(R Z4149 u56 56),Z522,Z522⟩,(R u29 Z1504 29),Z2368,Z3322⟩,⟨(R u71 Z749 71),(R u37 (R u1 Z1678 1) 37),(R u121 Z2519 121),Z3706⟩,⟨(R u84 Z948 84),(R u37 Z1910 37),Z2791,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3974 u14 14),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1056,(R u101 (R u71 Z1999 71) 101),Z2853⟩,⟨⟨Z334,Z4100,Z334,Z334⟩,(R (R (R u26 (R Z1310 u25 25) 26) u58 58) u154 154),Z2260,Z3186⟩,⟨Z577,(R u29 Z1566 29),Z2409,Z3424⟩,⟨Z797,Z1756,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3866⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4012,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1125,Z2061,(R u121 Z2930 121)⟩,⟨⟨(R u71 Z369 71),Z4117,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1388,(R u101 Z2304 101),Z3254⟩,⟨(R (R Z651 u69 69) u93 93),Z1608,Z2450,Z3524⟩,⟨(R (R Z833 u25 25) u145 145),Z1819,(R u37 Z2703 37),Z3916⟩⟩,⟨⟨⟨Z141,Z4048,Z141,Z141⟩,(R u71 Z1163 71),Z2135,(R u121 Z2977 121)⟩,⟨⟨(R u26 Z456 26),Z4135,(R u26 Z456 26),(R u26 Z456 26)⟩,(R u84 Z1425 84),Z2343,Z3306⟩,⟨(R u7 Z720 7),Z1651,Z2485,Z3661⟩,⟨(R u84 Z894 84),(R u101 Z1891 101),Z2770,Z3935⟩⟩,⟨⟨⟨Z289,Z4080,Z289,Z289⟩,(R u84 Z1215 84),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 (R u29 Z3118 29) 57)⟩,⟨⟨Z531,(R Z4154 u56 56),Z531,Z531⟩,(R u26 Z1511 26),Z2372,Z3327⟩,⟨Z765,(R u101 (R u65 Z1704 65) 101),Z2547,Z3746⟩,⟨Z961,(R u101 Z1933 101),Z2795,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3979 u14 14),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1077,Z2026,(R u116 Z2890 116)⟩,⟨⟨(R u7 Z340 7),Z4104,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R (R u26 Z1314 26) u58 58) u154 154),(R Z2270 u124 124),(R Z3206 u94 94)⟩,⟨(R Z593 u74 74),Z1572,Z2415,Z3443⟩,⟨Z801,Z1761,Z2646,(R Z3897 u14 14)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4035,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1129,(R u57 Z2074 57),(R u121 Z2934 121)⟩,⟨⟨(R u1 Z392 1),Z4121,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1392,(R u101 Z2313 101),Z3260⟩,⟨(R (R Z699 u74 74) u94 94),Z1623,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3548⟩,⟨(R u65 Z856 65),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u37 Z2714 37),Z3921⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4067,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u71 Z1171 71),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3037 121)⟩,⟨⟨Z496,Z4140,Z496,Z496⟩,(R u29 Z1449 29),(R Z2354 u14 14),(R Z3313 u124 124)⟩,⟨(R u71 Z733 71),(R Z1655 u94 94),(R u57 Z2490 57),Z3668⟩,⟨(R Z915 u90 90),(R u101 Z1898 101),(R Z2776 u56 56),(R Z3939 u14 14)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4086,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u84 Z1221 84),Z2217,(R u121 Z3136 121)⟩,⟨⟨Z541,Z4160,Z541,Z541⟩,Z1553,Z2382,Z3357⟩,⟨Z777,Z1726,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3754⟩,⟨(R u116 (R u84 Z1006 84) 116),(R u101 Z1937 101),Z2802,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4004,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1087,Z2051,(R u116 Z2897 116)⟩,⟨⟨(R u7 Z344 7),Z4108,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R (R Z1364 u25 25) u59 59) u155 155),Z2276,(R Z3210 u94 94)⟩,⟨Z597,Z1588,Z2427,Z3471⟩,⟨Z808,Z1787,(R u116 (R u84 Z2680 84) 116),Z3905⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4039,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1139 7),(R u121 Z2093 121),(R u121 Z2938 121)⟩,⟨⟨(R u1 Z405 1),(R Z4125 u56 56),(R u1 Z405 1),(R u1 Z405 1)⟩,(R u26 Z1397 26),(R u101 Z2322 101),Z3292⟩,⟨(R (R Z704 u74 74) u94 94),(R (R Z1631 u64 64) u160 160),Z2472,Z3632⟩,⟨Z871,(R u116 Z1861 116),(R u101 Z2740 101),Z3925⟩⟩,⟨⟨⟨Z182,Z4071,Z182,Z182⟩,Z1182,(R Z2166 u74 74),(R u121 Z3041 121)⟩,⟨⟨Z512,Z4145,Z512,Z512⟩,(R (R u29 (R Z1472 u25 25) 29) u157 157),Z2362,Z3318⟩,⟨(R u71 Z742 71),Z1659,(R u57 Z2503 57),Z3697⟩,⟨Z935,Z1905,Z2783,Z3946⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4090,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u84 Z1225 84),Z2221,Z3158⟩,⟨⟨Z547,Z4167,Z547,Z547⟩,(R u29 Z1557 29),Z2388,Z3384⟩,⟨Z785,Z1734,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3810⟩,⟨(R u116 (R u84 Z1016 84) 116),(R u101 Z1941 101),Z2824,(R Z3966 u14 14)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2313460 ok2313460)
