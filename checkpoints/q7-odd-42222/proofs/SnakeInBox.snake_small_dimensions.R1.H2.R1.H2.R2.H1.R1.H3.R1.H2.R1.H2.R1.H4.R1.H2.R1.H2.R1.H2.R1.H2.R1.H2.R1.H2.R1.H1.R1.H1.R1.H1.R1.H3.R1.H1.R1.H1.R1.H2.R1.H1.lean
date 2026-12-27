import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12886179904) (lf 155653) (lf 155653)) (lf 55528894275589) (lf 7896134315035445444742) (lf 62129722466349)) (node (node (lf 927837191354318982) (lf 126455917625396) (lf 927837191354318982) (lf 927837191354318982)) (lf 95119232770189) (lf 1695943) (lf 13946297033705294348346)) (node (node (lf 118207768879251) (lf 16644595832) (lf 118207768879251) (lf 118207768879251)) (lf 3557187619) (lf 1794139) (lf 3195179)) (node (node (lf 2080595991) (lf 2080880) (lf 2080595991) (lf 2080595991)) (lf 35738356244511) (lf 59380406698052) (lf 10201653272))) (node (node (node (lf 1105927) (lf 98967321215016) (lf 1105927) (lf 1105927)) (lf 56628003282983) (lf 128106595147913) (lf 62129856897071)) (node (node (lf 14027202705) (lf 126456051843126) (lf 14027202705) (lf 14027202705)) (lf 3154468903) (lf 1728595) (lf 17114710206)) (node (node (lf 17593863946260) (lf 688207) (lf 17593863946260) (lf 17593863946260)) (lf 3557187605) (lf 68725718556749) (lf 3309887)) (node (lf 35736342700049) (lf 105015911309487) (lf 531485236082262086) (lf 1105987))) (node (node (node (lf 40134926082057) (lf 138549740404776) (lf 40134926082057) (lf 40134926082057)) (lf 26940786663461) (lf 876635) (lf 1007735)) (node (node (lf 29138736029715) (lf 12483166266) (lf 29138736029715) (lf 29138736029715)) (lf 16040583343) (lf 50583239802948) (lf 3326217)) (node (node (lf 1270046982769172498) (lf 2080975) (lf 1270046982769172498) (lf 1270046982769172498)) (lf 104465887019174) (lf 53332690001951) (lf 3342667)) (node (lf 106113677893777) (lf 106115624206496) (lf 128108608659625) (lf 1106032))) (node (node (node (lf 112161729937549) (lf 11543642156) (lf 112161729937549) (lf 112161729937549)) (lf 32438747488291) (lf 14832771277) (lf 8121147479)) (node (node (lf 1237015) (lf 138551351017536) (lf 1237015) (lf 1237015)) (lf 62126769446929) (lf 118211594469526) (lf 3244315)) (node (node (lf 121506840682651) (lf 125359358771296) (lf 121506840682651) (lf 121506840682651)) (lf 4362559533) (lf 123709555343520) (lf 3195245)) (node (lf 6644129827) (lf 46734412161093) (lf 8255299691) (lf 10201194520)))) (node (node (node (node (lf 548899) (lf 1278031) (lf 548899) (lf 548899)) (lf 88255274414894044026257412) (lf 44535120453701) (lf 68726792233005)) (node (node (lf 5435957257) (lf 17047126068) (lf 5435957257) (lf 5435957257)) (lf 130304007577765) (lf 62127843418185) (lf 8389501021)) (node (node (lf 100615985488019) (lf 2080963) (lf 100615985488019) (lf 100615985488019)) (lf 3691405331) (lf 4501428942933745877018) (lf 3178801)) (node (lf 6375858207) (lf 34638576148511) (lf 130307497681093) (lf 11275395112))) (node (node (node (lf 581639) (lf 11274838056) (lf 581639) (lf 581639)) (lf 56628540203047) (lf 128107668906121) (lf 140203773452463)) (node (node (lf 1812111379) (lf 17047142454) (lf 1812111379) (lf 1812111379)) (lf 7449468967) (lf 6107619411) (lf 3219847)) (node (node (lf 88520954929301) (lf 15033172047) (lf 88520954929301) (lf 88520954929301)) (lf 12148162708) (lf 139103053766813) (lf 3227973)) (node (lf 10625612834976808763408) (lf 140200551866527) (lf 531485236082032678) (lf 1105999))) (node (node (node (lf 92919001391241) (lf 102266124582956) (lf 92919001391241) (lf 92919001391241)) (lf 26391030841380) (lf 1794253) (lf 1007715)) (node (node (lf 46730922074117) (lf 12885450816) (lf 46730922074117) (lf 46730922074117)) (lf 62125695688749) (lf 1761367) (lf 3244303)) (node (node (lf 102815008792731) (lf 15435874388) (lf 102815008792731) (lf 102815008792731)) (lf 855784546461073558) (lf 53332690051153) (lf 3342673)) (node (lf 123705863905425) (lf 106115624206496) (lf 136904835899593) (lf 2080775))) (node (node (node (lf 647185) (lf 100067638165556) (lf 647185) (lf 647185)) (lf 10994736881380318609451) (lf 15906480325) (lf 7986667575)) (node (node (lf 30238650343447) (lf 1597519) (lf 30238650343447) (lf 30238650343447)) (lf 97318524526761) (lf 136903762043081) (lf 3211553)) (node (node (lf 121506840682637) (lf 138553498501216) (lf 121506840682637) (lf 121506840682637)) (lf 8389091373) (lf 7181475939) (lf 3342701)) (node (lf 29139809902627) (lf 55531042021381) (lf 1941613) (lf 123155503644696)))) (node (node (node (node (lf 13020315782) (lf 15033663584) (lf 13020315782) (lf 13020315782)) (lf 125906229502117) (lf 43985364631620) (lf 139104127590573)) (node (node (lf 2951695242168969035784) (lf 13087719478) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 1062946280693907620) (lf 62127843385361) (lf 2072796)) (node (node (lf 7895918115861830975622) (lf 117661166649416) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12550840499) (lf 120960977617050) (lf 3195197)) (node (lf 10671579287) (lf 106115691405487) (lf 1062977070778040484) (lf 12080701492))) (node (node (node (lf 1630343) (lf 13892911144) (lf 1630343) (lf 1630343)) (lf 100617059377319) (lf 8560262142083443769480) (lf 62129856716849)) (node (node (lf 10403094675) (lf 109963645616186) (lf 10403094675) (lf 10403094675)) (lf 11879702695) (lf 14698602707) (lf 3285391)) (node (node (lf 7969714099905612644488) (lf 15436734566) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1499191) (lf 139103053652125) (lf 3227975)) (node (lf 106113677910173) (lf 9371810785588483047582) (lf 131407143297191) (lf 14362001415))) (node (node (node (lf 900803498022609030) (lf 109962706092076) (lf 900803498022609030) (lf 900803498022609030)) (lf 792726454291169416) (lf 1679437) (lf 811059)) (node (node (lf 10182981059645083369476) (lf 13893107776) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 35737416605737) (lf 531472590289027094) (lf 3195157)) (node (node (lf 120409073885339) (lf 2080852) (lf 120409073885339) (lf 120409073885339)) (lf 8254906427) (lf 53332622934096) (lf 3277149)) (node (lf 8265006124671624773776) (lf 581699) (lf 1117020816129425608) (lf 94568200896536))) (node (node (node (lf 647215) (lf 13087703092) (lf 647215) (lf 647215)) (lf 1417261) (lf 15906480269) (lf 2040024)) (node (node (lf 47830836371475) (lf 14362894422) (lf 47830836371475) (lf 47830836371475)) (lf 97318390276241) (lf 123709622395033) (lf 3195173)) (node (node (lf 990879889489084556) (lf 136354743648356) (lf 990879889489084556) (lf 990879889489084556)) (lf 8389042221) (lf 7181459491) (lf 3285391)) (node (lf 29140078370853) (lf 112163609419970) (lf 68726792478821) (lf 136349643374616)))) (node (node (node (node (lf 2483200005) (lf 16644276344) (lf 2483200005) (lf 2483200005)) (lf 25841275035683) (lf 119310502125765) (lf 138554371571884)) (node (node (lf 10805715081) (lf 12214501430) (lf 10805715081) (lf 10805715081)) (lf 1433647) (lf 123709085556881) (lf 2089198)) (node (node (lf 18143619768341) (lf 13422690376) (lf 18143619768341) (lf 18143619768341)) (lf 12550824083) (lf 68725718605909) (lf 3326269)) (node (lf 1318945) (lf 106115691372703) (lf 1062977070777794724) (lf 12483354682))) (node (node (node (lf 40134925950981) (lf 125355600674856) (lf 40134925950981) (lf 40134925950981)) (lf 819750800968704134) (lf 876621) (lf 508967238280806448)) (node (node (lf 12013756563) (lf 117660227125306) (lf 12013756563) (lf 12013756563)) (lf 12819226795) (lf 51132995625029) (lf 3178761)) (node (node (lf 972865490711117960) (lf 16644694136) (lf 972865490711117960) (lf 972865490711117960)) (lf 531458844581576726) (lf 1135028616763637916) (lf 3195211)) (node (lf 123708011454623) (lf 4362592289) (lf 1071984270166769830) (lf 15301640199))) (node (node (node (lf 95118293082253) (lf 117659287601196) (lf 95118293082253) (lf 95118293082253)) (lf 1044931881915957384) (lf 6241755205) (lf 1859763)) (node (node (lf 99516339658901) (lf 125357211287616) (lf 99516339658901) (lf 99516339658901)) (lf 62125695672337) (lf 118761685926086) (lf 3227927)) (node (node (lf 981871590655615122) (lf 14362214486) (lf 981871590655615122) (lf 981871590655615122)) (lf 104466155454618) (lf 123709890961569) (lf 3318163)) (node (lf 3422855203) (lf 1630403) (lf 7449976939) (lf 105563317338136))) (node (node (node (lf 1433745) (lf 12080283700) (lf 1433745) (lf 1433745)) (lf 7315234853) (lf 647239) (lf 8389615707)) (node (node (lf 84023517438318590189256710) (lf 15302418532) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 864788446912512144) (lf 1008925627905540248) (lf 3211559)) (node (node (lf 2214846491) (lf 136354877866086) (lf 2214846491) (lf 2214846491)) (lf 1423205656265392172) (lf 1876069) (lf 3187075)) (node (lf 55528894308389) (lf 98530627489893313900199942) (lf 62129722662989) (lf 11544002604))))) (node (node (node (node (node (lf 286725) (lf 1278019) (lf 286725) (lf 286725)) (lf 88253503491431971867082756) (lf 8486430125394151096454) (lf 68726792429645)) (node (node (lf 1187857) (lf 12080513076) (lf 1187857) (lf 1187857)) (lf 130303739125925) (lf 1958095) (lf 2072701)) (node (node (lf 100615985504407) (lf 16912449603) (lf 100615985504407) (lf 100615985504407)) (lf 3557187603) (lf 6376104027) (lf 3244331)) (node (node (lf 6375596059) (lf 138555109113976) (lf 6375596059) (lf 6375596059)) (lf 35738356211759) (lf 59380406698020) (lf 1277959))) (node (node (node (lf 73735) (lf 100066832859176) (lf 73735) (lf 73735)) (lf 56628540153895) (lf 119311039013061) (lf 13503521126143666798638)) (node (node (lf 7674638256168252833928) (lf 12214730806) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4228243499) (lf 5839167571) (lf 3162371)) (node (node (lf 13745371906056) (lf 1695828) (lf 13745371906056) (lf 13745371906056)) (lf 3557072917) (lf 12839492374438441861196) (lf 3350935)) (node (lf 53328528744465) (lf 105015911309471) (lf 531485236082262054) (lf 1597575))) (node (node (node (lf 79790579942186610048679940) (lf 17047027752) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 22542605918217) (lf 12175328519692063703106) (lf 974947)) (node (node (lf 46730922074131) (lf 136351925076026) (lf 46730922074131) (lf 46730922074131)) (lf 1450033) (lf 50583239802900) (lf 3195149)) (node (node (lf 1270064574955216914) (lf 14362001492) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 104465887019158) (lf 12913153249393488019486) (lf 3178833)) (node (lf 123705863938193) (lf 12953567408) (lf 136904835915977) (lf 16644104312))) (node (node (node (lf 139271) (lf 136350985551916) (lf 139271) (lf 139271)) (lf 58827831861283) (lf 15906513101) (lf 8121147447)) (node (node (lf 17044108140563) (lf 17047224384) (lf 17044108140563) (lf 17044108140563)) (lf 91880723694654925561987088) (lf 123709622509769) (lf 3277083)) (node (node (lf 121506572230805) (lf 126458870415456) (lf 121506572230805) (lf 121506572230805)) (lf 8389140539) (lf 1013430876934635680) (lf 3244397)) (node (lf 3615787041520735256611) (lf 55531042054213) (lf 7449960491) (lf 13892780056)))) (node (node (node (node (lf 9518817198302440767492) (lf 1695900) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 99517413531813) (lf 40136939708425) (lf 110016382146554406048989228)) (node (node (lf 3288604689) (lf 102266795671606) (lf 3288604689) (lf 3288604689)) (lf 130304007577741) (lf 62128917192781) (lf 68727664902236)) (node (node (lf 118208171532435) (lf 13422420040) (lf 118208171532435) (lf 118208171532435)) (lf 3959840803) (lf 14832853203) (lf 3211569)) (node (lf 10805829787) (lf 11732417495893935505438) (lf 130307766132933) (lf 11543085063))) (node (node (node (lf 1122439) (lf 13087604776) (lf 1122439) (lf 1122439)) (lf 88858040197222780681601030) (lf 7969930299079227113608) (lf 131407076245678)) (node (node (lf 1812127763) (lf 105565599039546) (lf 1812127763) (lf 1812127763)) (lf 7449600047) (lf 5839151123) (lf 3227907)) (node (node (lf 88520954912905) (lf 15301640271) (lf 88520954912905) (lf 88520954912905)) (lf 99517749035156) (lf 139103322218701) (lf 3342661)) (node (lf 10625756950164884619280) (lf 140200551833775) (lf 131407277777123) (lf 1695879))) (node (node (node (lf 110511187435657) (lf 105564659515436) (lf 110511187435657) (lf 110511187435657)) (lf 22542538801160) (lf 1794255) (lf 1007699)) (node (node (lf 46732801155093) (lf 13087801408) (lf 46732801155093) (lf 46732801155093)) (lf 35737416622121) (lf 52232641372183) (lf 3260687)) (node (node (lf 120407194837147) (lf 917588) (lf 120407194837147) (lf 120407194837147)) (lf 1531963) (lf 53332690051105) (lf 3227987)) (node (lf 123708011454617) (lf 12953452704) (lf 136904835899561) (lf 2080903))) (node (node (node (lf 253959) (lf 102266661453876) (lf 253959) (lf 253959)) (lf 102816082665643) (lf 13758931085) (lf 2039929)) (node (node (lf 47830836387863) (lf 688195) (lf 47830836387863) (lf 47830836387863)) (lf 106114751783085) (lf 119311441666201) (lf 3244321)) (node (node (lf 121506572181645) (lf 17047486560) (lf 121506572181645) (lf 121506572181645)) (lf 4362510381) (lf 6778806307) (lf 3162479)) (node (lf 55528088969251) (lf 97926090784102505085681668) (lf 62129722712165) (lf 125354526933016)))) (node (node (node (node (lf 1409359877) (lf 15302099044) (lf 1409359877) (lf 1409359877)) (lf 98967590600869) (lf 40136872591368) (lf 130307497500845)) (node (node (lf 9731940489) (lf 109963377180726) (lf 9731940489) (lf 9731940489)) (lf 1062946280693907596) (lf 62128917192721) (lf 16980476124)) (node (node (lf 7896026202252887867526) (lf 123158724870216) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12148170899) (lf 1810525) (lf 3244349)) (node (lf 12819095707) (lf 106115691405471) (lf 8707908163813707907236) (lf 12214255623))) (node (node (node (lf 1122313) (lf 11274977320) (lf 1122313) (lf 1122313)) (lf 127005338443943) (lf 8560262142083443753096) (lf 62129722499121)) (node (node (lf 14161191059) (lf 12482895930) (lf 14161191059) (lf 14161191059)) (lf 12819243183) (lf 14430134419) (lf 3293443)) (node (node (lf 972865490711134356) (lf 917583) (lf 972865490711134356) (lf 972865490711134356)) (lf 34638307581975) (lf 1135030266232520908) (lf 3260743)) (node (lf 123705863954589) (lf 9371806279240076607646) (lf 1071984270166999238) (lf 14362402902))) (node (node (node (lf 900812294115631238) (lf 11543371820) (lf 900812294115631238) (lf 900812294115631238)) (lf 1044931881915957412) (lf 5436448837) (lf 679987)) (node (node (lf 86321931657363) (lf 12885590080) (lf 86321931657363) (lf 86321931657363)) (lf 26941055115281) (lf 531476438915268630) (lf 3227925)) (node (node (lf 102815008776339) (lf 123159664394326) (lf 102815008776339) (lf 102815008776339)) (lf 4501284809600976371738) (lf 53332622934048) (lf 3211615)) (node (lf 8265006124671624741008) (lf 680003) (lf 1049465172316979368) (lf 98966247473176))) (node (node (node (lf 9961593105864873607174) (lf 109963242962996) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7315234859) (lf 8707854109071898083468) (lf 16712007896)) (node (node (lf 47832446984211) (lf 15033172035) (lf 47832446984211) (lf 47832446984211)) (lf 106114751766673) (lf 136904298930329) (lf 3227941)) (node (node (lf 990878240020267148) (lf 138553766936676) (lf 990878240020267148) (lf 990878240020267148)) (lf 1423172670513905708) (lf 106993846205060452603936802) (lf 3309935)) (node (lf 24741763391493) (lf 125358017388738) (lf 59930565189677) (lf 138548666662936)))) (node (node (node (node (lf 4630683653) (lf 16912711804) (lf 4630683653) (lf 4630683653)) (lf 30239321546787) (lf 110514274869385) (lf 1957999)) (node (node (lf 11879456905) (lf 117659958689846) (lf 11879456905) (lf 11879456905)) (lf 3288719399) (lf 123709085524113) (lf 17114710206)) (node (node (lf 13745439023113) (lf 136352864600136) (lf 13745439023113) (lf 13745439023113)) (lf 837769598330101906) (lf 53332555767885) (lf 3162431)) (node (lf 35736342749209) (lf 140200686117047) (lf 1892455) (lf 12885426183))) (node (node (node (lf 22541666230281) (lf 126455112319016) (lf 22541666230281) (lf 22541666230281)) (lf 1035923583082487942) (lf 745551) (lf 508967238280806448)) (node (node (lf 14161240211) (lf 123157785346106) (lf 14161240211) (lf 14161240211)) (lf 16040452267) (lf 51132995624981) (lf 3211529)) (node (node (lf 1269787) (lf 16912449615) (lf 1269787) (lf 1269787)) (lf 531454995955236886) (lf 1135030266232406172) (lf 3244363)) (node (lf 88521223381137) (lf 35738356162593) (lf 1071983720075411622) (lf 15301927012))) (node (node (node (lf 112710479126669) (lf 123156845821996) (lf 112710479126669) (lf 112710479126669)) (lf 1044931881915941000) (lf 7315497029) (lf 1728691)) (node (node (lf 85772108734610) (lf 126456722931776) (lf 85772108734610) (lf 85772108734610)) (lf 35737416572945) (lf 118761685926038) (lf 3277079)) (node (node (lf 981886983952621714) (lf 136353804124246) (lf 981886983952621714) (lf 981886983952621714)) (lf 104466155389082) (lf 123709823844560) (lf 3342687)) (node (lf 6644080675) (lf 1728707) (lf 7315742819) (lf 10201096216))) (node (node (node (lf 1302663) (lf 117659824472116) (lf 1302663) (lf 1302663)) (lf 97318390292645) (lf 778319) (lf 8389615675)) (node (node (lf 84023517546408279781031942) (lf 15436636262) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1466419) (lf 1117015867454570648) (lf 3227943)) (node (node (lf 2214846487) (lf 138553901154406) (lf 2214846487) (lf 2214846487)) (lf 1564735) (lf 59930162520133) (lf 3219847)) (node (lf 55528088969221) (lf 98531217785703672605851654) (lf 62129722662957) (lf 12080873524))))) (node (node (node (node (node (lf 286727) (lf 1597596) (lf 286727) (lf 286727)) (lf 88255274414894044227608610) (lf 8486466157489704943750) (lf 68726792429613)) (node (node (lf 2214731785) (lf 136351522422836) (lf 2214731785) (lf 2214731785)) (lf 130303739125901) (lf 1712209) (lf 8389615725)) (node (node (lf 118208171548823) (lf 16913031292) (lf 118208171548823) (lf 118208171548823)) (lf 3959873587) (lf 6376087635) (lf 3309867)) (node (node (lf 4228112407) (lf 17047683192) (lf 4228112407) (lf 4228112407)) (lf 35738356211743) (lf 55531914428452) (lf 1278087))) (node (node (node (lf 188423) (lf 102265856147496) (lf 188423) (lf 188423)) (lf 30239724199971) (lf 128107668971721) (lf 13503521126143398363182)) (node (node (lf 1204243) (lf 136351656640566) (lf 1204243) (lf 1204243)) (lf 7449468971) (lf 6107603027) (lf 3187075)) (node (node (lf 17593863946248) (lf 14362001487) (lf 17593863946248) (lf 17593863946248)) (lf 29140413874196) (lf 139103322218715) (lf 3178821)) (node (lf 53330676293657) (lf 140200551866551) (lf 495452590436827174) (lf 13422878792))) (node (node (node (lf 79791760533807327459983364) (lf 98967589650476) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 26940786663433) (lf 1695949) (lf 974931)) (node (node (lf 46732801122323) (lf 138550948364346) (lf 46732801122323) (lf 46732801122323)) (lf 26941189365801) (lf 46734747664404) (lf 3162383)) (node (node (lf 1270064576834289691) (lf 15033172052) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 100617260679318) (lf 12913148743045081579550) (lf 3211601)) (node (lf 123708011454621) (lf 12953567392) (lf 136904835915945) (lf 16912449543))) (node (node (node (lf 253969) (lf 138550008840236) (lf 253969) (lf 253969)) (lf 10994520702001000833058) (lf 14027432077) (lf 7986798679)) (node (node (lf 30238247673875) (lf 13423370312) (lf 30238247673875) (lf 30238247673875)) (lf 91882494582086001678942224) (lf 136904298930391) (lf 3326235)) (node (node (lf 121506572230797) (lf 15033303136) (lf 121506572230797) (lf 121506572230797)) (lf 3959857197) (lf 1859683) (lf 3260781)) (node (lf 1351717) (lf 46734143692805) (lf 7181459499) (lf 10201235480)))) (node (node (node (node (lf 1204359) (lf 1278036) (lf 1204359) (lf 1204359)) (lf 125905692598437) (lf 44535120453641) (lf 110016824868412175078228012)) (node (node (lf 5436088337) (lf 105565330604086) (lf 5436088337) (lf 5436088337)) (lf 130303739076749) (lf 62128917192777) (lf 16980476124)) (node (node (lf 118209782145171) (lf 13893173320) (lf 118209782145171) (lf 118209782145171)) (lf 3959840787) (lf 14832853147) (lf 3309873)) (node (lf 10805829783) (lf 11732417495893667069982) (lf 130307497435301) (lf 11543830572))) (node (node (node (lf 1237127) (lf 109962437656616) (lf 1237127) (lf 1237127)) (lf 88859811084653856798556166) (lf 8560226109437932765320) (lf 62129856946257)) (node (node (lf 3025491222364862709779) (lf 12482797626) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 4058562945784431853606) (lf 6107586579) (lf 3252619)) (node (node (lf 119307817394325) (lf 15302516836) (lf 119307817394325) (lf 119307817394325)) (lf 99517749035156) (lf 123709890863261) (lf 3162439)) (node (lf 10625756967207516225552) (lf 140200551833759) (lf 131407277777095) (lf 688135))) (node (node (node (lf 110512261177481) (lf 11543273516) (lf 110512261177481) (lf 110512261177481)) (lf 26391030841352) (lf 1794243) (lf 1007667)) (node (node (lf 46732801122309) (lf 109964048269376) (lf 46732801122309) (lf 46732801122309)) (lf 62125695688745) (lf 531476438915366982) (lf 3293455)) (node (node (lf 102814874558611) (lf 16643981396) (lf 102814874558611) (lf 102814874558611)) (lf 4228341811) (lf 53332689952801) (lf 3342675)) (node (lf 123708011454609) (lf 1597507) (lf 128108474212521) (lf 10470227992))) (node (node (node (lf 385055) (lf 105565196386356) (lf 385055) (lf 385055)) (lf 11678351531) (lf 15906611405) (lf 16712007896)) (node (node (lf 47832447000599) (lf 1597524) (lf 47832447000599) (lf 47832447000599)) (lf 106114751783081) (lf 136903762043033) (lf 3326241)) (node (node (lf 720662262378037388) (lf 126459138850916) (lf 720662262378037388) (lf 720662262378037388)) (lf 8389140533) (lf 7181492323) (lf 3211631)) (node (lf 55528357404707) (lf 97926681079912863791333380) (lf 68727060930667) (lf 126454038577176)))) (node (node (node (node (lf 2483101701) (lf 15436316774) (lf 2483101701) (lf 2483101701)) (lf 125355869667493) (lf 43985364631560) (lf 139104127393965)) (node (node (lf 10805715085) (lf 12214460470) (lf 10805715085) (lf 10805715085)) (lf 1062944631225090188) (lf 101553310987325458780586000) (lf 16980476124)) (node (node (lf 7896026205551422750854) (lf 125357748158536) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12550856883) (lf 53332555817045) (lf 3277117)) (node (lf 12819095703) (lf 140200686117051) (lf 1044961022799544484) (lf 12214919222))) (node (node (node (lf 22541666164741) (lf 117659019165736) (lf 22541666164741) (lf 22541666164741)) (lf 127005875314855) (lf 647245) (lf 62129789829200)) (node (node (lf 10403111059) (lf 13893058618) (lf 10403111059) (lf 10403111059)) (lf 16040468655) (lf 14698569875) (lf 3326211)) (node (node (lf 972861642219094152) (lf 1695856) (lf 972861642219094152) (lf 972861642219094152)) (lf 279253416822489110) (lf 1008927827197264028) (lf 3342663)) (node (lf 106113677910169) (lf 1581121) (lf 1071984270166999206) (lf 15033171975))) (node (node (node (lf 1155085) (lf 13892943916) (lf 1155085) (lf 1155085)) (lf 8560081976655523119240) (lf 6241787981) (lf 549504032302579762)) (node (node (lf 99516071190675) (lf 117660629778496) (lf 99516071190675) (lf 99516071190675)) (lf 62125695672361) (lf 119311441748119) (lf 3277077)) (node (node (lf 120409073868947) (lf 125358687682646) (lf 120409073868947) (lf 120409073868947)) (lf 105015911211163) (lf 53332622835744) (lf 3244383)) (node (lf 2617548835) (lf 811075) (lf 1117020816129196200) (lf 100065759117336))) (node (node (node (lf 1187975) (lf 12080242740) (lf 1187975) (lf 1187975)) (lf 3288703013) (lf 1695823) (lf 16712007896)) (node (node (lf 47832447049751) (lf 15033983072) (lf 47832447049751) (lf 47832447049751)) (lf 106114751733905) (lf 136903761928345) (lf 3309861)) (node (node (lf 990879889489035404) (lf 17047519332) (lf 990879889489035404) (lf 990879889489035404)) (lf 1423205656265441324) (lf 15504023779) (lf 3342703)) (node (lf 55528357437477) (lf 1630279) (lf 68726792478765) (lf 17046896664)))) (node (node (node (node (lf 4630814725) (lf 2080924) (lf 4630814725) (lf 4630814725)) (lf 56627600613411) (lf 114912455614601) (lf 62129856929895)) (node (node (lf 11879587985) (lf 123157516910646) (lf 11879587985) (lf 11879587985)) (lf 4228259887) (lf 941365585509941392) (lf 2089150)) (node (node (lf 18143619768329) (lf 138551887888456) (lf 18143619768329) (lf 18143619768329)) (lf 1482805) (lf 68725987057749) (lf 3211583)) (node (lf 53328528793625) (lf 140200686117039) (lf 61029808365607) (lf 12886007872))) (node (node (node (lf 40133852274697) (lf 11275206696) (lf 40133852274697) (lf 40133852274697)) (lf 1035927981531652230) (lf 876623) (lf 62129789599792)) (node (node (lf 7748434236364146507923) (lf 125356808634426) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819226791) (lf 46734814781461) (lf 3227913)) (node (node (lf 50031738740763) (lf 16913129596) (lf 50031738740763) (lf 50031738740763)) (lf 531458844581478422) (lf 53332690034775) (lf 3260747)) (node (lf 106113677893785) (lf 4362477601) (lf 136904835916005) (lf 15436144742))) (node (node (node (lf 112711552868493) (lf 125355869110316) (lf 112711552868493) (lf 112711552868493)) (lf 1400875) (lf 7315628109) (lf 15168323762)) (node (node (lf 98966248267922) (lf 12885819456) (lf 98966248267922) (lf 98966248267922)) (lf 62126769446953) (lf 972895731106496662) (lf 3326231)) (node (node (lf 88521223397525) (lf 138552827412566) (lf 88521223397525) (lf 88521223397525)) (lf 102816283967642) (lf 123709823844512) (lf 3228003)) (node (lf 2886000675) (lf 1859779) (lf 8255283307) (lf 13087473688))) (node (node (node (lf 1433735) (lf 123157382692916) (lf 1433735) (lf 1433735)) (lf 97318390292621) (lf 909391) (lf 8255266875)) (node (node (lf 87421443301523) (lf 917571) (lf 87421443301523) (lf 87421443301523)) (lf 3691421747) (lf 1117012018962432152) (lf 3309863)) (node (node (lf 4228128799) (lf 17047535718) (lf 4228128799) (lf 4228128799)) (lf 35738356244535) (lf 55531981545509) (lf 3277179)) (node (lf 55528894341157) (lf 98531217821735768159698950) (lf 68727060930637) (lf 12215091254))))) (node (node (node (node (node (lf 286739) (lf 13423050824) (lf 286739) (lf 286739)) (lf 88255274378863047984037892) (lf 1646665) (lf 59930162339885)) (node (node (lf 3288473609) (lf 138550545711156) (lf 3288473609) (lf 3288473609)) (lf 97318390243469) (lf 53331750395977) (lf 8389615709)) (node (node (lf 118209782161559) (lf 2080835) (lf 118209782161559) (lf 118209782161559)) (lf 3691405347) (lf 8255168603) (lf 3326251)) (node (node (lf 6375596055) (lf 17047715964) (lf 6375596055) (lf 6375596055)) (lf 34638576148527) (lf 59380406452260) (lf 11274616839))) (node (node (node (lf 319495) (lf 105564391079976) (lf 319495) (lf 319495)) (lf 56628540137507) (lf 128107132035209) (lf 13503516619794991923246)) (node (node (lf 1543675923) (lf 138550679928886) (lf 1543675923) (lf 1543675923)) (lf 4228243495) (lf 5704933395) (lf 3195139)) (node (node (lf 17593863929864) (lf 14362992726) (lf 17593863929864) (lf 17593863929864)) (lf 12148162724) (lf 123709890977949) (lf 3195205)) (node (lf 53330676293649) (lf 140200551866543) (lf 531481387455791142) (lf 1695751))) (node (node (node (lf 79791760605864921497911300) (lf 100067101294636) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 26940786647049) (lf 1679555) (lf 974899)) (node (node (lf 29138736029701) (lf 17047175226) (lf 29138736029701) (lf 29138736029701)) (lf 35737416622125) (lf 50583239688212) (lf 3211535)) (node (node (lf 87421711769747) (lf 15301640276) (lf 87421711769747) (lf 87421711769747)) (lf 104465886920854) (lf 1843297) (lf 3244369)) (node (lf 106113677861009) (lf 106115624206496) (lf 128108608430249) (lf 16912539772))) (node (node (node (lf 385041) (lf 17047060524) (lf 385041) (lf 385041)) (lf 10994736874783114616866) (lf 14832738501) (lf 7986798647)) (node (node (lf 47830433718291) (lf 1695811) (lf 47830433718291) (lf 47830433718291)) (lf 91882494649641645491191824) (lf 123709622509721) (lf 3178785)) (node (node (lf 121506840682645) (lf 136354475212896) (lf 121506840682645) (lf 121506840682645)) (lf 8389091381) (lf 6913040483) (lf 3309933)) (node (lf 24741763391523) (lf 55531042086981) (lf 4501501009324950700074) (lf 117657945423896)))) (node (node (node (node (lf 1597587) (lf 14362574934) (lf 1597587) (lf 1597587)) (lf 125906229469349) (lf 44535120437257) (lf 139104127590605)) (node (node (lf 5436219409) (lf 12214362166) (lf 5436219409) (lf 5436219409)) (lf 792728653582860428) (lf 53331750363153) (lf 2072812)) (node (node (lf 6715326495144419672198) (lf 13422461000) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12282405043) (lf 14698569883) (lf 3178813)) (node (lf 12819112095) (lf 106115691405495) (lf 1062977070778040516) (lf 12080021511))) (node (node (node (lf 1368199) (lf 11274936360) (lf 1368199) (lf 1368199)) (lf 88859811120685952352403462) (lf 8560262138234951729288) (lf 62129856946225)) (node (node (lf 10134659219) (lf 13087752250) (lf 10134659219) (lf 10134659219)) (lf 11879702699) (lf 102157552558725185994768402) (lf 3260675)) (node (node (lf 720660063086346376) (lf 15435874383) (lf 720660063086346376) (lf 720660063086346376)) (lf 12148048020) (lf 139103322218653) (lf 3211591)) (node (lf 88521357631641) (lf 7084410014100092207262) (lf 131407277777063) (lf 1106004))) (node (node (node (lf 110512261243017) (lf 13087637548) (lf 110512261243017) (lf 110512261243017)) (lf 26391030824968) (lf 119860593524930) (lf 811091)) (node (node (lf 10182836929063844724740) (lf 12885549120) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 62126769446959) (lf 531476438915366934) (lf 3326223)) (node (node (lf 120407060603027) (lf 16912449620) (lf 120407060603027) (lf 120407060603027)) (lf 4228341803) (lf 53332555735073) (lf 3244381)) (node (lf 8264866511433774596240) (lf 565315) (lf 136904835670185) (lf 92369177608216))) (node (node (node (lf 647199) (lf 12080144436) (lf 647199) (lf 647199)) (lf 12483674283) (lf 14832738445) (lf 2040040)) (node (node (lf 30238650327059) (lf 14362001475) (lf 30238650327059) (lf 30238650327059)) (lf 106114751766697) (lf 136904298930377) (lf 3178789)) (node (node (lf 990879889489084564) (lf 15301738596) (lf 990879889489084564) (lf 990879889489084564)) (lf 8389140525) (lf 6913024035) (lf 3244399)) (node (lf 55528894275619) (lf 125907840344261) (lf 62129722712109) (lf 10201464856)))) (node (node (node (node (lf 4630585349) (lf 1278064) (lf 4630585349) (lf 4630585349)) (lf 1368103) (lf 43985364615176) (lf 130307430383788)) (node (node (lf 11879456909) (lf 13893025846) (lf 11879456909) (lf 11879456909)) (lf 1062946280693858444) (lf 101553901283135817486237712) (lf 16980476124)) (node (node (lf 1253401) (lf 126457259802696) (lf 1253401) (lf 1253401)) (lf 12282388627) (lf 68725987057755) (lf 3309885)) (node (lf 855771900802187414) (lf 106115691372719) (lf 1062975421309026468) (lf 12482723847))) (node (node (node (lf 40133852209157) (lf 123156577386536) (lf 40133852209157) (lf 40133852209157)) (lf 127005875364007) (lf 745549) (lf 62129789829168)) (node (node (lf 12013723795) (lf 12482936890) (lf 12013723795) (lf 12013723795)) (lf 11745452199) (lf 981902380672499858) (lf 3350935)) (node (node (lf 972865490711134344) (lf 16643981391) (lf 972865490711134344) (lf 972865490711134344)) (lf 531458844581576742) (lf 1135030266232520860) (lf 3162443)) (node (lf 123705863954585) (lf 4362592305) (lf 1044962122311188646) (lf 15033491552))) (node (node (node (lf 1207006484530069517) (lf 11543412780) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 1044928033423917192) (lf 7315529805) (lf 1859795)) (node (node (lf 99516339626131) (lf 123158187999296) (lf 99516339626131) (lf 99516339626131)) (lf 62126769446957) (lf 119311441649815) (lf 3211543)) (node (node (lf 837756402579759250) (lf 126458199326806) (lf 837756402579759250) (lf 837756402579759250)) (lf 104466155454634) (lf 53332488618016) (lf 3277151)) (node (lf 2885984291) (lf 1614019) (lf 1117020815994978472) (lf 102264782405656))) (node (node (node (lf 1302673) (lf 13893009460) (lf 1302673) (lf 1302673)) (lf 7315267629) (lf 663631) (lf 8389615723)) (node (node (lf 84022336846697872777953286) (lf 15301640259) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 797232803100295312) (lf 1117015867454570696) (lf 3326245)) (node (node (lf 1302559) (lf 15435956326) (lf 1302559) (lf 1302559)) (lf 1423205655862738988) (lf 126459139875010) (lf 3252619)) (node (lf 29139809902597) (lf 56630687899719) (lf 68727060930661) (lf 11275567144)))) (node (node (node (node (lf 2508919334607006007301) (lf 94569274638376) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 30239724216359) (lf 128107668906183) (lf 62129856929839)) (node (node (lf 14027071633) (lf 125356540198966) (lf 14027071633) (lf 14027071633)) (lf 7449485359) (lf 1008921229322190992) (lf 17114710206)) (node (node (lf 18143619751945) (lf 17047289928) (lf 18143619751945) (lf 18143619751945)) (lf 3557187621) (lf 68725987057741) (lf 3277119)) (node (lf 53330676293663) (lf 140200686117023) (lf 61029808136231) (lf 1597447))) (node (node (node (lf 40134926016521) (lf 136350717116456) (lf 40134926016521) (lf 40134926016521)) (lf 1384489) (lf 876611) (lf 62129655382064)) (node (node (lf 1220629) (lf 126456320278586) (lf 1220629) (lf 1220629)) (lf 16040452263) (lf 51132995510293) (lf 3293449)) (node (node (lf 50031738707987) (lf 2080847) (lf 50031738707987) (lf 50031738707987)) (lf 855784546461073558) (lf 53332690034719) (lf 3293515)) (node (lf 123705863938201) (lf 35738289045536) (lf 128108608659657) (lf 917511))) (node (node (node (lf 112711552966797) (lf 126455380754476) (lf 112711552966797) (lf 112711552966797)) (lf 58827831877675) (lf 14027432133) (lf 8121147495)) (node (node (lf 98966516703378) (lf 136352327729216) (lf 98966516703378) (lf 98966516703378)) (lf 62125695639569) (lf 118761685827734) (lf 3195163)) (node (node (lf 88521223397517) (lf 17047404630) (lf 88521223397517) (lf 88521223397517)) (lf 4362559541) (lf 123709823778976) (lf 3178861)) (node (lf 6644097059) (lf 1613893) (lf 7449960547) (lf 109961363914776))) (node (node (node (lf 1695903) (lf 125356405981236) (lf 1695903) (lf 1695903)) (lf 130304007577771) (lf 1712335) (lf 8255135803)) (node (node (lf 100615582834835) (lf 1597552) (lf 100615582834835) (lf 100615582834835)) (lf 3959857203) (lf 1117015867454455960) (lf 3326247)) (node (node (lf 6375612447) (lf 16912449648) (lf 6375612447) (lf 6375612447)) (lf 35738356244527) (lf 59930162274341) (lf 10200743943)) (node (lf 55528357404677) (lf 127008023060679) (lf 68727060930605) (lf 12483526714))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x262626786530671 0x262e07a8541070a 0x263611486210b45 0x263e2948531089d) (w 0x19a44c8c0ed09a1 0x26561f184c09327 0x265e45888bd116e 0x2024ccc1c5078d)) (q (w 0xa4a4cdc1c30366 0x1de4384499d86aa 0x1ddc39d47098d8a 0x267e00584430d56) (w 0x268603b8079075d 0x268e292852b089d 0x13844d2c0e10671 0x26a625884e0934f))) (q (q (w 0x1ab600586ad0d55 0x1cc353877b0d8d 0x12d432e49ab8016 0x26be1378292935b) (w 0x13124d8c0bf0651 0x73404049b387be 0x70404049b58372 0x26e607e80bc936f)) (q (w 0x26ee1d480590101 0x1b3e03986b70d9d 0x16414b49bd8e6a 0x2706289868a937f) (w 0x199c2d186510675 0x27160a483589387 0x11c36287790d71 0x72404049c780e6)))) (q (q (q (w 0x272e1cd869c9393 0x27362968527089d 0x1a3a4e7c2230b45 0xc4c00849d18bd2) (w 0x15d42e085b493a7 0x275e187834293ab 0x19ba4ecc0ff0685 0xdec34e49db8b7a)) (q (w 0x1b1c3bd873893bb 0x2786039844313bf 0x19b24f1c6210c3a 0x83c12b49e58b7a) (w 0x13ac4ad49e78b9a 0x72c09b49e989ea 0x172433a49eb89e2 0x22bc3cc801093db))) (q (q (w 0x1ebc491808093df 0x23b6476801093e3 0x19d24f9c4f50ce9 0x82c42e46758b9e) (w 0x27de308869493eb 0x1c024fcc2ef04a1 0x173412a47018ef6 0x184434749fb841a)) (q (w 0x218417788dc93fb 0xbbc105825093ff 0xc4c06a83289403 0x28162e789f29407) (w 0x1a4a36fc77b0dbd 0xea41ac4a078a26 0x282e25184c49413 0x202506c3950d39))))) (q (q (q (q (w 0x63c0404a0f85da 0xd1a509c2b31423 0xe4c0404a15872e 0x285e17e83368727) (w 0x441eb83d9085d 0x286e1cd869a9433 0x28760e584f3026d 0xc9250fc5670b09)) (q (w 0xea44714a2185fa 0xbbc105825a9447 0x289e2d886a0944b 0x1cca514c3ff09b9) (w 0x1a744b547338ee2 0x28b61d683429457 0x1652503c5e9140d 0x18442c84a2f8aea))) (q (q (w 0x163a519c2111463 0xae40404a358aea 0x28de18c80108573 0x28e61b5836d10c9) (w 0x20251dc36d0fe5 0xe3c1a14a3d8462 0x290628e8556947f 0x290e1ce839f0101)) (q (w 0xd7c4244a45878a 0x9ac1ad4a4786d6 0x14bc3484a498102 0x29360de812e9497) (w 0xd6c527c14d0021 0x294e13583a714a3 0x1a4252ac3a50685 0x63c15c4a578a26)))) (q (q (q (w 0x62c15cc35906ba 0x296e17683c294b3 0x1d021c9c3910725 0xd0a35bc4430d6e) (w 0x20252ec3150746 0xe944714a5f8292 0xe9c1d4808094c3 0x29962f2835294c7)) (q (w 0x299e4458365108d 0x28ae0db818f1455 0x29a64b4836f10b5 0x19ba535c3611189) (w 0xe841ab4a6d8b9e 0x29c639c844294df 0x1a52539c3ff09c1 0x9ac52f4a758bd2))) (q (q (w 0x29be1358a6e94bf 0x2040a483a306b1 0x6fc46b4a7794de 0x7e44b84a79837a) (w 0x128c2674a7b910a 0x21c04283be94fb 0xf5c1ee859694ff 0x10142e384009503)) (q (w 0x2a0e249863e880b 0x1dec3534a8585c2 0x8a411389aa950f 0x2a2619c833701e6) (w 0x28a2545c5670b05 0x1cdc2214a29820e 0x1de439246a58d4a 0x33439bc3ed0e6e)))))) (q (q (q (q (q (w 0x19dc26184c10886 0x2a36345864b0cf2 0x2a3e04e82b50101 0x1362548c1030101) (w 0x126c2af4a938962 0x2a5e2df8594952b 0x1c7a54cc09d0101 0x82254dc6cb0ee2)) (q (w 0xc9a0ecc2fd03b2 0x11b42274a9d8622 0xc541c78358953f 0x2a8e111824a9543) (w 0xcea552c2230491 0x26da553c025004e 0x26de1e183cb073e 0x2aa63338223066d))) (q (q (w 0x15d41ff85bf0b6d 0x2ab608383449557 0x2722557c48d0829 0xfd42dd41b7836e) (w 0x272631e84110c36 0x48a558c6490b05 0xadc1374ab38082 0x87c1c38336956b)) (q (w 0x1aa43638073156f 0x3a4331800b0d4e 0xa5a354c30501ca 0x1ac439e4ab980be) (w 0x7cc12746b18886 0x1a4c23881748e7b 0xb0c1e04abb837a 0x2afe06584c4957b)))) (q (q (q (w 0xd0a560c5c10b21 0x197c4be4ac3820e 0x2b1e0208126958b 0x19c2564c3df098d) (w 0xf8c2634acb89da 0x2b3e1f18a0a959b 0x1614568c64f0989 0x159c2fd858295a7)) (q (w 0x2b5e0d2812095ab 0x48256cc3e30b0d 0x159c2c04adb8a96 0x2b7e39d844295bb) (w 0xd12570c6631151 0x12342ab4ae3821a 0x2b9e246841695cb 0xc9a574c2110659))) (q (q (w 0xdec1e24aeb841e 0x2bbe25184c295db 0x49c090803b0d51 0x2bce11a834095e3) (w 0x1cc3a187790d89 0x2bde27a867095eb 0x168257cc5c30cd9 0x1b1c0394afb8ace)) (q (w 0x1c2638480728d8f 0xbac04042e385c6 0xfdc2d34afd85e6 0x3b4334833895ff) (w 0x2c0e10b824c9603 0x1382582c4e50ce1 0x194c2614b0781c2 0xf8c56e4b09864a))))) (q (q (q (q (w 0x2c2e0fc8a2095bb 0x2c3607480e51355 0x1de4587c6e70359 0x130a588c0730d8a) (w 0xcc5814b138c96 0x2c5e2778672962b 0x267a58cc51d0985 0x267a58dc56d0ade)) (q (w 0x169c2d082270c3a 0x10ba58ec3e51636 0x13d42e78b1f809e 0x2c8e1f184c49643) (w 0x942592c0d30021 0x49c192803303ca 0x2ca60658126964f 0x2cae4c3836d11c5))) (q (q (w 0xca2596c363118d 0x274e3e5890913a6 0x250440e898f0d21 0xaf4508498f9212) (w 0x219a508c3450686 0x123c20a4b2f86e2 0x25044d186909663 0xbf419d49a39212)) (q (w 0x2cd627786709667 0xcb259bc1f9049d 0x1d042214b398622 0x2cee11a83468e83) (w 0x1424efc9df00e5 0xf0a095c0990256 0x11bc2994b3d85de 0x2cfe0b7816d0a16)))) (q (q (q (w 0x1a44347850b153d 0xc8c5584a9f87b6 0x147458c8b418d16 0x1af63bb86bc9687) (w 0x2a325a2c0e50245 0x147431f848d08a6 0x2d261d4869c968f 0x48a5a5c04f04b1)) (q (w 0xdec19b4b4d81da 0x2d463bb8728969f 0x2d4e3bc86a30015 0x2d5602c81bb02e9) (w 0x2d5e254853d0999 0x5ba5acc04d04b1 0xf8c5694b5b829a 0x2d7e1d2869c96bb))) (q (q (w 0x14da5b0c7990101 0x92a29bc53b0892 0x18a42da453b8066 0x123431f4b638466) (w 0x111c226853296cb 0x2da625184d096cf 0x20925b5c64b0981 0x1240514b6d86ce)) (q (w 0x2dc6521869c96df 0x126c2b04b738936 0xeac1d6808096eb 0x283e17a8a0e96ef) (w 0x1fda5bcc9cb0fb1 0x20e25bdc82b139a 0x2aa25bec1fd03e2 0x15825bfc69f06f6))))))) (q (q (q (q (q (q (w 0xe5c0404b7396e6 0x142c26c4b818732 0x6f40e585369707 0x2e1e07f812e970b) (w 0xd0c1a081031479 0x8342ba8592947b 0x2e261068a2e8b27 0x160c5c5c3230985)) (q (w 0x144c34586490c96 0x85c5a74b8d8bd2 0x13c30d82550d3e 0x2d1c3ec86350586) (w 0x2a3426080cb08a6 0x238c29388d70986 0x113c345864b1002 0x23642e6820d11ba))) (q (q (w 0x144c2f4846d171a 0x233c46488cb080e 0x198c1b8884b11a2 0x40426d4b4f85fa) (w 0x128c46a84eb0022 0x8342cc83df0982 0x16125c6c79d1196 0x19525c7c64f097a)) (q (w 0x13043428b918af6 0x2d0e1918b8f1686 0xf7c26084a11719 0x2e36289820d0b32) (w 0x15fc5c9c64b0d15 0x2d0c51084c70986 0x131a5a1c66305fa 0x2e341ef87d90196)))) (q (q (q (w 0x2d0c46c820d0b32 0x2d3c1b8884b11ae 0x27344004b4f8a26 0x2d3c5c6c8d11196) (w 0x2e3446b4b4f911a 0x173446c8b43172b 0x2d3e4468513169e 0x1ad41f687230e55)) (q (w 0x1a2c5cbc00b08b6 0x131c261864b094e 0x2d0c51081e903ee 0x101c2898b8d11ae) (w 0x1125ccc8c90f36 0x86c124824b05be 0x1a8c3b1800b0c16 0x1dec3bc87770d76))) (q (q (w 0x176c39387250e52 0x12f422d865507da 0x38401981348e53 0x236a5cdc33b0496) (w 0x2e6c10b82231556 0x130425188d509d6 0x144c19186850e52 0x23243cd840706e2)) (q (w 0x33405f82fd0cc6 0x2e6406587d9018a 0x28240404b9b91b2 0x5b402c8a53146e) (w 0x143422985570332 0x192c29984c111c6 0x2e6c546868b08a2 0x1a0c46b83671156))))) (q (q (q (q (w 0x232446584070a26 0x212c3ce88d1119e 0x2e6440080bf06e2 0x200446888cb139a) (w 0x2d0c4e688d69413 0x232c28988011412 0x128c2604a0991a2 0x2f41bd89a494a7)) (q (w 0x22ac05f8a3706b2 0x1e7446583671442 0x209a4d2c2fd0cc6 0x28264468b4f1412) (w 0x2bba5a7c0e10675 0xbac1e34b998196 0x2dca5cdca430102 0x27343ff4b7389c6))) (q (q (w 0xe541e348af915e 0x2e7e1bd83c6973b 0x231a1f9c3d707e5 0x5b25d0c7cb0726) (w 0x198c44d4ba380b2 0x112c2994ba58cc2 0x14341ac4ba7888a 0xa4a5d5ca371753)) (q (w 0x14cc237816d14be 0x2e9c5b385371756 0x2ebe17e8aa8975b 0x2eac5d6846d0a65) (w 0x14dc5928bad96ce 0xe544334bb196ce 0x2ed60fc885c9767 0x192c14b85e90d15)))) (q (q (q (w 0x5ac58484c303ca 0x29220b5c513017e 0x2e9c5d681610362 0x17a414b41618a6e) (w 0x2eb60e083c09493 0x5b4341816b0a6d 0x28c23085330a1a 0x2e14179804b00b2)) (q (w 0x2e825dbc6830a6e 0x2e9c5dcca4306ce 0xe543e54bbb8d06 0x2eec1b38799177b) (w 0xb7c31e4bbb976e 0x118424f4bbf8926 0x2f0e55588be9783 0x1b2a5e2c3671115))) (q (q (w 0x2a6c03946cb8ee2 0xb3416f8a9b8716 0x2f265c283c6978f 0x2f2e50486831776) (w 0xd6c13e8b2502d9 0x1a143944bcd8292 0x2d1c00b80c50646 0x2d0c17e8a5315de)) (q (w 0x1ca4191824e8e53 0x58c0cb472995de 0x22e427581050262 0x22b43cb88b30e52) (w 0x2f1446088251176 0x14dc2038081179a 0x45c3418ba716ce 0x58e28983670586)))))) (q (q (q (q (q (w 0x4c421580bf1591 0x1e2439487b309d6 0xc43db87c10f2a 0xb401087a90f42) (w 0x45c203851302c6 0xb0c3418ba71782 0x2f341b388ba82c7 0x22e25e0c7b70102)) (q (w 0x22f410b82231786 0x22cc59b824d0e52 0x230441288ad0f2e 0x2045e68367178a) (w 0x2f040b180330056 0x2d9c29b84070a26 0xb0c08b8683174e 0x1ca65e6808082c7))) (q (q (w 0x58c3318795178a 0x2edc5e582ef05d6 0x2d9c29b83711776 0x1a0c5048b85174e) (w 0x2ede3418bc882c7 0xd9c4248bb30789 0xdc45048b8502c6 0x26744d741638d06)) (q (w 0x5b4286853308da 0x704179805902d6 0x2676341853700f2 0x1e644d7ca43118d) (w 0x2ef41c94bb386ce 0x1a0c5d3899d1766 0x14dc1798bac9777 0x2d0c3dd4bc18d06)))) (q (q (q (w 0xbc3db879513f6 0x1a943924bc38056 0x2d0c5cb8b46978b 0x129c3ca82fd154e) (w 0x130c263801d03d2 0x1e043c480cb1612 0x1ea43d087b70f82 0x2e5e5dd83c4968f)) (q (w 0x122c0f28a491519 0x2d0c0658a411612 0x222c45d88ad1166 0x1a0c0b087d71182) (w 0x29265dd851306ce 0x2ca45a382471611 0x1e045e187890196 0x2f0420385131492))) (q (q (w 0x59c0b481991776 0x29263418537172e 0xbbc1758b470101 0x2e5c0d88a490586) (w 0x101c2898bbb1782 0x29263418ba70a6e 0x1f54546c0cb0985 0x144c52486450cc6)) (q (w 0x17f439b84429493 0x74345857f0bda 0x130c263864b094a 0x21843e880cb1442) (w 0x29244268853108e 0x2824203851302c6 0x2e145ba416386e2 0x11fc2b0473789e2))))) (q (q (q (q (w 0x29245218ba09493 0x1a0c39b84f1170a 0x112c29c4b4786ce 0x25041c94445888a) (w 0xffc26f444b872a 0x1bc63bd86f096eb 0x2e5e3d187ab089d 0x2d1e2968527168e)) (q (w 0x2ee25d0c367118d 0x4c25dcc683088a 0x34016802b01be 0xc7439b8b471772) (w 0x1cde2788683170a 0x2d1e3d187ab1399 0x2eda5e0c3670ffd 0xac4f547378e6e))) (q (q (w 0xd9c45749eb805a 0x27ac52483931787 0x2f262788683170a 0x2045e5c9091799) (w 0x2f463d189cc979f 0x2e145e8869d179d 0xbac1798bc90d06 0x2aac4984bc98e6e)) (q (w 0x38419d82170446 0x18f25e7c48109be 0x2f0a5e9c4850c36 0x2e142788a491792) (w 0x27ac5dc4a498d06 0x27ac34e881c93d7 0x1cde39b82f31492 0x2b843ca889716e5)))) (q (q (q (w 0x27324f5c663174a 0x1cdc3fc8855109e 0x29265218ba08e6f 0x24b25b9c5cd0b31) (w 0x288449381f9179e 0x1f8c41880cb1732 0x1dc1d94bb985fa 0x7141e543b380f2)) (q (w 0x5b400780dc9787 0x5241ad827d139a 0xbac0e280810726 0x2bbc4934bc985e6) (w 0x1f8c5dc80cb09c6 0x2f2452483c49773 0x2ee417981c5063a 0x2ee45e8851305de))) (q (q (w 0x29262898bc305de 0x2ee644888971399 0x2dcc4094a499492 0xf7c34585e90bee) (w 0x130c26381e50c96 0x1f3440b80cb1612 0x17b42fe86b696e7 0x1294005868b0d6a)) (q (w 0x7dc0f4864b094e 0x1fdc0658b090986 0x205c3c188031012 0x292435bcb730f9a) (w 0x7143fe4a498a26 0x1ada4f5c66313d6 0x29244278855139a 0x28240b1873713d6)))))))) (q (q (q (q (q (q (q (w 0x2020b1c3710a26 0x142c51b80111372 0x14cc02c816504d6 0x2d9c55c82970522) (w 0x26ea35bc537174e 0x2eac471816d074e 0x2d9c23685330a1a 0x1a0c29b879d174e)) (q (w 0x53459f89a48e6f 0x1cdc35b81e50022 0x22ac3ce8b6702d6 0x1ade341853706ce) (w 0xbc40408a231799 0x1b9a39bc79d05d2 0x1cc0d486c50ef2 0xbe410f80830dcf))) (q (q (w 0x1e6c1bd82b3066e 0x238a4d2c827119e 0x186c39b89a50d3e 0x5fc35b82c30c7a) (w 0x123457285510332 0x2e9c5b3811711ba 0x22ac17e86830a6e 0x235c289866306ce)) (q (w 0x20408580bc8d6f 0x5941358a370022 0x5ac14b829100b2 0x1a0c29b8ba716ce) (w 0x110c4c689de8217 0x17b446d819d0346 0x1e6c4ff85c115ca 0x1cde33188cf1192)))) (q (q (q (w 0x9340d1821f1619 0x10455981e91652 0x42c1618737104e 0x1a2c46a85e90b32) (w 0x12941ef83e107ca 0x1284325864f0946 0x2c6426388d903ca 0x1f640658acd1442)) (q (w 0x235c1b388ab0d6e 0x233c3ce888d119a 0xdc4289879b1192 0x26741c9410b82c6) (w 0x5b235bc683174e 0x1adc5d88059149e 0x14dc0b58b8516ce 0x2ef41e347378d06))) (q (q (w 0x42c39b8683170a 0x1adc5d681608e6f 0x5ae341853702d6 0x128c4d2c4df0f65) (w 0x1edc3c080cb1632 0x13fc0b5802d0062 0x58c085866b0e6e 0x2d9c35b872882d7)) (q (w 0xbcc1758537174e 0x16ea35bc683170a 0x1a843e547298aea 0x1ca43de8aa906f6) (w 0x12343dd863d0c36 0x1f043c48b4305fa 0xc43db87a50f2a 0xb0c28986b7005e))))) (q (q (q (q (w 0x6c41e246b785de 0xbcc17580810e53 0x32c57789a48e6f 0x1cdc01680310f02) (w 0x5ac35b84ff1776 0x2e9c29b85130cd6 0x5ae0b1810b0d06 0x1a0c5d3899d135d)) (q (w 0xd9c0b587990216 0x154420484cc8d6f 0x2e1435b83c68e6f 0xf1a4cec6830216) (w 0xa5c02c81691766 0x794325868b0bd2 0x1f5c0658b090986 0x14dc0858ba7133a))) (q (q (w 0x5ac28983670d06 0xd9c34f88c68217 0x123431e861b0d6e 0x5ac45888c11176) (w 0x42c161816306ce 0x7040b381608217 0x212c1ca8bb682c3 0x5a61b883671092)) (q (w 0x18f40b5c61b0d41 0x21844cec48d0d6f 0x2cbc1ca81690586 0x216c1b3884910a2) (w 0x13620b4c3711096 0x26be3c685c10806 0x13744dcc3f5155d 0x10455980e110c2)))) (q (q (q (w 0x17a42cc89af103e 0x128c1ef868b10b2 0x131c0f284a10c96 0x1f440658a211632) (w 0x2d0c42e816909fe 0x42c423885b10a2 0x19ac3418b67174e 0x42e0b183710a26)) (q (w 0x42a0b4cb8f0981 0x24244e649af971a 0x1a0c5c28b9d1282 0x2041c98bca9377) (w 0xbcc1758683170a 0x26ee50689bb1282 0x7a425384a5133d 0x277e58484c303ee))) (q (q (w 0x26ec4f5ca0d1039 0x1eac4e687849377 0x22ba3d1c9bb0f46 0x42c3d187ab916a) (w 0x27323d1c367135e 0x1ff2457c90d11ca 0x17a4540490d9772 0x192c1f1868b11f2)) (q (w 0x288426184c703ca 0x144c4e687dd0196 0x24d458e8930935f 0x48c418840b0b82) (w 0x239c23a86631566 0x2c1c1f1892d07c2 0x249c49685e90b32 0x12941ef83e30d16)))))) (q (q (q (q (q (w 0x128432584a3094e 0x2c2426184c703ca 0x26bc24087e30196 0xbf43318513154e) (w 0x5ec1c548af915e 0x89c5948123066e 0x263458e800b0816 0x1dec40a86ab0e3a)) (q (w 0x1cec39c85c10eee 0x17b44ef844316f6 0x1a0c22282fd0cc6 0x7440488030f06) (w 0x130c25284a70c9e 0x204c2f4859907c2 0x79426383df07c6 0x205c28980cb1612))) (q (q (w 0x32c261864b0d16 0x22bc1b387cd100e 0x144c3d181630216 0x1a7a0b1c10b121a) (w 0x27340854445872a 0xdc40b18855109e 0x42e1b881630ff2 0x2d9c1d28a4f06b1)) (q (w 0x42c3ce88e3062a 0xc5453b41638d06 0x1ce61b388aa8d57 0x5841e3416382c6) (w 0x25ba0b0c683071e 0x32c584473b83f2 0x22be1cd8ba08f47 0x277a486c3670fad)))) (q (q (q (w 0x192c34585fd0bda 0x22cc41289279632 0x32c1b388ad0f2e 0x22bc1e1490d921a) (w 0x5860b1810b02c2 0x22be18a838f0691 0xbc3e5839b068d 0x58c0858161005a)) (q (w 0x1f3c0fc87ea82c3 0x2045c087289263 0xbcc1758683174e 0xd9c45787988e53) (w 0x584394802d005e 0x4e20b0c10b02c6 0x23444e64163809e 0x231a394c1611196))) (q (q (w 0x26641b3838f0736 0x26be45a8b60915f 0xe6c3e589411701 0xb4017833e9377) (w 0xbcc4dd83c4867f 0x137a457c1c5115e 0x22bc39449cd820e 0x20040b0c10b02c2)) (q (w 0x1ca44f58bc08e53 0x272c433416182c2 0x22be2f688608e53 0x42c0b087291095) (w 0x298c471410b86e2 0x54402f844e82c3 0xa3a4efc16f02ea 0x5824ffc17106aa))))) (q (q (q (q (w 0x582504c9ff00b2 0x7945104a238376 0x1645aa89ff017e 0x1e74468810b02c2) (w 0x1ce43ce88d11446 0x28dc1ae4161911a 0x63c0c9817104fa 0x2364309844e93ff)) (q (w 0x28840f281f9052a 0x209c05f815106aa 0x2741788b5502e2 0x232c4ff808100b2) (w 0x1ce4159879d11a2 0x5860b0888d0216 0x2f214ac3df0981 0x52406980fd096a))) (q (q (w 0x28dc0408011089e 0x288e1488ab904d6 0x288a4efc0bf13bd 0x2d52511c29700b2) (w 0x297c1474a49964a 0x28dc1ab4a4f82e2 0x288c527828514bf 0x232c0858a489447)) (q (w 0x277c1924a498f3a 0x42c5248a2303ca 0xbf43ce88d11196 0x2041358a5093bf) (w 0x232c4ef81bb035e 0x277e39c879d11a2 0x232c0858b2502e9 0x9f452f4a238f3a)))) (q (q (q (w 0x2041578a509493 0x2924511809d035e 0x232c468879d13be 0x58644681610e72) (w 0x42c51081e51411 0x1f64065879d11a2 0x90c593882693bf 0xcdc5948a21042e)) (q (w 0x66406582fd0cc6 0x90e1bd87d913be 0x5d40b8814d01b9 0x27fc0408059013a) (w 0x42c18e82430566 0x90e3ce88d11196 0x28dc159c14d06b1 0x2e4c58c49df8022))) (q (q (w 0x277a504c51d13ff 0x90c4efc79d1196 0x200444681610e72 0x90e328832482c3) (w 0xd220b0ca6102c1 0x1de43774a23944e 0x1a8e00582070d46 0x20044ef81610e71)) (q (w 0x27450941618e72 0x277e28e8b088e73 0x1a2a0b0c3cb02c1 0x9bc1474a138a3a) (w 0x1a9e353800a944f 0x28de0058a870dad 0x1b6c365c6cb00e5 0x293e1ff8b1e9493))))))) (q (q (q (q (q (q (w 0x294625180ed099d 0x168a52fc3ff0b65 0x2f4c2af4a618ace 0x14744864a778d3e) (w 0x2a065218a76921b 0x9b2095c02b0255 0xb40894a878576 0x100e1ec84028227)) (q (w 0x15da200c3d90801 0xf6c25b457787ba 0x2ae6017823c896f 0x18aa11cc02f0471) (w 0xbc11d462b8906 0x8f615b823c8477 0x452087c02d021d 0xb40884115805a))) (q (q (w 0x127e23f849e8223 0x14223fc47f0939 0xac02940518056 0xfc61eb83f080a7) (w 0x1a8224ec483151d 0x9407c4a8f874a 0x3ee01280fa81f3 0x12522a1c47b0a85)) (q (w 0xa41fc449588ee 0xfee01483fa87f3 0x10a1fec02907f9 0x8c02240438046) (w 0x11e0118046808b 0x15121f5c3cf07d5 0x11f4313454588f6 0xfb61e783ec8c4f)))) (q (q (q (w 0x188a24bc477092d 0xf542b9462388fa 0x12be1e984ae8ae7 0x3da116c0270459) (w 0x9c11540f7804a 0x8be013822e8457 0x279a312c47d0c49 0xc5453749e7809e)) (q (w 0x10161ec840494df 0x26322c9c5c10b25 0xc541a1498d8cce 0x2aee2988aba960f) (w 0x271a58ec3ad0d39 0x1fc52c49c78046 0x29661ea8b1a80ff 0x2c324c5c6691315))) (q (q (w 0xb745e34b0d804a 0x2c7e2268baa9637 0x2a544c6651511 0x1abc00546b58d6a) (w 0x2e359800a8d5f 0x1ca359c6c900e5 0x1b3403946c58d8a 0x110e39f844280e7)) (q (w 0x12ba364c74d095d 0x1d742b944af8e96 0x1a063be86808ae7 0x1c6a366c7790e59) (w 0x1de43b5471b8ef2 0x1b163bc86c48e5b 0x1b42361c77b0d85 0x1dec38846d18ef6))))) (q (q (q (q (w 0x1c9e3bd87268e23 0x1a9a39fc77b0ec1 0x1dec53846a78ef6 0x1cc63bb87308e97) (w 0x1b62369c7770da5 0x1ddc37946d98eee 0x1bee3bb86fa8de7 0x15ca257c777095d)) (q (w 0x1dc43b245738eee 0x1abe3b886ae8e9b 0x2a35fc7590d7d 0x1d64039400b8eb2) (w 0x110e3ac844280e7 0x1b72360c7230d81 0x1c8c37246dd8e46 0x1bb639186ec8dcb))) (q (q (w 0x1bfa37bc7230ded 0x1c8c38346ff8e46 0x1c6639187188e0f 0x4235ac7230d69) (w 0xf5c00843dd87ba 0x111e223801087af 0x421edc3db0021 0xf6400843cd879a)) (q (w 0x1136226801087b3 0x42391c79f0021 0x2394008475991d2 0x1d8642780108ebb) (w 0x423b2c82b0021 0x23e4008476b9212 0x1dde40280108ee3 0x423bcc8fb0021)))) (q (q (q (w 0x21c4008477b91e2 0x1e7e46580108efb 0x42402c8910021 0x1f74008482b9202) (w 0x213e48280108fbb 0x42438c8f50021 0x3c227401191fe 0xfe61e883f8801f)) (q (w 0xff21fdc3d107f5 0x11e41fc43fd87a2 0xfee23c83fa87f3 0x100a1fec47907f9) (w 0x120420044038902 0x8f6017823c8803 0xf621e6c7a10799 0x8439143d98062))) (q (q (w 0x1c8e3d48758889f 0x1d72202c4810809 0x1e343b044818f4a 0x1d763c487648eb3) (w 0x1dc23b0c7cb0ed5 0x1e143bb47658f76 0x1dc63de87788ed7 0x23b23bbc7b30ef5)) (q (w 0x1e443be47798f5e 0x1df63ce879e8ef7 0x20aa3cfc7951009 0x1e043ee48058f86) (w 0x20ae3e3884e8fbb 0x42427c7b710e1 0x19a452840118f82 0x1fe03d807e90e3)))))) (q (q (q (q (q (w 0x1df2354c0250d51 0x81a448c8d1001e 0x1ab43778adf0c06 0x3c3bc420796a6) (w 0x55422648cb9246 0x234418c835c91a3 0xbf419c48e5889a 0x1fdc0fc881291d3)) (q (w 0x2040a4835a91db 0x17dc41e43938726 0x15ac32a48f19072 0x23e62b4865491eb) (w 0xe4e17582f30725 0x23ee18a83a506ad 0x23fe18083030d59 0x1132480c1511541))) (q (q (w 0xbbc1e449058632 0x2bf40818b069213 0x26aa528c38f0782 0x2782538c3cd0e46) (w 0xa3a592c2cf0bda 0x2d408a4b2780b2 0x20a44d54b2f8322 0x11a41f84b3f905e)) (q (w 0x1ffa5a1c5950b22 0x2d9e3fc8b6186c2 0x2b525b9c2d70c7d 0x26f41fe4b7b83ea) (w 0x79c12549bd88f2 0xb5431f4b858436 0x2e4e10d8b0c971b 0x2c025d0c00f1009)))) (q (q (q (w 0x1a4440d4ba793ba 0x2e4e10f8b929757 0x24725d6c041155d 0x19b4348897b0b86) (w 0x2ece007876a9763 0xcda5dbc00f13dd 0x17a431f4bb99726 0x105c25f85569777)) (q (w 0x2f1e020848d158e 0x137a5e4c00f0eb1 0x12cc1ed4bcb87ea 0x2f3626f84db0062) (w 0xca25e7c48b13c1 0x213c5e8c31301ae 0x2b9c2ae896897a7 0x27944b9897f07c6))) (q (q (w 0x2aa45d8897b0082 0x2ec61be83050fe6 0x25cc2de8211145d 0x2b9a517c3df07c6) (w 0x28bc4bf8bd58082 0x13a4272891d12d2 0x2c04554895d12f6 0xdf418287f31762)) (q (w 0x13a43364a2f929e 0x17ec56c4bb18b86 0x2f661b0886497af 0x1a444628887145e) (w 0x2f6e16e8816945f 0x1a445eec35f1189 0x35c4024a2f945e 0x5d4146869497bf))))) (q (q (q (q (w 0x22145d58bdf065e 0x218a146ca2f1306 0x28bc461828d06c2 0xa3651788c306be) (w 0x1dea388c7110d8d 0x7e41924a2f801e 0x2f8e25384c297c3 0x93a5f2c4e50ab9)) (q (w 0x68c0934be78082 0x50c1a94be98076 0xbcc5224beb84ce 0x35c4154a458796) (w 0x25c5d5817517db 0x24f41e583c51486 0x238444389870f8e 0x24741ef8bd49757))) (q (q (w 0x27942ba84e90b2a 0x13a44f64bef8b7a 0x2fce065832497e3 0x25cc5f981e517dd) (w 0x2aa44ae897b17c2 0x169a5f7c0cb1602 0x27745f74bf58ace 0x25fc3f9894f060a)) (q (w 0x1cc41fd4bef918a 0x10042db4bf78d66 0x27942ba85bd09de 0xcec10b822312f6) (w 0x3b419281f912e6 0x25a45f2895d0cd2 0x2eac065898717de 0x23143e38983060a)))) (q (q (q (w 0xa34348894f0fe6 0x2eae1fa8410851b 0x186c2c785b307be 0x15d431f863d0bd2) (w 0x2fbe242855e97cb 0x2fe628a851b0e81 0x18aa5fdc3e30b09 0x17ec5b242b5856a)) (q (w 0xad434d4bfd85aa 0x314066899e856b 0x3006187832697ff 0x1df2601c2bd0475) (w 0x123431e4c0581ae 0x300e6018344980f 0x302616e81a5077d 0x225e44b800f0f3d))) (q (q (w 0x1a62605c1a51021 0x2bc0884c0d8c36 0x303e1a08345032a 0x28ba608c1f50b05) (w 0x304e3078a2f90ee 0x48a60ac1f117cd 0x230260bc0250046 0x7c45da4c1986be)) (q (w 0x306e0708348976b 0xe6457e4c1d842e 0x254260fc3cb078a 0x5aa610c37b0d3a) (w 0x16fc2c74c2386f6 0x14542614c2587de 0x15a42c14c27894a 0x2c406e4c298bd6))))))))) (q (q (q (q (q (q (q (q (w 0x30b64e589849857 0x272c4c34c2f914a 0x27b627789ec9863 0x30c4619c35f11c1) (w 0x30c645388c5110e 0xca461acbed1035 0x13bc57c4c37861e 0x30ee16183ca9873)) (q (w 0x30c261ec39b0789 0xa3434888a7186e 0x30c6007875c851b 0x166261bc5f915bd) (w 0x20c46184c3f8422 0x30c634888409063 0xf9c3a5428d851a 0x310e61485871883))) (q (q (w 0x311632a857d0989 0x7ac0fd86a7094e 0x30a46208ad2988f 0xfa43534c41988e) (w 0xc2c1868c49898a 0x1952620cc410ca6 0xc2c0f5856b171e 0xb7c24980909897)) (q (w 0xf5432a40918076 0x15b43a54c4d87a6 0x131422c83ec989f 0x1c9435384a70986) (w 0x3ea628c6c50d8e 0x314e25184a7146e 0x24262ac1e706f1 0x309c62040918346)))) (q (q (q (w 0x32462586a698af 0xefa62ccc570186 0x195262dc2db0342 0x39c1f083fd189e) (w 0x123420b8415094e 0x1a9c39880411566 0x305c36386b318a2 0x25d2073cc27189a)) (q (w 0x48a627c86713ee 0xfb4000803501f6 0x1b1436587250db6 0xb0c1244c5d982e) (w 0xf4c1e784c498bf 0x130c22c84c498c3 0x418680e688b3 0xb541bc4c63800e))) (q (q (w 0x177c2ed863718cb 0x318432a84590e96 0x146c2a84c67984e 0x86c1c64c698916) (w 0x50c62a835303c6 0x309c63086a704c6 0x932635c6df182e 0xde41998c6d85aa)) (q (w 0x97c1bc4c6f86a6 0x48c07d814318de 0x31a43a58c6b006a 0x319c32784a30a8a) (w 0x97e63086df184e 0x7401a8c65049d 0x194c18584c50d4e 0x318462b8c6304be))))) (q (q (q (q (w 0x1cc39086c50e1e 0x1b2c36d87570d8e 0x11643a5425f982e 0x1b1c12f864b0cfa) (w 0x97e60b8c2718c2 0xaa42b9857d0491 0xfb22b9c2cd0c42 0x18f431b848d0af6)) (q (w 0x1a9456f87250ae6 0x176c31b4573859a 0x19542b9c5730bbe 0xb340038001061a) (w 0x8640ed82488e1f 0xd400e824e98af 0xb3462b857298c7 0x12342f583ec8ae7))) (q (q (w 0x1c9430f863d0c6e 0xc2c3568b5315be 0x1c3c63185730caa 0x309c63084c508b2) (w 0x9222b9c2cd182e 0x318435a821918aa 0x87c07d470f8e32 0x1d0262ac123049a)) (q (w 0xd46138c610e1e 0x129c2a28c5518d2 0x305c61385730946 0x1c3e3a986d7059a) (w 0xaa412481f506f1 0x318c1f687410e32 0x1a9439284c5059a 0x31566138c6108b2)))) (q (q (q (w 0x315431b85fb06f1 0xb342628c6307da 0x1a9439287410e32 0x31566138c6108b2) (w 0x934632c2a90c79 0x319e1668041091a 0x319c387864b18a9 0x18fc22d84c68e1f)) (q (w 0x2ee262ac48b0a36 0x128c25380fb06fa 0x11ec2aa4bb98ca6 0xdfc1df4c6b88ee) (w 0xc2c47a83ec98df 0x1d0435286b50e4a 0x2996532865498e3 0x18fc154857f0491))) (q (q (w 0x1972639c2cd0c7a 0xefa63ac3db07ba 0x18444b74c7785ba 0x1b2c30f86b098f3) (w 0x189a3a8c5230ea2 0x29245dc4c7b8ee6 0x49c63b803506fe 0x131a524cc170242)) (q (w 0x18fc5dcc45508a6 0xe040cd8c7698fb 0x11dc23e863c98ff 0x320e18783289903) (w 0x321601280230249 0x154a643c56f0b4d 0xc144474c898a2a 0x178c1a94c4d989a)))))) (q (q (q (q (q (w 0x93c08f83be9917 0x1b1c30f8ade991b 0x1f72647c6a70d5a 0x541264c9181ae) (w 0x6840934c938492 0x35c4f74c958076 0x32660f58582992f 0xc1c19d811b0499)) (q (w 0xb744254c9b8436 0x198c4344c9d85aa 0x32865f7863e993f 0x18d2651c0970795) (w 0x198453e4bef97de 0x329e271855c994b 0x32a649a800f0021 0x18546544cab8c1e))) (q (q (w 0x32be169824e995b 0x290a655ccab12dd 0x272c44c4cb180b2 0x24f4007882a9967) (w 0x1d445f18c8e996b 0x1d4631b863f1772 0x18dc62182a90d8d 0x1b1c24a8c64996f)) (q (w 0x32dc2fc874b0e8a 0x2bd657a849498cb 0x32e631b863f0552 0x195465dc30d0d59) (w 0x189c32f859d043a 0xaa403986b30ee6 0x32f609f80ac8b3b 0x3234356811d061a)))) (q (q (q (w 0x1b141bf8219077e 0x18f424a87470e86 0x93c01a803b0b3a 0x10dc16e8be70492) (w 0x1312646c67f0882 0x1d0435a84a70186 0x32fe2fc85eb0afe 0xdfc152c2a506a5)) (q (w 0x1ab4362830d027e 0xec24a87470e86 0x4fe33f84370082 0x3194660c4a51919) (w 0x330e1cd834298cb 0x229c0708cc5861e 0x130c2a78af10242 0x122c64784a70186))) (q (q (w 0x240c3e286370c7e 0x32fc31f84931276 0x240c3e281fb03d6 0xe6c1a04cc79276) (w 0x87c4538cc9861e 0x32dc2fc874b0d8e 0x92412782170076 0x240c3e28cc71852)) (q (w 0x38c0904cb79276 0x17e43a54cc78186 0x229a621cc291886 0x332e07080e9198a) (w 0x1ab2666c3890671 0x310406180c91896 0x2eb2667c6b30d8e 0x11642628c5d137a))))) (q (q (q (q (w 0x191433086630cbe 0x2a5a12fcbe904be 0x13144bd83df0aea 0x20254bc6450cbe) (w 0x14440a58afd137e 0x15cc31b84a10bd2 0x24f449d867d0c3e 0x317640d82990f8e)) (q (w 0x168a387c74b0e1d 0x165c2ba897b0442 0x32d432785e907de 0x187c62e85730c6e) (w 0x2a5c62a870f0cfa 0x1f1412f8c67123a 0x25cc470893b1206 0x2a5e32f85a08ae7))) (q (q (w 0x932300c60118f9 0x316465c4c1d983a 0x190c32483e70d8e 0x160c2c382a90076) (w 0x18dc5f38249049e 0x316616a85fb03ea 0xcea63ec61f0c6d 0x198c35986a9043e)) (q (w 0x19f43a046a9860a 0x11ca668c6cf01ce 0x17a424283ef00be 0x317431b863d196a) (w 0x319c48e89730c3e 0x129c1f68abe88e7 0x1d0435286b50e4a 0x11ce6688c6708e6)))) (q (q (q (w 0x311e0f58cbb188d 0x20ac10b80b50691 0x1d0262ec1eb03c6 0x161433e867f07ce) (w 0x1ab42b581eb1896 0x31ba65dc6cf0d66 0x7541264c6f834a 0x2944154cd1849e)) (q (w 0x2b5c36586db01f6 0x325416e8c7f18de 0x1f1449d86630cc2 0x1042ce824c99a7) (w 0x18f431f891d0bb2 0x157c2ae848509c6 0x25746318cd312d2 0x19043228661098a))) (q (q (w 0x31fc49d89030f8a 0x39a2cecc9505ba 0x19543a08c410ae2 0x1b3c3638351006a) (w 0x31dc0938a49069a 0x31540d28c6f184e 0x39e64a82dd18fe 0x39c6678c471981)) (q (w 0x325463f86c70d66 0x19fc22c8740869b 0x3232524c64b0cfa 0x333c1a684a503f6) (w 0x325463f86cf1492 0x32fc3a8434d81ce 0x32e409f824c8ea3 0x1314639857f0c6e))))))) (q (q (q (q (q (q (w 0x7ac3a88437094a 0x3194124413f85ba 0xb7463f813f1852 0x87c629413f992a) (w 0xf8c12681eb098a 0x4fc0208ab317ce 0x93a09fc2dd18fe 0x4fc3a8c03503f6)) (q (w 0x39e07382dd069a 0x84409fcbed065d 0x39c4b9836110ca 0x24ec48187c50b3a) (w 0x25fc40d835f110e 0x1ab2073c7f3118a 0x31dc1a786b318ba 0x1f1404881a518de))) (q (q (w 0xb7463f893b1206 0x1574271847e869b 0x2ddc1a689690abe 0x3164432805f00b2) (w 0x24f449d89030f8a 0x25fc40d8c7f0f8e 0x261c321864700aa 0x229c187866112ba)) (q (w 0xd361af88870cc6 0x2fc197821117b1 0x2446378cba869f 0x167606480c305ba) (w 0xcba53bc19314ed 0x2fb61278bd983ca 0x20414c8cbb0076 0x24ec48187c514ee)))) (q (q (q (w 0x2fc16e87c7127a 0x261c3f980c90186 0x219402c859d12d2 0xd3c4b98c59069a) (w 0x3240b7817500aa 0x1f1407380bf0186 0xd7c443893b1206 0x23144bf881b18fe)) (q (w 0x68435940e78fe6 0x1a44073894e869b 0x30f445340e7851a 0x8442b9434f8cc6) (w 0x187c31b85ef10ca 0x32dc12f89730e1e 0x24ec48187c5063a 0x309c62a898711c2))) (q (q (w 0x7e4239881a84bf 0x21940f281f703d2 0x221c17f8365064a 0x31546138be904be) (w 0x238449d89030f8a 0xcdc3a88b9284bf 0xe6c45383050672 0x20c17983c706f6)) (q (w 0x1f1462c88651502 0x1f1c49e893b1206 0x318c209891c88e7 0x2e4c55589bd006a) (w 0x25744bd8217043e 0x2c045548339066e 0xdec1cd88a7060a 0x2a0404182f3078e))))) (q (q (q (q (w 0x24f449d89030f8a 0x12943a545738f8e 0x18fc1f685ef098a 0x2b1c0938495006a) (w 0x2d443a18b110c02 0x167635986c70d8a 0x1f1c49e80831501 0x2bb410f83368c03)) (q (w 0x229c18286010b3a 0x253c2b98865187a 0x1fcc49d89030f8a 0x11cc4b9896911c2) (w 0x25fc47087f3129e 0x261c1a7825f12d2 0x253c3f988e112fe 0xce212fc8e11876))) (q (q (w 0x229c0be8473860a 0x15ce6658c3d0242 0xd944328afd0795 0x97c0bb8573110e) (w 0x261c1a787c7127a 0x25a212fc7f311c2 0x1aa404180911502 0x240c3e28c9b0d5a)) (q (w 0xd3c3e3893d1276 0x15406480c312fe 0x30f445380bf02ea 0x32c443245739036) (w 0x24f416182d5078e 0x332c666459d8f8e 0x229c182859d0ae6 0x221c40d8175187a)))) (q (q (q (w 0xd3c12f80bf0196 0x23843f9894f130e 0x1bbc104425f92fe 0xcdc5c98338869f) (w 0x79c10d82488ae7 0x180601a873c8b3b 0x1ab2387c59d0d5a 0xf1c35982c31936)) (q (w 0xc142b9837b070e 0x2314073825e8e7b 0x1972073c28d0d22 0xd7c410425f8962) (w 0x272c411428d904a 0x39c61847518cc6 0x23dc3dc89e0927b 0x31844f04a779256))) (q (q (w 0x16fc2c84aed982e 0x187c3624c318aea 0x1d0c356874b01c6 0x18dc24a87470e8a) (w 0x331c6384c478c7e 0x161c321864f13c2 0xb3412385831852 0x49c01a803b188e)) (q (w 0x1d2a62acac70242 0x6b458886e90c3e 0xc3425380ac98b3 0x165a62ec7470d5a) (w 0x31962f486891592 0x48c24a803518b9 0x31640bd81791566 0x317631f8637011a)))))) (q (q (q (q (q (w 0x3152637c56b1931 0x31566378c8518c2 0xf5463fc569133d 0x30c06484bf0b02) (w 0x31566378c8518aa 0x323623b847d0c69 0x147428c852118aa 0x315633d85f70d16)) (q (w 0xfb264cc7430929 0x2b1c09384c7006a 0x193c0568c709963 0x30a42c386510c86) (w 0x48c01a82470b06 0x2c440bd81791566 0x318462e82cd05be 0x1e4a65bcc6f182e))) (q (q (w 0x318c1f64cbb954e 0x18d43298c8a9983 0x1d0c1f68495098a 0x6140c08b530e4a) (w 0x311c1668c51198e 0xd40908ac7190a 0xd4a623c1270076 0x78a645c1850302)) (q (w 0x125431f8247048a 0x187c64586c50e86 0xc2c2b882630bce 0x4845638c85188e) (w 0x189a623c1270076 0x191432783f90b4e 0x131450582cd048a 0x12541f686350c7e)))) (q (q (q (w 0x1dcc39787450e4a 0x311c221874b0d4a 0x49c01d8035158e 0x22746538892988f) (w 0x211a665c663174a 0xbec182832d0422 0x309c5e28cb0999f 0x30c44504bc598c2)) (q (w 0x211c44985a10422 0x193c2518c9b07f2 0x1c941f684c10c8a 0x1d2c35286b50e5e) (w 0x32406185790e82 0x224c555889a99a7 0x169411c83871142 0x86413082ad18ae))) (q (q (w 0x2d4c36283f90532 0x130466087250d9a 0x334c252853f0a7a 0xab606480c30af2) (w 0x16961e983cf0981 0x2f1405f8c830559 0x2f1c249862d0c66 0xda4520855318d6)) (q (w 0x17f42f48c850af2 0xab634485a50bda 0xcb4316c3130f3d 0x2782366c8470422) (w 0xcec16682df030a 0x198c10d8c9b066e 0x2fc3a086b50d9a 0x334e08d824a9937))))) (q (q (q (q (w 0xb7c36382671915 0x1bbc1048be7059a 0x1ab45a986a70e06 0x319c3928cc08e07) (w 0x33564f086a5059a 0x335e23b847b0aa1 0x305c2638c2719a9 0x334266accd70b4a)) (q (w 0x33665a986c5059a 0x1b34317821d1385 0x1a9c29e8cd1137a 0x123455786c70aa2) (w 0x336439283ed18ce 0x169464d84a50982 0x32406180bf19ae 0x2a9a10ec57919aa))) (q (q (w 0x333c10e87930cc6 0x2fc08f81191906 0x1a2c2fe85ed19aa 0x19ec28e819d0346) (w 0x1fe210ec57906d2 0xc9c108875901ae 0xd4a66cc30f1906 0xc2c0bcc17d02f2)) (q (w 0x18dc62e8c590bc6 0x18fa62ccc8d182e 0x336e16f8c5d811a 0x33446608c630e05) (w 0x1c0e01d82df0246 0x148466ec5fd0d15 0x2d4c0bc8b0e99bf 0x195464d85710bca)))) (q (q (q (w 0x1a2c66d85190976 0x30c33d8c4d19be 0x2fc6678cbb0192 0x67466a45e586d2) (w 0x2c3e66b8be9178a 0x2f1619782870781 0x15cc1c486ad0d51 0x32da354c663060a)) (q (w 0x17dc62a868b0a32 0x19ec66f88cf11b2 0x337c62a8c4699ab 0x1a2c28c8c8d18c2) (w 0x31fc2c04c478cf6 0x23243cd88d918de 0x338606b884e98ff 0xe1c4f04ce39022))) (q (q (w 0xec01a85730712 0x384662889899cb 0x23ac3d6812115e2 0xe341a94af19242) (w 0x48c39080e50156 0x323c1238073061a 0x18d431f8c730bc6 0x1604578819d0a9e)) (q (w 0x1eb4614856903f6 0x2fa4469892111d6 0xd45784c7398de 0xb3431f4af1824e) (w 0x33160ce854f13c2 0x19541c386cf0d91 0x3a401a85710ae6 0x49c57880e501da)))))))) (q (q (q (q (q (q (q (w 0x248447587ad0242 0x1b2622083050cc6 0x339e09182450675 0x145c6728cc5024d) (w 0x1a2c1828be90a3e 0x1952662c6630cf6 0x86c282824903b6 0x49c578863319ca)) (q (w 0x23ac3d685530aae 0x141618286631242 0x33a6166821f0499 0x33961828ce513c2) (w 0x47435484ad1979 0x243a256c305006a 0x25244de8c31155e 0x1aa63d68223043e))) (q (q (w 0x1de265ec0410825 0x492675c8cb029e 0x18da676c19d01d2 0x2e045e24cef8586) (w 0xc4c3bc4bc580b2 0x1f2448389e099e3 0x33d6108832e99e7 0x30c06484bf18fe)) (q (w 0xcba63fc8cf017e 0x130267bc211180a 0x22c0934cf9894a 0x33f6189801099f7) (w 0x21844b78211065a 0xcb4189876099ff 0x34064ba88670422 0x2b7c2528b910981)))) (q (q (q (w 0x198c1828c4b0d5a 0x21840ba8bc51146 0x1f0449a87bf102e 0x5d249ac0bf0b4a) (w 0x20744338bc5978a 0x340e57087cb1282 0x182e30584430ecd 0x1cc3b3c70d05cd)) (q (w 0x24d649989349a0b 0x21b2683c3051551 0x3342684c36306ce 0x3342685c03b05be) (w 0x1cc353870d05ce 0xc4c3ee42e78d8e 0x844686c32d0e1b 0x31bc687cc910fd6))) (q (q (w 0x1964648832c9a23 0xfa40fd8ad29a27 0x345e10883269a2b 0x2b1c262817b18a5) (w 0x27ba629c3e31566 0x346e1938d198626 0x17c4f7814f176d 0x22d464b817502de)) (q (w 0x347664b832e829f 0x212468fc7ff0422 0x932690c8ab06de 0x33dc66a4d238666) (w 0x146463f851d1002 0x1a2c29083691096 0xd8c46e867b06c6 0x33dc4004c7f927a))))) (q (q (q (q (w 0x17dc2ff88d91096 0x24cc5764cd586c6 0x1e0c40189e099ef 0x2b7c2b586ac9a4b) (w 0x34a606486ac9a4f 0x24ba695c0d70e45 0x11e42b28575152e 0x9840f1492f88fa)) (q (w 0x15fc3568a978432 0x3454329864f094e 0x34b62d284c3098e 0xc2c0f5856b152d) (w 0x34b406180c90d5a 0x22c1274a978b4a 0xec26381270afe 0x33541b188dc9a5b))) (q (q (w 0x160263fc93d18fe 0x31542b48cb7097e 0x1a2c29085190a3a 0x316262acc8d0cf6) (w 0xed46238cdb1876 0x1a2c29085190a3a 0xe3262cc43f0cf6 0x98c32a83530cc6)) (q (w 0x1c840a1830b0ae2 0x1b1c03986df0d4e 0x332c2f24cd5887e 0x32143dc8413178a) (w 0x1e9c01087830f16 0xda41da80290046 0x12fc05f8c8d0a3a 0x31f22f2c67b0d16)))) (q (q (q (w 0x2e6c4ba4c7d859a 0x5d402c892d0f76 0x34c61c485729a5f 0xc4c3cf8d338cc6) (w 0x84466c8ccf065a 0x15ca697c1771a5e 0x333c3fe837b0cc6 0x204c57e8cd9078e)) (q (w 0x5dc69787851016 0x333c69988468f0b 0x33543c2885d19b2 0xd3a66ac43f076a) (w 0x34be127834f96a6 0x34ce01d82df19a2 0x12ec2f28c7d19aa 0x316405f80c30192))) (q (q (w 0xed418e843f18aa 0x19ec345851906d2 0x193c2d34c55991a 0x914262865f18b3) (w 0x18d431f83ed0c4e 0x48c1fc8495006a 0x5fc0bd8ca51566 0x1db439281ad00da)) (q (w 0x336c39786e90e8a 0x311c3a586a5196e 0x148428c851d18c2 0x311e646867b0d16) (w 0x223a65bcbd90b0d 0x336466acc4d0cc6 0x326a53bc9e114ee 0x1e14185885d19b2)))))) (q (q (q (q (q (w 0x34d605f87410d6a 0x21344018bc519a9 0xd4a473c8e70f42 0xb3413086370556) (w 0x1b8c69a89e10286 0x1d0435a830b0d62 0x1d0435a8d0b191a 0x12fc65b85e511ce)) (q (w 0x311c05f80c30192 0xda41da8c8d18aa 0x19ec34585210a32 0x311e61e89808bcb) (w 0x19541828c559146 0xf8c66acc471996 0x342e2b485810972 0xfe42d386250bcd))) (q (q (w 0x282c10d857104c6 0xfb462a8ccb18a2 0x1cd43958775006a 0x2c443678127158e) (w 0x305c21f843d076a 0x198c4514571988e 0x10f41828d308c4b 0x5ec5634c51887e)) (q (w 0x3a46664d379566 0x34ee62a8d39860a 0xc1469ec3870ae5 0x2ada69fc43f087a) (w 0x15c462a8d41860a 0x15c662386251a76 0x2992312cc470c49 0x129c07280ab071a)))) (q (q (q (w 0x1bbc38d8b53061a 0x2dc21c6c43f0412 0x25da21fc92d0f76 0x10fc48c89591556) (w 0x105c62a82231302 0xc741c68c631416 0x85c1278cd1076a 0x2340458625049a)) (q (w 0x20c01d8123024e 0x15c41c6c06700ca 0x160221fcc171a16 0xb0c5cf45718ad2) (w 0x12fc2b88cfe8e37 0x335221fc43f017e 0x190c322866318a6 0x34f24bbcc61182e))) (q (q (w 0x33dc629c30500e2 0x25dc6308d3b18aa 0x31141274cd59a2a 0x1ab4045830d094e) (w 0x1a401d8adf024e 0x31bc68a897719aa 0x33da4bbcc61182e 0x34ec62a8305156e)) (q (w 0xccc1a946258c4a 0x1314505865301f6 0x8240008c630286 0x3344127824d04ce) (w 0x1c1437a86e30116 0x1ac409181270dae 0x19401d874b0886 0x25dc312806900ce))))) (q (q (q (q (w 0x2782312c31d18c2 0x25de62983051a62 0x2fc25f8cb719fd 0x14842f2843f0c4a) (w 0x1a2c1b4851d0a32 0xc133443f8cf6 0x1b469b817907da 0x1c143928cb1035a)) (q (w 0x1d2c22186a50dd2 0x8442cb4179898e 0x214c495892f0bcb 0x5e439287028c4b) (w 0x129c1ef86250d4a 0x130c2638653094a 0x305c6308689161e 0x17a41da831d0cf6))) (q (q (w 0x17f42ff85f70bda 0x30f465e8cca82f3 0x198432f8d0307fa 0x19541668c568e07) (w 0x1ab469a830b14ee 0x24be05f88e715be 0x9c00282090495 0xab2587c023156f)) (q (w 0x1e1439e421d843a 0x1540488663017e 0x1ee45e28175113e 0x2174409892d0f76) (w 0x30c2fb8cd7043a 0x2fc2ff88e70192 0x326c44f40558cf6 0x198c6818c3d0f26)))) (q (q (q (w 0x24ba048c0bf0c8e 0x12f41f68041156e 0x1c9422186f5063a 0x2fc47380910d4a) (w 0x18f210ec0c30192 0xd4c02082ab092a 0x3ec1668261024a 0x25dc53b81ad0286)) (q (w 0x2b7c1da8d350d5a 0x1d2c3a286e90dae 0x239c04886b10dc6 0x13043298b0f017e) (w 0x110c37a821d14a6 0x239c06480c3063a 0x15d42cb4091817e 0x227c42388a10422))) (q (q (w 0x198c32f8d03187a 0xfb461d8be681f7 0x2d4c37787250412 0x4f41a9421d863a) (w 0xf1c392837b0d8a 0x10416182cd07da 0x7840ed824b0492 0x874185865503be)) (q (w 0x2f146678cba827b 0x843c1878b0f72 0xf7c07d813d0f4e 0x30c04884a50982) (w 0x24605f88e70192 0x340207dc0631a65 0xb0c02c83c71486 0x2024640885302ea))))))) (q (q (q (q (q (w 0x3ec04884750f52 0x324473868900aa 0x17f40bc80bf0186 0x19ec2f685f70bfe) (w 0x31c202ac5e9063a 0x2b4c5ae84b91996 0x246630800703d6 0x3154356803b1689)) (q (w 0x2b7c623809119aa 0x24cc68a8c61182e 0x17c433d851d0a32 0x2bb2048c43f0c06) (w 0x305c56f8a971a76 0x12943228d2d18c2 0x1c467b413d8986 0x34b4252813d00de))) (q (q (w 0x180c2f880910986 0x6b46424091887e 0x312c356806300d6 0x2b7c39786e90e06) (w 0x32406183b50e96 0x12fc49980bf11ce 0x17c433d851d0a32 0x922031c6050c06)) (q (w 0x24d209ec2a9053e 0x24406180c900c6 0x19ec30285f10c06 0x129c32a4063887e) (w 0x10fa0bcc30d0123 0x35c3cf41ad8d12 0xfb210ec7fd03c3 0xb9c36780410e56)))) (q (q (q (w 0x1b32130cc511a7e 0x341210ec89f043a 0x48c12580e90536 0x98401a8c63003a) (w 0x311c10e838d182e 0xf7c22d86250c16 0xda432284a5094e 0x31840d684c3098e)) (q (w 0x17a41da867b182e 0x33fa0d6c063087e 0x18c0d680bf06d2 0x24f463f843f00aa) (w 0x18e18588f480ab 0x234a0d6c0d70ef1 0x87602a893d06c6 0x147c6628c7312a1))) (q (q (w 0x248447587ad0a2e 0x2c42130c67b0d16 0xab61668ce701d2 0x2a0403c82f3136d) (w 0x25445788cdb055a 0x24843d68261128a 0xc14331880d076a 0xda442b8c1f1132)) (q (w 0x98663789230f5e 0x5d40b7805f19d5 0x215c4068261017e 0x1b244a8426186d2) (w 0xb9e5f4863f0a9e 0x1b8c1c6c14314c9 0xdec35986cb095e 0xf1c07480e501da))))) (q (q (q (q (w 0x31f417382c319ce 0x1eb428b8be9198a 0x198c345892111d6 0x215c60f8899060a) (w 0x248c3d7867b06d2 0xec66d812685cf 0xdec01a8572887f 0xb0c15683c7024e)) (q (w 0x10fc65082ad876a 0x23ac3d682e7128a 0x226433183051242 0x1ebc1b48857183e) (w 0x33c419642e79246 0x844173843f817e 0xda442b8261128e 0xb9e282895084c3))) (q (q (w 0x334410d811d0675 0x93407686a888eb 0x1eb423a84ad0246 0x34e4182892111d6) (w 0xcda23acbe90cc6 0x3b408e837b0d52 0x11d41618ce7078e 0x1eb45f48ce505ce)) (q (w 0xc142f4892111d6 0x15ca173c6631a72 0x23ac09380351842 0x324a23ac3051242) (w 0x11d45888c53043e 0x248447587ad055a 0xab669c8305076a 0x15d461889c9121d)))) (q (q (w 0x88c07d894918c6 0x934072808d042e 0xec16f8123024e 0x19ec34482e7055a) (w 0x17b42f488eb063a 0x17dc4a382110bfa 0x215c60f88990cc6 0x10fc49187af0bfe)) (w 0x17fc4a388570422 0x8744a582610bee 0x2ac93d00aa 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,14942159955973048942596),(7,119860593524883),(8,1196144),(33,9740061028098951421956),(34,9740205143287027277828),(35,9740205152083120300036),(40,109961364504713),(41,109962438246537),(42,36557542860456540724927739540099375129),(49,4501537034272000925731),(57,14942214005766452543494),(63,842270997658984592),(72,4501537032622934736915),(115,66497783024292733092069417),(123,10256632915856673923090),(124,10256777031044749778962),(133,8154023897059201384501),(135,819742003801809042),(136,963857191877664914),(137,963870386017198226),(138,963870386419851410),(149,109961968525449),(158,61026049794084),(159,1135006622906818684),(167,66497783082846675610607674),(176,435807185773673309542933856309),(177,7969898756287098986644),(180,3726656680788855390229),(181,17114316911),(188,4501537032622934810643),(214,99516339626068),(219,8301962670360853946502),(236,88255274428408691668852740),(240,819754648521056310),(259,11419197076555677939049360733958707010131013451780),(277,10846928735012546469922),(278,10847144907794660253730),(279,10847144912193109418018),(284,100067236446375),(285,126455515512999),(286,126456052408487),(289,54429382639636),(303,124259512541362),(326,837768498012233768),(330,108308070047826),(338,36876332954686169194815514),(345,855786745484255379),(346,140203169136817),(348,62266579594166224563601542),(369,1582186420220897410657437207363590),(415,104465887019143),(422,980472087565787576298069237766),(423,2028404384168011847711556643110916),(454,383858783007343586356909008258168525144082),(457,510089633756252594936701231238),(473,1144019321196298385),(486,1196099),(491,13221642374),(492,1630354),(493,14161166470),(494,15234908294),(501,11953868503918762827780),(502,11953940561512800755716),(504,13691846853),(505,15302492357),(508,179226167279687),(509,179227241021511),(510,179227241136199),(512,117661167575174),(513,126457260597382),(514,1049456374277546118),(545,14942340130748496445506),(546,140203706032315),(547,13758513286),(549,869299743993495686),(550,14698037382),(551,1196039),(556,46734747738132),(569,531458844850053142),(575,114912656949392),(576,13422968904),(586,12396644407632368042000),(587,12396716465226405969936),(590,1076457628526428294),(591,123159329734800),(603,119861130453138),(667,138553499295900),(669,75319298277412),(673,1576312652513853470),(674,1576312102422495262),(696,59380809375812),(697,19607695129203419520865495694713159684),(699,15436906723),(713,8707903660212067082409),(718,247724370804678691),(722,6174711875),(754,8707894651363544965293),(768,216197523877076997),(785,1648379043718709294),(787,1648378493627318318),(789,16040902830),(790,100067706298422),(826,136903694819497),(832,14757953772948514619450),(849,2028404381750012634529708617285636),(850,14352044320389790793794),(851,14499438098204019703812),(853,62266579616690819971547270),(854,14647012050793696116740),(855,14794586003383372529668),(856,14794766178158820032578),(857,14610172612439680614406),(858,15089733908562725355524),(859,1148522366168072240),(862,3252489),(863,3318025),(864,3350793),(865,3219725),(866,14351918195407746891782),(867,14462598659850004201478),(869,14794640053176776130566),(871,15089787958356128956422),(872,3219733),(873,3252501),(876,3252503),(878,3350807),(879,3219739),(882,3350811),(883,193137990638882247014325813254),(886,3350817),(888,3219749),(889,3252517),(891,3350821),(893,3252519),(895,3350823),(896,3219755),(899,3350827),(900,11252865191024542220294),(902,99517816045592),(903,8052280037359399938320097612021766),(904,11695587048793571459078),(908,3350845),(909,106113610014769),(913,1196111),(915,3219781),(916,106115154411564),(918,3187055),(920,3252551),(921,3285319),(923,292183169190877664491053064261),(924,927846538478362758),(925,1026882291248734245),(927,3219821),(928,15053020595190753755202),(933,14499618272979467206722),(934,3285357),(936,9408708764687051710504),(940,11543920684),(942,11275485224),(944,2080914),(946,15302017124),(947,122105640140007374858846224),(949,1278098),(952,15436234854),(955,14362493014),(956,1196116),(957,12080791604),(958,12886097984),(975,12215009334),(977,414377898519330841),(981,123709890707514),(1006,10201743384),(1026,16644194424),(1045,16912629884),(1048,119860459012136),(1063,15033581664),(1080,423386199433338905),(1096,119860459208768),(1099,119860459126838),(1111,774687862700204076),(1125,14631403604),(1128,120409073868934),(1138,120409073991814),(1140,531458844581601302),(1142,1026913084486623269),(1144,1026913082406707240),(1146,4501537034272000852003),(1148,4501537037571811065906),(1149,140200283398314),(1151,14647012061241271173124),(1152,986394433817075869),(1154,120409074065542),(1156,869299193298362528),(1158,460564475106958487177854099509),(1171,170159960773531231882384267237159247970310),(1176,8412471985915394564120),(1182,8117405154332609020028),(1220,4353854987593344016406),(1221,436896996973273119),(1222,508963389318815791),(1223,2081021),(1224,4353823459647710224409),(1225,391858252256043033),(1226,454914145604223049),(1227,8412616119797785706554),(1228,1013416031782568093),(1229,8301962670360853979270),(1230,9408695223649988845616),(1231,2150158270771006118228631549427716),(1232,864796144299327633),(1233,17047724257),(1234,972886381230612566),(1235,64987511328574877718732850),(1236,120410953269398),(1237,1582191371073917402547305542893572),(1238,124259512238227),(1239,837765198806908986),(1240,12148162581),(1241,108307600261140),(1242,8301962680807086891142),(1244,896278454763855880),(1245,106115691372688),(1246,30830781559934586322026502),(1247,8707655931444088512657),(1248,121504424476780),(1249,495452587550883862),(1250,855786745484271773),(1251,193140408490553001469529890820),(1252,571996608583481896766594908208),(1253,17114341559),(1254,972895730301067417),(1255,4353927053985890885673),(1256,2072685),(1257,17047134356),(1258,1071983720276500646),(1259,104465887043734),(1260,855784546460967059),(1261,16711999717),(1262,2089023),(1263,4612122914324044087316),(1264,2150158270771006118235229424582662),(1265,18777597042970793841947384013270417414),(1266,136904701681880),(1267,8449514108801221181593),(1268,977391630326628438),(1269,12953542812),(1270,136904567431369),(1271,12483444794),(1272,95668115996756),(1273,136904768561305),(1274,8412530542063915925548),(1275,139103590645933),(1276,7121222428107295981704),(1277,69218419556783805007446152),(1278,16980418733),(1279,4612172460519632576532),(1280,7121258459103539544200),(1281,12147957907),(1282,136902687924377),(1283,16979435613),(1284,563009333559468052),(1285,47834460618772),(1286,17114341563),(1287,7600927850414539522182),(1288,62266432020213634618753158),(1289,563017030879158357),(1290,869295345141858454),(1291,531458844581601318),(1292,8560262138231461576838),(1293,140203706032311),(1294,9187491964736656031880),(1295,56631627382820),(1296,30240126828564),(1297,77077544292515455434113174),(1298,8560158544446727987336),(1299,6862981524623493202060),(1300,69823436044574059461533849),(1301,88521357598816),(1302,1148518522240098454),(1303,119860459110452),(1304,9335097462319832473764),(1305,9335097462319832539309),(1306,1062977070912282820),(1307,10293580449398241935364),(1308,138550008356917),(1309,1134990673343586328),(1310,510088726914318432774606946438),(1311,869297544702083222),(1312,563003285440167968),(1313,9408767325230800699526),(1314,9408767325229592871046),(1315,102266124640309),(1316,123314971882583162079371284),(1317,16980385949),(1318,7121150361716091158664),(1319,574474001664461016664517189785),(1320,510089633756279616533794332806),(1321,50583374045252),(1322,1148520721599053974),(1323,2072669),(1324,255045572327589054522597621764),(1325,106115624198313),(1326,102816619421846),(1327,8781695141208057897161),(1328,531485236082286630),(1329,9408767324131020636294),(1331,837769597792206901),(1332,1135030262943187009),(1333,1135009369000779821),(1334,16711753897),(1335,102816619552941),(1336,361492395372770323403802460164),(1337,1040449725517078678),(1338,16980344941),(1340,725165861937872960),(1341,9150611980239077974053),(1342,531476438915391510),(1343,35738288791561),(1344,42373706452560899161095580102184280112),(1345,508966138030718993),(1346,508966138030858257),(1347,16040427691),(1348,140210792108072183817423701499176711929860),(1349,59380540940324),(1350,414377900465627161),(1351,140203705983159),(1352,62266432002194838129868934),(1353,120411020517574),(1354,1013430875927609489),(1356,7600855791170697281670),(1357,193137991266184144307630505990),(1358,12550840484),(1359,16980271310),(1360,106115422937242),(1361,463901000940683272),(1362,463901001410486308),(1363,64874877435911),(1364,463904850171019305),(1365,1040457422434017446),(1366,968374537145335961),(1367,508960089106333704),(1368,67627213692964),(1369,328785314464317460),(1370,12483649703),(1372,126456052433063),(1373,9334975845334053494932),(1374,106115624075313),(1375,382851052867067929),(1376,8707903660214080315556),(1377,968378385771675801),(1378,139653412757623),(1379,328785314934104084),(1380,108308070047764),(1381,16711868569),(1382,454914145604149268),(1383,454911396825079828),(1384,54431530385428),(1385,454910296172298260),(1386,508963389520060452),(1387,436884899660742676),(1388,486444290798067748),(1389,3579096243393221804052),(1390,486445391383535689),(1391,14610298737421724516418),(1392,139650191532151),(1393,968374537145335955),(1394,508960090381426720),(1395,508960089106317320),(1396,1031423832416952468),(1397,125906229543081),(1399,50583374045204),(1401,1040435979809603753),(1402,1947311891813782304172406491709446),(1403,16711753881),(1404,136904701575369),(1405,531485236082286662),(1406,7600927850414807957638),(1407,4353895526038982172710),(1408,391847256133091353),(1409,91812442480648),(1410,16711950551),(1411,104466155495574),(1412,414377898519330836),(1413,454893802491289620),(1414,1582191373794443236556237485244420),(1416,237708063957665923211175526406),(1417,67626139820052),(1418,91818415226921),(1419,136904768757961),(1420,563003285440184340),(1421,279798025256529416402686427142),(1422,17114259615),(1423,995415926924337286),(1424,9187383881097264046233),(1425,454910297112125460),(1426,1393950400650569263106893410370587686361759750),(1427,6494033130150792765585),(1428,382835107532316680),(1429,139654889734197),(1430,139650460000321),(1431,117659959255191),(1432,436889300727111688),(1433,531454996156563478),(1434,16711950537),(1435,454892702644117512),(1436,102816485245076),(1437,1040435979809530006),(1438,106115624181929),(1439,3407558715987607596069618431606788),(1440,4612172462718655569941),(1441,1044961022799577252),(1442,247711724743057416),(1443,123709890470023),(1444,17114292383),(1445,8560194570494699421849),(1446,391843405828882440),(1447,680108418610380838),(1448,3252549),(1449,14351864145614343290884),(1450,8117346601489669456017),(1451,531478088451285062),(1452,8560194570494699421841),(1453,8117409653533988520083),(1454,454910296507842580),(1455,17114292407),(1456,102265050898477),(1457,9408884439714182324393),(1458,508966138030923824),(1459,102266125385793),(1460,531472590490353686),(1461,67626139820100),(1462,837761898056687656),(1463,62870636635070971071570060),(1464,1148531167630327942),(1465,508966136890007597),(1466,1040450275608436886),(1467,9408767324130752200838),(1468,1148518520494489624),(1469,508963389520060457),(1470,1026913077574344741),(1471,9408911390931725729833),(1472,7600927858112060326022),(1473,995415928669397190),(1474,247722721268752392),(1475,6752228991040648011912),(1476,8560329707622390669481),(1477,414377900465627173),(1478,508966136889843753),(1479,454910297178931221),(1480,36876591420795475506798642),(1481,1582191373794258791633498526580740),(1482,121508920557632),(1483,14631403655),(1484,414379000178581529),(1485,631411686836476516760007344262),(1486,1148524020402356384),(1487,106114684551231),(1488,1117012568181407864),(1489,6383294111765882896529),(1490,117659958976631),(1491,1148465737426681881),(1492,995415926924337330),(1493,109406776270916),(1494,4169401049959085973529),(1495,463904850171043881),(1496,136904701567177),(1497,119860593524892),(1498,1026915276597567525),(1499,981897982156161082),(1500,46734680629268),(1501,130299711848496),(1502,106115691405447),(1503,508967237542289425),(1504,102265051390005),(1505,123708011577501),(1507,34155733455309677091094553),(1508,981897982156046380),(1509,118761685434439),(1510,14497276054),(1511,153825244086824920865670534109678828388358),(1512,12147990675),(1513,123157450301536),(1514,4169401049958951755801),(1515,4169419070954866581540),(1516,12147916837),(1517,85766269444137),(1518,1135009369000779829),(1519,1116992223927509112),(1520,454892702778335252),(1521,50583239294995),(1522,70126220964796988389924912),(1523,328789163828871193),(1524,436871705521192977),(1525,27223612566436468823339093578082444752581474631698),(1526,815232899636076552),(1527,8302025713055834161260),(1528,136904567349449),(1529,382835108740366361),(1530,531481387657117734),(1531,252563344724350988826827685894),(1532,123314344747336099095494722),(1533,454917444139032612),(1534,4169419077551936348201),(1535,17614096571487847502513096721686503430),(1536,12282405028),(1537,8486362562052482203798),(1538,864790644794761280),(1539,508967237542551600),(1540,4169401045560502591513),(1541,1008892082800304153),(1542,2089071),(1543,7896030720147173081237),(1544,486444291670253609),(1545,9335119980317432512564),(1546,2693463351933144473625),(1547,1677885447),(1548,102262098108469),(1549,855784546461073431),(1550,57430728741692988197101576),(1551,7600927853713342857350),(1553,17113669695),(1554,8707903660214080610505),(1555,53332421550100),(1556,62129588445220),(1557,98966449619093),(1558,136352395354232),(1559,136352394838070),(1560,1062976521022021796),(1561,1135012667535614005),(1562,138550613024892),(1563,980482667290292936154852999234),(1564,136904701649097),(1566,140200686051488),(1567,8707908163811694518445),(1568,35899494473029467877259283942267651627408389472262),(1569,973055026759360682935169073188),(1572,7971237063815741353522026153918470),(1574,819722210310119483),(1575,1144053408337788972),(1580,531481386449158182),(1581,292768063391211537),(1582,508966134742261777),(1583,97309530832932),(1584,5704802324),(1586,69219341839917902650318868),(1587,4169401049957542469657),(1588,508960090515742797),(1589,6510207008),(1590,508931499656265736),(1591,59380406231075),(1594,11946573958),(1595,508942496181854240),(1596,1139541009463378020),(1597,1819515279467397166),(1598,508966138701799465),(1600,7583948848),(1601,12282405012),(1602,2147688455),(1603,531481385576480803),(1604,436900847009046560),(1605,4501271293853754974231),(1606,7584186447),(1607,1260143204043290272890768723106387507726565380),(1608,815237854418608152),(1609,26391030841349),(1610,292756517445337105),(1611,837769047030538298),(1612,14315105791298161410064),(1614,864785694038827049),(1615,819754096349077556),(1616,8302025713055834144816),(1617,106113610686605),(1618,544987237797502998),(1619,1013430876867469472),(1620,14631403632),(1621,1139541012483276900),(1622,1139541012483776624),(1623,202684525636100104),(1625,140200685240374),(1626,138553096503420),(1628,153825576373511745418665523995086501838854),(1629,100063477383175),(1631,1260140483612286810789112826616193675690033156),(1632,802215371406646180177395392537),(1633,1148524020133937302),(1635,382823562593116179),(1636,1148524020133961894),(1638,4353697344013394501654),(1640,26391030816776),(1641,1512804170622910521365),(1643,6510313551),(1644,125906363785260),(1646,563017031214661709),(1647,563017031214604365),(1648,1008905832870617184),(1649,123157450236000),(1652,508936997617082376),(1654,436879402505281544),(1655,97314363261036),(1656,12148170836),(1657,628905579811958223145068118032),(1658,125906229502100),(1660,50583642480708),(1661,220690126978818056),(1662,12148170864),(1667,463904850439495721),(1668,105565196886075),(1670,815241702709297176),(1671,6678500563740256927768),(1672,448186586055968237889828184088),(1673,8375637051167181307928),(1674,454910294360227845),(1675,125906229543085),(1676,102266729553978),(1677,102266729431098),(1678,837769047500365882),(1679,1031426581397348410),(1680,8449473579154158886970),(1681,2324537477657939599368),(1682,386269332112023689264839770128),(1683,17614319712659435622169271163013873668),(1684,982950083301382103002163331078),(1685,99516339626063),(1687,136123913954144765874656359839850557390852),(1692,531457195313979417),(1696,531457195314110505)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a0207dc3630fb1 0xf1c3fa82c305e6 0x8763f1878106f6 0x343a055c0ab0285) (w 0x1dfc3ed86c71882 0x2fba130c7cd0fc2 0xab61828c8b0bc6 0x1b8c25d80a70719)) (q (w 0x1f843bf86cb04c2 0xb7c54087f484c3 0xc1415682610106 0x1e0460f87d5043a) (w 0x322c05542618fc6 0x1b94383826706a6 0x87419c82610e82 0x344450985190fd2))) (q (q (w 0x1f343f087db0d16 0x198c66f8d41060a 0xda43e88c1f0faa 0x2ae33d87e30f02) (w 0x344c68680bf18c9 0x2ac2fb87eb0422 0x2ae1b487d10f9a 0x8760bd81870aa5)) (q (w 0x3ec3f280ab0fdd 0x222202ac93d00aa 0xf141e582f31486 0x21dc3c88369108a) (w 0x24f402a8d0906ce 0x17dc69088bc80ab 0x3ee2af88ba8157 0x121449e868b0a3a)))) (q (q (q (w 0x22dc45582dd0c7e 0x31bc35a426180aa 0x114c67a8741117a 0x130405f80c30192) (w 0x1a1c33b86790986 0x2ac31f82610c96 0x22cc456879705ba 0xdbc42487d7116e)) (q (w 0x230402a893d1156 0x53c3ff40ab80aa 0x147424280fa829f 0x17fc16a868b0c7e) (w 0x9862b48c1081f7 0x53c42480fb1181 0x51c4f740fb916e 0x22d43cc80591736))) (q (q (w 0x114c56f414f8ffe 0x230416a863f0e1e 0x5d40b7814f1092 0x30c61e87ff1116) (w 0x130c26088c7017e 0x1a1c33b86790d0a 0x24f405580fb0c96 0x22dc45988ad0f2e)) (q (w 0x1312055c0550fae 0xbcc4df40fb894e 0x22ec54088c6829f 0xb0c17988c1121a) (w 0x1e641b8884902c2 0x21ac1b688ab116a 0x24f402a88b70156 0x205406b877080ab))))) (q (q (q (q (w 0x12d4189865c8157 0xe241c386b284cf 0xb9e05f84c4855b 0xe3643985c31101) (w 0x10fe1878c050651 0x278a23ac5f71425 0x18fc31b84930916 0x12be2ef8654895b)) (q (w 0x141624981a31481 0xcaa2efc3131009 0x35c196460b861e 0x1aa65e887588c4b) (w 0x8443ac46c98ff2 0x1b36194832f0626 0x2c62372c2110d91 0x6541e24703817e))) (q (q (w 0x1302383c4e1021e 0xf8c39ec5810c9e 0x19b6272866c8f0b 0x16cc15fc2bf0471) (w 0xc4c19447a78b6e 0x1ee64f78c970f5f 0x1f8e1b6886b0ffe 0x160243bc2230499)) (q (w 0x17dc23a83e30c92 0xfac39386ba88eb 0xc1c18486a691cf 0x7d416a8aa4921b) (w 0x9862f982609247 0xd041a182371521 0x171c11c492d9702 0x24be32c85b30b76)))) (q (q (q (w 0x43a05bc0b70229 0x300c4eb4935831a 0x25de0fc8584927b 0x28fa121c1f90486) (w 0x82c54e49b7862a 0x278e1cf869c93af 0x20ac159c3190565 0x29061008324947f)) (q (w 0xfe2532c2b704d9 0x169c53bc6a70e5e 0x2a0632284a3094e 0x22ac684843f1001) (w 0x1f8e1b187e2887f 0x2a461b6836310d5 0x1abc0c286db01f1 0xcba54bc33b066e))) (q (q (w 0x15d42db4ab7841e 0x2bc645a8bb695db 0x2c32587c5cb0cdd 0x128c4cb4bc5931a) (w 0x90e065824297df 0x22d42958525176d 0xb043154c038d22 0x90a610c69d0d32)) (q (w 0x3b4559424387c6 0x31060658b0a9877 0x22d42948531176d 0x31163ff8691176f) (w 0xf2a623c9cb118d 0x31460e08c4b85ea 0x1a7434c839d0c55 0x31562cd85d298a7)))))) (q (q (q (q (q (w 0x315e20384f90ce1 0x1a42631c51315dd 0x1a3c30b8c7188da 0x31fe2fd863698e7) (w 0x2ffa64dc5c50cdd 0x15ca5ffc5150a36 0x133a658c6530c8a 0x32de0768b010ca6)) (q (w 0x9425e7c493179d 0xca265ec0330586 0x17ac61b4cc581b2 0x332e25184cc986f) (w 0x333e43581f91179 0x93a66ac20b064d 0x153431e4cdb83e2 0x339e1f188bc99cb))) (q (q (w 0xf0a675c48d0aa9 0xe6c0d88cf595fa 0x7941964c3d987a 0x311e62388aa99ef) (w 0x3da67fc6490d15 0x13a433a40f7814e 0x34062508b188ceb 0x17dc4248d1f1179)) (q (w 0x340e62288c50bfe 0x128c682c0cb1631 0x3436310863c9a17 0xb74687c1f90491) (w 0x23143f18c469a23 0x33fc2c04c47988a 0x15e428e89969a27 0x2e0467a4997880e)))) (q (q (q (w 0x2fba67ac1c10362 0x14f44f04bef8a3a 0xfc2a88d1f8a82 0xfdc2468aaf0c42) (w 0x169c2d4856d1182 0x19a43cb88ad1166 0xfdc623888b0446 0x6640974d219176)) (q (w 0x13041f08d209a5b 0x128c62288c50a3a 0x19c427988bb116e 0x34c61f184109a43) (w 0x34ce2de85750f4d 0x22ec45b84a3132d 0x22f462288c509e6 0x348445f8d330ce2))) (q (q (w 0x311c3cc84c90802 0x22e2690c23f080e 0x34863eb8d211596 0x22e445d8bef116d) (w 0x311446284ed09e6 0x23125f7c671161e 0x2fba69acc450fc6 0x1f5c6908825080e)) (q (w 0x2fbc57b88b097df 0x7e45524bef8fae 0x348e69181249a43 0x34de06180c90d4d) (w 0xfdc5b44d3b8246 0x134269ec66701da 0x350e19d8d3f8ca6 0x12cc08781950d39))))) (q (q (q (q (w 0x350a087c4d909be 0x350e33380ed07ee 0x1a2c0658d0310d5 0x193c3248bef1632) (w 0x22ec62288c50a3a 0x350c45c84e5116e 0x311c4458bef0446 0xca2681c8b10ce2)) (q (w 0xbec17e886b192e 0x2f1264bcc471116 0x7a40fb833b0a0a 0x325c3dc886b17e6) (w 0x139445b88bb0ffe 0x22b44598d030ce2 0x22e43338c45118a 0x2fbc11188b11a86))) (q (q (w 0x1ee64608c471116 0x130a64bc1e50b29 0xcec17d8d039362 0x14740768d0b10d6) (w 0x22ec45b88b90946 0x1ee433884ef09d2 0x311446286670446 0x1ee65f78c471116)) (q (w 0x19bc33885c309f1 0x13243dc88bf022e 0x26c42624d4597de 0x22c445e88b707c6) (w 0x22fc6a28c3913b6 0x21ac32982fb0f72 0x3516623888b05fa 0x22f44588997116d)))) (q (q (q (w 0x311446289db1762 0x351445c8b051176 0x265e3dc88bf0ca6 0x16f446084751179) (w 0x1ee445f8c45118a 0x2ec445888b70cde 0x1ee445f8b051176 0x86c4d54bb19172)) (q (w 0x68c0924d45843e 0x3b402081249a8f 0x18fc58d8b009a93 0x17dc6a4819d091a) (w 0x16f445e8c45118a 0x22fc46085c31162 0x265c5d8866f0f72 0x22cc3cb8c471116))) (q (q (w 0x87c5884d4997de 0x22da6a5c33b024a 0x2fbc020841707c6 0x16f445e85c31162) (w 0x35363dc88bf0cde 0x3b4092817d1601 0x35342488d4b1a9f 0x265c69a87971166)) (q (w 0x311c44580ed0cd2 0x170c45880411182 0x2ec43dc88bf0cde 0x2c923dccd4917de) (w 0x1ffa4cbc2e10bfa 0xf0c4638a4318a2 0x1ee441288b50f32 0x2ec617a8b70964b))))))) (q (q (q (q (q (q (w 0x22d43cc8b25118e 0x22aa3ccc7b9104a 0x311446287990fc6 0xe7455c82508f33) (w 0x82c19783c30256 0x173c64d82ef148a 0x19442d147b98cde 0x133245acaa90446)) (q (w 0x2142aa4ab998b2 0xffc4e64b258112 0x2fbe0de83ca939b 0x311604380890c7d) (w 0x83c68d4c47808e 0x297a62cc37110d6 0xafe2ba8aab057e 0x5bc0b6846f00c1))) (q (q (w 0x346e0d8808080c3 0x346a07ec0fd025d 0x7e42c34d1b8382 0x35260f786ac9a6b) (w 0x95237dc6fb0d65 0xe7434d4d4b842e 0x1cda6a8c6291a9b 0x40c1a34d538a7a)) (q (w 0x349e2b48d269aab 0x13126abc6510b05 0x32fe2bf8cbf094a 0x3566262864f0b01) (w 0x1a62589cb130d15 0xc6c63a4d5b8906 0x144218dc00f172e 0x26a26aec4b50162)))) (q (q (q (w 0x11343bb83d9005a 0x14746328b129abf 0x62e0c58a989ac3 0x2a6649c860f1741) (w 0xd62405c80b1765 0xf642db4bb38622 0xc5c5714d638aea 0x94c04d825695c7)) (q (w 0x4460c881109acb 0x179a0c8c1a5158d 0x1df26b3cbcf0c62 0x17dc5454d698626) (w 0x35b64e588a69ad7 0x20726b7c38f0785 0xb5c42c4d719396 0x1d0c24b4d7391aa))) (q (q (w 0x1d9406b88129aeb 0x2c5e2e78b169aef 0xca26bcca9d0fc5 0x17dc31b470d8e1a) (w 0x44605a81109af7 0x35f61b383691089 0x35f4443836510c9 0x360611a83449aff)) (q (w 0xeae11883ab0681 0xd12312c3130c49 0x1a726c1c02d005e 0x16b434c4d8596ee) (w 0x36264e5889e9b0f 0x362e016802f068d 0x1a626c6c62b0d35 0xe7468d4d8f8c56))))) (q (q (q (q (w 0x1f626c8c3cb0786 0x364e3f987d306da 0x5ca6cac48f082d 0x69c2ab4d97829a) (w 0x4342704d99891e 0xbb468d4d9b8966 0x2b526cec3c3078a 0xe841a04ad583fa)) (q (w 0x95a1d0c3150462 0x10026b2cd6500a2 0x7bc65f44018062 0x193c4d98594997f) (w 0x170457649b38aca 0x36746288b809b3f 0x17ec16486369703 0x138420f84da8593))) (q (q (w 0xe3c18a8340883f 0x368e11a8d9e9b43 0x36961c8826d06b9 0x359a6d3cbd10ec1) (w 0x3c3b04d678c66 0x88c6a14da99282 0x36ae16e82489a87 0xdb41b58c4f130d)) (q (w 0x36b60a68760989f 0x1e644614daf82de 0x100e01884029187 0x3462202c0310809) (w 0x24e45d04d198622 0x215642a8bc89273 0x32425d0cc7910c1 0x1dc03f4bc981b2)))) (q (q (q (w 0x31e6656886080ff 0x30924dec0291379 0x1f8c21f4c258aea 0xafe2df82be887f) (w 0x343262cc36918b1 0x17046b14c91859a 0x28a62758a28995b 0x2cfa508cd831421)) (q (w 0x8fc0734b3f8f0e 0x34364048d2481cf 0x29c2679c93f19e5 0x199c45a4a71889e) (w 0x32de3348cb6916b 0x3512658c3d31961 0x19a44c44d25804e 0x347e23d8d1e9313))) (q (q (w 0x2dc25e7c477179d 0x12a46a94b719ab6 0x323e23e8c8e8953 0x12b2540c64f1501) (w 0x320465c44ad9902 0x351623b8d669973 0x354e01780310b71 0x351a540c3d31501)) (q (w 0x1e43154d478076 0x32e60138cb89ab7 0x14422c7c6570b1d 0x88c19d4d6382a2) (w 0x36c60f2824e9acf 0x2f444154db39672 0x36de60489689b6b 0x1ab26dcc5671821)))))) (q (q (q (q (q (w 0xd626ddc1f703d2 0x5440b84dbd82a2 0x37061f18d589b7f 0xd5a6e1c39106b5) (w 0x2f443cf4dc5872a 0x372605f8bd89b8f 0x372e67f8b130b06 0x30c5f14dcd8a3a)) (q (w 0x37460648d149b9f 0x32c5208cbf0649 0x374e6ab8324997f 0x37560b880591735) (w 0x2cc26ebc3110651 0x31c43474b31807e 0x376e2fb85869bb3 0x20826eec36d1105))) (q (q (w 0xdb44134ddf86da 0x18d26f0c8211082 0x28ec3e94de3891a 0xbf45804de5834a) (w 0x37966f283be9bcf 0x37a641b82dd12c9 0x37ae44182dd1041 0x25fa6f6c36d10f9)) (q (w 0x1cec4414def98ee 0x7942c1473b907a 0x37c6149828f0bd2 0x32626f9c36d1119) (w 0x1d1424a4c998d4a 0x28dc07b4df58d4e 0x1ae207bc0cd018a 0x3143534a3796a6)))) (q (q (q (w 0xf8c5ea4df78b4a 0x37ee30d8c069bf3 0x190c19b4dfd8d32 0x128c4c84dff8ca2) (w 0x38064ae83f51323 0x35ea701cad91239 0x5844b34d7b8c36 0x42c4694e0590fa)) (q (w 0x3826020824c9c0f 0xcd2705c0bf1625 0x376a19ac33d0c8e 0x93219ec1fb07d2) (w 0xcba706c335023a 0x6641df4e0f81b2 0x384e0c281209c23 0x120e24186991281))) (q (q (w 0x250631b8d450c69 0x385618480e50675 0x92a70bc0a70675 0xa6c1254e1983f2) (w 0x3876105832e9c37 0x1b3a70fc2230669 0x84459c4e21834e 0x11435e86b29c47)) (q (w 0x389e07f83449c4b 0x2b7a714c56b03c5 0x1bec1174e2b9b76 0x38b60fc8dd28df7) (w 0x112717c1bd0781 0x2d4c24684930d72 0x38c62ce863f049e 0xcea6d2cda506b1))))) (q (q (q (q (w 0x1bd41014e339a4a 0x17dc56e46f58016 0x38de17781609c6b 0x1cd271cc1bd1211) (w 0x22431e4e3b8d6a 0x2b0e18a8ac29c7b 0x260a71fc3e3157d 0xf7c64b4e4186da)) (q (w 0x191c0658abf064a 0xc541a24e438c8a 0x391e08688049c8b 0x11562a984550aa9) (w 0x2162122c2450249 0x251a724c9550c22 0x25fa725c85713ee 0x90c4a54e4d9742))) (q (q (w 0x25a4272895c9c9f 0x27dc4314e519306 0x149449c4e5386d6 0x246272ac6910a56) (w 0x2552727c96f1c9e 0x395e48889430486 0x39660fc864717e5 0x149c72dc4b11ac5)) (q (w 0x397e72c89729cbb 0x160a730c64717c1 0x398e0fc86430bee 0x39962e285c31059) (w 0x399e2e285bd1071 0x20cc4168e3f1071 0x19145464e698c8a 0x39b60658ad69cd7)))) (q (q (q (w 0x39be241800f18e9 0x230c3488ba91bb2 0xc5419f866b06be 0x39c6335835f1186) (w 0x39ce6ec85291b51 0x1a4444885291001 0x14944054e759bb2 0x1a446ec8a4b1cef)) (q (w 0x39ee5cb8c749cf3 0x39f62418ba9001e 0x206c73fc36d1001 0x230c21f8c329d03) (w 0xdc4425443f8cd6 0x2572619ca3911c2 0x203a741c8a70cd2 0x2262742c7fd0cd2))) (q (q (w 0x3a1e411889f1cb2 0x5b40ba850d02b5 0x219c1b889869d13 0x3a3673986909d17) (w 0x2352747c98f1655 0x2052748c88d0cd2 0x236a749c7fd0cce 0x3a4274ac88d0cce)) (q (w 0x229a741ce8306da 0x14744ca4df39be6 0x215274bc6451d23 0x36a274cc7f90a52) (w 0x266a74dc52b0a4a 0x120c040499b8906 0x1aae24186aa8103 0x26d215cc4830571)))))))) (q (q (q (q (q (q (q (w 0x120c0db49b58906 0x2a7e2418a9e836f 0x28f2508c4831421 0x120c5214a3d8906) (w 0x298e2418a629487 0x2dda5cdc4831735 0x120c39c4b778906 0x29462418a508e73)) (q (w 0x2bf21c9c4830725 0x120c0074afd8906 0x307e2418c1e801f 0x2912496c4831259) (w 0x120c68d4a458906 0x30f62418c3c9a37 0x33d25d8c4831761 0x120c3dc4cf58906))) (q (q (w 0x2e062418b808f73 0xc6a6c2c4831b09 0x120c6ce431b8906 0x62e241818a9b3b) (w 0x36426eac4831ba9 0x120c5074d918906 0x155c28185448907 0x2df45da881e941f)) (q (w 0x2ed6332897a96fb 0x217a74ec6651135 0x257274fc8590cca 0x19a44ab4bb5976a) (w 0x199c74e4ea19142 0x2554332896c9d3b 0x20ec332883492db 0x39ee0078e7a9077)))) (q (q (q (w 0x255644f866912a9 0x244644986691221 0x236a751c9d10b05 0x3a82752c8d50cca) (w 0x27f442b4e9d9d3a 0x199c4a44ea1929e 0x199c4534ea79132 0x19944a14ea992f6)) (q (w 0x4441ac49499292 0x1a52755c3a50686 0x19944af4bbb9776 0xfd45d689809d5b) (w 0x3ac6756897c9d5f 0x2542759c1850249 0x210c48f89750486 0x16be2d7869a9d6b))) (q (q (w 0x230c18a83a50682 0x393c41e4eb786be 0x3ad43358eb69d73 0x19bc2e289db0b86) (w 0x224c62089149d77 0x37f275ec82d121e 0x14a44184dfd85ba 0x3af46fe8e689d7f)) (q (w 0x17144ed85c31d6a 0x170c75c8ebb0cde 0x3ae633785c513b6 0xdac4c389fd10cd) (w 0x27f44284ebb86da 0x27f440f4ebd923a 0xdac75e8dfd1082 0x27f44304dfd86da))))) (q (q (q (q (w 0x37f46ee897f06d6 0x19bc18e85c91d76 0x25b40658be09bbb 0x191c27489491076) (w 0x174c75c8ddd0ce2 0x20ee75c866f1bba 0x25d448f8e3f12a1 0x20ec2e78b0f0c8a)) (q (w 0xe94738483b8cde 0xd7c4618ea712db 0x1a442898a8d0cd6 0x2f8641d8eb90c8a) (w 0x230c5f08b5f1d51 0x3ae4335836d06be 0x14a4465483b9076 0x37766ec869117c3))) (q (q (w 0x3a6c4b54dfd901a 0x2514297880c9ce3 0x1a442898a8d1d37 0x3a0a753c83b0c8a) (w 0x39442648bb51d6e 0x19ac1b68ea7130e 0x20ec1da86710cde 0x25f42728eac9077)) (q (w 0x2fcc4874e5192d6 0x191c732891503f2 0x245633785c313b6 0x30f2732c1f90b05) (w 0x251a61ec9b7005a 0x2a34732c6431cca 0x1a3c2f489db0c8a 0x20ca753c6910a26)))) (q (q (q (w 0x17143228e671c7e 0x245648a866f1d4e 0x251c4a785f71cc9 0x32c58c8e5e9ccb) (w 0x39a43228e4f1cca 0x170c4ed85c5122a 0x2a344a449158cde 0x39ac4a84e4f8c8a)) (q (w 0x1a442898c531cbf 0x399641d89151cea 0x13a4727c51d1c9d 0x19c448f898712a2) (w 0x30f44284e67922a 0xdc444988c3100e 0x245c48e866706ce 0x2ed248bc66b119a))) (q (q (w 0x245c27489491c9e 0x245441d86711cce 0x33d460f49179cca 0x3a2c333881d1152) (w 0x25263e588e312fa 0xd0434d82bb0475 0x10fc18a83a511f6 0xad41e1443f9d2a)) (q (w 0x3aa41b388c3072a 0x20ec4a4843f0cd6 0x20ec4a4843f1396 0x234c71a88da856b) (w 0x10fe46e88d911c2 0xacc1e182ef0eb1 0xdc44618e93072a 0x10fc4e58ea906ce)))))) (q (q (q (q (q (w 0x252415a866b161e 0x245441d8e65122e 0x234c72c88d8856b 0x10fc4e58e86887f) (w 0x20ec7348e570cd2 0x17144ed85c31d6a 0x90c4a2443f8cde 0x2c1441b89611226)) (q (w 0x17144ed85c3087e 0x3a7221fc2b50cde 0x20ec75289159396 0x19c415a843f1ca2) (w 0x25264e5889c922f 0x2c1446b89630cce 0xad421f8e51122e 0x226215ac6711076))) (q (q (w 0x361221fc9430cd2 0x266c2ae483b8936 0x30f66ad8080922f 0x48267ac36d1769) (w 0x137c07089510196 0x19844af8ac507fe 0x25ac0d282b5130a 0x3abc26f4d5b91c6)) (q (w 0x247c020812501c2 0x2614330895f1ab6 0x238c4b581a5056a 0x36162ba8e429ab7) (w 0x32c73089750b7e 0xad44c28ac512a2 0xad408b8d5b09fe 0x39847388c4e9ab7)))) (q (q (q (w 0x151c4a88b2b0196 0x356e47188431ab6 0x27dc2f48b6510a1 0xd7c4124e358d2a) (w 0x394672088de9c9f 0x28fa684cd091155 0x37cc4628e57874a 0x3966740836d06be)) (q (w 0x2102732c36d12d1 0x14a449c4e6786da 0x3a1e40c8e698a62 0xdb44c18e539ca6) (w 0xc9274ac2b51d27 0x32c74a8a7b94f6 0x191c41f88df129a 0x392a753c2b5063a))) (q (q (w 0x2f82754c5791c86 0x390c5f0c80d0a62 0x3aa62ba85bf1d52 0x14c42948d831cdd) (w 0x217c45f89f7062a 0x2e82756c8a1102a 0x27dc34a8851178e 0x2f1e2bc81a51c96)) (q (w 0x2f1c2898a8d17c1 0xdac1af8ead1d52 0x2f1e331865f0c8a 0xd044a582171a21) (w 0x226445b8315074a 0x3840904d11928e 0x22f4583c3a5160e 0x34440658e61113e))))) (q (q (q (q (w 0xd7c6ad8ea70cc6 0x2f1e0d28ea7178e 0x253c46280cb160d 0x356c1b6835f1be6) (w 0x2f1c0d28ea70cc6 0x32c5838e4e978f 0x6945e388331046 0x2c1e75386631ab6)) (q (w 0x7c428989f71095 0x19143238325151a 0x398446c4bc78196 0x23825e3c0cb178e) (w 0x32c5e38ea99632 0x191458388d3104e 0xe942988e7c960f 0x216c45d89f7062a))) (q (q (w 0x2f1e1b5835f1022 0x258273ec663113a 0x20dc73e8ead9cc2 0x235c73289450196) (w 0x2c1e6ad8ea7160e 0x3a82732c2b51ca9 0xd7c6884e7d86d6 0x3a9c3318d5b1cfa)) (q (w 0x11043064d1186da 0x1d8c24a85230c7e 0x1c9c5a887450e9e 0x27dc42345239982) (w 0x39c7228df3113e 0x9340cc80e1042e 0x148c0208ac71566 0x2a3455f84590a26)))) (q (q (q (w 0x39841b6836b192a 0x198c08b864505ba 0xe9460c44598196 0x356c33188a30d3a) (w 0x151c7538d1108b2 0x292c4004459960e 0xb441d855a8a47 0x236c1ff84e309be)) (q (w 0x2354331888d0cbe 0x148c470810b0cc2 0xc5452a474f91a6 0x20ee1b388ab0ec7) (w 0x198c4468ab301c2 0x148c470874f119a 0x356c22c88d30196 0x393a22ccea7160e))) (q (q (w 0x209c34e874f874a 0x11646ad86631046 0xacc40244599d4e 0x2064461839514ab) (w 0x34464c28b0786ce 0x20626adc2b51299 0x1a443478a990a52 0x260c15a8d109c8b)) (q (w 0x191c53d82b51c8a 0x32c15a8459063a 0x6744de4a7b9ab6 0x1a32688cbe9158e) (w 0x272c450468d8c1e 0x319c6888bac9ab7 0x11643318cb298cf 0x397a688c95114f6))))))) (q (q (q (q (q (q (w 0x393e4c386910a26 0x3c10983d70b29 0x1a446ec8529172e 0x240465a421393fa) (w 0x166443280e70c26 0x7940f8851307be 0x346c1928a8d157e 0x25743e38aab046e)) (q (w 0x15d42df8213114e 0x45c18e86450c8e 0x32c331866108b2 0x1e8a109ca7b1a22) (w 0x1a4442f851303e2 0x240632f897b13fa 0x12040f882d517cd 0x14a400788551956))) (q (q (w 0x27f434786911bb2 0x319c4bf4be78af2 0x24041098be7123a 0x344406586610cbe) (w 0x144c735421394f6 0x84c4b489018d22 0x39846c442139a22 0x29ec68880cb0cc6)) (q (w 0x84e1098e4f08b2 0x32c3228b1912d5 0x319e3228b1897cf 0x362668882130196) (w 0x38160a48afd1c09 0x1541b88aa110b6 0x2aac314802f1a36 0x22742ba85bf14be)))) (q (q (q (w 0xc746c4896312a6 0x198432f82b5022e 0x2f9c1da810b0cc6 0x116453d8d110426) (w 0x66419f8e0492c7 0x216c56383151542 0xe6c1b383711176 0xc74633889d1226)) (q (w 0x32c33183b5056a 0x3444109896317ce 0x3ab2109c45914f6 0x84c68880cb1b12) (w 0x3444480881a8427 0x3c42749018426 0x2404682881092c7 0x84e3228d110426))) (q (q (w 0x240615a8e451305 0x1dda4d1c9a3130d 0x272c5d24be7801e 0x3446295868c98cf) (w 0x97c28880b902ad 0x15d444b85250962 0xe6c1cf83951142 0x292c6888c670d3a)) (q (w 0x198c6b686630cbe 0x254205cc9011346 0x191c4ba81f917e6 0x55e22c82130172) (w 0xad433489cb1149 0x25e41ff810e8a23 0x229448d866709c6 0x1a744a6839b0486))))) (q (q (q (q (w 0x45c4b8851112b6 0x1582288c0b9056a 0x204449849b09c6 0x22643ca8243136a) (w 0xe6c1cf839d113e 0x14443318c670d3a 0x84c22c80b902ae 0x231c17986aa8173)) (q (w 0x1a0c1b38e8b078e 0x116457081c50f96 0xad44c282130172 0x55c1c7805482af) (w 0x2544085881d038a 0x84c22c83b5022e 0xad44c28ae10172 0x14461b388c282af))) (q (q (w 0x1a740ab4901872a 0x1e544da80549347 0x268c1cd8395073a 0x11641098157022e) (w 0x32ca109ca7b0cc6 0x2e41da82130216 0x29ec331845902ae 0x210c3a884588173)) (q (w 0x2e615a80b9107e 0x19720abc31707b1 0x390c4a842138966 0x2e456285c10aea) (w 0x95222cc2b5130a 0xcc48f82f10b8e 0x2ca471f86ab03ca 0xd7c40e88c7064a)))) (q (q (q (w 0x1914323836b10ce 0x2b1457082350f96 0x32c05c82b5130a 0x268e29486908ea3) (w 0x11644ba875112a1 0x1166471896b034a 0x11643a8cb811039 0x26143e58ae10172)) (q (w 0x4441a44459856a 0x4461d2831506b2 0x74a4dac35f1186 0x5bc0b9818d012a) (w 0xd7c08888b883a7 0x4465d28957046a 0x29ee11a81571b3d 0xe9418a8c1b0241))) (q (q (w 0xe9418a83489837 0x198432f811098cf 0x2c1e58389828223 0xe54659c2b30f3d) (w 0x34463fe83671116 0x35b64ad866512f1 0x35b432f866112ad 0x218c1778b9c92af)) (q (w 0x2e761b383711186 0x39144c188191a36 0x15d45b18e9511be 0xad43e180b90b82) (w 0x230c7238c6696c7 0x45c11a835f136a 0x1a524dac2b50172 0x2f2a13fc35b04fe)))))) (q (q (q (q (q (w 0x295440c4bcb81c2 0x29ca6b6c35f1186 0x36262598d97015e 0x298c02c88051cd2) (w 0x38fc48d4e058f86 0x218c4618d6d1c0a 0x19141b5835f1032 0xdb44c18b6312e2)) (q (w 0x26d4452866912b6 0xad422c894d11be 0x37546158174936b 0x218c68d8e6900b2) (w 0x290c46183651032 0xc7434e839f072a 0x26d408b8d510f86 0x116458382b508b2))) (q (q (w 0x29524dac9b5056a 0xd7c40c88c3074a 0x25e433388a508b2 0x237a52ac2b5136a) (w 0x199c4528a551396 0x116415a89b512f2 0x22dc1598778936b 0x2956469835f101a)) (q (w 0x446330811111a9 0x191c12a81e50649 0xf72583c0cb0172 0x16dc32c8349021a) (w 0x2e411a85c707fe 0x35b62e08d8496c7 0x339c4584d858172 0x4840708c67157e)))) (q (q (q (w 0x19140d2835f1b0a 0x32c05c823508b2 0x38fc6b688d899cf 0x2e43228ce7119a) (w 0x196419f8b6299cf 0x339c2e383ff0b6e 0x26d4088823514aa 0x295622c81170172)) (q (w 0x2d8e2948531112d 0xd7c3fe8cb31115 0x26d43318a55111a 0x234c1af88b694ab) (w 0x185c1788b069967 0x2aac0268dd90d1e 0x2ddc05c82350b8e 0x26d40888ce708b2))) (q (q (w 0xe9465980b9022e 0x27ba583c45914aa 0x343be8ce786be 0x295422c83a5160e) (w 0x2d8c6c4879e960f 0x35b63ca8a6300b2 0xf8c12d81e515a5 0x365c0b8889f0256)) (q (w 0x1e7c0a68b6313ee 0x3616449805905e2 0x36142e08e3f113d 0x222c5318d6d1126) (w 0xd7c06587fd108e 0x22343ca889906d6 0x19140888a55160e 0x198c22c80b9022e))))) (q (q (q (q (w 0xdb44a74111936a 0x306c4624a5591a6 0x32c0d2836d06be 0x37cc22c86451d52) (w 0x295406589b50cc6 0x306e1b6877c960f 0x23825eec36d17b9 0x2c1a5eecbdd1a12)) (q (w 0x2e40888df3046a 0x1dc2088c9b50cc6 0x205445f83a50566 0x44446d88a106be) (w 0x26d4331865f08b2 0x2c1e30d8de28223 0xe94684c2b3109d 0x235c1af88111176))) (q (q (w 0x198c22c8111113a 0xd9c45b4111936a 0x22e26c2c94f1adb 0xd4a6c4c95d06ce) (w 0x144c12e8dd50276 0x346c02c8a8d1be2 0x299c4fe87fd113e 0xe5452184831116)) (q (w 0x354434e837b073e 0x191432186410c8e 0x4444e588990f2a 0x26d433180b908b2) (w 0x4ec68288a68277 0x116432289cb1132 0x25244da81110cc6 0x4444da866308b2)))) (q (q (q (w 0x97600687708277 0x198c088813b1ab5 0x44622c89b50cbe 0x16409dcdad02e1) (w 0x219c46386ab0386 0xdac1af881d1ce2 0x11662a387cb11c6 0x2004320c35f0ffd)) (q (w 0x1a741d28a4b0c8f 0x2f7222cc11108b2 0x2cac5af8949863a 0x292c3fe445988b2) (w 0x4447328663136b 0x198c7284a6788b2 0xad422c8a671be6 0x16ec20285b488b3))) (q (q (w 0x2e740e28818880b 0x261405c8e551306 0xad622c8111056a 0x2b843a8c7cb0ea1) (w 0x299e15a84590172 0x26624dac9cb1369 0x211c3fe839505de 0x229c1b383711116)) (q (w 0x198c05c89cb136a 0x11640888a67056a 0x4465aa86aa8173 0x219c46381bb0d55) (w 0x116651d87d8856b 0x1a446ec85291cf5 0x1f343eb83151333 0x107c20149b586be))))))))) (q (q (q (q (q (q (q (q (w 0x28ee069877c883f 0x100a533c64317f5 0x137c33985c50b9e 0x1162339c4ed020e) (w 0xb746034a8d8172 0x2f7605c89b4973b 0x252c4b78a671231 0x19bc75b8e8e9a0b)) (q (w 0x37562fb88129ab7 0x237473a8e6311c1 0x16f46ad882711b2 0x2b2c5ee4d5b8cde) (w 0x378e5658a8c97bb 0x1fb26f8cacb0fb1 0x3a7a702c7e70cca 0x13d42e9836b13fa))) (q (q (w 0x2e470286710cde 0x2f742e9cea519ea 0x2f746f185d297bb 0x2e46ad85d31be2) (w 0x360c5bb8a3c8ba7 0xd7c4b68798947b 0x25b6611863c8f33 0x3a941b687991769)) (q (w 0x26d43f947999936 0x19cc05c87d906da 0x174e74785d30f32 0xd7c43181111185) (w 0x2012339c7c306d6 0x19ce339879981a6 0x19ca5dac6110b2d 0x2e43f888191cd2)))) (q (q (q (w 0x1e6409746739c82 0x19cc46f47998376 0x299c3f545d38ba6 0x1f7c05c89db1262) (w 0x1f9c33884e90fca 0x1f5433386690fda 0x19a441a46738172 0x19a45f34bdd9046)) (q (w 0x37643488b630a52 0x16f45764cf59d0a 0x33d667a8e8295db 0x299a6adcebf0fed) (w 0x2b2c67a4de383f2 0x149c65a46738ce6 0x19ce2e9867299eb 0x1dce313800b0ee5))) (q (q (w 0x358a18dcdd90635 0x3c3b24b1f963e 0x131419185849be3 0x19ca702c6450c86) (w 0x6ec04046739936 0x390e00787dc9c83 0x391e3ea86670fd9 0x2e43398e9d1596)) (q (w 0x83451846738ba6 0x246c1f185809463 0x24e425884d907fe 0x1a3c32185e90c2a) (w 0x253472989711c9f 0xdb41b5898310c6 0x256c333897911be 0x19cc2e988a50cd2))))) (q (q (q (q (w 0x19cc74988de9ca3 0x38161f18e049ca7 0x253448d8e5312e2 0x19a44ad8e5109d6) (w 0x174c33987f1114a 0x41c4db45d38172 0x210c1f189768ce7 0x190c4ba891f12a2)) (q (w 0x276c3378c9b0b86 0x24c453387de92ef 0x1f9433785c50b86 0x24c64ed80b90fd6) (w 0x24445ee8de3087d 0x326c2e189cb12aa 0x2b2c4bb89db0cde 0x2b2c758443f9262))) (q (q (w 0x391c4e589118fea 0x2442498c0b9087e 0x24c427680b9122a 0x10fe2e98671087e) (w 0x24460e381b50101 0xf2a48ac0bf025d 0x26e05f812f0136 0x272c498c43f1309)) (q (w 0x10fc72249558ba6 0x2064734869092ef 0x2f7634e8930936f 0x25c41b28e4f10c5) (w 0x2554452866912b6 0x230c21f894d12ee 0x174c4988bdd072a 0x391e24183ca9c8b)))) (q (q (q (w 0x3a22727c6450989 0x26c40c81011946 0xe545218e4f017e 0x246c1f18bdd073e) (w 0x256c4a68e4513d2 0x25c44aa88a50cd2 0x24c46a8891112ee 0x10fc3f887c30ba6)) (q (w 0x164744409b8172 0x260c4808bdc914b 0x10fc2e989850136 0x24060818a2c8137) (w 0x26c4bc8667185d 0x18fa04dc5d3087e 0xd1221fc48d13a2 0x174e11a8d9f02ae))) (q (q (w 0x246e3b080d31039 0x41c09980b90fea 0x2e43fa866112be 0x84a498c09b15c2) (w 0x257c5708761062e 0x84e2ba809b0cc2 0x25441098de312e9 0x257c49884eb123e)) (q (w 0x26c05c87f50cc2 0x8d457187608427 0x257c57082131086 0xad2109c09b0cc2) (w 0x2b8440e836b06be 0x84c3e580b90fea 0x285215ac09b11c6 0xad4498c911046e)))))) (q (q (q (q (q (w 0x19844af81070426 0x2b8405c87f50f96 0xd7c3eb42138136 0x1f644da8a8c856b) (w 0x2e404d86630faa 0x29545f08e4a92ab 0x234c2bc895b86d6 0x2ea42988be692e3)) (q (w 0x22e44fb83a5062a 0xd7c4ae880f10b2 0x2e9446a836d06d6 0x25de04d82130cc2) (w 0x12c44fe8dd910a9 0x66457249799452 0x319c09888b1136b 0x92412782170066))) (q (q (w 0x144c26180bf0646 0xdac32282dd1c6a 0x393434749e986be 0x84c5e3897913d2) (w 0xdac1b681070af2 0x252472b8e8092f3 0x84c1b6897913d3 0x25e64aa897112ee)) (q (w 0x27da37dc0270df5 0x1ff450ac84716c6 0xa52516c36b1be6 0x25e451642958a26) (w 0x18fa4bcc09b0cc6 0x2b862f48611193a 0x4c426f80331371 0x130c57280bf0332)))) (q (q (q (w 0x123457086950a26 0x223408388dd0c8a 0x1c0c08849b98cc6 0x42c1d28315067e) (w 0x23844a48e811866 0x273446686451372 0x84c4aa8663111a 0x25dc4bc88d70136)) (q (w 0xacc3bb470392e2 0x203c1af88b9074a 0x84c3308971974a 0xcfc73749778136) (w 0x215c34a83a50c2a 0x196c2588be11966 0x2fc088433f9452 0x2f8465988571cc2))) (q (q (w 0x85c6334979928e 0x25e440986411a1e 0x2e742eb861b1aa6 0x41c11f866b05ba) (w 0x25541b5833f121e 0x319a19fc09b0426 0x41c4bc8cb3005e 0x84c1b5833f102e)) (q (w 0x198c4a2889912aa 0x29544bb87030136 0x25e61598764867f 0x24624dcc8bd074a) (w 0x22c463382171b56 0x27344dc81f914ce 0x26e61af81070426 0x319c10b8dab102d))))) (q (q (q (q (w 0x26e411f864111da 0x1a524dcc1070426 0x1ff42c185e916c6 0x190c4dc889f03f2) (w 0x1c0c4aa809b0cc6 0x27a219fc33f12ee 0x37cc19f821306da 0xcfe04d8663067e)) (q (w 0x235433189cd1119 0x26c19f89550cc2 0x25dc6f188cc92ef 0x1c0c19f88d911a6) (w 0xd7c1d28c02867f 0x6dc2ae47038d3a 0x1c0c3ca87fd16c6 0x26c33186990c52))) (q (q (w 0x255419f81b78426 0x26c10986631cb2 0xe9429189488e07 0x136c26f865b1446) (w 0x1c0c46a888d020e 0x198c3308955067e 0x235219fc09b0426 0x84c04d866112e2)) (q (w 0x1d8c08687dc8a47 0x148c05c87d50fae 0xd7c04d86630426 0x319c5db8646821b) (w 0xb7471a8249042e 0x1a3a381c35f06d6 0x144c5c549559742 0x255416e8e350e06)))) (q (q (q (w 0x28b44ad8107178e 0x198c10986450af2 0x434275836b0136 0x22f2381c523067e) (w 0x319c65988b114ce 0x84c16e8249042e 0x41c19f84eb06be 0x1c0c682810d0a46)) (q (w 0x148c19f810d09d6 0x7e43b188bc92ab 0xd7c109810712aa 0x2556291810d0e06) (w 0x227c44c8de31125 0x26c381866312aa 0x148c19f810d09d6 0x3a0472b8df2821b))) (q (q (w 0x198c1b6810d1292 0x2242086c2130136 0x1a5440085290a62 0x23742468ae10e07) (w 0x1f6427588cd11ae 0x434291833f0172 0x25546f188d892ab 0x1f6427588cd11a6)) (q (w 0x434291833f0172 0x255441d88e092ab 0x4343ec888d020e 0x26c10986630172) (w 0xe9415a410d8a46 0x1f643ea869d056b 0xcfc291810d09ce 0x26c10986630172))))))) (q (q (q (q (q (q (w 0x14c402d8174821b 0x1a445b187fc867f 0x43404d86631396 0x272c086483b8426) (w 0xacc3ee49558426 0xd9c4adc7d70f9a 0x20ec4b8c7f30736 0x84c08686630faa)) (q (w 0x29424bbc0b90136 0xdc44078859037a 0x16524dcc95d1b12 0xc8c26283df0b5e) (w 0x19146c2824903ca 0xd1c10b86590ce6 0xd0c49883c10586 0xe6c6c589b9020e))) (q (q (w 0x26c4bb86611076 0x25ca2d7c10d0426 0x7e419189611632 0x85c32285af0492) (w 0x36141e082c3068e 0x26e408386731262 0x20ec109839b1b16 0x25dc04d8661021a)) (q (w 0x84c3318d108b5f 0x16bc453809b021a 0x16be41d809b0cc6 0x72c2ae810b1131) (w 0x2e943ea88a709ce 0xed404d86630172 0x255441d810d0b5e 0x2e41af895a821b)))) (q (q (q (w 0x2de405c8213056a 0x1dda15ac2130172 0x43441a8b3b01fe 0x22e22d7c09b0cc2) (w 0x23542d783a506be 0xad4109809b0cc2 0x191627589cc8b5f 0x1fdc41282b30eb9)) (q (w 0x43459d882706be 0xad615a85af020e 0x209c086874f0425 0x339a3a7c2b5021a) (w 0x1df441dc213074a 0xad43a7823515c6 0xad610989cb0b5e 0x10c422f8a93112d))) (q (q (w 0xffc02785c7149e 0x381444c45af89d6 0x28c41b588468e9f 0x1d3a498c5750b82) (w 0x227a3a7c09b0cc6 0x16bc449874f1262 0x43441180b90faa 0xad404d8663174a)) (q (w 0x1a741cf8e468e9f 0x1d3c4468d511222 0x1f5408688230f2a 0x198c15a82130172) (w 0x36846c4474f8136 0x198441a82350a46 0x148e3a7810d0136 0xdb4413867316d9))))) (q (q (q (q (w 0x43405c87cf1082 0x2a32339c5230e9e 0x3a5c46948938e9e 0x235c47088d9119a) (w 0x196c53d8a291076 0x41c59d8ae3068a 0x8d4291874f1126 0x41c4b843458ce6)) (q (w 0x8d41a2839b068e 0x1d3c10980b90ce6 0x1d3c6f943458a46 0xd1e04d8663068a) (w 0x229a291c14d0179 0x84c1a3874f1a22 0x84e04d8663068a 0x84c27381b71be5))) (q (q (w 0x22345d280b90faa 0x6de04d8663056a 0x15842308c4b08fd 0x16bc0db81cb0aba) (w 0x2e943ea882309ce 0x2e40868213056a 0x236a086c09b0cc6 0x41c3b188bf06be)) (q (w 0x1fb433188a1158a 0x43433589570172 0x2b144e5809b0cbe 0x43432f86631142) (w 0x34c3bc409b8136 0x5b40a68c748173 0x31d2086c0590376 0xc54355810d01a6)))) (q (q (q (w 0x6de06a8804821b 0x84e5488949110d 0x5a61f181691599 0x2d742b4856b17fd) (w 0x1dea15ac58502d2 0xd84422434599ce 0x20821a3ca4710d6 0xdbc42245af9cce)) (q (w 0xad2339ca39110e 0x1ec215ac3e303f2 0x1d3e012802916d2 0x1f2c463810d10cd) (w 0x2fda086c35f06d6 0x43440e47ed88f2 0x31d2086c8e31112 0xc3c6c18c8301aa))) (q (q (w 0x8ea086c10d1077 0x224e1a48357056e 0x2286744819302d9 0x20246dc52902dd) (w 0x24c6006814d1746 0x2556012802909a5 0x258a375c6eb0351 0x159c5fd49578a52)) (q (w 0x25de0d78e4092e3 0x26e602481bb025d 0x8aa4f4c0d3109d 0x942115c6a70df2) (w 0xd7c3fd4a238462 0x28e61f684c0945b 0x294625580a709a1 0x224a533c0d50ec1)))))) (q (q (q (q (q (w 0x23c2aa4893862a 0x4cc04c8a10951b 0x143c25b4a11826a 0x143e0c284ce896f) (w 0x32b2562c02b0269 0x12942a24ae1846a 0x108621084029677 0x2142291c4b30a45)) (q (w 0x16125aec85d07c6 0xa6411c4b6387d2 0xce40798d2496db 0x22c5464b8b866e) (w 0x2e860078480951b 0x236a5d1c3110cb9 0x11742c348db82a2 0x34d222ec3e714a6))) (q (q (w 0x33a5e3c68f0bd2 0x129c5eec6af0daa 0x2b3426081eb03f6 0xec25f0c3e302d2) (w 0xc6429143b1831e 0x2f9e71d83fa8a47 0x2fde01280270669 0x38825fdc3111a2d)) (q (w 0x15d45194bff833e 0xaa419b4a338b7e 0x30be64980449807 0x29825b1c1fb16c5) (w 0x2f2c4e14a618446 0x375a5e5c2230b52 0x14a40074ca381b2 0xec40b6816f00be)))) (q (q (q (w 0x534159835d04d6 0x34ca1d8c0d30632 0x170c4f94cb38802 0x341618c89ac99cf) (w 0x3e25f1c0c517c5 0x2122688c4a3094e 0x2ae269ac86506c6 0x23942994ab987ee)) (q (w 0x5b40b7805f0502 0x378e5e988109b13 0x3ea6e3cdc70ff9 0x177c19440fb818a) (w 0x1df2702c1b70bbf 0x280c3bc4e219406 0x38ee0668a409c6b 0x69c1df808f0aad))) (q (q (w 0x17ec2468b72811f 0x39061058e0e96e7 0x1f8a722c0bf065d 0x17042ca4e479bae) (w 0xc4c06a832a9c97 0x393670e8a688657 0x393672680d91021 0x1a4a727c72f07f5)) (q (w 0x394e2988e518c2a 0x219c46383b10ec1 0x2074471836b06be 0x393c5b4410d821a) (w 0x222450187608763 0x1a1432a410d821a 0x2caa342cc6f0ad6 0x299c7234e4f821a))))) (q (q (q (q (w 0x4344c38e4f1112 0x2afc3ed410d91c6 0xf4e1e983cf11d6 0xefa564cac90b31) (w 0x11a65ec127197a 0x38fc3538e4f8d76 0x38fe32983010606 0x396602380e3146d)) (q (w 0x397e29885291c85 0x122c2ab4e6193ee 0x1c241724e638a36 0x36fe2948dbe8e13) (w 0x50a732c5131611 0x49a733c4a5094e 0xfa447f4e69806a 0x39be35286b89cd7))) (q (q (w 0x11c3a4c6c10e91 0x2245dc840f092e 0x39f62638557024e 0x38aa741c6151121) (w 0x38ae0658c271b9e 0x335272dc5291cb5 0xc4c3ac4cd5861e 0x3a1619783290416)) (q (w 0x1d72744c2e1077d 0x1c22747c7f701ae 0x35c0084e938536 0xc3c67183289d2b) (w 0x1a36298868c9d2f 0x1b22734c0c91cd1 0x13a43384e9d93ae 0x1f8c74e8e8e9d3f)))) (q (q (q (w 0x2062750c36f1c8e 0x4fc40d4bdf97be 0x3a9e00e84c69d4b 0xcd2754c28506b5) (w 0x12d40074245848a 0x74c6cb80bd00be 0x68436341d3829a 0x3abe0f28a9c9d5b)) (q (w 0x5624ecc30f13b1 0xd0c1ac8103089a 0x362c187832f01b2 0x82c3ac410393b2) (w 0x17fc40b4d8b8eba 0xf441ea85a09d63 0x6de0db83289d6b 0x1dea75bca030901))) (q (q (w 0xb5c63f4eb981a6 0x3af656789729d77 0x42608481470179 0x3afe3fe86250f3d) (w 0x3b06293852d001d 0x5bc761c0590571 0x3b160a68ec11b2e 0x2ae12e80ab0ee2)) (q (w 0x97601d804115e9 0x443b8c00d1d89 0x3b040b74af59d2a 0x5343bd4ec5829a) (w 0x2ee412e4ec782de 0x5c212ec023023e 0xf542c04ec99336 0x1dc43b24ecb879e)))))))) (q (q (q (q (q (q (q (w 0xc44409885d1aee 0x15ac1f48b3e9d9b 0x362c2c18587014a 0x3a3c59c4b3f83ca) (w 0x3b3c3b88d8a9d9f 0x2bd23b8c3111d1e 0x66c1a64af58622 0x3b3e1aa816c869b)) (q (w 0xc4440a80ab10bd 0x32cc27289e48157 0x1a446ec8e7693cb 0x39462958e509da3) (w 0x39467288e770d21 0x183c42a4e7796ce 0x1143a4849490ab 0x3b5613886169da7))) (q (q (w 0xdc2b580c30de9 0x2b6420b85811ab2 0x66c7564ed787c6 0x1d2c37c822c9d5b) (w 0x16042b8856b1bfe 0x30c0648d269db3 0x3b6e1f18d590b02 0x35962e5820f1ac9)) (q (w 0x26b276ec613145d 0x26b63c8877b120a 0x180e29086030d15 0x218c4618bdf1c45) (w 0x2bd44604edf910a 0x2bd61b7836310c2 0x205a45fc0ab117d 0x144c5294af595ea)))) (q (q (q (w 0x40c4ec8d8a9dc3 0x328c4eb87f88207 0x3b960d08e889dc7 0xce2770c3df1dc1) (w 0x115c24a4ee7921a 0x932774c6370c7a 0x8c013878705ba 0x304e60986949dd7)) (q (w 0xf8c2c08633082d 0x15d45184eed8ad6 0x3bbe5e48dd69463 0x8e2316c30f0c59) (w 0xed41094239856e 0x3ae606c8eb88427 0x23a250bc09b142d 0x14a44fb48e98136))) (q (q (w 0x2e262e08b889de3 0x392a3f6c0290fd9 0xc5c0844e4b8aea 0x2cce04d8b328213) (w 0x356a527c4eb149d 0x8fc02a4d5b88da 0x349e1ea8d2680ab 0x2ae25e6c4e71799)) (q (w 0x2fdc54446658cca 0x2ae63348b8a9513 0x1a4a011c0231c7d 0x293a230c46108c6) (w 0x199c5304a4f8b8e 0x2e2e0d38e8894c3 0x2f2a6fbc0cd1bed 0x27344394bcb8cce))))) (q (q (q (q (w 0x28c24e6c87b1102 0x280c3ac4a318b82 0x3a2625285089c7f 0x1fea779c1d50de9) (w 0x28c44094ef58c8e 0x3be66c5832e9def 0x331666280d90626 0x2dd205dc0bb096d)) (q (w 0x161447b44b789c6 0xd2247bc3cf07aa 0x1bfc3ba4efb846a 0xa401385a68dff) (w 0x1f5c71187d09dfb 0x390a77fc36306de 0x28da780c3151b7a 0xcba51bc04303de))) (q (q (w 0x34fc58041ad835a 0x15b42d04d3f81da 0x1647678b269e07 0x3b2602f8ec8964f) (w 0x1d0260ecc1d0245 0x3b7a2fac6090bea 0x18261b1836d06de 0x203c3fe8d431029)) (q (w 0x3b7e1828b009d9f 0x20f2782cbd10ef1 0x35d42aa4f0785ae 0x167c19a4d7588aa) (w 0x8a41138b0c8b3f 0x1f72784c3370672 0x280c0084f0b801a 0x3c3e1918d589e1b)))) (q (q (q (w 0x21ea67cc51919f1 0x27ba788c88107fe 0x3c4e501876b1946 0x364c77f8bc90f99) (w 0xfc26c9c3b50fe6 0xd8c412446b88d6 0x36a78ac8411dff 0xdbc5354f17801e)) (q (w 0x26b269acd3514d7 0x3b0c76246578cae 0xc4400680d71b2e 0x365e6938584935b) (w 0x38a2761cec70ff5 0x1464744426984d2 0x77c19d4e898cf2 0x2a1c1ab46438c86))) (q (q (w 0x1ec44f04ec78d36 0xaec35047b191de 0x2c406d4f1986ae 0x1d8278dc7fd1906) (w 0x277440e8f1d8566 0x19846654f1f86f6 0x11e466589249e43 0x3c7c4ee8b2c9e47)) (q (w 0x43e272810e965b 0x19523d8c9250f61 0x190e69b890d0c86 0x384a492c2b30ef5) (w 0x11ec7914e1382fa 0x1ed40d28c849e3f 0x24a40d28c6a9e47 0x192c3278d449e4b)))))) (q (q (q (q (q (w 0x33ac4e38017098a 0x49c63085450aaa 0x35163658757184e 0x9946758003008d) (w 0x49c6138d450a8a 0x1b2c3ab86b30d7a 0x25a2132c0730e0a 0x922793c81b0a5a)) (q (w 0x12942614f2983ea 0xaee15d862a9e57 0x3072796ce531cf5 0x39ea797c11d0232) (w 0x9e41244f319bb2 0x14c45174f338c6e 0x3cde24985569e6b 0x24724b3ce5512cd))) (q (q (w 0x2c5e58b8b0f1d7a 0x2774596898f130d 0x2cb624c8e7a931f 0x39ea72ace951905) (w 0x34dc6244ebd8a4e 0xc42d68c3c9893 0x43c1d483a70d32 0x266a2d6c69d0cda)) (q (w 0x35c76282b3074e 0x100a61ec7b30eee 0x31d2762c9ed13ca 0xc3c6c183a50566) (w 0x53476089ac9e73 0x2aa46c3897a935b 0x229c08b866d021e 0xdc784466d9082)))) (q (q (q (w 0x2c5c4ae403d807a 0x281c263497b960a 0x3b3a582c3e31b82 0x3b144f28807021e) (w 0x27963fb811713da 0xeba4f6cc9b1841 0x29d476b4b17831e 0x2b942468b730a26)) (q (w 0x19a469f4d87834a 0x2684231847e9a7f 0x14a451749a18abe 0x1a7465389a09d8b) (w 0xbf417f888a9343 0x1a6416083ae994f 0x268634e89a1031e 0x49a767c9570d21))) (q (q (w 0x138201ec663007a 0x1284270441f883e 0x3cee2cd862a9daf 0x21644288d43103d) (w 0x3cfe5ef8e469e7b 0xcb47a0c1e502d1 0x3d0e28e8191017e 0x21827a2c23f1d41)) (q (w 0x3d1e4c78a691812 0x2fc06b81910901 0x69428e8ae48323 0x2f4c41e882d1e93) (w 0x36ca5e9cf450fee 0x244c6f4804119c6 0x30247a1896e9b67 0x302448c4f43931e))))) (q (q (q (q (w 0x6447118f431e97 0x205a7a1c311131e 0x3d3e4c78f4d9812 0x3d3a7a8cc091145) (w 0x2f4c7a38db31e86 0x3d141b781170b5a 0x1fdc3b8881e9b67 0x3ab469b84c48ee3)) (q (w 0x87c10d8b5d1e87 0x22fc12681251966 0x3cf425180ed0082 0x1e2c426885110a6) (w 0x2c8a79ec2dd10b2 0x32cc7568ecd1a6e 0x22fc092821f0436 0x3b46a18041049a))) (q (q (w 0xf3439184810946 0xb744d68c3d089e 0x22fe6e387711e7a 0xf8c10f821b1e85) (w 0x104766824d024a 0x201c4f284a301da 0x200c3c18809101e 0x2bd43b882dd117e)) (q (w 0x3d141b1836f1b8e 0x4940cc8d88917f 0x213c0768b39029a 0x27963db895319c6) (w 0x2ce47118f4112dd 0x279428e81911812 0xdbc7a3898f0082 0x6447a589128323)))) (q (q (q (w 0x3d3c4084191931e 0x6447a8889c9227 0x22fc4c78bd31226 0xdbc3ac41919b66) (w 0x244e2898b12917f 0x30f44f2c0ed1c3d 0x1dc461c80ab131e 0x230c1b78f3f1e8a)) (q (w 0x27944074af586c6 0x1dc461c80ab15ea 0xdbc4c78dc70b5a 0x45c79f81911e8a) (w 0x3d1a055c3631186 0x3d34408419186de 0x5347088d8893cb 0x37a4671884f1672))) (q (q (w 0x6447a2898f0f6e 0x1ede74a8e468323 0x1eda57acab10d15 0x27944c781911812) (w 0x230c0558ea1131e 0x3c6c1ac40ab86c6 0x2ac1988f39074a 0x45c1b188c30622)) (q (w 0x6466da881a8157 0x36da3dbc20b1d49 0x25fc420898f0cda 0x2ae05581908cdb) (w 0x21f47a4867510e5 0x220c10981170b5a 0x358a0c8c5af06da 0x3b222d6c5270cae))))))) (q (q (q (q (q (q (w 0x3b04159800f074e 0x16b43bd8657829a 0x3d2443e45ad8f22 0x19cc10988730b5a) (w 0x2c8e1b688830ff6 0x1cbc363822907f5 0x32469f83351dce 0x2e2c4388aef0a82)) (q (w 0x101c59a887d0a3a 0x21ec07686691646 0x21d43c7898f0322 0xdb4434888310de) (w 0x16b46f2887c8323 0x263c08b819105ba 0x220c3fd86730426 0xe94492419186da))) (q (q (w 0xdb444287fb0322 0x25ea0c8c0ab0426 0x13824bdc8870196 0x100e25985750806) (w 0x1acc5108e3b1a91 0x39407482fd059e 0x2c8e065898f11d2 0x197420189731bca)) (q (w 0x298c18c84b30106 0x24ec08b8a3f1056 0x206c3e287c71206 0x221c47480e10426) (w 0x19d44c7897b12d2 0x229c47480ed12ba 0x221c4bf898f1cae 0x19b2201c2131036)))) (q (q (q (w 0x19b672b88a705fa 0x395c4438de7114d 0x206c201866d12ba 0x84c0c88983110e) (w 0x26dc055c98f0156 0x32c4261419193da 0x37641888e7a8807 0x28bc05586910a52)) (q (w 0x2ac34885291bb2 0x69463b8c788cdb 0xd844bdcd5b12c6 0x6444c7866d1186) (w 0x14a4525868f1bb2 0x25ea336c0ab0d22 0x292c294866d06d6 0x1a3c6ec8191131e))) (q (q (w 0x19ba336c0ab0d22 0x27943fb438d871a 0x2ac0c8898f1da2 0x22fc3e340ab8cda) (w 0x2cb42af4191801a 0xc440c8899b14c6 0x275c34e83a71cba 0x22fe1d389168cdb)) (q (w 0x298c45f8a9509f9 0x3b1c0c883a71336 0xc44055866b022e 0x3af2336c66d13ae) (w 0x19b6188866d0a5a 0x31d245fc3a71e31 0x375c0c8831101ae 0x130c3448d56922f))))) (q (q (q (q (w 0x345464a8cb10ae6 0x198c3dd80bf03ca 0x371c5fd8329064e 0x263c016802f18ce) (w 0x2ac13887710622 0xf34391882b18ea 0xc443368917135a 0x5cc04a816e8cdb)) (q (w 0x1eec6e884028ee3 0xbc633879517f6 0x31d45f4851d005a 0x338c7478d2b186a) (w 0xc444c780bf01ae 0xc44194891713ae 0x16b433944038cda 0x18cc73e45ad8806))) (q (q (w 0x131c5898127002e 0xb92336c51d0aae 0x19343858a130c66 0xcd419c8ee70536) (w 0x148c3bd42e58cc6 0xb9407080ed10f6 0x155c33680bf0192 0x298c43480831bca)) (q (w 0x1e3c4c78117074a 0x19cc138886f0f22 0x221c28e81a50156 0x16b443e8925047e) (w 0x31dc44142e58806 0x21f40d282e50b5e 0xb964c784030b5a 0x125419b890d0e89)))) (q (q (q (w 0x2c9a201ccb907d2 0x148e040899b05e2 0x3722d6c4e10f65 0x79472e85230cae) (w 0x45c6f38a2112ba 0x1f1c1d483a7063a 0x32c4c78df30d3a 0xb941b683b51866)) (q (w 0x376172836d1cae 0x288410b81e51979 0xed46f98523942e 0x3632385c0cb131e) (w 0xc541d28a6f1df6 0x69473680e10e16 0xed461980dd12d2 0x15ca06ec2e506da))) (q (q (w 0x2882385c98f18b6 0x26c385874583ee 0x37cc48bc2fd0196 0xdb4481893b076a) (w 0xb9418e80dd0b5e 0x1bd46ab40dd96be 0x138c26d42e5860e 0x2ee420144db8942)) (q (w 0x18fc3318dc11ab2 0x25ee63b88c08807 0x5c1fc8ad10b41 0x1ab41168127007a) (w 0x39419b8b011a6e 0xf639886630672 0x84c10587e3027d 0xd4a09fc0dd1a6a)))))) (q (q (q (w 0x1d2c0ee81430cfa 0x1d543a986ad0dbe 0x145409385450192 0x23c53f8a8d0a36) (w 0x50e0d2898f077e 0x278413185e30079 0x1b1c5808c271a8a 0x34e403986fd0d66)) (q (w 0x198c18283370536 0x82c68e403d9cc6 0xd8c4c7897a83bb 0x7744bd882484c7) (w 0xd8c1098d35131e 0x1eac02a45e381ba 0x209408b85e30332 0x2ac1098d3503ba))) (q (q (w 0x98a2f1c36301ba 0x20942f188bb034a 0x84c69a836303ba 0x14b467a41dd81ba) (w 0x25fc63b819901ce 0x263c08b813f1082 0x365a073c0dd03ba 0x4fe28d8515097e)) (w 0x6943db8def1081 0x34d44c780e712d2 0x37606e81dd0426 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(5,14942159955973048942596),(7,14631403667),(8,1196144),(17,16783227615024978621924743024086163460),(30,6076927240430560774826212676217249600409306536988535263723526),(33,9740061028098951421956),(34,9740205143287027277828),(35,9740205152083120300036),(40,109961364504713),(41,109962438246537),(42,8117405149934025383977),(48,6346400623618463793296),(49,4501537034272000925731),(57,14942214005766452543494),(63,102816283893919),(64,95668115996806),(71,436899745752399889),(72,4501537032622934736915),(77,974901),(85,1148483881381928985),(91,963870387829194903),(92,86321931657300),(93,14363025563),(110,9408974471015336255513),(123,14124386227962115924295612256487645190),(124,10256777031044749778962),(125,46733808017427),(126,5903674260050381267080),(129,57430876338236701049978920),(132,7748456757111532191891),(133,8154023897059201384501),(134,17047224473),(135,77078208492409444191617176),(136,544750141319921844904694808710),(137,963870386017198226),(138,963870386419851410),(149,109961968525449),(157,9371936884177549631628),(158,61026049794084),(159,16783471070798656966043445651969196036),(161,72591873835590466136333432595696886809676564834426886),(167,8707732492637753811089),(171,13356163251),(176,435807185773673309542933856309),(177,7969898756287098986644),(180,454914145604149284),(181,17114316911),(188,4501537032622934810643),(197,797232802361991302),(200,138550008930369),(214,99516809453652),(219,1116992225336828024),(233,37222846487515946744272974856313798803),(236,88255274428408691668852740),(240,819754648521056310),(259,11419197076555677939049360733958707010131013451780),(265,138550948823105),(270,53332488216599),(277,1338772745269375909803418336673796),(278,10847144907794660253730),(279,10847144912193109418018),(284,100067035119783),(285,126455515512999),(286,126456052408487),(289,3726625148993387438105),(290,18740379566573784135835670),(302,15952460154805162981830930552244609033),(303,124259512541362),(304,58830650449961),(306,5675094641420020567595250787598406608565062521489859385884678),(307,124259512262803),(308,49515893028487522547644576202355933219),(319,76472675513804472920154266),(326,837768498012233768),(330,121509256011858),(338,36876332954686169194815514),(342,119686534117683002794442758),(345,104466155282579),(346,2048763556028991764277431701413894),(348,6899884012822066233478),(349,16040902827),(351,8523427204579471048872),(356,508967237810774061),(369,1582186420220897410657437207363590),(370,147018765352067423742322301851490085552132),(371,81919321194564),(397,1139530564975902900),(405,99516809420947),(410,34088551759894),(414,4612194980716322562053),(415,9334975827192111595665),(418,102266662174785),(419,102266662387777),(422,119686534126683053747281926),(423,2028404384168011847711556643110916),(454,1121495270107447348),(457,58337570675921678262050950),(464,102816619552937),(469,1148518522240229545),(472,118479084213250051027828758),(473,1144019321196298385),(486,1196099),(489,10201096245),(491,13221642374),(492,1630354),(493,14161166470),(494,15234908294),(501,11953868503918762827780),(502,11953940561512800755716),(504,13691846853),(505,15302492357),(508,179226167279687),(509,179227241021511),(510,179227241136199),(512,14362935495),(513,90553272495615477839764322724864646510945271403380742),(514,8781690634858845773990),(527,1049465171444646038),(528,128108541304969),(543,1139472834641862704),(545,14942340130748496445506),(546,140203706032315),(547,13758513286),(549,869299743993495686),(550,14698037382),(551,1196039),(554,53332622811168),(556,1135012669414613016),(558,454911396825112612),(560,16980254925),(565,13423386765),(569,531458844850053142),(570,4612194980717128228937),(575,114912656949392),(576,13422968904),(577,869292046204256390),(586,12396644407632368042000),(587,12396716465226405969936),(590,1076457628526428294),(591,123159329734800),(596,35666890761363059643064389),(598,2292179711394543328832672076382214),(599,4501537039771236974642),(603,1040455223410761878),(621,1013428127148458067),(642,4612194978517299175441),(647,4353854987594686259231),(648,102262970974261),(657,418443380610671262898688565268),(667,138553499295900),(669,75319298277412),(673,1576312652513853470),(674,1576312102422495262),(696,59380809375812),(697,19607695129203419520865495694713159684),(699,15436906723),(711,1062977070777917636),(713,8707903660212067082409),(718,247724370804678691),(719,4095641094161963606038),(722,6174711875),(726,945864783466389590),(727,1135006073418686504),(745,1040457420286271638),(751,136351589761144),(754,8707894651363544965293),(762,123315045777652445849600045),(768,216197523877076997),(769,563017030409297997),(772,1117018610058854465),(773,100617461989524),(785,1648379043718709294),(786,99516809453715),(787,1648378493627318318),(789,16040902830),(790,12148170806),(800,102265050898485),(801,4382262508914162010967874032781476053917941764),(802,1040449724912951449),(803,105565599793205),(811,631417430156519947475606462598),(818,463922444504735782),(822,309514329408637914387012853780),(825,138550546104385),(826,136903627710633),(832,14757953772948514619450),(834,37783285749467202860687395),(838,139103590523037),(849,2028404381750012634529708617285636),(850,14352044320389790793794),(851,14499438098204019703812),(852,99517346324524),(853,6899906537417474179206),(854,14647012050793696116740),(855,14794586003383372529668),(856,14794766178158820032578),(857,14610172612439680614406),(858,15089733908562725355524),(859,1148522366168072240),(862,3252489),(863,3318025),(864,3350793),(865,3219725),(866,14351918195407746891782),(867,14462598659850004201478),(868,12148113452),(869,14794640053176776130566),(870,125906229297196),(871,15089787958356128956422),(872,3219733),(873,3252501),(876,3252503),(878,3350807),(879,3219739),(882,125906229436460),(883,193137990638882247014325813254),(885,14610109554898071912464),(886,3350817),(888,3219749),(889,3252517),(890,1338767792904755849467804898082820),(891,3350821),(893,252563344060155608334577418256),(895,3006759),(896,3219755),(897,139104060178496),(899,532377692804023234221657227410),(900,2271823009066154195719340926566406),(901,2393517471826699977445093587230724),(902,99516004073496),(903,8052280037359399938320097612021766),(904,11695587048793571459078),(908,3350845),(909,106113610014769),(913,1196111),(915,3219781),(916,106115154411564),(918,3187055),(920,3252551),(921,3285319),(923,292183169190877664491053064261),(924,105015240040582),(925,1026919682362179621),(926,486444291267928132),(927,3219821),(928,15053020595190753755202),(930,247727119315140613),(932,2760969),(933,14499618272979467206722),(934,3285357),(935,117655663714311),(936,139650930237609),(940,11543920684),(942,11275485224),(944,2080914),(945,140200283398294),(946,15302017124),(947,122105640140007374858846224),(949,1278098),(952,990878240020267153),(953,2251609940123707495251472887627780),(955,14362493014),(956,1196116),(957,12080791604),(958,12886097984),(962,486444291267928137),(972,74959193782879369722658936),(975,12215009334),(977,414377898519330841),(979,8560329705973257519272),(983,12147916947),(984,529870376669163829950157144080),(988,631424682789077917966160699526),(1006,10201743384),(1014,3763460089245669244944),(1026,16644194424),(1029,14631403676),(1045,16912629884),(1048,119860459012136),(1053,12282405017),(1063,15033581664),(1066,9335119980317432447020),(1080,423386199433338905),(1083,463901001410486280),(1096,119860459208768),(1097,8486358060652213633174),(1099,119860459126838),(1104,57733070796056225020788876),(1106,460565986559529553624057397393),(1111,774687862700204076),(1114,495452588020785193),(1119,140200283357359),(1121,12483231802),(1125,14631403604),(1128,120409073868934),(1133,9335038892430503157908),(1138,120409073991814),(1139,9777152703221035737092),(1140,34088551882774),(1142,1026913084486623269),(1144,1026913082406707240),(1146,4501537034272000852003),(1147,15301369892),(1148,4501537037571811065906),(1149,140200283398314),(1151,14647012061241271173124),(1152,1148518522240098457),(1154,120409074065542),(1156,869299193298362528),(1158,14499438109751106387972),(1160,869290396399902854),(1161,995364244374069268),(1162,720660063086247957),(1163,210473383167260113947324653593),(1165,17046904981),(1169,4169428086949006385193),(1170,855786745618473012),(1171,170159960773531231882384267237159247970310),(1174,69822587350213885338714246),(1175,71939609568164878675763374),(1176,463042169349179571497212215443),(1178,819743653069250706),(1180,136354073247864),(1182,8486326532155951612054),(1184,1360499283019291960764519364558627365516984326),(1188,138551351525429),(1194,64877494984711),(1195,9335061429123290472544),(1197,104463805661208),(1201,123159933714528),(1203,139104864895072),(1206,1148480032755671088),(1208,463926292661215268),(1211,783714856385847430),(1212,1026925181195755620),(1220,423386197889835030),(1221,436896996973273119),(1222,508963389318815791),(1223,532543),(1224,4353823461296977666073),(1225,391858252256043033),(1226,454914145604223049),(1227,20771479616322655426023469252228661254),(1228,16980000925),(1230,9408695223649988845616),(1231,2150158270771006118228631549427716),(1232,631421057192381850274860843190),(1233,16980336797),(1234,972886381230612566),(1235,64987511328574877718732850),(1236,120410953269398),(1237,1582191371073917402547305542893572),(1239,837765198806908986),(1240,12148162581),(1241,8560320664682497744916),(1242,725141668923932745),(1244,6235706646178032681105),(1245,106115691372688),(1246,3763523139640452431888),(1247,8707655931444088512657),(1248,121504424476780),(1249,495452587550883862),(1250,855786745484271773),(1251,193140408490553001469529890820),(1252,571996608583481896766594908208),(1253,17114341559),(1254,534845411969048621400455708724),(1255,4353927053985890885673),(1256,2072685),(1257,17047134356),(1258,1071983720276500646),(1259,102816485318825),(1260,855784546662293651),(1261,16711999717),(1262,2089023),(1263,4612122914324044087316),(1264,2150158270771006118235229424582662),(1265,17114341535),(1266,8264843942302037909529),(1267,8449514108801221181593),(1268,1008892638462648416),(1269,12953542812),(1271,12483444794),(1272,95668115996756),(1273,136904768561305),(1274,8412530542063915925548),(1275,139103590645933),(1276,7121222428107295981704),(1277,69218419556783805007446152),(1278,16980418733),(1279,4612172460519632576532),(1280,7121258459103539544200),(1281,12147957907),(1282,136902687924377),(1283,16979435613),(1284,563009333559468052),(1285,47834460618772),(1286,17114341563),(1287,105784588312519601408966686),(1288,7969817696441138856084),(1289,563017030879158357),(1290,9335083925677795622956),(1291,34088551882790),(1292,8560262138231461576838),(1293,140203706032311),(1294,9187491964736656031880),(1295,56631627382820),(1296,30240126828564),(1297,6752301060730723270792),(1298,8560158544446727987336),(1299,6862981524623493202060),(1300,8523364151435908800665),(1301,88521357598816),(1302,98966516015163),(1303,119860459110452),(1304,1139537714687090857),(1305,9335092958718527447213),(1306,1062977070912282820),(1307,137485043442091120175285516926325832597508),(1308,802215371997000544479961743364),(1309,864777450386792512),(1310,9408663734191557648528),(1312,454892702778163205),(1313,1148524020670529670),(1314,1148524019462701190),(1315,102266124640309),(1316,123314971882583162079371284),(1317,16980385949),(1318,7121150361716091158664),(1319,8523364146487770816665),(1320,531472589483319315),(1321,50583374045252),(1322,138551350689845),(1323,2072669),(1324,255045572327589054522597621764),(1325,106115624198313),(1326,102816619421846),(1327,8781695141208057897161),(1328,495452590638030889),(1329,1148522920890466438),(1330,11544125607),(1331,139650124685461),(1332,1135030262943187009),(1333,138550947881005),(1334,16711753897),(1335,102816619552941),(1336,44127489669527627368628228),(1337,1040449725517078678),(1338,16980344941),(1339,212947450041573385342862540804),(1340,725165861937872960),(1341,1040457420286353577),(1342,531476438915391510),(1343,35738288791561),(1344,255041340828938943801141018628),(1345,508966138030718993),(1346,508966138030858257),(1347,16040427691),(1348,17115575208504905251150354186911219716),(1349,59380540940324),(1350,53332622581777),(1351,140203705983159),(1352,102266662002753),(1353,120411020517574),(1355,160627567726412864958653021312499385942020),(1356,9335169524312118607992),(1357,193137991266184144307630505990),(1358,12550840484),(1359,2072787),(1360,106115422937242),(1361,463901000940683272),(1362,463901001410486308),(1363,64874877435911),(1364,463904850171019305),(1365,1040457422434017446),(1366,968374537145335961),(1367,508960089106333704),(1368,67627213692964),(1369,328785314464317460),(1370,12483649703),(1371,125906229469332),(1372,14456936645536870513363243336462368772),(1373,9334975845334053494932),(1374,106115624075313),(1375,382851052867067929),(1376,8707903660214080315556),(1377,968378386040152217),(1378,972861642219094151),(1379,328785314934104084),(1380,71335183677927803335647252),(1381,16711868569),(1382,454914145604149268),(1383,454911396825079828),(1385,454910296172298260),(1386,508963389520125997),(1387,436884899660742676),(1388,486444290798067748),(1389,3579096243393221804052),(1390,486445391383535689),(1391,14610298737421724516418),(1392,1040457420286271634),(1393,118209782268051),(1394,508960090381426720),(1395,508960089106317320),(1396,1031423832416952468),(1397,125906229543081),(1398,1121523316177813670),(1399,50583374045204),(1400,119860459159610),(1401,1040435979809603753),(1402,563009333827960868),(1403,16711753881),(1404,136904701575369),(1405,531485236082286662),(1406,869292046472691846),(1407,4353895526038982172710),(1408,391847256133091353),(1409,91812442480648),(1410,1139466236766789652),(1411,1076422440597069897),(1412,414377898519330836),(1413,454893802491289620),(1414,1582191373794443236556237485244420),(1415,16711983273),(1416,237708063957665923211175526406),(1417,563009333223923732),(1418,91818415226921),(1419,7084410014100092207265),(1420,563003285440184340),(1421,279798025256529416402686427142),(1422,17114259615),(1423,8080619764672686694534),(1424,9187383881097264046233),(1425,1260129591917845913227555525261552599311712262),(1426,53332622319625),(1428,382835107532316680),(1429,139654889734197),(1431,117659959255191),(1432,436889300727308305),(1433,30240126844950),(1435,454892702644117512),(1436,102816485245076),(1437,12913148740845991256094),(1438,106115624181929),(1439,246392350785535940960338556771232829915152),(1440,4612172462718655569941),(1441,1044961022799577252),(1442,247711724743057416),(1443,123709890470023),(1444,17114292383),(1445,8560194570494699421849),(1446,391843405828882440),(1447,680108418610380838),(1448,3252549),(1449,14351864145614343290884),(1450,8117346601489669456017),(1451,531478088451285062),(1452,8560194570494699421841),(1453,8117409653533988520083),(1454,8412616112100734443564),(1455,17114292407),(1456,102265050898477),(1457,454917444138770437),(1458,508966138030923824),(1459,102266125385793),(1460,531472590490353686),(1461,67626139820100),(1462,100066833784879),(1463,62870636635070971071570060),(1464,140200685731974),(1465,4169419077551936512045),(1466,1040450275608436886),(1467,1148522920622030982),(1468,1148518520494489624),(1469,508963389520060457),(1470,1026915284315185189),(1471,9408911390931725729833),(1472,869295344739131526),(1473,995415928669397190),(1474,247722721268752392),(1475,6752228991040648011912),(1476,1040457421158719657),(1478,508966136889843753),(1479,454910297178931221),(1480,36876591420795475506798642),(1481,1582191373794258791633498526580740),(1482,121508920557632),(1483,14631403655),(1484,414379000178581529),(1485,77076142222855768844140678),(1486,4169459609948582846505),(1487,106114684551231),(1488,119860459274312),(1489,124258908332213),(1490,117659958976631),(1491,1148465737426681881),(1492,995415926924337330),(1493,109406776270916),(1494,4169401049959085973529),(1495,463904850171043881),(1496,1148524019731210374),(1497,104466155479194),(1498,9335083949869669654692),(1499,1139532214243139642),(1500,46734680629268),(1501,1139531659587747888),(1502,106115691405447),(1503,508967237542289425),(1504,102265051390005),(1505,123708011577501),(1506,153824745646579196030606498570397433331716),(1507,1139466235625775145),(1508,99516339626008),(1509,7969961774242463146025),(1510,123709487784086),(1511,2292174757820739162940200003551238),(1512,12147990675),(1514,4169401049958951755801),(1515,4169419070954866581540),(1516,12147916837),(1517,85766269444137),(1518,163423802475811881415342080004),(1519,136351589769336),(1520,2048751176628414411501050836221958),(1521,50583239565331),(1522,70126220964796988389924912),(1523,252561531298705554139634515972),(1524,436871705521192977),(1525,27223612566436468823339093578082444752581474631698),(1526,815232899636076552),(1527,106114684526745),(1528,136904567349449),(1529,382835108740366361),(1530,531481387657117734),(1531,4161200135),(1532,123314344747336099095494722),(1533,125906632220845),(1534,4169419077551936348201),(1535,123616244075262640916799494),(1536,12282405028),(1537,4353931535042644164655),(1538,864790644794761280),(1539,508967237542551600),(1541,1008892082800304153),(1542,2089071),(1543,7896030720147173081237),(1544,486444291670253609),(1545,9335083946572611223604),(1546,2693463351933144473625),(1547,1677885447),(1548,102262098108469),(1549,105562915184693),(1550,470472529851948959310790426632),(1551,869295345007591558),(1552,2089190),(1553,17113669695),(1554,1062976521022054601),(1555,53332421550100),(1556,62129588445220),(1557,98966449619093),(1558,136352395354232),(1559,653654103178505948025053118473),(1560,1062976521022021796),(1561,138551351410741),(1562,138550613024892),(1563,119687825596956837415600194),(1565,3210062261837581459476),(1567,8707908163811694518445),(1568,3726625139097782788121),(1569,973055026759360682935169073188),(1570,62129654865929),(1571,79793273545154528748314628),(1572,7971237063815741353522026489462790),(1573,106114214789265),(1574,819722210310119483),(1575,1144035258342580277),(1576,106114214764689),(1577,17114644673),(1578,1049464070926041191),(1579,1121519466880106569),(1580,1031426580591648813),(1581,292768063391211537),(1582,508966134742261777),(1583,97309530832932),(1584,5704802324),(1585,121501874036756),(1586,69219341839917902650318868),(1587,1148520721598955670),(1588,508960090515742797),(1589,6510207008),(1590,508931499656265736),(1591,59380406231075),(1592,16980484301),(1593,16980410540),(1594,11946573958),(1595,508942496181854240),(1597,1819515279467397166),(1598,508966138701799465),(1599,508967237810782253),(1600,7583948848),(1601,12282405012),(1602,2147688455),(1603,531481385576480803),(1604,436900847009046560),(1605,4501271293853754974231),(1606,7584186447),(1607,153826074712310752356334116195437035700228),(1608,508963388110790697),(1609,26391030841349),(1611,1044961022799544357),(1612,2150173129678439523142843855552528),(1613,16711999657),(1614,864785694038827049),(1615,819754096349077556),(1616,8302025713055834144816),(1617,102816485187737),(1618,544987237797502998),(1619,102266795630643),(1620,14631403632),(1621,1139541012483276900),(1622,1040457419346722962),(1623,202684525636100104),(1625,75264155698214695773585576),(1626,138553096503420),(1627,423386197889835033),(1628,2292179709278148300181285718179856),(1629,100063477383175),(1631,18777556473198315224145453590945931270),(1632,802215371406646180177395392537),(1633,1148524020133937302),(1634,815237854484856872),(1635,382823562593116179),(1636,1148524020133961894),(1637,531476438915391558),(1638,4353697344013394501654),(1639,8412553066102185599013),(1640,26391030816776),(1641,1512804170622910521365),(1642,100617462063273),(1643,6510313551),(1644,125906363785260),(1645,238717171549937672),(1646,563017031214661709),(1647,563017031214604365),(1648,1008905832870617184),(1649,123157450236000),(1650,4169459609950059102241),(1651,136904701452441),(1652,508936997617082376),(1653,508960090515644448),(1654,436879402505281544),(1655,97314363261036),(1656,12148170836),(1657,76770700660638330011238416),(1659,99517748903973),(1660,68725584339012),(1661,220690126978818056),(1662,12148170864),(1663,68726725304412),(1664,950328247362166804),(1665,815249395263643730),(1666,124259512311955),(1667,463904850439495721),(1668,1008910782686273632),(1669,4612122915425703338009),(1670,47152018080079915230937104),(1671,454892702644117542),(1672,10256772556582583205911),(1673,563009333827960900),(1674,454910294360227845),(1675,125906229543085),(1676,12148170810),(1677,869290396399935622),(1679,2150175607069896720337866078683142),(1680,3800484172986658979881),(1681,19042611016973841802141704),(1682,1582191373794258791636246970105860),(1683,250093812170447533423001124868),(1684,982950083301382103002163331078),(1685,99516339626063),(1686,689133216292995105),(1687,136123913954144765874656359839850557390852),(1688,454910296977907782),(1689,9187519006128649715880),(1690,138550948757569),(1691,118780098020886115820675078),(1692,531457195313979417),(1693,973046562987099060803037364230),(1694,3800421139085892444185),(1696,531457195314110505),(1697,3800421132487614603289),(1699,436871705521209361),(1700,982954919004746136508650536964),(1701,8560081976655388672039),(1702,140203706032303),(1703,3209981194294838632456),(1704,140203236270255),(1705,130857454854279),(1706,855784545655709849),(1707,59380406312996),(1708,486444290798026772),(1709,1139541012685062184),(1710,120960977117331),(1711,14698037334),(1712,69219341839917901845012500),(1714,75264081780615867719270552),(1715,4353895502396998885398),(1716,105565264437312),(1717,563012082741321764),(1718,102262970679349),(1719,106115422937264),(1720,12953510044),(1721,7896071249241727221809),(1722,117269937010192386619605008),(1723,125356473491556),(1724,99516809191489),(1725,1076429038002413616),(1726,98967590248507),(1727,138550546104379),(1728,1040432131183288470),(1729,12282380423),(1730,138550948036661),(1731,2821198092027443142577742924239857919868477446),(1733,815242252061605928),(1735,17114644654),(1736,1148524019664003206),(1737,1135033010379825176),(1738,436889300592893960),(1740,436899746289295377),(1741,118210789040275),(1742,869299193029828742),(1743,1040457421292904614),(1744,106115422937254),(1745,1040457421293019305),(1746,869297544366489754),(1747,17047134365),(1748,17047437516),(1749,508942494772543524),(1750,139650527371419),(1751,9371936884177549631636),(1752,90712930852872),(1756,486445391383207977),(1757,119988322805682997972582406),(1758,986392784549593245),(1759,9335038892430503157900),(1760,486444290798067732),(1761,869297544165146778),(1762,1148524020402372778),(1763,12215296054),(1764,12147007509),(1765,6678284364016685645909),(1766,6678284364016685686869),(1767,50583239335955),(1768,454910294360268805),(1769,486444288650280980),(1770,1026906485336973421),(1771,12550840468),(1772,2072781),(1773,563012082606833700),(1774,16979828820),(1775,810740300292562984),(1776,1135012671294603304),(1777,15033868384),(1779,391847256133115929),(1781,810740296265924657),(1782,1008905280966885441),(1784,125358956970084),(1785,1135012671427887157),(1786,15952379012785535331404239574199746564),(1787,118780356360881986638880774),(1788,34155881083312061513277465),(1789,1076422439858675760),(1790,2072660),(1791,54429986775078),(1792,623986464673543693777091616793),(1793,76169705891856856027668516),(1794,136351589802104),(1795,8154325640435674382389),(1796,328789163828887577),(1797,671105071203450965),(1798,18740379562070184911183897),(1799,99516809453721),(1800,88515048620080),(1801,34636696854548),(1802,531454995149824019),(1803,4353679326865300561939),(1804,454892702174330888),(1805,220702223016165384),(1806,99517413531796),(1807,463904850170945558),(1808,105565264224320),(1809,1031427131153162388),(1810,1582206226354241226135316910358532),(1811,824256599484997779),(1812,3726467505962992566307),(1813,1182071540368334500109677942478795286432129030),(1814,486444288650321940),(1815,869299193499590809),(1816,10323059685930748125403900486127811574508193628164),(1817,160626238498417080042890779954383341879300),(1818,12147957844),(1819,3914933431841384533235083862605877),(1820,7121298991500185804953),(1821,454910295165779973),(1822,508967234253758473),(1823,99517346291756),(1824,815246651652546713),(1825,119860458881048),(1826,12148047893),(1827,99515735449665),(1828,9335119972063175688236),(1829,1040457421158686884),(1830,76170591592311111440662593),(1831,14462571634952765513732),(1832,139103321825436),(1833,139101979648157),(1834,100617461932144),(1836,98012288615576076472239108973829457756164),(1837,1139531116677914781),(1838,1013430327111540893),(1839,1139532212296941592),(1840,9335083920729994100760),(1841,508960089911697440),(1842,995342250450124820),(1843,1270061829732941851),(1844,382828510462550021),(1845,982954919705794484848919207942),(1846,3579051192005664382998),(1847,9777251790109821993026),(1848,139654957080672),(1849,139654957080733),(1850,16980115520),(1851,1139534413266387009),(1852,2072801),(1853,14631403698),(1855,105563586273333),(1856,138551351279669),(1857,9335119974268373672000),(1858,99517144924204),(1859,139104865722488),(1860,563001636575420442),(1861,139654889570357),(1862,17047724189),(1864,4612140935321771196489),(1865,2271823009066080390728097823064070),(1866,99516339626096),(1867,123157584715872),(1868,1139532215451222060),(1869,139103052759124),(1870,102816485285932),(1871,16711868617),(1873,139094999711780),(1874,138550613147772),(1875,414377897445457925),(1876,8744612477683476152461),(1877,9408803350728748187800),(1878,118477608307068424572575750),(1879,12550840357),(1880,85770296467501),(1881,283744370790965256),(1882,64878568857667),(1883,109963310735432),(1884,86321931657268),(1885,508967237810921517),(1887,100067706175542),(1889,8117409664529306124340),(1890,9335047908976948912180),(1893,7248584771),(1895,1139533864718540896),(1897,237708971094869580593655521284),(1898,130307430383661),(1899,118210788769875),(1900,1204379092709686449326531617458029598448402472),(1901,17946626689321232725983863544943419398),(1902,8744788135111843749940),(1903,391847256401567769),(1904,121509256028245),(1905,842272647463247916),(1906,508942496181723153),(1907,973056536625236998775969464324),(1908,101553938307238249435103248),(1909,92366560567303),(1910,34155881029262267304402952),(1911,102816485187608),(1912,1139536614504374429),(1913,1338767792904755858476653420265476),(1914,105565599989916),(1915,9335092927930054180964),(1916,815232906212769832),(1918,64878099054599),(1919,837761898056785960),(1920,61662227405367843709190168),(1921,531485236350738502),(1922,12147990612),(1923,756640474814849064),(1924,19608202219155280939571775580621897732),(1925,10201653272),(1926,12147957872),(1927,3984951630217435586597),(1928,7416487432919978786868),(1929,12147957818),(1930,1135009371953569832),(1931,981896879423029397),(1934,139650728943773),(1935,117655663714383),(1936,544987237797503046),(1937,123149664591879),(1938,123150604443673),(1939,1135028615890567264),(1940,454889953663721510),(1941,50583642480660),(1942,1139530564438958237),(1943,470472529851948959311327338519),(1944,16980328626),(1945,4169459583008668721190),(1946,9335047916673530306612),(1947,508960090381090833),(1949,16040444007),(1951,1116992221779787841)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x952073c4b7100d 0x204c10b88150b82 0x24346e083371e12 0x8fc3318803138e) (w 0x1e0c40486c70066 0x201c26d84c483bb 0x265c0ee8037002e 0x1b8c2a181411d12)) (q (w 0x205c16786cb0eae 0x3a407280ed101e 0x49c0908a7f01c2 0x151c40487831006) (w 0x2ac4c783bf0586 0x205477680e6806f 0x203c070811b161a 0xb9458083391e12))) (q (q (w 0x205c17082cf0bee 0x30c0648e231026 0x263c1df8037017e 0x20243c188030696) (w 0x82c11f80ab0cc6 0xde3fd836f0ff2 0x39e2ba85c11685 0x205462184b71026)) (q (w 0x3c242a18e8903aa 0x24343ab8141066e 0x3ab43658b0d0dbe 0x20243c18803131e) (w 0xdbc3fc820b0a8e 0x39407081a10336 0x323a0eec0ed101e 0x2ee428c8337060e)))) (q (q (q (w 0x18dc31f8b130552 0x15d44c6881484c7 0x136e6ea8c650aca 0x200c4c781dd04c6) (w 0xdbc3fc820b0f06 0x3941de81a10336 0x15c1f2801e83bb 0x100c5dc8495040a)) (q (w 0x343200fc0030c7e 0x3a2400f85ed0bfa 0x1d5c3a181410a86 0x1b1436186df0de2) (w 0xdbc4c78ead0d96 0x66c40487831006 0x39a00fc3bd0342 0x18844098815096e))) (q (q (w 0x7c26d86370806 0x3b408e880f03ba 0x200c4c780e101ca 0x151c05586630f06) (w 0xdbc3fc820b047e 0xef40d0819b0ff6 0x3ab415085e6803f 0x5c4cf8ee7191e)) (q (w 0x130c26285190d12 0x194c184830719be 0xce4091864d0ca2 0x263c40b801f066a) (w 0x20243c188030696 0x6840cd80ab0cc6 0xb9200fc7fd006e 0xce440988170bee))))) (q (q (q (q (w 0x30c06481191c46 0x8fc01b801f017e 0x1fec3c18803131e 0x1ff4331836f0ff2) (w 0x2c34122401f8156 0xde62d83bf0596 0x66c1de8d251c19 0x1c2c1848307006e)) (q (w 0x2fec62d88131ba2 0x2024401898f0fee 0x2ce201bc7fd0cc6 0x20441df866d017e) (w 0x8fc105801f1816 0x1fe43fd898f006e 0x131a00fc0ab06de 0x1a242fb85fd1982))) (q (q (w 0x3ab412e87270c7e 0x30c201bc19b05ba 0x186c31586370bd2 0x326202bc211151e) (w 0x31f431f85210a32 0x15c40985f71626 0x30745598807006e 0x316c40487831006)) (q (w 0x205c63b82dd1e5e 0x1fe44eb87f7131e 0xde18883a506de 0x17dc36382a90c6d) (w 0x93466888131a6e 0xdc05f811f1c46 0x205c63b82dd0336 0x20243c188030a8e)))) (q (q (q (w 0x275c3fb8c5b14de 0x27944c7836f0ff2 0x1fe400f89d70fee 0x206c4c7836f0ff6) (w 0x7e06e83b51d02 0x7c40d83630ffd 0x3704655401f81ba 0x115428984970d2a)) (q (w 0x1d0c2a285530aaa 0x309c36586c50eae 0x259413b82c71cb6 0x3a4076886112b2) (w 0x3c94093812114fe 0x7c525898f1e46 0x15e1838d28806f 0x3a419c8ad70612))) (q (q (w 0x1c4c38a86630d96 0x21344298377108e 0xb3c170885b0f16 0x263c1df898f05ae) (w 0xc741a586830156 0xefa06ec01f1496 0x228c6eb80bf006e 0x1b2a01bc98f01ba)) (q (w 0xefc56b82cf01d2 0x338474a844f1dca 0x2fc06b8d2b03c2 0x9c41bb87151bae) (w 0xd2c341898f006e 0xde00f8a4b063a 0x376441836b10c1 0x39e423836b10d1)))))) (q (q (q (q (q (w 0x3a4a06ec03701b9 0x285c48b80e914fe 0x23f449988e91652 0x37413888831146) (w 0xdc642898f077e 0x2114065852281bb 0x39e4c780e7103e 0x331c19c805715ad)) (q (w 0x1c4c38a86cb01d2 0x1a0c437887d06ee 0x3c94331898f190a 0x75400a89aa80af) (w 0x28841e980e901ca 0x32c4748b29142e 0x263c08b8f2500ae 0x7c5258057990a))) (q (q (w 0x11a08fc0ab0696 0x184400b889f1db6 0x1ae43478a0b0bd2 0x223c64286c504ca) (w 0x7766138e63112a 0x3ac44d8e5b112d 0x292c729889d03ba 0x11a075c1210696)) (q (w 0x1ae46218acf002a 0x321436286c704ca 0x3ac59441dd984e 0x39c08f88690196) (w 0x31dc77282d7059e 0x7c4c783bf01ba 0x33846eb4037806e 0x292c00f40dd9496)))) (q (q (q (w 0x3ae65f840281cf 0x258c346896112ca 0x379c17e89531cb6 0x23cc49487b50196) (w 0x374073889d10fa 0x66c0d081a5077a 0x7c055898f006e 0x149478b8dd6806f)) (q (w 0xdc08b86911bb2 0xdc40b40dd803e 0x47e16b83be81cf 0x78601b80dd1021) (w 0x48407480ed04c9 0x263c63b8f231e4a 0x1ff4102c2e1059e 0x2fc4c7811f03c2))) (q (q (w 0xdc06e80e71bae 0x3764c783bf0696 0x1fe40f0c36b0ff5 0xdc00f8e51048b) (w 0x15c3fe425d81ba 0xefc1678ee503c2 0x37412e80e7131e 0xdc1a5801f0156)) (q (w 0x37473c8c0a81bb 0x1fe201bc01f006e 0xda06ec7f719aa 0x39a45c9403796be) (w 0x39414d81430e12 0x34e45808339066e 0x230447e8361060a 0x198c6428f25077e))))) (q (q (q (q (w 0x2ac4c788a312ca 0x39e00f8a4b006e 0x310c5c7867f00c5 0xf7c209885080c7) (w 0x21741078e4b1556 0x7541fe885f00c6 0x46c69b87311e12 0xf436386b30192)) (q (w 0x3b946b982170536 0x2c0419c8337077e 0x212433183051a72 0x1e2c4268853103e) (w 0x31dc1da884710b6 0x222a0a1c98f023e 0x7864c7811f040a 0x31840f0803d0f3d))) (q (q (w 0x31dc19480bf01ae 0x263c1df8c851dca 0x3a438841e198d6 0x222c1bb86630672) (w 0x976630803c840b 0x98e1058625109d 0x391412e4265906e 0xc4c1028d8b1b8e)) (q (w 0x9940f08c6b05f6 0xefc7728c85059e 0x39c63b811f0286 0xdc34180ab131e) (w 0x39e00f8a4b063a 0x27dc2f4840312c1 0x255c3da88f30d2a 0x216c72983390232)))) (q (q (q (w 0x25941b08663060a 0x6941de88bb113a 0x292c073819b0342 0xdc00f80ab131e) (w 0x50e60c888281cf 0x220a0f0c0371181 0x39c0f0c1e106be 0x22ec1af887c840b)) (q (w 0x22e46538b0084bb 0x21ea132c86b1116 0x9941af88691dbe 0x26843494265931e) (w 0x15c44542a18a5e 0xb3c772834704e2 0x21fa02bc98f077e 0x22040ea8a3100c6))) (q (q (w 0x3243638f09161a 0xc1469c8339066e 0x21a443e803d0cc6 0x15c1af887510de) (w 0x321416782650542 0x31dc14683bf1dca 0x2ac4c783b5040a 0xdc0738347003e)) (q (w 0x994150825c80af 0xed40738057034a 0x395402bc037003e 0x212466a882481cf) (w 0x29240eb8352840b 0x60407186a71886 0x11c4e386bb0d82 0x361c2f48d59002e))))))) (q (q (q (q (q (q (w 0x3bc429488390d2a 0x4840938c271cf6 0x20a44178e53131e 0x14fc69341818f0e) (w 0x155c3198b3f0b06 0x79441c813f0aa6 0x30c064832f15d2 0x398c3c3882f017e)) (q (w 0xf8c6248e4e84cb 0x3bc42628839002e 0x39ec329830d0616 0xb3c13281270302) (w 0x20a43c383bf1dca 0x8143548cd51ca6 0x39c63b811f1d2e 0xc3c18e8037131e))) (q (q (w 0x39e00f8a4b00ae 0x3a5a08fc53112ad 0x7c52580e7034a 0x39e0f0805780ae) (w 0x540c0c1ef1cb1 0x22f476d8dd303ba 0x2edc34a89f70bd2 0x22b43cb8c7704e2)) (q (w 0x2ca477281211166 0xb3c73180cb184e 0x21ac45d898f077e 0x3cd44fb4015868e) (w 0x75c64541e19de2 0x1a9c6218a490616 0x271c35d86c101c6 0x49c6ac8017008e)))) (q (q (q (w 0x19f44f040e38242 0x19f473742659282 0x60c0928353008e 0x75c3188265043a) (w 0x1bd42a985570616 0x349c2c08583097e 0x140407180c30192 0x1e3c13885e9145e)) (q (w 0x38e731886f10ea 0x361c0718ec50d29 0x21bc3c78c771ca6 0xd7c1df82cf1dca) (w 0x21f40f0887f131e 0x39c525801506be 0xdc02b8347003e 0xef40cc8ca0802b))) (q (q (w 0x14bc0a186930bd2 0x15c00a81a504ba 0x3bda00ac037003e 0x89c0ea881500c6) (w 0xcdc36380c9161a 0x198c1828d390672 0x3b943fe82cf007a 0x31dc06e87f7077e)) (q (w 0x1e0c40488171022 0x9c44c787ff1006 0x2ac73b8c0b16ce 0x3bd401b8015003e) (w 0x561da8037002a 0x7e0d28c771301 0x1d8201bc0151b4d 0xdc40e403d81ae))))) (q (q (q (q (w 0x3bc46d44037802a 0x1f241708b2280af 0x25d44c08907127e 0xdac4338e5300ae) (w 0x22241da8b2b103a 0x263c1df8015006e 0x2074525896b034a 0xed401b88891656)) (q (w 0x2c1448f4063802a 0x394c02b89750cea 0x36a46ae81d280af 0x257c57785130ec2) (w 0x394c525811700ae 0x18c45483151086 0x219c1af88c70196 0x2224595881d06d6))) (q (q (w 0x15e00a83b5006e 0x15a031ce650d25 0x25ac4c081a518ee 0xed4595898f1496) (w 0x5401b8889103a 0x2ae1008d4880af 0x2224065898f0a45 0x38e01b80151152)) (q (w 0x39c462780eb1301 0x66c0d081a5077a 0x263c45482fd01c6 0x32c483893f0f92) (w 0xdc44483b51656 0x15e00a8057130a 0x25ac73881c30275 0x2afa071c81d00b2)))) (q (q (q (w 0x25d43298023002e 0x241c0f2820d064a 0x602011c8430196 0xb3c6e981dd07d2) (w 0x25d44c08d591b82 0x8c4df85e90c22 0x1f244c783bf1652 0x20c0658907127e)) (q (w 0x1aac0718e6d05e2 0x210c40e87cb00ae 0xdac433835f118e 0xed401b88891656) (w 0x1aac07181a5002a 0x2cac3e5884300ae 0xdac433881d076a 0xdc444835f118e))) (q (q (w 0x4f47744023802a 0xc9447f8747069a 0x90c6e88c7705ba 0x39c4627898103f2) (w 0x32c483893f0f92 0x2224595802318b6 0x263c00a83b5006e 0x544c78023003e)) (q (w 0x3c141b58878802b 0x7e00a8857002a 0x2032011c36f1081 0x260a00fc01f002a) (w 0xebc34e40379e7e 0xdc1b6888480af 0x17dc4a340379306 0x21e41058d7881c7)))))) (q (q (q (q (q (w 0xc5475540e7802a 0xed452a80e681d7 0x544a78833003e 0x7c00a8dfc803f) (w 0x39e3b882b8803f 0xd020a1c17d1d65 0x198457f4181861e 0x436488810c8307)) (q (w 0x22aa0cdc18711d1 0x238442581a186d2 0xb4478341a59a6a 0x75e1be8d0683a7) (w 0x776016802b1499 0x236442581f5104d 0x9760168ac483c3 0x314066813f02d1))) (q (q (w 0x3ca2132c3e315a6 0x3d43f642a185aa 0x2f9a163c4cf099a 0x128c65284cd01e6) (w 0x1c9439686268597 0x112430b42e587d6 0xc363178aa48617 0x30521a6c9db1841)) (q (w 0x370a1a9c84b193a 0x3c0a1bbcd1b04d6 0x121431e43af8c3a 0xaec34d4403885a) (w 0x166c610441386ae 0x125e5a887468893 0x12de33b85f10d15 0x133616f82cd13c1)))) (q (q (q (w 0x235226dcbd10ef9 0x34e471945239a16 0x34ec397453f860a 0x6243f683fb0076) (w 0x2c0410d8223043e 0x128c26888710676 0x3a41c5454381da 0x7c412445e3942e)) (q (w 0x17c616f824c8bcf 0x206a30bce831095 0x1f1a317c7fb1782 0x19b63ce879106da) (w 0x4a609480af1269 0x3e2089c0af0225 0x19d619d8337030a 0xf2c1e181c70895))) (q (q (w 0x1a9c01c84148d53 0x2cc44f086c7090e 0x12cc08084dc890f 0xb3416f86ca8d57) (w 0x2fc585875c8d87 0x15d456046f181a6 0x13c2e382568deb 0x5bc0a6877c8e17)) (q (w 0x1e8c3448dd28e23 0x53407347278196 0x252451d871081cf 0x151c3ec8a790e5b) (w 0x150a3a1c8e11c0e 0x2354075888d05fa 0x45c04d879b1192 0x397432b877c81d7))))) (q (q (q (q (w 0x101c471879d01d6 0xdc442583671156 0x3ae3a188d311c2 0x5c402f8d5d001d) (w 0x30cc388877d029a 0x3ac4668ac70332 0x234c06583671156 0x3ae4708e070e86)) (q (w 0x1c443be831901cd 0x17b446e40e78f3a 0x131c6dd845b15be 0x2fc4ef8c271626) (w 0x42c28e8be301ce 0x233c46488d31292 0x238407588d70f36 0xaac079848681cf))) (q (q (w 0x15bc2b68dff0676 0x2d5c2d485410ca2 0x88c1fb86650306 0x136c43640eb8cc2) (w 0x2d7c44640e781ce 0x17dc2c0418391c6 0x136e1bb8170890f 0x2bf40408059144d)) (q (w 0xc5c4dc8a3c8caf 0x30844be466581fe 0xc3c07f893c8e23 0x1d1e06a8b868e87) (w 0xf2c1e283990905 0x1ede2e4866e8f57 0x2d0a3e4c31115d5 0x37123f1c3270cb2)))) (q (q (q (w 0xb5430047ed8622 0x20562ff8b8c8c03 0x210e33c85170d15 0xa4a42fc6c10ee9) (w 0x346c1bb826b02be 0xf14179844a9103 0x5741bb48978796 0x23f60558c289137)) (q (w 0x249a12dc04f04b5 0x8345da48ff8a3a 0x1acc47e89e0920f 0x14742fb8b1291fb) (w 0x245e28e85f71682 0x247e24982df0c7d 0x189a493c67915bd 0xbd422546ff8dfe))) (q (q (w 0x1f2a49ac6a9078a 0xbc01689af18ce 0x1e5403e807b00ea 0x1e543168d82927b) (w 0x1e5632d84e08c5b 0x1f1c31683670f21 0x272c3b04941927a 0x255e4fe875892a7)) (q (w 0x4bc4bdc1bd0ed5 0x2e5a4c7c0bf12fb 0x394c34889978a52 0x266c1b2878c9337) (w 0x250449e862d0f22 0x1f1a316c00d0ed6 0x31dc3e0493d8d22 0x74475c825c9283)))))))) (q (q (q (q (q (q (q (w 0x74618e807b00ea 0x7440988eb90ed5 0xc74006802b005a 0x7444bd813683a3) (w 0x746006802b005a 0xb0c1df837b04fd 0x27dc3dd86f104a2 0x1df41a2836b0eb2)) (q (w 0x5740de866d03ca 0x2fc06f8a2102ce 0x7443c8802f0056 0x5760cc862d001a) (w 0x370407d80ab186d 0x1e843d4802107c6 0x74624f842a82cf 0x1d620aec15d04b9))) (q (q (w 0x1bc40f887bb13ee 0x976316800d0f12 0xac016815d026d 0x3a40ce812082bb) (w 0x21c40768ada84ff 0x1f403d807513e2 0xb426f449f8c5a 0x17dc31a46f18062)) (q (w 0x3434e876092f7 0x343b5499b86f6 0x54506879c9343 0x4c35786d501a2) (w 0x152c3b089af024a 0x379c1838309060a 0x1e840108b01196e 0x3b403e807b00ea)))) (q (q (q (w 0x3442787b30c5a 0x1bc43d9849f1336 0x574785800d109e 0x19ec32186c681a3) (w 0x1e843d48021070e 0xdca1c3c0c90c5a 0x1ab435a85f50e26 0x193418383050d16)) (q (w 0x18b43d087a90042 0x1a443e38ba7093f 0x5429e80c30192 0x21c43b08aef0196) (w 0x2a6a2fac00d0c5a 0xa9c3e08505070e 0x8424f83390676 0x30c064862d0f52))) (q (q (w 0x265a1c3c0cb002a 0xe1c3e3849f8a62 0x1dac2a0853d0bea 0x213c57788710946) (w 0x3b40688663001a 0x27c40ae8f0b0c5a 0x34603a807d00f6 0x26920aec0c71481)) (q (w 0x346018802d01a2 0xe1e545801d0b01 0x34433584c909f5 0x190e0208aa28beb) (w 0x357c270865b1e61 0x1ecc018802d001a 0x340a4cbc5f50de3 0x1474270865b0942))))) (q (q (q (q (w 0xc401689970f8e 0x213c3bc85f50f66 0x34043e34997801a 0xc401686f109c2) (w 0x265c3c880cb0f66 0x3c2c006884f0ef2 0x144c49e45f58bea 0xca2378c4c31632)) (q (w 0x17c5cb49979a32 0x26960a88b969337 0x26ae0ba816f00be 0x4ba4d6c68d172d) (w 0x17d24dbc02b005a 0x776006876b03ba 0x7f412b85cd0f75 0x288428981e504ba))) (q (q (w 0x1e340ee80bf15de 0x1de42fa802f0056 0x132427b800d0ed6 0x77631680d10cd6) (w 0x27e212bcef11359 0x1124d6c02f0056 0x86c124824b010e 0x1e8401086bd0d5a)) (q (w 0x21c12549bf8c5a 0x30a43a049df8492 0xb2c35a853d0f82 0x1ea401082230436) (w 0x101c31686630f42 0x285c4ef82ac93cb 0x26fc389837513ca 0x2c2c0fc845d018a)))) (q (q (q (w 0x1eec71d89ad0f12 0x213c3d4802104ae 0x1a0c3bc85f5022e 0x101c006876b076a) (w 0x34433584c909ee 0x774138862d05fa 0x79448a8a2083bb 0x18b4015802d03ba)) (q (w 0x17d4006876b037a 0xb475c812e83bb 0x130a12bc1bd0056 0xb412e85131dae) (w 0x288400687790062 0x18b42fa8257017e 0x1f0413c8b64922b 0x9444d682c30f1a))) (q (q (w 0x2fc51081e5122a 0xbc015802d025e 0x95c0de800d109e 0x34427587a50c5a) (w 0x95c0ee87b30bea 0x776006876b0bea 0x5ca48ac9b70be9 0x14a40a886951d52)) (q (w 0xdf44d78e53172e 0x1e244a0817386f6 0x1df403e807b00ea 0x24540cc862d001a) (w 0x124c68f87b2935b 0x1e942ab855309d6 0x30a413280c5027e 0x1e843d480211442)))))) (q (q (q (q (q (w 0x38ec73185f501a2 0xbf40068779109e 0x1d40b949b78c5a 0x343be807d00f6) (w 0x87438441738c5a 0x31409f89b7011e 0x83451087bb019a 0xa6c161825103ca)) (q (w 0x5cc4748a17077e 0x26b411f8e410f22 0xac3d4802104e2 0x213c3be8779005e) (w 0x24540cc862d001a 0x3c4c3c841738bea 0x5cc3c6836b06c2 0x343be876b0bea))) (q (q (w 0x15fc256417383ba 0x1c2c3d987111416 0x1eec0b387a509d6 0x1f0424f89f704ba) (w 0x1e840108385076e 0x1de461380d1005e 0xdac3ac8a2103ca 0x3ae4316884f017e)) (q (w 0x1c26006877d0bea 0x250416182510f11 0x2456017802b077e 0x1c2c3d98a890e21) (w 0x38ec0b387a509d6 0x1f0424f89f70f76 0x34401787a10f52 0x69c17e8779184e)))) (q (q (q (w 0xdac3ac8915033e 0x18b42fa8a2103ca 0x59e006877d109e 0x7dc2898be31a49) (w 0x67c0b3878904ba 0x1c2450b8915034e 0x2fc75c8a2103ca 0x1ea40ee877d02e6)) (q (w 0x17d4427862d0f42 0x59e006876b0ef2 0x33da0b9c00d1835 0x1e4468c85f51d72) (w 0x1f1c3be836302e6 0x776006876b02ce 0x130c260801b17b9 0x8432983070612))) (q (q (w 0x64212ec62d0f42 0x127e69287891c82 0x18b43d087a9014e 0x1c263c8800d0ed6) (w 0x1c2458c84a7093d 0x1dac31687a10f52 0x127e3c887c7001a 0x6441f48bfb0f75)) (q (w 0x5a43dd4709898e 0x6442758bfb0f4a 0x17d40688a530f66 0x1df41b189af0a3a) (w 0x1ec03a807d0ef2 0x59c3e381730f22 0x7760ee800d109e 0x87424f801b0e11))))) (q (q (q (q (w 0x97419c833703ba 0x45c04781730f22 0xd8c4d7851d0bea 0x1f40b387c70ef2) (w 0x213c3be807b00ea 0x5ce3168663001a 0x13040eeced70f65 0x1474018802d14a6)) (q (w 0x127e006884f0ef2 0x6c51087090f21 0x1f1c28e862d003a 0x1c26006884f0ef2) (w 0xb458c8aef03b9 0x213c3bc851d0062 0x29841fd41dd801a 0x2944398876d0c46))) (q (q (w 0x267c56f874b179e 0x1e9427587b30a7a 0x114c25b8be10d0a 0x155c2a987890f76) (w 0xee412e8e4117f6 0x84336836d0322 0x45c06887a10f52 0xe141c1851d0ed6)) (q (w 0x1f41b189af0e12 0x77425e807b00ea 0x198c0b9849f109e 0x1f1c3be862d0bea) (w 0x5ce006877902ce 0x132427b8407137d 0x3344cf821b0cea 0x2b7c36d8dbb1442)))) (q (q (q (w 0x1e843d480210d62 0xbf408b80d10cd6 0x1474316866317c6 0x95c42781670f8e) (w 0x1de42fa876b02e6 0x17b43e040d1801a 0x1de428e86770d16 0x340b387c7109e)) (q (w 0x2fc4d2816e8323 0x6f4228845b1626 0xd9c4d783b50216 0x1de40b387c70a3a) (w 0x1d403e8257109e 0x17d4006876b00f6 0x266c0ba41dd82e6 0x3442808c27017e))) (q (q (w 0x42c0de819103ba 0x1d6471c8789076a 0x1de40b387c706e2 0x343b58257109e) (w 0x26aa068c1730bea 0x6f406884c7017e 0xd9c4d783b50216 0x1f442787790a3a)) (q (w 0xdc43ac807b00ea 0x5cc12b81670f8e 0x2ef400685f50ed6 0x5cc12b8367135e) (w 0x1d43b581670f8e 0x342fa807d00f6 0x128425185ac81a3 0x3420b3c031005a))))))) (q (q (q (q (q (q (w 0x5ce006876b168e 0x17dc3ac8c3f0f75 0x64600685e90bfe 0x1a7c388837b0b3d) (w 0x64431a861b1aa6 0x15742af84850846 0x1f04076800d0ec2 0x1094203862d0f4a)) (q (w 0x1f1c2ae855f09fa 0x3b426881731496 0x1dac0e282571e16 0x18b4331866b001a) (w 0x128c264831d01a2 0x646232847e82e7 0xb406881bf025d 0x1e043b58bc90056))) (q (q (w 0x340b9877d002a 0x5c40c8855e82e7 0x138c261815b0a26 0x283426f81671abe) (w 0x1d4018802d0ec2 0x7140b987b300f6 0x1e74006876b01a2 0x2ba44ca87ba8323)) (q (w 0x1e940b780610a26 0x1384271815b0cb6 0x283426f81671abe 0xc4016800d0ec2) (w 0x7143d9807b00ea 0x1e743b58191017e 0x1860b980d1001a 0x543c084e709bd)))) (q (q (q (w 0xb40b987b300c2 0x1ec4f880d10062 0x1f1a030c07500fa 0x344f783671496) (w 0x1dac030879101a2 0x1464795415b801a 0x1e74506815a82cf 0x292c336415b8f96)) (q (w 0x1840ad89a1076a 0x3764336406181a2 0x18433887c281a3 0x27bc1828b7e82b7) (w 0x34cc388862b088a 0xcc403e8031001a 0x1843e187cb047e 0x19bc3e141738c5a))) (q (q (w 0xa1c10a419180c2 0x7141978bc302ea 0x1e4405f876b0a5a 0xf8c12184a3098a) (w 0x343d9877909f2 0x56c2038117047e 0x1f1a0eec1730f76 0x213c3bc84750d1e)) (q (w 0x5cc3dd81dd021e 0x18b41988031001a 0x1843e187cb0f82 0x170c6c7410f822e) (w 0x1843e1807d0cde 0x43e3e5810f0f4a 0x1f0c03e89db1b1d 0x128c748417380c2))))) (q (q (q (q (w 0x7746ec87c683bb 0x34427877903bb 0xb40158a1d0f66 0x37a12ec0610f86) (w 0x9743d240df837a 0x1eec0ad84f509da 0x1f2c087878102e6 0x15a087c0610f86)) (q (w 0x18b4198807d00f6 0x1daa02bc00d0ec2 0x34400680571946 0x27c202bc781021e) (w 0x1ec03a8057002a 0x34087877d00fa 0x326c69e871080af 0x18b43d280610f86))) (q (q (w 0x18464d87c281a3 0x1e2403e87cb1b1e 0x363c3b0405780ae 0xac27a842a821f) (w 0x11a403087c30062 0x1e9212ec05708c6 0x1f2a0eec25d03ba 0x1ecc0ee87bb02e6)) (q (w 0x1e043bc815b09da 0x3442780610f86 0x350c69987bc82e7 0x18b41988031047e) (w 0x1e220eec0610f86 0xdc43c88d65102a 0x183c30987c70f1a 0x15c03087c3005e)))) (q (q (q (w 0x12340b98407022e 0x284a0b9c00d109e 0x1eec2f48e910c96 0x15c2368173127a) (w 0x5ce3e0800d109e 0x1f0c018802f15d9 0x5cc4f8402f80c2 0x5ce03a807d00f6)) (q (w 0x1e9421685c3021d 0xc4015800d02e6 0x11a403087c300fa 0x10aa087c05708c6) (w 0x1f0c018802b09de 0x15c231846900c2 0x11b42ad4173821e 0x976087805708c6))) (q (q (w 0x2fc3b581c502e9 0x7743dd83e3098a 0x1e9402b847108da 0x13943d984a302e6) (w 0x343bc80150f3a 0x1843e184f31e16 0x3443c44057821e 0x3c2c3bc87b300ae)) (q (w 0x3412e84f309ca 0x5cc08780610f86 0x43e4ed871080af 0x17420b9c59b0ba9) (w 0x15d4388425d8b36 0x10962cd85768847 0x1c42231c5ab0e21 0x16dc38844658b66)))))) (q (q (q (q (q (w 0x11fe2da871088e3 0x1c4224fc5b90e21 0x166c11d44bd8b76 0x8f62cd823c8477) (w 0x1c42268c5bf0e21 0x171c38844df8b86 0x15d62e2871089c3 0x1c422bbc5c10e21)) (q (w 0x8d4388459f8b7a 0x16ae3148710846b 0x1c421ffc3ff0e21 0x8cc38845ad8b62) (w 0x8de11b87108467 0x1c422d8caab0e21 0x164c38845b39392 0x16d65f287108b27))) (q (q (w 0x1c422dbcc310e21 0x24b438845b9984a 0x16f649787108b77 0x1c422dfc7a70e21) (w 0xafc38845c19936 0x170e51a8710857f 0x314a2e2ca5f0e21 0x354438845c78b36)) (q (w 0x175665687108ba3 0x1c422facd9f0e21 0x29cc38846239452 0x18ae5ba87108c53) (w 0x1c42202c4050e21 0x293c38845d38ba6 0x1a165c487108cdb 0x1c42384ca7b0e21)))) (q (q (q (w 0x1914388470b93aa 0x1e0651987108c8b 0x224a3c4ccb30e21 0x2b84388478d8b36) (w 0x10862cd84208f23 0x1c423cece4b0e21 0x368c38847a59462 0x1ece57987108f4f)) (q (w 0x1c423decd810e21 0x166c20f47c795f2 0x104e2cd8412883f 0x1c4237ac6f50e21) (w 0x166c15d47cb99ce 0x166e2cd87428577 0x1f0a017c02f0e21 0xbc3dd471180c2))) (q (q (w 0x13940688776805f 0x1f403d89f109de 0x56c27987dd00ea 0x2282068c711001a) (w 0x2f0c1e28311050e 0xcbc0e282150652 0x13143bd80bf0ed6 0x7743b283e30486)) (q (w 0x128c3be80d10eba 0x27c424087dd002a 0x139427784f30eee 0x1ec03a800d02b6) (w 0x1c42068c71100fa 0x132408b80d118ae 0xc401581d083bb 0x746068805700ea))))) (q (q (q (q (w 0x1d0e31682fb1acd 0x1d0c19480bf0de1 0x128c076866909be 0x213c3168c410ef6) (w 0x19bc388800d01a2 0x27c43ae87110eca 0x120403a807d00f6 0x1c443db800d03ba)) (q (w 0x77600681dd0902 0x13a638884e903a1 0x340688df9109d 0xfcc27484810022) (w 0x1ec4f880570eca 0x13a6006807500fa 0xc401687951a2d 0xc463687588063))) (q (q (w 0x43c31682230022 0x13a45f884810082 0x1d740ee87770e22 0x6645634031801a) (w 0xb0c12646f18796 0x3400a877d0de2 0xc43bd80cb0082 0x2fc408784810446)) (q (w 0x18b40ee877709d2 0x27c4006875d0e22 0xc603a807d00f6 0x27cc0e885c907e5) (w 0x15e388805709ea 0x1a3c2f48c0d0c71 0xc7412b876a83a3 0x263c56741dd801a)))) (q (q (q (w 0x1ddc015802d001a 0x1204388815b09da 0x1f403d89f100ae 0x4d20adc00d00ea) (w 0xb4006813701be 0xdec50b40df8056 0x18b4111812d078a 0xfce4ab882a84af)) (q (w 0x1dec06f825712f9 0xb40ad802f03ba 0xc43ee875d0056 0x8415a402f801a) (w 0x34442787a10f52 0xdac1f94021801a 0x34010876506da 0xefa010c00d0eba))) (q (q (w 0x4bc461819906fa 0xac01680d91946 0x343be80610c5a 0x1d7400882dd0ed6) (w 0x843bd800d0efa 0x1204017800d0efa 0x1f403d89f100ae 0x3401887dd00ea)) (q (w 0x1c442ba81908043 0xfdc698402b8042 0x1d9456e802a805b 0x1ec4f884810b96) (w 0x6442e7807500fa 0xae00680210e22 0x17a42fb868f1055 0x172c3b287c10056))))))))) (q (q (q (q (q (q (q (q (w 0x1c440c8800d0042 0x8616a8636801b 0x252a015c0150ef1 0xfe4643402f81c6) (w 0x108c2cf85948063 0x1860fa8ad880af 0x1d64608a0d11b9 0x112a03dc00d0101)) (q (w 0x3415c407d801a 0x346006849c8103 0x298a06fc00d1485 0x345cd40e3801a) (w 0x6460068b7682b7 0x111a0eec00d0e71 0x341c94257801a 0xae600688e4856b))) (q (q (w 0x28621c9c00d07b5 0x3422643db801a 0xf7600683dc87e7 0x2bf21ebc00d07ad) (w 0x344824447801a 0x113600688d08897 0x31d224ec00d183d 0x342dd44e9801a)) (q (w 0x16ee0068a448aeb 0x2ec22e5c00d1a35 0x343dc45cf801a 0x1bc60068b808c5b) (w 0x3672388c00d16e1 0x340c54739801a 0x1d0e0068d908317 0x2442241c00d0905)))) (q (q (q (w 0x3458f4795801a 0x44600681108f43 0x25da354c00d0d51 0x341bb47a9801a) (w 0x436006810c86ef 0x195a26dc00d09b5 0x344404657801a 0x1eee00688968f73)) (q (w 0x24d23e0c00d1135 0x343d547c3801a 0x1d603a8980801b 0x1eae12582750499) (w 0x1eec35481b5088d 0x224e0658a209103 0x386414e80871c49 0xcec5d78185154a))) (q (q (w 0x21e11182fd0136 0x15e439d89330f7e 0x25c4066883d063a 0x288418e85790e76) (w 0x224c18e85790e76 0x1cee18e85790e76 0xac40c6809d00f5 0x334693418d878a)) (q (w 0x121440a42b181f6 0x224e4fe885a8f7f 0x225e3488513098d 0x229244dc5c7021d) (w 0xeac51e87a900ee 0x9d431b43ab8cca 0xb542f348a184f2 0x2aec46d89628bcf))))) (q (q (q (q (w 0x288405f881114f2 0x22961da89cb113a 0x5bc5aa814b02b5 0x29e455d89630a52) (w 0xc9442d80bf1022 0x229445d82ff06ca 0x25a44b587e9076a 0x7c4449896082b7)) (q (w 0x25a40ad889383f2 0x22965f7881082b7 0x229424189e312d5 0x56e3f4815b106e) (w 0x195a378c6f11021 0x216c4088a2103ca 0xe5445d80cb06ca 0x25ac34e839f073a))) (q (q (w 0x56c4a286f1113a 0x1bc603e83588caf 0x22ec408838f1b79 0x183c42d896306ca) (w 0x17a471689610c22 0x20dc4498968914b 0xbec45248938cae 0x25a4449832500c6)) (q (w 0x20dc0ad89450196 0x224c51046578cae 0x22740ad89450196 0x1854767415b8cae) (w 0x47c408465792d2 0x195c42d411f8d26 0x47c46b836b1022 0x62a08fc96902b6)))) (q (q (q (w 0xe3c55083c505da 0xc4c427415b9ade 0x62e08f887d0652 0x62a32bc31301b5) (w 0x47e08f887d19c6 0x62e1678383077d 0x1aaa449c4230cb9 0x9c463946ab87fe)) (q (w 0x229611f801e913b 0xf0c34d827b150d 0x1fb654e83950fda 0x111c13e814909b5) (w 0xdc442d48d1856a 0xabc13648db823e 0xe5453c8dc50782 0x22ec40888d70622))) (q (q (w 0x47c341836914d2 0x25ac46d887d10b6 0x23960e380de91b7 0x20444b583951a11) (w 0x235c1b489059176 0x216c46d87e9002a 0x125c24a485b823e 0x251224bc45307d6)) (q (w 0xec359485b90b6 0x47a387c70f049a 0x544a248db86da 0x245618b8e269223) (w 0x3932496c0ff0ec5 0x47c48887e90d06 0x244446d887c9223 0xc541d2841291b7)))))) (q (q (q (q (q (w 0x1dc4040816e8827 0x98e131885a8103 0x98c3b8c36710f9 0x5344274263823e) (w 0x22ec1e5885b06ee 0x236c46b82ef04c6 0xe541e1426390b6 0x98e131881090fb)) (q (w 0x236e17882e900f5 0x1dc608f8de30ee1 0x172c22383910785 0xad21c8c7bb0362) (w 0x1dc4482427b84f6 0x1a2c3568926856b 0x17dc637833d096e 0x47c7118dec920b))) (q (q (w 0x1dc445d881113d2 0x235c00a87e910b6 0x213a488c945056a 0x16041f38905014a) (w 0x23cc3da868b0c92 0x251413188371252 0x258408f89650bee 0x38c684411f9222)) (q (w 0x144c40889e916aa 0x22ec4b5885b023e 0x235c00a87e90ee2 0x11c208fc945056a) (w 0x17dc57a426387ea 0x24ec5258808856b 0x112449f477186e2 0x105602084148f6b)))) (q (q (q (w 0x34c23f4c47908ee 0x134a404c47908ee 0x14742a844d381da 0x20244954811823e) (w 0x11dc27988109013 0x13bc08f481188f6 0x41c474889489df 0x1a741bd8bcd01c2)) (q (w 0x281c2a84837927e 0x11f423b89330c6a 0x147466b484f88f6 0x47c427893b10b7) (w 0x1f844908f1f106e 0x11e423b809b082a 0x17dc34b893a906f 0x154431a85130bd2))) (q (q (w 0x11ec23e84771266 0x17a464689328d2f 0x1a5c49585770b86 0x1a5e41b882f0f6a) (w 0x11dc34b83df0821 0x164c495469788f2 0x11dc20883df07c6 0x83437a489588f2)) (q (w 0x214c44a89209177 0x323464085e905ae 0x24cc41b882f0f6a 0xd9c50688b2912b) (w 0x214a459c93b127e 0x20dc41789070ee2 0x108c1ef8697023e 0x11e420883e31256))))) (q (q (q (q (w 0x22cc3da892108ee 0x11c234bc895119e 0x3c391477187fe 0x16e630785b88e47) (w 0x47a0e2c1c5023d 0x13cc08f44e589ca 0x14be297811e89e7 0x47a0e1c1c3023d)) (q (w 0x14ac08f41bf837e 0x14b6296811e8a57 0x47a24dc49b023d 0x13c408f44998932) (w 0x138e271811e89e3 0x47a273c4e7023d 0x156408f41cb8396 0x1496292811e8ab3))) (q (q (w 0x47a293c527023d 0x6cc08f41b98372 0x7360e6811e8367 0x47a0e4c1c9023d) (w 0x156c08f45638ac6 0x15762ae811e8ab7 0x47a2afc55f023d 0x151c29b411f8ac2)) (q (w 0x13e62a384f88a6f 0x14d2299c5470a65 0x151c0e745358a8e 0x13ee2a384fa839f) (w 0x13da27fc54709fd 0xd2c31744f78a8e 0x43603c810c8a8f 0x33122b0c4eb0d55)))) (q (q (q (w 0x9c115462f847e 0x1aae1da8e368457 0xb1a132c69704c9 0x199c78442c78cd2) (w 0xb2e33482ca906f 0x225627881cb0ac5 0x1a4429585250e45 0x137c337484f909e)) (q (w 0x11ec23c8f209167 0x233e279867088f7 0x156a46bc2c11e75 0x25ea04fc55d013e) (w 0x24ec499847d08ee 0x19c22adc92b109e 0x24ec3f487e11022 0x20223f0c921109e))) (q (q (w 0x156a3f4c921161e 0x242a404c66f0b92 0x1fa441788090fc2 0xcaa3f0c8091216) (w 0x11ec49b47e9841e 0x1c8a23dc9210fc2 0x13642c784b107de 0x216c31a84e30bd2)) (q (w 0x24ec23e84771266 0xffc49084d1109e 0x10d421d847b0f62 0x10f4034807100de) (w 0x15dc1078b4280d3 0x242c34b88750846 0x17a42f2406f80d2 0x205464683df10a6))))))) (q (q (q (q (q (q (w 0x24ec23c84770822 0x24cc34b8875109e 0x1a4485806f105e 0x138c26c40698846) (w 0x1ed4034855a80df 0xbb479d869e80d3 0x83c4fa40718786 0x1f4400a884a87df)) (q (w 0x35c00a87dc886b 0x10f6602843b81b2 0x15223bc0ed0675 0x16403e44799226) (w 0x10ae24d842a88f7 0x100223ec03f1379 0x156e3d3823515c6 0x271a2c7c1cb0ab9))) (q (q (w 0x1a458645e580d2 0x1c8e0348a588d2f 0x81a3d8c0691635 0x1a4359420780d2) (w 0x1ed60348ade8d67 0x1b123f0c0691725 0x1a403946c580d2 0x1b1e03486c680e7)) (q (w 0x1b3a365c0690d95 0x1a43a046cf80d2 0x1d2e034874a8e83 0x1a92358c0690d61) (w 0x1a422146a580d2 0x20260348c428887 0x15ca408c06913c1 0x1a4588457380d2)))) (q (q (q (w 0xab603482ac905f 0x2f12427c0691491 0x1a454d485380d2 0x21d60348d2490b7) (w 0xb8a479c06917f1 0x1a465f42e380d2 0x1b9e03486e6920b 0x2ae2485c06917fd)) (q (w 0x1a4693491180d2 0x24860348e2a9227 0x20da493c0691db1 0x1a44cf483780d2) (w 0x4fe034813e9253 0x133229fc0690a7d 0x1a461b44cd80d2 0x1b0e03486c29257))) (q (q (w 0x3aa37dc0690df5 0x1a447e40eb80d2 0x23fe03488fe91fb 0xac2043c069010d) (w 0x1a438742b180d2 0x1c3e042882e80d3 0x21a2497c61b08c9 0x239c02349339b8e)) (q (w 0x24d65a887b491cf 0x1ccc3ab493787d6 0x24ee187865c8e67 0x1a42040c1510101) (w 0x1a3c4a7493d9d36 0x25060268254927f 0x7cc16282d30d2d 0x1043218e09170a))))) (q (q (q (q (w 0x181454549458446 0x25861b188b692af 0x3c1443c8ddd14a9 0x38c34e4963876a) (w 0x253c6ec88ca92cb 0x6e40e6807a92d3 0xb74017863692d7 0xa0c15c402f9296)) (q (w 0x8440178969127e 0x275c41986990c36 0xc4419387ed11a6 0xae64b1880c805f) (w 0x25424b1c5250d21 0xffc5c1402f805e 0x25de79d869892d3 0x111a017c02f12c1))) (q (q (w 0x234c2dd87430362 0xbe4068951005e 0x7340dc85d100f5 0xbc6fe894e8ba3) (w 0xe740ee8a26805f 0x335431641dd8b76 0x2c7422383c28c5b 0x33c419449618736)) (q (w 0x111c06f83c292f7 0x36a4bec1b9039a 0x25ec0d683131c6a 0x119c29c40db864e) (w 0x14e610885b6835b 0x215c1b48c73129d 0x2740e7497b805e 0x253c0178c72931f)))) (q (q (q (w 0x5c2078496932b 0x93c2c3863f188a 0x103e2fd81f505aa 0xf0c1e281b90905) (w 0x120c0e683ca892f 0xb924cdc39f01be 0x161c246848b002e 0x18dc127813d04c2)) (q (w 0x7d42fd840f0c7e 0x253a172c92305aa 0x215c406836f1332 0x22da4ccc311005e) (w 0x215a4bdc99912f6 0x22da4ccc02f06d2 0x234c4ccc9990fda 0x25ee4ca895112f6))) (q (q (w 0x265610b83f50979 0x2a92480c30f1201 0x12f24cfc1f505a2 0xcac3bc49a18aca) (w 0x1f41ab49a5841e 0x26b6289855e9357 0x167c587859b0ef1 0x30022cdc97b0cde)) (q (w 0x166c3f280411b62 0x252c587883305aa 0x1724487802f10ae 0x166e4a6897b0cde) (w 0x26be4a68b0f12f5 0x1ede4a687b712f5 0xb543db8e09121d 0x43c111802f10ae)))))) (q (q (q (q (q (w 0x20cc4a5897b129a 0x166e2cd8899135e 0x166e2cd8e350fc9 0x18dc0f285e90b6d) (w 0x171410b861b0492 0x19ac27f84d10b62 0x366c3bc47b78846 0x12c3a38778935f)) (q (w 0x13ec27b8575038e 0x71e335830f135e 0x19ac27b84d10b7d 0x234c0e3823f0846) (w 0x71e2cd897b0572 0x18fc40a85e9127d 0x1edc275890f091a 0xbc42b82d5038e))) (q (q (w 0x71e2cd894b12f6 0x11a44658cf104bd 0x1bd421185770b2a 0x25ec0e38833041e) (w 0x97c4d284fa84bf 0x19ac4bd81c71066 0x38d427d41c78b36 0x38d427f425f8cd6)) (q (w 0x19ac0e3825f07fe 0x83c06d41c78b36 0xdbc469425f92f6 0x127c58a843089f7) (w 0x106c64b824e8aeb 0x163406d459b8066 0x186c2ba859b0866 0x134431f8637090a)))) (q (q (q (w 0x243a06dc4230bd2 0x1a3c2f480db16ca 0x215c16a81c712f6 0x252c12f8833005e) (w 0x22dc506895081b7 0x215c06d894f06d2 0x36c4a784fb005e 0x253a06dc02f10ae)) (q (w 0x13ec06d893d1332 0x24f44a7802f10ae 0x70c03d40db81b6 0x171c06d8950838f) (w 0xdbc4a740db92a2 0x234c01788571bfa 0x3fc3c8402f81b6 0x117c21740db8ba6))) (q (q (w 0x42403d425f8862 0x42607f80d31372 0x2072217c5f71ab1 0xecc0e744319b4e) (w 0x117e73886908867 0x13ee31e82770c69 0x11fa2bac03b0be1 0x27fa2c6c59f0846)) (q (w 0x166e28e80cb0bee 0x9ee13d87b9078d 0x2fc01e8a211111 0xe3c02c88a902da) (w 0xddc0f2827b00fa 0x1f478e427b9b5a 0x382a0a7c27b029e 0x254473989870a26))))) (q (q (q (q (w 0x5b213dc14f0bd2 0x142c13d87a108f6 0xddc0a7846d1b52 0x36b41bb414f9b5a) (w 0x4ea13dc14f1b5e 0x112c378413b80be 0x36a40a884db00b2 0x53c13d87c10276)) (q (w 0x53e1f389288277 0x1a2c324858116c6 0xc213dc4b718de 0x3a435986970e62) (w 0x189c31c403181da 0x7dc0638a2086ef 0x231c09d881c818f 0x4ee34183671d16))) (q (q (w 0x230a236c2351b41 0x37c1ca82f31afa 0x48a23dc3cb078a 0x16ea26dc1210e1e) (w 0xb6c43b45d392fa 0x23604685508be3 0x3c4c3e68eef0fad 0x1bc621185908c73)) (q (w 0xb1a046c08d0aa5 0x23425184c10e6e 0xbb617687948e1f 0x3c8452984090aa1) (w 0x39e07388008813 0x154a39bc0ed1949 0x133a3d0c08d0dce 0x2302267c4ab01e6)))) (q (q (q (w 0x1ede40b886111a2 0xf8c56c8a0714a5 0x58e27881628f83 0x1fca43bca030ed5) (w 0x32a2454c7d306ce 0x2cca463c52b0a4a 0x1dc4315821701c2 0xea40dd8930927b)) (q (w 0x34c15980e3074e 0x24c646b869c8567 0x1fbc4c082b30021 0x205c430894b002a) (w 0x47a49fc35f1182 0x25ee0e4811f8936 0x64407182c1162d 0x27c2ae86990d3a))) (q (q (w 0x6461b5893e813f 0x1ea04fc4e7013d 0x35520e4c1c91456 0x1e5400642c18732) (w 0x24544a9400d8462 0xba4511400d801a 0x12cc118810885d3 0x2162084c317155a)) (q (w 0xd8443d880f1c82 0x24b43bb493f86be 0x3446a893f1172 0x26e403d495392be) (w 0x9141d08a5d1d72 0x9c41b58f13068e 0x246c0974245820e 0x1ec0248763021a)))))))) (q (q (q (q (q (q (w 0x41c56183a30742 0x190408489ee821b 0x812086c10d10d6 0x91408684310ec6) (w 0x372086c107047e 0x1dea06ec23f0c5e 0xd8406e8a2d0212 0x1df206ec10d06be)) (q (w 0x341a586470212 0x1d8c471410981ba 0x3443681091156 0x37471080dd020e) (w 0x34b42a940dd801a 0x43618787bc8213 0x1dea06ec0dd12a5 0x8c44bb4205922a))) (q (q (w 0x8161028889046a 0x284205cc0b91019 0x3c46524231861e 0x183c00740f18a82) (w 0x1243cc8818848b 0x201418b80ff147a 0x230a18bc83f130a 0x120c5ac43a186ca)) (q (w 0x237a1ccc3991376 0xc5c3f88c2d003e 0xc5e27787c6803f 0x218a1d1c5c110c5) (w 0x214427a860f8ce2 0x2184432885708ea 0x218a317c8630fa2 0x112443346418cde)))) (q (q (q (w 0x18bc42e86410b3e 0x233c431462f90c6 0x1a42317c7d10c5e 0x242c47946478a5e) (w 0x1a446ec8e988f33 0x215a317c62f0f7b 0x18bc08b891b886a 0x101c6a1878892a7)) (q (w 0x2fb23c4c23f0992 0x1fe40e283cb0586 0x211425184c5017e 0x2616364884492bf) (w 0x1044afc24312bd 0x139442c89530c5e 0x13bc428885716ba 0x17024ccc85d10c6))) (q (q (w 0x215c277885115ba 0x17dc4cc881f10c6 0x2c3c4ccc86110ba 0x1ca442349a590c6) (w 0x43c4d2881f1a86 0x13bc42c88511332 0x218c4a9862f09ca 0x2152394c8630ce2)) (q (w 0x2156394886512c6 0x214442a8add10b9 0x218c307885709de 0x1ca4432868f0bd2) (w 0x21745ae895e8e53 0x18bc18b88510082 0x254c39483a3103e 0x183c42b84e510b2))))) (q (q (q (q (w 0x218c394810f10c6 0x43c2e388668747 0x183e4a98c7310c6 0x1ca6317801510ad) (w 0x2c2458985ed1241 0x32c426878b07c2 0xe8c42288570a3a 0x131c317860f10ca)) (q (w 0x211442b80cb0a3a 0x18bc1d1860f10ca 0x216605f86cc90ab 0x1fe2364c6c910a9) (w 0x207c43385cf0e86 0x173e394884b0d92 0xe8c317859b1309 0xe8e42b860f10ca))) (q (q (w 0xe8c42e85c90c81 0x21842e7885110c6 0x166e06088748747 0x173e4228e3f0869) (w 0x1e32307c4f112f5 0x173c42b462f874a 0x19062fb88608b9f 0x173e4258a470b9d)) (q (w 0x219c2e7892d0eb1 0x105a2e7c9cb1236 0xe62364c45b08ae 0x219a1ccc23509c2) (w 0x6341e145cf8b9e 0x1ca62fe8860831b 0x2b223c6c3ef0de9 0x2114510868903ca)))) (q (q (q (w 0x21742f485770f1a 0x2cca428c5cf108e 0x263410382270bc6 0x130c263864f003a) (w 0x28841b386891b9e 0x110c39080150f16 0x17dc428884d0e52 0x21842e78847103e)) (q (w 0x1fe431287588bc7 0x17dc2f1884507de 0x2faa2f1c81f10c2 0x136c66880e50666) (w 0x2044282803b0aea 0x19ec69c8d41099a 0x1c1400a878b060a 0x213435886e30886))) (q (q (w 0xe8c2e788470cc6 0x45c50684348667 0x219c39483331092 0x22bc0b388610bc6) (w 0x24618480908667 0x1fe2221c663139d 0x81a1f7c3ef1c1e 0x2f8c00e8675044e)) (q (w 0x28843448aef098e 0x1b641f7884505fa 0x8fc42881670f6a 0x211c331884d0f16) (w 0x17dc19987d10b9e 0x21842fe85ed0746 0x1a245f18dba840f 0x38fc42243ef9442)))))) (q (q (q (q (q (w 0x207c0b387b507de 0x21842f685fd040e 0x21343c583330fa2 0xcea103c5cf108e) (w 0x904363867501ea 0x2d6a199c6d705be 0xd9c424875901a6 0x6fc2898e3f108a)) (q (w 0x81c589851d0ff2 0x131e506886687df 0x11e22e7c08b18b9 0xfbc21a81c5098e) (w 0x81c589851d0ff2 0x19ca1d1c3a3103e 0x10d442581a51dc6 0x1fe21f7c3a30d06))) (q (q (w 0x219c24b80df18a2 0x81c50483a307de 0xe8e1848e16840f 0x4e00980190495) (w 0x81c25f864115e9 0xfbc6ed886087df 0x19dc33c87b487df 0x2fc5ec83ee886b)) (q (w 0x216410343ef840e 0x1952103c3ef10ba 0x283442543ef8d0e 0x21141b3884906da) (w 0x189a103c867040e 0x11e62c085710ace 0x162c2c4892f0c69 0x38447444c78bd2)))) (q (q (q (w 0x29c07c4589825e 0x153c2a6870f0986 0xd7c067458b9a22 0x1304261801b014e) (w 0x1acc36986d91a22 0x23e00a808f043a 0xfac00d8017024d 0x178e617824c87d7)) (q (w 0x9a2320c1a71e6d 0x1acc38086a70156 0x2ccc50b81850d8e 0xe1419c426985fa) (w 0x37fa371c21d0da7 0x1c064c682290706 0x1a9c6fb8ea71441 0x38c35b470597c6))) (q (q (w 0x1c3e04182e10926 0xb1a390c61b19dd 0xc1c16542c79a3e 0x18fc154854d066e) (w 0x62c1c182cf0c6e 0x198c1f383e9058e 0xefa394c4a3150a 0x300a3acc19f070a)) (q (w 0x1784257478b8706 0x1f464bd80e2895f 0x9a23fcc96b0ab9 0x343c1d1801305be) (w 0x1aa417687c2903f 0xffc54f84d885db 0x163e278858e8d53 0x215a422c53d0595))))) (q (q (q (q (w 0x81e3de8865040e 0x1ef648280cb1b81 0xf1a423c1fd0b0d 0x36e441048498e42) (w 0xb6616c8a829097 0x24a20e3c1b3038d 0x213626084a7094a 0x1b1a428c5150981)) (q (w 0x155242ac19f034e 0x123e6cc848f0a06 0xf2a281c9cb0ea1 0x81c1778b3d11ca) (w 0x1d4643b87fb06ca 0x200c3c187bd1019 0x1a9c35d8c4690af 0x215c594812101ca))) (q (q (w 0x1e0c401890502ba 0x215e5f981ef0196 0x85c41b84e11281 0xdec06f83370106) (w 0x1ef40cc8807078e 0x20345f981e510ae 0xd940ae820705de 0xc1433188030f06)) (q (w 0x1ff440e87510f9a 0x120a3a8c23f1ae2 0x20de1e283cb073e 0x120c18585350371) (w 0x2804185485785de 0x73404c82170a6a 0xf0c1bd80df066e 0x1a3c6ec883710ae)))) (q (q (q (w 0x20743a887fb0d22 0x35c43fe83050cc6 0x174c40e47519026 0xda4103880d1426) (w 0x1d4440d867b0bee 0x171c40e45d39026 0x174c40c87518b82 0x215e53688068ba7)) (q (w 0x296a028c42900a1 0x10a641b8795073a 0x2894095804d01bd 0x37e41b8e1d167a) (w 0xc4c095c3d70b29 0x21661078aeb0cb2 0x37e42c80df18e5 0x14746e7884304f5))) (q (w 0x216639886b284f7 0xd5a3e8c7d10d39 0x1a64444485d874e 0x18da430c8891262) (w 0x21843e3447988f2 0x12142b1486190e6 0x10c7 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(5,14942159955973048942596),(6,106115154387097),(7,14631403667),(8,1196144),(9,22542538678277),(10,5704785945),(15,136351723749416),(16,508967238280519721),(17,1134999469436543016),(21,9798426649),(22,3800484190580992770121),(23,1482836),(24,1315884175012868929282946525189309990944423940),(27,138555109081153),(30,139650124718229),(33,9740061028098951421956),(34,9740205143287027277828),(35,9740205152083120300036),(40,1049458020390666377),(41,109962438246537),(42,8117405149934025383977),(43,1121522214451314790),(48,3984951630217771065385),(49,9335115397541893799956),(52,89843684283268340711779820202187607392262),(55,968389382096076896),(56,1148524020603625575),(57,1823983139865886726),(58,7516717114),(61,11678236816),(62,106115691405456),(63,102816283893919),(64,8117553783566880710804),(67,17115859147380751025003334500870045700),(70,53332622934033),(71,1967621538213512563889532595003398),(72,4501537032622934777875),(77,974901),(79,9408830387720278974560),(85,119989614136321549866778630),(91,963870387829194903),(92,10268876884),(93,14363025563),(99,247727119315181573),(104,131403519107230),(109,1031424931324436582),(110,100616656592982),(111,9408979015853898375337),(113,140200551866512),(115,1135012667334328361),(117,2454426607009606097556889946890246),(120,4464548962836026744851),(123,14124386227962115924295612256487645190),(124,10256777031044749778962),(125,46733808017427),(126,5903674260050381267080),(129,57430876338236701049978920),(132,46246947290089196949848156),(133,8154023897059201384501),(134,824258248953741414),(135,16711983206),(136,66497819985342022083092628),(137,963870386017198229),(138,963870386419851410),(143,972888031169224800),(148,100066363891861),(149,1044961022799282322),(157,139650929762357),(158,61026049794084),(159,2048763558447101491265794411118596),(161,34636696854536),(167,17614319690375003425671461013129576452),(171,13356163251),(173,106115422937257),(174,454892702778204165),(176,435807185773673309542933856309),(177,7416352313939464454240),(179,68725584338964),(180,454914145604149284),(181,17114316911),(185,1117020814115668071),(188,4501537032622934810643),(192,104465887043750),(193,105565666148406),(197,508942495712141344),(198,106115624132759),(200,7516725301),(205,427876053152079903),(208,864793391425650733),(210,138551351525548),(214,1135028616763580572),(217,88521357631584),(219,1116992225336828024),(220,106113677910112),(223,88521223381088),(225,88521223315552),(226,106113677893728),(227,95668317429856),(228,95668317397088),(229,106113677860960),(230,106113677795424),(231,5940563246247708852321),(232,1148557000784347184),(233,92363339210797),(235,463906499706937385),(236,88255274428408691668852740),(238,77076142303934856794767500),(240,8412580083309285474341),(258,824257699197952052),(259,1409068),(265,138550948823105),(270,53332488216599),(277,163424407381515613989675089924),(278,10847144907794660253730),(279,10847144912193109418018),(280,7969817698090406297748),(281,96218610196582),(282,100616656707686),(283,100617059360870),(284,100067035119783),(285,95668787273831),(286,100067035111527),(289,3726625148993387438105),(290,1139541013222342803),(299,1679506),(301,8560194570494699405465),(302,1117020815994978407),(303,8560262140434176327816),(304,58830650449961),(305,1044959369504800839),(306,30528955996465790372315142),(307,124259512262803),(308,9683574624793940515329018314204126530293041512452),(317,2535568626033900441594725897805830),(319,436879402505281556),(326,837768498012233768),(330,121509256011858),(336,508962286250303526),(338,36876332954686169194815514),(342,14610105065593773359110),(344,2048768509300564448245748093591558),(345,9408681745840482754707),(346,563012082607030308),(348,688193),(349,16040419431),(351,8449577170191993077862),(352,869295344537821337),(355,1182078346846480990967247469579196805022875654),(356,508967237810774061),(357,164713615153442403996075804781166853144580),(364,508966138030694417),(369,158471136067117589551607054342),(370,4169419070403902808105),(371,81919321194564),(372,6752296556031584272520),(374,106115422822553),(389,130307430506668),(390,34156250072246625629446180),(395,136902687375456),(397,1139530564975902900),(405,99516809420947),(409,4371106690965649915494708008006807880927952902),(410,34088551759894),(414,4612194980716322562053),(415,9334975827192111595665),(418,102266662174785),(419,102266662387777),(422,17114800357),(423,2028404384168011847711556643110916),(425,475420963065122413234861973529),(443,906206264896276632062570922030),(451,486445391383642117),(454,1121495270107447348),(456,106115422855325),(457,1728658),(460,7416460417374965014630),(464,102262634881069),(465,531454995149791251),(469,5172475017940714187043991700316308),(471,531486885618180166),(472,118479084213250051027828758),(473,1144019321196298385),(486,1196099),(489,10201096245),(491,1613970),(492,1630354),(493,1044953874295832712),(494,1859730),(501,97926090784102505085403161),(502,11953940561512800755716),(503,4612217497065729179698),(504,13691846853),(505,1794194),(508,179226167279687),(509,179227241021511),(510,179227241136199),(511,118210990497894),(512,14362935495),(513,574464934056645516159544574000),(514,8781668110260619231334),(516,36573585135081780534747209),(519,4169419077002918731817),(521,140200283398247),(522,360328107062009881),(527,1049456924771401831),(528,128106460422247),(529,15369789542),(530,15302680679),(532,140200685936793),(533,65289410742128094764662880),(535,4612194980716322783252),(536,2080949),(537,5152204988644297255037112088199265),(538,1783494180170465346),(541,815237854216757313),(542,864790644794761301),(543,1139472834641862704),(545,4464607518428148195369),(546,140203706032315),(547,106114751766686),(548,2089063),(549,14698373299),(550,14698373275),(551,1196039),(554,53332622811168),(556,1135012669414613016),(558,454911396825112612),(559,17047724128),(560,16980254925),(561,131407277744230),(562,1071984269831225446),(565,13423386765),(566,869297544702009446),(568,1044959371652808806),(569,531458844850053142),(570,4612194980717128228937),(571,4353823444802960932889),(572,110620881945343517501292590),(573,9408708771286738772088),(574,252565762612883706233334513673),(575,1071984269830963302),(576,13422968904),(577,106114751733918),(579,563012082607079492),(583,3579078218002280480785),(586,12396644407632368042000),(587,106115624149088),(588,114912723607648),(589,114912455172192),(590,106115154419872),(591,1071984267951915110),(596,35666890761363059643064389),(598,2292179711394543328832672076382214),(599,531485786106380338),(603,68726658211932),(606,1071980969417031782),(611,71637304312773573274812496),(614,2292174755704602402217194485432326),(615,531476438915145747),(616,128108474212454),(617,4353854987593880887321),(621,237703832053142423362898919430),(623,136904835670118),(624,128106594902118),(625,119311441666144),(626,136903762042976),(627,119311441272928),(628,1458322),(631,136903761928288),(632,119310501748832),(633,136903761535072),(635,1117012018962432097),(636,977398780306587745),(637,62129789599789),(639,1117012018022514785),(641,12953510057),(642,4612194978517299175441),(647,4353854987594686259231),(648,102262970974261),(657,529896369865607174181993488409),(658,139103053766752),(659,121510732996704),(661,139103053652064),(662,121509793472608),(663,139103053258848),(665,1135028616763637857),(666,995415378107793505),(667,138553297436769),(668,8707894637618642919526),(669,75319298277412),(671,19607451722954899014019324377672318980),(673,19607877717934596599143690807701348358),(674,1576312102422495262),(675,138550545973307),(684,121510598811744),(685,8449509606301105283174),(686,120960775880800),(687,120960239009888),(688,968384431072108646),(689,990910679237263456),(696,59380809375812),(697,2393487760056462351299445629517828),(698,508929300431577105),(699,128108473950310),(708,48362678154879237913763893),(709,3099964212822567850091740599978367754380181527),(710,1121527164468248678),(711,990902431893364832),(713,8707894634869326946406),(717,10967246628987793886212243917952385028),(718,247724370804678691),(719,136904835899494),(722,6174711875),(725,140203772993638),(726,131404995551334),(727,1135006073418686504),(728,1031442525658071142),(729,559599072347929463170869526576),(730,70126146655397089462788144),(731,1062975419631042662),(732,1139536613565079654),(733,140200685969568),(734,71938502750000860926165094),(735,8560307172580884021350),(736,16711491686),(737,1062977070777794662),(738,8781695138458540515430),(739,17114341479),(741,106114550341789),(743,62129654997009),(744,1148524018656919648),(745,8412584585258840498235),(746,1031417234541658214),(751,136351589761144),(753,79791760641907464358526992),(754,21762362033678585266511876),(755,508935897971236902),(760,3800322043399268081672),(762,1031433177661751398),(768,508931499656159237),(769,563017030409297997),(772,1117018610058854465),(773,100617461989524),(775,110511187435616),(779,9335119974268372779052),(785,7933045818130055766118),(786,99516809453715),(787,1648378493627318318),(788,968389382095683686),(789,972895730502123622),(790,9408960980014106779817),(791,9408681751338779066471),(796,12147179544),(800,508960090381361169),(801,3800358072196287201305),(802,968384433085423718),(803,16979828832),(811,815249949314973845),(818,77075773269958246540673171),(822,7933005282983690838118),(825,138550546104385),(826,688330328327437770552456183826),(832,14757953772948514619450),(834,1031432078418583654),(838,139103590523037),(843,163424709612943488351884935172),(849,2028404381750012634529708617285636),(850,1751958535203815490),(851,14499438098204019703812),(852,1139529467410587750),(853,477897147441575260404673323061),(854,14647012050793696116740),(855,14794586003383372529668),(856,1806001730732261442),(857,1783450743219552262),(858,15089733908562725355524),(859,1148522366168072240),(862,3252489),(863,3318025),(864,3350793),(865,14794797680813739851782),(866,1751925545827958790),(867,1765436344710070278),(868,59928551694344),(869,1805968741356404742),(870,125906229297196),(871,1841997538375368710),(872,3219733),(873,4353724365611158724630),(876,3252503),(878,3350807),(879,3219739),(881,35666890761348763844231199),(882,125906229436460),(883,19344510362924130062434310),(885,14610109554898071912464),(886,3350817),(888,1062977070777532518),(889,3252517),(890,1062975417483559014),(891,3350821),(893,30829600855720030204313616),(895,1328622920084013102),(896,508963387104223279),(897,139104060178496),(898,973048679308403792887886921734),(899,532377692804023234221657227410),(900,1031424931995656294),(901,1071982616738316390),(902,99516004073496),(903,9408681712851106668561),(904,17114341520),(908,3350845),(909,106113610014769),(912,131403518713964),(913,31133492715769044853112836),(915,4612140928722553569305),(916,741812408284137754495781549230641761375462123767396229126),(918,623988277804180849720545509429),(920,3252551),(921,2875719),(923,4464535452037144829977),(924,106115624149149),(925,50779016958413228938289205),(926,486444291267928132),(927,3219821),(928,1837526928123854914),(929,140200685994141),(930,247727119315140613),(931,6752323570481449033864),(932,2760969),(933,1769972933713297474),(934,3285357),(935,117655663714311),(936,136902151053468),(940,436884901674221599),(942,11275485224),(944,2080914),(945,140200283398294),(946,15302017124),(947,122105640140007374858846224),(949,1278098),(952,8560307181928007909478),(953,2251609940123707495251472887627780),(955,14362493014),(956,1196116),(957,12080791604),(958,12886097984),(960,9335083936124767674470),(962,486444291267928137),(964,616563357282299010553739550745),(965,4353931536691911606319),(966,71335072781293328414834732),(968,1031424931324379238),(970,106114550341785),(972,2150175606465359978517710623744006),(974,1031432078150107238),(975,12215009334),(976,240188780772613882345525805062),(977,414377898519330841),(978,1139536611417333862),(979,1031433178601300070),(980,95668317429913),(981,24741763399688),(983,12147916947),(984,34154478955102280763031558),(985,855784546461098086),(986,1783483732595408962),(987,8117436684474580942892),(988,71333744642745472147267741),(989,106115422855328),(990,2292162374792941593433916395692038),(991,941321049180839977),(992,9334507412693858197540),(993,869297543762411673),(995,136903694819430),(996,125906632220841),(997,136902687793254),(1000,9408812365624852553824),(1006,10201743384),(1008,163424709428498565612926271492),(1009,1044961021054591140),(1012,1031423831812808851),(1014,140200686084277),(1020,990910678230745184),(1026,16644194424),(1028,118781131196211020866011172),(1029,14631403676),(1032,262470491963644309505084358662),(1034,563012081197359145),(1039,88308405958374460773720203190142319597481705492094982),(1045,16912629884),(1047,29016581061176261829853190),(1048,119860459012136),(1051,140200685936800),(1053,12282405017),(1057,68726725288027),(1058,1349333935835541806549300439253690969151815684),(1059,486444289657053229),(1060,8818412966425591160940),(1061,54407860475112470654386221),(1062,2150163224646783453100124716187652),(1063,15053097153634834538516),(1064,436899197338927172),(1065,18777434771307309832073100795773583364),(1066,14462684238689358585862),(1067,136900540334152),(1068,1472702368930988038),(1069,19345137664821423367127046),(1070,1148520721263485098),(1071,3006729),(1072,1121515066551238708),(1073,990910676015513681),(1080,423386199433338905),(1082,163424709428498568361369796612),(1083,12147982489),(1086,140200686084272),(1088,106115422855321),(1096,119860459208768),(1097,125908175700070),(1098,8117504251668567629920),(1099,139093925724180),(1101,140204444524737),(1102,16980410413),(1104,62129789313061),(1106,11341930521),(1108,1135006072344895512),(1113,16711753830),(1114,495452588020785193),(1117,1062975417752035430),(1119,140200283357359),(1121,12483231802),(1123,139103052890208),(1125,14631403604),(1127,16711360608),(1128,8117436689976502100125),(1131,16040583271),(1133,97318390276254),(1139,207996898847158481117142654980),(1140,34088551882774),(1142,1026913084486623269),(1144,1026913082406707240),(1145,15053020599040051159106),(1146,4501537034272000852003),(1147,15301369892),(1148,4501537037571811065906),(1149,140200283398314),(1150,153824413177316021212194034775603890225158),(1151,2535581004224924668349536939442182),(1152,1148518522441425049),(1155,9335083949869669654697),(1156,869299193298362528),(1157,15089873537195483340806),(1158,14499438109751106387972),(1160,1764733062343260568157081175195652),(1161,30529029805961730265759748),(1162,100616455266451),(1163,4612194980717128228917),(1167,508966138030661649),(1169,4169428086949006385193),(1170,855786745618473012),(1171,147018932215537896041547062362339440705576),(1172,262470491963644302907209203716),(1173,14610330273066020192322),(1177,12214255668),(1178,1463728159052103746),(1179,262470492258837264976979705860),(1180,136354073247864),(1181,124258908299445),(1182,574472490507186498371739639861),(1183,7895967656003125125179),(1184,70125113921492577663877265),(1186,255037713424214244062587461655),(1188,138551351525429),(1194,64877494984711),(1195,563006585048506404),(1197,104463805661208),(1200,140200686051501),(1202,17114292368),(1203,139104864895072),(1204,8154447287659701805158),(1206,1148480032755671088),(1208,463926292661215268),(1211,17114185831),(1212,1026925181195755620),(1214,1148524019462709344),(1220,423386197889835030),(1221,436896996973273119),(1222,508963389318815791),(1223,6530872568505076744289),(1224,4353823461296977666073),(1225,391858252256043033),(1226,1071980962973802535),(1227,12147916858),(1229,1148524020670734432),(1230,9408695223649988845616),(1231,3800484178484351311913),(1232,1071965574106234979),(1233,16980336797),(1235,64987511328574877718732850),(1236,120410953269398),(1237,869297544366473360),(1238,114359947493469),(1240,12148162581),(1241,8560320664682497744916),(1242,725141668923932745),(1245,106115691372688),(1246,3763523139640452431888),(1248,121504424476780),(1249,495452587550883862),(1250,855786745484271773),(1253,17114341559),(1254,534845411969048621400455708724),(1255,4353927053985890885673),(1256,2072685),(1257,17047134356),(1260,855784546662293651),(1262,2089023),(1263,22542538801169),(1267,8449514108801221181593),(1269,12953542812),(1271,12483444794),(1275,139103590645933),(1277,69218419556783805007446152),(1278,16980418733),(1280,7121258459103539544200),(1281,12147957907),(1282,136902687924377),(1283,16979435613),(1285,47834460618772),(1286,17114341563),(1287,105784588312519601408966686),(1289,563017030879158357),(1290,9335083925677795622956),(1291,34088551882790),(1293,140203706032311),(1295,56631627382820),(1296,30240126828564),(1302,98966516015163),(1303,119860459110452),(1307,137485043442091120175285516926325832597508),(1308,802215371997000544479961743364),(1320,531472589483319315),(1321,50583374045252),(1323,2072669),(1328,495452590638030889),(1330,11544125607),(1331,139650124685461),(1333,138550947881005),(1336,44127489669527627368628228),(1338,16980344941),(1339,212947450041573385342862540804),(1342,531476438915391510),(1343,35738288791561),(1344,255041340828938943801141018628),(1346,508966138030858257),(1349,59380540940324),(1350,53332622581777),(1351,140203705983159),(1352,102266662002753),(1353,120411020517574),(1355,160627567726412864958653021312499385942020),(1356,9335169524312118607992),(1359,2072787),(1361,463901000940683272),(1362,463901001410486308),(1363,64874877435911),(1364,463904850171019305),(1367,508960089106333704),(1368,67627213692964),(1369,328785314464317460),(1370,12483649703),(1371,125906229469332),(1374,106115624075313),(1379,328785314934104084),(1381,16711868569),(1382,454914145604149268),(1383,454911396825079828),(1385,454910296172298260),(1386,508963389520125997),(1388,486444290798067748),(1389,3579096243393221804052),(1390,486445391383535689),(1394,508960090381426720),(1395,508960089106317320),(1396,1031423832416952468),(1397,125906229543081),(1399,50583374045204),(1400,119860459159610),(1402,563009333827960868),(1403,16711753881),(1405,531485236082286662),(1408,391847256133091353),(1409,91812442480648),(1411,1076422440597069897),(1412,414377898519330836),(1413,454893802491289620),(1415,16711983273),(1417,563009333223923732),(1420,563003285440184340),(1424,9187383881097264046233),(1426,53332622319625),(1428,382835107532316680),(1429,139654889734197),(1431,117659959255191),(1432,436889300727308305),(1433,30240126844950),(1435,454892702644117512),(1436,102816485245076),(1437,12913148740845991256094),(1438,106115624181929),(1442,247711724743057416),(1444,17114292383),(1445,8560194570494699421849),(1446,391843405828882440),(1447,680108418610380838),(1448,3252549),(1449,14351864145614343290884),(1450,8117346601489669456017),(1451,531478088451285062),(1455,17114292407),(1456,102265050898477),(1457,454917444138770437),(1458,508966138030923824),(1460,531472590490353686),(1461,67626139820100),(1462,100066833784879),(1463,62870636635070971071570060),(1465,4169419077551936512045),(1468,1148518520494489624),(1469,508963389520060457),(1470,1026915284315185189),(1474,247722721268752392),(1478,508966136889843753),(1479,454910297178931221),(1480,36876591420795475506798642),(1482,121508920557632),(1484,414379000178581529),(1486,4169459609948582846505),(1487,106114684551231),(1488,119860459274312),(1489,124258908332213),(1490,117659958976631),(1492,995415926924337330),(1493,109406776270916),(1494,4169401049959085973529),(1495,463904850171043881),(1497,104466155479194),(1499,1139532214243139642),(1501,1139531659587747888),(1503,508967237542289425),(1504,102265051390005),(1507,1139466235625775145),(1509,7969961774242463146025),(1511,2292174757820739162940200003551238),(1512,12147990675),(1514,4169401049958951755801),(1515,4169419070954866581540),(1516,12147916837),(1517,85766269444137),(1519,136351589769336),(1521,50583239565331),(1524,436871705521192977),(1529,382835108740366361),(1530,531481387657117734),(1531,4161200135),(1533,125906632220845),(1534,4169419077551936348201),(1536,12282405028),(1539,508967237542551600),(1543,7896030720147173081237),(1544,486444291670253609),(1545,9335083946572611223604),(1547,1677885447),(1553,17113669695),(1555,53332421550100),(1556,62129588445220),(1557,98966449619093),(1561,138551351410741),(1562,138550613024892),(1565,3210062261837581459476),(1570,62129654865929),(1573,106114214789265),(1574,819722210310119483),(1578,1049464070926041191),(1580,1031426580591648813),(1583,97309530832932),(1584,5704802324),(1585,121501874036756),(1588,508960090515742797),(1591,59380406231075),(1592,16980484301),(1593,16980410540),(1595,508942496181854240),(1597,1819515279467397166),(1599,508967237810782253),(1601,12282405012),(1604,436900847009046560),(1607,153826074712310752356334116195437035700228),(1608,508963388110790697),(1609,26391030841349),(1614,864785694038827049),(1615,819754096349077556),(1618,544987237797502998),(1620,14631403632),(1623,202684525636100104),(1626,138553096503420),(1628,2292179709278148300181285718179856),(1629,100063477383175),(1633,1148524020133937302),(1635,382823562593116179),(1636,1148524020133961894),(1637,531476438915391558),(1638,4353697344013394501654),(1639,8412553066102185599013),(1641,1512804170622910521365),(1642,100617462063273),(1644,125906363785260),(1645,238717171549937672),(1646,563017031214661709),(1647,563017031214604365),(1650,4169459609950059102241),(1652,508936997617082376),(1653,508960090515644448),(1654,436879402505281544),(1657,76770700660638330011238416),(1660,68725584339012),(1661,220690126978818056),(1662,12148170864),(1663,68726725304412),(1666,124259512311955),(1669,4612122915425703338009),(1670,47152018080079915230937104),(1671,454892702644117542),(1672,10256772556582583205911),(1673,563009333827960900),(1674,454910294360227845),(1675,125906229543085),(1676,12148170810),(1679,2150175607069896720337866078683142),(1680,3800484172986658979881),(1681,19042611016973841802141704),(1687,136123913954144765874656359839850557390852),(1691,118780098020886115820675078),(1692,531457195313979417),(1696,531457195314110505),(1699,436871705521209361),(1701,8560081976655388672039),(1702,140203706032303),(1703,3209981194294838632456),(1707,59380406312996),(1708,486444290798026772),(1709,1139541012685062184),(1712,69219341839917901845012500),(1716,105565264437312),(1717,563012082741321764),(1718,102262970679349),(1720,12953510044),(1722,117269937010192386619605008),(1723,125356473491556),(1725,1076429038002413616),(1727,138550546104379),(1730,138550948036661),(1737,1135033010379825176),(1738,436889300592893960),(1746,869297544366489754),(1749,508942494772543524),(1757,119988322805682997972582406),(1758,986392784549593245),(1759,9335038892430503157900),(1760,486444290798067732),(1763,12215296054),(1764,12147007509),(1765,6678284364016685645909),(1766,6678284364016685686869),(1767,50583239335955),(1768,454910294360268805),(1769,486444288650280980),(1771,12550840468),(1772,2072781),(1773,563012082606833700),(1775,810740300292562984),(1776,1135012671294603304),(1781,810740296265924657),(1784,125358956970084),(1785,1135012671427887157),(1786,15952379012785535331404239574199746564),(1787,118780356360881986638880774),(1789,1076422439858675760),(1790,2072660),(1791,54429986775078),(1792,623986464673543693777091616793),(1793,76169705891856856027668516),(1794,136351589802104),(1795,8154325640435674382389),(1796,328789163828887577),(1799,99516809453721),(1800,88515048620080),(1801,34636696854548),(1802,531454995149824019),(1805,220702223016165384),(1807,463904850170945558),(1808,105565264224320),(1809,1031427131153162388),(1812,3726467505962992566307),(1814,486444288650321940),(1815,869299193499590809),(1816,10323059685930748125403900486127811574508193628164),(1820,7121298991500185804953),(1821,454910295165779973),(1822,508967234253758473),(1825,119860458881048),(1827,99515735449665),(1828,9335119972063175688236),(1833,139101979648157),(1837,1139531116677914781),(1839,1139532212296941592),(1840,9335083920729994100760),(1841,508960089911697440),(1843,1270061829732941851),(1845,982954919705794484848919207942),(1850,16980115520),(1853,14631403698),(1855,105563586273333),(1856,138551351279669),(1857,9335119974268373672000),(1858,99517144924204),(1859,139104865722488),(1862,17047724189),(1866,99516339626096),(1870,102816485285932),(1871,16711868617),(1873,139094999711780),(1874,138550613147772),(1879,12550840357),(1880,85770296467501),(1882,64878568857667),(1883,109963310735432),(1884,86321931657268),(1885,508967237810921517),(1887,100067706175542),(1889,8117409664529306124340),(1893,7248584771),(1897,237708971094869580593655521284),(1898,130307430383661),(1902,8744788135111843749940),(1904,121509256028245),(1907,973056536625236998775969464324),(1908,101553938307238249435103248),(1909,92366560567303),(1912,1139536614504374429),(1913,1338767792904755858476653420265476),(1914,105565599989916),(1916,815232906212769832),(1918,64878099054599),(1919,837761898056785960),(1920,61662227405367843709190168),(1926,12147957872),(1927,3984951630217435586597),(1928,7416487432919978786868),(1929,12147957818),(1930,1135009371953569832),(1936,544987237797503046),(1939,1135028615890567264),(1942,1139530564438958237),(1945,4169459583008668721190)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x221c2958525145d 0x1f4a432c8870d22 0x22be43c8867802a 0x5443c48e589da) (w 0x88c704490590da 0x246e4828a1b10d2 0x10448d8b030b19 0x21a22c6c8831bf6)) (q (w 0x17dc5b2491b9396 0x24840e888869243 0x21fc441848d03a3 0x74443f458d8b1a) (w 0x12342c68821161e 0x171c48241d19106 0x270c2b786968b1b 0x199e1118667139e))) (q (q (w 0x1fec0e882c30e85 0x16341c641d1920a 0x1e2441041d183a2 0x244a1c6c331161e) (w 0x3242c6c0c30a42 0x2b3c2608cf9090e 0x21fc43283e30946 0x21e4441878f071a)) (q (w 0x139443d84ef10e6 0x19c4482891b03a2 0xe362dd820683a3 0x121e4438a570981) (w 0x21ec23a83e30946 0x233c27a84ed10e6 0x21e4441887f0ce2 0x139644d81d10fa6)))) (q (q (q (w 0x13b643984f510c1 0x21fc23a83e3090d 0x21ec43c84a3021e 0x112433888e509e6) (w 0x13b4272886d1106 0x74644481d10fa6 0x81a243c55b0f21 0x38c350449d893a)) (q (w 0x13b628f8cdc89cb 0x24a40618e1309b5 0x156e6e886030a32 0x2bbc529801b019d) (w 0x1e461b7886c8f13 0x2622430c4f1115d 0x143a432c17f02f6 0x72c1e4450f8a82))) (q (q (w 0x1c2638487b29137 0x18da457cbcf0c69 0x14bc40548e58bfe 0x14ac793452f996a) (w 0xa1c0b6452f8a5e 0x16ec40e803d065e 0xf2c1e284470326 0x95c1f98532920b)) (q (w 0x24860e28bd11237 0x248429b85590ce1 0x38843ec4537920a 0x241610682068ab3) (w 0x250a490c3670f61 0x1faa496c7e7002a 0x3c1ec492f802a 0x254e24986c69263))))) (q (q (q (q (w 0x81a4afc0151b25 0x3bc410345398a72 0x12d405f80bc92c7 0x12d6293852e817b) (w 0xec60768d370761 0x23442f487b902c1 0x96a3dcc10b1426 0x21a2106c5cd041a)) (q (w 0x197c57d425b840a 0x18fc14f863492d7 0x25ee72f8690853f 0xce24c2c9f7040d) (w 0x10ec3864989811e 0x18fa21dc7cd0fca 0xdbc3f9470d8a9e 0xf9c5b586029333))) (q (q (w 0x17fc37285968c07 0x14ac72149a58bd2 0x1c22295c6910a4a 0x266c24b43998732) (w 0x1c267298f00892f 0x1f4a4cdc3ff1341 0x1f324d0c43b06be 0xe941b582070e12)) (q (w 0x10ec3e989a10fae 0x1c263fa8b790fea 0x2cda4d0c5fb1719 0x1aec02286c71c36) (w 0x26de0668d14935f 0x1b9a4dcc2d518fd 0x27f410349bf85be 0x1a446ec8534938f)))) (q (q (q (w 0x73c34c83b29393 0x99c0c7842508c6 0xa243ee83c30796 0x1c244d1868f0a56) (w 0x2540ee41cf8cde 0x31cc34e81cf0b76 0x14ac388897b1392 0x167a0e7c7f50fda)) (q (w 0x19bc3fa81cf0b8e 0x7766ec8e42839f 0x77434885290f99 0xece16a820683bb) (w 0x101c00983a314ed 0x1f9427f851d0986 0x13245e5877f0fb6 0x16a42b7864f0cd6))) (q (q (w 0x1fcc33184430446 0x1ab4375442583ba 0x130c2a9808d0026 0x3cc26587e50a3a) (w 0x1dfc3ed84250fce 0x16a42b7864f076a 0x2aa4111833b030a 0x7743f984430ca2)) (q (w 0x116c67f44258cc6 0xe8c35a872b07da 0x1f6c26184c10026 0x101c331864f0efe) (w 0x24a455e8c9288c7 0x1cbc0e283f901e6 0x1464290874b0f9a 0x1dfc3ed840708c6)))))) (q (q (q (q (q (w 0x118e33186510676 0x82414e82d31021 0x13142058aa3049a 0x1bbc33a8001014e) (w 0x14843a586a50dae 0x88c19d81850a32 0x61fb86631552 0x130c00983a3152d)) (q (w 0x198c11183f70002 0x423187de8003 0x193c18e877f0fb6 0x88c1bd856d0ade) (w 0x10943f286511552 0x1fcc53084430b52 0x6111866303ba 0x75c6d58eaf0fad))) (q (q (w 0x43ec87ef0446 0x10961b289c68003 0xf0c4bd8b49131d 0x1f643fa852b078a) (w 0x1f5c17e8aa906f6 0x1f4c53087eb084a 0x39843e644638002 0x1fac231836b040e)) (q (w 0x118e00087d314c2 0x1f5c10383910f99 0x1f4c22c88a906e2 0x623180010fe6) (w 0x4c691829d0d2d 0x29da08cc11b0232 0x56208dce091926 0x29844b74159889a)))) (q (q (q (w 0x2aa44ee89748723 0x118e53084430ca2 0x3ad42ba8c930ccd 0x13fe16e82230e02) (w 0x1a9c367801317d1 0x21622ddc72f0e6a 0x46c1fc80e9059a 0x16a44e1856f0052)) (q (w 0x198c70a8eb50886 0x20ba375c2230aea 0x382408c8127059a 0x94074856f0082) (w 0x110c45a85750dd6 0x198c27f89c31d6a 0x1cc3b344ff8446 0x1bbc19182088dd7))) (q (q (w 0x22c563801316a6 0x1bac1dd8ac68e57 0x190c4a2872b0232 0xa7407480250446) (w 0xd40098cfa8ecf 0x1cbc39a86a70d9e 0xa74074876707f2 0x1d9e11180250236)) (q (w 0x110c2d488b50ade 0x198c70a89c31d6a 0x13fc23185790446 0x3b44e144ff8002) (w 0x7433347e78446 0x15e43b3872b15ce 0x2514321804108c6 0x46c14e85bb07f2))))) (q (q (q (q (w 0x3a4221856f116a 0x13fc2d48e15004a 0x43318eb50fce 0x3532000c2231386) (w 0xf0c3ca81b501a2 0x2ea46f8411b878a 0x22f418886911bb2 0x408d88d906fa)) (q (w 0x25d445a837b14c2 0x1cfc35d411b94c2 0x22422b85e30c1a 0x301c12686370c7a) (w 0xf1c0de8812836b 0x179c0da837b0586 0x15b4000811712de 0x1a0c45a82230886))) (q (q (w 0x118e530811b10fe 0xdac4b782dd0369 0x46c43f846311b2 0x298400081170d06) (w 0x46e221856d0446 0x1ec37780830d89 0x324c13581490412 0xd5c40982070492)) (q (w 0xc441b783b706b2 0xe0c45e836d10fe 0x270c0c2802506c6 0xdec221856f0446) (w 0x298408d8973116a 0x38bc0f28c5e8413 0x21fc40984639c1e 0x13fe46c837b0446)))) (q (q (q (w 0x1c7c27f83670715 0x61401280010d96 0x25cc45a82231386 0x13fe1048a610236) (w 0x2df440987b9128d 0x251a2ddc8d9047e 0x199e19780bf1632 0x22f40f285bb10fe)) (q (w 0x198c14e8d410492 0x22f44bc88128b77 0x794333887f06ce 0x88c2dd84ff13be) (w 0xdec221864f0c92 0x82408d8973116a 0xecc31b411b94c2 0x1a3c104c5e90c22))) (q (q (w 0xece08d88871106 0x3c3227fc3d70b2d 0x280c415868f0412 0xece08d80010766) (w 0x198c0da829d0665 0x16ee4fe897e836b 0x1baa27fca0309fd 0x199e12489df053a)) (q (w 0x220a03ac34b00e9 0x16ec1b3881708c6 0x88c46e80751182 0x142203ac20706f6) (w 0x132c39181410a2e 0x6d433a836709da 0x36ec35386e10dae 0x298475a8001022e))))))) (q (q (q (q (q (q (w 0x61401286630b52 0x194445a82231386 0x15b42b7864f0c92 0x178a0a0c1f70886) (w 0xfe424987350d82 0x18320dacc070c7a 0xfe424686350d92 0x1b3c49087350ed2)) (q (w 0x6d414e82df048e 0x408b814101e6 0x9433185a914c2 0x22d411189c3030a) (w 0x16420a0c4430ada 0x12340b986350bd2 0x1b3c39a83f9080e 0x19ac0da829d05be))) (q (q (w 0x1b9c2aa4173847e 0x210c3a28378836b 0x4c0da8633179e 0x1b0c35987150d5a) (w 0xd3a0dac29d05be 0x6d41248c930282 0x1d40b980f30996 0x298475a8001022e)) (q (w 0x61401286630b52 0x159445a82231386 0x46c221856d0ade 0x3cc26581b480eb) (w 0x1dea0a0c185004a 0x19d405280a71442 0x199c36186db0282 0x1d40f282110492)))) (q (q (q (w 0x3ad40008117040e 0x61401286630b52 0x194445a82231386 0x46c221856d0ade) (w 0x46e16a8f3280eb 0x1d408d80a50021 0x408b8a970446 0x270c01286631d6a)) (q (w 0x110c2b786510446 0x11208dc07503e6 0x132c35386bb164a 0x7cc08d80eb01e6) (w 0x16a475a8001022e 0x15bc4e180250cc6 0x88c03a87ab0886 0xda41b283b28237))) (q (q (w 0x270c0c2802510b6 0x92414e89df00ea 0x1d645a82230236 0xfe208dca0f0aa9) (w 0x22401f811b0e66 0xedc126403f8be2 0x1cd408d83f9081a 0xfc36586cf0eae)) (q (w 0x61401282230772 0x270c33185a90706 0xfe45a80750446 0x9343568b250d65) (w 0x1b146ba41419926 0x50416e82db0776 0xfc07580f30996 0x6142b780750706))))) (q (q (q (q (w 0x110c2d488b5004a 0x88c33189c31d6a 0x1d635e86b2807f 0x16a20a0c02f10f1) (w 0x231c348417387ee 0x1fe20dac97f007e 0x2ebc1bd83c705d6 0x23740858371040e)) (q (w 0x184c654421186da 0x72c108894a848f 0x24641b684f111ba 0x88c0b9803f0002) (w 0x8460da89590cc6 0x4cc16dc0d9102d 0x110c328833b01c2 0x5cc48c888309e2))) (q (q (w 0xfc0e586630446 0x4ce4ac82110002 0xdbc10382db1c45 0x220c46e83631182) (w 0x4cc10881b50002 0x1d42f141338722 0x18f41268089081a 0x1d6014838305ba)) (q (w 0x5c0daca0b11a5 0x1ec415686ad0026 0x2246fa421185be 0x18dc31e8c930bfa) (w 0x740da42118422 0x1ec415686ad0026 0x844125824d05be 0xfc46a817301e6)))) (q (q (q (w 0xa4221856f1d6a 0x16a44e1818500ea 0x45c09988b50cc6 0x203ac2230002) (w 0x1d41bd803f1136 0x88c12688b50586 0x6d616f8e3c82e7 0x103424a87490bc5)) (q (w 0x6d431b863d0bfa 0xb0c0e58b9e8423 0x408b803f0422 0x22d411186630b52) (w 0x1d6099807502e6 0x5ce4ae8e490d1d 0x72c1618b9f1169 0x2362108c001007e))) (q (q (w 0x81c10888e113fa 0x1d409982dd05aa 0x1d2477442db94c2 0x6d431e840d0bc6) (w 0x88c33182db0b52 0x4cc01f8001022e 0x282c10888d285b7 0xccc3538013003a)) (q (w 0x19442b7802901e6 0x3ad422185a91386 0x92c00081170cc6 0xb5416e8173059a) (w 0x4cc11182db049a 0x3a0a009c07514c2 0x7634786910a4a 0x1d609b80af0271)))))) (q (q (q (q (q (w 0xfc00984e71795 0xdf447140018002 0x118c1b388888027 0x88c009803f903a) (w 0x4ce1828aa906f6 0x129468886dd0e81 0xdec34f81328273 0x430d83051552)) (q (w 0xdec0b589808267 0x19542b7811882e7 0x15d467984a502ce 0x187411186630fea) (w 0x5cc66f869f0002 0x3504000861b0266 0xe241bd82230676 0x19ec62683051552))) (q (q (w 0x2aa208cc6630662 0x44a883051846 0x5ac00041198232 0x4ce1828aa906f6) (w 0x46434f845f130d 0x2aa41bd80010c36 0x324c0184119860a 0xf441ea85a682d7)) (q (w 0x214045824c82e7 0x12340b5408b8dce 0x88c2ba81730c62 0x2224312876082d7) (w 0x47412581e51b76 0x1b2c3ab816b0236 0x44c08575055a 0xe241988cbb1a82)))) (q (q (q (w 0x385440e81731552 0x198c182833b01da 0x46411181330fea 0x88c1bd803e823b) (w 0xc145548013023a 0x155c3828952807f 0x15bc4ba89f70a26 0x4e41a886550ace)) (q (w 0x187410389511cc6 0x22c44489810bce 0x35040eb800108c6 0xdec1988cbb0676) (w 0x198c0b981190712 0x2aa4009811d022e 0x88c01f8987060a 0x20aa009c133103a))) (q (q (w 0x4ec595403f9406 0x1d7c306411d8d06 0x220410341338d4a 0x5ae14782068277) (w 0x285a0b9c1890335 0x81a0cdc2a90556 0x277450b41d784d6 0x64478688828423)) (q (w 0x23740c8888284d7 0xa3e1b8897e8323 0x2602156c6ab040d 0x9ae13588dd0852) (w 0x9ac3f780151295 0x172c1ce873885b7 0x237216dc2db11ba 0x1fbc4a58015106e))))) (q (q (q (q (w 0x205c4c082db04d6 0xb6e259839284d7 0x1aca199c0c31689 0xb4c16286ad0286) (w 0x38245c281f31c3e 0x88c0208643128a 0x21c40c4838a8287 0x194418285a707f2)) (q (w 0xaac38e872f002a 0x1a5c1698068858b 0xaac162833b01d2 0x88c70a81f30d4e) (w 0x3b41fc406983ce 0x1a46ff83350b4e 0x7cc0f386a70e5e 0xb12034c2231c2a))) (q (q (w 0xc470f833b121a 0x92c4ef813d006a 0x3854000814300d2 0x205a018c6630446) (w 0x63466440359d2a 0x32ba034c39b1986 0x33f419440e98076 0x14a40404035806a)) (q (w 0x50e78687ee8103 0xffc4b481ad0855 0x79e1798206835b 0x81a0f9c20b040d) (w 0x1844103420b85e2 0xa5e14b82068497 0x81a148c291040d 0x184c10342c58c2a)))) (q (q (q (w 0x17602e820685a7 0x81a02fc05f040d 0x9c413642938526 0xbc613882f684db) (w 0x81a10ac2710429 0xa0c10342ef85de 0xa2614482068507 0x81a179c2710c31)) (q (w 0x9f410342eb85d6 0xa1e143820684fb 0x81a145c28b040d 0xa1410342818502) (w 0x16602c8206850b 0x81a17bca01040d 0x2d54103433593f6 0x5860b08206869f))) (q (q (w 0x81a1a8c447040d 0x9c464e43799212 0xe4668b82068717 0x81a1d9c27114c9) (w 0x9c46d243bb967a 0xfde574820687ab 0x81a206ce23040d 0x9c461941118222)) (q (w 0x110e13886728857 0x81a1a3c271068d 0x2fec103444799aa 0x118e3d2820688bf) (w 0x78224acf2d040d 0x9c40d241e184e2 0xd4e1388352834b 0x81a265c907040d)))))))) (q (q (q (q (q (q (q (w 0x1e0410345178f76 0x15be2c982068adb 0x81a2c9c685040d 0x236c10345a79176) (w 0x16ee46882068b53 0x81a1d5c3ab040d 0xacc10345cb8c5a 0x17c61388d7e8567)) (q (w 0x81a308c961040d 0xba4103461392fa 0x9c6138830a85d3 0x81a185cedd040d) (w 0x83410345378a6e 0x91e1238206841b 0x81a00ec01d040d 0x135438342079c72))) (q (q (w 0x44e089812909ae 0x1a3c29a834d04e1 0x20021a6c6911bb2 0xffc46a44d5887a) (w 0x10c4309838c89af 0x186649788d88c2b 0x1854017843d0cad 0xc9c197867109e6)) (q (w 0x14ac00a801c8c4b 0x19c4279802f0c2a 0x190e2fb8ad88c5b 0x5446e88cd11c2) (w 0x1f745e887cc8ca3 0x1b9430c862d0ca2 0x13bc279862503ca 0x13ce30a8671005e)))) (q (q (q (w 0x3c015c02b0fb9 0xfa40648ad28c2b 0x4fc2b5884c8193 0x161c56985850bf2) (w 0x1ebc3be46259852 0x144c0b484808c5b 0x794338869109ea 0x5a6501832f1056)) (q (w 0x540b481dd0fe5 0x5a6017862d1c8e 0x77637281f31071 0x271c316895f005d) (w 0x186630c894689eb 0x1d9227ac16909ea 0x5a427a86cd1406 0x13d63a189d282d3))) (q (q (w 0xa264e4868f0512 0xc4c19783f309e6 0x5a2328c1690652 0x6c40ba44f589ea) (w 0xcbc27a828706a2 0x1dac0b486510a6e 0x1f520b4c3290626 0xa1e4468899002a)) (q (w 0x1f3427ac0d50ed5 0x10f4017801502d2 0x9ea29bc02f02d2 0x14dc40046518bee) (w 0x10f60178169087a 0x5a405f8acd005d 0x201c5e884808a6f 0x10c229bce9f0a6e))))) (q (q (q (q (w 0x20722e5c43d0b96 0x171c26f4657807a 0x19c427c86570cde 0x10f40b484f3022e) (w 0x14743488c348ccf 0xf421946738a26 0x19cc29b403d831e 0x199c2798169005e)) (q (w 0x10ce2e48d76831f 0x31541c8865b083d 0x184421984f90252 0x19bc2e5818f071a) (w 0x45c21e867102d2 0x167c6bb412989e6 0x63c33781690252 0x1d92094c1690cae))) (q (q (w 0x5a41c887eb01aa 0xe343b0418f8252 0x19c40b48313025a 0x13e2219c43d031e) (w 0x44c2e4810f083e 0x19c433784330fd6 0x63c32d8313061e 0x4a421e816909e6)) (q (w 0x1fcc6b587ee8227 0x44c33781cf09be 0x1f74189832703ca 0x1fca0c7c129087a) (w 0x1f7c0e787ef08ea 0x4a401784f3031e 0x299a089c113087a 0x5a4089843d071a)))) (q (q (q (w 0x4a409686708253 0x1daa089c1690226 0x1e64047412981b2 0x1df41be833918ee) (w 0x35047868c290512 0x375c1948af105f6 0x113c1e6832f03ca 0xfcc12b8ef90cc6)) (q (w 0x20140948c830f3e 0x92c2cb412d8226 0x1d920c7c6e502d3 0x1de41ee818f025a) (w 0x4a4197412d87ae 0x2bd42fb8ca88253 0x1de428e825707e6 0x1d940f2812d1056))) (q (q (w 0x3332094c1290dca 0x20f2096c305043a 0x342c42041cf84d6 0x243a144c8350f9e) (w 0x253a193c7df002a 0x1b4a20fc7f3002a 0x149429740f581ea 0xdc409d8bc08867)) (q (w 0x76c48986a28277 0x10f64f587fe83b7 0x200445288cf0f99 0xb440744f38ea2) (w 0x215c40b848d1596 0x13cc45287cd101a 0x2c3c40987511002 0x28345e044f38b82)))))) (q (q (q (q (q (w 0x10cc34844f99036 0x206a29bc6830a5f 0x66423d45cb86da 0x10440680cb024e) (w 0x207433785c9100e 0x1fdc3e6831d0cd6 0x39fa23dce7f09e6 0x11ee23d813b8276)) (q (w 0x17262f685fd1251 0x1fdc3e682431019 0x22cc403424389e6 0x11ec409813b0486) (w 0x2a94161887c8277 0x23b43fe813b1782 0x1a0c23d8e81103a 0x20744e584f30fee))) (q (q (w 0x1ffa09dc6831d02 0xdbc1b488010fda 0x4ec0e88113103a 0x206c44e81128277) (w 0x742121c10f0276 0x201c1f18243178e 0x19bc40984df101a 0x206c27987f7021e)) (q (w 0x1ff209dc4490276 0x4ec40e42439396 0xe5c17583c28277 0x2a2a1cbc49d0f2a) (w 0x130a186c001061a 0xf9c28089290746 0x2b742c0880b1502 0x1a442f482c50a26)))) (q (q (q (w 0x2d8c18681eb0d1e 0x88c00089230c3a 0x200c3c18d710ffa 0x159c09d88190cbe) (w 0x111440e41eb9026 0xe5403843a38c36 0x174c3fb881d0ffe 0x1ff2038c1eb0fee)) (q (w 0x7ae1bd838f175e 0x2fca038c071102d 0xbb43e683a31142 0xbf40388817138e) (w 0x1f243fd815b0ffa 0xc543fe438f80e2 0x202c2f38ba90446 0x271c3488dd9102e))) (q (q (w 0xe3c3fb807103d6 0x2ea41ca881c83d7 0xc443488dd91016 0xf20f5c1eb0ff6) (w 0xb0c1e583c30b8e 0x1fdc43b84ad156e 0x35c43fe8013025a 0x202c2f485010a4a)) (q (w 0x1a3c6ec88170a26 0x197c40187830d22 0x1ffc038813b1032 0x1094038403d83d6) (w 0x7ac3ff803d0ff6 0xf418e8546807b 0xe541e24071887a 0xe341b487ff03d7))))) (q (q (q (q (w 0xe3e01e881b0396 0xc43ff86130a2d 0x1f3440187830232 0x46609d8819071e) (w 0x90c08c84970fed 0x204c32888168233 0x4c01887ff08be 0x1c43fd88030f06)) (q (w 0x4ec40c881d0232 0x1372009c03d1036 0x2bc210809300a2 0x8f43b5825104a6) (w 0x12842f48291052e 0x2bbc2618b13101e 0xbbc0f98e85017e 0x45c28e80710ff6))) (q (q (w 0x206c40e81190662 0xc600987f7007a 0x1ffc3e48dcb1025 0x1fdc0188eb106d2) (w 0x147403887fb0026 0x207408c803d1036 0x1ff418780688027 0x207403887fb0026)) (q (w 0x1b9432c84fe8027 0x17a42fb88130722 0x204c20687fe8063 0x2c4c6e5867b017e) (w 0x1fec0a180311426 0xf440d851d00e2 0x4c3e6881d0232 0x1ffc05f8dd68027)))) (q (q (q (w 0x1fec509867b1626 0xf440d851d00e2 0x4c758881d0232 0x1d02009c03d1036) (w 0x562018c3730e32 0x1fec5d989d91202 0x1a8440e403d874a 0x14bc40d405186f6)) (q (w 0x1c629e8c8880d3 0x2064000861b00a1 0x3ac07c40018276 0x29fc0bd81ab008a) (w 0xc2470f8015077e 0x243437486d70d76 0x88c649824d1552 0x200c3c1800117b6))) (q (q (w 0x206400988010fee 0x21dc77a40018276 0x144209881c80a3 0x4c40080150f9a) (w 0x2042000c0010ffa 0x168c50b861d070a 0x12b465c4093931a 0x2072075c3b7070a)) (q (w 0x1e44bb411992ca 0x1daa08cc81d0232 0x3bd40a1c1f30656 0x1f34000811916c2) (w 0x60098801002a 0x543e683b500a1 0x14606f87fa8027 0x1b1c12088091025))))))) (q (q (q (q (q (q (w 0x350409686370412 0x1a0c21940df866e 0x200c3c180de8233 0x4ec40c86630bd2) (w 0xd9402840df860a 0x1fdc2e989c70aee 0xdec3fe861b01be 0x1a7404189cb0d32)) (q (w 0x46429a85010e22 0x1a446ec88170a26 0xe4a028c0010d1e 0x108c641893b0166) (w 0x2004028881c8167 0x1612009c7ff0026 0x146324867f029e 0xf5206fc67d11f1))) (q (q (w 0x375c74e876b0162 0x225a0a7c7f70622 0x794000879d07be 0x484042804682b3) (w 0x1af405580e50666 0x38ec3de83750e26 0x1e0c0ac881303fa 0x1fdc1a586831006)) (q (w 0xbf43e680cb064a 0x4c400814f0ff6 0x4c40082ed102e 0x97c40540858fee) (w 0x13c27583ff1526 0x28dc20b40e589c2 0x54387848d04ca 0x10cc04f412187c6)))) (q (q (q (w 0x201c1f180fb0242 0x1a0c401878301ca 0x1f3431c87fb076a 0x543fb80130696) (w 0x294a04fc001103a 0x27c40783e314ae 0x13c43e840e5902e 0x62a0a7c0130243)) (q (w 0x1e2c0acc2cf19ca 0xfd47908b5711fa 0x144c2338be3085a 0x114423082c50d26) (w 0x6ae33182fd01ea 0x112c22680bd0649 0x82c12a81e50ed6 0x1a6434e85ad01c6))) (q (q (w 0x4c1fa8b6901c2 0x159475140bd8002 0x85c12a847103ca 0xdec0718a170416) (w 0x6ac40580bd0d3a 0x200c3c1814f0e1e 0x207440b809f101e 0x201c027800109c2)) (q (w 0xdac17e8e3b01ca 0x4c1a586390ff6 0x1fdc09d88190cc6 0x27e04280150f9a) (w 0x3cc47e843904d1 0x2f650b8b330706 0x27c409836b08c5 0x21400a86390ff6))))) (q (q (q (q (w 0x4c1a580010fee 0xdac5068800810b 0x3764285880a813f 0x27c3fd8ba30d22) (w 0x39600084230026 0x271a0a7c07318f5 0x1b9a072c81301ca 0x20720d5c9bd175a)) (q (w 0xffc4d340e581ca 0x2bbc261880f0ca6 0xdec1418b39017e 0x14345d4880706ba) (w 0x14d43c282710a16 0x27446ec80690a26 0x418886910d1e 0x206433180130d06))) (q (q (w 0x1a607285790276 0x201c1ff84eb09b1 0x7e4000878304ca 0x82658580cb0f9a) (w 0x1302111c4e70d51 0x201c1f18ad9140e 0x454f82090446 0x32c3e681f9171e)) (q (w 0x1fec04280e51616 0x2114494420980d2 0x78c151881e8447 0xbf42b5821b142e) (w 0x88c09041e383f2 0x78c22e87c1100e 0x824407881d013e 0xd2c00088030f06)))) (q (q (q (w 0xbf471d86630026 0x1f340fc8c29018a 0x2140728b0b0196 0x1a43fd813b1032) (w 0x21610e887480d3 0x2072034c069102d 0x1a43fe801316be 0x38b43448b088027)) (q (w 0x4c2e540698196 0x39650687fe813f 0x27c400801309f1 0x19dc2f68a12813f) (w 0x27e04f881c8243 0x1384027856107b5 0x2b646e48dc083c7 0x206c1b480e48413))) (q (q (w 0x20741b788010026 0x3432072c0131036 0x35040208cf91b2a 0xf7c3e686631a72) (w 0x13fc3fe87f7100e 0x1b943c685b70b2e 0x17b4409842319b2 0x450985e90bee)) (q (w 0x337c072809f0ff6 0x4ec40c88170cf6 0xe3209dc0131036 0x1ffc09d80010ba2) (w 0xe3209dc0e5141a 0xd8c40d423d8396 0x90609d88010026 0x4dc03a81ad0229)))))) (q (q (q (q (q (w 0x7241d4804b0ac6 0x121445f86a109ca 0xb7431b863f0c36 0x201c27883110002) (w 0x4c40d85f70412 0x1f3440b809f0ff6 0x50c3fb4001802a 0x1fec22f88130002)) (q (w 0x1f3412087ff007a 0x39409d8801002a 0x1032000c81d013e 0xf604f87fb09ea) (w 0x204c2fb8dcd0001 0x1f3412087ff007a 0x207409d8801002a 0x1fec009881b102e))) (q (q (w 0x832000c0e5013e 0x4406401385de 0x16a402e82968003 0x5540a9807b001e) (w 0xc641ab835903ae 0x12e367875a807b 0x1761ef8bab098d 0x18dc14d829d142d)) (q (w 0x1bfc117409f8336 0xa8409e826118de 0x2072c5fb03ea 0x17fc5b24115838a) (w 0x4744c3413b85aa 0x421888891d1a 0x50e2bf809e823b 0x69c247892b1509)))) (q (q (q (w 0x2ac35386bb0086 0x99457380fb03de 0x23cc426404387c6 0x1ad478785eb0bf2) (w 0x38ec07d862503de 0xebc11640fb85fa 0x262c50b88f307f2 0x1cd437c83850dc6)) (q (w 0x2ac35a86a70d66 0x2ae0f782fd0136 0x2efa0a9c4eb03c5 0x5563b786b30c4e) (w 0x86c5108cd31665 0x311459441a783d2 0x179409141ad8346 0x716271893c8247))) (q (q (w 0x2da0bdc17b11d1 0x2cbc1ae835b032a 0x656157807a816f 0x38a20dfc1bf0001) (w 0x1d8c08e41c9844e 0x5446787ce83c7 0xda4089420d907e 0x19ac08e87ed1186)) (q (w 0x9062928830845f 0x90e1a689a31061 0x21046ec86910482 0x8be089811d045e) (w 0x8340898dd90485 0x8bc413866b023a 0x8bc41380231066 0x39c41340238226))))) (q (q (q (q (w 0x237423a88cc841b 0x26c64f422f86da 0x83610688de8483 0x472121c791110d) (w 0x1a6c08e425192ca 0x95634e811c84a7 0x20e441680431065 0x97e4148787039e)) (q (w 0x9c6168838b11b9 0xa0e4438cdb1081 0xa761e88f2111dd 0x2382151c4e70ac5) (w 0x1df2176c86d1c0e 0x1dec08e842906d6 0x2aa184c3190622 0x2ae1f483e30286))) (q (q (w 0x1c0416784e10805 0x138423841438f16 0x29c41348227042e 0xc9461484bf0dc6) (w 0x8fc04d83d90156 0x3ec1f1848107d2 0x2f2134c3cd089e 0x1ddc23880f5042e)) (q (w 0xf5c1ec866d09c2 0x2f604d844f079a 0x3cc3bb84eb09b9 0x24c075833901c2) (w 0x309c2f4857d017a 0x9a4062868f064a 0x1204387804f0286 0x3ec1f383e307d2)))) (q (q (q (w 0x10a400887650efa 0xf5c1ec834b0996 0x24e04d844f079a 0xdb43be8395040d) (w 0xbec32c80931056 0x1dec18a879f0cb6 0x47418483190622 0x1de2049c3190ef2)) (q (w 0x16ec0b040bd8632 0x3ae1da810b06e2 0xe5400888490d35 0x3ac41589d1023a) (w 0xc443bd81bd017a 0x5a43b240bd8632 0x3ae1eb81e503f2 0x334062875910e9))) (q (q (w 0x20ac07583250492 0x19643bc836d0e1e 0x441b582dd079a 0x2f43be83150f3e) (w 0x1d7417d83110ef6 0x24e08e83190126 0x34843e58ad90901 0x1e7c07589c70eca)) (q (w 0x17a41b5801105ba 0x196441587790d1e 0x2014188877b062a 0x1dec1b683190126) (w 0x7aa05ec3190622 0x1dda07ac11d037a 0x2b2c2e08765005a 0x2c84240848d161e))))))))) (q (q (q (q (q (q (q (q (w 0x3d43be80bd0eba 0x24c40280110ef2 0x4618c83d707b2 0x1df41b686471055) (w 0x44188877b141a 0x9b2008c11d0632 0xdc4436402d855e 0x2f60e888848127)) (q (w 0x233207ac92d11a9 0x544194143864e 0x2fcc6fe4169904e 0x17cc2c141eb9aae) (w 0x85c29d42078ad2 0x250c076889884d3 0xc2620f88e0855f 0x47211bc23708fd))) (q (q (w 0x16ac08e432b93ba 0x5aa1c1c4bd069b 0xbde17b82ef156a 0x6421c5c4b50001) (w 0x14a40004191806a 0xe3e1b488c2871b 0x4720bac1750001 0x8f408e4391874a)) (q (w 0x5b60b68000847b 0xd8445e435586aa 0xebe222811c8747 0x4721e6ca0d0239) (w 0x115c2c343d18852 0x1a6408e43d588a6 0x104e0eb885c8807 0x472210cb5f0239)))) (q (q (q (w 0x1dec3e980010566 0x54548836f06da 0x1c341df44258572 0x2bbc0c882d70bf6) (w 0x20443d837b017e 0x21fc5178e5b1b7a 0x442128887076a 0x16415c80150fa6)) (q (w 0x304a02dc07b00b6 0x9b41ae815102ca 0x221c03d805900b6 0x543e98011084a) (w 0x38c492405b8572 0x47203cc079023a 0x524040c35901c6 0x4403c805b00ee))) (q (q (w 0x16e15c80150fa6 0x1de03d80e31389 0x10944438eb9067d 0xae400a87d30f52) (w 0x16c3d48dbf145e 0x221c3e9801100ee 0xae400a811d084a 0x16c1d3892480b7)) (q (w 0xc643bd405b823a 0x16e02d800080f3 0x116c52940e3868e 0x31a424585450c7e) (w 0x54628d843705ba 0x142400d80a9019d 0x129433f8c270982 0x258c3468a2e85af))))) (q (q (q (q (w 0x18f42ec863e867f 0x1ada1a3c54f11e6 0xcfc43f44298a9a 0x2732216c5eb067f) (w 0x21ec1fc84eb12d6 0x18dc216860d1a3e 0x1a844ce861b10e6 0x10c6443878f10de)) (q (w 0x21a4182837d1311 0x1d7c39884310482 0x1f4c3c786c50d66 0x10c608e8641002a) (w 0x10a61bf842918ed 0xe060cf8381077d 0x10c4365875702a1 0x19041c0878f0852))) (q (q (w 0x399c1524429823a 0x1b7c36586530c96 0x116c3a987570982 0x13020a8c64102a2) (w 0x1ac430684a50afe 0x2cec26042a58e9a 0x108c2cb443194a6 0x10c41ef857f10fe)) (q (w 0x4f40f282a50eae 0x17642f4886f1922 0x15ec32f8178854b 0x1834313801b019e) (w 0x1dd433f8c270862 0x20443ab86d50ebe 0xa9436586c50d9e 0x18f431f85d902a2)))) (q (q (q (w 0x10a41bd8c770a9a 0x1e3c43780150c82 0x10941da81910702 0x28b441080e30572) (w 0x33e6f5805b10d6 0x37ac0a8c96d18ed 0x152c2a4811d0322 0x33e41083b5019e)) (q (w 0x31bc25686fb0bc5 0x2f3c36285eb0d72 0xee42aa8ceb0926 0x2eea0bcc37f06fa) (w 0x21fc0bc8c770a9e 0x542898515130a 0xe04410878f10de 0x26a432d849482f3))) (q (q (w 0x3c4443481070c46 0x178c790821f10f6 0x1f4c39886bd07f6 0x86412442a590e6) (w 0x1b542bf80a90d5e 0xb5c26085090036 0x2a6252867f184e 0x1af415282210bc5)) (q (w 0x1e3c43780a91256 0x88636882d68153 0x10b405488551022 0xe043c7886f002a) (w 0x1234046855318d2 0x198c23940a98aa2 0x178c256808f0df6 0x1b1436886b905ae)))))) (q (q (q (q (q (w 0x154c1c0801510aa 0xb5e2a8848d011a 0x178c3da82210d75 0x188430f82a9054a) (w 0x2a4637863705ae 0x31a43c7886f002a 0xcfc2a8848d011a 0x28b40bc85530772)) (q (w 0x6446f588871042 0xae421283b5019e 0x2a6071805b10d6 0x15ec2bf80510ca9) (w 0x130c260801b014e 0x153c216887f0272 0x89431e863708c6 0x1e3c437878b0e02))) (q (q (w 0x90418283370672 0xdf41df83810002 0x543e9820510d2 0x242c1a3808e80a3) (w 0x21bc6348051014f 0x90418283390f1e 0x814434837d077e 0x1952028c0150fa6)) (q (w 0x12fc25c86f7109e 0x2a2c2c083870406 0x89c1de85550c66 0xdf418283370ace) (w 0x37c163893e819f 0x249c1ef84b90cda 0x1554675863310e6 0x14545468c69047e)))) (q (q (q (w 0x21bc19c82cf011e 0x21a41be8241060a 0x1e3c00a87d3040a 0x261443f80cf077a) (w 0x144167808f0a26 0x1e3c43783b50322 0x9041828339047e 0x2a4102886906fa)) (q (w 0x21ac15c80150fa6 0x38c212888700b6 0x1b6c68880de80a3 0x21fc17086cb1022) (w 0x146c2a58985077e 0x5404785130a2a 0x23e0c3878f10de 0xa6c0c5878b19c9))) (q (q (w 0xc1419b8339011e 0x814434837d0482 0x1440c880150fa6 0x16c43580e30152) (w 0x109415c83b5110e 0x16e5b480dc80a3 0x132a047c37d066d 0x19643b289851dc2)) (q (w 0x2a633280dd0756 0x1d92067ca15113d 0x261445e86190566 0xa1c159879e81c7) (w 0xd7c10881399116 0x5e61da800106d6 0x195428386b10d01 0x16146148b8f07ce))))) (q (q (q (q (w 0x141c40840cf819e 0x2e3c1f386410caa 0x26c07d8c29027e 0x1c0018009000a) (w 0x146c32040078602 0x141c34086cb0d62 0x12a0c3c009000a 0x128c25d85450c82)) (q (w 0x2d4451c404b894a 0x18d43598549091a 0xc0028007150a 0x61c21c85e10bba) (w 0x5cc112804b0caa 0x7540ef8325019e 0xed41b5819102f2 0xae41af809b0002))) (q (q (w 0xe1808009000a 0x562002c1390001 0x3cc05640078336 0x31428a8545028a) (w 0x1b7c3828757094e 0x1acc36386cb0d5a 0x15fc510400985fa 0x243208a85097e)) (q (w 0x5cc07d8e3b000e 0x1c363400985fa 0x38c28986410e0a 0x47400083b50012) (w 0x1da003c2b902e6 0x144c004c413069e 0x16944568011017e 0x32ec00387db18c2)))) (q (q (q (w 0x6441b5800505fa 0x400a83b50006 0x474212835f0136 0x442001c2b900a2) (w 0x169445680bf0a26 0x1ecc3ae400798c2 0xacc35b82bb05ba 0x23ec18a83a5151e)) (q (w 0x1de16e81508097 0x18d2056c96d077d 0x23f42f58303095e 0x2b416782e11a3e) (w 0x209406e84a30a82 0x1524071804b00ee 0x144c28a851b0a96 0x543848007076a))) (q (q (w 0xae4000809b023a 0x129428388f48097 0x1de36388110d4e 0xa3411a891513dd) (w 0x2b615486211a1e 0x141c42883211721 0x2b440884a5184e 0x186c2ec85f9151e)) (q (w 0x67c1de863d0c7e 0x190400080070aae 0x110403b40ad8136 0x18aa03bc09b11fa) (w 0xa3408384eb0c5e 0x37463b825f106a 0xc38485410312 0xae400a8051023a))))))) (q (q (q (q (q (q (w 0xb3c4ee83be819f 0x1c71d80cf00ee 0x15342bc8be30c82 0x402580ad0916) (w 0x47400180150e12 0x1de15c805106be 0x1dc32983210985 0xd7c001804b0572)) (q (w 0x2d7c5db404b80a2 0xd7c1da804b01c6 0x144000811d0006 0xa402d8eea8097) (w 0xdac0254029804a 0xc384809b0052 0x64415c801500a2 0xacc4154003876a))) (q (q (w 0x231408e836b0097 0x541af80030fe6 0xae40288001084a 0x12e025811c8007) (w 0x543f980010426 0xae4212805106d6 0x2094159875c80b7 0xefc3198a8a80ef)) (q (w 0x128c665850f07f6 0x2b60cf8ceb0aaa 0xb7459b89b70089 0x1aec05680dd00ee) (w 0x23dc07188090e5e 0x19400a870906be 0x64467589850a2a 0x47400085530a26)))) (q (q (q (w 0xae404d83b506d6 0x7e403b4065833e 0x168c1fd40ad81c6 0x76c1df872f0c62) (w 0x3c428786a70456 0x80406e84a31996 0x38c05681ef03f2 0x33ac032835f000e)) (q (w 0x155428985150322 0x1b40cf855308aa 0x26c00083b500d6 0x5408e87090662) (w 0x27ba032c36b0572 0xba43d4812f01a6 0x80402188b1009e 0x1d8c11f81e501c6))) (q (q (w 0x40c880150e12 0xd7c1da82b9023a 0x7bc054406b81c2 0x144c57780bf01ee) (w 0xa74070876300d6 0x3742648955194a 0x1c24198809b0002 0xdac15c8015023a)) (q (w 0xf74075406b80ca 0x14a4298800f1062 0x16c035800106d6 0x2b2054c0510006) (w 0xed403580a906be 0xdac00a811d0e12 0xae402880010006 0x8646fb406b80b6))))) (q (q (q (q (w 0x202436288f3184e 0x1144d786b90d82 0x92459b8b25136e 0x2a6614801505ba) (w 0xc945698e6b0f69 0x4fc08440ad984e 0x2b405f80cd018a 0x3843b188b1009e)) (q (w 0x2a403b80dd194a 0x31a40148c2904ca 0x1941da80e30322 0x54384835f000e) (w 0x404d836b023a 0x1d8c4f740778572 0x37465280e10cca 0x1a9c10c86c48153))) (q (q (w 0x93c02286bb0d72 0xa424682dd0492 0x2a44188191002a 0x2f8c58480bf019a) (w 0x14c4294808d0aa2 0xd7c00380770a26 0x1c241b5806500d6 0x26c0008015076a)) (q (w 0x14402d811d0006 0x3ec0c840078572 0xed428984bf01c6 0xa615c811d0002) (w 0x89c35986d90b15 0x10241654065844a 0x1b5c42a80f90452 0x285c47480650e0a)))) (q (q (q (w 0x2342a886e30772 0x26c00a80290aa6 0xae406280cd05fa 0x1f6c00880088053) (w 0xa42d288ad0a26 0xbf45108cbb017e 0xed41af836b000a 0xc04d8001002a)) (q (w 0xae4028805b023a 0xc8c6304009800e 0x12bc40840298572 0xedc1c2863700cb) (w 0xfe42d0822c80d7 0x204439a86fd095e 0x23a407786cf00e6 0x2ac267806b142e))) (q (q (w 0x15f425c8a85013e 0x32ec02180fb0afe 0xbf40f781f90402 0x6441af800501c6) (w 0xed428985150a36 0x408e809b002a 0x1c00480290572 0x10e028800300b6)) (q (w 0x34440ea87050dad 0xee42618a1711d2 0xbf465d80150646 0x1ae04d8553033e) (w 0x10c035835f0009 0x47400183b50052 0x2400382b900a2 0x9c59987928007)))))) (q (q (q (q (q (w 0xdac0014005804a 0xdac05e400380a2 0x264e5811c800f 0xc3c0c0818d0685) (w 0x2a440088000804b 0xa61b6841e804f 0x2524014804b0001 0xa61b6836b076a)) (q (w 0x1ec021c4130239 0x202028c1490097 0xdac02880010022 0x191a028c0010022) (w 0x14418e88c30006 0x146014835f0002 0x2edc1a780d30689 0xacc00884e880d7))) (q (q (w 0x4014805100d6 0x47418e836b06be 0x14ac00187f08023 0x1852028c2b9002a) (w 0x4434782c51346 0x46014836b0002 0x18dc014c61b04a5 0x1ce0e3800080d7)) (q (w 0x18dc24685ff1239 0xae446940778c7a 0x2360898e048103 0x239a054c26b0e75) (w 0x17ec4234017802e 0x33e25288508157 0x23a06ec3cf126d 0x1cb4740408f860a)))) (q (q (q (w 0x3ae008835281c7 0x2192077c5210c05 0x2fdc77340f182fa 0x3e62b3838681ef) (w 0x136a07dc6690a85 0x7e40434107982e 0x42633483b0810f 0x472088c1ab105d)) (q (w 0xe5408e41398736 0x5461d6811c828b 0x4720acc39d0239 0xea408e4179873e) (w 0x4761d3811c82fb 0x20a6c14d0001 0x51c000415f82be 0x5260a48000828f))) (q (q (w 0x20a5c14b0001 0x14c4000416582ca 0x17e02f80008303 0x206cc0d90001) (w 0x34c00040d781ae 0x61e0de800081a7 0x20c5c1bb0001 0x164000418d8382)) (q (w 0x66e0d8800080b3 0x20cfc1af0001 0x14b400041ab8a4e 0x6c60e18000835f) (w 0x20d9c1b30001 0x5c4000416f82de 0x5c60a481968003 0x23320ddc0d30ef9))))) (q (q (q (q (w 0x264446a41bd95b2 0x9520e0c3f507fe 0x1df20e1c40311ae 0x10642df41c781ae) (w 0xfc4211859f0f8e 0x167c378805708d2 0x1e6c13d40578386 0x23820eac5fb1192)) (q (w 0x44c46e81d5113a 0x233418b88d90ab2 0x23640f085fb15b2 0x44c46e882700ae) (w 0x15e0e185c10386 0x17ec33784df0379 0x7940e1811311ba 0x43c46c405780ae))) (q (q (w 0x15e0e18057037b 0x4320eac1c3021d 0x2be10a877d015e 0x18b402b8c0103aa) (w 0x250202bc1c30226 0x1df2086c07b0b52 0x16405141d5829a 0x1702026c04d0936)) (q (w 0x7447040a38386 0x23a47098106803b 0x60c45541078d2e 0x15c43682ff05fa) (w 0x209c06581f9064a 0x60e02b886d0146 0x21b40df8b9501c5 0x60c3ec853700ae)))) (q (q (q (w 0xbf471d808683b7 0x21e436879b111a 0x8bc1f18bc711c1 0x209c02b886d119a) (w 0x1f6457b81db0146 0x2ec1ac40578306 0x15c0de40bb8cba 0x18d202bc8d30386)) (q (w 0xe4412940298052 0x15c07388de8307 0x413e835a81cf 0x76e02c8000837b) (w 0x1604158820910d9 0x1e6c21780ef19f2 0x77e46c83e30bee 0x22420f7c38f1305))) (q (q (w 0x56403d42018c2a 0x4541e5415982f2 0x25cc030891c840b 0x5415c42119082) (w 0x37622980dc8433 0xbf4462846d114d 0xd34385422185fe 0x5341ac42278466)) (q (w 0x12cc31442298632 0x384076895d1056 0x8d445382171666 0x30d455b422b8fe6) (w 0x20aa115c22b110e 0x34c415422f8fd2 0x175406980fc84bf 0x23843ca8b4b0906)))))))) (q (q (q (q (q (q (w 0x13c4f38003044e 0x72c03a882a81fb 0x238203ac04f09e2 0x1d603a82278022) (w 0xc1444387c91189 0x8aa13dc33b1666 0x9ea115c97302a6 0x9ee3f980ed0cc6)) (q (w 0x9f611a88a7042e 0x2ccc070825f025d 0xc44388e10f2a 0x9f402784f1045e) (w 0x8d44538233042e 0x23840c3813684fb 0x2ccc07080750006 0x85c027822f110e))) (q (q (w 0x9ec13e8235114e 0x8d4453822b12ba 0x25cc420891d042e 0x3b41318b68826f) (w 0x253c1848399114e 0x1dc44ae86610fe6 0x108c420891d0b9a 0x1d42e680fc8457)) (q (w 0x4dc11589e7110e 0x1d6420891d12e6 0x94a07ec011110d 0xd341784137869a) (w 0x341cb82530792 0x26e2115c1871376 0xbcc378422f81ca 0x2354008887a84c7)))) (q (q (q (w 0x9f600a808084f7 0xa3645383691115 0x29f214dc3131055 0x384080895d0a7a) (w 0x13ac038895c8203 0x40409781350332 0x9cc18381c880e3 0x181c1f480711252)) (q (w 0x287c10380a501aa 0x79441581f31516 0x197c02789030f8a 0x3641974071929e) (w 0x4d606a882a8203 0x1ea0e4c5fb1b81 0x5241ac427380b2 0x37641c68df0853b))) (q (q (w 0x36430c42a58d22 0xae615289728567 0xa041bd8e1106a9 0xb740a6835906ba) (w 0x1d9406a8b3903ba 0x5f414e40d58622 0xed406a861883bb 0x3541b188bc81ab)) (q (w 0xe8a06ac96f0572 0xca206ac0d50622 0x35606a83b50566 0xe441ab83b30681) (w 0x5141b488bc8503 0x5640e68c4a853b 0x35414e88d88567 0xaee0c6807a853b))))) (q (q (q (q (w 0xd42012c1390049 0x23641e183c50336 0x6341e542cf81aa 0x2364167815903ce) (w 0x6544d542cf81aa 0xda445e831100fe 0xa741e183c5013a 0x1fe16780d511b2)) (q (w 0x34ba04ec66308ed 0x3562ba82df0436 0xcba0cac3110085 0x347c088429d842a) (w 0x2b941f085510346 0xae2167cbd5091a 0x30ec07d407f80fe 0xf2a15cc0cb05fa))) (q (q (w 0x38c216bc11506a2 0x4e41e242df85aa 0x2e6456d873685c3 0xd6a174c0cb01da) (w 0x76c000807d050a 0x4443f4285889a 0xf3446c42f380fe 0xd9c43f42f385e6)) (q (w 0x22f4152897300fe 0x5240de407f85e6 0x5b40a6891a837b 0x14ca152c05902ea) (w 0x5b41ac846f0896 0xbfe0a2835685e7 0x454180c1450789 0xc860088056862f)))) (q (q (q (w 0xc84191c01111bd 0x233c1b788de8643 0xc8619080bd011a 0x1a0c15a851301c5) (w 0x6fc03f88dd03f2 0x19ec0184329904e 0x1a2c25b83e70cf2 0x3fc3be40319a26)) (q (w 0xaf403d40ff8462 0x186c129849f0326 0x1214213841d0c6a 0x13c459781310ac6) (w 0x15843be4193919a 0x233427880ff0326 0x24430e89288327 0x1640c9856714c2))) (q (q (w 0x1484343817502de 0x6fc01885130a32 0xcf433188c90f36 0x13c407f888d18de) (w 0x17dc43680d9119a 0x2374040807f03be 0x24641383210652 0x144c27888631341)) (q (w 0x23740ef82b5119a 0x784040807f037e 0x5d2048c8270122 0x9c0ee804304e6) (w 0xd8c05f8513199e 0xf8c217873d15b2 0x1fc2fb801110e6 0x6540ee807a81ff)))))) (q (q (q (q (w 0x346432188b10327 0x144c0ba836300b2 0x3fc06c8bd9056a 0x218c31f40ff80fe) (w 0x17dc16e82b50a26 0x6ac0d78a2e832b 0xaf604880110463 0x5bc109814d0ef5)) (q (w 0x4434181bf057a 0x34c3bd42138122 0x2440088213057b 0x3645ec81948427) (w 0x64407f84f10426 0x3fe03f8091037e 0xac435286ef0405 0x16042b880190ad6))) (q (q (w 0x6561f18dc10b0e 0x16432489c102e9 0x3c5418881930b06 0x3645ec80d90d06) (w 0x3fc47881bf1bbe 0xdbc040809100fe 0x15c46f40918122 0x80e00880bc81ff)) (q (w 0x24446785371305 0x244008801c8427 0x100424282a28563 0x130423885b30a26) (w 0x16145c782170aca 0xf8c4b88ad30492 0x79414d832c8547 0x175c48e82a30643)))) (q (q (q (w 0xb7403f866b037e 0x311476942a381b2 0xf9c1f4824f0c7e 0x20aa194c2dd0b0e) (w 0xcc0b78131016a 0xb740df824f0716 0xa8c278832101b2 0x64429b888701b2)) (q (w 0xac40488213003a 0x14dc42040b58102 0x2d604880b50427 0xa8e03f85fb0421) (w 0x45c15184070651 0x103c03f85fb03ea 0x2d404888e112fe 0x244109853700fe))) (q (q (w 0x1fc408982028123 0x24404080ff002a 0x7e40348080816b 0xa64363406980fe) (w 0x49c663807b0076 0x1540cc81b30362 0x24a438c83730696 0x30a440484bf0e82)) (w 0x31bc0778dd11bb6 0x17dc01885190a26 0x77 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,120957017735308),(1,98964167467073),(2,12214247431),(3,98964100096045),(4,1581239),(5,14942159955973048942596),(6,106115154387097),(7,14631403667),(8,532533),(9,8449514115398290841644),(10,5704785945),(11,25390246441303525526994953),(14,864759304619032620),(15,136351723749416),(16,508967238280519721),(17,136901345738792),(18,12953510069),(19,810746349486055489),(20,104461188825168),(21,10201743425),(22,11879669805),(23,1482836),(24,2535568626033715974153990346014764),(26,1482864),(27,138555109081153),(29,931850836005115865577339023636347111240363052162821070854),(30,71333633962277180995166252),(31,138550613057660),(33,102816284008492),(34,9740205143287027277828),(35,9740205152083120300036),(37,842270997457535020),(38,60755016450745369478561836),(40,1139547057247420481),(41,109962438246537),(42,8117405149934025383977),(43,16711680064),(44,9731940396),(45,1135006070264832065),(46,71637304308223793420697673),(47,13758472236),(48,3984951630217771065385),(49,9335115397541893799956),(50,160631722050744379929568263652048187293702),(52,8412580057463044513817),(53,104461188825136),(55,968389382096076896),(56,2810167512115074490781322764401623264857432119),(57,11678261344),(58,76166901973243554691612712),(59,76169705842318359369482285),(60,102816418258996),(61,11678236816),(62,106115691405456),(63,1867876),(64,1572948),(66,16118755594000350341136228266096590852),(67,31905163743075393262925651955765551128),(69,158470229188258412396575653894),(70,99516070953004),(71,531460494117494822),(72,1026926279432282208),(73,864790092890767405),(77,974901),(78,4464503909245218242585),(79,508966135212187695),(81,2039977),(83,1260124147399731786820109665838707745134665734),(84,4132534598803600629813),(85,508962287793905709),(86,17614319707706164233921212340219576326),(87,4624864813922701154585361135435821),(89,125906363785318),(90,8412580081107041255468),(91,963873136809689239),(92,10268876884),(93,1017931176282120370),(94,12080578612),(99,247727119315181573),(100,454910294024724485),(103,53332421550148),(104,131403519107230),(105,10268876947),(106,10322970440753112755363627073685536117143944347652),(107,12147925139),(108,12147957909),(109,1031424931324436582),(110,32039855012067844601454596),(111,4353913542086423437362),(113,76170444067893169862737973),(114,34156250040720328659148841),(115,138551350525993),(116,202684525636165649),(117,58032608634454771620978713),(119,68726255427661),(120,47832447066143),(122,117660630319190),(123,118781315506010375827144708),(124,59380540940293),(125,1764780107087473812536668566265862),(126,138550545711169),(127,12885884992),(128,12148048025),(129,57430876338236701049978920),(131,130679396326815999583879968109659703869444),(132,16949421726364764853336067889973862406),(133,8154023897059201384501),(134,574464933171080219927644454956),(135,16711983206),(136,153824579249678427667114567033353440198662),(137,16711589932),(138,12953329760),(140,16980353120),(141,12913157748044910034974),(142,12819325103),(143,972888031169224800),(144,563012083009724501),(145,1460447394036899638902293786656772),(148,815235654992273452),(149,1044961022799282322),(150,4353868501140803870751),(153,307042076882518959892279607340),(154,1135006622168555644),(155,12752117862),(156,12953575607),(157,4612194978516494032937),(158,61026049794084),(159,2048763558447101491265794411118596),(160,688180),(161,109964048924744),(162,12953575611),(163,10671579283),(164,12550660251),(165,14698143899),(166,12550627475),(167,33551602663442038795665414),(168,12819292319),(169,968384432145899622),(170,8032114009535237776278403963666438),(171,13356163251),(172,12953575568),(173,106115422937257),(174,454892702778204165),(175,10805797005),(176,435803255473469442647319289900),(177,7416352313939464454240),(178,14832328845),(179,68725584338964),(180,105564390883353),(181,792727003912568876),(182,87971266199692),(183,120957017735316),(184,855786744276312214),(185,52230493741087),(186,120957017686156),(188,12953575583),(189,279253417023774751),(190,12819325087),(192,16980353229),(193,15973441719),(195,12953329817),(197,10805780625),(198,12953329809),(199,9335083949869669720108),(200,1572976),(201,842272648067153964),(202,17946626689321232652183372601456132102),(205,12953329823),(207,10805829785),(208,864793391425650733),(210,138551351525421),(211,247727119315263513),(213,14832853088),(214,34156139337729092104691729),(215,14832738400),(216,10805715040),(218,508967233783996425),(219,1116992225336828024),(220,106113677910112),(221,105563385143360),(222,66497930683823062074515500),(223,10805780576),(224,4077257088502414569080298731397145),(225,103),(226,574472490470229905403309121589),(227,105565264191552),(228,4169419070954866581524),(229,106113677860960),(230,106113677795424),(231,917544),(232,16711581748),(233,92363339210797),(234,105565666893888),(235,102816082649132),(236,88255274428408691668852740),(237,990879889287684140),(238,12550815903),(239,68915855830770248959205440),(240,8412580081103282741285),(241,12550856854),(243,106114751537196),(245,9334538945585683398681),(247,1135043458022441005),(249,99517145063468),(256,119860459208856),(257,12080578625),(258,12953452640),(259,58830650449956),(260,815210912960651337),(261,97318121644076),(262,1135043458425487424),(264,623990695951003994810305126445),(266,125355601207341),(268,532505),(270,53332488216599),(272,76169447840110603485487155),(273,90552633021741463960893533676520913425216325118115844),(275,138551351017525),(276,12752216211),(277,869295343665283174),(278,10847144907794660253730),(279,4169423583349311905833),(280,121508115251252),(281,96218610196582),(282,100616656707686),(283,8781695138456392818790),(284,100067035119783),(285,95668787273831),(286,106113140523052),(288,100067638714487),(289,1135012671293653037),(290,1139541013222342803),(291,1067479020398837804),(293,139104127590444),(296,1532048),(297,1949886),(298,190),(299,1679506),(301,810740851927334964),(302,1117020815994978407),(303,138548733976700),(304,58830650449961),(305,76170886956408315099004973),(306,30528955996465790372315142),(307,124259512262803),(308,91818415169572),(309,1384560),(310,11678343213),(312,105556404969513),(313,95668115972140),(317,117660630548566),(318,12885434393),(319,436879402505281556),(320,102816619577389),(321,76168968220261083785830408),(322,71636972365953644620939308),(323,105565331324982),(324,623986463529971650451793682472),(325,130304007315500),(326,1135009372893003821),(327,138545981726765),(328,1062946280492531756),(329,1062946280492335148),(330,121509256011858),(331,1062946280089681964),(333,138550613270652),(334,1026920232118288429),(335,62129655382063),(336,508962286250303526),(338,76169226438662519350108204),(342,477895938183556624260329283628),(343,963870381452763159),(345,106115691257952),(346,563012082607030308),(348,215427258944540923551386116102),(349,106114550341790),(350,98966315376692),(351,8449577170191993077862),(352,869295344537821337),(354,139104127393836),(355,1182078346846480990967247469579196805022875654),(356,508967237810774061),(357,164713615153442403996075804781166853144580),(359,84566322315234086438698730537833740472376602552115206),(361,130307497500716),(363,106113476067372),(364,508966138030694417),(365,1761491),(367,1260139121817718277025936479099335716674519044),(368,12953510048),(369,158471136067117589551607054342),(370,4169419070403902808105),(371,81919321194564),(372,36573585103552732704710681),(373,106114751782956),(374,9298154414232459747392),(375,106114751733804),(376,797232802831663149),(377,623988579961970375922275221601),(379,477901076893251419556918919212),(383,106115422896298),(384,12953542816),(388,138551351246972),(389,8744788135111842758700),(390,36574175471429481541214244),(395,12953542752),(397,1139530564975902900),(401,136352327729205),(403,109961363914817),(405,63),(409,382836206574133256),(410,69218419556781605782618156),(414,4612194980716322562053),(422,16040452198),(424,106114751643692),(443,906206264896276632062570922030),(444,869299193029853228),(449,1017922379182293094),(453,14832074848),(454,16980353243),(456,12819325111),(457,1728658),(464,102262634881069),(471,15973490875),(473,11476983853),(477,106115624149036),(486,1581243),(488,12953395353),(489,10201096245),(490,55530773651492),(491,1613970),(492,1630354),(493,1044953874295832712),(501,97926090784102505085403161),(502,11953940561512800755716),(503,4612217497065729179698),(504,13691846853),(505,1794194),(507,1031423832416747564),(509,179227241021511),(510,179227241136199),(511,118210990497894),(512,14362935495),(513,238),(514,8781668110260619231334),(518,1031427131152957484),(519,4169419077002918731817),(522,360328107062009881),(527,138548666662977),(528,1532087),(529,15369789542),(530,12080619585),(533,138551350435885),(538,1783494180170465346),(541,99516003393560),(543,1139472834641862704),(545,138550545227821),(547,100617462030380),(550,14698373275),(556,1135012669414613016),(561,1139536611148349484),(562,1071984269831225446),(565,13423386765),(568,1044959371652808806),(570,4612194980717128228937),(572,110620881945343517501292590),(574,252565762612883706233334513673),(575,1071984269830963302),(577,106114751733918),(579,1031434278112927846),(588,114912723607648),(589,114912455172192),(596,35666890761363059643064389),(603,68726658211932),(606,1071980969417031782),(614,2292174755704602402217194485432326),(616,128108474212454),(617,4353854987593880887321),(618,864790644257366080),(619,7416487439517048553536),(624,128106594902118),(625,119311441666144),(628,1458322),(630,563017031214702669),(631,136903761928288),(632,119310501748832),(635,1117012018962432097),(637,62129789599789),(641,12953510057),(642,4612194978517299175441),(648,102262970974261),(657,529896369865607174181993488409),(661,139098422247448),(665,1135028616763637857),(667,2072672),(668,8707894637618642337836),(671,19607451722954899014019324377672318980),(674,1576312102422495262),(685,6277849672538466978469451492329212394730914733227169248624646),(686,120960775880800),(687,120960239009888),(688,968384431072108646),(694,9335083936124767092780),(695,8707894634869057962028),(696,59380809375812),(697,2393487760056462351299445629517828),(699,128108473950310),(708,48362678154879237913763893),(710,20771236202649517957442891528949252100),(711,990902431893364832),(713,1031432078149599276),(717,10967246628987793886212243917952385028),(718,247724370804678691),(722,6174711875),(723,1062975417483051052),(724,97318121750572),(727,1135006073418686504),(728,1031442525658071142),(730,70126146655397089462788144),(732,1139536613565079654),(734,71938502750000860926165094),(735,8560307172580884021350),(737,1062977070777794662),(738,8781695138458540515430),(740,2535581007851886594623714654994436),(743,62129654997009),(751,136351589761144),(753,79791760641907464358526992),(755,508935897971236902),(760,138550545178669),(762,1031433177661751398),(768,508931499656159237),(772,1117018610058854465),(773,100617461989524),(775,110511187435616),(778,119860458881089),(779,9335119974268372779052),(787,1648378493627318318),(788,968389382095683686),(796,12147179544),(800,508960090381361169),(802,968384433085423718),(822,7933005282983690838118),(826,688330328327437770552456183826),(843,163424709612943488351884935172),(854,14647012050793696116740),(856,1806001730732261442),(862,3252489),(863,3318025),(866,1751925545827958790),(867,1765436344710070278),(881,35666890761348763844231199),(882,125906229436460),(886,3350817),(889,3252517),(890,1062975417483559014),(897,139104060178496),(898,973048679308403792887886921734),(900,139100503080984),(901,1071982616738316390),(909,106113610014769),(912,131403518713964),(915,4612140928722553569305),(916,741812408284137754495781549230641761375462123767396229126),(920,3252551),(921,2875719),(926,486444291267928132),(930,247727119315140613),(931,6752323570481449033864),(933,1769972933713297474),(935,117655663714311),(940,436884901674221599),(942,11275485224),(953,2251609940123707495251472887627780),(956,1196116),(957,12080791604),(958,12886097984),(964,83419276146178875927494674),(965,4353931536691911606319),(974,1031432078150107238),(976,240188780772613882345525805062),(977,414377898519330841),(979,1031433178601300070),(986,1783483732595408962),(987,8117436684474580942892),(991,941321049180839977),(993,869297543762411673),(1008,163424709428498565612926271492),(1009,1044961021054591140),(1012,1031423831812808851),(1028,118781131196211020866011172),(1032,262470491963644309505084358662),(1034,563012081197359145),(1045,16912629884),(1048,119860459012136),(1053,12282405017),(1057,68726725288027),(1061,54407860475112470654386221),(1065,18777434771307309832073100795773583364),(1066,14462684238689358585862),(1069,19345137664821423367127046),(1071,3006729),(1072,8006792250477536354356),(1075,810731501515186228),(1082,163424709428498568361369796612),(1096,119860459208768),(1097,125908175700070),(1098,8117504251668567629920),(1102,16980410413),(1104,62129789313061),(1111,18777576772945426987448546528529203206),(1121,12483231802),(1125,14631403604),(1138,563012083210649645),(1140,34088551882774),(1151,2535581004224924668349536939442182),(1154,125905424130092),(1158,14499438109751106387972),(1160,1764733062343260568157081175195652),(1162,100616455266451),(1163,4612194980717128228917),(1167,508966138030661649),(1169,4169428086949006385193),(1172,262470491963644302907209203716),(1173,14610330273066020192322),(1174,117657945423937),(1176,14631403719),(1177,12214255668),(1178,1463728159052103746),(1180,136354073247864),(1188,138551351525429),(1195,563006585048506404),(1197,104463805661208),(1203,139104864895072),(1218,139103590645804),(1222,508963389318815791),(1225,391858252256043033),(1226,1071980962973802535),(1227,12147916858),(1228,1134990673343520792),(1229,8781618563517690724451),(1231,3800484178484351311913),(1232,508962288599146537),(1234,69219341984063878125723757),(1238,114359947493469),(1240,12148162581),(1241,8560320664682497744916),(1242,725141668923932745),(1243,454910295165706245),(1244,508967237810757673),(1246,3763523139640452431888),(1247,2292070756348705861980943829630982),(1251,16980418604),(1256,2072685),(1271,12483444794),(1281,12147957907),(1282,136902687924377),(1285,47834460618772),(1289,563017030879158357),(1291,34088551882790),(1296,30240126828564),(1320,531472589483319315),(1321,50583374045252),(1333,138550947881005),(1338,16980344941),(1342,531476438915391510),(1346,508966138030858257),(1349,59380540940324),(1356,9335169524312118607992),(1362,463901001410486308),(1363,64874877435911),(1367,508960089106333704),(1368,67627213692964),(1369,328785314464317460),(1379,328785314934104084),(1386,508963389520125997),(1388,486444290798067748),(1390,486445391383535689),(1394,508960090381426720),(1395,508960089106317320),(1397,125906229543081),(1399,50583374045204),(1400,119860459159610),(1402,563009333827960868),(1403,16711753881),(1408,391847256133091353),(1411,1076422440597069897),(1413,454893802491289620),(1417,563009333223923732),(1431,117659959255191),(1432,436889300727308305),(1433,30240126844950),(1436,102816485245076),(1446,391843405828882440),(1447,680108418610380838),(1448,3252549),(1449,14351864145614343290884),(1451,531478088451285062),(1458,508966138030923824),(1460,531472590490353686),(1461,67626139820100),(1462,100066833784879),(1463,62870636635070971071570060),(1465,4169419077551936512045),(1469,508963389520060457),(1479,454910297178931221),(1486,4169459609948582846505),(1488,119860459274312),(1489,124258908332213),(1490,117659958976631),(1494,4169401049959085973529),(1514,4169401049958951755801),(1515,4169419070954866581540),(1519,136351589769336),(1521,50583239565331),(1529,382835108740366361),(1530,531481387657117734),(1534,4169419077551936348201),(1536,12282405028),(1539,508967237542551600),(1543,7896030720147173081237),(1544,486444291670253609),(1545,9335083946572611223604),(1556,62129588445220),(1557,98966449619093),(1570,62129654865929),(1580,1031426580591648813),(1585,121501874036756),(1591,59380406231075),(1592,16980484301),(1595,508942496181854240),(1601,12282405012),(1607,153826074712310752356334116195437035700228),(1626,138553096503420),(1652,508936997617082376),(1653,508960090515644448),(1654,436879402505281544),(1660,68725584339012),(1666,124259512311955),(1673,563009333827960900),(1676,12148170810),(1691,118780098020886115820675078),(1692,531457195313979417),(1696,531457195314110505),(1699,436871705521209361),(1701,8560081976655388672039),(1703,3209981194294838632456),(1707,59380406312996),(1708,486444290798026772),(1709,1139541012685062184),(1712,69219341839917901845012500),(1716,105565264437312),(1718,102262970679349),(1725,1076429038002413616),(1730,138550948036661),(1737,1135033010379825176),(1760,486444290798067732),(1763,12215296054),(1766,6678284364016685686869),(1767,50583239335955),(1768,454910294360268805),(1769,486444288650280980),(1771,12550840468),(1772,2072781),(1776,1135012671294603304),(1785,1135012671427887157),(1787,118780356360881986638880774),(1790,2072660),(1792,623986464673543693777091616793),(1793,76169705891856856027668516),(1794,136351589802104),(1802,531454995149824019),(1808,105565264224320),(1814,486444288650321940),(1841,508960089911697440),(1850,16980115520),(1853,14631403698),(1858,99517144924204),(1859,139104865722488),(1874,138550613147772),(1883,109963310735432),(1885,508967237810921517),(1887,100067706175542),(1889,8117409664529306124340),(1893,7248584771),(1898,130307430383661),(1904,121509256028245),(1909,92366560567303),(1913,1338767792904755858476653420265476),(1918,64878099054599),(1919,837761898056785960),(1929,12147957818),(1930,1135009371953569832)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478455 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xec0f284d5065d 0x21b43ec88c90f36 0x2d446e80690102 0x238404887d900fe) (w 0x6bc30a403b8a6e 0x2c401540698356 0x6c403481db02ea 0x1f5c188819300b2)) (q (w 0xc2400887d306c6 0x1fca034c0150a56 0x1a404040b18a56 0xdbc01dc0910076) (w 0x3fc29b841f01fe 0x1f842ad40698122 0x92409e82610ae6 0x374433180e90b3a))) (q (q (w 0xad45588d5701ca 0x7d447286051516 0x9c446e840f016b 0x1a401d88c90f36) (w 0x1a604887d900fe 0x1a4074c53711c1 0xdbc13e80b080d3 0xee03480910076)) (q (w 0x244034c1690f9d 0x17a4716403b8076 0xdda031c1f900c6 0x1db402280670112) (w 0x54403d40898d76 0x100c12a860f069a 0x5a600881d08123 0x6ce0df81bb02dd)))) (q (q (q (w 0x6ee04d831f07dd 0x2c4c6ac857d0972 0x6cc3ec80cb0e4e 0xbb41b388ab03aa) (w 0x17dc040868310da 0x3640b141b381fe 0x71c74241d1837e 0x6ce01d807f0366)) (q (w 0x1cf467c85210329 0xc440c941d587c6 0x6ce0d988dc8327 0x72109c1bf01c5) (w 0x77c46e401d8366 0x23340e880928367 0x3a401d801d0366 0x7fc2c640938102))) (q (q (w 0x2b646e0873d0b02 0x3a41f1860519f2 0x6c408f40e98f36 0x47c12881a0823f) (w 0x26b4345411f89c6 0x1ec32681b10936 0xdec08e817d1602 0x18141b488ab04aa)) (q (w 0x2334470811f11aa 0x1f64446808101d2 0x14dc03f801d0126 0x7b433c89288127) (w 0x2bd425b868b07d2 0x3bc3028dcf0e7a 0xc3c14081a481d3 0x24c00e837110da))))) (q (q (q (q (w 0x2dba00ec53711c2 0x16a403d80590936 0x10e0df81dd0086 0x21ac0ea8873004e) (w 0x3b2c1b180110f1e 0x402049c5f7047e 0x774025411f83e6 0x47c049826a8097)) (q (w 0x3f608f80fc8127 0x132049c0810126 0xc9c0c981b10416 0xd8c0ea87d30fae) (w 0x1f6c11f85f70022 0x9ac00a80b10efe 0xec00e80930102 0xdbc00e409380fe))) (q (q (w 0x6861b5824282fb 0x6c613585fb0411 0x6c448e81bf02c5 0xec0be81a1026a) (w 0x24c040807f003a 0x541b780b08077 0x7401d80810126 0x4412d401d8a6e)) (q (w 0x24e1e685108077 0x236089808d0fe1 0x95400e817905ad 0x24e04980bc826b) (w 0x4d400e83170741 0xda47014163817a 0x19c42fd88c309de 0x8c01a831703ea)))) (q (q (q (w 0x36414e4179805e 0x5e41e681ee82fb 0x4d400e807f02c6 0x5e600488a682c7) (w 0x1ae1e382c300d5 0xdc40be836910d5 0x1f5a0d0c01d028a 0x740a281a106d2)) (q (w 0x144c3df88948343 0x21cc44181f5056a 0x741b8814100c2 0x6c60be807f0c0a) (w 0x93c130833d0111 0x181415a85191012 0xb0c55287ef03ea 0x18143f28061078e))) (q (q (w 0x6c43ed811503ea 0x1fc09a801d0342 0x5f41b8882080c3 0x18609a80610f9e) (w 0xe2c2c78211129d 0x25fc03f801d0bf6 0x18603081350162 0x94a044c23d0039)) (q (w 0x68616187ef1af6 0x6840d8c115078d 0x1fc04487d50272 0xb02044c061003a) (w 0xd44175822b0476 0x72c09c83c903ce 0x7404480b1114e 0x4e4146408980c2)))))) (q (q (q (q (q (w 0x224030801d028a 0x740e583c48343 0x943e941a18342 0x740d087d506e2) (w 0x1840bc808900c2 0xd44414061803a 0x222c05a82e48113 0x51409c88ad0f2e)) (q (w 0x94c1b482d5076a 0x22205ac9b90c36 0x7403f80b506e2 0x2d609a806102c6) (w 0x741b483cd1049 0x253a05ac135016a 0xc142b981fb0192 0x5140ac88c50106))) (q (q (w 0x954331890306f6 0x210403f801d114e 0x240308163016a 0x6e40684061803a) (w 0x231205ac3c50786 0xbbc0d840d186ca 0x741598060826b 0x30ac0ba406184aa)) (q (w 0x2d4129413983b6 0x376476a81e6816b 0x5640e6868f0796 0x76030801d016a) (w 0x15a030c0e7104d 0x44106405782d2 0x16c05e405780ae 0x15e00e805710da)))) (q (q (q (w 0xdbc1848af71239 0x8c089803517fa 0x154c0c48c76816b 0x178c154881110aa) (w 0x18dc21a874b0d7a 0x12dc50988430c82 0x17dc0778eeb0b4a 0x39e16e851d08ea)) (q (w 0xc2406c82a50325 0x3504053833881df 0x31dc07788c5060a 0x198c48187c505ba) (w 0x29e453832b0102 0x81c542813d029d 0x17ec75d81f5133e 0x229c4c18759014e))) (q (q (w 0x20416e80e70f8a 0x1d7205ac061016a 0x64c02c816d029a 0x1f3c1b780d91e2a) (w 0x15c03080b51082 0x15c01a807f003a 0x2d6008806080af 0x182a073c0e70069)) (q (w 0x39c18480d9042a 0x1fc05a80bd011a 0x15c0308081003a 0x39e0738002816b) (w 0x20ac3a382691229 0x39c184810103ca 0x7403f80b50006 0x2d602b80610102))))) (q (q (q (q (w 0x40a073c0230b5d 0xc1b78eff0722 0x21043e780e7003e 0x15c030801d016a) (w 0x186c4dc8034803f 0x4404680bc80af 0x6441958c76816b 0x7c03080e78332)) (q (w 0x40e0c5804a81df 0x40a089c18314d5 0xdbc1b188250622 0x1f3c41388411bc2) (w 0xfaa00fc01f01de 0x160c28f8569126a 0x3be4218af50b0e 0x155c25b80dd1a25))) (q (q (w 0x9f403040dd9086 0x55446e401f803e 0x19d41ba821f025a 0x15a436b87170446) (w 0x160c382800b0d5a 0x21c04d88c918de 0x13041f382fd04ca 0x2c2c062813f171e)) (q (w 0x26dc3cd81f9111a 0x1c0a030c0ff10da 0x1a0c03080878bd2 0x2d5c32288d480c3) (w 0x37dc494872f07f6 0xf9c25f8569018a 0x31bc2c385831c5a 0x233404d88c91516)))) (q (q (q (w 0x26dc3cd81f904ca 0x1843ec89d110da 0x88c46a40618102 0x23341f383e90ac2) (w 0x1e6c56c8c6f0b0e 0x21c05280ff1192 0x1df40f2830d1852 0x364641888d065a)) (q (w 0x2046b480ff11ba 0x7c00e807f00c2 0xb7c46e40618fb2 0x31404388c90f36) (w 0x21b44db888d1616 0x21b41b288ab0842 0x135c25e40a59bfa 0x87c249861b058e))) (q (q (w 0xa844d089b9042e 0x233413088c90f36 0x30441ea85650c9e 0x17ec4d08b7b17ae) (w 0x223446e812d85ca 0x78405280d91906 0x7c00e807f00c2 0xc10140618fb2)) (q (w 0x4a2052c01d00c2 0x1a446ec838d001e 0x3e052801f003a 0x10ea015c0d70055) (w 0x22740528061001e 0x30a40a7400f803e 0x198c55387590f16 0x3aec1688d5701ca))))))) (q (q (q (q (q (q (w 0x17ec54281f51516 0x3c13e80fe80c3 0x30a428d80ac814b 0x2b60fc87a30196) (w 0x1a44347838d0c2d 0x3c13e801f0253 0x58e13e88dc827f 0x17ec31b812d01c9)) (q (w 0x7d416a806116f6 0x18e065806280c3 0x29409f806102c5 0x3e00e807f001e) (w 0x7c3478d5b0d21 0x1e2c0a7400f801e 0x17dc4648030803f 0x9ac28e807f122e))) (q (q (w 0x238400e800f0102 0x16a030c0b50063 0x17dc02dc0811b9a 0xc400e807f00c2) (w 0x12a030c00f04d6 0x34c18c8103054a 0x3f43f940a59056 0x9f4018800f00c2)) (q (w 0x150453e40318062 0x71c1974061843a 0x34e73a8030816b 0x3f60cf814b02dd) (w 0x802081c01101a5 0x40c05e412d871a 0xac59c408d811a 0x1cf428d81948207)))) (q (q (q (w 0xff209fc3e3019e 0x1a54398851314a6 0x104409f85e91256 0x4fe1f1848d019e) (w 0x3bca0a5c4b10c51 0x1ca46ac85870032 0x24b425180f301be 0x17a416282010296)) (q (w 0x23c001831d0102 0xc141be833901c2 0x60409640198cc6 0x4fc3ef80190d2a) (w 0x1f6c3bf81030fae 0x23400181f3023e 0x8fc00e807f0102 0x70c01880d3001e))) (q (q (w 0xea00cc0d304fa 0x111c499403b823e 0x28c01d8051063a 0x640698031001e) (w 0xa624680288033 0x66007801904d5 0x29aa018c0ff0886 0x281475b403b9bae)) (q (w 0x6406c803a811b 0x544cc803101fe 0xc607f80190102 0xee1ae811d04d9) (w 0x23841b88e2110d9 0x16e2fd805a811f 0x161c0a9872912b9 0xcbc0f28071040e))))) (q (q (q (q (w 0x240c3e280d90bf6 0x229a038cb73123a 0x3aec30d80710226 0xdac121808100b6) (w 0x6403f800f011e 0x3a2018c01d0062 0x1fc040805b8a3a 0x23843ec88c90f36)) (q (w 0x1c6018801d0032 0xc4038836f083d 0xc6007826b0032 0x1e07f80070031) (w 0x2040f28bd70119 0x1fc06c8e05065e 0x1c413e843a80e3 0x3c07f8007006a))) (q (q (w 0xc00e40078032 0xd847894071800e 0x88a046c01900e2 0x11fa047ca21018a) (w 0x223411a82590e42 0x15ac33688d5011e 0xf7c1f383e90aca 0x2ac614858309c2)) (q (w 0x2f5c466804f15aa 0x7404088dd0bf6 0x3c464879b000e 0x64046886d03fa) (w 0x2360468e2100fe 0x23e23c885f008d 0x20400a83610c71 0x7aa038c01900e2)))) (q (q (q (w 0x1fc0fe88dd0bf6 0x1c43ec80310032 0x9fc0914031811a 0x1b1c0238cec8147) (w 0x11e0518d370d76 0x2234051c98d10a6 0x7b40ff82d91802 0x159c2c18add03ca)) (q (w 0x1f64464879b047e 0xb2434b40ab8bf6 0x119410b861b0676 0x15ac27081c108e2) (w 0x160c06488cd0aca 0x17ec4648d5717ae 0x71c19640c98cc6 0xa64164861b0b7a))) (q (q (w 0x34c34b804681a7 0x1e6c11f88cd0382 0xb6433183311192 0x146c49440478bf6) (w 0x33c39e85710186 0x7fc02383e30392 0xb6406481e503da 0x11e2fd88c90f36)) (q (w 0x223464180af1801 0x7403f80ab008e 0x1f640038019001e 0xc443688dd011a) (w 0xf44003c08100e2 0x228c054894a801f 0x61c03f888305c2 0x2b544254019800e)))))) (q (q (q (q (q (w 0x3c03f80190bf6 0x64007817c8033 0x6630d83ae801f 0x25fa011c023107d) (w 0xc60fa8b7b12ae 0x1c05e83cd0741 0x1c656a81ce808f 0x7b40a08add0145)) (q (w 0x17ec54582d901f2 0x20842818869039e 0x1c43c7886f0fa6 0x1fc007801d0ace) (w 0x3c3f74071800e 0x37f2046c07f15aa 0x18e03f808d00c6 0x1c40318b7b1105))) (q (q (w 0x2b54147406380fe 0x159c23a80a280e3 0x49428f8016811b 0x3dc36340a381ba) (w 0x352c5fa40a990b6 0xcc203840b04ba 0x67467684830146 0x214c04680a902ee)) (q (w 0x19ac00383b5131a 0x159c2c0801d0cbe 0x21a4051c1cf00fe 0x20840e782d902b6) (w 0x7d40f681ff10d6 0x18144ab836903ca 0x1e3c43787d3110e 0x1fc023806300e2)))) (q (q (q (w 0x18e0078007003a 0xf0c1e5818d02b1 0x5640cd83c480e3 0x1c417a84830157) (w 0x371a011c023015f 0x8c01a80251246 0x8e03f800700c6 0x17ec54581e51d49)) (q (w 0x3266e687e48187 0x3bf404680a31065 0x197c0648ecb0ace 0x23603f801d039e) (w 0x3734499815b116d 0x373441940a3863a 0xb6404680a30193 0xda40f281ed03fe))) (q (q (w 0x73c2fd80c312ae 0x1c0078063113a 0xc400e802300fe 0x2312007c07f113a) (w 0xdc42f888410f86 0x8e0038187113a 0x1a5c37e822d1665 0x3042b5809f0016)) (q (w 0x5742c182d9114e 0x884462815b1ba6 0x240c42087f30be2 0x73c1b885fb0f8a) (w 0x7f40078007003a 0x2e011889d00fe 0xb9406680c505bd 0x25fc2fd822f1442))))) (q (q (q (q (w 0x240c3e281fd022e 0x2b4172402386e2 0x8c3f9897f045e 0x2c1b887c51206) (w 0x227403f800f003a 0x21ac0a2806a8017 0x8e302818706d2 0xf1c018c19b0575)) (q (w 0x4dc30d88e50586 0x3ba031c145075e 0x2284035caf50a9e 0x1b1a046c6050c6a) (w 0x13b43a5819d053e 0x2ac410380ef00d6 0x16c30282d91086 0x33b400b808e80d7))) (q (q (w 0x18fc24586970152 0xaa470a8c8e802f 0x18fc245801700da 0x1ac0f681ff04ea) (w 0xb644218369011a 0x904014805b0c0a 0x21ac0a2815b10d2 0xed401187d306d2)) (q (w 0x2084302886f0f1e 0x221c03f80071106 0x74023800b113a 0x8417280e4802f) (w 0x7d430282b50a3a 0x221c00b88830043 0x3c00e807f113a 0x2bc003400b8016)))) (q (q (q (w 0x210430280c8802f 0x7403f889d002e 0xd400540178016 0x8fc0be800a8047) (w 0x266c2c14047802e 0x3ec10b805712ba 0x1fcc4538d570492 0x7d43e28903129e)) (q (w 0x15e20382d50bf6 0x227402b8331045d 0x1fc00b800f008e 0x2472005c00b0046) (w 0x1fc005889d17fa 0x8400e8023002e 0x1fc00e80170046 0x2ac1a8400b801e))) (q (q (w 0x1c007c07103ce 0x20c04240078016 0xdec0ac8a1711d2 0x162200bc2550017) (w 0xdec0ac804904be 0x221c0068379114e 0x26417b400d830e 0xf2c0a28159012a)) (q (w 0x760f982ef0776 0xd6a010c03f0fe5 0x2f7c2ef402382be 0x1ec0eb835a808f) (w 0x31142e781268093 0x1de202bc09f020e 0x1ae0b7805b829a 0xc6a036c1bd06a1)))))))) (q (q (q (q (q (q (q (w 0xc92038c691071a 0xa4a03fc303018a 0x1f403d81d70046 0x8e0cd818d06a2) (w 0x21aa042c579000d 0x1d5408d408d879a 0xff44de87310346 0x186c4ca824c811f)) (q (w 0x247403b8041175a 0x1de00382d50846 0x15dc10787e90255 0x209a04ac0070846) (w 0x83c00340999e2a 0x2ae2cc80068147 0x1a056c591000d 0x2141f640af85a6))) (q (q (w 0x30e2ca80068183 0x762062c335000d 0x2bac00340c9810a 0x34e2da8006819f) (w 0x1a06ecc59000d 0x358400340df9532 0x3a64d9800681cb 0x1a077c40d000d)) (q (w 0x364c00340f39826 0x3e6304800681ef 0x1a07fc79d000d 0xafc00341038b62) (w 0x44e2688006820f 0x1a08dc5f5000d 0x170c003411d8fc6 0x48e2118006823f)))) (q (q (q (w 0x1a093c6f5000d 0x1c2c003412b8f4e 0x4fe2bb8006825b 0x1a087c10f000d) (w 0x36c00341418b72 0x53e29c800681b7 0x1a0a9c9c7000d 0x224c003415b8fd2)) (q (w 0x57e122800682bb 0x1a0b1c30b000d 0x164c0034169890e 0x5e64c2800682ef) (w 0x4ca0bec9a5000d 0x91c0034133810a 0x6262d380068307 0x1a0c5c56f000d))) (q (q (w 0x1b94003419388c6 0x6761258006832b 0x1a0cfc56d000d 0x4c00341a187ee) (w 0x6ce48280068027 0x1a0c7c18f000d 0x17400340b38166 0x1e131800680bb)) (q (w 0x35203ac08500e9 0x3dc3ec4085810a 0x3e607c88de81ab 0x176093805d0185) (w 0x1f4c4398bd51105 0x48c02e41b99042 0x6f6246805d827e 0x39ea0e0c0090645))))) (q (q (q (q (w 0x48c2df41c998e2 0x73e68283f2839b 0x4b20e8c0af1969 0x72434a41d58466) (w 0x75e13383f28393 0x220a0ecc46b052d 0x1f4c4398821175a 0x66c03e804883b7)) (q (w 0x1262268285031a 0x62a03ec10b1ad9 0x6360d982ef03b2 0x1042093c0a3024d) (w 0x66e2468ae708fa 0x28c18983d701fd 0x51401e40cf819e 0x40c15b877904de))) (q (q (w 0x6cc177818d0522 0x52c10b8b4e807b 0x6445b40ff8206 0x243c24683670c6a) (w 0x17a405788cb01fe 0xdc413582fd007a 0x17a4171863a8033 0x134c0c581a30a9a)) (q (w 0x106c30d8d4f024a 0x46c202803307ea 0xcec10b82a7018a 0x1f941358b01055e) (w 0x8fc1da81230026 0x4e17789430f5a 0x11942f48b0704d5 0x4c4878401031a)))) (q (q (q (w 0x641b8813f0246 0x253c43c82fd0482 0x52c3268b4e8027 0x6242f481631426) (w 0x9aa00cc103042e 0x221c00c8873037a 0xc415640198366 0x17141a680750063)) (q (w 0x4fc11f8123080e 0x32c57287de8067 0xab45898199030e 0x9fc171403d8a3a) (w 0x32c0d6809f0c7e 0x3403a87f3091a 0x9ac11f83b5007a 0x14019818d0bd2))) (q (q (w 0x1dea00cc2410032 0xdc406e81450452 0xce11f840700ea 0x51413585ff0051) (w 0x221c439836910d6 0xbf413c8bf28053 0x120c0828170807b 0x3440c381450782)) (q (w 0x216a01ec03d0fe6 0xcdc19d818506ca 0x18d430d812d042e 0x27e17e809f05b2) (w 0xdc403a848d007a 0xcc014800504d6 0x6411f8241076a 0x2d4400d80c08033)))))) (q (q (q (q (q (w 0x294c1ef81768067 0xf6443887b0a3a 0x1fca062c34d03a9 0xc44ae800d05d2) (w 0xcea006c0c5007a 0x3b4084885b044a 0x2da01ec5051602 0x13c1e0812f005a)) (q (w 0x193401e87d3030e 0x2fc13585ff1426 0x3745778061028a 0x21ec28e8369080e) (w 0xed4443886f0052 0x1d2014c2410e9e 0x123427d402d847e 0x1004232861b04d6))) (q (q (w 0xa41b8802d080e 0x6409f8123001a 0xdc4018400d8026 0x3444c88a710d2) (w 0x33a4167400d818a 0x6e40ed87d30816 0x20843c7886f10f2 0x22a009c8731106)) (q (w 0x20843c7821716da 0x243415583368033 0x87c16686e9180e 0x2cc401c81110352) (w 0x19c0d44029955e 0x1cd439886ed02aa 0x45c018c02907fa 0x4842a8817f0026)))) (q (q (q (w 0x41c4398ae5091a 0x21bc12083b50992 0x21e4410851d0f1e 0xc1c07d40139106) (w 0x1b543c440398212 0x2d5c5288e630d62 0x119423f83f50032 0x44c12080610246)) (q (w 0x208457784070072 0x6643c886f0f1e 0xdcc2f186bf0e2d 0x19c10f8d41059a) (w 0x22bc2fe80c0807b 0x1e840aa853d16a2 0x48400c861b007a 0xe400d824100c2))) (q (q (w 0x208428e8aef080e 0x294c43c886f0f1e 0x244200cc8790a3a 0x19c09e82ab0192) (w 0x1db43798c070c4e 0xf843a587b5099a 0x6c00c88730952 0x21ec5778a5300c2)) (q (w 0xed444180130242 0x14743c7886f0482 0x4e44388791042 0x192c3da80330981) (w 0x284c58988430916 0x17fc09d8121102a 0x208428e80131106 0x4e43c888710de))))) (q (q (q (q (w 0x264c0b984ab10e9 0x85c23883f509a6 0x31c157809d1a8e 0x250c47582fd0246) (w 0xce07e807a8033 0x564129834d1196 0x61c0ba805f00b2 0x2e4179403d8172)) (q (w 0xf403e814500b6 0x41c00c87e5030e 0x44c4198371076a 0x6600682410026) (w 0x2eb46768ce9011d 0x1aa01ec48d0082 0x16e2898d850172 0xc433b85ed0d15))) (q (q (w 0x16c572855102fe 0xed401e87e5030e 0x252c24687ad11d6 0x2d346a3859a80c3) (w 0x104157809d1a9e 0x132447582fd018e 0x301c16689be80cf 0x3c40a282530c36)) (q (w 0x16c1b38ae5116e 0x18403387e5030e 0x20cc4a58019121e 0x4c12083b50f5a) (w 0x1240c14019801a 0x23043db81610046 0x582011c3b50216 0x16e0c3804980da)))) (q (q (q (w 0x20940a281070512 0x2bc2030c3b50216 0xd44036805f01fa 0x256c0c3816102ea) (w 0x2fc06680cb0016 0xed4085806111fe 0x141b8802317c6 0x122030c51d06ce)) (q (w 0x20b40a28ae50332 0xed4085851d104a 0x15440bf80308093 0x22c2033c48d15ca) (w 0xed408587df00b6 0x14c09887d680d7 0x13dc04b806d165e 0x13240b0816f02ea))) (q (q (w 0x1ac57280670332 0x2fc06680cb0016 0x184090804911fe 0x16941b383710046) (w 0x1474085800517c6 0x4c12083b50032 0xcc65a4019801a 0x1640ac8253069a)) (q (w 0x8e0c3817500be 0x5cc2f4891f0d89 0x30416580ab0e4a 0x7940fb81e907be) (w 0x8c05f8a211416 0x146c05288c51a82 0x1fcc08984070a26 0x253c4bf895d0572))))))) (q (q (q (q (q (q (w 0x20aa019c9030f8a 0x9ca024c2f3029a 0xd42029c16d032e 0x14cc1498257028e) (w 0x14c286816503a2 0xfd45b480e104de 0x94c1a6894f039a 0x2fc00580230092)) (q (w 0x2f8c5298aef0036 0x1fcc08981870066 0x253c083895d0572 0x2e48187c51082) (w 0x1ae430d81b50089 0x85c0668b5308fe 0x28845f982830b3a 0x7c416a85e700fe))) (q (q (w 0x101c089897f0016 0x4c17e82410246 0x210448187c5129e 0xe240bd8cea8017) (w 0x19431a402382e6 0x177432a4033923e 0xce01981330bb6 0x3504011819b0972)) (q (w 0xf43f980a5118a 0x123448187c505fa 0x253c28d851512fe 0x35040118032808b) (w 0xae43f980a5118a 0x145428d80450946 0x253c48187c505fa 0x1512011c97f091a)))) (q (q (q (w 0xa422083fd0e66 0x5a014c03d0062 0x5cc0148aef019a 0x8c5f18ae50aa2) (w 0x253c48187c5076a 0x1dca00bc97f091a 0x167410f80238bde 0xb542f382df09f6)) (q (w 0x2fcc066897f091a 0x5c0f8807f1442 0x240c420800b123a 0xbf400c894f0f8a) (w 0x2e00682410026 0x32c0a2805b0fa9 0x228c1b388ff1116 0x21a4411810b06e2))) (q (q (w 0x22643c9888f114e 0x2e1da800d0016 0x732006c3cd00e1 0x44c348838d1262) (w 0x3400540138282 0x284a006c0cf0017 0x131200bc51d16d6 0x68405f865d0942)) (q (w 0x17a41ef80170536 0x48c0ca814f0186 0x34644d840198226 0x14742ff83691626) (w 0x280c07687f28053 0x20ac1fa895d16d2 0x6401485bf020e 0x48c0898035005e))))) (q (q (q (q (w 0x17a400b40318cc6 0xce06180ad07be 0x11609183d702f9 0x22c438a83e10d61) (w 0x284c00b867b06e6 0x68418980451086 0x4842d280bf01de 0xed4091851d01ca)) (q (w 0x5e01a8195063a 0x6c6a3853f0151 0x3b41998ced19d2 0xf40208bd5169a) (w 0xfc420891d0fe6 0xd400b87c51206 0x5e0178663076a 0xa442080770041))) (q (q (w 0xc40178017006a 0x34005831d1266 0x2e8416a8b64801b 0x17a4009838d1062) (w 0xd434786911bb2 0x2c0068153019e 0x4fc0d980328017 0x48c470820d06e2)) (q (w 0x2c001886d0102 0x4e09181ce801b 0x4c00bc3651155 0x21b40a081931122) (w 0x9dc04f40138006 0x23340c8848d01a6 0x9040c9813f0026 0xc436879b111a)))) (q (q (q (w 0x5e4770811e8027 0x17bc0aa401b833a 0x1ab416582df02e6 0x1fc2ce821f019a) (w 0x7c413885e71442 0x41c46a82b90036 0x223404084070226 0x209c0c8879b1192)) (q (w 0x87c06680228037 0x288403f859d0c7e 0x7c413885e709f6 0x6c466848d0252) (w 0x20400988270322 0x21b43cd88c9111a 0x36005800d0006 0x20409180330611))) (q (q (w 0x6e0ad83d68027 0x4fc05180950025 0x202009c00d0016 0x5407b40198032) (w 0x29a014c0810047 0x2e72018c19101ce 0x190437188b1003e 0xc428e83630242)) (q (w 0x3bc0d0809905f6 0x3bac331802901b2 0x340c880810032 0x3afc009800b041a) (w 0x2ea00cc00d032a 0xe4c259814d0076 0x34640d2801f8cba 0x834006812306c2)))))) (q (q (q (q (q (w 0x4e00c80130016 0x48c44882670ef9 0xcb425082e68033 0x3c4c3eb83111746) (w 0x20400c801506c2 0xf7c0938c710326 0x48c051813f0186 0x5e423383f08033)) (q (w 0xa6091818f033e 0x7341ec82671121 0xc609181130282 0x233424680870c7d) (w 0x209c01482710062 0x34009801911ba 0xa5408f40318016 0xe4c133815f0392))) (q (q (w 0x44c68c815d0942 0x57c34740338246 0x48c18884e904ce 0x6041c68af08077) (w 0xec4588b6514ea 0xc40e983610066 0x64400c80290102 0x2e0058013001a)) (q (w 0x11c00589830126 0x8e4081400d8016 0x48c0a282ff0176 0x66091801e8027) (w 0x2c4c1800d01f1 0x2c7438694801b 0xe34348401f801a 0x2c006801f01be)))) (q (q (q (w 0x4d402681588017 0xb41e680dd05de 0x2c0628073080e 0x21ac03c8042801b) (w 0x221c00a87d306c6 0x7e040886d0486 0xa61ff82db00dd 0x288457784a30375)) (q (w 0x204065827b01d2 0xc2409f80d50366 0x10ac014801f050e 0xc641ed402d803e) (w 0x10ac02784f10086 0x252400f813f005a 0x36005800d003e 0x4235828b0315))) (q (q (w 0x60b085a90292 0x56402c826f02d5 0x1cc17781b3078a 0x7e00583cd018a) (w 0xb644383690119 0xb406883cd01b9 0x21b200fc3cd003e 0xbb4000402d90ce)) (q (w 0x31403980110063 0x2524040802d0612 0xb42158081005a 0x204006800b0067) (w 0x121402e403b803e 0x12c2d4805916de 0x21ac0c8802703ba 0x221c43981b306c6))))) (q (q (q (q (w 0x314039886d0486 0x440188080804f 0x252401380c500e6 0x10ac0138227004e) (w 0x3400f803b004e 0x1c6c19b400d8016 0x7e183821b0b3a 0x21aa013c0cd0e89)) (q (w 0x3c044836900c6 0x8c415e8ec28063 0xb40df836310d6 0x21e4443803110da) (w 0x4542ae40318016 0x5d404b82f08077 0x6c41c580bf026e 0x17c44628a21028a))) (q (q (w 0xdc4453884103e2 0x340058115001e 0xae446a400f8062 0x2041e9836d08b2) (w 0x4417680e2807b 0x71401e8043837e 0x146f981130246 0x172201ec2271bc2)) (q (w 0x69c02b81670666 0x9e01380cb0082 0x233401382130fb1 0x4404088c905da) (w 0x6440028de11be6 0xc4007803d044e 0x72002c00b001a 0x28c0618469000e)))) (q (q (q (w 0x1e093813f0246 0x30c23481d70401 0x49c09f81230146 0x30c00d8005000e) (w 0x14091813f0146 0xf5c1338930801b 0x48c0ca80c3039a 0x3e0a780af0226)) (q (w 0x1f5c02a803918c5 0x222c41288b9115a 0xda468c80130e9e 0x101c0078107174a) (w 0x682009c115005e 0x1d7400dc31301ae 0x1a2c33d8af0803b 0x15428981ab035e))) (q (q (w 0x45401a8045003a 0x1a2a00ec01b079a 0x122419986ad086a 0x7c02086010a26) (w 0x1f5c3318055102a 0x222c41288ad0f2e 0x17fc1b480631162 0xd408a8013003a)) (q (w 0xac05a4013805e 0x71a00ec195065e 0x741b489970056 0x2c002800d0026) (w 0x280c1b489ee801b 0x4e0e5823d0602 0x68468c83630ef9 0x22aa00dc0d90036))))))))) (q (q (q (q (q (w 0xc4400c401d86de 0x6c1b4801c8033 0x14005800d0026 0x34009801b0032) (w 0x472006c00b000a 0x8fc09f8075080e 0xf940424013832a 0x13241998417137a)) (q (w 0x121427e8041082a 0x3c2af803b123a 0x1f1418e81150716 0x2c46a08d391206) (w 0x23144a78035007e 0x4c4208663079a 0x34453800b000a 0x36414d81a0801f))) (q (q (w 0x34002800f0612 0x1c0808308801f 0x38042df40078146 0x198c0918113020e) (w 0xbc2009c94f114e 0x10541e383f50706 0x21d4041849102b2 0x85c1e688c51a72)) (q (w 0x24740208333049a 0x240c09181150026 0x253c331860105aa 0xd40038841114e) (w 0x6446240078042 0x3c00388e106c2 0x14dc0058005001a 0x6bc49c40058016)))) (q (q (q (w 0x56424c8938800f 0x157c005800504aa 0x3e0d5855c801b 0x812006c00b0019) (w 0x9542af81590142 0x32009c1150356 0x1c0058013022a 0x1e002800b0026)) (q (w 0x14003803711bd 0x16005800512ce 0xd3411b40078012 0x40c29140098246) (w 0xc10687d9046a 0x2040168309000a 0x544086400b800e 0x3840d981570692))) (q (q (w 0xfd407a8b6906e2 0x20411a812b0052 0x3608980090136 0x58417c80970271) (w 0xc241b8800905da 0x340088081005a 0x44c004800b00e6 0x2040168309000a)) (q (w 0x26d40c84009800e 0xbb41b889490002 0xc24001851d041a 0x240a18081005a) (w 0xcc0404001800e 0x15407081e28017 0x2b1c1768ab30332 0x20401682190196))))) (q (q (q (q (w 0x4005806908b2 0xb400280090286 0x21b2000c0070102 0x832004c887084a) (w 0x1c00480430006 0x6002800101b6 0x5a46418103181d 0x832004c30f046a)) (q (w 0x2401280810046 0x441d80050002 0xecc0814001800a 0xc541c880bb06ae) (w 0x54c004c0170246 0x209a005c001000a 0x64409480eb02d2 0x4384800b0286))) (q (q (w 0x144003886d000a 0x54c000400b8002 0x46400780f2801b 0x21b40018861037e) (w 0x140018008801f 0x2c003800f001a 0x1400580910002 0x2334138843e8013)) (q (w 0x6440068003104e 0x36c0048001000e 0x429b80050016 0x2f2000c0050166) (w 0xe00280010382 0x237c00a81b70fe1 0xc3c000894d000e 0x70c08780050006)))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h28 h30 h44 h52 h58 h63 h64 h66 h81 h92 h106 h111 h117 h120 h122 h123 h125 h128 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3965 u14 14),(R u1 Z5 1),(R u1 Z5 1)⟩,Z884,Z1813,Z2769⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4029,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1108,(R u101 (R u71 Z1997 71) 101),(R Z3129 u63 63)⟩,⟨⟨Z523,Z4098,Z523,Z523⟩,(R u57 Z1244 57),Z2276,Z3519⟩,⟨⟨(R u7 Z716 7),(R (R Z4164 u63 63) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1556,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3896⟩⟩,⟨⟨⟨Z88,Z3981,Z88,Z88⟩,Z924,Z1854,Z2813⟩,⟨⟨(R u71 Z370 71),Z4045,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1141 7),Z2064,(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R Z4114 u106 106),(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R u30 Z1294 30),Z2346,Z3611⟩,⟨Z775,Z1590,(R (R Z2615 u52 52) u179 179),Z3913⟩⟩,⟨⟨⟨Z161,Z3997,Z161,Z161⟩,Z971,(R u37 Z1885 37),(R u57 Z2919 57)⟩,⟨⟨Z443,(R Z4061 u120 120),Z443,Z443⟩,(R u71 Z1175 71),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3359⟩,⟨⟨(R (R Z620 u5 5) u14 14),(R Z4131 u63 63),(R (R Z620 u5 5) u14 14),(R (R Z620 u5 5) u14 14)⟩,(R (R Z1389 u92 92) u123 123),Z2389,Z3670⟩,⟨Z798,(R (R Z1653 u92 92) u94 94),Z2677,(R Z3932 u120 120)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z4013 u120 120),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1034,(R u101 Z1933 101),(R u57 Z3002 57)⟩,⟨⟨Z493,Z4077,Z493,Z493⟩,Z1202,(R (R Z2222 u111 111) u123 123),Z3445⟩,⟨⟨Z682,Z4147,Z682,Z682⟩,(R u30 Z1502 30),(R (R Z2486 u111 111) u128 128),Z3811⟩,⟨(R u1 Z830 1),Z1723,(R u37 Z2714 37),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3969 u14 14),(R u1 Z17 1),(R u1 Z17 1)⟩,Z889,Z1819,Z2773⟩,⟨⟨(R u7 Z341 7),(R Z4033 u63 63),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1115,Z2023,(R u30 Z3178 30)⟩,⟨⟨Z531,(R Z4102 u63 63),Z531,Z531⟩,(R u57 Z1251 57),(R Z2299 u173 173),Z3545⟩,⟨(R u7 Z725 7),Z1565,Z2573,Z3900⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3985,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z935,Z1864,Z2850⟩,⟨⟨(R u1 Z392 1),(R Z4049 u63 63),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1148 7),(R u57 Z2076 57),Z3320⟩,⟨⟨Z573,Z4118,Z573,Z573⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2365,Z3635⟩,⟨(R Z779 u14 14),Z1595,(R (R Z2619 u52 52) u179 179),Z3919⟩⟩,⟨⟨⟨Z184,Z4001,Z184,Z184⟩,(R (R (R Z992 u28 28) u52 52) u148 148),(R u101 Z1891 101),(R u57 Z2923 57)⟩,⟨⟨Z455,Z4065,Z455,Z455⟩,Z1186,Z2170,Z3385⟩,⟨⟨Z628,(R Z4135 u106 106),Z628,Z628⟩,(R Z1393 u123 123),Z2437,Z3696⟩,⟨Z802,(R (R Z1657 u92 92) u128 128),Z2687,(R Z3937 u63 63)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4017,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1047 u5 5),(R u101 Z1937 101),(R u57 Z3015 57)⟩,⟨⟨Z499,Z4083,Z499,Z499⟩,Z1209,Z2257,Z3470⟩,⟨⟨Z693,Z4151,Z693,Z693⟩,(R u30 Z1509 30),(R u57 Z2493 57),Z3817⟩,⟨Z866,Z1732,Z2753,Z3953⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R Z3973 u14 14),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,Z908,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2797⟩,⟨⟨(R Z360 u136 136),Z4037,(R Z360 u136 136),(R Z360 u136 136)⟩,(R Z1124 u94 94),Z2030,(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128)⟩,⟨⟨Z541,Z4106,Z541,Z541⟩,(R u121 Z1268 121),(R (R Z2325 u111 111) u125 125),Z3599⟩,⟨(R u71 Z742 71),Z1581,(R Z2589 u122 122),Z3904⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3989,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z948,Z1869,Z2869⟩,⟨⟨(R u65 Z418 65),Z4053,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1161 71),(R u121 Z2102 121),Z3324⟩,⟨⟨Z594,Z4123,Z594,Z594⟩,Z1341,Z2375,Z3645⟩,⟨Z787,Z1604,Z2639,Z3923⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4005,(R Z189 u66 66),(R Z189 u66 66)⟩,(R Z1017 u92 92),Z1905,(R u57 Z2927 57)⟩,⟨⟨(R Z465 u14 14),Z4069,(R Z465 u14 14),(R Z465 u14 14)⟩,Z1193,(R (R Z2194 u44 44) u171 171),Z3413⟩,⟨⟨Z635,(R (R Z4139 u63 63) u106 106),Z635,Z635⟩,(R u30 Z1451 30),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3746⟩,⟨Z808,(R u37 (R u1 Z1672 1) 37),(R Z2694 u120 120),Z3941⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4021,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1076,(R u101 Z1941 101),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z506,Z4088,Z506,Z506⟩,Z1220,Z2267,Z3489⟩,⟨⟨(R Z702 u94 94),Z4155,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u30 Z1518 30),(R u57 Z2506 57),Z3823⟩,⟨Z875,(R (R Z1760 u66 66) u106 106),Z2758,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z3977 u14 14),(R u1 Z43 1),(R u1 Z43 1)⟩,Z918,Z1846,(R (R Z2803 u117 117) u120 120)⟩,⟨⟨(R u71 Z365 71),(R Z4041 u106 106),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1129,Z2052,(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z547,(R Z4110 u120 120),Z547,Z547⟩,(R u121 Z1280 121),Z2335,Z3604⟩,⟨Z758,Z1585,(R Z2593 u122 122),Z3908⟩⟩,⟨⟨⟨Z157,Z3993,Z157,Z157⟩,(R Z964 u81 81),(R u37 Z1876 37),(R (R Z2882 u52 52) u184 184)⟩,⟨⟨(R u65 Z430 65),Z4057,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u71 Z1169 71),Z2122,Z3351⟩,⟨⟨(R Z598 u92 92),Z4127,(R Z598 u92 92),(R Z598 u92 92)⟩,(R (R Z1364 u28 28) u155 155),(R Z2380 u106 106),Z3663⟩,⟨Z794,(R u30 Z1609 30),(R Z2645 u123 123),Z3927⟩⟩,⟨⟨⟨Z287,Z4009,Z287,Z287⟩,(R Z1021 u92 92),(R u37 Z1910 37),(R u121 Z2943 121)⟩,⟨⟨Z478,Z4073,Z478,Z478⟩,Z1198,(R (R Z2217 u111 111) u123 123),Z3425⟩,⟨⟨(R Z647 u69 69),(R Z4143 u120 120),(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R Z1496 u94 94) u125 125),Z2474,Z3756⟩,⟨(R u1 Z819 1),(R u101 (R u65 Z1698 65) 101),(R u37 Z2703 37),Z3945⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4025 u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u30 Z1094 30),(R u37 (R u7 Z1971 7) 37),(R u57 Z3111 57)⟩,⟨⟨Z515,Z4092,Z515,Z515⟩,(R Z1233 u120 120),(R Z2271 u106 106),Z3500⟩,⟨⟨(R u7 Z707 7),Z4159,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u30 (R Z1526 u14 14) 30),Z2541,Z3866⟩,⟨Z879,Z1787,Z2765,(R Z3961 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3966 u14 14),(R u1 Z6 1),(R u1 Z6 1)⟩,Z885,Z1814,Z2770⟩,⟨⟨Z334,(R Z4030 u120 120),Z334,Z334⟩,Z1109,(R u101 (R u71 Z2000 71) 101),Z3158⟩,⟨⟨Z525,Z4099,Z525,Z525⟩,(R u57 Z1245 57),(R u37 Z2278 37),Z3521⟩,⟨⟨(R u7 Z720 7),Z4165,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1558,(R (R (R Z2563 u52 52) u58 58) u178 178),(R Z3897 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3982,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z926,Z1855,(R Z2830 u63 63)⟩,⟨⟨Z386,(R Z4046 u120 120),Z386,Z386⟩,(R u7 Z1143 7),(R u57 Z2067 57),Z3317⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R Z4115 u106 106),(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R u30 Z1305 30),(R Z2353 u14 14),Z3613⟩,⟨Z776,Z1591,(R (R Z2616 u52 52) u179 179),Z3914⟩⟩,⟨⟨⟨Z162,(R Z3998 u63 63),Z162,Z162⟩,Z973,(R u37 (R Z1888 u5 5) 37),(R u57 Z2920 57)⟩,⟨⟨Z444,Z4062,Z444,Z444⟩,Z1182,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3373⟩,⟨⟨(R (R Z621 u5 5) u14 14),(R Z4132 u106 106),(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,(R (R Z1390 u92 92) u123 123),(R Z2407 u63 63),Z3689⟩,⟨Z799,(R (R (R Z1654 u92 92) u94 94) u128 128),Z2681,Z3934⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4014,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1041,(R u101 Z1934 101),(R u57 Z3003 57)⟩,⟨⟨Z494,(R Z4078 u63 63),Z494,Z494⟩,Z1203,Z2254,Z3446⟩,⟨⟨Z685,Z4148,Z685,Z685⟩,(R u30 Z1504 30),(R Z2487 u128 128),Z3813⟩,⟨(R Z833 u145 145),Z1726,(R u37 Z2716 37),Z3950⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3970 u14 14),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z901,Z1822,Z2776⟩,⟨⟨(R u7 Z342 7),Z4034,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1118,Z2025,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨Z532,Z4103,Z532,Z532⟩,(R u57 Z1253 57),(R u101 Z2307 101),Z3546⟩,⟨(R u71 Z733 71),(R Z1577 u63 63),Z2579,Z3901⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3986,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z938,Z1866,(R (R Z2855 u117 117) u120 120)⟩,⟨⟨(R u1 Z398 1),Z4050,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1149 7),(R u57 Z2080 57),Z3321⟩,⟨⟨Z583,Z4120,Z583,Z583⟩,(R (R Z1338 u92 92) u122 122),Z2369,Z3641⟩,⟨(R Z780 u14 14),Z1597,Z2621,Z3920⟩⟩,⟨⟨⟨Z185,Z4002,Z185,Z185⟩,(R (R (R Z994 u28 28) u52 52) u148 148),(R u101 Z1895 101),(R u57 Z2924 57)⟩,⟨⟨Z456,Z4066,Z456,Z456⟩,Z1187,Z2188,Z3386⟩,⟨⟨Z629,(R (R Z4136 u106 106) u120 120),Z629,Z629⟩,Z1447,Z2439,Z3701⟩,⟨Z803,(R (R (R Z1658 u92 92) u94 94) u128 128),Z2688,(R Z3938 u63 63)⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4018,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1051,(R u101 Z1938 101),Z3052⟩,⟨⟨Z500,(R Z4085 u106 106),Z500,Z500⟩,Z1210,Z2258,Z3471⟩,⟨⟨Z696,(R Z4152 u63 63),Z696,Z696⟩,(R u30 Z1511 30),(R u57 Z2497 57),Z3818⟩,⟨Z868,Z1734,Z2754,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3974 u14 14),(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z911 u66 66) u81 81),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2798⟩,⟨⟨(R u71 Z361 71),Z4038,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1126 u94 94),Z2031,(R (R (R Z3208 u94 94) u125 125) u128 128)⟩,⟨⟨Z543,Z4107,Z543,Z543⟩,(R u121 Z1271 121),Z2329,Z3601⟩,⟨(R u71 Z745 71),Z1582,Z2590,Z3905⟩⟩,⟨⟨⟨Z141,(R Z3990 u106 106),Z141,Z141⟩,Z950,Z1870,Z2875⟩,⟨⟨(R u65 Z422 65),Z4054,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u71 Z1163 71),(R u121 Z2106 121),Z3325⟩,⟨⟨(R Z595 u92 92),(R Z4124 u120 120),(R Z595 u92 92),(R Z595 u92 92)⟩,Z1358,(R Z2376 u106 106),Z3647⟩,⟨Z788,Z1605,(R Z2641 u123 123),Z3924⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4006,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1018 u92 92),(R u37 Z1906 37),(R u57 Z2928 57)⟩,⟨⟨Z467,(R Z4070 u106 106),Z467,Z467⟩,Z1194,(R (R Z2195 u44 44) u171 171),Z3415⟩,⟨⟨Z637,Z4140,Z637,Z637⟩,(R Z1473 u157 157),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3752⟩,⟨Z809,(R u37 (R u1 Z1677 1) 37),(R Z2696 u120 120),Z3942⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4022,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u30 Z1085 30),Z1957,(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨Z509,Z4089,Z509,Z509⟩,Z1222,Z2268,Z3491⟩,⟨⟨(R Z703 u94 94),Z4156,(R Z703 u94 94),(R Z703 u94 94)⟩,(R u30 (R Z1521 u14 14) 30),Z2511,Z3824⟩,⟨Z876,(R (R Z1763 u66 66) u106 106),Z2760,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z3978 u14 14),(R u1 Z44 1),(R u1 Z44 1)⟩,Z919,Z1848,Z2806⟩,⟨⟨(R u71 Z366 71),Z4042,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1135 7),Z2055,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z548,Z4111,Z548,Z548⟩,(R Z1282 u81 81),Z2340,Z3606⟩,⟨Z764,Z1586,Z2594,Z3909⟩⟩,⟨⟨⟨Z158,Z3994,Z158,Z158⟩,(R Z966 u81 81),(R u37 Z1879 37),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R u65 Z431 65),Z4058,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u71 Z1171 71),Z2124,Z3352⟩,⟨⟨Z599,Z4128,Z599,Z599⟩,(R (R Z1365 u28 28) u155 155),(R Z2381 u106 106),Z3665⟩,⟨Z795,Z1614,(R Z2646 u123 123),Z3928⟩⟩,⟨⟨⟨Z288,Z4010,Z288,Z288⟩,(R Z1022 u92 92),(R u37 Z1911 37),(R u121 Z2944 121)⟩,⟨⟨(R (R Z488 u66 66) u106 106),Z4074,(R (R Z488 u66 66) u106 106),(R (R Z488 u66 66) u106 106)⟩,Z1199,(R (R Z2219 u111 111) u123 123),Z3427⟩,⟨⟨(R Z651 u69 69),Z4144,(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R Z1497 u94 94) u125 125),(R (R Z2482 u111 111) u128 128),Z3757⟩,⟨(R u1 Z821 1),(R u101 (R u65 Z1703 65) 101),(R u37 Z2706 37),Z3946⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4026,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1103,(R u37 (R u7 Z1973 7) 37),(R u57 Z3112 57)⟩,⟨⟨Z519,Z4094,Z519,Z519⟩,Z1235,(R Z2272 u106 106),Z3501⟩,⟨⟨(R u7 Z710 7),Z4160,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1553,Z2547,Z3868⟩,⟨Z880,Z1788,Z2766,(R Z3962 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3967 u14 14),(R u1 Z10 1),(R u1 Z10 1)⟩,Z886,Z1817,Z2771⟩,⟨⟨(R u7 Z339 7),Z4031,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1112,Z2011,(R u30 Z3167 30)⟩,⟨⟨Z526,Z4100,Z526,Z526⟩,(R u57 Z1248 57),(R u37 Z2287 37),Z3524⟩,⟨⟨(R u7 Z722 7),(R Z4166 u63 63),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1559,(R (R (R Z2565 u52 52) u58 58) u178 178),(R Z3898 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3983,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z928,Z1861,(R Z2831 u63 63)⟩,⟨⟨Z387,Z4047,Z387,Z387⟩,(R u7 Z1145 7),(R u57 Z2070 57),Z3318⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4116,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2358,Z3632⟩,⟨Z777,Z1592,(R (R Z2617 u52 52) u179 179),Z3916⟩⟩,⟨⟨⟨Z163,Z3999,Z163,Z163⟩,Z976,(R u101 Z1889 101),(R u57 Z2921 57)⟩,⟨⟨Z450,Z4063,Z450,Z450⟩,Z1183,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3382⟩,⟨⟨(R (R Z623 u5 5) u14 14),(R Z4133 u106 106),(R (R Z623 u5 5) u14 14),(R (R Z623 u5 5) u14 14)⟩,(R (R Z1391 u92 92) u123 123),(R Z2408 u63 63),Z3690⟩,⟨Z800,(R (R (R Z1655 u92 92) u94 94) u128 128),Z2682,Z3935⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4015,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1044 u5 5),(R u101 Z1935 101),(R u57 Z3013 57)⟩,⟨⟨Z496,Z4080,Z496,Z496⟩,Z1205,Z2255,Z3449⟩,⟨⟨Z687,(R Z4149 u120 120),Z687,Z687⟩,(R u30 Z1505 30),Z2488,Z3814⟩,⟨Z864,Z1727,(R u37 Z2719 37),(R Z3951 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3971 u14 14) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,Z903,Z1825,Z2778⟩,⟨⟨(R u7 Z343 7),Z4035,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1121,Z2028,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z535,Z4104,Z535,Z535⟩,(R u57 Z1254 57),(R u101 Z2311 101),Z3550⟩,⟨(R u71 Z736 71),(R Z1578 u63 63),Z2586,Z3902⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3987,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z940,Z1867,Z2862⟩,⟨⟨(R Z410 u137 137),Z4051,(R Z410 u137 137),(R Z410 u137 137)⟩,(R Z1151 u151 151),(R u57 Z2083 57),Z3322⟩,⟨⟨Z585,Z4121,Z585,Z585⟩,(R (R Z1339 u94 94) u122 122),Z2370,Z3642⟩,⟨(R Z782 u14 14),Z1598,Z2626,(R Z3921 u106 106)⟩⟩,⟨⟨⟨Z186,Z4003,Z186,Z186⟩,(R (R (R Z995 u28 28) u52 52) u148 148),(R u101 Z1898 101),(R u57 Z2925 57)⟩,⟨⟨Z460,Z4067,Z460,Z460⟩,Z1189,(R (R Z2191 u44 44) u171 171),Z3388⟩,⟨⟨Z631,(R Z4137 u106 106),Z631,Z631⟩,(R u30 Z1448 30),Z2444,Z3706⟩,⟨Z804,Z1659,Z2689,(R Z3939 u14 14)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4019,(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R (R Z1072 u69 69) u81 81) u117 117),(R u101 Z1939 101),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z503,(R Z4086 u106 106),Z503,Z503⟩,Z1213,Z2259,Z3475⟩,⟨⟨(R Z699 u94 94),Z4153,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u30 Z1513 30),(R u57 Z2499 57),Z3820⟩,⟨Z871,Z1735,Z2755,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3975 u14 14),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z913 u66 66) u81 81),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2799⟩,⟨⟨(R u71 Z362 71),Z4039,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1127 u94 94),Z2033,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨Z545,Z4108,Z545,Z545⟩,(R u121 Z1274 121),Z2330,Z3602⟩,⟨(R u71 Z748 71),Z1583,(R Z2591 u122 122),Z3906⟩⟩,⟨⟨⟨Z155,Z3991,Z155,Z155⟩,Z952,(R u37 Z1873 37),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u65 Z424 65),Z4055,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1165 71),(R u121 Z2109 121),Z3327⟩,⟨⟨(R Z596 u92 92),(R Z4125 u120 120),(R Z596 u92 92),(R Z596 u92 92)⟩,(R (R Z1362 u28 28) u155 155),(R Z2377 u106 106),Z3651⟩,⟨Z790,Z1606,(R Z2642 u123 123),Z3925⟩⟩,⟨⟨⟨Z247,Z4007,Z247,Z247⟩,Z1019,(R u37 Z1907 37),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z469,Z4071,Z469,Z469⟩,Z1195,Z2200,Z3417⟩,⟨⟨Z644,Z4141,Z644,Z644⟩,Z1487,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3753⟩,⟨(R u1 Z814 1),(R u37 (R u1 Z1678 1) 37),(R Z2698 u120 120),Z3943⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4023,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u30 Z1087 30),Z1958,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z512,Z4090,Z512,Z512⟩,Z1225,Z2269,Z3495⟩,⟨⟨(R Z704 u94 94),(R Z4157 u63 63),(R Z704 u94 94),(R Z704 u94 94)⟩,(R u30 (R Z1524 u14 14) 30),(R u121 Z2516 121),Z3825⟩,⟨Z877,Z1765,Z2762,(R Z3959 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z3979 u14 14) u63 63),(R u1 Z45 1),(R u1 Z45 1)⟩,Z921,Z1851,Z2807⟩,⟨⟨(R u71 Z368 71),Z4043,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1137 7),(R Z2060 u120 120),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z551,Z4112,Z551,Z551⟩,Z1288,Z2341,Z3608⟩,⟨Z765,Z1588,Z2607,Z3910⟩⟩,⟨⟨⟨Z159,(R Z3995 u120 120),Z159,Z159⟩,(R Z969 u81 81),(R u37 Z1880 37),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z436,Z4059,Z436,Z436⟩,(R u71 Z1172 71),Z2126,Z3353⟩,⟨⟨Z615,Z4129,Z615,Z615⟩,(R (R Z1366 u28 28) u155 155),Z2383,Z3666⟩,⟨Z796,(R u30 Z1620 30),Z2675,Z3930⟩⟩,⟨⟨⟨Z289,Z4011,Z289,Z289⟩,Z1023,(R u37 Z1913 37),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R (R Z490 u66 66) u106 106),(R Z4075 u120 120),(R (R Z490 u66 66) u106 106),(R (R Z490 u66 66) u106 106)⟩,Z1200,(R Z2220 u123 123),Z3430⟩,⟨⟨Z679,Z4145,Z679,Z679⟩,(R (R Z1498 u94 94) u125 125),(R (R Z2484 u111 111) u128 128),Z3769⟩,⟨(R u1 Z823 1),(R u101 (R u65 Z1704 65) 101),(R u37 Z2708 37),Z3947⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4027,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1105,(R u37 (R u7 Z1974 7) 37),(R u57 Z3123 57)⟩,⟨⟨Z520,(R Z4095 u120 120),Z520,Z520⟩,(R u57 Z1239 57),(R Z2273 u106 106),Z3505⟩,⟨⟨(R u7 Z713 7),(R Z4161 u63 63),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1554,Z2551,Z3870⟩,⟨Z882,Z1791,Z2767,(R Z3963 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3968 u14 14),(R u1 Z15 1),(R u1 Z15 1)⟩,Z887,Z1818,Z2772⟩,⟨⟨(R u7 Z340 7),Z4032,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1114,Z2022,(R u30 Z3168 30)⟩,⟨⟨Z529,(R Z4101 u63 63),Z529,Z529⟩,(R u57 Z1250 57),(R u37 Z2290 37),Z3525⟩,⟨⟨(R u7 Z723 7),(R Z4167 u63 63),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1564,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3899⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3984,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z932,Z1863,(R Z2832 u63 63)⟩,⟨⟨(R u1 Z389 1),Z4048,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1146 7),(R u57 Z2074 57),Z3319⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4117,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2359,Z3633⟩,⟨Z778,Z1594,(R (R Z2618 u52 52) u179 179),Z3918⟩⟩,⟨⟨⟨Z164,Z4000,Z164,Z164⟩,Z982,(R u101 Z1890 101),(R u57 Z2922 57)⟩,⟨⟨Z454,(R Z4064 u63 63),Z454,Z454⟩,Z1184,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3384⟩,⟨⟨Z626,(R Z4134 u106 106),Z626,Z626⟩,(R (R Z1392 u92 92) u123 123),Z2435,Z3691⟩,⟨Z801,(R (R Z1656 u94 94) u128 128),Z2683,Z3936⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4016 u63 63),(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1046 u5 5),(R u101 Z1936 101),(R u57 Z3014 57)⟩,⟨⟨Z497,Z4082,Z497,Z497⟩,Z1206,Z2256,Z3469⟩,⟨⟨Z691,Z4150,Z691,Z691⟩,(R u30 Z1507 30),(R u57 Z2490 57),Z3816⟩,⟨Z865,Z1729,(R Z2722 u181 181),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3972 u14 14),(R u65 Z32 65),(R u65 Z32 65)⟩,Z905,Z1831,Z2796⟩,⟨⟨(R u7 Z344 7),Z4036,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1123 u94 94),Z2029,(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128)⟩,⟨⟨Z540,(R Z4105 u106 106),Z540,Z540⟩,(R u121 Z1265 121),(R u101 Z2320 101),Z3598⟩,⟨(R u71 Z739 71),Z1580,(R Z2588 u122 122),Z3903⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3988,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z943,Z1868,Z2863⟩,⟨⟨(R u65 Z415 65),Z4052,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1158 71),Z2086,Z3323⟩,⟨⟨(R Z593 u92 92),Z4122,(R Z593 u92 92),(R Z593 u92 92)⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2371,Z3644⟩,⟨Z785,Z1600,Z2627,(R Z3922 u106 106)⟩⟩,⟨⟨⟨Z187,Z4004,Z187,Z187⟩,(R (R (R Z996 u28 28) u52 52) u148 148),(R (R u101 (R Z1904 u69 69) 101) u117 117),(R u57 Z2926 57)⟩,⟨⟨(R Z461 u14 14),Z4068,(R Z461 u14 14),(R Z461 u14 14)⟩,Z1191,(R (R Z2193 u44 44) u171 171),Z3390⟩,⟨⟨Z632,(R Z4138 u106 106),Z632,Z632⟩,(R u30 Z1449 30),Z2450,Z3745⟩,⟨Z806,(R u37 (R u1 Z1666 1) 37),Z2693,Z3940⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4020,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R (R Z1075 u69 69) u81 81) u117 117),(R u101 Z1940 101),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z505,Z4087,Z505,Z505⟩,Z1219,Z2266,Z3488⟩,⟨⟨(R Z701 u94 94),(R Z4154 u120 120),(R Z701 u94 94),(R Z701 u94 94)⟩,(R u30 Z1515 30),(R u57 Z2503 57),Z3821⟩,⟨Z873,Z1750,Z2757,(R Z3956 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z3976 u14 14) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,Z917,(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R Z2802 u117 117) u120 120)⟩,⟨⟨(R u71 Z363 71),Z4040,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1128 u94 94),Z2034,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨Z546,Z4109,Z546,Z546⟩,(R u121 Z1277 121),Z2332,Z3603⟩,⟨(R Z754 u111 111),Z1584,(R Z2592 u122 122),Z3907⟩⟩,⟨⟨⟨Z156,Z3992,Z156,Z156⟩,Z961,(R u37 Z1875 37),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u65 Z427 65),(R Z4056 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u71 Z1167 71),(R Z2112 u106 106),Z3328⟩,⟨⟨(R Z597 u92 92),Z4126,(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R Z1363 u28 28) u155 155),(R Z2378 u106 106),Z3661⟩,⟨Z791,(R u30 Z1608 30),(R Z2644 u123 123),Z3926⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u14 14),(R Z4008 u106 106),(R (R Z271 u5 5) u14 14),(R (R Z271 u5 5) u14 14)⟩,(R Z1020 u92 92),(R u37 Z1908 37),(R u121 Z2942 121)⟩,⟨⟨Z472,Z4072,Z472,Z472⟩,Z1197,Z2205,Z3424⟩,⟨⟨(R Z646 u69 69),Z4142,(R Z646 u69 69),(R Z646 u69 69)⟩,(R (R Z1495 u94 94) u125 125),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3754⟩,⟨(R u1 Z817 1),(R u101 (R u65 Z1692 65) 101),(R Z2699 u120 120),Z3944⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4024,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u30 Z1091 30),(R u37 (R u7 Z1962 7) 37),(R u57 Z3110 57)⟩,⟨⟨Z514,Z4091,Z514,Z514⟩,(R Z1231 u120 120),(R Z2270 u106 106),Z3496⟩,⟨⟨Z705,(R Z4158 u120 120),Z705,Z705⟩,(R u30 (R Z1525 u14 14) 30),(R (R Z2537 u81 81) u117 117),Z3854⟩,⟨Z878,Z1773,Z2764,(R Z3960 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z3980,(R Z61 u130 130),(R Z61 u130 130)⟩,Z922,Z1852,Z2810⟩,⟨⟨(R u71 Z369 71),Z4044,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1139 7),(R Z2061 u120 120),(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨⟨Z557,(R Z4113 u63 63),Z557,Z557⟩,(R u30 Z1293 30),Z2343,Z3610⟩,⟨Z768,Z1589,Z2613,Z3912⟩⟩,⟨⟨⟨Z160,Z3996,Z160,Z160⟩,Z970,(R u37 Z1883 37),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z440,Z4060,Z440,Z440⟩,(R u71 Z1174 71),Z2135,Z3357⟩,⟨⟨Z618,(R Z4130 u63 63),Z618,Z618⟩,(R Z1388 u92 92),Z2386,Z3668⟩,⟨Z797,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2676,(R Z3931 u120 120)⟩⟩,⟨⟨⟨Z293,Z4012,Z293,Z293⟩,Z1032,(R u101 Z1932 101),(R u57 Z3001 57)⟩,⟨⟨(R (R Z491 u66 66) u106 106),Z4076,(R (R Z491 u66 66) u106 106),(R (R Z491 u66 66) u106 106)⟩,Z1201,(R (R Z2221 u111 111) u123 123),Z3443⟩,⟨⟨Z680,(R Z4146 u63 63),Z680,Z680⟩,(R u30 Z1501 30),(R (R Z2485 u111 111) u128 128),Z3810⟩,⟨(R u1 Z827 1),Z1712,(R u37 Z2712 37),Z3948⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4028,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1106,(R u101 (R u71 Z1988 71) 101),(R u57 Z3124 57)⟩,⟨⟨Z522,(R Z4096 u120 120),Z522,Z522⟩,(R u57 Z1242 57),(R Z2275 u106 106),Z3506⟩,⟨⟨(R u7 Z714 7),(R Z4163 u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1555,Z2560,Z3895⟩,⟨Z883,Z1799,Z2768,(R Z3964 u14 14)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
