import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2480645 : Store4 := (node (node (node (node (node (lf 1204357) (lf 4362469408) (lf 3342703) (lf 1204357)) (node (lf 120957017735308) (lf 6308954134) (lf 120957017735308) (lf 120957017735308)) (node (lf 1035927981531652258) (lf 6980149284) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1482805) (lf 2023651) (lf 1482805) (lf 1482805))) (node (node (lf 110512261243017) (lf 125908377182341) (lf 1376296) (lf 110512261243017)) (node (lf 53330676293663) (lf 119311307448473) (lf 53330676293663) (lf 53330676293663)) (node (lf 8560118009301034107016) (lf 9076870068535266164902) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 9076653869361651925142) (lf 17114816731) (lf 9076653869361651925142) (lf 9076653869361651925142))) (node (node (lf 14026940557) (lf 1925325) (lf 116560447045686) (lf 14026940557)) (node (lf 106113677861009) (lf 15101305037) (lf 106113677861009) (lf 106113677861009)) (node (lf 11879702699) (lf 15638241449) (lf 11879702699) (lf 11879702699)) (node (lf 864792845495894168) (lf 9445881521099734106302) (lf 864792845495894168) (lf 864792845495894168))) (node (node (lf 396334361072549896) (lf 14698586323) (lf 126457259802696) (lf 396334361072549896)) (node (lf 99517145063557) (lf 123710025212065) (lf 99517145063557) (lf 99517145063557)) (node (lf 106114751733905) (lf 17114718443) (lf 106114751733905) (lf 106114751733905)) (node (lf 12953575599) (lf 3211535) (lf 12953575599) (lf 12953575599)))) (node (node (node (lf 13221601413) (lf 869299194036617376) (lf 98966247473176) (lf 13221601413)) (node (lf 6375612447) (lf 794713) (lf 6375612447) (lf 6375612447)) (node (lf 468396903785332744) (lf 1044961022799544484) (lf 468396903785332744) (lf 468396903785332744)) (node (lf 101167217918116) (lf 2056403) (lf 101167217918116) (lf 101167217918116))) (node (node (lf 112159850864772) (lf 1884359) (lf 125355600674856) (lf 112159850864772)) (node (lf 53330676293649) (lf 14967087323) (lf 53330676293649) (lf 53330676293649)) (node (lf 15772016811) (lf 57731273498665) (lf 15772016811) (lf 15772016811)) (node (lf 106115288719541) (lf 8188166236) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 10403111059) (lf 14832738501) (lf 109964048269376) (lf 10403111059)) (node (lf 11208532131) (lf 8523620447) (lf 11208532131) (lf 11208532131)) (node (lf 12819226795) (lf 16040960235) (lf 12819226795) (lf 12819226795)) (node (lf 137451705614490) (lf 9408965512754617893054) (lf 137451705614490) (lf 137451705614490))) (node (node (lf 972865490711134344) (lf 1744981) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 810740302977712260) (lf 9445746397716005191840) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1466419) (lf 17248936173) (lf 1466419) (lf 1466419)) (node (lf 106115691372703) (lf 3178785) (lf 106115691372703) (lf 106115691372703)))) (node (node (node (lf 40134926082057) (lf 9445602264933327044768) (lf 109961363914776) (lf 40134926082057)) (node (lf 10805829783) (lf 729113) (lf 10805829783) (lf 10805829783)) (node (lf 92919941079177) (lf 6980165670) (lf 92919941079177) (lf 92919941079177)) (node (lf 1499191) (lf 1728691) (lf 1499191) (lf 1499191))) (node (node (lf 1433759) (lf 57180510822408) (lf 105565196386356) (lf 1433759)) (node (lf 106113677910169) (lf 9224371956933029675162) (lf 106113677910169) (lf 106113677910169)) (node (lf 26391097933836) (lf 7047258153) (lf 26391097933836) (lf 26391097933836)) (node (lf 106115288719513) (lf 884828) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 3691192343) (lf 14832738445) (lf 1638472) (lf 3691192343)) (node (lf 8338730055520019054755) (lf 140202833862815) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1450033) (lf 1941613) (lf 1450033) (lf 1450033)) (node (lf 35738356211759) (lf 17248821441) (lf 35738356211759) (lf 35738356211759))) (node (node (lf 1302683) (lf 990910679573217476) (lf 1302683) (lf 1302683)) (node (lf 96218610196643) (lf 15504023779) (lf 96218610196643) (lf 96218610196643)) (node (lf 1482931) (lf 1153052362330144944) (lf 1482931) (lf 1482931)) (node (lf 12819292319) (lf 3277119) (lf 12819292319) (lf 12819292319)))) (node (node (node (lf 110512261111941) (lf 125908377215173) (lf 139648178307096) (lf 110512261111941)) (node (lf 14966579355) (lf 6510288921) (lf 14966579355) (lf 14966579355)) (node (lf 6789194545579406164104) (lf 9076870068535266394310) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 34088551759894) (lf 16577781943) (lf 34088551759894) (lf 34088551759894))) (node (node (lf 3288604689) (lf 8560262142083443769540) (lf 123157382692916) (lf 3288604689)) (node (lf 15100813465) (lf 15101305051) (lf 15100813465) (lf 15100813465)) (node (lf 4228243499) (lf 128108608659625) (lf 4228243499) (lf 4228243499)) (node (lf 101716973658265) (lf 69827176546366) (lf 101716973658265) (lf 101716973658265))) (node (node (lf 100066162565266) (lf 15101206733) (lf 1884262) (lf 100066162565266)) (node (lf 6778429477) (lf 1843297) (lf 6778429477) (lf 6778429477)) (node (lf 35737416572945) (lf 130307833233612) (lf 35737416572945) (lf 35737416572945)) (node (lf 69823350956063) (lf 3326217) (lf 69823350956063) (lf 69823350956063))) (node (node (lf 10671579283) (lf 120960776315076) (lf 10671579283) (lf 10671579283)) (node (lf 127005875298467) (lf 15504007331) (lf 127005875298467) (lf 127005875298467)) (node (lf 12282388643) (lf 1153051262549885104) (lf 12282388643) (lf 12282388643)) (node (lf 140200551833759) (lf 3318163) (lf 140200551833759) (lf 140200551833759))))) (node (node (node (node (lf 1335443) (lf 106115691389105) (lf 3187075) (lf 1335443)) (node (lf 14765260954) (lf 5973385289) (lf 14765260954) (lf 14765260954)) (node (lf 1384489) (lf 59380608049188) (lf 1384489) (lf 1384489)) (node (lf 3557179428) (lf 2023635) (lf 3557179428) (lf 3557179428))) (node (node (lf 900812294115631236) (lf 954875284611965060) (lf 109962437656616) (lf 900812294115631236)) (node (lf 35736342700049) (lf 123709622395033) (lf 35736342700049) (lf 35736342700049)) (node (lf 19998818347) (lf 1908841) (lf 19998818347) (lf 19998818347)) (node (lf 9076626847213796245654) (lf 2089211) (lf 9076626847213796245654) (lf 9076626847213796245654))) (node (node (lf 10805715081) (lf 1925339) (lf 123157516910646) (lf 10805715081)) (node (lf 123705863905425) (lf 14832804045) (lf 123705863905425) (lf 123705863905425)) (node (lf 11879702695) (lf 128108474212521) (lf 11879702695) (lf 11879702695)) (node (lf 864792845361676440) (lf 9445881521099733975230) (lf 864792845361676440) (lf 864792845361676440))) (node (node (lf 88520954929289) (lf 14295916691) (lf 139651399532616) (lf 88520954929289)) (node (lf 125906229469349) (lf 123709890961617) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953460905) (lf 17114718439) (lf 12953460905) (lf 12953460905)) (node (lf 12953575583) (lf 3260687) (lf 12953575583) (lf 12953575583)))) (node (node (node (lf 13221798021) (lf 1153027620231119024) (lf 100065759117336) (lf 13221798021)) (node (lf 4228112407) (lf 6510288921) (lf 4228112407) (lf 4228112407)) (node (lf 468400752277372936) (lf 1892455) (lf 468400752277372936) (lf 468400752277372936)) (node (lf 12349513906) (lf 2056371) (lf 12349513906) (lf 12349513906))) (node (node (lf 148437157003280) (lf 1646665) (lf 126455112319016) (lf 148437157003280)) (node (lf 10625756950164884619280) (lf 14967070931) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15771984035) (lf 7047274569) (lf 15771984035) (lf 15771984035)) (node (lf 101717107974313) (lf 999532) (lf 101717107974313) (lf 101717107974313))) (node (node (lf 46732801155093) (lf 15906480325) (lf 123158187999296) (lf 46732801155093)) (node (lf 11476967587) (lf 6510338079) (lf 11476967587) (lf 11476967587)) (node (lf 16040452267) (lf 15906726059) (lf 16040452267) (lf 16040452267)) (node (lf 137451705548954) (lf 17249067233) (lf 137451705548954) (lf 137451705548954))) (node (node (lf 972878685320454294) (lf 6174736469) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1368103) (lf 9445746397716005126304) (lf 1368103) (lf 1368103)) (node (lf 3691421747) (lf 16040960177) (lf 3691421747) (lf 3691421747)) (node (lf 140200686117047) (lf 3309863) (lf 140200686117047) (lf 140200686117047)))) (node (node (node (lf 1188972293469110281) (lf 1153027619828400288) (lf 116558433779736) (lf 1188972293469110281)) (node (lf 12819112095) (lf 6510288981) (lf 12819112095) (lf 12819112095)) (node (lf 101716705222823) (lf 7382818854) (lf 101716705222823) (lf 101716705222823)) (node (lf 34638307680279) (lf 1126035161941164210) (lf 34638307680279) (lf 34638307680279))) (node (node (lf 11678236816) (lf 468422745127460872) (lf 1474612) (lf 11678236816)) (node (lf 123705863954585) (lf 1810525) (lf 123705863954585) (lf 123705863954585)) (node (lf 1433647) (lf 7047028777) (lf 1433647) (lf 1433647)) (node (lf 101717107875993) (lf 2089087) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 100615582834835) (lf 1712209) (lf 1736788) (lf 100615582834835)) (node (lf 1351717) (lf 139653010940122) (lf 1351717) (lf 1351717)) (node (lf 4362477615) (lf 893029) (lf 4362477615) (lf 4362477615)) (node (lf 35738356211743) (lf 3350935) (lf 35738356211743) (lf 35738356211743))) (node (node (lf 14698143899) (lf 120960776315090) (lf 14698143899) (lf 14698143899)) (node (lf 100616656707747) (lf 15772459235) (lf 100616656707747) (lf 100616656707747)) (node (lf 12148170915) (lf 1071986469257216176) (lf 12148170915) (lf 12148170915)) (node (lf 17114325175) (lf 3350935) (lf 17114325175) (lf 17114325175)))) (node (node (node (lf 92919001391241) (lf 117111478853765) (lf 98967321215016) (lf 92919001391241)) (node (lf 8191210140627843104918) (lf 5973286937) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8560118009301034123428) (lf 9076870068535266394278) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 105015642742935) (lf 2056315) (lf 105015642742935) (lf 105015642742935))) (node (node (lf 5436088337) (lf 8560226109437932765320) (lf 139650057355316) (lf 5436088337)) (node (lf 12953329809) (lf 14832853205) (lf 12953329809) (lf 12953329809)) (node (lf 4228243495) (lf 15638257865) (lf 4228243495) (lf 4228243495)) (node (lf 106115288604825) (lf 69827176415294) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 1253401) (lf 15101206729) (lf 2080894) (lf 1253401)) (node (lf 99517145063587) (lf 123710025212121) (lf 99517145063587) (lf 99517145063587)) (node (lf 106114751783081) (lf 1957999) (lf 106114751783081) (lf 106114751783081)) (node (lf 11732696719620923834398) (lf 3178765) (lf 11732696719620923834398) (lf 11732696719620923834398))) (node (node (lf 14698143899) (lf 770136) (lf 14698143899) (lf 14698143899)) (node (lf 127005875364007) (lf 15772442787) (lf 127005875364007) (lf 127005875364007)) (node (lf 12282388627) (lf 1007667) (lf 12282388627) (lf 12282388627)) (node (lf 1581121) (lf 3342687) (lf 1581121) (lf 1581121))))) (node (node (node (node (lf 10872832132) (lf 141300197744817) (lf 3219847) (lf 10872832132)) (node (lf 14765260940) (lf 729173) (lf 14765260940) (lf 14765260940)) (node (lf 22542605918217) (lf 1062977070778040516) (lf 22542605918217) (lf 22542605918217)) (node (lf 3557179412) (lf 2023603) (lf 3557179412) (lf 3557179412))) (node (node (lf 17985306637) (lf 1026932878649892996) (lf 116559507521576) (lf 17985306637)) (node (lf 53328528744465) (lf 123159866671304) (lf 53328528744465) (lf 53328528744465)) (node (lf 11745452195) (lf 7047274597) (lf 11745452195) (lf 11745452195)) (node (lf 9076653869361651826838) (lf 2056427) (lf 9076653869361651826838) (lf 9076653869361651826838))) (node (node (lf 11879587985) (lf 15705260236) (lf 125356540198966) (lf 11879587985)) (node (lf 123708011454617) (lf 1008927827197329612) (lf 123708011454617) (lf 123708011454617)) (node (lf 16040468655) (lf 15638012073) (lf 16040468655) (lf 16040468655)) (node (lf 104465551409306) (lf 9445881521099197104318) (lf 104465551409306) (lf 104465551409306))) (node (node (lf 119307817394327) (lf 14698569875) (lf 139652204838996) (lf 119307817394327)) (node (lf 125905424130181) (lf 141302345474209) (lf 125905424130181) (lf 125905424130181)) (node (lf 11879653521) (lf 16040911023) (lf 11879653521) (lf 11879653521)) (node (lf 17114341567) (lf 3293455) (lf 17114341567) (lf 17114341567)))) (node (node (node (lf 22541666230281) (lf 1153027620231119008) (lf 105563317338136) (lf 22541666230281)) (node (lf 6375596055) (lf 729161) (lf 6375596055) (lf 6375596055)) (node (lf 468400752277356552) (lf 7382827111) (lf 468400752277356552) (lf 468400752277356552)) (node (lf 101167217918116) (lf 1859795) (lf 101167217918116) (lf 101167217918116))) (node (node (lf 1302673) (lf 57180510879817) (lf 139649252048936) (lf 1302673)) (node (lf 10625756967207516225552) (lf 16846151899) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 128654538793122) (lf 7047274537) (lf 128654538793122) (lf 128654538793122)) (node (lf 101717107974297) (lf 999516) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 1237015) (lf 13758931085) (lf 125357211287616) (lf 1237015)) (node (lf 11476983971) (lf 1576329145255452702) (lf 11476983971) (lf 11476983971)) (node (lf 12819226791) (lf 16040943787) (lf 12819226791) (lf 12819226791)) (node (lf 137450900242586) (lf 17249067201) (lf 137450900242586) (lf 137450900242586))) (node (node (lf 972878684850667656) (lf 50583441154068) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 56628540153895) (lf 9445746397715736690848) (lf 56628540153895) (lf 56628540153895)) (node (lf 168228903354419) (lf 16040927409) (lf 168228903354419) (lf 168228903354419)) (node (lf 140200686117039) (lf 3195179) (lf 140200686117039) (lf 140200686117039)))) (node (node (node (lf 1188989885655154697) (lf 117111747322053) (lf 123155503644696) (lf 1188989885655154697)) (node (lf 14966595743) (lf 5973385289) (lf 14966595743) (lf 14966595743)) (node (lf 128105521160359) (lf 135805324288167) (lf 128105521160359) (lf 128105521160359)) (node (lf 34088551858198) (lf 17114783975) (lf 34088551858198) (lf 34088551858198))) (node (node (lf 2214731785) (lf 119310502125765) (lf 109963242962996) (lf 2214731785)) (node (lf 123708011454623) (lf 6510321749) (lf 123708011454623) (lf 123708011454623)) (node (lf 4228259887) (lf 15638257893) (lf 4228259887) (lf 4228259887)) (node (lf 106115288703145) (lf 69826438225983) (lf 106115288703145) (lf 106115288703145))) (node (node (lf 100615985504407) (lf 184724396580880) (lf 1835104) (lf 100615985504407)) (node (lf 3557105701) (lf 123160269373598) (lf 3557105701) (lf 3557105701)) (node (lf 4362477609) (lf 15906726117) (lf 4362477609) (lf 4362477609)) (node (lf 69823350956087) (lf 3211529) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 1269907) (lf 118761551708356) (lf 1269907) (lf 1269907)) (node (lf 100617059377319) (lf 15369789603) (lf 100617059377319) (lf 100617059377319)) (node (lf 12148170899) (lf 1153052362329948336) (lf 12148170899) (lf 12148170899)) (node (lf 17114325167) (lf 3178833) (lf 17114325167) (lf 17114325167)))) (node (node (node (lf 110511187435657) (lf 125907571875973) (lf 100066832859176) (lf 110511187435657)) (node (lf 1318945) (lf 123709622493385) (lf 1318945) (lf 1318945)) (node (lf 8560081976655523119240) (lf 8781695141208057757862) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7010591510958326464662) (lf 1040507) (lf 7010591510958326464662) (lf 7010591510958326464662))) (node (node (lf 5436219409) (lf 8560262142083443769480) (lf 105565330604086) (lf 5436219409)) (node (lf 15100813457) (lf 123709890928845) (lf 15100813457) (lf 15100813457)) (node (lf 7449468967) (lf 15638257833) (lf 7449468967) (lf 7449468967)) (node (lf 864792845495992488) (lf 140204578824415) (lf 864792845495992488) (lf 864792845495992488))) (node (node (lf 18143619768341) (lf 14027399313) (lf 116561655005256) (lf 18143619768341)) (node (lf 125905424130211) (lf 123710025212113) (lf 125905424130211) (lf 125905424130211)) (node (lf 11879702697) (lf 201219084509230) (lf 11879702697) (lf 11879702697)) (node (lf 11732696719070564040734) (lf 3195149) (lf 11732696719070564040734) (lf 11732696719070564040734))) (node (node (lf 14698111123) (lf 6308954134) (lf 14698111123) (lf 14698111123)) (node (lf 819750800968704162) (lf 7248609381) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 1466531) (lf 999474) (lf 1466531) (lf 1466531)) (node (lf 4362584112) (lf 3285391) (lf 4362584112) (lf 4362584112))))) (node (node (node (node (lf 11074084997) (lf 106115288670369) (lf 92369177608216) (lf 11074084997)) (node (lf 4228128799) (lf 5973385241) (lf 4228128799) (lf 4228128799)) (node (lf 468400752277372964) (lf 1062977070778040484) (lf 468400752277372964) (lf 468400752277372964)) (node (lf 3557064724) (lf 2056419) (lf 3557064724) (lf 3557064724))) (node (node (lf 9731940485) (lf 1638599) (lf 123156577386536) (lf 9731940485)) (node (lf 53330676293657) (lf 119311240331416) (lf 53330676293657) (lf 53330676293657)) (node (lf 129204361715875) (lf 57731273498697) (lf 129204361715875) (lf 129204361715875)) (node (lf 9076653868811560468630) (lf 2056411) (lf 9076653868811560468630) (lf 9076653868811560468630))) (node (node (lf 7674638256168252833928) (lf 15906513101) (lf 1572928) (lf 7674638256168252833928)) (node (lf 123708011454609) (lf 1826911) (lf 123708011454609) (lf 123708011454609)) (node (lf 11745452199) (lf 1049465172316979368) (lf 11745452199) (lf 11745452199)) (node (lf 137451705614506) (lf 9445881518900173848766) (lf 137451705614506) (lf 137451705614506))) (node (node (lf 828750302635278472) (lf 119860996235410) (lf 139653278580836) (lf 828750302635278472)) (node (lf 125906229436549) (lf 8302034753247350751392) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953460881) (lf 17114718383) (lf 12953460881) (lf 12953460881)) (node (lf 106115691372719) (lf 3326223) (lf 106115691372719) (lf 106115691372719)))) (node (node (node (lf 40133852274697) (lf 1153027620231053472) (lf 1245208) (lf 40133852274697)) (node (lf 6375858207) (lf 5973286937) (lf 6375858207) (lf 6375858207)) (node (lf 97318121824421) (lf 60480119693350) (lf 97318121824421) (lf 97318121824421)) (node (lf 12148162724) (lf 1859763) (lf 12148162724) (lf 12148162724))) (node (node (lf 1433745) (lf 48383880929288) (lf 100067638165556) (lf 1433745)) (node (lf 15100813471) (lf 14967070875) (lf 15100813471) (lf 15100813471)) (node (lf 7315267621) (lf 7047258185) (lf 7315267621) (lf 7315267621)) (node (lf 106115288719529) (lf 8188166236) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 2080579607) (lf 15906611405) (lf 139650862661696) (lf 2080579607)) (node (lf 15235113123) (lf 140202833862875) (lf 15235113123) (lf 15235113123)) (node (lf 16040452263) (lf 9224444023324234498218) (lf 16040452263) (lf 16040452263)) (node (lf 1564735) (lf 141304358772929) (lf 1564735) (lf 1564735))) (node (node (lf 972878685320454280) (lf 5906276372) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1324087980348211239) (lf 9445746396616225063072) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 12282405043) (lf 1153052362330144976) (lf 12282405043) (lf 12282405043)) (node (lf 140200686117023) (lf 3277107) (lf 140200686117023) (lf 140200686117023)))) (node (node (node (lf 92919001325701) (lf 125907840344261) (lf 125354526933016) (lf 92919001325701)) (node (lf 10671579287) (lf 5973385241) (lf 10671579287) (lf 10671579287)) (node (lf 97318121808009) (lf 135805726941351) (lf 97318121808009) (lf 97318121808009)) (node (lf 30239925518358) (lf 17114783927) (lf 30239925518358) (lf 30239925518358))) (node (node (lf 5435957257) (lf 119310502125705) (lf 116560312827956) (lf 5435957257)) (node (lf 12953329817) (lf 123709890978005) (lf 12953329817) (lf 12953329817)) (node (lf 7449485359) (lf 128108608659657) (lf 7449485359) (lf 7449485359)) (node (lf 106115288703129) (lf 69827176546398) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 86871620378770) (lf 14027432137) (lf 1867876) (lf 86871620378770)) (node (lf 6778331173) (lf 139652943790238) (lf 6778331173) (lf 6778331173)) (node (lf 4362477585) (lf 15906676941) (lf 4362477585) (lf 4362477585)) (node (lf 69823350956079) (lf 3293449) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 1794203) (lf 120960574963908) (lf 1794203) (lf 1794203)) (node (lf 127005875314855) (lf 15772475619) (lf 127005875314855) (lf 127005875314855)) (node (lf 1499315) (lf 1153052362061512880) (lf 1499315) (lf 1499315)) (node (lf 140200551833775) (lf 3293521) (lf 140200551833775) (lf 140200551833775)))) (node (node (node (lf 110512261177481) (lf 125908377247941) (lf 105564391079976) (lf 110512261177481)) (node (lf 35736342749209) (lf 123709622493337) (lf 35736342749209) (lf 35736342749209)) (node (lf 8560118009301034123400) (lf 9076843046387410583718) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 9076653869361651925158) (lf 17114816747) (lf 9076653869361651925158) (lf 9076653869361651925158))) (node (node (lf 11879456909) (lf 1794253) (lf 1490998) (lf 11879456909)) (node (lf 15101075617) (lf 15101305045) (lf 15101075617) (lf 15101075617)) (node (lf 7449600047) (lf 15638241481) (lf 7449600047) (lf 7449600047)) (node (lf 833265998702641304) (lf 9445881521099734106334) (lf 833265998702641304) (lf 833265998702641304))) (node (node (lf 13745439023113) (lf 15101206673) (lf 125357748158536) (lf 13745439023113)) (node (lf 125906229436579) (lf 141302345490653) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953460911) (lf 16040943847) (lf 12953460911) (lf 12953460911)) (node (lf 12953575607) (lf 3162383) (lf 12953575607) (lf 12953575607))) (node (node (lf 10738679948) (lf 720918) (lf 10738679948) (lf 10738679948)) (node (lf 1035923583082487970) (lf 59380608049188) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 1466515) (lf 2056439) (lf 1466515) (lf 1466515)) (node (lf 4362584096) (lf 3309935) (lf 4362584096) (lf 4362584096))))))
set_option maxRecDepth 65536 in
private def p2480645 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9fa234c21904e1 0xc3a145c0510516 0x3dc08f446b81da 0x384002446d867a) (w 0x2bc019446f81b6 0xe841224471817a 0x6ec1094473873e 0x11de1a883aa88eb)) (q (w 0xbfa23cc16b0309 0x9941c9447b81ae 0x11f605381fe84cb 0x11fe05a80c70065) (w 0x60a240c0d90305 0xf4c1f3448381aa 0xd4c1d543d38056 0xd4415983b087cf))) (q (q (w 0x11861968460890b 0x121e0c180d30241 0xb04244c2b90489 0x5ee0bd80048917) (w 0x62a246c2c7076d 0x7540fe448f82ea 0x6dc0dc841e8923 0x107c06284268927)) (q (w 0x125e12d823c892b 0x9d21f6c40507d9 0x56c0194499871a 0x56c07a811e8937) (w 0x127e0f3819c893b 0x79c250c3850349 0xca24fc0f5093e 0xc9418044a383c6)))) (q (q (q (w 0x12961bf81c88603 0xf9a079c0f30009 0x52401943e7873a 0x12a607a8032894f) (w 0x48608f80c90241 0x12ae0f681ef0065 0x129a091c1230261 0x24e0e481cd0126)) (q (w 0x5ea251c1e10945 0x96c173417b82f2 0x12b60b18208894f 0xc1a257c0e3031d) (w 0x86418244b185ea 0x5360a6811e8967 0x8b225ac37b0759 0x3ba01bc231006e))) (q (q (w 0xe741d54105820a 0x1140a28032896f 0x59c0af8032828b 0xd54179830482bf) (w 0x5760ae80328973 0xc6225dc0550065 0xc6225ec35f05ee 0x12fe1b18395044e)) (q (w 0x130607282210611 0xbc410c83370611 0xf8c1fe83f08987 0x77601581dd07e3) (w 0x3040b081bb0421 0x5dc0ef81c8898b 0x87610e8308898f 0xde2264c0630231))))) (q (q (q (q (w 0x12c13744cb82c6 0x133e19c8306899b 0xc12268c335060d 0x67a269c217067e) (w 0x36418044d581ee 0x13660aa820089af 0x6521f0c3e10055 0x5ac0c1419580a2)) (q (w 0x13761bd83ae89b7 0x63a26fc37f033d 0x6bc24f44e182e2 0x138e026827e893f) (w 0xeea272c021023d 0x1d404144e7873a 0xd361a6812c89d3 0x9b614b804b04d9))) (q (q (w 0x58c10844eb8566 0x13be1ce83ac89db 0x13b60dd80b709d9 0x7bc01981610425) (w 0xf340dd84ed03da 0xf3410644ed816e 0x110a278c1e5016e 0x35427881b109b6)) (q (w 0x112c20a84ed084e 0x12d4241444b89d6 0x13c625a818289db 0x1082162c2430589) (w 0xa4c13544ed89da 0xc1a225c2b30896 0xd04279c35505e6 0x1204069844d09eb)))) (q (q (q (w 0xae4122816b09b6 0x13de21e844b0582 0xf14244c3610911 0x96416e84730956) (w 0xf1227cc3cb04be 0x105a1e2c3c706fe 0xf1e1a0818301b2 0x105e12783610489)) (q (w 0xde41bb824f0911 0xf2c205816b078e 0x11a1e3c4f902c6 0x31423a40478036) (w 0xf2c27b8163078e 0xca1e3c44b09d6 0x3ca0fcc1f703f2 0x7e40d0819f00a6))) (q (q (w 0xe5c00d801702f6 0x1540d040f38366 0xf0c1b3838b0066 0x11d61cb81f9078a) (w 0x9442398489077d 0xb6c23a8165008e 0x6cc1cb806f05c6 0x30c23a404781e6)) (q (w 0x11e0d9804705c2 0x844079c1610935 0x832128c2e105a2 0xe2c0cf80f508fe) (w 0x7ac0d782510786 0xe5c1e58047081a 0x11e22584eb078e 0xb44128c15f041d)))))) (q (q (q (q (q (w 0xd84160824485b7 0xe5c1e183c10552 0xf2c0f9844b0746 0x35426d42e38896) (w 0x11c20f843d078f 0xb440af447385c6 0x3141e782a305da 0x11fe25583c488eb)) (q (w 0x10aa230c4610845 0x10ae23083330656 0x11fa230c3610915 0x11fe1b7825f05ba) (w 0x1204245842906aa 0x11fa240c3cf0906 0x12041bd83af06a2 0x57a1d7c3cf0566))) (q (q (w 0x11fe0e4820f00e2 0xb74168815f06e9 0x7941e242dd879e 0xf3c245835505ba) (w 0xb7623083af068e 0xd1e19a82f1097d 0xdd606c80d50851 0x11141a984dd0305)) (q (w 0xb741a3837509b6 0xaa420b42dd8566 0x11d4176837706f2 0x101c24a833f0546) (w 0xf3c16c80d506ea 0xb6c176434784b6 0x102c06282a303ca 0x96c1a3818302d6)))) (q (q (q (w 0xb8c02384eb05ba 0x11e2258473079e 0xb6e0f481e70065 0x91216ec35b0919) (w 0xddc1bc824f0692 0x840b1848685c7 0xcfc241842d0376 0xe741a9841908ce)) (q (w 0xacc25a83ad0762 0x6c40ef820c868f 0xdd614a826a8693 0x6840cf80550951) (w 0xacc1ba8462875b 0xd6c1bb4347868e 0xacc277834686eb 0xd1c277844e868f))) (q (q (w 0x11e15984eb008e 0xdda1a3c28504d5 0x10521d7c33b06c6 0x7121d8c293052e) (w 0xf8a0e2c1cb0716 0xfc401541cb87fa 0x100c1f441db83b6 0x11e21f1c02b07be)) (q (w 0x8403743e98096 0xff615184a687e3 0xea220ac3a5038d 0x12c0c243a9873a) (w 0xe5c1d183c8882f 0x72e0e5802a8793 0x84220cc05104f9 0xd32214c1eb079a))))) (q (q (q (q (w 0x7cc1e4414b8296 0xf260d7849c869b 0x1062216c32505fd 0xca423d4419850e) (w 0xeb60d983ac8653 0xaa1efc3df0055 0xfbc0b6402b87ca 0xf7e20183de82db)) (q (w 0xf5a1eec40507b9 0xfe41fb43d787f2 0xae1fc802a87cb 0x121ecc3f307b1) (w 0xe0419043ef80fa 0xe14252431d863a 0xe9c1f781c88643 0x1dc1d384c68703))) (q (q (w 0xa34148841087df 0xac61d382b087e7 0xfde04b804900b1 0xc121fcc16f0311) (w 0xfaa10bc217066e 0xf8c05643e587ca 0x21c04483ba815b 0x5bc0d4818a8777)) (q (w 0x42600881088807 0x83a202c0a70401 0xa6c22e444582a2 0x112e00882308537) (w 0xe6417c80f90635 0x554202444f8676 0x11ce15a84ee88c3 0x3f216ec2dd06dd)))) (q (q (q (w 0xd4c23d414f829e 0x86424c830888eb 0x1206028819888f7 0x68a243c12b01a1) (w 0x12ea0d1c16f035a 0xb6c0cf81a101f6 0x5940ae44898362 0x596066812c82bb)) (q (w 0x122e0bf80750391 0x7fa0b2c14702c9 0x9d2246c1d30142 0xe4413944958542) (w 0x1276178831e8937 0x92252c00b0445 0xc121edc3df07b6 0x86413c44a5894a))) (q (q (w 0xc4e0758312894f 0x2a60ac80a90401 0xc6a0acc05104fd 0x67a17bc35f05ee) (w 0x12a607b83990366 0x12ae037809100d9 0xeaa244c3990911 0xd4c0c184b586f6)) (q (w 0x1540d244bf81b2 0x5840ad82db0066 0x36417f41a58376 0x6dc0c544dd86a6) (w 0x676250819c89d7 0x1211bc237044d 0xa8413c44a181ba 0x15e04b805689ef))))))) (q (q (q (q (q (q (w 0x25e0f683670781 0xde20a4c1490259 0x12402b44f98496 0x46c003811e8093) (w 0x9cc1248224800f 0xaec122405784ea 0x7cc1e0411b8586 0xe741db42498746)) (q (w 0x13ee164827a876f 0x127227ec3270621 0x5dc0cf449d8672 0xe6424e44ff83be) (w 0x5240e6449d81ee 0xc00082430702 0xbfa03ec07d02fe 0xad41364149864e))) (q (q (w 0xc9e10c827484db 0x162021c0430045 0x3840c643818956 0x1406142827c8957) (w 0x85a269c35709a5 0x5f4243421785e2 0x134617884d0890f 0x1f204bc3cd012d)) (q (w 0xbec243407d874e 0x8641508498890f 0xac2282c4b30a07 0xf8c05542b180ee) (w 0xf8e05c84e88157 0x1052283c0270109 0x1dc0e4434b8696 0x4a40e34415874e)))) (q (q (q (w 0xffa094c3a503c2 0x34030402b8056 0x1c4041400d814a 0xffe06f84e0814b) (w 0x62a284c351096d 0x91c1b8450b82e2 0xe2c04b424786ee 0x7860f081c4812f)) (q (w 0x652162c2410589 0x6ac0c4419582d6 0xfe60d583f886e3 0x14360d5816f0315) (w 0x1382248c1550921 0x6dc285450f81a6 0x5c40d6818a836f 0x66607681988317))) (q (q (w 0x632288c15503f9 0x3f2289c16f035a 0x98c00240fd819a 0x145e06f80e70a2b) (w 0x912156c2ad0725 0x88413a421f843e 0xc2610f83088a33 0x8d6139823504ed)) (q (w 0x1e07b800702f5 0xeb20bdc2970535 0x3e418f41f983f2 0x30405880328537) (w 0x69607b81a48a37 0x4e11880370025 0x114a14dc2f90535 0x39c00242f988e6))))) (q (q (q (q (w 0x51c07f447381be 0x71a07fc1a7038e 0x3fc066c1a7019a 0xd601a80aa81ff) (w 0x3fa140c2c90501 0x86c27b40ff82ee 0x147614484fa89ef 0x8e2282c33f0a09)) (q (w 0x9f211cc219067e 0x147422a451f8116 0x12ac06d80048a43 0xad41a34523831a) (w 0x149e239818e8a4b 0xc7c18c80c9029d 0x53e00482248193 0x99218fc21f04ed))) (q (q (w 0xe741be426582fe 0x14a60dc850a86fb 0x136a295c3250619 0x5d40c6452d81b2) (w 0x130c28b827482eb 0xe9418f42758432 0x104a18fc389074e 0x103a1c4c2990762)) (q (w 0xc3a1d8c453099a 0x1434205430f8276 0x44199810c899b 0x2600482228a5f) (w 0x1352111c0df0961 0xa0c13d44b18732 0x8a41a284968507 0x13562478472892f)))) (q (q (q (w 0x2aa298c01b00dd 0x12a422c40898112 0x51c07e40ab881e 0x51e126814e81fb) (w 0xe220a7c3990535 0xe640d2429b85b2 0x3360bc80cc834b 0xc0a0bcc39703f1)) (q (w 0xe404441f9865e 0x63201cc1ff03fa 0x5c02b408981ce 0xc4c0ce40178042) (w 0x9fc141804d076a 0x12c424b4057839e 0xc0e15181b30042 0x53c005c00b0009))) (q (q (w 0xbc419a84d1060a 0x8861108278829f 0xe4a189c34308f5 0xd5c1824389874e) (w 0xf7c1fa8254876b 0x5dc071837087bf 0xfd61f3845686e3 0xdda01cc1370071)) (q (w 0x142c2044497868a 0xac615982b08953 0x139c1dc803903f9 0x148416c8039873a) (w 0x2ac02b84508a67 0x10fc0bb81b30606 0x71a02bc1d5039e 0xa1402b40ab8256)))))) (q (q (q (q (q (w 0x15e299840f0a42 0xff4095c2c704f5 0xacc20785210172 0x1142181c28509de) (w 0x80401a810d0666 0x3540eb81d902aa 0x5c41f1852683af 0xfd427782b30866)) (q (w 0xc0c02b842103ae 0xe4207852105b2 0xc1a01cc52105b2 0x9340044057894a) (w 0x75e07880d08013 0x120ecc4d90841 0x39c06f824d80ea 0xacc22b818f0106))) (q (q (w 0x2740b884ef07ce 0xdc421f41d983b2 0x12bc22b430388ae 0x7541f3830286e3) (w 0x12c21941d983b2 0x764025c29704de 0x5c41f3837083b3 0x9bc0aa842084df)) (q (w 0x76602581d903fa 0x1062137c1350401 0xfec0ec82b5059a 0x74c135815707a6) (w 0x23c28041d3852e 0x55c0e981dd0116 0x22e137820103b2 0xe4a047c28702b1)))) (q (q (q (w 0x71c133814b019e 0xe8c20a848b0782 0x141628506819f 0xb7c0424159825a) (w 0x39c0c74027804e 0xf04013800483a7 0x334019814b069a 0x71c04e843f072e)) (q (w 0x1c4245805b0092 0x562013c1710392 0x110c0198397019a 0x9a42458071004e) (w 0x72402481c7013a 0x116c053805b02e2 0x23c0ee813303b2 0x28c04f81cf03b2))) (q (q (w 0xe8c22d40278116 0x9e0ec80270117 0x27e15a829704d5 0xf14175836708e1) (w 0x110a051c2590582 0x912066c42f04da 0xe0c1b0826b0562 0xb1c1e183c50146)) (q (w 0xe8c1e580510a02 0x4ce21f8297039e 0x4cc06683e90865 0x4ac1e140cd804e) (w 0x3341cb81cf0796 0x574123412b852e 0x69c0d081c3022a 0xb441de8501009a))))) (q (q (q (q (w 0xe5c1e580a3058e 0xe841cf82450716 0x73c0fd805b0256 0x10e2051c027019a) (w 0x9e01380a3013e 0x28c013826d08a9 0x27e0ec845a804f 0x28e23e8027804e)) (q (w 0x33a047c08f087d 0x7cc134816f072e 0x143421340cd8796 0x33c0138510819f) (w 0x9e04780a3019a 0x23e1ab833f06dd 0x12a051c12f0755 0x7c11d4027804e))) (q (q (w 0x9e013809e8097 0x27e1a980d90291 0x114a066c21f0769 0x54c0fe40cf804e) (w 0xa4413f411583a2 0xac1ae412b80a2 0x5bc0d4819e8057 0x4ce23984c2825f)) (q (w 0x5260b781ab0955 0x11d20acc35305fd 0x35c20f419f8662 0xe0403641c3889a) (w 0x76612e837683a3 0x9220b9c1730009 0x1304250423b86c6 0x912124c3130686)))) (q (q (q (w 0x3042514267842a 0x12c2136c2130416 0x133a003c33d000e 0xcfc259426f85e2) (w 0x21c09d8034850f 0xd60fe8107021a 0x21e1d383a50489 0xbf201cc0270071)) (q (w 0x7a407942b186a6 0x4b20f4c213041a 0xd441d441418282 0x7e61a981f8858b) (w 0x11ea166c3d90801 0x25c0bc42df8542 0x10a41cb84c50a36 0x25e0d78163079a))) (q (q (w 0x84c0bcc1670945 0x19424f4303841a 0x5dc0e340658a36 0x58c107431383be) (w 0xdc601a8200869b 0xdba1c0c1b50a15 0xcd422c43a986aa 0xed62368458866b)) (q (w 0x1162114c30b0451 0xc5c22c42f185e2 0xd8e1b18458862f 0x116218cc31908b1) (w 0xc7422c431b8636 0x4061858100863b 0x116219dc33b08b1 0xe6422c4337866e)))))))) (q (q (q (q (q (q (q (w 0xce619c84588733 0x116219ec33d08b1 0xc5422c4395872a 0x3de07b8458862b) (w 0x11621afc35f08b1 0x3e422c436586ca 0x3ee07d845881f3 0x11621dec4c308b1)) (q (w 0xc2c21543af875e 0xf66227845887a7 0x116210bc21708b1 0x134422c43e38912) (w 0xbde17b845887d3 0x11620d2c1a508b1 0xc2c07f40c98192 0x9d613a845881ff))) (q (q (w 0x1162185c49d08b1 0x12f422c414f829e 0x4ce099845887f7 0x1162003c00708b1) (w 0x8ec22c426f84de 0xff60da82128477 0x12e1a2825d0095 0x75a0d3c399034d)) (q (w 0xca0ebc17d024a 0x8340a18091008a 0x80406a8034808b 0x3cc02a819c806b) (w 0xf52048c1bb040a 0x5600a802507ba 0xb6a012c1eb012d 0x146a003c0070036)))) (q (q (q (w 0x25e1a4820b03ce 0x9220a1c4a30391 0xcf418e41e78542 0x9261b183be840b) (w 0x2260d6816f0111 0x25c058c0b102bd 0xe541b183c0812f 0xefe0dd84e4835b)) (q (w 0xd21eac4b50905 0xa8413a403582aa 0x306060853087bb 0xa1a200c39909fd) (w 0x1c1da441585e2 0x3d4264849e800f 0xa3413d43b58a36 0xefe0b183be84f7))) (q (q (w 0x115214ec29d08a9 0xf3c22a40bf817e 0xa7e14f8454879f 0x11521e8c3d108a9) (w 0x2e422a40bd817a 0xafe15f84548173 0x11521e5c3cb08a9 0xaf422a42c18582)) (q (w 0x96612c8454857b 0x1152167c2cf08a9 0xb8422a42d185a2 0x96e12d845485c3) (w 0x115212fc25f08a9 0x31422a42a38546 0xade15b8454818b 0x1152172c2e508a9))))) (q (q (q (q (w 0x2d422a42b98572 0x2ce0598454816b 0x1152057c0af08a9 0x30c22a40c7818e) (w 0xbbe17784548187 0x1152174c2e908a9 0xb9c22a42eb85d6 0xbb6176845485cf)) (q (w 0xb52169c2d905a5 0xb6415242d585b2 0x23e12b808e854b 0x3020f4c1af03d1) (w 0xd141df40c18376 0x25e0d8809684af 0xed2003c1bb000d 0x8fc06642d98376))) (q (q (w 0xa8c06282ee819b 0x57c1b28376847f 0x96c1bc43b58066 0x9d614e827486f3) (w 0x9841dfc2b704e5 0x109e0af82e28833 0xab20bac0e302e9 0x25c1a442ab8556)) (q (w 0x400180e8812f 0xe02981a28003 0xea2074c3950491 0xadc23441a386be) (w 0x13cc184424984c2 0x31c05a83b4855b 0x32c00542b787a2 0xd541d2834f0002)))) (q (q (q (w 0xbc41af84f30972 0x7e00f811c8613 0x8f21a4c34506f1 0xe64001423d84b6) (w 0xb6c06381e88007 0xd7e14684fa869f 0x3a21bcc48f0009 0x97c1bb40e9859e)) (q (w 0xed625181c68753 0x5d2214c0bd0065 0x4f401541758372 0xcf407b82f68857) (w 0xdc046842a85ef 0xa0c13f84fd061a 0x2e415182ee811b 0x1e4019428384b6))) (q (q (w 0x100203cc17f0286 0xd3a0bfc1af01ee 0xf44105434f87a2 0x6be0d78163069e) (w 0x146a0c9c19304f9 0xb241db415b82b6 0xb2615a826a84fb 0x12b21a7c16b06f9)) (q (w 0x96c1b743b78376 0x1ee03d81c48803 0xfc2215c3d105d9 0xadc17543f18546) (w 0xd361e8834c8873 0xbba052c0a502bd 0x113614e844384b6 0xa9a227c25f0945)))))) (q (q (q (q (q (w 0xa9e17582e904b6 0x2ce06180b30065 0xeda003c1a5000d 0x822032c06503be) (w 0x69600d80c385b6 0x6cc04882d90232 0x30425d806a8123 0x24407a851b0366)) (q (w 0x56c16c406580ca 0x672032c06503d2 0x6cc088801b05b6 0x146c033409180ca) (w 0x117a060c1b3093e 0x446012846307ce 0x442029c0530181 0x44208cc06501ba))) (q (q (w 0x14c08c800501ca 0xa7c037411180ca 0x27c2334119818a 0x194072802506be) (w 0xd7c21d415b800e 0x384012811902b6 0x38608880650366 0x4440d9835f0231)) (q (w 0x119c04f843a8233 0x19406e80db004a 0x38408c8005000e 0x6ba003c11100a6) (w 0x1c012846506be 0x822003c3450222 0x154079811f0336 0xf2428d81b30182)))) (q (q (q (w 0x43c1044007800e 0x6cc07a851b00ca 0xa940d7402583be 0x94003826904ae) (w 0x6cc05b806e800f 0x18c0d24007800e 0x1c08b81b30122 0xa8c11e400780ca)) (q (w 0xe0c1d640258042 0xd1401240538722 0x18e1e581ac804b 0x98c0b781ab0a45) (w 0xc4409e80ee80cb 0x4dc0fe4091861a 0xf2c1d7409f827e 0x18e1d180628183))) (q (q (w 0xf4405f82bf0899 0x3861e8834881b7 0x82a05ac0b502bd 0x2d41054045808a) (w 0x42205ac3d1041a 0xcb423540ef8666 0xb1c22782ea8213 0xe4a087c1cf09ce)) (q (w 0xf7a088c2f502fa 0xa74124403d807a 0xabc04c82d4822f 0x12040c981968133) (w 0x16613180588233 0x2ae1d2817d0155 0x10e035804300d9 0xfaa036c0af0851))))) (q (q (q (q (w 0x246048801307ae 0x18209bc13f061d 0x3e00782330076 0x147a01dc0b305d9) (w 0x484080413d8596 0x5600a81308243 0xf841f683db0245 0x80405080a901aa)) (q (w 0xccc00a412382aa 0x4ec09c80d5020e 0x55420280a903fa 0x93c12240158246) (w 0x48e19384a704c2 0xdca098c25b047d 0xaa4176413982ce 0x96c15182b70262))) (q (q (w 0x64e292845282b7 0xea03dc1e300f5 0xcdc10e403b84b6 0x1140d0419781ce) (w 0x11c1418448808b 0x3c409380d0808f 0x28c08540d185f6 0x9c2051c01101de)) (q (w 0x102a077c24b049e 0x3c621e8441004e 0x47a085c25d06e9 0x9c22e411f8242) (w 0x5408641218822 0x834058826c802b 0x2c40bc826c8163 0x128c06383028163)))) (q (q (q (w 0x4360b5843e818f 0x9141148357042d 0x86411c81170972 0x45e14e825b067e) (w 0x9ca093c2bf04f1 0xf440984179857e 0x66e1e5823a8263 0x2d20cec22b044d)) (q (w 0x16205ac3d1018e 0x12ea011c023005a 0x2cc037806b0036 0x79c13184948037) (w 0x3a422d402d8432 0x2ce12d80c080b3 0x54405983e708b5 0xcbc211832503fa))) (q (q (w 0x754031845a8167 0xc9420e80b3039e 0xf9c0cd845a80c7 0x18e19280630732) (w 0x19e035823700cd 0x2ce193851705bd 0xfca060c1210891 0x5dc1c440c780b6)) (q (w 0xae417540e984c2 0x4e612e81388243 0xee20cdc47707d1 0x73c25182030216) (w 0x98414f83be8217 0x6b61c584de834b 0x4f4145815703b9 0x29c100813509f6))))))) (q (q (q (q (q (q (w 0x9520eac29908fa 0x8b404f810507ca 0xdc18683110462 0xdec069819b0656) (w 0xa440c2818708f2 0x115c0ea811708a2 0x27e0138453097e 0x7fc11781350079)) (q (w 0x13c02e805f0402 0x45c228809f04fe 0x114c22b81d50522 0x116a01ec4bf004e) (w 0x35400a404f8796 0x1761b1845a802b 0x13e202fc2410199 0x114097409f84b2))) (q (q (w 0x116a022c1a902de 0x89c18540cd859e 0xb6281802c820b 0x46614880510231) (w 0x50201cc03908a5 0xe6417b40cb8196 0x4d619a81a2825f 0x65a070c16301c1)) (q (w 0xa84059414185e2 0x6161d382648167 0x149a0c3c39d0771 0xa8c01d41978722) (w 0x18e19880628077 0xc2200dc1b30035 0xf440ad419b866a 0x68e1e8843882b7)))) (q (q (q (w 0x116a01ac03d0069 0xe7c22d41a9872e 0x78e1d0845a83ab 0x116a0f3c39508b5) (w 0x7cc22d41e9879a 0x7f61b0845a83e7 0x116a0ffc36708b5 0x79422d41eb83d6)) (q (w 0x7de0fb845a83cb 0x116a0f6c1ed08b5 0x7d422d41ef83de 0x80e1e7845a83eb) (w 0x116a10bc2d108b5 0xf0422d421d878a 0x8be1e1845a8457 0xb4a119c3b305ad))) (q (q (w 0x1741b742378766 0x10b402e4239809e 0xd6c295805c8477 0x8fe0ff822a847b) (w 0x12a120c15d092d 0x8a40ae8345013e 0x2f4090404b8066 0x4861608244813f)) (q (w 0x26e0f880710135 0x8c20f8c1f30455 0xa7c0bc4231851e 0x51e0a380848493) (w 0x812127c33b0801 0xcec0ec425580ba 0x95e19e84ca83b3 0x97604a80bb0065))))) (q (q (q (q (w 0x90c018812d00f5 0x4b60f2822a80f7 0x22c02e81e903ce 0x78c0ea824484cb) (w 0xed40b383a883ab 0xe1418a831701fa 0x3f61e8839906fe 0x13c0ea80590489)) (q (w 0x7bc0f6803283c7 0x5ec14a841083db 0x7c60d481f082f7 0x49a067c0cf081d) (w 0x7a41154147828e 0x7a4108426980ba 0x89c18c421182ce 0x9c601e843284db))) (q (q (w 0x754134427f82e2 0x10aa141c1e703da 0x2e4173428f818a 0x25e1e880968523) (w 0x83a04dc0550135 0x2fc08780bf014a 0x43e19e8238814b 0x6860d481f30341)) (q (w 0x1160f581a90089 0xddc123825f0505 0x1c401941f380ba 0x26410e41438286) (w 0x1c405f82508133 0x94605f820e8473 0x83410981ef02bd 0x79411741ef816e)))) (q (q (q (w 0xafc14f81468427 0x7ce10181f2828f 0x97e05f81e50699 0x6860bb84e30341) (w 0x15400e815f0185 0x76150806b00de 0xa0a01dc2170075 0x7a419d81d9048e)) (q (w 0x22c0fa823e80ab 0x7f4194824e80d7 0xae41608485048a 0x1124151825b05de) (w 0xd4c05c804f03f2 0x13c22640c388ae 0x107c0e180c283b3 0x70e04581f08187))) (q (q (w 0x115c06180630561 0x73c0ca843c8187 0x174045822b0386 0x13c206842d03ce) (w 0x67e0cf8456832b 0x63c069806302b1 0x101c01e827f0836 0x115c061819f083e)) (q (w 0x30e151844280c7 0xc6a018c0310075 0xaf413c403b8676 0xa7420c824504ce) (w 0x2e424983f082b3 0xcbc17e41f18206 0x7e622b81f586a6 0x11240f880470861)))))) (q (q (q (q (q (w 0x11e229806303f2 0x23411e80f70409 0x115c2248227065e 0x13c023408d850a) (w 0x11c05c8146808f 0x10402782ee828f 0x8541fb80810052 0x2e409384f700d2)) (q (w 0x1a6010829f057e 0x96c02e80310481 0x18c034814683e3 0xb941174069808e) (w 0x5c24d806f05c2 0x7dc0d683ad00a6 0x6cc00d802f01ea 0x11c14f80690352))) (q (q (w 0x7f41b7401780c6 0xae41608485048a 0x10f4095840c8037 0x85c153402f802e) (w 0x12c1ac4047815e 0xd240fe81ff00ba 0x6c023815d0482 0x18c046834504b6)) (q (w 0x13c229802f002e 0xd4c06c81948037 0x964125810e808f 0x34c14e8225085a) (w 0x1941fc827304ee 0x18c02384310292 0x6c15f802f002e 0x17200bc45706a6)))) (q (q (q (w 0xc401282410452 0x7d4228401b84b6 0x115c031804f0036 0xbe02781f08037) (w 0x11e00b801b019d 0xcf41fd82470489 0x12e02c81e700ba 0xbfa029c52d08ad)) (q (w 0xd4c208832f0a1e 0x2bc0fe824080b3 0x16412d844d02b2 0x14c219804f057e) (w 0x6c22b804700c6 0xe34077835880a7 0x104418d829d049e 0x17407b812f009e))) (q (q (w 0x137426b8323065e 0x6c029840b0352 0x16622b8063008e 0x16420481ab0951) (w 0x6c029840b00c6 0x12c089850a8037 0x13c158832504aa 0xd4c11383ab0736)) (q (w 0xf422b80630866 0x1b40ec404b802e 0x11bc10d800501a2 0x5640bc827904c6) (w 0x9fc15f804b053a 0x5c01e80630866 0x72200bc01b008e 0x22c0f281710472))))) (q (q (q (q (w 0x22c109401b8406 0x12e0f28016808f 0x14e296801b0835 0x166191832503e5) (w 0x14e22b8053002d 0x85c0af805905fd 0x16411d821c80b3 0x7ac022841b01b2)) (q (w 0xd4c0cf8053083a 0x14e00b820308ae 0x5c0b1820304a1 0x108200bc0530096) (w 0x46c11a404b833e 0xc741c6819d086a 0x17409780f70636 0x9c229803d067a))) (q (q (w 0x12fc21940538352 0x16602584570a52 0x1022031c52d0865 0x10ba029c053097e) (w 0xbf2032c40b007a 0x18c0328053064a 0xa2c207405386a6 0x55c09e81dc80c7)) (q (w 0x29c23e820102a6 0x14c0318289099a 0x5c22b844700b2 0x53408f404b8096) (w 0x83c12e822e80a7 0x7a404581e500d6 0x82c04a814480b3 0x794096822f041a)))) (q (q (q (w 0x4940a540658116 0x2ec0e380990286 0x16410783850642 0x1660f481e50116) (w 0x35c20d806982c6 0x5c22b84d70602 0x2ec0f6406b8096 0x6d40b183fd0416)) (q (w 0x1ac02581e90842 0x41c0a8805880df 0x10fc07680d7064a 0x1ac03781e9008a) (w 0x5e025801708ae 0x11621280070881 0xf8a035c10d0305 0x22c096406f8716))) (q (q (w 0x12c0f4805d011b 0x23200bc01703ce 0x7a40f7404b870a 0x2560da8420811b) (w 0x142a00bc3f5002d 0x62c20e4095812a 0x25420d4099880e 0x24e1268092814f)) (q (w 0xe6407d83650075 0x2961e880a48077 0xc62057c461088d 0xfec0f140bb80ba) (w 0x79c178833500be 0x4ca068c227002e 0xc641c9822704c6 0xcd402e805f03aa))))))))) (q (q (q (q (q (q (q (w 0x35e00b81e705e2 0x63205dc2270175 0x6e4071817502e6 0x5c17883390982) (w 0x174059826c81b3 0x5c0f382f1066a 0x3be1ee80168167 0x5a07ac4d5002d)) (q (w 0x86400b40f78686 0x38e071801681f7 0x5a087c341002d 0xbd400b411385e6) (w 0x47e18380168237 0x5a092c305002d 0xcfc00b412b86ae 0x37e06f8016825b))) (q (q (w 0x5a073c0e7002d 0x37400b40e581ca 0x4be1aa801681bb 0x5a099c4d3002d) (w 0x146400b413d843e 0x51e2828016828b 0x5a0a4c223002d 0x15c00b414d8442)) (q (w 0x23e047801680af 0x5a0a9c31f002d 0xfa400b414f829e 0x56619a801682af) (w 0x5a0aec3bd002d 0x9bc00b417385e2 0x5e6143801682eb 0x5a044c089002d)))) (q (q (q (w 0x9d400b418383a6 0x65625c8016831b 0x5a0cdc19b002d 0xab400b4135826a) (w 0x67e20a8016833b 0x5a0cbc197002d 0x50400b41118222 0x48e09180168283)) (q (w 0x5a016c02d002d 0x13d400b41ad87fe 0x4160828016836b 0x5a08bc117002d) (w 0x5bc06b401780be 0x35e0d5842080bf 0x5bc06b80f50311 0x442057c40f015e))) (q (q (w 0x57406840d7874e 0x18e031843e81a3 0x112a07ac47702e9 0x5d621081118666) (w 0x57422880c701ea 0x31c0ba40f5873a 0x5760c680e308a2 0x34c0ae84db0865)) (q (w 0x103c21f80f502eb 0x18c06840f580c6 0x10fc031817501ea 0x14240cf4063881e) (w 0x3d60cd824481a3 0x3a60ac801701d2 0x18c0bac4030865 0x55c057815c8313))))) (q (q (q (q (w 0x10cc0c484b706a2 0x1142057c40f00c6 0x108406882990222 0x2bc01e844702fe) (w 0x442068c063081e 0x45c063c451018e 0x111c0bf842101a2 0x103c03180af007a)) (q (w 0x67c1a883d4815f 0x111c0bf8421018e 0x103c02f8433007a 0x10ca01ec0af00c6) (w 0xdf40b4816b09d6 0x10ca02fc03d087e 0x18e01e80d9069e 0x18c2108491087d))) (q (q (w 0x17e21f805f088e 0x89c0ab8001029d 0x60401e8007033e 0x602f81750a12) (w 0x1408380eb0005 0x144c19980d301be 0x264044815508a2 0x10cc22380ef01b2)) (q (w 0xe0c8803d00b6 0x1e01e802d0209 0x5cc0ac801701e9 0x60400380e8802f) (w 0x17c1cc80010006 0x514002400182e6 0xe130818501ae 0x1e01e80b30865)))) (q (q (q (w 0xc6401e802d044d 0xa84113402d82e6 0xc6401680170006 0xf40b9805d02b2) (w 0x4003818103ce 0x74401180428003 0xbe2001c14d04e6 0x1cc04040078002)) (q (w 0xa0a00bc0290066 0x7a402a808f02ce 0x40c9402380ba 0xd341e8810a805b) (w 0x2fc19e839d016a 0xe42234033805a 0xcc021c001007b 0x15620b840e8067))) (q (q (w 0x152011c0330045 0x422980f102d6 0xcc011802f0866 0x113c12b4023805a) (w 0x12dc1a883d1069a 0x401e802d017e 0x79c0b980ba805f 0xcf4011802f0067)) (q (w 0xbe0df80b48047 0x48202fc023005a 0x4c412d815b026a 0xb402f833b07a2) (w 0x156086805480bf 0x17e000805f0079 0x5cc18c80fd0639 0x32408f406382b2)))))) (q (q (q (q (q (w 0x8e4128832106d6 0x18c1ad8187039e 0x5cc0ac83d1044e 0xf402f8023005a) (w 0x56401940238002 0x17e0118264807b 0x13c0618485049d 0x111c013840f00ba)) (q (w 0x2e401e800108a6 0x114c2238027081e 0x4016802300be 0x23c09a81e28047) (w 0x564027803304b6 0x38c270402780ba 0x114a01ec0230067 0x32c0e2405d8002))) (q (q (w 0x42c09a823904a2 0x17e05a83d104b6 0x2416080750101 0x5cc09280570016) (w 0x8cc0d140098002 0xa4020807700e2 0x121409580850106 0x2fc1ce805f0012)) (q (w 0x56427080e701be 0x10601c841e8013 0xde202bc4e10045 0xacc1a3405f8382) (w 0x2e4031c00509d2 0x15c06f80e700be 0x8c016805d0012 0x260168027007a)))) (q (q (q (w 0x8e06682b905d1 0xf4423f8133010d 0x77c0bb80bf02e6 0x15e00083b0807b) (w 0xf6003803d0011 0x3541e884450a5d 0x10dc22e8413084a 0x2b202ec1df017e)) (q (w 0xd6c00783b90276 0xeec07581730636 0x69c026806102b2 0xccc00880a301d6) (w 0x102420d8435073a 0x77c0bb80cf0732 0x40bf805d02f6 0x5fc02e817b00ae))) (q (q (w 0x1c004803d0002 0x3e00080cf088e 0x3c016c02d004d 0xa040268066801f) (w 0xa2413e835b0632 0x240d8839902e6 0x25c0078159016e 0x1ba01ec00f0012)) (q (w 0x6c41cc82690422 0x3c05b803d03d6 0x3e01680430012 0xda400b82ab013d) (w 0x5242438245090a 0x18c06f80f907b2 0x96c01d813300da 0x114c0b7839902e6))))) (q (q (q (q (w 0x5e0a0833b0002 0x10400b81110181 0x103c14b80070a1a 0x24000840308a6) (w 0x24007818b001e 0x114c14d82c8800f 0x62c00380270002 0x11fa000c00f0012)) (q (w 0xa2c21f400783be 0x3e28e80688013 0x76a00bc1130489 0x340cc82cb027e) (w 0x3b408480510232 0x421784090836 0x102c1e38406801b 0x7ec28e800d0012))) (q (q (w 0x3fa004c289001e 0x3600084c70092 0x77c13b81530706 0x3ec21984ed0566) (w 0x36045800c804f 0x3e00780270011 0x5440bc82c500b1 0xcb421f80ed020e)) (q (w 0xb0c15d80170002 0x39c28a82770566 0x5c4053818f01a6 0xe040d6818101f6) (w 0x98c0cb40178806 0x3e00b800e804f 0x114a00bc3870265 0x5940e6400f801e)))) (q (q (q (w 0x5f40a18161003e 0x90c07b811b03ae 0x78200fc077074e 0x6408e810102ca) (w 0x7c03d800501e6 0x1dc03e824301ee 0x39400240198002 0x6603e801901ba)) (q (w 0x3a00fc14b0271 0x7c0a1400f8a4a 0xe94094834b0626 0x7e0ef81770156) (w 0x22c016c20708fd 0xee02c81e903ca 0x841db816300a5 0x86000812d0376))) (q (q (w 0xa840a381950245 0x84212803d81f6 0x112010c0b7025a 0x840c881b1003a) (w 0xf421b401d816e 0x74096843f078e 0x82404d815e803b 0x2dc0ef83ef046e)) (q (w 0xf2010c1b1011a 0x8400e403d825a 0x7a4025803a803b 0x149400e4021811a) (w 0x2c092401d801e 0x1e41c7817d023e 0xec0ff836b02ce 0xee01080590116))))))) (q (q (q (q (q (q (w 0x3e00781b70039 0x4bc09580190489 0x6bc007841b01c2 0x33200cc00f0836) (w 0x4ac1758245096e 0xf441a88485025e 0x7605f80e104b6 0x15400e80db0849)) (q (w 0x740d78420803b 0x91200cc00f0032 0x7c0038017802e 0x1aa003c3ef02ee) (w 0x4b4003401d81aa 0x10cc1e8801d017e 0x5a003c00f0032 0x42c23f83a7074a))) (q (q (w 0x5c405a801b073a 0x1c09683d1017e 0x121416e4007801e 0x96c1e8812d051e) (w 0x5e1ce82a30262 0x96c0968031084d 0x80c01182030262 0x1c15180bf002e)) (q (w 0xb40324007801e 0x7ac045805902ee 0x147400481e90352 0x2c41b6803a8013) (w 0x14740f4802100b2 0x31c20740098012 0x13bc15980a4801f 0x2412f80178012)))) (q (q (q (w 0x64004802e8033 0x6a40f5800c8037 0x3600b80190036 0x11fc10b8385008d) (w 0x80c045825102be 0x3400b81e5018a 0x3604a80098012 0x6dc0068007001d)) (q (w 0x2c13b40078012 0x13a40d68027031e 0x111a004c171057e 0x103c138800b800e) (w 0x3e0678446801b 0x108200bc0e3031d 0x2c13f801708c2 0x3200bc40f001a))) (q (q (w 0x4411840198066 0x11241958019083e 0x42078017022e 0x2f40494011800e) (w 0x54c00480df01ce 0x103c15f827f031e 0x3c0088017001a 0x3602d8009800e)) (q (w 0x45418680370055 0x3e000832b091a 0x242008c00d0025 0xf4228832b001e) (w 0x13ec004800d0002 0x52007c2890016 0xcb4223843302aa 0x4e00780070002))))) (q (q (q (q (w 0xac0e5816d06f9 0xc34188813701da 0x144426c80a90142 0x2c000832d0302) (w 0x6d2007c013001e 0x53409e800501ba 0x92415f812704c6 0x3c0d2829f083e)) (q (w 0x1262009c009000e 0xa7c0da819d027a 0x43c004800f034a 0xafc1318002802b) (w 0x24007829f0492 0x6440de81030322 0x3c08b80130206 0xb1c1484003800e))) (q (q (w 0xa7c116827b04a6 0x5e004828d001e 0x91402781fd0385 0x5c15982bd09de) (w 0x45c2248003087a 0x3c0d28013065a 0xe0008009000e 0x145413982b309e1)) (q (w 0x34c06e80e50866 0x24007829f002a 0x3c15f8016800f 0x45c00383d30846) (w 0x1362003c001001e 0x8b412982e7013a 0x10d413d828d058e 0x45c003832d0006)))) (q (q (q (w 0x4004800f053e 0x419680348027 0x1c0018013002b 0xe00782bf001e) (w 0xc00780270491 0x1e22980038012 0x2400082290049 0x44166835c801f)) (q (w 0xcac14a830d022a 0x40c01c8451087e 0x3c00180070002 0x4600a8420801f) (w 0x10cc0058193001e 0xa140d0400f8006 0x4400480070366 0x64c00784330072))) (q (q (w 0x1a007c0030016 0xa4c0034011856a 0x1e13580068027 0x22000c3d30001) (w 0x341b840158172 0x260618008801b 0x3a001c0030071 0x4400340178066)) (q (w 0xfc01440078026 0x1d416082e300fe 0x1412d800900fa 0x5c40c183230002) (w 0x600a800f035a 0x421081550019 0x5c0018007009e 0x5c40c780d30016)))))) (w 0x1e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2480645 : (runProg 5 (evenMask 217) (s2480645,get4 s2480645 0) p2480645).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  intro h3 h14 h22 h28 h30 h33 h56 h58 h60 h62 h64 h74 h93 h94 h107 h120 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u29 := (R u93 Z1447 93)
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u53 := (R u37 (R u33 Z1883 33) 37)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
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
  have u67 := (R u33 Z3913 33)
  have u78 := (R u33 (R Z3966 u14 14) 33)
  have u39 := (R u33 Z4081 33)
  have u103 := (R u33 Z4082 33)
  have u43 := (R (R u33 Z4087 33) u107 107)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have u59 := (R u60 (R u57 (R u43 Z3002 43) 57) 60)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480645 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z3825,(R u65 Z21 65)⟩,⟨(R u78 (R Z700 u74 74) 78),(R (R (R u43 (R Z2195 u35 35) 43) u59 59) u171 171),(R u78 (R Z700 u74 74) 78),(R u78 (R Z700 u74 74) 78)⟩,⟨(R Z969 u67 67),(R (R (R (R Z2565 u34 34) u49 49) u58 58) u178 178),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1288,(R u121 Z2936 121),Z1288,Z1288⟩⟩,⟨⟨Z187,Z1758,(R u33 Z3985 33),Z187⟩,⟨Z768,Z2264,Z768,Z768⟩,⟨Z1022,Z2645,Z1022,Z1022⟩,⟨Z1390,(R u121 Z3143 121),Z1390,Z1390⟩⟩,⟨⟨(R u71 Z364 71),(R u101 Z1892 101),Z4041,(R u71 Z364 71)⟩,⟨Z801,(R u78 Z2370 78),Z801,Z801⟩,⟨(R u71 Z1158 71),(R u120 Z2686 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1445 u124 124),Z3259,(R Z1445 u124 124),(R Z1445 u124 124)⟩⟩,⟨⟨(R (R Z571 u28 28) u140 140),(R u121 Z2096 121),Z4109,(R (R Z571 u28 28) u140 140)⟩,⟨Z904,Z2465,Z904,Z904⟩,⟨Z1225,(R u120 Z2834 120),Z1225,Z1225⟩,⟨(R u93 Z1581 93),Z3384,(R u93 Z1581 93),(R u93 Z1581 93)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z1653 u94 94),Z3942,(R u65 Z68 65)⟩,⟨(R u7 Z714 7),(R u60 (R u43 Z2229 43) 60),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z994 u28 28) u148 148),(R Z2591 u122 122),(R (R Z994 u28 28) u148 148),(R (R Z994 u28 28) u148 148)⟩,⟨(R (R Z1336 u94 94) u122 122),(R u121 Z2940 121),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),(R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107),Z3993,(R (R Z296 u69 69) u86 86)⟩,⟨Z778,(R u101 Z2304 101),Z778,Z778⟩,⟨(R u93 Z1064 93),Z2651,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1421,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z1421,Z1421⟩⟩,⟨⟨(R u65 Z424 65),(R u101 Z1936 101),Z4067,(R u65 Z424 65)⟩,⟨(R u65 Z840 65),(R u43 Z2388 43),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z1169 71),(R u101 Z2729 101),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R u93 Z1496 93) u94 94),Z3263,(R (R u93 Z1496 93) u94 94),(R (R u93 Z1496 93) u94 94)⟩⟩,⟨⟨(R Z594 u74 74),Z2117,(R Z594 u74 74),(R Z594 u74 74)⟩,⟨(R Z911 u86 86),Z2484,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1235,(R u120 Z2887 120),Z1235,Z1235⟩,⟨Z1585,Z3469,Z1585,Z1585⟩⟩⟩,⟨⟨⟨Z161,Z1657,Z3948,Z161⟩,⟨(R u71 Z736 71),(R u60 (R u43 Z2233 43) 60),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z999,(R (R (R (R Z2618 u35 35) u49 49) u59 59) u179 179),Z999,Z999⟩,⟨Z1341,(R u121 Z2944 121),Z1341,Z1341⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z1842 u34 34) u35 35) u164 164),Z4019,(R u71 Z330 71)⟩,⟨Z790,Z2325,Z790,Z790⟩,⟨(R (R (R u22 Z1097 22) u30 30) u150 150),(R u60 Z2662 60),(R (R (R u22 Z1097 22) u30 30) u150 150),(R (R (R u22 Z1097 22) u30 30) u150 150)⟩,⟨Z1426,(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190),Z1426,Z1426⟩⟩,⟨⟨(R u43 Z503 43),(R u101 Z1940 101),(R u33 Z4079 33),(R u43 Z503 43)⟩,⟨Z859,Z2418,Z859,Z859⟩,⟨Z1182,Z2753,Z1182,Z1182⟩,⟨Z1558,(R u120 Z3310 120),Z1558,Z1558⟩⟩,⟨⟨(R u93 (R u78 Z628 78) 93),(R Z2164 u122 122),(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨Z944,(R u121 Z2516 121),Z944,Z944⟩,⟨(R u121 (R u93 Z1268 93) 121),(R u120 Z2907 120),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u93 Z1591 93),Z3610,(R u93 Z1591 93),(R u93 Z1591 93)⟩⟩⟩,⟨⟨⟨Z183,Z1752,Z3959,Z183⟩,⟨(R u71 Z746 71),(R u60 Z2242 60),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1017,Z2641,Z1017,Z1017⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R u121 Z3040 121),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u7 Z342 7),Z1865,Z4027,(R u7 Z342 7)⟩,⟨(R u78 Z797 78),(R u78 Z2359 78),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u7 Z1143 7),Z2677,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1434,(R (R (R Z3233 u59 59) u64 64) u191 191),Z1434,Z1434⟩⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R u120 Z2051 120),(R u33 Z4093 33),(R (R Z545 u67 67) u107 107)⟩,⟨(R u22 Z882 22),Z2435,(R u22 Z882 22),(R u22 Z882 22)⟩,⟨Z1199,(R (R Z2804 u86 86) u126 126),Z1199,Z1199⟩,⟨Z1563,Z3359,Z1563,Z1563⟩⟩,⟨⟨(R u93 Z637 93),(R (R Z2169 u74 74) u122 122),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z958,(R u121 Z2529 121),Z958,Z958⟩,⟨(R u121 Z1276 121),(R u120 Z2911 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1598,Z3756,Z1598,Z1598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1637,Z3866,(R u65 Z31 65)⟩,⟨(R (R u78 (R Z701 u74 74) 78) u94 94),(R u43 Z2225 43),(R (R u78 (R Z701 u74 74) 78) u94 94),(R (R u78 (R Z701 u74 74) 78) u94 94)⟩,⟨Z970,(R (R (R Z2567 u34 34) u58 58) u178 178),Z970,Z970⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u121 Z2937 121),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R Z190 u67 67),(R Z1760 u97 97),Z3987,(R Z190 u67 67)⟩,⟨Z775,Z2267,Z775,Z775⟩,⟨(R (R (R (R Z1049 u5 5) u17 17) u29 29) u53 53),Z2647,(R (R (R (R Z1049 u5 5) u17 17) u29 29) u53 53),(R (R (R (R Z1049 u5 5) u17 17) u29 29) u53 53)⟩,⟨Z1391,(R u121 (R u93 Z3144 93) 121),Z1391,Z1391⟩⟩,⟨⟨(R u71 Z365 71),(R u101 Z1901 101),Z4043,(R u71 Z365 71)⟩,⟨Z802,(R u78 Z2373 78),Z802,Z802⟩,⟨(R u71 Z1161 71),Z2689,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1446 u124 124),Z3260,(R Z1446 u124 124),(R Z1446 u124 124)⟩⟩,⟨⟨Z577,(R u121 Z2100 121),Z4113,Z577⟩,⟨Z905,Z2472,Z905,Z905⟩,⟨(R u120 Z1226 120),(R u120 Z2837 120),(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨(R u93 Z1582 93),Z3386,(R u93 Z1582 93),(R u93 Z1582 93)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z1654 u94 94),Z3943,(R u65 Z71 65)⟩,⟨(R u7 Z722 7),(R u43 Z2230 43),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z995 u28 28) u148 148),Z2594,(R (R Z995 u28 28) u148 148),(R (R Z995 u28 28) u148 148)⟩,⟨(R (R (R Z1337 u74 74) u94 94) u122 122),(R u121 Z2941 121),(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R (R Z1337 u74 74) u94 94) u122 122)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1818,Z3994,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R Z780 u14 14),(R u101 Z2313 101),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u93 Z1067 93),(R u60 Z2655 60),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1422,(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190),Z1422,Z1422⟩⟩,⟨⟨Z456,(R u101 Z1937 101),Z4072,Z456⟩,⟨(R u65 Z843 65),(R u43 Z2389 43),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z1171 71),(R u101 Z2736 101),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R u93 Z1497 93) u94 94),(R u120 Z3298 120),(R (R u93 Z1497 93) u94 94),(R (R u93 Z1497 93) u94 94)⟩⟩,⟨⟨(R Z595 u74 74),(R (R (R (R Z2138 u34 34) u41 41) u58 58) u170 170),(R Z595 u74 74),(R Z595 u74 74)⟩,⟨Z917,Z2485,Z917,Z917⟩,⟨(R u57 Z1239 57),(R u120 Z2889 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1586,Z3505,Z1586,Z1586⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),(R Z1658 u94 94),Z3951,(R (R Z162 u2 2) u3 3)⟩,⟨(R u71 Z739 71),(R u60 Z2235 60),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1001,(R (R (R (R Z2620 u35 35) u49 49) u59 59) u179 179),Z1001,Z1001⟩,⟨Z1353,(R (R u121 Z2945 121) u122 122),Z1353,Z1353⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R Z1843 u35 35) u164 164),(R u33 Z4020 33),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z791,Z2329,Z791,Z791⟩,⟨Z1129,(R u60 Z2667 60),Z1129,Z1129⟩,⟨Z1428,Z3211,Z1428,Z1428⟩⟩,⟨⟨Z522,Z2011,(R u33 Z4085 33),Z522⟩,⟨Z864,(R (R Z2429 u103 103) u107 107),Z864,Z864⟩,⟨(R u22 Z1184 22),(R u62 (R u22 Z2771 22) 62),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z1559,Z3328,Z1559,Z1559⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z2166 u74 74) u122 122),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z945,(R u121 Z2519 121),Z945,Z945⟩,⟨(R u121 Z1270 121),(R u120 Z2908 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u93 Z1592 93),Z3613,(R u93 Z1592 93),(R u93 Z1592 93)⟩⟩⟩,⟨⟨⟨Z184,Z1753,Z3981,Z184⟩,⟨Z754,(R u60 Z2243 60),Z754,Z754⟩,⟨Z1018,Z2642,Z1018,Z1018⟩,⟨Z1384,Z3105,Z1384,Z1384⟩⟩,⟨⟨(R u7 Z343 7),Z1867,Z4033,(R u7 Z343 7)⟩,⟨(R u78 Z798 78),(R u78 Z2362 78),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u7 Z1146 7),(R u120 Z2679 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1437,(R (R (R Z3234 u59 59) u64 64) u191 191),Z1437,Z1437⟩⟩,⟨⟨Z546,(R u120 Z2054 120),(R u33 Z4101 33),Z546⟩,⟨Z892,Z2462,Z892,Z892⟩,⟨Z1213,Z2806,Z1213,Z1213⟩,⟨(R Z1577 u29 29),Z3372,(R Z1577 u29 29),(R Z1577 u29 29)⟩⟩,⟨⟨(R u93 Z641 93),(R (R (R u43 (R (R Z2191 u35 35) u41 41) 43) u59 59) u171 171),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z961,(R u121 Z2532 121),Z961,Z961⟩,⟨(R u121 Z1277 121),(R u57 Z2925 57),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1606,Z3757,Z1606,Z1606⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1641,Z3868,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R (R u78 (R Z704 u74 74) 78) u94 94),(R u60 (R u43 Z2226 43) 60),(R (R u78 (R Z704 u74 74) 78) u94 94),(R (R u78 (R Z704 u74 74) 78) u94 94)⟩,⟨Z973,(R Z2588 u122 122),Z973,Z973⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u121 Z2938 121),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R (R (R (R Z269 u2 2) u5 5) u14 14) u38 38),(R Z1761 u97 97),Z3990,(R (R (R (R Z269 u2 2) u5 5) u14 14) u38 38)⟩,⟨Z776,(R (R Z2270 u107 107) u124 124),Z776,Z776⟩,⟨(R u93 Z1060 93),(R u60 Z2649 60),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1392,(R u121 (R u93 Z3149 93) 121),Z1392,Z1392⟩⟩,⟨⟨(R u71 Z368 71),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z4044,(R u71 Z368 71)⟩,⟨Z803,(R Z2376 u126 126),Z803,Z803⟩,⟨(R u71 Z1165 71),(R u120 Z2692 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R u93 Z1494 93) u94 94),Z3261,(R (R u93 Z1494 93) u94 94),(R (R u93 Z1494 93) u94 94)⟩⟩,⟨⟨Z579,(R u121 Z2109 121),Z4139,Z579⟩,⟨Z906,Z2477,Z906,Z906⟩,⟨(R u120 Z1227 120),(R u120 Z2839 120),(R u120 Z1227 120),(R u120 Z1227 120)⟩,⟨(R u93 Z1583 93),Z3388,(R u93 Z1583 93),(R u93 Z1583 93)⟩⟩⟩,⟨⟨⟨Z158,(R Z1655 u94 94),Z3945,Z158⟩,⟨(R u7 Z723 7),(R u60 (R u43 Z2231 43) 60),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z996 u28 28) u148 148),(R (R (R (R Z2615 u35 35) u49 49) u59 59) u179 179),(R (R Z996 u28 28) u148 148),(R (R Z996 u28 28) u148 148)⟩,⟨(R (R Z1338 u74 74) u122 122),(R u121 Z2942 121),(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z1839 u34 34) u35 35) u164 164),Z3998,(R u71 Z320 71)⟩,⟨(R Z782 u14 14),(R u101 Z2316 101),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R (R Z1072 u69 69) u86 86),(R u60 Z2656 60),(R (R Z1072 u69 69) u86 86),(R (R Z1072 u69 69) u86 86)⟩,⟨Z1423,(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190),Z1423,Z1423⟩⟩,⟨⟨Z493,(R u101 Z1938 101),Z4073,Z493⟩,⟨(R u65 Z849 65),(R (R Z2406 u39 39) u45 45),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z1172 71),(R u101 Z2742 101),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R u93 Z1498 93) u94 94),(R u120 Z3299 120),(R (R u93 Z1498 93) u94 94),(R (R u93 Z1498 93) u94 94)⟩⟩,⟨⟨(R Z596 u74 74),(R (R (R Z2140 u41 41) u58 58) u170 170),(R Z596 u74 74),(R Z596 u74 74)⟩,⟨Z926,Z2486,Z926,Z926⟩,⟨(R (R (R Z1256 u9 9) u17 17) u29 29),(R u120 Z2892 120),(R (R (R Z1256 u9 9) u17 17) u29 29),(R (R (R Z1256 u9 9) u17 17) u29 29)⟩,⟨Z1588,Z3519,Z1588,Z1588⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z1749,Z3953,(R (R Z163 u2 2) u3 3)⟩,⟨(R u71 Z740 71),(R u60 Z2237 60),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1005,Z2629,Z1005,Z1005⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R u121 Z3036 121),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u7 Z339 7),Z1846,Z4022,(R u7 Z339 7)⟩,⟨Z794,(R u62 Z2341 62),Z794,Z794⟩,⟨(R u7 Z1137 7),(R u120 Z2674 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1431,Z3231,Z1431,Z1431⟩⟩,⟨⟨Z525,(R (R (R Z2035 u38 38) u39 39) u56 56),(R u33 Z4089 33),Z525⟩,⟨(R u22 Z875 22),(R (R Z2430 u103 103) u107 107),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨(R u22 Z1193 22),(R u120 Z2780 120),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z1560,Z3352,Z1560,Z1560⟩⟩,⟨⟨(R u93 (R u78 Z631 78) 93),(R (R Z2167 u74 74) u122 122),(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨Z948,(R u121 Z2523 121),Z948,Z948⟩,⟨(R u121 Z1271 121),(R u120 Z2909 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u93 Z1594 93),Z3689,(R u93 Z1594 93),(R u93 Z1594 93)⟩⟩⟩,⟨⟨⟨Z185,Z1754,Z3982,Z185⟩,⟨Z758,Z2260,Z758,Z758⟩,⟨Z1019,Z2643,Z1019,Z1019⟩,⟨Z1388,(R u62 (R u57 Z3106 57) 62),Z1388,Z1388⟩⟩,⟨⟨(R u7 Z344 7),Z1869,Z4035,(R u7 Z344 7)⟩,⟨(R u78 Z799 78),Z2366,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u7 Z1148 7),(R u120 Z2680 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1442 u124 124),Z3251,(R Z1442 u124 124),(R Z1442 u124 124)⟩⟩,⟨⟨Z547,(R u120 Z2056 120),Z4105,Z547⟩,⟨Z894,Z2463,Z894,Z894⟩,⟨(R u120 Z1215 120),(R (R (R Z2830 u39 39) u53 53) u56 56),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R Z1579 u29 29),Z3373,(R Z1579 u29 29),(R Z1579 u29 29)⟩⟩,⟨⟨(R u93 Z644 93),(R (R (R u43 (R Z2193 u41 41) 43) u59 59) u171 171),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R Z964 u67 67),(R (R (R (R Z2562 u34 34) u49 49) u58 58) u178 178),(R Z964 u67 67),(R Z964 u67 67)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59) u185 185),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z3823,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z1649,Z3940,(R u65 Z64 65)⟩,⟨(R u7 Z713 7),(R u43 Z2227 43),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z992 u28 28) u148 148),(R Z2589 u122 122),(R (R Z992 u28 28) u148 148),(R (R Z992 u28 28) u148 148)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u121 Z2939 121),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R u78 Z284 78),(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107),Z3992,(R u78 Z284 78)⟩,⟨Z777,(R (R Z2273 u107 107) u124 124),Z777,Z777⟩,⟨Z1062,Z2650,Z1062,Z1062⟩,⟨Z1393,(R u121 (R u93 Z3150 93) 121),Z1393,Z1393⟩⟩,⟨⟨Z386,(R u101 Z1934 101),(R u33 Z4065 33),Z386⟩,⟨Z804,Z2382,Z804,Z804⟩,⟨(R u71 Z1167 71),(R Z2697 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R u93 Z1495 93) u94 94),Z3262,(R (R u93 Z1495 93) u94 94),(R (R u93 Z1495 93) u94 94)⟩⟩,⟨⟨(R Z593 u74 74),(R (R Z2112 u97 97) u107 107),Z4157,(R Z593 u74 74)⟩,⟨Z910,Z2483,Z910,Z910⟩,⟨(R u120 Z1228 120),(R u120 Z2841 120),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z1584,Z3390,Z1584,Z1584⟩⟩⟩,⟨⟨⟨Z159,(R Z1656 u94 94),(R u33 Z3946 33),Z159⟩,⟨(R u7 Z725 7),(R u43 Z2232 43),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z997,(R (R (R Z2616 u49 49) u59 59) u179 179),Z997,Z997⟩,⟨(R (R (R Z1339 u74 74) u94 94) u122 122),(R u121 Z2943 121),(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R (R Z1339 u74 74) u94 94) u122 122)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z1840 u34 34) u35 35) u164 164),Z4017,(R u71 Z321 71)⟩,⟨(R u78 Z788 78),(R u101 Z2317 101),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u22 Z1089 22),(R u60 Z2661 60),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z1425,(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190),Z1425,Z1425⟩⟩,⟨⟨(R u43 Z500 43),(R u101 Z1939 101),Z4078,(R u43 Z500 43)⟩,⟨(R u65 Z856 65),Z2411,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z1174 71),Z2748,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1553,Z3300,Z1553,Z1553⟩⟩,⟨⟨(R Z598 u74 74),(R (R (R (R Z2141 u34 34) u41 41) u58 58) u170 170),(R Z598 u74 74),(R Z598 u74 74)⟩,⟨(R (R Z938 u3 3) u17 17),Z2487,(R (R Z938 u3 3) u17 17),(R (R Z938 u3 3) u17 17)⟩,⟨(R u121 Z1265 121),(R u120 Z2906 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1589,Z3559,Z1589,Z1589⟩⟩⟩,⟨⟨⟨Z181,Z1750,Z3954,Z181⟩,⟨(R u71 Z742 71),(R u60 Z2239 60),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1008,Z2638,Z1008,Z1008⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R u121 Z3038 121),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u7 Z341 7),Z1853,Z4025,(R u7 Z341 7)⟩,⟨(R u78 Z796 78),Z2356,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u7 Z1139 7),Z2676,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1432,(R (R (R Z3232 u59 59) u64 64) u191 191),Z1432,Z1432⟩⟩,⟨⟨(R (R Z541 u67 67) u107 107),(R u120 Z2049 120),(R u33 Z4091 33),(R (R Z541 u67 67) u107 107)⟩,⟨(R u22 Z877 22),(R (R Z2434 u103 103) u107 107),(R u22 Z877 22),(R u22 Z877 22)⟩,⟨(R u22 Z1196 22),(R u120 Z2791 120),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z1562,Z3357,Z1562,Z1562⟩⟩,⟨⟨(R u93 (R u78 Z635 78) 93),(R (R Z2168 u74 74) u122 122),(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨Z952,(R u121 Z2525 121),Z952,Z952⟩,⟨(R u121 (R u93 Z1274 93) 121),(R u120 Z2910 120),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z1597,Z3694,Z1597,Z1597⟩⟩⟩,⟨⟨⟨Z186,Z1755,Z3984,Z186⟩,⟨Z764,Z2262,Z764,Z764⟩,⟨Z1021,Z2644,Z1021,Z1021⟩,⟨Z1389,(R u121 Z3142 121),Z1389,Z1389⟩⟩,⟨⟨(R u71 Z363 71),(R u101 Z1891 101),(R u33 Z4036 33),(R u71 Z363 71)⟩,⟨(R u78 Z800 78),(R u78 Z2368 78),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u7 Z1149 7),(R u120 Z2685 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1444 u124 124),Z3258,(R Z1444 u124 124),(R Z1444 u124 124)⟩⟩,⟨⟨Z548,(R u120 Z2057 120),Z4108,Z548⟩,⟨Z899,Z2464,Z899,Z899⟩,⟨(R u120 Z1217 120),(R u120 Z2833 120),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u93 Z1580 93),Z3382,(R u93 Z1580 93),(R u93 Z1580 93)⟩⟩,⟨⟨(R (R u78 (R Z699 u74 74) 78) u94 94),(R (R (R u43 (R (R Z2194 u35 35) u41 41) 43) u59 59) u171 171),(R (R u78 (R Z699 u74 74) 78) u94 94),(R (R u78 (R Z699 u74 74) 78) u94 94)⟩,⟨(R Z966 u67 67),(R (R (R Z2563 u49 49) u58 58) u178 178),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R u121 Z2935 121),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z3824,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2480645 ok2480645)
