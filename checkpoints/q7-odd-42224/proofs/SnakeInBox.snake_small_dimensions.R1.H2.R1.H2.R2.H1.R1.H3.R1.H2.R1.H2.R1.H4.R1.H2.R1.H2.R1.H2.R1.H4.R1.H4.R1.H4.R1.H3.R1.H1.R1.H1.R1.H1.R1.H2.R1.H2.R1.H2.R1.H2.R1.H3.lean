import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2485735 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 131953878499386) (lf 286725) (lf 286725)) (lf 7449600047) (lf 15101288661) (lf 3178765)) (node (node (lf 3288473609) (lf 125358553464916) (lf 3288473609) (lf 3288473609)) (lf 35738356244511) (lf 13134568224772871192612) (lf 3440961)) (node (lf 972865490711134356) (lf 98531217785703672605851654) (lf 132507057873069) (lf 3285391)) (node (lf 123708011454623) (lf 1728595) (lf 17114783975) (lf 17046683655))) (node (node (node (lf 2483101701) (lf 138551351017536) (lf 2483101701) (lf 2483101701)) (lf 102266595197074) (lf 1135030266031145164) (lf 3424537)) (node (node (lf 12013723795) (lf 16644833376) (lf 12013723795) (lf 12013723795)) (lf 140200686117039) (lf 1974503) (lf 3244363)) (node (lf 1279039888305635348) (lf 745549) (lf 1957999) (lf 3449251)) (node (lf 10699552938607316860963) (lf 186922681532436) (lf 16980599003) (lf 131951596797976))) (node (node (node (lf 1630343) (lf 2031811) (lf 1630343) (lf 1630343)) (lf 1531963) (lf 140202699612375) (lf 3227943)) (node (node (lf 5704425477) (lf 17047683198) (lf 5704425477) (lf 5704425477)) (lf 1597507) (lf 7315742763) (lf 3539285)) (node (lf 4228112407) (lf 1679557) (lf 140203773485231) (lf 3506559)) (node (lf 58826892337187) (lf 9076770979996205891734) (lf 1720444884832075870) (lf 126454307012636))) (node (node (node (lf 112710479093893) (lf 14362001487) (lf 112710479093893) (lf 112710479093893)) (lf 106115557187757) (lf 6778806307) (lf 3522869)) (node (lf 5838659603) (lf 55531042086981) (lf 68726792478821) (lf 3539297)) (node (lf 53330676293663) (lf 62128917192781) (lf 811091) (lf 1105999)) (node (lf 11068532859376786243596) (lf 136903762026649) (lf 3260675) (lf 126455380754476)))) (node (node (node (node (lf 1106053) (lf 12885450816) (lf 1106053) (lf 1106053)) (lf 130854635823274) (lf 14698586269) (lf 3244303)) (node (node (lf 5436219409) (lf 138552693194836) (lf 5436219409) (lf 5436219409)) (lf 8523358271) (lf 61029808365607) (lf 3547567)) (node (lf 50031738724379) (lf 8486430125394151096454) (lf 139104396091621) (lf 3408241)) (node (lf 123705863938193) (lf 6107619411) (lf 8523849851) (lf 102264782405656))) (node (node (node (lf 2483200005) (lf 14227767363) (lf 2483200005) (lf 2483200005)) (lf 20669825044) (lf 53332690034775) (lf 3195163)) (node (node (lf 1677893651) (lf 131956697071716) (lf 1677893651) (lf 1677893651)) (lf 864796144299262110) (lf 16712081637) (lf 3391821)) (node (lf 88521223397517) (lf 1794253) (lf 62129856897071) (lf 3375485)) (node (lf 3020201989) (lf 1761367) (lf 17114816699) (lf 94568469331996))) (node (node (node (lf 1155085) (lf 17047249022) (lf 1155085) (lf 1155085)) (lf 1414197357163397146) (lf 1843297) (lf 3195179)) (node (lf 117108525670547) (lf 811075) (lf 109412288176133265261609002) (lf 3490135)) (node (lf 12819112095) (lf 1679501) (lf 62129856946257) (lf 10469212167)) (node (lf 10994736881380318601250) (lf 119311441764553) (lf 14093884496544365527102) (lf 139648446742556))) (node (node (node (lf 385055) (lf 15302516836) (lf 385055) (lf 385055)) (lf 139100906021037) (lf 15369789603) (lf 3473719)) (node (lf 711652314142883974) (lf 97926681115943859833552900) (lf 62129722662989) (lf 3457381)) (node (lf 35736342732817) (lf 62127843385361) (lf 2023635) (lf 14362001415)) (node (lf 1062952877763674252) (lf 136903761928345) (lf 3350935) (lf 139649520484396)))) (node (node (node (node (lf 1204359) (lf 13893107776) (lf 1204359) (lf 1204359)) (lf 35737416605713) (lf 15101239453) (lf 3490065)) (node (node (lf 1204243) (lf 126458199326806) (lf 1204243) (lf 1204243)) (lf 69823216705583) (lf 1612345298024710182) (lf 3260743)) (node (lf 102815008792731) (lf 40136939708425) (lf 132507057627309) (lf 3506545)) (node (lf 8264866511433774596240) (lf 14698586323) (lf 8523833451) (lf 109961363914776))) (node (node (node (lf 13221601413) (lf 15033172035) (lf 13221601413) (lf 13221601413)) (lf 20804255782) (lf 69825498701855) (lf 3490077)) (node (node (lf 15944596496389) (lf 131956831289446) (lf 15944596496389) (lf 15944596496389)) (lf 1441187619047604256) (lf 1876169) (lf 3227987)) (node (lf 12684861581) (lf 1925339) (lf 110621361578709332567638062) (lf 3473789)) (node (lf 10773348923200854310916) (lf 1540282755446358086) (lf 208915598884972) (lf 13087506460))) (node (node (node (lf 42334217805837) (lf 123158724870216) (lf 42334217805837) (lf 42334217805837)) (lf 105015911211163) (lf 1585320401457250336) (lf 3522861)) (node (lf 117108525670533) (lf 1859779) (lf 16040943843) (lf 3277151)) (node (lf 14966579355) (lf 909391) (lf 1657386792662171728) (lf 12482723847)) (node (lf 129205167038635) (lf 136904298930391) (lf 1148555359906676926) (lf 13087637548))) (node (node (node (lf 1695903) (lf 2031695) (lf 1695903) (lf 1695903)) (lf 139101174472861) (lf 1876069) (lf 3391803)) (node (lf 13745439023113) (lf 117111747289221) (lf 62129722466349) (lf 3424615)) (node (lf 53330676293657) (lf 123709085556937) (lf 2056371) (lf 15301927012)) (node (lf 3288719403) (lf 6376087579) (lf 3514795) (lf 109963645616186)))) (node (node (node (node (lf 1597603) (lf 125357211287616) (lf 1597603) (lf 1597603)) (lf 11215908654132681342992) (lf 16980287693) (lf 3227927)) (node (node (lf 1812127763) (lf 139652339056726) (lf 1812127763) (lf 1812127763)) (lf 96114251527134608856825886) (lf 16711999717) (lf 3457353)) (node (lf 120409073868947) (lf 1477224663142154248) (lf 139104127393965) (lf 3424627)) (node (lf 6644080675) (lf 186922681647172) (lf 8255135803) (lf 117657945423896))) (node (node (node (lf 188423) (lf 15436636262) (lf 188423) (lf 188423)) (lf 1581209) (lf 123710025195735) (lf 3244321)) (node (node (lf 46730922074117) (lf 16644964464) (lf 46730922074117) (lf 46730922074117)) (lf 175926222913568) (lf 2040009) (lf 3391829)) (node (lf 4228128799) (lf 7315496973) (lf 140203907735783) (lf 3383707)) (node (lf 10847144907794593103878) (lf 12617996332616565440534) (lf 25502392428) (lf 116558702215196))) (node (node (node (lf 95117487743109) (lf 138551887888456) (lf 95117487743109) (lf 95117487743109)) (lf 9224227824150620029082) (lf 15101321425) (lf 3391797)) (node (lf 2080579607) (lf 42336097181701) (lf 1941613) (lf 3408225)) (node (lf 18144022470681) (lf 1958095) (lf 1657386792527724592) (lf 1597447)) (node (lf 1417261) (lf 136904298930389) (lf 3187075) (lf 116559775957036))) (node (node (node (lf 1140957193) (lf 17046683727) (lf 1140957193) (lf 1140957193)) (lf 1135012671898615964) (lf 59930162274341) (lf 3277119)) (node (lf 1261025489527685140) (lf 8412634141899923931268) (lf 68726792233005) (lf 3359083)) (node (lf 88521357631641) (lf 132505178546321) (lf 1126035161941164210) (lf 2031623)) (node (lf 3154468903) (lf 1794259) (lf 3178761) (lf 117660227125306))))) (node (node (node (node (node (lf 286727) (lf 16644522042) (lf 286727) (lf 286727)) (lf 12819226795) (lf 16980386011) (lf 3195149)) (node (node (lf 5435957257) (lf 126458065109076) (lf 5435957257) (lf 5435957257)) (lf 69823350956091) (lf 1603340847750348836) (lf 3473729)) (node (lf 1269787) (lf 98531217821735768159698950) (lf 139104127639781) (lf 3309935)) (node (lf 88521223381137) (lf 5839167571) (lf 17114783959) (lf 17046757502))) (node (node (node (lf 4630585349) (lf 139650862661696) (lf 4630585349) (lf 4630585349)) (lf 20669825044) (lf 1008926177527169180) (lf 3473689)) (node (node (lf 7748434236364146507923) (lf 138553498501216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 140200686117023) (lf 16711999689) (lf 3260747)) (node (lf 1279039888305635340) (lf 876621) (lf 62129856929895) (lf 3187075)) (node (lf 124256760709283) (lf 14295916741) (lf 16980598971) (lf 16644243480))) (node (node (node (lf 40133852209157) (lf 16912449603) (lf 40133852209157) (lf 40133852209157)) (lf 1414164371814563866) (lf 140202699579551) (lf 3260711)) (node (node (lf 83418980732527781374738436) (lf 139654889193596) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 565315) (lf 7449960547) (lf 3359063)) (node (lf 6375596055) (lf 15906480325) (lf 8855513644349823500462) (lf 3539327)) (node (lf 58827831877675) (lf 9076798002144061472918) (lf 1720444884832075838) (lf 131951865233436))) (node (node (node (lf 112711552835717) (lf 14362992726) (lf 112711552835717) (lf 112711552835717)) (lf 106115557187741) (lf 7181492323) (lf 3359031)) (node (lf 5838725143) (lf 55530505150469) (lf 59930565189677) (lf 3375461)) (node (lf 18143888220177) (lf 53331750395921) (lf 203417839222866) (lf 1695879)) (node (lf 103365704237196) (lf 136904298930377) (lf 3285391) (lf 131952938975276)))) (node (node (node (node (lf 1204357) (lf 13087801408) (lf 1204357) (lf 1204357)) (lf 35737416622125) (lf 16980336797) (lf 3260687)) (node (node (lf 82209907429036952849055752) (lf 139652204838996) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 4228341807) (lf 61029808136231) (lf 3227973)) (node (lf 10404368998033204142098) (lf 8486466157489704943750) (lf 132507057823949) (lf 3441009)) (node (lf 123708011454621) (lf 5839151123) (lf 8389615723) (lf 105563317338136))) (node (node (node (lf 4630814725) (lf 14228676692) (lf 4630814725) (lf 4630814725)) (lf 20669825044) (lf 69825498701915) (lf 3244315)) (node (node (lf 46730922074131) (lf 16644866148) (lf 46730922074131) (lf 46730922074131)) (lf 1144019871287591070) (lf 1974501) (lf 3457357)) (node (lf 10805813403) (lf 1925327) (lf 69826572574767) (lf 3391869)) (node (lf 6778363941) (lf 52232641470487) (lf 16846250171) (lf 102265050841116))) (node (node (node (lf 24740957921293) (lf 13893173320) (lf 24740957921293) (lf 24740957921293)) (lf 105016045559987) (lf 193520556818512) (lf 3244331)) (node (lf 86321931657349) (lf 1614019) (lf 16040960235) (lf 3539287)) (node (lf 14966595743) (lf 663631) (lf 62129856946225) (lf 10470088732)) (node (lf 102816082665643) (lf 136903762043093) (lf 1148555360443678942) (lf 102266124582956))) (node (node (node (lf 9961593105864873607174) (lf 15436734566) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 139100906021021) (lf 15772475619) (lf 3506487)) (node (lf 963857191810515078) (lf 125908377215173) (lf 62129722662957) (lf 3539301)) (node (lf 53330676293661) (lf 62128917192721) (lf 2023603) (lf 14362402902)) (node (lf 1062952877763674252) (lf 9150593986187843240136) (lf 3416479) (lf 105565599039546)))) (node (node (node (node (lf 1335431) (lf 116561118134336) (lf 1335431) (lf 1335431)) (lf 62126769446957) (lf 16980385997) (lf 3358995)) (node (node (lf 1543675923) (lf 131955757547606) (lf 1543675923) (lf 1543675923)) (lf 69823216705567) (lf 1612349146650951718) (lf 3342663)) (node (lf 102814874558611) (lf 44535120437257) (lf 139104127590605) (lf 3539313)) (node (lf 1335331) (lf 14295916691) (lf 8523833435) (lf 10201194520))) (node (node (node (lf 107762072780933) (lf 15033983072) (lf 107762072780933) (lf 107762072780933)) (lf 20804255766) (lf 105784551419033653416149022) (lf 3522845)) (node (node (lf 1946361877) (lf 16644882534) (lf 1946361877) (lf 1946361877)) (lf 175926223028272) (lf 16712081609) (lf 3277139)) (node (lf 6936696433977169445004) (lf 1053962173398220994) (lf 110621361574202983892762670) (lf 3506557)) (node (lf 3154436131) (lf 1540282755446358038) (lf 208915598884972) (lf 109961632350236))) (node (node (node (lf 9887797112474236461060) (lf 126457259802696) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 102816351084699) (lf 1585320401457250336) (lf 3178801)) (node (lf 702645114753925252) (lf 1613893) (lf 16040943787) (lf 3318163)) (node (lf 12819095703) (lf 1712335) (lf 1657386792662171696) (lf 12483354682)) (node (lf 129205167055019) (lf 123709622509721) (lf 1148553160883421374) (lf 109962706092076))) (node (node (node (lf 1695919) (lf 2031823) (lf 1695919) (lf 1695919)) (lf 139100905906333) (lf 59930162520133) (lf 3440955)) (node (lf 18143619768329) (lf 125907840311429) (lf 68726792429645) (lf 3457383)) (node (lf 53330676293649) (lf 132506252353741) (lf 1859795) (lf 15436144742)) (node (lf 3288719399) (lf 6107586587) (lf 3522821) (lf 12482895930)))) (node (node (node (node (lf 873787397950718084) (lf 126456722931776) (lf 873787397950718084) (lf 873787397950718084)) (lf 11216124826914795126800) (lf 14295867549) (lf 3277079)) (node (node (lf 10109185061857406386195) (lf 125359358771296) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 106115691405487) (lf 15504023753) (lf 3490121)) (node (lf 981871590655615122) (lf 1477224663142137864) (lf 9298240007368016167116) (lf 3506547)) (node (lf 2886000675) (lf 186922681647124) (lf 114248139091603012690067514) (lf 123155503644696))) (node (node (node (lf 319495) (lf 16107044931) (lf 319495) (lf 319495)) (lf 2040001) (lf 140202833862875) (lf 3359011)) (node (node (lf 5704458261) (lf 138554572243056) (lf 5704458261) (lf 5704458261)) (lf 12953575613) (lf 1117024664420122824) (lf 3424597)) (node (lf 6375612447) (lf 12249124497688531337228) (lf 140203907735727) (lf 3408255)) (node (lf 1400875) (lf 9076798002144061571270) (lf 16980484285) (lf 117658213859356))) (node (node (node (lf 95118293082253) (lf 139651399532616) (lf 95118293082253) (lf 95118293082253)) (lf 9224227824150619963546) (lf 1013431976446263456) (lf 3424565)) (node (lf 47830836387863) (lf 55531042054213) (lf 62129722712165) (lf 3440993)) (node (lf 35736342749213) (lf 1712209) (lf 132507124990160) (lf 1105987)) (node (lf 11068262641749675245580) (lf 123709622493337) (lf 3195139) (lf 117659287601196))) (node (node (node (lf 2214731789) (lf 17047347326) (lf 2214731789) (lf 2214731789)) (lf 1564735) (lf 1603340847750594628) (lf 3350935)) (node (lf 1261021641035644936) (lf 1630279) (lf 110016382146554406048989228) (lf 3441003)) (node (lf 106113677910173) (lf 132506252353681) (lf 17114800375) (lf 2031751)) (node (lf 7449468971) (lf 2056411) (lf 3211529) (lf 123157785346106))))) (node (node (node (node (node (lf 286739) (lf 138550948364346) (lf 286739) (lf 286739)) (lf 16040452267) (lf 15101288605) (lf 3162383)) (node (node (lf 3288604689) (lf 131955623329876) (lf 3288604689) (lf 3288604689)) (lf 4362592303) (lf 129757741859012) (lf 3506497)) (node (lf 32437673631771) (lf 127008023060679) (lf 130307900350637) (lf 3342703)) (node (lf 106113677893785) (lf 6107603027) (lf 16577781975) (lf 85772107743256))) (node (node (node (lf 1409392645) (lf 13423370312) (lf 1409392645) (lf 1409392645)) (lf 2523172) (lf 1135030266031079580) (lf 3490073)) (node (node (lf 1220629) (lf 139653010145376) (lf 1220629) (lf 1220629)) (lf 140200551866543) (lf 2040039) (lf 3293515)) (node (lf 1279038238836817932) (lf 12175328519692063703106) (lf 69826572574827) (lf 3219847)) (node (lf 3020202019) (lf 14564368581) (lf 17114816747) (lf 138548666662936))) (node (node (node (lf 40133852274697) (lf 16913031292) (lf 40133852274697) (lf 40133852274697)) (lf 1414197357364863018) (lf 8265145767599913156766) (lf 3309863)) (node (lf 86321931657363) (lf 581699) (lf 8255299691) (lf 3408215)) (node (lf 6375858207) (lf 13758931085) (lf 9372026984762097385646) (lf 10200743943)) (node (lf 10994520702001000833058) (lf 9076798001593970114710) (lf 1720444884831944766) (lf 16644276252))) (node (node (node (lf 112711552966797) (lf 15033172047) (lf 112711552966797) (lf 112711552966797)) (lf 139101174472891) (lf 6913024035) (lf 3408183)) (node (lf 84023517438318590189256710) (lf 55531042021381) (lf 68726792478765) (lf 3391845)) (node (lf 35736342732825) (lf 62128917192777) (lf 2056439) (lf 14227767303)) (node (lf 129754989961386) (lf 123709622395033) (lf 3293443) (lf 16644407340)))) (node (node (node (node (lf 1335429) (lf 109964048269376) (lf 1335429) (lf 1335429)) (lf 62125695688749) (lf 15101239501) (lf 3293455)) (node (node (lf 10805715085) (lf 123159664394326) (lf 10805715085) (lf 10805715085)) (lf 4228341791) (lf 1612349146651181126) (lf 3211591)) (node (lf 10404369013426501156891) (lf 1646665) (lf 139104396091597) (lf 3457393)) (node (lf 123705863905425) (lf 102157552558725185994768402) (lf 8389615707) (lf 10201096216))) (node (node (node (lf 78582687194285503361908741) (lf 14362001475) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 20669825044) (lf 69825498701911) (lf 3277083)) (node (node (lf 1946329107) (lf 138553766936676) (lf 1946329107) (lf 1946329107)) (lf 1581121) (lf 16711983305) (lf 3178833)) (node (lf 10537361549) (lf 1794243) (lf 69826438324327) (lf 3416479)) (node (lf 55528357404677) (lf 47834326425623) (lf 16846119099) (lf 105563585773596))) (node (node (node (lf 42334217707533) (lf 116561655005256) (lf 42334217707533) (lf 42334217707533)) (lf 105016045559979) (lf 1585320401457250336) (lf 3309867)) (node (lf 117108525703317) (lf 1630403) (lf 15906726115) (lf 3211615)) (node (lf 10671579287) (lf 647239) (lf 62129856716849) (lf 11543085063)) (node (lf 102815948431523) (lf 119311441764505) (lf 1148555360443678910) (lf 105564659515436))) (node (node (node (lf 1302673) (lf 16107044943) (lf 1302673) (lf 1302673)) (lf 106115557073053) (lf 15772442787) (lf 3522871)) (node (lf 1253401) (lf 117111478853765) (lf 68727060930637) (lf 3359079)) (node (lf 35736342700049) (lf 101553310987325458780586000) (lf 2056419) (lf 15033171975)) (node (lf 129754989961356) (lf 9150593986187708924056) (lf 3449251) (lf 12482797626)))) (node (node (node (node (lf 1335443) (lf 117660629778496) (lf 1335443) (lf 1335443)) (lf 62125695672337) (lf 15101173917) (lf 3178773)) (node (node (lf 1812111379) (lf 16644751446) (lf 1812111379) (lf 1812111379)) (lf 8523341871) (lf 1108016365720846534) (lf 3408201)) (node (lf 120409073885339) (lf 1477224663142154308) (lf 139104127590573) (lf 3359091)) (node (lf 2617548835) (lf 14430134419) (lf 8523833403) (lf 13892780056))) (node (node (node (lf 1105927) (lf 15301640259) (lf 1105927) (lf 1105927)) (lf 20804059158) (lf 105785658228184424664121374) (lf 3522847)) (node (node (lf 46731190542357) (lf 138553901154406) (lf 46731190542357) (lf 46731190542357)) (lf 175926223028256) (lf 2040049) (lf 3342675)) (node (lf 2214846491) (lf 5436448837) (lf 132507192090855) (lf 3539325)) (node (lf 6912532515) (lf 1540278906820018198) (lf 25502392442) (lf 10469629980))) (node (node (node (lf 9887797121270329483268) (lf 131954818023496) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7010609527555859234970) (lf 193520556703776) (lf 3244337)) (node (lf 1237015) (lf 46734412161093) (lf 15772442795) (lf 3342687)) (node (lf 14966579351) (lf 1695943) (lf 13577312605488510795824) (lf 12885426183)) (node (lf 129205167022243) (lf 136903762043081) (lf 9408965512754617893054) (lf 11543371820))) (node (node (node (lf 927837191354318982) (lf 16912449615) (lf 927837191354318982) (lf 927837191354318982)) (lf 864795044787617948) (lf 59930162520101) (lf 3506491)) (node (lf 18143619751945) (lf 125908377182341) (lf 68726792429613) (lf 3506535)) (node (lf 87046200935750735069642768) (lf 132506252353737) (lf 1859763) (lf 16107044871)) (node (lf 4228259887) (lf 8255135771) (lf 3547567) (lf 13893058618)))) (node (node (node (node (lf 1089541) (lf 131954281152576) (lf 1089541) (lf 1089541)) (lf 12550824099) (lf 16980287645) (lf 3375385)) (node (node (lf 10134659219) (lf 126458870415456) (lf 10134659219) (lf 10134659219)) (lf 106115691405471) (lf 1892581) (lf 3162443)) (node (lf 1286173) (lf 14027399367) (lf 8855504637150434525356) (lf 3539315)) (node (lf 6644097059) (lf 1531270608053633044) (lf 17114833147) (lf 125354526933016))) (node (node (node (lf 581639) (lf 16107724912) (lf 581639) (lf 581639)) (lf 2039961) (lf 140202833862871) (lf 3178789)) (node (node (lf 1946329093) (lf 139654083887216) (lf 1946329093) (lf 1946329093)) (lf 12953575585) (lf 1925227) (lf 3473749)) (node (lf 2080595991) (lf 1712333) (lf 140203773485287) (lf 3441023)) (node (lf 32438747504683) (lf 8191327264458147414166) (lf 139105000063164) (lf 123155772080156))) (node (node (node (lf 112711552868493) (lf 14227767375) (lf 112711552868493) (lf 112711552868493)) (lf 9224218816401005428890) (lf 6913040483) (lf 3473717)) (node (lf 5838675991) (lf 46734143692805) (lf 68727060930667) (lf 3490145)) (node (lf 35736342749209) (lf 53331750395977) (lf 1007715) (lf 1597575)) (node (lf 11068532859376786292772) (lf 136903762026697) (lf 3227907) (lf 123156845821996))) (node (node (node (lf 3288473613) (lf 117661971955796) (lf 3288473613) (lf 3288473613)) (lf 4362592315) (lf 1603340847750594596) (lf 3375425)) (node (lf 1261025489527685128) (lf 56630687899719) (lf 132507057873125) (lf 3309933)) (node (lf 123705863954589) (lf 8855446076609906966728) (lf 16712130791) (lf 16912449543)) (node (lf 4228243495) (lf 1794203) (lf 3227913) (lf 125356808634426))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139650460008506) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040583343) (lf 16980336853) (lf 3211535)) (node (node (lf 5436088337) (lf 16644735060) (lf 5436088337) (lf 5436088337)) (lf 4362592287) (lf 1892455) (lf 3522881)) (node (lf 32437539397651) (lf 7896134315035445444742) (lf 139104127639725) (lf 3375473)) (node (lf 106113677893777) (lf 5704933395) (lf 2040055) (lf 94568200896536))) (node (node (node (lf 4630618117) (lf 1597519) (lf 4630618117) (lf 4630618117)) (lf 2523156) (lf 1826911) (lf 3522841)) (node (node (lf 15944596496403) (lf 126459138850916) (lf 15944596496403) (lf 15944596496403)) (lf 140200551866527) (lf 1892553) (lf 3342667)) (node (lf 1279039888305586188) (lf 1695949) (lf 69826572574823) (lf 3277179)) (node (lf 6778298403) (lf 972894631594852500) (lf 17114816731) (lf 139648178307096))) (node (node (node (lf 9740205138888510980100) (lf 17046683715) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1414197357364863002) (lf 9371954918371161129118) (lf 3326247)) (node (lf 117108257235091) (lf 680003) (lf 7449960491) (lf 3424599)) (node (lf 86441664369572614550798358) (lf 1941709) (lf 1974385) (lf 10201653272)) (node (lf 10994736874783114616866) (lf 123709622509781) (lf 1720444884026638398) (lf 138548935098396))) (node (node (node (lf 385041) (lf 15034081376) (lf 385041) (lf 385041)) (lf 103916399599773) (lf 15772459235) (lf 3424567)) (node (lf 118207768879251) (lf 97926681079912863791333380) (lf 68727060930661) (lf 3424613)) (node (lf 53328528777241) (lf 53331750363153) (lf 2023651) (lf 14228185172)) (node (lf 129753983303820) (lf 136904298930329) (lf 3326211) (lf 138550008840236)))) (node (node (node (node (lf 1597573) (lf 12885549120) (lf 1597573) (lf 1597573)) (lf 62126769446959) (lf 16980386005) (lf 3326223)) (node (node (lf 114359947894924) (lf 125358687682646) (lf 114359947894924) (lf 114359947894924)) (lf 8523341883) (lf 1612349146651181094) (lf 3227975)) (node (lf 10404369013426501148690) (lf 44535120453701) (lf 139104396091565) (lf 3482023)) (node (lf 123708011454609) (lf 14430150867) (lf 8389615675) (lf 13087473688))) (node (node (node (lf 10000375941) (lf 14362894422) (lf 10000375941) (lf 10000375941)) (lf 4228177943) (lf 53332690001951) (lf 3326235)) (node (node (lf 5704425491) (lf 139653278580836) (lf 5704425491) (lf 5704425491)) (lf 35738356162593) (lf 2040037) (lf 3342673)) (node (lf 12684894365) (lf 1925315) (lf 110620845065368920025317422) (lf 3441021)) (node (lf 6778298373) (lf 52232641372183) (lf 2072701) (lf 10469531676))) (node (node (node (lf 24740957888517) (lf 117661166649416) (lf 24740957888517) (lf 24740957888517)) (lf 105015911276699) (lf 193520556818464) (lf 3457325)) (node (lf 117108257235077) (lf 1728707) (lf 15906726059) (lf 3244383)) (node (lf 12819095707) (lf 778319) (lf 62129722499121) (lf 11543830572)) (node (lf 129204227498147) (lf 123709622509769) (lf 1148555360443547838) (lf 11543273516))) (node (node (node (lf 1433745) (lf 16107823216) (lf 1433745) (lf 1433745)) (lf 139101174472877) (lf 8634112179769926238370) (lf 3359035)) (node (lf 18143619768341) (lf 125908377247941) (lf 68727060930605) (lf 3408231)) (node (lf 53328528744465) (lf 101553901283135817486237712) (lf 2056403) (lf 15033491552)) (node (lf 1433647) (lf 8255168603) (lf 3482023) (lf 13087752250)))) (node (node (node (node (lf 1597587) (lf 123158187999296) (lf 1597587) (lf 1597587)) (lf 62126769446929) (lf 16980385949) (lf 3211543)) (node (node (lf 5570207763) (lf 138552827412566) (lf 5570207763) (lf 5570207763)) (lf 8523341855) (lf 16175128805) (lf 3424585)) (node (lf 102815008776339) (lf 1477220814650114056) (lf 130307497500845) (lf 3391859)) (node (lf 2885984291) (lf 1744981) (lf 8255266875) (lf 116558433779736))) (node (node (node (lf 73735) (lf 15302418532) (lf 73735) (lf 73735)) (lf 170428463366166) (lf 105785658223678075989245982) (lf 3178785)) (node (node (lf 1677893637) (lf 139653412798566) (lf 1677893637) (lf 1677893637)) (lf 1441187619047604256) (lf 1974473) (lf 3375445)) (node (lf 2214846487) (lf 7315529805) (lf 140203907735787) (lf 3359103)) (node (lf 6912598055) (lf 1540282755446259734) (lf 208915598884972) (lf 13892812828))) (node (node (node (lf 86321394720901) (lf 16644636744) (lf 86321394720901) (lf 86321394720901)) (lf 9224227824150620029098) (lf 15101321433) (lf 3375413)) (node (lf 1677910035) (lf 55530505183301) (lf 9224444023324234498218) (lf 3375457)) (node (lf 1318945) (lf 1827023) (lf 1657386792661942320) (lf 12886007872)) (node (lf 1053937981860438178) (lf 119311441666201) (lf 3162371) (lf 13892943916))) (node (node (node (lf 1187857) (lf 16913129596) (lf 1187857) (lf 1187857)) (lf 1135011022429847708) (lf 55531981545509) (lf 3522875)) (node (lf 10330320810210796666888) (lf 7822338331541218279556) (lf 59930162339885) (lf 3539303)) (node (lf 87046201075363972919820304) (lf 123709085524113) (lf 1728691) (lf 16107233392)) (node (lf 7449485359) (lf 1827035) (lf 3383707) (lf 116560715481146)))) (node (node (node (node (lf 1409359877) (lf 16644571200) (lf 1409359877) (lf 1409359877)) (lf 12550824083) (lf 16980222109) (lf 3408153)) (node (node (lf 10403111059) (lf 131956428636256) (lf 10403111059) (lf 10403111059)) (lf 140200686117051) (lf 16712081639) (lf 3195211)) (node (lf 10477894764999764770828) (lf 14564335817) (lf 9298240007368015970476) (lf 3252619)) (node (lf 6644129827) (lf 1531270608053633044) (lf 16980599019) (lf 126454038577176))) (node (node (node (lf 1237127) (lf 2031683) (lf 1237127) (lf 1237127)) (lf 16644571288) (lf 140202833862815) (lf 3211559)) (node (node (lf 5704491029) (lf 16913465468) (lf 5704491029) (lf 5704491029)) (lf 106115624304800) (lf 7449976939) (lf 3490133)) (node (lf 4228112411) (lf 15906513101) (lf 131407411994799) (lf 3473791)) (node (lf 32438613270563) (lf 9076798002144061571222) (lf 2089087) (lf 125354795368476))) (node (node (node (lf 95118293049477) (lf 14228774996) (lf 95118293049477) (lf 95118293049477)) (lf 9224227823600260169882) (lf 7181475939) (lf 3506485)) (node (lf 2080563219) (lf 55530236715013) (lf 62129722712109) (lf 3514795)) (node (lf 53328528793625) (lf 62127843418185) (lf 1007699) (lf 13422878792)) (node (lf 11068532859376786292748) (lf 119311307448473) (lf 3252619) (lf 125355869110316))) (node (node (node (lf 2214731785) (lf 123159530176596) (lf 2214731785) (lf 2214731785)) (lf 35738356244527) (lf 1603336999258325028) (lf 3408193)) (node (lf 1261025489527668744) (lf 98530627489893313900199942) (lf 139104396091627) (lf 3211631)) (node (lf 123705863954585) (lf 8265082710607389065360) (lf 16712130775) (lf 16912539772)) (node (lf 7449468967) (lf 14967070875) (lf 3326217) (lf 126456320278586))))))
set_option maxRecDepth 524288 in
private def p2485735 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x234e2d581d104ad196e4d1865a8c6f14dc2e646158b56132c26785cd0ad6095a305c60b00d50c3e225830f0761182e30287230c6d15a629e85cc878702fc46943bd877a15a41e1429985321854035425b8e02182a12ac25b0ae209524d1c9a312e528c63fd8807085a1fe2517c05b026528b62c488d29457055c15f4a29817e280a513c305077528962c485b483d7017c0f546618d1219841134a238abe16c250cc589143117b61fc83f70775174e2f682248ba3174c2b285d0944316d450fc55f073128761c183b4943713d427788a891a7286411347ef8b521fbc4694a198cb6268c2da4a1781aa109c1df4a15839a078a509c1cd034510a61c48429076128462c485c4941f1c8c2eb80068d171c7c3454a0d83e6154a4b1c0dd01f517f638f85fc8d8f258c36346798ade0b3c2de83f90cf1282e05980f694130f441df4a0791f61ca2502c0bf0706280e1138a0192320e6a4ffc68705691a9e353832493fb02ec496c0ff123b247449649fb81fa23d415c49f9817627de31280fe93eb037407bc0f70c4b189436f865f044d27ce059822693e30d9c18c49ef85ba27bc248848d036a148c47249ef88c6119447249ed8abe0e6a4f5c0d901ae23ca468c2db11a127a621383c493cf1b9c23d49e58b66278e499855893c3037411949df85fa124246ac4e708f5086610c88d500d52776374847a92db059c22a46e992da1ba2310c6210e42276e36d89c693b3139c2d946278e4218822fac5f50c4d181e303806a93af09f4331c0dd128517de33185f70cfa0ad24eac2fd13a7117424649d1847a2302474c59d10f6167c42485eb11d2222a4e7c0a5044d236e2fb80dd11b5273634088c4938f0d9422a46a18d420c92468c45d08f51afe16d84828be302fc4e445eb8b3a23044e3859d0b3e212443d85eb11a117be113865f0be21afc32e85ef0dd20b6c32c49c581ba03e249cc4b910b5196649c847e8bd716742d188071182273441185eb02ca27122f5c2270cb217ac33f827d056927362ce823b1181272e16d896093930b6c1d049c78176271611e87a69387084c15c48d191a21f22351c0bb0739178e19285e30d45270603281ec936f1b7c31248f591ea18822f6c65b0cba17b42f7872f0dd226da4dfc26903a207aa4dec21309de23fa4ddc47b090611740d584a50fc123fe2c7827d0b6623fc15949b9807200ec11a49b788fa15742d949b5817608b2361c7390d8519e61a384cf0665185630587010cf1030e00380c30bae1c8c30a49b382ae0ad24d8c2890565246e48d866e8e6f1cdc39c8656935f23dc394497d819e0e9a34ec59d12f917662ec869d064926b6293842d0b8d26ae119823101c206dc0da88f29353085c185c36b0ab10c1e18584a7060d269e2c485b2934b08ac48285b293471c8439749a187060eca4cfc0bb044d26762ca8244933723ac23f49998e5e1aee39086ba92e3196c32f85ed0be21cbc35f8970932f0a3c11949958a4e15424c9c69f0649264613e82468c6317c4318498f854a0a9c03a498d887a160c2e7429d839a097214dc29b0539262e21685c492ff096412e814912fd0f7e1ef80cd020126260ed81e1098207224a4c3f108a11bb64a486ec930f25543c5898584761e8a4c1c9190739260648c822a92ff080c03a497d8a7217324bdc22d126f24dc32c46918e021a424bcc27d056125de1828585078124de2f5893692eb162427a85b292e7163c2da4971873e157c2da496f8aca09624b6c70f0e6125ae11488f108fd0a7614e80748c6717d4319464f8e1e193a4b4c7090dcb1cb437249678dca17ac384855892cb143c2de49638bda1b6a4b0c3830739257e21e895d8b060efa4adc6170c531c9431449398ac20e7235cc9390d71256628a85bc8447088c4abc8d90cfd19263928648905720ac00d4955847a254e11c881e92a31d9c42f80748dcf1c84373494f8fde1d4c00d494d8bda1aec1d043e987d20f5c44a44898912170a321c7010c85252e49886d692931ce43834947846603e433187390c39251603583250c0e1c9434f4943856a23e647c8232928323fc15c493f889e24f634286dd8dbe1b7249dc44f0e571cac49cc72d0db124de33f82b8926b0e3c1e0493391fa1c22492c9250e6d1bc639086f08cdb17d433649318e721cda497c5eb125b1964111492b871e0efa494c73d0ccf1c8433349278e7a1c8436349258e7219f2491c5f50cc124861c783ba923f03ec32c891d8e5a187a38ac5630b6a1c5448dc7390e512466481865e922f17dc1c089158e2a158a489c3830735244603580470c0a1c8c2fc490f80b607b2307c6930bd301ac2f4860e921b06ac112490b82e20ad2484c5b7120f089c482c8df0e5d240e2f886be92030ad447fc67f11fb1cb439548fb8e721bb247cc67d11ef1ce433148f58e421a02479c00700d6176c39286068bbf001c2eec5df0bb923c632e88ef8e1e1ba2476c47d11d71ba42f7865d04491a1e2fa868691d3101c20c833291cf1cb435c406f80da01bc15448e5800e0c942ee871f0d41238e34088e1844a237e2f6865a8bcf001c2f485e691bb163c2d948db8cc608ca46cc72d0cb1235e035821b11ab1814391865291a716942d3833282fb06240be8074865f0cbc00d48d18816107c19948cf836e14a424748cd81c6232e143823291930d8422a48c78852113a462c2130565) (ReplayFast.packedGroup 6 0xa3c4b7892913c10a36146828b0bc925364a6872e954f1cbc35d8398954b0e1c1ce4aa3884e2842550c1370286113a140c281056a04d41234a9f88be11ea544c0d915112a7629b85a50b952a6e35084610bbd2a6632486068dfb0a3c2e144fb89f60c9437e4a978f02211c4a24a9582be036407e4a93827a091a548c34b069e112a547c6ad06d92a36291848c951705b42f24a89851a08ca531ca5b14c613a43444a8789d2136c23c86a70bce0e1c055839c8c7b217c31e47778b42167c3ca800f0eed2a162cf85a1105520ce54188329503143c28c8a80950714242898a8190de00640078017003520ce45488690a1a0064007883294ff09ec2e64a7d852e0a5430347778f2a167c2d0877694f705ac15a4a79866a0e8253bc2cf05a215e253ac34b069e114a539c361089529c62ed863e94df0e1448a4a6d858e0b0c1ce4a6b827204ec2e241778c1605da534c351069e1702533c2c705922452149c59508620a4a532c595052214ac2e14a6394b6120c170868894bf18d439e46438b2a09f415a867d11ee19bc4988997046226741238a5f0b8a170c06b80d903fe066c1f8810b0372190c3164a6189d21a8252fc28312b523d60b3836511e91c46388855694bb149c2e04a5b89b6117c23e4a59870a0e6a149c2930b8918f6007863c905720444154a4f844e0a0c5274a5792ae0aca3b8c00f0ee1295632f89030d45294e01c803701f524de49b822694a3089c0b88a4f92ae0ad2526c68f05fe08a42468a4b8d4a1972524c6e50d29291e375847e948b1654141898a9413035407d49ef82e205943de48f591ea155a388c6dd0e21264e05a839a92df16544c5495b8b2a2122493c5c1124e0ec24a7c2db08fd243e1b3835d107123d638888d38dba1152424c5270b8521162f2868f060121061c18a00907b11742484773801e1dca3b1c00f0ec520e62158431128906860df8465034120de1c380d701351ace3eb87e30a1a003c3594833802e1b22417c387073520ae00c8017001e1bea413c4eb0d7d209634c862290170d844a247d1898e1ec6003864d038d1ace00b80190d651e3e085895b01c91dde00c80170e191dce00c8017129d1dc600c80170da518f600c863c8ed71b44219476793c228f413d84270b9d1d8e00c80170e011d860de88f28ebf0b741d0460f869a183c181414d91ea03fa04fc14d013e00fa3aec26700b6078a3adc89b034e1d6641888650eda23ca3a7c20f09ba25123a5c267121d1ce617a851b03d91cb60e686ff00311c9e10f88d3002d1c9611982270e4723643324721877a0efc2c28308865b087c10e832c8e3f15ac4b7471d843a097238dc85f039a0744007863d802e1be20d8ca0f0bbe18f435084f303611c662c789a480371ddc00d47178ede1c5a387c77f0e1d1c363a3870c8e031dec38046fb8eae1bea37cc76710551bce3b586f88dbf1dcc37946d38e961b7a364c7710da51ad63c186c88d671d3c35a46b18ebe1aca166c35505990cce3b183328cf71d843584035806a19ea160c75b05810c261aa830886070d341814301869a0c0217fc34d05fd0c0e162830286030b1418042ff858a0bfa199c75d0665006600c8332801f003c1994017802e0cca00dc83d00351c5e419801a8e1f211400d470d8f1e006a380c84100351bee405801a8df320bc00d46f39072006a36fc7b100351b4e41b801a8d93212400d46b58fa2006a359c82500351ac6413801a8cf71d6400d432d865a006a160c2c100350b3e167801a85970b2c00d42d185a2006a323c67b0c8d18be33d862e8bff19ec2ff43258da60c92035c6d300d5001e36980068bc31c042f0438d8e3e0e32320c71f0c81186638f86188d1f1c7c34746898e4a264a2edc7250bb5180e39286028be71c8c2f941478d12051a016c6890059194634486508c6b1c8431a46978e421a5a309c72d0c25181639686048ce31cb4338408b8dbe022a355c6df0d911a6e36f869a86771c3c19d46a98e1e1c32352c70f0de51a6638786988c231ce430841a18e72068204dc7390135166e393859a8ac71c6c2b1463b8e3a158a31ac7190ac5184e38b856289931bec26446118df213221c6c6b10719183635a838c8c131acc1c6433b8d560cea302c6a906750c963528324834318ec0d041478c6a051a04dc6130135022e308808a80d7183403545f38c0a01aa2f2c60900d500b62f9802c800f179400345e18bc2001a4f5c2d513dd26fe01c89ea8d3f0d4434f4911806e2442299c57f14110c1e28389be859b0b3418341b9807606e21c6c2c7071914c61a8853086df0d2c1b742e785860b9a297c3510a5d10de1a88532886b0d3c21b4433869e10ca1bfc34f08690ba616182e8808f00dc0234303807a0c0a180c03d06010bfe01e82fe86db0d2c1b640e58072039217bc2cb05ed0df61a9837e81d70d4c1be403f807e03aa074c03f01d1150e1ac8542888f0d5c22342f985960be22a2c3590a8911be168846e888b0d5c2224309859a0c22521c527148311742474a3f93da16d251ec38301ba0eca51dc61b04b7096c0354a3981ba1fe22edc5db000d28de39b8226946b073c0f246778d1219da337c7390cdd175e00381b10bae1c8c31e4a2394460e6a48ac739122928ce08582489347073412b46ff8b56095a2eec10b000e1774315469f864a14bc34f87250dfd0fee1fd83f70b9d)) (q (ReplayFast.packedGroup 6 0x37419b823b0fd603dc4fd81650f562d1c30e8ae6866f08ec3f580f715ce1fec0b882b90d02189c4fa87f30fda1dcc4028ae701ee08ec3f587fb075205c415c86850dba1a04313867f11fa113c54a8455128216d419b85890b1616342f186d1086927d651c80fc923f139c4d340f781ee2b9c3b98a011009187606e80bb123e267a07bc0f715ce03b43a987510fda1fcc3fb861d0ff6234c25284b5097208ec3ff830910021fc43f58ac7042e083c3fc8607167e06d450582af13ea02dc05485da941703744f087250cca02dc46c8b2e91a7201c299c7f70ff62b9c3b9880504761fac14486230ff20e3c5988725044e035432b853312622a8a311c58913c2199447e85b48c3b03dc57387510fda1fcc11d87eb02e2234c1e583dd13ee1fe43f880b70152037407e861d0c3e188c47b88d90d32278411a8225050a06542ed8b2f0c7e022459081b891a72b9c46987f901ba282a469cae7089208ec3f588d301ee0e3c50580d5077e109c59e8ae2969728445a4c92512152cf63b9880504761fac3a887ed0fe6085c59e85b9167213b259ec7330dba08ec3f58b3d15cd282e573823b0fd605c4505861f01f9282e3b9880511fa2c7c2dc474f842e13b6276874e81ef2b9c06c80f70ff608ec3f5828711f22b7a07bcae701ee05745a140f795ce036457380f7141602ec3d58b4788221fda5a2cae711ee27841438b4384761faa5a0c6c3076d2cfe06e82fd167e0ed42b082351586124259fc6cb0cda08d259ec171089d252e2e2894b089d2cee1e5857f15a624d40aa83f7088d2cce06e82fd1439292623d8a49062910a62c68429166616d24eec5b90ac2277258fc773100a12d42578b1f10012ce62c685b4966f13b42dc4b3585660ae456f828502e62512599c8fd0d892cc605984110f552cbe30385db165b02a411347ef8aa614842e6840d0fdd278e4f185b8965313bc2dc4a018176241c05d85b5133e157c50044dd89ba2ca2595c20f0e9e2514594c58b0b652c9e2958525128924ee49d85b4964b0d944ca4aad955a0c6a4f2c4e713c92c8e47e85b8940f139c4ea8a07134d2c8617e83188e5716c4395844a93a7149c4e949d58a4e275258fc4e70ff91ba637485b8963b269c144890095db2bb41db409d87820eec0aa809d01d127fe4ff8742963721242ae848c8f9719ac33386ab0e7a1f2a49ec93d08a5014e2f9860100a52c661b28452962f085c15c46b98d720e62588c59116212c561c183b094c3136c530471186d605cc10b871108a52c4e29388490b8e164441c4b118b262512307c42d1072183c16b8314961f03541de4b0d8ac21232584c4b9061128c62c985c090170dac40548d38afe1fe43fd857b100e28c406e828911a51dce3b98ae3896a2002566c1ab05b61a8c49bc5610901234e485867d0d8624c43e5c3b30abe262a3b9c7730ff612e43f8836504761fac11e878902e21f2c3fb899f11a6197a3e5c23b0fd624dc10987cb047a1e243b987fb09721fc458687f902e20d94584875307962b8c13984a50f560c24059893501aa2b32586c23b0fd61dcc3fd817101ba2bdc3fb8ae304e61eac585c0b30c4b189407c4b0984761fac3b987fb0af615f42bf88070ffe1fe414489ad0e8619b411e89e10f112c1e47c82b6960724f415b493784761fac3b987fb047a1e240b88b030f5602cc49b4b0591b2089a581c23d0f122c0c20e87f6960708ec3f587730ff605c4580cad505712bfe0b580bf126d255e4ab822695fb13ac2a946ed8dda123237ac48d0dea1bc4355873d0762157c55b4afb8996173257cc91913912bde05d8841133d2bce355865e8ee708ec3b94a5581ba26ee05d87248ee712bc20787f70ffa295426c87f50826100c3b985070f9612e43f882db15e61bac4dd4af3924608f43c480bb15d706ac1164a5594aa103c3fb4a55895e1ff43f58a550ff22bdc3a98487047a12d425c878910021fc418482db158e267c56288070cbe1cec29382891206170c2af86a294ab2bac52a8af295ef12943ff4a5594aa2b9a57ac9150cad295616d838314aa1eac05a816512c21b042fa89c494ab09cc3e581ab14a92bce25c87f095d71fd457585bc9597037405d8aca94ab29544da4ae395e6141c5714af38b7a167c5714af1919e26fa571c7f5080e2b8a577c16701f12bb635586f495d716842cf84130ee52ba626585bc95cf08f43c44ae581aa109c3904ae388321dca570c6350e5d2b7e143816105692b7648c822695b705c44fc4ad98d521a0a56bc2b515ab255c4cf4ad38afe0f2c490468d8bb61a3417f414d816e25ec15c8021029900ae05b898301fe187c46c88e7045200ac3514ad1835e08a24c1c0210046260a4d1c21d13452abe10f811304b128f64f08aaf14792b3e05f8aca959b15fc1e58921084e03e455c845295970a243924ac9851208ca563c57f07a210f41dd83bd0ade0e544c6815301d12b1646c899e9307260c114413f8242049c09f80550c06181a561c6a50cd10286050803e95830e241c588e4957f07540d14abd8ae60e9a4a0c9410b712aee2a085cc9573189c36d4ab7885a1702499c5b31266154255ac90504492ace1d08a5905aa2512558c47b0ac20e62260c2470132091412384c1021618bc3534aa7870a2a9c2da4aaf8d5619aa4a6c94d0b612ab634c86bc95570dac554c16f08a9130e26189149253) (q (ReplayFast.packedGroup 6 0x620d1cb7f0b46151c33c800d034603ac25788ae81d7168c33c826b043a004c5b985bd082e102c00c81d50dfe1c744c7812b025a12e407546798b0e0d641ab85cb10f5068e23882ad16fe09ac2d184a5043a151c0d187e1147222dc0d58b730b7a147437f827b14ae08920d1c47116fe09ac2d185470cf22dcc2de851d08da068a33ccb7d0fd1068e2c38b7f0b4608742bc826b16fa1f5c33c81a281d703ac0474b8396fa22b25bfcb7f170312bc4564b7f894a22d443b800d0fce2df659886eb124624325bbc14101f12a3e39d85c2934b02ec4d24a1791ee03545644a1591ee24c4564872d942e17122ecc0bb0f450a762ec8a8e801b004c006829d04ce2ddc396806514292dee45588b909ce22fa5bcc5891315080e10182aa96ef0734009800d053a099c10e8a150eba019400c846d0e3a080c0a7807496eb0bb406883a692f702cc0b2897a96e716743fac3470b7916b61478230853b099c08a85ad065a0a722e0c0bb15a21fd411440ab815620ba2a4c593085617042a4844a96e3075438e493591be24d25b7c05f03d918de2d286369447239c47e8a228e3313d40d587188e3b16ac38e4b2b8396078a37fc4cf0dfd2afe27f85bc956f0a2445749a189e616e241bc8d90449182e30581748e7309ec13e85cf0b5203d2005c38f124202740aa8a9b001603a229ac1d10a0214d426b42f185e21ce2356c04516dd0d460558836866b11b455f43018b1216d43948931156e1b0c1c1842d07621cbc35d83990e661b74187898b040226840a083510072113c22580870bca1a3c18083350be61ab4293836e95cf085c595454d86961532559ca6d156527ae16189ea8ee729d43b9473980621ce2487c2c315cd0d3e1a7890e964f0d44593480b8696202a4c1c0c1130520e61a7883895830b1c5604a9790f22a5a396c21d0e59270628889c0954f16345534a358a0a28d255fc21d157d1ace3598a818a0e2a02541c50315051d8e4398762859b0104166430980820c22546c2b3057209fc0b985e48a9f21ec007854e8d270e141c385e70d261a9c17f8a8c96df0d9c0b78319104b209407e4b6d83a209725b5c2eb074d2da60b88b67842625025b2c27d0e492d8e0b589c696c3141c2de4aef81ba2bba2fbc5f704612d7e11d882296bb24142dc4b5b8802103400c4b5985be06bc23f4b5789de2c8a5aac0dd16a702cc0b2862496a31b541bf454f90f6006400b86b48a9b153c2a64b4f910e0e3c44a4b4d85fa2c322aac087010a1552586c6c311f62c341da4b478a2a07b23a9c0bb0ea51cae2cf85030b79183e1b2858909ce16c4395872f0e621ccc21886970d521b742a884550a4a14ac0b7860e968b13bc45647f5834e1fd25a1c9230dc12cf62758b3112d22652598c1ab09d6232a37ac5270de92c7e05a89c8929f11744a74b0986ce05cc22a46c78d8e0eda576c45d13bd2b9e16b82df11c92b8e216898b0abe0ec22b1c3b50d56158a264c52303861322556c2db06ca2ab44e44ab185fa0374576848c954716dc39786bb0dce2ac202bc05702651bb637685509443239c47e8a208dd30e9c16986e908f52a6e1d3834105f12a5627789a694bf165452f8a44947f204c10987d89473206c10987e094170a3c4ad49358e5e25d2493ca7d0c0e234e21885c49197117423e461186b20d5c2e5454d9016153430841f182e60abc122819703e223ca401c25b0c5a25140858597048d200605b804301fd1ffe21d85a70b9d1ff632f88df12061cbc51f47b7817e02cc3cb47718f6e1dc237ac2fd085a1bd42ae8561124d144e43985030a261d8a286c8730a1a13fc3b142038406068a110c019002e003c199822114ed1fe62c584e10b651fde1ce856108f51fd623c8a87070a0e723f9c6a10c12164448a47f188be2a6a3f6c3cd12691dce0fa8455089e02240a285e48ea70b6c1ce469d8b021a723a8c1a7035e176c05682268d97069c2ef45338356086a174c0810106156207bc02305d103d6401801f95ce03dc00f823b0fd60a2407989bb046614cc47b867d121503ce07880f30fdd007e4038b4301ee2b9c0768773100a1d4c3a887ed0fe603d4040801f0ff627d43fc84a5096a2c7c25c80dd0ffe20043f88b3f036a0bf410780430fea16cc2af83b50d96248c33688cb165d1fd657387510fda1fcc3948735168a248c597401f8fe61fb43a88773100a03d407b808115ce05c4330801f0fea241c19b47f594a22b9a3f7c9570569198633288f711fa19f419b82b4803f03dc00f8ae702e203d404087510fda1fcc33087350e661a1c49186dd15be0ad414285f31222194c22a8365043608940d28b2e8e27176c0ca82248cc32b9c07b80f10ee6201404087510fda1fcc1198337850a0a1c19b44ed8b1613942d943378be6194c2da85b90b161634276894509f2086a07ac0f50d061aa433f86e501ee129425a84af163e12e43ff88010ffa1fc422e8559062611ea07ac57b01ee2b9c3fa87ab0ff60cdc3fb82b9056612d458f80f504f620043f786610e251eae0b882b8866f03dc57380ed0ea61fcc4fa87f901ba0e0c05d89bb133e260c14282870cae197c36189b71206287407c86a302da0c4448840f795ce03b43a980f704761fac19b87ab0ff2234c3fb899f11be1a044d889f5100d234e3d587f9066e112457380ed0ea60e5c46989f5958e129458447ab95ce) (ReplayFast.packedGroup 6 0x39421881610d71199e45581af034e215c16d82890ef220fc43882330cca23dc33388e70cfa1cf43928adf05660ad405781730bbe17940fb896697a305ac5e8493d9712167c49e4bdf875203b43bc887105122f845ef8545044a197c46f89030d022b7c15982b503e605cc2f28619105e03925f0c28904662f7e41b86648553221c3f2881f05120aa41f582ab10e220fc1f4842d06ae038c07088f311ee1b0c4988545108a171c2538bde91e7195c33e8227044a0acc06081a50422082c4794bdf891622ca154c3d710ae0ea414480ed055221c43bc88ab03560b6c11286570cbe237c47b89030d022b242a28adf056608440f9825b0c3603944a580af07390aa61548a1f893a22ca4b3ca1f0b850aa614484ab117223141b282130a4e0aa2413c1ab09d6084c4b3882697bb0694112472d91ee24c4396823295cb2b942e24b95832a03845ca43918e5216d2167c00d04ce15dc2b7839107260b3c12b841b03a2003a50ac8430b12299a0a7c257029e097234fc28914290d8e0ff848b101614bc34f870506c617a25edc8f7126208cc5728a10979305ac5e4435786ae08ca593cb271622170a4a5c383070e0392417c0af105d1ae64a5844f0abe1ae20a7c14f02352f663fa85bd081613fc31e41498b4609ac062821f02262abc12e81d10396052409980650816005a155c2ab0ed12f5e10f811316da005a5eac38714052c3e17d8b0e97a707cc1184bd1910e2f3e05f87ee979b020c22a40a3818a028a5e5c0bf044d1f5e0b087d6979324045124237807200ec11b42f980620be2155c03906ae26e2051c21f01ce028a0a4c14905552f1e043860a90d71af42ae886a978b14545c94ba180be04cc01983fd1741028e1ca80a293b705ac4ed4bc391fa25ca067c0cf0e0123b62ae88ec9783238c15a42ed85da00ca5dfc38b01260ed25dec1950921276e4ed85f0972b00a4061417982f22e52547c4630a5a184c5474ba984e625942cf85a1083e2e125c9c5a317250f8644a83e110f92a662058ba8945f00440898a2f00e909fe3378915048e092422f827f1532071a5ddc10d01352c560ad81690bc921162168b14869b0d3442242c592621b0c1628ae310592ee602f86f8976f24c45224bb583e20aca5d9c161089d2ec62d185bc93b71aec4ed492594f624945224baf8b120f0a5d6c2f300652a4e08181570265130654984c0975705440a581328147044c051495984de25625cbc00f00322e5a5d4c41f001d25f617a897c892b169c24a45698b4a15a25d3c7a3174b0ab44aa4ba38b522aba5d0c34108412e7e17a84848a171f9428885010ec513f628584fd0ec52e765c487c48d2b1a5418a4b9b8a2e14143b14b9984fa03d25cbc0170e1928661428a18972b060c03a4b9384d216f2003c0070e052e462ce85cc971f10343b141f182c207c25c6c4a509720c22527c16b149d125622085ce859b0b3424a4b8b8a0e1d8a5c4c40b083e1d8a281c5030909282650483c4970f003c00b80190de52e1600b800f00321c5a5bfc36f08952d6e204841b0ec52c5e3fa84070ec5125e448849711252c3643f84170f712c06283840b0c792b6610987aa927b09cc4ac43a382e224f415a400b871e002c1e0432b8ae60e8c242407180e20caa569c07116b50036038800c844301c4110400f80e2003a00bc071002d1c9e0388726803301c400c498f80e2263a4bfc07112fd0a6e038829a80eb01c403a417d80e205f250cc20f056525a60d381b090ef109c2e34873880e10643b1486b91de11ea433c2131601218e50c82248a6b11ac2d5853490bf167c2d087629097167c5b04811917e228c1e888968f97238c15c449b9166215c24d88aa8f2b221c33cc7c5083a22fa0d1c41d080e10643b8407385060ad2038c87300e621dc0d1886700e2103c42f407180e208f43ca823b10222b2c33c41a3834612944354357885a1f2a0d1c0710cf2068c37a84b9109501c611e807086ab23444b4855080e3218c3ca835506ae2b4c42f823b102201c456c886680e315fc1aa835707a201c256cc67914af0a244ffc0bb14a121ee17e80dd161919e6039887710f6167433c4869834e2cba1f3c173162d080e05480b70bcd01ce439807304050d4e17e83b080e701cc43d828900e621ec2c481a306a627fc424886b163a139c24e886886a7055c52b886710e60d4c1ab845b07ce0f643ca8a0110bd295e0b88795047a21ca4ccc19511e501ce15680730b0e21ca308c1970f610d6627785b280e301c41dd40e985b6139c1cc89990b6101c61aa807106ae03a2154cad90aad03a61de839501d101ce039807106ae0d642e886110b520aa251cc27d14f521be059822c8faf05cc2f4471d879a24820d1c1a310dd1bfe04982348a8b0a24118446d81ae08d20d1c4b510e503ae5bf81a301d6080e11d881081d7151c11d820301d6208a101c23b04060cae20f86fe840716fc13585a3043a11b40ea871d0406095a193c40b1055068e5bf84a5064e068a101c11104050c9e2df85a304d608742a38327083e12bc19586ff08da075426b854504ad0cae2df82ad00e201cc435886905562df44d187d6864f16fc156826b0a8e28e4193832b00e201cc15585a3134612bc28e4545840e151251cc21d0b4609ac1568a390dfe075412b871d022211b42df8202947309ac2d187f492cf0d944b346ff8816)))) (q (q (ReplayFast.packedGroup 6 0x107c078414d81ba0d5a078c00d0b46102c3518bd717710136144804c8117190c00f404d814607ac3cb87d910fe2b6433f88d9147e245c113879715b219f447b8ac901e205c40a680d901ae27842fb86850dba19fc46c893110ba20a43b28225034a177c2f089c7109a128c4418849036e15742c88593137e1fcc405804d011507ae48b80a303d61e3c3cd895b12c209a413987fb050625ba4b0c7dd12c2007c135828912dd25864cf828311be27323c7c1eb122e1e3c4adc4b5113d1e3e14480a303d61e6c05d876d1062219448b896f0f1e1fec4cf8ad70b2a195c32f816d02ba19bc4988903048e256c53285c507e222742f48b2709321b5444d843305c225824b7c7bd13de2f3a3c7c11d12de1e3c3ee496f95aa23123c7c7bd083e102c2d1800d0ede2e145eb830700be0cba3bbc50703a207920f5c28913fe07aa30dc2e1074107ae14481ea83e32c1436c41eb83e2028c0f5827304d21e1433b878883d707c448b80a303d61e2433b87850c361e844b2872d883e1dda33bc7b7149d186e08e878f095e1e740d3861b0e5a089a30dc7450f1a1e4c06080af0bc2177c30d86770e8625bc1498a6501ca17940b98217160d266620f840b172d1e3e112872d8f1e195a0f5c0a3154a028c0f581f181461e1c51d87850e5a09ac3c487450f1a1e4c0f8478f976e1e3a396c0a3122e1e1c51d89990f121d143c6879315c61e84254879d03561cb4333878e95c7231433e893112de1e3a4ccc0a3122e2664552c7850f6e26ce4ab8a7a9317107c2de840b131526663c38999035612bc3ce49998b46102c4bf87a10b7a107c4c5c4ff172d25fe47188c4927b1e8c49aca01117d245e05187a31142295c44346a3883e102c31e871b0a0e07a20f5c00d0b46107c2058bd7172e1c3428381d103d50b1e16382c310521a8c3c644bf897e170a051c0a313a1231e48684f516b9211601482330126140a306cadf01c610bc5a0867c87af02bc1eb450385660ad4118808503e626621d5c589051223dc498846704660eac50844898b120f84233c28911ee24c448a84890a890f7e15982b5143202140ad849a86c7149c47d89311635028e11e80a28557119c28140a3814622820a4c9351219028e11e80a3103d04be2f3860c814708f41b180a3025e0e5c0768289107e1de445f8149112904be051838f07520d8c15580ed051222fc3bd858917921f141f088f70f1e2f6c34f8ac901ea15ac2b280d507be060c097812b12fd0f862c4839085570f341cb80ed05120aac41f88bf07c205265e4814886c708f414480a3122e0aac438883f112a10b41ab80e3108a05ac53d85f70cfa1a1436189310dba262c57185c7118e114c2c88362922f0a2407683a9083a20fc3bc87c502d617dc1448a7b0cfa23dc56486850dba19fc46c8225044e065401480ad0bb6185c58180e48dc30a2421686e0908b0e5c3a8c5af0f29126e303875104490c060d481a50bb5028e051823d110d05265bc8743124619b4113822504622e5456440a3847a028c0a4881f01da0c04144849b108a28ec1338916814708f40a4881f154a24f414480ed075222fc3e28bb3122e2894051873501962e8434389b2976703b424d4aa5851228ee0b58bce927b2254180c301117d126e45f83010935245e45f85890b6a03d43c78728893722fc43187e50356126a051c0a3001a1c02370c16b127e29ea33bc687124619dc3704149847a221c0a4881e91e706540dc484597a21f120f8c5950e5a24c44c5878e82930a240f88bd10f8a052444a842d07060d5c07080e301aa21143f288f30d6e1b5c1cd844f014a055c08048f3851224c44b78aa4908b10b43bc883f10e20a2447988f70d8624c42a288450b8e122c459849d094e12844558857104e22e23c7c595051223dc33789311592091c14985c501320fc43c7472d8cae19f41138adf015e23ca0a4c28917a21f140768a3b0fca24f40a443d795ba0f5a389c3810abe1cb2154c9170d3d052645587e507520a245e887c50ef220fc4388aa10552195c33e86b70dae20bc58187130cca19c40a486e101e91c4e56487130a892c0e2188bb28dc316540398bb504490aa64558aa10fca0ea41448bd10f8a23dc4988ac90a8a0aa437086d91246239c417871305262a960a480f48e271de441f80ed01ca1c4c30b42a991ee151456488ab154203b452f82a89543030417283eb0e6f24641d042a995420ea43bc883f10e20aa439b81b516122a3645984a710ad28ee1d4877910e20a2454688ab0356089432b865f11be23dc4818681159220bc51d4a8d875211c424dc779107e21c41448a5f093619f456f88f28937297c3bc8871051223dc5648545147619fc3428b050dba030424d4a3b85662b7c108820b1476039224dc779107e21c455082a90e6e06d4584849a94bf02bc5ea4737855203940d98a3a8d7305cc15b808908a90fae0608ad087d3084c58189c683e3221c0f8881e87af02bc55242a98bc2186c55080e483e30aa414483d707d60aac438883f07d22f441c1835701c2038c3e2893d1156052407a859514be291433384610e8606bc2ef86870cee2a340f88072829300340a4870100be0c1c5c44667844a1cdc52243d785120aa41d483d717be2f443e2893d1156069c0d7866710ae22ac16d8779107e03b435c8af9044d259e48189c88d730a2405785e10c36) (ReplayFast.packedGroup 6 0xa2415982b502b6083c10b80bf0d461124144829d0ef221c45678227162a181c2f486570cba248c30c86410daa23dc477894b0a8a24c4438883f06c622cc0dc849d032a06744558a630b2618ea349c2e109d21fda1b1c8f70a4e0d8c42440b187061a4a016c0b1005916462c88a8e8993137c26440eb952203aa3f8c237135500b616f802c86970d2c5e342c985921fc22cbc267145d13262cb84c8895309cc25444a3883a128a43bc283124920e613388388eef09a43bb434d807a0d3241ac2671069214e2bd8b908ad316042b442f9868a0be2425c0af044d119e0138054875f085c0b4c16905710c06180829d117d0d8e2e383630b2608cc1d7843286030a7445c830105120a7443887790b121a8c2248466856f05b410b82b68e2713cc2d8429d895e0a72233c3c31096289214ec29d094a229c14e85bf156e1a8c42980bb14aa267c44786570cbe15fc1e8871308ce240c4f6485387c60a7625a829c8e6f02ec39b82268cb3143c5c94503844e24644e5429d853a140c25c84a510a5140e35188770a0615fc1e88b8d1361140e05d82db158a187c52986650cfe0a244dd822714aa0f5c06c865f0cba2184416890311de19640d7850290ef129411e879e90b31294448429d8d460a744588859017625d41e884b910aa149c14482270cae24c443b89fa92eb1a8c42c86a3082e2b2c3b4889310c220b43dd8289136922c624386a3053a0c3416d830911622b1433f86650dde1b1459989750afe0f444d8cac50cca02ec1138ac90cbe0354481898b87820e043a9497588ba224c430882d1362290c4cd8ac9042e06d40d78af091631a8c42cc23d0f421d143c68793051226d44ba4845882e1eea14ec4b505391a362c484e7134e1ca44988a690e6a1d143c685c185120f7c425429d853a22ec45485c10d1a204625288b08d1b02ec2c486a308ba0a2452a82271126195c2bf83d10551170611e87a0853b0a74456830107c708f43ce429d939a211414e84a511690a7614480bb10ea210c3be86a30a4e0f8c14e8a3d0b8e1d0c39f85c1124619b4352822915a208cc4e981a701ae1a3214ec5930b22157c22e8527090e02ec43a88430d461124213898b1022225c42c830d13f6195c35b86e30e0e08a414e8479073d0a7623d85530aa20b8410b829c93f723dc1b18b0f0465216642c83090ea60ef450b86b6931702ec4f0866511ce27b21f1c45d10ea210c3be88490e861cec39f85c10cda184c3528859046627841c089d307c6035444b82fb1315170616d80bb0e861cec49188e70dca17043fb4845939a139c42289a6939b1a8c224823d0f4a1d143c9858909ce0a244d383c3109526d605f83df0d821d0c424855f0b22164c11388df0d020acc15a8217041e056c4a282e1073d0f7e343892307bd26ce29384e70b12269c39489310512170a4c5c57f07811dc6201877092eb105c3c24327864e1b0238ac5890e290946128813292df05745454961848a256e0cd81b8922f0b0c164847a90971624394873512621a1c2e18a1105660ad4295813b042e182a422c3270e6920e62028415106b2f5c2d58016835b05b402289fa805b013c0d68043005a291a3fdc97509ea1cbc37388d08fe7084c57e47eb8b661cbc37388d111551e3e1c183528e5b0fcc1c3810e8d7314045c246a38b7e0ab41cb801e8cef035c2ee46538dba29d22ffc03105ed152e0b28289056914960fb88d68953212c5c4436f85920b0c240883480e71cb44c5401f8146007c3c5881300e628044104307817624bc36c816f179a27f2075c5e910721abc5bf4073803e0dbc29280730146007c254854b102e1e2c40980eb0f5a059c05d8b05101e187c36c80f901fe11540a0802106d60d9414a891081d716bc13580eb060d17861ea881e8a970a3c3f54525803e028c409878b0176207c4da865f120612bc40c89c909722032039c01f00e60dbe1ea84a886270e8422a80ff010629e4189836f008e17fc35740738146007c40b878b102601cc25443279246267a039c0bb160a1b6439d8add00e50c1e2d1841f08160c9c257881903561f341838bd700be1bea193c41f064d12a600f881e87ab12d440e421b8c52181a039ca590eaa2024407839b1226157c40a85c50b8615fc218852b0a4a01cc405880d08aa05bc55940738736244c1c0855f102a171442483d5084e289c40d401f80e6007c051879710fe2224144890b0cfe23f451240f1836202a45284073803e01cc078821b11460c0605d8a2c8437007c0398a5701e107ae1c3891481e3028c3cd87a50512289439986dd0e5e1aec39a86870e5224c42c487450f1a1e4c50885c308620acc41786b903ee218c30385f30ca60c0410d40738512007c051807313fe028c03980bb11461624113865711be24c4340872f0b860acc2a589a680e71e4c3c687450f361e942c48a250e521cd447b89310d0e248c2e28431009b089c4228224803f245c05181eb0f2e21fc0b8804d110a03c400f8595050601cc33e867f0cde24c446c899d0b8607ec26384a910521d944408227044a069c0d780a903561ec2078c87f01e2128e2d1826b17b101360f5887f01461e5c48b804d0946007c2f086770f71178643f879702e2047432144a384d603c2026c1eb0146013443f879701e30a243dc808b816626ca026c11d03d621fc051879702e2245c04581eb009a)) (q (ReplayFast.packedGroup 6 0x26742e185c5098e07ec1a78454809b007c026819d058a007c0268073033a168c06384070a2616f2063c01f004a0be40264073804a007c42b8779107e0134156807301ea0a0c2ca83ad114205c4485867d0d0219bc4988627048e267414985c30b8a200426381fb08560a241d187e50f6209cc0cb80c70f890e8e0ec81bf04ea04742ee42898152026407c4073803e0e8c039801f10ae0094026826b0f8a05941d688a1051209a41f487e4875b0134207819c8747007c012804d04d21f9417cc19d115606ac20782f911410676012801f110e067445c899f0cbe240c4438857074612ac45543a381762722162c7e50eee21ca14ec1ab12fd022e32f89b71389007e02685bf003e022c2078b3b094a0c22045c4af003e0a240268025053a022c07a83ad0a8e16541f583a3023a0f940b8890b0cfa1a0447b866f12620b1431389b9048e0a4c2e2880107e217dc2978997036a19da1f2c88d11362ea44f087dd07c319940d58836875b0eb41f583a3023a0f840b8864287c3223444d80dd094a0f92045c3970116128c1d1c3a301ba05341f087bc87470b8c3dd408b87d610b404583a305c610743de442d9126053444f43eb909e053442843e5913a08cc56189d481172234045841d0f750a7600f840f0099007e144804d004a0ab414e801f08920b8c58643e182ca02cc4a343ad9126227c5a48a44803f16fc00f43a386ca10b41d143ab816624b20d8c213035625ea026c025009a20fc3bc8871117e162414483ad05c60eac3e28887082222840b8890b169610ac52882f9163a17dc33e80a9016e065449884bf03610eb61d683a9009a0a2401288bf0ef621c43bc883f07ca221c5a783e1078e22840b88b4b0856294417c8b1d015202dc0d285e706d10f861448bdb07c10f9649a8024875b01341448025117e188c44a43ab8b120674562867f0e760ad415985c302ba05b4292436989f21394353435783562ad2128c05b04a21d720bac463091903c65e1867e809b12bc012804d01e205d445180ed0512053444b8335971a021217cc28905f105d6078804d004a0a240ba42a981661c920bac2e308221f1a078c04d01e20f2c15440f1804a16fc0788175111d03c6026802506d20d5c144862301e20cd21b4c2890c460a2417184110f7503c60d381af035620b43b4888d12162d2c33f842b11fa269c3fc80f086af162453488650e8205c43294335911a0be641b867f12150b8e0b280b30fdd088e10b836913c905d655b8622819f03240688716818f059405982230569028e49888f70b2a2b944cb4085879615fc005404d853a2224440804d094a220a026c29d136612d444240258b7e0ab401287a3014601342078085004a05d425b88b8810b00940ba88b90956009445f858902ea1e8c2df82ad014601341ed83970ef6021407a828307c223dc498852f132e28441d580d5084e22545a78720810b00940ba88b9010a22ac0d587e5009a16fc15687a30146031c459853508022e3a063c0250f4616fc15680a3009a031c19a8ad2818f00942df82ad0f46028c45f804d010a22ac0d587e508ba1c541c083db018e22ac1d386e90802103417c84d90ec607440f340c7818e033a0bac0250f4601342df82ad0146103c01288bf0b1205d41448a250e5224c44248a1e82eb00943d185bf055a028c026840f004a22ac2a387a30b7e0ab4051844910e21de441f88bf16f6269c2e08734810b00943d185bf055a028c026840f004a218c45f404d804a0134443819d00e712ac45c404d804a221c0ce88b9009a1284459404d804a22ac443819d1172013445f84b70b7e00943d18887090e117417182ad0146215c18482db00e6266c44a802503561f940d381af0b7e0ab43d180a3110e067445c828908921de441f83570cae19f4113884b05660ad405f85df010a18e432a853300d205d21abc50f051200942df82ad0f46028c47b8931159203541de84270b8e148422c855a85c70ab4051888707ca0f4c42b889500e7140c05f88a6809b0094443819d117212dc01285bf055a1e8c0518871107e1de42448383112a0f4c1c3838507020a242c488ab08ba1dec42b8bdb05b61fac3fd8657133613841f58968804b08f4257804d0f4a1e7401284a50f3d009614e879705121e4c3c6874506ae1e6c2be8799004a1e84039878502d621dc5e08789035619643c34025885a11741448527135a1d0c39d873f124619b4352823313a6233c07183ad0e22164430987f10b262c445688025101613a417186048afb16fc5c68b3a86af0a742078796809b191c14e8797009a1e74154879907c20eac24e879e855315fc154404d8c8e0a743cb8667009a1e7c2be8357055316241c7869f0721013632386670b12117402687990afe0aa41c846678d1a12d43d04647853a1e5c1ec83cb0f361e6432387a50dc210743c24073853a128c039878904e6199c0d587868c8f0a743cb83d90f360f2c1abc799009b1e4c3c6874505120d5c5bc80e30e861a1c491866d009918ee06480d10e19124620d803d881220d201dc03d00761242297c8f70cde24c42d6899d0b8607fc263863b0a5e191c382454b89e611ea0cec6a3033a02d44ab854b033922c6007801914ed06760ce86a38a8e0c0414e86a3114f105c3e24137826e08ca31dc59512c216b20cec19d0cfe151646c8bca86c723dc09e8232833b) (q (ReplayFast.packedGroup 6 0x1f9a229c02308a61f6420887dc88a716a4120854f0b26114c2b488c501de255a2c9c76d10ca20c42c3816d02ba09ec142857f0cba237c477872f1652227c2e684af0a72226c44e859189ea06ac465457f844a06942be454f8afe104401180ed10ba1d94414854f063e21f22a7c0dd13c21c9433288f7015202dc46c854e8aff05b40ae802304f60a14157898d082221743b2887d0c0e037432484af110213d40d5890d0cae197446f88f70c9e1cbc11a81dd09da066c0e4457d844a06a4597456991f223122a7c67d05260acc105896e8953129425a84af11762e0c45a4499893203d425485258a4a153645187dd090326f424045258a4a161c07683d9097212bc5c6800b090209f415a867d11ee27843ed829d111d149601187d9111226f422944a98046228413e839d128512661418499094716a425184a911461f742778b668953161c07683d9097212942578b8d001612a43e987e10fbe1f6c284c45d01ba250c13d87390b9a13fe2138521156112a610982b90cfa1a0c47b86a9095214842e6827b053a278444744a984261fcc5a285528947008c15687d9111228fc27244998506120622984b50fc5114e25a84af117622a450d842d8356174a1f2c87d0117022c113439d910e035406e8895169e0f1c4af4251835e1b2a0bec07502fa09421c0ca810d6613fc3f1407180be078c0f681d1082a146a011c01f00e2008c21688a48047007c03880230702295444c438180e2007c46083d10046267c4dd865f01aa240c2c384af171a24e44c588ae8673109c49f82b480e301c401182e2863b049c19c85b680e30f9401180ed00e20c743e2899f14aa237c3dd868112161ef418fc9f500822b1a18ec40b083e105c18e80bb004612e452f8b050cfe199430f890b14a620c44328b8510a2267c11884bd1406197c1c2890307420b6c16a82dd1136239424c81b511390c7605d8b050cfe12a43f28ad911410c5e0d586be80e30f94011831d0b0e01c43d787b50f86267c52a865711ee12e43d98481093e1ef43e0831715b501c618e83e5055a008c00f85eb0b0e105c05d84b9160a1994038889f107621b442a8adb062e2042038c4b90816107c03882210a6e13fc2e6806f06fa156a038c40b083e02ec13585bd094613fc4cf8071001e005c32f89670d610c7605d801f07ca17ac01187c5082e22e420f840b08a609ac2dd8a0307020e741568583044214dc2e6806f0ab60df418e831f01ea0f0406a8b6488a7007c2f5845289472a0c41984ff115112063dd843d153a104c3b843e594020f94451842d804627fa1f2c77f004603b452a889713ea22fa17cc58f05f10e7652a8894862f011402182888437209418b41c589020b942ee4037920216ca015c1710cc5008e57b801f00562804461827d006e02ec4528171050e0a144cf8adb0cae197c32e88df136e18c448186dd11de1a040e284d91182008c45e84b30a1e142442d87e9159a22ba011c171003e21e43c08ad90f560f9c01141c5900e17ac43c87810b7a09ac3e48a030242049c3968079043500de00f802b04fa201c14382851402230c20b87c902ca02d44cf865f0cba18c447781c5094a12bc45b8939115e23444fb84d9006d07160158081803e230201bc4170f922e4c20984030fd2280c093854f070a014403c84bd152d00ae00f8037038a17ac2bf8b99038a007c13d85eb005605940b8808113de102c1358b730b7a18545c24081931a2112015c99f0cbe1b7400f80370b0e09ec0e285eb0b9e109c227839d133e237c34082b9017627dc0408287050a09ec0e2803710a6148400f85870bd6173c446802b0882227434e8569113e2e144338b7304d210b21cec99f11be1a0415c80bb13ee020432f865711ee26e44818631050e0a14120827b038a007c2f5898d082e21843dd86070c520f9201bc03702e205940e287c5082e228201bc525003e07142f5827b09460e7444a857d050a0a1c05d899f0cbe240c52c88df0d021b744fb8037003e0ae4438854c8afb09ec00f81c50bd6263445041c59402071413e857c838b24d40e2857f933e195c36188f70b0e1d9a0e2c99f11be1a0432f86dd12060a1c142801f140221d43be80bb04f607140b88a5915b60ae42a6c0810bd21b541f444d386d61152229c5bd08161432199c5cd07f61fd42de84cb0665081626982050a850cce19980171161071644b898d1145008e035864d04b61b442f285fd01fe29640118435038a2c640008046873b05c4450402384b61b4452c80ff14da10d42298b191222008c1ce855f0ac215322bec59d0b52201219fc33f011d14ce2c7893a8a5f04e45bb448f96722392015c99f0cbe26dc32b88fb017603e411780d7091e1584232802b0eb1149605d808b133d13e65cd87e489cb13bc4a044bf8402154a251c98d1129122627c85b8885b1f744c687da87d724dc1cf43e9886a113a1f2c39b0e5a04821d6c1bf13390dee1bd808e874707fc2e1434f8b562db21a2c3450bfd0be657a8226856f0a4c116c0c1035208b2149cbdd0bbd0a261188233036e06d44df4025855621ca00fc01f004a0a0e076819d855a08fa00fc4b9003d031e11988f70cfa0adc33288d9056a1c941128a1902ba02a405b875a80e723644f9404d884e113a00fc025003e20fc3bc8857009a03d41418595075a22840b8890b0cfa1a1433789310dba) (ReplayFast.packedGroup 6 0x89c391803c80e316a43ff85cd081a003c0e884cb03cd00f600e800904f6263c4f0807710c220b41448890806b03b42c380a50b52034c1c9821f0af201c426684d109aa17340f3827b0092089c392865f01ba18c43dd8165024d006e0be804105060094006826704460f64064803d0922026c257801b00be102420d8237001d006e0b8801b0de60b0433d80350e1e03744a185690d91026e25a8282807b0f741ec826700460efc451883110ca1db442880dd095e226c01e801d00be1024067889f018e139c2e98285050e069c0d6875b165e02a41c586570c4a2a4c04d41ad842e06b2067c9c10d722dba01ec41b0079032606480ce84470094141804102fa003425a84af0822088c06481710b52161c25284b901a2099c02f803305e208de0e881e281a32a6c1c986df0de61b2428486b081930344064422384ce0034451876f106221943b6888d113e033c44d80dd09ce031c13d8285050e2e8c1678717003a2dd442885b90e6a174c3748923034e15741118b2e81e705c4312822713ee00e406e88df01e6224c430882d05d503260b880a50192022c379403d801a00f438b417d8506010407681b081e3122c2a84071894a12bc237404180e20294011888910521d94141802501da010443e80dd0f6e02dc05487b901e203d42c7827d13c2199433588d90ce21aac1128245048e065c1f9815d066a1772078c58700460034133823702e221fc0788839054a0a9c37c800902f908de2c3802310fa037411b894281e316a407885ce846f099c00685a904f61ce455786f900be03c41fd8bab088903c600685a904ce2abc37c805f16561ffc21f823712a10106011807111120a0c012804101ea09f407880ef04662f0c3324041804603b405287b70f72010418f817110fd08de02f8236863f008c07680a50f6e1ee4020887f015202dc1d488290eca16fc2c3831f1216250c2fb867f0d0a036446c88fd0dba08940ca85db0d9a16d42c683e8863f099c00685a904f61ce4557844108861be402f8b2b12a208de3a580330eba0d0c38d404184ce16a4563898d00820a94153817c80e3008c444823700e205c41f24071804a0a0c0118889046e21f406e8b6501ea089c32b88f713c209ec2c3887f0ffe1ce421f831f0b52008c0ab81650f72099c0068aaf0df2017c59589510eba0dec3a580710a2e1c6a18fc02307c908de1418023044e237c397868110521d9442e858701da0c7c0b887ab056a09ec13e8337046e03d403b88850b52173c2e684430a76254224cc51917150fce13e80f087e3013405b858f0ce619bc46f867d0e52089415985b3041e1d3c5978389033218d2078c0f105690e765b08b16866b0fcc1f883b284370b7c021821a85d71a042be42b193d22c62026c90712e50096012849f009a0bac0b282b1092e1f6a158cb550a8e12bc15842eb804603b425c81b1109a1f64175831f863e21fa026c49f004a01342a641b1897212bc19a40258932013401188870fca1f142c9839d114206c445582eb004a215a175cad90d0a1b740b289c6804b0bac012439d82ca008c1ce8b0a8b271f1445c80b302ca20fc43884ab094212dc45588b310ae24340d5845d0cae197c01689f7133623dc47d89b7008a0c4414480f90a4b08bc41e44a3957e2c5a24cc04d0506127c25184990a4a1f9c0d88b808aff0d1c28f45258a4a1f543e7874d01660b8c1138b0511be19fc2bec72f046d14962778b6889331f1c3d787490f6a12643d444a38a9a0594251852501e915363d484a5095e1f045be87be893f0134141802308a60594257849e89670354392449f81da12d425c8b8d110a0214449849781ba2c2a229c4b50f850efe43f83cb11190ce64758b3084232ce4350404d80460134108841d0fb10846026841d04210ac6447889316fa2162108c023009a0ce442e8829077e05c422984af1102243432b865f11be23dc4db868115b20ac444282110966127c426888310020a22229c59d04f609f407a826b0fea16f420586150c790efe011811d16190ce60268023023a1d42026c54d0b0e114c0b88023009a1f6424b894301aa03743ed83cb071e0ce41df4497809a1f9c229854d0faa1f3c3a684970fbe12d43f1856989ce153e2a78b230cfd153e143828507ce08dc39a8923044e089405b8868892f12bc2a64481832a175a11bc7ab07ce0cda026c4530a9a013425788ad0356089446f868115b2082e25a88ba809b05c424082b50cfa19fc47b88d9041608dc02689e1121a223a026c67d11ee1a1436e83cb071e08cc06a804d12b908de2a78171056a19f447b8237092e2784430882d112612661098498892f05c415a867d11ee08dc34286dd0cfe23642a38a75046627842fb822501b220b424b81a5093206dc108857c8a9f05c415a867d11ee0f2c1c7823301aa0ce44ae420b82e20ad433e88f7046e19fc46c802310ba20a41198225093203640d28211041615f2240c4b50902153c5ab867e8a9f20ec43687750a9d120656c87ab107621b43ba84808a9f120424c454d88a605c43bc8871107e1f9445f84990422082c330848104660ad406c867f11b215fa24cc1710f5619fc46c88fd044a089c0d281a90152179c2da858d06d22502240c287050a084419b89050afd114e24c828308a603d42a68023090210443ec44a993c226bc4ec4481890212a2229c4530952))))) (q (q (q (ReplayFast.packedGroup 6 0x8661ca82188b270e544874585872a183a2c0c395100515f61ca89268aef0e545734573872a2c4a2b6c395165d014e1ca80528ad30e5459a4337872a0cda260c395098115961ca8ac085330e5414c413f872a04fa2a7c395150d0a361ca828c82ef0e540bb454d872a29f22a5c3951289150e1ca8a62864b0e541924541872a178a29fc3950d1114f61ca86a68a730e542f4425b872a096a29ac3950c0d01ae1ca806a8a630e542f9452f872a1a82295c3950bc914a61ca89ea8a130e544df44fb872a1fc2276c395122113462ec8886868316842b684d10476144c42f8341090907c605f836503e225b2268c8e9003e12bc40f43bb8b0610f41e983ba899b14a41068556897f0ddc0c7845a866b2ad45944305860a0cd225dc583087a2a72252c43d0b9511260fa84be8687163c1a140638b2a018a09bc139026d0c5e275831687db11241f6419188920642212c4490849108e224842288431124210437d88920df2223c449088d1116224844488b7116c252418d831a12920c7c18f094905fe0bf84a483030604252443988721292202c4050949100e20184a48803100425243c7878e12921e9c3d309490f3e1e784a486ef0ddc252437586ea129222cc459094910fe21f84a4887710ec252443d887a12921b9c3730949103620684a4882b10542524413882612921b8c3710949104620884a4831306242524417882e129222bc45709490f6e1ed84a4881f103c25243d187a212920c5c18b09490e56438823d10e208ec3c9880f003e009443c42838082203209ac52f11a5047e1ca84fa81e7163c4b9804d10c61ca447b866f12620a0a003c0070a6100de2c788ff068600dc09a80f28093012408f42d188d20b42252c4cd102e228425d84a4899b08ec45044bb803e009445243f387e6172a24ec3c909390bee17d848c859f0eb416744b3852a14ac5068230895303fc07d8163137d129e2d689970372035c53844a5847a1e6a1d1c23b047a20743d0801f004a22f20a7c04513e1005600a81cd001a053a0bcc3a304610026004817881470024051432d80120cb2165c00905950b4600482d0865f002419744a380121c82250c009131d0a6e004829a80eb002403a4487886229ac227433587920eea009c2db09ce27740094205890e0812166c2cd0669127e29a8334893b25dc19a4305860a0cd2248c53d0669123e29f83348917160419a44898b0a0cd2237c4a1066911ae24e833488a7129419a4443894e0cd21fdc4870a850fce29c833487cb11ac19a4309890e12ea074c4870611004e16d80e910d60e62008c01f004a1ad2004c0090f06007c1f2875680131dec009800900220f9437d8025047a1d1a1f8c0b715a10fa62b2896487cb08ec3bd43d9877a09ec25943598b1e0d621e0c26f16c10efe3fe822687632d745e543ab8bca25141288a5a872b0944350437b89ce241c2dc4335866a206c11d88b2866b22cc00f8334869b16342d8434b81b2056407c4343848e246c2d94335916e08f4012879e863f059c1d5431b9096123a178c4ed09120842175c0dd01761adc36088f70d86248c2fa89e1046a287411480fb01f214bc0fe802100fe244403582fd0c8a23ca171c5951229039e1ca80e707810b66251859f10e50b3e2ca8247133a0414083876085230e2c1c48ac1121e152a0a0c23504620504072428380c600a414789970b5a26742e18093032a1f420b4c4dd16722cdc4a28ae702d108de2d28aba8447037415441d5804603b4012888b113206c446040a3851e028a0d6c5950df9068e2c7891481fb01140b780fc82fb02ec19389c882eb02cc57740b981721d7a0b6c0b31459059613d89e082bb267c5798b3282b7288434a4143801a1e1a079c217041e182a069c5530ab214a41a540d184ca2ec2067c52302e9032659c82b3056a056c57340c782d60ae2054c0250f45026e0ea825680e3139c2dc4063852209140fd85c280831bd440a403d87660ec4071834c806b050c119402f80860b6418d402b83520892012c28300360094015841d01da06c4017840f01ea00d44f789d6806b00d43dd402f883a09a45c9840f16e6141c4f784070346125c5c3402b80461674015802f01ea1ee401ac27d05c500be011859d00561ee42c3826917262dcc283863d07f609ec171402b84e6107c58085bc803700940ec817d003603d401a809b04fa00ac2c783f3005e05740b68171016e02a4077883110ca1db4446889f04660fc433288f7048a236447e867d044a137450c86108057228c0158896806b006c07a817d05060104257827d005e104405987c708a61eec3df858f095100be5b280dd009a225a00dc17d00820a0c00d802f07b227bc04d803d095e00d201ec3d900461ef45aa83be805f006c0be82830082009425a802f007a27bc2578063006b00d405987c70f5e1d243da87bb0f861efc27380dd0a9e250a031c7bd0166032201ec4b9095e12942c380cf0012018c4c780c7007a016401980b30cca0b4c3e384530f821efc372845d11a9018e00485a90ffe01c42e785cd00b2018c21f800f0a8201d2067c5a915360e4c06786d302ca0342067c5770ae6284a017c283096a006c0be80a5005e27bc01a80c993de022c446403581e6022c44b402f803605f40208283004a03b401780d3002a00d2017c283008212942c380a502fa00940178071018f) (ReplayFast.packedGroup 6 0x2a622acc01f02d112a61928168846f00240c1856b095205a425082368aa7099c02f86a2896722fc46388aa8953061411e8325803e207a10dc29b04a9054e192864c826f02fc57540a1806a04dc58c409f813e097412a8153014105160a2808883ab12d41d140cd819a18420b8c9f30c2105a64e887a7096612a40b888c1096a22f4423878103aa114c49c84af01ba0bf40a78b3f0c1a1914457821b0d5a197c0da856c81931a043978a19166e05a414380c8896712cc44588c1047a08ec0d887a71046226406e8b53082109b61368610896717f401184a996be2302174c34b03ea12a417484ec81ff05bc17480fe893b2b7c295449597961842039c96d00e61b62208c4110c2107fe20b86108317062c30841f583fe154c0f981f50461046625982190ab1045e2c1849480bb087c12b82590396046408b80750d1e01740f64319871e1272085c66f11ee09f411881b900d20c640fc810b0b320912308c7c5047a08ec3c287ad004a007c3e445f38c4203fa1abc287050a170c1ab83368b830a3c07a458b8b6a26842c543698b820da227dc2db0c210efe2d483bf14be030427d86570e5217ca249c79100462132003c2fd08ba16fc0d5890d1336195c16f88f711f6124c119848d036a06dc070800689f723dc361878f084e00d42e7873909f612822f2c3830bc9184605f86108023006400840b185ca02c2311ca5b090611fc27484610c45004600b800f00221c3231cc659103118162cf83c086f318e41bc426184c20de22f5c60506f1031606283788aff17ac1bc4015802a0de21e0c3c106f1127e24f837887d30fa41bc41d983b215fa1cec39d06f11a8e5958378893312641bc46a192ca0de21a7c34f06f11a7e5e283788d3b1ddc1bc400d801a0de234aca3506f11a464d183788d1f1c9c1bc405b80b60de202cc05906f107460e88378839f073c1bc451f83b2147a283c50706f1141628283788a3b076428e405f80be0de20e6c1cd06f109ce139837883af07640eb41e783ce0de20f4c1e906f10196032837880bb01741bc45178a2e0de228cc51906f107960f2837883db07b41bc427783b209da280c50106f1144628883788a1f143c1bc45158a2a0de2134c26906f109b6136837884cf099c1bc427983b209e2252c58309490e8e1d188b88c3b23dc11a416384f60cf414d4159840e0fea045c383016a022c111861d02c60564145898309d918462c783a10d821aec491872f0456184423a85b68c231aec39786b7034e06bc2c785b7122a138427986108c730d044ac41cb83960de2100c1a7035e1ec20ffc1ff040208c201ac1450069078e0f18378860718e4181468d8f4612bc3ce8417081e1e143cb87b7044e197c48183a105b61a2625c87908cf71e8425a87a289f701dc27d4319851623dc337823103f2090a0d9c28b036608c20fbc55903ee154207bc31901ee0c5233bc59f15d1098613082be8ccf100c331c4130ec5196e32d82248cc30d1c3b1465980461e721b4c5b50b1a0da2264c799004621f21cdc17501662472175c0bb07060bac1cd446388c6132232ac28f1339194e0b380b512da2ae407c449391ee23ec249852114fe08c22f1c6c71631053e17e869b029e2cfc06e81b5036e178a323c26106f117ae28085ea8c8b2864218867c8c8705ac4a0463b89b213ac2de826f84de0de2058c45d05b60b8405846398d1e171a313c0b315d5038e2ef80e30a5510ae1e3892082e710ac518416182c205cc29a4623873218461c385ab870a1712185c2150615053613d814c888b08ec44343ff883a221c11d8812813716ac10e809a852f13b414a8288828f057c14b814682a30ffc0a88444898b158414844c3898a130a218c8f7036e0a14118436382e6134a0a3c0d906c610c40a3460f92461a1c1ef83af14320a1c24d460b808a1422303c6410a5511a6234821d0af110de23d8a9f08ba10da18dcb3709ba0c6a2c5c58b0b1a14ba044c5530aa2022410c4327864e2c7a2f2c2eb0ea50de63f2823b047a1f343c3801f0bc90b3e027804b059d023e1bc808e8c0b09bc5a3459789c213cc08f444f8cbe197448188ef0fed0e5626f854a87170fdc222418d94f602b4128877282ff06340bf807485e323f415b82f084eb076413a437786ee116a062c5a904ce031455784a1054a0a9c0c1859682870e2c07083b2810f1e243c281430c7500f6043838307320c3c01e4087889e021c22540fb81f20e5407d41fd8a821daa03fc22f03fa02cc113865f136e0d2c07d862500fe0a622ffc0bb134a26044f645fd93a21e9a2c9c0ad0b250ade42582b68be70a4c17845eb8a6e156a1b4c3690b710fce21d83f2867b01dc1444329867a116a0c7c3290662146a0c0c181031e01d22f4c8f10b21179e2c78908820f009411e8796814f041c053812089131a4436843f389160fca182c489071e0c122f2c0250fd1178e17e83650d361aac59083b5076e010c1c5842f0bb3177c295439580fe05da108c3950421047e1ca811e806f0e5401b42cf872a0b3a254c39509510eae1ca83aa85230e54148431b872a0c6a175c39505d50bc61ca82f08b8f0e545304169872a05a2064c39501910da61ca83688b8b0e544724289872a0a221efc39507bd126e1ca849a8b870e5446b42c9872a0b222e0c3950fad09fe1ca827e8b770e5458a45a1872a182a058c3950161)) (q (ReplayFast.packedGroup 6 0x1842088c1110c2104a609486108227044c30843e98b7e111a0b4c5cb02d10f7e2e78168879317340b443c18ba205a21dfc43f02d10eee2488168854b0a940b442a7854e05a2151c2a302d10a861508168873311040b4429f853e05a21c8c53b02d10dce29b816886d3122c0b443338b4e05a2191c5a502d10c3e2c18168860316a40b442f3879224aa07dca5301f508060d5820085cf0a545e942d9870a0e6200ac21d00290b0e25a82d8850b12d4285425f84de0fa2125c4b509f908b60fc895a83f712d428641db8476041e08388128133092c2c7827d11ee19bc0ed82330132264203dc22511be1a0450c872f0cba193c0128213118a07843e5828700f60da42d041db85e226f42404199817e2f2c46f897105860322000c9b9000106560ca819913bd07260fd87d083832b7c59c8b3709ba15dc2b4419f943212720a8c27b118905065e58b4316c5042e42b84b510a9014e3bc84b50ee900f621d8168804f101c013841d01ea1844207816b004a1e8c25a87a114721a1436e89c70d11009600f802502d100ce41f84b51075009e20c869d00210026312860b13ed001605e80ad0b89000e05a8167024d0006083830100460ab425a80010cfa19fc34288d90dba2f2c116890d1096089415b86110746069431585db0c7e00141188003021606dc0b089c7047a18e4256879080070004083867f11b224345e5861101ea08f401182ad000500160838023055a09f407a823d000700cc31c826b0e562662000c4b5020e0c04001827d050a0a1c00088d9056e0e8c1f3852a800712d446283a2800312d41d1827b003e05a407a85a9020e084c57f86110002214c13582f30fea102c33b800900210006109810706020ae4142828707ce14ac15b88df0e5e0da432e864f0cbe240c32b8aff0c2203d400f81690af6008c01980090002000c0d48a5f0bbd000e142828707ce14ac15b865d0c9e197c481821315fe14d432489890006030401383a0800714d4324898903b6014c19181c880030a14143852b0c321a2c1098aff04f605a42d486d90d8a1bbc0118001000a06940ed81bb033607040cf825f046a05044a583a9122a05441cc800314e61754187803d0a42290417341db83ba076c2788052860320fc011823d0f190bce2d4857b04d60cca001c00307de166c1b1825a85e309f4118405980b207b20f9c9b9046207cc0b04107820e221a133c2670c210b5646f80c8820f007c08381688523163c533425395c216ca127c43d02d1092e2c7839083bf02cc05d83ff0c21071e2d687231795070e1e7843908b505fe5ad8610818b102c30840a98812184200dc1cb03020afa006c4651779001e2d78779107e11c4192881f000e05a445c8b7b003600dc07a88c7001900de13e88dd006e0f7c39a400d903e0c940b48007117202a42d7847116f6003439a85b8801b1de441f860f0c22099c00680c50e02101420a805f02fb003c0b8c1d103c5054e1228247038e04240a94057816e0a4a003c4b5064a05a40be8057000e12ec1e9843d0ec60dcc22d817f068e14ec2ad4007896a05c4237817d096a001c3b18373112a00fc45f81bf0a22077c37b89230385077e17e845d091a14842ad41c3896a103420a8495110d06fe0d585e90449001e23784b5064a05a40df863704f62a743bc88950b4a12f441f8547096e215c00384590afd06fe25a803f117e0c9440f889502d2169429b8567091612dc42b81bf034e06d41128a4b15d906fe22e84bd096a1de40df86570cba23bc2c88b590522140448a84d70b1e074407a41bf897a12d43bc8225121a06bc28084d70376074407a858f04fa091433986e7052218d20bec4b7096a02042008886810312d442b817d0f46020425a8857080a184405f817d0f460fe40df80e90776140c44a41bf8b4e0fca0c1c4050c2100fe201803e80cf06fc0e185c4807f00fc0b484b5064a105c30880670b3e103c25a8887017e0f0425588ab035617bc0b8c4b710ad045e22f84e308f9032e138817080cf12d4331406185aa171202bc4b5047d00fe01f84b50ccd00fe29b84b5081e221c01f8383082e28a4308403f896a16742528894806719ec3d28b290e6a248c116878d0e8a212c1498213006219fc15982b902721c242778033089214aa019cb290e6a248c116878d0e8a212c149864b0ca2084c018867f05721c2427780670aaa01ec0f081df034a131c4de81c8806323641784009843e0874004823d0e01002611e8953047a0ab40188009019612a42b8856b00ae173a018c23d022e002406585710ad615d40c1824b00ae00cc01884b28067032c01f8117030608f445f88c711560bd4019403f822e060c11e8575117e00fc46388ab07ee10841798347090900c603080310956121457d851e807f087c125843f087a00fc065800908ae0402125c23d010302044aa418392aa15640658009081609ac20f800f00ae060a11bc88710ae209c45541838ae218542de40578942092c1278056822f099c02f80cb001204cc12981e2801300242a9856d022e060c0c2c3a3096a12ca0c1c117030a15b40c18821103206ac19a41838ada045c0ab82130f9606ac27288ac822f06142b682370306032c2ba84b10bfa003c31084ab0a3e11ac242823d05ea221c2b5830102d2128408b88bf107e1de442b83bf1129188611e881e8bfb01845d6456d846e) (q (ReplayFast.packedGroup 6 0x66c0fc84e102a5013e03b804f10ae1044080c0ed0b1e1de441f888709a20b6c4cf89bb158a0f5c32b865f11be0364332866f12061cbc118824514b21c4c0fc8580807b02e4003824b02ca08ec127803d0202225419d824104ee28ac24b433b849e092c196c89515ee077620888868203225406e8779055a03d4486865711ee278411a807f0316040201ec24f0172001c1258165047622543bc883f077e00f4213819d0166088c4f986570cbe197436189b711de077407a814305f7215c159c4b716f6179a0f0cb7b0b6d050e06e896302860ecc1db804506221584146825108fd077618086470036095c12a821f0235059600381dd0172092c0f083e102c9078612781e083bb001c14f80f50496093c21380b903c208ec41f877902ca0374332866b0d56050c1d9838911b2077411284e70b2d092e003820784762e9a0f0c23b112907762c788fd0b6d06c61c6828c833b062c0c4c26d057d03c61b4832307760f22067c36907920f7c1dd803d081a1d8a042c0d501ba021444a404f849e0c3c0c583cf097e116c0a2837103060f7c01bc3230ec5001e003840f006d001e15980370016001c0d8819c800f0acc01b800b01720094003831b0f1a1d1433d87990972139c229879108ba0bf42e981a70822032430788df0dce1bc439a822711aa033c59c8592806f03c401b800b020e008c346823d007e0e8c47480b9009e07343338b7d0775013e01b800b020e008c346823d01e200fc1d188950ef220fc10980b909d606ac5be890d0cae197447b864f119a07740f081ff009e012c0c4827b046208cc0fc819b01c217620c4c36911d20cb41e440f1806e002c05c810700461a3411e88e903fe02fc5e5865711f603c4187824f07a607341ef852104f6199c39283bb01aa117417d40f180461a340ff823d0ef220fc05f803f07462254281885708862f2c32b838308ba245421888f7119a237c34083af01e214e41f78b5081e32f2c32b838308ba245421888f7119a02fc28188df0d02197435488ef0cbe240c31886c3075e14e4298852b0d5e180407884db09d2152c1fa812508ce0e7a078c45d070611f423d825105c203841b683b901e208d201bc00b0172092c159810700460c6c33d84e70f460f443a2878d049e00dc0cc80f50602081c0e681890676148422d81830812124c1ad8b9706aa0eea159c3470171092e1a384c9020e008c3a2878d06361e8c33d858709ce00dc0cc80f506020aca088c2670222092c03a4007800e22fa1a3c347069f08f445f4347847a001a19dc18906ed081e127830f0602073410383de865b0eec333431b8d1a1e9200ac30100290c163d88244840f081c153807485670e0c18281a7035e0acc32b88df11ee1cbc4668b39166e13742a085c50c5a02bc0708bba856706bc0d384e71096094418d87290e6a1cc447b86870d52233450c852b042e0ae4159855504f60ef2182c4e70ba50ba618082a505d109260c5829f0203098c15f409f813e040210ec267026609641a4805f065a10820a8c2491292177204cc65b013203040264001803e161c25a88e904d610142de87f50002147447b84cb0cfa05441e440b991560c1440c802507c5005610e801480c302ec38387091262239c4978173105e0e8405c81a500c10c661a481ec860b08ec45542f3884e0d3a151c18700e9044618082a70221092e18082a504950446133811104b101461ae80508543093c1ef428380be07b41a385010152003a125c1cb04ad0736127830f02d105de127830f0855057e01f84b5117e057c12588ab050a1364216415f807e12d445f8401110e060c26c83b0828b0a8c15080748023004441541378632105c182405189ee014416b833a81b717c43608923026d002e005881e810b0e3c1e3830f049e0bcc251400b88a6002c2578818808306dc0bb400b8972002a009c5270e521cc447d89310d52233c52e81451091002e074880d07aa002c41084e708e2004c0838755047a1e2c042881501ba2cfc5038041055202cc2f3807e80830f540098107047a20343c5847101d2021440a8b3f036e0374005882110121d5420882fd09ce11741b286ad008210a43768a490a72148c16b853c802b099c0e68015022a0972020c0db02be10bc2f1400b8026041c1ea841b08a60fa400583dd07960a0a005c58708a6004c08384af08360fa44aa83d5171a12e4406800b00810fa6009840f020d055618c830502aa101c1f4441b8026041c4aa878b036220542c384b9101a23a41ea88090eaa12bc229881908ba106c13d89e10cd6053c207441b87be13fc1e4441782aa0fa21dec52107910d3e29083c0864f044c1a742fb85f60ef2009c4b9101a12bc40c89550f160f5416d80bb082e12e440684af10320f54009882112aa1e2c05d832713921b0435e892311de106c26c85bd150a2f2c1f9441b91a2114a20bc4eb0356113c1144327864e09ca0acc16902b20f7a174c391079109e605982e8823b047413c4275823a09d20c8c11d0321105608e8422881704742124277823a09da08dc11d023504ce099861084e709cc308418983121842204c4150c2105ee0bd861080b7016c30841318262184202fc05f0c21061e0c38610880b1074308426b84d61842131c2630c2109c6138861080cb019430843ff883618421f9c41f0c21045608a8610825704ac308412d825a) (ReplayFast.packedGroup 6 0x10d4041844c800300040028007017200940d580110cf6084c47180c680230004002800701720044013821309d6190c1a74011835605ac11288df0d02270c008810707460b0c13a846f07460b0c0d5823d044a1974477865711f61b0c47b877911d2117425b810b01d2232c5ac8051022e1364439837300d2159c18784d7112a093457683c1036a109c2b2835280d30f240b4827b054e08cc1c580d50fd9004611e80db10ae12dc1d1821315fd00060058011000a001c05c802500d219ec3d1829d00022e62034c0b9000a00440348405121a197447781ab020e12dc2a3810b129e11ba034c011080a002c00283a3000e02e45be823d088608da01cc301022615e412c825d054a13540eb401181720014008802783aa008e46388be8023001405c81ab00160094275890d0cae197447b88ef13720dbc03d8070800b001c002800b002201fc1d1850f08de07544748053004609a407a8027020e106443983730ab612dc1be806d00de0f241e0830f0715009e0b58bcb017e195c32f88df11ee18c434082f10242049c4bc81b7020a01f42e140238d420e8a008c00b000e001405c8011004609a407a827d02d62f3c0838027047a20fc439816b04fa250c01c8a7b0cfe236411380bd015a08940d385db0c2e17dc01284bd018601a40db80e506d20f941dd83a90599030e53d867f11b2089c05682510d061aa433e866f0402090c08481050b8e26a424d40238016001c00880050172030c013810700461e8c4ed86888187002c0038011000a23a405c80c30c8a033c083823d0739047e187889481bf271c42b40cf82d602fc5e78bcb15fe09f414386570cbe197410b88f70c62240c47789b902421a4c29a813f0c520b94396839e8187002c008800511d202e411e883f0ef2183c36080c3073a041a061c23d012b17c45464011800a025413988e9002102560028095047a2e7204bc05f03d902561398507010d024e197808b843e0c9a043c8e90b7900463fa85bd0a0e0314008407f91d20252002c00b004a0014038c34f0f4901ae16d86c10dd60b642e382510bde030431140058016001c05c806b00e2041c00280870745001604984f309c20754029803300fe1ca439a873311ee1a1c49186330dba089411381af034e022c0b580c714f600141ab836700fa033a03fc4f309c2014c0198b3900fe025c5828837034e001204bcb390cfe1b642b4809714f501fe4b980f5167213cc27084d900a600cc00a826700fe047c0f6809100be1c0203fcb390a7e20dc33f86650db215a403f82b5012f2c2419b409380a600cc2e981af034e16e439487350e6623dc34389230dba089c045816b031a190a045c1d500a600cc1d180c30122024c119827d01ea005413382830e0101c60298033074601c4043c4b7021501fe15781f280e30b6c5508a5f154e01c427084f3023e0b244cd40718b722a8c397855d13cd01ae05c800b00d6139c2dc872f0dce245c39a872911ee26e4307406b8172002c00384e70ba6050c1cb807f0f1a1d1404580f5010e0054035879100e21cd434383e7033e094404881e10e1901ae1b284e70ba6069c4f1820f042e037c0e687290e6a1cc447b868712461aa456f819f044e154429a806b0c82094437f8703012e06e421b84c308ba0b5c129858d0a7d01fe00580b9000e050c0ee84e70ba6069c0d78397024603d446e872911ee0a444dc807e8247033405c800b000e139c2e98015047a20fc42b85b90e521cd447b868707ce048c048870103c3017c17641dd800e08f43bc883f06ca0c3405c84e70ba6069c2a389e3041e085c06f87290e6a23dc3438923033e089c32082510dfe0c240dc40df842e083c273834d166e162c3fc83370a7e15dc128816101be250a0e6c6eb0dce1a1c3978adf069a2cdc2bb414389ce041c2dc87310d5226a439786e7122e1cd449186870e5223dc2e9884b024726e4128819e819f2524091409584e616f406283808117174c0d781a700ff163c46e87290e6a19bc343892305020f9c11380c3012e025413f403d81620e82003c03d007e23a400380b9074608ec03f81430576022c5be80ce8117001c01e88e902860aec02a8265017209c407a82390d1a08ec3bc8895110e17940454143800e00f4474840f00fe08e4346823b007e06040a181cc80ff00f400388e903ba015414f830f080601fa0eec2390d1a08ec20781818ef22254175888680ff104c03f41438b7a1fd4265851c824b03443fa851c80ff1814110403d807a013c0034055861e0a82027c23b117d00f61258007007a013c05c823b0ef220fc0ee80b300fe03d40c0889504460bec14589f30cae23dc544865d11de197c31889b70d8602cc4b18143008a010c29a825b0c061b441bf832102121c6402a8124830302e4003803d0476013c12581dd00fe03d40598779107e0c3c1ef833306461d8c159885703c2060419483c709f6221a0f0c007007a08ec027824b03ba01fc07a858f13e6237c39783c10722078203fc9f30cae23dc3bc82ad04820c041ef830f112a0374111807f04690776003823b04960cb4003804f007a08ec18783df06660c8c2048762809f02e4003823b04f60a7c0a2824b009e059444a41bd848a091c0de822d020a181a0b2c27b044629540ee404f81ea08ec2c7883f009e02cc4f9865711be23dc337872f046209142db87130e32)))) (q (q (ReplayFast.packedGroup 6 0xf407a807902ce01fc4c983a114b2153c05886f711f617d4336870704f101fe22e86b70d821aec47d85f50db6233c03f40798d3a2e7201ec0010a4e02e422e8595035a1cec39f88e70c261a9401e40598006000400f800b04de143c0f6834910be16f2025c04b0001009e11d8856800701a4001401183a6123c1044003804e01e445f840f00b2215c0008779107e007c00582070172000c1b28001167a06ac275822511c223b432b865f0cba1b6c385873d11ee26dc477830b03ee0284241847d0afa0b7c23080110bb501e6000801f0016221c02c8857000602e40d583170dd6248c11c805080d301a40004059800201a4013808f117e103c03c80b90356000405380590736055444a40a780062df405c40958172117400085270b2a19bc47d893105c6091c4e985c9070a041417f84890865023e00180b900f206ac44380bf045619744778b31088501e60138078811b103c02740798002007c005823b117e07fc000801f001608ec33c8059000201e4034c01f00d101e644380ed09a21de441f8003000202e40d584eb00a2195c32f865d11ee24c44db890311de1aa452c847d01fe07d42a1855d0af901a611d800a80b3000400f89868097007c4aa402d8a821714316810d06a1004623680d7037203f430340078a7e1532001c001002207540168001003e1784001804704ca03d445c803f000e014c019828f009619ec05980cb02ce195c32f866f0c620b3c093404b8002007c11c85e0800700b40ea80b9117200fc0038001003e178423780db017e06ac01982290cae197c47b89b70c6208e433d834b00062a8418f804b052d011e45c82c3110d00de0ed8886800f001c0c24027800200460a480b8800f0754000801f0bc20e8c05c81ab00a600cc138846f04720b0c22e867b110e134402886570cbe197448188ef0c36296400382710b46009a003c66f11ee02e40d5800101ea16541478997048e13040f583ad15120712002c333006d00060088069011a00140008007017202cc1bd80b302ce075401980531172089c32b865f11be26dc318872f02ea048444a8103061e011c07a8301053e191c348826105d209641ef814b043e0e6403a8701050a0162023c0b302ce049c090858f014e179c084831d09c211bc29f854108ba17ec0d1860909f627e45508079008d0226094825480db14240364069800a0004136808d01720044034854709ce023c04480f5012a05ec0c380750396095409481e2812b001400a8301000209b411d809504b2044412b8113022a016c0e887010ec60cfc02c40958002001400a826d002216bc10f870100be07b40f1818f03a21982044c0b90022001c27388dd0e6a248c11281a7165a0fc439986dd0e621aa439482910cde23dc2c78001000a26e404a815702f6061c03a81ef0bb60ab4544853506d602240e48150812b02e400884e7000200140c4808f84da09ec14f8145057a03d402d88dd06861cd40818923139e04ca034c005000209b404680b90022001c0ea83a300d203d404782bf02ae05ec0c3807507220f042138532811f01a407a826d04f6051415e807700b6023c085810101520a140f64069853e09b403482bf0ad6061c088408d840e0002043c0d501de0ac203fc0f909a61422008c01100fe001400088e904de08ec1ce4011802201fe027800080230044002800100fe001c05c8087088a08ec1b487b704de23a441f87790f46060404681a7012a03c41ef839909320c643b140959542059c13d8145128e01dc06b8bcb141e27e432f85f9120617c4023408d8452197c4818094810f09bc04688e9110e12d42c380870a32141c0838414811b0234067410787ee0562046c5470f6e09bc4748107035e043c15f823b0f46060418783c907be08140a581e3011a0642087cbcb0cae197c47b8903130a0b1c062410791d208a432e88ef0c76232a067c26f03aa0e8c33d850f04be060425b83ed01d217b40f683490829031613d833d0289030e062863c80ff0004002807f009d020e22e82290cbe1974420890311de186c52c8a5b149a14ba03fc60504762e7203ec3ff0ec501ee13d8a2a805b082c45f402382f60a8a002c0050172000411d8022800b000411d802d000211bc474800501ea0a7c13280f10249001603e80b900221e8c003883f0ef20014443802d08de01ec078887280f702e41d184eb005a000413d814500ee01ea002c6270cbe1b744818631136e195c47b81ab073602cc0b380db000604844fc8a5f15420d2c52c804b000a13b431485db0366043a03ec0010b5e08ec3ca800104760044016846f01720e8c27581ab072e014432e88ef0d7e2a3203dc1ab044a23b447086570ce623dc0de823080e30a2c2a5406f851a0a22036c299046500b605c81ab00220004016806d00de075459886eb0dce248c3978b2910de1e92037c1bf117d01b60d5806d06720e8a036c1ab096a22fc27a822511be1cbc46e80f5053e098c03482bf02561c7a034c301053e098c17482bf07be052c151402d802200041568007017201b40378069035611742a3810b006619ec01681df02ce243418f896b0c4a195c022831111ee23ec292828880df02e4000801100da06ac13880690a8e12d4161810b00a2134457c888680db12dc034cb7d074501462688228804f16f406281fa802308e4000c001001500162fd86cd008e) (q (ReplayFast.packedGroup 6 0x2aa2035c2e70431016e11c805a800f013c293817306ca2c942ab84cd09e2137c10a80070ae5016e027805b001201ac3bc883f0f46215c4438167001e1bd45a78079009e0d9429381670166089c31289f70cae197c32e80d9008a24c436e86a902e623244ca84cd072901e6027800910ae1bd444a8873138e1a7402586d701ea0e94051406b8ea2016e4438239001e02c40278527001222fc42b858906ca01ac136805a80d713bc499405b907e1de40358023057e0a6c0bf805b02e1008e011807902521a8a058c8bf02da1e8a055c3fd0e3e013c198810680c709c403140a79416013a03cc26300f1028602985bd080600b204cc0d501f50256135806380c62e7203cc18702f60a6c03c40198032102a01cc21f0071003e00783a280030b44000400380060262047c4af0001023628a800081130de4000408389f20002040c00301ed01fe5cf800080fb1a7c000407b96d6000203ac469000101a62f5800080c71cac000405386820002028c0030bad013e235800080970aac000404792fa000201dc32b000100ce34a8000805b144c00040278a0a000200dc517000100661778000802f0bd40004011890a0002007c4ab000100262588000800711c4000c0010006012c01e80091052004420c84070c0a006400780168023002401d80328013006c0168069000200f410380090006000401e802704de012c02385270022014c07a4011802202cc0008a370359009e000803d0022013c45f400980d2000401e82070002006c01e8051117e004403a80f502ce02cc4948227112a195c32f815511ee19bc49889b7004e16b403186551002066c004407580d2014445f805380060b12028c001007a0044027ca250e6a248c4f982068023000401e804b002220a401984050075005e00b82c0807702e40008843142a1624273801f8e5216c2008c011080a0142009c05b03d9004602780010006007c1568011002607541d1805300d609b40bf850103a207a402d812d0435004e05c845d002626e4561803a8027000405c84e708ba162400180128023000c00f8001002207541d1805300d6127c0bf4011803e08ec00180010ef20044035c0f301e90046001854700d605ec0c38059057a01d40c7801100f901ae103800304da006c00082bf00d6053444a406b8ef2006c00080b90152161409b885680b309b40bd8187053601d40e5808903d1014602580030c0a0162025c397003f00b400dc01f003600da00fc04b0002007c005823b00d616bc000801f00160144001826d033a01ec07a829b00b601fc204815f02e2146a03fc05b03d2074420481830ec501ee3d18001003e002c028818b000602ec03580b9044e2bdc32b88df112a19bc3978655123e06ec1d1807b050a02041ba81c280f7000400f800b000609b40f2406b8002007c005823b00a207fc45f405180022ebc0288001003e002c035823b000622fc201849880d7000400f800b0476000400f800b01a222fa028c0f5017201ac05f82270bce195c27084f30cde0a44028406b8002165405c801f00160c6c05a899f0cae197c32e88f70cde299c48188ef009e00fc1d18913038e19544dc81f9033601ec03584a7035e0b941f5407b817213a426d805180021654001828f038e19540fc805080d7000414780b911a20252028c19b02a5012607080e2807b007c005401b803600f411e8325000100f611c801b8002007c00d808d0015006e005801b000202e448f8735124608ec3d189f30821006e0ea8001064a08e41d1805103aa12dc0298033021611bc3d180010006162405c839708ba01ac01e841113e602cc32b865f0cba23dc33789150c6223bc5ac807b01ea058c15f801b02ae09540f18103009101ee14789970b5a01ec123403d817211740008589000609b4323803d016603d432b865d05f20a3c47b866f11de0aa4118824716b201ee06b81b5021204ba035c0b908ba00042c4800301ba0bf459f8563036a01ac03d819d04f6278446d86690cae1b8c35283f1091a14b4262407b892e01ec111406b8006000413686470b82088a028c3a303aa00fc45f403d93e609b2016c0690059004e00989d8805b000401e8589009602e401684e70b621ca439989310dba121c44387a309ce16c439986dd15561cbc35d80ab0e621aa4373872911ee1de441f84d10c3629640fa83aa805b012c3d188870ef220fc01e80b909a200b416d806a805b00f444380b900961e8c550800100061de441f80f30b120f0c268894d0742138427986b70d82248c0a38051034e11d4537802c80d702e455080010b1201ac0d3847908ee16c451187290e6a1cbc332861f0db21cec0f581470d760c4c12885db02de14ac2a6817880d700042c480b90bfe24bc27084730cca1cec035829502f101ae05c8aa100021624170806b034e11e42d88729122a07ac2d5406b8b120c1c497861f0db21cec09a80ea807b000400f800b047600f202cc3f3018500f6000801f009620fc3bc88870f4600f423783a3151a000405c82eb01760d9416d800313922ab435b86c10d7a1aec02288f71262051c34c86a90db6046418a8549060500f6443804b0f4622fc3bc883f000202e402c83a30a4e00f416d836506aa02ec11383d7124601aa01ec8bf00b20e8c02587a3007a221a03cc0750396095201ec0010a4e02e43bc883f000602ec04181af034e) (ReplayFast.packedGroup 6 0x1c1338011000a006c03281ec805b002c047883f0ef200c4594867f0e6a0f9c56f8a191246016c29540178016023c41f877912e6013432d827d0e5200b447b8231005e00dc0284005800e0c3c00287630732013a001c003002d013e0ac804e8003000413a405d8332005a02dc2b7002d00c6018801680b3050400b405795fe005a023c15b002d0036006834480270f4c00940459796005a00fc01f01a6013a021c84b002d010652f8016807f281400b403d802e14a4027403b870e005a01cc1b7009d00de0da804e8067003417b402f815e005a016c0c1002d00a61cf8016804f03a4027402585fa013a011c01f01c9008605f80168033099c02f817c802f00dc006c0210002004c047881f107e1de445f800d014a033400c800e801b0004027808f103e22fc007883f0ef2003400b821309de191401180910822032400c894111be02f414985ba8047013c0008013007a0034047881f117e003c00b800901d205dc4de80f5060213bc109854708020f6c0118411007607644a0811d099e055c04f40238026000401e800d07b6023c208840d008e04743b1870116e2026c153811a802f0004009804f011e207c45f800f107e1de401e800d07b6005c1c9841100f60324074885711be1bc40118177044a065444a401780260034200808f01060f6c00b800f0e02064c20880238002023c40f88bf107e1de4064801911be02f4056805104490086207800d8002023c40f800d02d6003c01082130012031c34286dd01bd0036047800d0cf10086000808f001a22fc40f8405107e1de4011802101e9008e04782c48043013c0b5827d147217dc33f81b511b208941138029015a0142006c0130002003c40f8779107e003405280cd00330b54113400d8002013c40f883f0ef2003c2d78397001203a442b8365001a008400c8022804313bc10989e2801b013c17e864506ca10a430680250e521cd439786c311f61a1c491869707ce089c1128b210a6a2efc010800d0bb500961b284dd166e15dc29785690d161a0434b8080804700040278013001203a401e8397112a2d3c1e6830f008e0e9c05483ff01ce0b2c0418763039e00cc09881e680330004009803d072e22545a783cd0031005e00b8abd00fd007e012800a80270004047823e80170004005401184ce005401380970125001e01e8001847608e402787a30012215c00f88870026003c0008007107e1de407487370a8a28a416e818114be1994377861f070a031418785290622004200fc7a30026001c000804f0012215c0748177112a0bf404289f30552195c13d86c3169a0bcc1db4013809e003c2a387a30002001c0048857107e1de407482ad004603d4009888709a2267c0ae86570cbe225447b89b7049e0c3c544802d00aa0f042b7832307f60f140f780988027013c00081ff117e001c01180f50012215c00787a3107e1de407482ad02ee021444a8b3f036e00e42778013044e1c94312865f027200ba009c04f05fa163c009801e807305940ce402f936e03ea009c04f11ee1b0c30e8a89076a0edc0da838906fe080c36a400784721e8c004885700020ab400388bf007e02240ff81df014222e413280f5009e0a3c2ca8527107e1de411382230e4a195c32f88df01b2035c33789310d36118c12383ad0b92042421981fd0d9e0d7c01785de800f1e8c0048857107e000400780070822134401c804101ea004c0c18082800f013c29389f3000e21ec32b4041920e2a5201cca37014d001e027858913e6195c46f88f712621cbc52e8035000d00b602782ad04f60514062823100ee0104400402380020922008c24f00aa02cc2b78a08800f2ce426e8b3703f9000611c800f0012215c2a38007055a1e8c000808900c6077c0b3801101ea013c3d1883f0ef2089c31289f70cae035c022804311ee01bc14485df045e06940d0401180a6099414f80d1015600b2000c00f0012215c3d1836500e6013c00788bf0012215c3d1883f0ef2001c0008023029e2254187801101ea0d644828058804722fc3d1883f0ef21ccc32f8b3709ba089c59680570421004602782630602090445f87a3140213bc004885706ca20fc3bc82ad0dba053c5a7807500721c0400e83350b72278c22589c700f20694394820d027623dc0364001809e002442b87a3001e20fc3bc800701d209b400080f50046053c08f8010804722fc2c787a3107e1de433586750e66197c5448b3709ba2ce41138b2d044a14f4101862f032e28ca008c8bf0b1e1e8c1b2883f0ef21b74008865711be23dc337872f1512237459b84dd167213640f281bb08aa09140b780708023013c45f87a314021de441f814f169e225436e89b70b1e089c5968225016e021c02880fd036a11940cb82350cca19c447e8613048a2ce40d84001809e09b43d18007001203a414f83010002008c04181150e3e02a41fc821d07da02740c0400184da1a440f6805d00be0004165801080330c3c38e83a707ee006202cc04f0b1e20fc3bc8225165a06a414985b50e521ccc47b86dd00f201ba003cba5009e002442b805b001e1e8c051839709a201640f88527107e1de45ce84bd00c228dc0034059809e002442b83650a4e1de41cb82ad00b2059c329896d11ea17cc36b804511ee0364035405980122e74025834500d1004e02c826d057e004c14d40a3847224f402d407986ce))) (q (ReplayFast.packedGroup 3 0xa006c00b001e023c002821300ae000c1d4800d012a03d2006c00b001e023c002883f0ef209f4462867d0cfe1a1447b866f11b21b741788233008600ac01b80390bb6185c0b08023006a04f4228824704860d842cc8066800b002c001800f011e001402c800910ad00160468273173a012c004800d03d9000e005808f107e1de445f8005001e017400180f50022084c27780310cfe1c2446282b9050e007a008c007002a099c0c184090ec6022c00c8700800b003c005808f117e004401685470ef20174004801710ae03d41b28005008222540128429007a011a008c00b011e20fc3bc86f70dde1a1c47e81c0800b) (q (ReplayFast.packedGroup 2 0x14209808f107e1de40ff807d0042011407a86570cbe199c13e88f70cde240c25e82f1006e00e402582d3001200a4019855f0076007418240058016003c0478005107e1de40068895002203d413e88c50cfa19fc34288f711b21b741788233005600dc01c836300910046005808f001e00141098057012a) (ReplayFast.packedGroup 1 0x23c00180050142002c003800103fd001e0038003000a014c047809500420024013800d112a004c12783d900a900360478003007e0252005c00b0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2485735 : (runProg 6 (evenMask 217) (s2485735,get4 s2485735 0) p2485735).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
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
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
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
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h27 h30 h44 h58 h59 h60 h64 h84 h92 h110 h116 h122 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u92 (R u84 Z1005 84) 92) 116)
  have u82 := (R u116 (R u92 (R u84 Z1011 84) 92) 116)
  have u88 := (R u116 (R u92 (R u84 Z1014 84) 92) 116)
  have u68 := (R u116 (R u92 (R u84 Z1016 84) 92) 116)
  have u90 := (R u26 Z1288 26)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have good : Claims4 f s2485735 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4061,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u7 Z1149 7),(R u110 Z2356 110),Z3372⟩,⟨⟨(R u7 Z340 7),Z4134,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1556,(R Z2566 u58 58),Z3616⟩,⟨(R Z594 u68 68),Z1788,Z2783,Z3823⟩,⟨Z794,Z2064,(R u121 Z3036 121),Z3937⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4077,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1282 u90 90) u91 91),(R u110 Z2376 110),Z3434⟩,⟨⟨(R u65 Z427 65),(R Z4150 u60 60),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1588,(R u116 (R u84 Z2680 84) 116),Z3665⟩,⟨(R (R Z675 u30 30) u46 46),(R u37 Z1875 37),Z2806,Z3861⟩,⟨(R Z833 u25 25),(R (R (R Z2143 u44 44) u46 46) u58 58),(R u121 Z3137 121),Z3956⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4098 u60 60),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1447,Z2420,Z3501⟩,⟨⟨(R u26 Z460 26),(R Z4166 u60 60),(R u26 Z460 26),(R u26 Z460 26)⟩,Z1659,(R u37 Z2710 37),Z3715⟩,⟨(R u7 Z722 7),(R u110 (R u101 Z1936 101) 110),Z2847,Z3885⟩,⟨Z1030,Z2220,(R (R Z3232 u59 59) u64 64),Z3975⟩⟩,⟨⟨⟨Z291,Z4116,Z291,Z291⟩,Z1528,(R u57 Z2497 57),Z3570⟩,⟨(R u27 Z509 27),Z1729,Z2758,Z3764⟩,⟨Z768,Z2025,(R u57 Z2926 57),Z3919⟩,⟨(R Z1102 u30 30),Z2265,Z3323,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4065,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1177 u83 83) u88 88),(R u110 Z2362 110),Z3385⟩,⟨⟨(R u7 Z344 7),Z4138,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u27 Z1560 27),Z2607,Z3620⟩,⟨Z609,Z1814,Z2790,Z3827⟩,⟨Z799,(R u57 Z2076 57),(R u57 Z3106 57),Z3944⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4085,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z2383,Z3443⟩,⟨⟨(R u26 Z443 26),Z4154,(R u26 Z443 26),(R u26 Z443 26)⟩,(R Z1600 u91 91),(R u116 Z2684 116),Z3672⟩,⟨Z680,(R u101 Z1891 101),Z2813,Z3873⟩,⟨(R u26 Z881 26),Z2170,(R u121 Z3144 121),Z3961⟩⟩,⟨⟨⟨Z247,Z4102,Z247,Z247⟩,(R (R Z1472 u25 25) u30 30),Z2435,Z3519⟩,⟨Z473,(R u37 (R u1 Z1678 1) 37),Z2722,Z3722⟩,⟨(R u71 Z739 71),(R u110 (R u101 Z1940 101) 110),Z2862,Z3897⟩,⟨(R Z1049 u5 5),Z2251,(R Z3237 u59 59),Z3979⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4121,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1535,(R u121 Z2523 121),Z3577⟩,⟨(R Z540 u91 91),Z1737,Z2765,Z3780⟩,⟨Z772,Z2030,(R u121 Z2937 121),Z3923⟩,⟨(R Z1126 u88 88),Z2269,Z3328,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4069,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1196,(R u110 Z2368 110),Z3397⟩,⟨⟨Z387,Z4142,Z387,Z387⟩,Z1568,(R (R Z2618 u52 52) u59 59),Z3647⟩,⟨Z628,Z1822,Z2795,Z3831⟩,⟨Z806,(R u121 Z2096 121),(R u57 Z3116 57),Z3948⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4089,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),Z2392,Z3456⟩,⟨⟨Z451,Z4158,Z451,Z451⟩,(R (R Z1627 u28 28) u30 30),(R u116 (R u84 Z2689 84) 116),Z3701⟩,⟨(R u110 Z698 110),(R u101 Z1901 101),Z2830,Z3877⟩,⟨(R Z887 u20 20),(R (R Z2191 u44 44) u59 59),(R (R (R Z3179 u46 46) u58 58) u64 64),Z3967⟩⟩,⟨⟨⟨Z267,Z4107,Z267,Z267⟩,Z1487,(R (R Z2459 u46 46) u64 64),Z3534⟩,⟨Z484,(R u101 (R u65 Z1704 65) 101),(R u101 Z2738 101),Z3754⟩,⟨(R u71 Z746 71),(R u37 (R u7 Z1974 7) 37),(R (R Z2880 u52 52) u64 64),Z3907⟩,⟨Z1058,Z2255,(R Z3261 u128 128),Z4004⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4126 u60 60),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1542,Z2541,Z3591⟩,⟨Z548,Z1756,Z2769,Z3787⟩,⟨Z777,Z2048,(R u121 Z2941 121),Z3928⟩,⟨(R u7 Z1132 7),(R u37 Z2291 37),Z3337,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4073,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1203 u20 20),(R u110 Z2372 110),Z3425⟩,⟨⟨(R u1 Z398 1),Z4146,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1577,(R u116 Z2675 116),Z3656⟩,⟨Z644,(R (R Z1843 u44 44) u52 52),Z2799,Z3837⟩,⟨(R u1 Z821 1),(R (R (R Z2138 u44 44) u46 46) u58 58),(R u57 Z3124 57),Z3952⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4094,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u92 (R u84 Z1437 84) 92),Z2409,Z3471⟩,⟨⟨Z455,(R Z4162 u60 60),Z455,Z455⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u116 (R u84 Z2693 84) 116),Z3708⟩,⟨(R u7 Z713 7),(R u37 Z1915 37),Z2837,Z3881⟩,⟨(R Z940 u20 20),(R Z2196 u59 59),(R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64),Z3971⟩⟩,⟨⟨⟨Z285,Z4112,Z285,Z285⟩,Z1496,(R u110 Z2463 110),Z3564⟩,⟨(R u27 Z499 27),Z1725,Z2753,Z3759⟩,⟨Z759,(R u101 (R u71 Z2000 71) 101),(R (R Z2885 u52 52) u64 64),Z3912⟩,⟨Z1076,Z2261,Z3318,Z4008⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4130,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1552 u90 90),Z2560,Z3610⟩,⟨(R (R Z569 u28 28) u44 44),Z1761,Z2773,Z3801⟩,⟨Z785,Z2056,(R (R u121 Z2945 121) u122 122),(R Z3933 u60 60)⟩,⟨(R u7 Z1141 7),(R u110 (R u101 Z2307 101) 110),Z3351,Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4062 u60 60),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u71 Z1169 71),(R u110 Z2358 110),Z3373⟩,⟨⟨(R u7 Z341 7),Z4135,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1557,(R (R Z2567 u52 52) u58 58),Z3617⟩,⟨Z599,Z1791,Z2784,Z3824⟩,⟨Z795,(R u57 Z2067 57),(R u121 Z3037 121),Z3938⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4078,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R (R u26 (R Z1309 u25 25) 26) u28 28) u30 30),(R u110 Z2377 110),Z3436⟩,⟨⟨Z436,Z4151,Z436,Z436⟩,Z1589,(R u116 Z2681 116),Z3666⟩,⟨(R (R Z676 u30 30) u46 46),(R u37 Z1876 37),Z2807,Z3866⟩,⟨(R (R Z859 u82 82) u83 83),(R u110 Z2148 110),(R u121 Z3138 121),(R Z3957 u60 60)⟩⟩,⟨⟨⟨Z156,Z4099,Z156,Z156⟩,(R (R Z1468 u25 25) u30 30),Z2427,Z3503⟩,⟨⟨Z462,Z4167,Z462,Z462⟩,(R u37 (R u1 Z1666 1) 37),(R u37 Z2712 37),Z3716⟩,⟨(R u7 Z723 7),(R u101 Z1937 101),Z2855,Z3886⟩,⟨Z1032,Z2221,(R (R Z3233 u59 59) u64 64),Z3976⟩⟩,⟨⟨⟨Z292,Z4117,Z292,Z292⟩,Z1529,(R u57 Z2499 57),Z3572⟩,⟨(R u27 Z512 27),Z1731,Z2760,Z3775⟩,⟨Z769,Z2026,(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59),Z3920⟩,⟨(R (R Z1123 u82 82) u88 88),Z2266,Z3324,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4066,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1184,(R u110 Z2365 110),Z3386⟩,⟨⟨Z360,Z4139,Z360,Z360⟩,(R u27 Z1564 27),Z2613,Z3635⟩,⟨(R Z621 u5 5),Z1817,Z2791,Z3828⟩,⟨Z800,(R u57 Z2080 57),(R u57 Z3110 57),Z3945⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4086,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R (R u26 (R Z1313 u25 25) 26) u30 30) u58 58),Z2385,Z3445⟩,⟨⟨Z444,(R Z4155 u60 60),Z444,Z444⟩,(R Z1604 u91 91),(R u116 (R u84 Z2686 84) 116),Z3675⟩,⟨(R u110 Z682 110),(R u101 Z1896 101),Z2815,Z3874⟩,⟨(R u26 Z882 26),Z2183,(R u121 Z3149 121),Z3964⟩⟩,⟨⟨⟨Z261,Z4104,Z261,Z261⟩,Z1474,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3521⟩,⟨Z477,(R u101 (R u65 Z1692 65) 101),(R u101 Z2729 101),Z3724⟩,⟨(R u71 Z740 71),(R u37 (R u7 Z1962 7) 37),Z2863,Z3898⟩,⟨Z1051,Z2252,(R Z3258 u128 128),Z4001⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4123,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1536,(R u121 Z2525 121),Z3578⟩,⟨(R Z545 u91 91),Z1752,Z2766,Z3783⟩,⟨Z774,Z2031,(R u121 Z2938 121),Z3924⟩,⟨(R Z1127 u82 82),Z2270,Z3331,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4070,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1197,(R u110 Z2369 110),Z3401⟩,⟨⟨(R u1 Z389 1),Z4143,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1569,(R (R Z2619 u52 52) u59 59),Z3651⟩,⟨Z631,Z1831,Z2796,Z3832⟩,⟨Z811,(R u121 Z2100 121),(R u57 Z3117 57),Z3949⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z4090,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),Z2404,Z3458⟩,⟨⟨(R u26 Z452 26),(R Z4159 u60 60),(R u26 Z452 26),(R u26 Z452 26)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u116 Z2690 116),Z3703⟩,⟨Z699,(R u101 (R Z1904 u69 69) 101),Z2832,Z3878⟩,⟨(R u27 Z928 27),(R (R Z2193 u44 44) u59 59),(R (R (R Z3180 u30 30) u58 58) u64 64),Z3968⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4109,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1490,(R (R Z2460 u44 44) u64 64),Z3545⟩,⟨(R Z487 u90 90),Z1712,(R u101 Z2742 101),Z3756⟩,⟨(R u71 Z748 71),(R u101 (R u71 Z1988 71) 101),(R (R Z2881 u52 52) u64 64),Z3908⟩,⟨Z1064,Z2256,(R Z3262 u128 128),Z4005⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z4127 u60 60),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1546,Z2547,Z3593⟩,⟨Z551,Z1757,Z2770,Z3789⟩,⟨Z778,Z2051,(R u121 Z2942 121),Z3930⟩,⟨(R u7 Z1135 7),(R u37 Z2294 37),Z3338,Z4054⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4074,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1205 u20 20),(R u110 Z2373 110),Z3427⟩,⟨⟨(R Z410 u25 25),Z4147,(R Z410 u25 25),(R Z410 u25 25)⟩,Z1581,(R u116 Z2676 116),Z3658⟩,⟨(R Z647 u69 69),(R (R Z1844 u44 44) u52 52),Z2800,Z3840⟩,⟨(R u1 Z823 1),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3129,Z3953⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4095,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u92 (R u84 Z1438 84) 92),Z2411,Z3477⟩,⟨⟨(R u26 Z456 26),Z4163,(R u26 Z456 26),(R u26 Z456 26)⟩,(R u92 Z1633 92),(R u116 Z2694 116),Z3710⟩,⟨(R u7 Z714 7),(R Z1931 u46 46),Z2841,Z3882⟩,⟨Z1023,Z2217,(R u110 Z3204 110),Z3972⟩⟩,⟨⟨⟨Z287,Z4113,Z287,Z287⟩,Z1497,(R Z2486 u128 128),Z3566⟩,⟨Z500,Z1726,Z2754,Z3760⟩,⟨Z761,Z2011,(R (R Z2909 u88 88) u128 128),Z3913⟩,⟨(R Z1097 u30 30),Z2262,Z3319,Z4009⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4131,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1553,(R (R Z2562 u52 52) u58 58),Z3613⟩,⟨(R (R Z570 u28 28) u44 44),Z1765,Z2776,Z3805⟩,⟨Z787,Z2057,(R u121 Z3026 121),(R Z3934 u60 60)⟩,⟨(R u7 Z1145 7),(R u110 (R u101 Z2310 101) 110),Z3352,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4063,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1171 71),(R u110 Z2359 110),Z3382⟩,⟨⟨(R u7 Z342 7),Z4136,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u27 Z1558 27),(R (R Z2592 u82 82) u122 122),Z3618⟩,⟨Z602,Z1799,Z2786,Z3825⟩,⟨Z796,(R u57 Z2070 57),(R u121 Z3039 121),Z3939⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4080,(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R u110 Z2379 110),Z3437⟩,⟨⟨Z440,Z4152,Z440,Z440⟩,Z1594,(R u116 (R u84 Z2682 84) 116),Z3668⟩,⟨(R (R Z677 u30 30) u46 46),(R u37 (R Z1888 u5 5) 37),Z2808,Z3868⟩,⟨(R u26 Z869 26),(R u110 Z2154 110),(R u121 Z3142 121),Z3958⟩⟩,⟨⟨⟨Z159,Z4100,Z159,Z159⟩,(R (R Z1469 u25 25) u30 30),Z2430,Z3505⟩,⟨Z467,(R u37 (R u1 Z1672 1) 37),(R u37 Z2714 37),Z3718⟩,⟨(R u7 Z725 7),(R u101 Z1938 101),Z2857,Z3895⟩,⟨(R Z1044 u5 5),Z2222,(R (R Z3234 u59 59) u64 64),(R Z3977 u60 60)⟩⟩,⟨⟨⟨Z293,Z4118,Z293,Z293⟩,Z1530,(R u57 Z2503 57),Z3574⟩,⟨Z515,Z1732,Z2762,Z3776⟩,⟨Z770,Z2028,(R u121 Z2935 121),Z3921⟩,⟨(R (R Z1124 u82 82) u88 88),Z2267,Z3325,(R Z4014 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4067,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1186,(R u110 Z2366 110),Z3388⟩,⟨⟨(R u71 Z362 71),Z4140,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u27 Z1565 27),(R (R Z2615 u52 52) u59 59),Z3644⟩,⟨(R Z623 u5 5),Z1818,Z2793,Z3829⟩,⟨Z802,Z2086,(R u57 Z3111 57),Z3946⟩⟩,⟨⟨⟨Z61,Z4087,Z61,Z61⟩,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z2388,Z3446⟩,⟨⟨(R u26 Z446 26),Z4156,(R u26 Z446 26),(R u26 Z446 26)⟩,Z1606,(R u116 Z2687 116),Z3689⟩,⟨(R u110 Z687 110),(R u101 Z1898 101),Z2817,Z3875⟩,⟨Z883,Z2185,(R u121 Z3150 121),Z3965⟩⟩,⟨⟨⟨Z263,Z4105,Z263,Z263⟩,Z1475,(R (R Z2457 u44 44) u46 46),Z3524⟩,⟨Z479,(R u101 (R u65 Z1698 65) 101),(R u101 Z2732 101),Z3752⟩,⟨(R u71 Z742 71),(R u37 (R u7 Z1971 7) 37),Z2869,Z3901⟩,⟨Z1054,Z2253,(R Z3259 u128 128),Z4002⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4124,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1540,(R u121 Z2532 121),Z3579⟩,⟨Z546,Z1753,Z2767,Z3784⟩,⟨Z775,Z2033,(R u121 Z2939 121),Z3925⟩,⟨(R (R Z1128 u82 82) u88 88),Z2275,Z3333,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4071,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1198,(R u110 Z2370 110),Z3412⟩,⟨⟨(R u1 Z392 1),(R Z4144 u60 60),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u27 Z1571 27),(R Z2646 u83 83),Z3653⟩,⟨Z635,(R (R Z1839 u44 44) u52 52),Z2797,Z3833⟩,⟨(R u1 Z814 1),(R u121 Z2106 121),(R u57 Z3118 57),Z3950⟩⟩,⟨⟨⟨Z88,Z4091,Z88,Z88⟩,(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59),Z2406,Z3467⟩,⟨⟨Z453,Z4160,Z453,Z453⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u116 (R u84 Z2691 84) 116),Z3706⟩,⟨(R u7 Z707 7),(R u37 Z1906 37),Z2833,Z3879⟩,⟨(R u27 Z932 27),(R (R Z2194 u44 44) u59 59),(R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64),Z3969⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4110,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1494,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3547⟩,⟨Z493,Z1723,(R u101 Z2745 101),Z3757⟩,⟨(R u71 Z749 71),(R u101 (R u71 Z1997 71) 101),(R Z2883 u64 64),Z3909⟩,⟨Z1067,Z2257,Z3263,Z4006⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4128,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1547 u90 90),Z2548,Z3595⟩,⟨Z557,Z1758,Z2771,Z3791⟩,⟨Z780,Z2054,(R u121 Z2943 121),Z3931⟩,⟨(R u7 Z1137 7),(R u37 Z2296 37),Z3339,Z4055⟩⟩⟩,⟨⟨⟨⟨Z35,Z4075,Z35,Z35⟩,(R u121 Z1279 121),(R u110 Z2374 110),Z3432⟩,⟨⟨(R u65 Z415 65),Z4148,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1582,(R u116 (R u84 Z2677 84) 116),Z3661⟩,⟨Z652,(R u116 Z1850 116),Z2802,Z3841⟩,⟨(R u1 Z827 1),(R (R Z2141 u44 44) u58 58),(R u121 Z3132 121),Z3954⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4096,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u92 (R u84 Z1440 84) 92),Z2414,Z3488⟩,⟨⟨(R u26 Z457 26),Z4164,(R u26 Z457 26),(R u26 Z457 26)⟩,(R u92 Z1638 92),Z2700,Z3712⟩,⟨(R u7 Z716 7),(R u110 (R u101 Z1933 101) 110),Z2843,Z3883⟩,⟨Z1025,Z2218,(R (R Z3206 u122 122) u128 128),Z3973⟩⟩,⟨⟨⟨Z289,Z4114,Z289,Z289⟩,Z1498,(R u57 Z2490 57),Z3568⟩,⟨(R u27 Z503 27),Z1727,Z2755,Z3762⟩,⟨Z764,Z2022,(R u57 Z2923 57),Z3914⟩,⟨(R Z1098 u30 30),Z2263,Z3321,Z4010⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4132,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u27 Z1554 27),(R (R Z2563 u52 52) u58 58),Z3614⟩,⟨(R (R Z571 u28 28) u44 44),Z1773,Z2780,Z3816⟩,⟨Z788,Z2058,(R u121 Z3027 121),Z3935⟩,⟨(R u7 Z1146 7),(R u110 (R u101 Z2311 101) 110),Z3353,Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4064,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1175 71),(R u110 Z2361 110),Z3384⟩,⟨⟨(R u7 Z343 7),(R Z4137 u60 60),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u27 Z1559 27),Z2594,Z3619⟩,⟨Z605,Z1813,Z2788,Z3826⟩,⟨Z798,(R u57 Z2074 57),(R u116 (R u92 Z3087 92) 116),Z3941⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4083,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z2382,Z3439⟩,⟨⟨Z441,Z4153,Z441,Z441⟩,Z1595,(R u116 (R u84 Z2683 84) 116),Z3670⟩,⟨(R (R Z678 u30 30) u46 46),(R u101 Z1889 101),Z2811,Z3870⟩,⟨(R u26 Z873 26),(R Z2167 u122 122),(R u121 Z3143 121),Z3959⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4101,(R Z164 u20 20),(R Z164 u20 20)⟩,(R (R Z1470 u25 25) u30 30),Z2432,Z3506⟩,⟨Z470,(R u37 (R u1 Z1677 1) 37),(R u37 Z2716 37),Z3719⟩,⟨Z728,(R u110 (R u101 Z1939 101) 110),Z2859,Z3896⟩,⟨(R Z1046 u5 5),Z2250,(R (R Z3236 u59 59) u64 64),Z3978⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4119,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1534,(R u121 Z2519 121),Z3575⟩,⟨Z523,Z1735,Z2764,Z3778⟩,⟨Z771,Z2029,(R u121 Z2936 121),Z3922⟩,⟨(R (R Z1125 u82 82) u88 88),Z2268,Z3327,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4068,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1191,(R u110 Z2367 110),Z3390⟩,⟨⟨(R (R Z386 u68 68) u88 88),Z4141,(R (R Z386 u68 68) u88 88),(R (R Z386 u68 68) u88 88)⟩,(R u27 Z1566 27),(R (R Z2616 u52 52) u59 59),Z3645⟩,⟨(R Z625 u5 5),Z1819,Z2794,Z3830⟩,⟨Z804,(R u121 Z2093 121),(R u57 Z3112 57),Z3947⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4088,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u27 Z1358 27),Z2389,Z3449⟩,⟨⟨(R u26 Z450 26),Z4157,(R u26 Z450 26),(R u26 Z450 26)⟩,Z1614,(R u116 (R u84 Z2688 84) 116),Z3696⟩,⟨(R u110 Z694 110),(R u101 Z1899 101),Z2829,Z3876⟩,⟨(R u26 Z884 26),Z2188,Z3158,Z3966⟩⟩,⟨⟨⟨Z264,Z4106,Z264,Z264⟩,Z1485,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3531⟩,⟨Z481,(R u101 (R u65 Z1703 65) 101),(R u101 Z2736 101),Z3753⟩,⟨(R u71 Z745 71),(R u37 (R u7 Z1973 7) 37),Z2875,Z3902⟩,⟨Z1056,Z2254,(R Z3260 u128 128),Z4003⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4125,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1541,Z2537,Z3589⟩,⟨Z547,Z1755,Z2768,Z3786⟩,⟨Z776,Z2034,(R u121 Z2940 121),Z3926⟩,⟨Z1129,(R u37 Z2290 37),Z3335,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4072,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1202,(R u110 Z2371 110),Z3424⟩,⟨⟨(R u1 Z396 1),Z4145,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u27 Z1572 27),(R u116 Z2674 116),Z3654⟩,⟨Z637,(R (R Z1842 u44 44) u52 52),Z2798,Z3835⟩,⟨(R u1 Z817 1),Z2117,(R u57 Z3123 57),Z3951⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4092,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2408,Z3469⟩,⟨⟨(R u26 Z454 26),Z4161,(R u26 Z454 26),(R u26 Z454 26)⟩,(R (R Z1631 u28 28) u64 64),(R u116 (R u84 Z2692 84) 116),Z3707⟩,⟨(R u7 Z710 7),(R u37 Z1908 37),Z2834,Z3880⟩,⟨(R u27 Z935 27),(R (R Z2195 u44 44) u59 59),(R (R (R Z3183 u30 30) u46 46) u58 58),Z3970⟩⟩,⟨⟨⟨Z284,(R Z4111 u60 60),Z284,Z284⟩,Z1495,(R u110 Z2462 110),Z3563⟩,⟨(R u27 Z496 27),Z1724,Z2748,Z3758⟩,⟨Z758,(R u101 (R u71 Z1999 71) 101),(R (R Z2884 u52 52) u64 64),Z3910⟩,⟨(R Z1072 u69 69),Z2258,Z3317,Z4007⟩⟩,⟨⟨⟨Z334,Z4129,Z334,Z334⟩,(R Z1551 u90 90),Z2551,Z3596⟩,⟨(R Z568 u44 44),Z1760,Z2772,Z3792⟩,⟨Z782,Z2055,(R u121 Z2944 121),Z3932⟩,⟨(R u7 Z1139 7),(R u110 (R u101 Z2304 101) 110),Z3341,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4076 u60 60),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u121 Z1280 121),(R u110 Z2375 110),Z3433⟩,⟨⟨(R u65 Z424 65),Z4149,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1583,(R u116 Z2678 116),Z3663⟩,⟨(R Z673 u30 30),(R u116 Z1861 116),Z2803,Z3854⟩,⟨(R u1 Z830 1),(R (R Z2142 u46 46) u58 58),(R u121 Z3136 121),Z3955⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4097 u60 60),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u92 (R (R Z1443 u90 90) u91 91) 92),Z2418,Z3500⟩,⟨⟨(R u26 Z459 26),(R Z4165 u60 60),(R u26 Z459 26),(R u26 Z459 26)⟩,(R (R Z1656 u88 88) u128 128),(R u37 Z2703 37),Z3713⟩,⟨(R u7 Z719 7),(R u101 Z1934 101),Z2845,Z3884⟩,⟨Z1028,Z2219,Z3211,Z3974⟩⟩,⟨⟨⟨Z290,Z4115,Z290,Z290⟩,Z1499,(R u57 Z2493 57),Z3569⟩,⟨(R u27 Z505 27),Z1728,Z2757,Z3763⟩,⟨Z765,Z2023,(R u57 Z2924 57),Z3916⟩,⟨(R Z1100 u30 30),Z2264,Z3322,Z4011⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4133,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1555,(R (R Z2565 u52 52) u58 58),Z3615⟩,⟨(R (R Z572 u28 28) u44 44),Z1787,Z2781,Z3820⟩,⟨Z791,Z2059,(R u121 Z3028 121),Z3936⟩,⟨(R u7 Z1148 7),(R u101 Z2317 101),Z3359,Z4060⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2485735 ok2485735)
