import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s1862849 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3260747) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 123705863954585) (lf 17047486590) (lf 123705863954585) (lf 123705863954585)) (lf 35738356244527) (lf 1013430876934635680)) (node (node (lf 385055) (lf 3506553) (lf 385055) (lf 385055)) (lf 30239724199971) (lf 5704884293) (lf 1639370194860736556)) (node (node (lf 99516339658901) (lf 94568469331996) (lf 99516339658901) (lf 99516339658901)) (lf 11879686315) (lf 14027432081) (lf 70927023595583)) (node (node (lf 10404369013426501148690) (lf 117659958689846) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12550856883) (lf 1117015867454570708) (lf 3522845))) (node (node (node (lf 4630814725) (lf 3424599) (lf 4630814725) (lf 4630814725)) (lf 2617548835) (lf 106115691405495) (lf 1603338648525766692)) (node (node (lf 5435957257) (lf 10469212167) (lf 5435957257) (lf 5435957257)) (lf 1384489) (lf 1477237857751449608) (lf 140203773485287)) (node (node (lf 30238650343447) (lf 98967321215016) (lf 30238650343447) (lf 30238650343447)) (lf 11879702695) (lf 1744981) (lf 211114890608704)) (node (node (lf 18143888187405) (lf 12885450816) (lf 18143888187405) (lf 18143888187405)) (lf 99517749035156) (lf 1810525) (lf 3522857))) (node (node (node (lf 581639) (lf 3375461) (lf 581639) (lf 581639)) (lf 29139809902627) (lf 9371810785588751483038) (lf 1071984270166769830)) (node (node (lf 1812127763) (lf 1105999) (lf 1812127763) (lf 1812127763)) (lf 128104447385737) (lf 1053962173398220994) (lf 1007715)) (node (node (lf 118209782210711) (lf 102266124582956) (lf 118209782210711) (lf 118209782210711)) (lf 35737416605713) (lf 972894631594852500) (lf 3482023)) (node (node (lf 2214846487) (lf 14362894422) (lf 2214846487) (lf 2214846487)) (lf 104465886920854) (lf 14832803997) (lf 3522869))) (node (node (node (lf 92919001325701) (lf 3260783) (lf 92919001325701) (lf 92919001325701)) (lf 99517145063587) (lf 106115624206496) (lf 16712016041)) (node (node (lf 46731190542357) (lf 94568200896536) (lf 46731190542357) (lf 46731190542357)) (lf 1053944579064430763) (lf 15906611405) (lf 206716776947816)) (node (node (lf 88520954929289) (lf 13087703092) (lf 88520954929289) (lf 88520954929289)) (lf 12953460881) (lf 122609976533143) (lf 3178773)) (node (node (lf 14966579351) (lf 15436734566) (lf 14966579351) (lf 14966579351)) (lf 1532085) (lf 140202699612375) (lf 3375425)))) (node (node (node (node (lf 1597573) (lf 3178833) (lf 1597573) (lf 1597573)) (lf 123705863938201) (lf 35738356211743) (lf 811043)) (node (node (lf 1433745) (lf 3416479) (lf 1433745) (lf 1433745)) (lf 88859811084653856798556166) (lf 116561454579844) (lf 1941677)) (node (node (lf 117110136316053) (lf 105563585773596) (lf 117110136316053) (lf 117110136316053)) (lf 1433647) (lf 5839167571) (lf 14093889002893577404478)) (node (node (lf 120409073885339) (lf 139650191573046) (lf 120409073885339) (lf 120409073885339)) (lf 12550824083) (lf 1117015867454554264) (lf 3359011))) (node (node (node (lf 13221568645) (lf 3359067) (lf 13221568645) (lf 13221568645)) (lf 6644129827) (lf 106115691372703) (lf 57731273252903)) (node (node (lf 82209907429036952849055752) (lf 11543085063) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 26940786647049) (lf 876611) (lf 16040960209)) (node (node (lf 47832446984211) (lf 11274838056) (lf 47832446984211) (lf 47832446984211)) (lf 12819226795) (lf 1531270608053633044) (lf 3227907)) (node (node (lf 10477894764999764770828) (lf 116561118134336) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 1396149973036711974) (lf 123709890978005) (lf 3440941))) (node (node (node (lf 1630343) (lf 3506533) (lf 1630343) (lf 1630343)) (lf 29140078370853) (lf 70922862583857) (lf 860263)) (node (node (lf 12013707411) (lf 14362001415) (lf 12013707411) (lf 12013707411)) (lf 1044928033423917192) (lf 7315529805) (lf 811059)) (node (node (lf 1253401) (lf 11543371820) (lf 1253401) (lf 1253401)) (lf 97318524526761) (lf 52232641372183) (lf 3547567)) (node (node (lf 6375596059) (lf 15436636262) (lf 6375596059) (lf 6375596059)) (lf 11584834533905444192282) (lf 69825364451415) (lf 3473719))) (node (node (node (lf 24740957921293) (lf 3482023) (lf 24740957921293) (lf 24740957921293)) (lf 99517145063557) (lf 811075) (lf 7315742763)) (node (node (lf 29139004465157) (lf 105563317338136) (lf 29139004465157) (lf 29139004465157)) (lf 26941055131661) (lf 663631) (lf 16712007896)) (node (node (lf 119307280490633) (lf 117659824472116) (lf 119307280490633) (lf 119307280490633)) (lf 3959857203) (lf 999917878962077846) (lf 3326231)) (node (node (lf 18144022470681) (lf 17047347326) (lf 18144022470681) (lf 18144022470681)) (lf 12953493661) (lf 9371950412022486253726) (lf 3522881)))) (node (node (node (node (lf 1597587) (lf 3375445) (lf 1597587) (lf 1597587)) (lf 123705863905425) (lf 34638576148527) (lf 15772475619)) (node (node (lf 1433759) (lf 3441023) (lf 1433759) (lf 1433759)) (lf 100617059377319) (lf 963883583311200390) (lf 13503516619794991923246)) (node (node (lf 117110136283269) (lf 13892812828) (lf 117110136283269) (lf 117110136283269)) (lf 7449485359) (lf 5839151123) (lf 140203773386943)) (node (node (lf 981871590655615122) (lf 12482895930) (lf 981871590655615122) (lf 981871590655615122)) (lf 169328347856932) (lf 6376087579) (lf 3260711))) (node (node (node (lf 11074183301) (lf 3244381) (lf 11074183301) (lf 11074183301)) (lf 15235063971) (lf 105015911309487) (lf 13208337187768711561254)) (node (node (lf 14026940553) (lf 12214255623) (lf 14026940553) (lf 14026940553)) (lf 10920940892388331913224) (lf 1679555) (lf 15906709681)) (node (node (lf 84023517546408279781031942) (lf 116559507521576) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 16040583343) (lf 119311307530389) (lf 3293443)) (node (node (lf 10805813403) (lf 136352327729216) (lf 10805813403) (lf 10805813403)) (lf 105015642841255) (lf 14832853149) (lf 3178801))) (node (node (node (lf 1677795333) (lf 3424615) (lf 1677795333) (lf 1677795333)) (lf 3557105701) (lf 1441222253865320496) (lf 7047274537)) (node (node (lf 15944596496403) (lf 15435874311) (lf 15944596496403) (lf 15944596496403)) (lf 32438747504683) (lf 7315628109) (lf 1859763)) (node (node (lf 10330320810210796666888) (lf 15033794604) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12953460911) (lf 1540282755446259734) (lf 3178765)) (node (node (lf 10805829787) (lf 17047249022) (lf 10805829787) (lf 10805829787)) (lf 11585104749883086422042) (lf 12913288357382577569822) (lf 3391803))) (node (node (node (lf 9887797112474236461060) (lf 3506547) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 810742502000967812) (lf 1859779) (lf 16040960235)) (node (node (lf 83418980732527781374738436) (lf 13892780056) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 26941055082509) (lf 1712335) (lf 8523833403)) (node (node (lf 972861642219094152) (lf 139650057355316) (lf 972861642219094152) (lf 972861642219094152)) (lf 3691405347) (lf 119311441764505) (lf 3473689)) (node (node (lf 35736342732825) (lf 136353669906516) (lf 35736342732825) (lf 35736342732825)) (lf 1581213) (lf 123710025179297) (lf 3375433)))) (node (node (node (node (lf 2483101701) (lf 3490133) (lf 2483101701) (lf 2483101701)) (lf 8265006124671624773784) (lf 69823216705567) (lf 7047241797)) (node (node (lf 1187857) (lf 3244417) (lf 1187857) (lf 1187857)) (lf 127005875364007) (lf 7046995977) (lf 16040943791)) (node (node (lf 7822230220957683957892) (lf 126454307012636) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 7449468967) (lf 14698602707) (lf 140203706269886)) (node (node (lf 18143888236565) (lf 15033909306) (lf 18143888236565) (lf 18143888236565)) (lf 169328347742228) (lf 14832853147) (lf 3408169))) (node (node (node (lf 1105927) (lf 3277151) (lf 1105927) (lf 1105927)) (lf 15235113123) (lf 140200551866527) (lf 128108608413863)) (node (node (lf 7674638256168252833928) (lf 12885426183) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318121824393) (lf 1925327) (lf 130857723297968)) (node (node (lf 100615985504407) (lf 136350717116456) (lf 100615985504407) (lf 100615985504407)) (lf 35737416622125) (lf 121510599237781) (lf 3416479)) (node (node (lf 14832345237) (lf 1695939) (lf 14832345237) (lf 14832345237)) (lf 855784546461073558) (lf 15101305037) (lf 3391797))) (node (node (node (lf 2751602697) (lf 3244397) (lf 2751602697) (lf 2751602697)) (lf 3020201989) (lf 1441222253865205792) (lf 8121032745)) (node (node (lf 46731190509587) (lf 17046683655) (lf 46731190509587) (lf 46731190509587)) (lf 96218878664867) (lf 15906513101) (lf 206716776947816)) (node (node (lf 1261025489527668744) (lf 100067638165556) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 11879686289) (lf 122610110881943) (lf 3260687)) (node (node (lf 10671579287) (lf 14362992726) (lf 10671579287) (lf 10671579287)) (lf 12953542829) (lf 123710025195679) (lf 3522875))) (node (node (node (lf 112711552868493) (lf 3408249) (lf 112711552868493) (lf 112711552868493)) (lf 56627600613411) (lf 5167947781) (lf 1071986469458690218)) (node (node (lf 99516339626131) (lf 126454038577176) (lf 99516339626131) (lf 99516339626131)) (lf 11068262641749675245580) (lf 1712209) (lf 1933532)) (node (node (lf 32437673631771) (lf 13087719478) (lf 32437673631771) (lf 32437673631771)) (lf 12282405043) (lf 136904298930389) (lf 3244315)) (node (node (lf 10625612834976808796176) (lf 136353804124246) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 1417373) (lf 1013431976714764496) (lf 3490121))))) (node (node (node (node (node (lf 1106053) (lf 3293515) (lf 1106053) (lf 1106053)) (node (lf 123708011454623) (lf 136354877866086) (lf 123708011454623) (lf 123708011454623)) (lf 35738356244511) (lf 1859683)) (node (node (lf 9961593105864873607174) (lf 3539321) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 56628540137507) (lf 46734412128261) (lf 1941739)) (node (node (lf 117108525703317) (lf 98966515908636) (lf 117108525703317) (lf 117108525703317)) (lf 11611185293) (lf 15101206673) (lf 69827243663455)) (node (node (lf 102815008792731) (lf 15033876534) (lf 102815008792731) (lf 102815008792731)) (lf 12282388643) (lf 1008925627905638552) (lf 3178785))) (node (node (node (lf 78582687194285503361908741) (lf 3473751) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 2885984291) (lf 106115691405487) (lf 1603340847549022244)) (node (node (lf 3288604689) (lf 10470088732) (lf 3288604689) (lf 3288604689)) (lf 26940786663461) (lf 1477237857751433224) (lf 140203773452463)) (node (node (lf 47830836387863) (lf 100066832859176) (lf 47830836387863) (lf 47830836387863)) (lf 12819243183) (lf 46734814781461) (lf 211114890559552)) (node (node (lf 51129505521685) (lf 13087801408) (lf 51129505521685) (lf 51129505521685)) (lf 1499191) (lf 51133398294557) (lf 3195179))) (node (node (node (lf 1122439) (lf 3391845) (lf 1122439) (lf 1122439)) (lf 2751766563) (lf 9371806279240076607646) (lf 1071983720075411622)) (node (node (lf 3422740499) (lf 1695879) (lf 3422740499) (lf 3422740499)) (lf 792726454291169416) (lf 1679437) (lf 1007699)) (node (node (lf 6715326495144419672198) (lf 105564659515436) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35737416572945) (lf 990909030104334484) (lf 3490053)) (node (node (lf 4228128799) (lf 1835075) (lf 4228128799) (lf 4228128799)) (lf 855784546461073558) (lf 14832738461) (lf 3359031))) (node (node (node (lf 92919001391241) (lf 3285391) (lf 92919001391241) (lf 92919001391241)) (lf 99517413499043) (lf 565315) (lf 136355080093864)) (node (node (lf 29138736029701) (lf 98966247473176) (lf 29138736029701) (lf 29138736029701)) (lf 1053944579064422562) (lf 14832738445) (lf 16712007896)) (node (node (lf 119307817394327) (lf 12080242740) (lf 119307817394327) (lf 119307817394327)) (lf 7084346957107568115856) (lf 999917878962176198) (lf 3211543)) (node (node (lf 14966841503) (lf 16643981391) (lf 14966841503) (lf 14966841503)) (lf 12550774941) (lf 140202699579551) (lf 3408193)))) (node (node (node (node (lf 1204359) (lf 3211601) (lf 1204359) (lf 1204359)) (lf 123705863938193) (lf 69823350956087) (lf 7181492323)) (node (node (lf 1695889) (lf 3359103) (lf 1695889) (lf 1695889)) (lf 88859811120685952352403462) (lf 1630279) (lf 1957999)) (node (node (lf 99516339626117) (lf 10469531676) (lf 99516339626117) (lf 99516339626117)) (lf 3288719403) (lf 6107603027) (lf 14093889002893577273406)) (node (node (lf 102815008776339) (lf 105565599039546) (lf 102815008776339) (lf 102815008776339)) (lf 6863008549520194945170) (lf 1794139) (lf 3309861))) (node (node (node (lf 10000375941) (lf 3490139) (lf 10000375941) (lf 10000375941)) (lf 87650737709102135901454371) (lf 140200686117047) (lf 61029808365607)) (node (node (lf 9731940489) (lf 11543830572) (lf 9731940489) (lf 9731940489)) (lf 10920940892388331929636) (lf 876635) (lf 16040960177)) (node (node (lf 47832447049751) (lf 13087604776) (lf 47832447049751) (lf 47832447049751)) (lf 16040452267) (lf 12544200348022960848916) (lf 3252619)) (node (node (lf 10478164982626875818004) (lf 117660629778496) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 1396149973036711958) (lf 15101305051) (lf 3457325))) (node (node (node (lf 1122313) (lf 3539301) (lf 1122313) (lf 1122313)) (lf 24741763391493) (lf 70922862583841) (lf 7047274537)) (node (node (lf 10403111059) (lf 14362402902) (lf 10403111059) (lf 10403111059)) (lf 1044931881915957384) (lf 6241755205) (lf 679987)) (node (node (lf 18143619768341) (lf 13892943916) (lf 18143619768341) (lf 18143619768341)) (lf 11879702701) (lf 1540282755446358086) (lf 3178761)) (node (node (lf 4228112407) (lf 16643981379) (lf 4228112407) (lf 4228112407)) (lf 11585104751532957909034) (lf 52232909938719) (lf 3506487))) (node (node (node (lf 42333143965709) (lf 3359091) (lf 42333143965709) (lf 42333143965709)) (lf 99517413499013) (lf 1614019) (lf 7449960547)) (node (node (lf 46731190509573) (lf 10201096216) (lf 46731190509573) (lf 46731190509573)) (lf 59926672416811) (lf 647239) (lf 16712007896)) (node (node (lf 720660063086346376) (lf 15033860148) (lf 720660063086346376) (lf 720660063086346376)) (lf 3557187619) (lf 999917328870719638) (lf 3375385)) (node (node (lf 35736342749213) (lf 117661971955796) (lf 35736342749213) (lf 35736342749213)) (lf 1581237) (lf 123710025212121) (lf 3547567)))) (node (node (node (node (lf 1597603) (lf 3391829) (lf 1597603) (lf 1597603)) (lf 123708011454617) (lf 34638576148511) (lf 15504007331)) (node (node (lf 1695903) (lf 3506559) (lf 1695903) (lf 1695903)) (lf 127005338443943) (lf 1035941177349128326) (lf 13503584176538449985582)) (node (node (lf 6641530511650192507012) (lf 116558702215196) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3154468903) (lf 14430150867) (lf 17114710238)) (node (node (lf 981886983952629915) (lf 13893058618) (lf 981886983952629915) (lf 981886983952629915)) (lf 169328347856916) (lf 104576584825608357357961242) (lf 3309863))) (node (node (node (lf 13221666949) (lf 3277149) (lf 13221666949) (lf 13221666949)) (lf 11476983971) (lf 105015911309471) (lf 13208364209916567142438)) (node (node (lf 11879587985) (lf 12214919222) (lf 11879587985) (lf 11879587985)) (lf 97318121824421) (lf 1794253) (lf 15906513073)) (node (node (lf 87421443301523) (lf 117659019165736) (lf 87421443301523) (lf 87421443301523)) (lf 8781505959783715651750) (lf 121510330785989) (lf 3326211)) (node (node (lf 10537361557) (lf 139650862661696) (lf 10537361557) (lf 10537361557)) (lf 105015642841239) (lf 123709890928845) (lf 3244337))) (node (node (node (lf 2751537157) (lf 3457383) (lf 2751537157) (lf 2751537157)) (lf 2751766533) (lf 1441222253865320480) (lf 991337)) (node (node (lf 29138736029715) (lf 15436144742) (lf 29138736029715) (lf 29138736029715)) (lf 32438613270563) (lf 100344827939109294114897932) (lf 1728691)) (node (node (lf 1261025489527685140) (lf 126455380754476) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 97318390276241) (lf 122610110882003) (lf 3162383)) (node (node (lf 10805829783) (lf 14227767375) (lf 10805829783) (lf 10805829783)) (lf 12819325099) (lf 105785658223678075989245982) (lf 3440955))) (node (node (node (lf 95117487743109) (lf 3539315) (lf 95117487743109) (lf 95117487743109)) (lf 810742502202318980) (lf 1613893) (lf 15906726115)) (node (node (lf 86321931657363) (lf 116558433779736) (lf 86321931657363) (lf 86321931657363)) (lf 59926672416805) (lf 1695943) (lf 8255266875)) (node (node (lf 972865490711134344) (lf 102266795671606) (lf 972865490711134344) (lf 972865490711134344)) (lf 3691405331) (lf 136904298930391) (lf 3490073)) (node (node (lf 35736342732817) (lf 139652204838996) (lf 35736342732817) (lf 35736342732817)) (lf 12148121757) (lf 123710025113761) (lf 3408201)))) (node (node (node (node (lf 4630585349) (lf 3539285) (lf 4630585349) (lf 4630585349)) (lf 8265006124671624773776) (lf 69823216672815) (lf 6644342821)) (node (node (lf 1140957193) (lf 3342721) (lf 1140957193) (lf 1140957193)) (lf 6715398561535624495238) (lf 1477237857751449668) (lf 17114718439)) (node (node (lf 1237015) (lf 136349911810076) (lf 1237015) (lf 1237015)) (lf 7449600047) (lf 14430134419) (lf 140203706269886)) (node (node (lf 18143888236557) (lf 126456320278586) (lf 18143888236557) (lf 18143888236557)) (lf 12148170917) (lf 14967070931) (lf 3424553))) (node (node (node (lf 73735) (lf 3318163) (lf 73735) (lf 73735)) (lf 8338730055520019054755) (lf 140200551833775) (lf 1071984270166999238)) (node (node (lf 1204243) (lf 12886007872) (lf 1204243) (lf 1204243)) (lf 128104984289447) (lf 1794243) (lf 130857723101360)) (node (node (lf 118208171548823) (lf 139649252048936) (lf 118208171548823) (lf 118208171548823)) (lf 35737416622121) (lf 121510330671253) (lf 3424517)) (node (node (lf 8117288054694580748428) (lf 14227767363) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 104465887019174) (lf 123709890863261) (lf 3424565))) (node (node (node (lf 2751668233) (lf 3309933) (lf 2751668233) (lf 2751668233)) (lf 3557072901) (lf 12953575601) (lf 16712016103)) (node (node (lf 46732801122323) (lf 17046757502) (lf 46732801122323) (lf 46732801122323)) (lf 129204361715875) (lf 14832738501) (lf 206716776947816)) (node (node (lf 88520954929301) (lf 102266661453876) (lf 88520954929301) (lf 88520954929301)) (lf 106114751733905) (lf 119311441649815) (lf 3293455)) (node (node (lf 12819095707) (lf 1835087) (lf 12819095707) (lf 12819095707)) (lf 12953542813) (lf 140202833862871) (lf 3244351))) (node (node (node (lf 95118293049477) (lf 3424633) (lf 95118293049477) (lf 95118293049477)) (lf 30239724216359) (lf 696389) (lf 1941613)) (node (node (lf 117108525670547) (lf 136349643374616) (lf 117108525670547) (lf 117108525670547)) (lf 11068532859376786292772) (lf 5436448785) (lf 2089087)) (node (node (lf 32437539397651) (lf 12214460470) (lf 32437539397651) (lf 32437539397651)) (lf 12550840499) (lf 123709622493337) (lf 3277083)) (node (node (lf 88521357631641) (lf 139652339056726) (lf 88521357631641) (lf 88521357631641)) (lf 864793395117523100) (lf 1013431976714764448) (lf 3539273))))) (node (node (node (node (node (lf 1204357) (lf 3342667) (lf 1204357) (lf 1204357)) (node (lf 88521223381137) (lf 139653412798566) (lf 88521223381137) (lf 88521223381137)) (lf 69823350956091) (lf 843875)) (node (node (lf 1187975) (lf 3187075) (lf 1187975) (lf 1187975)) (lf 56628540203047) (lf 5704818693) (lf 15906726061)) (node (node (lf 99516071190661) (lf 100066027552796) (lf 99516071190661) (lf 99516071190661)) (lf 15906218149) (lf 1008921229322190992) (lf 69826438225983)) (node (node (lf 120407194837147) (lf 126456051843126) (lf 120407194837147) (lf 120407194837147)) (lf 12282388627) (lf 1117012018962530456) (lf 3244321))) (node (node (node (lf 10000343173) (lf 3490135) (lf 10000343173) (lf 10000343173)) (lf 2886000675) (lf 106115691405471) (lf 1603340847951675428)) (node (node (lf 5436088337) (lf 11274616839) (lf 5436088337) (lf 5436088337)) (lf 22542605918217) (lf 630851) (lf 9372022478413690945710)) (node (node (lf 47832447000599) (lf 102265856147496) (lf 47832447000599) (lf 47832447000599)) (lf 16040468655) (lf 1531274456545771588) (lf 3162371)) (node (node (lf 51129505521677) (lf 12885549120) (lf 51129505521677) (lf 51129505521677)) (lf 30239992635415) (lf 51132995575837) (lf 3309867))) (node (node (node (lf 1237127) (lf 3424613) (lf 1237127) (lf 1237127)) (lf 3020202019) (lf 1581121) (lf 1908841)) (node (node (lf 10134659219) (lf 14227767303) (lf 10134659219) (lf 10134659219)) (lf 1044931881915957412) (lf 5436448837) (lf 1007667)) (node (node (lf 7895918115861830975622) (lf 11543273516) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11215841098488869093392) (lf 990910679573102740) (lf 3514795)) (node (node (lf 6375612447) (lf 1835203) (lf 6375612447) (lf 6375612447)) (lf 1531963) (lf 8265136760400524181660) (lf 3408183))) (node (node (node (lf 684626317392527492) (lf 3309935) (lf 684626317392527492) (lf 684626317392527492)) (lf 99517413531813) (lf 581699) (lf 1925227)) (node (node (lf 46730922074117) (lf 100065759117336) (lf 46730922074117) (lf 46730922074117)) (lf 1417261) (lf 8707854109071898083468) (lf 2040040)) (node (node (lf 119307280507017) (lf 13893009460) (lf 119307280507017) (lf 119307280507017)) (lf 1466419) (lf 999917878962176150) (lf 3227927)) (node (node (lf 8191210140627843104918) (lf 16644694136) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1532077) (lf 8265145767599913156766) (lf 3440961)))) (node (node (node (node (lf 1335431) (lf 3244369) (lf 1335431) (lf 1335431)) (lf 123708011454621) (lf 69823350956079) (lf 6913024035)) (node (node (lf 1302663) (lf 3383707) (lf 1302663) (lf 1302663)) (lf 100616656707747) (lf 6912925767) (lf 69826438324327)) (node (node (lf 117108525670533) (lf 13087506460) (lf 117108525670533) (lf 117108525670533)) (lf 3288719399) (lf 5704933395) (lf 14093889002892771967038)) (node (node (lf 120409073901723) (lf 12482797626) (lf 120409073901723) (lf 120409073901723)) (lf 1482805) (lf 6376104027) (lf 3211559))) (node (node (node (lf 11074117765) (lf 3178845) (lf 11074117765) (lf 11074117765)) (lf 11208532131) (lf 140200686117039) (lf 13208364209916567371846)) (node (node (lf 10805715081) (lf 12080021511) (lf 10805715081) (lf 10805715081)) (lf 10920940888539839889416) (lf 12175328519692063703106) (lf 16040927409)) (node (node (lf 84022336846697872777953286) (lf 11274936360) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12819226791) (lf 1531274456545656852) (lf 3260675)) (node (node (lf 10478164980977407000588) (lf 15033958464) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 1396146124410372118) (lf 123709890977949) (lf 3522861))) (node (node (node (lf 1140924421) (lf 3359079) (lf 1140924421) (lf 1140924421)) (lf 3020234789) (lf 70922862469153) (lf 8121032807)) (node (node (lf 7748434236364146507923) (lf 1835015) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1044931881915941000) (lf 7315497029) (lf 1666398938913718322)) (node (node (lf 13745439023113) (lf 116559775957036) (lf 13745439023113) (lf 13745439023113)) (lf 106114751783081) (lf 1540282755446358038) (lf 3211529)) (node (node (lf 6375596055) (lf 16644595832) (lf 6375596055) (lf 6375596055)) (lf 11585104751532957909018) (lf 69825364418591) (lf 3522871))) (node (node (node (lf 24740957888517) (lf 3391859) (lf 24740957888517) (lf 24740957888517)) (lf 810742502202319010) (lf 1630403) (lf 7449960491)) (node (node (lf 46732801187861) (lf 13087473688) (lf 46732801187861) (lf 46732801187861)) (lf 59926403964965) (lf 778319) (lf 8523833451)) (node (node (lf 7969714099905612644488) (lf 126455917625396) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3557187603) (lf 123709622509781) (lf 3408153)) (node (node (lf 35736342749209) (lf 15034122324) (lf 35736342749209) (lf 35736342749209)) (lf 12953428125) (lf 123710025212113) (lf 3227975)))) (node (node (node (node (lf 873787397950718084) (lf 3424597) (lf 873787397950718084) (lf 873787397950718084)) (lf 123708011454609) (lf 69823216705591) (lf 15772442787)) (node (node (lf 1695919) (lf 3539327) (lf 1695919) (lf 1695919)) (lf 127005875314855) (lf 4765294601) (lf 16040943847)) (node (node (lf 7822122132367603810436) (lf 117658213859356) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 7449468971) (lf 14698586323) (lf 17114710206)) (node (node (lf 981886983952621714) (lf 116560715481146) (lf 981886983952621714) (lf 981886983952621714)) (lf 1387137825643986964) (lf 14967087323) (lf 3326247))) (node (node (node (lf 13221798021) (lf 3342685) (lf 13221798021) (lf 13221798021)) (lf 15235080355) (lf 140200551866551) (lf 13208364209366475784230)) (node (node (lf 14027071633) (lf 12482723847) (lf 14027071633) (lf 14027071633)) (lf 92919941079177) (lf 1925325) (lf 15638077617)) (node (node (lf 100615582834835) (lf 15033761832) (lf 100615582834835) (lf 100615582834835)) (lf 1450033) (lf 121510330785941) (lf 3350935)) (node (node (lf 10805813397) (lf 1695811) (lf 10805813397) (lf 10805813397)) (lf 100617327796375) (lf 15101305045) (lf 3260721))) (node (node (node (lf 22541666230281) (lf 3506535) (lf 22541666230281) (lf 22541666230281)) (lf 29140078338053) (lf 11806492703664705503264) (lf 8121032745)) (node (node (lf 46730922074131) (lf 16643981319) (lf 46730922074131) (lf 46730922074131)) (lf 58827831877675) (lf 14027432133) (lf 15168323762)) (node (node (lf 1261021641035644936) (lf 136350985551916) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 11879686313) (lf 119311441748119) (lf 3211535)) (node (node (lf 12819112095) (lf 14228774996) (lf 12819112095) (lf 12819112095)) (lf 12819325083) (lf 123710025195735) (lf 3473723))) (node (node (node (lf 112709673787525) (lf 3252619) (lf 112709673787525) (lf 112709673787525)) (lf 1368103) (lf 5704884293) (lf 16040943843)) (node (node (lf 99516071190675) (lf 117657945423896) (lf 99516071190675) (lf 99516071190675)) (lf 59926672416781) (lf 1827023) (lf 8255135803)) (node (node (lf 972865490711117960) (lf 105565330604086) (lf 972865490711117960) (lf 972865490711117960)) (lf 3959840803) (lf 123709622509721) (lf 3522841)) (node (node (lf 35736342700049) (lf 15034138710) (lf 35736342700049) (lf 35736342700049)) (lf 1482925) (lf 123709890961617) (lf 3424585)))) (node (node (node (node (lf 2483200005) (lf 3359063) (lf 2483200005) (lf 2483200005)) (lf 8265006124671490523280) (lf 69823216672799) (lf 1603340847951921220)) (node (node (lf 2214731785) (lf 10200743943) (lf 2214731785) (lf 2214731785)) (lf 8486285992611741450374) (lf 12101532530699875680264) (lf 16040911023)) (node (node (lf 30238247673875) (lf 139648446742556) (lf 30238247673875) (lf 30238247673875)) (lf 91277957943850287122169894) (lf 14698569875) (lf 70927023808577)) (node (node (lf 51129505521691) (lf 136351925076026) (lf 51129505521691) (lf 51129505521691)) (lf 12148170901) (lf 14967070875) (lf 3457321))) (node (node (node (lf 188423) (lf 3342687) (lf 188423) (lf 188423)) (lf 1351717) (lf 140200551833759) (lf 1071984270166999206)) (node (node (lf 1543675923) (lf 1105987) (lf 1543675923) (lf 1543675923)) (lf 97318121808009) (lf 1925315) (lf 130857454665904)) (node (node (lf 118209782161559) (lf 98967589650476) (lf 118209782161559) (lf 118209782161559)) (lf 35737416605737) (lf 990910679573217476) (lf 3449251)) (node (node (lf 1302559) (lf 14228676692) (lf 1302559) (lf 1302559)) (lf 104465887019158) (lf 15101304989) (lf 3473717))) (node (node (node (lf 79790579942186610048679940) (lf 3211631) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 88253503491431971867082756) (lf 12953575585) (lf 15638257833)) (node (node (lf 15944596496389) (lf 85772107743256) (lf 15944596496389) (lf 15944596496389)) (lf 837765199746654370) (lf 15906480325) (lf 25233981561)) (node (node (lf 84122774184073) (lf 105565196386356) (lf 84122774184073) (lf 84122774184073)) (lf 12953460905) (lf 122609976631495) (lf 3326223)) (node (node (lf 14966579355) (lf 1835215) (lf 14966579355) (lf 14966579355)) (lf 1581243) (lf 123710025162911) (lf 3277119))) (node (node (node (lf 918828891648401540) (lf 3449251) (lf 918828891648401540) (lf 918828891648401540)) (lf 56628003282983) (lf 5704818693) (lf 7315742765)) (node (node (lf 117110136283283) (lf 139648178307096) (lf 117110136283283) (lf 117110136283283)) (lf 11068532857727317475340) (lf 1513254010252525584) (lf 70927023726687)) (node (node (lf 50031738724379) (lf 13893025846) (lf 50031738724379) (lf 50031738724379)) (lf 12148170915) (lf 136903762026649) (lf 3391773)) (node (node (lf 123705863954589) (lf 15436873830) (lf 123705863954589) (lf 123705863954589)) (lf 1564735) (lf 1013431976714698912) (lf 3195211))))) (node (node (node (node (node (lf 1335429) (lf 3440973) (lf 1335429) (lf 1335429)) (node (lf 106113677893785) (lf 139654620758136) (lf 106113677893785) (lf 106113677893785)) (lf 35738356211759) (lf 876643)) (node (node (lf 1302673) (lf 3219847) (lf 1302673) (lf 1302673)) (lf 88858040197222780681601030) (lf 112163408068740) (lf 1941709)) (node (node (lf 117108257235077) (lf 102265050841116) (lf 117108257235077) (lf 117108257235077)) (lf 8707655931444491223180) (lf 1728595) (lf 14093889002893577404510)) (node (node (lf 102814874558611) (lf 136351656640566) (lf 102814874558611) (lf 102814874558611)) (lf 12550824099) (lf 1117015867454570648) (lf 3277089))) (node (node (node (lf 11074084997) (lf 3539287) (lf 11074084997) (lf 11074084997)) (lf 6644097059) (lf 106115691372719) (lf 1892455)) (node (node (lf 5436219409) (lf 11275395112) (lf 5436219409) (lf 5436219409)) (lf 26940786663433) (lf 745539) (lf 16040960233)) (node (node (lf 30238650327059) (lf 105564391079976) (lf 30238650327059) (lf 30238650327059)) (lf 11745452199) (lf 1531274456545771540) (lf 3195139)) (node (node (lf 51129237020685) (lf 13893107776) (lf 51129237020685) (lf 51129237020685)) (lf 34638307581975) (lf 1567303803656044572) (lf 3391789))) (node (node (node (lf 1368199) (lf 3457381) (lf 1368199) (lf 1368199)) (lf 3557072931) (lf 35738356162593) (lf 8121032807)) (node (node (lf 10403094675) (lf 14228185172) (lf 10403094675) (lf 10403094675)) (lf 8560081976655523119240) (lf 6241787981) (lf 811091)) (node (node (lf 7896026205551422750854) (lf 13087637548) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11215908654132681342992) (lf 1761367) (lf 3522821)) (node (node (lf 2080595991) (lf 15435874371) (lf 2080595991) (lf 2080595991)) (lf 67624193450027) (lf 1826911) (lf 3424567))) (node (node (node (lf 756683911430455428) (lf 3342703) (lf 756683911430455428) (lf 756683911430455428)) (lf 95119098552453) (lf 680003) (lf 7449976939)) (node (node (lf 46732801155093) (lf 102264782405656) (lf 46732801155093) (lf 46732801155093)) (lf 26941055131685) (lf 1695823) (lf 2040024)) (node (node (lf 88520954912905) (lf 116560312827956) (lf 88520954912905) (lf 88520954912905)) (lf 3691421747) (lf 972895731106496662) (lf 3277079)) (node (node (lf 1318945) (lf 17046683727) (lf 1318945) (lf 1318945)) (lf 1532061) (lf 9371954918371161129118) (lf 3473729)))) (node (node (node (node (lf 1335443) (lf 3342673) (lf 1335443) (lf 1335443)) (lf 106113677861009) (lf 69823350956063) (lf 7181459491)) (node (node (lf 1433735) (lf 3408255) (lf 1433735) (lf 1433735)) (lf 127004935774371) (lf 98531217821735768159698950) (lf 69826438291503)) (node (node (lf 117110136348821) (lf 10469629980) (lf 117110136348821) (lf 117110136348821)) (lf 4228259887) (lf 6107619411) (lf 14093884496544365527102)) (node (node (lf 837756402579759250) (lf 13087752250) (lf 837756402579759250) (lf 837756402579759250)) (lf 1387137825643986964) (lf 6241869851) (lf 3227943))) (node (node (node (lf 13221601413) (lf 3195229) (lf 13221601413) (lf 13221601413)) (lf 12013838499) (lf 140200686117023) (lf 13208364209916567371814)) (node (node (lf 11879456905) (lf 12080701492) (lf 11879456905) (lf 11879456905)) (lf 10920940892388331929608) (lf 1695949) (lf 15906709713)) (node (node (lf 84023517438318590189256710) (lf 13892911144) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 16040452263) (lf 121510599237843) (lf 3285391)) (node (node (lf 10478164982626875768844) (lf 126456722931776) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 1396149973036613654) (lf 14832853205) (lf 3359023))) (node (node (node (lf 22541666164741) (lf 3408231) (lf 22541666164741) (lf 22541666164741)) (lf 29139809902597) (lf 1441187619047604256) (lf 66527500754985)) (node (node (lf 1220629) (lf 1835143) (lf 1220629) (lf 1220629)) (lf 1400875) (lf 5167947789) (lf 1859795)) (node (node (lf 18143619751945) (lf 117659287601196) (lf 18143619751945) (lf 18143619751945)) (lf 11879702697) (lf 1540278906820018198) (lf 3227913)) (node (node (lf 6375858207) (lf 17046683715) (lf 6375858207) (lf 6375858207)) (lf 11585104751532957843482) (lf 12913148743045081579550) (lf 3359035))) (node (node (node (lf 42334217805837) (lf 3424627) (lf 42334217805837) (lf 42334217805837)) (lf 774711505958748292) (lf 1728707) (lf 7181459499)) (node (node (lf 46732801122309) (lf 10201194520) (lf 46732801122309) (lf 46732801122309)) (lf 59926403964941) (lf 909391) (lf 8523833435)) (node (node (lf 972865490711134356) (lf 136351522422836) (lf 972865490711134356) (lf 972865490711134356)) (lf 3959873587) (lf 136903762043093) (lf 3424537)) (node (node (lf 18143888220177) (lf 126458065109076) (lf 18143888220177) (lf 18143888220177)) (lf 1581229) (lf 123710025212065) (lf 3342663)))) (node (node (node (node (lf 1089541) (lf 3473749) (lf 1089541) (lf 1089541)) (lf 7084274890716363292816) (lf 69823216705583) (lf 1053968771877191842)) (node (node (lf 927837191354318982) (lf 3211649) (lf 927837191354318982) (lf 927837191354318982)) (lf 127005875298467) (lf 7047012361) (lf 17114718443)) (node (node (lf 7822230218758660702340) (lf 15033663516) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 4228243495) (lf 14295916691) (lf 17114579134)) (node (node (lf 1286173) (lf 117660227125306) (lf 1286173) (lf 1286173)) (lf 1387137825643986964) (lf 14832853203) (lf 3375401))) (node (node (node (lf 7231862348606289805445) (lf 3211615) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12013887651) (lf 140200551866543) (lf 128108608643239)) (node (node (lf 14027202705) (lf 12483354682) (lf 14027202705) (lf 14027202705)) (lf 128104447402149) (lf 1794255) (lf 130857723298000)) (node (node (lf 118207768879251) (lf 126455112319016) (lf 118207768879251) (lf 118207768879251)) (lf 26941189365801) (lf 121510599237829) (lf 3391749)) (node (node (lf 10537312397) (lf 1597519) (lf 10537312397) (lf 10537312397)) (lf 105015642742935) (lf 123709890928797) (lf 3375413))) (node (node (node (lf 1677860873) (lf 3539303) (lf 1677860873) (lf 1677860873)) (lf 3557138469) (lf 11806492703664705503264) (lf 860201)) (node (node (lf 29139004465171) (lf 16644104312) (lf 29139004465171) (lf 29139004465171)) (lf 10994736874783114616866) (lf 14832771277) (lf 2039929)) (node (node (lf 1261025489527685128) (lf 139649520484396) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12953460909) (lf 122610110881991) (lf 3244303)) (node (node (lf 14966595743) (lf 14362001487) (lf 14966595743) (lf 14966595743)) (lf 855786745484361882) (lf 140202833862875) (lf 3506491))) (node (node (node (lf 112710479126669) (lf 3375481) (lf 112710479126669) (lf 112710479126669)) (lf 30239321546787) (lf 630853) (lf 16040943787)) (node (node (lf 117108257235091) (lf 15033630744) (lf 117108257235091) (lf 117108257235091)) (lf 59926403915789) (lf 1958095) (lf 1941725)) (node (node (lf 1269787) (lf 12214362166) (lf 1269787) (lf 1269787)) (lf 3959840787) (lf 136903762043033) (lf 3195163)) (node (node (lf 10625473221738958618640) (lf 126458199326806) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1482909) (lf 123709622460577) (lf 3457353)))) (node (node (node (node (lf 4630683653) (lf 3408215) (lf 4630683653) (lf 4630683653)) (lf 1335331) (lf 96114251522628260181950494) (lf 1603340847951921188)) (node (node (lf 3288473609) (lf 10201653272) (lf 3288473609) (lf 3288473609)) (lf 8486322024707295297670) (lf 1477237857080344584) (lf 17114718383)) (node (node (lf 47830433718291) (lf 94569274638376) (lf 47830433718291) (lf 47830433718291)) (lf 11879702699) (lf 8043744303020015894674) (lf 211114890608760)) (node (node (lf 51129237069845) (lf 139650460008506) (lf 51129237069845) (lf 51129237069845)) (lf 12148056213) (lf 999920078253867162) (lf 3506473))) (node (node (node (lf 319495) (lf 3514795) (lf 319495) (lf 319495)) (lf 24741763391523) (lf 7084410014100092207262) (lf 1044962122311188646)) (node (node (lf 1812111379) (lf 1597575) (lf 1812111379) (lf 1812111379)) (lf 128104984289445) (lf 1925339) (lf 129757943038128)) (node (node (lf 118209782145171) (lf 100067101294636) (lf 118209782145171) (lf 118209782145171)) (lf 26941055115281) (lf 990910679573217428) (lf 3457285)) (node (node (lf 2214846491) (lf 14362001475) (lf 2214846491) (lf 2214846491)) (lf 100617260679318) (lf 14832804045) (lf 3506485))) (node (node (node (lf 92918464454789) (lf 3244399) (lf 92918464454789) (lf 92918464454789)) (lf 95119098552483) (lf 12953460897) (lf 136904835915945)) (node (node (lf 29139004497941) (lf 92369177608216) (lf 29139004497941) (lf 29139004497941)) (lf 1053937981860438178) (lf 13758931085) (lf 25233924200)) (node (node (lf 119307280507029) (lf 12080144436) (lf 119307280507029) (lf 119307280507029)) (lf 11879653521) (lf 118211661586583) (lf 3440913)) (node (node (lf 12819095703) (lf 15435874383) (lf 12819095703) (lf 12819095703)) (lf 12550840493) (lf 140202833862815) (lf 3350935))) (node (node (node (lf 918828892453707908) (lf 3473785) (lf 918828892453707908) (lf 918828892453707908)) (lf 56628540153895) (lf 565253) (lf 7315497005)) (node (node (lf 86321931657349) (lf 92369446043676) (lf 86321931657349) (lf 86321931657349)) (lf 11068532859376786243596) (lf 15101206733) (lf 70927023726655)) (node (node (lf 10404368998033204142098) (lf 116560447045686) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12148170899) (lf 136904298930329) (lf 3490077)) (node (node (lf 106113677910169) (lf 16644833400) (lf 106113677910169) (lf 106113677910169)) (lf 35738356244535) (lf 1013431976446263456) (lf 3244363))))))
set_option maxRecDepth 524288 in
private def p1862849 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f1e3618526978b048408e8a2e978709445704bc184ea0efa552c47b15492b1e36585268f3b2b1c3ce4bbf8ae61b9a5dec28d150d2eee09283aa977312343184bb78c5a1a2c35d4bb58af21b9a3b7c87d0edd2ece32e8ab68eeb220c0ac87498e921dd23aac75501052ec61b48251071e2ebe3dc8158975b28b41cb41dd96d61b7a0cac1dd03292bbe577879c8e831d043ce4bab94921b7a5d4c31f05c12e9e28486df154e149a421c84305611e6e43e879a94670dbc1ff827f16e62a4c157484394661e6a39cc8430e722aba5d2c13f077d2e8e0ed81928fff1ffc2564ba183e2114a5cfc67d1435210e4098843172d2e763ce88690ee129a6534881297372b0c3cc4aa58c0a1872435c6050a1214a45528811111a21aa5ccc13d0acd2df60658b7c972f18843638528972b13fc3004b9388f62aea5c8c3fd07752e3e2bb86e6971b016c0ac4b8b8afe1b9a5c4c13d07792e1e0738528970b2b5c5a74b838c9a1b7a5b8cb710db92e060b082c296ff0a341dd480196e21b82397c4ad0e5e2002171c32704660b8a5bec1d903292dee370815311021dce41f877296f328cc3b74b7786d2297a531c20114c52dd609e83be96e709fc1d44b71942a0e4a5b7c64b04fe0aaa53fc36714fd2db613f865105592dae50a839096cf16bc5b34b698b6a15e42a2481d81ce0e62139c88d103909b6136800704e516662cc81908fbb083c1ad84608ec3020c20f875910c61f72078c00101e21c94442876096cf14542a14b658ca61b7a5b1c71d0db92d8634b8b5496bf1a5435b4b5d8baa14642b14b5b8272025a5acc5d70e252d5e0f3845296ab1a0c35b4b538a2a14f21b0c36106a2025a5a8c5030bfd2d3e1b48390969b181430f4b4b87560ea40948285050628ba5a4c8870e4d08760ed818e84330864043821c968f199c335861c968b07742ce85e6968714242a640a1893e028424d4b4181ce2cfe1c98b3d8d9614a259dc6f107952ce6362870a966f1b043628621166b28b41c84b338cb21b82598c25112dd2cbe34f834f0d79205643e8814965b10541d54187830e2a82595c7fd09591dfe04f84588e8b1d143bf4b298e72204c2944aeb95d61b7221bc4370872025a593c5db0e2d2c9620a89b29647097c1614b218bb617ea58fc103163b170458dc5130a7d1096104816c8847108c21246eb8cc21baa58cc43507792c5e14883b988620ee258ac20702d51ea617f87a9102910be216842f012d2c4e165822d05992c4621083bc961f0a4404b4b0d94ce14a2585ca67072d2c265558458960f285436d48478c42211c3a087bd07312c1636d8a1515c12c0e33d86f88efb22243be4b0188b22aac1cc4aff8cf62bf62d086f8956f0d5455b4afb8bf218040eb821695f310f41de4af789ba136c37c4af58d361c52579c6890df12bc642386db15df1d0443f4aed87fe113a575ca3508b12916522863095d30ffc4cc4ae78fd21162572c28d07060efa571c35505992b861b3839495bf1814323862095bb084c2bf817295b710ac38a4ad9872a2b5e5168620884b109404b4ad5908e21a440b4ad38522109c1e04ad1851a0e0c1dc4acf86462b360ea809695970d3c04b4ac9869a0a441654ac78e821ef23c0c7490f011eae43487aa942f285c4214ac5869a025a561c88910852b0616682cb045a09c255fc5150a7d2af6109816c957714242944a598bb615923f4c7e914b21b6a55cc69b11f92ade34486be8eef221c3bb47a791121e9a55ac0fd15411ea643e87a895672a9c36f4a4f949e210a558c35506ba250a557c8790dbd2ab6227838f1557284c3f147a3910e1e8a554c529154f287c43c49bd937a0052552c5090d992a8e46389d5012d2a8628b80cc953f0bfc3118a9d8f52211643e8844931f263c45b8014953714242954a998bb61c4a54bc35d0d792a564d583eb12d11e464318790952728fc3cb4a918ade1b9a547c4150e152a361d58a8b82a61f0e3e1888d0ed52a2604184ad0eaa221c3fe4a8787760efc0ef8144950b196c3714a8388a629041d54a818b6a14fa53fc40b1487290c2284a7d8afa1ba253dc5130acd214643e88508f9b1d243e6488b911a222a53cc379077921ee43e887a94ef213443b4a7583b2032c0a14a73867a07c422c47c790fa1f1a538c891104321f44104a6f8e921f02536c5130ac529ae35485fc8f731ee4534c8890ed9299e40c87be94cb03dc28b853e94c7084404b4a6190d61b323f7c35d03fe11823aec7ef0e6b020c39a875c94bf09241c84a5d84ae0e4252dc7c10dbe29663a4888294af0d7c03182ca94ab09441c848198e8a2062529c3690725294602580b8949f22243f14a4d8afa1b9a525c5030bf9292651f8876948f1814126827f0c3e18bc522c841109b22344264a43875229063f08a3f911a1f0a51ec005001e09ba51dc2310c2d28e633086e4946f114c51ac87b146721f43f24a31835e06ac036817b02f228be00080830e4e221c3aa472b80021ca63958728945b1ef4515c869108d28a628c856a944f0d9c1c94a25889e288e3a487e8944310ac21a83fa943f22244094a1d810e022421f4a1b800212b439488750ffd1eee2da86f88e7b1cf43dd4a198a060d7c35e4a17911221e250ac879142722243dc4a1181060d143a988850f61283e10581fd012d283632e82950595282e4ca8a0988f6149225ec4bd0029) (ReplayFast.packedGroup 6 0xff42e38716952b2a542b98c6698d310444bc4c67935a31961f5896a98c7272448d4c61867a2724483836f07fe11443f08a3f177624542b9891698bf004c008886c98bb0fac4a14c5b85a228ba5a6c24d1699316637389b107d625ba62bc1550f8628ea5bcc90307d62422595c98b07d6256a4e8c7cb0ff2153a3aec4eb0eba123a4e4c0e103e227241ff8941067a273602d845916f205624e4c453138b1f943b78b8c93832384473833d06de0ffc22887e1147e2dcc4deca8511f126e60f8833d179227ac2b989ec936f0fac4d449a3849a0ac24bcc36f04f60ea24b0c6551269251e4968929145d24ae4e189db119a28ba486c6a10c2219e2476c5150bae167a463c38104be0a341df83bb027210c404b806306a60b0a099c0f7026a04cc0b58b1700c6025a461c367110a0e4c45fca130f89228e1c0843507ad0e1e1c48387097522361b5836d0e55062e02f80b882670e2428b813303160332444c6d30a85221e12888fe910b0d9c1d5487d86ce0ea243ac01110e121ce2358542802b233c00a486f913e21ba436c8d710d921a6459886890c722ec4314861915e2182438c8c71379214e4658852907f234c41f483b914620ea417c8db105d20ae453882a905322ac41444c1918613023efc8c10fbd11b6024846c892313cc248449389e6124a412c8c31049123e2758465091d130645f84c08027004c260400980121302008c011098100564e2801490df23b400a486d939a0052434c9790029218e4d1801490c3258400a48539382005241fc9c9002920ee4868014905f274400a482b92560052414c947002920964dc80148fbf26dc00a44bb89760052236c46d002911be2378014896312c400a446b88d60052238c47100291cce3ef87328f2b1f7c3ca44ad907612b2041c83b0105000641d80008e5b218c396480790c621823c7c8750f1d1d9643a87648fdb21d43f64803910e2caa393c8870e4d1fae443882e8e8f22143a340238fd6008a3d0c7eb0f411eb63f587ac8eb721f43ad473b90fa1cea3fac87d0fe91d5e44487568e63222439847d191121f423a9c83f0ea51cde41f87368ff320fc41247f7907e1fe239fc8690e7d1ebe43488528f1321a43fb4593911a164a18ec88d063908ae446822a8d9b21c4366475f90e61b323adc86f0d991d5e43686cc8b2720a42c947539056164a269c80709a512b640184ac863b1ebc18e422b8f1208aa054c75f0151020e3ad80828e8f1d4c04147438eae020a011c74700451cee39d80228e7f1cfc01147378e86008a398c7370045000639880008e5b1cb400047338e6600025e2c03d17891ff627787fc979711a45e54a478c96291a5e9c51517a52cb63238b4c962f0e0458b4a3b86de2cb2145c03f05150a1e01f8286825b00f40964289807e0a22349c4ef0d251a4627786908ba713b42e945cf89da173a2e8c4ed0ba1017601d805c891f010424744fd89d213f2098c03d026104be01e812e8e3710d438d40678086019a032c04300c914162788504828b01140a24147808a051a0a1c04502850a76023829c8537011c14d429f808e0a7a2f3c4f50bcd147e237851e890f11ac243448988d61222352c4711475185e23886168bd313d42f445e589ea1792248c46d092119de27b86a4892711b4249432b865619da0b3c04302cd2d1627a8b4494eb011453a4c558c0a18ba629c42b08c1314628481250a991d663ac8082969300045a487628ed31da43ef8866989f0db41b5824f0e551c9e3938000989b017c1614c4b8d1618ba624c47b0935311e43f8a2b0c491f663f587d8988b0f343db87cf911a1f3a567c0b3159d310e364861e988304fc1de4c3f8bae1c5a61ec6590dbd29864468a6086b30d641a580968e5305fc00087290ef11ff625686910ffa221c42e47b5911621da3c3c7b510c61e1a61dc06317fe05d4271802b00fd30e60a083bc986f1f0436f48138b2a1c5a3e0c88310f21fac44487c110262b1e5638392986b011402383c29867002c0228003008630c608c816a985f1a7c35d4c2d827a15a25fac99317e930ae34b87149853094446f44e189ae138435d4c278b9a17245444c258d361ae2611c0830ea622143c14c218112021c2214c1f8d421c5209dc13b0bba15a260ec4f509e217fa3acc8630eb115262a4863098370d9c5b946858d2e1a1435d4c1986ce195460bc25103b9305652486dc954f142455386dc98271e7415545238d8e148c3104c11826e1592607c5090a4d2c3e1de83bb02722c3a606c13502d5302e14883ba8b2f165c2ca8562981310a42138096980f0d9c52f4c058cb2193449b4ac586b62b12601c43b087a025a600c27310ed2ffe03180b897fb13dc27886bc97f714242a74bf985261a8c31e4bf786ba11825fac8b7012d19de33b82de8e4b2214392800097e70c341d44bf18236153a3a7c8750e9d2a9e553852497df1a6c31d4bed8c261b525f5c49b0a962fa613987f097cf1a1c37c4be58ace15a428c85e682cf02b4012816700c92f8e426879697c30e4c533852697bf1b7443c8889102603b45638b70900b20142564bdd8c0a192c5b78b9b0c3d2f6e0ac8bd98f720e4a5ebc36707592f562e0853e97a716bc2cf4acd877e0ef41968acc946f28dc36e4bd187fa0f0a5e7c0e702b12f36284847b0a522b5430e4bcb8c16183450d4bc987fe0dbc2278a411775)) (q (ReplayFast.packedGroup 6 0x1b943228c9d07ea0fdc32d8c9b067a253c480895308f6016c0f880e1091a26e264dc65b0c8a326c0f889011232016c23d8605049a325c650c84b0c41327e3448c88993b1b9c372857307ea0fdc62f8c9b067a254264dc64508b21f943b7879b00b6324a64cc3f507ee24fc48289cd867a07c407089cc992f1e843a48c92990f25946434b4d92022d3448c4c95849a187a649c37905620abc11e827507420efc0678c9182360552646c3bb077e077c645c0c50289319e22883fd080a25ac593897098bf07c448b4c5992fa004c004801110d12cae139876a96430cb4116829c948f09344a749c991ce27241b48a4711ea142461486e50c8a196c47c847b0c0a18844208b3714c12ae6581861e952b11ec31049c991c6291c47a85090dca191447b865b11f2123423d860513921884420884904e61fdc2a5849b0b8e13e42fe4a478dce15cc47b49c9849a0fd4470480784fe192c398c6050c61164632b847b172d0a9e11886d482431cc4090898b133a265447383ef165625041b380e704920e543db87bf0f7a28fc3b988190f560fbc4a083f1120e266415386f88827002463342a78cf60a9c4cb857316410486398836f024226c44e589f111f623544f1859107fa10542098411140e0fbc4aa83eb07e225bc48d80e704922ddc23087b70f7e1ef44ff8a3f0ee620643d58b2713f214240928c59054e2e1c29381530b4607bc39a833505f219a426688048b2323ec4d8836f0b22281c1f7895507d625bc5bb87b7147e2eec5b989f914061a6c54c89fe8b2323ec37883ef12aa0fac4b78b770f6e28fc3e7888b0e161644384438f8012317a090c73115722a541c783fd082a1be433d8121135227cc1f7894d0e2a1a2c34d8a4713dd048620a86f90cf6104420983fd06de039c63687b70f7e1ef451f82730ee620643d5880707de27241248c8b054e1be4645812119190a9e0928c59075a055415382fe82431be433d87ab0e7e28fc1b78c9104fe0eb40908c8f85a6183411541218e8204843718c8f0c8a013c15641218ae626fc0904c8f823a323c3714c91992215cc4fd8af513ed323633d8a010e2a1a2c34d8a4713f9322e1f8867b123a1c54646868b148d316628481250a4e06940a949c992ae1c5c2e38c5112f3253c5938950900f26cc38a86a70dc90e3e1b78c59100e0fbc4bc894d04920e3c3e28b7318ea27ba4bcc6f90cf60fc41f7836f01ce31b43db87bf0f7a28fc3e7877310321eac5dd8b73139209244bc8c8d1922322c36188c310fa14a413b846302421cfe19f806905fd0486090811d0e7e01b44958bc50ae6275a645c7ab079a0f2c0bc817b05a6322c19f82e90e7f324c2b989bf13ae23243a1805b0e7e1caa649c92b009e1cfe23e873e99231be43718c7f150a27f2647cc7f1255322e33d8c8b05fd323663a89189917066c5c64b2198fe1b8a4e4cbbb12ae253c4a885731641201e1b786f1100e0fbc4a68249071e1f144478bbb0e1627ac2e389ed0ae617ea1c7ca13071e0fc406f8912900f1bc41b783ef18da1edc51f87cf11162eec5b9870b0e1227242c8c87d04f628ec090836f16e62eec3788b3b079a0b5434888070b2220e42e74c8992961a1c639c00918e531664d4836f18da1edc51f8b7318ea26ba54acc5907d6259c1f88a950dcd321e00980110012218262cc9a912ba0fdc54a8c58990b004c008800910c5320e1588c638f421fea5bcc3ef12b92ae647483eb07de238455c83fd082a23f437c87150d1619ec34d8a4711f12ae647183ef11c20dbc4798a5f0f6e28fc5b988f9113e23dc542865b0ae623d4248850910fa09d45bc8ab90c811cc639889f111f626741ff8c6301ce294c50987e3174231c463ec91b07f22552631c73111f627c44b78c7d07ee318a640c2d3079531f639889c187ea25ba398c73106ce27044ca88e715e62504636833d0f6e284c13987e308a226641fe840b133e1c5c59385c718a2265a4e0c36707fe270463e8c8118da297c4a64c8187fe1edc5098a3f0fc62eec5b98c711393253c4a989c912a131f64708c7b98e21f8c630ca1314bd27061b389c107f23184636891318df037c1c94c6d81ce0e4a630c3ff0f6e284c51f87e317762dcc5d089151232245c4e4c573150927061ff836711e60fe446e80ed07261edc51f8b7318ea23e24dcc9c102b11cc639883f9137127063b88789093d26e63988c6d0e6226e463747a580021e9416b49b987fe1cc41fa8967120603840f889c517411cc663d8731120e26544e488e68e6326e447088f311ba1cc44e049b9937224044e4894c937331f463089b9122531f637c86e318fa31fe357860098fb27b44e4891698f731ec1fb895a98f731ec1fb88e298f70ffc1b786e707ee24f463887e1147e2eec63cc96918ef15cc4b54c758cb61b92639c011002620a2638c33d08a131be1fa88e298db0fd44ad4c67802600444c74c578026004441d4875802621d23d3c9330ae624d2398c3ff06de0cf422887e1147e25e43f187a711de227447588f70ae623d41d583a9025604a413b86f904961cac62b8742849703ac036847d00a6092c3984c578cf601a412682fe96f3222c37887090d16190c3018a60952b2cac5bc80e1152a31b402d812506de315c0aa876b147e09cc1f58bbb18a2319c4b84c6d824a0dbc02d8c5702aa26cc3b58a3f04e631ae5dd8c5118cf) (ReplayFast.packedGroup 6 0x18c268dc6970e2534663ff86090e55345e19d840d08a134563d187549a272b0c50f848504a62e5a688c4150e11343e256885a9a1b23644e78a889a170d0c0fa845887e7245c1f989509a1310ac1de4d0786fe21a2681c46708c6149267cc60919f1331e6558cdd151101de03b814f124a340c49888df198e24841b480e716e1331e1f589271a0e331c5b14d0792761be434386830c8e1f9c49b869b0e26175c49a4d058a321b52681c93111be1b84663c883144629bc663892707d6334c4904cc799a624846818cb9198d340e49d86f907ee1a1c34188ff0fce2e841fe8c3f126934060fa874294e729cc0ab4cff8d861bcc37a8833100932d651a8b6294e732d4157414f80ee053c4ca865511e61b844418a2314de29cc4b3836916ee0e4c4a680df19d70fe44894a7387d60fd41fb89a9129a29cc48948758b8e1c2a0d2c9d510e9053e03b814f0caa239c0d286db1106288c5378ceb11c60da45bb839311c203b41fc88dc99d70fac1fa88e919d223820d2c8fd0caa1b844418a6f034a238c1b48c29072106961f583f507ee1be447488e111ba19ec12681a5169b220c36d41a5867a23dc51187ad18e2116417f83fd034206945938ba711e9053e03b814f0caa1b845a6888312b629bc128881c969b0fac1fa83f713162504483823f867a07c4573414f829e1b744418a23169a039c0708ceb047e240a644c68719092d3636e888314de288c6448cd3047e240c65c895d07de2d3449e4c898dba220c51183eb07ea33ac65c8b4d1285015602a81ef02b12d3636e8879143e2b0c67e414f9912195407280d501c2039c370888310f2288c3d08ac3169a22b44af896312060fc41fc895d127a3364638833d0806053a5a6c6f9169a3392644c65519121be4370888314de334c43c8ac3143e1a2467e893c9913195437c83f507d61b8444188791446287c5618c89128633f6126859099130fd45a681f1174211641fe833d12ae254434187170bae32225a6c67b07ee0fd448e8ce318e20ff457a8b4c847f0fc41fc895d19d224f20a7cae703ea053c3aa82b1047e1c9a67dc3fd0e2933e6121861e99eb0dac1b6824f19e933de0f88b7a99eb1cac5bc4cf380aa07d40ac4cf186d20f32677c8330e5d33b61558019055d33ae6718ce519d310146384ce7807a00ec0ab4ce587d60fdc48444c7898e13142964ce387ea0fdc4804ce188de11c436a48338a4e132c294472f8e5e20cc2d3482d99aa1d1c3ac882d1072173c2848abb0a4e132c2d345938a1605f42d18cd50b25337e66a85ce99bb119c231852899b707b4201845299b30cec200845099af07b40e6815299ab142c2c6852699a7039c5294cd18a121434667cb4902612ae637881cd157133360e181c50e1507e661181f8999713bc276870699930dd412186090a46298265bc4850e4d01de03b8cb712711f9e49787e6996f24c446f8925196e248466486e50dce191432d893708f618143d38817145633123d3c5290a121e9a664c0e1198f0fdc47f4cb79262237c0738a530f7a28ac65b8a850dc624dc322847b0c0a3316581861c997f10143854cb79262237c0738a530f7e206449a8573172624ca4e6c47b0a511f9e0048013002220aa272c2a30c4104863c7828a80ef04843f389f111f626744c389cd12de32dc5038cbf136201dc19e8af312a901de07383690726284c3f187bf1032235c4f28b0908a207c41fe89ff12361c5c38a8b270bae177c34b869f13f20e3c04b85090d0e13fc03b84e5170d32fe4f2842b0e2e1c5434b89ff0bae2f9c1c74cb792de0da447d89f101ce32fc1c98a130fc632dc4d88405067a2e8463e4cc387f2246a65fc96f06d223ec4f880e70726284c3f18cbf136233062028450997f23ec4f88cb781ce0da41c983ef12aa092465b4cbd8c8a1afa55cc4190e15273647d89f107d60fd41fb89b112aa273448d44e588e613924dcc1770b8e167a3f3c9b9132a1f9c4b38369197a26a437283ef0c8a2534124865b13de0e4430287bd14562ae265ec99512ce0da465e825115560e4265ec9d515e6253463883fd080a27cc4f686f90e2e1a0c34385d710eb002443a4cb9880a2e823f3c8f30dca19141fa894d00b609344db83f5129a0cf415887410fce11644e4c1f107ee244a4dcc9c913721b94128864501ce32e432d899b08f6181465dc621109621245378819072a1b2c5c34cb986d231b465bc7bf0f7a28ac40c80e70b2132d613a811b078532164d38c84996720743dc8b8c9953294c2028ca899631efc3de88191456164262bc00918ad32be3de874104a2016c32b82b0995b1efc40c8b86995700f401d81548f3b1e741584b099612294a654caab08a531e6245868b0c7531de3d787bc98cf09245804b79881a103c3a149b9824227244dc895b18ce2de449e86e70dca0934322865b12da016c23d86050c4221243fb849f091a31e2633cc6715e624f419e824d18ed329e302864b0c3d31de4b4850912be22b402d865708f60ac43cc879f0e82287c56187f70fce14a429286210946116406a80e5098e182405284fd101f1ccc4074c6798ee191402d8c6715e624f263bcc770dc5319e19e824d1086319a4dcc9c913720fd437386e50c8a0fac4a1865b135e18141268c9b1356123402d8ca588f6328e24f8621193b2b0c3f94c9b8ae626b264cc817145618824dcc9c91932))) (q (q (ReplayFast.packedGroup 6 0x266c49283fd11ce0cd411e8cc512e6102c57a899e998b0a541e083bb058604d41c18061131d2f46656899d1766220c5378a23116a26341c9836506ce22344b98295198a239c0f88b7b08a6046c5e84cc586ce25cc14a8365116a26446d183fd077e0b0c229813900c607ac0f98bf506121d0a5d9ccad0db6267245bccad133a194c4cc8251124a095c4a0877f04b6186c45b81f103e6239c36d888310f2288c5378a1f158611441fe8bb3132e37dc4ca857b0b6a368c1c980cf0a8a11cc6624da386ca0d9c4b98d9d852a0eea5d9c575195a267432986db10f2287c5d983fd116a26344c88c25132a16d429f80cf1b3a368c5b84c258ca61b6c43c8a1f01da11ec59ecb3d16e12ece2838513132a03b44e648b7995a2b9c4ce477f995a267438e899f0cba1a241aa8c248c3732b44ce88b5131a180c36486050c12266c5d98653116e381c36d88831102288c53787f707260e4406b80df01d2186c393874d094601740f9877e916f32b44ce8653116e1c744cc899f0d362a642488bef03ba197412889249c0f1b2432a825116d61b6a5d9c4f9195a2674329860513361b240ee825104ae24945d989409c0b091c12d888d0e4e380e06b83929c030e4436486209bff32b436f899c9bfb091c3954dfb84ae07726fcc68907f537de0768b929beb09443124df38d2a184431e4df18d3637be38981e30e2937b632786da9bd72dcc13f86c90c5d37a65968de7942e1b7a6f2c8771705378e1b383909bc30d5435c4ddf84420e426eec7ff04421caa6edc1e708c137660448064906f20dc2e84dd784f609dc5174dd583c2050a6a8c125091a37542a786cb0d8e0eb46a886309bab209c41187cd0f5e0eb436486309b9f196c6e74dd38bb6158c2b4851b0286077c38b4dd186fa0dfc4c74dcf8d362bd45f786410c260cb414d4dcd8d96153a6e5c125091a2fea6e4c2af15260eba6e3c0d501ca1c9a6e2c0d10e55090e20484070f9a1e8415682af04a6090c1a18bc50eaa35041d64dc38bb615cc2b44dbf86ce288c53787cd1b7e11426e0c27317f5327630e8c9d093536fe1d482a3072136f613f8b6d092a18c25f5c47b17d536ee0f3816a9b731ebc40b4db782360efa6dac84d18f3171c63c4db3891a153a6d8c0df03e22ebe5d783989b5f1d543a18727111a034c1c94c4398860e426d6c6ad15b532ee23d8cba9b572c341cc4da9881a103c5444da7804a00c41644da58cbe1902319c2750c65368e4468b789b4302f40964d9f94260e626b7cd6f0aa13676593899e995b32b44cc4be5951622123a8c5690ace2f9436981e3187101c63a3875100e12f061b28bc09b2b1bb46ca4d9b8a12152a6ccc49b0c5a21343f84d978a2614f26cac6ef1511364e02584a09b23046c2b44d8f8096363619a82c29b171b1c3164d898c221b526c3c1070a8200a40b84d858b5e14fa6c1c84d0c5932ce0738cb2994f09446534d7f8c9218146bf4d818cbe1b9252ac36714a935fe40f882315861e243d78621093e0a943184d7d8a12149c2a58d7b943e207a656c6e5176a2654373847b0afe239c3228cad07d619844ad8cbb124932b665686e49aef039c4614d7395aa1492656cbbf132e2ed44ca85090c8a262c6bb899b0cbe1b9c492857f08f6239c65d895b195a0fd44838941049a35ca6bbcd770dee2ed44ca8bbf132e191433d848d0a12181423d8bcd0c3a210442482730fee153c2a5849b093e171c27c814d0bf215fc4734d779aee1eec4ca4d779aee262a65dc0e7197535e60eb85e89aef1b94373857f11ce1be45df89970b4216f4505890710361d2469c8661124929a653481529aeb29843db4cad87ee0fe44ad894104ae32b26b9cbbf132e14246b980e10a51282e2848521141535ce40d87491aea35cc4cd4d758cbe1b9c492857f1a72239a6b9c817145619143028a94995b32b440e454d8a9a2cac0a94d7186fa2ef269bc48d1a6d35be3fc88549adb1f942274b9d8cae016c1588b9d02ad31e663c87129087210c22c4d6b8da614fa6b4ca670725359e06781e702e93596196832f0e29358e1938d628037038c00d81590eda284c50f839500422e1a6acc25b0729006e00c801b1ab1358e11982de95970d7c5654d618dc6196c2494d5f80a228ba6aec0e103e2054c5a0876c9ab70d9c20583aa9683284c50f8b4096230e045884cbb84a232ec36486c71ab32c341ca4d578b8e079c2fd4cbb84a232ea6aac1d30285354e13f8b730c6635463d787c89a9f14f429f8d4d8066121a5cac5b31729352e2d485d70bf5013e02780dd02b13526362870896b730241dd83bd05322d6a696c67d1a59351e1bc83be8a1f143c2888a1a8b97153c2a885110e56172a6a2c383070a11aa2e5c7ff0b961d0a6a1c123023e28ba6a0c37106e61c9a5eec24d17b934de3288d410d921b1c5b98d370a95350613f863110ae21543e687f916e61b2c2a54c2b886a30aa69fc6cf0a812fa65f484a098f31a2c316470784e6222c2a58c790e0d34f62b986e29a7714a453481549a7303840f88b8c9a6f1fe43e54d3593fa2efc4fb4d3386f20e82698c37f06fa21b2697c50d0a5134b63038c949a4b1ed4385485d8806349422947a38f46217434840f9821603e44384d2b86ea18243ab4d2986ee14343ab4d2786320c441554d25837e0f32691c3110ff93486303861c9a3f1a343164d1d8d8e) (ReplayFast.packedGroup 6 0x13dc38d8a3913d227943238b2d0e3a2bc211cc67b096e025425c84f109ee0b3c3448c9f05c20b7c6b182391db62a744978edd152e269c27a84f707a61c644f4871d1dbd3b7627a84f70cc227941ee83d3134e1c6438e89e8953b13cc27b8a9d0c86278276dc67b1dba24bc7728dd71db53b9e04a808b09e213dc1b186bc9dcb24bc33d8ee51db7278454ec3dd07c2269c4b28ca7153a3b6a772c6450cb6279436d8879158632541f08e0712c93b7676e89e11dc719746eb4ee195e22cb276ecedd1dbf28e44f24edd8cf6191c36d887915862cb412b83e112c93b6e19e824905f53b661288ca71daf28b45a74ed584a22cd46534ed3841a16f42fe4ed19cd239e404b4ecf8ae61242766c9210caa25ba765c1cb02a53b265558a2695272a4c5b74ec784a225b23c2c78503ed3b16498865513e13b0e3dc81529d831b241d4474b8e4a1d2a75fc0e711f504860908b7896932d246d04b6b8db60d9c5b54ebd942e2b7a75dc36717752c0606f81f116013ae62bb84909d6f10541d44eb581d22232689c0e51a253ace26a854489b31af426c86b89d6328ac5964eaf84aa2232756c47b1c2d341e1be8d069d57020c4324ea98d063162608c51b18213a9e3ac876702613a9673483bb04760ca42204241849e09043954ea38c8218ec3098adb1bfe0a6a750c6051bce3252611cc2303ed3a7e3e183aa9adb1e6c6b64e9d96722dca4d1c6571345090e13f805b04863a726dec2510c0a0d9c13f83ad0f8a1f2456187410f5e36f43104c778c96181413f8bc318ee18c274ec27f00b61f343d08b73075e2db4157837104a60d0c19d8bc4831306242cf4e9b8b5e1be274cc06302d504ce00581329ac300346b04cd188ce3342463c00d118d2a062898a809d2f011c02486409baf13cc27b8640905b13b44164dbd8ca236f2423c65d108d35c601f8dd69a8700f46a14c2789da309a2c9c6f50b2535860078d708a1f119c2874cd1807a3342686c9e71a19053e150814e928f22944a34acd9caa2b325dec00d1779323e0248d6098df0da46374c4d86ea323a552c353189923b63248aa48b5316a4476475d80821d7207cc10f01f131ce4a58c728827264c209438f93ca0e3a6e8c37b1ba1124e0248492933b32b44ce4e8993d20024744475f97761f343af4c6398c612826dcc6050a12123423d86311b7214a274ac3e119593a4e24685090c0a192423d86211082212413987f71032153c24f85290236012c06781709d230414747c2690741361e0308d87028f2f440a34bd582062f52746c3ff08a5354613f8d509d1711fc12d86209aa319446a84bd997b2054a744c9e9002600444174e8793e2144c4fc4e858c0a192430f4d8b84e621346c5854e9d070e144364e81821a21b273fc42107020eea626c26718992a1e72a8a86892301242484e7d981230e404b4e7b9c4a01941644e7987020a4421883ba9cef1b4c2b14e758c0609d431f47318c921cc25dec00f177939ce24385429ce309cc2a54e6f83b61102736c51b027e15aa5dcc6490c0a2ee2735c8f30af223da734c3bf03be0eea733c1e30ad538d635f8e350d79399621a87149cc7211440a847b01c2385a366c54f0ff21b32730c0290585397e3fc88489adf12340928d6f0c59397638a87131cb7078c2f24d8d847a363272cc5171cae1b4c1d04e5784c209a423744db8a8214fc26d84869cab011402383be9ca707644514e51852210ec1dd4e4f8c42033c11e83a09c9b0b1401382ca8ceb19d436a4bbd87062ef2725c35300be392613382cc96ff0e0c5bf4d1d9a3a153a723c295077d076606581d89c8b0d943ab4e43844a0a1a720c40d0d1e1c2271fc61914c138f61308269105d38ee29f853d01fa11aa71cc42d0d3e1c5271bc4f709ea1c4a71ac6710ced38ce1f083eb133a10144d841d983b20512718c0e300a20562540c56d150138be30886950c8538b61c18297077d38ae03381729c5305bc01281729c4f0e0c2364cbb8cae32ea712c2c5015e0b2262bc0ed01be23ca5d2c385174924464888c569a4b2d8c2058d249a9f144c2b685b51a9d388e4f286870d060e3a514c4bb10a611b40228a2882871304008801308de11b442985db0ad6158c2ba81429c37004c70d4e21802200240894e1f8492248a70ec36703b9386e008800909820e2c6704e1981da2e9a70bc5290d8e1872704c6c91c121b7a30dc61b133138561b38dfa9c2709d41614d198c0e3462708c35b069a302404b8a7b82720f024c6c13d0ae229ea30dc61b195a267436f8cad0ca6267230dccad133a194c30d898b10f22b0c4418a6f07de250412b839107321b24076861f131a2652707c6df1c1b220c53783989c170aac577caef0dbd382650b861e9bff1a8c21687149b4721ec36e4cc5827205ca5e8c17503a605c2423c295059605d40b881d315951dfe29f853d019e11cc423461b8efe32b44ce86530c3637fc441887914de2b0c1cc8621019e03b406f8473132a239c4cc857b0b6a15124c6c67b0f751dfe656899d04ae25043bf898d132a2cfc4cc4bb38f1e1d0a59fc6890f7526365c180ed08f6220c43c8a6f143e2cfa45bc311061a18ba3bfc25712820944492825b048e08f4656899d0ca622d44c6899113361dfc45b8335176621dc4418a3f14462f4406b80df0e4e331422981eb03e61d54186887d0cba25cc14a82c4998b)) (q (ReplayFast.packedGroup 6 0x4e404b4f0780c238a40b88acf00620b0a32fc13d0ea21ba432f84929e0b1f3c59d4c419d0631044364f0388561c5a780cc3f071d3bfe24886429baf19746eb4e8181f63a0277ec6a10c22190a77dc6d1052a18fc7268e269df3012c24f4ef78b7e3bba77ac67b0c393bce14880969c4f0e147134eb39d661802778c0090022004c4294eef8022002400980149ddb00440098009107d3bae50b86209dd316fc2d78697071d3b9e34d8a9896330e0458c4ee58bb6144c2b685b5150215945d985fb018a06d40894ee38b7216ac1c74ee18c8a2fba76fc3810da93a0e1c18e8299131a0c6444edb808a01242b34ed397be1c5c38a85e31da31a7c04b4eb5808a3ad275bcd6505393ad602383c095ab23b456a89d49cfb24ec65d89f294cf299c4ea4e6393da16f44894e37940216f448e4e2187f2253270dc1cb02ad384613a83fd078133ae675894c9baf1a6c3204dd58b6a2bda6bbc4990c3d353632b8649126d33de28a87e69983016c5ed4ca584ae094448f4c4f9baa158a027c04f1da12b160278ac4988f013c7084c1d809e38820a1c04f028530260278e1a9807013c73e4751809e1d42423c04f108d2d6e0278b5a9597013c5654009809e0022008c04f002104ce0278132918f013c4634013809e004a5fec04f18112b3e0278ace97bf013c6014437809e10da217c04f085d2c3e0278b0e86b3013c1ac4acd809e2b321b0c04f06c1298e0278a628847013c2114097809e025a507c04f141d2f7628c859e976714f4019853e973716bc2df838e95ef14f429f8af71a992cd605880b705952bbe32f86e8952f1dcc0aa41898a32062253fccbb13d529161f7895494870f9c4ce4a2f903629bc63649e9973618824f2c9f10b82246a4f0c5c10b5e16fc48849dd880a114a4ecc381077d275623d8b86934f0ffc228499381da294a4b2c3811711252e08d83c08f1704946bb425d80021e2c12e492f891a152a478c221145d1ee675a839889ef2ecc14544f18a2e11ba1abc0cf1a650a6e304822a819705543dc8bc2812708cc14d408b83ce01da027c0930116269c4ee804f11e215fc065404f812613dc278804f0116269c35b865b13c227745df89d9091a198449786bb06ae252c12686050c8a016c5da8ca513a9022e049804f09e213dc04586610d6d022e2228093125e022c3738965132627724dac48d1afe152a4c9c093176a15fc4ea8cbb11e1025608d85508117013c04a808b09e213dc35d83f506c513ce627881c8973371c3aa44b7826a0efa257c2490731024e049804f09e213dc35b409393ca024c4ee84f1009e13dc35d83350c8a12dc25c84af1c6e27a438e86db1106288c66084130f7627541f3891109e616841f08bdf12c913ce278804f09ee13cc35d497d9106288c22844f5867a2dba279c4f109ea0cd422c81e70bf9139e13f83ae8127013c27884f7134e024c497835d0d75024e04989e484730dbc75b4093934e191436f888314de13c402784f70d760d5c4a584b7097212bc1f5896516ee0f74209404f8472024c279804f134e1a244a5824d13ca277419e86450cf613c427a84e711e220944ea85b50af617e2273c64500b62bbc4d1404f8472191404989e509e619ec4da84e7096e12e427884f5095e327c126882513aa27747698d4f0b6a24444ec85f90bfa15ec0f386df11e2220c43c805b0e921e8456189a302ae013c67c8337067e350a412c47b188e1b7a11cc09313ca13cc11c86550cf613c427b86bd066a0d5c4a5824d104a37a44f048258caa375c2aac2751c1508e6279868905423b9a065c2131839024e27982a1047219ec25b809501261a244a586e50c8a196c71b882501960de437383e107d6110453c83bb053a003c11a822d0daa0e842aa85310a3d032e4f0824d0dae0a844b28ca71096288c53787a116ee267406583fd0842269c19e82b1089e016c0f389dd11e215fc60e40cb870212dc04a809307ae0f9c0c880cb001e0a741e148258cb625f44f0894b132620941f5833d134d264e4b283671da920964be8bdd12951c6e302848d148a23b2279c689125e28e44f2894b0cf613c427b84f3134e0d7435e865d13c21c6c4c983eb12ca095c1b48b35165913ce54b8a3913ca252c33d8a4309e620944b24a439c6e27a2412c25704ea1c7454e89e10cba0a545fe897d066a29fa279ca43088a09d433d84f3096e12e427a84af0c8a197415b89e10e363b6c4c9897d06f20a341d083f7019e38dc48889e919ee209407e8e6d13aa36e44ec4cf78e3a044408289d511e2398c3f28cb8948712dc25c84af17fa0cd41598e3719ee290c1fb891099ef13cc04a84f70da20de41be863b053d290e4f4871d088a09d404a809307420f84067899308821014521897d052a0a341de89e1023603143238825020a33dc4784a4386de290a76ec36708160ea254bc94b1dc6278438d8a969d633ac43de4a9d8c8e3b8254bc993152e3b8c4f0867b153a259451c89e51db625f41bc8e3713d2025404986fb08820eea76dc6471326269c04a809309ea13dc1d1836f07fe10fc38c89e90de21c7436d8877110621e43e78a2315860f2c22882e716592bc60f88bc8953b181412b86491dae187a54bc9931dc62784302867b09e213dc54b864507d625941b48257166a187a38dc67b07ba0f844d3896504ae1c6c4be8de30f7a28ac742471b89ea) (q (ReplayFast.packedGroup 6 0x2b0c3988adf04ea11cc1e083f707c22d9c5d14b4595ca2d1407a8d8d820a00525a2c379168a3a3c00a4875935a264c4fe8893074625ac43a811b027a04e40b28d8c9f032b2c1614f7f88a611440518339184536364fa89ad13fe1c744b586dd110629bc43b884d04e6233c46689c305421934246854f0d8e18c413a8acb058608f45a78f19133222de1f3891690eb27fc4fe8875116d03fe07f8f7e916f22dc0b489f513fe1c7436e8883144621dc42688cd13860a841d185810c9a1234081810701ee0f8c48b80150c663c641468d8d08a122de4fa89ff0e3a1b7444087f7110629bc5118877109a1f3c46689c313b60a841d185810c9a12340c1891701ae0f8c2e485cd1e3218cc229845103ce07cc0b5804b0942127c2628021179618c445b8f67844224aa319c3fd0e0a18cc1e04f198e3a035c36e888314de21dc445884d0732077407486c50d920dac7208631149f1c9c3c6828687c7222c1f141838a42233c46689c30292065c0c189990de210141b48b4f079a294c1e582231e3121d638e86dd10f2287c4418a6f144621dc445884d119e23344ed89fd0ae22b944f684930c9a3d9c0678a5313320e0458b89650866025c1fe809910ea149c294883308fa293c48b80d70b46114c2288801179607ac45b836b1255293e5278f7f81e600527b3cae5168a0054030816b03ce27744cc896507fa114a7afc26104d221c2708c26104d2214a6b1c10507410f8e139884d0a961b0c363870b1c2218c20c3c06101fe3cdc0b581fb012d060e0818f37162e061c0c18433012d060e1c08f3715a23ad41e08e6703f6060c0b583d707c6018425e8d6290e711bc4394f3780c608140b54a4f81fe293a5a2c38516893bce5a18c010db936ee0678dba9ccf3ad477983c090eb141c36188750ad535fe36087030c5d32fe3788cbe949f04f472a83bd077e3cdc5a2828d065a05ac030806308de399c04b4893940226b47af8f670aee27d42be89ed0a12264c4fe848d126a19441fa89511126181423d824d1afe18842a588410dfa360a449c9351ebe3d9c1fa8951067a1b5c1f0899d07ee245c4c989fd0aee27d4328857d13da3dfc2d185a511263e04699489393fa123449a8651047a293c44987f917f6046c590ca791642351a527c4050de223344e189db1c821c2c38485cd0d1a2a240f9860508f6115452786209eff3d9c7af857713ea15f44f68509126a264c4fe86511efe3e06067815f1a8e09d46dc4f7f926a1944699823d1ae7181423d8d730c413d9e49a899313fa3d7c4ff871d0c9e3d9c3704f7d99d23dee1f089989ebf3d7c4c9896b140227fc2be89ed0aee27d4284893513fa3dec4ce86f106d209443028d759aea2d3a7bdc9350aee27d42be89ed0a120f9c48b8dab81da36aa7bcc47b1afd2b1e5098a1f158d3dde4fc857d13d53dce22884530686308a7afcf5f1359336666c8f6e9ebf264c4b58a0113b6270c46689350e3a2d8c4418a2314de3dcc48b80d70482345c7af4f73940225ac5b188830f42288c49a89fd0c9e23344ed8149032e3dcc7bac3f912a13dce38e833d18e209247b28d17081e0ac47b8c09d18453366378836913ba336442e8c23080a028c2284f6f87ce26627a1c03d008215427a0c687190d264e4c983791caa3d0414a8f431a8d3db614a8d47026a04f41bc8e69077639541d083e104c209a42208f6b88e23da61988efe9e8326b47a08a01126a2d8c7a08a010e3a264c7b3c88314463d661fa83e11eb225427b2c33d08b13d267a483a09ec3046c5a14f5999d226624c9c9ad1eb20a547a0896b1402233c38e86dd110629bc7b089171ec604f42b889d913da264c4cc4f619e82280438e86dd1106288c4678f591ec23d8e2488f449ec30a5409e8ba51e5238b41fe801508a603fc0308dba9a2b345416b4f19803a3c627acc9ad1e8225ac50089db1386233449a871d0dba220c5118a6f1a2e3d6448b80d704823d7e7ad8aeb08a63d761a18b789eb707ac0f98742848309043dc40d786da035c5b84f5994021c7436e8883144624d468b88770f9e23344ed8149032e0f9c4cc83690de210144ee885d08a2028c6114f578016000c00a40c39b4204b40618b709eab00f40208bfb11913d4e1b6812c8f731ee41c84f51867a382a7a7c5af0b7e14bc6c486d509820024009801108e13d36703861e9e77040c79d4f4b88da15aa7a4c08703aa05ac01380669e8f03d4082886c9e8b0a5432e863f0da20efc7a1ce6902ca3c5a7a0cc7513fd36ae128847b1b553cfe44a888f14de2b0c7004aab95562d3a79bc1631e6d3cf607980ff10a53cee07980ff10e1061e1c08135030d319e19e8c669e7309245a78aab19d10ee614c83b89e6f08145664b458a3604fc0668b451cd93cd6130826910d93cce1d0826909b53cc614a83790c2609847524f118c263c42797c0fd02223382796c49f01420172795c25712a13c6e00480131e3513de01f84f69e530a541e04f2782722be2792c295188d3c8e076891a9e430a5462382ca9e3f083c0ff8096962304f45884de18cba378278ec5e10e253c6e008886e9e3302fc07841438012050a78bcacb14193c5646b83bf07823c1c74146a38d463bfa591caa506a62c8c4364f138d6e02de05b86b89e230a5c31f4f0f9caa2f7c5874f0d8112086a785c3fd0d16171c38c4f099caa2f7c1dd83bd0532) (ReplayFast.packedGroup 6 0x35620b4c16900c234c41d04d2f81b634ba78cc4ef09da1c3277bc3f712093b2663887e510f62cca65ac6831ddd0fce65a83f30dcd36ce3b2812e996b36cc4b580c307ea25444ff89ad126a260c2058cb5135a27fc38e8c7089cf0fdc48b43718e3a102c3278ded10ee220c27387a106e136ce0618983126a36cc4d64ec186fa11aa2bec4c90af93af6284850d025d39d640885249caf1a0c0d24dbf950a25b26d5c3f707f224f264fc683193d35262868be098ab09fc62a4d0f84fe08e25a4c30d062235241d44a419d92114a129c253169115f6687868087e7030c1f98a410afa260c49a891713fe19644d689c313b623344ff871d0dc2395c4414d538b5e3bda69bc27f177129061f980c3130624d44d689ed122e39d42bb89f50a1236ac4b58a41081631d44fe8d37091a194437e8d5306de3dea520c98313da15dc4fa85091b5625ac49a8a411b7d067e0cf8524948309fc20583e107ea26644a88c71148208e26d5c9351b5627b273ac93507e639d448b4e9d868607cc22b4e75935a030c4c188cd13fe1c7436e88831386276c72bc40b144631c44a88f9307ea25aa6fbc0ed144d37ae01e803f075d33b6017848687e7030c4d683f30aee27d44c18935081633b463a89fd1a6e123432886fd1aa60d9c6ee4ced99da37761fb896a99db260c49a8ced1b7f31d44fe43f3935a27fc38e80c3130624d436e88831446102c1f98dbf12d50fce0cb83f29b7f26b406189831b6727fc38e86dd1106102c6df4d8d89a2163468c4d67980a19445014ced8816306c51f87e118e23dd266cc481154e2d1626886248a930dbc37882391cea1d5a273c84d147e09fc3278b4509ce3b042a44785847a18821f9cc7107e50dce1bd86d486e3213451f840b04fe2dcc5a284e71bd60dc41b981cd0d1e04bc3b187670f0a1c9a5e5c3a9075604a46b84b918d1609d43204b49890a18825a2ca3f11163a72571c40b080a25ca43fcb8308f63af243ac47b15bd1e163ac834319d91d4613f8f508cbf136c01a854081e30e64745836b06da03c2061c0c3140110c612b8398818721d466c86eb018507ee1bc84f103f61312061c9ad01860de466c88750862010c030806309e2197c7cd8295161e351c734804f026a025c7988f6a89e3018402181090742098427884da8cbf21d421884930ea2012c4ff89fd13da27d438e8647091a11ec36c849f0c671e2443f443181860de466c887503f6131421882951d6a39a478b44c5821205c41d08e91008a098472b846b0a8110c6249887519b2030c0fd875113fe27f44f689f50e3a193424686d910ee09cc5fd811b02e22b946c641fb81ea04d40b840c390ea33640618aef0746270c466896b13fa197c4fa81fb009610c410289ec8863123432481490a1211ec749849f048e096c3f887f304e6287c5fd854b0a52073405e8b4883f721d466c80c312d607ec102c66114f907ee4f68aef0cbe27d44fe8e93047a095c4a881838cc22b8a07fc6611f51030e66c8875135a27fc4b580c316c6233c794818313ea0a544d6871d110621e45118a6f143e03fc48b8df713da081409a81390862079c0ba80cf020e0e640fd8014886327742298b91133108165a2817281ff233c07f81391e2d060e14a88cf00c2018c0c181350272005404b8f6916fd060e71683bf070a0052061c96b0186245c4fe89ff135a23344e189db19b20a8443a8f8b13ea2d8c44087f710ee213438e80d7074619342468fa11e3217240c1804b093e12842628021179618b4318868d1bb9060e38e8fa1091a19345b18883144621dc13981830236153c6c586cb0e0a20046b384528307220c5118877109a18cc5ab8172818721d466c8f8b13ea27f44ff896b135a2d8c43b88830f9e09cc53780c303062f5408d85071b65030e43a8f8b13ea030c4fe41fb91263caa061c87519b226b44ff896b13da3eac2e6850916c622043fb8883144621dc4268273032e1c741d181490c9a12342a7811b0c6603fc02584a108a6030c05287650f0903fe467817102e6033c07f81e7040a07ec6548ad1012e10c44cc4fab8e3a3e86326848d1f413da63098f6897230e045c84f29852a04f43a88ba51e522b94783846c9f532b2c1654fa7808605c27d2c48d0aa12d164ec8b4507813e867d086d89f4711ec12b87389d6b0114023808d011e3ad44ec84409f430f8c43b4d7586d235d266cccd910ea1b9a7cfc23d1d250f8e139809507c53e76283854a9eb30f9449e4751827a1d4266cc9ad13fe336438e8935196a3d6266cc9ff12d626b438e8935166626b44ff871d126a23344e189db029221dc44187cf144629bc7018cd9122d3e6e1bc813d1f121d447168f9981ea04142364f97859e08ea7cac379027a3e247168f469f27288c5378e029f230fd44a84f8f87c225aa701cf5d048309041b68e029ebb345c7ad84531eba11627c6c33d12813e2e09e84930ea13e2609e8f8782e205bc0568acc9f0b294c4c547b58f6a1b827c1c75b0fa5389e3698e2717312aae55589dc90eb21d45004f0d8a2202f42a7489384be0b0c1a48353012d21d643a8a3911252d160ea8f0d0881264e14882c290eb224c43a8379132604d40af8ba30741264e43a89ad13262d144494ba384c209a400a4b4586f227fc38e89fd092619345a289f50b02123408483a1047a0984134801515421b6443b8879109a))))) (q (q (q (ReplayFast.packedGroup 6 0xcf41fb891b0cae11ec4f188d5139627e428484550c4234b431286c90d8219fc1f0899d1f36204440d87cf1116288c59d87090e163a7418a8c269f37195c23d86210b22149407580d90b46346222ac84b1092288c40c84550a52068c2924f998aea3e5268fc3790aea04f47c48d1f15ca3e627c0c5a5090214923fac1f30fe93d9e3788f0587c22672694c0a7013e128268fc3790aea04f47c48b991d6a2b9408280f508dd04b61bc8d1f02591c0e381862c9a3f193436c88791586287c6948d1f074134a611e88749a3f033c5c947f586821152096c64d0db221dc1398f5511163c6443c8ac31106288c1f089bf07ee0fd44cb860508f62b7c4768915129e1bc46948259048a0bcc720872b1eb61152054c47b0c9218144f189cb0a12123405483a1047a18846b988410b4a168c4268d1f100502a60678f47172636e410f8811050e222c720406b891a14241d1827311160f8c2a787091c8217242e6812d0d1a1d8c3b3876510061d647ad806b09f611d402c80a10fea02a276ec64d0ca224e2760c57518593abe284892e9bb30de414a8e6907763ad432e8f17159639341f08dd908810d5e1df832d04ea0a746dc822d06ad3a9e5df88f5091a39be7bc8bfa9b7319246dc4d8f818e0f5a6c3cf3512713616302864b192935a66b4826504c209a44144d69923e09ac131882a938b1bec2228521138935260fa87549a4b0b3c7824cf3807a3a9a5a2c51b027e159233bc65d0ced2c7e02d8ad78cb20ac24e2cb1f168a33cc6928ad7147224d407081f107ea254419e89c5089d34962738b4499e72d1458f89ff0e3a2d8c4418a2307ee0f8448b8cb9133133be361852899b333bc5e34b919cd23e02066c379074209a41308f35188204fc28d8ba5019a0cb47374b8d88d2118c3114b6b867a268a5a2c6cd12d506262d88188963f030c47b4ad7880a3a523bdc40507c2239a366c9ad13da1b3406188f70ef60fe41f28c5f133220d447b8cd30f7e1dcc0738b8c8ef723dc4a8877b18be2a4e51c8935049232ca41aca3912691dee47b80e7032e0f9c4cc8cd30de210141b487b70f7e1cf43e7877310321f9459d83cd05a223344ed8a39126a0cf4679844f03da1cd43ac88350ef62b5c549852695af142c286817e957332ec49a4a939066163c2d34a839eea245a478cc6d1d5e2072366c6cd13fd217636589d48eaf0db46a446cd81861c7447b89db138623344f680e70dba220c43c8a2314de1d2450f8cd313322dc41cc86cb170e008444683e718be114c5758159013e2de2315c1591b1e115a00cc09f003236ba2c0c88d0721132e233846313762e1c475420589962d1205ec01d110a02f410240c3818628022bbc0f5020a20ba278c0db1ad234ba23ccad71bc50fce02c8d7084372a4c5b9420588a2114c43e80a3061a23c2061c3f30aee030c10289fe8187030c4c183f30b0225ac1f0899906de26b42bb810908161c7423c821b0c5613c40ba817103ce046c541462b919e042472c837f06fa361c00a44798e3a0fdc1f0810907ea254448b8999081615c44fa849108f227f4378865d0dba21dc51f888b04722e4438444798e3a0dbc378840b119a270c4ed864d0dc221dc4418a3f0f9e222c511823914762cec1e6885d1c821c2422884530506046c094866d05d20b9c0be81990682079c0b5892b1512012c23c80228b0315dc1f9820513fe030c4c189ad0aee1b344cc86f10b0218ac4d689ff0e3a15dc0618983081623344ed8149032e2c7c1fc89f512a21b7469288830b9a288c7bf46cd93fe26b4061898307ce18ae48b86530e3a0d9c20586db16d621dc4418a3f144629bc4428edd08a2114c1c980bd04420c340f580a301d224aa2c0c71d06ce102c2b886dd13ea21dc4418a3f144629bc4428edd025204ac5b8845108a6378c00e830d01463d9a2bbc3f30aee1bac4f689ad01860fcc4ff858112d6260c1f0899906de1bc438e840b119a270c4ed82a10dba21dc43c8a3f1116287c5618ab9047228ec69287090a8e142409482750b921a2c18c84910eae18ac113866b13fa0a24320878d0c8a200c3938833003a33622c0cd8513fd15de4d680c3130616042bb89f51d8225ac1f0899907ee1b3448b4f8b86fe03d41d046cd86de1bc44f68509081623344e189db08f631d44fe848d0c92181443587570d9a03ac3e287f3025602845a54549947e1522760c9ed0b0215dc4fa850907e6030c4c183671b0227f476089990de23e2c48b80ed07261edc3028a609f170fe44a8860504ae35d2760c98306ce27b42bb89f507ce245c07683931b671efc40c8b928b0327fc6d985470b0136ce4d680c31b0a25ac7bd8ab98e3a260c36e8883144621dc44587cf147e102c46689db02921bc41b7823914761c2455c831907ee245c22983cd1eb605ec6d94d85935a1c744f680c313061b7443b8a3f081623344ed814906ce221476e86dd1106288c228845316e20c3405181c101da308a31cc5151b09179e3298b46898b042427884c50a2e3cca10dc1090a262c7c2a0853f0b5e3b042f38c111ed60df473b85651db611ac0b0826904360b0c249863905993dae27884c48bcf075c2f34ec1821205d40b7804300c213c409b8ec09c0b1d543a18e050f71086e0ba8bd10166086a7b4c33508a13d4603081709e5308841444d5981de12145868d309a93036c6a44d3181de) (ReplayFast.packedGroup 6 0x19247a94ba994722ea2121c65704852d2e6f58b4a9d2b118c74a402388fe008a6c6c1df1e912e4672a8b9088d311a46c64ea18c963a822bec4e90af934662348d189d33000c783404f9caa013a38dc6490e3513c61b684f0830f000c0c34c558c963152449c00d112536f62d98eb29acf19446de4d53841e3a6209dc575027533b61508d66991f16d46a943b987020ee226fcecf191d0c9e26f8cec81270c9c0494d0786f2341a7dfc06305853d661f08f58938327044aa40db81b63dc61b68392999303b41c9840b080a25cc458897712f62de43dc888d04aa33224a3c0ed14de0e4c1b6836b0732103c2068f71128e09547dbc3e5123d3dc67c9824907ca25125a6cf93169905060228141012d3cfe2d2806f03593a9e0f984589d2b1ee47d78392946f07c451b4d5d83e203840a94ca190ee220c51f8a2314de356c2298a271942378a66bccd719aa331a6a4c6ed0dde33663618cd8807700ec7b84d1381ce26045c9881b14de334c40e8cad04ae33261f2893e97e336cc5134bc187ce2452534c1f101c229a45c9475f86de1d7a339c6730c2d203e284847b0c0a202c3d380cf10821e14699435794720d5a405c509172620443d3c48d04e62fc45e0478983da35222a4c36718d90d5e1ab89c50a921e2449080e70f4e1efc3de8819145611ec4ea8b930a0e24cc2b98d3d191e19142b38b97023632946ae85908f4f334c40e8cad07ca32923c4c6e706ae27141fb88ff0a9215cc499847b03e203843d3881b0e92054c08d812512460de463a83bf126e1dc613a8db88cd316f4045454986ae152446f459187f223fa1abc59119760d5a2c8c357138a203c6898cad080a1bc44b188ad12be16446d586691205164620286f108f6195c02d833d049a268c3cb87990f3e1e6c50f8ac30fee1f942c886250946113c6648dc70cfe07d440584fc8cd311ec32b805b088a065c0708d3907f61dac3b6877105ca1f3c50f8ac30f1214a42c9819f09461b2c2be86690795344e23d865707ce240c0708d390eda287c5618c938a5a2bfc70b480f87c232b4202880f06de101423d8c930cae016c1fb8ce3067a2dbc4d189190f2e2a1451f857317762452407c65707ee0fd46898905121622844808bbf101e2452689c47b0cae038469c876d143e2b0c5c98b97177e291a649c40b03e2038469c876b0eda1dbc51f8a1f15861f9411c85910546113a407c47b00b60cf412689a31926325c3cc87e50ff6206c4258d13089e128c55d86210c4a07d426484fd01aa18244074357938a2e2c1ab4df588f60cf44d1867f089e01640e08c23151203b47e1463b87ce24121abc63b06ad1c1e2dc8be68c7723bc475889d138a1484614865708f63cfc59b8e950f6e1efc3de88190e8228ac6fa86210c061b24363860511f22a1432d8ecf0ae613c42928d590c7e18ec47a8d8d04ea1a2c38382ab08921c3a74ac399169e315c7df8cac86af15241ab4b5f87ea254a3bdc33d049a086c1b78e948a932e2c4e24357938a238c1f088e707ee23741fa88e1067a1dec47788eb0cae11ec1ab88e5049a2dbc47c8a850cb63b3c2b988f50a120dbc2a4844f03e607ac5af867b0c4a21044258a3f0f5a2f2c03682fe96bf1be42dc85ab0bea2d7c78d45498fc215243f14b6f8c0a0cf412689e916dd0d5e4718c751f6e0de447c8bbf1d4e23d408d83569f87168c2954fc18b5624427dfc3e711b93ef61f389029f7717343a14fb9838a308a7dbcfb71716238a7dbcb8b14f223e408d8ea69a0307b46804c938ede1e6c6494fb58b9204ba67aca2319e93ece1e5822505113ec623184690c3913ce2798c6c9f5f00844464cf594de342c6368cf5103932860e080bc804701b412c8051004632827d4c37907760efc73480c51e6a0f841fb8441022a0c8c012c025058531065bf8c409ea711ec30287d115863d4c1e54f9b9c463e561c785b90df1369e14a865d11ae369c74183bf1cd2057478b4f639d5e1bf43164ea592720de41fa8955049a148475283a107c20fdc48d88d708f6195c7cd8f95092227e42848f6305320a5c531826f004e05d27cdc9390cae11ec1bc83f512aa09342908ea507c20fdc48d8575092227e42848f9b1ec7351c1dd8e69026a11047b1869d0c86180c31086f9109219ec40c8bcd153e069c2924f9b8aea27e449c865708f60de41fa8955049a14841d088d705320a5c531826f000a009c0b5811b0272025c2818f630bfa1be42e3867b1686397c3124f638b7216ac1c7851f1b113a967a3839f052e184c7524ba98cba0fd41f080f51e8e0e747d4828f04760b146f98ba89a4b3d1c30980cf1e8e0e745c9828f04763494408419f8c3a385c36486c7033e0f32722ca1f0a122aec72285c90a4a03ac06c85a51a313d4e47682ed0c4139165618a1f0a1239147cd47918aea3d8a381c605091a14241d1884d111629847a987311c820dac3b38791050d0f8e360884d0e060f8a7d6c64914052f0642686050e622f045304fab91ae04f45cc8f1515ca146c237829114c638a2594c5cd0b9214244018c270ec602846d08b290fe53d4e28483a304e60f8c5308bfb0b9a3d4a752c3791d493ea63098e9119c13e6e2848abb0a4a033c07580d90b4a168c1d08d190f0911564e28455088a1bec5c58a031f333db41f08f311e8d3a961f08ea488ab27145c58a0312723e641fa8955049a)) (q (ReplayFast.packedGroup 6 0x1ef45158a948ecb1bc46ba4753969e0e6439dc99d01da120e1f3891a87e70fcc158833d068634521f9c05307e512066ba85070efd0c763438ea885030c9c0dd42418f9e213444583cb1772390472141a1863a01ac0d088df05021baa0d0c8e305020d5c47981a10b6a23da0d0c9bd054230a447788eb113a1be433d8ca71db2212c4738a2314de1eb41f383e5073223744708241067a1cfc17f8b790342113a140c3571cd501ae1c6806b0df61114140848313e20424240466b80c2136a2f9c3f51299120e18e82808903030c2bd85b50c72388c37c431d8df611145c580c285030e3403588f311f62ed447b424b822203f443742278f220a54423819f80c6013a082c10101ea041447f883b0cba0a5479882611c4a013a0cec8a51a3e2322020c041007e18c20b4cded10f22b0c126887480d73f3c1ab896f00d60d5c18e8a03138a0fd44aa83e1133a0fdc48d8f6713c6272c46b88d511f61bec222819d127219747cc898706de05a419a8341089a0ce411387d30f8e28ec11c811b04ea0b14165839f1b0e018c0cf81bd0256025c4fc869d0aea1af460885f302dd067e3ac80830ece1e4c0cf422786de2cec1e682d305aa0ba40bd817902fa020c3a18a890f261cac2d2875301d61f143be81ae82d30d5c4e283e1133a111437d88fb140624e47cc898706de19741fa895507ee246c7b389e31396235c46a819b0fa61f543e787d10f8e1eac3f0888f147608e4227811b04ea079c0f5822705a20a0418c870f02d202ec0948d8713f215d45d4816e82d3046c4f189cb11aa23ec125823d04b20b2439381690ec605bc692812e84970be417d806f00da19f439587270ffe1d8c7da422783d63d6c3b2878f033f3af414482270eb5066e1b78b3b079a0b4416982d502f605e40be819f089e07cc7ad819b15121e3c395867f0ea6096417f87ab0f91067e1b78b3b05a60b443f087e5147e1d4c3c687930e4e020c075806d04b21214026873a833b0d5c50189c507ea25541f0899d07ee246c7b388fb0df61114150833d1d4a261c1b7835712aa0cf44f189cb11aa06743e987d70f9e1f443e388150e8a1f844478a3b047231a422781eb03e63d6c3ac80830eca20e44328ebd0eb6181c348870f033e05ec06c81291e7e12042d185ce833f3af46b880eb090a14a20cec35712aa09341b7833d13c6272c46a8b3b079a0b4416982d502f605e40be819f0d8e092c0f98f5b033206740cd8a890e56120c33f87a90a55092e4aa833d13c6272c22787e10fc61f9451f879b0472268c12583f2833f0dbc1e6817902f62cec1698357049a0cf44f189cb11aa19ac22781f3033d19ae1b789cb11aa1f843f18a3f14c228ec75e876304961c9a18ec35707ea25541f0899d07ee246c7b389e31396235447d831d130e0dbc302864908f63acc3e28a3b04720a14141866b0fa621143ad862111da142c28682590cfe2e7a335ceb30fc62cec1e6817b02f21ff422781f31eb619ac12c872a8ffb18141a082eb0eb223b43b388411d7a298218ec62706ae271437d844506f20c7449c8d1f13f23eb4246860508f6115450f8ac31c9e2e4a22ac84f103e3d8a18ec35707ea2554126864b0c0a2a541fa8955067a21044258a2507c226741fa8955067a0c743e783f712363d9c4f189cb11aa07ac0f986050c9609340cf86cb06ea0ddc22a466b8c0a067a18ec2d104fa1a3c18e4455849a1d0c39580eb090a01b41298a9f109219fc33e88191f862a220cfcb3b079a0b4416982d502f605f40cd87550e4e2a24241867f153d01ae1ab896f1f9e01ac4c3819f06ae0f844ce836f07ea25541fb891b1ece278c4e588d508aa16b43f087f508a611440f583390e6a020c41e88670f26173444a87cd0fb21d4a2e6c7090e161a44255866d0cd6173c59d85091f0516b61b78a3f0f9e222c11c8b3b0e120c6433687530d2213463ca886688ab0dbc67487e10fc628fc3e7888b0efa28ec11c8c6916760f34384870b039a09dc336817b02fa1a443fe885f10ce1694037872b0e6a03ac0f981ae833f0d5c1f0899d06de0fd44aa83f712363d9c4f188d50c0a3acc324847b0fc61f14447845308a228ec7208ccd1eb61d9475e8a61108223b41798620815316b41c7406b86ae23ec4b789c51f9e1bec22283791fa2267422a8f53138201ac09e8b891a8e0cb42208493027501ae1ab8a030de20de41d189f900d60a847d680a90e1629c475740a986ae11ec24685090de2278c4e588d511f6173405487e10fc61f3c139888b143e2b0c0cf8bfb1c821494268867d165102a61ab89e311aa114422987f506723d6c3aa878f015101ae1ab893918e21f8c3f0833d13f21bc44f189cb11aa3b7403583771d65115631384549fa30d5c1f0896e9f9f0d5c719896e9f9b0a541e14cf3838e03046794fcb8d8a332a478c40f01b603840f888f10ef22de403481a9035e06062d181809f9310147e3c3f7120d3a7e74f8d5c9f8b0f845714fb38a5a133c0d7414f83ce053a77bc009002633826cacef712b12a6e0e08ccd0d8a0eaa3a9c36f0de23ecc11c448183d612046ca8a890a161d4a240ca9b0e6a20f42408a889537142c23d852a8903173c2408a9a9f730f844ac4f5392360fdc4b74f4987ce3c1e1f289009d9f114c22880a31f71008e06e802288d313b42344d738c9235ca412c6531049013e1c0804e9d67) (ReplayFast.packedGroup 6 0x268a234c46907c211e41f38c5f126a25ac48b805b0e0111e60a485790b6a0f9c3dd8dd50a2e1454343868309823074004801310e511a61f08357126213444b3409580a610144ce8a390129093e2bc86ea812b02541f0824f08922a441ab89671262094432b805b07ce0ac43a58912849f02541f08a910df6111412786cd06ae0f9c69e89311226191402d81f108d20f944a6424f8eca3d6204ac09507c2112c12784791f6e0f9c02d8f070e03037c1288bae89a309442684479812a0f8412783570892112c380840b04ae13441f3873b00b62ebc06f8905070211e239dc9350af216d43dd8af70d0e1a0c67b447980b61dfc23c8baf01be243c48b873b040a24623bfc05b122a268c3a5c0df1b3e1e62268c93100b60f9c6d88912849f0d5c20589591242258c456896912ce25ac1c0873b040a25b204ac0951eb20f9c7db8f0700b609446d8409587c2102c04a892312b2095c02d8db10c7502561f083e70eca025449a865700b6317c234409587c21d2c12783810af216d41f387bb0dc6191404a88ff00b611a40f38c7e812b095c0f880df18ce0e643db809509a11d96490865700b611a41f381f11205093e1ab893112ce23144e989bb00b6093c3a9c3e712251d2e172893312d2291c19e8b0117811d1e2b58a750b3d02ae05581ba82830a8472382950cba04fc0a08d871c4911a612684688e77103420783fd091a016c32b80950ed61e5c3f8849f094211dc1e1834303ea29ca1e1c747101213f204ac3fd091a1814139884d177218b413a8705012a0f0a381c11101fa005224ec1f101be32a21f1c125147e09cc1f1424f83e2037c6d88bdb02b2093c24e457d81be230a295c1f101be290207dc0fb0a7d13c6302848089a3081451c8936893b1dbc44687e51eb911e66738b2b1e8511a619e884287c737345dd428b976638ea07dc53d176603ec23542058af22a120d0c327090e137418340538342014c37d844511f6030c2bd813b8b6a2bdc3dd85151c4501ae1a18ea6806b00d42354059891a09cc4268eaf0e0a18b2029c1a100d625bc37d844511f6030c4f883e31406014c49c865d11ae04ec4c3805904ae25543448ab71bc2140c27f86950d3a025c1c78a630b5617642fd83f90aea246c4fc80ed17e101660d088fb00d625bc37d8445018627c41f18053127204ec4c3840b1406197446b87530f6e28fc445887d04ea0a2c10286030d8237cc31e868b0d3a01643878a6309fe171c1c785ab0bf50fce35486f8840b0a2c03581a112de23ec37d8445018627c43a987b7147e0f8c02989390276261c6ad811b081621f413a87bd14561efc40c888b08f6280c32e86230cf60fcc4fc8df308d2081448d80ed15fa14aa234c8d70a0e1b0c2b285c70baa1774387838f15961a2c26c43f3834223ec035896f0df6111406189f107c6014c49c813b130e14245f882051e450a2e03581a112de27c447d86fb088a030c1f18053127204ec4c3840b0ea61edc51f887d04ea1efc40c888b08f6280c32e88d70aea27e4248850917e2190429280ed0d161a742d0891b14c60814360870f0b8e29ac37c4205834201ac4b78765148504ee501865d11ae369c3c88295108e3c54030813d026a1244788886c80b3235c34a869d14c63b8c3004053834201ac4b789f104a21d4c39e87e50f7a28ac3a087bf10321edc3e78a3f13c623544e5865708f62cdc31287a90d921b1c303860900a6261c205887d1ab609ec6fa895507ca26741e683cb0182071c1f94053834201ac4b788fb0df6111406189f10cae094423d87a90c12181c36386c90ea61ef451586250cf62cdc39e87e50e821efc40c87f70f6e222c13987cf07c6280c46b89e311aa272c1d1847908d204f402c895507ca267420283cd0276122c66186070d8e11ec12886570c4a03b40be817b0a5615f4102849d00a6346209dc8d717323b0409d84f10a360d6413a829705321be443682ad14c6025c2f6807314a1016623d8657067a268c155804b00b2048422781e702da033c29585a10c0217ec28185c70bba025c38783090d2213441454121881a0482278cb5d1c5e3e52234c6090c0e1b1c364847b0c4a278c46a88fb139627e45c984f10a4a3564076872b0e5a1684102846912361ffc3b38b430412162c6d085fb037a17a223cc8fb0cae094423d87a90c12181c36386c90ea61ef451586250e7a1f943df88190f6e09cc46a89cb0aea13c429485251ab227e4395872d040a11a442c876716861a046d0833d0396070422743e383420f8c4c386fb034201ac4b788fb13e2189c302877f0e96111406188d709263eb423d870308f227e412b813b12aa2b2c39d87b7144e03b4661473b834227c4344806b12de1bec22288fb0186102c51f888b1ab6046c2b485c70ffa1c3c36186f10e762c3451347fd8ad21a2c35d87d58bda1be23a5c445018627c42ba89f91f5a1c0e23d847917e2095c0768c7c87c71c0c0d088fb0efe0a84313806b13e225bc37d8445018623544e584931f5a11ec7d589f91d2612341f1825b048e1fc44088f2d1a5e1d2a381c1a111f61dfc15086050c4e01ac4f8896f0df6111406188d5139615d44fc8fad08f612341f187f11022210424f80a11a5e3a2c310805d048e1d2a1f1c48d0c0a09cc4268f63091a0f8c38147a98c4228b43a9477f834201ac4b789f11272094432586050ea6))) (q (q (ReplayFast.packedGroup 6 0x1e1443b88831116288c537877b11ba0fe447082570f0f3dfc22983910d8a33323bdcc570ef51e1632986da8e7b014c38e86fb088a0f841fa88e711c21cf436d888310f2288c561845119d2237c6ec88f90ea723b417988748e7b191c32a88f91bb2237a33bc3450f0e07da31dc0530e3a19545a640f18016000c4374059880a01644ca875300b20ff4205897f080a26541f08967081a103c0298381137623144e988f30e3a194c36d80f1110622044988a2314de1fdc4b28e051b3a27ac0f989ef08b212346944059881601645718fc512b218ec090c0530e3a309202cc053080a0ff438e867700b2256c30d890707f2250412b865308f6077436d86c91dd501661fe84050e7a19dc02c8fbd00a61c7432986db10f22b0c4418a6f024205a612b8f48824311ec700405980a61c7461280530e3a194c36d887712c622b423d8059124204847ac405987020ff44b28d9d12d225b430280588243014c38e86db1106288c03580530e3a1b6c43c8ac311061e84205824d067a05a431082ab0c12048233bc0530e3a0fdc1f08677120e1b7443c8a1f158622d44c883790ca6282c23d8b930b4a168c06780d901d634643c283a08e7b014c202871d11ce0f8447183e711ba315c39e477b80a61c7439ec65308f61b6c43c8a1f16791c0637d84450186271447940f180a61c7436d88791586220c5378a2304a2380c70380f107211b361288e070c4119de473899706f22e2227acd8310ed120e1d483ab050a0a0c5e24455849a13d20cdccf30355059e06f8a2682771dec4a840cd8d9e184c14540bf86f23234048832d191629e204ac1251185014e04a8053017e27fc2b6813a80a7014c04a80cd12de278c46a844513e2039c0b3819b133a1014378836919a61edc3df87bd0e7a1f3c40c8a2b0fca0f341e5845512aa0fe448d81f102f22f6c22780570616284222ac99d12de27c44f189cb05ca0b541fd819701ce095c23d89d50a5a1b1c28586230cfe1cba0cdc095019a25bc4f889e311aa272c02983e507ce255448d81f101ce095c23d8db107322d0402b87bf0f7a1db4447881914562754296885d172e1b0c363850b0b4a1924311867d1b522ab419c8d2319ae1c3a0b3c095019a25bc0298cbb13e1033604a89ff012a014c1fb891b03e20fd44aa8e33017e052437d8445050224e406685b50a2615b45408d4f0a7a2e541cf84b509fe13740b38afb01120d7c16686770d75033604a80531c660f844ce83f512aa0fdc48d81f1050224e437880bf13c623544e58149088a27c423d80e103360ce41a080cd0b4214b4408881b0f9e1e0451883751901066e070847b03e20a04378844f0fc21f8c3f287cf143e1dbc2948d5d02b21b2c02883cd1d660f2c0bc819b05a63342066c9f108f60f844ce86f107ee246c1fa89551c661bec37c867b1c461a0c28c85d50b3e05dc066898706de0f343e987d7102a21143a2852903521b1c1788622819b0de406686d51f520a5414686168503016c23c40bf812a27fc04a805313f202fc4b78455133a13c44f885b50de210142418b3f13f225bc4ce84f113e20da424888d713c62354222895507f6095c5a787b7147e1f3c5dd83cb079a261c16a82d302ee1b34501865d052a3c44320863f1d021a743678543141e0a02366c257169e1ef451586050c923a146ba8e8b0cfe143a278c50914ce334a22ac095017e25bc4fc845513e2014c04a83e507ce255448d825703e2037c6d883990f7e1ef43b98a2b02a604944c383810f7619ec71185150daa180c6bb862288ab014c04a850913aa206c537881d04ae0f944aa40bf812a27fc241809500a627e44f188d5139605241f0899d080a1bc422a83f507ee255448d81f109e2261c1b7812517922eec19c83410f8e1f2c3e9877316760f340ab815305a605e405f8d5e89e316d446b837909e239641d0854304d22f9c24344f1822203f46b0886c88ab0f844ce84050906025402989f913e20fdc48d80e114d22e4c08d81251036287c4c38a2306f2391c5d08a031f5a1814246845489070254029893900b6120c4ce840509e225bc598879d1b620cf463e44f180b60fd41fb8955123607c423c4483812a24e4029805b07c225bc5988db1090513464fa898307f22eec4a884818f8a095c5098de288d3198469e414f83e2037c5f240959472025454886cd177e025604a805308d226741ab814f089b1cec498414f89a2016c0a7896b04a21e746d8833d1505053e02d84d106ae1bc4234814f0e0215e42da820509e212040f381f1089a180427c87910f3b094432b879d0efd1e466df87650cae123463189a289031bc41ab87010af2081402d87910b6a016c128865708f212043028b3f12a51e4622284791b562cfc1fd470180b6259c4f589d313760da412886570efe1edc3df87bd0f9e1dcc3a083cb05620ab41858343089a08947188d4302ad053e02d84d106ae1bc4234814f0af216d438081e703e217ec2e3870b112a288c5378ce90eca1dfe1288b4e8ecb36ac48147018de21c0422944f192d227dc128865709e1053e0a48967093a0944731814f15551346268893500b60fdc62f84791f2113465da84d08e9724544828d5112311c062da85790fc21f94445876f0e1605642e380cf0bf22da431c84ff090e1eec34180088d9b0d5c4f644d186ae24c402d83f5129a272423cc33d1ada) (ReplayFast.packedGroup 6 0x114c22c8ce702b2103c206809f068a28443d9812112c5049e6a4882d0e15022e029871d0dba220c5378a23138a1484093808b05ca0fd40ce876519a60fe4483419d80a61c7436e8879143e220c3a48a2303e2038465c845319ce33744ad899119ea2492045c0530e3a05240ce808b11fe24942de840516ae01da045c0530e3a022c2028ce908a619a4480408b920e25042de808b1ec90676029871d03e232e422c8f8d1249049e029871d0dba220c53783e1024e067449081f7033f095c40e419d87ca0f84029871d0dba220c5378a2310ee222c6858d17033a3c642288453067a07b449e88a9128a13cc3a1419d80a61c7436e888307c2049c1f3890f1216228467a8902824f0f941f080530e3a1b744418749144607c4070845308b2339c0ac809f024e24844968946824f014c38e86dd11061d2407081f102b2288c22c8a6f067a0aa440e893c824303b474a8b3c80b3041409089131c42014c082812112260fdc4b388c513a6016438e82570ca61b6c43b88831116288c53787868243041447980590e02048402989bb118a274c38e8127129a0fd44b386530db60674650897e833b24c44e988c512ce065c029871d0db621dc441884d1116288c537845108a6079c0f981eb1866284418683110e121c3436286f11afe0e4c30d89ef019e089a093c053137623144e9871d024e259c12b819d11061e120ceca2314de114422987b906723d6a093c3e1132a049c4bf836f0de2014c38e86530db621dc44188790f9e16b45118ac31676114417382eb1d09049e4ca86f11262014c46289d30e3a1bec22283a306f2347c74889eb033a27bc32386db10ee220c093888b14463e8472087f50f1e3eea0cec3791c8e3cc409a8870824f222c42680530e3a39041208bb906ea0a1a090c053020a26ec46289d300b21c7432a863b0db6259c4418a2318e217ca082c19d02420164082812700a61c740d1878500a61c7443b8883147e222c5118deb1e32114422980a3033e2a6c3628bf3184507de2c8891e83470674090805900a61c743c280530e3a21dc51f888b1bd63c64029871d10ee220c51f888b1446114c54d8f7e833b048402c8105024e014c38e81a30f0a21dc4418a3f1116288c0ce41a382420164082812700a61c7432986db12fa21dc4418879110228fc4458a23143e2b0c3fb8deb1e32114c0d184c6833f028c3848ccd062219da0cec0530e3a3c646f5845108a607cc0f58b491421048602c8105024e014c38e81210f0a220c43c8a2314de287c561819f1b290486029871d02423ee44b986f1033a1c246d18890833b014c32981211f7225cc378848f12ee22c44bd80530e3a1b6c43b888310f2222c5118ac30fea1144229831103d61d640418755107221943a986910b9a2d1c1bb8375196d049e029871d0caa1b6c43b8883147e222c511812703ee014c38e86550db6220c511890507f231c449f412780a61c7432a86db10ee222c78c88791586220c511884d147e31c474e848f1bd60dc409387090e1a1b1436086ed0dde0eac1d48253039a09ec3ac80831072216c2e78bcb094a1a047d8412780a61c7432a86db10ee222c093819d0e15049e029871d0caa1b6c43b8a3f1bd6220c5118e9d11163c6443c8ac30d8a1b0437683ab0752094c13d82770d22219c432873503d6049c22b80010546118c310419d80a61c7432a86db10ee28fc6f5888314463a744458f1910f22b0c68b845303d61d6404187551072219434884a90956181c2e782530339123e090893f07ea25621b8c05306e2119440341f79bd6014c38e8f191a2e114c54d8f72833b35045e541058e7a014c02c87010e3a1e144418879144629bc50f8ac3020a0674090819f80a61c74329847b1a5e067c1fc890b114207da0cfce0104ae22a44a281f6833b014c38e865508f61b32096c0ed0731041643c8ac31106288c43b888b091e0674082892112060fe449e88af115a014c38e8f1908a2114c7bf8753037a33344b686f1052a3c5c0cf895a820b014c38e86fb088a0fdc47f8d1f020a04b448c410587ee23fc0828f6c833b123c44087f71106288c43b888b10f2067444087f710f22b0c50f8883144621dc44580530e3a25f4229847b00a622b438e8f1903ce07cc0f581a312d2131c2ba813d142205bc18880cf19de1c220cec0530e3a114422980530ca61c7478c8ac3143e1bec22281a3033a131c1f083f50f06347c48f44c783d607cc23d86530ea60ce47ad875d0e9e126c79683c301d6131a247c8831446014c38e848f0ef6240c1fc893d19d20f9c4ad477b87ee014c38e83f5120233a4392c3e1120d123e3bd88831446014c38e88ad10ee222c78c88810fee21e45618a1f109a25f4392833b08f6014c38e8e9d0caa114c7ae81eb0fda068c247849b093e0f0c15484c91049068e23d8b9303462a9a392c2a10dae189c33187248ef721dc426888b1106288c43c8ac30ef6014c38e8c710caa11ec1fa88a90f521e442a3813d00a61c7443b888b1e3222043fb88831446114c0f38f5d0fda123c77c81728f2322a43c847a9915215d43c8c3e10f0711ec78c8941128a253c3788e450e151dee31382a100a61c7436b866308a21c9619a86050caa23b443a867b0546312c35c41f788a2114c70080a3048e096c12b87250f061ec40fb808106891cf602980590e3a2274477873d11c6)) (q (ReplayFast.packedGroup 6 0x73e0f881cf07ce317a0e7cb271781047608e871483031a1c488411d964e101a00dc19b01ce0ff42908149023a142424b801b03e2112c1e381cf16e21b741b2888310f21f045378a1f09962cf441981811062169c2c6860d1de5073e00d81f503e2066c073811d0a12073c24b83fd13c6272c48d87170b8e0f9c4ce840119a60da43c487350f6e1efc5f087eb0f9e09cc40c8b43157620cc67f85a714c2163c1e8822908fa350a1e3c01b0896066c073811d08922dc41b383c68893006c0f8891b130e0ffc521401b823a066c1fe837700360f1c07385090e2e171c2a6811b077a039c1b28c6d17b61edc3df82731032366c20fc49515750f1e0cd80e707fa260c57a89850e0e16442d586f90cf61a24323893f0637095c17cce0903b90a6e61f84f28037066c08e837701ce14240e7849707fa261c18d84490e2e171c2a6811b023e2c644ce840119a60da43db87bf0f7a2f6c00d827310321eac5158d9b10660da44e589e307fa2bd4501860514c21bcc37a83c714362a2425682470136216c14d82f90c521a0430f431b9396066c08e837701ce14240e7849701160c6c3b6876f1426287c3f28c6d19a62aec22c8181061e1f6c20f431b9396278c0cd80e7023a14240e7849702a6056418d899d0802334c1b48b090f6e1efc00d8be1013e1f3c40c8d430e6a20cc67f8a610c1e08a4663858f07a10c6e08e819b01ce054c08d83771632261a08ec19b01ce0ff408e81f108960c6c59389f9122a2dc41b4840987ce265a18dc3fd0116047422581f503da066c07389ff138623344ed86dd16e221dc44188790d921b2c1b3836906d60db44268a6f0e92287c5c38761103a008418d83170e5a1d9c098815508c62bd44fe411d823a0ff425544078d2e129208ec11d07fa2c9c4ff88cf0336039c1c6844502921c5c38a8af51da617842f1869713fa3bbc34385010c6a2f3c0a9804b02360ef41c086770df20fec10c84e306b202e208ec3fd164e260c0cd8409080e0ff459388cf0e2e1c5457a85e30d161a7c4fe809701320472376c5490f6e09cc51f836718d51bae69c8934898f17845ee419b8336131c4b5819b098e0ff461f87150d2e1c1c64346778d0e170c37c466987ce240c6ae86358ee615664408b82898f131c2ac83fd0e2e171c31a8b4304e618ee43b8b648c6b0de41fe860d82360ef22acc55907c2173e57489828b9b1aa42ddc5850bf11646279871918b21a0c37c85a10bda160e5d3864516c115661fb83fd0e2e1c5461f85c707c213cc1ff812518a2241c41387491ab913ce34b870718b112e626084b8898f0ff42638a79023614242a38521029209041fb87171236171c2ac44c7898e0ff4284871707ee171c279855983e203842a644f3920a0ffc78244c787fa04944c382a915ea1c5c4c282f58b8e0bd4757419b87fa066c255c715094f1a5c4fa84a5987e1c1c77842418e2a1c5c12086e70dca17ac35386f8833712941fe8b2712d60ff4593819b044f0fdc62f419b87fa0ffc2008227094e0de461a8b2709561c5c38a8af51da61a5c4ed89350bc227f404c84b907ee193c34389170dbe1be407088830b421d243c0819b1ab912e60088ef689570de461a8b27077a36745bf811b027e338413483a1019e054c3b9888109532e0c4fe4227964e129c11389fe80eb0de41de813f00e9129e5938982894b0ff42528f8f13311296593896907c2265a1d3c573011614843758e7c83ef07dc51c83a6854713b415144978a8e3d545958caa839f073c22b41c383863b2a247cb931af63aba1d3cb270a420dc208ec5490f7e1dcc3db884d06ce039c5ed8153074e047423186c70c1a006c49544638c6a125c31744578386072c2a6437781ce15241bac1251d850dc64b48a7f12650d162848311824a1532129cc75140a1b945df864504a50bd62468f7885e315cc6e942a99472248a085ca0f0b76292a03acc3905420e3c6208d871596140403a805f074202e40858218854713ac6cd89d684f71c5c38a85df1da1094e40789fa8483160c373422794f21c5c2ac86e683ef2c9c4fc419f93f228e4499419d923a245c48c8ee7122906067d7881c824f3464310408b80a61c7436e8879143e220c5378a2310ee222c3e78181033a022c09084050de2334c66d8f1908a2114c38488ad12be1d940518311024e068c25c4121920e256c1fc881d04ae2502045c19d0302022c15080530e3a1b744418a23197204840fb895a833b06740cf83f71141067e029871d0dba220c5118181033a3f2422888771116114c05181ed19c60ce478c8879143e1f3c3c487eb033e089c25284a70b4e340a113cdc71f8e068e1ba82d31675067e78c8cdd024d06760c0808b0542014c38e86dd10f22b0c4418749144607c40708cb91aba114c22c8ce702b2264408d840f081a2b8c04f83791c8e28443a9899a830306041f080530e3a1b744418a6f1e92067c7de418187c20f1404582a100a61c7436e8879143e220c3c0874914de288c0f880e11aba0484229845919ce056408d83fd0816103c206809f033a0e047e681a3018207dc4b1875519e61ddc0c08c0e83ef014c38e86dd10f2287c0708cdd11061d240f88ce71446114c3c08a6f10ee222c6368fcb11e1068e07081a905ea0bc440e8a9d12d906762058cc912b10486029871d0dba21e450f88830e9229bc51181f101c2) (q (ReplayFast.packedGroup 6 0x4944ce836f1d3d04862ed8ee71a363e6c2d5849305e103561bb8158816f048448b812101aa02dc51c8ab8816f04840ce80d501ce066c2d085c30b621f0405b8eef039e346c38a81f7887a179205bc5b10b8627fc36f88cf1dde32d43228ed3039e02dc5b0419b82420354073852102920f9c4cc8cd306d21edc3df8a1304e6206443c84cb03360a8c4ff86df092e27d42848e3f1575066e0a48521024203541f3899919a61efc40c84cb0f6e1f3c1b486f901ce006c4ed84970cee1a0c1e68eef02ee131a0b4c43503ed048609080d502d2246c51c8cbb11fd05a606a8b65110629bc40e8cd302d2241a090c3e7033a035400d81210f6e1efc3de88191456066c5df83e7195a0da413987cf0b7a1be433d83f901ce28e42318ca50a12303c5c68833054612620cdc0e704ba066a24cc49714c20f2c1e6866f0b1e1cba24bc6f30dea33620cdc5bd0df214840a4819b0bae11d62e68712833719ec0cd8e2288c716f437c86830cee232c77884a517be175c1058a4a84bb151c2ed87130b7a1be4338867704ba002c001800d14521302090c38d19a604820cec0d50036022c23189050a921e2c3de8a2b033a245a231c0d50036111423a84970b8616c424c84630d2e346c72d87148933111423a838d0b62170c1f38c090d2e1a0c24c4497888a006c06a847507ce115c26880d5088a0e3424b44999a361c542f18a1d087e0c8c28286ba892f0f9c37c86770d06302478e85190bc2167c34f8717030a10fa23ec54908f328545b24475871a0aba231cc590f163bc2157c5bd0df20f9c33b8683055e30240fe85d708c630fa225cb270bb6112c0ea84638e260cc421f445786ce0da44b9441f883e27e2157c5bd0df20f9c33b86831812175c157444b8bb60abe535871281ab0354157896a85e314642f08746855f035448185bd0df222bc33b8683190e175c389825d8d3e1aa450785fc81ab0354273414b83aa10fa06ac3f701aa246c1fb88a1003628e447f805b177e31d448a891919c611e419e814a81ab03545b2887903da033c04583f716ca21e4561819d0a120de45b28879143e0e8411e847b104a2bfc292419d922a06742ed8d1b11da19ec12e86f883db2b0c50f81ec84bb16e47e040d581160fdc4828b6510f22b0c50f8883144621dc426890f1142242c00d82af122a067454c868b18aa181432381ed0c5e035407282850506371c3c4844f10ea1d4c12e42af87ee2d9443b8a3f00362eec1f0836f120d07b6329847b1925052e0fa805b0ca212340a584e917d20a8a0a5c48d0ca2016c04581ed08ae287c0a5827d055e1e5c3cf82730fee0bc20a5c48d0a12112c39a87f1107a09cc757854f0ba2052c66a44578ca21e643f982af04fa112e24f84a108ea0f0a224c8d704f72f7c13d444789be373c330869b1d2e2bd46d28a19052610dc6f8843e883f25bc3c58986880f15241d3c3670f6e2f6c51f837780ae014424142f183ce14242468eaf0a9e12842e3814b09f2303c2d085fc817f02fc14e41ab886a0eea0cfc6d71472067c49a84df05e101de2c285fa803706ac0cb8445074e107c00d83c51bf1006e045801b00ee06ac0f8841f12e20ddc4c4899f070201dc1fe84070779107e0d5808b00ee006c1fe83e1133e0ffc4c48a79080f046c53443a7835603840f8808b00ee142400d83fd0df216841d3897106ee2b1c5f089890eda0d943068d5c874f06ac070808b00ee006c1fe83e1133e0ffc4c48a7902360a6e6ae876d035f287c60741ab8036022c48e83f712e20f9c045801b133e13c403b413181ce0da45f0411d87ee247203bc08b003627ec08e897100ee0e9c50040778036022c503811d12e2039c0d5808b0036280408e897101ce01dc1d189cf13ce0ff437c85a10b7238dc2d58757158e07c4744876d0cca070c6ae811b02621d8c1de836518da2f843df850b0e8a20647d98802823b006c045811d1401026e07087490136056208ec01b011627ec5df8a070036022c1fb891d01c204740d5c67b0ca62acc0cdc6530dbe285c756411d8036022c1fb891d01c20f844cf81f10806100403b86f907ea16842dc85ab12ae3a24332819b023a05620cdc76b0eda1df450f81af0b2601bc0348d0c823b03841d1801b0116279c04d881b110614b424c86de813703840f887490f0235740d581af013633ca03bc08b003627ec5008bbf0036022c4c483ff133e0f844b8836718da284c43c807196ca281a00dc11d0a12151c00d83fd0dae066c073852102920a6c0f3844b00e207dc4ce836917c2168451c807683ef1c5c38a8b1903b207841f288a3028a003c19540718336006c08e829b0dda111c0fa81f101ce14241fe87170b8e115c24b86d7071a260c4bd8905187e07dc1f385bd07f230244ce86f9127e130c2008cd306d219ec3de8d5904ae1eac038429b8336047400d83fd0e2e171c28480e70dae153408d829b1632267466983690f6e1efc5ed82731032107c2a543c78d12254214dc11d0336039c28483fd0e2e171c2a681250e2a0a6c4c141f78b8e1c5460f8671130a1be42d0848d1af904761fe8715023a129c38a8717164e17840e78c5e80e301c417f41cf8d2e19dc777411d8336006c08e83fd0dae0e340e781f713e908a62de83fa839f2c9c36b899d19a61efc3b980e702b228e402d8934823b006c1fe819b039e04741f28a9312f1) (ReplayFast.packedGroup 6 0xdbc1ff8921048225aa127c56f0487144c57b4241829215e47728aef15ee25a44b68507024a2eec24689d084570fdc00d8445055e27b210cc95513fe006c0cb89e5130e11141f383f7033626744b789f907fe120475d41ed84ae378a0d7c2571d09067e2e3868b1add06764bf824f130505a61ba8a26827727c408d812513f23a1c2b68a588117096c6fe40778dbe29245dd405f8d4e1c4a01bc05f04ce00da00dc0770116006c09d8971029f039c085413b80ee022c00d83f7123a0476070810b8ca61b7c0f68878803701dc0458a07140201dc045801b021625c42908a391cf9042e63a86e504a628e45df8a050c8a1b0449d89fb091a016c23d849f0fe21fec3f9884d192e2b0c2728bb88037022c03b8a0100ee022c00d8989021625c43c589fb0a4234f43308e7c8217022c03b8a01011601dc4c48a391276042c4fd812514d20472085c08b00b6137c4e788db13ce236400d85731a7a2a143228a0508f6090c13f8b6f0ff6212c42b8957094623b462a84f90cf61a2c35d833506b237242ee8d90816f09e411540a991ae283c08580a91495026e53b86de80ef01dc63a809b00ee28e405b8ab912d502de04d8077027628e405b8197029207c400d8521022a046c6ae876f0fca113c49a833d1f2104ee09d8c7500ed04ee04d80b703e2053c09d8169126e25b47638cb282d305a44b5413b829e01dc04d83f513fa006c4c1813b126905a607081f10036270c4ed84071305053e51c80768137067c2a3814f013601dc36b80b7029228e40b4899d01c206742788920833f053c03b852114722efc1b8414f80ee31d403b809b177e02dc0cb8521029228e408a8241087a0fd46458145147a34ca08ac37914f20efc21d829d001e001c11681151a65026e03b80b7088a111c0a1809b03e2006c0a7819f1a2625620cfc12514d1053e070898113ae26fc4b489f7074e37da04dc445088e050c36b80e107c2267404d814f0552067669c876d143e2e4a0a7c01b06de049474f409b8292067c00d898113ee0dbc69c87c316e501d61bc8e5111ae204c1de87170e2a078434b809700ea179203bc0b700ee06bc0a787e30fca284c3b78d5d0236067404d8af5086a2664669896b06f2391c375419d80ee02dc0a787e50ede35740d788cf10f60a6c4c1869b1be2049436f89f50c8a3c744b08acb0d72136465a414f816e01dc0d780e103e2065c00d8521089e0cd44e189db119e053c04d8af50d362f7c38980990b8e0ebc37c86890d0e32d423d865312a23c7439c833913ea096412285091a8615320a7c01b016e07c4227833500ee03840cb8521029e260c57a869b0e26171c1d786f90d0e32d478e834513e9026e0ce80b703e2006c22789fd05e2276c19a83a3016e11140cb8149043203840f886f90b42097421a8999170621e450f8c0f013509762d088cf0a42097440989f50b8a2e9c26b8cbc853701dc0d7814f033b1f9443d84a8829f02dc03b81af01c207c400d844f066a27f44c182f10df20a8c2d0829b0a42065c1d7898301c2006c22281490e261a7c20f819d0236077c0a78f8f087d107e2d085210a0e146429385c5143e135c43c86bf0c8a1b7a1d7c7110b2a13842e242f18d12254432386df10f22b0c3a942a3919e11140cb8149043203840f885210df2168412e829b93ea049414d425d8e2a1c5c409869f0bc6171404b84d709c61afc05c864500961dd436f41af80ee27fa0cec5890ac9035637c86831c4614642f0859f0e2e0f5410e800f070a185c6824077816e065c06a819d0e0e06bc07081f100361484222814900ee140c178825d0b56175c2dd425d9de212e4284836506f20e046438be107f616845794077833a1c1c222827b011a085c12e8d1b00ee16ac260425d8e0e175c26086830faa0bc20cec7070bb62c9c68d819d0972004400980090da60ecc7a5419d964e10d421e819c8137149c3658bc703e2006c43b809b110506be06a80b7032e0a8c05b819701aa09744fc80e103e2006c7118f9b08921be434b85030b421aec19a844f035e1f8a151c25d0a4205242d585d708ea1be212ec70704ba176c5938d1b087a3e6c0cec5ab0339097661584351e01026e3e7809b06160f2a0cec5191dce176c2cf8493024339b40c740d5824206742228707054603544c0825d130a2bd434d8df10e2610fc2eb832906ee316212ec707016e03840f8801b04ba31642d586f90d12191c49f86df110621e45118ac30ea6113a12ec6830df216843268ba681ab02dc0f8870701c2111406a8af50d3637c4389843f0bae0ca412e83778d06243206ac0b7003603541b7899b132e04946ae876b0ee628fc1f18881075e18a436f42f18d2e1a0c5b086bb0c8a0cd436f8a35089d0a8e05b80e10546260417885ab0df20f941f0867b127e2564188c25710490bc6459870718b2164434184370df2140c2d0858285471c1c05b80e103e20a8c34d87130bae0bc412ec25d0a123bc2178caf50d060f4c48642a381aa0d9c1f0896912da0494334425d8b8e175c1888ef081ab02dc07081f100363a7c09289d7137e03544fb419d888a050a0cdc44b0df1050e59385db0e260cc468d8ee70e0e050c21f81df092615ac36985190971050e38385db1a362c9c2a38439028616ac28c83d50b3d03565c18877110628fc3a480d4824302dc00d8149130e048420f89f907c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b4c2398f6b126e195436f8879158618941268b5e887b0dfc55a427b8de22a3a080c3eb135e10f44f7801b11f204044fe858911a61c1c13d8503010e08442328eed0d061a5c5b086bb1596198a2d3c0f5181910f608083f713fa0de42da86f907c21a1c3418eed0bae30fc28a843c820326bc08085891406281438e83f712320f845b1899b07bf220c5118cb88203040450289fd135e23e402c857b0b6a2992080ca05135e04044f7826380360162080c589140626bc502871d04c6033c0888101021220fc48c88f903e20f7c130828d11f239ec3228b7b0dc2046c44183c114461d241fe862a87bf26bc2c48a0304c6042447c81011232281438e893707be1f9443d8c050dc10f7e2c48a0303e21c7465c8f6513360f7c4a942638b12280c4d78a050e3a27f41bc85bb11f215ec1d081fb04c624dc4a986550db6220c5118ce90b4d16ee4d78a050b86220c51185bb07ee24622e1c58914062d8c4d745bb8b12280c38e8cb90b4f0f844cd443d8daa10f45e98617001e063a2c8c8f9171627f22c4c9fd0b12163e5da89ee8b131b9c4fe857f11f2006c1f589ae8b070e0c1468fbf1e1d09ae09a83851e6e3c3a080c10f020227bc00d88f884c709ac131883e85af1e8c16b457d8a263752206c6d701aa23e200cc71d03e2037c5b18a3716e22bac441840f081a0dac5378749073200640ac456b8816328208bc64d091a045a2abc0d31ee10c5e32980bf136106562ce8194854b049407383671022206c51f827314de1d2475d83ad17f60e540aa815303860c5c04e8083091a1e4c152451b8cba3bec6ce41378a3604dc2b3454d8de20f3459d817902f6316a278ca4d09e114c61f589668a4f38a471545019c723c7a279c65b0d363a8a278cb8b13d902de1b4848d0c0a195c128839709e21edc16980b689b7135c282402989b61504002802889e3095c56c839708ee11fc3db850f1ce1139e33a871489cb056c0628d5489c304942be44df924e26c475089ae89b313040098009002211ac237853c897318e425c44cf8cfe0bfc267862489a3016c3ce42a5854a3ca2265c39107320da406f898b07ce2422263c6f11a2112ae302847b0cae27a45b644958d36399205fca390dce326c24a84ab11d231d44d78927017e26ac2468d5112ea34cc590811b135a15e473789a8892b249c4ae849511d232ec4d48bb5135912b63288bb917c60ab224ac57f135912062ab849088d3176c68d40bf817e26b2102cc991725045e092827307c6362c7858550817f12ac05f40c997861ef451587410cae09443028c7716da125431040bf976a26a406780bf073a2efc4d5848118ea081205fcbb5135223a44ae8cbb124e02fc08b80c9019e11a44d58bf112ea3604102cc8d0ee226ba091c48d00b609443248605175e0e643db87bf0f7a21343b987f70e8218b40aa849f0942048c23b80a51a4e0f0a05fc9ad019e02fc4ae8b8b147223a4493825119760e644d487bd0f760814515867b194e26ba05fc9ad000e12ac08889a9095a2efc51c8c75017d12b60678481177e26aa240c4ab11d225d423d8509024a2e4c69d881100b609cc4938dcb1b0226ba0a3c249090100a6014814689572e2c4d644a99aa227aa170c2e10475129e28986d506fa0a2a252c5151e3512661b787d90f9a0ea41e582751f2d125e1b48a5c8903016c5d740bf86f202fc646447580a627cc00d88fc86530f4c19482dc862b105c1e583150e11119e2b68d9688cb175c2d58a4a88c7194c0ee444d851a224a225cc010dbd11265f78370888f0d3c6b282c2887719745f74147828e05c221cc0451f4d107e1268926880f1a6c32143af85261a8a1d3c1d903750e261bc8e5519c10dd61bc8e8e86e3191c41f434583a60512178c22d045e0eea174c2111e3e030a157c48d0c9a18c2154c09b17710a8e14a8141174a124214dc4ef1d561a4a12ec46508ce153a129c36f07fe2eea06ac01b00ea035412989310d121be43dd8e9b0b7e1f9c34b8d1b0e2a078c54885e484a728e406a424f852a3674368863e848306ec0ca85fa84570e246c740dd8bc22f4a06ac075003627c434487bb13fd01d603a80d501ba1cea10cc379001e2a1c11682351a6614c436a41f786f23cbc699826f000a3adc54340dd947201d206ac01b00ea02a651c893080eb0374054893901aa006c4f8807513fe1eec5108c3f1c4501d600d89f1088a05241bc88d71ac23cbc1d082691cb208642c3837911ae35847978e59074209a410c853f0c722e6c03a81f71a3508662da87071ce5050614a8dd681ab02a406e8939003627c40a08a2115ea1c5477480d48283235c769835f0112144c1bc86d5028203545cd86f70d2e185435c8f2f07423cd409dc2b71749037606e89390036113206eca390152255448d81f1003627c44c389cb11aa1bec22289ff02761eec2da81431c4627e428a85d70b3e05dc06e899d07c225bc1b380df17b103760f88af107fe0dbc1d587c5147e1df43e887e10792114c16982e90e3e06a444c80dd1b89067e4f6856f13e9067638a819f0e2d02a600d80a907ce0fdc4ce8a39126224842e083690df219ec65283910f7a28ac7428c75126d02a60ce89ff003627c43dd88d704f6388c34180890bae02a20cec01b043208ac0ce8922845708641fb822b07ce2674120836f07fe17041278445055e1342120c3f70b82) (ReplayFast.packedGroup 6 0x22bc36e888314de033c513407d801a000c005898f040e22bc36e888314de03c403e80cf14a503c6001800b001a0b1c41d81b30dba21dc51f81050af615b407888cb04a60fc445d407d820a000c005800d131e0b1c41d85b703661b7443b8a3f010a2c6c465830101e204941298a3b117620bc1068dbd1a9609041f6807c8603010c0228424858f06cc10388af0dba220c5378a2306ce0414021800d000601140058c6f113e2dc42bd80cf02da079c1098e8d10c5081e042808f011a0b1c5518301113e04142bd8206832302340058190860306cc18086dd10ee28fc23288cb010a023c0468253087111960828085011e02341638aa30ada144c76d443987c22fd2163c2c706030fac45d42c78036227c0d986dd1106288c0238043001a000c022800b07ea0f84455898f07fe269c2298c71066a079c45382c3073e05aa114c35d058d06460c88599157d081e08484388367119411485c3115e0da40d9820711ae22bc006800300160fc441d83010b9a227a180c0df16e1081e2e88045036608a42e188af08ca0da4006800b000621c40218301113e11a446b8b71019e03b40b58207107511a60228043001a000c0058add00290c0645981b30b8622bc2328369001a002c001887101ce2dc446b8617119d08a645982290df63ad2114c00d0016000c43181b308ca22cc0238043008a08a41df83c106ca0de41fe88af0dba220c5118a6f0b1e11442298b4f01e20cd40f8823d10760b0c1fc88a718f622aa114c00d0006002c41788d71166023c0468085119e183c5da8aa283670034001800b002a22cc02380451a8e22bc006800b000606cc43888b30c5218ac431801b113e20bc23283c5010a0124023860f0e0e235c1148f0f114e0c042608efd0d0611a408086f91196193c2d085bd1c3220ea180c5ab16b21be434d867b1db20402114c7070c6a002c36886d3045213042d585d716b2167c37c821d0d5208242fe42298d2e1a0c68d86790df208a418085ed0d0918d661f87150d2e1302315c00d0006002c4178adb08561a5c61f8707098118a60d988b30c2e235c38e88bb0b8618a444f821307e230ca314c8b30366185c46b85c3115e00340058003029e21c230bc00d0016000c4388b8b14720e2407888a7197622ba307c047001a01145c580f1003622ec21583c0836706cc46b85d1976a233a0d9c00d0006002c00a8465078a0034001800b0b6a1744431871d105e1be43838683090e13045b385d7187e14542cf81b30439174623285c3115e0da41f7819b11551736021804516e2033c0b58213119d170e45980031a0e39522d6c6670c59163e0218045144629bc2298dbb14a51196459808f011a02145fa8045008e2762211c3e7107504be1318870820b00347ab41018b5a26bc2e8810112da04142e689ef01da24642d683f1135d041608289fd0b1e04bc4fb85cd13de04044b682570b5a26bc5c9881b14de11941cb412f820a27f4080896d04ae04bc21184931d82185a211c9fd020a16b44d7821311a617741b08460825f183c37d810513fa15d42a386d705ca16b44d7821311a6170c2e385dd06c204bc04485030c0238d42de8c3b0cc504be1fe810112da095c2d689af020a05244698bfd0846025c4c2845713360c2457086f10f6e230c3e7888b079a0f2c38780c1038e0b543488769025d170e080896d04ae27f408285ad135e234c2e18bfd0c2f26143298e1c8c1f04144fe85750b5a26bc4698a050bb62c9c2e1842e8c1b296c6fb45e58d061be22f1c2b9078117461f789528b8708445a845ad8b5a170c1f289528b87170c2e6c9fd0f7616d4082857b0e0e1a0c77685c58a2a2bda2e1c10513fa163c4f785ad020225b41f3891901da194c7d145bb88f237da2d6c5bb133616b41728101088a08a44fe45bb820225b42dd899b0b5a04140a489fd11a61a0c3438eed0b56125c12b87b71116170c502871d00b21bc42028aab0e1615ec6ab45c38b56175c5ac869f0d52298c2fe45bb820a163c4fe422984521be22d6c9fd12a604044b6810507f21a2448c87bb13de03b45298a1310f22d942c7cb8b1405041647c810112da163c4418a6f020a266c1f3891907ca037c2188952820b04044b688f918de2d3c48c83f90209163e2c78b6514051196080896d06d211922c7c8f913fa16b44d7801b0b1d16b64fe858f1a6a23e4080896d01ce0f744cd8b9306d228ba2c8c5370a7605d20b1cf1f02c62b4a2bec4150b59140632982f888cb0f744cd440d86d2066e12b846282870d742808c528253144c2b8853e820b095c4a9410187c204a41f589af020a014c5028a03133604044c283f512a6293447c840d067a27f42da83f70336246457889f682530fac4d78105140627bc00d8590820b27f4094867b07d626bc082801b0f7627ba082c1290cf61eec4f7810107d626bc2908105140a1be40a1857d0a1227da094c3eb135e04044c2899b07fe0dbc4ef89c711a227f423289ef0036041450283f71232050c38389f70a1215f437c86831dda162c32986df10ee21e451f8a1f15860eac1d481290216209423d80eb0442149469085a5143515f62d08b6510f2287c504446587d626bc080898507fe0dbc232810911f22d9443b8a3f177627dc2b6857c88cb0fac4d78101130a0ffc1b78a8113ee119447c8bbb0b1328fc31d44658b6a15ec532853f0a8a)) (q (ReplayFast.packedGroup 6 0x108e0018bde873b000c21b4389800610ba1b9c003161d0d66001835886c3000c1b040978006025a103c24d104906ce713813d1c5105a62da8466825f0da407cc24901e319640ee403d807a333a046c64f0ea1021600184bb096212f401c886f01e2005203ec0031a0e3382024c003088a00e443786fb018612c425d84bd01e204ba01cc003096212ec25e8039071e02340428b628073000c00d887108de11c425e86d700a620bc01c88691dbe323c02440398006006c43880f910c201f40a4846f096212ec25e846d0746302401c83e7176a214c62f816881f3000c36b8053105e0354238846f0daa006c4388149097a11b41b983891ba2341c024803913c2214c578833d07ea20a201cc56f0071023607c8149105e06cc1e2808d009103e6001801b10e221cc046c003003621c425e8c8e810b000c222801b10e2023438e8883097a02140018a23003612c425d84bd01f220ec65c83e1082506ce00184b1097612f420981b307c2044a0d9c003097a12c425d83e7082503c62bd8c8f09b1012600184b1097612f402483eb10c6006c4388873073a3bda047c253024a2a2a024c00308de11c425884bb097a012443686d50716023c431801b10e213642bc8014811f1be437286a715b501260018149011a0fc40898873009221c2046c00310c211c42368863003621c403e808d131e294c1b48a1316e221e438e86df105e1914224408d8006218c00d8871029212f4211819702260216647887280fb000c25e80cf01be2784439404990c2006c4318b6510f2284c1ee8cd3131d01162348043852a0fb201ccc4f0acd00362e3870e80171a7c21687188007002c001800d002a12540d9808f011a02140068003001600e42b985790afe214c551886f024a006c284886301e220ac02d847b197634ec43080e107d220ea01cc0f1001a000c0058039040e214a01cc00d0006002c01c8495008a010c56e886f105606cc6a885c28073000c006800b1056003400580030072218c029882f0092214c24a807d0b85125601c88d682031254080443b887604021d7c3af0201137e31384de8a37146c08042a385460402279c4f3020107de31381f6822b189c08a424f849e04021bbc377020105060a081008d83189c3a540cd819a0402352cfcd020119ce31386728d47391c08046a19b3a040234ecf4502011a6e3138cec8d2b3d3c08043b987720402349ce2d020119de6c481008ceb3c9408046719e120402337c6271a9919a677d81008ccf3c5c0804663983e040232ecefd0201196e63a81008c873b9c08046419e22040231fcf21020118f677081008c773bfc08046379c5e040231acdff020118ae42381008c5337cc080461795ea0402309cd81020118466f881008c1f373c08045d196b604022e6c90d0201170e54281008b532fe4080459997da04022c7cbef02010a6614c810085270a4c080428f851e040214bc297020115ae34e81008a931a8408044c18d2a0402249c61302010a5614a810088d3197408044658c4e198a14ec62705390a7e313829e8873190c08044258c820402203c63d02010fb631f810087b71a6c08043718c6e0402195c6270d490c063088100858f189c2494241941a0402114c65b0201081e01c8bbf11ad03c601c8a3911ad01f601c88d7036635445c5889e809300e446b8049008a370a023c36714ba095c75840398072179403e403980fa000c005800d01e220ec01c81b30746023c04685a1119e16d4438804710c61c7441786971532232c284816d115e0f8421f871482db0d9c0768be0817b298443b404787d600340058003119e16d443885a101e220ec45780bd186e0fbc023407d801a000c005807d002a16ac2dc84c080fb00e403e88db0e3a22ec46783eb0006002c00680f1107622bc05e81b302da064652d8a2682db0fbc1f580478c8a011c021800d000619541388229114d01f60d983a3011e023403e88cf02da22bc38383e1098210fc61f416d8006002c006816d15e620a20b6c1b3022f11e40f6407d800600341f583ef04e2045c03e88a6822f06cc1f588af06ce0fbc4558a5d0f7a28ac12b8655160606cc1b38049008e3b5430f88d30c06101a082c1171bc903c61fc803903660e8c047808d001a000c00588ab07ce0fc4431843f0e3a20bc57a83f706e23854457407d808e010c1ae82c2807301f41f380f10366081c45786dd110629bc5118367020a023c0468085008622f44608039001a000c022800b10762dc42b58df7019e037c4178aa3113e15ec0b681e708a60ff438a8003032206cc0788207115e002c00686dd118200e445e856b0d2e20ba0c8c10500fa06cc10388af06ce03c4001800b001a20ec5b880cf0dba230401c88bd0ad620bc042808f011a220c5378df71546037c44f857b008601140b68a2303ce114c1fe81910b5213042d9853f0da60f5c38a83e5065503c603e88bb0006002c0068105040e22bc0d9836716e202f41ed883a817b033c047808d010a010c02280ed01be2a8c44f857b157901f60d98207115e1b744418a6f001a000c005807d10e202f445d80f11bee20ea05ec00d0006002c4c781b3040e22bc36e888314de288c43b8a3f117a230401c83ff169e294c05e88850382114a078c0f1020a0834006800b000601f443881b3040e22bc36e888314de010c022854902d6227a078c1b3040e) (ReplayFast.packedGroup 6 0x1afc1ee846913323b5c56f42db935a0b6c1d94333806a398216dc31105b6136c4c142db935a140429d85370a6619ac199859102e218fc22f813505220b6c01a82c2866714cc29b853b0cd6164431f845d08be0a4434c83328a0312d428044db896a140418889ff12a215344d6852f0fba136c3ee835d0fde14e435d452f8a6614dc29d845d0cd61642188c951135a27fc188860e876711a41d943118622260c2978e148a9b19ec02345398d32025a297cc8f0c9a19141d9c35d0d06130435c4311862214e400183b308c2159c09c85e302d50ece2b889f50a7214bc2e08917191e23344e189db07fa10ac210842f1402266404c8d5306d2046c09a83b30d2a1b54326848d0c06185400a80170a6a1f4c410885110f6154431686fd0db114d60d1854c862314bc647854101ee041c00a8615062114be369852f0a6a1c1c0ba8063085e0dca383c6d30c7e083c21383728c1f2f9c280ccb50df1127631f817287a7065c1f789ac86ef124c188c3830da9065e04a8075032e27fc188867b0d12258465282f8862324d422289ff071a127428089510622280430b86f9191e17041fd83d306ed14064ff893507ca1c1c4cc449d919a270c4ed849d0c1e1c746f688831f261402307c49d14021be41fc83e51d36323c48b89990d2e0da43078e5d058e263447b8c5f0e73037c660460f893a0f943278bab0c1d12763278445071a254419e82490622280437c8739191e0fec34b8e651306301c13f8c128623092419e84450df61c740618f3911ee266458088b6832f01d44ff8095062212744a88197122e1ce61f3899904ae191c396c36903b9065e0cb849d12a21cb412b86470e72323c39dc6f90cf60be239cc4450186191c24e895104ae0e3434b8715144238744c1472d893a254447b80df08f210c2342c647160e10c224ec3e507f2245c1aa8689088a266424e86f91d36323c2df86850d2e0b1c2828e5d0e5a23dc397c47918dd1cb638a898d143912762228a0101861c7424e88f68623111403a809506221a242d88a0113fe030c47b88cd1386276c00c850187f2245a188c9ff06221be41888445119a270c4ed85c1122e16c450080c3003223da1e3c2570a010c464a881cf84ae19ec28040f1880607ac229409580ea27fc04a80f1126a073c18889ed0df216844d689c5140216c43e08b82839f27b404a807501da245c1e383f9039d16c61ed84690245073e4a889ff13da03b448b83e7133226b44e28a010df216c424b8a1310f2073c36f871f8c8a048a1e3c07513fe0c461e3867b062227b2078c9ed00ea27fc07880ed122e3dbc383c2a106d2258460b40f184a201d44ff8e0d01e21b7a091c7150e261ae478981e3073a0c8c211843e81e30a844b0409581e201d44ff893513da11f4091809488fb30f449a40f180ea27fc07889ed01ce0d7423e898307e2245c1ee899918de1efc509877310f2174636f86450c9a115614a866904820efc0258c9081e301d44ff88f701e224d44f6835d08aa260c2e887070fba1fbc230851b1cce025c001813d02c20a444fa8f9f05851c1e1ae83dd13320da41f8891701da10bc03182410c0a11ec38f45d186ba191432685d10b77146c031842e891f10bc230445587e2245c2dd89ec81e301d407889fe8247220c53780ed095e048a078c45507ba26641b480f088ab09240914357830e04b609c809680eb01d44f6870706ae006c50088f708aa3dd448b80ed091e04b449a460f9306173c60d412d81da0944658812c891f1b945c786130c8a27d4302848d1726123c6da881088ab01d44f68707106a095c36b872d04ae006c47b835714021edc3de84550dca2e3c32289f50a1211ec59b87a7045111563a082a1003623dc4c184550b863ae4307472d825a2d3c52189168e0f01d44d689ed0e0e23dc07389ad1572184c324860508f60f7465683690e3f0fbc7958ad88e0f2e3c4fa83dd195a0da41f783f112a2245c12b80ed16162e4a0cfc3dd1339048e1f78950812b0fc448b407580ea20d436b8053135a025464783dd195a0da432d8b031da902de0928a3a812b1b5c02989ad07de25441f889170a42293447b80df012a184c49a805b04ae0e643de87410cae0ab413a82290c51025606f8835119a276c091819f0dcd01d636b8a01149a23dc3838cad00ea0fe448b80df07de26b406a8c5f00b62ec203aca01149a1b5c47b8707195a254404a89ad00ea0cf4268409591ee0fc405b89170e2e037c04a40b78b8e23dc1f8891701be02541b48521119a276c52e87bd14561b943738645033e28e449a8d2d016e185a04ac52107fa10ac3738983012a067a383c3dd135a280452688f70dae03541f3891701be0f944a8833d195e12ba380c11f02a91bce5df896a8253042409446ef891a2fec72f88ec8ddb09cc4268d1c8dd70d6c5ff46e18a261b520b1c2571539000e00181628287000c0a142e980060ba2253c003094d00d6001803483ef000c0fb40fb800603ea066c00301990a2e001828a8d3b000c72c467580061a7207fc00301fd199e00186748c7f000c78f462b8006199a313c0031da51746001863e8adf000c797456780062b1225ec003188d12ee0018c028963000c315449580063512238c0030ba111be0018aca870f000c1c3446b800611aa233c00308e1112600184ba886f000c237442f80062ff2216c003159d))) (q (q (ReplayFast.packedGroup 6 0x5419f89e3054613b4275838d16ca21dc139888b029a2694167871d12f6332c78c86c30de20ff42a5899113ae0e044b286a511de04fc00d89d307ce05a454080330225053619f89e3002a2d9443b88810fee220c537827309da13ac27486530942126c239847b13a60e6c0b483ef11de275c4a4854b0aa2095c365814d07290dfe19f89e309d613a432c834711de0dfc24d83ad08f6274a1d6c33f13c61b7c43b827308e60e6e00a84ed09d615ec0b485b513ae3e7429e437f867e278c3fb888118790d1e32c805b094218cc36f433f8dca0a8c11443078a122faa175cb8b00290a8e15189d309de13ac27486050c9211ec6cc42e3964e0052151c01505462ed44f142db925e30045c142a38c0a2e0c43b884d0c9a0a8a167c71d08163c62153c64f0dbd0a8e27584ef0c590a7e05187b31a020d1a142c3530692025a141c63f05222e04569427f8b76090213bca1518dd089e09a8b188437018c787421985c60c1a0fbc385096d073e2b18719058e0f6a09dc37b098903762488140812b0e040d540758272149a02fc47b10d5005600a89ff012a26b40298a0100ea25ac51c83f5126a254412680dd11ee2e3c52686e50cb627d44f6848d0a1235cc7bc8d9b0b42171c02f86f881bb00544ff8095135a014c03a896b07ea254451c8a010292006c4f683e101ba1b9c32d8a91043207da06ec01513fe02544d6805300ea25ac52688f707ee317c50080c3126a173c14040c38542035200ac07512d600541f589ac802b01d44b580151f2102ee55486de802b005449a807512d602ec4c180c301ba04ec1268655067a382c4f688f7049a195419e82751a8e04f44fa81cf03d7171c389887f07b5073e36f8e0b10ee09d41398f611a8d04ee05d898300ea25ac06e88f701860de400a82e502120e8451e81cf03d6397409d8e9a83d704ec34b8c8f0df1073e2b88f8882771a1c65a851516ce0a9c01a40dd8186037400a8935067a006c62f89ed0276113c1fe86170e2a1a5c64786f90cf63a8209dc015126a09343f2879b163d030e00a89350caa01d44b58a010e3a1b6c4418a231ef903061ed8712817701d44b58f7b00ea25ac05d88f7044e02ec47b8015126a0ffc14040bb802a24d419e836f049a0ffc10d83c507461954222807512d623344e189db0186185c308843f06120fdc48b86df049a0cf443b888310f21f3c51187ad1586133c696844f03d607cc54486f502fa0f3200ac095018204ec4c180c3135a01d44b583e10b9e00545d1823d07ea25444cc80dd122e02ec2d884690c2e18443438a1d087e141459740bb86de02ec32386df10ee21e451f8ac307522b7c1428283039e07ac0f9847f1255073e1b786470dbe21dc51f83a905060a1443c8ac315be181430f888314461f3c05d844f039e0d0417589ed079212140bc892a827701d44b5801501820e6c5d1839f012a04d435180c31e1e351c03182b3056e05ac05a8b610d7e0cac34386d50a3a004200ac0c100ea25ac00a83a1021227b4067810a802b01d44b580c11f160f8404a86d106f20df400a80610186111c13f829f05860b2423786ad1bdd037603a8ddc818302544d688f700ea25ac1f083f71332245c060807512d604ec1fb83e1012a26b447b801b13da03746b089ad1332260c13b8647092609fa06ec07512d60df400785130daa185464786f90d0e32d406e85e1032109de47b89f51756094a09dc095135a23dc00d89ed054201d44b589c313b60f841fa83f71332254448b8c5f0e061a7409d89830b9e0dbc13b83a10da20dfc00a80170396280413f86470dbe21dc4418a3f1446120c1a0844e84ff11a430b86110b5210fa13bc07512d602544d688f7003627b438183f718be245c1fa895107c2266415086d7047a2e8c1cd81cb1402073c2d883db0cee1a1c65a84b91e3a161a0e7c36f0c8e1b7c43b888310f228fc3e78a2315860eac2278b2d02360bac21e81770791072e38e86f119721f843f2857d038f21ec0cbc6470db504ee03a896b012a26b447b801b13da1c0c1fb891707c226641bc83750742005409d82a3032d04ee03a896b06f202544d688f7003627b41fb891707c226641cf8ba30d3a065c36a832b0ce612fc34b8123027639720cbc8f70183280438e83df16c50256632807580ea02541e980c112a227fc2d781cf0df1064610e8716818301d404a819707a625440e581c71306064449a8277096a0d9c65a80c114bd06464d6898313fe23dc13f83f1122e037c0c8427f8c8e0ecc13bcc8f17ce3bba0e3c9ff12a226b40e3893511ee09dc4418a6f07e20f7448b8c6f133109de47b835d07e20f7448b899901be31bc3df87730ba1071e4ff89ad0542071a0e5c3d312a2065c4d6809500ea27fc16d8935038f071c509887908f9071e5bb845e818301d44ff87b7147e02540cb89ad03960f744cc8c6907a625443de87410f9e0d9c12488cd1386276c13f823914761054378827716760f3416782d50182071c1888eef09860fc448b817d14362a24026833f15ad0c4618084c10cf109fe50086f90c6a0f6c6478e5d06021734370823705b9072e1b383d312a2092403a89ff032e26b446689db0c9e09fc18882ab067e0cdc52f87b7142628fc43c8b73075a37b40e5873511361c8411c845f87ba2662188cc610f310b6e4a889ad13fe0c4423982db1dde137426a825706ba) (ReplayFast.packedGroup 6 0xa04046811513e20fd44a683eb135201644f980c10ad212dc26289311d8a1a64126833d0df2111c24881a50aaa18da140c281011a24c42b486fd13e515a6234861701821844262863508de1942140c9b7022a27c404683f5129a11142f989f30c2e0ff41fb891303e20a02272c14d0e69135e1bc8f268393108c38a408d936e06444bf811513e20fd44a6808d0ba223ca046c1c913d6052402c89f3022a27c40c8897f058e0fd44a6808d1262135c29b84b7026e39dc2b485731ebe139226bc14900b227cc29b84b7026e165c68d8e770ad23d7c0d284e509ae0052046c24d011917465b28883144621dc51f86470c0a26ec1fb83e1122626540f8802306de0ffc5768341090506460e489eb058e17444f983f707c2064437c814d096e346c39a41918d321bdc2f085190b3e39b40c845d187d626a408a89f10c8e1c7402c86d91106288c1fb83e1122632e44ca41c98ba21bf41bc811513e20fd40e4894c8e97111c37c41c993e612343238605118a0aa45c1827510ee06ac1df83bb0f9e09cc426899502360ff4211862d1f4a153c04c83190d961b0c1e683cb03920b5414d46fd87d61b844d443e3891a191c0928b6510ee09cc1f18d8b0e0a3e922e8c11513e225fc323860507ea25345c18877110621e451f8a2315860fac4d483e1132a1744325c25908fe18822e8c9bb06de0ffc1d5812b07ee174448981f306822bb208ac2eb07ea253405489a9147224c419e824d0cb6192c4bf893111e61b5c02989f307ee244c08a81f102362e72325c0a913520fd44a68a39126223cc32d805b0c960cf451986fc82f705ec0be85fe8ad715ac1ed84408e8f1a7c04b474389b61c5a39ec4b70ac51cd622381a48e43187c30184a68e0f0d6435d47038406085404b46eb898a0302370c6eb12260fdc37089668dd7014c02c8b631106288c38e86eb1972259c37ec3e113291bae02988c513760062370c05307ce0fe44ca840d12991a663438e568ca311f42818097034a1a6434186b889e3140c00a44a9872a12a2054c65b09e202a20f7c21308c102a60f780a88a63140c297848e83df07bc1f8891283df23cc2988c570dc2016c328853113761234128860519460e642568baf08fe1efc13e827903de17ac54b46e1860e27aa352c14d0ae919e64f5848d17060aa444082750fee364c16146438b060b34030806310e2108c1c283728c6b136c388846f0d7918ce1ca84908beb052402c45f38cb226a438e80590db6220c3d085f3129a093419e8b1e8be726a42f9840507ca26522f9c9a90e3a196436d88830f42016c2fa896716d617ca2faca23118a26ec2fa8c7119d501d604380748c2b05bc09c85e88af70854101857a8c1f006c4d9860f07de255a307c01b1366183c1f589708c1f195407386018492383a253c3790da907e606684a6813b02740fc429f80a61c741318967132a24c479c894c8227044c14f4535822614d200cc113003113de08984f6854b044c15245ff8226286a1e1c1130785049e08981268907044c24145fd822634022fdc1131d9d00ee089803a8bf3044c70245f782263dfa2fac1131f2517c60898d188bdf044c7ad45ed822636ba287c1130a1d172e08985ca8bd7044c6a141f9822607e22f1c11316f1177e0898a888bbb044c40145db822620122ecc1130e69175e08987548107044c04145d582261d0a2e8c1131695173e75f89f08b7b08b414e45bb88fa15b22d9c39107320da42d945b999ba14244198c268b6f2eac68745b5920a03b44bf45b3932a03b448345ab990a00440098009009116a62cd86d48b23238400d89428b0f12dc29b856289331b7c24c888289df080c04b44e589ca0e82276c47d08be15c2275c503071113a62b980b50ae1112e25b8d1a860f0e5437342a3852615c409fc6a90e25044e15184ef13ce0f6c38984b70226258c32d89e3027e23bc27584e913ae194c18389d30212112c28386c709da11cc64e854b8cf60b3a276c3ad0a81112e4eb865b13c6194c27684eb0896152a183c4ed09d613a4183413f8b0e24b4089896307d613bc4f383db0b621c4c3438683027d161e2c8811312c60fac4d283f51292093427584e90cb2016c19e8c83094113be08989630b22161c2c886530226258c27684ef07d60f844d28991080a1ed438645918cb6278a2c3c71d07d626922bfc4b7185904fe262813e8afb12dc389457b812e0d842b586bc88ab11a422a43158de20c5201fc03f149d0aa632482a8841f083c37542e981120ba22bcc2931cc500562ff80148aeb17f400a45738bf600522b8c5f9002915b630080148423084400a4215842a00520fec1fd0029080610080148407080c00a454d8baa0052109c213002914ee2f880148a7315b400a45378aea0052299c5f5002914be2fb80148a07140c00a45058bde0052280c5ed002913fe2ee801489b7177c00a44cf8bb20052262c5d7002912de2ed801488fb13fc00a445f8b660052223c5b900290f7e2db80148413082400a420b841600521e9c5bd00290f162f58014875b15ec00a439b8afe00521cac57300290dfe2bc8014841b083400a433f89822d520b4c6550db621e4561825102d10b3e37c82938b6a00520b4c6f90cf63d320a6c5ab002904fe009801100121f7a089c01506fe24b415184690226279c1ed8a190c86124421282930c22025a089c37f125a)) (q (ReplayFast.packedGroup 6 0xa0c11684bd162510a62148a7a857f0eb4564863f093a3314117c567012e0b2c1db87dc841f0a0c15b82bf0e561d3c1078031005a084c0f78175085e14c45ff420f85060adc15f8871045e097c5ba8143042607bc21783f10a06138c107474f870a04d45d28ad30782342431f81b702e51cae39587510e9e1d540a1882e8eab06e43228283047a09840a189710eaa1cb44cf475585060adc73f474f8ea21bec395827f058e263414182bf04260eb43a78cc502061d5422485e90eaf084c0f784f1085d1d561098283057e097c0f7842f0a0630ec2b64751850600c43a7c213075a05d2395c13501ee0dca382c54b16591276569849c86e72b4c31f816a86070da41cb41b9837204f456982b50c7e14dc0b941b9850608f413f8303023606e41b989f90dd30d6c1d689f086e70e6c0dc435b891a2fec72f82c18c0a192454a41b98582084c0dc42c18506009c03182c1085e1ba4741837283730c0c0dc842f06b506e60ba83030272159c09a835b076e0b2c3308503164615b40dc8c3a86b704e42b381ee86072b4c31f82b502e60a0c18183c1069b0acc0f7430387360a0c569863f056a05ac0188e831a1206de217835b05062b4c31f82b502d600c42988bff060606dc27142b585060ad4031842f07810ae607b810710a50a0e39582830e0a0a341a682b902e605ac3a8835d08c210bc29b85311e7a1d3a3a8c75105060d3415c816b02e62fdc22d842f036e14c4107475185720a0c395834d02d605cc5fb845b085e151c298874f97fe00ac1f784e380fe04ae271812a869b1c14148834c8e0b12f4382434d82720edc3ee809685070d34141472b8e563c3c21587dc8e6b10bc0f7472b85720d7416183b103dd1bf601984948ccf186c48342b98dfa0ae425e427f8cce09fa382c2c30dfb0a0c247c063091d1b8629c85130e7919e610886518402025a321c52104c5052e29b82e30e2613a40a585728c6b0b941fd45fd8422025a2f7c7130e2e052e211839d0662052a2f0ca3f1835174639585ee883b07b464f441b86ce30545dd4239875a15ca095c4b308fa15d40f185e8813b2d944418a6f0472240c1b383910472240c09588dd024a2d944418877147e356c53789090bc204ac46e81250472240c5b28877147e22145eb88830e92107420d88a11ab60274071890b0442034c393878d05122d9443b8273091a15442a787050d8e028a11cc12b11ba04945b28877147e28ec392412b8256240c2e889090e3a2d9443b8883147e222c511840b029222841f08907047209ec26383190bf517de149854484870eb412145d182560fac481412b96ca220c5378149025611141ee85d107de125c480412b96ca220c511887711161f3c51f83671142242438e840b1ab604ac2fb83e5120e0c542fe45f7914217dc48045fd8bf609ea2f9ca6f14a917861f783dd12022ddc483434d869a18fa147c28f089117464c583f1120d170e1ee895c8b2f0f841f5898a82ab0eb429f409d82a602740aa4459852a39fa047c08f07a61be2047c3f712e219ec344895707e20f9c4d9899f06d2095c1c887bd145606bc1118a070b860e6c1bf84748053116401488fd003627cc14986f90d0e1a0c74485150ad238f457b8539011d15a600280fd1ce512ee2178c0b0975023e04780291a66044407e8bbd105d023e1f589b30ad227cc01488fd07c2267c1fb891d03e2023c1498596811f262401488fd0ad227cc289869d13f6033c04745979366165c2b48af713e5165e2cb83e1133d165e01488fd131215a44f9853913f628e450385898b12094a2b4c02911fa006c22c429b891a181423d887710f22204139884d15861fdc7578bfb177218b405081cd06322d1c14d437b8a1a17fa038c67f0cfa0dea014ca39140e00a44f989cf11b211ec329807110f2287c56183f507ee255c48e85050cf619fc33e8afd06f91416329847b0c3a3ab43128d210d8e182400e80d90a4a1ccc2d185a50bb501c651c807089eb11a414a862886fb287c56185250a5a142c28680eb0a460dee12285fe83f70eb40fd40298052042434e83ad0cbd090e1498a64805304247c583a11a660d941bd837d1312267c4178061005229f41648a0704ea194c121845987d626ca121c3ff17560ea2014c1090d3a3e2c1d0837d105e01846998469058e0eb429f802902ea141473b401f8042007c1cc4223844627cc329847b0dbe220c43c8a6f1586090c4ab83f9123a0f940768a530c35090e12b8e0084470a4c37c867b0d120f1c4ab41f38526090a0cbc99500d6065a0e3c36910ee220c3e78a2314de0f2c2288453169e294c2ab830b044617f400e872a832f04544b38369032e1b844f941978dae04544b3856912623b1460b406b822a259c4ca836900d625343238dfa81e338544bf40a38c9a03c2035c06b0d121c744f980a30d2e139437c40f19706123427a40a380d61a24051871d13e61be41aa86890d76140438940a3932a24c4327811512ce0da460b406b80d6265408a89670c8e1b6c4418a6f092e33aa035c06b038e1f92035c99500d6284c43c819680d704544b380f114a601ac22884530146066408a89670c9a0da436d88770f9e165c18583c880d704544b38a5318ae2d3c11e80f1080a0ffc20089f312fe165c04c81f300d611644988335014e190c32286270cf1165e46289bb0bf10a061058096822b) (q (ReplayFast.packedGroup 6 0x25c2268b1707f505e60a1810701ee21841c1821f12be00bc1d182a10096018c0ae8f0f0d2625c43028649091a014c38e87851f4221dc44085c9109a1fdc398862d093e1a3c3468477050e1e542ed4143875a050c0318179012e04e4100816e82f3050c03083ad02f205c40be88610a2e19aa0bec091050a0a441c1825f05b208ec0d08d3e82f301841d6820907be05bc2a28327090e06ec73c84b316f905c6001817882870eb4001817117a205d409a82090422025c0a18861089a05e673c83fa82870eb40b88135000e050c01ac0350bed050e1d68bd102ea084404b829108de0b0a095c3ad020e05c207fc83319aa177441b40ad82fa05e42ef409b8616010e1e486c5079d00de4b3826312e100be01b802f027a14dc0218e2716ea0a4414a8079012e078c1638c2c80f3018c1088172808700bc29b8037027a38a474c821107622b3201bc02f027a2e2436985371c4e159471484ff0422399a017c0ad006e11cc017800f07060a340db81ab1cd2265c0a1860501fe27e43238b91047a38445c28968805f00dc056802f03ee06dc01a803385920b0c1af86ad039100be0218037015a0a4414a8079036e11ac019802f06ca0de41da8969030e05c412b89150c0a00dc23980ad013619247bb80ed15b100be01b807908d600bc05681b7052a010c1728f0f03f60aec33089f902563a444b4412b815a026c48a820900f7140c05c4079806e02b40028385026a089c0958af900f612cc0c9848901ee2a82021c037015a253c0218385044e07dc787835300f6137426a8079056e1afa03dc005090d01e625a84dd00f20862021c037006a253c05681b703060d544fc8255048100de0568043045e11a4127894f04ca00dc15b826703ee214a01bc0ad04ca00dc1fa8968806f02b437d80f3013606dc4298915041e3cf403d803706ad0956056826504aa026c1fc891484cb097c0c5424f808611a41178645015a093c0078383051a062c0d5823d1c22265c3968968849f02b41278255013621fc48a857913d63cf41d6854484ab02b44b483791e1e3a4403182110b4e214a127c3a3047a095c4b483791f16358c03e422f808619844fc412b825602b2021c0ad0df6010c787808700c6050c0fd844d06a6392c166885304ca25a40798a3913f107ee0568f0f049e07ec0568f0f010e11bc0318853158204d4117424f815a3c3c031835f162507ee031808708de00b4166414381ba02b2021c4910da20e141c188530286392c4a781fb0085050e1c2838310a612440568423049e07ec4a78355028507ee324837912d20d9412b8a3903ba27e2095cf3d04d502b600189ab13f6014c32980ad122a000c4d589fb0292014c09589690e3a232436d840902670da420286f100a61c7443b88830f9e222c511870b062a17ea095c0ad07ee2452056c003135627ec0a480ad03f625a2056c003135627ec15e83ad000626ac4fd82bd00a61c740568133019e04ac4cb8369195220040f38647198a18aa056c003135627ec02981330962191c0564133800626ac4fd805300c2124432980ad052a11a402281f70c82119a095c12b02720e040678109057205744b4828d118e06ac4a7862b000626ac4fd80530e3a1a12095cb19162e04ac15c8ad10866025c03182e9075a05ca095cb17075a05c40b780630ca102b64fd871d0db606644cb82bd04aa04d407b813302e202b4095425593f61c7436d8199132e220c5378a23057a09fc09c825510a60ae4030817505d239e404b42558e3a1b6c0cc8997110629bc5118877111626fc46488c7129e0954573845306820ce420785f884ab087c38e81e704d2033c1c983990d8a0db412a8e410ba109a60ba8e7900c6025a0ccc88314de288c43b87cf0e3a2774134819914a509fe15f8ad107fa114c0f3817302de018c0678a5304fe265a15fc85305723d4215ec26313d5026e163809b04bb14dc2bf409b8c9a026c37d80f30c9a097406780ed13d61b7c4418a6f072208f40db83ad17a20af204dc3650d920da44cb81ab04ea0afc04d862e857f1a2c73242bd875a0af20dbc06100c606dc42942bd88de062c4298061058605d414885fc856b0b3c14986390d0e1a0c26c425d94b60e4a074c48d170621dc441827314de09742a786cb0a220e4c07482b384e61bb46c5854f063200fc365822103b90a0e18c803e84ff2c5c219809682570e1458b809708660ef2079c38501e63c3c11140f3826a018c111822702562e0c4418a6f019e03cc529866684d31bc42028cf083f707ec02c422f81ea04aa107c349132506de1c18f0e83170e0c2c1835f1e1d05862b683d3187500b61af82110059050e0308e48825708440b5400380060ad414182bd02c2123a001c003027a14dc24e40038006062c21485670426050c03fc75703de17a42ca842f0a0615b2001c003041e0e1409a8d09031606dc1e040038006062c21485670506001c12f814303de14c42178bff02560fc403f420f8006062c21485670506083c39a802d8a0600b2107c20f071a0a0c1f78270841f083c1f58860841f083c13f8283047a09a4018896906e6046c1ad418b85060acc11783b703dd00b6016818a845f0d3421582910c7e138c0b9420f841e2b2431f84bd057e08bc4388385026a05cc68484e3069a0f02271c537036d0d361a68282845f083c564828300620dcc09c822e897b) (ReplayFast.packedGroup 6 0x1260368069004b0dbc29a40239272009402480ff0272008a0a1ce53163104e6215802b852204b2011c02b005a03fc024802511f6281c4b7827511aa272c1f883ef07ba246c4aa899d01be095c37883030f6e313406f825706061ef451587bf0e8a1edc3e783690c0a19240d78023027219f4266817b07a20f3417783fd1bb606a2096c14309de1182012c049005a00ac096896f004a27c42e7815b077610844ce83690c0a19240a8415b825a00944b7802b0b9e27c449c804901fe00b41b28e831c9a1914302815188f6291409cc25715b100960968939009203fc016802b11f604e41dd838507063a0c19982930049050e10a8460827325bc210899d06d20fc41f7891b12aa037c167867b04ae2eb40d7412d87d60122095c51707ee0de41f086d5065612fc0c9843d076e139a07fc93906ba012206ec4cf0ae9012601588fb009226c2018c53903f10096741888900620092019c7bf0f7a20645158e16805b24e414a802b08d200b41aa82cb058a39340328b3506aa0c1435f402d927211a414a802d06f239a423782c51b0e2e941f589b100a60374503402d92aa24e42348295005623ec016804913620d741628e4d00662ef413840338a7200ca024c05301aa281a019c469052a0d745d286691c9a146c22e886d077e12ec3208b350ac20052016c96f08d20a5447d88d513e2173c00d89b108b20d744ce866905960b14726851b06d20efc025823d00ca0ff4215811b072e026450387b70f7e1bc43e7888b0ee620641e683cb02a206fc16882d50bb220f443386910e1e16e466f402b927200ac14a846901fd00ae0248939005e06e44d88053140e00ac0168f0f077e018c1af850302362e440ad823d0dd100b60dc89b100a6281c7418061006600b421183c10e2a04e43a340ff837226c40298a0714ae3c3c2118e830782393409c846e805709d40178955037226c40298a0711aa272c2468bb9109e215450f8ac30ff200ac787835f0a06056c1d689f10a121c6c23d8b9305823abc33f867d0a4a3c3400e82450b1a17fa015c275005e2ee44278ac3037226c41bc8e83076a00ac030812b04ae0b044f840f5892619741704049927203fc02480f510da0184133820f0cf103d649c8049037226c40298a07070a0844787404981fe06e44d88053140e04b41c281351e1e018c0b580f5009103fe0dc89b100a6281c1c1821b01fd04b6436812d1e8e0dd2096c1b91362018402440ff801e0e0c1468b231e1d02d626286a480f308f40588379129a195403c8b75077e253c08d86df10ee09cc0f58b4280f328f4116826f004e01e46b285bc80f30de4338861707b603041db807902d603fc21680b506e21af207fc379094e16a42a9851e81630de408483a101fe0bc42118211075a0a4c0ba80b10ad9041e1ed863a81ff0de40848035074103ce07989f2806b0eb4121803481e704241d682b481d3122c6db8bfa80f30de47c3407389ae01cc02982eb140d01ce09c8379077a01e4074810900e503a61bc8d8c80f3135c09c837900f227cc0848d8d077901e609c8379077a04e46a384d702720de403c86930aee363203cc27503aa273c09c81bd010e024414e800700ea019c5c1853702d621dc43c89fb019e09cc4268a1f055e12342848d9b0c1603fa039c2630229005e0318061005e1bec787842300f607dc36984950782193408d815d02ca2e0c246854110ee370400b4049805601cc0f382110402025c142844d0522083c165823d04ce191403c80e9026a01244178f0f06ca0772074ce6707fa108c05c871d044502e63f4845280f3025c10782670522113402980b91cce108c0fb882e80e701cc03c8053017205cc1cd8a0708461d0c73340b9826a04e404b844d041e099c175886c80f301cc015807902e6331409a8097050a1134148820f0596099c0278645047a1cb44c74079805e151c24880790ce901ee14a802f0a8e3c3c21186d107820ebc0964079875a00ac039802f0c9a1b7c246887704e601e42fa80f3002e088c5fd84231295005e36f888314de21dc139802f07460a844dd89f31e1e108c027838307822654438811b14a6005c78682b280f300ac32686df110629bc43b884d005e12340744073805600bc03c83ad00e601ec32686df091a21dc441884d14de02e4074c2750c621bb4364811b02d6033c1c940b9810e11341a98149154a0b0c11e805901e621fc438407b810e18aa039c39b00e60a540fb8b2280e70e6c1d689f1010e1134017807310da04d40fb816b04ea033c6dc4079810e18ac03c8135023605d4043844d005600bc1d182a10dce01cc436864700f63cec074883a80f705d4067835300f600ba039c35300e501ee7498db9047a384a015c14302be00ac03d80788057050c043815f050a08440318149020e01644b8802f12ce151c03d816b01ba140c01580b880f7018c043844d050a084409a886100e701cc03d415f8286084403180870292041c02c8971005e259c284854701ba11bc281860501721924246815b005605ac08d854f0dde208c33d87af176d00ae01780cf02be00ac6dc8ae510c209d40fb415b842205820a1c149020e01644b884230e2a1c5c26d8746820f0eb40a1817d02b6041c28182930ad9041e0bc8143020e03dc430817d027211340818171012d05f60bc8143020e03dc4308103075a000c03c81730402))))) (q (q (q (ReplayFast.packedGroup 6 0x253204fc0b10182191c37d8445115216440a580d6803f02c404f871d12ae007c4a680d301c6327c37c40e392ae11142c880b111521314060814b0c8e035e00e894e81a725340a684470dee31cc0ad844b129e142468d803d0161027e00689a7127d007e006893f07fe027c227829303ce07c400f823911c1027e480809f1b5502ae3238de715bd027e2e080aa8137031c058800d127e026c4708b65110629bc04f8940818f02c404d88e116ca21dc51f80ab127a031c062894e818f003449f825318b90316289853915ed02ae006893f0162026c4708b65110629bc43b8a3f18de24041f886f91286289c12980cf083a253c29c8638813f3d640b38f4881370eb40a880fa807b171c16d402b8a0e171c497401d85362e0a006c00d11c2026c49e80b1029e00f2006c09b127a0074006823d0162000c48f86590056027c4a0402b8e5a02c2006c01d00560ff42158421085e255c4a0845b08ba060c37880b1007a00741b483f11202140c07683930f6e284c44588790dbe191435f86bd0dee1a2c0068574805700f404d893d01562404076802a81570fc400e402b813624f404f894106d20e4c509887901621b7c322802b187a247a04fc3dd003900f601e893d01370fac00e403d929a00f404d8b650161026e00e8421128210bc213888314de0a4c38185030ada0eb44708c6f07e2240201ec94d016200f448f801d01360cd41b0809f11c230f444187a1194a2c7a04fc01d03fe0eb403a409b923e00741ee84611282079c1f8836912021ce410988e0807b0074058844500062ac41ee83f111c2146c4a0890104ee2e0a01ac4cd0992128a015c01d088a2ac401582c48017002c3818574804f16fc37c401f80f20b3a00ec0b11286009c00e801f0e3a088c01a894d01360b3c4a0867b193e3b6437540358162007432a8027054232944a1801f0e3a088c43f86df0202220c4a08a6f0efd007e01a8027003a250c05886550db6220c537877f1282094400f852110fe01640808956803f02c432a86db110629bc43c8ac304a22514454894d0d9a310c1c8839908e6007c23b867b111a033c42c86810df22d9c33280c6806b009c00e89430162195436d888314de21e456187a10e92288c128894511521b346858391003e016c58f836b111a0cec08985ed1c36114a00ec027003a16444a680350746250c47080b1013602ac1f380b10dba220c3a48a6f128a240406f81f101ae28dc5b8839902a605640e18aeb06d6096c01e809f0bd5026e38e8223059e10d404d40ab815602c41878a3707ce2402055c0b115d607c47a440638c5a18c418c8286809f155c01f836b1bbd007601380b1123e00bc32986df10f22b0c01a83810746251400e86c906d60db47458069052a013c73480630c5501a615482830145007601380b1123e00bc32986df110629bc511887704e60e8c4a283930722007411e824700d21814154848d01463c341414069923e00d41c0894301620a5435081ab009e0ff44ab80630e3a3da41614035923e250c05888a9006a2534131859112ae00bc2a384910ca61b7c14d8140806b247c01a8027071a2384017854701560eb41fd810300d2082431c86148157090c1d6829307f6040c5ea806904121b4c0ca817501563c3a01ac027071a250c05880350e3a088c167829307f6327c262871317a61aa40d88574806b009c4a089430162251445486dd110629bc5a78247006a0ff42028957059e026e38b8079898a327a01ac6dd1106288c66d8a6f10ee1f3c1b48b7101a6038c51b81c70dea114c22881f50bda1ca404d402780f22534013851501f5009e49e8079129a0de436a802711c204241d082310069009e49e8079129a250c01380c512ad04ae7ac8940818b02c438e8b651106288c1f089411972338a013c37901621b54301802706ee03142b786950a86194c2398b6510f20b3c5618ef4804f0de409888e10212009c26b83a1054235a409581f6826304c40a4815d86f21b54167867306f2003c11a8a86826304c416385390e7904c629c80c481f7327c16740c788be31ca013c0b1123e0f84013894080f302c449e80c7123e1644290894304c6255c07d839f00f103ee4a1852104c6255c063891f0b220de46b18f8b105203ec4a7813d0d260b1c12e40fb8742033c05886590a1203de23d80ba818f16441bc89430542190c4ab8e511e1e3a4403180c71f16062c41440c79ad20e7c09a867902d50316149837701f624040588945115214fc29e828b17661bf449e88290cee03dc06280c711c204c41dc82df114608ac4ab84210032250a098c0b1127a2404397894081f7170407d40b192aa05f41bf894d02c204c4058891f02ba32ec0c1c3eb127904c64aa816102ba05f41ca837f129e2534284818307ba250437c83eb0b4204c449e41838cf625540be8395129e0dfc4a6850902c2057437286450c0a2f3456a80e1127a0fa4480417d8dce25520bcc2a513a905c662981659b5a1b920b0c95502ba05242c8894d02bf0dfc373415d91c20bac4aa415b8df201b40a6844718e505462d785c4827316bc5a940ff85262bda058c61312a901b637b84bf0cc615242e68713065208dc0078599046619742ae82930a3d009e1bc82a102120e8405889570de2101438e865916660eb405c887703ce222c0ba870b004e171c278806680d308241d683df0ae5) (ReplayFast.packedGroup 6 0x17601a88e302820b1c02e86890d061a1c0068f1b008213140a683f711ea1c5c1f08e6d0a3208742cf405d87ea1be4006814d088e010478d844b11e900d60a0864d006a11ec47982cf0cf61a2417c8257001900d60a082c70c9a1bec44e88eb0332003434482cf11e621fc5c18c2904b6091c128887911020a6c50f8ac30fee23d469780d30c4e022c3938099101a1d3402e84a3006a13f20ccc2c704ae010443f88f50dc223ca0a0c10111ce030409c84910282194c46f86df110621e45378ac30efe238c0cc86f907ea131403681b9888e3c6a0ccc67b0d121a0c343800d1e3609342cd8720827312dc06041338d061a1c2d5410f80a60664099402180b20a4c029871d088a0084167867b0d061a24343800d0b56145408788e307c2239c37884051d92237c23481510ca614e436c849110ee1f3c445809f0e12239434582950849043e1e380528043014c38e86470db221e45618883144621dc445884d04e61f3c30280590526148422288eb059e19ec34186890d0e2cb430e800d0b560084122847302c6093428a8b670272238c087818307c2237447382af080a027c3fa803e8087104451f87cf10fa0c4c02141b7852639ca0d6c0d900e1052e25b814a8357079c33c84530d3e33ea0d4caf30019068e30789f2834323d400d89ea8327111c1e9891083230dbc20a8b3a8317196c0c5815f12cd062e372866112420644126818a832311ec17588e30dca1984490805b0c0a1924651848d060e25a20c5c6d702c225c4029895d001a0bac47186e50cc224843b280e10de60f644b4895b1aa21bc44058958830f1234139884d18f23aba0b0c6e7030e25741758a3911c638e4490870302c205c44ac418785d6238c00d837f12cd05f63418f4082c30a841ca863312d235442794157849a2482078c3d9001902ae04381ff03c2149a052c3ef0019028667283ef1206125c006408d98de186a031c5c312b5015e44087f711061d2402b84a1014a055a020c04104b202aa020c0ab008221346f24041891a194c02080a10fee1562020cbb9091a194c302862d0632091436f848d0c0a194c43b8879110209cc4268ac30fee0104316861d0936179c33f850f02c20f0a027c60500c61e1443c8ac302d6220c5118f6510ee21345dc82730ca62b9c1a0804f048a0bcc7d8803e809f194c0be80630f0a21dc426888314de21e45618a231eca05ec382804e80d705f4031878510ee21344418a6f10f22b0c5118f650ca605ec027860502d62ee4139895f00d62b9c1a0803f048a1c12035c7851106288c7b2892114de194c05c819500c61e1443b884d0ca61234302862d0d1633ec05c404f891a194c302862d0d1605ac02789f3011a01ac4b38e6501e1013e4dd8bb900b20f8c027808d12cd05ee3028877109a010429082630535018e32980630db221e4561875315d5018e30286530db621dc4418879109a288c5378ac300823d940b58ae701720d04031817b13d626fc0c389fb080a265c1f383e1122a00644b4418787fa1c5c38a84c50d2e3bc434382ce82f70ff4171834102f606540c3813b13e5061e302816b0bc604ec4bf89bb0322064c4b3417b926204ee29c81f280c70ff4163818700c624cc49182e3081624ea031c2c7030e062c1fe806305c627ac4c083ad03da0ffc4b4813b132d018e0ca817b1312178c202819300c506560f6840b005225c20c5c3fd11ca23cc47a81830816144c47e84b7039d061e1fe83a302f6061c01788f311ea060c2898a6d096e062c47e88e30bc6064e12b858083170de45bf824b1e65061e49988df131a24c20c1c8f30a7223d20bec65306722b9a0bdc92912ee00bc47541758cfa19fc2ee416b8ca6192a0b3c6050ca601042ea878f0bb220f42ef867d165a09141438bb90c5e1a342e94083805e263449940639f7225ca01fc48d0c5a0c640208063007e1e4c288808302c3153c0e6892e82b719fc33e8a1f0ca611ec681837c824718441ed86b906c2048a098c61107b611a42d885670d7100b601689868257193c2db41138de20f340d1817a8207142c2d1852481f711ec296881b102e1e04515887511da0964122867f05ee05ec0d640e383fa0a0206bc493052e18ea058cc89059d026e1f880bf07e20fdc4ae83e7131610344d840798a722c7200fc4150931003603c893d0162003449f809b129a007c329860d1201031e50a8df6803f007c1f88942813f0dbc20a86f1079a26e413d407998ba007e04f80b1003e250403c800d127e031c36e888314de37dc7a440d38c3a23b4301843a818f007c095407980f2027e4a6809b8526026a03cc0b1003e2504006893f128a22a41f389011eb237dc3df87bd103228ac03c867b0a0901e6058871d12ae007c4a083e712023d64076800d127e37dc3df88190df216840a68447181e31cc225894e803f027c006893f003e0ffc1b787e1147e0ea43f2887b11161f3c22280c701ae255c060807901a5035e1b784c7062a2cec336822505ad034e05883db0e3e1b6a063c0b10e3a255c06084c5193e056a04fc0b1003e1f9443d8b82803f007c04f85a1029a111c14983d318e625343328901001a24fc1ff80b1001a24fc1b78945115211ec32986df10ee21e451f87cf143e2b0c1d485250a5a0c34361850d01d6148c1e582210f49027e04f8957018e098c4a6409f8df2327c262809f0136)) (q (ReplayFast.packedGroup 6 0x11a4025891b07fe0dbc5b28877147e0ea413a862913c2005c084869d02a9005e025891b07fe0dbc5b28877147e0eac0008913018a0662000c0010076000400b890502be190c080891c80770f7448440178002072400b804b12362d944418a6f0002301c1f08902802f005c47f800107c2240c025891b16ca220c537815f0a4207b4131891d005f0734098401792120f74000c5210002240c6728263123a006c67183eb120e057c025891b16ca21dc4418a3f14461e8400b890507fe0dbc1d483ab04ea185c308843f061200bc47f833d0cae093457682b1038200ea017c15f0c2e0c8c025891b08d204c4162867b047a209200bc04b12362d9443b82730a4200044818ce504c6247400d88dd19c6057c1bc86710112005c47f86a3052a00bc7488135107603a413080f4802f00044818ce5003623741bc804b12362d9444187a110ee09cc0af852104c62474671833d002e195415582751a8e2dd408d89151686171c0604017849a338a000c9070096246c09f890706d20e340af804b1236148448588a1121218d400d826311ba24745b28877110629bc3bf8d31169e036c47f823d048e022c00087790f26010c4828295002e01ea021c7cf147e0da41ff83a905120204021831302fe1bd41e54017802e070c161415f82be19ec025891b16ca21e456188ec82bf057c484852104c62474025891b16ca1be40a684471222112c34b89150e3e05ea0b0c4c51221057e1ee89070096246c1f58903027f2d944418a6f092e0292068c0d10e01039e1ae8454819715b42ba854d0b0901be037808f123a07c44d9804b140e02941f580cb12e101be09f808f123a03244b880e70096281c014893b139e23641f0865905260b3c4cf83eb0cf61a1c34189b3049a3a2419e858b0a2a01bc4258d850e4200c44c48af113f501be19e8a230f5a113c39f82ff05f6100c20085d700de0b542ee413f8192034c4b840e78096281c06489710052068c49d40d5830a0792065c40d07ba267a064c04b0446281a05fc0df024a016c06540ab8a7a2ecc24384b308fa13b46bc856c815314c435f404b8dce02ac05f82eb06fe02a4025802101c2196c05580bf014a0324160884b14de10c406a40c984ae0352025c0ab017e0dfc054804b015602fc175802119760352025c65b019202ac05f837f01520e54175804b0dae008451c83dd127624cc47f899d07d21bc40c580e7101503561f5818a81930bac01080ab017e0dfc054839501920fc448a40c987d60fc40c58905114205e2055c04b03f501fe1ee8c20802b084c1b086b50156005203ac21300ea0d8403f40279d36009c10040c3839a0b3a04ac4c50fcd012e37380c902be058402580bf0dae0e6c1ca865b0c0a04fc061801b01aa19bc4f588c5137612a4128805b091a081465184ad012a11dc23f827904fa26743bf8ed909a21edc1a18273109a17ac2d685ca827f0e6c01040c985d6012c05f80210036057c08a404b841e0c1c248813f05420944279804b019229340548171130210ac0b281ee82e30e6c74940c98192012c1838491027e0a8427986050cae094447a88e502e2057c10680a911ba03b40fe40c9860e04fc65d815f0151012e1838491027e0a8427983a30192080c02588f501be0672025c307027e124415084f3040603240678d670236094452680a9095603b40258b151229080e69b85f310ad06761f88202827f28e40ce8923027e05c20cec49109e624cc0ce82eb11bd06763378605091a04940ce83fd1d761f243e587af0ff218b42a8868b0b8e1c4a0cec66f0c0a06720bcc50902f1083e1f581608403004c100420592ea25fc00d88e481cb12140728b9684030044004820084071b0446e4201807221ba0c3c5090c0a11ec0c38e7483ff053422387e683fb11ec10241fb8dae057c373839b08e903d617280f480db0b94036400d8e0e00320fcc2e5053d07de1fc800c83e70d6400641eb869600320f1c2e506c5078617282dc839f0b9413641cd8d1200320e4c3e50019070e1a9800c837f0d5400641bd94b631ba0ddcafd02b506e60178933162224920ccc8dd024a24520c1c3ff1649050e08a89668283050443b82a68283213462a413f9c721c0a04ac0951cca050c19782330539034e1fa800c80bf15342b9405d8a9a14645a2859f0ae6080c0c74021803a23f401088e900ba0fac47183dd11ce0da437883f111ba196c373839506fe23d44798c5700bd017600e88fd004223a41f588e307de003412b88fb07ba239c01ac36908c5007644e86fb028200d4149805d11e61a0c2258b61024623d429986e311f6193400e4035828200d437288fa806b1be434386831e36131409f800b11d2034c01a413f8d0e1a0c78d84c5027d05060a086f90d0e1a0c3538f1b098a1c4a0a0c29300ba23cc22588f5028223ec33082291a360bd446f4141828200d601a88e4828319142d083d311ba0a4c479805d0d06112c47a85090df622740b6814111c60fd414d806c828323f45c18131187a237a069c02111fa034c344800d0d061a1c78d867b004223f444e88eb098a03040238b8311c621e41fb8a1f1586141446e40d38d061a1c78d88f30a2a1a2400686f70cf6131406082a317a61814023818311c6028c1fb83e10ad21a2c10e871880bb05340dc403582820b1c01a88e300ba11ec47982cf0dc21a0c34384a502b9) (ReplayFast.packedGroup 6 0x1a1c33d802700da014412b86df10f22b0c03e80130012004404288ed10e101f60a888ed02850146020867b0c8e37a2020c1cd0d0e01b402580c1027213146448e2300260024008846708da163c083843b0c8a01f2013c06d0096009c25b84c500a21a1c0e68c891c46004c00480111de20804233846d075a1a6432980410876041c03ec7e704ea0cf403dc24d1c15014601383c50df1009e013853307e61c4a020c041071d00ee1f98718804f009c38b402f87c215a40c74027818201b4025809b0112009c04a857503ce0844071802f1352030c05880a3007500be000801d009626c406086470c0a268404c83fd0a4203840178435040a1b7c43b8883147e21343a4815302b2049403d868b0c5e0e940288482805f1484060806d012a021c50e86f9191200bc28c82c70242167a017c04b0b09009e04d80c100da012c013801b004214dc1088575016a1684223819300e60e3c009800900221424326802f143a0e8c03e80b99c32321a017c43518b205b41f08c86804f026c0368027075a08442728574804f026c036804b0172009c041811513e2259c27284350aea25fc21681c9005e385205cc09b01120304036804b0cf61a1c0e68201016a038c01d8435014604544f88967008e25fa051c3d517a500ee50e8083007614540ae8634813701b4025839d0146020c14982cf075a030c2ba868703aa085c0d8809b17a60802051c0c100da012c05c801b004214dc051814d088e01cc1c7864d02f61b7a05cc06d012a028e2f78574812b05342238c8480db1a5c0368712808311ec020408393e2065c4d4406d8d061a5c036407b8e2613142be807b00e62f9c778407b8d0601b637c868309b6140435b86bb001a11bc025846500d901ce0a684471de101c60c5896e80a7014c4d8403181d200ae077802b07c22492015c0f500e224c401889230056194c36f88831446020c04a807311be032451b407382920424039807b03560332041c071126200c4491802b0526034c16380a30212020c2a284730081028e03889310062248c01580d301ea237c0f8804f0e3a005c01d815d059e0a8c4998507007900ae07a807112620eb446f81f10a7224cc018892301a6194c36f8877110609cc51180b9009e1814051871d002e1a2c0ae802b0e2502e61d688df03e2025405c80c999720ff406440958e3a005c16780c10d060252018c071126200c429c83ad1266162446f403180e224c415a810911be0ffc1b7829301ea194c0e58077002e24cc01d803080f70a4c6b585bb00f60b3a07ac3f7000101c629080ef04c6005c03889330036237c222857d02961a5c0ff40f38dbe21e45618a1f08f61414085816b035a1882038c3f7000203a432986df10f22b0c50f807081df0fac49340e9809624e206dc15b0a0901c628488a5125211ec5c985050a4a040c07580d90b4a049c03880d2819b0de47c48491002e0ba402c809707420a6432f83bb0d9e0cc421c40c98c2e005a062c6c70c3214a204ac687012902be12b80af0ca6045c05089230d920da40fe81b8815f095c001865301420f7422b40a188f60e5c56c87bf0d8e20644e6408f88f2005c29082630292194c04786de813b180c3028044811f11ec32988b91342095c43c8881143e2b0c3fb8d2f10ea2e5c31080ef0c061b2430487270e9a045c52f8f2d12ea249c2458044811703b4218407f8426149c0b98089015e01fc096405f829a017a040c3e7000101be0768600807321e45c14017802e03244b84017802e01ba014c1f10001005e1f08039005224ec0798c3d10f22b0c50f89cf11b2267c04780170a0a19ec0dd80d280f71a0c25c406f80de23f201cc04b140d00be32286470a060f6c35e4001802e241c1ee8000802f012c48d8b65110629bc0008445014100064848039123a00bc025891b0e3a01ec045888314de21dc44580010e162ce4378890707c229744814001802e00e448e80c50d1e02040f38909005e012c48d807b10f200042bc8913158621dc426890b0b8e07142b985750a720eb427c891511ba0274020848d0b9207d423b834702cd031604081e7121200e448e804b12361c7403d8017000215e4489808b10ee222c302870d0146171c48a85390ae5022e4848039123a00bc025891b0e3a005c00089130116240c2a581628117242401c891d080a1c92040c90900722474017804b12361c7400b86470172102c02740398096246c00b86050002244c2bc803b0072245426280a30d161c4a03dc04b16ca246a01dc2c70dc100e637c8683030100be00080c31225005e00b8903005e095c481804b12362d9443c8ac3110629bc000891307220e6436480cf059e0004489867b0d0e1a0c311891108e62d9a017c0171206012c48d8b65110629bc0178b4f007500be01c891d002e240c01788868073012c48d8909002e240c5b2890b11421c7401c803a80871c7401c403b8392241a01cc10f0de210140e3401799c6005c47f890907c2241c01d83fd07fe24141bc8039077500ee19e804b12362d944418a230002244c228871d059e2474343868302c2030201cc3791212005c47f833d0096246c5b288830f4200044898275052e00e41d0823d0cb20aaa01cc10901fa044401c824a802f0f844848001122611a44838017120a0de435082950d4613d40ef856b13c2101c21280cd0ab6124200bc0011226))) (q (q (ReplayFast.packedGroup 6 0x10b4001814d0a76003400f8217012e06c4190859f0782146428e834480472574493841f187a2854265401f885a07440e9859f0da60ef2006c00b002e012c02981e7066a00744ae89751832249c08b81be8007002c00b800302660b3c006401d8e3a2baa00cc0b301a60fdc0f18091042d00560c1836f00ed004e38e823e8023079c21686a112ea04940c1836f1519003e12b8b010001003637c83d30002002c00b804b0006014c0048263001a2574076810a801b000c1e980010b42002c00b804b00a60c5c45c89a101a62abc50f8ac301b5002602989a9010604544b388c513760164003c0190101000e02580030c8a001c711800906ba1afc23e838f0c920eca004c04b000e000c32b8938800f194c001c0090cca1a0c1f8800100260f7405280030042001c0068a5b0119003616783eb0286257c456895b01c22bf407d4007814a0f741f880010d060b3c1f583b30dbe220c43c8a6f143e2b0c04689210286038467e400380120fc4000801307ba002c34183eb0426000c18883b3000e140c0068537001e007400882130a6e003c33b855f00fd004629b82370df20e2c2808c10801f06cc238400d800e0ecc00585e50a6601d424883b30039001e1d980a50d060fac0e7830109820c441ee800b002e0cfc35d8351002a078429b823701ae008c00384571bf5001e4ad86f1003d000e109800907e2000400980a507ba1a0c167800b002e000c29b800107d60b1c003800f001a25642da845701f20fac0578958801b0fac2228011115a257c332806306de105423d80271082212c42488450f9e1eb40c880490072003412c8025022613ec01d400d86de10540c88049007211ec37882ff001a009408980a700771694269400d88f603ac39b80fb009a1694006403988f61bc4176867f02260034075804d0e6d009e23d860506de1bc443a816b11da0914176867f03221f4c40a875b02060dea007c3eb0cca259c46289bb132a0da44bf84150c0a011c24b867f0f6e1ef43e78a2b1d16044a003c13d026e05bc7148118800700241f88001002602941ee868307d60b3c01380030072001c4b3812f1329001e00483f10002004c01380a5000600e41f5806f12d21234003811b1cdd001e0048683059e012c1f583f10002004c0138003001601d4109800706c211940544007800602440438429053a003c0038067186100e61f880010d060b3c1f58921007624c2013c0a507ba0fc40008683059e0fac0058017004e00e44ac897f007703b405740398016005c1f583f100020f740528445007600e403189690de20dbc2848605017a1b7a01cc0ed08ae0e4c509803880771a0c1f582cf022e259a013c0270076259c4ca8c07117e343a01dc141007604ac4ad403b81da12bc1248b050f6e1bfc2f040278542008e4ac84571c3e077200ec6830622024c31b4013833e002434183eb059e02940388369009627c407682570141002602580091c460e3c22383f1014a0f741f58001133a01c412b83690026084c2dd83ad13e203b4050401380960fac03883dd133a0da4052825707e2000426188d51396002c00b802101be0e5c3db87bf0f7a1f3c3b988191456004c16789f101ca164c08985dd082a105c20c89870bae015401140138c0e19f430f4009803a1d2c004400d87960f3416880ac8013002405283dd07d60934209872d190d00261f5801d0e961f9c6438009001a00845c1888314de0f741f8841318de0002006c00d00060fc40d28c59000200460638b828013004c004801108da119c0228c591c2a029200ec1cd003a009c18e83eb1c2a05f2013c6870012004c008846d08ce073433d80450fce09341f58e0903ba05f200ec687039a19ec6f482570079003614983ad09b1002e025800d003a19ec0e683eb0016131471183c702f9002e013800d001613ac01d403d87d6321a013c6f7003b0034036804b059e0fac00e847d0a061be41c485a1029a064c272861705c60e3c643864d1c3201ca00ec00d003a084c167804b07d601b405a80270b42111c0c984e5071e004c0048011190e10dc233846d01da161c0398c0f007a287c3f388790dbe193c31e403d87d6321c025838f000604c462c80a50c8e3852013c00d007a0074025800b09b60d8404b86bb0d7e0f6c38887dd08c9007600682cf003a01ec01e87030082007403d800d007a1c0c05a802707d60b3c036804b088e064c272838f190e1f9c098864710fe06f412b80f10c3501ee006806d009611f428183890c2e0b8c37c8501029a01cc781838f020a3162013c00d07d60b3c036804b00f611f428183890c2e0b8c34d86f90b4205340c984e5004e01ca03dc01d001a0fac02582cf00da00f438180b50082111c0c984e5071e321c0708c3d1c1a092405240418096002c2b684b70b0900f61a88c2e804f02e41c7400d80821d2c006401b924e006c498400d80821be4036804100fa012c1c78027096e136c00480130022119c280803d0b62048c1ed81070fce191435d800d04ea0cd403d403d80da01f40138041059e069425b8ef10a12012c01e838e804f02142d080c100da012c03e838f00820b3c0d28009002600442368437004e158c039864d030d021602086f880fb0104028c14d0df10106013806d0d0e01f40208095190a1314028407d804e012c71184c5029a01462b984e90bdd01060208647039a) (ReplayFast.packedGroup 6 0x1a401f811f00ad004664a805b01a217c2007c61d0c4a02740ab400d800e0f741f88001001311e404640078096000c0a6800b002e014c0068009001e1454008871d000e2564205801300422d8c43b88830f9e222c511809f08a600744ad40138006009400740078006003c00380250041001e00580170096014c0088003001e0b3c0e68009002625dc458819b000e115a009c71d0a2a05341b3840b0a56106c5b18b71000221dc06783e70f9e222c03c809f132d0046001800f059e0734025814d0016005c029800d12ba095c18b873a801f002402580030016005c029800d001e25744d489750022023c0fb80011bee0c5c52d40118012002c00b80030096014c006800f12ea26a44ae88b9004200440bc89aa8023003400580170006012c0a680530012003c4ae897506ce26a42a68519002a167c0c4817713161bc466981831889003e38e805904c6065c0a4896712fe102c295841b000206842a681888013012c0058017001e0024008801300b205242c240138016005c0258011001e0034029895d135226ac284801303ee0004076831701ed004e0078011135200344ae800b002e012c0048053011e1612008c04b0016005c029800d059e19ec0e6801112ba0c5c18d40118016005c00483ad0042000c16781cd0cf61454025814d00a6003438e8b6310ee220c3e7888b1446004c3268011080a1bc465f84510b8e167c0bb83cf079a0b9c70440138026000c00780090036007c01183bc80370eb428a84b303b2006c2678bd2804700240058017075a00840258053000605340068b631106288c38e800f09220b3c0e683fd08a611440f381f1067a00041f3802308d20a5421286a901ba15aa011c925114a24a40218920803f000c28a8377001e002424882cf039a0eb4006814d0da20e041c28635089204342a183270046007c1d883ed0d4e10e2011c345074d007e1e08299012e038c26780d4802700240058017075a00840258053000605340068b631106288c43b888b0e3a003c24884b3059e073433d8515010e140c00985750b8e32fc008801b003e0ef43688381008a009a00fc08701120ff42208453003b0f9c014401b875a322c0a28005036d004638e801103e200041f3816312b5004638e80108027014c5b1888314461c740f3853b0026082c229863507fa0e041de401182c601aa004c00302a20044006800b002e012c004401980a2000a008c021001a002c00b804b00a6000c0a681510021003e001854d0a32003c010813d0a6e1592007c00d0016012c00a80190a72003a00cc003029a153428c859f036215ca007c0170013014c007814f001100560a48003029a153428c859f001a002c00b804b00a61be433d81cd0c6a063400a857309d2085a00ac539078e003e01b895c801b002c00b804b00a6000c006800f029a153428c859f07ee0004259801900be14e400a4019800207440178015823a0452009c34503b214742cf400f80960034007800b002e045402983f7023a0002007c00d0006053437c867b07ee00041f080d3001612cc28a8569002e012c029800f0e3a2d8c0f88aeb11060cf45118a6f0056114c0ca83fd15c60de402786a0801f005c0258053029214542cb89ab062e00544ba800f1bce1c82007c23d083e34cc0888bbd08910036001814d001600840068515075a04a4055400d8042000c0a683f700020f84069800d0016005c02580530b16016408a89a11172004c00c800f047a3e2c18b801b08d20b341628061051d006e30280f28033153428c85371822167c2b981d1031d003e001814d0b2e1be433d83f70002034c2c589ab1172268418b800e8027000c0a686f90cf6034c00580170096014c20f8824801f142423d8625109621243d6881915763e0429280eb01b2069c17e82d305aa17fa006c00b002e012c0298003029a003400780d30df219ec359856d0aea133c23780310026007c010401380060534007800d0df21acc2ba84cf08de00c42b686b10d5619ec1fb800101a60cd400580170096014c24086590026137c20f85550849003e00580170096014c00c801d001e07dc0df80010036072432a80830dbe098c070888312ba29bc7c2400f8016005c025801d00320cd4029800f12ba053c4d4400f802e1c741318197006e0f9c007401d8032012c001814d0016005c029800d066a0b3c0e686b30aea133c23780230e3a2d8c00e888303e2288c000845107ce1014013c95b02d2249200cc00300420064012c515075a03fa00cc0210016005c025805300060534008c05912ba26a404781a8801b02cc216800b002e000c0a6800d07ee000401280210032085c0e881d303ae167c5e986d30a0e146408a826301c2165c4d580110c0a009c1de8974804f005c37881830ebd0096001814d001a1be435886b30d5619ec069800b002e012c02981490cf20d3c1908031003e15c42e3854d004a042455f402580b204544d585090922109423d89b4803f0eb41038114801b10b400580170096014c00681490cf208240f5831f064a0c8431a801f075a01644ae808f1351007e001814d0016005c00f83d70b3a009200fc04b00a61b4436983870df20e045d9867b0d620164203895d008e25d2006c003029a002c00b8021001a007c0eb80258ae21acc37c401f8096014c059846f03e6085c1f381b50c7207e4011400d8166)) (q (ReplayFast.packedGroup 4 0x220453787f71892006a00fc003029a2c0c00f80070096000c0a6800d001e032c38181e70026000401083eb014a00741f580150dbe220c43c8a6f0e92287c561815302362b4c756801a803f012c001814d001a003c06580070c8a19342bd401d802a1b7c441887914de287c5618ead12ce12bc498401b92ce289c4bf401581c2037c4b3401387e2001a007c00707e2004c29b800707d6012c00680a50002003c0008003000e0fac00580130a6e0034052858b002e00541ee8010802b001c052825707ba00d430d40138096000c00380a507d60034109805f07e20004007800b0b16005c1ee801104ae11e42d9401192be22b40a1895b12d21bc4284847b0ca61b7c05d887901d6036450f8ac31a561ccc7c085050cfa176a007c07113f227c40768db30115003600180250276001c1ee83f100020b3c33d83eb014a012c005801700420034038899d13f2037c12b83030f7a28ac3a087bf0ee6012c0d7800f1272016c0a38055017e195c4d182ad03d233e419b84f6801f012c150802d082a1382006c003000e0fac005801700420f741f88001059e19ec052858b092200344af88ad12b625a45b2865310ee220c43c8a3f109a1d2456180b712b2003c239847708fe2d9c06780111242039c04e8bb91d0a08842468b6510ee21345dc82730ca6) (q (ReplayFast.packedGroup 3 0x27c412b8009133a334c3db87bf0f7a1f3c44588191456001465d89d5058205d4283802d112e1c8c04f400987ba001a002c00707d6003c0008071009600342e780a504ae27c423d843100661efc3de8819145603143114001800e0f74002800d0016005c00780210006001c1f58013000202942c5800900210016009800b001e0084001814d000e0fac025800d014a153428c859f003e13e428180190cf61acc35786a9003629d42b2852f07ba118400081db043a110c196800500ca0b2c00e80150c9a122c212401b800e0f7400f800700321acc001814d002614c402e4015802a3b3412b845708c5005600a86df1106) (ReplayFast.packedGroup 0 0x12c00580170006162c0a68007088a02941f5800d001e008400089cb00e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1862849 : (runProg 6 (evenMask 217) (s1862849,get4 s1862849 0) p1862849).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h36 h44 h48 h50 h58 h59 h92 h94 h100 h120 h122 h123 h125 h126 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1862849 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3666,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z791,(R Z4152 u48 48),Z791,Z791⟩,Z1555,(R Z2487 u128 128)⟩,⟨⟨(R u7 Z314 7),Z3863,(R u7 Z314 7),(R u7 Z314 7)⟩,Z928,(R u50 Z1729 50),(R (R Z2777 u56 56) u62 62)⟩,⟨⟨Z478,Z3961,Z478,Z478⟩,(R u94 Z1104 94),(R u120 Z2053 120),Z3221⟩,⟨⟨(R Z625 u5 5),Z4042,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u121 Z1274 121),(R Z2270 u100 100),Z3458⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u1 Z814 1),Z1580,(R (R u50 Z2565 50) u58 58)⟩,⟨⟨(R u7 Z341 7),Z3897,(R u7 Z341 7),(R u7 Z341 7)⟩,Z970,(R (R u36 Z1843 36) u44 44),Z2843⟩,⟨⟨Z499,Z3981,Z499,Z499⟩,(R u71 Z1161 71),Z2117,(R (R (R Z3288 u48 48) u56 56) u62 62)⟩,⟨⟨Z663,Z4065,Z663,Z663⟩,(R (R Z1338 u92 92) u122 122),Z2329,Z3515⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3775,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z866,Z1603,(R Z2645 u123 123)⟩,⟨⟨(R u1 Z398 1),Z3919,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1012,(R u101 (R Z1904 u69 69) 101),(R u57 Z2923 57)⟩,⟨⟨Z538,Z4001,Z538,Z538⟩,Z1196,(R Z2167 u122 122),Z3335⟩,⟨⟨(R u7 Z710 7),Z4088,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z1392 u92 92) u123 123),(R u126 Z2374 126),Z3570⟩⟩,⟨⟨⟨Z181,Z3822,Z181,Z181⟩,Z892,(R (R Z1657 u92 92) u128 128),(R u120 Z2691 120)⟩,⟨⟨Z453,Z3941,Z453,Z453⟩,(R Z1073 u69 69),(R u101 Z1939 101),(R (R (R Z3078 u28 28) u44 44) u58 58)⟩,⟨⟨Z577,Z4021,Z577,Z577⟩,(R u120 Z1228 120),Z2214,Z3412⟩,⟨⟨(R u71 Z749 71),Z4123,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u126 (R u94 Z1533 94) 126),Z2420,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3689,(R u65 Z23 65),(R u65 Z23 65)⟩,Z797,Z1559,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R u71 Z321 71),Z3875,(R u71 Z321 71),(R u71 Z321 71)⟩,Z940,(R (R Z1762 u100 100) u114 114),(R u126 (R u120 Z2794 120) 126)⟩,⟨⟨Z482,Z3965,Z482,Z482⟩,Z1129,(R u57 Z2067 57),(R Z3233 u59 59)⟩,⟨⟨Z635,Z4049,Z635,Z635⟩,(R u121 Z1280 121),(R Z2275 u100 100),Z3477⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3733,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u1 Z830 1),Z1585,Z2604⟩,⟨⟨Z360,Z3901,Z360,Z360⟩,Z982,(R u37 Z1883 37),(R u120 Z2888 120)⟩,⟨⟨Z509,Z3985,Z509,Z509⟩,(R u71 Z1169 71),(R (R Z2141 u44 44) u58 58),Z3321⟩,⟨⟨(R Z673 u30 30),Z4070,(R Z673 u30 30),(R Z673 u30 30)⟩,(R (R Z1363 u28 28) u59 59),Z2356,Z3530⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3782,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z875,Z1615,(R u50 (R u36 Z2650 36) 50)⟩,⟨⟨(R u65 Z421 65),Z3923,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1020 u92 92),(R u37 Z1908 37),(R u57 Z2927 57)⟩,⟨⟨Z546,Z4006,Z546,Z546⟩,Z1209,Z2188,Z3339⟩,⟨⟨(R u7 Z720 7),Z4094,(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1468 u30 30),Z2394,Z3577⟩⟩,⟨⟨⟨Z261,Z3830,Z261,Z261⟩,Z904,(R u37 (R u1 Z1678 1) 37),(R u37 Z2710 37)⟩,⟨⟨Z457,Z3945,Z457,Z457⟩,Z1079,(R u37 (R u7 Z1962 7) 37),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z587,Z4026,Z587,Z587⟩,(R u57 Z1242 57),(R Z2221 u123 123),Z3430⟩,⟨⟨Z759,Z4131,Z759,Z759⟩,(R u94 Z1538 94),Z2434,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3707,(R u65 Z32 65),(R u65 Z32 65)⟩,Z802,Z1564,(R u121 Z2525 121)⟩,⟨⟨(R u71 Z330 71),Z3883,(R u71 Z330 71),(R u71 Z330 71)⟩,Z948,(R Z1813 u100 100),(R Z2829 u56 56)⟩,⟨⟨Z486,Z3970,Z486,Z486⟩,(R u7 Z1139 7),(R u57 Z2080 57),Z3257⟩,⟨⟨(R Z647 u69 69),Z4054,(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u37 Z2291 37),Z3503⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3745,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u65 Z847 65),Z1590,(R Z2618 u59 59)⟩,⟨⟨(R u71 Z367 71),Z3905,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z996 u28 28),(R u101 Z1890 101),(R u120 Z2898 120)⟩,⟨⟨Z519,Z3990,Z519,Z519⟩,(R u71 Z1175 71),Z2147,Z3325⟩,⟨⟨(R u94 Z681 94),Z4076,(R u94 Z681 94),(R u94 Z681 94)⟩,Z1378,(R u126 Z2365 126),Z3545⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3787,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u50 Z879 50),(R (R Z1628 u28 28) u30 30),(R u36 Z2657 36)⟩,⟨⟨Z441,Z3929,Z441,Z441⟩,Z1025,(R u37 Z1913 37),(R u121 Z2943 121)⟩,⟨⟨(R Z568 u44 44),(R Z4010 u48 48),(R Z568 u44 44),(R Z568 u44 44)⟩,(R u120 Z1217 120),(R (R Z2195 u44 44) u59 59),Z3372⟩,⟨⟨(R u71 Z733 71),Z4102,(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z1472 u30 30),(R Z2406 u48 48),Z3591⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3840,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z915 u114 114),(R u101 (R u65 Z1704 65) 101),(R u101 Z2729 101)⟩,⟨⟨Z462,Z3950,Z462,Z462⟩,Z1088,(R u101 (R u71 Z1988 71) 101),(R u57 Z3118 57)⟩,⟨⟨(R Z596 u92 92),Z4033,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u57 Z1250 57),Z2253,Z3436⟩,⟨⟨Z770,Z4137,Z770,Z770⟩,(R u126 (R u94 Z1542 94) 126),Z2468,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3713,(R u1 Z38 1),(R u1 Z38 1)⟩,Z807,Z1569,(R u50 Z2544 50)⟩,⟨⟨Z334,Z3889,Z334,Z334⟩,Z961,(R u36 Z1834 36),(R u120 Z2836 120)⟩,⟨⟨Z491,Z3975,Z491,Z491⟩,(R u7 Z1148 7),(R u121 Z2102 121),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z653,(R Z4058 u48 48),Z653,Z653⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u101 Z2311 101),Z3509⟩⟩,⟨⟨⟨Z88,Z3754,Z88,Z88⟩,(R u65 Z856 65),Z1595,Z2630⟩,⟨⟨Z386,Z3909,Z386,Z386⟩,Z1002,(R u101 Z1896 101),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z525,Z3996,Z525,Z525⟩,Z1184,Z2156,Z3331⟩,⟨⟨(R u94 Z697 94),Z4084,(R u94 Z697 94),(R u94 Z697 94)⟩,(R Z1388 u92 92),(R u126 Z2369 126),Z3564⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3813,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u50 Z883 50),(R (R Z1632 u28 28) u30 30),(R u36 Z2667 36)⟩,⟨⟨Z447,Z3937,Z447,Z447⟩,Z1050,(R u101 Z1934 101),(R (R (R Z3073 u44 44) u58 58) u59 59)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4017,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R u120 Z1224 120),Z2203,Z3386⟩,⟨⟨(R u71 Z742 71),Z4117,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u94 Z1528 94),Z2412,Z3596⟩⟩,⟨⟨⟨Z289,Z3859,Z289,Z289⟩,Z921,(R u36 Z1725 36),(R Z2748 u125 125)⟩,⟨⟨Z472,Z3955,Z472,Z472⟩,(R Z1097 u30 30),Z2011,(R (R u126 (R (R Z3205 u122 122) u125 125) 126) u128 128)⟩,⟨⟨Z602,Z4037,Z602,Z602⟩,(R u121 Z1265 121),Z2261,Z3445⟩,⟨⟨(R Z782 u48 48),Z4144,(R Z782 u48 48),(R Z782 u48 48)⟩,(R u126 (R u94 Z1546 94) 126),(R Z2482 u128 128),Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3668,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z794,Z4159,Z794,Z794⟩,Z1556,Z2488⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3864,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z932,Z1730,(R u126 (R u120 Z2781 120) 126)⟩,⟨⟨Z479,Z3962,Z479,Z479⟩,(R u94 Z1119 94),(R u120 Z2057 120),Z3225⟩,⟨⟨Z628,(R Z4043 u48 48),Z628,Z628⟩,(R u121 Z1276 121),(R Z2271 u100 100),Z3469⟩⟩,⟨⟨⟨Z61,Z3721,Z61,Z61⟩,(R u1 Z817 1),Z1581,(R (R u50 Z2566 50) u58 58)⟩,⟨⟨(R u7 Z342 7),Z3898,(R u7 Z342 7),(R u7 Z342 7)⟩,Z971,(R (R u36 Z1844 36) u44 44),Z2850⟩,⟨⟨Z500,Z3982,Z500,Z500⟩,(R u71 Z1163 71),Z2126,(R (R (R Z3290 u48 48) u56 56) u62 62)⟩,⟨⟨Z665,Z4066,Z665,Z665⟩,Z1341,Z2336,Z3519⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3776,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u50 Z868 50),Z1605,(R Z2646 u123 123)⟩,⟨⟨(R u1 Z401 1),Z3920,(R u1 Z401 1),(R u1 Z401 1)⟩,(R Z1017 u92 92),Z1905,(R u57 Z2924 57)⟩,⟨⟨Z540,Z4002,Z540,Z540⟩,Z1199,(R Z2168 u122 122),Z3336⟩,⟨⟨(R u7 Z713 7),(R Z4089 u48 48),(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1393 u123 123),(R u126 Z2375 126),Z3572⟩⟩,⟨⟨⟨Z184,Z3823,Z184,Z184⟩,Z895,(R u37 (R u1 Z1666 1) 37),(R (R Z2697 u100 100) u114 114)⟩,⟨⟨Z454,Z3942,Z454,Z454⟩,(R Z1075 u69 69),(R u101 Z1940 101),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z579,Z4023,Z579,Z579⟩,Z1229,(R Z2217 u123 123),Z3424⟩,⟨⟨(R u71 Z751 71),Z4126,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u94 Z1534 94),Z2427,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3690,(R u65 Z25 65),(R u65 Z25 65)⟩,Z799,Z1560,(R u57 Z2499 57)⟩,⟨⟨(R u71 Z322 71),Z3880,(R u71 Z322 71),(R u71 Z322 71)⟩,Z943,Z1765,Z2806⟩,⟨⟨Z483,Z3966,Z483,Z483⟩,(R u7 Z1132 7),(R u57 Z2070 57),(R Z3234 u59 59)⟩,⟨⟨Z637,Z4050,Z637,Z637⟩,Z1282,Z2276,Z3495⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3739,(R u65 Z66 65),(R u65 Z66 65)⟩,Z833,Z1586,Z2607⟩,⟨⟨(R u71 Z361 71),Z3902,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z992 u28 28),(R u37 Z1885 37),(R u120 Z2889 120)⟩,⟨⟨Z512,Z3986,Z512,Z512⟩,(R u71 Z1171 71),(R Z2142 u58 58),Z3322⟩,⟨⟨(R Z675 u30 30),Z4071,(R Z675 u30 30),(R Z675 u30 30)⟩,(R (R Z1364 u28 28) u59 59),(R u126 Z2358 126),Z3531⟩⟩,⟨⟨⟨Z141,Z3783,Z141,Z141⟩,Z876,Z1616,(R u50 Z2651 50)⟩,⟨⟨(R u65 Z424 65),Z3924,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1021 u92 92),(R u37 Z1910 37),(R u57 Z2928 57)⟩,⟨⟨Z547,Z4007,Z547,Z547⟩,(R u120 Z1212 120),(R (R Z2191 u44 44) u59 59),Z3351⟩,⟨⟨(R u7 Z722 7),Z4097,(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1469 u30 30),Z2395,Z3578⟩⟩,⟨⟨⟨Z262,Z3833,Z262,Z262⟩,Z907,(R u101 (R u65 Z1692 65) 101),(R u37 Z2712 37)⟩,⟨⟨Z458,Z3946,Z458,Z458⟩,Z1080,(R u37 (R u7 Z1971 7) 37),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨(R Z593 u92 92),(R Z4027 u48 48),(R Z593 u92 92),(R Z593 u92 92)⟩,(R u57 Z1244 57),(R Z2222 u123 123),Z3432⟩,⟨⟨Z761,Z4132,Z761,Z761⟩,(R u126 (R u94 Z1539 94) 126),Z2462,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3708,(R u65 Z33 65),(R u65 Z33 65)⟩,Z803,Z1565,(R u121 Z2529 121)⟩,⟨⟨(R u71 Z331 71),Z3885,(R u71 Z331 71),(R u71 Z331 71)⟩,Z950,(R Z1814 u100 100),(R Z2830 u56 56)⟩,⟨⟨Z487,Z3971,Z487,Z487⟩,(R u7 Z1141 7),(R u121 Z2093 121),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z649 u69 69),Z4055,(R Z649 u69 69),(R Z649 u69 69)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2299,Z3505⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3746,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u65 Z849 65),Z1591,(R Z2619 u59 59)⟩,⟨⟨(R u71 Z368 71),Z3906,(R u71 Z368 71),(R u71 Z368 71)⟩,Z997,(R u101 Z1891 101),(R u120 Z2901 120)⟩,⟨⟨Z520,Z3991,Z520,Z520⟩,Z1177,Z2148,Z3327⟩,⟨⟨(R u94 Z684 94),Z4078,(R u94 Z684 94),(R u94 Z684 94)⟩,Z1379,Z2366,Z3547⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3789,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u50 Z880 50),(R (R Z1629 u28 28) u30 30),(R u50 (R u36 Z2661 36) 50)⟩,⟨⟨Z443,Z3930,Z443,Z443⟩,Z1028,Z1931,(R u121 Z2944 121)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4012,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1220,Z2197,Z3382⟩,⟨⟨(R u71 Z736 71),Z4114,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u94 Z1475 94),Z2408,Z3593⟩⟩,⟨⟨⟨Z285,Z3841,Z285,Z285⟩,(R Z916 u114 114),Z1712,(R u101 Z2732 101)⟩,⟨⟨Z467,Z3951,Z467,Z467⟩,Z1089,(R u101 (R u71 Z1997 71) 101),(R u57 Z3123 57)⟩,⟨⟨(R Z597 u92 92),Z4034,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u57 Z1251 57),Z2255,Z3437⟩,⟨⟨Z772,Z4139,Z772,Z772⟩,(R u94 Z1543 94),Z2470,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3715,(R u1 Z39 1),(R u1 Z39 1)⟩,Z808,Z1571,(R u50 Z2551 50)⟩,⟨⟨(R u7 Z335 7),Z3892,(R u7 Z335 7),(R u7 Z335 7)⟩,Z964,(R (R u36 Z1839 36) u44 44),(R u120 Z2837 120)⟩,⟨⟨Z493,Z3977,Z493,Z493⟩,(R u7 Z1149 7),(R u121 Z2106 121),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z654,Z4060,Z654,Z654⟩,(R u94 Z1319 94),(R u101 Z2313 101),Z3510⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3756,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z859,Z1597,(R Z2641 u123 123)⟩,⟨⟨Z387,Z3910,Z387,Z387⟩,Z1003,(R u101 Z1898 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z526,Z3998,Z526,Z526⟩,Z1187,Z2161,Z3332⟩,⟨⟨Z700,Z4085,Z700,Z700⟩,(R (R Z1389 u92 92) u123 123),Z2370,Z3566⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3816,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u50 Z884 50),(R u94 Z1634 94),(R u120 Z2678 120)⟩,⟨⟨Z450,Z3938,Z450,Z450⟩,Z1062,(R u101 Z1936 101),(R (R (R Z3074 u28 28) u58 58) u59 59)⟩,⟨⟨Z573,Z4018,Z573,Z573⟩,Z1225,Z2205,Z3388⟩,⟨⟨(R u71 Z745 71),(R Z4118 u48 48),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u94 Z1529 94),Z2414,Z3609⟩⟩,⟨⟨⟨Z290,Z3860,Z290,Z290⟩,Z922,(R u50 (R u36 Z1726 36) 50),Z2753⟩,⟨⟨Z473,Z3957,Z473,Z473⟩,(R Z1098 u30 30),(R u36 Z2024 36),Z3211⟩,⟨⟨Z605,Z4039,Z605,Z605⟩,(R u121 Z1268 121),Z2262,Z3446⟩,⟨⟨Z785,Z4146,Z785,Z785⟩,(R u94 Z1547 94),(R Z2484 u128 128),Z3660⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3670,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z795,Z4161,Z795,Z795⟩,Z1557,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R u71 Z319 71),Z3866,(R u71 Z319 71),(R u71 Z319 71)⟩,Z935,(R u50 Z1732 50),(R u120 Z2783 120)⟩,⟨⟨Z480,Z3963,Z480,Z480⟩,(R u94 Z1120 94),(R Z2059 u100 100),Z3231⟩,⟨⟨Z629,Z4045,Z629,Z629⟩,(R u121 Z1277 121),(R Z2273 u100 100),Z3471⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3722,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u1 Z823 1),Z1582,(R (R u50 Z2567 50) u58 58)⟩,⟨⟨(R u7 Z343 7),Z3899,(R u7 Z343 7),(R u7 Z343 7)⟩,Z973,(R u37 Z1874 37),Z2858⟩,⟨⟨Z503,Z3983,Z503,Z503⟩,(R u71 Z1165 71),(R (R Z2138 u44 44) u58 58),Z3317⟩,⟨⟨Z667,Z4068,Z667,Z667⟩,Z1355,Z2347,Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3778,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u50 Z871 50),Z1606,Z2647⟩,⟨⟨(R u65 Z415 65),Z3921,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1018 u92 92),(R u37 Z1906 37),(R u57 Z2925 57)⟩,⟨⟨Z541,Z4003,Z541,Z541⟩,(R Z1205 u56 56),(R Z2169 u122 122),Z3337⟩,⟨⟨(R u7 Z714 7),(R Z4090 u48 48),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1447,Z2377,Z3574⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3824,(R Z189 u100 100),(R Z189 u100 100)⟩,Z901,(R u37 (R u1 Z1672 1) 37),Z2700⟩,⟨⟨Z455,Z3943,Z455,Z455⟩,Z1076,Z1957,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z581,Z4024,Z581,Z581⟩,Z1235,(R Z2219 u123 123),Z3425⟩,⟨⟨Z754,Z4127,Z754,Z754⟩,(R u126 (R u94 Z1535 94) 126),Z2430,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3691,(R u65 Z26 65),(R u65 Z26 65)⟩,Z800,Z1562,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z327 71),Z3881,(R u71 Z327 71),(R u71 Z327 71)⟩,Z945,(R u36 Z1773 36),Z2817⟩,⟨⟨Z484,Z3967,Z484,Z484⟩,(R u7 Z1135 7),(R u57 Z2074 57),(R Z3236 u59 59)⟩,⟨⟨Z641,Z4051,Z641,Z641⟩,Z1288,(R u37 Z2278 37),Z3500⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3742,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u65 Z840 65),Z1588,(R Z2615 u59 59)⟩,⟨⟨(R u71 Z365 71),Z3903,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z994 u28 28),(R u37 (R Z1888 u5 5) 37),(R u120 Z2892 120)⟩,⟨⟨Z514,Z3988,Z514,Z514⟩,(R u71 Z1172 71),(R (R Z2143 u44 44) u58 58),Z3323⟩,⟨⟨(R Z677 u30 30),(R Z4072 u48 48),(R Z677 u30 30),(R Z677 u30 30)⟩,(R (R Z1365 u28 28) u59 59),Z2359,Z3534⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3784,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u50 Z877 50),Z1626,(R u36 Z2655 36)⟩,⟨⟨Z436,(R Z3925 u48 48),Z436,Z436⟩,(R Z1022 u92 92),(R u37 Z1911 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z548,Z4008,Z548,Z548⟩,Z1213,(R (R Z2193 u44 44) u59 59),Z3352⟩,⟨⟨(R u7 Z723 7),Z4098,(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1470 u30 30),Z2401,Z3579⟩⟩,⟨⟨⟨Z264,Z3835,Z264,Z264⟩,(R Z912 u114 114),(R u101 (R u65 Z1698 65) 101),(R u37 Z2716 37)⟩,⟨⟨Z459,Z3947,Z459,Z459⟩,Z1083,(R u37 (R u7 Z1973 7) 37),(R u57 Z3116 57)⟩,⟨⟨Z594,Z4029,Z594,Z594⟩,(R u57 Z1245 57),Z2250,Z3433⟩,⟨⟨Z764,(R Z4133 u48 48),Z764,Z764⟩,(R u94 Z1540 94),Z2463,Z3645⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3710,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z804,Z1566,(R u121 Z2532 121)⟩,⟨⟨(R u71 Z332 71),Z3886,(R u71 Z332 71),(R u71 Z332 71)⟩,Z952,(R u36 Z1822 36),(R u120 Z2833 120)⟩,⟨⟨Z488,Z3972,Z488,Z488⟩,(R u7 Z1145 7),(R u121 Z2096 121),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z651 u69 69),Z4056,(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2304 101),Z3506⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3749,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u65 Z853 65),Z1592,(R Z2620 u59 59)⟩,⟨⟨(R u71 Z369 71),Z3907,(R u71 Z369 71),(R u71 Z369 71)⟩,Z999,(R u101 Z1892 101),(R u120 Z2904 120)⟩,⟨⟨Z522,(R Z3992 u48 48),Z522,Z522⟩,Z1182,Z2150,Z3328⟩,⟨⟨(R u94 Z690 94),Z4082,(R u94 Z690 94),(R u94 Z690 94)⟩,Z1381,(R u126 Z2367 126),Z3548⟩⟩,⟨⟨⟨Z158,Z3791,Z158,Z158⟩,Z881,(R Z1630 u30 30),(R u50 Z2662 50)⟩,⟨⟨Z444,Z3933,Z444,Z444⟩,Z1032,(R u101 Z1932 101),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4014,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R u120 Z1221 120),Z2200,Z3384⟩,⟨⟨(R u71 Z739 71),Z4115,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u94 Z1476 94),Z2409,Z3594⟩⟩,⟨⟨⟨Z286,Z3854,Z286,Z286⟩,Z917,(R u36 Z1723 36),(R u101 Z2738 101)⟩,⟨⟨Z469,Z3952,Z469,Z469⟩,Z1092,(R u101 (R u71 Z1999 71) 101),(R u57 Z3124 57)⟩,⟨⟨(R Z598 u92 92),Z4035,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u57 Z1253 57),Z2256,Z3439⟩,⟨⟨Z775,(R Z4140 u48 48),Z775,Z775⟩,(R u126 (R u94 Z1544 94) 126),Z2472,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3716,(R u1 Z43 1),(R u1 Z43 1)⟩,Z810,Z1572,(R (R u50 Z2562 50) u58 58)⟩,⟨⟨(R u7 Z339 7),Z3895,(R u7 Z339 7),(R u7 Z339 7)⟩,Z966,(R u36 Z1841 36),(R u120 Z2839 120)⟩,⟨⟨Z496,Z3979,Z496,Z496⟩,Z1151,(R u121 Z2109 121),Z3271⟩,⟨⟨Z656,Z4062,Z656,Z656⟩,(R u94 Z1320 94),(R u101 Z2317 101),Z3512⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3757,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z864,Z1598,(R Z2642 u123 123)⟩,⟨⟨(R u1 Z389 1),Z3913,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1008,(R u101 Z1899 101),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z529,Z3999,Z529,Z529⟩,Z1193,(R Z2164 u122 122),Z3333⟩,⟨⟨Z705,Z4086,Z705,Z705⟩,(R (R Z1390 u92 92) u123 123),(R u126 Z2371 126),Z3568⟩⟩,⟨⟨⟨Z162,Z3820,Z162,Z162⟩,Z885,(R u94 Z1635 94),(R u120 Z2680 120)⟩,⟨⟨Z451,Z3939,Z451,Z451⟩,(R Z1070 u69 69),(R u101 Z1937 101),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z574,Z4019,Z574,Z574⟩,(R u120 Z1226 120),Z2207,Z3390⟩,⟨⟨(R u71 Z746 71),(R Z4119 u48 48),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u126 (R u94 Z1530 94) 126),Z2415,Z3610⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3861,(R Z296 u69 69),(R Z296 u69 69)⟩,Z924,(R u36 Z1727 36),(R u50 Z2760 50)⟩,⟨⟨Z476,Z3959,Z476,Z476⟩,(R Z1101 u30 30),(R (R Z2035 u48 48) u56 56),Z3219⟩,⟨⟨Z609,Z4040,Z609,Z609⟩,(R u121 Z1270 121),Z2265,Z3452⟩,⟨⟨Z788,(R Z4148 u48 48),Z788,Z788⟩,Z1553,(R Z2485 u128 128),Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3674,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z796,Z4166,Z796,Z796⟩,Z1558,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R u71 Z320 71),Z3868,(R u71 Z320 71),(R u71 Z320 71)⟩,Z938,(R (R Z1761 u100 100) u114 114),(R u126 (R u120 Z2793 120) 126)⟩,⟨⟨Z481,Z3964,Z481,Z481⟩,Z1125,Z2064,(R Z3232 u59 59)⟩,⟨⟨Z631,Z4047,Z631,Z631⟩,(R u121 Z1279 121),(R Z2274 u100 100),Z3472⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3724,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u1 Z827 1),Z1584,Z2594⟩,⟨⟨(R u7 Z344 7),Z3900,(R u7 Z344 7),(R u7 Z344 7)⟩,Z976,(R u37 Z1882 37),(R u120 Z2886 120)⟩,⟨⟨Z505,Z3984,Z505,Z505⟩,(R u71 Z1167 71),(R (R Z2140 u44 44) u58 58),Z3319⟩,⟨⟨Z670,Z4069,Z670,Z670⟩,Z1358,(R (R Z2353 u48 48) u62 62),Z3528⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3780,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u50 Z873 50),Z1614,(R u50 Z2649 50)⟩,⟨⟨(R u65 Z418 65),Z3922,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1019,(R u37 Z1907 37),(R u57 Z2926 57)⟩,⟨⟨Z545,Z4004,Z545,Z545⟩,(R Z1206 u56 56),Z2170,Z3338⟩,⟨⟨(R u7 Z716 7),Z4093,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1462,Z2382,Z3575⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3825,(R Z190 u100 100),(R Z190 u100 100)⟩,Z902,(R u37 (R u1 Z1677 1) 37),(R u37 Z2703 37)⟩,⟨⟨Z456,Z3944,Z456,Z456⟩,Z1077,Z1958,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z583,Z4025,Z583,Z583⟩,(R u57 Z1239 57),(R Z2220 u123 123),Z3427⟩,⟨⟨Z758,Z4130,Z758,Z758⟩,(R u126 (R u94 Z1536 94) 126),Z2432,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3696,(R u65 Z31 65),(R u65 Z31 65)⟩,Z801,Z1563,(R u57 Z2506 57)⟩,⟨⟨(R u71 Z328 71),Z3882,(R u71 Z328 71),(R u71 Z328 71)⟩,Z947,Z1791,Z2824⟩,⟨⟨Z485,Z3969,Z485,Z485⟩,(R u7 Z1137 7),(R u57 Z2076 57),(R Z3237 u59 59)⟩,⟨⟨(R Z646 u69 69),Z4052,(R Z646 u69 69),(R Z646 u69 69)⟩,(R (R Z1309 u28 28) u30 30),(R u37 Z2285 37),Z3501⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3743,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u65 Z845 65),Z1589,(R Z2616 u59 59)⟩,⟨⟨(R u71 Z366 71),Z3904,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z995 u28 28),(R u101 Z1889 101),(R u120 Z2897 120)⟩,⟨⟨Z515,Z3989,Z515,Z515⟩,(R u71 Z1174 71),Z2144,Z3324⟩,⟨⟨(R Z678 u30 30),Z4074,(R Z678 u30 30),(R Z678 u30 30)⟩,(R (R Z1366 u28 28) u59 59),(R u126 Z2361 126),Z3536⟩⟩,⟨⟨⟨Z155,Z3786,Z155,Z155⟩,Z878,(R (R Z1627 u28 28) u30 30),Z2656⟩,⟨⟨Z440,(R Z3926 u48 48),Z440,Z440⟩,Z1023,(R u37 Z1912 37),(R u121 Z2942 121)⟩,⟨⟨Z557,Z4009,Z557,Z557⟩,(R u120 Z1215 120),(R (R Z2194 u44 44) u59 59),Z3353⟩,⟨⟨(R u7 Z725 7),Z4101,(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1471 u30 30),(R Z2404 u48 48),Z3589⟩⟩,⟨⟨⟨Z267,Z3837,Z267,Z267⟩,(R Z913 u114 114),(R u101 (R u65 Z1703 65) 101),(R u37 Z2719 37)⟩,⟨⟨Z460,Z3949,Z460,Z460⟩,Z1086,(R u37 (R u7 Z1974 7) 37),(R u57 Z3117 57)⟩,⟨⟨(R Z595 u92 92),Z4031,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u57 Z1248 57),Z2252,Z3434⟩,⟨⟨Z769,Z4135,Z769,Z769⟩,(R u126 (R u94 Z1541 94) 126),Z2465,Z3651⟩⟩⟩,⟨⟨⟨⟨Z35,Z3712,Z35,Z35⟩,Z805,Z1568,(R Z2537 u114 114)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3888,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z958,(R u36 Z1828 36),(R u120 Z2834 120)⟩,⟨⟨Z490,(R Z3973 u48 48),Z490,Z490⟩,(R u7 Z1146 7),(R u121 Z2100 121),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z652,Z4057,Z652,Z652⟩,(R (R Z1313 u30 30) u58 58),(R u101 Z2307 101),Z3508⟩⟩,⟨⟨⟨Z87,Z3752,Z87,Z87⟩,(R u65 Z854 65),Z1594,Z2624⟩,⟨⟨(R u71 Z370 71),Z3908,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1000,(R u101 Z1895 101),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z523,Z3994,Z523,Z523⟩,Z1183,Z2154,Z3330⟩,⟨⟨(R u94 Z695 94),Z4083,(R u94 Z695 94),(R u94 Z695 94)⟩,Z1384,Z2368,Z3563⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3792,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u50 Z882 50),(R Z1631 u28 28),(R u50 (R u36 Z2663 36) 50)⟩,⟨⟨Z446,Z3934,Z446,Z446⟩,(R Z1046 u5 5),(R u101 Z1933 101),Z3052⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4016,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R u120 Z1223 120),Z2201,Z3385⟩,⟨⟨(R u71 Z740 71),Z4116,(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z1499 u125 125),Z2411,Z3595⟩⟩,⟨⟨⟨Z288,Z3858,Z288,Z288⟩,Z919,(R u50 (R u36 Z1724 36) 50),(R u101 Z2742 101)⟩,⟨⟨Z470,(R Z3953 u48 48),Z470,Z470⟩,Z1095,(R u101 (R u71 Z2000 71) 101),(R u126 (R u94 Z3204 94) 126)⟩,⟨⟨Z599,Z4036,Z599,Z599⟩,(R u57 Z1254 57),Z2259,Z3443⟩,⟨⟨(R Z780 u48 48),Z4142,(R Z780 u48 48),(R Z780 u48 48)⟩,(R u126 (R u94 Z1545 94) 126),Z2479,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3718,(R u1 Z44 1),(R u1 Z44 1)⟩,Z811,Z1579,(R (R u50 Z2563 50) u58 58)⟩,⟨⟨(R u7 Z340 7),Z3896,(R u7 Z340 7),(R u7 Z340 7)⟩,Z969,(R (R u36 Z1842 36) u44 44),(R u120 Z2841 120)⟩,⟨⟨Z497,Z3980,Z497,Z497⟩,(R u71 Z1158 71),Z2112,(R (R (R Z3285 u48 48) u56 56) u62 62)⟩,⟨⟨Z659,Z4064,Z659,Z659⟩,(R u94 Z1331 94),(R Z2325 u125 125),Z3514⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3763,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z865,Z1600,(R Z2644 u123 123)⟩,⟨⟨(R u1 Z392 1),Z3914,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1009,(R u101 Z1901 101),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z535,Z4000,Z535,Z535⟩,Z1194,(R Z2166 u122 122),Z3334⟩,⟨⟨(R u7 Z707 7),Z4087,(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R Z1391 u92 92) u123 123),(R u126 Z2372 126),Z3569⟩⟩,⟨⟨⟨Z179,Z3821,Z179,Z179⟩,Z891,(R u94 Z1646 94),Z2682⟩,⟨⟨Z452,Z3940,Z452,Z452⟩,(R Z1072 u69 69),(R u101 Z1938 101),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z576,Z4020,Z576,Z576⟩,(R u120 Z1227 120),Z2211,Z3394⟩,⟨⟨(R u71 Z748 71),Z4122,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u94 Z1531 94),Z2418,Z3613⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3862,(R Z298 u69 69),(R Z298 u69 69)⟩,Z926,(R u50 (R u36 Z1728 36) 50),(R u50 Z2772 50)⟩,⟨⟨Z477,Z3960,Z477,Z477⟩,(R Z1102 u30 30),(R u120 Z2051 120),Z3220⟩,⟨⟨(R Z621 u5 5),Z4041,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u121 Z1271 121),Z2268,Z3456⟩,⟨⟨Z790,(R Z4150 u48 48),Z790,Z790⟩,Z1554,(R Z2486 u128 128),Z3665⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1862849 ok1862849)
