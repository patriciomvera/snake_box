import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s1652099 : Store4 := (node (node (node (node (node (lf 286725) (lf 12282388643) (lf 60480052543526) (lf 2080894)) (node (lf 10403111059) (lf 1581121) (lf 2056403) (lf 10403111059)) (node (lf 6375858207) (lf 7315628109) (lf 3162371) (lf 6375858207)) (node (lf 12282355879) (lf 14967070875) (lf 3309933) (lf 12282355879))) (node (node (lf 13221798021) (lf 30239925518358) (lf 15906726059) (lf 13221798021)) (node (lf 10256632915856673923090) (lf 1613893) (lf 2056315) (lf 10256632915856673923090)) (node (lf 10625612834976808763408) (lf 5839151123) (lf 3260687) (lf 10625612834976808763408)) (node (lf 11745452195) (lf 53332690001951) (lf 125354526933016) (lf 11745452195))) (node (node (lf 95117487743109) (lf 137451705614506) (lf 139104127590573) (lf 95117487743109)) (node (lf 13745371906056) (lf 125908377182341) (lf 68727664902236) (lf 13745371906056)) (node (lf 1335331) (lf 134154915848402) (lf 3227943) (lf 1335331)) (node (lf 1062946280693858444) (lf 53332622934048) (lf 1490998) (lf 1062946280693858444))) (node (node (lf 5435957257) (lf 69823216672799) (lf 131407344877742) (lf 5435957257)) (node (lf 14698143899) (lf 43985364615176) (lf 69827176415294) (lf 14698143899)) (node (lf 6778298373) (lf 123709622509781) (lf 3211591) (lf 6778298373)) (node (lf 35737416622125) (lf 15772442787) (lf 126458065109076) (lf 35737416622125)))) (node (node (node (lf 1335429) (lf 4094058533) (lf 9076870067985174806694) (lf 1335429)) (node (lf 46730922074131) (lf 35738289045536) (lf 1728691) (lf 46730922074131)) (node (lf 10671579287) (lf 1062963875027648652) (lf 3260675) (lf 10671579287)) (node (lf 1368229) (lf 68725987057755) (lf 3309935) (lf 1368229))) (node (node (lf 40133852274697) (lf 9076653869361651925142) (lf 68726792478821) (lf 40133852274697)) (node (lf 118207768879251) (lf 55530236715013) (lf 8523833451) (lf 118207768879251)) (node (lf 15100813471) (lf 14698602707) (lf 3227925) (lf 15100813471)) (node (lf 1417261) (lf 140202833862875) (lf 100067101294636) (lf 1417261))) (node (node (lf 13758472325) (lf 4362575917) (lf 1135037413930598572) (lf 13758472325)) (node (lf 101715631349911) (lf 56630687899719) (lf 1153060609606975724) (lf 101715631349911)) (node (lf 3615787041520735256611) (lf 51682885648454) (lf 3178801) (lf 3615787041520735256611)) (node (lf 7449485359) (lf 123710025179297) (lf 117660629778496) (lf 7449485359))) (node (node (lf 9731940489) (lf 12953575583) (lf 811091) (lf 9731940489)) (node (lf 10805797005) (lf 14564270277) (lf 9445881521099733975230) (lf 10805797005)) (node (lf 11611185285) (lf 119311441666201) (lf 3244363) (lf 11611185285)) (node (lf 106114751783085) (lf 59930162274341) (lf 126458199326806) (lf 106114751783085)))) (node (node (node (lf 1409359877) (lf 3355738132) (lf 15436906696) (lf 1409359877)) (node (lf 5704425477) (lf 141300197744817) (lf 16443547861) (lf 5704425477)) (node (lf 14966841503) (lf 53331750363153) (lf 3350935) (lf 14966841503)) (node (lf 1515687) (lf 68725987057741) (lf 3219847) (lf 1515687))) (node (node (lf 9731907717) (lf 12953526455) (lf 68726792429613) (lf 9731907717)) (node (lf 118209782210711) (lf 11953940561512800755716) (lf 16980599003) (lf 118209782210711)) (node (lf 12953329817) (lf 46734814781461) (lf 3326231) (lf 12953329817)) (node (lf 130304007577771) (lf 122610245099679) (lf 125355869110316) (lf 130304007577771))) (node (node (lf 385055) (lf 1423205656265465900) (lf 1957999) (lf 385055)) (node (lf 828750302635278472) (lf 14362935495) (lf 140754468897004) (lf 828750302635278472)) (node (lf 15235113123) (lf 122610110882003) (lf 3326269) (lf 15235113123)) (node (lf 12819243183) (lf 6913040483) (lf 138551351017536) (lf 12819243183))) (node (node (lf 10805715081) (lf 140200686117039) (lf 2023669) (lf 10805715081)) (node (lf 1261708) (lf 1925339) (lf 141304359002337) (lf 1261708)) (node (lf 30239724199971) (lf 123709622395033) (lf 3244369) (lf 30239724199971)) (node (lf 106114751766673) (lf 486444291670442020) (lf 138553498501216) (lf 106114751766673)))) (node (node (node (lf 4630683653) (lf 34638307680279) (lf 7449960547) (lf 4630683653)) (node (lf 30238650343447) (lf 1153027620231119024) (lf 17114783927) (lf 30238650343447)) (node (lf 35736342700049) (lf 5839167571) (lf 3326217) (lf 35736342700049)) (node (lf 1400875) (lf 12839492372788973043788) (lf 109961363914776) (lf 1400875))) (node (node (lf 13490069641) (lf 105565532897432) (lf 13429788191944845393964) (lf 13490069641)) (node (lf 1253401) (lf 125908377215173) (lf 2089211) (lf 1253401)) (node (lf 15101075617) (lf 46734747664404) (lf 3178789) (lf 15101075617)) (node (lf 792728653582860428) (lf 1843297) (lf 109963377180726) (lf 792728653582860428))) (node (node (lf 11678236816) (lf 69823350956087) (lf 1648378493627318318) (lf 11678236816)) (node (lf 7969822190145161576584) (lf 40136939708425) (lf 69827243532351) (lf 7969822190145161576584)) (node (lf 6778298403) (lf 9076798002144061571222) (lf 3178821) (lf 6778298403)) (node (lf 12819226791) (lf 6913024035) (lf 138551887888456) (lf 12819226791))) (node (node (lf 5570207763) (lf 17114325167) (lf 2007219) (lf 5570207763)) (node (lf 4228128799) (lf 6241787981) (lf 141304291885280) (lf 4228128799)) (node (lf 1324114368627269666) (lf 1794139) (lf 3277149) (lf 1324114368627269666)) (node (lf 417827) (lf 1892455) (lf 139653278580836) (lf 417827))))) (node (node (node (node (lf 286739) (lf 12282388627) (lf 56631426072614) (lf 139654889193596)) (node (lf 14161240211) (lf 35738356260897) (lf 2056371) (lf 14161240211)) (node (lf 10805829787) (lf 15906513101) (lf 3195139) (lf 10805829787)) (node (lf 15503581351) (lf 14698569883) (lf 3211631) (lf 15503581351))) (node (node (lf 882795696314450053) (lf 105015642742935) (lf 16040943787) (lf 882795696314450053)) (node (lf 10256777031044749778962) (lf 55530505183301) (lf 8523849851) (lf 10256777031044749778962)) (node (lf 10625756950164884619280) (lf 14430150867) (lf 3293455) (lf 10625756950164884619280)) (node (lf 15772016811) (lf 69825498701855) (lf 126454038577176) (lf 15772016811))) (node (node (lf 11611021453) (lf 137451705614490) (lf 130307497500845) (lf 11611021453)) (node (lf 17593863946248) (lf 1026937276964864197) (lf 68727664902204) (lf 17593863946248)) (node (lf 2617548835) (lf 134154714497220) (lf 3260711) (lf 2617548835)) (node (lf 3288719403) (lf 53332622835744) (lf 138550679928886) (lf 3288719403))) (node (node (lf 3288604689) (lf 11732696719070564040734) (lf 1007715) (lf 3288604689)) (node (lf 1269907) (lf 14027399367) (lf 69826371108926) (lf 1269907)) (node (lf 10773348923200854310916) (lf 119311441764505) (lf 3227975) (lf 10773348923200854310916)) (node (lf 35737416605713) (lf 1876069) (lf 1736788) (lf 35737416605713)))) (node (node (node (lf 1335443) (lf 4093943829) (lf 1892581) (lf 1335443)) (node (lf 5704425491) (lf 35738154827808) (lf 9224480056518695862450) (lf 5704425491)) (node (lf 12819095707) (lf 1712209) (lf 3285391) (lf 12819095707)) (node (lf 12416589991) (lf 68725718605909) (lf 3342703) (lf 12416589991))) (node (node (lf 1188963496839159812) (lf 9076626847213796245654) (lf 59930565189677) (lf 1188963496839159812)) (node (lf 100615985504407) (lf 55531042086981) (lf 8523833435) (lf 100615985504407)) (node (lf 106113677910169) (lf 14430134419) (lf 3211543) (lf 106113677910169)) (node (lf 59926672416805) (lf 140202833862871) (lf 105564659515436) (lf 59926672416805))) (node (node (lf 13758734477) (lf 8389140541) (lf 1067481769849749676) (lf 13758734477)) (node (lf 119307817394327) (lf 179226167279687) (lf 140754468946164) (lf 119307817394327)) (node (lf 15235063971) (lf 51682885648406) (lf 3260721) (lf 15235063971)) (node (lf 4228243495) (lf 1153045214564909216) (lf 125357211287616) (lf 4228243495))) (node (node (lf 10805715085) (lf 17114341567) (lf 811059) (lf 10805715085)) (node (lf 10738679948) (lf 181426532859980) (lf 9445881521099197104318) (lf 10738679948)) (node (lf 15369281669) (lf 123709622493385) (lf 3260747) (lf 15369281669)) (node (lf 12953460911) (lf 59380406698052) (lf 1753174) (lf 12953460911)))) (node (node (node (lf 2483101701) (lf 32988704571412) (lf 1925227) (lf 2483101701)) (node (lf 10182981044251920580612) (lf 141300197695649) (lf 138554908639444) (lf 10182981044251920580612)) (node (lf 1318945) (lf 1513254010118275088) (lf 3178761) (lf 1318945)) (node (lf 1368201) (lf 68725718556749) (lf 94568200896536) (lf 1368201))) (node (node (lf 10268778629) (lf 106115288719513) (lf 59930162339885) (lf 10268778629)) (node (lf 819742003801809042) (lf 11953940565911115702276) (lf 2072827) (lf 819742003801809042)) (node (lf 15100813465) (lf 51132995510293) (lf 3326235) (lf 15100813465)) (node (lf 130303739125925) (lf 140202699612319) (lf 1409068) (lf 130303739125925))) (node (node (lf 148437157003280) (lf 1564735) (lf 69826438324327) (lf 148437157003280)) (node (lf 972865490711134344) (lf 15436677319) (lf 2089087) (lf 972865490711134344)) (node (lf 8338730055520019054755) (lf 122609976631447) (lf 3277119) (lf 8338730055520019054755)) (node (lf 11745452199) (lf 7181475939) (lf 116561655005256) (lf 11745452199))) (node (node (lf 11879587985) (lf 12819292335) (lf 2056437) (lf 11879587985)) (node (lf 1310860) (lf 15705260236) (lf 141304359002305) (lf 1310860)) (node (lf 56628540137507) (lf 1008925627905638600) (lf 3342673) (lf 56628540137507)) (node (lf 12953460881) (lf 59380406452260) (lf 126459138850916) (lf 12953460881)))) (node (node (node (lf 4630814725) (lf 34638307581975) (lf 16040960235) (lf 4630814725)) (node (lf 47832447000599) (lf 1153027620231119008) (lf 16577781975) (lf 47832447000599)) (node (lf 53328528744465) (lf 6107603027) (lf 3162383) (lf 53328528744465)) (node (lf 11745468587) (lf 1826911) (lf 116558433779736) (lf 11745468587))) (node (node (lf 13490135177) (lf 12819194011) (lf 139104127639781) (lf 13490135177)) (node (lf 18143619768341) (lf 117111478853765) (lf 2056427) (lf 18143619768341)) (node (lf 106113677861009) (lf 50583239688212) (lf 3227941) (lf 106113677861009)) (node (lf 1062946280693907620) (lf 53332690051105) (lf 116560447045686) (lf 1062946280693907620))) (node (node (lf 1187857) (lf 69823350956079) (lf 1648386740300103726) (lf 1187857)) (node (lf 972878685320454280) (lf 44535120437257) (lf 69826438225983) (lf 972878685320454280)) (node (lf 3020201989) (lf 9076770979996205891734) (lf 3195205) (lf 3020201989)) (node (lf 16040452263) (lf 15772459235) (lf 117661971955796) (lf 16040452263))) (node (node (lf 1812127763) (lf 17114325151) (lf 2056439) (lf 1812127763)) (node (lf 6375612447) (lf 7315529805) (lf 141304291885248) (lf 6375612447)) (node (lf 11745419427) (lf 6376104027) (lf 3277151) (lf 11745419427)) (node (lf 417811) (lf 61029808365639) (lf 1884262) (lf 417811))))) (node (node (node (node (lf 141839281831940) (lf 1466531) (lf 60480052314150) (lf 141839281831940)) (node (lf 945853788618670227) (lf 35738289143856) (lf 1859795) (lf 945853788618670227)) (node (lf 12819112095) (lf 15906480325) (lf 3227907) (lf 12819112095)) (node (lf 15503646887) (lf 1126021967331868826) (lf 3244399) (lf 15503646887))) (node (node (lf 1122313) (lf 7010591510958326464662) (lf 9224444023324234498218) (lf 1122313)) (node (lf 10256777044239291965458) (lf 55531042054213) (lf 8389615723) (lf 10256777044239291965458)) (node (lf 10805829785) (lf 14698586323) (lf 3326223) (lf 10805829785)) (node (lf 15771984035) (lf 69825364418591) (lf 1245208) (lf 15771984035))) (node (node (lf 13758505101) (lf 137451705548954) (lf 139104127393965) (lf 13758505101)) (node (lf 17593863929864) (lf 1026932878649892996) (lf 68727664771132) (lf 17593863929864)) (node (lf 6644080675) (lf 134154915848388) (lf 3309863) (lf 6644080675)) (node (lf 3288719399) (lf 53332488618016) (lf 109964048269376) (lf 3288719399))) (node (node (lf 5436088337) (lf 12953575607) (lf 1007699) (lf 5436088337)) (node (lf 1794203) (lf 14564270279) (lf 9445881521099734106334) (lf 1794203)) (node (lf 11611185315) (lf 123709622509769) (lf 3342663) (lf 11611185315)) (node (lf 1369121227842879504) (lf 59930162520101) (lf 138552693194836) (lf 1369121227842879504)))) (node (node (node (lf 10872832132) (lf 4026941476) (lf 1892553) (lf 10872832132)) (node (lf 1677893637) (lf 106115691389105) (lf 16980549861) (lf 1677893637)) (node (lf 14966579355) (lf 53331750395977) (lf 3293443) (lf 14966579355)) (node (lf 1450151) (lf 53332555767885) (lf 3252619) (lf 1450151))) (node (node (lf 1188989885118226436) (lf 9076653869361651826838) (lf 68726792478765) (lf 1188989885118226436)) (node (lf 118209782161559) (lf 55531042021381) (lf 17114833147) (lf 118209782161559)) (node (lf 123705863954585) (lf 981902380739747986) (lf 3227927) (lf 123705863954585)) (node (lf 2213825486369090469900) (lf 140202833862815) (lf 116559775957036) (lf 2213825486369090469900))) (node (node (lf 918828891648401540) (lf 68723839311917) (lf 1135037413930401964) (lf 918828891648401540)) (node (lf 119307280507017) (lf 179227241021511) (lf 140754468946156) (lf 119307280507017)) (node (lf 11476983971) (lf 47834259308566) (lf 3309873) (lf 11476983971)) (node (lf 7449468967) (lf 1153045214564843680) (lf 126456722931776) (lf 7449468967))) (node (node (lf 11879456909) (lf 106115691372719) (lf 679987) (lf 11879456909)) (node (lf 1310874) (lf 1794253) (lf 9445881518900173848766) (lf 1310874)) (node (lf 125905692565637) (lf 123709622493337) (lf 3293515) (lf 125905692565637)) (node (lf 12953460909) (lf 59380406698020) (lf 138552827412566) (lf 12953460909)))) (node (node (node (lf 4630585349) (lf 4026826772) (lf 7449976939) (lf 4630585349)) (node (lf 1237015) (lf 141300197630113) (lf 17114783975) (lf 1237015)) (node (lf 35736342749209) (lf 1513262256791060496) (lf 3211529) (lf 35736342749209)) (node (lf 1351817) (lf 12839366271999406669900) (lf 100065759117336) (lf 1351817))) (node (node (lf 110511187370117) (lf 12416639129) (lf 68726792233005) (lf 110511187370117)) (node (lf 963857191877664914) (lf 117111747322053) (lf 17114816747) (lf 963857191877664914)) (node (lf 12953329809) (lf 50583239802948) (lf 3178785) (lf 12953329809)) (node (lf 130303739125901) (lf 1008928926708973726) (lf 138550008840236) (lf 130303739125901))) (node (node (lf 1302673) (lf 35738356211759) (lf 69826438324271) (lf 1302673)) (node (lf 972878685320454294) (lf 15436792007) (lf 69827243663455) (lf 972878685320454294)) (node (lf 1351717) (lf 9076798002144061571270) (lf 3309887) (lf 1351717)) (node (lf 12819226795) (lf 6778806307) (lf 117661166649416) (lf 12819226795))) (node (node (lf 1204243) (lf 12819292319) (lf 2007267) (lf 1204243)) (node (lf 2214846491) (lf 1679437) (lf 141304358772929) (lf 2214846491)) (node (lf 56628540203047) (lf 1008925627905540248) (lf 3178845) (lf 56628540203047)) (node (lf 1466419) (lf 15906676933) (lf 1867876) (lf 1466419)))) (node (node (node (lf 13221568645) (lf 34088551858214) (lf 15906726115) (lf 13221568645)) (node (lf 47832446984211) (lf 1153027620231053472) (lf 16577781943) (lf 47832446984211)) (node (lf 53330676293657) (lf 5704933395) (lf 3211535) (lf 53330676293657)) (node (lf 11611234467) (lf 69825498701915) (lf 117657945423896) (lf 11611234467))) (node (node (lf 1155085) (lf 12013887643) (lf 139104127639725) (lf 1155085)) (node (lf 18143619751945) (lf 125908377247941) (lf 2056411) (lf 18143619751945)) (node (lf 123705863905425) (lf 1098997070630109380) (lf 3309861) (lf 123705863905425)) (node (lf 1062946280693907596) (lf 53332689952801) (lf 117659958689846) (lf 1062946280693907596))) (node (node (lf 2214731785) (lf 69823350956063) (lf 140203773485231) (lf 2214731785)) (node (lf 155037179559963) (lf 43985364631620) (lf 69827176546398) (lf 155037179559963)) (node (lf 6778363941) (lf 9076798002144061472918) (lf 3227973) (lf 6778363941)) (node (lf 16040583343) (lf 15369789603) (lf 123159530176596) (lf 16040583343))) (node (node (lf 3422740499) (lf 140200551833775) (lf 2023635) (lf 3422740499)) (node (lf 4228112407) (lf 6241755205) (lf 141304291655872) (lf 4228112407)) (node (lf 12282290339) (lf 6241869907) (lf 3318163) (lf 12282290339)) (node (lf 3691405331) (lf 61029808136231) (lf 138553901154406) (lf 3691405331))))) (node (node (node (node (lf 1204357) (lf 1466515) (lf 16040911047) (lf 1204357)) (node (lf 1677893651) (lf 35738289143840) (lf 1859763) (lf 1677893651)) (node (lf 14966595743) (lf 15906480269) (lf 3252619) (lf 14966595743)) (node (lf 127005875298467) (lf 53332555817045) (lf 3285391) (lf 127005875298467))) (node (node (lf 40133852209157) (lf 9076653869361651925158) (lf 1941613) (lf 40133852209157)) (node (lf 100615582834835) (lf 46734143692805) (lf 8389615707) (lf 100615582834835)) (node (lf 12953329823) (lf 14295916691) (lf 3178773) (lf 12953329823)) (node (lf 1053937981860438178) (lf 12913153249393756520478) (lf 138548666662936) (lf 1053937981860438178))) (node (node (lf 11610988677) (lf 137450900242586) (lf 1135037413930598604) (lf 11610988677)) (node (lf 88520954929289) (lf 1630279) (lf 68726725247036) (lf 88520954929289)) (node (lf 6644097059) (lf 1761367) (lf 3326247) (lf 6644097059)) (node (lf 4228259887) (lf 141302345490649) (lf 116561118134336) (lf 4228259887))) (node (node (lf 5436219409) (lf 12953575599) (lf 1007667) (lf 5436219409)) (node (lf 14698111123) (lf 13490512009) (lf 9445881521099734106302) (lf 14698111123)) (node (lf 15369281699) (lf 123709622509721) (lf 3195211) (lf 15369281699)) (node (lf 11879702701) (lf 55531981545509) (lf 125358687682646) (lf 11879702701)))) (node (node (node (lf 1089541) (lf 4026941460) (lf 1876169) (lf 1089541)) (node (lf 5704458261) (lf 141300197744825) (lf 16980549845) (lf 5704458261)) (node (lf 12819095703) (lf 53331750395921) (lf 3326211) (lf 12819095703)) (node (lf 12416508041) (lf 68725987057749) (lf 3187075) (lf 12416508041))) (node (node (lf 84122371432581) (lf 9076653868811560468630) (lf 68726792429645) (lf 84122371432581)) (node (lf 118209782145171) (lf 11953868503918762827780) (lf 16980599019) (lf 118209782145171)) (node (lf 10805780625) (lf 1744981) (lf 3277079) (lf 10805780625)) (node (lf 97318390292621) (lf 140202699612375) (lf 117659287601196) (lf 97318390292621))) (node (node (lf 253969) (lf 8389107757) (lf 1135037413527748780) (lf 253969)) (node (lf 119309428072601) (lf 127008023060679) (lf 139105000128748) (lf 119309428072601)) (node (lf 15235080355) (lf 51682885550102) (lf 3326257) (lf 15235080355)) (node (lf 7449600047) (lf 1153045214162190496) (lf 1572928) (lf 7449600047))) (node (node (lf 14026940557) (lf 106115691372703) (lf 67076786634802) (lf 14026940557)) (node (lf 10738679948) (lf 1925325) (lf 9408965512754617893054) (lf 10738679948)) (node (lf 1368103) (lf 119311307448473) (lf 3342667) (lf 1368103)) (node (lf 11879686289) (lf 55531914428452) (lf 1835104) (lf 11879686289)))) (node (node (node (lf 2483200005) (lf 1499191) (lf 7315742819) (lf 2483200005)) (node (lf 30238247673875) (lf 869299194036617376) (lf 17114783959) (lf 30238247673875)) (node (lf 53330676293663) (lf 1728595) (lf 3227913) (lf 53330676293663)) (node (lf 828759099600830600) (lf 12839492374438441861196) (lf 105563317338136) (lf 828759099600830600))) (node (node (lf 10268844169) (lf 12953526425) (lf 13429720636300764741676) (lf 10268844169)) (node (lf 963870386419851410) (lf 112713432342661) (lf 17114816731) (lf 963870386419851410)) (node (lf 15100813457) (lf 50583239802900) (lf 3277089) (lf 15100813457)) (node (lf 130303739076749) (lf 1144037465621479582) (lf 105565330604086) (lf 130303739076749))) (node (node (lf 1433759) (lf 35738356211743) (lf 69826438291503) (lf 1433759)) (node (lf 972878684850667656) (lf 1646665) (lf 69827243663423) (lf 972878684850667656)) (node (lf 3020202019) (lf 8191327264458147414166) (lf 3350935) (lf 3020202019)) (node (lf 16040452267) (lf 7181492323) (lf 1638472) (lf 16040452267))) (node (node (lf 1543675923) (lf 17114325175) (lf 2007251) (lf 1543675923)) (node (lf 2214846487) (lf 5436448837) (lf 141304224555201) (lf 2214846487)) (node (lf 1324087980348203042) (lf 1008925627771322520) (lf 3244381) (lf 1324087980348203042)) (node (lf 450611) (lf 9003074083391570215076) (lf 138553766936676) (lf 450611)))) (node (node (node (lf 13221601413) (lf 34088551858198) (lf 16846266603) (lf 13221601413)) (node (lf 47832447049751) (lf 1153027619828400288) (lf 16577650871) (lf 47832447049751)) (node (lf 53330676293649) (lf 6107619411) (lf 3244303) (lf 53330676293649)) (node (lf 15772000427) (lf 69825498701911) (lf 123155503644696) (lf 15772000427))) (node (node (lf 9731940485) (lf 104465551409306) (lf 139104127590605) (lf 9731940485)) (node (lf 17593863946260) (lf 117111747289221) (lf 2072701) (lf 17593863946260)) (node (lf 8265006124671624741008) (lf 118761551708356) (lf 3211559) (lf 8265006124671624741008)) (node (lf 1062944631225090188) (lf 53332622934096) (lf 125356540198966) (lf 1062944631225090188))) (node (node (lf 3288473609) (lf 69823216672815) (lf 140203773452463) (lf 3288473609)) (node (lf 1302683) (lf 40136872591368) (lf 69827176546366) (lf 1302683)) (node (lf 55528357404677) (lf 9076798001593970114710) (lf 3342661) (lf 55528357404677)) (node (lf 1450033) (lf 15504007331) (lf 125358553464916) (lf 1450033))) (node (node (lf 3025491222364862709779) (lf 9371810785588483047582) (lf 2023603) (lf 3025491222364862709779)) (node (lf 6375596055) (lf 7315497029) (lf 141304157438144) (lf 6375596055)) (node (lf 15503515811) (lf 14967070931) (lf 3342687) (lf 15503515811)) (node (lf 1499315) (lf 60480052543558) (lf 2064508) (lf 1499315))))))
set_option maxRecDepth 524288 in
private def p1652099 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x3e407d84e08e8b0c6c1c383368e8712bc21d84ce8e830e8c052473f84b60974286473d8836118239dc50f0e730e1c1c6856e8e6f14342ad82cc8e6b0f442014097873a0e8c313407f863a025c03f4733863a0cda398c0530b121162397c0430371063e0b78221012a034c0c780d48aff128c36f8287050a131407d837b074e018c288857e8caf11d432b448384ca07b4241472d8582008422381c08e5706742c182f28e5312f41c2472786ae0d6424d82d28e4b0f6c245472383f207ec2824721860a0d0a38fc4bd0ada090a38ec1ff04ee18de25c824083e312e431b41e983d207c42c8464588fe1912335c49107ed1646134805901be08fa2c7c205048d02de06d80d106c602da2c6c47909120d0a2c3c1f7043d15f60fb821c8adb039c00645638db6141429c8569085e058a2abc19f05e515462ab85508a9f155c2a745478aae151a299c5570a6514c62ab85308a33155c28c42eb8afa0baa029c57d00a500162be80048a13161c28445418b1a150229dc58d0a7514b62c6852c8a531634294455b8b1a158a291c5910cd5140e2c885028a3f16442ad451b8b1e146a175c56d05d5014e29180528a37146c029450d8a3e014a002c50d0009142628480048df308d437c466f83fe19ba34ac43d0d2919a60ff86688cb307fc32c471984ee1c62345c48f0d151b9e0eb86e68e3714bc122c24500a51a1600286850a551c6624c84b909dd140e28180048dc31b842e7470d8062065a370c7190dc21c3238cc71304d11c5e132829689830e3c260463f871e1b12039c0730c7d1c56047820e8cb707bc32d471188d60fb2386c7110e1a03ca389c04301e5140600281630a02163c29c470d80961c32388c1bb0d3207040ce819f008e0034179864d01c612f4121470f833a0902386c047036a193411f824101ca1bea2c1c4bb0481159e0f780588a970bac22c85670b22160a29bc54b0b0e14da058c49f016208a2385c1ff0976067c1204709811e1b1219ac4bb0836108419a84e68e0f00dc068433588fe0902198c33106691c1638280528243014c09087058a36163c29a470189ea1c021aec03b01b50d5e1ab847d06b9148624d82cf06b9120e11b8296848b161c290423f848a120c11f4703808603aa380c26b05391bfe16783548dfb0c6419a46fb89760bca198c46906620fba37cc229044e02ac32946f7815a035237ac095069509b6137826d00b118e60f9863889db0344111819689d713b423d84ea8de7131423283348de30c641a646ef83e60a7a376c4a309891bae338820e8dd302541cd83588dcf108c0d346e582ca06740dc46e3833a054a370c16502d2003407180ec8dbf128c27046dd808604bc07946db8b1e1404002455d8b1a157236cc1c504391b5e04a834c8a2f163428b46d5892a0f7c245463b846218ea369c35b06ba0ca41db46d18d86083a367c48f06860cfc19183748adf15bc175433d88fa0cf231ec22b0452076431e46cd89761a421a2c08f01890cfe19f847706890f5e1eb83d90c211b2e1c783368d93119419b46c78132025c2dc46ad854a1ab2362c2110d8711b419b46c1897612f417946bf8136087a35ec2c908051aee0f881e900b1147628e80528d730f441ff46b782ba18b235ac4450d311ace0c282268d630c6419b46af815e08aa2b4c56905d51ab61e883ea8d57047405f46a987de11a419c46a7854a0cea352c253044d1a8e09880f28d4302b411a82288d3f023c19c469d895a180234dc0c7032d15ae2bc850b85d6142c2b546998096070234bc46307d91a560cf81be8d27023c10a469183fe0994121468f849e08322a9c05304c614842c385528d1b01cc02c4527800a024c280858f0a4d1a2e19283428d1302b4167835a8d0f0f441f646858b22140a16ac2d5081a0b42341c4a309851a0602f805d0511106620a841907d519fe0868381076d19f618c834a8cf70b7c03082dc8cf3023c33bc20f08da0ce233ac46709c1134623c8473008619ba266c4cd08e61342339c1e7032d19c623384c48cdf19a402c866d81be09d41214669833619a2315c0e30c5519ae2b382ea8cd309cc1204667881a1732307c2790c1d199627883ab092e13a2331c19d048d180e12982590c06090a330c48f06460d02301c4b30972180a323c1ff01be09d4323426984ce09a232fc39f09c11976081864b8486091c082864a8cb7079c02c4659830209cc1124657890a0d0232ac48f0995194e0c080588ca3092c2d3464f8492092c2da464d840e0814006464b83aa0162324c2cf09360d6a323c2290c8b11ec121464382fa0804115464183ee0842134c26900b118ee0c0863b04da08b623f822c8c7f074431ec10500b118ee13682248c7307ac02c463784d6090a31ac325068118ce18c83388c6316cc0f685ce8c5f123422084c88c5b0f441f7462b864e0212314c40f0bbd150e2c385428c4f014c175851d0b22159a312c32306b5188e16083428c430c9c1a0461f80a600b428d858f0a25149606f82428a23014c28885248c3b093c30dc15d0419186608e82868c2f010c0e045b9800a014c28185910a39141e0fb82770b71141600285070a0918560fb820e8c270f440ae83ec8c23001417585050b1a15a2287c0050a22143a307c27b00b11836031860b80a6079428d858f0a91182609b812900b1181e04f83a104ae18161a5846d043d) (ReplayFast.packedGroup 6 0x4ea41bc4b90f1104ee0c28224825704ec0958058906b094c143466186c61982419c12f00b1117e22f82d4905b12e44164831825e036a417c03301ad064e0c980d8905b1b7433744e5895a13c427242d585aa1022415c40d0b8910ee2e3824b0bc90fde21d83f69053049c079482784ee07fc117482586260efa15ec2bd05e5208e27984ca8dff0d9437f482181be0ed234ec69d0995207e0e387a6903b05bc12982248f77056c3dd481b8bfa092c2e641d583aa170a40cc64f0ba2093c2d54817857e0cfa40ac3290e51204e1bf85fe902313f4266480f85720cfa406c5ad0e9a177a405c3c105f20f0a404c095100f07fc1154805854a1a7a350c49f03fe1a82401c16f012a0892400c087011a143a3ffc1ed0dc11ff616483488b73050c2dc47fb808e03c23fcc01f06851f6611387d904491fde1198131052d1fd61cf867c8fe7011c07947f1812a0d3a3f1c08f0d550646117819104511f1619983ee8f5712cc267472b8e7e1bbe0f187aa8dd3047c28846e582d21f8a0d9c1b30a4d1afe15283f28cc7078c313465583ee096410e465184961a0a2c7c6ef04d20a622b3c7d700b110962ef808f0b410a8e1258448837f11ac10e419d8dd213820b2c08b0a05054e004866302a61c7c2ff4153833a054c0b281be83ab092c2db41538012198c02581530e5505fe0bf81d483a30a8c3e24073833a002433180730e5608fc02580df0cb61b92085c4b30ca901ce0a987f100e60744077810b0acd06de0db828887c307dc35f41b7823a19441424153833a002433182050096010c17982690c1e0f842c784bb021619bc13f815303ba06dc21247f1833a0024331820502ca1b94397804b05e60f842c7815302160162331c0e5097a193433147ef811e0cda31bc26b0c6d1fb6133823e8fd712cc26547858f0a0ffa3f4c24f0d051f9e07280ee8fcb037c07647e3808e07023f0c4e1039e13723efc0530b111f7613381a30481163e25d858e8fb7066c0dc47d5897a1dfe07282428b0710842c1403f826a00fc07945f98bf209642df477584961ea2382c391098d1b8e382812283ab08141ef81650dc50446123811103a91cb607280f08e5303943944689857e1cb2044c49f0d1101fe044807e889f0f843bf4449871e1bb2177c44905de113a396c01f0e59042611881088e570814395468986d21a220fec4a70ee901fe0fe807e800f12f4003470d83de1c3213ec49904f91dfe102877e8ecf1c7c2d9465d80aa1972101c49f04051d8624f87d48e8712343a1471f887a1d8a1dbc43b0ec10dfe31985b283ab075413f430983360902154c19f048d06ce154816107dd024e00b80928083010401081b30611039e088837f076d001e07382070016001c178871f0ece091a0d3c267034d1e563ca834c8e1b05a438647d9893e0202172c35f05ca0d623c2c39f073a1e123ebc1ff030209cc113429985320a6c0f581268fab0cac057835e86230c441e147d381c603c23e8c3d10d791f3e38887ae85470a8c15486108f9b0e7c32f84650691165e2d3824b0b2d1b3625184dc84fb060413e8226816b12141a14081810202d2084c1ff04ca08a4113818102fa1f340f681f300b2164408486cd034d115e12d845709bd1f3609382968ecf07540d3475f84ca0a62357c421034d1a363af851d096f0e8c27040b5821202d21c2c2e5081108b61b7833e804f023401380c484030ea425b84e8830f08040c3822a8407080c3574225845a0892081c1030d19076618b84650ece0e120a9c1d503b2054a3e5c1f704191c462528429098510c6218815d0e221a3a2b5c3d30ad51896056849f06c618923e4c15d08621a3c23384c28f8f109c26647c58db6156415747c380be154a3e0c1c7078a0f0403381010a191efe106846b07dd1ef60ac8504824f04d4093805880bb018402e83c281c303841c247bb82ae1e9a3dcc1e50f6f129421684c28f6b047414547b385920d3a3d8c389094e13123d7c4c509860c041c485688f5b0a14145825704aa047c31347ab823e0a2a3d4c215041a023439147a78a3a14342818723010e083a3d2c71104191e8e33887148f431c8c237479f80ee02821d0c39f0742154a369c2a107d502c61ab835b0da6122408880b08f2f12a43cb479d86320d223cdc67504391e6615487228f2f12ac3134025804a077c0cb479588d20ffa3c9c09b0d7e11b41a5479185920ffa377c1350ddd095e12b878f822e0a1a0edc1d903b6139a0a6c1d302991e360b082108f171e24006870f840a1c3a3c4c20701c6090a0a6c14d034d1e1e0fb8259043d1e1616587838ab615a23c0c14308011dfe0d281528efb08043bdc20300191de612c84e08eef0e7c26e4775871613123b9c31d06711dc607b80ff0781160622983fe8ad715a41ea8504886f10dc175c2eb0b010e562b583948edf0464286476d87ba0fda3b5c04700451da6023800c8ecf0e6c27047658ec217d23b1c44505e51d8621f82f28ebf098412f851c8ebb1c8c2b4475b81fa02fa18dc31b066e15d62bd85748eb318043abc4f10bdd1d5617c82f7067518ce22085f48af70cdc17e83388aeb142c2bc8396874f0c6c28d82450aea15ec1d383190c660cdc17e83968ea713dc2f747518b9e1d3e27986008e9b110424684ce8e97045407f80be86370c6c1bd83368e930e7c052468586320c7434280a48e8f)) (q (ReplayFast.packedGroup 6 0x114426f885508a610e408f81e30511114625484d50f0902c629086490cfe122405844398d0e18b415582eb85d610e21a7c1170dd10cae15e834285cf0f541e9873a85ab18b40c3427f90ae1742032c3c100ca0efa054c2070152029a139c207014d0416082827e84070c041f941bf80c615320c3c2a507e60cc41f78301070e118c1e983d5037e15a426f81cd0a8205e20b6c79d0cbe0b3425484ab0dfa15841c6852281cf1de427184a90e61035623784d70801031e2dd84490b85029e195883c810b005c0a1852680e30b9c169402f805e180201ac16d0ed500be2f785cf005e021401a807101aa127411a8203012a031c0c2849d0bda092c37680a70776195c366845105a9035611a80d901aa025406340d5830a127411a8187045620bc3bd4035810a09cc238847d068200d2049c167089d00d60178035046a021405c80e7006e00ec04980950cb2016409280d481cf00bc01a80d9069e02541cf80e70cfa18ac21d8652812703641cf80930fea17f40d9434f846a021406b4273846a021410180ab04e600dc2b34273840602ac11a80db025e159a101c23501ae035441f80330efa18f20d9c5d90546174a06cc8590bb500d60428034818f0e7c1a584650365029e14381ff0d4900be042802f00e2061424e82350bd60e7c2434071830a127411a80ad0406190c417800c805f00bc239847108f2021411a87d70f3d00be35b847d010a0d04063802f00e20e7c01d87b901b101c624f85ea805f127c11a847b010a00bc2f087f5012a191c038402f805e0e7c1a78095014e0362017c49f046a11ec25f80850baa176c05382a50f1e00bc2f440c78d6e031c042847d0682127c23d87f1073e00ec06c80950cfa18a2063c0850d6e11f41a086b708f6031c40485f2818f1c0c053c03708f611fc11a866d00b2196413980a7018e217a381c49f08f608d404287f1073e1f841a740d9846a021406c434f8cfa0d3c16485d281b311ec23f866d01b21c0c41947f19012179a3f0c09501ad1ee604a867d0bc51ade04287b88bd317a435b85ae8f7308d40ff87d709661e7e3368059006e20c201ac23500691e3e05380d68e0f0e7c2fec2c9070514a6233820c87071fc4294432d87060cb2073c5e10bfa206c22440b181ce090a017c66f005e20c201ac49f015a02c437c80d705a600d43be407183fe035c06a870300e20162017c66f02a600bc00646f9893e02b406b80d500e218f2329c4a3073e1bb41c8838908ae1b3405084530c4e047c145854d80ce0f0a1b7c6c10c950d36190807706990216042860086230b242eb4085810a17ba13ac287050a018c0f086e2819b20fc18840978a0614fc0bb4085819a025c13a839b073e172424f80ad06d20b4c0424275812e03342e68275012a02b42e4854d0b8e0dbc3d985c48a9b19f42e445298692119423484e1103a100a188c12500b1025e38380cd01721e7c4298275012a02b40ff8093073e17b42f484a30496130c376830107760a2c143845704a6025c02d81e30df221142d740978746014c04b854d0f71024e04985fd1036128c37686cd0d061f843c7409386220d2c1a7846d08ca0c8416484dd0bb2114c12587af041a083c2948092862317b42ea84a304961bb4366845701420e441c484530c4e047c1884275846a20fc32c865304ea0162329c235107e191c329479f8e0e1e7c429c36f0bc51e7e06682d30f3e213c1b942df85920b7a41fc03710b91c1e41f870706d221641cf8853012a19f242cc2a30bd9214e01d823510b121060928832810b0d7c24480848e0f0cbc1b980ad093e07fc42080ad046a196435082750e0e016241fc853107e0da404a885a90bf090c12080e50342068c179804900191fd63fa85e890b7216c42f48618596101242fc67d0bd5217609780d0907f201c41f485990b2034242dc39f0bd5216611a812f024a196402c483f90a607fc41f46538ca6089241fc03b046a20fc06848578966202242ac4df08ae114c04b4853819a0cbc1b982d30f3f07fc042c0ad093e08d4115883f010a05f43cf485187760a1a090c7e107820efc3a3806580ca0482426c2830781211623d866e80fb148c295807c901312343b0480788e211ec3b0470384e608940e982408d3b038c38180588c5f13f4317462b8bda1fd42f2448783661194404834a819b173c2f7862b019a180209dc48f0d390336206813b06e60cbc06641b3873e061424e865f09ba094c2288227090e0b52066c49d030a10342058235017207fc4038227019a094c14281df032e0554106821508ce11ac0fc81fb0cbe17540d985e6827708d40c280ad040604ec0c38253050e044c3cfc0d100660032315c79f109a1e7c422862b109f13f4085484d865e21123cfc235030a127405688068f1f0e241c884150a95028612e878e80fb1e7c050807d041d1e761cf879c9097111440846fd873e197c3e686fd077e12a425582cd05ee1e0a421c1fb01411d8627e84ca8c9f1054421462b83fe127421d864f049618ac0a9800d008e1b7407980cb0ec1061e24e8186809301240794331854a0cc43534849822e0f02423c4b309912116206837290871f842a584dc907f032c41f462b83fe029c3154841819e20fe097863c8ec3033c31e4085865602bc042867f0ec120f6071808490770b7c33d802a808b01140794839805e04bc069413b846a) (q (ReplayFast.packedGroup 6 0x4c358833b0d0a1d5405282db02b214ac28f82b083cf12cc334802f10ae15040ff866d019e12fc2d08125041605840ac86a7066e0cec28785050b3211a418c82ab0aca15a4165840d0b02168a092c1530a821b1419880910b32051c089813f0782016c1cf81250e7e136c206855b0a0a168c16583d507fd051e34e876901e5049621c840d0b4504862c985b1023a0d143f187090fde004c0ac8684820b12ac1ce84e081b312a427040d385fa080a067c4ab073a2134270402f805e1802066c481097a12ec195403584ae1edc33187ac806700cc16080348153005c2c38077050a0a1c054857c8163212c17940a9838a018c2dc402f805e17ba042c3db07ed01960ae87ca805f173c0668065005e0214032802f019a02c42e080cf0646206403980a9001a00cc0b4804700460aec3c380950e4e19fc07840b186c6021619780b901a6021412580b10bd9034e2e181d50b7a128c376839f0ca60e441c487770c9e1a0a067c32f017202160fb820f0caa1e1c3e58077010903364278064813b05743d24065805e019404e85bb0b8e1794125854c813b01940178105019e033404e819d01b1027606680d304b21e1c2b080950139033e06781058ba20e3c25180b90892130440c824f084e01cc090839f0b9202a400680e7808e05a41f740cf819a034c0678561008e05a42c580e6819f0dcc16b80cf01b1039e06987f30ac1034e12c82a302ca16d2066c5b70546170a051c0e50ff501961dd80cd00ca171c05180b1873e09642c3830f013e047c32a87cd09c60ff407340a38bb6096425f80b903ee1e1c04a80a9016216b412480a300ee083a058c153001a02760198169008e20e40698113024a0a2402c81df0fb5019608283bb03ee033405c80b104a6098412f8147073e19f404e806503ce0e341c3827f0b56172c0b6815d0ad61f143204147820a0eec06680b104a6051c2d581e789661c3c3c4800d0ec21fec36e847901be121c1204147816207dc05c88570b9605b40ae8641028e022c0c3c33303cd051e0ae85c904be09840fb80650736136c26c8147066208842e28095030d051e2a085c903ee05b40ae83310b8a051c28785030aca14fc16586b902f1051e0b981470b9a11bc24d82cf062e0d520c3c3570a420b1c35c85cc816302e42be858701620e7c3ce865f013e138c2ea83fd095207342e285cd00ca102c39c85cb0a8e061c0a181788163161c2be80b9016216ac16185ab03ee12fc21985cb02da0b9c045831d0a820ba4320820f07ce11bc25482510aa21ce2161c1f7028605cc161882b0b9902c62e48587012a15f40fb80b905aa215c2e285cb02ba05b4320808b05ce05cc25980b10b990d1e0ce81f7041e02441a3434f89c607341a7450980a20e8c1a74441851205c41e2419d84b20e7c0ce879a88570e8c424436985120f140e4845082e3071422840a3850a095c0f181e10e36028a088c2e7014605c438d41058776096406684bf005e1e1c32a8095022205940ce85af02a60414006803302d2011c069869501e2044c072828905e6077c35a419d84b20e7c18780cf0c0e1e74271811f0592039e0e680e682230eec3c38095019a00bc0ce847908e211cc23b83590cfe04421a7c7390a9e0d3c14481bf03c904460888242833b0eec12c80cd100e1d8424084a103390d1e12c86550f0e15043b880a305ce14bc0b88245056f047c1448067078905b6048878c819f09641cf816d0f3a138c33a83fd043903361dd84bf005e10ac15b85c70f0e02540a98105001a127c06781690066011c01180cd0fe50ade21583bb097e00bc220834706e600ec0a98105001a05a402387fb00461a5407282b705e50d1e0d481f7097e00bc05c834706d2171416181550866172c152815902c20ba400282e70a8a161c110825f02f2054c08286ad001a109c02383ef8c620702174c08b0ee50b9e28785090a0614bc0518051009e1dc434684a90e710b0e1088091011610cc2e582a50662079e17383ee819f00ec25f8153020a00340b4804705d2008a066c0cf019a0b0c0f386b488830eec215802f0caa05bc3c38095097e054c082800d006605a43f980cf0ce60332219c441102110ae1dd81f7017210ac2e385ad0492083c3c387cb00ee055c0ad852688570eec0fb80b90b66174c21983730b920b5c1cf879d0cfa027c04e840f0b96057410880910baa097c032838d070e0ccc2b5862d07e20b3421587828bab0e7c2be84e307fa199a219c3690b8a215c2e5815d054a190435f83ef066202440458433070e15aa16ac8570b96057415282d48ba709640b245a9881617ea1ddc02f0b7600bc25f83bb0b52054c082800d02d2011c07986dd024a147402c458b8196033c066851d83ce1f6a1ddc5b704920284259816504b620242fc815d041a08540fc81fb0122140c377851c82cb09240508285050e07840f1850d0a3a05941c683bb0f2e13820b2c6d1012205942b3c72302ae08320cec19d0b0d1586054851180e60032187c39f04b21de42338465095212ac10e86070692138c1e181cd07fa0bee22c854b0b160c3c28842eb85f60baa2a6c4a304b21bb442887788a83022c39941058966081c0718789048e066c08280ec8553081c07182a905e5135e07282f2893f12cc3a6448783360162229c56b07dd09fe1c7827e88a3019c305443987a20e7431682a50556) (ReplayFast.packedGroup 6 0x13a0e8c48d0fd506ee25681ba838b0c0c26640a5849a029201ac24d006902c625180b083870b8c16841c183fe19b20dfc4b3048506ee2478822810b123404241b38932209a06cc3e3102501862468060818f022c061c1fb041d01f62ff824b0ca21bb41c9807d011e083c23681f903f6085434f83e90036013c280407d849606cc25180030b4a04cc12586ed07160e4c32884d3050213ec129825904ba06ec2e085eb03fe08d406185fb00fa13741cd83cb06e2175c06c8803018d01f626d841500fa19f20ddc25304b21a842e041b38946137c00183b903660a140e4857e83671bb41c5839309461b7c26f8285050e0e940e480a50c19067626881c082ef127411340b1895212ac23280b0829301cc0a4417183ee1c520b6c445099905963e9804b024903ae11d80ea81f703ec3714153822a1dba0a4c0ed01e6038c3b441478c1203ba0a2c6c10efe0bca09fc01b0e45049637d82a882430f441648319042e11bc090873508ae07e4297854302ed041e23181070705048618c8217070611bc37883a5108504461b386f8820f13541ff410586321ff206cc5fd0592136c3ca40d386e20d72063c5fd0592136c20240c3893a1aca001c4d305020cbc00140b18aea1b22053c1c90c15000e00185ce80c310fc267402d86760f1406280610eaa0b6c189802d0a3215ca052c7b70cc5019e02e80c2809f1edc375820f07161d72020c43d033e06ea014c1070e51005622284ce800700bc02080030b36177421d85e5023a153414580c703be07fc05086190ca202c421381ab02aa16b40dd86990c2e066c2ab8059097a19b2001c041005e000c00a859f0be2023c10787a308da07e40fd838b0726085434f865100360fa439186db0ad214e43db8162802b0054047804f071a1b4200ac2a30b4d000e020802f0b2e092c40c808f0be2047435580c5002a0824009800304b208740db8681014d000e08e808f018a092c00a801304121d14355824900ce097412d80d3071a04842fb80030052103c0d9400384b6097439f87970a5a14ec0b18003028a029418c846e81a7004c047833b078a0b6c030861e80cf092c2e18155011e1d1412481b703be019c1c681210bee034c36084430d31034e33788130c2d019e08e87ef085611940334015811e047406286ab0c821c24108838d0029033e0e286810c1501d623681f903f6201428185150059019e1b484de808301042f74025818a00941444041805e01d4050804100ce166c08e86190516094c12c81df0b7607fc05884b31012177c0ae81110b5902c612c811d041a08543d481f903f6023439f850300be06fc29587490185019e1c68067009f04741a286190e2a1f8c12c8015809e0052033c02f096620242d0806702ba03642c980b10b29019e01787cb041a08542ca81f903f6024428280cf0162164a020c02f00ea0284069859b023a1864259828b078a094c12c825b03be1f04033830b0b7607fc12180e5008216b43dd87a881a700bc03a86d10a82023c04880d3020a164c05883470b2902c625f8153096607fc3368669028e02c40898834820b055c28280ce81a701d401786d1011e024425984bf0f9608342ca81f50e4619b406785930cd210cc0928424819f1cac0b240a7828607143634075849200bc25f80cf00ea166c2d6811d0966054c3b0880d08f2034c11c85bb0caa1e1c04d816f012a176c053800d008e1c34079865d027d034e23b8479096612fc334866d00b2016c0f780430222094c08282f51016034c1cd81550e521a541794111897e054c25982430f120904072800d0aae05a435a4105820a0e642bc850b0952138426f83a308aa091203ac24900ea096432a878701b204741a2808f05121a0432081c50026050c36340d98f0e025432a8259005e06740fb84b3101216842ce88070ec205b423b80d902b20b9c18e82e907ce0a94237859909520d3c1cd82e481b307dc0b68387071a1904045833308a501d62598809070e0e3412484bf022204741a287e3011e025409085b102a6201c00a821102aa01d412985bf096607fc3858243045208bc072818b0d6a0bca03ac68100ea0e8c06c850880eb0a240ef81550b62052403a800d008e18cc0e041498292197c26f80a503921c6a0a4c38d09521e5c39c81c90a621d24271401588da07e40fd869f002a140c36d852b0ab20ac416d82d907861e743a04121823a023c3f18345009e05b4108815902920974342869f02420f9c02e84d908dd0526047821102b205b408e87e3068a1a040908465096e1a12090c8050d3e00b41f3851508de12a4291404f88da07e40fd88050d3e0ab428185150a5600b4027874900b9044601785a4816307fc259870b0486039405840cf849200bc21580cf04b219543c382b7024204742cd8541033a215c088412188561102088c1f70b4205b408840cf805e10ac06785950b7604741a287e30e121fbc42b80130d0a05642df40cf896600bc0678249097e07fc33681210b3616b408e8669078a0f0402c830b073607bc31785df0ec211dc394804104a605240aa871f0c2d01060ff84b30cda19a402c84bf02a61c2c3c4824105e6003422280410c2d052608e83c508560da414484df02e2114423384630952070c10882eb0292023404383f105ee0742090c42b049200bc2a088570242079c08e83450fc6023c38487ef078a)))) (q (q (ReplayFast.packedGroup 6 0x3e0b480470a3a0afc007858d01e603ae32e80588047011c0118689033e06e2070c4ad03fe09dc03087430289033e2b484a70f5d01d6391807481830934347877508ce15a41c484c480eb083c04380508007000c0a3402582c21ef2002c3b301c1000e001800503fe09dc3ea80250966085c12481e4800b001408e85ef0006009427881c9099a11dc060871f00e90016002828901d606a42e08587068a15f404c80ce81d7000c03ac2490b65009625c800304960a0440c8005017201d42f8811d036e1f8c0ef8095004a12640ff82770cd206143c586e50e7a13fc2734025811e000c00282810172075411c857d0c8205bc0aa802480eb000c140881900ea19a4104866e80eb000c1408819011e0754075827b04f219040aa807481d70a0405c82390006075440c824b000a1e2c0b480470a3a161c1f0857d012a17b40b7849704ba1c34244803081830ea4394407580b218240f780ea80d703c403580ec8063149402c402984f209040eb84ee801f00c40b480228007000c30080290bde030413b8171018201d400784f108e6043a007c0050bfe1c54142813f08ce077c08a8119001e1a4c26185b302aa109c0ce410f863211c423c84e907361bd40c8407580ea17aa060c075000a089a03ac0290bde05c40b685ff091a17d423984710756199427281dd0182080c03a40c18e2a11b4402850680eb080404a810f00b2016c04787150d2603040b0807482db05c4002832f097e124c1f1808f0e2a0a1409f81f903f6045408c800f0d2605b433b420188ee11c4100420388ee11c437f420186be08ec1ac4171800a05c41008202844f058c2e042038fd605c2100c6190ead062e1db85f482e317fc002808f0e2a0a1423381f903f60a1c08a81190d2619dc261800f00360fa4280416d803614020b1c3e10bd504fe002828680c709dc1134029800a1862007c1fd00961edc0f08626800b000c300808f000a094c007831902c604741418063041e1b4433b857b027e15dc1cb837b0cfa0254014406382c60a0c0314163811e003c12980bf012a026c2e08029893207fc0c8400f840612cc04782530172003c141802909e219940b8820f0b7a07d424c820109ce0904121842301020bcc117816d029900a6007811d0bdd003e10184b3011e0014129816304b609242d780730f12003405f8095001e16f424c81ff0e16062c3ea8762801f094c3c48073001a127c2f38047001e0954320827502aa056423c84890d2a1b1c28e801500b60bcc02c80290fcd058e10184b304b60924156816304a607962e085b303fe1c7c0f28242831707fc11481b303161b92156c25b0492080c0028163055a11e42d9871f0f550ab612986030faa16cc38f81e4855305a434a427583ee095412986030482037c0cd805900b61b1c0ac821084b705c4047800304b509761d584ef06be0d641b2840705a5096e14581c701f21f0c1a24203800a17fa0f3c42303ae11820e4c4f10fd5058e1d78814828f000c300404f821a0e041da40058496023c10786eb08ce07e40fd83930d2619dc261801b07d2001436d853d0ab20ac4027816281f303e43ad412383fa1842031c1710b81012e1c98435098d000e091800307720724142828700c604540a3808f03c202c402541c984ba096c0a3c123011e1a4c38a867703f2006c09f87a702a60a2c02f8344827f04fc349412583c21432025c4df00961382053c4bb0551012e3a580a6808703c4076804b00860dba091c12300060ee403e84bf0966023c12485f50b6602c4092871f01ca07241298259037e07fc2e0412580e60ee404780b1096612fc3d5847903ca06fc123819b028e003430480ef04a6012c0e48124828f011c0a341e580e6037c07181d9801a196c37241c986f2023c27081d90d3e1fbc2bd831b055a0e5c1e987a10aed048e091807c835b137c27081cd074d048e1f1848d022309241bf87aa805f01f401e802f01f7127c2d9402f80fa169401e802f077206b41428287024607842e080fb04ea08d407b867d0bd607fc08841ad84a609642e0848d07c612cc0ff87430faa1d94267419980a205d6048810782b60852028c5050e46055c347403d8bc600f401782c70b4900f6028803d005e0ee40ba8285050e018c083820308ce1b64371417580a200f401783b902470a1c1018274820f018c26f8747039205d2028c0510b81034e124806480a317d401e802f0b4a0ee409980d30bf6041c063840d0bae0a940284107849205242d94051850a0a1c3df806302b205840ae86db0a6a1524091805103c9034e0178133046a034c11a802f0bae041c0f385ea82eb079429b8122807b178c12c85c10bea00bc16185a503fe12cc1298133048205d40cc824902ba083410a80c703f2024428280f30e7e00f40f181ac858f09240bac1750b6500be2698281005e000c2cd42c380fa178a0bac133029105ce10e821f02ea05cc36342bb873e1e4a15bc327001901ee043807b017d0aa62108246854f0534117404f811e19e4153804e854710d4216856e81d7010c075872e84ff0dec18f834884e7113c15e425185820cfa122c021001904860ab8610820f0b240838120830b12740c2822e84770d9416942098c121c4a041c083065902be0578272840703dc3a38467043d079e1b386f681f70a1c142806301f502a610580a8814b0784052404f849e) (ReplayFast.packedGroup 6 0xf120b9c11d04920a2c0f1805f011a159c3d34151840210da0a7c22d09d1052e09581810d3618ea075c1ff097209f4075406b80d6192c076413b83fe09dc24c8184804307dc3e5820f0042087a06bc24b0f96056400b87110a4e131c1c980d6821f0acc41d408b849e022a081c1e90d7606bc06f81de81ef08c4259875f04ca1a4414d81eb020500ee01d81e50c4902a621387a4814f09a41214091846e0a4431c808181560892027c2970486037c31c402386a220e2010c0f70151007608381488017007401185cf00120084005849105de111c1838073001a038c0ef400b8bfe00242e7800b001a013c12780730b65002e326802100160c9c04883270e420bcc22684bd038a091a01cc40f0bad008e2e7801d001200840118081090a123c3f584b30c9a00e40488247048607140d340918ada067201cc3e30296053c0a8822f048209a4148828f032e00e410140818bea18cc0c583dd000e0032011c01d0c02173c0048021004612cc1334023814e123c2d284b30c9a02040d4813b04a609a4132805b0b8207dc1f080910bd605cc0114081891e05b42d283e30966109c2d9844b02ba0c1434380230bd60e7c08785c104ca1a44109822901020a9a087c09b06960c5c1a140a7891e05b4259864d084e029c2f5810f0b8209941098233042e04ec0a6815d0d0e05da087c3e3084e043c129813b0352112c18386a28277193425982430b661d9c387856c814f0c8c053848a821f0e7c2c3809f0afa197c271846308ca12ac25481cd06920ff417d854b021e0efa053c363045607241e886d280431934300842705e2107c20e858304a60084247818b0ece05b40ae8687004617ac34b865e80470c8c115848a8043180432680a701c617fc213800d00e604ea004c5cf0012008c01080ee82db123c3a987ea80430bc401087670316109c150815d07e5008607782c10042007c177810d83da06e2077c58d007e05b2011c0090b9e008c0d880ef0b1a090423984810219008e01181b1807e09a2011c4b3091e090411f8489004500262e781b10842002421381b505da0c1c182844503161d9c0a686e7091e1fac27b881701e60d0c098848508fa1b3c309823a836b108424782f3064a1fe439641b18b9e180421080ef0bfe109c01f858d04d21f54179830701e6049c0cd813b8fd216ca077c2c1060a111a027c4270d06180200ec5cf097209ac077804f09e613d400e813b048611e424484210e420bcc22681b50e5904ee210826b047a20dc3ea80df05e60c1c182813b001a0684414413b84d61f5425c803f00b2066c1778491068611f419181ee821b1c843118446803b13cc13584b90c6e08fc23c847f09120074277841b004703940ce401d8c6e081c102800d04d608fc086858d0582008400e82ef0d76008a027c0ef0b9e09ac25c8335009e18dc11f847908fe122427483810339013e2e7826b0972013c27584e90237079c116404f8b9e09ac07781d5066a0e041798305067e173c13581d5021a013c1e4824c809f173c13580ef03aa08f425c84d3009e125c191811b030a075c0d886e7027608e424882ee836306c4093829c83ab09ac25c86450486139c10286e7038b06d40ef40ef8bc6173c13584b9084e20dc0e285ff01de1c3c006804703be037c35d81d50bde0e3c26086e108ca04c43f785a483ab04e438040ef8bfe09ac21385b3049e07c42f784f502720cd414e844d060e0c0c07783cd021a18e20e2c26b106e12e4279833504ea07443f581c5089611e408d83070c6e075c41441c584d613cc19a84b903a207542258139038a0a741e683ad0c7109d6387871f001a039402381de84cf123c267818b0bea0fd4345425d859216a2042c5f50bc60a84159868b010a0bd4179425b8496083a126c6390539079e1fc81e682ef05dc2fd4115822a17ea0c2c3f9030901c61fc807082ff05fc2fd4089811217ea11dc3850bf508e636a85fa845f0f7c2fd422d892a17ea115c49b0bf508a624e85fa844f10242fd420387f210420f2c3f905a5046e13584b903c903de07b828680cf046c0334091811a1e32017c003005d01d612780748117083c048808b0405085e25984830cd204aa109c26503fe0902104c2b30032006c10940cb8256032c31d420380a2012a100c0250ad106f624787aa806311e41348183006104fe13287f6820f049c0b4819b01d206f2062c32306c60d0203ac13f00ea023408340bf891e133a02fc20f03f2085408e80bf018a0a1c14580fd00be004c40f41f1871e131a0f7c3b50051079624b84e683c30a7c14d826f0c71077e0b480ee83bb0ae411641238d160bca078c0250ee9033624880cc8187021c06140d7818e048a01dc03b06c608d405680d680971edc02581fd0ad1010e07280f10086011c32641d589e609ac3f5847908e207c43ea882109d10726238833c836f0ad4179419d8e420bca0c8c5290985061e24483170dae08aa073c1a901cd061625c824103ce139a0bbc1ff02ed018e24c8062830711cc23c8267061105c63db84c7072215a20b6c2690b0505a6093819b0fd902d605a866a828f0694120413b8ea204ea0a2c34b0692027c39b413f8f6e1eba090c2a50d52022c0488187066104560c1845e821f0bf41f540f98fbe116a060c11d049a0a2c0f181e10c321edc2a9811d020203e440583c10182023404383890241)) (q (ReplayFast.packedGroup 6 0x12840aa8281097e008c0f7824b000a178c017811d022e169401985b302ae00d4293828500ee094c02385eb06960d341cd82c9029d011e24880c4806700cc0f98510806b06ac38280a4805f128c30084a708ca008c12580050bc60a2c143817704a6071c00785b3014a00d406080fd020217042d2834b0d4217aa014c2df0bd5008e0148047000a178c125802309861a0c25384a50c02131c1ca82f905fa103c2eb81e505ba0b242f581d70646125c1164023884e00142f1802909220f8c02380230b4a092c061802f041e0834046806500c6140421a806a80c705041ec814300c6100c0c281d70bae0b242f5406b804616941258005008e00a4061802f041e023410683e31002140428285650abe15cc15181ab0412129c1458285098a04640a980bb017a0df41bd8315039e072c1a582e110c100be21385e30922092c0fa81f70ce21704180802f0b6610b41ca837900ca01ac0b3817d04e61db2035c00d00c602bc0c285eb062209fa032c49102d60b0405a402f80e601ac01740298046169412585f5086216cc00a85c1018603c438880730051018e15b8340808f008c2d2824b018616a42fa80f10e2210c42d9801502fe1704014c029084e10bc2b48379005f05240b2812903b100a6328860100f204dc0a44023800a178c01484910046175c0d382510c420cfc1a08635018a003415e85eb005e17040fb809302f6063c09e812d00b100be23e82350b5205f416481868053092c2fa87c9008e16ca011c0050bc6069c1258133101e17d406a82350b82019400a4005800a17fc125804b002a17042d9800500fa1804001882d0b49001600185a5096600bc30080050b6600542e081f30cde01cc13b81ff0e1604bc006809f00920bca002c0230bea12cc002802f0eb2180400185a503520924069861b0b8207d424c8277013e09040e08083029a06cc03180ad019207a4179804500520162041c0230bea12cc002802f0eb2034c2e081c10492186c0fa860104ee09040ba87230ae2031c0fc850f02ba0484209842303461ce4119871900b20aac1cd805b1049008e2598005005e1d6430080030b4a0cbc24680fb049205d40638061011208343e581f50b82027c24c82770e3a07041798837037e108c0d281a3043e1c64006805901060d4c01140898492055c282808904ae00f2044c021050a0a2c08f850d04aa00f607085c0805f000c197803d005e05e41f18110800b0014265406f813a062a002c0030b4a01bc3008005014611e423b848d0bea034c0ae85c10242175c13b813b0382027c08d808903d1028e05187670999028e00a85c1099611e404fc2770fa901be001832f007a00bc0bc83e304920dfc2644005899612342fa84cd084e11c423a86010006169409980f3060e00140f381df038a06c40da806f00b21d9c179845d03b605740e18687044d0016265848d0bea11dc2388475099a180400185a5039207542eb85eb01f2027c0ae85b30ece045436e800500b100860f18124802b00842f180030b4a00542d9849f0bfe092c0a8838f008f04cc0a440218b6607dc0518021008e083a051c5b303ee0834023c24b028a17fa010c20b02aa16cc010819104a6003c30040158b6607dc2fa80150bfe092c0c8820d004218040aa82530146178c007c4b900e620dc0068047001e1cb4179819f037208fc06f865a814707dc125820d02c2056430a8711000607f406380d6802b16cc2598073028a178c00185a5007a18040f9800d0146011c15482f3002a012423c812f1082183c1844145896602fc021814483e712e43c4860f04f209ec097869c82f3123c246803c828b062c069876681ab07241ae409f8f8e1afa033c1eb0255000600082590b9e000412980670b4a08dc098809b852e1f9431c4067873e026c00080d50442027c1a584650eee097c130806700a616242a2846902f2050c22c841507da16a42fa40d588da08641a5409f813e0c64000839f0cfa1e7410c821b01aa118c1fd8776813f000412c84b30bc6017600580be80030aec1cf86050cbe138c33a809f08ca12ac254821d069207341fe82fb077e017428d8053028a1e5c289854505fa0b84015800102f101761cf865f0956138c2548605013e19d410e81cd08ca0d241fe82fb077e07cc02e82e105fa152a0f9c39f0cbe138c23284a906920b342ad82288323096401040cf832210a410687bf0f32033a06bc56301ad041613286910fee1f6207fc4a50986105c20a8790814f18e40f980df014d03e616483d1054a041437887d107fe19ec07f81cd083203e20ccc01b00320852025c04b018e06620a8c0c703fa131437984c70ce2129417f820d01160542119c15d04921efa117c269048108b60d88354823712e42748241023613aa115c139053901e625c866e804b00941f281fb08de01e410742298b0a1162112c301082a10da035c4bd01ca01aa10fc4b50e49085e14087fe829708dc0a541e184620782103c3b909f1080e1dc837684030ee41ba41f1877213f20f7c3b909fd07a61dc83b483cf0f2c2f741df879e17ba09ec13d0bdd04a609485ee825b04b42f741d786c217ba0eac3670bdd07261b885ee838b0eb42f741b5875217ba0d8c3ab0bdd04ce09985ee826f04dc2f741af878e17ba0d3c36d0bdd067627a85ee827304e42f7418586d617ba02bc05700aa16420bbc30d0722) (q (ReplayFast.packedGroup 6 0x2c00685b3001205740ab832f0e8a006c2fa848d006a001c40a83b10c71001e2468743006a001c0728815065200841cd83b1032e16a427080b3081e01c412982030c8a0d6a006c155000a17fc0f686b500820bcc072816902910016005858f000a178c00184bf001e16940058207027200340a480ed0b8216cc06f81f70c3a18e42fa82970922094c00b8162801b005423d8108800b000c25f800b0b1e081c09c82170b66093c02540038016003c2d28005001a178c00185cf011e163c269874f033a17fc1c786c30075003600c800b001e16940dd85ff0b1e09ac25c8015033a00bc00885c0800b003c2d28113001a17fc00285cf0272004c2f1812704e2002c00e802e8027023c31f838f068a004c016401d801e169400285cf027200342ff81350016004407585c0801b0014269800b0b9e1d4409382710531002e00c800f0b4a002c2f1808f046217040fb8281001a022c01d85b3027200ac23286ca801b00642ff801f001a007200fc01909660a4c00785a50016178c04782310b8207dc10881490b6605742fa874300c2009200ec5ff0966006400785a50016178c04782310b8207dc108801d053a04d43f581d1006200cc2fa401d8bfe023c0fb821104a609ac13483e10b0e0874300805b0bd602640a1801d0e8a006c00f84cc8037023c23284a9067215ec00d8022803f050c27084df0736073440a86c70ece057c0c5401d816206b2006c4b303da18e414681eb014e037c02b82050d5e00e2005c0190502002c0de85ff046217040fb800d003e16cc318801c803f187406685f4801b003c2d2801904621704140800b037a17fc00f864d03ee003405380370b660044115825307c217ac30e85f50922005a01bc2810016007200fc28101ce16cc0088139003e03b402484d6801b0064140800b037a17fc11885c1001e169414782930f1200dc2d9800d0092004400f802589ae03b2008c24f03ee08343d8820f02ae021c40082a30021003600c828f0f120a4c326800d04821f54121802503420bcc06f804500b100de03980e70019003e0078237003300142e7400f800a173c098809b001e17041298019006e09a201dc08b042e16ca017c2810b6618c401782968073090c23c8846806b12cc0c584ce806705742d9402f80e604d409381690306066c07180e9021a09142c68343090208ba015c4c10206109c08386e0805303dc2598014802305c4261805108ce056c10640098012175c2f1805d091e0042013c4b300b9002600485e2802b08c400a826503fe013a004c5cf005206f416b802700120fd43a18122804f123c18283070e420cfc351802680130b5c085848f089600241a1833f06460c9c10086a3026203bc006804d00aa01b4034813f004a0a3c05b400985ae06ec00482c4805305b42e740278646080200fc4bb027203b4079803f01be007c02c858d0fb9009625d8205028d008e308856f00fe14cc03d80f501b900860b7814d0afa094c11f401981a202542c340178646075c1a04015842607fc14a812703a60412008c481095e12c40db8342801f004400782350262036a007c0cb001e08d400a86390e2d003e0c4800e802b09bc0404011832a003e00781e100ce052a007c0110302003c11a80ab0c7204ac1118296801f003c0088181025608d40c94011846a02440a58197006e09b414b400f801e032c11a829704da00dc276400f831a0242002c00f0bfe12cc00a8249000a178c05f842700de004400785ff000a178c085848f064a1ca40d78340802b16cc00285e3001e17fc0de80430ecd004600785ff000a178c00884b3002a036405f40158032169400a80050bc600642d280110b52103c2eb800f0bfe005c11a803b0bd61c1c0708600802f00142f180170032169400885a9081e175c0128021001e17fc2e087cb004619842f5402584ae045c2e08287007603f408087b30bd5006600785ff002212cc00b811d050e0a2c0e380190e9a16cc0b980208047145c2ae83e302aa056c042825d1075006605082570045005600b800f0bfe004425980050bc61d342d986610bd607742eb80b907c60a2c1428117023e005400c850d0e7e0954011c03d0c01005600b82850022083400a846b03961af42d440198a2e15740aa815702b61414391808500560c8410782e100ee0ef41a54015802e0a2c08b811f00a6155414280110f96170413183a1046a17f42d440118bea005c00785ff000a178c008815d096602a405f4011802a170400785ff000a178c1408010802f003c2ff80050bc60a0412480150b82004608584b3017e07fc3b3809f03e1003e00285e3049600442fa80170862119c25185b3002a083430085c102aa09dc00740178496008c00885f5002e00143e784c5098615741c88019004a1efa00cc199055d005e2628391098610a406780250f5d004612580050bc6124400b802f03f207ec20785d7042a16a401385a50a4e031400c80110051009e20785d70046092c0178467098a130c2d4838903f607e40fb846b07c6186408e80270f6a01d40e38225012e1002017c0170496083200bc017007200142f1849107c6008c12584c507120e4426185a9005e169406285eb01fe0b243d784370aba145c0ad810e805f092c2618023098a0e441c4807500be030c04682250a020f5c3c04017881e175c233825b002e128c30084a708ca) (ReplayFast.packedGroup 1 0x6400580050bfe00043a9858e800300142ff800f0b4a0a0401485c103ee009c2f1808f0422055400285ff0006180401485c1000217ac00785a50502)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1652099 : (runProg 6 (evenMask 217) (s1652099,get4 s1652099 0) p1652099).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h26 h28 h44 h56 h58 h59 h60 h64 h74 h84 h93 h94 h110 h116 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u29 := (R u93 Z1447 93)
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
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u78 := (R (R (R Z3976 u14 14) u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1652099 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u121 Z1276 121),(R (R (R Z2616 u52 52) u59 59) u179 179),(R (R Z4164 u56 56) u120 120)⟩,⟨(R u65 Z424 65),Z1606,(R u121 Z2940 121),(R u65 Z424 65)⟩,⟨(R u7 Z725 7),(R u37 Z1913 37),Z3317,(R u7 Z725 7)⟩,⟨(R u84 Z948 84),(R u101 Z2317 101),Z3816,(R u84 Z948 84)⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u101 Z2736 101),(R u65 Z71 65)⟩,⟨(R Z514 u3 3),Z1712,Z3105,(R Z514 u3 3)⟩,⟨(R Z779 u14 14),(R u57 Z2080 57),Z3386,(R Z779 u14 14)⟩,⟨(R u93 Z1060 93),Z2389,Z3954,(R u93 Z1060 93)⟩⟩,⟨⟨Z285,(R (R u93 Z1495 93) u94 94),Z2797,Z285⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1758,(R (R (R Z3179 u58 58) u64 64) u190 190),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,⟨Z811,(R (R Z2166 u74 74) u110 110),Z3501,Z811⟩,⟨(R Z1128 u94 94),(R (R (R Z2458 u44 44) u64 64) u176 176),(R (R Z4046 u56 56) u120 120),(R Z1128 u94 94)⟩⟩,⟨⟨(R u7 Z341 7),Z1572,(R (R Z2855 u103 103) u120 120),(R u7 Z341 7)⟩,⟨(R u78 Z629 78),(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u78 Z629 78)⟩,⟨(R u26 Z884 26),Z2250,Z3644,(R u26 Z884 26)⟩,⟨Z1184,(R u121 Z2532 121),Z4135,Z1184⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u26 Z1293 26),Z2646,(R u65 Z22 65)⟩,⟨Z444,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 Z2944 121),Z444⟩,⟨(R u71 Z742 71),(R Z1957 u110 110),Z3323,(R u71 Z742 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z2332,Z3824,(R u116 (R u84 Z1000 84) 116)⟩⟩,⟨⟨Z159,Z1390,Z2758,Z159⟩,⟨Z523,Z1728,(R u57 Z3116 57),Z523⟩,⟨(R u78 Z788 78),(R u121 Z2102 121),Z3415,(R u78 Z788 78)⟩,⟨Z1076,Z2411,Z4000,Z1076⟩⟩,⟨⟨(R u78 Z291 78),(R u26 Z1511 26),(R Z2801 u120 120),(R u78 Z291 78)⟩,⟨Z578,Z1773,(R Z3206 u94 94),Z578⟩,⟨(R Z833 u145 145),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3545,(R Z833 u145 145)⟩,⟨(R u7 Z1139 7),Z2468,Z4071,(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z361 71),(R u93 Z1582 93),(R u57 Z2926 57),(R u71 Z361 71)⟩,⟨(R u78 Z680 78),(R u116 Z1858 116),Z3260,(R u78 Z680 78)⟩,⟨(R u84 Z902 84),Z2258,Z3665,(R u84 Z902 84)⟩,⟨Z1210,Z2560,Z4142,Z1210⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R (R u116 Z2694 116) u120 120) u124 124),(R u1 Z37 1)⟩,⟨(R u26 Z460 26),Z1641,(R u121 Z2980 121),(R u26 Z460 26)⟩,⟨(R u71 Z751 71),Z2029,Z3328,(R u71 Z751 71)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z2343,Z3868,(R u116 (R u84 Z1005 84) 116)⟩⟩,⟨⟨(R u84 Z179 84),(R u84 Z1425 84),Z2771,(R u84 Z179 84)⟩,⟨Z538,(R Z1735 u33 33),(R u121 Z3137 121),Z538⟩,⟨(R u78 Z796 78),Z2126,Z3430,(R u78 Z796 78)⟩,⟨Z1106,Z2421,Z4011,Z1106⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z1524 u14 14) u29 29),Z2806,(R u7 Z314 7)⟩,⟨(R Z593 u74 74),(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R Z3210 u94 94) u110 110),(R Z593 u74 74)⟩,⟨(R u65 Z856 65),Z2197,Z3604,(R u65 Z856 65)⟩,⟨(R u71 Z1163 71),(R u57 Z2490 57),Z4077,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z365 71),Z1588,(R u121 Z2930 121),(R u71 Z365 71)⟩,⟨(R (R (R u78 (R Z703 u74 74) 78) u94 94) u110 110),(R u101 Z1901 101),Z3293,(R (R (R u78 (R Z703 u74 74) 78) u94 94) u110 110)⟩,⟨Z928,Z2267,Z3691,Z928⟩,⟨Z1222,(R (R Z2566 u58 58) u178 178),Z4151,Z1222⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1353,(R u37 Z2712 37),(R u1 Z44 1)⟩,⟨Z499,(R Z1654 u94 94),(R u121 Z3038 121),Z499⟩,⟨Z775,(R u57 Z2067 57),Z3359,Z775⟩,⟨Z1023,(R Z2354 u14 14),Z3948,Z1023⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z1443 u90 90) u124 124),(R Z2777 u56 56),(R u84 Z186 84)⟩,⟨Z546,Z1752,(R u121 (R u93 Z3144 93) 121),Z546⟩,⟨(R u78 Z800 78),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3488,(R u78 Z800 78)⟩,⟨(R Z1123 u94 94),Z2435,Z4038,(R Z1123 u94 94)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1560,(R (R Z2829 u39 39) u56 56),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z597,Z1822,Z3227,Z597⟩,⟨(R u26 Z873 26),Z2219,Z3632,(R u26 Z873 26)⟩,⟨(R u71 Z1172 71),(R u57 Z2503 57),Z4112,(R u71 Z1172 71)⟩⟩,⟨⟨(R u1 Z396 1),(R u93 Z1594 93),(R u121 Z2934 121),(R u1 Z396 1)⟩,⟨(R u7 Z713 7),(R u37 Z1907 37),(R (R Z3311 u120 120) u124 124),(R u7 Z713 7)⟩,⟨(R (R Z940 u3 3) u20 20),Z2276,Z3746,(R (R Z940 u3 3) u20 20)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z2594,Z4157,(R u57 (R u26 Z1244 26) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z1277 121),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4167⟩,⟨(R u65 Z431 65),Z1609,(R u121 Z2941 121),(R u65 Z431 65)⟩,⟨(R u71 Z733 71),(R u101 Z1934 101),Z3319,(R u71 Z733 71)⟩,⟨(R u84 Z950 84),(R u101 Z2320 101),Z3820,(R u84 Z950 84)⟩⟩,⟨⟨(R Z87 u74 74),Z1384,(R u101 Z2742 101),(R Z87 u74 74)⟩,⟨(R Z515 u3 3),Z1724,(R u57 Z3106 57),(R Z515 u3 3)⟩,⟨(R Z780 u14 14),(R u121 Z2093 121),Z3388,(R Z780 u14 14)⟩,⟨(R u93 Z1064 93),Z2392,Z3955,(R u93 Z1064 93)⟩⟩,⟨⟨(R u78 Z287 78),(R (R u93 Z1496 93) u94 94),Z2798,(R u78 Z287 78)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z1759 u97 97),(R (R (R Z3180 u58 58) u64 64) u190 190),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨(R u1 Z814 1),(R (R Z2168 u74 74) u110 110),Z3503,(R u1 Z814 1)⟩,⟨(R u7 Z1132 7),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4048,(R u7 Z1132 7)⟩⟩,⟨⟨(R u7 Z342 7),(R Z1579 u29 29),(R u57 Z2923 57),(R u7 Z342 7)⟩,⟨(R u93 (R u78 Z631 78) 93),(R u116 Z1850 116),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u93 (R u78 Z631 78) 93)⟩,⟨(R Z887 u20 20),Z2253,Z3645,(R Z887 u20 20)⟩,⟨Z1196,Z2541,(R (R Z4136 u56 56) u120 120),Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u26 Z1305 26),(R u116 (R u84 Z2677 84) 116),(R u65 Z31 65)⟩,⟨(R u26 Z450 26),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u121 Z2945 121),(R u26 Z450 26)⟩,⟨(R u71 Z745 71),Z2011,Z3324,(R u71 Z745 71)⟩,⟨(R u84 Z1001 84),Z2335,Z3825,(R u84 Z1001 84)⟩⟩,⟨⟨(R (R Z162 u3 3) u20 20),Z1391,Z2760,(R (R Z162 u3 3) u20 20)⟩,⟨Z525,Z1729,(R u57 Z3117 57),Z525⟩,⟨Z790,(R u121 Z2106 121),Z3424,Z790⟩,⟨Z1089,Z2414,Z4002,Z1089⟩⟩,⟨⟨(R u78 Z293 78),(R u26 Z1513 26),(R Z2802 u120 120),(R u78 Z293 78)⟩,⟨Z579,(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R Z3207 u94 94) u110 110),Z579⟩,⟨(R u65 Z847 65),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3548,(R u65 Z847 65)⟩,⟨(R u7 Z1146 7),(R Z2484 u110 110),Z4073,(R u7 Z1146 7)⟩⟩,⟨⟨(R u71 Z362 71),(R u93 Z1583 93),(R u57 Z2927 57),(R u71 Z362 71)⟩,⟨(R (R u78 (R Z699 u74 74) 78) u94 94),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3261,(R (R u78 (R Z699 u74 74) 78) u94 94)⟩,⟨(R u84 Z906 84),Z2260,Z3666,(R u84 Z906 84)⟩,⟨(R u84 Z1213 84),(R (R (R Z2562 u52 52) u58 58) u178 178),(R (R Z4143 u56 56) u120 120),(R u84 Z1213 84)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R u26 Z1313 26) u58 58) u154 154),Z2700,(R u1 Z38 1)⟩,⟨(R Z462 u14 14),Z1651,(R (R Z2998 u90 90) u124 124),(R Z462 u14 14)⟩,⟨Z758,(R (R Z2034 u39 39) u56 56),Z3351,Z758⟩,⟨(R u116 (R u84 Z1006 84) 116),Z2346,Z3941,(R u116 (R u84 Z1006 84) 116)⟩⟩,⟨⟨(R u84 Z181 84),Z1426,Z2772,(R u84 Z181 84)⟩,⟨(R Z540 u67 67),(R Z1737 u33 33),(R u121 (R u93 Z3138 93) 121),(R Z540 u67 67)⟩,⟨(R u78 Z797 78),Z2135,Z3449,(R u78 Z797 78)⟩,⟨Z1109,Z2424,(R (R Z4013 u56 56) u120 120),Z1109⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1553,Z2817,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R Z594 u74 74),(R (R (R Z1814 u67 67) u97 97) u103 103),Z3211,(R Z594 u74 74)⟩,⟨Z859,Z2209,Z3610,Z859⟩,⟨(R u71 Z1167 71),(R u57 Z2493 57),Z4105,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z368 71),(R u93 Z1590 93),(R u121 Z2931 121),(R u71 Z368 71)⟩,⟨(R (R (R u78 (R Z704 u74 74) 78) u94 94) u110 110),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3294,(R (R (R u78 (R Z704 u74 74) 78) u94 94) u110 110)⟩,⟨Z932,(R Z2270 u124 124),Z3696,Z932⟩,⟨(R u84 Z1225 84),(R (R (R Z2567 u52 52) u58 58) u178 178),Z4153,(R u84 Z1225 84)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1358,(R u101 Z2729 101),(R u1 Z45 1)⟩,⟨Z503,(R Z1655 u94 94),(R u121 Z3039 121),Z503⟩,⟨Z776,(R u57 Z2070 57),Z3382,Z776⟩,⟨(R u93 Z1051 93),Z2382,Z3951,(R u93 Z1051 93)⟩⟩,⟨⟨(R u84 Z187 84),(R u93 Z1487 93),Z2784,(R u84 Z187 84)⟩,⟨Z547,Z1753,(R u121 (R u93 Z3149 93) 121),Z547⟩,⟨Z801,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3491,Z801⟩,⟨(R Z1124 u94 94),Z2439,Z4041,(R Z1124 u94 94)⟩⟩,⟨⟨Z334,Z1562,(R (R Z2830 u39 39) u56 56),Z334⟩,⟨(R Z598 u74 74),Z1831,Z3231,(R Z598 u74 74)⟩,⟨(R u26 Z881 26),Z2220,Z3633,(R u26 Z881 26)⟩,⟨(R u71 Z1174 71),(R u121 Z2519 121),Z4132,(R u71 Z1174 71)⟩⟩,⟨⟨(R u1 Z398 1),(R u93 Z1595 93),(R u121 Z2935 121),(R u1 Z398 1)⟩,⟨(R u7 Z714 7),(R u37 Z1908 37),(R (R Z3312 u120 120) u124 124),(R u7 Z714 7)⟩,⟨(R u84 Z944 84),(R u37 Z2278 37),Z3754,(R u84 Z944 84)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z2606,(R (R Z4158 u56 56) u120 120),(R u57 (R u26 Z1245 26) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u121 (R u93 Z1279 93) 121),(R (R (R Z2619 u52 52) u59 59) u179 179),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R Z436 u74 74),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u121 Z2942 121),(R Z436 u74 74)⟩,⟨(R u71 Z739 71),(R u101 Z1937 101),Z3321,(R u71 Z739 71)⟩,⟨(R u84 Z952 84),(R Z2325 u110 110),Z3821,(R u84 Z952 84)⟩⟩,⟨⟨Z141,Z1388,Z2748,Z141⟩,⟨(R Z519 u3 3),Z1726,(R u57 Z3110 57),(R Z519 u3 3)⟩,⟨(R u78 Z785 78),(R u121 Z2096 121),Z3390,(R u78 Z785 78)⟩,⟨(R u93 Z1067 93),Z2401,(R (R Z3956 u56 56) u120 120),(R u93 Z1067 93)⟩⟩,⟨⟨(R u78 Z288 78),(R (R u93 Z1497 93) u94 94),Z2799,(R u78 Z288 78)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R Z1761 u97 97),(R (R (R Z3181 u58 58) u64 64) u190 190),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨(R u1 Z821 1),(R (R Z2169 u74 74) u110 110),Z3505,(R u1 Z821 1)⟩,⟨(R u7 Z1135 7),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4067,(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 Z343 7),(R u93 Z1580 93),(R u57 Z2924 57),(R u7 Z343 7)⟩,⟨(R u93 (R u78 Z635 78) 93),(R u116 Z1852 116),Z3258,(R u93 (R u78 Z635 78) 93)⟩,⟨(R u84 Z891 84),Z2254,Z3651,(R u84 Z891 84)⟩,⟨(R (R Z1205 u20 20) u56 56),Z2548,Z4138,(R (R Z1205 u20 20) u56 56)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R u116 (R u84 Z2683 84) 116),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u26 Z454 26),Z1637,(R u121 Z2977 121),(R u26 Z454 26)⟩,⟨(R u71 Z746 71),Z2022,Z3325,(R u71 Z746 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z2340,Z3854,(R u116 (R u84 Z1003 84) 116)⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),Z1392,Z2762,(R (R Z164 u3 3) u20 20)⟩,⟨Z529,Z1732,(R u121 Z3132 121),Z529⟩,⟨Z791,(R Z2112 u97 97),Z3425,Z791⟩,⟨(R Z1097 u150 150),Z2418,Z4008,(R Z1097 u150 150)⟩⟩,⟨⟨(R Z296 u69 69),Z1515,(R Z2803 u120 120),(R Z296 u69 69)⟩,⟨Z581,(R (R (R Z1788 u3 3) u33 33) u39 39),(R (R Z3208 u94 94) u110 110),Z581⟩,⟨(R u65 Z849 65),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3550,(R u65 Z849 65)⟩,⟨(R u7 Z1148 7),(R Z2485 u110 110),Z4074,(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z363 71),Z1584,(R u57 Z2928 57),(R u71 Z363 71)⟩,⟨(R (R (R u78 (R Z701 u74 74) 78) u94 94) u110 110),(R u101 Z1891 101),Z3262,(R (R (R u78 (R Z701 u74 74) 78) u94 94) u110 110)⟩,⟨Z909,Z2262,Z3668,Z909⟩,⟨(R u84 Z1219 84),(R (R (R Z2563 u52 52) u58 58) u178 178),Z4145,(R u84 Z1219 84)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),(R u37 Z2703 37),(R u1 Z39 1)⟩,⟨Z493,Z1652,(R u121 Z3036 121),Z493⟩,⟨Z764,(R (R Z2035 u39 39) u56 56),Z3352,Z764⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z2351 u14 14),Z3943,(R u116 (R u84 Z1012 84) 116)⟩⟩,⟨⟨Z182,(R u84 Z1428 84),Z2773,Z182⟩,⟨(R Z541 u67 67),Z1749,(R u121 Z3142 121),(R Z541 u67 67)⟩,⟨(R u78 Z798 78),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3469,(R u78 Z798 78)⟩,⟨Z1112,(R Z2430 u103 103),Z4015,Z1112⟩⟩,⟨⟨(R u71 Z320 71),Z1558,Z2821,(R u71 Z320 71)⟩,⟨(R Z595 u74 74),(R (R (R Z1817 u67 67) u97 97) u103 103),Z3225,(R Z595 u74 74)⟩,⟨Z864,Z2217,Z3611,Z864⟩,⟨(R u71 Z1169 71),(R u57 Z2497 57),Z4106,(R u71 Z1169 71)⟩⟩,⟨⟨Z387,(R u93 Z1591 93),(R u121 Z2932 121),Z387⟩,⟨(R u7 Z707 7),Z1905,Z3300,(R u7 Z707 7)⟩,⟨Z935,(R Z2274 u124 124),Z3742,Z935⟩,⟨Z1235,(R u116 Z2579 116),(R (R Z4154 u56 56) u120 120),Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u101 Z2732 101),(R u65 Z65 65)⟩,⟨Z509,(R Z1656 u94 94),(R u121 Z3040 121),Z509⟩,⟨Z777,(R u57 Z2074 57),Z3384,Z777⟩,⟨(R u93 Z1054 93),Z2385,Z3952,(R u93 Z1054 93)⟩⟩,⟨⟨Z247,(R u93 Z1490 93),Z2788,Z247⟩,⟨Z557,Z1755,(R u121 (R u93 Z3150 93) 121),Z557⟩,⟨Z802,(R Z2164 u110 110),Z3495,Z802⟩,⟨(R Z1126 u94 94),Z2444,Z4042,(R Z1126 u94 94)⟩⟩,⟨⟨(R u7 Z339 7),Z1563,Z2847,(R u7 Z339 7)⟩,⟨(R (R (R Z623 u5 5) u14 14) u29 29),(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R (R Z3232 u59 59) u64 64) u191 191),(R (R (R Z623 u5 5) u14 14) u29 29)⟩,⟨(R u26 Z882 26),Z2221,Z3635,(R u26 Z882 26)⟩,⟨(R u71 Z1175 71),(R u121 Z2523 121),Z4133,(R u71 Z1175 71)⟩⟩,⟨⟨(R u1 Z401 1),Z1597,(R u121 Z2937 121),(R u1 Z401 1)⟩,⟨(R u7 Z722 7),(R u37 Z1910 37),(R (R Z3315 u120 120) u124 124),(R u7 Z722 7)⟩,⟨(R u84 Z945 84),(R u37 Z2281 37),Z3756,(R u84 Z945 84)⟩,⟨(R u57 Z1251 57),Z2613,Z4160,(R u57 Z1251 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 (R u93 Z1280 93) 121),(R u116 Z2626 116),(R u65 Z21 65)⟩,⟨(R u26 Z443 26),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u121 Z2943 121),(R u26 Z443 26)⟩,⟨(R u71 Z740 71),(R u101 Z1941 101),Z3322,(R u71 Z740 71)⟩,⟨Z958,Z2330,Z3823,Z958⟩⟩,⟨⟨Z156,Z1389,Z2753,Z156⟩,⟨Z522,Z1727,(R u57 Z3111 57),Z522⟩,⟨(R u78 Z787 78),(R u121 Z2100 121),Z3412,(R u78 Z787 78)⟩,⟨(R Z1072 u69 69),(R Z2404 u39 39),Z3958,(R Z1072 u69 69)⟩⟩,⟨⟨(R u78 Z290 78),(R (R u93 Z1498 93) u94 94),(R Z2800 u120 120),(R u78 Z290 78)⟩,⟨Z577,Z1765,(R (R (R Z3184 u58 58) u64 64) u190 190),Z577⟩,⟨(R u1 Z827 1),Z2170,Z3506,(R u1 Z827 1)⟩,⟨(R u7 Z1137 7),Z2467,Z4070,(R u7 Z1137 7)⟩⟩,⟨⟨(R u7 Z344 7),(R u93 Z1581 93),(R u57 Z2925 57),(R u7 Z344 7)⟩,⟨(R u93 Z644 93),(R u116 Z1854 116),Z3259,(R u93 Z644 93)⟩,⟨(R u84 Z894 84),Z2256,Z3663,(R u84 Z894 84)⟩,⟨(R u84 Z1209 84),Z2551,Z4141,(R u84 Z1209 84)⟩⟩⟩,⟨⟨⟨Z35,(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154),(R u116 (R u84 Z2689 84) 116),Z35⟩,⟨(R u26 Z456 26),Z1639,(R u121 Z2978 121),(R u26 Z456 26)⟩,⟨(R u71 Z748 71),Z2026,Z3327,(R u71 Z748 71)⟩,⟨(R u84 Z1004 84),Z2341,Z3866,(R u84 Z1004 84)⟩⟩,⟨⟨Z178,Z1393,Z2770,Z178⟩,⟨Z535,(R Z1734 u33 33),(R u121 Z3136 121),Z535⟩,⟨(R u78 Z795 78),Z2117,Z3427,(R u78 Z795 78)⟩,⟨Z1105,Z2420,Z4009,Z1105⟩⟩,⟨⟨(R u7 Z304 7),(R u26 Z1518 26),(R Z2805 u120 120),(R u7 Z304 7)⟩,⟨Z591,Z1799,(R (R Z3209 u94 94) u110 110),Z591⟩,⟨(R u65 Z853 65),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3551,(R u65 Z853 65)⟩,⟨(R u7 Z1149 7),(R Z2487 u110 110),(R (R Z4075 u56 56) u120 120),(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 Z364 71),Z1585,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u71 Z364 71)⟩,⟨(R (R (R u78 Z702 78) u94 94) u110 110),(R u101 Z1892 101),Z3263,(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨Z917,Z2264,Z3670,Z917⟩,⟨(R u84 Z1220 84),(R (R (R Z2565 u52 52) u58 58) u178 178),(R (R Z4149 u56 56) u120 120),(R u84 Z1220 84)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1341,(R u37 Z2706 37),(R u1 Z43 1)⟩,⟨Z496,(R Z1653 u94 94),(R u121 Z3037 121),Z496⟩,⟨Z768,Z2064,Z3353,Z768⟩,⟨(R u84 Z1017 84),(R Z2353 u14 14),Z3945,(R u84 Z1017 84)⟩⟩,⟨⟨(R u84 Z184 84),(R u84 Z1437 84),(R Z2776 u56 56),(R u84 Z184 84)⟩,⟨(R Z545 u67 67),Z1751,(R u121 Z3143 121),(R Z545 u67 67)⟩,⟨(R u78 Z799 78),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3472,(R u78 Z799 78)⟩,⟨Z1121,(R Z2432 u103 103),Z4035,Z1121⟩⟩,⟨⟨(R u71 Z330 71),Z1559,Z2824,(R u71 Z330 71)⟩,⟨(R Z596 u74 74),Z1818,Z3226,(R Z596 u74 74)⟩,⟨(R u26 Z869 26),Z2218,Z3613,(R u26 Z869 26)⟩,⟨(R u71 Z1171 71),(R u57 Z2499 57),(R (R Z4110 u56 56) u120 120),(R u71 Z1171 71)⟩⟩,⟨⟨(R u1 Z389 1),(R u93 Z1592 93),(R u121 Z2933 121),(R u1 Z389 1)⟩,⟨(R u7 Z710 7),(R u37 Z1906 37),Z3306,(R u7 Z710 7)⟩,⟨(R (R Z938 u3 3) u20 20),(R Z2275 u124 124),Z3745,(R (R Z938 u3 3) u20 20)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z2592,Z4156,(R u57 (R u26 Z1239 26) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u101 Z2734 101),(R u65 Z68 65)⟩,⟨Z512,(R Z1658 u94 94),(R u121 Z3041 121),Z512⟩,⟨Z778,(R u57 Z2076 57),Z3385,Z778⟩,⟨(R u93 Z1058 93),Z2388,Z3953,(R u93 Z1058 93)⟩⟩,⟨⟨(R u78 Z284 78),(R (R u93 Z1494 93) u94 94),Z2796,(R u78 Z284 78)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1756,Z3158,(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z809,(R (R Z2165 u74 74) u110 110),Z3500,Z809⟩,⟨(R Z1127 u94 94),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4044,(R Z1127 u94 94)⟩⟩,⟨⟨(R u7 Z340 7),Z1571,Z2850,(R u7 Z340 7)⟩,⟨(R u93 (R u78 Z628 78) 93),(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u93 (R u78 Z628 78) 93)⟩,⟨Z883,Z2222,Z3641,Z883⟩,⟨Z1182,(R u121 Z2529 121),Z4134,Z1182⟩⟩,⟨⟨(R Z410 u137 137),Z1604,(R u121 Z2938 121),(R Z410 u137 137)⟩,⟨(R u7 Z723 7),(R u37 Z1911 37),(R (R Z3316 u120 120) u124 124),(R u7 Z723 7)⟩,⟨(R u84 Z947 84),(R u101 Z2313 101),Z3757,(R u84 Z947 84)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R (R Z2615 u52 52) u59 59) u179 179),(R (R Z4163 u56 56) u120 120),(R u121 (R u93 Z1274 93) 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1652099 ok1652099)
