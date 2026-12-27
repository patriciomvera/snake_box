import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3424613) (lf 286739) (lf 286739)) (lf 96218878664867) (lf 14698569875) (lf 62129856929895)) (node (node (lf 1204243) (lf 123157382692916) (lf 1204243) (lf 1204243)) (lf 864788446912544912) (lf 14832853147) (lf 1859795)) (node (lf 10404369013426501148690) (lf 1564735) (lf 70925010313297) (lf 9408965512754617893054)) (node (lf 123705863938193) (lf 1679555) (lf 9076870068535266394310) (lf 3440941))) (node (node (node (lf 9592613182896179609605) (lf 3375473) (lf 9592613182896179609605) (lf 9592613182896179609605)) (lf 97318390292645) (lf 990910679573217476) (lf 140203773485287)) (node (node (lf 1220629) (lf 15436529766) (lf 1220629) (lf 1220629)) (lf 1482805) (lf 53332555702301) (lf 16577781943)) (node (lf 88521223397517) (lf 140200551866551) (lf 1013431976446263456) (lf 3514795)) (node (lf 1351717) (lf 100344827939109294114897932) (lf 925801) (lf 3326271))) (node (node (node (lf 1630343) (lf 3473789) (lf 1630343) (lf 1630343)) (lf 4228259887) (lf 9076798002144061571270) (lf 111225898279995991999184976)) (node (node (lf 117110136283283) (lf 16107700336) (lf 117110136283283) (lf 117110136283283)) (lf 12953510069) (lf 1008927827197264028) (lf 16846250171)) (node (lf 2214846491) (lf 1630403) (lf 1876069) (lf 3408153)) (node (lf 125906229502117) (lf 1712335) (lf 15906726059) (lf 3260747))) (node (node (node (lf 1433745) (lf 1695879) (lf 1433745) (lf 1433745)) (lf 16040583343) (lf 123709622509781) (lf 974931)) (node (node (lf 118209782210711) (lf 16644751446) (lf 118209782210711) (lf 118209782210711)) (lf 138001528610971) (lf 140202833862871) (lf 69826975227999)) (node (lf 12819095703) (lf 1026932878448541828) (lf 1062977070778040484) (lf 3359011)) (node (lf 819750800901554310) (lf 132506252353681) (lf 7315693645) (lf 3424599)))) (node (node (node (node (lf 1335429) (lf 3359079) (lf 1335429) (lf 1335429)) (lf 129204227498147) (lf 12544200349672429731860) (lf 69826572574767)) (node (node (lf 1812127763) (lf 16644472884) (lf 1812127763) (lf 1812127763)) (lf 3557187603) (lf 14698569883) (lf 2023543)) (node (lf 102814874558611) (lf 1432213954964602910) (lf 106390194929471084095537232) (lf 8657969249)) (node (lf 1335331) (lf 1925315) (lf 9076870068535266164902) (lf 3326257))) (node (node (node (lf 11074117765) (lf 3482023) (lf 11074117765) (lf 11074117765)) (lf 130303739125925) (lf 990910679573102740) (lf 9372026984762365821102)) (node (node (lf 29139004465171) (lf 12886425658) (lf 29139004465171) (lf 29139004465171)) (lf 1387137825643986964) (lf 6241820701) (lf 16712016089)) (node (lf 121506572230797) (lf 140200551833759) (lf 7181475939) (lf 3162383)) (node (lf 29140078338083) (lf 14027432077) (lf 136905372803301) (lf 3227973))) (node (node (node (lf 42334217805837) (lf 3383707) (lf 42334217805837) (lf 42334217805837)) (lf 7449468971) (lf 9076798002144061472918) (lf 111225898279994892218925104)) (node (node (lf 117110136283269) (lf 16107044931) (lf 117110136283269) (lf 117110136283269)) (lf 12886393012) (lf 69825498701915) (lf 8657936477)) (node (lf 2080595991) (lf 5704884293) (lf 13134550210374361710628) (lf 3522841)) (node (lf 1026919682631049378) (lf 1712209) (lf 9224444023324234498218) (lf 3490125))) (node (node (node (lf 2214731789) (lf 2031751) (lf 2214731789) (lf 2214731789)) (lf 7583703087) (lf 123159866687700) (lf 1007667)) (node (node (lf 153933775552532) (lf 139653010145376) (lf 153933775552532) (lf 153933775552532)) (lf 1126004372998078618) (lf 140202699612319) (lf 115457138711704186634616894)) (node (lf 1318945) (lf 963883583311200390) (lf 1892455) (lf 3326247)) (node (lf 162730942447652) (lf 1728595) (lf 132507057873125) (lf 3277149)))) (node (node (node (node (lf 1335443) (lf 3506535) (lf 1335443) (lf 1335443)) (lf 129205167022243) (lf 121510599237843) (lf 110620845065368920025317422)) (node (node (lf 10403094675) (lf 1491011) (lf 10403094675) (lf 10403094675)) (lf 12148170915) (lf 53332555817045) (lf 17114800375)) (node (lf 981871590655615122) (lf 140200686117051) (lf 123710025212113) (lf 3227907)) (node (lf 11208532131) (lf 5436448837) (lf 7047274597) (lf 3473717))) (node (node (node (lf 13221798021) (lf 3252619) (lf 13221798021) (lf 13221798021)) (lf 792728653582860428) (lf 103367511432038939215151126) (lf 62129856946257)) (node (node (lf 3556941829) (lf 1597632) (lf 3556941829) (lf 3556941829)) (lf 99517816152213) (lf 123709890977949) (lf 1007723)) (node (lf 121506572181645) (lf 12953575585) (lf 106993846205060452603936802) (lf 3293455)) (node (lf 6778429477) (lf 15906611405) (lf 136355549880548) (lf 3375433))) (node (node (node (lf 112710479126669) (lf 3539327) (lf 112710479126669) (lf 112710479126669)) (lf 11879702695) (lf 5973401685) (lf 1085498367919587536)) (node (node (lf 954862087519248516) (lf 2031695) (lf 954862087519248516) (lf 954862087519248516)) (lf 94902964506261946789871642) (lf 69825364451415) (lf 1711438235333132348)) (node (lf 6375596055) (lf 5704818693) (lf 128108474425509) (lf 3277083)) (node (lf 1368103) (lf 7584096337) (lf 7315742821) (lf 3375445))) (node (node (node (lf 5436219409) (lf 16644276252) (lf 5436219409) (lf 5436219409)) (lf 11216124826914795126800) (lf 1794139) (lf 13651140118577370775602)) (node (node (lf 153937533730838) (lf 131956831289446) (lf 153937533730838) (lf 153937533730838)) (lf 33539064504365) (lf 9371954918370892693662) (lf 140204578824415)) (node (lf 6509830173) (lf 12101532535098593296452) (lf 108203214782563847118798886) (lf 3457321)) (node (lf 162734700625956) (lf 6107619411) (lf 132507057823917) (lf 3408225)))) (node (node (node (node (lf 1089541) (lf 3211631) (lf 1089541) (lf 1089541)) (lf 1417261) (lf 117112149942421) (lf 132507192090799)) (node (node (lf 12013723795) (lf 14228570196) (lf 12013723795) (lf 12013723795)) (lf 12282388627) (lf 6241869853) (lf 17114783975)) (node (lf 85837127663781805736280084) (lf 140200686117039) (lf 1013431976714764496) (lf 3326211)) (node (lf 11476983971) (lf 5167947789) (lf 860263) (lf 3440955))) (node (node (node (lf 581639) (lf 3375485) (lf 581639) (lf 581639)) (lf 1062944631225090188) (lf 119311441748167) (lf 70926084186193)) (node (node (lf 46732801187861) (lf 14362869846) (lf 46732801187861) (lf 46732801187861)) (lf 12819292327) (lf 123709890863261) (lf 8523833403)) (node (lf 990879889489084556) (lf 581699) (lf 15772475619) (lf 3211543)) (node (lf 99517413499043) (lf 663631) (lf 7449960491) (lf 3490121))) (node (node (node (lf 918828891648401540) (lf 1491079) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819226795) (lf 6510288981) (lf 1085498367650955440)) (node (node (lf 5838725143) (lf 126458065109076) (lf 5838725143) (lf 5838725143)) (lf 94905178115550791936065562) (lf 105785658228184424664121374) (lf 2089087)) (node (lf 14966595743) (lf 117111747289221) (lf 130307766132901) (lf 3522845)) (node (lf 100617059360931) (lf 101553901350691461298487312) (lf 62129722662957) (lf 3490133))) (node (node (node (lf 11879587985) (lf 12215287860) (lf 11879587985) (lf 11879587985)) (lf 106114751766673) (lf 6376087579) (lf 2023603)) (node (node (lf 32437539397651) (lf 17047683198) (lf 32437539397651) (lf 32437539397651)) (lf 33538661785629) (lf 53332690051153) (lf 1148555360443678910)) (node (lf 106113677910173) (lf 1477237858288402502) (lf 131407277777063) (lf 3244331)) (node (lf 58827831877675) (lf 14698586323) (lf 1080994218401956012) (lf 3514795))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3457381) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 102816082665643) (lf 8043744303020015894674) (lf 69826572574827)) (node (node (lf 1543675923) (lf 125356405981236) (lf 1543675923) (lf 1543675923)) (lf 1466419) (lf 14967070931) (lf 1859763)) (node (lf 87421711769747) (lf 69823216705583) (lf 53332555735073) (lf 8658083953)) (node (lf 123708011454621) (lf 1794253) (lf 9076870068535266394278) (lf 3457325))) (node (node (node (lf 10000343173) (lf 3408241) (lf 10000343173) (lf 10000343173)) (lf 97318390292621) (lf 990910679573217428) (lf 140203773452463)) (node (node (lf 1946329107) (lf 16107618416) (lf 1946329107) (lf 1946329107)) (lf 33538661720085) (lf 6510321693) (lf 16577650871)) (node (lf 121506840682651) (lf 140200551866543) (lf 1013430876934635680) (lf 3522821)) (node (lf 3020202019) (lf 14027432133) (lf 132506789404901) (lf 3350935))) (node (node (node (lf 9195012228) (lf 3506557) (lf 9195012228) (lf 9195012228)) (lf 7449485359) (lf 8191327264458147414166) (lf 111225898279995991999184944)) (node (node (lf 99516339626117) (lf 2031808) (lf 99516339626117) (lf 99516339626117)) (lf 16711606453) (lf 1008927826794610844) (lf 16846119099)) (node (lf 2214846487) (lf 1728707) (lf 55531981545509) (lf 3424537)) (node (lf 125905692565637) (lf 1695943) (lf 16846282987) (lf 3293515))) (node (node (node (lf 1433759) (lf 14227767303) (lf 1433759) (lf 1433759)) (lf 8781505959783715651750) (lf 136903762043093) (lf 974899)) (node (node (lf 819742003734659206) (lf 125359358771296) (lf 819742003734659206) (lf 819742003734659206)) (lf 138001260044443) (lf 123710025162911) (lf 69826975227967)) (node (lf 14966579351) (lf 1630279) (lf 1044961022799544484) (lf 3211559)) (node (lf 1035923583015338118) (lf 1080987069898670284) (lf 7315693613) (lf 3473751)))) (node (node (node (node (lf 1597573) (lf 3408231) (lf 1597573) (lf 1597573)) (lf 129205167038635) (lf 12544182333624451366932) (lf 69826438324327)) (node (node (lf 5570256915) (lf 139650057355316) (lf 5570256915) (lf 5570256915)) (lf 3959840803) (lf 16846119067) (lf 8523800679)) (node (lf 120407060603027) (lf 106115691405495) (lf 106390194929471084095537184) (lf 1729453183866896480)) (node (lf 2617548835) (lf 1925339) (lf 9076870067985174806694) (lf 3375413))) (node (node (node (lf 13221601413) (lf 3506545) (lf 13221601413) (lf 13221601413)) (lf 130303739125901) (lf 1761367) (lf 9372026984762097385646)) (node (node (lf 46732801122323) (lf 116560715481146) (lf 46732801122323) (lf 46732801122323)) (lf 11363464594523139899412) (lf 6241755165) (lf 136905708339416)) (node (lf 88521223348365) (lf 9371810785588483047582) (lf 6778806307) (lf 3211535)) (node (lf 3557138469) (lf 14832738501) (lf 131957033582820) (lf 3211591))) (node (node (node (lf 86321394720901) (lf 3408255) (lf 86321394720901) (lf 86321394720901)) (lf 4228243495) (lf 9076798001593970114710) (lf 132507192107217)) (node (node (lf 810733704834072708) (lf 2031683) (lf 810733704834072708) (lf 810733704834072708)) (lf 16644489396) (lf 69825498701911) (lf 8657805373)) (node (lf 4228112411) (lf 6778626117) (lf 13134568224772871192612) (lf 3162395)) (node (lf 1026919682161262724) (lf 6510223437) (lf 1941613) (lf 3178833))) (node (node (node (lf 3288473613) (lf 17046757502) (lf 3288473613) (lf 3288473613)) (lf 3288702993) (lf 136354006221012) (lf 811091)) (node (node (lf 1261056276323024916) (lf 126459138850916) (lf 1261056276323024916) (lf 1261056276323024916)) (lf 1126004372998013082) (lf 140202699579551) (lf 115457138711704186097745982)) (node (lf 2214846493) (lf 1035941177349128326) (lf 61029808136231) (lf 3375401)) (node (lf 1333122667527847972) (lf 5839167571) (lf 132507057873069) (lf 3211615)))) (node (node (node (node (lf 1597587) (lf 3539303) (lf 1597587) (lf 1597587)) (lf 1053937981860438178) (lf 119311307530437) (lf 110621361578709332567638062)) (node (node (lf 12013707411) (lf 1597622) (lf 12013707411) (lf 12013707411)) (lf 12148170899) (lf 6510321755) (lf 16712130791)) (node (lf 981886983952621714) (lf 106115691372719) (lf 123710025179345) (lf 3252619)) (node (lf 11476967587) (lf 6241787981) (lf 7047274597) (lf 3506485))) (node (node (node (lf 7231862348606289805445) (lf 3449251) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1062946280693907620) (lf 103367511405016791359471638) (lf 62129856946225)) (node (node (lf 5704425477) (lf 1572943) (lf 5704425477) (lf 5704425477)) (lf 12148056213) (lf 121510733455517) (lf 1007707)) (node (lf 720662262378037388) (lf 12953460897) (lf 15504023779) (lf 3326223)) (node (lf 29140078338053) (lf 14832738445) (lf 1925227) (lf 3408201))) (node (node (node (lf 95118293049477) (lf 3244417) (lf 95118293049477) (lf 95118293049477)) (lf 12819243183) (lf 6510288983) (lf 1085498367919587504)) (node (node (lf 1237015) (lf 2031823) (lf 1237015) (lf 1237015)) (lf 94905178124558541550665770) (lf 52232909938719) (lf 1711438235333001276)) (node (lf 6375858207) (lf 6778560517) (lf 130307497681093) (lf 3326235)) (node (lf 6912532515) (lf 6510223377) (lf 59930565189677) (lf 3391829))) (node (node (node (lf 10805715085) (lf 12215222316) (lf 10805715085) (lf 10805715085)) (lf 106114751783085) (lf 6376104027) (lf 2056439)) (node (node (lf 153937533730836) (lf 16644882534) (lf 153937533730836) (lf 153937533730836)) (lf 4094124085) (lf 9371950412022486253726) (lf 140204578693311)) (node (lf 53328528777233) (lf 1477229061658427460) (lf 108203214755541699262988326) (lf 3506473)) (node (lf 1400875) (lf 5839151123) (lf 132507057627309) (lf 3440993)))) (node (node (node (node (lf 2483200005) (lf 3244399) (lf 2483200005) (lf 2483200005)) (lf 59926672416811) (lf 121510599237829) (lf 140203907735783)) (node (node (lf 12013756563) (lf 14362787926) (lf 12013756563) (lf 12013756563)) (lf 12550824099) (lf 6510321749) (lf 17114783959)) (node (lf 85837127663780156267462668) (lf 140200686117023) (lf 8302034753247350751392) (lf 3350935)) (node (lf 12013854883) (lf 7315628109) (lf 7584161893) (lf 3211583))) (node (node (node (lf 1122439) (lf 3391869) (lf 1122439) (lf 1122439)) (lf 1062946280693858444) (lf 119311441748119) (lf 70926084186161)) (node (node (lf 46732801122309) (lf 15033958496) (lf 46732801122309) (lf 46732801122309)) (lf 12819292311) (lf 121510330736797) (lf 17114816747)) (node (lf 990878240020267148) (lf 680003) (lf 15504007331) (lf 3277079)) (node (lf 125905692565667) (lf 647239) (lf 109412288176133265261609002) (lf 3539273))) (node (node (node (lf 253959) (lf 1572871) (lf 253959) (lf 253959)) (lf 16040452267) (lf 6510288981) (lf 1085497268139327664)) (node (node (lf 10256777031044682629126) (lf 131955623329876) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 105015911276699) (lf 123710025195735) (lf 70927023792191)) (node (lf 10671579287) (lf 125907840311429) (lf 128108474179749) (lf 3178785)) (node (lf 127005338427555) (lf 132506252353741) (lf 7584194637) (lf 3539285))) (node (node (node (lf 14027071633) (lf 12886376500) (lf 14027071633) (lf 14027071633)) (lf 132504104607917) (lf 14967087323) (lf 2056419)) (node (lf 50031738724379) (lf 4094074925) (lf 70925010329693) (lf 1148555360443547838)) (node (lf 123705863954589) (lf 1477237858288402500) (lf 128108608413863) (lf 3309867)) (node (lf 32438747488291) (lf 14295916691) (lf 1067481769849749676) (lf 3309923))))) (node (node (node (node (node (lf 1106053) (lf 3506533) (lf 1106053) (lf 1106053)) (lf 129204361732267) (lf 1744981) (lf 69826572574823)) (node (node (lf 1812111379) (lf 126455917625396) (lf 1812111379) (lf 1812111379)) (lf 3959857203) (lf 16846151899) (lf 1728691)) (node (lf 102815008792731) (lf 69823216705567) (lf 70925010313249) (lf 8658083937)) (node (lf 123708011454609) (lf 1925325) (lf 8781695141208057757862) (lf 3506477))) (node (node (node (lf 11074084997) (lf 3441009) (lf 11074084997) (lf 11074084997)) (lf 130304007577771) (lf 972894631594852500) (lf 9372026984762366017742)) (node (node (lf 3556941843) (lf 2031798) (lf 3556941843) (lf 3556941843)) (lf 1387141674136125476) (lf 6241820749) (lf 16712130793)) (node (lf 86322065875085) (lf 140200551866527) (lf 1859683) (lf 3547567)) (node (lf 3557072931) (lf 14832771277) (lf 136904835916005) (lf 3547567))) (node (node (node (lf 9664798854) (lf 3539325) (lf 9664798854) (lf 9664798854)) (lf 3154468903) (lf 9076798002144061571222) (lf 111225344864161882050265136)) (node (node (lf 117108525670533) (lf 17047224446) (lf 117108525670533) (lf 117108525670533)) (lf 16711688375) (lf 1826911) (lf 1144052309766652090)) (node (lf 4228128799) (lf 1859779) (lf 13134568226422340206660) (lf 3473689)) (node (lf 125906229436549) (lf 1827023) (lf 16040943787) (lf 3342667))) (node (node (node (lf 927837191354318982) (lf 16107044871) (lf 927837191354318982) (lf 927837191354318982)) (lf 1450033) (lf 136904298930391) (lf 1007715)) (node (node (lf 963857191810515078) (lf 131956428636256) (lf 963857191810515078) (lf 963857191810515078)) (lf 855786745484361882) (lf 140202833862815) (lf 115457138711704186634747998)) (node (lf 14966841503) (lf 6912925767) (lf 1062975421309026468) (lf 3227943)) (node (lf 1035927981531652230) (lf 1008921229322190992) (lf 7315497005) (lf 3490135)))) (node (node (node (node (lf 1204359) (lf 3424615) (lf 1204359) (lf 1204359)) (lf 102816082649251) (lf 12544200348022960848916) (lf 61030076833839)) (node (node (lf 82814444134824463330082835) (lf 12483739706) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3959840787) (lf 9224371956933029675162) (lf 8523800663)) (node (lf 120409073885339) (lf 106115691405487) (lf 106390194929471083827036192) (lf 3162371)) (node (lf 2885984291) (lf 1053962173398220994) (lf 1908841) (lf 3391797))) (node (node (node (lf 11074183301) (lf 3359091) (lf 11074183301) (lf 11074183301)) (lf 97318390243469) (lf 65426780905495) (lf 9372022478413690945710)) (node (node (lf 3557007381) (lf 16644522042) (lf 3557007381) (lf 3557007381)) (lf 1387141674136010772) (lf 105180088500219139439820828) (lf 2056315)) (node (lf 121506840682645) (lf 9371806279240076607646) (lf 7181492323) (lf 3244303)) (node (lf 6778363941) (lf 15906480325) (lf 136355080093924) (lf 3227975))) (node (node (node (lf 95117487743109) (lf 3441023) (lf 95117487743109) (lf 95117487743109)) (lf 7449468967) (lf 1777753) (lf 132507192107185)) (node (node (lf 954862087519248530) (lf 2031811) (lf 954862087519248530) (lf 954862087519248530)) (lf 16644571316) (lf 53332690001951) (lf 7315628093)) (node (lf 6375596059) (lf 5167947781) (lf 13134568226422339960868) (lf 3195163)) (node (lf 8412526040113556504708) (lf 7583965261) (lf 62129722712165) (lf 3342673))) (node (node (node (lf 3288604689) (lf 12215091228) (lf 3288604689) (lf 3288604689)) (lf 7583703085) (lf 136354476007638) (lf 811059)) (node (node (lf 1261056276323024916) (lf 131956697071716) (lf 1261056276323024916) (lf 1261056276323024916)) (lf 1126002723126591642) (lf 8265145767599913156766) (lf 115457138711701987074490430)) (node (lf 6509830175) (lf 8486466157489704943750) (lf 65427854647335) (lf 3408169)) (node (lf 162734700544036) (lf 6107603027) (lf 130307900350637) (lf 3318163)))) (node (node (node (node (lf 1597603) (lf 3359083) (lf 1597603) (lf 1597603)) (lf 1053944578930204834) (lf 119311307530389) (lf 132507192090855)) (node (node (lf 14161191059) (lf 1491023) (lf 14161191059) (lf 14161191059)) (lf 12550856883) (lf 6241869909) (lf 16712130775)) (node (lf 1286173) (lf 106115691372703) (lf 123710025179297) (lf 3285391)) (node (lf 12013838499) (lf 6241755205) (lf 7584161895) (lf 3522869))) (node (node (node (lf 188423) (lf 3187075) (lf 188423) (lf 188423)) (lf 8707655931444491223180) (lf 103367511432038939215052822) (lf 70926084202545)) (node (node (lf 5704687637) (lf 1695936) (lf 5704687637) (lf 5704687637)) (lf 99517749035156) (lf 123709890928845) (lf 1007675)) (node (lf 8117288054694580748428) (lf 106115624206496) (lf 15772459235) (lf 3358995)) (node (lf 55528894341157) (lf 15906480269) (lf 7449976939) (lf 3424585))) (node (node (node (lf 112710479093893) (lf 3277185) (lf 112710479093893) (lf 112710479093893)) (lf 16040468655) (lf 6510288983) (lf 8892402629997261095088)) (node (node (lf 2080563219) (lf 123159530176596) (lf 2080563219) (lf 2080563219)) (lf 94905178124558541550665754) (lf 69825364418591) (lf 1711434935858593852)) (node (lf 10805829783) (lf 97926681115943859833552900) (lf 125909316706469) (lf 3391773)) (node (lf 6912598055) (lf 7583965201) (lf 7315742765) (lf 3424597))) (node (node (node (lf 14026940557) (lf 12886310956) (lf 14026940557) (lf 14026940557)) (lf 132503030849709) (lf 6241869851) (lf 2023651)) (node (node (lf 1269787) (lf 16644964464) (lf 1269787) (lf 1269787)) (lf 4094124077) (lf 1843297) (lf 140203773386943)) (node (lf 6509830161) (lf 1477237857751449668) (lf 108203214782563847118569510) (lf 3522857)) (node (lf 32438747504683) (lf 102157552558725185994768402) (lf 130307497500845) (lf 3473761)))) (node (node (node (node (lf 4630683653) (lf 3285391) (lf 4630683653) (lf 4630683653)) (lf 90673421238059478307651620) (lf 119311307415701) (lf 132507192058031)) (node (node (lf 14161240211) (lf 15033876576) (lf 14161240211) (lf 14161240211)) (lf 12550824083) (lf 53332555767837) (lf 17114783927)) (node (lf 85837127663781805736230924) (lf 105015911309487) (lf 1013431976714764448) (lf 3449251)) (node (lf 12013887651) (lf 6241755149) (lf 7584161893) (lf 3277119))) (node (node (node (lf 1237127) (lf 3416479) (lf 1237127) (lf 1237127)) (lf 1433647) (lf 122610110881991) (lf 62129722499121)) (node (node (lf 99516339626131) (lf 15302393956) (lf 99516339626131) (lf 99516339626131)) (lf 105015642841255) (lf 1008927827197329612) (lf 17114816731)) (node (lf 990879889489035404) (lf 811075) (lf 15772442787) (lf 3326231)) (node (lf 125906229436579) (lf 778319) (lf 16040960235) (lf 3195211))) (node (node (node (lf 9961593105864873607174) (lf 1572999) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226791) (lf 729173) (lf 1007735)) (node (node (lf 100615985488019) (lf 16644735060) (lf 100615985488019) (lf 100615985488019)) (lf 105015911211163) (lf 140202833862875) (lf 70927023726687)) (node (lf 12819095707) (lf 125908377182341) (lf 130307497435301) (lf 3244321)) (node (lf 127005875298467) (lf 123709085556881) (lf 7584194605) (lf 3359063))) (node (node (node (lf 14027202705) (lf 12080144436) (lf 14027202705) (lf 14027202705)) (lf 132503030833297) (lf 14832853203) (lf 2056403)) (node (lf 32437673615379) (lf 4094074909) (lf 53332690051105) (lf 1148555359906676926)) (node (lf 123708011454623) (lf 745549) (lf 131407143526567) (lf 3326251)) (node (lf 10994520702001000833058) (lf 14698602707) (lf 1080994217999302828) (lf 3375461))))) (node (node (node (node (node (lf 1204357) (lf 3539301) (lf 1204357) (lf 1204357)) (lf 102815948431523) (lf 12544200349672429731908) (lf 62129856897071)) (node (node (lf 5570207763) (lf 131953475846196) (lf 5570207763) (lf 5570207763)) (lf 3557187619) (lf 14967070875) (lf 1126035161941164210)) (node (lf 120407194837147) (lf 1432179320012783646) (lf 70925010214945) (lf 70927023743073)) (node (lf 1008911880453079184) (lf 1794243) (lf 9076843046387410583718) (lf 3309873))) (node (node (node (lf 10000375941) (lf 3457393) (lf 10000375941) (lf 10000375941)) (lf 95119232770189) (lf 990909030104334484) (lf 8855513644349823500462)) (node (node (lf 5704425491) (lf 17047142526) (lf 5704425491) (lf 5704425491)) (lf 1387141674136125460) (lf 51132995575837) (lf 16712130777)) (node (lf 121506572230805) (lf 140200551833775) (lf 6913040483) (lf 3383707)) (node (lf 6778298403) (lf 15906513101) (lf 136905372803303) (lf 3178821))) (node (node (node (lf 1155085) (lf 3359103) (lf 1155085) (lf 1155085)) (lf 4228243499) (lf 9076770979996205891734) (lf 111225898279995991730552880)) (node (node (lf 117110136348821) (lf 14227767363) (lf 117110136348821) (lf 117110136348821)) (lf 16711688373) (lf 53332690034775) (lf 8255152189)) (node (lf 6375612447) (lf 1613893) (lf 13134568226422340206628) (lf 3490073)) (node (lf 810742502000967812) (lf 1958095) (lf 16846250155) (lf 3457357))) (node (node (node (lf 1187857) (lf 2031623) (lf 1187857) (lf 1187857)) (lf 3288719405) (lf 136904298930389) (lf 1007699)) (node (node (lf 2214780949) (lf 16644833376) (lf 2214780949) (lf 2214780949)) (lf 1126004372998078634) (lf 140202699612375) (lf 115457138711704186634747966)) (node (lf 8191210140627843104918) (lf 98531217821735768159698950) (lf 1062977070777794724) (lf 3309863)) (node (lf 3288653861) (lf 1080978823360118928) (lf 110016382146554406048989228) (lf 3539287)))) (node (node (node (node (lf 1335431) (lf 3457383) (lf 1335431) (lf 1335431)) (lf 129205167055019) (lf 12544200349672429617172) (lf 69826438291503)) (node (node (lf 10134659219) (lf 1573046) (lf 10134659219) (lf 10134659219)) (lf 12550840499) (lf 1810525) (lf 7986798679)) (node (lf 120409073868947) (lf 106115691405471) (lf 106390194929469984315408416) (lf 3195139)) (node (lf 87650737709102135901454371) (lf 1679437) (lf 62129454243941) (lf 3424565))) (node (node (node (lf 13221666949) (lf 3424627) (lf 13221666949) (lf 13221666949)) (lf 130303739076749) (lf 103367511432038939215151174) (lf 1974385)) (node (node (lf 5704491029) (lf 1572931) (lf 5704491029) (lf 5704491029)) (lf 12148170901) (lf 123709890978005) (lf 1040507)) (node (lf 121506840682637) (lf 12953575601) (lf 6913024035) (lf 3260687)) (node (lf 3557072901) (lf 13758931085) (lf 136355549880550) (lf 3342663))) (node (node (node (lf 95118293082253) (lf 3473791) (lf 95118293082253) (lf 95118293082253)) (lf 7449600047) (lf 5973401685) (lf 132507191877809)) (node (node (lf 954862087049461892) (lf 14227767375) (lf 954862087049461892) (lf 954862087049461892)) (lf 1531963) (lf 69825498701855) (lf 1711438235333132380)) (node (lf 4228112407) (lf 6778691653) (lf 128108474425541) (lf 3244315)) (node (lf 1026919682631049348) (lf 62128917192781) (lf 7584194667) (lf 3277139))) (node (node (node (lf 5436088337) (lf 12886179868) (lf 5436088337) (lf 5436088337)) (lf 7583703057) (lf 136354476007636) (lf 679987)) (node (node (lf 153937533648916) (lf 16644866148) (lf 153937533648916) (lf 153937533648916)) (lf 9224227823600260169882) (lf 9371954918371161129118) (lf 115457101795695841518534718)) (node (lf 2214830097) (lf 5436399685) (lf 108203214782563847118798918) (lf 3424553)) (node (lf 162734700625958) (lf 5704933395) (lf 132507057823949) (lf 3375457)))) (node (node (node (node (lf 873787397950718084) (lf 3309933) (lf 873787397950718084) (lf 873787397950718084)) (lf 1053944579064422562) (lf 121510330785989) (lf 140203907735787)) (node (node (lf 10403111059) (lf 1695926) (lf 10403111059) (lf 10403111059)) (lf 12282388643) (lf 51133398294557) (lf 16712130743)) (node (lf 51129505521685) (lf 140200686117047) (lf 123709622460577) (lf 3293443)) (node (lf 15235063971) (lf 7315497029) (lf 7584161895) (lf 3359035))) (node (node (node (lf 319495) (lf 3219847) (lf 319495) (lf 319495)) (lf 1062946280693907596) (lf 122610110882003) (lf 62129856716849)) (node (node (lf 29139004465157) (lf 14228652116) (lf 29139004465157) (lf 29139004465157)) (lf 12282388647) (lf 123709890928797) (lf 8523833435)) (node (lf 990879889489084564) (lf 565315) (lf 15369789603) (lf 3522835)) (node (lf 55528894275589) (lf 8707854109071898083468) (lf 7315742763) (lf 3457353))) (node (node (node (lf 112711552966797) (lf 1490951) (lf 112711552966797) (lf 112711552966797)) (lf 11745452199) (lf 729175) (lf 1085498367919390896)) (node (node (lf 5838659603) (lf 125358553464916) (lf 5838659603) (lf 5838659603)) (lf 94905178124558541550600218) (lf 105784551419033653416149022) (lf 1711438234393477180)) (node (lf 12819112095) (lf 125908377247941) (lf 130307766132933) (lf 3490077)) (node (lf 10847144907794593103878) (lf 62128917192721) (lf 7584194661) (lf 3473749))) (node (node (node (lf 11879456905) (lf 16644407340) (lf 11879456905) (lf 11879456905)) (lf 132504104607919) (lf 8255168603) (lf 2023635)) (node (node (lf 32437673631771) (lf 139654083887216) (lf 32437673631771) (lf 32437673631771)) (lf 4094124061) (lf 53332690051161) (lf 1148555360443678942)) (node (lf 10625756950164884652048) (lf 1477237858288320580) (lf 135805726957799) (lf 3195179)) (node (lf 32438613270563) (lf 14430150867) (lf 1080994218402152620) (lf 3490145)))) (node (node (node (node (lf 4630814725) (lf 3309935) (lf 4630814725) (lf 4630814725)) (lf 90673421238059478307602444) (lf 121510330671253) (lf 140203907735727)) (node (node (lf 7748434236364146507923) (lf 15302312036) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 6863008549520194945170) (lf 6510321741) (lf 16577781975)) (node (lf 88521223397525) (lf 105015911309471) (lf 1013431976714698912) (lf 3482023)) (node (lf 8338730055520019054755) (lf 7315496973) (lf 860261) (lf 3309887))) (node (node (node (lf 1368199) (lf 3441021) (lf 1368199) (lf 1368199)) (lf 3288719399) (lf 119311441649815) (lf 70926083956785)) (node (node (lf 117108525670547) (lf 15436611686) (lf 117108525670547) (lf 117108525670547)) (lf 9076653868811560468630) (lf 1008927827197329564) (lf 17114816699)) (node (lf 1302559) (lf 1614019) (lf 8634112179769926238370) (lf 3375385)) (node (lf 99517413499013) (lf 909391) (lf 16846266603) (lf 3244363))) (node (node (node (lf 1302673) (lf 1597575) (lf 1302673) (lf 1302673)) (lf 16040452263) (lf 794713) (lf 974947)) (node (node (lf 118209782145171) (lf 139652204838996) (lf 118209782145171) (lf 118209782145171)) (lf 138001528610987) (lf 123710025195679) (lf 69827243663455)) (node (lf 14966579355) (lf 954875284410613892) (lf 1062977070778040516) (lf 3326241)) (node (lf 127005875364007) (lf 132505178579089) (lf 62129722466349) (lf 3408215))) (node (node (node (lf 7674638256168252833928) (lf 116560312827956) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607889) (lf 16846135515) (lf 2056371)) (node (lf 10404368998033204142098) (lf 4094009373) (lf 70925010313305) (lf 1148553160883421374)) (node (lf 106113677893777) (lf 12175328519692063703106) (lf 131407143297191) (lf 3391789)) (node (lf 10994736874783114616866) (lf 14430134419) (lf 1957999) (lf 3391845))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a1633c82e689ab1354268896c95071afc188827713a6041417282e90cf20a6c53386f89503186c3294a6b80ba1ca441a875a865b018402f832c88930bf405c8a6a8887110c33b844893cb1abc369481d93ca0172397c81d0e5d275636781a10b9608ea175c61b13aa297a172c2eb0cfe0b9253fc6af0dd129f61888334901321244044a7b93520194139833494f3172c2b34a7787d610223c7c6af0f1d29d618085ff0dcd29ce23e847b0881277e18a831300c923fe51e871d05490ca630d86990b4614cc2c18a5f007e0d041e189df07b623fa193c3270652019237fc0a1054d1bf637f86730df929c63698667080d29be1f5843289870f4432444bf89860e0c25f4a6d8cc6198452a4a6b8f1e0a9a4e4c53314bd1e3e3c789c90da529a629985350c59299e2e2821294cb0a1417982aa94c70fc4263842e94c31abc38286e88e1b20d438680028f5320c43d44a5f8d32186c2c04a5d8d3214ec3434a5b8b2a0d9452cc371085e25ee3ee87b08fc325ec3f04a5792261daa52ac2a714a724fc2044a51884e10a41fb846c949f1ad4526c4a30da5292e0568a448f8b1f141bf4a49854e251c0744a47851e0ad24a2c1b10b3a07c23c6c45b016a126c07989450f1929160798947054d290e33b842094830f4c1bc4a3f85e6265a51ec6690cda1b5451dc8030a8d28e6296852f121128de24d8408923f199c204483d85e6247a3e9c7d306ee20f43d9478d8f1a1f4c51ac2a9146719bc2044983898a112a3b8c9830ee128c636a89bf937e1022283c7410f6603cc2838378945f07440f74a2d8da228ae4af864894530d942b94a2784f209cc0324a1582e2143a4c8c6cf100726444014a0388be28524c3c45f14051d1e4c38746944b16a42b047498bae1b423a1c8330e851c9639287488e571cac02e4a2392061eca510c94701e5287e33e85230746108250ec15f0225286e02b82388e3f1c7c3b8476f90661dba50cc5a30ac1285e0578a02942b0f442874a1386c6161a3dfc7bf06fd2846079877110521d12507c9450fa528362a68a0b8ffe1db2504c34f0b3615324fcc09713f1281e2a4866b0815281622d834f081d280e0b880f294030d1c20749ff88ba03ca4fec0b508151fa61ab85648f831fa438ac37f0e2a1f024fdc057047527e60ad811293ef1fe43a3471d8f1e1e4438e871f107e200c36a86650a8d27d61788285126527ce2d083d106f127c60d8854c93df151c33286d093db13944e949eb816a0ab23eec8490fb9073e14a830b05d107260e48009039d27a617d82a493cf0244240811093cb1cbc40e879c93c70d5c21049e187f2109a47fc61b0d3223fc2c086f709c20da24efc61b0d3219644e9831b09ca1bfa4eec6150a7216024edc4db07fa11024ecc1a1054925064a08796908f211c424878a93af17a429a855e93ab19ec37c49d384fe09dc03249d18a4e151a4e7c8370e1d273635786d093970a1417982ab12421b424e4c833107d271e2de862904c2096c17346ed816a1174153866f08151bae376865d0dd5271635c82d29387243c15249c1911206c447749bf907e1f5641987d4937b19a436949bb8eae0194082831f05d11d5e101875693730fb424a840c936f181432049b58f7a0dfa3abc31d05cd1c86390875693672234178887293630c8c1928064935f138434d86fa8e4f1c9c3cb82d4935b081c176430f861a0c3a4d5c4cb0dd1268617482ed02ae26824d4c319063601924d3c7090936143a4d2c93f0815268e34886aa93430964032499f8a66157a4cec1b905691d5641e875493371afc17749998d5e178c36849978d6a1b4a1b6c6930d2a0db24cac6750ac1264e33982e89303087c4c086d0932320a4420498f862e1a7437c498d8552262e4878548861f0c3c0324989900620a43eb49878ff2210a4c2c25302ae01924c1c71f0f211d663928758930321043c1c8290f0525fe41187ff907a1ffa4bec3f9084525ee38e87f292f30fac20549778d3611123a6c739106e1d323bfc83d0efd25d63c788330f01258e4b187d28eef20dc3bb4801906620024b9c6930b4a1aaa3f7c6e512ae1fba4b8c5370ac525be0af811092db01741bf872b106e1ef24b5c3f7068e1092209c6810826158a4b4c4b70845259e2d486aa8fef1fe43fb49658a1620ee41d8963907a1fc24b0c3f7088d257e48d882292bb190c372895b92ae2082406c833101925663fe89579092211a404c8090ae125560ad809701c5254e26286e492a3213441987e0929f0fe4343494d8be209f411d80750cb51e56392879492970fdc220494981de251e3c68945907a1d024a1c5cb0da120b633886d3105a25064248838927f1f643c9493d905a19c249dc0c7056924e6027823a8e671ebc38dc05d0e361cca49bc04f00c924d6251850a926706ac152493185f606d4152492f82fa0614032492b8b5224aa496c347081524ae2f88560925306c41524927850a249636a8923854e2486483883e8fb31c843ec491f850a0a9a48ec23b046e064c10b491b907a20ea48cc3e10a3d245e2008686922b1ff4489c84910111c4e001805d0e1e20dc395471180061c4c38849118a8e243e3c8890d9052200a485c83d0fa52426001837f0e2220c43df49078e3a1e3a482c6b50da1240e41e878c92030b7411b48ff8d761af41c648fd830205ec03248fb83060cd21c4c389002d) (q (ReplayFast.packedGroup 6 0x1b345008564968f0ff43434b4589c2147a5a1c5370ac92d060f8818b03dd2cfe0eb81ee967b09ac0f84b3b82de03ca593c285158d069e0d3854682e705cc28744d786860d1434341478fd6135a076c6b9028e0544076473987d60fbc39c80da82a31ae40a88b26828f05140a386e894d729ac0bb4b39877e0ef43724b3786760cf449e4b358d72133c5934b338d720c0c30486e6909f213c39a856e9663133c1dd4b2f93a60cd2596c4c51657181434586e49653024406746378a1a18dc37545cd8b9a14a42a3449187da12442044b27860a1ba24aec5970c0a25724adc95b0c852c962a48807100a1e543ec82a90cde27f2591c2c5113d2c8616288a2963f0b144504b1d81a60afa58dc2c511512c6643a82c510e52b2e45a8aca940f11745034b1793d6251c4ff4b158e3e07c2589c6910d2e229a588c3db0cb52c3e3b881f095eb2bd42234b0d812204e2585c56712162802508ca1112892c0e5818878960b149c2c98546893b02bc24e8b05138d2c261bb8549160f1ffc3d94b058e82242c5024b03858a21ea580c90d0a8d2bfe0d6854695fb028457dc0d301dd2be644b80150016004c3d1443188622bde3ee873e92ff25fc3214af581c20f142204af384da21d2578c5330b4a1582577c5810b0e097c3144aed868e1522575c6e512a325442174ae987a60f2c56c49ab8d1a26aa573c68b0c0a1b9a571c59315c52b963da882495c7149c2b94ae183a207b2503c59f069e281a56fc5f10b52194a56ec1970d0d2b6e3c8871f15a52ade0058ab695b31324267896c8a5f05d4079418f83ee14bc0c74ad784da2b560d58ad38b4207c2568c465139d2b3e1f78408959b288c1bd4acb802a004c00583c295931dd43dd4ac7816a0a9a562c67b0ded2b0e398874495830f3c4b64abf80062af63bd81fe9577117c4f94ab98d221bea55bc0150026005a55ac351081d2ace32487338ede20921ddc3bb0e660d9a558c5cb0a8d2abe2d28533155b158c2b08aab875a0112547c6931507169c3554a69835a07c252dc04f046128e633e84229397188429c85c8936b081c40c801493370a74547801293271b0c24648cd8886111434f836a916314d43434893852a0c844cd4861853a0a6c1c3485f821a1b0c0e74849850e0a24388483790660ecc11b8835875e109a419c3b1075a109a3e7c6c30f9e0ba2418c105063e0b92417c295064220a635f82e6904f09cc13c880e902b19e44c9480f861e019408282e48fcb120436187e50ff70a6c17647f98cfa10923f6c685084d1f9636183870f9e0a7417645858b0a19d42c447cf821e0e1a3e4c33f084d1f1e11b82310bd617c400a800b03951f0e45a820b001622d4103820b00260f0a3dcc6b51395005e43480168f4721643dc43c390ba1e8a1c6c86107190d06020834086bf0f0c1af436987860da21b5c3c306d50d9e1dd833906cd0e3642f838c802b00541c6400b80160e32009c0130719005e46680168f73224c00b47a39162005a1c3c387002d0d061a0801686870d0c00b43818702005a19fc33f002d0d161a280168e331e8c38c47a18f461e823c4c7a30f111df63d1877c8ed31e8c3b4475f8f461d7a3a9c7a30ea51cf63d1873c86ff1fb41bf405d8fda0172001c7ed00051d9641887648f5b20c43d647a5906e26d2387c8370e1d1c8e41a87228e9720d43a5408d8f4a0232010c7a500411dd63d287748ce320cc33847b590661ed2396c7f90e591ede3fc87e48ec31fe43dc43a190520e8239bc829104d1cd6414880e8e6320a43db45bb909216ea0c7c849031d1ca642487288ce320bc33845bb902a16ea298c7fb0a610fd63e783f487431f1c1d0472d8f920e821bfc7c306fd063e3b0818e811b1cdc04647298e6a023202ec73100b91c8e394805c8e2f1cb402e40218e460082001c71700051c6638c80028a0f117c28347578eae2a0a50fc68f14b526ee14a89ba8c230efc3084a17867a28e24e3c459142d0f1e1e389c6933b12d450f475784f629f2313c2950ead184e148899c83af00dc0eb43f586760fd2298c33d0a6113661df861289af0ef426b43e7877a13621aac33706a90d9e01c836687b30ee41ec40db806a036a1b6c3c714d10d7e1a0836c808b0cfc1af403b807601121e0c3c107cd0f961e083e487c70f041f140e5807a0392071c03d01c5079601f81e483c700fc0f144ef878e189a0f0c03f03c10f161e284ee88070d0c2014361867e0d82312c3c70c4918a61e386288c570f1c315453f868a14fa279c3c509e513b61e284ec89e30f14278436986820da2316c3c70c590dae1a0836a808700ec0214a6784b6299a4f3c12713cd255601e89549553247c36949cf89c21472397c72f00b91ce600189cf0e7111262548448954f0a2414381af0e212a96373864304d21b94321815304de207640e83068e1f1c3c0014aa38b9608ca550c20904652a7e16a878b0f2f21243cb498580f2261254ec537033d2a6e3368546953319b4154493d909224f254bc27d04ea019254ac20705cd206636082e68f7b08240cf461186fe18443de883710312a4e23f847b0df528ce51982a687670ec41d9823690d700f401f886b0d3a0afa4dfc9bf0da52a4614a8a8f8d82082c1734a8d8c2e1be2545c3a50762195a03bc07700652a262f88566950b1b042de85c1150a1be2543c27f07c2195a541ca8314f9) (ReplayFast.packedGroup 6 0x246c5384c4b897612cc0054c49884a108c1d58360907705c4251850f10761b5a554c3fb011e109a0adc45b050a2aa204bc09702b52aa605a849b1551256e35785d712b51d1e14b874695532aa41554c4788461084060833e988b09641094c438632310630f86f8987f175c2c7c5270b1e151a3a3c299078503ae3a380ea987b149c2c78570881b0cec19b840c82b7056c0724c3b816203ca61cc4dd0d7a1bea554c793120e1f6441f8aa8986f12a453b48e9852e0d02472c8e90e06239261ac0070022072a526c6af14992bae481891b054a19a436a480d86ca1a3422984cb101a19943358aea953f0a1435a8a9f13d130ce22f80f29863096412e819e968f1af434d8b46853f005414f4c2f835621ca14fc01300160e3414f84d693db17a430b8a8713520cd44f686fc985b247c3674c2b83620a2405282a898531ac42e886d08817102c3358544984f0f44284452b8a5214aa612c69918492ff624c8bfc984b188c18c86f89317108c21080a1068e262c1564c238eca1c5a610c243047e15c2054c0a9054d30760bf8c1c983f185429c8582983b05e403249c98b462722456c7eb1159306e24786d498330fdc231842296371ac42ea86d092b7163c4ad443182da133421880f08fd72c6c44643e78fd60f9a3a2c7370e89305e0b180e2982b12dc4b481830842148c0628c1387460d825fbc2a717ee1b4a608c27b0be2157c2b0865b03860e8c0224b078e122c1a607c347084130360d0856298170f9432d4c0989c21104221867d07fe038c0b086fa8a17116c24d850a94bf1c9442845898c360bac52f85890a76301e12e81e0980b0fdc2318695140a25845e78163084611ec1e2495b95ce18144ad4c0392361db25fdc6b314c62fec3694c018cee10925ffc49317fb1acc369495f8da61b441cd84930f7d0346367895f01a125ee4bd843497f7246c3ef4bd997b21422263c4cd098e25b239ac7350fad2fe61368a2a97ef0284247842297eb02c44244bf38e561c5c3878849014a0a9a4a2c5d7036225143b689030ffe2a6e54d82a497e3175c0d889d0945728ac36b4bef8a8a2fb633286ce94a702d45298845107e1e543ea8a3294a702d44de86d3158e199c5294beb8e0627325f4c59d036207aa268c3f109a21a34302836515d52f9e2cb86070c8d2f962e786b10da12f8e304860312d92a9e1568aa7054d25964b286d297c320ec3694bdf87a21654068493582e224d2149c29306f52b961ea8bdd15ca191a5eec59506ca0de25edc6cf107614225ecc7e1085d2f5e1b0842097ab028421144d98b6a13624b8c5a912e12f4e14b86a103ba0afa5e8c3d10a192f3e223844102c6023c07142a38ede1d0c07982a303e12f365788bbd977a157a5e5c3f708412f262658ad907760d2c1b84bc78cd615ba560c3d715812c5e05a8b16978b16a42af83a31787196c32882550c592f060568986977f06c45824bbd806201125ddc3650add26de1e885a10c8d20362b78811101a1edc426842f0cce2e1a068c707136d0336066800701a12ee623186aa976f0fac204842f12161f7a5dac26d15a526962cf834f08ba02d44d24bb382b213ca5d8c93d0f152ebe1fb86868feb1cc43fa4bad8376070c1c44bab8d0a108a5d4c6b5111919c6338883e927f24fc1534ba791520b0c5a64a058d2a118c4a54989869e167c50289890a992e8e12b8ba2952b0a6c54a4ba5853a04241744ba38332084a592c6ab0b4e0daa376c90312161bb24d2c1b1164a19b433589a505512c960d88b24974310845cfc423005e0d825cec3db0a452e6e25784dd0a392e663fc83ab14712d762e98b5c972f0fc41f9890889a710cc21a83f30e22134a5cac29705320cfa269c7bf09a61c5a389c0d901ae1c4a5b7c68108492c1e1e8845d0bae2dbc1a786650a8a2c1c1bd4b93939a2e464af8642971f1d0c3f94b8d8b320d94347837706f20d1c1e4855f0ca214942ff856e971709ec19a4b899116178c48688410da12dd64e4861b16e92e1e34684cb0dc92e16368895f0c812e0e2eb81b10da22e0649082a496ff11642078491069225b25bec2f3164e2d964908a3e95ff157c2b08031008a0e141ed8b649117178c57f48858d1a1a3c44589c911092dee34985870b022de612f81e096ef1a5423286aa941f283c07741c183822a225bac43d0df92dce16a808916e30b4c16a85b701fe1d4c3e24aab8b4a2aaa5b3c5dd04da28b2555c6930a66161c2c0862303c200240c88af11556158a3f7c7ef0a1125e643680c30f4521f622889788fa7116c24d8b670d9d0ce622e833906760cdc43e87d313f90a4e39887d685230a4c148801694ef114453b40f781ee05ac08c4b6f88b6175c2ce834f16dd2cc61e885a10d9e20fc42088430f6a1cdc3fb89f30c921904284826904de18145984b6f89360f44367837b0f6a20fa5b6c1e70ae12dae22d8a3696d31004149868696cf20fc3ea840e96cb196c32882770c592d8e13c893896c30fbc2054b5f86c60de25aec52915fd2d6e11f881696b3093412181ea96af050c0774b558c2e1aec37b414b85b2052c169452b8f7e14ac3884b538a6a15925a8c6a10a7607742c147878e560174387878704e22d025a7c0db01e12d36179887a902f01743e0c78704e1179e2f3837f102d12b63e084ac8293052416a4b4b894a2d262ed86ce834f14ac0d34a018b96))) (q (q (ReplayFast.packedGroup 6 0x4b42478859112e017c13f833506022c9438288a716261d5c35d861717522a2c37b86d509da172c1fb84630cae194c03a85a702660dac4fc8446964b073419a8301191e0b7c25b889d091e216444b85c11072255c5458757114e1abc4d5889b0d2a118c5928c04951721143ca88390f2e22345d4828513ea0b4c152887303e606842f582328b83216444b8a3f13ca324c44642df90b2225c17982fb111a21cc13d8b8b0bd6082c63f830e839b216444b8c1d02f2274c0c1889d039a048c097817f091e0b7c107888d050a28fc17988450f2a18641c282a5151617040984a8b834208c4617420f861e083c17242df90b2225c60e817913a6060c44e81cd02d2123c647889908b602d416f85cb083e1d0405a89fe883f242c48d8c2c85bf323c44c8183113a116c42c8897183a05e44e981cd024604bc0bf848f05be04c4130825b046e0b944d98a5285bf216444b8c1d02f2274c6478899114a0b7c45380b5074a195c12d83b319410b7e18c861f0d222a4c32b83a515f1073638288a5114e1a4418c861f18862a4c35d8a8b15f104c61f28656825b04b409881cd112e21643ab8c8310f226cc64b888c839b320c43c8131114e028465088a507160e146418879039a04c443980a1091e0b7c25e80c5017e107c3d18193042225c44468c95113d0b7e0e68c8310f204c443982fb096e226464b888d04220b7c6484ca1891e327444e8c9f896212e457c4c9d90e60bec38289e5193721143ca8c2f055932664858a34839b320c0e64c9790f230bc43980a1091e325410b889f0b96325c45285a91932159c2af802d032e071a64cc02f0756011264bc41f191e14d42af8a798b5222920e6c879026221cc09380a1091e073453c8899018a02fc20f8c8f0f4614f43fd888d192a227c2f48564992b0bec2f181b5042d1fee36087fa94f304c4439812d0142123c42c889705f6229461782ad0f26241c3ec883f14ee226c34a8a79113e178c10b86d5111a1abc649c757114d29e62d486ab089a10242078667068e29e436a4c91934a227c29a85a90fcb17a42b041cd8142049c098802d039a22943f282de991f12ec2598af88fcb065c008802d0392033c2d4841f0abd0b7e01681c6839b068443c8873091e21642e583b105f6085c44687e515f21b042f482ed032a073210bc6b5192904c609880a1091e09ec64782df111a085c2e58ba9192208c40d08c9310f20bcc64aca6512421b52649c0bd03721e8a648c5cb025a07cc642848f050a0bcc36a883917161e5c18082d2842f0b7c647827b025a04c411b823b03261e8c05e88a51716096410b81cb0b8a2b7a16fcc8f04f604b40988859112e1d5c64882370476081c3d180bd012a0a7445282030416081c5c582df03962b7c316836d0d261a1a648c8a70142172c1d885f10bd6227c57c86af096612c444c889d0e0a0d3c3e94c8f84f604c406180c5005a21e444c823b0be232364d2889e99171b0c08682e89913310c37e869b09d920662e08818990f22341798c8590f2320e16388a499031cbc39d80da9713149c4398593171131fe027823698fb135c1c483870d8931660d781a50e212dd634c85850b0219ec29d898f184a0782505c6910c362abc5ba85330012301c2c14a0994162822625c42318963122534c59f14d12fc61fb894b179e058c624800701c52f8e086813a979b082c2f586150b91264e0868992978b2c4c3554b7f8d262f32572c26f15c925162ce8944960f17bc5e247398b362c1a19dc33b0e712ba61af8b24821f003408745fd807e01042c245f78bee0e142fe4aa596722a92206c40d16fd18de383863695cb16845724ac388be2b0a560c33718b10ef61de8ae8877f0efc5f143b987722b02263c3bd098d1c4e01a871292bb1a2c4ae44d5877a13525c9c70317252b661de8ad8978f1a3c5e346b78b2e2fc22c4c6990b11134635b84d096eb168c5ba4b9786762e5a39cc0350e712bd63518af4936b0a6c4da495b8e06256a527c2f7149d2f9e1348be685d71a641754b2580822c923e7c8610f9d063e145818e954317b4550410f8d86043a56fc27b15bd28662998a18877700e41dd4c618d4631824e5c6bb13952ade4698ab686bf01041af436b80820daa550c1bb154131ee0cc81e28ee31dc41524c798cea2ab2561c3d302ea0de456180f098ef082c1764c7587ca1942639c7090dad31c61e8859506e131be40186d4982719dc2108c130a4506de1a981b70a9131b646e83f711c13116026800700620094110822905d201fc1db81230221020e22f8c3301e200740418718821f043c14e8011000e0e2c3e78c4505d92f1e3ee8913178e10ca635c0bf10e131a614c80168b7716ec3fe4bc98b360f4422f87070d5e175c3678bdb107e210442184cf0f6a1cdc3fb86410a1e180c3048175179124b6292866b125a158a633cc63117d2f36299858115de0e142de8bcc86d301041b44c65868e172c3e944078fee2f42149c293080d303e33b8c0e98c716543028707101931861ff80df0895317e1b6855e98bb042409d47e18fc210d2514c5910a4e28a262dc3d306f531661a583531211315e35787050dc931563298659074e01ec1f244fb8ffa20043ee883f086a1b5427d86d0922b24542b74c538d7e0c8437c4c518e1222ea627c5150a2601fa41dc45f07a21c2441d4c4d85f606d41554a719216) (ReplayFast.packedGroup 6 0x3054032867d0906098402541b3850a0b5422e8b1714aa103c077814107da0e5c5b941938c5e045444a88910da217041cd85b708ea12b44d285e6821f18bc44a88910e0a26ac36885c111360e6c2db849b0926179c44c854108c60fdc5eb40558f161e5c09c80f505aa0c045c5404b8b922be2014c08310b2225c439802904fe012c09b80f500aa229c3ab8335111a0c0445282f5058e21e40d58a9e81fb22845c4889e80ab1b640148083009604f403a813700be015448c8523090e13cc23288a480ab1abc36c80290106012c09e8051026e09fc439889510ae224444e8705114a0cd4180832d05ba0b8416d82c7021a21e457c82fb185e16cc02a88511096043c3ca891b016224cc424895e80ab0bec38286af1356064c44d884518321e544f588988097320c43c8055114e1abc43982fb014200a413f8083112a215c448833506020cb40258139021a0b7417082db01fa0f7c1f08af9113a16cc382810f1936064e35787051356226c4cc86d113ca227c2e5849b0a6a172444c85ff07ee1b9c3448686821f0bec428884b0f2a246c15682a712be06cc42440fd84fe01fc0118042809721e402a802904fe0cd419688a710e60bec05080610106012c092807501fa227c08781930b96326c4e641938cae196c2d485a30c5a1c9c09fc2110ff5043e13f8335065a229c02f8705113a229448c852308ce1194067810f09e503f617d81b5055a241c41f89990e0a2274452852308ce01664d2889880ab21cc17d80a1005209fc033808310b2225c3ab8335111a2ea41808285107a1e2c3c889070f2e243441f82d305aa07e40fa81f701ea04e4028807500b2227c0da805480b303f457c80590b9629e432d405980b21b5207ec5e90c2e195a02cc6bd00b21bd453c865880b3123428f83f9113a126c44c405590e6225442b88910a82178c64a847500aa17ec2de86590b1a15341ca896d01fa2b0202ac6570cb6186c2c689d1114100a66428193111a21cc17a889710b201544d488a70d720cbc18080290142020c142883d0f161e5c16a80f50272009c02c8385076a0ea432b865b090218b42d388a480ab21cc0148193111a028419a826512f2004400482f5190621e402a8c2f055a227c3c8871f027e033c165846712e607c42cc88a0827f21cc0148193111a0cd44bc808300122ea4641887900aa227c29b8c2f027e04e402c83af076a0b2c2d4855e827f227405082f5055a241c41f87930fb227dc3c58797050a225c42c89d3027e225442b889101ea0494083815f153e0b640fc81f505be229c38289e50926127c4b6845f0a5d0b7e44b885913a604fc44a88910db21bf416f83090c9a193c57c879b071e0edc3d2834706ae26e444c4055866a099405080550f221c7c5344979912e21644e982650052064c05080830e4e0b1c43c8c2f12f226cc156889f0f261e443ec8783121a27b43d180c5140e22624f6c02910e6020c0488139008e178c10f49798b5225e43d181c7012204e402c83af076a159a4bcc02d005e009c2b381390bd217bc0838af88e4f0454393897905951c9e05e82ca832700a4439808310b2225c1878727113e064c19a42778936103a0c9c9d304ee04144078139004e01641c283af076a084c29b81930ac91c9e44b8859014232142f1830f05f606d415687910f060cd41328277043a07cc4074055850a3132014c083026e216444b8029061e0414597402990e6223417a888d010604f401483a9076a01541d78047026e21cc393810302ba1e8c19a8265114a0b1c43c89f5185e1e443c1821f0bc6227c2d485370abd1c9e42c889713a6019419a848184c2195a014c083026e03d409e887310b2225c02c802913a60cd4180830f111a321c45282c710f230bc54f4029810604f40158029026e011c082810702ba321c57c888d10e60cd413288a5058e21e4617828512661e443c1821f0b96178c5a9889e85bf185c37e424f8dd2093c37241cd82ea03c2041c083190904b61e4858d068e0dea041c2df091e226445289ed13f2327c44e808308b604b443982fb14a61c145e2412d93da327c44e81cd1132123c096827b09022e2a041c9ed193e22740e68899114a123c09689f9089a2bfc19a830101061206240888d05e62df43938705114d120642c8897061e013c099890109020ec457c408390e60bec0414aff84f62bfc592c2fb10e51c9e18081cd025a02d442c88970eae26a44468ba9009e0a1441e81330f1603d43934083816a2294247811510b2225c44a8857112221cc6178ca113d6229c3c587930eae1e5c4fb87d9111a2ea453b840f08120a1410b82d311360e5c1f683ef0baa07dc5bb87c516e222740b6808295ff229435380b5091e216444b89d304f60cbc4398c2f194227ac45387930eae2a4c3ec888d15f229dc64a83ab0762226c44f84eb0abe2a3633d86fa93db073444c88a5151a27b44fcc5a9191927b61c2838b097a229444c8859112e269444f89ed0a6a2ddc4fc83690c2a1602546c385071612f444c88a50cea1a4434986a5191a27e62f48afe85bf073424784b70976323c44e82df114a27e454587050d5e27945928839108a099413d89570eea30bc54686950d26226c4508b87171217fc44f85a90bd231d2546c1e903e207442c68599183e2282545c859112e229c58989a90d762a324fcc1cd191e0b7c25b889d0966)) (q (ReplayFast.packedGroup 6 0x6ec45d88c1117a175c2cd8ad307a23144559472782ae003c1178985063a057454b82e1040e209c2ac87c70e4e20bc414829b0a7607741954727801e055c1038827111d15661fb846309ed0f1e3178480863b081c0078009041e04e43fd84bb0029065e2f6872682af08bc3e3829b0f32081c0078009041e0c74021823704621e6c2ac8191032e16ac3e780150976055c1d3806100fe30741e3832b10c30c8444743c78cfa1aa427b4157861e26c419582e10272055c0c3432b8d0e0f1c19547cf8d8216f4343832b8b160fdc1b4422f840e003c004820f0536015c0278015061e26c429e87fb0d8205744dd832b1862098411785c8863b1f1c14d8799040e003c004820f0f9e20bc418830b063a01940278a5b0f3606440cb86ab08c60da42c388299172206645d88c118ce23123e7c00900860a6c3cc8207001e083c1648331061e013c11b879b00fe0e9c1f147c78cee1a9c27b479b846e17cc3e34799837224ea393c5f50029170612985c08deb1bd4475859711d91bd62c9859d11e1193e38288e48bf7081c14d800f186208c42e0c827065513de103800f0012083c14d84f70b8206ec29b8c310bf60d5c00a85ed0ff608e40ae89368bf714dc0dd84210aca12ec2f680148b8313dc103800f0012083c62485c1084212ec09387fb00291706103829b001e00241b083ad07560ebc50d8237032e2614129882702720b840ae86870d2e1a4419544f7840e003c004820f136a0b9425d8057020a10841a383ad06ae286c11b81a104ca2a5c51382de890316842cf88ec865b175c2a642df918222f42cf85d7141a2b4a16dc1910332076c52d880e851f0b1445d425d9206246c4de82a6816f02dc4244211815a261c4a382ac841f04343618861135907de09c804f14f507d605a8408814f029c567415b84de09a456c41318e1e04b63b181d682570c444144083861a0b92025c60512fd00a601483310052060c44e889710b205e44e9817f183a04b409888731906012c38288a7114a1a446218a8b0d7a2be42f981f48097020c01481690306216444b8c1d02f2274c025812d026221cc64381a1111a2ea46418879050a0a94483883f0f2627dc3c58957113a05fc0ad86d11132172c45281f5114e07dc2ff825b170e08dc44d812b183107de44e86570ca61aa461983e501420e8c21441f58c3e1a446218adf0ca61bf433e86bd186a169c354836b09da038c2234131810600a40c18859112e30740bc89d3009604b409888a4836729442ad8357181504c610c81a1111a08f444e889510ae2244163887903920a1417885a90366194c5d485ff0c3e18744f488a711421e2c3c989070e0a1a2c4ab89f7107e043c3688b1b147e2cd462b8b8711321794249896d09ee226c29780a1183104b6014804b111a060c44e889710b205e44e9817f183a020c6418879050a04c443989b3114a30bc0d98ba913d21e4c3c889070ec2243441f812d03ee07d444f41f78bc62efc36888a10e0a309445341f58b52159c32d83a307c904b633d812d0bc6289444f412d8cfa1b4436a8705093613fc45388990c3e195c329812d0d5210820d9c88d050a22740b485cb175227a43c9890713ee20fc36886d50e0a126c4538b131132187c6218c550cfa30cc3548bd48263012c4468c8310f20a1417988a50052060c44b885902f2274c0bf8c1d0366227c0d882a50f22243409885cb177e22842d3861d18a904c611989fb04b604c20d9cadf0be2096c119410f89362df202ac35d0fd9012e42c88970052307402a881501fa229c02588a481fb1afc621404b8052216444b8c1d02f2274c02582c710f230bc02a82e5041a05fc1078873030622740b480830db203f457c86c30f9e2684141868513d2264c3828793098a13c43fb850b1132031460c40fd8052060c44b885902f2274c60e804b00aa0b941068a67021e2284163887910e6227407e889f05f61c143578b88832719641d38652821f169c62a40fd8b5217bc32940558052216444b8c1d02f2274c0258873030622740868055021e229c35788a50e0a0b1c43c82fb0326194c2d485a701f9064e45386af0c32096c30e8af911422e2444f8b070cf61a0c173410f8c3e1afc644405580520484084810d023e216444b8c1d02f2274c0258873030622740bf81690106015457c85ef075a229444f8873058e21e461781c905f6043c01d80330f460834173867b0d5a1afc0cf88a703b61c145c488a0821f1fb43c6889880ab172c36088190bd20a0c33c828f113e310c43c81b5114e0bec3828b811399012e10182e5021a048402a8236805300a45c5804b005209ec0418859112e0c3c02781391202043402ac5f30bd62be2025c083005209ec42c8897111a2ea46418879050a0bcc025813d026e013c07a83350602057416a80650f32098448388a5054a2b7c0d8889e8097229444b8029010622345d48c8310f20a1417980a1107a0154027885904f60cd44d488a70f161e5c18082d305aa015c0138907107e1e4448689570432043c44e8193009606cc44c8045134a227c56f85f10b52098462f41b390b2225c233851d15d20594032825d04c22b7c44f8c1518262efc340858b1141012e1798285014220f43c58797066a0c0416981f30f261f644fb811510b2225c44a88910b961b2411981a10366226405f84670f4614740dd819702ca) (ReplayFast.packedGroup 6 0x5ce1eb81728deb0294058871881a30f442ca849b0d5e1c24068464f8936294a315c365085d18962ed86d68bf7176c25586d68b83177436845bb8c6607c205bc0b70559163e61181d6881731643df432b8332078218ec15b136d0b7e4af80a518b104b6387860902590b6e0b88a4a859b06ac156420f841e234a149c69b181108be351894a841f22d4162889683fb06c44e18bbe8373119c5e2412b88ca0da2025c04b059a07f443d8293009604ac16f85f3040e08bc0ab85cb053607f429d81b90462067c523826503a2028445b88c10b3a0c72095c04b03fa003c004820f040e08bc40c88bc8097003c004820f040e08bc40c8293070a0a6c095882f1062156437a86250656102c1808a950cf60b6c132858f009606e411c82c3033e172c0e888c10b8216ec410891311e623e4477868b1879170632185bb91e6181447c404b840e04ac417800f045e0a4c4188559070a1894205858f05b60994004820f1032012a2c7c7c71181012e45e88bf118a2304025887a85b7003c103822f052604ac418855906560c0454a86ad070a20bc312840b02ae08c41d981910372098c16d858f027a23f410382310372068411b85cb116e21ec47288ba8b1f002400880ce85b7003c00480110c9e23f416d4559952e17cc11b432b845e081c095882f05260e140078009041e2064312840b065606e42ac8230865716ec195455984ca22f445f88c512b62302205c30b08150cae45f832b118104ae149838502ae003c0048207045e0a6c008888f104e04ac11b8231076617cc0dc862508160c3c0bf82da8817081c117800f104e08c40dc819105260ecc0ab80090022098c60e82da8097175c0254293801e00241078207045e00544da853d0ff61b04082840b046e17244138a9704a60a4c2c7862a8527102c103800f0012083c00a87fb020a0a4c2e0440b845e081c0078559037208c4413829b040e003c004820f002a14f42ac81b9033e26d41178231130a30c43fd810508161b0440c8157117a0ae42fd81e5118622dc0dc829b0022291c52e89e708062b4439c88ba8ab308bc103800f0012083c00a85eb08161d1440c85bb0ab11d160078009041e081c11788190dea16740fe88bc8b7706841188827117a06c443d45598816003c004820f136a0c04103822f1032156443d82cd117e0cac2c7c82f111d0cae3e3832a8ab3102c0078009041e172c1178207136a0c040ab8819053604ac0fe830b113e15642c7854d069e23622acc7fd1142255c45386af0e062b9a205c00f0012083c00a85eb136a230418588a2863b11741a781ef0eda242c3ff840a859b07f40078009041e081c1178819059a0c360d888bc85c31e44483890d107e27ba16fc22f040e0b7c11c42cd83fa003c004820f040e08bc40c88bd059a09941708230859b003c004820f040e08bc40c81fd117a0b3446085d702ae22dc29d829b05c2067c0e88a0917d10b860fe88d4859b0a841178207001e0024107831d0f361b0400a85f30f3208e2149c29b040e14ec0ee819f037207f40ab800f0012083c1178819059a081c14d853b03ba067c0dc8879117908f600880e517a507f60ab822f040e003c004820f0022209c11881b903fa08f418589b5019e0ecc09e423d914a0a6c103822f001e0024107881902ae209c11881b90f3608f40fe853b00221a4c47d830f019e04f4099848f05c21204021807f0d0e0f241f4829300b3016444f4293910621fc22e834f052508f60fe800f02ae00240088207045e209c11881b9041e08f416dc0cf027908f61d984bc83fb003c004820f040e209c117823103721e6c40c815705b60a6c09582cf031205a40c18c1d047a0c341318a95136a17fc356838f0c9e221c0fe88e30ab222020fec231034208dc2e5821903fa220c39c887e83fb239446f88d711ca233c43188c70b3a23ac24987450162029438c87110f8a1de42e6852903fa16ea3a2c3d118661d1432048eb919e218c46385691791239605a849b08b61b3c422883f0f2a1f5451a488791da236c4d288868c9f193c47b870911c923560ab81b9106d21e6162883790f620a64d288b685bf055c0078009041e081c1178237104e1e6410381a1103208dc13288b7069e0b7a2e0c207045e08dc0078009041e00544da89cb0b811fa624789908f8f1c0c4624799840e003c41381b9152e20c4164404b8b3a012c5df47278d821afc3144559934a23520abc55902ae230c18588a48ab3003c10381570ab2055c54a800f0012083c103867d05ca26d43938836845f003c004820f00ae08bc4da4727823e230c10382e5020a003c51383348ab3209c46144f791de175c47a432b918a1abc573884b0ffe30fc45e4157801e002410782070536055c23384f70cfa0b9c11788190f320c7434084b70ab21f1c3f4832b0e4d20660dd819704711fa6190831105910cae14d820705ce0bb40ae800f09e60cac4c282530a3601f4032432b840e0a6c11b823103220caa393c4670b561aaa18ec29b040e0b9c176815d045e003c004820f0e4d055e14d8799040e003c004820f02ae26d41728057020a0c74393ca970f350c760078009041e055c4da8a950ab2081c17280970cfa041418e86bf0e4d1f3e0dd85f50fd11c9e45c881917a6223a18eca27106e047c19a4157840e003c117815704ca2614413831d02ba2a5c39382390342)))) (q (q (ReplayFast.packedGroup 6 0x146c01f81b30e06197c32e83c7080e227c0d882de880f00fc0d9868d0e060b14203457b85e62e0a28dc68d007e06cc381880f080f197c32e88b9117a06c42ce82df91aa175c05085470fd230620d9c03f0d161974344877911e6235c45682f30366123c16f88f50b46101c3c889070e3e20fc51f86d50e0a172c4738a19096a12bc0d08ab7183e18540e888970ca5101e33189f5054a21dc0d087c685bf06cc24788d7115a0bcc345877910ce232c01f868d0cc61c0c51f8845107e1e543da883d054a02c405680a5034a21c438784b70f56239c22f836713e506ce10788d7115a0bcc346803f080a1de463688a511c21a2c47988c30542198c34481b311ce11845e5842306ba028416f88f50bfa05a40c181851492032c069800d053224bc4ef81df057d0b7e1078779007e1a342028c6d11ae22b417988e10366239c2308883120e20fc3c8871f0f261d843c58957084602845e5835706ba0d1c34588f30a662294461886711a2197433186890e06168436885dd10ee0b7c2ad851b06c601042bd8375172a101c0b4892f14920c4c58e451b88c225844ed803d01be2adc5ca801703ba1ef2203c5a107920f54318863d0a362d040f784c50dd60c14181858e85bf172c2d085330d1215840d0877103da18f40e88a1306e906ce3bc803f0d1a101463688d7115a0bcc34588f30a66219c46588d10cba198c382845f036616342d188f507a22d9c43b84070b96173c2db834706f61eec3d98795123620f416f82a48b6f109c2b280a10376070c4638c6b002d101e1e8845f0e0a1a3432e8b31170a2734516849f09261b8437186030c1220e4421826f12da255c3fb816d0c6d06ce3bc803f08be1c1427a88d7115a0bcc34588f30a66230c331840711ea1c6413d85f10b6e15840b48a45014202b4438817f03651c6622f870511ae22b4179868b0ef223cc29988671196234401f868d054219743318877035627a43c989070ec220fc51f8b1b0da2127c249895f0b961f143d6855f0ac20d9c1a3835d038e0dcc0c48503148a1e6405287188b6f23d417988cb11a2150432e8663043217c42af856106ba06840dd8017054a1e2c4838797107e28fc52786d1093e124c43885e7017e16dc09b80f505b1101e38288d7115a0bcc345877911e614cc45288c30cba117c2d083d111b2172c5c289cd0ebe1b844218169080d2366331855f0ac20d1c0d0837b14460a923afc65d0d122e1451685ff04ca1d7c2c148d78d161de447985330d1a00fc2028c6d114a2384461865d0cc61a2418582950d0e1b043618ab706ae235c24784b509760ec447388710abe0bf405685a3054e23d4483883f0e0e1b4a46bc3570a66198c2108427089a118405088e7118e21c406280bf002e1f3c5e9887701a606ac4a489e8918f198c17e817114891de63458779117e00fc34688c71171234e0e887910e3e07b23bcc6890d161a343bc803e918f118c4b94779858a228444d85a5177100fe345803f118e2c7c463803f0ef222d616288988ef3234c01f85330b4a235c22d8779116a18bc36c8b7f06c627ca3bcc0b50cc2198c3bc48d7807e234c2d288b50c5e1b645bf836916ee00fc46382c51139235632f8663036216742eb89110551234e4d288c7164600fa463c8b5007e1a3434586d9117e22e445b88c7119f269445e48c78b4a231c5bb88ba918f169429988b7016a18bc330866308b62dfc1b189f30ef31eec3d9879512161de245ac03f0d1a1a2c45a88bf117222dc46088cf089a119445d89a5117a02d43308663118d233e54788c0918f126c5b58a6d0fb60bec3ca8875055217c40d08af0916b00fc3458b1f0d1a00fc162889b1146226405a85a7134a227c2998c1116ee227424d8c9c90c7218c476480f858a226a01fc03f11b91d7e15c83348e9b16742a3403f914a230c01f82f305fa0bec456887110ee0c2c14a885f15222adc3a6826504f623d4407875f11cd203e10780570096060c25c813d027202440828017000a289a3afc0b50cc21a2422d8b6b0fb61c943ba80ef01a60afc2d08a2e8e9b22943a6830b1522217c55b8057016a198432e86630db6239c5b587050fb61f543ca883f13aa0aa236dc20f06162a4442f8ab700ae012c0c184b9027a04e40488017000a00b401186da8e9b083c1858a9110be2adc02b804b091e126c4738183027a04e40488105002e00140168023144e1b6e118823b05c60e9c03f89ba807f083c05a88a50d1a1a2c47988c30cc219743318689158e1e2c3c987910f2e27dc3ec871f0ebe1c0c36d88f5134a11744ff80ef11de29b44fe81690286034c24a84a9068e21c445a874d05aa22b4185829517160cd415f8ba304a209fc01f880e8e9b022407f874d01b522d62d185e90c2a307c2b3865303a2068444bc26503d117f610785a30a3a148c27184db07b62adc2f486150bfa274c329475f8ebe2694477475f8d1623cc2998663158e241c41f89e5092a27341cd85cb0cba112433080b50f261f645b5876113ee1a3422e89ff01de27f40a183470abe23cc46588d10b1a168c47a8be50f8a1e943af87ab02ee0d9c443c06f06f1220e331888197aa0a9a43cc5a916ed0a3e147889c90c7269446d47718cc61dc40f847fb8cc202d422e8a0f03e91f1e2f88a188f33198c05880f3128e0aa23bcc9fd05520d1c6064745869e27f239cc36518e1) (q (ReplayFast.packedGroup 6 0x1974331829285b7198c16d42938e122e0a0a7c14f01e101de3f88bd080b3240402c89a511ed016614980590d5211342a780770cc2198c4138899114202d452a8b7709362272413c29300b211342a7882700ee19843318901016a295424d8aab02562272480c2930a9e226231dc19103c10a4e31d82c5119e0a4a471c5990cc60a943c987910ec21c7c1bc88df8ada07b231dc63b058a0164354844d0a9e01dc3308663116e228405a8a5516ee126c45d463b8a660b1402c86a9089a209c03b86610cc61a2414980b5158e1e4c3c887d90e3e27f41a38563034228dc45d812b05d6161c46081d10b4207b2149c2c50a9e22da0d9c61b0b0501660d9854f00b2153c41380770cc2198c4b9836b113202d456387930fb22dac14941b38a9e0b1445b88cf0cc601dc2a782c5116e2b1c3c987d9104e1a244b9836b114218ec0d9849b051d1d1622e87448c77138422084430cfa0aec4d7454f904e01dc32f86630a9e1aa42318369114218ec47b859f03620a943c8871f121a07b42a381d10b0a186c2eb88fa8c77118c450836908ce1aa4226865d0d1214cc4e485810bfe238c451863b11bd238e32e82c5051e230431dc70907a216845c285cb11b1153e31d88a107ee00fc5e2858d104e01dc32f86630d12153c47d85a906d6110446b84e1058a0a3c459885b117a117c0d8863d054a02843c8842511072434576454f807e2f14317863b0b5622841fb803f178a209c344836b12c211040698163098a13842738883179e038c21280990a9e0d5c34386bb0025220e1fb8077058a0a3c62883d108be23c43a087f101de220c28448a191fa0b1447188a091fb22e434788be8c7700fc5e285a70c7623ee59088c08c7723ec01f8bc511fa163403b863a91fb169447b463b8cbe198c0d882a50ee21e4431d8b0091f700fc5e285a500ee19743318b8311ef2c8c45e48838142220a478c65d0cc6240c48d8bf691db034c4b048eb89c21102175c2eb0c360ae42c24293913a228414988e38d1e226a46fc4671139235e1fb8bf1088d225e34084170ac9220e2478c18905f305c2204827807e229c16288c4841f171c0cf404b841e012a2acc20f0ab120661078c4a832f083c0cb479b841e1e6a40bc20f1031055e1078156853f083c14f480f841e3072005c20f0015004e10780128fd3083c4cd47c7841e289a3d7c20f104d005610780148f57083c4ef4799841e2612193c20f064d1e3e10789b08f13083c4d44757841e1d5a3c3c20f152d1de610789d28ebf083c4974719841e26ea187c20f061d019610780648e1f083c47e46e392220a921dbc2a10d7e07de5a688ac80ef01dc59281f7044b0bcc45641f780ee00fc0fb86bf114d07de1508077059200fc37181f700ee0edc17e886d05420b2442c82248dc306c42eb8546844b083c02b8ba50d121bec37c8a95070a1e8c3708203183a1d5c53e84ef144e0894110810515e204e425d870e8dc3083c02b838305420b9441382310f360ecc08281c30dc21c3e451889f113202d446a43b780ee0eda0fbc2a100ee0b2401f81f70dc70c4445341f78d120edc37d86e3090e2a4c27482e504060bf44368859041e30740fb46e385fa21b442c820f13362a543d1800b00a6082c5428827046d0ede01f88a680ef0b145d3807704e30bec43a4077841e0b1416f803f118a1a2414a86bf064220bc025886b05d22e944dd810d020a135c0268271076e049c1d583b1074a311403b8938876f083c34482c505be012c01f8295118a0c8443586bf05d204341388ba509ae26ec02681050c4e2a4433086630df21bec37088b7016a1b8c38782a90f261f645b583b711751c3e10781a1036224e445e8a9715e213ba371c5f50be622f446a88c0876f23f41ee813d005e0eda370c0c5183218dc23384ec8d1b17d42fe4637818a0d6421445fd83860d6c2b342df85fa21ba138c20f1522266c00584d683eb108401784228367198422e81f4807f1a3401f82df11c206cc23085fd11cd06ce1078271091e0b7c31b88f5036623bc15089c10d1a00fc2028c6d114a238434588f31186198c344859f0bfa239c25a84b7095e2adc438861505fa0a943b8871d0f2209942e585e30e3e195c543887703da14440e8894b088a010407089df00ca081413145fd84e2123c31b81b305be23bc15089c1114a230c43388d1007e1c1422f863d0bfa02b417982fb10e222b443b84b309760c2c5488ab68db70734078816d0f0d18c617e82f310e21b6c45643c781de03cc0a1806d102d09c60d982df11de00fc345868d11c2101463686370b3e0a844e0886711a2197c33183c7089a1184473863d0142109c1a38549100e201431887950eea1d841e989e903e207b41bb823f06ce09c43c487ae8c7b167c32f866305521e4c3c889f70e3e243429780ef01e607c40f6888b02862d6a242c4850d0d18de10781b305be23bc15089c10d1a00fc2028c6d114a230c32f865d0cc6167438188d50bae2e0c05080ad0a8e0bcc17d8871100222b443b885f107e0c2c02586cf1522123c55b805718ba005c1ac84268c63198c40388050f2a1d84154837b01420d1c52843c78cbe198c21083c708450b7e01f868b05be18c458f868d101e118c34482c51506228a318c68d0d161a2445f88b91182118c54145fd8cc6146e3c782a4880f14e43608bcc878f02841a3898c85bf) (ReplayFast.packedGroup 6 0xf7428f8521091e113452a403f914200cc4138019016a008c35f88ad107a1e4c4fb80590cfa1a2401f88f30d1e23842708041089a0dac14fcafb089501061b58440807f22840198827003202d401186bf115a0bcc35d80590d7a2adc33f88690cc2198c01f84e10dfa188c3af8041091e0e9452a844d0a41010643484e10dfa188c3af8689168a0e9c452403f914200cc4138019016a008c35f88ad107a1e4c3ec86bb00b21af455b8869080a1a24470845114ee22941dd848f10e2060c235867b0a3a148c27286f107ba0da42b6858a8047016401183171149008e02c8869003202d42028689135e30e437d86f911c21394347845111e60eec612862110e21d7c0328ab709720f74235852280330164150868911ba00644708c6d08c2008c35d86bd156e089c25a8bca804711842708977008226bc18b831b06220c64071875f0132273c5cd88b1096a0a7a00cc05911ba232c46886890d1e23cc45283171872006433f867d0d7e1aec4568ab7044e12d42108427089a0284194883d11ea1e4c3c885a113ee1d8438f80ef01a610b415f837903a20f540f681ef035e0694134871280331a2402c88a5062e30e434788f30a66237401f8663131e04bc61286fb0c4223d42728ab7044e12d431e8871015a0bf415387930f2227dc3b0871f003214543af84210d0a21aa00cc8dd096a0e3c452868f11e6219c46585410d1216dc22685a101de034c21680d706ee0dbc15f88eb0fda001400c8023004e01941aa8c4f0f4e09945a0870c86df14cc0e8857906dd18f625a81830b6e18f43438427018a23aa31ec685082a21ac0328051027916de25a852308420f74342886b00c90eee3308663077515b60ef80648a0f11844ce4503934a23721d3c3dd074e0e8c032899f01c215e415f43bb89520bf452a436f8ac60b6e0d081ec84ab002c0e3422786ba0d5c1c68013002a0cfa097c61b131d00ee32f86e08067228402c803f0cc2198c47c88e70066101405a845b007611bc24d8b6b118e29543fd87db0fae1f5443882f305f6034c39287310fe622b443b89ff06222a545d28169002e00143ab88f507a21c244f9850906c610b4262844311c100ee33086630d7e22b424d82f314a900ce02c88e710ce234401f88f911420a8432f866311ba117c01d803311de27042cf863d014202c405680a510e204bc35f86bb0d7a22b455b82f309760a9452888830f2104be01f805911f223d443388cb11a2197c33186891886089c15287710f261e4413289f70e3e24340f6888b0a92151c0e8823f10ee0d1c2e586db01a6229418b898f057e2e2c30b8295025e1fb2113c2f305f622b443b831102ae2e945c58017000a203a019c059007623d447388dd044e117c01f88f90cc600cc33d86bf0d761af44568ab705e617bc1ab82db0aca157c43881a10b1a168c25d82a511e62944483890311c6237c050883f06de29142838503147d00ce01f805911f22284473845f07ee1a2401982db10e2229418b898f0df6185c2738ab706ae12ec52880c5017e23ac00b82478a6e1a1a01dc05911ce2374113845f07ee00fc47c82a10cba0f442d08709048e00ec33d86bf0d761af44568ab705e60b6c5b3887110ee12ec2db42478e1216841e8862f08be197c47789c109ee16c42a38807100a20043ba8761104a07b44f9864103a20d8c2b685ff0b0a23ca01dc05911ce228446e822708be1c242d083d10c5e00fc47c865d0d1200cc5b38877007623cc2d788e3114a068418b824705262adc27387010bfe13bc5c2825504b62a8a149c3570bea159a123c5350bda236201dc05908be00ec1e8865d0b421c245b3887705b621c43318533048e123c25d84b308361b4c55b88450bda1e544ec8564848f1a241fb85330d0e15a402c845f00760f4432e85a10e122d9c43b82db10e210ac43388cb11a200fc47c82930b6e2adc273848d132603d408588ad048e028405880a50fda0d1c1ae837b002e1ecc0c4891b0e222f944af424788be197433182a7148a1e2c3c9817502da1e5c3b082d905aa27cc12383ba8b6f01641ab85f50b6d0a4e2998059007e23e42f689cb0b6e0814104835d083a005c006809b101e04da01dc7090b420f4422f83f70d1223c43a087b313e60dec1b1834712c22bf4212403385fa0bcc17d8871115a21dc1888157174a005c1ae80c50386014c5288033097612cc01d8ab70bda2d8a113c05911ce219c468803f11f2228415088e10d1e115447988a508da0da411388f50c3627244c788ef13821aec35e863d156e02845cc422780b211b401f88f911c2229418b88e7113a24dc113829311dd227601f805911f21afc35d86bd115a2adc1798b99014224ea113c0590b42239c1e8870908da00fc47c88e1114a0c5c34788f308aa1974344893705b62d9c43888771276028444e838b0bda18844e5870109da05640af8133026e014c11388eb112e22c244ec89d096612ec55b489d94a2108c1ab889c9277115433182a70f2627dc3b080ef085a27ca49bc2fd05e60bec43888ad10ee055c42f8a91174a2adc00b8637897618da497c2e1054904be097891c92230f241bc49018d7e0a5434348eb852e31a246fc5990cc60a943c987910ec21c7c46f837691430164461489d87f22ada413c059007e23e22a7c46511d5010601e8041088d0c9e19386fb0df213ac30f80648527))) (q (q (ReplayFast.packedGroup 6 0x276600c802093a3274421149d5818a04f22f9c5f30cb5274e0fa8c468a1b14343fa837893a310840fa80bf067d273e60189cc9397119c54748d788c61a5446b49c388c60fdc5028af5070611ec4cd49bb88e60fc421747e58a6a1f924dcc6050b2a15ba4dac5330b4628642af8507136700c419f44018cfa1b043618227084100ce01984bb0966100246fc5dd0dad151634b88de816f17842a2409d813a02da4d8c00b002a135a4d7c2b50de22ab24bbca0b12e51d7e382875e8863115421849378e0624da46ac49317f51d7e17e875e88630364218452b8d162352224c2fd08910cf619e852a864f1a74193493f851224fa49dc7051499085e1798216910b006444243bf85320efa1cfc68f073d24063478a288f9f1a7448046a18a6e1f3a186c6a30619198e34d86628b6f1a6c2db403f8d3a00fa283c6a10a0d24e60958ae886570ebc49d425784ae0caa46fc6a111e502ae05587d585120a9a3e8c0f505d100f601e80e100c91d6e2b08aad0bea17b4005474b81fe1d2c3ad46eb8a4e075a36fc76106ed199e37688de8bfb1e2c3c989130ec22e322f3c76d03d915c65a08b3e8a171c3c09c44c98212102c09b440f92420ab2206c66b0ae1102e25884b9080325dc3608012877f0374081809e87730f3426a439f87d6113c3154397892a1b4a18ec5dd0c0a2e4a019c1090066317404f80570cfa10044bb40458056011201ac03519010c361ff80df088909360f9821c8497096c48e424194de2bdc0774021917622dc22d87050936294c16f827103ee00840d082410602092c46088c3061a012c2d485f10ac219ec341853505d22e9408683c30bfa2b2a125c8bb116e008412088c30342126c3578705016a216c45788b3036222f412585cb0b9e176c57888bf0c0a029c3e887d712ae1cdc18e8b2a814f116c05a80a68497126c357870508b6216c45787d30d9e107c41f87410fe2208c3ea852f049612441e885a106920efc320424188b61c1424d8a530482230446181a103ee09c416f885d036222f42d485f10ac219ec49c888e8483126c05a82410b96173c2ed88c30342116c05a885b115e22cc0d888bd15e222fc20680a78922029c205424189361abc382845b0d9e107c41f87f110961f541dc4021816a22ec22d849b131a1fc43828a5305e6008412580b508b626343b682410499092e38284cf028a142a120c241049607a2126c0b508b626343a0852f10b622cc40e4021816a116c24d898d0e8214bc42586af0e0a239452982fb10b622bc45986e70dd213242678667134a16d405a898d0eda179c1cb839f081e1f6c3ca82a90042212438b8243049a07a2333c5db077d143e14a82c8881b18142cb87070fa21f5c48989570e6e2b9c37586df03ce26da1dcc45b0922216c45788b30812199c37486e7099e182430183b90a1e05d420649ad85420b224d5c5a90be2158433d89398e3209f449c49a98cf61c624d0c5350ac126364818c9892b70a244ad474f90920a92080c74f0201251e33e86c30d82251a49fc0ab127e26324cec8a318c6226a4cdcb9f1795263e02583c292b702ac4ad498d81562d824c2c5d70b3a1b3c401c80313e11fee26584530ff525fe458829d0785055e0ab86850cfa0fe41fd834305ce18dc105800a82230b9c08882ec91ab181446a415d81562b3a088c15d0221245e14e891692f30da44744977853a042463b801292b70fbc52a41c5837a071400b4947844e109a49dc02b06c123a634985a511d124de3578b4b077d23c62c3858103222de2474c53316f6161c0048191155d01c6036807090d721ac15a48e39482131a46fc7b306ed23660da82ac91ab244c4ab85710cca2caa371c6690cca1b8a201c25d109502de2448402815302dc14480a8918f128c12e48ab8a4e164c445407180e214320ccc29503311f261a187c88dbf199436f8570889312a422448a19206242c519488384ae31ea0ccc1991105227601a80390869066615f819905cd220e15f82e704ae078a435c1bd038a0f0a05bcc59016e0a92413c24f12d91fee3838c268c23093c30886e48ee316945bf475f8d5e128c4b2444981721abc224866f137d1cc60a48b728a0f14ec28346f38bd22be2378c02f0ac51b8635d86bd0029163e01b858e8db713ac37e45df8bbe012410f468994761b42331c6bd09ce1c02330c04500ae0eac09e465f86ba070c2b2465d87920dea31ec8770be617ac55b46318bde17a455b45b78d7a139c37b43718f660dc22bcc5f50bda2ada2b6c5a917891456328807d80fa194a283c1dd0b0d10b6458822687772e4436841f7854207da1d3c2f311550dbe5e7842486531aec458412f82e221ba02cc90f0a9501061ca8370807f0c8414a82be8077089c2b14033826e04ec0aa8073030d008e14c88e8803322844138019062e016445240198066209c45086891872006402c82a111de2704434802311c213844d786fd0d762adc281867d09c2118428380410c461d7a011c059114a008c05688710306016432f859f007e201c01d888b11ea2e2c43b403f8cc61e543ba8931054a07c443b82650c61008e452868f11e621a43448c390cbe198c46a82a911ea1e4430d812f121a1bf435d84e5156e1de41ed81930cae16345584019914200cc41380590cc2198c00c80b510d2008c35f86bb0d7a22b455b82f3007e1bcc18c87890ebe) (ReplayFast.packedGroup 6 0x24e42d48879117222141f58405035621d40d085a910ba2ab429289ab10e622a2061c599089e0ab45128b16804f0284460802d005e030c45d8027117a16a43f285670ac6070443c85ef0cea14cc43a88b90016259c45f844d08ce22dc2cc888f058621ec06682710356282425882ad12062442013c0271127193c43d4027804e0b7c0628828804f230406188bb004e00b405089a5116e272c45f859103620ab43c8871f121a07c45df88ab04ca172c11d8874818700bc01680a1018622dc06480c510f621bc16f8171042e22f4441c1b108be282210bc8c10b52158c0e0867510ea1aac22681ab1411030e32784f5080a21ec24e88c10142030c4418875093600bc01681ab10d622f43f285670ac6172c2f7867b042e002c06682c9115204342a8488390ea126c2d488bd1516178c4c440c3918200b401781c1117a030c435c9a510f512764ec88c4838316a454440c3805e2304061886f0382127445e41c18b520702413c53712551f3e42e8acb0f861b042f5823704fa1c623bbc86b07860acc29b89ae8ebf05c43af47678b521a5c14a89ed0a6627744f94751933206d4422883f0f2a2004152866d11151ba636089de8d4b052c06480c1083a25c41e1464f8586223a31fc3d116cd0dc65388370860b09bc134896c83c71b04343403f8d7e0c843e786fb0df214dc262861f086a078c069803e829b0c1416a814d0dd118ce30089da8aab0a140da82f10549020e40782030105154614a832105d1153e4498883007d105622d864e878f21d45798ad483971ec455d41c98dce054c372414b856621ec20a88bd0296230401681a10392072c61a83c70196062410c80a110b622cc4578115009622a40fb8a650f16241c3cb8957107e154438289e518521ee41cd854e8aa3006445d84b71186119c4e588bf0b3e149c4c583e910e5153e00c86af050a092459a84930e2a0dfc3e287510ef607fc38d82d902ea03fc0448a4884930c0c16982490dcd0f1e1598415005a072c0e488bd02960acc43d83c705be012c0fb43c7856621ec0d080a1055a1e4438f879313ee231410c88c110b622cc4618b130b3e053c0f6823f078e113422f8457151e22ec45c836b07ee153a0d9c699036510560a588c111862a8c2a882b3082a22ec2338a0f12cd105605082b310f60684156879313ee0064016885b116622bc22f8c33130e14bc0b6886f017e0f0c29b81bb032a21d42aa88c5162629ec20e84150abe17bc5434555920e20fc3c589570d5e1c144e689e516360e6c24984fd104d15460a588c10b52230a0a5c14b11850b8605f886e82970acc43d802d014206840a58aa3055a1e4c3c889070ec21c7c41f855510de0b84352855b0aa2169435488bf06d618cc1e1808f012a024c4b084210d0e22e424786ad15a6115c5ee863f0da518ce01680110195155601681a1017e0f0c56981bb15e50b860dc80a1056621ec0d082ad120e20fc3c989f717fa0b844c388ba85c30acc43d80a103420ab4483883f03722f943c8871f0f16255c00c802d10b622cc4578467134623144e686af13ca17741cd848f10ea06ec1e18095012610842aa8aab15a61a1c13782690c6610044b686e7060a22a20a5c62f056600b40d088bd0392072c61a82e10b5615a406581890432166c43d80a110b622cc02588a9050a0aa43c587910f2e1c7c4868ad303da1734137826903ae1d8c3b3877700ba07fc0fb86b502950b862cd887b0142032c02588a9050a0aa40fb85d705c206e6628870303712b16231836895630244049827495571a5c4474aa3856621ec01682df04e202fc0dd83c2953f19b43a64a9788c62f2a549c0bf078527b62d48533133e17a42f789ed1595222e2cf888a951722f40d68874950f1b8456e411387f60fe4089414f836207c20a2c145029d021e043893c950b17bc32d4a838db2296a53dc6d90ad900ce14e803294f312cc5f149a18bda2682537ca9317c529b62eb883a93f3089c4fc498393062f4252eca3f124220f252dc4630ada2a3c1b588d694a30ec42fc495f8f7e1acc4af4a4d832e1592039c13b00e604da525cbed0a8d291e36786650e9928ee24184f2946f2d040f781d50e2528d6032878f1881289e5148a8f144e186c21e82b90df928ce0578c36945f0a144464a0787fa139c5034a2d8c961c3c28f4a258f161e4c3ee87610fb22892439c6b510e513a627486fa92230d940b487df0f660e7c26289110a3d28a62d382ea944f2a3c2d3861b0b0a160c21e8ac4944b05a41f5868f06ca0e7c2198379098a039c1e48a77091e147a4d8c28514a9096e2e2825b09dd068e1c681a288130fb420441a3802626c20c7c1a303a6063a4b7c15f090e13b22f9c3df04fa17ca2bcc57910ed246638784b9123118961ed8b9d0a3e1194279450b890e25ba1d7c4a50c490e5e359839684eb1b0463b422d845a09d42854045875e0112510cb1114372ef42b04873850a2ec441e4711809621ca0d4c711109206a44f4414796721e940a386108a9719b42a54403891e100a035c06b0239284e49d80ad081d283e34b82c8941b1abc3a444d38e26134a505c0ad141328841564a078896255424649fd8192030400b49fb892617562f285d50f8926fe36088b08f9712541f689be8e471c8c3e583d893f317bc2af49f3844e27b6361894e93cf1b0c34349df8d86089a4edc52d0add)) (q (ReplayFast.packedGroup 6 0x8f4231849c825721740e08187070a0a5418f810505de04ac5d18213057e141c21d8368838317cc38c41878c36314a03cc2a10592009c4608079025e2e642d488cf116d04ae039806300be0a040958135076a0ea432d412b877e01cc0bd8155093a2f4c2138359078501e642e88c1004e1afc03981c10ce619fc1c28079063e041441881371746055415f407980e619f41c18027118201e4312813d106a127203cc6a9006622fc33e802711822174095807907be060432d8833093904ae339867b00ca061c30e812b0b01070602b81ee8043009c460885d04e207dc16f89ad03821aa401988bf080e008456580570be61c6435f807303df04ec17181050ab101ce25c84bb0939008600c885d0d86043438c855100e6231425984b10041070602580271182217409785a9117a269445b81c10cfa0fe41fd87190786013c31b87ce83832064212838507160cac3e740cd8b32240452b81ec818700cc45f888f09ea230420282c310f6127409784690d26289a019c033112502ce0598ab4807f16640f74033918221741508033034206ac0d88875117a085c33d803f03ee0b7c4a68719059100fe4608033036222f410b867b034206ac43a81c1068e17c4097844d10ba00fc45c846508c622dc24e89ad0b320c9c376827d0f66197432d403f825e230401981a1036222f40d5887503820d1c01f82170a4a17c400c844d0b320d9406188b705260ddc3d889130ade17fc329865104fa0f92061c12f118200cc0d081b1117a06ac43a81c1068e00fc215840508d100fe2268467116e16641b28666806704bc2cc80cd045a00cc23388b7016a030a019c8bb025e1664066822d06ca10ac00c844d004e230442d88b3115e11a401f88bd010230ac15282ad0cd20a1c0588033093e124c48485d1177e02f440284fb0c1a1d8452087128103149c1b2859900321e2c3c987910fba244c3b0890d15c615bc5208379160a06dc0e981d50b6a0f2c269403391761664226885b116622bc04082a5055a0a1451e80ad1152178c437803310e9020629383650b3200643c587930f221c743ee89130ec224342e885e115c629040db81d303aa134a01fc569025e1664066822d111e1a5c20283650032113401388c110b622bc2a082af11520204144878b120e17f415987dd107e172c20886d5007e1abc462428986ca166415282ad0cda19bc143828901622124386881b0f4e0b841bc837707960d52170c0190f621ecc3ee891315d610bc2b9856f0996075426c4081855e22a42a0840506ca166400c885b115e123c24f82b3054a0ab43378287051202c438687a706aa0ddc3d887dd085e1314265808111890ace1b285990f2617f43b085e90bde0ddc565834713c10abe1b28599050a1ad41528793120e17f43b0883f0b960de436a85010da108b622688b31172119423188bb116e02d458b89eb02da05d43c9879113ee1f6438f80ef03e207b411f803507de2daa066c2a1025e009c460885d03ee0b7c138822d11721a542328463093a0edc28780cd135a17cc027886114de1f3a116c1f704e20b7c025812f004e230442e82af08ce22dc4d2888f117a17c44d581c307861324084840b0a2e08b432d42af83ee09c416f812f004e2304019c42b009611a4019888f0786014c53c87cf097617cc09e813b020a061a10bc1a1035624ac43a40cd8f1e28d437d815f05d102f600c85270b2624545df40818d7e218437d4027819a22ec460844f117a16a404080bd118a117c013812f95561aaa013c14b117a009c4608463083a1a9445c897110f6132c1e1875f05c102f60a588c1004e028453d841d0d4a25c40e0887b078609c405f812f042d020625f88c51182033422788bd010226b443d88bb116e11642d4802705660abc3bb8aaf18f202f404a808f06d61aac43784690e0a271c2258743098a1fcc49a44bf9182033422788bd010226b443d88bb116e11642d4802701421a4453d846905660abc3bb89770fca2ab424d80bd06d619ec43784bf140e271c56587410bde2c2a040c0cd117622dc22c88c1089e22f42d48027014222cc34b82c30d5621ec00c849d08d2033c513842b0102023c04888bf0a9e166441b878b0f261e4448989f70fb21c7c619852f01de05b401a81d503da07bc0d0892d184120de41e88a8889f113c44786eb858620da227c88f0d2e033445d80a11182117c375846307ee2a3c161836b10f6111c22781b101a6252415646eb8b3e033445d845f004e028442d88b3115e22e4327887b089e06c444182ad02da05c40ba87930f2221bc4fb871f121a02fc077814f03da0f0c11f81890e2e1c4c3b286eb036d235e26585ff18ad221646b846315d11646549886e819b193c0668591116e21ac45e4591819a22f427a80270142230442d88b308ce272c49c88bf0a4e16444478697058621ec0d8844f00de22e41fb89611316037c25b80ca889f009c0fb82df04e202fc4c7406f86ca115c0d880190b22149c50482ad0f161e4c3c8891313ee1d8438f856f01de0ddc1bc80d9069601bc5ac8722819b230406688b708ce2aac4b340cd8c9e223c43d8405118216a401380a110ba033c06680110122113c4428aaf0a66071c2f88a21143612e411648858122023c460840510f222e42d480a110ba22fc061827103ee17c42058ab11356153c1168bc314420f844d4444f90f6) (ReplayFast.packedGroup 6 0x2362010c26d00411d7e15c84be8eaf06ac1368adb05991d4650187f51575020635c83030c1e020238cc2fd12750446008820700960442388c4cb0ebd17de10c85f68e1f151415f470d87ee14043434083854a243c2a64005800a020a10bc005042d1bbe00289b28ddb00144e845b9800a16e2375c00513a5055e00281568dc700143e446a7800a31f2352c005101d1a7e0028b948d3300145d644d7800a135a349c0050f8d0cfe002833e868b00141a24387800a0e1a1c4c00507110d0e00283428d1300143d74381800a0e02333c0051199197600287aa8c6f00143cc462d800a1e22312c0050ead188e00287868c4300143bc430f800a0c3a032c00500c9187645188c1058a23d230dc42b0a2a158a166c2f905991856446871110d900a6447886d0052228a306c4630be720bc22345c18c3e0c6437e4569895202e417e83ef05561e4c48387d9107e247c36a43ef8cd219bc51842c38ad20fba12dc56904b5030e06182c2836706cc16145b9936a0b0a0ccc569033116d647882c28b5f25e416145ad8ee20b0a2d5c8e90585169e2b488fc85d70bac16145078a0e0b0a2d2caaf058516262c482c28b472bbc161459b933e0b0a2c5cbd30585161e60f82c28b0b2864161458393920b0a2c0cb7b058515fe54082c28afb2bc4161457796a20b0a2acca8f058515464b982c283b7076c16141df83be0b0a2a7c57f058507760ee82c28a931874161453f8c460b0a29dc621058514e630a82c28a6714ec161452f8ad216aa28ac5a50585142e34c82c28a031a7c16144fb8d260b0a278c5690b5907962b481e489df15a427744d98b160b0a269c585058513262c182c2897f161c161449d8b020b0a227c61b058510ee2bb82c2887315a429f44318a720b0a215c53305850dae2b4836a8823168c16144098b4e0b0a1d4c5690b5d0a0618886bf0501003e24a8408801b0ea41e04005801e001400683c310b20b144344091812204d2205c5e30e3a28f449944078d7e1be437d840714ce0b9c172829d0a15101e008829b0a160ba2149c6b505250fbe130862c87af0bf425488a080f30a9435c8078877f0f5c1378648876f210c4028a46876b1f6448f438d8d661f2a193c2fb063f17745fc42ef8f2a20f2171c28505e60a92170c2fd14250b665fa82ac8107203c0418203024208da161c8bf163e23ca159c28505b10abe35984930d9d0096012807e85270bd42e042898cea2a32140c69b0df1085e1fc8419042d09f616a89410da108f602989d4845b065c5a142178d020fec526834284271b4c4fd86d083df05c450541eb814a1f520e0c6c3159506362cd81878006230a09ac487143904be00c82850d7224f2095c1ab04da0aac4ba821e816f02dc455408181021bbc33589508187169c30d8b74816f178c637408587e60fc45cb8ac1016d020642786ee80f3092400d89c505aa1b9c2dc818d010a2afa039ca2f054901be1c680150016004c19f8343084101b649786e30cda1a22028c607006707542ba40278bea17b45654021835607aa001c89311820a840108051000622a41428027117a16a409780330d4e22fc299806d116e119c23182c9117622e41b48a290b0223142ff86b50e0a0a944238b8680db009c45e88c10b5200cc45f8533025e1a9c226800311520a14028802110b622cc15287930f2227dc3ec871f018602d445d893910f2161c45c8b1703a229dc43e80ef028607a4254834700da267c53585f104ce21d2013c82900a2000c454828500420a943c8890d0e3e1e2c4ab89ad003223042cf81ed03a201bc45d80270d5208b4231803306d222fc514858511ae2312013c8c10032014400188a9050a0084152878b0f2224342cf806f1176117c013885b116622bc54788bf0a4e020403c406f804e230423389cb117e149c2a48347084a0fa435a893c8007014401080271182216c459800310de26b434b80ad055a1e4c3c889f70fb224344c388bb00e622f42cf89a5116e119c4e588bf0a4e01bc03cc54912d622e2039c87912ce22e42338a33116d014646081b1117a16a410b80330a6622fa001c027118221744d68697052a014400186a9006622fc0c3807306d2277456586c300f214cc3b386870b02127450d847d090618745164079821a01cc45e89a5116e119c1fc84b3084e264c19584f102b204d2001c9ad0d2e008401388c1025e16342d485a7117a22fc1b589a5116e000c45c83f7103225a44e1861718a5000e4d288b70a4e06c400c885b116622bc22b8365019a07540e98b09068e0d4c212842907d2123c25b88bb010210c46158bf30006290440f82e080a3009c4608051025e16342d485a7117a22fc0d889a50a4e22dc25d8c19085222e41a3845706ca2c22028c079135a1a5c01388c110ba1aa401988bf030e0704039836900a216042c281930d0214cc0ef8281117a145441986ea80a323043548033117e18744d68697030e01cc42e8079038221d446283830042009c095806500a20ae41b484f30b0e246429988bb117a1c143a8407388c6119424e405191821aa401988bf0c3a217401389ad0d2e01e4095806500a2070443a81ab030e01cc1c28295004207bc10986870a6615f445e82bf0b3e025c215822c842726b41c280790d5200cc45f88c110ba070414a823d0a0e084c173423d88720da20f7c29510ba0bbc09a82130e1e))))) (q (q (q (ReplayFast.packedGroup 6 0x55e0ab86b093531cf43e249a38d260cd20abc4b702ad08b611686b08f8301743e040a9923602a24cfc41111af17bc46b447388e612b2324c6a3125917c62f886b084871924121864093371bbc3f684270cfa23424ccc2c71605168e3d385a29327167c47746b98d72196c28f84df0c41263e318859b044e161c29c850106d2134a330c5a111b506ee0dd86b0800f001c00880130b4a071c2fa80570b360eac586866093131afc1888ab8930f0b8c490877892f300540058013068125de2d088f492eb2d94171497388a209024b8c5a100050d16299834492df1a5445c44f388ce060c25b851d12fa13cc0af8136863b09b418e489787f2009c44b496d83be01924b5c381070e12f2444cb03111125a624f8b48917f1a5445f49618b7a12722d1c4fb0a2a168a4afcbe10a110cde2e7833692ab1afc18886f88fc31f845e8494b8ec22aea46cc5a10bae130a13dc27b0d612136357883f104a213436786410dca123c46c47a98d0a19f41fe83ff05ce2a5426b820b0d1a002a23bc33f0ac50d560568766866f0cdc3d4835487e31f741f8893d08ee170221ac3650b8210d41f880d9103524b6230894a8303185c4968b5482f705ec0c0407d80fa0f924a8c2c511b915360c685d90a99253e5598ad29283109c4a08428929b1a8c123454d836a15324a4c3d50c9125061fb846c89db1bdc37c831b09d924ee2518a149273121c0af84ec926b0fdc2308422925f14dc14d868690d3255433345538b96155c2a988690c8124b637c816509d9249e0d08a009233188419a4247852e091a054c5fb05fa2ff40548be50f7d24562308bca83c7151421881e28b4710ac24e85a30b6a16f42be42af8bae168438489030ffe246c61581a713e21734157883290ef1e9c2da44098a2a166a1b7c69508c60fdc162836e85d710243d382ea8d632c6443b43bb8d6218041dd43e788ae0d944dd84330b821e9406c83e6922311844b0471188aa1c42107c53d041e1a1a487c4310b911da63b487c485af1e941f342d185a219a416b4909805e1a7a480c3fb068523f63ca82e291f3131428e48f38d72147a135c26b103d1c5e62c871691e310ac2b0401f8bc6007a261c70909850f8e13c804d047501fe1f1807e876b1c241da445b91f20b1445343b588b6126c05a81b10bae0edc1da88e491d30bec20a401f836a01b200ec01f003a0ab2473c4650881236626283c90a3106060c0806491af157c1d1865091a30c3c17344e989ba13a2467c2f5120902162938085098e170207dc0f901f620d2466c2f717f9092e12582368c47188c32b418582fa0614032406180c20f9245fc4650d5522ee17c8210916722d446e48958d6a249a3f2c1830962147a298c46506d1021e1bf88350a62021a35cc18502fa1ae201dc7e50075224e0d5826d11191d5e0568756911b2b4c5648aba91072c4c3434879830a09fc19a44e98a1613a23d4c7a90f7d21d625a84af15f121ce23386aa90d317fc24e486183a60cea42ec707136d21662a884650b5d1eae3d5895e84271eac10940858f5602122c7c7ab0b1d0c163d58304909f1eac51b45d58f56175241ac7ab12111c8e3d58722814f1eac05340358f5600d219ec7ab067920763d5881c90671eac56048318f562f22417c7ab17e51cc63d5873090531eac5cb47138f561c4a40fc7ab14d5206e3d5896c895b1eac256437f8f560dfa38ac7ab0e291e963d587a48f8b1eac3e2471b8f561c6a397c7ab0e5d1cae3d5872a80bb1eac02e47bf8f561efa38bc7ab0e2d20663d58a16901f02d446e480587b6148a3fac0070022071a3eac2c11149121608a80ca84ab005412a448389061212244c48909161a1a3e7c62f030d1f2e23d848308411f261fb899a8f8f0f6c25a85188f5f1a6c2708b548f1f14642918159030a1ae603286210a9219622bfc4110afd02063478080881706ac20543b78bae0eda13ec6b504f9092635c8248829b1ae40a6457b8d6a15ea352c2fd0f1d18ae1c189f88c4b006443940fd862203f22e0c68f0c5501462cb80508a431a2c4dc44f58e062832237c4f508dd130627a84c0897b13d425e446d89ea11b2234c4f508d10f9627a83e487c713d41f143c589ea0f12276c4f509d90a3e290828e8a3f147c147451d8a3a0a3a28cc519051d148e291828e830b0614147417b82f60a3a0bec17d051d136e26d828e896312c414744af895e0a3a230c461051d144e289828e8a2f145c14743dd87ba0a3a1f0c3e1051d1446288828e89c7138c14744e589ca0a3a26fc4df051d137626e828e89c3138414743db87b60a3a25ac4b5051d12e625c828e896f12dc147418183020a3a232c465051d119e233828e8307060c14742818c4a060c35285c10d7e310c33c817f0ee2187c140896e8f57234445982c511291e9e56286aa8f330a0c14286870d8622b20abc04b02ae1bb22c4c8250c810bae17585888e9f06c417e8a0a8dbf175c2ce81b100d91a2622b8bdc81772a9c62c80bb0e9d08861108688855728f4155440786c61b7a0b0c6bd02c103f607e8799080d1e1e0ee819e8aff1e1c215857f0ac20946128863a851f0a3c47347998d4a18923c7c0b9095229523c4c53706891e1e208842b03651de6179890485571c74155477789f614cc4a7811089d3113c37b41618c5a13a4032415581c605840aa83348ee30c3c174476785f2) (q (ReplayFast.packedGroup 6 0x2dc02c85f10b52092c439899503420b1421b834305e22c0a05bc3431606092c05b88b5134a2c8c12540b784960b1405b859f113d02de12582c505d622141a18b03003218bc44f85270362060405b848f096e21b405682ad10ae224444d88750f161e4c38e80cd08ae0d942d987dd13ee17840ea81d302c220a40b240b780b20d0c58181b105d6149c233824b058a006403d898b07d202dc43680ad055a224444d878b0f26033422b83650fba27dc0ea81d302c205962198b3b0e2502de0c1851d1356059451d4059816e0a3458182410c5e0bac00188b5058a016444f42eb88ce1562146c62f051902de31780b7051a2c0a05bc62f016e0b1400140b784820bec00c82a100f60b2405b858d09da22d4442847709d6227c45387fd0fc6149c2f1801f03fa244c44d80c30cde115c1b286dd085d02de45f82a10592090427688b510e6119c17d807b178a0bac357848f016e227a276c1ab05f627ac3c884eb921a11de455889e848318bc2d48003058a10dc1638b0305f6090221bc4fb10e62162120c62f00060b140d580190b5222fc2cc889b10ae115c1b282f1116a27ac05a8b1704821e4c3c881430ec21f6438f8887146607b41efc1d5103d0bc616285a9117e226c22b807b08ce21cc17882ad014202b4279886c85e30d942cc87930bfa1d842f4837710ea303a175c677148607d41b0838307b61f1c5d9852280b3178c1a780b5036a0bac3a2866f0cd6016462642eb836a178c3ed87d70f2a24342a58c4c851306ac45d428185e609561a18b02849718bc001407b8c5e01ec00141ef8376209a0c9c5a90be224ac377855e82c30d4c58440fd815a231a061c599177501ee4cc824b01862c8c2d4807b0bde064c32d861f07be0e8c31680650abe0a240ac833480f7092c59185a9054203f430b807b0cf61af437082810016004c19f85f10abd01ee07e861704962c8c2d482a10d2201ec0d1800b00260054341833f0abe158c12a85f080f7187c061824b164616a4348816100f6196c0f783e080f70b141258b230db215b42e585f10c9606ac03d844d03de119c3f288b50ad221b203dc6d90c5e01ec26e40fd858a030c1258b230b521b642b686910cb2194c2f480fd03de144a140c67b0d7a1b84005801304aa11da07ec6f70d7a2be2061c2c50d220cbc310827b01fa030c45682f104ca06ac2cc8b0f00e5030e061844f0db60da2125c2c504960da406186910c5e226c14080ad00510a060d880cd03aa115c42b88910b3e18bc014828103021d3c156816b02de1e443e08b1485030d940d885270b3e115c584834b019a075400c80fd0ece0be4517878b03fa28241f885d302d605bc40d424b858a2a0c4d288b483df18bc36c807a810b06c4108407b830e0b1403d889f114e2c4c0c389a5116a296c44d845f0109060617e8028810b06c442b8891030e0bac2cf852706ca033458481d303aa0d2c1a980850bfe255445682f303dd02161b28527003215bc05e880b102217443ff87610f6e2904042407b9626061c2b682c50b52113445384eb086e22d4231818107161af4621816104fe13b414085f10cb601ec03a8a7d04950a0617d828089db061c4aa8653115a17c41798281835607be0f7802883030a0435d818085030b1444d83650b3216a400c822715f217bc31585fd0ace149433d81a109da0b8c2ff87eb0ade0a04409886d0e4a2f02275c2c50186113c215857f06d216dc4cf86f2886f0b1405a849b089a0dac21b8989115a28bc17988a114aa1d041f483eb053e226a21bc2c50b521014226846909ce13ac21b86210c260ca457c85ef0326196c30f83df00c9184e2cc80b5093610143418283135a0bec0d589331142291452a87930e821db40b687d901de07b405988608a7b1c2447d42098a7a08242e442598ffe246c38485d717dd06fe3f681bf084d03265018b8f1865030606480c10d4d06fe30982b5037e2402129c25904a608c21a1c2c70c9d025634080950de20d0a0cbc1970ac1225e1d683b108411ac64d186b08f53225c358465f8f521ac2311c6230d61092e12586b087c7197c358421987c61ac207ec21901f91dde3bb86b082230444358422184421ac212ac21904a91fd610c87f4842f085c3584005800a1ac211ec23d0d6126d610c8a50904f209c3584027804e1ac21e3c219078d028e05186b093432684358427584ea1ac23adc75b0d6124ae49586b084e30864138404b80961ac2346c68d0d61065e0cb86b08f371e6c35849b395421ac24d7ca950d611a8635086b0902f205c35849ad98221ac234cc6990d6126ae5c586b0923b2d8c35848c584322bca3e1c7c30d611fa63f486b08d271a4c35843b387661ac23f3c21914cd1ef654886b08c4f189c35846138c261ac2027c04f0d61013602686b0840b0814358422b84561ac2100c2010d61088e11186b084e709cc358420b84161ac2104c2090d6117e610c85f88bdb17b4358422984521ac2029c0530d61081e10386b0838f08640e345f5923a1ac211cc2390d6108d611a86b0846f08dc358405780ae1ac22f5c5f50d61085610c8214846708cc358423b84761ac21f9c5eb0d6106fe0df86b08387070c358427984f21ac2146c2c70005098613084ee814714f43de408d851a03e405183f3011a1f9c21943c1851e14741d283c08407080c358423184621ac222dc45b1189) (ReplayFast.packedGroup 6 0x232c02c88c88047255c3cb828505e6006403c883c800b25dc002858d0b3210ac0d9850b089e160c158836907ee0ad455b86310076275c19487af00c20d7401142b5968e198c0cd82bd180d0ac61c2862a852313f423942518416243a110c3fd0bbd060e33886d0806f00dc0f6416589c2116a09ec779073612b2060c0ad059901f603e865080c7322c0c9404b88b623d4228863c800f04f40c94005837a03042c6806300b216642d68369032222fc4cc80c100c6016433080b505421664215845b0b1a1abc29e810f030202dc12888ad03260d1c02587d30b9615f450d86ef04420e0c1c28005000d0336382841480c7229406089771186166422d858d0d5e151421588dd0582222422e80b500c626b417d81ab030227ac3c98791120e27dc38f883f01de0334069818311d60adc2b7864d099103362a28335019a197415c83e10b0e196c55b85cb183605920c1c265065e07a40e8870e80c711740b489ff0e82240c1eb883d032622b4031878d0305098e15082ca84af177417d840f17d5094621584090ac6172c0d088e483b70d5444441c78e0a22244e082e10326229442f89871159065649082e28323168446040c1818216644bb84fb037a16342d08187058a168a063c5ed07c5030622d81bd0d5e16343178059030e166421580c111e2166c0d0834706ba03ac44481950e0a06442ff8539044e0fe4063879905621a7c2ef88ad038e06ec19f81c511c22e1c47e8850838f016444481a10fea16e41b182f30e0a006443388cb05c61e2c3c989070f2e255c3b0883f08be092462b8b1b077a0dca063c0590b32031a0c8c1950b360d5c47881910a0215141b4806109a506462cd835706ba23c4215849d09920da40c88061067e071c34f827b0e1a19541f28075038a089c2e3879a838b037c1fb84890906027c20e830c832b166c1ae88f108560374329819504f60da40e385010322132206ec59b06ba10ac2a48539030a089c1fc84af0d720f8403284df0a3a118420e836904c6151434f85b901ba122404f41958ca6134c24e854504a103ae02c862f0faa061a030c25100c218ea065c2570b91030602c85990182031e2a288a4818306f402c863107f217c42e58599085618bc0c3845b0b1a12041b481950d0e120c361847f115a0bd4060856306ba032c0e2870508be031c20e82b4818f108c33380a1018e034c0c984a302e203ac36b41c591e6118432586eb0a3a13240ed8184819717c417a80590c620fe43578889035607143828461126a199c28e808f0306032a0e2c285170217a2060c8ad0b96116c0d0855d084e245405080c10bdd06560de85990856116c2c682830cfe0a442fe8563032a15fc5b481c48aff0fe444481c705f600b4213848f0afe12ba2fec1bd06ba1a7c4524291834206ac2b1888906ba0a42240c0590c620fe42e5842b08b6127425f864b090206842ae85b50322177c45682b707f20164343848308fe109c47980a113fa17be38287b911111206215849d0c9617fc02c863107f217c42e5845b0d5e158c1ae82b10d3e177c2838687090622b4353847f18c223844798705170e212c48d88ce8563016445241bd890201644c940c1837a0ac406045e98176161417d89428bbf0a544f344b38966064a2b9c4db10d2123212ec4b513c5062e48d8be503d61b4c12e86d7137a199435980b10bb60a940c585728ba70284056854b126916de02c8757114516a644c8a331135039600880e50b15098e02c82ca840b1f3c13d865300b22adc4d587cf04f6150402c8185040a098c45284f103bd13a6275891883530bec0f582ad016206a2228c6bd09d108560ef821504c502be05780ad10fd0fbe05a845107d60fbc52a457f8e0a146a2b7c6830abe0d6c50d456d918a23022b3c7370987130c4604559818e064a16fc30f05c902ae3c588390155055e0fb815705bd12de631896e84a7064c48086ec847b31643d5417b8bb6127c6394157896e012c0ab86ed12020314029823d085205ec0188252866f20ec53685db066d152e25b81928a2f246c055420183b2080454e44c384da1774261451385fa12a405c82aa89e7114c39c40a985fa240c05444ed84da06ac2ef44eb8306064a261c5a109850bde17b899688ef0bdc4824193832621c221bc26903ad10ce0c289aa875f07fc15943939686081c14d86e911a209e4119418b831620d2020c9bb095a0e4c020439787c6240205dc5f10b0902ae0558397075e2f9405d87be86db05b440d42f184d2207a175c7eb00b214f40874193832621ba161c6af12a50a3613784c6849706c4157406180c21952120c30b135508b60dd822c82cb148c28f84db08d503361ed8a8480f7080c11940598c5e000c31782c500b204540144063835617c40b24059858a21b4066807b00c60b1c58182c500b107be5e0874112361c6203dc193019a0b1444282c71606016602c807b114e1c4444d4193858a21b20c0c70511d105960d081ab123a09ec18780050669033631782c5019a00a20b0c705021d033645a82c716060b1402c807b114e02de38282fd0829018e34a846312cd016602c824b04f60b141a18b03016e16a42f881ef0cb60f840318873019a19d433c867305020bf40c987eb10da04243b8406380b2092c16280b70b5210dc13d85f10ca6196c03d89ad0cea14d41b689670586018c28b86b0819b))) (q (q (ReplayFast.packedGroup 6 0x181435787ef0bb6173c0ad8ad910ba0754404882083cb0d0c0cf8b4d08ba21ec05a804506d6027434086750a4a006400188af10b60a8c11586050d5e079445c8465088e110406984c501de297c37241e58c0a072422e859706ca160c0618ae512e607941a882d684570d0c43d80b5008a0dac04e86810cf619d400c857f11720d944b9822b111d0a8e22e834310f602d4022836b0b4622f404e85350d0219ec33a80190006016438186cb0afe098445c84c506ca2eda0cfc34310f602d4022836b013a1a0433d86750a4a00640018221033e1c0c2bf88b907d60d943128973111e22a4115c0d3064206620cfc34310f608842d188bd013a14d433d8675008a000c02c88af10b6067c05582610fba1572110c075082902761a182c9008a0dac0018597068621ec34b8221016a11741518703013a202c3ef87410f66157407780d304561194221422b8e06006420288af117208ac1f583650d1218cc31c83cd07ce0fba04ec34310f602d434b8405120620f4454829509020c842c3809c8547168c45e822108ba0d0c43d80b50d2e000c022859700321014457885b0586240c485835f056e20f400781f706921b1c366848f094a0a8c45c822b06ca21f4302897306a22b940e480d71032079429082d794ae213a151c45d016a165c00c84650b0e18140e4845103ca0a8c4ae816911f10b0e110845d068621ec05a804506d6006400188af10b6202c3ef87410f66212c4ff80ef0452034c17884a5092a0b5c45c84650586110c0fb819f02c90b5e2cb8365073e18cc028888709aa0b5a178c22108ba0d0c43d80b50e8203bc06989ff10961ecc3ef880b0d2e01141b580030b2e006420288af10b62df452988a9058622e411583650d120e7c3198051110e0ee2161c4650b0e110c30282c284431a5c022836b0006165c2d188bd068621ec03a849b08b20f4419382f1016a043c52988a90442009c1a487410f661fc4077837b0a12034c1a384c50abe1aa422143499216107c493898c85e30f4422c849b0b2e006420288af10b622e41f58c6306ca08ac5ec8371098a0d2413b891b0da628fc356859b115109de1b2859710161ecc319805111c508ae0fb8481052a0c8404e41c984521cfc4ab81c8845311745ab89fe83cb09a4137881d103e2b9c52f89fe833f117422480b50d5e181400c80ab056e0e3452989570e821db441184a50dca1b9c4ff8153027609bc178413b8b2e00fc1dd864703aa0f5440d4095840e067c36189af05da30c4244869703c9011644785530b4622f428a834310f613ec29882fd03ee09c42158405000611641e88095004e065c3ad840914360d1c02286ef0756042409c813b02d202844d3896304ed025614a83830d8604342ef8a1b05da11f4114822b040e025409d45538b4622f41a1887b0a6207dc202855284eb042413a45538856145427d8059117e21641b48295093a12fc15c81df0e4e027604e86868a63168c45e8515068621ec27d842b080a000c29881a1035623c401385530e121c0c45f885909c203841b4875f0a75154e2d188bd0a62068430d83470a2a23c41a1887b09f6000c02c88af10b60adc3a088230b92154445f819106d2113445c8553127e294c05a80ef01e60f5462c84a901b21d740bb45c98686105443d45318b921e4438f85a3117a145427d842b000601642f487090a6117a62e487910e3e168c45e8515068621ec27d842b00b21054298c551032214c457084be8b930d0c4f5887a813b027417445ad8862142c29e84d902ca0da22d1c34310d5161e34b85868b370c8429d458782ca0c84240853a8b070d9443e87350a41098629e82610a7515fe589816511cd15ee1b287dd122618cc1f3455d898a05941cf88b889830ca424e419389da14e2043cb37010d045608a84c0826704cc0c941398272064a09dc13b032504de09b8192897312e40c944b18962064a0bcc1790325013e027819280a7014c0c94127824e064a062c0c50325047e08f819282ff05fc0c940bf817e064a02bc057032512ee25d8192821b04340c941238246064a092c125032504a60948192820f041c0c94105820a064a081c1030325048609081928217042c0c941098212064a2a4c6d90d890f1636c83c48a7f1b64314445b8e02116a29ec6f708b514ee37d845a8a731be422d45178dfa116a272c4e508b5142e29d845a86470c8c22d4325864a116a18dc31b08b50c6618c845a89cf139c22d45018a7e116a188c31108b50c5e18b845a89db187c22d444f889e116a190c32108b5138e285845a89c31af422d44df8d76116a26ec69b08b512de34e845a89031afc22d4435913a10d2228c70310990f9e34783e6838b0a640e243f18d1e0fc21ddc5cf077503f617e80fc82af09c40ab431d8b2e0c72046c0d70119111614d8776881f0bcc44a440b85f6102a1fec6950c190f96142857a81871a3c06143d7896e2c4a1c9c1bb07250ef617c84ec873710ac4cf41978376065a1b9c70912d1007e17d801e86bf02e41eb43558d86245a128c6c104a108060dd820082230a6c08841e3852a078a194c35f0f4d02ce22e80b2818f14d406342f580b218f215ec0590c6101d602c853c801b01d400642b79206145a15ac86700b221920d9cbe50cd226f436885db095904f609e8a3e81c3137422d40798d0210642b240618d46038427184448077) (ReplayFast.packedGroup 6 0x9c1b281bb0412028c2ff81d10aea20443b082c28093000c2ed834310f601640d5856d00920e7410f87810ede0f1a0e0c67708460f5c2a5404983821d840808141009200fc0088045116e000c2cb831f0e12152c16184228383000c2ed834310f6210c3c986d50cd224ca024c0030bb60d0c43d84ab00921cb43c283bc82830f34001403f807e0d0c43d80a104e206ac00182ad01ff1e4438f83c6807f0e3c1a1887b008a22dc01f82fd03ee02fc06283c3012b0a6c12f86c1038100fe04a80a1068621ec02288b700060dac17681410e121c0c153878b0f22244c38f803f05e218d406180fe85e32b4c001403f868621ec05082ed012a000c1e68141054e1e4439b871f0f261d843c589130b2e04042ed8019042e191401f856b06e9085e2cb863516d9050605082ed068621ec49182ed051622f41b58045116e052c00185db0dae17ec0a080c5042d0bb600183cd0b2e176c1a1887b0cd20a14454888f0d2e0b5c03a82d117090b5e1a1887b111e1a5c14288a90cde19a400183cd0202176c1688b850e06120419085870a7622e42628457143d0b462ff86050902060e1908538812b19942928045116e052c08080030bb60a2c45e834310f600440c1815705fa07dc24f83cf06e602fc062884107860e8414d8207008e025440b41838006199433680a10bb60d0c43d8183073a24920c1c6650cda011445b814b0202000c2ed828b117a0b44013807903050b46332866d008a22dc08080030bb60fe40c1c36b079a050409586d48283000c1e680a10bb60d0c43d849f054e1e4c4838761107e1a245f5857f117104ae39688428203000c2ed837d051622f41a1887b0022011445b8347072a0e6408085250cda19940a080a1029615941a6812b004e0fe421084b3095e0bf419b412b84e204aa0a0c0030bb60e3c1a1887b0022011445b8429084a0fe4565811d04e21b54422879503560d0c4f4887a823b0fec16b411b8d5a1ad449788a882030e641c88395068e000c2ed837d051622f41a1887b0022011445b88af10b6060c17e80ad081e22a408087bb108a0b0c1688420820302b43ca875903d60074153811b023a21240a0810085a30d0c43d82fd0006176c1c78045116e31cc5f584af16262b2c28789be83070e541a380030bb60a2c45e834310f6004402288b70306241c41f82d1084210942a584b3017e031463983c304e208b2168c7930ec20e44161c045116e0fdc45c86890005060e1a3828b117a060c149c34310f6004402288b708521084050814b018a085c0d582710559060e1c88395068e000c2ed838f051622f41a1887b0022011445b854b096601d456582930ff21094600868507d20fec1fb88b908aa060c16886af058631cc13882d78d321ea2161c45500ea016442187f70a12131416142d18006176c03a818307220e5402c8bdb098a132c161c88f06420b0c12d82e683070d0c43d8019115207dc35a828503050a4e1a1887b008a22dc05080bf018a049c41e83c3027e22a2145c0030bae15041a1887b0022011445b80590a5e2efc0dc8801107e20943bc88a90dbe055c17e827107ae2f7c240888f052a0c8412f87bd03320ba421c8baf012d097e1038111021a0bb2115c011008a22dc1e18901017e312207fc8b907ee15fa008c255008a22dc0018011117a175c4b880ff08ce0f4403a846306d2216c0d882af0eda208c0f6864103a217fc35484d2802303fc02288b704be08ac1e18011083a052c30d425f808a22dc231836901fe1454283888e845703fc02288b708ce000c02c835d0c360d0c0e1887b03ff130c39983c6802303fc28a84fb008a22dc23183690856127425f825f00b200441fd858105321a1c2e1853f09c2089c56584090bd6016420484270b7a26d20e5c0c50b2103fe02288b708c622e41b2800308ce072c55d8045116e118c45c80d906ca000c2ca85a708ce0f4403a844d115e216c3d887b50fba244c4128a630c6603fc2ff86410c8e176c18240ff8006011445b846707a201d422687b50fe624ec2ca84630b4e22e41b287b1122618cc3ee8a630f66246c3cb822b01ae03644478c6307ae22bc42d82d710361f140ba87530efa1e8428680ff0612131416188a9174e1ad416882d505160a4c0ff42d78f6a1fcc3d9891b00ea127c0bd8509174e1314161c4810642116a115c045116e118c45c8365000616542d3846707a201d411582a38c0e1ec43da8913104a15d411f86468457011445b846311720d940018abb08cd072e02288b708c622e41b280030b2a169c2338075089a0a8c1158607178e072a151c16d099a1f82115c045116e119c001859508c622e41b28ac31296216c4478045116e119c23188b90006318c1b2859507ae169c1e88075089a22bc4088843105618cc11588a909020a5419082a30bb619042ff82e91272116a151c379098e25ea115c0750d6a0a040bd84c71036124c4af41e587ee225c3e4419f88be06c42ce8707015a05c45e08a1101921d043a184a10ffe1fcc2e6815b17a1058e0b880c882bb111c0b183c4814f09c418e409d816a242c053898c808b11741a1887b016a168c45e809d0a6a19ec33a8525008a00640018059115e216c0cf81f705fa079403a849b07a203240ba822b04c2131428487f11216246c4c6841f092202cc48f815d06e606942e7883484570f4424d859701a2)) (q (ReplayFast.packedGroup 6 0x99441f82351002153201fc369004e13ec09d84d9100e07443ba834310f606c40c681ec8057000c45e85d7068e00ac024803f11521ad436a883f100204ee00185d7068621ec0c689f0807f00ac02488bd068e00fc1c2802700060d840c6800900f2175c27d84f518e603fe28585ad0a720256191832103c101e600185d70686200c43d4049868e00fc1c2834310f6004402288b705fa07dc138820b06c22e8419580c500621a1400382310c6e0b9a015c8bd068e00fc013843109f60d0c43d8011008a22dc00184170d0e01240ab81f704e2111414e820b0dde0f0c0158231031a099446c82591045012602288b7004e10c427d8347007e105c343804903c6223a024c003117a175c45486b50daa21143ca8283117a0d0c494887a807f0d0c43d8011008a22dc001867d0d5a1b042df84df115207dc3818285007e22f43a488450f2a22042478984807f000c3818027068621ec0088045116e15f40d0814b0a36123c51c40278022011445b8003009201e407f803f004e1ab451c87f909be123c1a389e506d620e441f859512ae1ed459584c5140a04ea01fc0ff00f20a2c45e834310f6004402288b7000600fc214842516de123c1fc8acb096a0ec42af858d07a20c9c3508396807f03fc03c803f051622f41a1887b0032004402288b7000622bc42d8347044e0dac4be8101012a1654247847b07a2281445c836509e6114c3d887b50546244c3f98633023b05cc2638508804f03fc024803f051622f41a1887b008a22dc00188af10b6009c08e836b028222e4447869702a5047607f807900920a2c45e8011008a22dc0018429084a123c46f811c82a7115c1b285970b6600641a3835d0d3e04ac45887b10f761ecc1f489010fba244c3ca8725015210bc0c4818b03d60a444dd8c3b1069050603c828b117a004402288b70d2a0fdc2238425116202641ae8152804f050401341538e8e0ff20a0c8450eea1e541a1887b1556012414588bd008a22dc00181a1054a0a0c45883fb078e1a62013c83f0f6a21143ba834310f62aac0018597051622f429a838b008a22dc1e38027018e15941a3888f0e8e22c41fb813b917204ae1b2845706ed03fe14588bd008a22dc00181b900f203fc60c88b906ca0044214835d084624041f48709012a089c2ad8347175628e43818b130b1a0d0c43d82c908ae0ddc3d887bb0fba1dd42e083c7098a028c15c853a81ff011445b801100f2000c38480950e060a2c45e834310f612d42a58acb0a6a137c1648757018e04743a38882812b12bc4be40798006016403c838b012a03fc3818b13025503fe00180950b2a01e4238838b0142012401f834310f60164457885b155603fc3c58791120e255c38f8737107e2f9408d812b89c20384130411b8d5e18145958ae702a60c1409d40ff80320ab41538aa70cda1efc5f283bb0c0220e40f38808814f1eec3d98795123602a40d982a6812b028402288b7012a04ac0e5409580060f5c1b583d100ea011445b807907f2052c024803f051622f41a1887b00320044457885b0a6e046c04a83470f9615942108a050b96123c45c86d108a6246c13b8bda812b01e402288b707f2000c1eb834310f60a2c45e85370f32165c050804900060f441a1887b08be2b341534079808a22dc0508049007e0a2c45e834310f6000c457885b00f216cc04a80bf018a0f0c053807501fe0d1c2ca83d108be0dec3dd87b30f2a246c55387aa81ff0d0c43d800300b207fc11640a7808a22dc04a80c5017e0f0c14588bd00f214d40a58049007e0d0c43d80190022000c457854b0b2a03fc2b2822d08422f2c2e583c707d222e405381ab0ed61db42bd8aea81ff000c14588bd0b2a011445b8095018a02fc1e180790b66052c050803f068621ec4578419111e1a5c3a38247041e26fc26f81d111521c0c41e878b0a5611cc52e4095851622f403c8535008a22dc0a58095068e0d7420c828b117a000c2ca836b01420d0c43d84850256024c04780ff06ca115c44783770d2e1eec4df8795106d03fe02288b7117225bc488409580060a2c45e834310f615943ab802680f3011445b814b01420a2c45e80111596089c04a80ff004e01e412e812b894601d40b1800281ff025400183430eae21ea04ac045116e0a2c45e834310f6000c05f80c509760f0c35080ff0525012614588bd068621ec02288b705fa07dc1388049017e03141e186a1012901261a1887b04e207dc17e828b117a004402288b700060704080812b1596089c25d8428807f0a2c45e834310f6004402288b700060e3c01f804905fa07dc13881c102022b2c095c0c70d820444480897e820312cc4be40498256000c2ed8049073a31cc41f87b50006165c0a0810108be0dea095c0030b2e050416b812b0ec208244228795068621ec02288b700060a9c34485d311710826095876100920e740a080030bb62fac36a86b5115208242c38689117108261a182c88257000c2cb82d700920e740a085db068621ec00c8811108620ac3c982088093050408080030092176c24f812b18e501260018597028204042ed834310f6006416b804907421cb44208791102220ac104cbeb0dae1b5458986650d6a22a415282170c8a0b4444740498006165c0248141007e0e3c14588bd068621ec00c8011008a22dc24784291832108c51c897d17560d7445c89011596) (ReplayFast.packedGroup 6 0xb1443985f70b1a228c17d85e3017209b40758283145e1e04240824d03cd02e6275854b08ce1474070816509ca2c4c439858d0a460b1417d85e3010607f41a3842908420da406286810cfa240405c801507ba012403285010a7108b6004822b03ee22242818009116a222407f811380b207dc0da82fb13d61e4448681f70bc606d44318a9f0225085e45682830902079a0d9c1f7037a085a089c1f7036a24c43c8871f176a218a07fc00909d607dc111854b01fe22240898317058a0cd4132869304f6270427288f509ee011428b851f0b3a12042ff83c9115a191417980eb1049044e00484eb01fe0b2c00484eb01fe152c23381e30a3a148c2728693022606ca111c009044608ae1a187d4844707dc0048889134a22ca10cc4df09dd078e24081e30595085e1a780828297052c08e8064823f047c032407d890201f2104c4810395064e2408323032507065898481037e07040f141ff85fa12a422e8a5283ef23dc47741e786220b9a091c3210f79047e24089af04060474172829d0246048408f87ed0dde08c2012c04f000e04cc0868109097a0ecc012820712d5009e08280268227152c01583dd02262e820f1cb1303c30c4429d833509ca1a4a0e5c29b04bd07062808184811b115c1b28019011a0a141f58595158e29543c58793092e129c2bd812f0fb220641a8887c837f0c4429c41b98e822f020d9c04906690646188853a831b0384022418b820a13a207fc5590a9603fc0df41838902145c29c84dd127105ce25d8057000d058e3b8810500c9055e0bf806482a70f444a7414b89020c940a0411d89020c8c08e4141820a0ba209fc317096e14e2065c1650a7502e6271850b09be032c26c404d893a02e41b44025809a0ec41d28025047504ee0e185eb0431049e2278538823b080c1734115803209240a6882e81ff0cac00340eb920e200454d40b982ca137429e4095836a23fa049c16509ba24b203ec4b7030501e602c8079057a23bc17a85cb091e03ac44482fb036a167c47f407980b2230c03e80eb11de01e4444407d80b2172c24785f1057a11ec23f84af0962237403e80eb111101f617f80b9081e22b41668793120e1f6441f8a770daa2384357831109ba14ea03cc059095e140a024c31b06320192022c4b7062e14ea01fc4e30cf6138426f8979093900be27084df156d00ae0278138804f04e411182e48023104403e40099186000e001802b004e011445b80090296186c45e834310f606c42eb80a1005e004401f82ad0f2224343a6866d031a069c38f879313ee123c5e588b915a6115c0f68a4501de09a413781430b1d00fe0158027008a22dc004814b0c3622f40c680030bae0284017834310f606c41554009805e00ac0088045116e000c02c88af10b61fe42148425091e1a141fb83f9117200244808191007e01d41e88453022a0c7c25d822d04be2b2c45e88a90b66175c35a809314562f6c1a58269051900fe0138045116e00ac008842507ee0da4004890107f210a45b787f9005e13ec1a1887b000612d4565803f117a1b7c381888f03ba16b201fc4fb00f1002602288b70056004421283f706d20fe45b78429004e13ec01f8115096a2b2c04a8003008a22dc008802700561fe4004803f009222a408a842507f210a425a8acb01fe00bc1a186df10f503fe27d870301fd045602288b70056004421283f711720fe4214848f005e009c1a1887b000622bc42d8075022a0f44229838f0762102445e85d7031a31cc41f88411086200439b87f7048605cc28481b10b9a131a024c045116e00ac008842507ee22e41fc83e90852123c0178027068621ec00c8003115e216c35a828500922b2c1c784b5076201d41e88a4f08a610244168841108622f429487370fee175c0c682430239012602288b70056004421283f706d22dbc01384fb0092025645e80798a2a25842044049868621ec14286b5008a22dc0158011084a0fa4214848f005e006400185d7031a1b5441c884500f224f43ca854305c500fe01f8045116e00ac00884290a9601d4247802f000601642ee86d70ace210201fc02b008a22dc0088429084a0fe425d8acb0a96000c03a802f068621ec06386df117900be015802709f60d0c43d8011008a22dc001815705fa07dc1388075005e1fe4214842516de0404222848f09760fdc4808acb0f8622e41b480c7117a06c41db87f70ff6142c01f84d8805f0d0c43d81f705fa00ac0138011008a22dc01780c5017e10841e184bb0966049c09f8aca807f1204342809505cd00be33e82fd03ee09c422280c5120100ae0158347068621ec02288b7000600fc45e85d7031a00bc24783ab159612cc25782fd00f231ca017c02b0022011445b8049005e0d644be8aca809300fc195834706c20eb41d1804902760d0c43d8011008a22dc17e81f704e208ac103825f0472052c5cc413b917a063404988a90006175c013834310f6004402288b703621b7c04187090e0619b428c84e51316223c0b2890106420392049c34310f60a1445e818d0006175c041c1b10105012601f88bd031a000c2eb8347068621ec0088045116e2eac04980a107860a6c454883d0f2224344f8402b805600fe01380110aa100ae0138431070a0d1c1a1887b0022011445b8003117a175c015848f00920d843e4832b031a00c401f85ff0a1617142de8b9309ea)))) (q (q (q (ReplayFast.packedGroup 6 0x436275802701ad03ee02586af03ee1c0c2eb86cf108a20fc3ca8801153e0aa2013c0270d2503b6003813700ae014c084810d156e06b400b40e183ee03840c8403b8076002205ecb3b01da206a035c67d07f2044201dc03b0456222201dc01f0076152c275806b017a0b1447a827b066a0c2c07bc65d07c2024428f40bd81fe01ae01d8019037a012c35781f70c5e175c38181b305e622b403580f70d6e00e630287fd100202f44ab882500722a9207bc01f06161ef4275854b058a16c407b8173035204da07bc01f06161ef4025811f040e162c2bb850705ca14fc1b4843f024a0794139823680d706cc17988ad00760a8400f806b018a02fc30a87a280d713ac2a5818b08ce0b2a01dc1f7036206f402586af003e0bf40d9803b056a02b4156878b0f261e44483879712ae27dc390871f121a20fc0a781ed03a208fc0da81db115a050c22b806b0956126407b8527160a074c0db85d101f60dfc55e82b281ef1264255828505fa07dc0d88019028e1b242a381a70a521da40eb406b81ee1f040b7806a828f012c35781f713de30a45fe814d0bc2051a0a1c0ad05fa07dc0d882ad0f2627dc00f8b3b0e9e03bc0a187c083b70c2c14a82c511ea26ac21981690c4e03a43398b1c836b0bf407f81b383ee012c38186de835b1b0408841038e1e040c4b6419384de25220c5ca390396001c214813700a6042419f411f817e047a0c3cbab12122f2a0aec0bf018a1e8a060ca7301070574220401f8106012c38181f70b3a0304004801f1331044e16280088183002406080d58faa2222060c083009607dc3818192812b031405f88eb068a1e1c00b4083830e083402586af03ee178c444808305f206d401d809503b61e44483871f121a20fc36a8499095606f40d38b5d03da29a43df82670eca075a04ac1f7018222aa041c18701060b1407f4083822622240fb82b50076061c0c581bd059606b4041866d050a222c456880706161dd406b826514d1020e17d85e3012a06d4041893306a60d2c3c587910e3e243459e81ed14d2222c5ae81a704ce19ac256858f026211d406a80a50e5106b617d85e3115607f440382850eea22b4534830b04ca035a0c5c1f700961c142cf801e8227222420281131112061c47a80ff035a101417d81f70bc606d40ef87910f0606cc456830b01ae062c132824283670a140d941df836a203c15641ad8302012a099c335020b0ba408286208097012c070c3430faa0022042c4dd09c2139c29d404b9112038417e804b010a07da091c12105c9047e062801681c307dc0708009009604cc1da859d0bae1c241f288ad02460b140e081ad0666047c45941c19046215c12541238412120416588dd052a073c09181c10296042455b817f002e03140b9413381c2002409988ad03be056616588f5096e09ec0ac413383ee06c400482e30f261d8409981df858a00a2099c0e10012012c16588f5096e0c5c13d81bd066a05e40bf806509da04fc33d84e105ea195c32983c909e2077c26c845f16bd03d61808311062e012419888ad145e013c179877904fa211407a87950dfe04ca11ac91b0ffe292a08fc31102f205fc08f41ad86220cd413282790c86052c2ff8679037d039e06980e713050386070804b0e1207dc136859d0bb206b40a940e180120834070415782f2055a0dfc481037d064e17d86de81c300240fb804b0326222407081f7037a08d2070c4e3048e22b42408311024e038447a424790ce178c2aa8907107e233c17d86b50daa13fc282849f09261e44486879313ee30cc4458c3b014a0cf2121c24d05c9064e004822b0325083616080fe83070c442408159066a19e440a817f05ce060c0b1820d0fcd064e004804b03ee22242c981930946102a0c9c593032608d603a801e8327164c2f182fb003e07f43848283050a00a447a88ad096e12040ac819304fe058a060c8070f2a0302116c0750ef10566240831103260cd429d815902ad085627185330d0d081614e827483830c8408682e88353043455b40ff914a03e602c88a281cb00ac5948006819713740654091809e00ac048800681af13ac19a40c38a22195a05cc4e309be142c29c407d896a2012025c00901ae2294160800901ae02e402588a5062e12dc0fb85e31112076c3c8890d177e03e447a844f024e01f428b84df09ca059443c862101ca0854032404b81ae03fc05c800903ee229425b8317058222244e082fd015a0ab43c589130096172c27b827b035207dc29384f106d6194c04985ff01862382025c009114a0b044e0888905fa02b41568791121a0c5c25b81f7177e03e447a804b035309ec093844f09c2195c1ed820481f307dc2ce88cb1112270417e80ad11fe0ab424c84ab0f221c7c48681a70b9a1e943b18ad3086e07b206bc0ff017200241638889058a16dc5898009058a0b1c44480ad05fa07dc0d882ad0f16215c3c8890d10e6163402c88a30bae0cb43a685cd0d6e1c740d383470cda19ac0e0848f093222b448a88331136035c07c872881ff002407f88dd0faa07dc0c8c9a5111103fe00482c7017200240fb888900b22c8445a81b10b3a175c28940eb8902064205cc009045603fc0fb8889036a02e446588670bc603840de801f0e16214c3b281a90f221c7c48681ed14d222ac0d3823f03ad038617d826d128902e60fb80ff036a08b400480591626) (ReplayFast.packedGroup 6 0x6401b88ad00da02b4054883d0e821db44258907107e012a036c1d701f60d1c10382a10052152c01d80a1017e20f403684070f2502ee0028867003215140eb87050176172c1048077007223d445682f30ef220e4422884112ae1e5439b8b33166a0b8c121c1eb077e1c5a05dc705000a1abc461854503ae081c475845f017623d41e8801f034206ec480868705c208ce08f81c5084e06b41a388ad06f6288c17141c5891e11fc25d8975156e1b04456401f87a20014433801903ae03ec1a3837b0f621eec3d9879512360dcc01b88ad05e60a14171883d17ca2ffc0d781a5003d00de0eb80fb0246040c10388eb0a8a00e401b8ab68177117c38280051186219c00c81d70c5e074c05d811103420d1c170805b115a0bcc14282e30f161e4c3c8879712ae1d8438f8b350492316c3e081f0825f04442bb87f50ddd01c614c83f7025e037c6308071013d067608b80c5128101b62a281d701f60cfc10081dd00d904be1c384b3017e07144a0409b83ae090c227822300210156080846d07ee075c27084b309ce1c34213848d00aa04bc04d8107067e1a4c0ce8232849b098c06ac25501aa230a125c4df02bd00063c48000827704ec000424786920002008c0110001090e1588000847f097400040c7818e000211ac94d0001037606e8000846315bc000405580aa0002002c0050001089e1c98000817702ec0004201840200020e1c1c30001088e15e8000841b1a6400042098af20002103c3e30001080e1cd8000832f065c00041bb837600020fec409000107de4c7800083cb216400041df8cbe0002043c8d70001007e00f808683b716ac00041d7885600020e9c4110001071e2d28000838315f400041bd8b5e00020dbc515000106d62c28000836716e400041b18c3600020d6c947000106a63748000834f10b4000419f934200020c8ca1b000106363ad800083171004000417f955a00020bcc4130001057e113800082bb1a340004151936600020a7c6a10001051e4d68000828717b400041318ac60002097c557000104a61ad8000824b17ac000412386ae0002090c55b0001045e1ae80008223157c00041038ac2000207dc5650001038629b8000817b14d400040778be20002038c15f078901b6051853f09b101ae270818c80972ccc17b8477119a12ac2e780bd0f4a045c072815101e100ee49a84eb026e001c04b8053009e19742c586e30532040a01cc3f90bbd00de000842b07c60e4c12886e9120210ec3434029800210442f8827b01ba194a00fc5410003007c465834300022c0a00fc01f00120b04444800183ee06c4000803b05c2012a00fc01f1112012c000803b03ee215c0cf80fe803f0d0c45240018012000446582c511210006014803b009607dc3578705006e088c1608001111206c44ba801f0bae264435b401f915a048c111400183ee00dc2c9804b0d1600ec38286af00520b0444480010bae1adc1f28038800307dc01482c1111206c401b85930076012c382800100da0bcc45682c5003e0b0401d804b11ea071c17a805a80030ad400f80290582222401d849f092607dc01b859300961a2c29387050d5e172c2e886cd00020484456400183ee1efc08887910e3e1e4c3fb878b12ae1e5c1bf877b0e2a06c4070803b003e012c59a8285049204bc40d800107ea132c0f8845500e1016e18587bd00d500de014807700b600ec02587050d5e07dc01482c1111200640d88975024a175c2ce80fb0d9e08d405280b1107e1db4411884b100200dc55281a70c1204c40f64125915a048e00f82c10076012c09185cb0c3a01640e382f48247007c090c30b0f7a0b14035c10d11ea01ac13d811f040e0b94092823680b700ec22f805a80ef03844a8405b837a00ec01481f7058222240d8812100b621444258775006e092a02dc1f70242175c01482c1111206c400c81bd0076012c382805b0c06173462b880109f2162202dc02903ee0b04444803b00961c1409083e50032127c24986af0e2a1e740918a61049e0c1c02d816d03ee06c401d804b0e0a0abc03b41238076127c24987bf0f5a00a40fb804b0362132c1b382c50076012c433815b111904860fb801f00520b0444481b1037a00ec24f84930a8a012c38286af056a048403682f3115a0a5418581230a52151c40387250eea07c40f6823f03a20afc06981cd01e205b43e04123856a07dc0d8801900961c543e287bf0e761eb4091861110a2212c3ca87ff034e151c37a8a98824700ec02581f70996133c27c84fd06ce0de43dd87950e4a30ac5a74121856a00ec24f849303ee012c2e886cd02421efc08884cb09f21eb43c983670ec20de2090c0190076127c249804b0e0a1abc0fb85d10d9a1efc3088847022306c416c8928811709ec076806b07e6082c11b804f02520b7a035c0ed02e612cc55b402980d632140fb859300961a2c293803b0e0a1abc0d8802910ae175c0e083e50c0a1d344ac8aa480d73214045806b005104360bc817f0d260c3c0328203024608da035c03b00961c1400f81f707ca22b442b861502ba0434247806b02f205fc3498065061e080c17281210212266c118410d83ee00ec418804a80d7007c09b80070212014c19586e300d6109a045c0e111310006000808b075d03963b1872b04de15c201dc03b044500ae275810d065e0c3c027802b01ca001c16e802d0461)) (q (ReplayFast.packedGroup 6 0x222400f82fb114a06ac00288dd1196219c407845d162e27ac3c587930f221e5c4fb87d90e3e1e0c11480ef001e2b5c06988f503a600c43578039005200dc0f48301061600b445685e5050a1cc201cc2fb13d61e4c3ec84a90ad228cc4ad85d50e7a036a01bc8a510ce001401481e903a21c3c01688eb0b9608c2016c21d043e0914034881e8053099c13540259112007c00288dd11d20604384802911e9007e00f88c280470bcc35a8285003202ac3cb89570046053416a86e714fe241c23c883f126d007e01280051112229446e88cb0a8a203c22e802d062e007c03588f501722adc1c7803705fa12a41af895b0e8208a44ff80ef02d2004445689b1081e0fb41f585cf1352036a01bc8a500d60c5c05c8ab7097200e2016c8a5000a237422e8889101e0094357802d06020c2c32e88ad00ce0a141798b27148a1e2c3c9879713ee1f6416982d5045203bc0078089006e12a43528a33016600d40fd833a806f1d2c0bb402d800a237422e888903ae00b4224870311ea074c0a3402d8d5e001446e845d1112229440780250032232c43384eb004e22b414282f3164e1e2c3c98791120e1e5c4ab89f70fb21c7c41f8229001e00b45be803704921de425288f50b9e16843d280e4805b1c0c06b827b11e9009e27580490f7a082455b84b900ae04e4013802d01d9009600288dd0936222445288c3101e00ec456830b0f7a011c00f848111ea1c2406481ff02d201240128ab6808f222446188a5007622b418587bd052a001440788dd08b2126c2a281d7019a1c14224804904122adc0868057048e1d043b680ef01a6162c15f81d1009a04a41d58047067d013608880fb0b1a0b6a012c30b052a189c0e7814102c6042434980250276033a025c30b026500ee461800511ba043c0b08709003e23d2005c15d001500e627588a5062e151400280d7002209cc13c803b007211ac0228517007a19fc33e82bf0a9e112a016c23b005a04240674049852a0c2c0314047821204e201fc185002100ee275851d007313ac27280910d26012406b4021800a075c010403783a609ec03b833514ea194a018c03103ae113c043803e8063138c0eb844f009900a6271800503ae113c0e9849d010e0da401f81910a7a139c1114021837605fa00fc44f03a601dc13d8652802f111c04c85f2802312040f04005800a000c162800509f606dc0eb80110d560ca42da849d0b0212fc081813102f216f40cd815f09c20852008c005036e13ec0eb80170022007c2de84c0803f06dc27d805903ae17e44da8123152e06c41b485b4802300440024017800a06dc27d887300ea075c00881250286007c00b81a90d8606c44bc85b4803f0d0c0088b03145e22b42e581b709f621cc00c80ff045a0bcc41c88451082215c448879712ae1e5439b85a1049205341218072802f005c27d81b703ae11142c0834106aa25e200bc117038606c2008c1b709f6075c43b81c0800b0084126854501aa230c00882fb0356001400f85cb007609b400b8ad6803f00140d582fb054200c447a8ad70bba09b400bc76d0efe240c10e893313ea07cc10b400583560c5c0028545002e172c014801f11e900a60e9809b09c2049a00bc1ab000a117c00b88f50bba007e136870902a50046010824d11860c5c002854503ae004403582090172081c55b815f11d612d40a780fb00521a1c213838103421204050808f115a299446982be8023093446180210a8a075c00888f50e12007c2e5820907f200e427088ad0d0e1de44758845022e070c3ca8131107a02840568054803f004447a8709000a15140eb820711d6117c1e880290d0e1ab40178481003e053c45681a104660bcc1084011889e01dc101801080530fe4480814f03ba06ec05180148043232c126854501aa230c357802905f606ac01080370b9600ec381825704da028405689810a9613ac0238006807706ac00281d711ea01e40e9822307f21e644f487910e3e07b40e884c9097e192c1b484610f1d00de17d88c3054200c447a85dd0e06273c56b403183ae074c06e812f036900860d582fb000a1abc43380190a8a075c38280310b96273441c88451082255c3ca87750e6e27d415281eb055a22b414380b10072088c30e8021025a2a92018c2fb000a117c00b863f11e9005e0d58005054215140eb81d3036a04443fa83470062005c0d981dd06c60da40fb837707ee1e643dd879513d100a6126800501aa230c43382a10a8a075c05d802911ea1c0c01b85cb04120fe401c8799115a0bcc3bc8839108a21043cb89570f2a1cdc1718193035e069408a403781aa0a84461824d017600a447a8703000a1abc00c8545080a075c10388eb0076113422b88e118da174c3868037034206ec00b824f061a22b4262883d0f721e2c3c889570e3e16ec37240378542230c05d802911ea1c0c00288670032075c07d8037115a0bcc142883d14ba1e2c3c88907091e1e5c4ab871f107e28e4599814d0ef22f9407285db0f4a11c45fe815f0b8e025201dc24d03ae081c47580d50542230c05d802911ea1c0c00288670032151403681a10376240400b824f115a0b8c4ba878b0f261e44483848f12ae27dc38f883f0096047c01d424f8d0e00144338039061606a43f484b5084e2aa408f82bf015207442f3406d849a075c10388eb01aa0a8446180bb005223d4381800510ce) (ReplayFast.packedGroup 6 0x10c470836508ae00cc0d582cd14121e4c3c8816b02de1d8438f812b06f207b41c881d50e4500ce001845706ca0bf4056801900ee09ec12088ad050a20f4522878b0f2605ac0b789130ec204ac1bc83c90722195c39185ff0065010e001800b06d61a8c23083f71222018431082bb066900a626d822307ee1a8c063820d11d6121407d81a7126a170c0614015800622242cc88670016005446e880f08ba010c17d81ab141227ac3c9879113ee1c7c114802903e1010e47a800b00ee09ec021802706260c5432e83e1009e188c11b85c50be9005600188f50b32232c433801511c20d9422b804505f606ac0238a09055a1e4c3c889f70ec21c7c077888703da03641ef4047800606ac22b83650a9613ac0508047115a27d43c587930f22063c3b0871f0dea04ac1bc8b3d0f9a0e441ec4047852a06b402540458a9613ac47a8043008a03da00ac0030a9613ac47a836b0d4611841fb8915126a08bc0c3852300fa018408f84db07c2019431081d9002a088c10786190242194a010c0210005010e13d80d6807b024c0b280cb015e19f414f402f95ca18cc02883b8803f05740a78173017e0e0200dc00306d611841fb854b047e07d4129815100de136c496822f0ce615ca005c003005e1654444801b0e120b2c00585dd003b09b40d581528017000c1e8845f0e12007c31783a9096e232c433800b115a0a14179801d10861e4c01dc17b17ca07ac11e82a4803b000c384810f11ba1ad4179828507a2117c00f862f07521654465886706d627dc3b087f706f62f741a388e118da00ec41c884510821e5c3ca8737007a0a9441e801d17ce069407381cd105d00ee3bc8a3f0b96123c026811f1281007e07e87f11275002e00184b7062e120414a80490332189c3de89af003e05040a5800b01be055c349804f00860e0403f402f9112006c22f82cb062e00bc17e84a3015a05c45e08a450e820a0c1428755115a046424087d0805f000c165859911ea222422f88cb10ce006c01782fb007606ac45682e3050a1ad43c587930f22241c3cb89f70e3e20fc59e81f104ce00f438d805d0f3e0c2416981f904361b5424f84930f8900f60b68145029203c2017c2cb00360c5c47a888908be01dc13d833502b205a40ab88ad09da0a14179813f0cae291401780a1101e0e941d1894080770c5c2408183052a041200dc003003600f430288890d5e1c142ca83d10076318c470862f093610141b5846f101e02dc52e88ad05960c2c02486a30752077c041403d803622240c088f500ee006c24d87051112101440780b714ba22b408682410595006e46e8003003618bc1d48595059622246318c6d03de000c30286af0e0e0f4401d8c6311c200f42e58209170a0124112403d80061a8c1b5804d008e12ec259803d0181006e444801b0512000c165868b10ce232c357870505f6117c2cc805b01420294058805508da23841b284cb101a2354307860b00ae123c4af896507960f4c1b6405780060d94211894100ae0fa41a3818914b20f2c41a405583560bec38283f70d46015424784bb0966071428d801305061a1a02ac3f710ce232c357870508be016c050804700aa08d202dc00303560bec1568a090f22241c0ba816d0e3e20fc0f6821303aa1c6a02ac0030356117c17d87051196219c3458941035a0d1c456828513ea25d43c58793120e124c24f879712ae1d8441f8249029a316c58d881a808f047c023401b803623d201ec0130836044200dc003059622243828599003603f40dc401b8006117c38286af1196219c03b827b00b622b4179803d08da23841b284cb0102015402b848f147e29744ba895f12ca211400d81a507a605b43ca882e80af06741294055800603840dd814f02a203ec55b8347020204ac05082ef0f7500f6001836b0d4600f408f8047097612cc02a8ab6807b1a8c1fb807704f6038414b8227037608d40a88201047615240ab804f0916120c32e8065007a059a02ac013018e01c41c4404d81c206ec081404780061a8c1fb836b033a250437181230d3e01c406f8c610026121c04f404580ee0434113811f011500ee2ee82fb170900de0c2833300f500c601f84810c4d009e185802680430c5c06b82730d26139402282190a2d007e00181cf012e0662009c67b0d0602f40d140059272096c1724003803e000c00f82c7003e0b14002801f002606dc0ed81bd06c622fc010801f036e00140de88bf16060bf4016c22116050086009801f00b2001446d8075094605c43a840138026044c00f4013803e004c00182c7003d004e00f800503ca007c581800503b60d8c0098021160601d44744021803e0164002889311b5004e00f800300422c0c009801f09f606dc355800508d2076c21e80eb05d5004e002801f000600840ed836309f606dc3558469160601640eb88db00ea2aec3dd87950026070c0e0818d0b9603d40424013800a007c5818003038e004c0d083a700e5008600f8075004200b400f88e916050086016801f00ea007c0018b03016a1abc01288ad0026070c0d88c650381004e00f81b7002600840928057070207f40868109075604e2016c0051131009624d8a5c8027007c0db81d700260a7414d83410b01004e00f84fb03ae009413a83550025009600f81b703ae009436086c3032e25e42c04025803e13ec0e584d6803f230c3ea88c3004a))) (q (q (ReplayFast.packedGroup 5 0x8c5be852d0606129440d40158006004c38186af00022c0c00582c509d6003423288571122226400787eb05022df4055848f12ae2cb428e400f80020b14167802b0c2a12e42588af90286081410587a3041a014c11c400d8006000402c800b08ce001c162801316060dac00180ad08ce165430280190e060bf400688571122226c054836508ae202c3b687b31046212c31984d117ba0f3408d400d8d5e006434a8a0507ee13145e786e508063062003c4eb0a961474291800d000e04e405f80c5026a094c0c581ca80170004009800b058a000c22f8001160616541e887070c0a0064357800f11320ce424d80d10fde173c42b800308be18140ad809d10462172009c001058a03e4000400b80020b14001800100b20dac005899c801f000c35783730bb6210439b8bde80171a541fb846301822f3c21140018006002c00088891196219c1b5800f0c5e0b2c18b84b700d60ea400980ad0eae082417e8015115a0a1441e878b0f2627dc3b0801f11ba1174046803d11c1007e0018913015a165400c88cb10ce024c470836508ae29140b5816f0c660144344812b0e360f341a387c5022214941f84015896e00c2009c62f00422b5c13681ab05f617743b6877f12062bac10e89f5126627ac156848f03e622b414188dd014206b40f3400f8006000444488cb10ce002c16580150026166405682fd11ba11740ff84a906be1c2c4ad87410eda214c42a82291676316439781d503d9000600188890596232c433800b001e1c0c00d800111ba203c0ff845d004e22b4179883d14ba0adc1c68907094a1db4411884b107e2f9408d400180061c0c30286af0b320064465886706d60004054880b0f66212c37284c50c9223841b28457005e1a2200dc00305f60c72000c00309d6101431783a90e06166446588670036238422b84d1003e028405f811f018a00040dd8131032e0d1c024812b115a0bcc053401f803e152c20288cb000e03b409b804f00a622b44758029156e16cc0cf813d03420652014c10b020e0e1c1008064803711841fb801b00c21a4a007c003059622242cc88cb10ce002c47a8015015a004c46e845d06be1d0411480ef005206ac16680390f261f640074029800602b41af874101e605a459d80ef0452202c17e84a912b600641208033115a00d44d8860f03aa1032009c0031112005417e80ad11ea0dac0218169002606ac1668a090f26113422b89f711c203a435188ec8027000c005817d0c4205a444480ad06d601dc00988e108ae29145048285034200dc45640138d4611841fb822f122208fc26d80df156e004c01440438006222400a82fd015a23d4005859910ce) (ReplayFast.packedGroup 4 0xbf407587eb145e20f4522879302d21d8414783c90d1100360018001000a002c1b5846502ca15fc221867d07fe032c18d80e2800f00040098007001a003c00a82c5000100560018b0305f617742ca80190356224444d836508ae2b5c3b5876d0ee61f74489890315d61d8431989eb0081003e001800d09d60004005805906d611940b2857f058a0f0422183ff00be038a006c00100ea2c0c0038013000617742ca801c800f000c003800100160b1400284eb001a2c0c0f18a2f0fd6004c2ca80030502006444c88911136117405a83eb158e26c43c584a50af5001e002800100b2119c003400d80060004005805906d611940b2857f0782110c1ff827902a9001600082c500262c0c03a800d000a1fac517828100060f4422f88571122226c5ee87bb0f661e5448d803a800b000c000800b16260164002400d80020b1400688b30006117c00983d1000201d40058b131606016405a849b005a00943f58481037e03ac12d84c503ce142434182470fe1001618881bf000a03aa006c0030002002c589836b08c628141fb836f09ce005c12581a68017002c009800100362c0a005c0130e060004581800d001607fc45a400b80060004581800b058a0034009860500321abc381801510ae224444c889b001e117405a81c907d62b9426887eb0c4a)) (q (ReplayFast.packedGroup 2 0x1c002800d00b2228c2ca889b06ca0bf400c80ad0eae115c448800b0fd628bc41e8a450f161e4c0b787dd12261d843ec80510c661a241e685a9086a119c262800e801700045818007015a0bf4002800b1626004401f8169023a0a0c522400f80060004581800b000e0014006805911462c4c44d8457015a) (ReplayFast.packedGroup 0 0x4822b00020b1400180011606))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h20 h27 h32 h36 h58 h60 h62 h92 h94 h100 h122 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u36 (R u20 (R u12 Z161 12) 20) 36)
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u84 := (R u20 Z970 20)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3778,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1050,(R u121 Z2109 121),Z2807⟩,⟨⟨Z387,Z4027,Z387,Z387⟩,(R Z1229 u84 84),(R u101 Z2311 101),(R u121 Z2942 121)⟩,⟨(R Z625 u5 5),Z1553,Z2449,Z3263⟩,⟨Z799,(R u101 Z1890 101),Z2641,Z3530⟩⟩,⟨⟨⟨(R Z61 u4 4),Z3826,(R Z61 u4 4),(R Z61 u4 4)⟩,Z1103,(R Z2164 u122 122),Z2843⟩,⟨⟨Z440,(R Z4045 u27 27),Z440,Z440⟩,Z1288,Z2344,(R u121 Z3040 121)⟩,⟨Z680,Z1592,(R Z2486 u128 128),Z3337⟩,⟨Z864,Z1931,(R u36 (R u20 Z2666 20) 36),Z3612⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3877,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1137 7),Z2217,Z2880⟩,⟨⟨Z476,(R Z4075 u32 32),Z476,Z476⟩,(R u92 Z1421 92),(R Z2379 u126 126),(R u121 Z3149 121)⟩,⟨(R u7 Z707 7),(R u101 (R u65 Z1698 65) 101),Z2541,Z3433⟩,⟨Z908,(R u101 (R u71 Z1988 71) 101),(R u101 Z2736 101),Z3666⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3920,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1175 71),Z2250,(R u57 Z2921 57)⟩,⟨⟨Z538,(R Z4144 u60 60),Z538,Z538⟩,Z1489,Z2414,Z3228⟩,⟨(R u71 Z748 71),(R Z1761 u100 100),(R Z2589 u122 122),Z3477⟩,⟨(R Z964 u84 84),Z2057,(R u62 Z2770 62),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3784,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1056,(R Z2140 u58 58),Z2815⟩,⟨⟨(R u1 Z398 1),(R Z4031 u60 60),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u57 Z1245 57),(R u101 Z2320 101),Z2999⟩,⟨Z631,(R (R Z1578 u27 27) u32 32),Z2456,(R u62 Z3278 62)⟩,⟨Z811,(R u101 Z1899 101),Z2645,Z3551⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1109,(R Z2169 u122 122),Z2856⟩,⟨⟨Z446,(R Z4050 u32 32),Z446,Z446⟩,(R (R Z1312 u28 28) u58 58),(R u62 Z2348 62),(R u92 Z3098 92)⟩,⟨Z687,Z1598,(R u57 Z2493 57),Z3382⟩,⟨Z869,(R u101 Z1935 101),Z2684,Z3635⟩⟩,⟨⟨⟨Z267,Z3881,Z267,Z267⟩,(R u7 Z1145 7),Z2221,Z2885⟩,⟨⟨Z486,Z4095,Z486,Z486⟩,(R u92 (R (R Z1441 u76 76) u84 84) 92),Z2385,(R u62 Z3172 62)⟩,⟨(R u7 Z716 7),(R u36 Z1723 36),(R Z2565 u58 58),Z3439⟩,⟨(R Z912 u84 84),Z2011,Z2748,Z3677⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z3934 u60 60),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u20 Z1189 20),(R (R Z2271 u76 76) u100 100),(R u57 Z2925 57)⟩,⟨⟨(R (R u12 (R Z567 u4 4) 12) u28 28),Z4152,(R (R u12 (R Z567 u4 4) 12) u28 28),(R (R u12 (R Z567 u4 4) 12) u28 28)⟩,(R Z1496 u94 94),Z2424,Z3234⟩,⟨Z758,(R Z1813 u100 100),Z2594,Z3506⟩,⟨(R (R u20 (R Z991 u4 4) 20) u28 28),Z2064,Z2780,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3791,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1067,Z2144,Z2829⟩,⟨⟨(R u65 Z418 65),(R Z4036 u27 27),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u121 Z1270 121),Z2330,(R u121 Z3026 121)⟩,⟨(R Z647 u69 69),Z1583,Z2463,Z3321⟩,⟨(R u65 Z840 65),(R u37 Z1906 37),(R u36 Z2650 36),Z3568⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1123 u94 94),Z2193,Z2862⟩,⟨⟨(R u12 Z454 12),(R Z4066 u32 32),(R u12 Z454 12),(R u12 Z454 12)⟩,Z1322,Z2359,(R u62 (R u57 Z3110 57) 62)⟩,⟨Z696,(R u92 Z1638 92),Z2511,Z3388⟩,⟨(R u20 Z879 20),(R u101 Z1939 101),(R (R Z2699 u84 84) u100 100),Z3652⟩⟩,⟨⟨⟨Z288,Z3886,Z288,Z288⟩,(R u71 Z1161 71),(R u12 Z2227 12),(R Z2906 u128 128)⟩,⟨⟨(R Z492 u76 76),(R Z4126 u60 60),(R Z492 u76 76),(R Z492 u76 76)⟩,Z1468,Z2394,(R u62 (R Z3180 u58 58) 62)⟩,⟨(R u7 Z723 7),(R u36 Z1727 36),Z2571,Z3446⟩,⟨Z917,(R u36 Z2028 36),(R u62 Z2758 62),Z3707⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z3977 u60 60),(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1206 u32 32),Z2276,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R (R u12 (R Z571 u4 4) 12) u28 28),Z4158,(R (R u12 (R Z571 u4 4) 12) u28 28),(R (R u12 (R Z571 u4 4) 12) u28 28)⟩,Z1505,Z2433,Z3251⟩,⟨(R u12 Z771 12),(R u36 Z1839 36),Z2616,Z3512⟩,⟨(R (R u20 (R Z996 u4 4) 20) u28 28),(R u57 Z2076 57),Z2792,Z3759⟩⟩⟩,⟨⟨⟨⟨Z35,Z3820,Z35,Z35⟩,Z1076,Z2152,Z2836⟩,⟨⟨(R u65 Z427 65),(R Z4041 u27 27),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u121 Z1277 121),(R u62 Z2339 62),(R u121 Z3036 121)⟩,⟨Z675,Z1588,(R Z2482 u128 128),Z3327⟩,⟨(R u65 Z849 65),(R u37 Z1912 37),(R u36 (R u20 Z2657 20) 36),Z3593⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3873,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1127 u94 94),Z2198,Z2873⟩,⟨⟨Z459,(R Z4071 u32 32),Z459,Z459⟩,(R u92 Z1372 92),Z2370,(R u57 Z3118 57)⟩,⟨(R Z702 u94 94),(R u37 (R u1 Z1672 1) 37),(R u121 Z2525 121),Z3424⟩,⟨Z895,(R u37 (R u7 Z1962 7) 37),(R u37 Z2716 37),Z3658⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z3906 u27 27),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1169 71),(R u36 Z2234 36),(R Z2910 u128 128)⟩,⟨⟨(R u12 Z500 12),Z4135,(R u12 Z500 12),(R u12 Z500 12)⟩,Z1472,Z2406,Z3211⟩,⟨(R u71 Z740 71),Z1756,Z2580,Z3458⟩,⟨Z954,Z2035,Z2766,Z3713⟩⟩,⟨⟨⟨(R u71 Z368 71),(R Z4017 u27 27),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1222,(R u37 Z2291 37),(R u121 Z2938 121)⟩,⟨⟨Z605,(R Z4166 u60 60),Z605,Z605⟩,Z1517,Z2437,(R Z3259 u128 128)⟩,⟨Z787,(R u36 (R Z1843 u4 4) 36),Z2627,Z3521⟩,⟨Z1032,(R u121 Z2096 121),(R Z2803 u126 126),Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3780,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1051,Z2112,Z2808⟩,⟨⟨(R u1 Z389 1),Z4028,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1235,(R u101 Z2313 101),(R u121 Z2943 121)⟩,⟨Z626,Z1568,Z2450,(R u62 Z3266 62)⟩,⟨Z800,(R u101 Z1891 101),Z2642,Z3531⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3827,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1105,(R Z2166 u122 122),Z2850⟩,⟨⟨(R u12 Z441 12),(R Z4046 u27 27),(R u12 Z441 12),(R u12 Z441 12)⟩,Z1305,(R u62 Z2345 62),(R u121 Z3041 121)⟩,⟨Z682,Z1594,(R Z2487 u128 128),Z3338⟩,⟨(R u20 Z865 20),(R u101 Z1932 101),Z2674,Z3613⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3878,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,(R u7 Z1139 7),Z2218,Z2881⟩,⟨⟨Z483,(R (R Z4076 u32 32) u60 60),Z483,Z483⟩,(R u92 Z1424 92),(R Z2381 u126 126),(R u121 Z3150 121)⟩,⟨(R u7 Z710 7),(R u101 (R u65 Z1703 65) 101),Z2551,Z3434⟩,⟨Z909,(R u101 (R u71 Z1997 71) 101),(R u101 Z2740 101),Z3668⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3921,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1177,Z2252,(R u57 Z2922 57)⟩,⟨⟨(R Z540 u76 76),Z4147,(R Z540 u76 76),(R Z540 u76 76)⟩,Z1493,Z2415,Z3229⟩,⟨(R u71 Z749 71),Z1765,(R Z2591 u122 122),Z3500⟩,⟨(R Z966 u84 84),(R Z2058 u100 100),(R u62 Z2771 62),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3786,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1058,(R Z2141 u58 58),Z2817⟩,⟨⟨(R u1 Z405 1),Z4033,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u57 Z1253 57),(R u101 Z2322 101),(R u57 Z3010 57)⟩,⟨Z632,Z1580,Z2458,(R (R Z3289 u32 32) u60 60)⟩,⟨(R u1 Z814 1),(R u101 Z1901 101),Z2646,Z3563⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3831,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1112,Z2170,Z2857⟩,⟨⟨Z450,Z4056,Z450,Z450⟩,(R Z1313 u58 58),(R u62 Z2349 62),(R (R Z3099 u122 122) u128 128)⟩,⟨Z689,Z1604,(R u57 Z2497 57),Z3384⟩,⟨(R u20 Z875 20),(R u101 Z1936 101),(R (R Z2696 u84 84) u100 100),Z3644⟩⟩,⟨⟨⟨Z284,Z3882,Z284,Z284⟩,(R u7 Z1146 7),Z2222,Z2888⟩,⟨⟨(R Z487 u76 76),(R Z4097 u60 60),(R Z487 u76 76),(R Z487 u76 76)⟩,(R u92 (R (R Z1444 u76 76) u84 84) 92),Z2388,(R u62 Z3174 62)⟩,⟨(R u7 Z719 7),(R u36 Z1724 36),(R Z2566 u58 58),Z3441⟩,⟨(R Z914 u84 84),(R u36 Z2022 36),Z2753,Z3689⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3938,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u20 Z1194 20),(R (R Z2273 u76 76) u100 100),(R u57 Z2926 57)⟩,⟨⟨(R u12 (R Z568 u4 4) 12),Z4153,(R u12 (R Z568 u4 4) 12),(R u12 (R Z568 u4 4) 12)⟩,(R Z1497 u94 94),Z2427,Z3235⟩,⟨(R u12 Z759 12),(R Z1814 u100 100),Z2613,Z3508⟩,⟨(R (R u20 Z992 20) u28 28),(R u57 Z2067 57),Z2783,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3792,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1072 u69 69),Z2145,Z2830⟩,⟨⟨(R u65 Z421 65),(R Z4037 u27 27),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u121 Z1271 121),(R u62 Z2332 62),(R u121 Z3027 121)⟩,⟨(R Z651 u69 69),Z1584,Z2466,Z3322⟩,⟨(R u65 Z843 65),(R u37 Z1907 37),(R u20 Z2651 20),Z3569⟩⟩,⟨⟨⟨Z87,Z3861,Z87,Z87⟩,(R Z1124 u94 94),Z2194,Z2863⟩,⟨⟨(R u12 Z455 12),(R Z4068 u32 32),(R u12 Z455 12),(R u12 Z455 12)⟩,(R u92 Z1328 92),Z2362,(R u62 (R u57 Z3111 57) 62)⟩,⟨(R Z699 u94 94),(R u92 Z1649 92),(R u121 Z2516 121),Z3390⟩,⟨Z881,(R u101 Z1940 101),Z2700,Z3653⟩⟩,⟨⟨⟨Z290,Z3889,Z290,Z290⟩,(R u71 Z1163 71),(R u36 Z2228 36),(R Z2907 u128 128)⟩,⟨⟨Z493,(R Z4127 u60 60),Z493,Z493⟩,Z1469,Z2395,(R u62 (R Z3181 u58 58) 62)⟩,⟨(R u7 Z725 7),(R u36 Z1728 36),Z2573,Z3449⟩,⟨(R u20 Z921 20),(R u36 Z2029 36),Z2760,Z3708⟩⟩,⟨⟨⟨(R u71 Z362 71),(R Z4000 u27 27),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1210,(R u37 Z2278 37),(R u121 Z2935 121)⟩,⟨⟨(R (R u12 (R Z572 u4 4) 12) u28 28),(R Z4159 u60 60),(R (R u12 (R Z572 u4 4) 12) u28 28),(R (R u12 (R Z572 u4 4) 12) u28 28)⟩,(R u62 Z1507 62),Z2434,Z3253⟩,⟨Z773,(R u36 (R Z1840 u4 4) 36),Z2618,Z3514⟩,⟨Z1023,(R u57 Z2080 57),Z2795,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3821,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1080,Z2154,Z2837⟩,⟨⟨(R u65 Z430 65),(R Z4042 u27 27),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u121 Z1279 121),(R u62 Z2341 62),(R u121 Z3037 121)⟩,⟨Z677,Z1589,Z2483,Z3328⟩,⟨(R u65 Z851 65),(R u37 Z1913 37),(R u36 Z2659 36),Z3608⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3874,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1128 u94 94),Z2200,Z2874⟩,⟨⟨Z460,(R Z4072 u32 32),Z460,Z460⟩,(R u92 Z1373 92),Z2373,(R u121 Z3142 121)⟩,⟨(R Z703 u94 94),(R u37 (R u1 Z1677 1) 37),(R u121 Z2529 121),Z3427⟩,⟨Z897,(R u37 (R u7 Z1971 7) 37),Z2722,Z3660⟩⟩,⟨⟨⟨(R u7 Z311 7),(R Z3909 u32 32),(R u7 Z311 7),(R u7 Z311 7)⟩,(R u71 Z1171 71),(R u12 Z2236 12),(R Z2911 u128 128)⟩,⟨⟨(R Z519 u27 27),Z4136,(R Z519 u27 27),(R Z519 u27 27)⟩,Z1485,Z2409,Z3218⟩,⟨(R u71 Z742 71),Z1757,Z2583,Z3469⟩,⟨Z956,Z2051,(R u62 Z2767 62),Z3715⟩⟩,⟨⟨⟨(R u71 Z369 71),(R Z4019 u32 32),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1223,(R u101 Z2304 101),(R u121 Z2939 121)⟩,⟨Z609,(R u62 Z1518 62),Z2438,(R Z3260 u128 128)⟩,⟨Z788,(R u36 (R Z1844 u4 4) 36),Z2630,Z3524⟩,⟨Z1034,(R u121 Z2100 121),(R Z2804 u126 126),Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3782,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1053,Z2117,Z2811⟩,⟨⟨(R u1 Z392 1),Z4029,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u57 Z1242 57),(R u101 Z2316 101),(R u121 Z2944 121)⟩,⟨Z628,Z1569,Z2451,(R u62 Z3267 62)⟩,⟨Z804,(R u101 Z1892 101),Z2643,Z3533⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3828,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1106,(R Z2167 u122 122),Z2853⟩,⟨⟨(R u12 Z443 12),(R (R Z4047 u27 27) u60 60),(R u12 Z443 12),(R u12 Z443 12)⟩,(R (R Z1310 u28 28) u58 58),(R u62 Z2346 62),(R u92 Z3087 92)⟩,⟨Z683,Z1595,Z2488,Z3339⟩,⟨(R u20 Z866 20),(R u101 Z1933 101),Z2675,Z3620⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3879,(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,(R u7 Z1141 7),Z2219,Z2882⟩,⟨⟨Z484,(R Z4078 u32 32),Z484,Z484⟩,(R u92 Z1427 92),Z2382,(R Z3155 u126 126)⟩,⟨(R u7 Z713 7),(R u101 (R u65 Z1704 65) 101),(R Z2562 u58 58),Z3436⟩,⟨Z910,(R u101 (R u71 Z1999 71) 101),(R u101 Z2742 101),Z3670⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3931,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1182,Z2255,(R u57 Z2923 57)⟩,⟨⟨(R Z541 u76 76),Z4149,(R Z541 u76 76),(R Z541 u76 76)⟩,(R Z1494 u94 94),Z2418,Z3232⟩,⟨(R u71 Z751 71),(R u36 Z1773 36),(R Z2592 u122 122),Z3501⟩,⟨(R Z968 u84 84),(R Z2059 u100 100),(R u62 Z2773 62),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3787,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1060,(R Z2142 u58 58),Z2819⟩,⟨⟨Z410,(R Z4034 u27 27),Z410,Z410⟩,(R u57 Z1254 57),Z2325,(R u57 Z3011 57)⟩,⟨Z635,Z1581,Z2460,Z3317⟩,⟨(R u1 Z817 1),(R u101 (R Z1904 u69 69) 101),Z2647,Z3564⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3833,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1114,Z2190,Z2858⟩,⟨⟨(R u12 Z452 12),(R Z4062 u60 60),(R u12 Z452 12),(R u12 Z452 12)⟩,(R (R Z1314 u28 28) u58 58),Z2351,Z3105⟩,⟨Z691,Z1605,(R u57 Z2499 57),Z3385⟩,⟨(R u20 Z877 20),(R u101 Z1937 101),(R (R Z2697 u84 84) u100 100),Z3645⟩⟩,⟨⟨⟨Z285,Z3883,Z285,Z285⟩,(R u7 Z1148 7),Z2223,Z2889⟩,⟨⟨(R Z489 u76 76),(R Z4098 u60 60),(R Z489 u76 76),(R Z489 u76 76)⟩,(R u92 (R (R Z1446 u76 76) u84 84) 92),Z2389,(R u62 Z3178 62)⟩,⟨(R u7 Z720 7),(R u36 Z1725 36),(R Z2567 u58 58),Z3443⟩,⟨Z915,(R u36 Z2023 36),Z2754,Z3696⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z3963 u27 27),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u20 Z1195 20),(R (R Z2274 u76 76) u100 100),(R u57 Z2927 57)⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4154,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,(R Z1498 u94 94),Z2430,Z3236⟩,⟨(R u12 Z765 12),Z1817,Z2614,Z3509⟩,⟨(R (R u20 (R Z994 u4 4) 20) u28 28),(R u57 Z2070 57),Z2786,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3801,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1074 u69 69),Z2147,Z2833⟩,⟨⟨(R u65 Z422 65),(R Z4039 u27 27),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u121 Z1274 121),(R u62 Z2335 62),(R u121 Z3028 121)⟩,⟨Z652,Z1585,Z2468,Z3324⟩,⟨(R u65 Z845 65),(R u37 Z1910 37),(R u36 Z2653 36),Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3866,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1125,Z2195,Z2868⟩,⟨⟨(R u12 Z456 12),(R Z4069 u32 32),(R u12 Z456 12),(R u12 Z456 12)⟩,(R (R Z1339 u94 94) u122 122),Z2366,(R u62 (R u57 Z3112 57) 62)⟩,⟨Z700,(R (R Z1656 u94 94) u128 128),(R u121 Z2519 121),Z3401⟩,⟨Z882,(R u101 Z1941 101),(R u37 Z2703 37),Z3654⟩⟩,⟨⟨⟨Z291,Z3890,Z291,Z291⟩,(R u71 Z1165 71),(R u12 Z2230 12),Z2908⟩,⟨⟨(R u12 Z494 12),Z4133,(R u12 Z494 12),(R u12 Z494 12)⟩,Z1470,Z2401,(R u62 (R Z3183 u58 58) 62)⟩,⟨(R u71 Z736 71),Z1737,Z2577,Z3452⟩,⟨(R u20 Z924 20),(R u36 Z2030 36),(R u62 Z2762 62),Z3710⟩⟩,⟨⟨⟨(R u71 Z364 71),(R Z4002 u32 32),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1212,(R u37 Z2285 37),(R u121 Z2936 121)⟩,⟨⟨Z599,(R Z4162 u60 60),Z599,Z599⟩,(R u62 Z1509 62),Z2435,Z3257⟩,⟨(R u12 Z776 12),(R u36 (R Z1841 u4 4) 36),Z2619,Z3515⟩,⟨Z1025,Z2086,Z2798,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3823,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1098,Z2158,Z2839⟩,⟨⟨(R u65 Z431 65),(R Z4043 u27 27),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u121 Z1280 121),Z2342,(R u121 Z3038 121)⟩,⟨Z678,Z1590,(R Z2484 u128 128),Z3333⟩,⟨(R u65 Z854 65),(R u37 Z1914 37),(R u20 Z2660 20),Z3610⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3875,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1129,Z2201,Z2875⟩,⟨⟨Z472,(R Z4073 u32 32),Z472,Z472⟩,Z1378,(R Z2376 u126 126),(R u121 Z3143 121)⟩,⟨(R Z704 u94 94),(R u37 (R u1 Z1678 1) 37),(R u121 Z2532 121),Z3430⟩,⟨Z899,(R u37 (R u7 Z1973 7) 37),(R u101 Z2729 101),Z3663⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3910 u32 32),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1172 71),(R u36 (R u12 Z2238 12) 36),(R u57 Z2919 57)⟩,⟨⟨Z531,(R Z4137 u60 60),Z531,Z531⟩,Z1487,Z2411,Z3219⟩,⟨(R u71 Z745 71),Z1758,Z2586,Z3471⟩,⟨Z958,Z2052,(R u62 Z2768 62),Z3716⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4020,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1224,(R u101 Z2307 101),(R u121 Z2940 121)⟩,⟨Z611,(R u62 Z1519 62),Z2439,(R Z3261 u128 128)⟩,⟨Z794,(R u37 Z1875 37),Z2633,Z3525⟩,⟨(R Z1044 u5 5),(R u121 Z2102 121),(R Z2805 u126 126),Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3783,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1054,(R Z2138 u58 58),Z2813⟩,⟨⟨(R u1 Z396 1),Z4030,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u57 Z1244 57),(R u101 Z2317 101),(R (R u121 Z2945 121) u122 122)⟩,⟨Z629,(R (R Z1574 u27 27) u32 32),Z2455,Z3272⟩,⟨(R Z809 u76 76),(R u101 Z1898 101),Z2644,Z3550⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3829,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1108,(R Z2168 u122 122),Z2855⟩,⟨⟨(R u12 Z444 12),(R Z4049 u27 27),(R u12 Z444 12),(R u12 Z444 12)⟩,(R (R Z1311 u28 28) u58 58),Z2347,(R u92 Z3088 92)⟩,⟨Z685,Z1597,(R u57 Z2490 57),Z3341⟩,⟨(R u20 Z868 20),(R u101 Z1934 101),Z2678,Z3632⟩⟩,⟨⟨⟨Z247,Z3880,Z247,Z247⟩,(R u7 Z1143 7),Z2220,Z2884⟩,⟨⟨Z485,Z4085,Z485,Z485⟩,(R u92 Z1433 92),Z2383,(R u62 Z3168 62)⟩,⟨(R u7 Z714 7),Z1712,(R Z2563 u58 58),Z3437⟩,⟨(R Z911 u84 84),(R u101 (R u71 Z2000 71) 101),(R u101 Z2746 101),Z3675⟩⟩,⟨⟨⟨Z334,(R Z3933 u60 60),Z334,Z334⟩,(R u20 Z1183 20),Z2261,(R u57 Z2924 57)⟩,⟨⟨(R u12 Z547 12),(R Z4150 u60 60),(R u12 Z547 12),(R u12 Z547 12)⟩,(R Z1495 u94 94),Z2420,Z3233⟩,⟨Z754,Z1791,(R Z2593 u122 122),Z3505⟩,⟨(R u20 Z971 20),(R Z2060 u100 100),Z2776,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3789,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1064,(R Z2143 u58 58),Z2824⟩,⟨⟨(R u65 Z415 65),(R (R Z4035 u27 27) u32 32),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u121 Z1268 121),Z2329,(R u57 Z3013 57)⟩,⟨Z644,Z1582,Z2461,Z3319⟩,⟨Z833,Z1905,Z2648,Z3566⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3837,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1121,Z2191,Z2859⟩,⟨⟨(R u12 Z453 12),(R Z4065 u32 32),(R u12 Z453 12),(R u12 Z453 12)⟩,(R u92 Z1317 92),Z2356,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z693,(R u92 Z1637 92),(R u57 Z2503 57),Z3386⟩,⟨(R u20 Z878 20),(R u101 Z1938 101),(R (R Z2698 u84 84) u100 100),Z3651⟩⟩,⟨⟨⟨Z287,Z3884,Z287,Z287⟩,(R u7 Z1149 7),(R u36 Z2225 36),Z2895⟩,⟨⟨(R Z490 u76 76),Z4114,(R Z490 u76 76),(R Z490 u76 76)⟩,Z1447,Z2392,(R u62 (R Z3179 u58 58) 62)⟩,⟨(R u7 Z722 7),(R u36 Z1726 36),Z2570,Z3445⟩,⟨(R Z916 u84 84),Z2025,(R u62 Z2755 62),Z3703⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z3965 u32 32),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u20 Z1201 20),(R (R Z2275 u76 76) u100 100),(R u57 Z2928 57)⟩,⟨⟨(R (R u12 (R Z570 u4 4) 12) u28 28),(R Z4155 u60 60),(R (R u12 (R Z570 u4 4) 12) u28 28),(R (R u12 (R Z570 u4 4) 12) u28 28)⟩,Z1499,Z2432,Z3237⟩,⟨(R u12 Z769 12),(R u36 Z1819 36),Z2615,Z3510⟩,⟨(R (R u20 (R Z995 u4 4) 20) u28 28),(R u57 Z2074 57),Z2791,Z3758⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3816,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1075 u69 69),Z2148,Z2834⟩,⟨⟨(R u65 Z424 65),(R Z4040 u27 27),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 Z1276 121),Z2336,(R u121 Z3029 121)⟩,⟨Z665,Z1586,Z2479,Z3325⟩,⟨(R u65 Z847 65),(R u37 Z1911 37),(R u20 Z2654 20),Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3868,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1126 u94 94),Z2197,Z2869⟩,⟨⟨Z457,(R Z4070 u32 32),Z457,Z457⟩,(R u92 Z1369 92),Z2368,(R u57 Z3117 57)⟩,⟨(R Z701 u94 94),(R u37 (R u1 Z1666 1) 37),(R u121 Z2523 121),Z3410⟩,⟨Z884,Z1957,(R u37 Z2710 37),Z3656⟩⟩,⟨⟨⟨Z293,(R Z3905 u27 27),Z293,Z293⟩,(R u71 Z1167 71),(R u36 (R u12 Z2232 12) 36),(R Z2909 u128 128)⟩,⟨⟨(R u12 Z497 12),Z4134,(R u12 Z497 12),(R u12 Z497 12)⟩,Z1471,Z2404,(R u62 (R Z3184 u58 58) 62)⟩,⟨(R u71 Z739 71),Z1755,Z2579,Z3456⟩,⟨(R Z943 u27 27),Z2031,(R u62 Z2764 62),Z3712⟩⟩,⟨⟨⟨(R u71 Z366 71),(R Z4014 u60 60),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1217,(R u37 Z2290 37),(R u121 Z2937 121)⟩,⟨⟨Z602,Z4164,Z602,Z602⟩,(R u62 Z1510 62),Z2436,(R Z3258 u128 128)⟩,⟨(R Z782 u32 32),(R u36 (R Z1842 u4 4) 36),Z2625,Z3519⟩,⟨Z1028,(R u121 Z2093 121),(R Z2801 u126 126),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3824,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1102,Z2161,Z2841⟩,⟨⟨Z436,(R Z4044 u27 27),Z436,Z436⟩,Z1282,(R u62 Z2343 62),(R u121 Z3039 121)⟩,⟨Z679,Z1591,(R Z2485 u128 128),Z3335⟩,⟨Z859,(R u37 Z1915 37),(R u36 (R u20 Z2663 20) 36),Z3611⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3876,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1135 7),Z2205,Z2879⟩,⟨⟨Z473,(R Z4074 u32 32),Z473,Z473⟩,Z1393,(R Z2378 u126 126),(R u121 Z3144 121)⟩,⟨Z705,(R u101 (R u65 Z1692 65) 101),Z2537,Z3432⟩,⟨Z907,(R u37 (R u7 Z1974 7) 37),(R u101 Z2734 101),Z3665⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3914,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1174 71),(R u36 (R u12 Z2241 12) 36),(R u57 Z2920 57)⟩,⟨⟨Z535,Z4139,Z535,Z535⟩,Z1488,Z2412,Z3225⟩,⟨(R u71 Z746 71),(R Z1760 u100 100),(R Z2588 u122 122),Z3475⟩,⟨Z961,Z2053,Z2769,Z3718⟩⟩,⟨⟨⟨Z386,Z4025,Z386,Z386⟩,Z1228,(R u101 Z2310 101),(R u121 Z2941 121)⟩,⟨(R Z621 u5 5),(R u62 Z1520 62),Z2447,(R Z3262 u128 128)⟩,⟨Z798,(R u37 (R Z1888 u5 5) 37),Z2639,Z3528⟩,⟨(R Z1046 u5 5),(R u121 Z2106 121),Z2806,Z3776⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
