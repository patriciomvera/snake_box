import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s1570484 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 35738356244535) (lf 139104127639725) (lf 141839281831940)) (node (lf 101715631349911) (lf 1794253) (lf 16846250171) (lf 101715631349911)) (node (lf 94569074278532) (lf 5973385241) (lf 3473719) (lf 94569074278532)) (node (lf 12953460881) (lf 123710025212121) (lf 3375485) (lf 12953460881))) (node (node (lf 9887797121270329483268) (lf 106115691372719) (lf 17114718439) (lf 9887797121270329483268)) (node (lf 6936696433977169445004) (lf 1712209) (lf 140204511707358) (lf 6936696433977169445004)) (node (lf 10920940896786848186376) (lf 14832853147) (lf 3457353) (lf 10920940896786848186376)) (node (lf 93696104730989123407855638) (lf 15772442787) (lf 1572928) (lf 93696104730989123407855638))) (node (node (lf 11879587985) (lf 96716463925156082222497824) (lf 1007667) (lf 11879587985)) (node (lf 35736342749209) (lf 14430134419) (lf 3514795) (lf 35736342749209)) (node (lf 103915460059301) (lf 139103053766869) (lf 3424599) (lf 103915460059301)) (node (lf 12953526425) (lf 108203214755541699262988326) (lf 12953526425) (lf 12953526425))) (node (node (lf 47830836387863) (lf 125908377247941) (lf 1900760) (lf 47830836387863)) (node (lf 123708011454621) (lf 103367511432038939215151126) (lf 3244315) (lf 123708011454621)) (node (lf 12819226795) (lf 12913288357932669026334) (lf 3457383) (lf 12819226795)) (node (lf 68723570860077) (lf 7315742763) (lf 68723570860077) (lf 68723570860077)))) (node (node (node (lf 10872832132) (lf 69823350956079) (lf 16980484301) (lf 10872832132)) (node (lf 10404369013426366930962) (lf 7315529805) (lf 139105000063196) (lf 10404369013426366930962)) (node (lf 6912532515) (lf 15101272279) (lf 3391803) (lf 6912532515)) (node (lf 3691405331) (lf 1013431976714698912) (lf 3359103) (lf 3691405331))) (node (node (lf 112711552868493) (lf 140200686117023) (lf 16040960233) (lf 112711552868493)) (node (lf 4228112411) (lf 14027432081) (lf 8523849825) (lf 4228112411)) (node (lf 58827831861283) (lf 53332555817045) (lf 3244363) (lf 58827831861283)) (node (lf 105015777091735) (lf 13134568226422340206628) (lf 1867876) (lf 105015777091735))) (node (node (lf 10134659219) (lf 869299194305118384) (lf 13651140118577370775602) (lf 10134659219)) (node (lf 53328528777241) (lf 51132995510293) (lf 3162383) (lf 53328528777241)) (node (lf 6936768500368374268044) (lf 139103322218701) (lf 3359067) (lf 6936768500368374268044)) (node (lf 94905178124558541550665754) (lf 1071984270166999206) (lf 94905178124558541550665754) (lf 94905178124558541550665754))) (node (node (lf 100615985488019) (lf 6912925767) (lf 15571026104) (lf 100615985488019)) (node (lf 7084274890716363292816) (lf 122610110881943) (lf 3391779) (lf 7084274890716363292816)) (node (lf 1450033) (lf 140202833862815) (lf 3285391) (lf 1450033)) (node (lf 106115557187757) (lf 9224444023324234498218) (lf 106115557187757) (lf 106115557187757)))) (node (node (node (lf 13221601413) (lf 69823216705583) (lf 139104127590573) (lf 13221601413)) (node (lf 981871590655615122) (lf 14027432133) (lf 139104060407996) (lf 981871590655615122)) (node (lf 127005875298467) (lf 15101272217) (lf 3440961) (lf 127005875298467)) (node (lf 12282388643) (lf 6913040483) (lf 1245208) (lf 12282388643))) (node (node (lf 1433745) (lf 140200551866543) (lf 15906709681) (lf 1433745)) (node (lf 14966595743) (lf 5839167571) (lf 3195139) (lf 14966595743)) (node (lf 129205167038635) (lf 68725987057749) (lf 3211601) (lf 129205167038635)) (node (lf 855785096552431766) (lf 1062977070778040516) (lf 117659958689846) (lf 855785096552431766))) (node (node (lf 46731190542357) (lf 869298094524989600) (lf 137454121795762) (lf 46731190542357)) (node (lf 53330676293657) (lf 12544200349672429617172) (lf 3326223) (lf 53330676293657)) (node (lf 8707709976289488437388) (lf 139103053717661) (lf 3514795) (lf 8707709976289488437388)) (node (lf 9224227824150620029098) (lf 7047274597) (lf 9224227824150620029098) (lf 9224227824150620029098))) (node (node (lf 1253401) (lf 5436399625) (lf 8255135803) (lf 1253401)) (node (lf 15235080355) (lf 999917328870719638) (lf 3424553) (lf 15235080355)) (node (lf 3288702993) (lf 1008928926708973726) (lf 3391859) (lf 3288702993)) (node (lf 139100906021037) (lf 68726792429645) (lf 139100906021037) (lf 139100906021037)))) (node (node (node (lf 1677860873) (lf 106115691405495) (lf 69826438291503) (lf 1677860873)) (node (lf 85837127663781805736280084) (lf 15906480325) (lf 69826438225983) (lf 85837127663781805736280084)) (node (lf 2617548809) (lf 104576584825608357357961242) (lf 3342663) (lf 2617548809)) (node (lf 1499191) (lf 15772459235) (lf 125355869110316) (lf 1499191))) (node (node (lf 3288473613) (lf 7084410014100092207262) (lf 130857454665904) (lf 3288473613)) (node (lf 14966579351) (lf 5839151123) (lf 3326211) (lf 14966579351)) (node (lf 26941055131685) (lf 68725718556701) (lf 3490133) (lf 26941055131685)) (node (lf 3825655833) (lf 1062977070777794724) (lf 138553498501216) (lf 3825655833))) (node (node (lf 1237015) (lf 6778691653) (lf 7986798679) (lf 1237015)) (node (lf 123705863954585) (lf 990910679573217428) (lf 3424537) (lf 123705863954585)) (node (lf 7449468967) (lf 53332690034775) (lf 3506533) (lf 7449468967)) (node (lf 1548349) (lf 15638257893) (lf 1548349) (lf 1548349))) (node (node (lf 84628054252196339615170568) (lf 12101532535097922191368) (lf 16980598971) (lf 84628054252196339615170568)) (node (lf 6778298403) (lf 53332287348761) (lf 3309867) (lf 6778298403)) (node (lf 12953460911) (lf 53332690051153) (lf 3252619) (lf 12953460911)) (node (lf 139101174472861) (lf 15906726117) (lf 139101174472861) (lf 139101174472861))))) (node (node (node (node (lf 1204357) (lf 35738356244527) (lf 16980484325) (lf 1204357)) (node (lf 32437673631771) (lf 1925325) (lf 16846119099) (lf 32437673631771)) (node (lf 125355399856260) (lf 6510288921) (lf 3506487) (lf 125355399856260)) (node (lf 1466419) (lf 123710025212113) (lf 3391869) (lf 1466419))) (node (node (lf 95117487743109) (lf 106115691372703) (lf 17114718383) (lf 95117487743109)) (node (lf 8117414157133615939724) (lf 6510223377) (lf 140204511707326) (lf 8117414157133615939724)) (node (lf 32438613270563) (lf 14967070931) (lf 3490121) (lf 32438613270563)) (node (lf 93696104703966975552176150) (lf 1876069) (lf 1736788) (lf 93696104703966975552176150))) (node (node (lf 14027071633) (lf 106115691421881) (lf 811091) (lf 14027071633)) (node (lf 53328528793625) (lf 981902380739747986) (lf 3547567) (lf 53328528793625)) (node (lf 130303739125925) (lf 139103053766813) (lf 3473751) (lf 130303739125925)) (node (lf 105565532897432) (lf 108203214782563847118569510) (lf 105565532897432) (lf 105565532897432))) (node (node (lf 47832447000599) (lf 116561924366468) (lf 1900728) (lf 47832447000599)) (node (lf 106113677861009) (lf 103367511405016791359471638) (lf 3391773) (lf 106113677861009)) (node (lf 12819226791) (lf 123710025195735) (lf 3506535) (lf 12819226791)) (node (lf 35738221912093) (lf 16040960235) (lf 35738221912093) (lf 35738221912093)))) (node (node (node (lf 1089541) (lf 69823350956063) (lf 16980484269) (lf 1089541)) (node (lf 102815008792731) (lf 6241755205) (lf 139105000063164) (lf 102815008792731)) (node (lf 3691372583) (lf 14564384921) (lf 3277119) (lf 3691372583)) (node (lf 3959840803) (lf 1013431976446263456) (lf 3383707) (lf 3959840803))) (node (node (lf 112711552966797) (lf 105015911309487) (lf 16040960209) (lf 112711552966797)) (node (lf 86441664369572614550798358) (lf 15101206673) (lf 8523849793) (lf 86441664369572614550798358)) (node (lf 10994736874783114616866) (lf 68725718605909) (lf 3293515) (lf 10994736874783114616866)) (node (lf 855785096552530086) (lf 13134550210374361710628) (lf 1884262) (lf 855785096552530086))) (node (node (lf 10403111059) (lf 869299194305118368) (lf 2056419) (lf 10403111059)) (node (lf 53330676293661) (lf 12544200349672429731908) (lf 3211535) (lf 53330676293661)) (node (lf 8707709976289488486564) (lf 123709890863261) (lf 3318163) (lf 8707709976289488486564)) (node (lf 105016045559963) (lf 1044962122311188646) (lf 105016045559963) (lf 105016045559963))) (node (node (lf 118209782210711) (lf 179227241136199) (lf 2056315) (lf 118209782210711)) (node (lf 8264866511433774596240) (lf 999917878962176198) (lf 3522851) (lf 8264866511433774596240)) (node (lf 3288719405) (lf 140202699612375) (lf 3309935) (lf 3288719405)) (node (lf 106115557187741) (lf 1941613) (lf 106115557187741) (lf 106115557187741)))) (node (node (node (lf 13221666949) (lf 69823216672815) (lf 139104127393965) (lf 13221666949)) (node (lf 981886983952621714) (lf 14832771277) (lf 2089087) (lf 981886983952621714)) (node (lf 100067236438178) (lf 1008925627905638552) (lf 3506497) (lf 100067236438178)) (node (lf 12282388627) (lf 7181475939) (lf 1277980) (lf 12282388627))) (node (node (lf 1433759) (lf 140200551866527) (lf 130857723298000) (lf 1433759)) (node (lf 10671579287) (lf 6107603027) (lf 3227907) (lf 10671579287)) (node (lf 1053937981860438178) (lf 53332555767837) (lf 3375445) (lf 1053937981860438178)) (node (lf 855784546461073558) (lf 1062977070778040484) (lf 138550948364346) (lf 855784546461073558))) (node (node (lf 46730922074117) (lf 1613893) (lf 8523800679) (lf 46730922074117)) (node (lf 106113677910173) (lf 121510599237843) (lf 3277079) (lf 106113677910173)) (node (lf 3288719399) (lf 139103053652125) (lf 3375461) (lf 3288719399)) (node (lf 9224227824150620029082) (lf 7047274597) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 18143619768341) (lf 5973270537) (lf 17114833147) (lf 18143619768341)) (node (lf 8338730055520019054755) (lf 1777753) (lf 3457321) (lf 8338730055520019054755)) (node (lf 4362477585) (lf 1144037465621479582) (lf 3473779) (lf 4362477585)) (node (lf 139100906021021) (lf 68726792429613) (lf 139100906021021) (lf 139100906021021)))) (node (node (node (lf 1677860873) (lf 106115691405487) (lf 1648386740300103726) (lf 1677860873)) (node (lf 85837127663781805736230924) (lf 13758931085) (lf 115457101795695841518534718) (lf 85837127663781805736230924)) (node (lf 10920940896786848202788) (lf 14967087323) (lf 3375433) (lf 10920940896786848202788)) (node (lf 31339772698647) (lf 15369789603) (lf 138550008840236) (lf 31339772698647))) (node (node (lf 5436088337) (lf 9371810785588483047582) (lf 129757943038128) (lf 5436088337)) (node (lf 14966841503) (lf 14430150867) (lf 3350935) (lf 14966841503)) (node (lf 33538393350181) (lf 123709890978005) (lf 3539285) (lf 33538393350181)) (node (lf 4362543129) (lf 1892455) (lf 139653010145376) (lf 4362543129))) (node (node (lf 30238247673875) (lf 5704818693) (lf 7986798647) (lf 30238247673875)) (node (lf 123708011454623) (lf 972894631594852500) (lf 3473689) (lf 123708011454623)) (node (lf 11879702695) (lf 69825498701911) (lf 3539301) (lf 11879702695)) (node (lf 35738222026797) (lf 15638257893) (lf 35738222026797) (lf 35738222026797))) (node (node (lf 84628054252200188107210760) (lf 12101532535098593296392) (lf 17114816747) (lf 84628054252200188107210760)) (node (lf 3020201989) (lf 5973401625) (lf 3391789) (lf 3020201989)) (node (lf 106114751766673) (lf 6510338129) (lf 3449251) (lf 106114751766673)) (node (lf 139100905906333) (lf 16980484331) (lf 139100905906333) (lf 139100905906333))))) (node (node (node (node (lf 1335429) (lf 69823350956091) (lf 15906676941) (lf 1335429)) (node (lf 50031738724379) (lf 15705260236) (lf 2072701) (lf 50031738724379)) (node (lf 1368103) (lf 123709622509781) (lf 3522871) (lf 1368103)) (node (lf 3959873587) (lf 1013431976714764496) (lf 3416479) (lf 3959873587))) (node (node (lf 95118293082253) (lf 140200686117047) (lf 140203773452463) (lf 95118293082253)) (node (lf 8117414157133615890572) (lf 1513262256791060496) (lf 140204511576254) (lf 8117414157133615890572)) (node (lf 58827831877675) (lf 9224371956933029675162) (lf 3539273) (lf 58827831877675)) (node (lf 93696104730989123407757334) (lf 59930162274341) (lf 1753174) (lf 93696104730989123407757334))) (node (node (lf 14027202705) (lf 106115691389105) (lf 811059) (lf 14027202705)) (node (lf 18143888220177) (lf 1744981) (lf 3178765) (lf 18143888220177)) (node (lf 103915728511141) (lf 123709890928845) (lf 3490135) (lf 103915728511141)) (node (lf 1531963) (lf 128108608643271) (lf 1531963) (lf 1531963))) (node (node (lf 47832446984211) (lf 125358017388676) (lf 1769656) (lf 47832446984211)) (node (lf 123705863905425) (lf 103367511432038939215052822) (lf 3522845) (lf 123705863905425)) (node (lf 16040452263) (lf 140202833862875) (lf 3539303) (lf 16040452263)) (node (lf 68723839311917) (lf 15906726059) (lf 68723839311917) (lf 68723839311917)))) (node (node (node (lf 4630618117) (lf 34638576148527) (lf 15906480301) (lf 4630618117)) (node (lf 102814874558611) (lf 5167947789) (lf 139104999932092) (lf 102814874558611)) (node (lf 6912598055) (lf 15101272277) (lf 3350935) (lf 6912598055)) (node (lf 3959840787) (lf 1013430876934635680) (lf 3441023) (lf 3959840787))) (node (node (lf 148437157003280) (lf 105015911309471) (lf 16040927441) (lf 148437157003280)) (node (lf 10805829783) (lf 123159329734800) (lf 8523620417) (lf 10805829783)) (node (lf 102816082665643) (lf 51133398294557) (lf 3342667) (lf 102816082665643)) (node (lf 855785096552530070) (lf 13134568226422339960868) (lf 2064508) (lf 855785096552530070))) (node (node (lf 15944596496403) (lf 869299194305052832) (lf 2056403) (lf 15944596496403)) (node (lf 35736342700049) (lf 12544200349672429731860) (lf 3260687) (lf 35736342700049)) (node (lf 8707655931444491223180) (lf 139103322218653) (lf 3342687) (lf 8707655931444491223180)) (node (lf 138001528610971) (lf 1071984270166769830) (lf 138001528610971) (lf 138001528610971))) (node (node (lf 819742003801809042) (lf 1753287) (lf 8389615675) (lf 819742003801809042)) (node (lf 87650737709102135901454371) (lf 972895731106496662) (lf 3375401) (lf 87650737709102135901454371)) (node (lf 4362477615) (lf 140202699612319) (lf 3482023) (lf 4362477615)) (node (lf 139101174472891) (lf 68726792478821) (lf 139101174472891) (lf 139101174472891)))) (node (node (node (lf 13221798021) (lf 69823216672799) (lf 1957999) (lf 13221798021)) (node (lf 1286173) (lf 15906513101) (lf 8523800639) (lf 1286173)) (node (lf 126455515504802) (lf 1794139) (lf 3522881) (lf 126455515504802)) (node (lf 12550824099) (lf 6778806307) (lf 1409068) (lf 12550824099))) (node (node (lf 11678236816) (lf 140200551833775) (lf 130857723297968) (lf 11678236816)) (node (lf 12819095707) (lf 5704933395) (lf 3252619) (lf 12819095707)) (node (lf 1053944579064422562) (lf 68725987057693) (lf 3391829) (lf 1053944579064422562)) (node (lf 1515577) (lf 1044961022799544484) (lf 123158187999296) (lf 1515577))) (node (node (lf 702645114753925252) (lf 5704884293) (lf 8523800663) (lf 702645114753925252)) (node (lf 123705863954589) (lf 121510599237829) (lf 3375385) (lf 123705863954589)) (node (lf 7449485359) (lf 8265136760400524181660) (lf 3391845) (lf 7449485359)) (node (lf 9224227824150619963546) (lf 860263) (lf 9224227824150619963546) (lf 9224227824150619963546))) (node (node (lf 84628054144109948558278664) (lf 12101532535098593296452) (lf 16980599019) (lf 84628054144109948558278664)) (node (lf 1351717) (lf 5973401685) (lf 3506473) (lf 1351717)) (node (lf 106114751783085) (lf 1144036915530088606) (lf 3506547) (lf 106114751783085)) (node (lf 106115557073053) (lf 59930162339885) (lf 106115557073053) (lf 106115557073053)))) (node (node (node (lf 204809) (lf 106115691405471) (lf 16040943847) (lf 204809)) (node (lf 121506840682651) (lf 15906611405) (lf 140204578824415) (lf 121506840682651)) (node (lf 10920940896786177097736) (lf 14832853203) (lf 3408201) (lf 10920940896786177097736)) (node (lf 93694038668630720082395158) (lf 15772475619) (lf 1490998) (lf 93694038668630720082395158))) (node (node (lf 5436219409) (lf 1581121) (lf 974931) (lf 5436219409)) (node (lf 1318945) (lf 14698586323) (lf 3416479) (lf 1318945)) (node (lf 90673421238059478307651620) (lf 139103322218715) (lf 3359063) (lf 90673421238059478307651620)) (node (lf 12953526455) (lf 108203214782563847118798918) (lf 138553901154406) (lf 12953526455))) (node (node (lf 47830433718291) (lf 6778560517) (lf 7986667575) (lf 47830433718291)) (node (lf 106113677893777) (lf 1761367) (lf 3490073) (lf 106113677893777)) (node (lf 12819243183) (lf 69825498701855) (lf 3359079) (lf 12819243183)) (node (lf 35738222026781) (lf 1908967) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 84628054252200188107194376) (lf 12101532535098593280008) (lf 17114816731) (lf 84628054252200188107194376)) (node (lf 6778363941) (lf 6510288981) (lf 3359031) (lf 6778363941)) (node (lf 12953460909) (lf 6510223393) (lf 3187075) (lf 12953460909)) (node (lf 864795044787617948) (lf 15906726061) (lf 864795044787617948) (lf 864795044787617948))))) (node (node (node (node (lf 1335443) (lf 69823350956087) (lf 15906676909) (lf 1335443)) (node (lf 50031738707987) (lf 1679437) (lf 14020088513050138345532) (lf 50031738707987)) (node (lf 3691307043) (lf 14564384981) (lf 3359035) (lf 3691307043)) (node (lf 3691405347) (lf 1013431976714764448) (lf 3473789) (lf 3691405347))) (node (node (lf 112710479126669) (lf 140200686117039) (lf 1144045712696983726) (lf 112710479126669)) (node (lf 1302559) (lf 15101206733) (lf 140203706269886) (lf 1302559)) (node (lf 32438747488291) (lf 1810525) (lf 3195211) (lf 32438747488291)) (node (lf 105015777091751) (lf 13134568226422340206660) (lf 1835104) (lf 105015777091751))) (node (node (lf 7674638256168252833928) (lf 106115557171377) (lf 679987) (lf 7674638256168252833928)) (node (lf 35736342732825) (lf 46734814781461) (lf 3195149) (lf 35736342732825)) (node (lf 130303739076749) (lf 139103322218709) (lf 3539287) (lf 130303739076749)) (node (lf 94905178124558541550665770) (lf 1071984270166999238) (lf 94905178124558541550665770) (lf 94905178124558541550665770))) (node (node (lf 10256777044239291965458) (lf 1630279) (lf 15571026104) (lf 10256777044239291965458)) (node (lf 123708011454609) (lf 122610110881991) (lf 3440927) (lf 123708011454609)) (node (lf 16040583343) (lf 140202833862871) (lf 3309933) (lf 16040583343)) (node (lf 68723839311901) (lf 16040943787) (lf 68723839311901) (lf 68723839311901)))) (node (node (node (lf 11074084997) (lf 69823216705591) (lf 139104127590605) (lf 11074084997)) (node (lf 120409073885339) (lf 7315628109) (lf 1139548160517701820) (lf 120409073885339)) (node (lf 6912663591) (lf 14564368537) (lf 3375425) (lf 6912663591)) (node (lf 12550856883) (lf 1859683) (lf 3473791) (lf 12550856883))) (node (node (lf 1302673) (lf 140200551866551) (lf 16040927409) (lf 1302673)) (node (lf 12819112095) (lf 1728595) (lf 8389402689) (lf 12819112095)) (node (lf 102815948431523) (lf 53332555767885) (lf 3178833) (lf 102815948431523)) (node (lf 828762948696850582) (lf 130307497681093) (lf 2080894) (lf 828762948696850582))) (node (node (lf 46730922074131) (lf 869299194036617376) (lf 2056371) (lf 46730922074131)) (node (lf 53328528744465) (lf 12544182333624451366932) (lf 3293455) (lf 53328528744465)) (node (lf 8707709976289488486540) (lf 139103053717709) (lf 3490145) (lf 8707709976289488486540)) (node (lf 7010609527555859234970) (lf 1908841) (lf 7010609527555859234970) (lf 7010609527555859234970))) (node (node (lf 963857191877664914) (lf 1884359) (lf 8523833403) (lf 963857191877664914)) (node (lf 11208532131) (lf 999917878962077846) (lf 3408169) (lf 11208532131)) (node (lf 4362477613) (lf 140202699579551) (lf 3359091) (lf 4362477613)) (node (lf 103916399599773) (lf 59930565189677) (lf 103916399599773) (lf 103916399599773)))) (node (node (node (lf 1677795333) (lf 96114251522628260181950494) (lf 69826438324327) (lf 1677795333)) (node (lf 51129237069845) (lf 14832738501) (lf 8523735103) (lf 51129237069845)) (node (lf 3825524773) (lf 6376104027) (lf 3547567) (lf 3825524773)) (node (lf 12550824083) (lf 15504023779) (lf 102266124582956) (lf 12550824083))) (node (node (lf 1187857) (lf 140200551833759) (lf 130857723101360) (lf 1187857)) (node (lf 12819095703) (lf 6107619411) (lf 3293443) (lf 12819095703)) (node (lf 1417261) (lf 68725718556749) (lf 3473749) (lf 1417261)) (node (lf 4362543159) (lf 1062975421309026468) (lf 138551351017536) (lf 4362543159))) (node (node (lf 954846693886673028) (lf 6778626117) (lf 8523800631) (lf 954846693886673028)) (node (lf 106113677910169) (lf 990910679573217476) (lf 3408153) (lf 106113677910169)) (node (lf 7449468971) (lf 1826911) (lf 3457381) (lf 7449468971)) (node (lf 9224218816401005428890) (lf 860261) (lf 9224218816401005428890) (lf 9224218816401005428890))) (node (node (lf 84628054252200188107210772) (lf 12101460473105837752328) (lf 16980599003) (lf 84628054252200188107210772)) (node (lf 3020202019) (lf 48934106603545) (lf 3522857) (lf 3020202019)) (node (lf 11879702701) (lf 1843297) (lf 3539315) (lf 11879702701)) (node (lf 139101174472877) (lf 13429788191944845393964) (lf 139101174472877) (lf 139101174472877)))) (node (node (node (lf 10201669764) (lf 140200686117051) (lf 17114718443) (lf 10201669764)) (node (lf 103914654638229) (lf 8707854109071898083468) (lf 140203773386943) (lf 103914654638229)) (node (lf 10920940896786848202760) (lf 16846135515) (lf 3424585) (lf 10920940896786848202760)) (node (lf 93696104730989123407855654) (lf 15504007331) (lf 1523770) (lf 93696104730989123407855654))) (node (node (lf 10805715085) (lf 4362477601) (lf 974899) (lf 10805715085)) (node (lf 18144022470681) (lf 14698602707) (lf 3482023) (lf 18144022470681)) (node (lf 97318390292645) (lf 123709890977949) (lf 3408215) (lf 97318390292645)) (node (lf 12416639129) (lf 108203214782563847118798886) (lf 139654889193596) (lf 12416639129))) (node (node (lf 30238650343447) (lf 55531042021381) (lf 15638143161) (lf 30238650343447)) (node (lf 123705863938193) (lf 103367511432038939215151174) (lf 3522841) (lf 123705863938193)) (node (lf 16040468655) (lf 69825364451415) (lf 3408231) (lf 16040468655)) (node (lf 68723839311931) (lf 1908965) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 101715094462613) (lf 181426532859980) (lf 17114816699) (lf 101715094462613)) (node (lf 6778298373) (lf 53332287332377) (lf 3408183) (lf 6778298373)) (node (lf 11879686289) (lf 106389051217826615441096736) (lf 3219847) (lf 11879686289)) (node (lf 1564735) (lf 139104127639781) (lf 1564735) (lf 1564735))))))
set_option maxRecDepth 524288 in
private def p1570484 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x9fe13f856685670acc16540c38186017c03d468f803a09e2346c225035915fe0cf857f03411a06340807a8d1703d409046818d02047a344c04f059d1a1e20184888d0b0064062807c8b33100c2d4432d8806166218cc1ff094502ae18b864709960d7406180aa862f085410984ca810b0acc042832d06320b1e15983170599062e0c580f9072a0b1c2b7458f8b1e14841de468385660ca41664223837a094412582230aad1a060828059036519fe0de84628cfb0c04319406b80d60bb21d4c39107a60ea233cc051066619e4313467b84f20eac2aa851c8cf3135c2e3862c87ff103c1ff82848cef03f41d4463585620bfc31a82e10ce3142c26a406b80d60dcc175466f85fe014419982cc8c7b0e5c31e45418a820b7a335c39104b20eaa332c45b021e19361e98391078118ce1eb86328a4b102414244f989ee1492095c3d70cdd000600084f90255162e1ee84628b0b1234248847508ee104c142457f8216041c323457d81fa193227ec07909fa08aa2bdc25b05a103de08380f702391346268826a876b0f6c1cb83b507660a64131457787ba11822bac0fd024115ce22b819e8ae307bc2ec456d825e19ac1424561873211422a8c197032a00222a5c18f045e11fc0e8417583d205d40bd821b006a022c0e74549832a075a2a2c14f0a2f0ff4142412d83de04b2286c45d0ce112e628684b884ff152c13f402d8a9600b2000c54b000112c62bf84b0898f15fc26344b78afa12da076c51701d913de28b84f68a3f15ec28f44cf8b0a133a264c585099114262c285088a5715442a245238aa2148a290c56d0ac113ae2b685208633162c18c44498ae61122274c5750891139e2bb8448899f15c422443198a920c6213fc52b04fd03b627580ec899313a407640ab89ce02aa016c4cf005912de264802c800312dc00044b989720002099c665026504b60c7812c8c4f0bf4313467185ee19c2279c34509e519960be866484570614115467587220efa339c225049d19c6158806305c11336266802c896312c4000466f84b209e2336c10f0239141e2c585068beb01042fa456f8b1615ba0bbc17f02ee00d2335c48103a119a622784a4863f0c7c18d84a48263063c0f7848102620742333c293053a10da331c48107c6128a099c1eb0266198a30ac2c7059504ce23f821f03d605e4306808b039e074c0ca8133094515a62108434899b15a426641d58842185432a41cf83aa113c0e7466583d2198e10f824c8167162c0594661883e0ff421b465f80b2068a163c443058e0eaa32ec2b10599196e20a8438863b0c7418d82ea8443088c11080348cb308d411b803487cf0ac4171413387ce04ca1acc2b706b20b7a32bc05905c5195621083c68ca7102424446518ba213b2296c52d04fd193e20383b88c9b0e441e9861f0c760ea2325c2a304f5192619882cc8c8f017c02d84b48c8b04140d7463984b218e2321c30908c91906031845d0341161e13483c08aaf05ec0ba803489bf161c2ab44d98af61362261c4c309bd132e265802c8bab07042ea463f84a609e2279c44d071a0a4416b44bf897e13ca278c57b09e118f61ec83b28c4f014431345cd8b9a13c2294c52904fd1776279856d09b514d62ee85348c771554277463987220e9a31bc4730b5d18d617f80d100ed18ce12c86318756110c167462f866618b617e862c8bdf09642f7462d84b20b42315c1c106161192313c0c90c4d18a61808627803a01f2312c1bf0c470c44232462180560542106c10b041a067a26ec55109b9171622583990b8a122229cc45b021e067a114c1f50492094411485388c3f0f4c087811a8c3b043c1ea811c8c3712f424582970c1d14f61ef84628a17162c29e4217805a085c26685690a15107620f83fb08650e7620e839d078d0d8e1b182bf05d518661fc861787320ec230ac44b094517f623985fc8c1b06040bc8034897b124424683fb08121832116c2b105c108ae22b820f034104b60968035011608b40e9412d825a08ac0e84233897a14d41674231846208cc01a461386ce12922dfc12f03ad087623c847f0b7d086e10d821c8c2307cc246460f88ea183623b82848c17089c11480348c1308640d6460783821192302c3970761138e2c284e28c070fac193848881d30e141c680b101d1180611b81ac8bff0a6414b84888bfb108425145fb88e612222e9c5d30781161e2b685868bf30894251421d843a00d22fbc5570ada14da2fac15d015e00d2272c4c309c915562c285548be7087c25245f18816122a2f7c2b1059d13ee2c284fa8bdb11cc25045eb87b611822f4c5cf09d9179e183846489fb13f42c584d48a4f00b413f84cb0afe149a2f2c3df08c1178e1a382d88b1b0f6c231454f8aa2153a233c30f08cd162615d82ec8a0b130c282455d8b161622059c55d077d012e059804b00d915062c6857b0a81178608783be8bbf0aec17545dd8b0a135a2b7c56f0891176e22d83bf088a068a2ecc02502a1134628c84bb805a12ec268453981ba00d2260c4c10a71160e2c285828baf06fc2eac30f08c9174e2a985d18b1615722e7c58b09f917362bd8510896b000401684b10afe132a259c001096a12ca2e5c56d0aad145626185148b930d041a782848b8f161429a45c5867a170e1a482848b8300bc01882388af3000413f84b30af214a206fc3470911035606f80d50069) (ReplayFast.packedGroup 6 0x11621980450869044608883ca887f069c231440f837e11921f4c30504c215fa1d0c349074109861308284879b0d3c1d0c40f0bf50cb621086ca82ab0c240aa43218cb21294251836f05d3108c01a41ad844a129417481ad036206440b28114844717dc11142df885217e216cc48b091a10a41fd852506361282089c0ef022509ae21083c883530d9c17582ef089a06a4309423b8352162210ec34703dd075616a83b107320a120d5c2bd03dd029622d80a4834f075421081a70799029622c85b080070aec00182ec814306ac135409381420294190809280270b5c00982d883df0b5c16c85ff0d21075e1ef869683a318ec1d541cf865a101c2cd41cd83da122a0d5c4b90a31069613482de82eb0964158835b04d203a416f414f80b20b920a3c10f033904be0c28550816b0e4413485d30bb1028e23c8610811f0d34246408b861209b2015c08f03de04bc015808b02ea02d2045c12f03de051c05181cf011605da0a3c08f03de04bc01580b5881a053a051c5f5011e051c0f7802b016a11fc0e680a306961b3c2da84ab0b75023e0f78005011e04bc0158285099a022c2ee8005011e145a0cec1a5087e06720cac4550b49058e2d081b70b39051e015812f000a023c0f786af029e05d40bb80b5011611e40b1821d039e16dc2fa80a3069612b42dc40f3837a06aa015c005011e07bc01580f30ad902d60ca812f03de07440eb80b501e6001404781770a8903ce0978005011e07bc0ca802b004a0a1410d82310742133424080b5025a08ec0798167028e0fa22a2c14f081a15122eec177029d16fe185826c8ae711cc14ec48b053a12322a8c20f0ae5023e0f7808f090615442df456b80a618c214ac439052a10d22a4c47f0c35015e0e08056819f0cc41684019819e006403d402d805a15aa269c2510496060430544cd890215220e9c483011e074a033c4cd09a6019a212c40d0c410f1e1e683c708960e7c2fc84250225165e27885dc8aeb07fc10084a508fe167a16dc3d70ae9000e15d85df0b2e02e416d800300d91abe20685168d5b18dc1a0848889bf014426f4427880a109a2f1c2bb0bc5190623d863988fa0a122fbc1f50bed11c622d86c6810b11c4042456d832a15b211bc2f50d6902c611b80b0812306e404845d987a218e227cc1f50bb1123e201848e865b102c19641638902058a00bc019002e1af227bc64109cf141427344df86721aba17cc4f904f5050e27b811a82831004245413f80c60be4356409d89be121a048c10f07aa1b0a011c023000600540078141027e050c0e98047053e0274048421984b20b3a0d5c219031e06aa03ac05900e9197632e82ca8dab065c035828106361b1434882d68da706e42ce462f80a218ba335c3d10cd5161e1e883910b0d0f06151827c8337066c1e0457984ae09742bc46d1835e02dc0d544e985c614ac27442db85b60b6414b82648d9f12bc2d041e183c2165230dc2270846128a034c193044200d403481ac876f100c30d848b08960eda2f1c3050bc51b361b2847d09491a8e19c80be8c0b0aec18283470d45058e241828481e705840b180f2872b0b3c22183a687270e4c1ca4425884a089c251415586ce0baa0a9c15502a60efa247c3d90c0903761a98409091d034e06e80d300691b2e1b384a08d93108425080bb09451b1e29c810f088a0efa362c2bb060e0b6225ac10b020e12d2361c45b00c60bec13486c305c6111c22181a30d4a0f02361c45b0a8e150c2828521034611141e046c187ba1aea35fc36705d60bbc22682c100da02dc252443d837210f235ec69f09951aee21081d50caa0f341cf816302251ae615d8307032e16242cb80b905b20dce18d83728d6f0fb407c85788d6b116c031826907cd1ace03c86b1809e014c25846698d3e068a322c55f0b8e0b2a234c3db08d11806112860d085e17e4253844f01721802058c0ad016219122fbc0dd01a608842fb43e5882a126a0a4c14907ca04d232ec65d04f9191633481ac8bef155c124459785da0bac05c804900d90b3616683b08b0b060c322427584ea0ef42e8851a8aff0aec16b442787be0ec4148815f887610cc0af8426887b111c21e857e859b005413140e987a20e4407441038b0a165a074c53f0a8615542758521075609e408c83c0813f0ac416682df0b8e14fa02ac5f70595010604f80e900aa07f40188041000e04d4081814c86eb0e1405883748d5f031c16685358a6a01da2e1c49108ee11d42e143198b9e174418c467185c219c403b46ad819201da355c4030916186c22583b08bbb144412041218242177403d45cd8b9a047a0efc1df0b3d1aa62e7819e832f0c1c2ef416582c60594251408d832e02340e9460988c20f7413744c7831e1822054c099013602a401084c709951a9e0de84648d4b148428046a385ae0b64348c01304c90fbe1f786908d430adc15c857880bb018402e84b48d3f061c0c484b0863306e422d810f077e105418c819e8d3b0f54134845904f209ec12982a1076210cc1c7841507791a6e1f986768d330f2c1e3816502251a5e18484608d2b0b3c29a80788c5306ec02880c70c511a4e2c981f50b2919762758536817f0bdc32e4083810602fc04c45d982f61762348c3930ced06360c682b5099d08360c2820c8a53107c23d84a0872b14a41ca84b28c6315542e3825f01fe18c22b3c1850a71)) (q (ReplayFast.packedGroup 6 0xf7c34e417386121afa0a1c3d30b6e03f40a1855a81bf129c1c4842301a901fe25284a306d20ba2024c3930755004e009839307561adc1d3404183ce16b200ac2cd0765004e19582b2802300740084001800200540eb83b4800300041da401183b6065a000c621002a01fc038823d0612004c00085a302e60042009c4530bb9004615d85e30c0a0d1c0f7801305ae0a0c279829900220a440208490802b188400a826d0926065400085a3009201ae1ef8577091e0e7416a826108ee1a1a024c40307be179402484890b920b5430b4049889611d423b861505090056024862100fe0ed400e8493032a00040dd806b0b460c341a385a505f6005405e80c7047e0e3415085a90bba08141eb826905f20b6a00ac493032a00042d1830d003a0d1c11e85a9002a12f40cb81fb03fa102c06f84770c1e0a9c1ba84f2840b177c2c9419782de165c16d406b80d60ed40b9c479061a037c10e82bd019b10242dd406b892606540b9404980fe1884102859f00d601c4249823d019a065c18380490386190c234826f0d71012615d830708f2063c2da839704de01241a38362832f11e40b98453028b0a3c2d540cd80fe1884102859f00d601c411e80cd038614f2066c06b092606540b98479031e1794343834f06820b4c066828480d701c40358493047a12540a281738002168a0a2c479060e0aec10e85e708c2070c0c781450b6a0f14137406b892a12b400082070b3a16a42d285a30b4e063c03582890b55053e2f88594811f07cc047404b85e2012c19240cd89021582035c209041607fc13482fb003a0f5c0dd806b09aa13b428d827904f6095c05c8173019a1a0205cc4b70a5e0a92035c1ff04d20e4428585d1039e0ef40828499029e06ca024c2bb031e09bc05c8589032e01ac024831b0906004c228839b00110d8e15d83630ac20fa21cfc357032d0e5625785a6859f103421d4289861a15da001c3070005051618382bb0da90406084805c80ff164403f8493047a0e542f2407f8b220b3c2d48493047a12ac2d6839500fe177200ac1d90202124400a848c80ff08f424982890bae058c2ce8395021e022c03f85a5028a167c09785010a42097a0a2c479028a037c0b783eb0af901fe2f385e300fe1622167c2cf0b450e56188828885b30e442738538859f000422b84530b2216741cf85aa85030fc41d340238502008a14dc2fd0aa101561e8805484ff11cc16c40b588b202d2131c45b04c5008e0178022833711640cd426588ba13da05ac3d10169098e1e985b884bf11741ed41dd88b217da0e7c4590b0d07361d181ce839311e40e6408b81161822008c29b0021063634f81a080ef031c02880768317102c26641578602031c02885350bdd05160f8840082230ac42f7853304d2142c32b856e810b0bd42f740158c1e104c2b64001876a188424982c5002a00041da86210b5204442cf808503ba025e0ec80dc810b0ed4088859f040a11bc24280970bbe16542c9808502ad025e102846f04b20f5c00e830103920ed41bb816f01fa0b6c27684ef09ea13c42e385550a46144433e83ad04fa09040c586b107ea033429882a4810b09641eb801d060208f404a80510c5207f426a84d709b604dc28385c70aaa13ac1678085012e09f4223827f07c2071a088c25907ae0c0423c862d0b26014431484d70b8e15541688603072904060ec862d0afe100200ac26507be100c0eb85c504da0ecc1d8801504c60a0c15384270876174c0a28111020100061da85910622179431083b5062215dc2d583b50c4a0ed40e483d50b520964000862303b216540abc40b0b8617c2000c3d5021e081c0e482590722188c2ca840b099a167c2378185025e13fc28085090aaa063429081c70bb20eac12f85b902ae0f8407c80008c4b18942ce4623872205bc07e81d10c3d10062ca81c508f21334081829d0802188a316c34d0145188e19e82848c4312ac2d646158506109a308c0910b49161600e811e839306ec0e44445869212220e4c3b5036a188c2c84097874e0e542228443012e07222b7c5d1072219342c2856e8bef0ac417a81a48beb0e441e986768ae30f7c2d44103891a11e4081454587ae1542274c16f05b50ed625685a681bb0ed406e44cf825a05fc2b844498a42136a147c6870a8a123a145c28b051e0eb2144c2890b5d066e13483d10722133c274855f03350dce1c8844885130a242d340b98d8a09bc0cb82ed01720dca144c4ad0b4109fe144827e8bbf07ec2ca85f1076b0ed425e45dd8aee16aa0fdc1fb0b29174e13680ee81bb0374246848b068616ee1fd82848b73043c33a43f7821e04ba12fc0ff04bd09fe13f83f687b7043c2c34097812e0b2a132c3df0d550046008826481df0f6c07743b586a6183a077c3970d320f2c00280ef0769104620884cc84bf097c1d541f183e216522dbc39107a61a6a2dac47908a108ce2af825904651126290844883bb07742c940558722096402a83aa8b63168c2d4859b84b203a2266c479099915fe0f185928a8b0a5c2a241e58b5a07942ca456d8b3e076c2ca455184b215542e386150c59077e0ef85ac8a8b123c2018263002a18f21cfc1bf0b1504461cf8110832b06542d745258a4a12921b7c36f094d14961b7803481c70aa40c0843a81af038c06b80348a33070429e451788fa0dac25044cd83e2122a25cc4730945) (ReplayFast.packedGroup 6 0x11fc25140df83ee050206ac251049605ec10d40c7837a088a060c47903da123205fc60b0a4902f61ef867e8173070423340b58aae00d4012814909f1019e268810f00cd02a60fc83b68137026c2db408f811e126c2218540814717542d1409f87ba10841e3409d84d201fa04dc3f30139025e15c82b70d4215e4140408f8b1e126a046c1f70be1022e1c8825907ae074430e408387aa073c328811c80430f7c010407785ce09b2007c3d70ad615542e385450c66013c007407380a615ea037c3d50b09000e00183070c11012e1ad82e48093014409f4041860e09b201cc2010acd00b6056806e805700b420d40238552101421d402188c20f342498403003e1ab40ea401f88e61a1a008c139038d0036000800d0b5d003e197832905920122006c00f0022000431b800d03b2164c0f1814e8023003c04b800c801f16b400681df08fe01040f281d90b2600ac054818f045e152c096813103a6023414280090552103401184ce801b00042d781bb0022003c06380770602169c25785ad001a090428884d90c5100361998051018e007c27185c701360b4401c800d051a09640b7816d004216a42ca84c50822012a00fc4d70c5100461808011003e022c05f401f803e003c03980510c52135c2e380850b5101ce00f82c507be01cc20183a1010501ce1ef800f018e01dc314801d09aa135c26d84d90ba2171c2758511048205bc02385bd039a1a72023c0510d45007e008808b017a1692008c001002218dc00782c5047a011c00f807308060f7c041c5c5002901ce2d2859d00c6055c2d4401180e2003c04581730b5a1694008859c8097167c04184b6808f184c1b385ed02ce14a4196801f008e08e405b826f05e20afc1424047803e0d9c2948613050a0cf415f83250396123200fc40908890046158806309bd003e0dd801f0b4e0bfc0688593001e01dc051820501ba07cc0b7859f0482144c2a78047064e0d0c142852906ae0dfc150841d07be00442d4404780ee17ec0088598804f0afc1b5804a803f003c2c9834d0bf6028c1fd828506ca17b4211842b01aa0e22007c5ad072a02a404580bd017e0ddc03b85930b4a16ac0138301003a0ac41ea826908b208d4117865901aa00dc155800f003e090404f850f0a220434285851f05c6018405c401f84d20f5400e830106ee0004060801f0b8e011c086811f09da13d42858523011d011e22c826905620c0405c84bb0a36153428581dd05c60d8403982c6803f0f54277851d023e043405c400f806e116413482b106020b14038816902da05bc2ca80250cc2011c00f800f000a002c09a814d07d6101c2d485b1016a040417140bf87ba10fa05ec643061206a205cc27904f6095405c40a981520e5404586c081530e54038826f02e6167430885aa813f1734120408f817a0ac422c826903ba0b8c13d835700e60a8405f8327071101fe29c86a50cc901de03b80010b5d01de0dd81ff000201fc31b807703b2045203bc0df00fe000431b82f7056207fc2528357011e169c06880f10b2601442fe80770b56016422c867080ef03c406f807f058a0b7403b859d011e169c06881ff000218dc25284b9047a17f420f809f0322064c0c780090b3e002c10180a9081610240fe828506361232054c1ff0b4e164c199805105ee0ac4162848b0bf607f418f8355026e0a1c054853b0cdd02a626184e50d0a02a2078c0df00fe07fc0008637094a0d5c17b80f1097218dc2ef85fd083e028c2d5828508b20d0c11684890a7e0fac2cc85550be903c606f807f058a01dc2ce80010c6e01640ff84a509720b742ef85fd0846107c06e816f0b56027c0f981830322064c2cf80090406002c051828506860db424480350b3200dc1c883d301fa017408481230236132427740a388120d4c2fd408f81be01fc0ff80010c6e12941ab808e813f129407881b2811f1b3425c82f7058a17f420f85ab050a077400e809e80ef037c03f81ff0402167c03b85a700c611740008637094a0d5c31a80510b2607cc051834302fd01de03180010c6e0bdc25283570a1a151c2618077011e164a08ac4a3091a0c7c14e848b07c60a12078c165022a001c078845106460b0a06fc5a500fe05540ff80010c6e184c2d382010b3a071411e8321094a128c1b5841f050a10242b985fb06a6164c0fe86790ae2037a03fc07f0b5905fe2b9848b0cc60a120aac1ff00fe05fc03f815503fe16942cf84a5094616b42d3836b0842107c00e85ab050a0f542b984090bfe07cc0f8859302de189c33c84db0b5212fc1ef868b077105fe0aa86130b490556239847f0b6501fe000807f0b5d037e154817f059d01fe1ca819703fe009e16286cd004e112c227844d08f6022c142815500fe0c042d285ab003a0f5422c8269013e07741f3835700b2037c25381b30b261054082862908920f0a04fc26908b2150c2d884eb0a420652013c6cd0c26129425185a506ae108420f82f70b560a1422c80270b26014419c8269013d009e30985a505ee0254013407f87ba1952013c1dd0a7e150c2aa84eb004e0fac20285d90b51009e25184210b56184c2d2826900fe1b3420f82850b26009c1a582ab053e094c1ea868e832f065c100859c832f0e542cf847f0b3a07fc30984a3084210542528357047a01c40e1853d0b4a14342a185210b56098c2d440df854e0d2c06f4195880a))) (q (q (ReplayFast.packedGroup 6 0x168c2d280c50246055c0b640c5856209641eb839104d211640ea40bb8b5a11cc2ea861b011a18ac0e085a301ae16542d2853d02da134c17a82b10b5202bc0fc80fd0b260ccc02a402b8b5a11cc181801d0056168c00685a1011a165407e800f0a3a04ac133809f010719ac2ac84c10c5e164c0fc80dc805701c42d6847307460104098802b0b42020c05d834f0ca5020e0208473092606ac35683070b4a02440c7859c805701041c88131003a0f5c18180710b5a11cc24983a301a206ec06280bb03560d043568307097a0fac20585a503b21654048845904d205bc27480fd09da13bc27a84f10242020c2e884fb0a461444030810d077a04f400d82410056085a05dc285083e02ec25183070bce08ec00140c5800216bc1a784090bf502be0ca807e813b16540fb859f020611e40ed81ad01be0a1203fc40f00fd020622d80c480ff01fc2ce85a90bba050c2d7846108ca06d40e085a1010216b4057859f08da0614100820b013a0abc2d2813b095e071a057c5ad08fe128c2528415085a108c20f82630ac614ac2578357042203640e585a503c60a140ee81c30b45020623281b50b5e11842d485dd07a212e431b84150852107c131848b0bf6159418f8505050a00e41a7859f0b4607c412c81b680ff16a405785ad028616bc2308465038216840da81ff0b3a177403f80fd0b2a09fc0c5840b03b207ec2cf85c10bf6164c01c80810a02173c06585210a1e09041318169082a07d421b407f83fe0f3c23281b5038216842ee811b0b4a04c40b1861d0c3e05bc2ca827f0316102c0fd859f0bf6164c0c28039064e020403f84ff0a060a6c065827304e2153c2d1839f06fd058e09884ed09de173c2aa81470cd601642c485a28237043c04e81850b3e062c2ca816f01fa046a0a1c001028502be05781438c0e1682057c1ff0b3a16a411e80010b5e177423284610262058c08784af0286165404080e503a608c42cf846d030a027410580af0b4903960f2814b039a127c0e58285081a039a040c0e50101050e0b7814281cb10b40e281d1094214a431c4081829602040e6831b093e05dc3338284810304c40ff81fd0102039417782310b4a167c0c2809c82970ff40a541b98d3e0c5a00bc10f08b6068c0a381870426085418b80170d6504e60dc801d06020f5c12c85a504da0ac403181390d2a0414029804f033a13fc2e3855505960cdc009407585fa007433c80c900a218bc369853b0d1a130c03a422983321b4c09a86790b2a08a42c940af855e02ba11ac269034a0b9415b80610a4d02ee20f80bb0a51053e0a78137086a1834056422f8b46080c0fc85a084070d4425e40bb894602ec101422d88860ad4140801282e7038412840b3821e02ca020c16d024601040ab414185ba02440a0816502e5088e0de86730c02118a0eac59b03ba0d5c250841504ea0ef41bc86448233046409541ab868211dc0d5419f844a17e4253847d0405065e12a8526831b075415d80ae81b3039406c803480cb0ae403282e0827f16642454135837203f42db863b0201041e34f818d033e016c08384b0825b04b409a813e82d7065c244402788fa0c740134161838e05fc17541518946074c32c414b883e14a40e680e6824b0ec4148843280570494015411b823619440e740af838e0baa01fc25102a2052c01f80af02c1039e0bb843681b7036c073803481f7043c00e810100de03dc07d816b02e2191a10ec17f08c107d63338204818f07d4063421b821e06140dc81010bd2067a0efc0e103be07ba0b0c161006908460e384a481ab07a406a824901ce086a04cc17f04d901360268098822b11d423b82850422100c239844b029a045409683b1052e0a4424882470875084631b80010b41079e0e281c303c9010e0f3804303c9044622c81108417116c16c4113825a044a02bc45900ad06de0db862282030f54080401b8606006a0d2c4590349012e22a804a80330c0c00c40eb86ee03aa104c37706a9081e1bb8312840b0ddc156420386ee0dc20fec38b0b4d07be1c485a683cf0e1c2d341e5870a169a0f1c38d0b4d039607285a681cf039c2d340d981b2169a06dc0db0b4d077e19f85a683b70cf42d341d78676169a0eac3050b4d074e15585a683a30e0c2d341cd86d2169a0e5c3650b4d071e1b385a6838b0a9c2d341c3868a169a0d9c34b0b4d06b61a485a683530d342d341a78702169a0cbc3470b4d065618885a682ff0c242d34165861a169a070c0e10b4d04ce099854901a5056e188839480830104230415782ca055a0a4c61b017d04ee17584a7026204da089c13b026a05241d9815b0225057627785550b6d04ee096813502fd0316158837304bd02de0dc83f680fb01f403c80c50c8d02b625184a1086a011405d823102ba196411c406d80da02dc056824c811f190c2d3405788de084420c808e8037006c3254005800a001c02b411d823a04ec08f418f85be19fa0c1c423044e129a04fc09f0b5505fe13585aa80d701ac2d5417b873a16aa0b9c5d30b5503be07785aa82db162c2d54167877606b20b2c1a70b55057e1dd815e82af1aec2d54155891e16aa0a7c6c90b5505361dd8614829315a42d541418bd616aa09fc3c90b5504e61e585aa826f10842d54135872e16aa098c3bb04dd04b61ec85aa82470f742d541158b1a16aa078c21f01e1040600e866c81e3) (ReplayFast.packedGroup 6 0x67421e81070312061c08580ab0cde1a0c25984e1011100c622b8053009e00a40d0819d028e110408284b5025a0d741f2402988ae085418b84b50cd1006600e830108ae006403c80c300a6013c25a819d0372068a012c59f004a1694180817f08c20f3c00e80290b26014403c84d7005e17942d4402f8aaa171c00285af0002168418082590ad619f410c80fd045a02742d64029800a16bc00085a1004a16940bf802b0b5a17942d48013002f007418080050b5e003401184d700f6177401d8016804b0c0416280050b5e115c0cc80010b420b74158826d004a009c170823706ae03bc2d4801d04b21a540288593005216b4015c1a9018100a600285af0002168416282dd04da0664077801d05620c042d482590d2a01442c980e1009e014c1eb8457000e14dc09184eb02f609f415081ef03be06cc1424027800a16bc00085a1004a0c0422b81990a8e14fc26185c7004e16b4023859301c200740a080790b52014c02783d7000d009e00285af000216840e480c103b606a41ff85930b5201440424025800a16bc00085a106b612a428685ad0a8e07b4261804901ba164a006c3d7060209642e385550ad60032011c01d07ae0c0412c865d04fa14742e385550ad608b2009c01d07ae0c0412c8327066e0ce42c980e103c60a8413e851d0b8e15542b5822d0d12004a010c01d07ae0c0412c851b003e09f419383390542164c07081e2803f0f5c18082590a66154c039800d845a0b2a003c25905620b2c19383370026154c2ac850b0a460b8413e8357054207ba002c00d08ca00342f2807f003e16a401486cf001a177409885e500fe007c2d48029036a164400e81bd0b3a04d404885950b4a05f400180270b4619e404585930d2603d4002847b000d007e00685e500fe164400f8464801b008c29e85a9001a168401285ad007211cc2c8861b0056036c01082230b390096011800d0b4205b429e85a907a20e441798025005e164401885a308c6059418385a50122007422c82690b3a18041278249016207640cf841508460ef406980350aca157c2b18593006e15542c185230a560cd42db827904f6165412e825703d2167c236848706f60fb41d281a5046a111c04b810d024e03b2018c02f0b220094011800d0b4205b429e85a9008216940bf84630662015412782490086076401880330c3603ac235809501361a4a02ac60d085e0dba021c24f0452034c2ce859302ce113c03a4041858a00bc16e8207004600342d0816d04d2116429e85a904b21644179809101d216740ee822306ae060c06d402f804614f40b685a905e60c3c18581950b4616941988259056211641348055059614cc29b85d109d604643264025804614f400685a102da16a4112821f0b3a167c2368185004a164418580a301021692012c00d0b4208942ce802302da00942d183070c21009600685a1044a167410f859f030a11b43058181044e07fc011853d02da16a417980250b4a08a40bf402587220ac40cd8264801b008c29e85a9005e164400685a302ca12bc0154023804616840128591005f056c01c40258046168400685a3003e12bc0b24023838206f42c8859d004200942d4802f004604dc0898517080a0fe41424023838216440de859d0042007c01783070b460cc401285a908be06d4179813108b6043c0118043080a0fe40208641050a167c1b585f28087094c087845b003a168c021859f030a01140a4844b089a0ecc00a80f5024a040424e84ed05e2173c32f404588b60f540c0804508761054150865d04fa110c059851a808711fc10f80f10a92129420f80bf06d6038c14240238c32010c2cf847f043e152425280bf06d60604011828480871864087845b07aa061402083b107720e3c22580f502020c642764041830a11b41f58405080e0a140f0847d06d6121c252858103fe1aa2017c1bd0b3a07042c885a5005e0244020402f838216440de859d040e0082012c1c108be009409b804102ae081c03b85170a52129c1428245052900960e08591003a007c0de859d036a024409a85a50b2a0c1c0be85a3011619e407a85930d26001423d847d000f109414240058266186c06980bf005e009405a8007000a024a014c5910052059422f817f0132168c2d28157001a02442d081bd0b3900a62ee81b50b2200a400685a1037a167409a804302fa1652021c1bd0b3a164409880910b4a05840e3844d05821294177824300d900a600e83d70b4611842ee8391026206342d282fb012209a422c859d0d4e16840468595005211ec23e8285038a079c20681cd093a039a014c09f014a010c14281c3038a079c07281cd0946105421183bd006a158c01485230c7e0a7a021c1cb03ae010c32c84a4814b107c0a8814a813f10a425081cb0d5d02360ae84e8803f16b4239801f074600ac04685a302ca05ac0d580cc811b16b400f802b08e606d400685a1011a06f42ca859d01fa00842ee801d011500860bf80990b4a024404f401f88e616a42cc83df0bca0084355801f0b4600342d08243048e07e4252831f0876069c1498208807316b423980bb0b4203142d4859907be179429e80210d56053c0568195061606d40df85a303b210542d2859d014a0f54134810f078615942b185150a0a14ac01c81dd0b3e0d5c0f881f30aea05bc2c980cb048103161d1807f015e0bcc187830b0b7e)) (q (ReplayFast.packedGroup 6 0x16840b681c100120b1416e82070b2206d400885a9003a048c33f859d00c60bcc12c82b10d2a01442c980e1009e014c22b83d70b3e006401584ff0b5a171c003400d8562018c2378185041e08ac13284ff0726171c2aa828b0595002e00285af0002168400181230cfe16740b681c10b22018c00481b50015002600285af00021684001816d0382164400e81230cfe167422b81b50bba0bcc00885a90b46059418385a506b6018c004800d00f603242c9822f0065003607e83d709aa135c26d850b0aaa12fc03282e101ee110c15b83ef0af20eaa004c0050b5e00042d08003024619fc2ce816d038216442ee83070b4a018c0b2801d036a0bcc2ca800900f613542e7822b0b3e062c0194009800617740b280050b5e00042d0816d0382164406485930d26080c0194003802200142d780010b4200942c88009001a168c0b286a70b3a000c308400d802216a400980fd0019004e00885a904b200942c88301001200741c883d1000a16bc00085a10cf609a42d2817f011e1a9c0da808b0b39003600285af000216842ca817d004a16441808009002216a407c80ff001a0144009808f01aa16942cf809108de04442ce4013804a164402880110b520c0400a801d026200142d780010b4206d40de845f0b3a02442d2801300f201f402c841905da098c1578232802700240128591002216a41e880050b5e135426b85cf016e00ba006c0050b5e00042d0859502fa00442d48009002a00942c8801d07a2114c2c9869301c2031c06e8173049a167436985ad08be07fc08780210026173c2e88023001a005c238810709de017c20c811f007a132a004c015004a164400e80110b520e441e880050b5e114c00085a10012169400d81b5037a117c2ce80030b4600a433c808b0b261a4c07c80ff01ba16b4198801f0046173c2e882a3002e178420c8646803700242d280250b2200442d4839107a200142d78453000216842f385a30036157c26b80290b2a009c20a8263077e167406385930c4e18bc08b85370b9619aa014c0250b2200442d480050b5e00042d084a901fa020c2d64027802216a41e880090b4a179c2d18259004a164400e8303000a16bc00085a10036147413e82a102fa10dc205803280370c0c2e38555001e18bc2ec80f501fa0fac2ca869302fa00fc1244009804a1644181801d002216a41c883d1000a16bc22980010b420d6c04882690b3a06f401381a506b2012c22382b900b2018400484c7039e167c2b2856300ae148c00d82790976132c12e82570a5a12c409480f901d9009e01282dd000a16bc00085a10b220054048859d0d4e081c16281bd04d20c0c00e80110b520e441e884530a8e14fc2a184e50aaa13ac290801b04f2073c1de825d04ae04140848159082e03cc2cf802702fa06043068179086216541108069014e1b442db81b1005a132c293844f0b5a08bc12584b10912164c0ec8087064e03240264027800a16bc00085a1004a1644048859d002216a42a18521039e114c134839107a20ef420a81bd0012007418184eb04f60a8429f85550a8e130c21b83eb06fa01ec08b83a8804b00142d78453002216a400085a1015e18ac03f830f0049005600885a9000a16bc22980010b4200542c880af0c5601fc05c80258b4a0bcc0ba85a2802b00142d780010b4219fc2ce8015043a184200ac071000a16bc00085a10cfe167400885a907220f4422980150b4a000c2d186d30cf200742c9808b01fa1654349817d01ba16b4198801f00461744150865b0bc1005600285af0002168433f80910b39004600285af0002168400885190b2100462f28025000a16bc00085a1017a16741ef86d3004e169418385a3005200d4008859f002a0e3c01b8019007213d426e86270b2607ac355803280730f5400e861d01f603d43278594806f0f7c30c80050b5e00042d080bd0b3a043c1ea801d0bca0bcc01284570a02140c25f84eb0a42137430e806f0bc2030c07a816902a6105420b864f08720a542ca82a1050a05c413e8315032d004608783d5003a115c2378185041e0fdc10d84ff0a0203d428484bf0c9e01bc2ca811d002100d600285af0002168405e859d0052179401385a5060e168c369802508ae00d410783f70436140c07a84dd0c4e164c0548032806b094c01485e5004e169418385a3003a0bcc01280050b5e00042d080bd0b3a0f7c2cf801507320ebc0af81c9052216b410283310089005601485e5004e169418380050b5e00941ef83a3029a00542cc80328053179401385a5060e00142d78025006604540a24027800a16bc00085a1017a01c42f280250b3a0b74048826d040e01ac01940258bca00142d780010b4202f42ce819502fe16440a085a48017151c01385050456167a004c059020a042408681af0362064c0c88221001200dc005805c80330094180859f000a16bc00c84d70052003c07e8595031600c62d68331001900a600285af004a006426d84eb09aa174400e8301058a06642d48029054600c41ea80ef04ce09dc1298155006712a42d640318332006c13380ef028e043c24b85da805316a400285af004a006426b85c709aa15742cf830100021684018802904b601cc0678327018216b2014c0050b5e167c012801909aa15742d4803109ae171c26c8301000216840198029056a19242d681ed08f204fa019c4570342) (q (ReplayFast.packedGroup 3 0x5612c845707ae13fc28e812f041a04ac1e08066802700142d780010b42000c004816d036a00442d481c10b22177400385a502fe19e42c9859f03d60374019400b800a16bc00085a1000600240b681b5002216a40e085910bba001c2d2817f0cf2164c091867f0b3a0bcc005859f003207ac27f800d81ba00c2005c01d045613f427f850100a6013c00784eb01f202840954007802216a40048259000a16bc00085a1000605b40e08591003a0f5c091867f0b3a06d42ee82f305ba018c158869500a6013c0288593001614341af800708de0614107800d04ca03f41c78693027203742d640078006177400285af0002) (ReplayFast.packedGroup 1 0x142d780010b4200442d480030bba048c0b682f30cfe06d40e0859d0b22007400480070b4a05fc33c85930016017c02d8013002a003c07e86930019)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1570484 : (runProg 5 (evenMask 217) (s1570484,get4 s1570484 0) p1570484).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h26 h36 h56 h58 h64 h84 h90 h100 h120 h122 h123 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have good : Claims4 f s1570484 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1554,Z2788,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z578,(R u101 Z1891 101),(R u121 Z3149 121),Z578⟩,⟨(R (R Z911 u84 84) u90 90),(R u36 Z2238 36),Z3577,(R (R Z911 u84 84) u90 90)⟩,⟨(R u120 Z1228 120),Z2462,Z3873,(R u120 Z1228 120)⟩⟩,⟨⟨(R Z270 u5 5),Z1584,(R u120 Z2837 120),(R Z270 u5 5)⟩,⟨Z699,Z2011,(R (R Z3258 u123 123) u128 128),Z699⟩,⟨(R u20 Z996 20),(R u101 Z2311 101),Z3656,(R u20 Z996 20)⟩,⟨Z1364,(R u121 Z2532 121),(R (R Z4019 u26 26) u90 90),Z1364⟩⟩,⟨⟨(R u71 Z368 71),Z1627,(R u57 Z2925 57),(R u71 Z368 71)⟩,⟨Z764,(R u121 Z2106 121),Z3337,Z764⟩,⟨Z1107,Z2361,Z3719,Z1107⟩,⟨(R u124 Z1439 124),Z2618,(R u124 Z1439 124),(R u124 Z1439 124)⟩⟩,⟨⟨Z500,Z1755,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z500⟩,⟨Z800,Z2193,Z3445,Z800⟩,⟨(R u71 Z1169 71),(R Z2406 u39 39),Z3789,(R u71 Z1169 71)⟩,⟨Z1509,(R u37 Z2710 37),Z1509,Z1509⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1562,(R u120 Z2793 120),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R Z624 u5 5),(R u37 Z1908 37),(R (R Z3205 u122 122) u128 128),(R Z624 u5 5)⟩,⟨(R u20 Z921 20),(R u124 Z2255 124),Z3591,(R u20 Z921 20)⟩,⟨(R u57 Z1251 57),(R Z2485 u128 128),Z3880,(R u57 Z1251 57)⟩⟩,⟨⟨Z289,Z1589,(R u120 Z2886 120),Z289⟩,⟨(R u7 Z719 7),(R u120 Z2053 120),(R u64 Z3267 64),(R u7 Z719 7)⟩,⟨Z1041,Z2330,Z3665,Z1041⟩,⟨Z1373,(R Z2563 u58 58),(R (R Z4028 u26 26) u90 90),Z1373⟩⟩,⟨⟨(R u65 Z415 65),(R Z1654 u128 128),(R (R u57 Z2929 57) u58 58),(R u65 Z415 65)⟩,⟨Z771,Z2135,Z3382,Z771⟩,⟨Z1123,Z2369,Z3733,Z1123⟩,⟨Z1470,(R Z2642 u123 123),Z1470,Z1470⟩⟩,⟨⟨Z531,(R u36 Z1773 36),(R (R u124 (R Z3104 u122 122) 124) u128 128),Z531⟩,⟨Z805,Z2203,Z3479,Z805⟩,⟨Z1182,Z2418,Z3823,Z1182⟩,⟨Z1528,Z2748,Z1528,Z1528⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1568,Z2797,(R u65 Z68 65)⟩,⟨(R Z647 u69 69),(R u101 Z1932 101),(R (R Z3210 u122 122) u128 128),(R Z647 u69 69)⟩,⟨Z958,(R u124 Z2268 124),Z3616,Z958⟩,⟨(R u121 Z1276 121),(R u57 Z2490 57),(R (R Z3942 u26 26) u90 90),(R u121 Z1276 121)⟩⟩,⟨⟨(R u71 Z321 71),Z1594,(R u120 Z2898 120),(R u71 Z321 71)⟩,⟨(R u71 Z740 71),(R u57 Z2067 57),Z3319,(R u71 Z740 71)⟩,⟨Z1058,Z2341,Z3690,Z1058⟩,⟨(R Z1392 u123 123),(R Z2588 u122 122),Z4042,(R Z1392 u123 123)⟩⟩,⟨⟨Z453,(R Z1658 u128 128),(R (R (R u121 Z2945 121) u122 122) u123 123),Z453⟩,⟨Z777,(R Z2143 u58 58),Z3390,Z777⟩,⟨Z1128,Z2374,Z3763,Z1128⟩,⟨Z1495,(R u36 Z2650 36),Z1495,Z1495⟩⟩,⟨⟨Z546,(R u36 Z1825 36),(R u57 Z3124 57),Z546⟩,⟨(R u65 Z853 65),(R Z2222 u123 123),Z3510,(R u65 Z853 65)⟩,⟨(R u20 Z1194 20),(R Z2430 u103 103),Z3835,(R u20 Z1194 20)⟩,⟨Z1535,Z2770,Z1535,Z1535⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z1580,Z2824,(R u20 Z158 20)⟩,⟨Z675,(R u101 Z1937 101),Z3231,Z675⟩,⟨(R u20 Z973 20),Z2299,Z3651,(R u20 Z973 20)⟩,⟨Z1341,(R u121 Z2519 121),Z4011,Z1341⟩⟩,⟨⟨(R u7 Z337 7),Z1600,(R (R u120 Z2910 120) u128 128),(R u7 Z337 7)⟩,⟨(R u71 Z749 71),(R u57 Z2080 57),Z3327,(R u71 Z749 71)⟩,⟨Z1077,Z2348,Z3713,Z1077⟩,⟨(R u20 Z1402 20),(R Z2593 u122 122),Z4151,(R u20 Z1402 20)⟩⟩,⟨⟨Z493,(R u36 Z1726 36),(R u57 Z3013 57),Z493⟩,⟨Z791,(R Z2166 u122 122),Z3434,Z791⟩,⟨(R u7 Z1148 7),Z2383,Z3782,(R u7 Z1148 7)⟩,⟨Z1500,(R u120 Z2674 120),Z1500,Z1500⟩⟩,⟨⟨Z570,(R u36 Z1842 36),(R u121 Z3138 121),Z570⟩,⟨(R u20 Z868 20),Z2230,Z3524,(R u20 Z868 20)⟩,⟨(R u120 Z1217 120),Z2437,Z3854,(R u120 Z1217 120)⟩,⟨Z1542,(R u120 Z2780 120),Z1542,Z1542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1555,(R u120 Z2790 120),(R u65 Z21 65)⟩,⟨Z602,(R u101 Z1892 101),(R u121 Z3150 121),Z602⟩,⟨(R (R Z914 u84 84) u90 90),(R u36 Z2241 36),Z3578,(R (R Z914 u84 84) u90 90)⟩,⟨Z1235,Z2463,Z3874,Z1235⟩⟩,⟨⟨Z285,Z1585,(R u120 Z2841 120),Z285⟩,⟨Z702,(R u36 Z2029 36),(R (R Z3259 u123 123) u128 128),Z702⟩,⟨Z1028,(R u101 Z2313 101),Z3658,Z1028⟩,⟨Z1365,Z2541,(R (R Z4025 u26 26) u90 90),Z1365⟩⟩,⟨⟨(R u71 Z369 71),Z1633,(R u57 Z2926 57),(R u71 Z369 71)⟩,⟨Z765,(R Z2112 u97 97),Z3339,Z765⟩,⟨Z1109,Z2365,Z3721,Z1109⟩,⟨(R (R Z1441 u84 84) u90 90),Z2619,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩⟩,⟨⟨Z503,(R (R Z1760 u97 97) u100 100),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),Z503⟩,⟨Z801,Z2194,Z3452,Z801⟩,⟨(R u71 Z1172 71),Z2409,Z3791,(R u71 Z1172 71)⟩,⟨Z1514,(R u101 Z2729 101),Z1514,Z1514⟩⟩⟩,⟨⟨⟨Z35,Z1563,(R u120 Z2794 120),Z35⟩,⟨Z628,(R u37 Z1910 37),(R (R Z3206 u122 122) u128 128),Z628⟩,⟨(R u20 Z922 20),(R u124 Z2259 124),Z3610,(R u20 Z922 20)⟩,⟨(R u57 Z1253 57),(R Z2486 u128 128),Z3881,(R u57 Z1253 57)⟩⟩,⟨⟨Z293,Z1590,(R u120 Z2888 120),Z293⟩,⟨Z728,(R u120 Z2057 120),(R u64 Z3268 64),Z728⟩,⟨(R Z1046 u5 5),Z2335,Z3668,(R Z1046 u5 5)⟩,⟨(R Z1389 u123 123),(R Z2565 u58 58),(R (R Z4029 u26 26) u90 90),(R Z1389 u123 123)⟩⟩,⟨⟨(R u65 Z424 65),(R Z1655 u128 128),(R u121 Z2939 121),(R u65 Z424 65)⟩,⟨Z774,(R Z2138 u58 58),Z3384,Z774⟩,⟨Z1124,Z2370,Z3756,Z1124⟩,⟨Z1476,(R Z2644 u123 123),Z1476,Z1476⟩⟩,⟨⟨Z538,(R (R (R Z1791 u3 3) u33 33) u39 39),Z3105,Z538⟩,⟨Z806,(R Z2217 u123 123),Z3486,Z806⟩,⟨(R u20 Z1183 20),Z2420,Z3824,(R u20 Z1183 20)⟩,⟨Z1529,Z2753,Z1529,Z1529⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1571,Z2799,(R u65 Z70 65)⟩,⟨(R Z651 u69 69),(R u101 Z1933 101),Z3211,(R Z651 u69 69)⟩,⟨(R (R Z964 u67 67) u84 84),(R Z2271 u100 100),Z3618,(R (R Z964 u67 67) u84 84)⟩,⟨(R u121 Z1277 121),(R u57 Z2493 57),(R (R Z3962 u26 26) u90 90),(R u121 Z1277 121)⟩⟩,⟨⟨(R u71 Z330 71),Z1595,(R (R u120 Z2906 120) u128 128),(R u71 Z330 71)⟩,⟨(R u71 Z742 71),(R u57 Z2070 57),Z3321,(R u71 Z742 71)⟩,⟨(R Z1072 u69 69),Z2342,Z3707,(R Z1072 u69 69)⟩,⟨(R Z1393 u123 123),(R Z2589 u122 122),Z4063,(R Z1393 u123 123)⟩⟩,⟨⟨Z455,Z1712,(R u57 Z3010 57),Z455⟩,⟨Z787,Z2144,Z3427,Z787⟩,⟨(R u7 Z1135 7),Z2375,Z3775,(R u7 Z1135 7)⟩,⟨Z1496,(R u20 Z2651 20),Z1496,Z1496⟩⟩,⟨⟨Z547,(R u36 Z1827 36),(R u121 Z3132 121),Z547⟩,⟨Z859,Z2223,Z3512,Z859⟩,⟨(R u20 Z1199 20),(R Z2432 u103 103),Z3839,(R u20 Z1199 20)⟩,⟨Z1536,Z2771,Z1536,Z1536⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z1581,(R (R Z2830 u39 39) u56 56),(R u36 Z159 36)⟩,⟨Z678,(R u101 Z1938 101),Z3237,Z678⟩,⟨(R u20 Z992 20),(R u101 Z2304 101),Z3652,(R u20 Z992 20)⟩,⟨Z1349,(R u121 Z2523 121),Z4015,Z1349⟩⟩,⟨⟨(R u7 Z343 7),Z1604,(R (R u120 Z2911 120) u128 128),(R u7 Z343 7)⟩,⟨(R u71 Z751 71),(R u121 Z2093 121),Z3328,(R u71 Z751 71)⟩,⟨Z1087,Z2356,Z3715,Z1087⟩,⟨(R u20 Z1411 20),Z2594,Z4152,(R u20 Z1411 20)⟩⟩,⟨⟨Z496,(R u36 Z1727 36),(R u57 Z3014 57),Z496⟩,⟨Z794,(R Z2167 u122 122),Z3436,Z794⟩,⟨(R u71 Z1161 71),Z2388,Z3783,(R u71 Z1161 71)⟩,⟨Z1502,(R u124 Z2675 124),Z1502,Z1502⟩⟩,⟨⟨Z571,(R u36 Z1843 36),(R u121 Z3142 121),Z571⟩,⟨(R u20 Z876 20),(R u36 Z2232 36),Z3528,(R u20 Z876 20)⟩,⟨Z1222,(R u64 Z2443 64),Z3861,Z1222⟩,⟨Z1546,(R u120 Z2781 120),Z1546,Z1546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1557,(R u120 Z2791 120),(R u65 Z22 65)⟩,⟨Z609,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3158,Z609⟩,⟨Z917,Z2250,Z3579,Z917⟩,⟨(R u57 Z1248 57),(R Z2482 u128 128),Z3875,(R u57 Z1248 57)⟩⟩,⟨⟨Z287,Z1586,Z2850,Z287⟩,⟨Z704,(R (R Z2035 u39 39) u56 56),(R (R Z3260 u123 123) u128 128),Z704⟩,⟨Z1032,Z2325,Z3660,Z1032⟩,⟨Z1366,Z2560,(R (R Z4026 u26 26) u90 90),Z1366⟩⟩,⟨⟨(R u71 Z370 71),Z1637,(R u57 Z2927 57),(R u71 Z370 71)⟩,⟨Z769,Z2117,Z3372,Z769⟩,⟨Z1113,Z2366,Z3722,Z1113⟩,⟨Z1447,Z2623,Z1447,Z1447⟩⟩,⟨⟨Z509,(R (R Z1761 u97 97) u100 100),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),Z509⟩,⟨Z802,Z2195,Z3458,Z802⟩,⟨(R u71 Z1174 71),Z2411,Z3792,(R u71 Z1174 71)⟩,⟨Z1515,(R u101 Z2736 101),Z1515,Z1515⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1564,(R u120 Z2795 120),(R u1 Z42 1)⟩,⟨Z631,(R u37 Z1912 37),(R (R Z3207 u122 122) u128 128),Z631⟩,⟨(R u20 Z924 20),(R u124 Z2261 124),Z3613,(R u20 Z924 20)⟩,⟨(R u57 Z1254 57),(R Z2487 u128 128),Z3883,(R u57 Z1254 57)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1591,(R u120 Z2891 120),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u71 Z736 71),(R (R Z2059 u100 100) u103 103),(R u64 Z3274 64),(R u71 Z736 71)⟩,⟨Z1051,Z2336,Z3670,Z1051⟩,⟨(R Z1390 u123 123),(R Z2567 u58 58),(R (R Z4032 u26 26) u90 90),(R Z1390 u123 123)⟩⟩,⟨⟨Z441,(R Z1656 u128 128),(R u121 Z2940 121),Z441⟩,⟨Z775,(R Z2140 u58 58),Z3386,Z775⟩,⟨Z1125,Z2371,Z3757,Z1125⟩,⟨Z1489,(R Z2645 u123 123),Z1489,Z1489⟩⟩,⟨⟨(R Z540 u67 67),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R u57 Z3112 57),(R Z540 u67 67)⟩,⟨Z833,(R Z2220 u123 123),Z3508,Z833⟩,⟨(R u20 Z1187 20),Z2424,Z3830,(R u20 Z1187 20)⟩,⟨Z1530,Z2758,Z1530,Z1530⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1572,Z2806,(R u65 Z71 65)⟩,⟨Z652,(R u101 Z1934 101),(R u64 Z3218 64),Z652⟩,⟨(R (R Z966 u67 67) u84 84),Z2276,Z3619,(R (R Z966 u67 67) u84 84)⟩,⟨(R u121 Z1279 121),(R u57 Z2497 57),(R (R Z3999 u26 26) u90 90),(R u121 Z1279 121)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1597,(R (R u120 Z2907 120) u128 128),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u71 Z745 71),(R u57 Z2074 57),Z3322,(R u71 Z745 71)⟩,⟨(R Z1075 u69 69),Z2345,Z3708,(R Z1075 u69 69)⟩,⟨Z1394,(R Z2591 u122 122),Z4072,Z1394⟩⟩,⟨⟨(R Z487 u90 90),(R u36 Z1723 36),(R u57 Z3011 57),(R Z487 u90 90)⟩,⟨Z788,Z2154,Z3432,Z788⟩,⟨(R u7 Z1139 7),Z2377,Z3776,(R u7 Z1139 7)⟩,⟨Z1497,(R u36 (R u20 Z2657 20) 36),Z1497,Z1497⟩⟩,⟨⟨Z568,(R u36 Z1839 36),(R u121 Z3136 121),Z568⟩,⟨Z864,(R u36 Z2225 36),Z3514,Z864⟩,⟨Z1210,(R Z2434 u103 103),Z3840,Z1210⟩,⟨Z1540,Z2772,Z1540,Z1540⟩⟩⟩,⟨⟨⟨(R u36 (R u20 Z161 20) 36),Z1582,(R u120 Z2833 120),(R u36 (R u20 Z161 20) 36)⟩,⟨Z682,(R u101 Z1939 101),Z3251,Z682⟩,⟨(R u20 Z994 20),(R u101 Z2307 101),Z3653,(R u20 Z994 20)⟩,⟨Z1362,(R u121 Z2525 121),(R (R Z4017 u26 26) u90 90),Z1362⟩⟩,⟨⟨(R u7 Z344 7),Z1606,(R u57 Z2921 57),(R u7 Z344 7)⟩,⟨Z758,(R u121 Z2096 121),Z3331,Z758⟩,⟨Z1098,Z2358,Z3716,Z1098⟩,⟨(R u124 Z1427 124),Z2615,Z4160,(R u124 Z1427 124)⟩⟩,⟨⟨Z497,(R u36 Z1728 36),(R u57 Z3015 57),Z497⟩,⟨Z798,Z2170,Z3437,Z798⟩,⟨(R u71 Z1163 71),Z2392,Z3784,(R u71 Z1163 71)⟩,⟨Z1503,(R u124 (R u120 Z2678 120) 124),Z1503,Z1503⟩⟩,⟨⟨Z572,(R u36 Z1844 36),(R u121 Z3143 121),Z572⟩,⟨(R u20 Z877 20),(R u36 Z2234 36),Z3572,(R u20 Z877 20)⟩,⟨(R u120 Z1223 120),(R u64 Z2455 64),Z3866,(R u120 Z1223 120)⟩,⟨(R Z1547 u90 90),(R u120 Z2783 120),(R Z1547 u90 90),(R Z1547 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1560,(R u120 Z2792 120),(R u65 Z31 65)⟩,⟨Z618,Z1905,(R Z3183 u58 58),Z618⟩,⟨(R u20 Z919 20),(R u124 Z2252 124),Z3589,(R u20 Z919 20)⟩,⟨(R u57 Z1250 57),(R Z2484 u128 128),Z3877,(R u57 Z1250 57)⟩⟩,⟨⟨Z288,Z1588,(R Z2858 u103 103),Z288⟩,⟨Z705,(R u120 Z2051 120),(R (R Z3262 u123 123) u128 128),Z705⟩,⟨Z1034,Z2329,Z3663,Z1034⟩,⟨Z1372,(R Z2562 u58 58),(R (R Z4027 u26 26) u90 90),Z1372⟩⟩,⟨⟨Z386,Z1643,(R u57 Z2928 57),Z386⟩,⟨Z770,Z2126,Z3373,Z770⟩,⟨Z1121,Z2367,Z3724,Z1121⟩,⟨Z1469,(R Z2641 u123 123),Z1469,Z1469⟩⟩,⟨⟨(R Z519 u3 3),Z1765,(R u124 (R (R Z3102 u122 122) u123 123) 124),(R Z519 u3 3)⟩,⟨Z804,Z2201,Z3463,Z804⟩,⟨(R u71 Z1175 71),Z2414,Z3816,(R u71 Z1175 71)⟩,⟨Z1516,(R u101 Z2742 101),Z1516,Z1516⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1566,Z2796,(R u65 Z64 65)⟩,⟨Z635,(R u37 Z1913 37),(R Z3209 u122 122),Z635⟩,⟨(R u20 Z926 20),(R u124 Z2265 124),Z3614,(R u20 Z926 20)⟩,⟨(R u121 Z1274 121),Z2488,Z3884,(R u121 Z1274 121)⟩⟩,⟨⟨(R u71 Z320 71),Z1592,(R u120 Z2892 120),(R u71 Z320 71)⟩,⟨(R u71 Z739 71),Z2064,(R u64 Z3280 64),(R u71 Z739 71)⟩,⟨Z1054,Z2340,Z3689,Z1054⟩,⟨(R Z1391 u123 123),Z2573,(R (R Z4033 u26 26) u90 90),(R Z1391 u123 123)⟩⟩,⟨⟨Z444,(R Z1657 u128 128),(R u121 Z2941 121),Z444⟩,⟨Z776,(R Z2141 u58 58),Z3388,Z776⟩,⟨Z1126,Z2372,Z3762,Z1126⟩,⟨Z1494,Z2647,Z1494,Z1494⟩⟩,⟨⟨(R Z541 u67 67),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R u57 Z3118 57),(R Z541 u67 67)⟩,⟨(R u65 Z840 65),(R Z2221 u123 123),Z3509,(R u65 Z840 65)⟩,⟨(R u20 Z1193 20),Z2427,Z3833,(R u20 Z1193 20)⟩,⟨Z1534,Z2760,Z1534,Z1534⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z1579,Z2817,(R u20 Z155 20)⟩,⟨Z659,(R u101 Z1936 101),(R u64 Z3220 64),Z659⟩,⟨(R u20 Z972 20),(R u37 Z2278 37),Z3620,(R u20 Z972 20)⟩,⟨(R u121 Z1280 121),(R u121 Z2516 121),Z4001,(R u121 Z1280 121)⟩⟩,⟨⟨Z334,Z1598,(R (R u120 Z2909 120) u128 128),Z334⟩,⟨(R u71 Z748 71),(R u57 Z2076 57),Z3325,(R u71 Z748 71)⟩,⟨Z1076,Z2346,Z3712,Z1076⟩,⟨(R u20 Z1399 20),(R Z2592 u122 122),Z4077,(R u20 Z1399 20)⟩⟩,⟨⟨(R Z490 u90 90),(R u36 Z1724 36),(R u57 Z3012 57),(R Z490 u90 90)⟩,⟨Z790,(R Z2164 u122 122),Z3433,Z790⟩,⟨(R u7 Z1145 7),Z2382,Z3780,(R u7 Z1145 7)⟩,⟨Z1498,(R u36 (R u20 Z2663 20) 36),Z1498,Z1498⟩⟩,⟨⟨Z569,(R u36 Z1840 36),(R u121 Z3137 121),Z569⟩,⟨(R u20 Z865 20),Z2227,Z3515,(R u20 Z865 20)⟩,⟨(R u120 Z1212 120),Z2435,Z3841,(R u120 Z1212 120)⟩,⟨Z1541,(R Z2777 u56 56),Z1541,Z1541⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u84 84) u100 100),Z1583,(R u120 Z2834 120),(R (R (R Z191 u67 67) u84 84) u100 100)⟩,⟨Z690,Z1957,Z3257,Z690⟩,⟨(R u20 Z995 20),(R u101 Z2310 101),Z3654,(R u20 Z995 20)⟩,⟨Z1363,(R u121 Z2529 121),(R (R Z4018 u26 26) u90 90),Z1363⟩⟩,⟨⟨(R u71 Z362 71),(R u64 Z1626 64),(R u57 Z2922 57),(R u71 Z362 71)⟩,⟨Z759,(R u121 Z2102 121),Z3335,Z759⟩,⟨Z1103,Z2359,Z3718,Z1103⟩,⟨(R u124 Z1430 124),Z2616,Z4167,(R u124 Z1430 124)⟩⟩,⟨⟨Z499,Z1732,(R u124 Z3098 124),Z499⟩,⟨Z799,Z2191,Z3439,Z799⟩,⟨(R u71 Z1165 71),Z2394,Z3786,(R u71 Z1165 71)⟩,⟨Z1504,(R u124 (R u120 Z2684 120) 124),Z1504,Z1504⟩⟩,⟨⟨Z575,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u121 Z3144 121),Z575⟩,⟨(R u20 Z880 20),Z2236,Z3574,(R u20 Z880 20)⟩,⟨(R u120 Z1224 120),Z2457,Z3868,(R u120 Z1224 120)⟩,⟨Z1553,Z2784,Z1553,Z1553⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1570484 ok1570484)
