import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2296210 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441023) (lf 57349) (lf 57349)) (lf 1417261) (lf 101553901283135817486237712) (lf 16712130791)) (node (node (lf 11879456909) (lf 123155772080156) (lf 11879456909) (lf 11879456909)) (lf 3959873587) (lf 16846151899) (lf 3187075)) (node (node (lf 7969822186296669536392) (lf 116561118134336) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115691405495) (lf 1585320401457250336) (lf 3522857)) (node (lf 53330676293649) (lf 44535120453701) (lf 8389501005) (lf 3539287))) (node (node (node (lf 1122439) (lf 12885426183) (lf 1122439) (lf 1122439)) (lf 16040468655) (lf 745555) (lf 2056315)) (node (node (lf 1946329107) (lf 126455112319016) (lf 1946329107) (lf 1946329107)) (lf 1396146124410372118) (lf 68725718556749) (lf 3211529)) (node (node (lf 51129237069845) (lf 16107044931) (lf 51129237069845) (lf 51129237069845)) (lf 7084410014100092207262) (lf 811043) (lf 3522869)) (node (lf 123708011454609) (lf 972891882211803272) (lf 62129856929895) (lf 3391845))) (node (node (node (lf 110512261177481) (lf 16107233392) (lf 110512261177481) (lf 110512261177481)) (lf 26941055115281) (lf 972894631594852500) (lf 17114816699)) (node (node (lf 14228357269) (lf 131952938975276) (lf 14228357269) (lf 14228357269)) (lf 106115288604825) (lf 123709890863261) (lf 3326229)) (node (node (lf 2214846491) (lf 14228774996) (lf 2214846491) (lf 2214846491)) (lf 869299194305118384) (lf 1612349146650951718) (lf 3506497)) (node (lf 88858040197222780681601030) (lf 6241755205) (lf 8855513644349823500462) (lf 3342703))) (node (node (node (lf 1187975) (lf 116558433779736) (lf 1187975) (lf 1187975)) (lf 132504104607919) (lf 123709622395033) (lf 69827243663455)) (node (node (lf 1253401) (lf 139650191573046) (lf 1253401) (lf 1253401)) (lf 9224218816401005428890) (lf 6510338079) (lf 3178785)) (node (node (lf 1318945) (lf 136354475212896) (lf 1318945) (lf 1318945)) (lf 5704851525) (lf 16040960235) (lf 3293515)) (node (lf 97318121824393) (lf 663631) (lf 132506990543024) (lf 3449251)))) (node (node (node (node (lf 9518817198302440767492) (lf 10200743943) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 130304007577741) (lf 132506252353741) (lf 16577781943)) (node (node (lf 14026940553) (lf 138548935098396) (lf 14026940553) (lf 14026940553)) (lf 12550856883) (lf 1810525) (lf 3285391)) (node (node (lf 32437673631771) (lf 136352327729216) (lf 32437673631771) (lf 32437673631771)) (lf 106115691372719) (lf 123710025179345) (lf 3440941)) (node (lf 106113677910169) (lf 1477224663142154308) (lf 110016824881924623630434348) (lf 3277149))) (node (node (node (lf 1122313) (lf 1597575) (lf 1122313) (lf 1122313)) (lf 12819226791) (lf 1744981) (lf 8389615675)) (node (node (lf 46731190542357) (lf 139649252048936) (lf 46731190542357) (lf 46731190542357)) (lf 7010591510958326464662) (lf 105180088500219139439820828) (lf 3178765)) (node (node (lf 10478164982626875768844) (lf 16912449603) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 21475369008) (lf 195720318304324) (lf 3473719)) (node (lf 6644097059) (lf 1695949) (lf 69826572574767) (lf 3539301))) (node (node (node (lf 24740957921293) (lf 16912539772) (lf 24740957921293) (lf 24740957921293)) (lf 62125695672337) (lf 6375923735) (lf 68727732019293)) (node (node (lf 1677910035) (lf 102266795671606) (lf 1677910035) (lf 1677910035)) (lf 864792845495894168) (lf 139103053717661) (lf 3375385)) (node (node (lf 6375596059) (lf 16107823216) (lf 6375596059) (lf 6375596059)) (lf 869298094524989600) (lf 135255904018598) (lf 3227973)) (node (lf 127005338443943) (lf 6241755149) (lf 62129856946257) (lf 3457393))) (node (node (node (lf 1433735) (lf 138548666662936) (lf 1433735) (lf 1433735)) (lf 132504104607917) (lf 1008925627771322520) (lf 210015244632158)) (node (node (lf 1261025489527685128) (lf 109963645616186) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 139101174472891) (lf 105785658228184424664121374) (lf 3359011)) (node (node (lf 35736342749209) (lf 138553901154406) (lf 35736342749209) (lf 35736342749209)) (lf 5167947781) (lf 7584194667) (lf 3244369)) (node (lf 101166412513416) (lf 1712335) (lf 811091) (lf 3187075)))) (node (node (node (node (lf 1409392645) (lf 11274616839) (lf 1409392645) (lf 1409392645)) (lf 8707709976289488486540) (lf 132505178546321) (lf 3080313)) (node (node (lf 7674638256168252833928) (lf 102265856147496) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 20669939732) (lf 51133398294557) (lf 3416479)) (node (node (lf 50029859659795) (lf 1597519) (lf 50029859659795) (lf 50029859659795)) (lf 140200686117023) (lf 123709890961569) (lf 3244337)) (node (lf 106113677893785) (lf 114912455614601) (lf 139104396091597) (lf 3342687))) (node (node (node (lf 22541666230281) (lf 1695879) (lf 22541666230281) (lf 22541666230281)) (lf 1450033) (lf 1531274456545771588) (lf 8255266875)) (node (node (lf 1946329093) (lf 11543273516) (lf 1946329093) (lf 1946329093)) (lf 9076653869361651826838) (lf 139103322218715) (lf 3244303)) (node (node (lf 103914654638229) (lf 116561655005256) (lf 103914654638229) (lf 103914654638229)) (lf 175926222913568) (lf 23891640388) (lf 3391803)) (node (lf 25841275035683) (lf 1794255) (lf 110621361578709332567638062) (lf 3457383))) (node (node (node (lf 9887797112474236461060) (lf 94568200896536) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 62126769446929) (lf 188022797156374) (lf 1711436586065690716)) (node (node (lf 30238650327059) (lf 109963377180726) (lf 30238650327059) (lf 30238650327059)) (lf 1414197357163462698) (lf 9298167940976811344028) (lf 3490073)) (node (node (lf 10805829783) (lf 123159530176596) (lf 10805829783) (lf 10805829783)) (lf 680003) (lf 1108016365720617126) (lf 3375433)) (node (lf 1035923583082487942) (lf 15906513101) (lf 13577312605488510795824) (lf 3391859))) (node (node (node (lf 1140957193) (lf 100066027552796) (lf 1140957193) (lf 1140957193)) (lf 132503030800529) (lf 6241869851) (lf 140203773386943)) (node (node (lf 88520954912905) (lf 126456320278586) (lf 88520954912905) (lf 88520954912905)) (lf 106115557073053) (lf 1144036915530023070) (lf 3227943)) (node (node (lf 35736342732825) (lf 138555109113976) (lf 35736342732825) (lf 35736342732825)) (lf 112163609419970) (lf 7315742765) (lf 3473749)) (node (lf 32438747504683) (lf 1712209) (lf 2056439) (lf 3416479)))) (node (node (node (node (lf 73735) (lf 12214255623) (lf 73735) (lf 73735)) (lf 3154468903) (lf 1728595) (lf 16712122552)) (node (node (lf 82814444134824463330082835) (lf 109962437656616) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1499191) (lf 53332555767837) (lf 3522821)) (node (node (lf 102265185861787) (lf 15033172035) (lf 102265185861787) (lf 102265185861787)) (lf 140200551866543) (lf 1013431976446263456) (lf 3391797)) (node (lf 123708011454621) (lf 7969930299079227113608) (lf 1135039063399416012) (lf 3490145))) (node (node (node (lf 79790579942186610048679940) (lf 15033491552) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 35737416622121) (lf 1531274456545656852) (lf 16980599003)) (node (node (lf 83418980732527781374738436) (lf 13892943916) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 136902151184567) (lf 123709890928845) (lf 3440913)) (node (node (lf 8117414157133615939732) (lf 136352864600136) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115691389105) (lf 61029808136231) (lf 3375425)) (node (lf 56628003282983) (lf 1053962173398220994) (lf 132507192058031) (lf 3309933))) (node (node (node (lf 112161729937549) (lf 13087473688) (lf 112161729937549) (lf 112161729937549)) (lf 106114751783085) (lf 136903762026697) (lf 139104999932092)) (node (node (lf 84022336846697872777953286) (lf 126456051843126) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 7010609527555859234970) (lf 6510338139) (lf 3326235)) (node (node (lf 12819095707) (lf 138552693194836) (lf 12819095707) (lf 12819095707)) (lf 1728707) (lf 7449960547) (lf 3162443)) (node (lf 162730942472230) (lf 13758931085) (lf 132507124990128) (lf 3252619))) (node (node (node (lf 5435957257) (lf 13087506460) (lf 5435957257) (lf 5435957257)) (lf 450611) (lf 14967087323) (lf 1148555359906676926)) (node (node (lf 101715631349897) (lf 12885450816) (lf 101715631349897) (lf 101715631349897)) (lf 1135012671898730668) (lf 1585320401457348688) (lf 3375401)) (node (lf 53330676293661) (lf 98531217785703672605851654) (lf 7584194605) (lf 3408215)) (node (lf 10994736881380318601250) (lf 62128917192777) (lf 2056371) (lf 3539325))))) (node (node (node (node (node (lf 548869) (lf 3473791) (lf 548869) (lf 548869)) (lf 1351139265060642858) (lf 101553901350691461298487312) (lf 16712130743)) (node (node (lf 14026940557) (lf 126454307012636) (lf 14026940557) (lf 14026940557)) (lf 3691405347) (lf 14967070875) (lf 3195139)) (node (node (lf 7969822190145161576584) (lf 123158187999296) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115691405487) (lf 1585320401323032608) (lf 3195179)) (node (lf 87046200935750735069642768) (lf 40136939708425) (lf 8389500973) (lf 3359067))) (node (node (node (lf 1237127) (lf 12886007872) (lf 1237127) (lf 1237127)) (lf 11745452199) (lf 679955) (lf 8523849851)) (node (node (lf 46731190509587) (lf 131952670539816) (lf 46731190509587) (lf 46731190509587)) (lf 170427993604118) (lf 51132995575837) (lf 3227913)) (node (node (lf 51129505521685) (lf 16107724912) (lf 51129505521685) (lf 51129505521685)) (lf 9371806279240076607646) (lf 7181492323) (lf 3359031)) (node (lf 7084274890716363292816) (lf 630851) (lf 69826572574827) (lf 3424613))) (node (node (node (lf 110512261243017) (lf 16643981319) (lf 110512261243017) (lf 110512261243017)) (lf 62125695672361) (lf 990909030104334484) (lf 16846250171)) (node (node (lf 1237015) (lf 136350985551916) (lf 1237015) (lf 1237015)) (lf 136902151184553) (lf 139103322218653) (lf 3211543)) (node (node (lf 2214846487) (lf 15033172047) (lf 2214846487) (lf 2214846487)) (lf 869299194305118368) (lf 13208364209366475784230) (lf 3522881)) (node (lf 88859811084653856798556166) (lf 7315497029) (lf 9372026984762365821102) (lf 3375473))) (node (node (node (lf 1302673) (lf 126454038577176) (lf 1302673) (lf 1302673)) (lf 106114751766697) (lf 136904298930329) (lf 1720444884832075870)) (node (node (lf 18143619768329) (lf 105565599039546) (lf 18143619768329) (lf 18143619768329)) (lf 9224227823600260169882) (lf 69825498701855) (lf 3211553)) (node (node (lf 18144022470681) (lf 138553498501216) (lf 18144022470681) (lf 18144022470681)) (lf 46734143692805) (lf 15906726059) (lf 3342667)) (node (lf 101716705222793) (lf 647239) (lf 1007715) (lf 3473785)))) (node (node (node (node (lf 1589382) (lf 10201653272) (lf 1589382) (lf 1589382)) (lf 130304812884109) (lf 123709085556881) (lf 2039929)) (node (node (lf 11879587985) (lf 139648446742556) (lf 11879587985) (lf 11879587985)) (lf 12483739827) (lf 53332555817045) (lf 3293443)) (node (node (lf 32437539397651) (lf 138551351017536) (lf 32437539397651) (lf 32437539397651)) (lf 106115691372703) (lf 123710025179297) (lf 3457325)) (node (lf 123705863954585) (lf 1477220814650114056) (lf 139104396091627) (lf 3211615))) (node (node (node (lf 22541666164741) (lf 13422362631) (lf 22541666164741) (lf 22541666164741)) (lf 16040452263) (lf 51132995625029) (lf 8523833451)) (node (node (lf 1677893637) (lf 100067101294636) (lf 1677893637) (lf 1677893637)) (lf 9076653869361651925158) (lf 105181121531399715726917660) (lf 3244301)) (node (node (lf 88521223397517) (lf 16913031292) (lf 88521223397517) (lf 88521223397517)) (lf 21475368992) (lf 23891640418) (lf 3506487)) (node (lf 6644129827) (lf 1679555) (lf 69826438324327) (lf 3359079))) (node (node (node (lf 24740957888517) (lf 17046757502) (lf 24740957888517) (lf 24740957888517)) (lf 35737416572945) (lf 188022797254726) (lf 1711436586065690716)) (node (node (lf 30238650343447) (lf 105565330604086) (lf 30238650343447) (lf 30238650343447)) (lf 1116998273120780456) (lf 139103053652125) (lf 3408153)) (node (node (lf 6375596055) (lf 16643981391) (lf 6375596055) (lf 6375596055)) (lf 1597507) (lf 130857387475110) (lf 3211591)) (node (lf 127005875314855) (lf 100344827939109294114897932) (lf 62129856946225) (lf 3482023))) (node (node (node (lf 1433759) (lf 139648178307096) (lf 1433759) (lf 1433759)) (lf 132503030833297) (lf 1794139) (lf 1720444884832075870)) (node (node (lf 1261025489527668744) (lf 12482895930) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 103916399599773) (lf 140202833862875) (lf 3391779)) (node (node (lf 53328528793625) (lf 136355548954736) (lf 53328528793625) (lf 53328528793625)) (lf 5704818693) (lf 68727060930667) (lf 3375445)) (node (lf 828759099802173576) (lf 1695943) (lf 811059) (lf 3219847)))) (node (node (node (node (lf 4630683653) (lf 11275395112) (lf 4630683653) (lf 4630683653)) (lf 1062952877965025420) (lf 132506252353681) (lf 3080313)) (node (node (lf 1543675923) (lf 105564391079976) (lf 1543675923) (lf 1543675923)) (lf 20669939732) (lf 68725718605853) (lf 3449251)) (node (node (lf 10404368998033204142098) (lf 1695939) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015911309487) (lf 1013431976714764496) (lf 3260721)) (node (lf 123705863938201) (lf 114912455598217) (lf 139104396091565) (lf 3375457))) (node (node (node (lf 40133852274697) (lf 14227767303) (lf 40133852274697) (lf 40133852274697)) (lf 26941189365801) (lf 1531274456545771540) (lf 8255135803)) (node (node (lf 46731190509573) (lf 13087637548) (lf 46731190509573) (lf 46731190509573)) (lf 9076653868811560468630) (lf 123709890977949) (lf 3260687)) (node (node (lf 121506572181645) (lf 123158724870216) (lf 121506572181645) (lf 121506572181645)) (lf 106115691421881) (lf 1892455) (lf 3440955)) (node (lf 30239321546787) (lf 1794243) (lf 110621361574202983892762670) (lf 3506535))) (node (node (node (lf 95118293082253) (lf 100065759117336) (lf 95118293082253) (lf 95118293082253)) (lf 91880723694654925561987088) (lf 123709622493385) (lf 208915598770268)) (node (node (lf 2080563219) (lf 12214460470) (lf 2080563219) (lf 2080563219)) (lf 1414197357163462682) (lf 9298154428528259072156) (lf 3522841)) (node (node (lf 12819112095) (lf 126458065109076) (lf 12819112095) (lf 12819112095)) (lf 811075) (lf 7449976939) (lf 3408201)) (node (lf 1035927981531652230) (lf 14027432077) (lf 1657386792661942320) (lf 3424627))) (node (node (node (lf 2214731789) (lf 102265050841116) (lf 2214731789) (lf 2214731789)) (lf 132504104607889) (lf 8255168603) (lf 1148555360443678942)) (node (node (lf 101715631349909) (lf 131953878499386) (lf 101715631349909) (lf 101715631349909)) (lf 139101174472877) (lf 1843297) (lf 3260711)) (node (node (lf 53328528777241) (lf 139654620758136) (lf 53328528777241) (lf 53328528777241)) (lf 116561924366530) (lf 68726792478765) (lf 3490133)) (node (lf 32438613270563) (lf 53331750395977) (lf 2023635) (lf 3441021)))) (node (node (node (node (lf 188423) (lf 12214919222) (lf 188423) (lf 188423)) (lf 7449468967) (lf 696403) (lf 136905708208312)) (node (node (lf 1220629) (lf 11274936360) (lf 1220629) (lf 1220629)) (lf 30239992635415) (lf 68725987057741) (lf 3547567)) (node (node (lf 119857371906203) (lf 15033983072) (lf 119857371906203) (lf 119857371906203)) (lf 140200551866527) (lf 1013430876934635680) (lf 3424565)) (node (lf 106113677861009) (lf 936859236700815496) (lf 1080994218401956012) (lf 3514795))) (node (node (node (lf 79791760533807327459983364) (lf 15435874311) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 62125695688745) (lf 121510330671253) (lf 16980598971)) (node (node (lf 117108525703317) (lf 116559775957036) (lf 117108525703317) (lf 117108525703317)) (lf 101717107875993) (lf 139103322218709) (lf 3358995)) (node (node (lf 8117414157133615939724) (lf 138551887888456) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115557171361) (lf 1612349146651181126) (lf 3408193)) (node (lf 56628540153895) (lf 5436448837) (lf 140203907735727) (lf 3211631))) (node (node (node (lf 385041) (lf 109961363914776) (lf 385041) (lf 385041)) (lf 132503030849709) (lf 119311307448473) (lf 1139548160517701820)) (node (node (lf 100615985504407) (lf 131953610063926) (lf 100615985504407) (lf 100615985504407)) (lf 9224227824150620029098) (lf 69825498701915) (lf 3490077)) (node (node (lf 14966579355) (lf 139652204838996) (lf 14966579355) (lf 14966579355)) (lf 1613893) (lf 7449960491) (lf 3195211)) (node (lf 162730472685576) (lf 15906611405) (lf 1085498367919390896) (lf 3375481))) (node (node (node (lf 3288604689) (lf 109961632350236) (lf 3288604689) (lf 3288604689)) (lf 483379) (lf 14832853203) (lf 1148553160883421374)) (node (node (lf 119307817394313) (lf 13087801408) (lf 119307817394313) (lf 119307817394313)) (lf 1135012671898730652) (lf 12986944728738600452128) (lf 3408169)) (node (lf 35736342700049) (lf 927851487757353094) (lf 68727060930637) (lf 3424599)) (node (lf 102816082665643) (lf 53331750363153) (lf 1728691) (lf 3359103))))) (node (node (node (node (node (lf 155655) (lf 3506559) (lf 155655) (lf 155655)) (lf 1351139265060642828) (lf 123709085556937) (lf 17114783975)) (node (node (lf 10805715081) (lf 131951865233436) (lf 10805715081) (lf 10805715081)) (lf 3691405331) (lf 14698569883) (lf 3227907)) (node (node (lf 7969822190145161560200) (lf 126456722931776) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115691405471) (lf 123710025212121) (lf 3244331)) (node (lf 106113677910173) (lf 44535120453641) (lf 7315497005) (lf 3178845))) (node (node (node (lf 1368199) (lf 1597447) (lf 1368199) (lf 1368199)) (lf 12819226795) (lf 14698586323) (lf 8389615723)) (node (node (lf 5704425491) (lf 136350717116456) (lf 5704425491) (lf 5704425491)) (lf 135802505339063) (lf 68725718556701) (lf 3293449)) (node (node (lf 10478164982626875818004) (lf 16643981379) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 1581121) (lf 6913024035) (lf 3408183)) (node (lf 8264866511433774596240) (lf 876611) (lf 69826572574823) (lf 3457381))) (node (node (node (lf 756688309946753158) (lf 16644104312) (lf 756688309946753158) (lf 756688309946753158)) (lf 35737416605713) (lf 990910679573102740) (lf 16846119099)) (node (node (lf 17044108140563) (lf 138550008840236) (lf 17044108140563) (lf 17044108140563)) (lf 136902151184537) (lf 139103053717709) (lf 3227927)) (node (node (lf 6375612447) (lf 15435874383) (lf 6375612447) (lf 6375612447)) (lf 869299194305052832) (lf 131407143297191) (lf 3547567)) (node (lf 88859811120685952352403462) (lf 5167947789) (lf 9372022478413690945710) (lf 3408241))) (node (node (node (lf 1433745) (lf 131951596797976) (lf 1433745) (lf 1433745)) (lf 132503030833321) (lf 136903761928345) (lf 210015244730478)) (node (node (lf 1261025489527685140) (lf 12482797626) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 106115557187757) (lf 8523604059) (lf 3277089)) (node (node (lf 35736342749213) (lf 131956831289446) (lf 35736342749213) (lf 35736342749213)) (lf 4899512325) (lf 16040943787) (lf 3539277)) (node (lf 828759099802173576) (lf 778319) (lf 1007699) (lf 3506553)))) (node (node (node (node (lf 872488965) (lf 10469212167) (lf 872488965) (lf 872488965)) (lf 846773498580123788) (lf 132506252353737) (lf 3080313)) (node (node (lf 14027071633) (lf 94569274638376) (lf 14027071633) (lf 14027071633)) (lf 20669939732) (lf 68725987057755) (lf 3326211)) (node (node (lf 50029725442067) (lf 13422362691) (lf 50029725442067) (lf 50029725442067)) (lf 140200686117047) (lf 123710025113761) (lf 3522861)) (node (lf 123708011454623) (lf 1477224663142154248) (lf 132507057873069) (lf 3244383))) (node (node (node (lf 40133852209157) (lf 13422878792) (lf 40133852209157) (lf 40133852209157)) (lf 16040583343) (lf 46734814781461) (lf 8523833435)) (node (node (lf 46730922074117) (lf 102266124582956) (lf 46730922074117) (lf 46730922074117)) (lf 9076653869361651925142) (lf 105181121517887267174711324) (lf 3162383)) (node (node (lf 121506572230805) (lf 17047249022) (lf 121506572230805) (lf 121506572230805)) (lf 175926222913568) (lf 23891558468) (lf 3522871)) (node (lf 10699552943005631823907) (lf 1794253) (lf 69826438291503) (lf 3408231))) (node (node (node (lf 42333143932933) (lf 85772107743256) (lf 42333143932933) (lf 42333143932933)) (lf 62126769446953) (lf 188022797254678) (lf 208915598884972)) (node (node (lf 2080579607) (lf 12214362166) (lf 2080579607) (lf 2080579607)) (lf 1116994424628641944) (lf 9298167940976811344076) (lf 3424537)) (node (node (lf 10551960966121102983190) (lf 16912449615) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 565315) (lf 135255433986214) (lf 3227975)) (node (lf 127005875364007) (lf 14027432133) (lf 1657386792662171728) (lf 3539313))) (node (node (node (lf 927837191354318982) (lf 92369446043676) (lf 927837191354318982) (lf 927837191354318982)) (lf 106114751733905) (lf 6376104027) (lf 140204578693311)) (node (node (lf 84122774184073) (lf 13893058618) (lf 84122774184073) (lf 84122774184073)) (lf 139100906021037) (lf 140202833862815) (lf 3522851)) (node (node (lf 53330676293663) (lf 138554572243056) (lf 53330676293663) (lf 53330676293663)) (lf 97926090784102505085681668) (lf 62129722712109) (lf 3391829)) (node (lf 101166882300040) (lf 1827023) (lf 679987) (lf 3375485)))) (node (node (node (node (lf 9592613174099549683717) (lf 11543085063) (lf 9592613174099549683717) (lf 9592613174099549683717)) (lf 3288719399) (lf 8265082710607389065360) (lf 3080313)) (node (node (lf 1812127763) (lf 11274838056) (lf 1812127763) (lf 1812127763)) (lf 20669939732) (lf 53332555767885) (lf 3482023)) (node (node (lf 102815008792731) (lf 14227767363) (lf 102815008792731) (lf 102815008792731)) (lf 105015911309471) (lf 1013431976714764448) (lf 3309873)) (node (lf 106113677893777) (lf 119311039013001) (lf 132507057627309) (lf 3408225))) (node (node (node (lf 40134926016521) (lf 14228185172) (lf 40134926016521) (lf 40134926016521)) (lf 35737416622125) (lf 1531270608053633044) (lf 17114833147)) (node (node (lf 5704491029) (lf 109962706092076) (lf 5704491029) (lf 5704491029)) (lf 106115288719529) (lf 139103053766869) (lf 3293455)) (node (node (lf 6936696433977169445004) (lf 126457259802696) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115691421873) (lf 61029808365639) (lf 3522875)) (node (lf 56627600613411) (lf 1925315) (lf 140203907735787) (lf 3539303))) (node (node (node (lf 112711552966797) (lf 102264782405656) (lf 112711552966797) (lf 112711552966797)) (lf 91882494582086001678942224) (lf 136904298930389) (lf 139105000063196)) (node (node (lf 3691175955) (lf 116560447045686) (lf 3691175955) (lf 3691175955)) (lf 105015911211163) (lf 9298167940976408625308) (lf 3244315)) (node (node (lf 14966595743) (lf 131955623329876) (lf 14966595743) (lf 14966595743)) (lf 1614019) (lf 7315742819) (lf 3457353)) (node (lf 1384489) (lf 14832738501) (lf 1657386792527724592) (lf 3506547))) (node (node (node (lf 2214731785) (lf 105563585773596) (lf 2214731785) (lf 2214731785)) (lf 8855234388183685070992) (lf 6376087579) (lf 1148555360443678910)) (node (node (lf 119307817394325) (lf 138550948364346) (lf 119307817394325) (lf 119307817394325)) (lf 139101174472861) (lf 53332690051153) (lf 3309863)) (node (node (lf 35736342732817) (lf 139654889193596) (lf 35736342732817) (lf 35736342732817)) (lf 1630279) (lf 8389533805) (lf 3539285)) (node (lf 58827831877675) (lf 62128917192781) (lf 2023603) (lf 3473789)))) (node (node (node (node (lf 319495) (lf 12482723847) (lf 319495) (lf 319495)) (lf 11879702699) (lf 6107603027) (lf 136905708208312)) (node (node (lf 1677893651) (lf 116559507521576) (lf 1677893651) (lf 1677893651)) (lf 170427993702438) (lf 53332555702301) (lf 3383707)) (node (node (lf 119859250970779) (lf 15435874371) (lf 119859250970779) (lf 119859250970779)) (lf 140200551833775) (lf 843875) (lf 3473717)) (node (lf 123705863905425) (lf 972888033719779464) (lf 1135037413930401964) (lf 3539297))) (node (node (node (lf 92919001391241) (lf 15436144742) (lf 92919001391241) (lf 92919001391241)) (lf 62126769446959) (lf 990910679573217476) (lf 17114816747)) (node (node (lf 10470228117) (lf 123156845821996) (lf 10470228117) (lf 10470228117)) (lf 136901614297257) (lf 123709890928797) (lf 3490067)) (node (node (lf 8117414157133615890572) (lf 139651399532616) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115288670369) (lf 1612349146651181094) (lf 3440961)) (node (lf 56628540137507) (lf 6241787981) (lf 140203773485287) (lf 3285391))) (node (node (node (lf 385055) (lf 10201194520) (lf 385055) (lf 385055)) (lf 106114751783081) (lf 136903762026649) (lf 139104060407996)) (node (node (lf 86871620378758) (lf 136351656640566) (lf 86871620378758) (lf 86871620378758)) (lf 9224227824150620029082) (lf 53332690034719) (lf 3522845)) (node (node (lf 12819095703) (lf 126458870415456) (lf 12819095703) (lf 12819095703)) (lf 46734412161093) (lf 7181459499) (lf 3244363)) (node (lf 1333091880732508168) (lf 14832738445) (lf 1085498367919390896) (lf 3408249))) (node (node (node (lf 5436088337) (lf 10469629980) (lf 5436088337) (lf 5436088337)) (lf 417827) (lf 16846135515) (lf 9408965512754617893054)) (node (node (lf 6789122479188201341064) (lf 109964048269376) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1135011022429847708) (lf 1585320401457348640) (lf 3424553)) (node (lf 53328528744465) (lf 1035941177349128326) (lf 68727060930605) (lf 3473751)) (node (lf 129205167038635) (lf 62128917192721) (lf 137455463973042) (lf 3383707))))) (node (node (node (node (node (lf 548899) (lf 3539327) (lf 548899) (lf 548899)) (lf 97318390292621) (lf 132505178579145) (lf 17114783927)) (node (node (lf 11879456905) (lf 136349911810076) (lf 11879456905) (lf 11879456905)) (lf 3959840803) (lf 9224371956933029675162) (lf 3252619)) (node (node (lf 1269787) (lf 131954281152576) (lf 1269787) (lf 1269787)) (lf 140200686117051) (lf 123710025212065) (lf 3309867)) (node (lf 123705863954589) (lf 44535120437257) (lf 68726792233005) (lf 3195229))) (node (node (node (lf 1630343) (lf 1105987) (lf 1630343) (lf 1630343)) (lf 16040452267) (lf 119860996235458) (lf 8389615707)) (node (node (lf 1946361877) (lf 138549740404776) (lf 1946361877) (lf 1946361877)) (lf 105015642742935) (lf 68725718491165) (lf 3326217)) (node (node (lf 10478164980977407000588) (lf 16644595832) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 175926222913568) (lf 7315677253) (lf 3424567)) (node (lf 2886000675) (lf 12175328519692063703106) (lf 62129856897071) (lf 3506533))) (node (node (node (lf 1155085) (lf 16912449543) (lf 1155085) (lf 1155085)) (lf 62126769446957) (lf 6376022039) (lf 2072701)) (node (node (lf 30238247673875) (lf 139649520484396) (lf 30238247673875) (lf 30238247673875)) (lf 136901614182553) (lf 121510330736797) (lf 3277079)) (node (node (lf 2080595991) (lf 16107044943) (lf 2080595991) (lf 2080595991)) (lf 869299194036617376) (lf 135255904018630) (lf 3178821)) (node (lf 100617059377319) (lf 7315628109) (lf 1974385) (lf 3441009))) (node (node (node (lf 1302663) (lf 136349643374616) (lf 1302663) (lf 1302663)) (lf 106114751766673) (lf 1117015867454554312) (lf 210015244730462)) (node (node (lf 1261021641035644936) (lf 13087752250) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 106115557187741) (lf 8523603999) (lf 3326241)) (node (node (lf 53328528793629) (lf 136354877866086) (lf 53328528793629) (lf 53328528793629)) (lf 5704884293) (lf 1941613) (lf 3178833)) (node (lf 96768366002312) (lf 909391) (lf 1007667) (lf 3539321)))) (node (node (node (node (lf 4630585349) (lf 10470088732) (lf 4630585349) (lf 4630585349)) (lf 1062952877965025450) (lf 123709085524113) (lf 3080313)) (node (node (lf 14027202705) (lf 100066832859176) (lf 14027202705) (lf 14027202705)) (lf 2523186) (lf 68725718605909) (lf 3350935)) (node (node (lf 50031738724379) (lf 13423370312) (lf 50031738724379) (lf 50031738724379)) (lf 140200686117039) (lf 123709890961617) (lf 3178801)) (node (lf 88521223381137) (lf 1477224663142137864) (lf 139104127639725) (lf 3318163))) (node (node (node (lf 40134925950981) (lf 1105999) (lf 40134925950981) (lf 40134925950981)) (lf 8781505959783715651750) (lf 51132995510293) (lf 8523833403)) (node (node (lf 5704458261) (lf 105564659515436) (lf 5704458261) (lf 5704458261)) (lf 9076626847213796245654) (lf 123709890978005) (lf 3211535)) (node (node (lf 121506572230797) (lf 13422420040) (lf 121506572230797) (lf 121506572230797)) (lf 175926222913568) (lf 195720318304324) (lf 3359035)) (node (lf 1368103) (lf 1925325) (lf 110620845065368920025317422) (lf 3424615))) (node (node (node (lf 42334217805837) (lf 92369177608216) (lf 42334217805837) (lf 42334217805837)) (lf 62125695639569) (lf 188021991850006) (lf 208915598884956)) (node (node (lf 3691192343) (lf 13087719478) (lf 3691192343) (lf 3691192343)) (lf 1531963) (lf 8265136760400524181660) (lf 3473689)) (node (node (lf 10805829787) (lf 17047347326) (lf 10805829787) (lf 10805829787)) (lf 581699) (lf 1108016365720617126) (lf 3342663)) (node (lf 819750800968704134) (lf 14832771277) (lf 1657386792662171696) (lf 3359091))) (node (node (node (lf 1187857) (lf 94568469331996) (lf 1187857) (lf 1187857)) (lf 132504104607913) (lf 6241869907) (lf 140204310257855)) (node (node (lf 88520954929289) (lf 123157785346106) (lf 88520954929289) (lf 88520954929289)) (lf 139100906021021) (lf 1008928926708908190) (lf 3211559)) (node (node (lf 18143888220177) (lf 139654083887216) (lf 18143888220177) (lf 18143888220177)) (lf 117111747322053) (lf 8389501035) (lf 3424597)) (node (lf 1400875) (lf 1958095) (lf 1666398938913718322) (lf 3391869)))) (node (node (node (node (lf 1105927) (lf 11543830572) (lf 1105927) (lf 1105927)) (lf 7449485359) (lf 8855378520966094717072) (lf 16712122584)) (node (node (lf 3422740499) (lf 13087604776) (lf 3422740499) (lf 3422740499)) (lf 2523156) (lf 68725987057749) (lf 3514795)) (node (node (lf 120409073885339) (lf 14228676692) (lf 120409073885339) (lf 120409073885339)) (lf 140200551866551) (lf 1013431976714698912) (lf 3375413)) (node (lf 123705863938193) (lf 972891882211819716) (lf 139104127393965) (lf 3440993))) (node (node (node (lf 40134926082057) (lf 15033171975) (lf 40134926082057) (lf 40134926082057)) (lf 62125695688749) (lf 12544200348022960848916) (lf 16980599019)) (node (node (lf 5704425477) (lf 11543371820) (lf 5704425477) (lf 5704425477)) (lf 106115288719513) (lf 139103053766813) (lf 3326223)) (node (node (lf 8117288054694580748428) (lf 131954818023496) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115691421857) (lf 61029808365607) (lf 3350935)) (node (lf 30239724216359) (lf 1925339) (lf 140203907735783) (lf 3441003))) (node (node (node (lf 112160656195725) (lf 10201096216) (lf 112160656195725) (lf 112160656195725)) (lf 91882494649641645491191824) (lf 123709622493337) (lf 139105000063164)) (node (node (lf 3691241495) (lf 123157516910646) (lf 3691241495) (lf 3691241495)) (lf 138001528610971) (lf 1826911) (lf 3277083)) (node (node (lf 10671579287) (lf 136353669906516) (lf 10671579287) (lf 10671579287)) (lf 1630403) (lf 7315742763) (lf 3490121)) (node (lf 26940786663433) (lf 15906480325) (lf 132507124990160) (lf 3539315))) (node (node (node (lf 3288473609) (lf 10469531676) (lf 3288473609) (lf 3288473609)) (lf 1466419) (lf 104576584825608357357961242) (lf 1148555360443547838)) (node (node (lf 119309428007061) (lf 139650460008506) (lf 119309428007061) (lf 119309428007061)) (lf 139100905906333) (lf 53332690051105) (lf 3326247)) (node (lf 53328528777233) (lf 6912811079) (lf 7584194637) (lf 3359063)) (node (lf 10994736874783114616866) (lf 53331750395921) (lf 2056403) (lf 3506557)))) (node (node (node (node (lf 581639) (lf 12483354682) (lf 581639) (lf 581639)) (lf 12819243183) (lf 5704933395) (lf 16711876792)) (node (node (lf 46730922074131) (lf 123156577386536) (lf 46730922074131) (lf 46730922074131)) (lf 170427993702422) (lf 68725987057693) (lf 3178761)) (node (node (lf 1286173) (lf 15436636262) (lf 1286173) (lf 1286173)) (lf 140200551833759) (lf 876643) (lf 3506485)) (node (lf 123708011454617) (lf 972891882211819656) (lf 1957999) (lf 3375461))) (node (node (node (lf 110511187435657) (lf 16107044871) (lf 110511187435657) (lf 110511187435657)) (lf 35737416605737) (lf 990910679573217428) (lf 17114816731)) (node (node (lf 14228324501) (lf 126455380754476) (lf 14228324501) (lf 14228324501)) (lf 136901614297241) (lf 139103322218701) (lf 3227925)) (node (node (lf 1302559) (lf 14227767375) (lf 1302559) (lf 1302559)) (lf 7121298999747529801888) (lf 1612345298024710182) (lf 3473729)) (node (lf 56628540203047) (lf 7315529805) (lf 140203773452463) (lf 3309935))) (node (node (node (lf 9961593105864873607174) (lf 13892780056) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132503030849705) (lf 136904298930377) (lf 2089087)) (node (node (lf 100066162565254) (lf 138550679928886) (lf 100066162565254) (lf 100066162565254)) (lf 9224227824150619963546) (lf 8523620447) (lf 3440927)) (node (node (lf 14966841503) (lf 131956428636256) (lf 14966841503) (lf 14966841503)) (lf 5167980613) (lf 109412288176133265261609002) (lf 3260747)) (node (lf 162730942472200) (lf 15906480269) (lf 132507124760752) (lf 3424633))) (node (node (node (lf 82209907429036952849055752) (lf 116558702215196) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 417811) (lf 14832853147) (lf 3162371)) (node (node (lf 7969714099905612644488) (lf 12885549120) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1135012671898615964) (lf 12986944728738600452128) (lf 3457321)) (node (lf 53330676293657) (lf 1646665) (lf 62129722466349) (lf 3490135)) (node (lf 128654538801323) (lf 101553310987325458780586000) (lf 17114800375) (lf 3408255))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa7a4bbc2470651 0x35c270844d0bda 0x25ee2f5829c92f3 0x7aa4bec3610861) (w 0x6641a2497f8396 0x61c036498185e2 0x18fc1dc4187832e 0xb5410841978c7a)) (q (w 0x1fa4387463f85d6 0x17c12a870f8d5a 0x26163f887189307 0x1c8c14f49878fba) (w 0x262e3f887dc9313 0x263e307898d8fde 0x1a3c34649918c9a 0x18a4326468d8012))) (q (q (w 0x2656349871a9327 0x1d724cbc4bb0ca9 0x241d386850fb2 0x266e3f8876c9333) (w 0x1a6c3a1499d8e76 0x268613c8290933f 0x1c744d1c7cb0f49 0x1a124d3c52b134b)) (q (w 0x26a600486878d0e 0xc5c46849ab8d56 0x26b613d827911d2 0x17c34187eb0d5d) (w 0x1f8439e49af8012 0xcac4d9c7df1363 0x2a4dbc613136b 0x1c8a487c82d121e)))) (q (q (q (w 0x26ee39c89b98ffa 0x1e7c3d5c7fd0f55 0x6ec295853d137b 0xf40f649bf8a3a) (w 0x1f6a4e1c85b1383 0x104c28b49c59372 0x272622e861a938f 0x1fc43f749cb857e)) (q (w 0x193c4e7c73b139b 0xa424e8c17f0656 0x1a5c3b949d384f6 0x27564ca87f28ee7) (w 0x275e13d86510522 0x18624ecc5ff0c31 0x270403649db8586 0x2776160831104de))) (q (q (w 0x277e309869b0fcd 0x68403649e18e42 0x14c04849e3831a 0x17c34786b693cb) (w 0x1ade02982128d1f 0x18624f3c7cf0bdd 0x67403649e9858a 0x27b6252864e93d7)) (q (w 0x1fb24f7c7730e3d 0x17bc32787cf0ffa 0x27ce3f886ca93e3 0x1a6c39049f58e32) (w 0x130425983b893ef 0x27ee3fe873893f3 0x20044fec7e10ef5 0x28060e5854c93ff))))) (q (q (q (q (w 0x2004393c7e10e4d 0x2816264865a9407 0x13f2503c1710661 0x1eac3ed4a0989be) (w 0x28363f087de9417 0x1cb2507c7fd0ff5 0x1f843d7472d8d36 0x2846301861c8f5f)) (q (w 0x19944fdc9fb0ff5 0x285650787c29427 0xcc250bc9cd0f89 0x1fc43ca4a198e76) (w 0x287627e87ef1437 0x1d043ccc79b0f31 0x28864e78330943f 0x10fa511c6010c31))) (q (q (w 0x132432c4a258976 0x289622a8a24944f 0x185a514c5f30c2d 0x1fac3ad4a2b8c02) (w 0x28b602f83a70d5e 0x39439187fd0d91 0x28c64dc86f8945f 0x283c3c94a338542)) (q (w 0x284e5098328946b 0x1992379c7bd0de5 0x9bc0f545378a6e 0x11840cf8102946f) (w 0x239c40f800a9473 0x1e8e3f087a29477 0x250641a894100d9 0x117451ec2c50c3d)))) (q (q (q (w 0xe7a520c89d147f 0x119430f4a43881a 0x225c409800a948b 0x291e4cd87dc912f) (w 0x1cea381c7eb0e05 0xa361468a49930a 0x1f743094a4b864e 0x1a543d2852c949b)) (q (w 0x1a4450c4a4f8e3a 0x294652782929433 0x1c2250dca1b0ed9 0x249c0054a538fc2) (w 0x248c0054927908a 0x295e1378a559082 0x2a529ca530e35 0x1d0a47dc82311f6))) (q (q (w 0x26cc197474393be 0x106c21a49df8c1e 0x296e349879694b3 0xe7c1ce83cd06e5) (w 0x297e212843e94bb 0xa72530c5930cad 0x1f142ea4a638502 0x1e82532c7a10d22)) (q (w 0x29a63e28a678fe2 0x29ae40b88b30015 0x1e82536c25d00d9 0x1f2c385498b9316) (w 0x1b72537c7f50e17 0x1a5438e46dd8d36 0x29ce06080fc94e3 0xaa253ac02503d1)))))) (q (q (q (q (q (w 0x54c0364a778612 0x17d41584a79843e 0x71c53b830914f7 0x1e943e5877094ef) (w 0xc16182806c94fb 0x83410783df00ad 0xd541ab839c80af 0x19d2540c00b14ff)) (q (w 0x40a541c30d0c0e 0x14b2542c19f08c6 0x27dc1494a878a3a 0x21640054a898f52) (w 0x1f2c3fa4a8b9016 0x814537864c951b 0x2a3e2f882dc94df 0x193a548c60106f9))) (q (q (w 0x160c3264a938c52 0x19041714a958c46 0x2a5e34a87e285c7 0x195254cc7a50c1e) (w 0x286438c4a9b8c6a 0x72c0f44a19852e 0xf5c1ea8654953b 0x2a8613281ec953f)) (q (w 0x144c28d81550345 0x159c24486548347 0x176e2b385da9547 0x185a552c5930cb9) (w 0x292414b4aa78bfe 0x183c4c389a09553 0x2ab64f782949557 0x2a557c25f03d5)))) (q (q (q (w 0x27bc21a4835906a 0x2ace0e3806c9563 0x1b255ac3010559 0x2a55bc30f0622) (w 0x2a645434ab9901e 0x2af626186589577 0x2afe20684610a35 0x293255cc8791571)) (q (w 0x245c41a46918d22 0x132417a8658906b 0x21e643c800a922f 0x246e41c891b0015) (w 0x2ec07f4a4d8326 0x2b0e1638a449583 0xc5c1564ac5924e 0x2b261778658958f))) (q (q (w 0x199a565c2c70c3d 0xc0c1824acd89be 0x2b3e0c980fe860b 0x2a568c8cf0015) (w 0xc6c03649139226 0x1a5c36d4ad38632 0x1b6e27686768d2f 0xe9a56ac31305b5)) (q (w 0x16942e64ad78eb6 0x2b560fd8ad495b3 0xc5608a831505b9 0x193a56dcad500da) (w 0x11845674add8bce 0x1dbe3f0876e959f 0x8840f54adf8fe6 0x26941474ae18456))))) (q (q (q (q (w 0x178c2f3852d15c7 0x2b9e2f3866695cb 0x10d2574c62f05a1 0x2bae05782910bda) (w 0x2bb61c580790711 0x14a2577c41b0899 0x1fca2acc5530ab2 0x27543264af18fc2)) (q (w 0x1932579c27b052a 0xff42ea4af58c46 0x6fc0de89ae95ef 0x2be614f829d01aa) (w 0xa3a57dc51d0a55 0x137c3344afd84f6 0x1d641d34aff8b4a 0x88403646818d02))) (q (q (w 0x9840364b018116 0x10c0f64b0384e6 0x2c1e13782c1160b 0x1fb212fc25f00d9) (w 0x109421e4b099372 0x2c3606d806c9617 0x1b2587c4250885 0x2c4e0aa8b118116)) (q (w 0x19e258ac5751321 0xb740fe815b0b82 0x19042fa860505b6 0x9b41608346962f) (w 0x158c1dc4b198336 0xc0416e4b1b87b6 0x1ff43bb4b1d8512 0x2c7e05782968eef)))) (q (q (q (w 0x2c8625d84550889 0x1aa2587c4b5161d 0xe9c02887590fd2 0xa3a3acc3f507fa) (w 0x6ec0ed4b23930e 0x19140ab811a964b 0x284a593c2db05b2 0x6ec0ec4a138bce)) (q (w 0x14ac2f1864c9653 0x1fbe3d087ef1657 0x2cb600d801d0541 0xa42597c9cf0651) (w 0xd1a598c60d130e 0x2cce03282670646 0x27aa59ac1bb0539 0xdd42a849eb8316))) (q (q (w 0x2cde2e983890b3e 0x2ce632885e30a55 0x1a4c34a87f30f4a 0x1b32349c71b0e3a) (w 0x1e6c3684b3b9362 0x185407387e50da3 0x212c0054b3d806e 0x6dc14e4b3f925a)) (q (w 0xe9c344875e9683 0x7923afc7890d13 0x18d459f40ef81de 0x2d1605784349687) (w 0x261e30a898715f9 0x2d1e15f84630c35 0x185a5a4c03701d5 0x5cc5a44b4b88be))))))) (q (q (q (q (q (q (w 0x2d3e1b08438969b 0xcc25a8c36114b1 0x17a421a4b53849a 0x15e42954b558a5a) (w 0x119430b4b578a3a 0x2d6e24c8b4e96b3 0x5fc0724b5d816a 0x2d861b0853096bf)) (q (w 0x18725b1c4f701c9 0x14742944b6588ca 0x2da653386fa96cf 0x1b3a4f9c9f30ed9) (w 0x2dae07586ff0f96 0x1e863b687a116a9 0x1e825b6c75d074d 0xfe428146918d22))) (q (q (w 0x1e864d886fc8a07 0x1bf24d8c1df065e 0x291c21946fd8fc2 0x19725b7c41b0c26) (w 0x18625b8c3d1079e 0x262c57d4b738be2 0x5e44ef4b758c1a 0x2de60e582aa96ef)) (q (w 0x1bfa4e2c9c50c25 0x2a5c37f46958d2a 0x1cf43938b34952f 0x1a74067898896f7) (w 0x26260ad811c8d3b 0x2cc2591cb230c25 0xb1c4e44b7d8136 0x2e0622e861696ff)))) (q (q (q (w 0x14ea5c1c2c51391 0x2e1e1bb8b858a3a 0x17a5c4c9f501d5 0x1a6c3694b8b8d5e) (w 0x1b363f086cc8d37 0x1e92369c5750c99 0x1c3c02f47a5951a 0x964036425384a6)) (q (w 0xddc29f470f84ce 0x2e36067829e951b 0x193450bca170ba9 0x2e4656f8432971f) (w 0x29c437f4b938ca2 0x29c62f684328dff 0x1c643b68b958526 0x2d9e1b08b668e33))) (q (q (w 0x1d4a5cbc1af055d 0x2e663b6838b0fe2 0x2e6e06580c7135d 0x10ca5cec279051d) (w 0x117c30f4b9f8bca 0x2e8e4dd8b8c9743 0x26625d2c4970865 0x14a25d3c5230a4a)) (q (w 0x106c1b0843514fa 0x2eae3d2852a9753 0x2eb62f385eb0ca2 0x193a5d7c0af01d5) (w 0xe3256fcba515be 0x12d42434ba587f6 0x2ec6264843e890f 0xa825d9c5f30879))))) (q (q (q (q (w 0xb0c30f4bb584f2 0x2ee62b3865a976f 0x3ac5ddc9f50521 0x1fbe3f887ee977b) (w 0x14745948b690a55 0x3a459d833096d3 0x2f060578bbc977f 0xe9a5e1c9bb0655)) (q (w 0x127c32747638ec6 0x2cc25e3c629178b 0x1fc43b680b514e2 0x1872538c6110fba) (w 0x27bc2194bc98c02 0xd025e6c2911797 0x180c30c4bcf84c6 0x214078804497a3))) (q (q (w 0x29de15a8a7681e3 0x2c6a5e9c5910ca9 0xd6432c865708f6 0x296c3bd447b8bee) (w 0x112c3bb87508ef7 0x16dc2a34a5b8712 0x291c2184bd58c0a 0x1a8e3ec86a2948f)) (q (w 0x1f1a5ebc0c3089d 0xa725ecc7df0fc2 0x1f643a44bdb842a 0x1fa433f80088e93) (w 0x14c0c7813c8cff 0x2f7e311866697bb 0x2f8621084d90895 0x2b725f1c56503fd)))) (q (q (q (w 0x2bc43274be5931e 0x2f94598471b8e36 0x2fa640f806c97cf 0x188c5f5c98f0c9d) (w 0x2fbe38d829097db 0x134626a83ad09a1 0x2c8a26ac5b70a91 0xfe42ea4be597ca)) (q (w 0xeac1d984cc97e3 0x2fd620d844e97e7 0x194a5fbc04303d1 0x2fee2c18bf9931e) (w 0x2ff614482e705b9 0x194a5fdc48917f5 0x263c5494bff8b06 0xfbc1f485de9803))) (q (q (w 0x277618789dc9807 0x19ee33d85f10cf1 0x1f6a602c03d0121 0x26c1484c078eee) (w 0xc7418f806c9813 0xc7e1368a6c863b 0x29b61f783ed0cf5 0xe7a605c2791645)) (q (w 0x19ea606c021004e 0x303e5818ab709da 0x30461aa8357072d 0x304e5d68693051d) (w 0x3056185830900d9 0xe5a60bc59f0a8d 0x11321e7c3d5079e 0x167c3324c198186)))))) (q (q (q (q (q (w 0x6440cf84d09837 0xf6c2b083b8983b 0x1c6a60fc5df0bc2 0x36c559471b8c46) (w 0x2a559c2ad0556 0x2fcc005491f923e 0x2b4640d8ad09843 0x10ca611c48917d9)) (q (w 0x10b42964c258836 0x1c84147442d8bd2 0x1bfc0ec4c278e8a 0x291c3084c298526) (w 0x9641a24a478836 0xd22615cab700da 0x16ec33d4c2d8582 0x141c0d089e3156e))) (q (q (w 0x16d42c685dc93c7 0x30c61348c02985f 0x30ce45c88b3183d 0x16d46198273181d) (w 0x205c45984b313f2 0x21c2459c40d1172 0x122446789f914e2 0x10341348c2f1862)) (q (w 0x203c567880a9173 0x21ca467c0230042 0xd12607c8e713f2 0x303c1728c33860e) (w 0x2d405788cf13c6 0x10341348c2f0136 0x1f843f98a931662 0x9e424486110fbe)))) (q (q (q (w 0x21ba45ccc311172 0x122445c88b314e2 0x291c29385ee9167 0x1f6c3fe87cf0836) (w 0x308c46347cf8c22 0xecc00548b99166 0xdf42a281e68767 0x15162ef8357004e)) (q (w 0x21321b9c35506e5 0xe6a463c0b5015e 0xf6c21483730a8a 0x9a4618840d0bc2) (w 0x278e2448be68a8b 0x2bc42c89f91099 0x151402189e3016a 0x9a420685e10b1a))) (q (q (w 0x14c26945459862 0x307a1eec09107ba 0xc1447b49e39822 0x278a608cbdf1096) (w 0x3074230851908f2 0x307e134840d0c8e 0x2f9c5f680b51115 0x1224288834905e2)) (q (w 0x8b42ca85dc8a23 0xb9423c832309a6 0xd2428c815f05e2 0x21ca2cac269068e) (w 0x2f9a617c80f060a 0x14442ca8199118e 0x182c2148647059a 0x151460f82690912))))) (q (q (q (q (w 0x103445988b91862 0x10444f245118852 0x23bc26f88f68a8b 0x212c26f88388b2b) (w 0x1fec6088595060a 0x165630887db0ffa 0x1654183881f156d 0xea41d884cc8b2b)) (q (w 0x11f423f82dc899b 0x191c2148c209167 0x2a4c2ca83449173 0x18443ef87e10fe6) (w 0x151417884cd0912 0x14442688c1d04d2 0x2a4a2cac6470852 0x9e459a48c795e2))) (q (q (w 0x232444888f111df 0x1f8439187f31526 0x27963ed87df0ffa 0x14442ca88171171) (w 0x188c3e7864a8b2b 0x2a4c46488f704f2 0x18443ef87e10fe6 0x2bc601088b88f9f)) (q (w 0x15122cac5110b2a 0x79a2a2c269032a 0x2adc3e74c1f804a 0x2bc55547cf860a) (w 0x1f3c40d880b1863 0x30d62b3864a8f9f 0x4cc21985e50426 0x1f843f984890136)))) (q (q (q (w 0x1f743f8876d0fbe 0xb7c2fc82d88267 0x9a460f88b885b3 0xb7c166834085bf) (w 0x9a417885450f9e 0x133426884890c16 0x14442ca86470852 0x22ac618885085bf)) (q (w 0x133457882de899b 0x184216fc5110b2a 0x112429f41338266 0x134660088c8899b) (w 0x206a288c7bd0d65 0x14622a2c8b91816 0x103c01f83dd08f2 0x14622cac461183a))) (q (q (w 0x152a359c3ed07d2 0x2b3c47885190722 0x6bc061859f0b4a 0xa7414f86230cca) (w 0x232447b84d704f2 0x2adc1828c1111e6 0x307417881330d66 0x191c214859508c2)) (q (w 0x1f6c3fe87fb0e46 0x1f7c3f087f31526 0x134a3e7c4890c22 0x233a1d4c3a90762) (w 0x38417887cf0266 0x30ba1d8c48914e2 0x2a4c53883b10752 0x18443ef87e10fe6)))))))) (q (q (q (q (q (q (q (w 0x191c21485950912 0x188c32743b185be 0x122454988f709a7 0x274c13c88c88b2b) (w 0x1c8455c80b50522 0xc142ca87f90e8a 0x191c21483a9156e 0x159c09782108753)) (q (w 0x188c0fe864b05b2 0x1224491896f13f2 0x8461d88980825f 0x2a4c2cacbed11ed) (w 0x18443ef87e10fe6 0x4b40fe82d88f9f 0x2cc2467c8cf13f2 0x193a478c88b016a))) (q (q (w 0xd124b7c6230912 0x2b3e3238429183a 0x29c43ef88c710e5 0x2b3c17288c78c22) (w 0x84624483b10422 0xec601180211471 0x2b3e0d7859f0a95 0x23dc14e86230cca)) (q (w 0x1fec3f98a9313ca 0x1f7c3fe87e10e46 0x184413c84890fb6 0x57428c8a390722) (w 0x1b455b84d102be 0xce41d886b3060a 0x191c2148c1d0912 0x15d4325415d88c2)))) (q (q (q (w 0x248c1c8c6230673 0x1fcc1d8c00b125a 0x134630887df0fc2 0x233e08f8829119d) (w 0x1b6e3208b170db5 0x1224467806d09a2 0x99c0ae82f101c2 0xb7c108826304b2)) (q (w 0xfc42cf85d289a3 0x18f427685190cf2 0x207c0368bed11ee 0x1f1c5498c0f11e6) (w 0x18443ef87e10fe6 0x191c2148c1d0912 0x47c0ae84d108c2 0x1acc13382590462))) (q (q (w 0x3074230821104c6 0x134616f86470852 0x9e436d8bed11e1 0x203c438815d00da) (w 0x1acc133825914e2 0x3074230821104c6 0x122416f86470852 0x2fba0aec2e509a2)) (q (w 0x5744634211816a 0x576535848909a2 0xf76207804107b9 0x6641ee83051301) (w 0x2bc5b743dd8966 0x215233cc85f09a3 0x1c8c3f98a93171a 0x1f6c3ef87fd0fc2))))) (q (q (q (q (w 0xf74359c2790c22 0x122421486470cf2 0xb5616a820c87bb 0xb341a448cf826a) (w 0x66430583dd11e3 0x179461a43dd85e2 0x248e0fe8433041e 0x202c51cc0af17cd)) (q (w 0xf7624483dd15e3 0xb6410380bf0269 0x6640368305022a 0x2c5e133825905e2) (w 0x122433c84290d66 0xf7624483dd15e2 0x12241ee8a3910a5 0x10cc2f2833887bb))) (q (q (w 0x2bc19cc7f30eda 0x213444287e10fe2 0x184453887df0fba 0xce21eec48907ba) (w 0x1f7c3ee87e10fe2 0x230442880af0c22 0xb7c2a2815d07ba 0x5765fd848911f6)) (q (w 0x14c16fc63f0269 0x191c4118c208673 0x1fa437043dd8852 0x26c07f45458d5a) (w 0x182c214846716de 0x307445c80210046 0x18fe24484290c8e 0x2c268c4d11015)))) (q (q (q (w 0x10a45f984890c7e 0x18fe0ae83dd0c8e 0xe0627c83810895 0x15222a2c54500bd) (w 0x10b421846b3835e 0xc1402988ce885b 0x1b8613482e5068a 0xc141f783e90bb9)) (q (w 0x9a41a282df00a6 0x188c4a742df85ca 0xb7c2b3864b0dc2 0x1f843f984890266) (w 0xd1418386110fbe 0x10a460e82e504d2 0x167c2ed42df8c8e 0x104c31186650c96))) (q (q (w 0x29c416f83a91116 0x1f6c3fe87fb0912 0x18443ef87e10fe6 0xb941348345060e) (w 0xb7e3238429183a 0x3fc2cf850f0bb9 0x4cc31186650b1a 0x84407884b13f2)) (q (w 0x30c16f88291062 0x9a41a28307053e 0x9e43238429183a 0x1fec391848914e2) (w 0xb9430887db0ffa 0x192c2f2897c85bf 0xc121d4c4890ace 0x24b219cc2e50672)))))) (q (q (q (q (q (w 0xce4097800b0722 0x10a460e84890752 0x1f7c3f087f30c8e 0x18443ee87f10eda) (w 0x4be172813305be 0x4bc4a48391129d 0x1f7c3f087f30912 0x307461982df0c22)) (q (w 0x4be17286470852 0x1f843f984890761 0x4ce16f86110fbe 0xc1c17286db1855) (w 0x99c099830714da 0x10a460e812f04b2 0x28b2097c2df0c8e 0x21e2099c4e709ca))) (q (q (w 0x4be097848914e2 0x17d407f85050ced 0xc1c16c82db025a 0x7f43218bed1096) (w 0x20c4010880f13f2 0xb9409780231052 0x29c43238429183a 0x2a4c2ca812d8912)) (q (w 0x18443ef87e10fe6 0xdec2a8412f8912 0x27940d786050b7a 0xd24160812f053a) (w 0x9e43238429183a 0x207c3ed87fd0e46 0x239c53888ed181e 0x1f7c3f087f31526)))) (q (q (q (w 0x4b446382f10c22 0x18144f2412f8912 0x65c55b84ed0cee 0x99c0368bed11ee) (w 0x1304097826304b2 0x231c476881f11ce 0x23ec31f815d025a 0x1f7c3f087f31526)) (q (w 0x57448784890c22 0x2bc5a7412d95a2 0x12240058859025f 0x18443ee87f10eda) (w 0x27e40578922832f 0x12240cb88291016 0x1f7c3f087f305e2 0x18443ee87f10eda))) (q (q (w 0x202c0578718832f 0x12242148197162e 0x65e30887dd0fe2 0x1db40cb812f10bd) (w 0x122430887dd0fe2 0x4bc42a4197921e 0x1fc43f9876d1526 0x18443ef87dd0fc2)) (q (w 0x28e442d412f8912 0x4be2448197025e 0x1fc4057876d169d 0x29c43ee884d10f6) (w 0x18fc47d812f0c22 0x4b6244812d02ba 0x1ff40f7872f05a1 0x5761838b3e825f))))) (q (q (q (q (w 0x1942097c12f041d 0x302c4554197931a 0x2a82096cbfb025a 0x1fc438c42df8086) (w 0xaa415b84d0860f 0x2a4c40f82890602 0x18543ef87e10fe6 0x122445c8023004a)) (q (w 0x183a19cc12d07ba 0xb6a0cbc623032e 0x7f6144864303fa 0x8321c8c0430209) (w 0x305402982131636 0x12cc476881f11ce 0xd221d4c30105e2 0x202c60a43b1856e))) (q (q (w 0x4d402983b110be 0x274c083809b015e 0x1d14397872105a6 0x2a4c3f687f90ffa) (w 0x12241d4827b0c52 0x27e21d4c2f10332 0x7f642a885903fa 0x26021d8c48916dd)) (q (w 0x23b45f443a98752 0xc041858c0107bb 0x964133834309a3 0xbc424481990752) (w 0x7f405783b08a1f 0x99c268850f056e 0xbc424483a904b2 0x19e415b834283fb)))) (q (q (q (w 0x99c26882f103fa 0x12240cc83a904b2 0x7f42448c0083fb 0x4b6096833911f6) (w 0x29ca0fecb910c9d 0x2f9a19cc0230042 0x275414b43a9816a 0x11f423c86768763)) (q (w 0x13462fc867688fb 0x4b42448a711571 0x1b92096cbfb14d6 0x4ea287c7130f7a) (w 0xb5602982eb05aa 0x1eea2c6ca0f0fb5 0xe9c2d7875b0fd6 0x2434386d48b2b))) (q (q (w 0x190c16d45db8226 0x19e605289ae8c7f 0x96e135825b00d9 0x4f2343c7fd13cd) (w 0x17ac29540bf817e 0x22e0458a788dab 0x1cba16ac2d50609 0x3dc28a46db8ffa)) (q (w 0xecc08e40f78692 0x18c370c0530276 0x832372c2d505e2 0x4ec0ac8323044a) (w 0x1c4e1788c2c8647 0x1c5a38cc4970f9d 0x1cd2097c9d3025e 0x1cbe16987218e8a))))))) (q (q (q (q (q (q (w 0xb5438c8c0b11ad 0x4b447d86e5156e 0x1f8c4d185308e33 0x23a439ac61506c2) (w 0x1ef631489908edb 0x1db62b38abf0ed9 0x1e405b836b0029 0x93c06a85d50012)) (q (w 0x1fac34286af00be 0xe9c3ae875b0fb2 0x6dc0d9814b0b46 0xa7414f8c110cca) (w 0x1c8c3fd87c70d32 0x12843fe87e10e8a 0x1f6c3ef87e7091e 0x23cc023860f032e))) (q (q (w 0x9e4311876d0646 0x239440e88eb1122 0x159c3de88c911ee 0x1b9455b82d505e2) (w 0x9ec59840158e26 0x41c39787e6808f 0xc8e04d81390c22 0x1b40ac80f70271)) (q (w 0x135c178820f044a 0x1f6c3fe87fb1822 0x1b9455b80150c1e 0x18a413d812e81ef) (w 0x3dc13d86290646 0xbc40968719002a 0x23ec178834511f6 0xc2c3708c14802b)))) (q (q (q (w 0x5415b833f0602 0x244c47d82f1025a 0x3de04d8138802b 0x4be39887f10ffd) (w 0xd1205fc053017d 0x23ec178812d05aa 0xb563418008844b 0x302c191c9871191)) (q (w 0x89648982250d07 0x2fe17880bf1829 0xd12342c0af13a5 0x10a40968015017e) (w 0x244c11288fb05e2 0x2fe2528210802b 0x1132108c51100bd 0x2ae2112c41b019e))) (q (q (w 0x12941d44015802a 0x147429e4015802a 0x3c2288c5a50753 0x89c5f140f18042) (w 0x17161f785c48d33 0xdf21bdc35706f5 0xfb4277437d86ae 0x13c61f684f089df)) (q (w 0xdc22e1c3ef0b85 0xd64213437186aa 0x74e01281d2884f 0x17020e7c025039d) (w 0x940e845c187de 0x37e01180de83a3 0x105206ec02301b9 0xfa420b441587d2))))) (q (q (q (q (w 0x116010804487d3 0x2c4a20bc3571521 0xfbc58043ed87da 0x1abe1618b7287df) (w 0xffa201c3e10805 0x7c1bc43ff87c2 0xe600c803886f3 0xdb201dc0190075)) (q (w 0xf94274436d869a 0x16ce1f385b289d3 0x10022d7c3e70b5d 0xf9c2d8440187c2) (w 0x70e00e81c28b63 0x70206cc01b01b1 0x740e241c1803a 0x1b861628a84838b))) (q (q (w 0x2b52372c281053d 0x109424347138512 0x1c661808bfc890f 0x2f42391c2c51489) (w 0x29fc52e472f857a 0x1d761a98ba68eb7 0x2b6a2cac3e70b29 0x18c599476d8512)) (q (w 0x1d661f087588f9f 0x278a3efc01b1735 0xaec55947fb9806 0x263458008901f) (w 0x17a345c6b100bd 0x1ad402f46ad8d5a 0x1fe35c807e80bf 0x262358c6bd0131)))) (q (q (q (w 0x1b7c0a640998d76 0x1ad637581ac829b 0x6b235cc6e90359 0x1d841d341ad8dda) (w 0xf2e3b283ca874f 0x157a23bc78308ed 0x1f442f7455f8f6e 0x1af63e985ee8d77)) (q (w 0x17ba36fc7d70bdd 0x1ff404c45ef8faa 0x1ae63fe86b88133 0x1d5223bc7fd08ed) (w 0x1f2c3d846e98f96 0x1bb63e587c88dd7 0x1dfa3aac79b0ead 0x1e6c35847578f36))) (q (q (w 0x1cc63f887308d63 0x1aea35ac7f10d69 0x1f8435e46bb8fe2 0x1c363a2870c8d7b) (w 0x6b2380c7450e01 0x1fa435641ad8e8a 0x1d163f587868d5b 0x2b5a16ac7eb05a9)) (q (w 0x1f643a647618fd6 0x1afe3ec86be8e9b 0x1bc2362c7d90d89 0x1e3c35246f18fb2) (w 0x263c780088d4b 0xe9a02fc78f00bd 0x1cdc35343a78f1e 0x1b0639b86c08d4f)))))) (q (q (q (q (q (w 0x1b9a36cc7370db1 0x1cdc37b46e78e6e 0xd561aa800a8def 0x2a1d5c3ab0015) (w 0xed4005435986b2 0xd2e1a5800a876b 0x2a1abc3570015 0x24440054737904a)) (q (w 0x2e495800a8ecb 0xde21dcc8290771 0x244a1bcc3e3069e 0xfac1bd477f9062) (w 0xdf61f5837c86f7 0xd2a1f5c3eb082d 0x9c1ab434b904e 0x105e00b873686af))) (q (q (w 0xee239bc82f0ec9 0x18e424343b99062 0x1d9641e891e890f 0x2bca005c8490015) (w 0xbac3b647838c52 0x1e1e3048a008edb 0x110a3c7c77f00d9 0x1ec62fd879b86aa)) (q (w 0xa7a3dbc2790539 0x17ec22147c984f2 0x1b408a82d88f97 0x148434347d1860a) (w 0x1f562fa8a8e8fa7 0x1f423ebc51f0d0d 0x1f46172825904ce 0x1f6613e827f1351)))) (q (q (q (w 0x1c6608b86450e31 0x24601f84110121 0xb8e144831705c5 0xa443f0c9850e49) (w 0x1fae13c87c90fd3 0xaa4156860903a1 0xb0419f47f18512 0x36c3f847fd84c6)) (q (w 0x1ff419f82590e1e 0x1fc618082e5056e 0x1ada40fc68f0f21 0x104c2f046b785d6) (w 0x8f42b58a2c904b 0x250c41b89ae9053 0x17dc21f48319232 0x217e0ab80de90b3))) (q (q (w 0x21e644d8895135d 0x9d2445c2811681 0x159c295427580c6 0x231e12385d49173) (w 0x1a72467c1b303b5 0x6cc3ef48e78502 0x23b60f889ae91d7 0xca2475c1b711d5)) (q (w 0xa045c648f7847e 0x244e08e813a9223 0x26004870703ed 0x28b248fc5171235) (w 0x1efc2d7492387ea 0x15e45b0492b80be 0x3de08380f6925b 0xa4234ec69d0e2d))))) (q (q (q (q (w 0x288c4a94949815e 0x1cec4c2828e929f 0x167c359497d91ee 0x19924c0c6650f6e) (w 0x107c21949e39406 0x904024820493cb 0xa0434e894893cf 0x149435c469d906a)) (q (w 0x1a74545452583e6 0x1ae601b81de8d3b 0x27e6018817d01d5 0x28e626d84e31459) (w 0x28ea52ec2f31549 0xd845aa469d8d3a 0x8945b1843294db 0x29e628e853e94e7))) (q (q (w 0x1dcc5394a7f8376 0x1c5c38f87770da2 0x1992539c0cf0836 0xd642fe4a858b4a) (w 0x2a462d18760951f 0x2a12550c53303a1 0x2ace317832913f6 0x2b5624584950ec5)) (q (w 0x186256bc2210b81 0x27fc2254adb8572 0x2dc4cc4af18cc6 0x8ac0e74af3814a) (w 0xd6c29641cf8a8e 0x2c4e0d7854c9603 0x2a1258bc17f1235 0x18bc5664b1b8c5e)))) (q (q (q (w 0x2a424c84329667 0x2d8653485ce9683 0x2d025b1c7770d91 0x5c44404b919336) (w 0x299c3a94b9b82fe 0x2f8e1c5852d174f 0x100620086810ecd 0x26145f4c73b0651)) (q (w 0x2dac0ef4bef93a6 0x2fce375871c96d7 0x112c3318375182d 0x2ff6524832a97f7) (w 0x9345f7c0af17dd 0x640734c019476 0x2fbc51d4c038036 0x303e2c98a5497df))) (q (q (w 0x303c32e82f71571 0x106c5a04c1182e2 0x2ff65fe89d2982f 0x304460eca3b015e) (w 0x195429088b89823 0x3245a18b8b05aa 0x2d7c599802b019a 0x117c45e817f1782)) (q (w 0x1dcc4d18a6d116a 0x1c7430b8a0f0da2 0x274c30187170e3e 0x22c445b881504f6) (w 0x8e460888ad1156 0x2bc5f7824b047e 0xae456848b99802 0x2d7e47d865916e6))))))))) (q (q (q (q (q (q (q (q (w 0x23f422f8c171205 0x1c743b989a314da 0x9ec30b89490e3e 0x232c47188750c06) (w 0x2bc5af82f705e6 0x2dce3018ada96bf 0x22aa5e0c8fd11a2 0x1ac2457c8af16e6)) (q (w 0x1a3c20f810b018a 0x7d45b687631352 0x2bc13d81f303e2 0x2fbe5b98ad0818b) (w 0x30060d780c30565 0xd241a1830b0e1d 0x1aa260bc2b91823 0x80c02881f50d02))) (q (q (w 0x188436f4c1f840a 0x30862b385270caa 0x1a3c064816b01c9 0x14845b687631352) (w 0x307c119852b0a3e 0xdac1b3848b1842 0x106c5a08b450866 0x2f0422f890313f2)) (q (w 0x180c13d8a6d0c2e 0x208447c88ff11c6 0x1b444fb80af1196 0x268c385871f0ee6) (w 0x312410cb1f0e3a 0x814101804f0096 0x1c74385871f13ce 0x2fbc41040c5963e)))) (q (q (q (w 0x2d12410cb5f115e 0x27dc3b982930bda 0x22be29687a90f4e 0x1a7454588b91041) (w 0x1acc0ec469d906a 0x168c2b485ce8d67 0x107424584329043 0x2d0628f852a9173)) (q (w 0x16943314b5f8ad2 0x1a7634e89269783 0xcaa60fc6f10389 0x2a610cb3313f6) (w 0xbcc608469d8d3a 0x30ae2bb8b6c9823 0x44c0e186f30dad 0x32c10d81a708ea))) (q (q (w 0x2c6c3338665018e 0x1b9414e8ae905a6 0x1ce44dc86db141e 0x1b5e31782810656) (w 0x1bce1cb80890089 0x200c617c6eb0a75 0x1a7634e88969007 0x2d7c29883670ec1)) (q (w 0x18bc2d486649867 0x173c1fa8a90986b 0x138c3334a918baa 0x1a1a61bc62f09c7) (w 0x198a61cc35106a6 0x199a61dc3e707ca 0x27dc3424c3d828a 0x10742368432987f))))) (q (q (q (q (w 0x5a40a580e49883 0x31160bd832e9887 0x8e41944c478496 0x312e0b4832a9893) (w 0x31361a8834d0869 0x43c2488c4108ed 0xf042554477883a 0x1e1420d8a590866)) (q (w 0x12aa3c2cc410d5a 0x10d2627c6890f12 0x13e2628c4330782 0x1d82629c3f5092a) (w 0x9344ef4c5598a2 0xf841f2850093bf 0x1a3414387d298af 0x283430a47d38ec6))) (q (q (w 0xca262dc79718b3 0x317e4cf8c5d849a 0xcaa630c6150fce 0x1f9c4cf8c6382fe) (w 0xa044664c658c22 0xdc0ed4c679872 0x31ae6288c4e98d3 0xcaa636cc410866)) (q (w 0xff45c54c6f82f2 0x2db2548c5d51522 0x30fc3f34c718fb2 0x103428b4c738c2a) (w 0xc40b780ea98eb 0x31e6204851698ef 0x1aca120c24103bd 0x31cc51d46b38b3e)))) (q (q (q (w 0x199a34eca8b0d3a 0x31ce507851509ae 0x1d8234ec69d1069 0x2d7c6198c7b8aee) (w 0x31f63a188f69867 0x1a2a63fc02b03bd 0x23ac14f4c8182f6 0x6cc0ec48eb853a)) (q (w 0x2236123888c9907 0x2062642c5210a55 0xd342184c87965a 0x51c1694c8986a2) (w 0x12a63af84a89917 0x1d7e0b580cb01d1 0x323641b89191459 0x309a38ac71504ad))) (q (q (w 0xdac5aa4c8f84f6 0x2e2a648ca671336 0x9a400a47038e06 0x2db429089a8802b) (w 0xa04065829e9927 0x325e2d5853a992b 0xb4a64cc2170b29 0x85c0ec41418282)) (q (w 0x5041954c9b8436 0x32762c686668283 0x2faa64fc41f0869 0x250c6464ca1892e) (w 0x1fcc3b78430991b 0x32962c686109947 0x12945f64ca797be 0x2cd45018b1a9953)))))) (q (q (q (q (q (w 0x125c4e84cab8502 0x280e5018b8c93a3 0x281a656c2811666 0x2e645a24a07849a) (w 0x2e661a78351069a 0x174a657c5ff1695 0x1d5c3954cb1942a 0x123c651864e9967)) (q (w 0x5c45a44ca3883a 0x1b643b14cb58152 0xb4416985570226 0x1b6616980950227) (w 0x32de206845f0a35 0x32e629485e90861 0x73e30081cf0a99 0x2a4a65dc5830a55))) (q (q (w 0x10b45a74cbd93aa 0x1e8c3b78361085b 0x32fe24b864f0fe6 0x2fee3bb8a0f17f5) (w 0x330632689d5051d 0x137c3314cc38aea 0x268c3fa864c998b 0x332665d8583198f)) (q (w 0xa3c38e86951649 0x33362cf853a9997 0x1732667c6cd0f2d 0x28843294cd1942a) (w 0x2cd42f6844a9443 0x1ed43d9872d0eae 0x112a669c1bb0a7e 0x17ac2f48b351966)))) (q (q (q (w 0xa1416a4cd399a6 0x15e45b442838506 0x3244d74cd58486 0x108c4cc4cd7819a) (w 0x15c45a04cd98842 0xab40e68b0c9683 0x2c3615b8c150556 0x10f266dc0a70521)) (q (w 0x1bac3944cdd86e2 0x6ec59a854119bf 0x12f405d843e8a83 0x1d363a68b6c99c3) (w 0x17a4671cab10525 0x2ad2457c8af0bd6 0x266c5754ab58512 0x17241c44ce5930a))) (q (q (w 0x1dc43d586e90a76 0xddc5d48a590ed6 0x186a673c3610a3a 0x97a674c6030572) (w 0x2d43f5425f84e2 0x2e34659822499d7 0x3e0078ce299db 0x2d3c671ca7d0a61)) (q (w 0x8ac33a4b4f86c2 0x1bb439f4cef8452 0xcaa679c5d519e3 0x33343394cf582da) (w 0x33de54f8370999b 0x33e621f83d506e1 0x1eca67dc4bb0cb1 0xddc6694cfd8eae))))) (q (q (q (q (w 0x33fe0b980e499a7 0x34062ff86350bf9 0x340e2268b6301c9 0xca2682c4550c35) (w 0x1c5a5bdc24d16f6 0x27cc0724d078d0e 0x22ba4f9c1710866 0x1bfc35c48af815e)) (q (w 0x342653e84308dff 0x2522685c0af0fd5 0x90c35c4d0d9492 0x34463ab871e9a1f) (w 0x29ce0578a731341 0x10cc225899b0ef1 0xd22689c4990836 0x345e0ca8d1584da))) (q (q (w 0x200422585e51989 0x14ec3d987af0eae 0x1de4533852c8f5f 0x346e26f84f89a33) (w 0x185a68ec99b0865 0x34863008d1f88b2 0x348e31c84b50cb1 0x174a692c5790b9d)) (q (w 0xaf430c4d2787f2 0x34ae50f832e9a53 0x34b633984d70a02 0x3462697c2c70c31) (w 0x12545794d318a3a 0x17945664af38916 0x1ddc5078d33889a 0x2d3269acc630e72)))) (q (q (q (w 0x8842e24d37814e 0x14ea69cc5e10bae 0xff44914d3b8f56 0x34f625a843e9247) (w 0x28e269fc62d1459 0x169454286690c56 0x350e1b287d89a83 0xcba615c5691855)) (q (w 0x1eac3a84d45847a 0x112a3a8c3890a76 0x18ac69f4d478836 0x2e5e13b8b969a7f) (w 0x314c6a4ca1b0861 0x19a26a5c49506ba 0x32c62d4823d1962 0x1426a6c0df0205))) (q (q (w 0x353e35686a98d52 0x140250dca1b09f9 0x20046994a1f943e 0x34ce39587270eae) (w 0x2a4449183c709f1 0x16a42d1862d145a 0x19a4566816d0302 0x1e5c3e38801065e)) (q (w 0x178c29d4a918e7a 0xf541b94d51950a 0x19a450a8d2687ab 0xa361468c62942b) (w 0x1402517ca2f0f91 0x1c3c1a04d5387f2 0x33f667e84509aab 0x40a268c4d10559))))))) (q (q (q (q (q (q (w 0x18726abc0c302c2 0x356e3018d59857e 0x2e125c3c5a5170d 0xe042184b858b4a) (w 0x24c06c4d5d8f32 0x35862ba8b8e9abf 0x3a268ecd1d0f29 0x2f7a6b1c32b1676)) (q (w 0x28743274d65941e 0x106c24b8ade943b 0x16a42d18a2c95bf 0x35a622c861c9acf) (w 0x28b46b5c6250c99 0x35aa414c23d1052 0x169c2e9456b8ad6 0x35ae55882968b4f))) (q (q (w 0x35b62988ae5198d 0x2db26b7c361115d 0x17945e54d718ade 0x2bc56e864f1292) (w 0x27dc3b78b949797 0x2f2c5cac7f90fe6 0x178c3254bcb815e 0x35d615e8a229ae7)) (q (w 0x355250bca170ca5 0x35560ca8185182a 0x13460a8815509a1 0xa3a6bbc57515f5) (w 0x26145338d798daa 0x35ee2ba81df0df6 0xa3c6bec0ab0fb1 0x180c4e54d7f852e)))) (q (q (q (w 0x2e265c482969b03 0x285a6c1c0a702e2 0x178c2944a178486 0x333626b8ccc9b0b) (w 0x28b26c3c6eb0ee1 0x3f2270c4e109b2 0x17fc4e44d8982c2 0x16941268a129393)) (q (w 0x6041984b7b96f6 0x2b9465f4d8b8496 0x266c2184cbf86c2 0x267c1944d8d8f5a) (w 0x193c27b8bde9b1f 0x1c5c4ca8a0f0fe6 0x13de3118279051e 0x19341e3848d16d9))) (q (q (w 0x189c3274d918c9e 0xe226cac48d1b27 0x11125d3c529174e 0x278c3db4d978176) (w 0x15342a381af0b3e 0x309e13c8c2693c7 0x1edc39289851739 0x2b416a4d998376)) (q (w 0x18042a6409f813e 0x366e06780e8815b 0x3676067837717e9 0x367e3338a3509f9) (w 0x201a6d0c5ed089d 0x5fc56680e90d36 0x146423c87fa9b47 0x1140428087196e))))) (q (q (q (q (w 0x369622f840d073e 0x1bac15085eb0a7d 0x369e3c0877d0e5a 0x17a41508cdf0a7d) (w 0xddc6d3844f0bda 0x6cc4d74da7819e 0x1e2c27449af836e 0xf1c2a984a89b53)) (q (w 0x193c5ef866508da 0x29c4e6880115ea 0x2e343f587250e4e 0x36ae13c8623019e) (w 0x36b631285730c99 0x184a6d7c2650bb1 0x1d42804db18fb6 0x13441f7407580f2))) (q (q (w 0xc3430383430682 0x1dc03c85d489a3 0x6540c2806c9b67 0xa3c2f5852c9b6b) (w 0x36e62f58b229b6f 0x36ee10b82150a79 0xa5a6dec6f10d15 0x10f404d835b149e)) (q (w 0xaec4bf4dbf887e 0x2a7615d8a9c9b83 0x14aa6e1c49914e1 0x2b74147498b9316) (w 0x26364c68af49b8b 0x19fe33f874706d9 0x184a3a3c6091619 0xe0254bc1d9152e)))) (q (q (q (w 0x129c6b8438189b2 0x2b744d4864d0926 0x28405885e704fa 0x364a586c297051e) (w 0x2eac54a44938926 0x127c0538be69ae3 0x1b406d82b097cf 0xb04136825d182a)) (q (w 0xac628f8c9280db 0x184a649c3f909f1 0x14a24c5c5eb1316 0x371e21a8d938bd2) (w 0x19324c5c98b1645 0xa4a6e4c6250ade 0x192a6e5c27f013a 0xa2c5474dcd973e))) (q (q (w 0x18ec0054dcf8772 0x53e0a78b109ba3 0x2bc2588cc9d0c21 0x1ebc2f18c9d8bd2) (w 0xaa23d7c37709be 0x352427c42a994f6 0x28061ab8a0094f7 0x21825e2c6231789)) (q (w 0x30926a4c0b5014e 0x2c243274dd3894a 0x3aa584c281166a 0x3726eac0ab005a) (w 0x1040f6415782ae 0x37662b085c49baf 0x2e2a68ecd1d09f9 0x135c60c4ddb89c6)))))) (q (q (q (q (q (w 0xc3c2dd86749833 0x377e18083409bbb 0x7aa6f0c4110bc1 0x10f26f1c021004a) (w 0x91c45d4de586aa 0xf5c1b94de79202 0x37ae24486589bd3 0x2cfa6f6c45f176d)) (q (w 0x18a451d4def93b2 0x5e424c8d1c9be3 0xdcc1eb85e09a3b 0xfc4014839a9be7) (w 0x375e1368dd69beb 0x35da6fbc1570559 0xb8a663c575198e 0x941574df982ae))) (q (q (w 0x33e42204dfb8046 0x37c66f8864c99f3 0x13ba6fec4d709fd 0x37fe33a867302be) (w 0x1fcc3b787a31971 0x33f429d4cb98ca2 0x2bea67ec377019e 0x2e4a700c5791512)) (q (w 0x380e20d84a50152 0x157e2d081f50abd 0x1eb22f7c7570bdd 0x6f40f9853f0d6a) (w 0x177a35ac2810a3a 0x74a6ecc5e11bb2 0x179422542298452 0x3672702c4df159a)))) (q (q (q (w 0x346628e83611a32 0x381e1af83651331 0x2a32704cdc91b21 0xfec2804a8d8a3a) (w 0x382e4e6865287f7 0x36d2706c5a50f5d 0x383e1a0834304ba 0x28ea5e7c2f3179d)) (q (w 0x37dc58e4e118c5e 0xaaa6fbc2e90512 0xc4e14481c70626 0x37da1bdc02706f5) (w 0x2b626fbc3010c76 0x384e2bc8b5714d2 0xaaa668ccd10cd1 0x10d270ac3010512))) (q (q (w 0x125c5e54e1786c2 0x33862f98ce09c33 0x14b270dc5ff167d 0xf46a64e1d86ca) (w 0x6ec6d34d4d80c6 0x2c263148b089b4f 0xe225e1cbc30f6d 0x33c67f4e1f87f2)) (q (w 0x38862c7865699ff 0x762711c79f0a59 0x26c0804e258e02 0xe2c21a80c30052) (w 0x1ddc3aa8773089e 0xd84296879f0f4e 0x389e1bb841b0a3a 0x14fc6c3cd870869))))) (q (q (q (q (w 0x147420d837706c2 0x27ce25289f29c53 0x2e34715c72d0dbd 0x2bc3f482a09c5b) (w 0x9c1be47e984f2 0xfae01383ea86fb 0x33824e4c2c51391 0x303c5354ce188ae)) (q (w 0x153e300854e9c5f 0x1492718c2c71609 0x9ec66d4525850e 0x328e3138ca29c67) (w 0x21e22d3c23b0b4d 0x75434e48799022 0x33661a88cd88d3b 0x28e233fc34d0cfd))) (q (q (w 0x18cc23b4a3987ca 0x4ce1f2813288ef 0x335a007c0b7001d 0x744d74cd78036) (w 0x13861f284e0935f 0x359a491c3e11245 0xbc46aa4d6787ce 0x381e1a68e069aab)) (q (w 0x34d2665c2791995 0x10841c04d3589be 0x31b61f28c6c8703 0x20a23c2c3e50f09) (w 0xd343e9482984a2 0x2a4626f8a908fa7 0x1fb471aca0f1599 0x125c311864f1c6f)))) (q (q (q (w 0x94013854a9c73 0xfae1f586169c77 0x31b24f9c0a913e5 0x386c30b4c6d989a) (w 0x38fe2318aca9c7b 0x126405a841b1799 0x390e5738b349c83 0x38222a2c5450305)) (q (w 0x273414b828f1afa 0x12345164d7d930a 0x372457a864f0b02 0x126c3294e458c46) (w 0x359439c4e478b02 0x12dc32c4d6598c6 0x18fe2b1863e9c93 0x45e322811705b9))) (q (q (w 0xd224ebc62913ad 0xd8465c4e4b84de 0xb146d24cb98b06 0xb0c7254e4d9742) (w 0x393e02f87be9c97 0x39460be803101d1 0x394e2ef83d10bb1 0xb6272ac5a516c1)) (q (w 0x1bbc0e243038606 0x93c11d8a388ddf 0x396605784329caf 0x2d3472dc9f5052d) (w 0x2c43ec4e5d814e 0x273456e82909cbf 0xd45d24e61930a 0x195c1ed8658974b)))))))) (q (q (q (q (q (q (q (w 0x39965248b9c9cc7 0x11941bd4e678652 0x29c0b88a189cd3 0x39b62ba85309cd7) (w 0x2e32737cacd11ad 0x188c5664e7184f2 0x289a73aca0f1ce7 0x15d44b84e778c76)) (q (w 0x26343074e7992d6 0x2ca451888ee931b 0x39f605788669cf7 0x39fe64480a505a9) (w 0x10d621a89ef1341 0x385272ace5515f5 0x392740c6030572 0x2e543254e8393ea))) (q (q (w 0x23425cac0af092e 0x35bc4684e8586c2 0x268c3f98b2a9d0f 0x39b2744c71d132a) (w 0x26e41514e8b86d6 0x3a3e52489a09d1b 0x25544328e1912bd 0x288624b8a209d23)) (q (w 0xdea749c45f06f5 0xc147074e959ad2 0x2d5a68bc2e71a2e 0x115471e4b6196c2) (w 0x2d862bc8b609c1f 0x9e474bcae316ad 0x3a6e1238b609d33 0x2d5a532c3f914c9)))) (q (q (q (w 0x2b8c57d4a999532 0x3a7e4d28afc9d3b 0x271414e4ea195f6 0x31c15049c58502) (w 0x4f455c4285850a 0xca44e78af49d47 0x3a9e1228a2c9d4b 0x38ca0e9c53303a5)) (q (w 0x8540ed4ea993c2 0x3ab624f8bec9d57 0x1a3a757c1bb0545 0x10bc2964eb18302) (w 0x2b3457385e30526 0xbbc32e4eb389be 0x2ec55c4eb58986 0xc8632083209d6f))) (q (q (w 0x28ea678ccf10ba5 0x27d44d04eb99bee 0x17945e049f581ce 0x7166de81c49d77) (w 0x46a6dece5f052d 0x55c1544e5f823e 0x3afe0dd85109d7b 0x112a760c57b0ca5)) (q (w 0x33c6854ec386ee 0x1d3e346874e9d8b 0x1542763c2510661 0xddc70f45518c12) (w 0x3b2617486569c3f 0xcba765ca6716ad 0x29a42e64cf199e2 0xaf45084ecd96ce))))) (q (q (q (q (w 0x34ce26f8d329423 0x2d12767c60116fd 0xa241574ed186c2 0x3b562648ab89da7) (w 0xef627e83bd0a01 0x2d3238dc71b051d 0xaf46b44b4d9776 0x22404781ea9777)) (q (w 0x3a5674a854c8113 0x14a276bc5691459 0x33dc21e4ed99346 0x39de1778e7699ef) (w 0x73a547c3b9151d 0x1d9276dc76506ae 0x73c3b245bd8b7a 0x3b7e3208b3e9dbb))) (q (q (w 0x4d409e847f0239 0x4f64d3828e826b 0x27720c3c77f030d 0x1dfc182447f8efe) (w 0x1db63bf876c860b 0x2c0a4d3c77f13d5 0x1dfc23d49dd8efe 0x96e3bf825a88f7)) (q (w 0x2ada407c77f101d 0x1dfc56949eb8efe 0xc763bf831c956f 0x3052045c77f0115) (w 0x1dfc3f84ad38efe 0x1f463bf87d08fe3 0x3042387c77f0e1d 0x1dfc12f4b038efe)))) (q (q (q (w 0x1d1e3bf874684bf 0x36d2608c77f182d 0x1dfc6aa4c158efe 0x1b63bf806c982f) (w 0xc7a0a7c77f029d 0x1dfc68b431f8efe 0x5fc50f832a8eff 0x345e01b8bbc943f)) (q (w 0x1aaa6aac4bb19ed 0x72c74a4c1f983e 0x130c43f4db58eca 0x27bc7684e9592a2) (w 0x305e60b8c109dc3 0x742771c0250551 0x8c7714cef99de 0x3b966b789589dc7))) (q (q (w 0x1e3a268c4d11505 0xa242fe4a838b76 0xfc41c645fd8c82 0x3ba6744828e9dcf) (w 0xd52563c289158d 0x12945e64eeb8772 0x38ce7198a3a9ddb 0x1e3a777c3171475)) (q (w 0x3b540054ef1838e 0xc5c14482b29de7 0x26964d2852e9deb 0x13420ffc59703fd) (w 0x2f743b644d18c6a 0x1db413586b69def 0xbdc47b88c284d7 0x3be62a98c988d6f)))))) (q (q (q (q (q (w 0x284277dce690a99 0x9346934efd88c6 0x3c0601f878e9dff 0xc766fd831d101d) (w 0x3bde32082eb1ded 0x19d26cbc4c91b2d 0x265c48d4f038c6a 0x3c1e17686569e0b)) (q (w 0xca2784c2c716c9 0x6243c74f0b847a 0x2eac3264f0d8336 0x72c03681ea9e1f) (w 0x15fc02782049e23 0x71600e81c4809f 0x34722bfc0431539 0x2bb401c4d1d816a))) (q (q (w 0x322c36c40398716 0x2fc2f681fc8db3 0x286205fc0b50c46 0x106c68e41fd847e) (w 0x2614573828e9917 0x347639c873b141e 0x23da4fdc9fb1665 0x7341554f139a3a)) (q (w 0x37ec3b6878f05ae 0x73608a86090512 0x20144cd87571ab9 0x2bf216bc41b0ffe) (w 0x357662e876d9492 0x1ffc4fb8a671b6d 0x1e8464d4dfb900e 0x322a3d0c5951892)))) (q (q (q (w 0x22744368c8b89be 0x35ae1b08d6a9937 0x3bee0e586091df5 0xd84533899b0859) (w 0x147c2908af2885b 0x29b6296842d14da 0x29b2579c0471475 0x29b61b08a671336)) (q (w 0x38ba78ac8f71159 0x36e42954f178b8e 0xf661ec83709e33 0x224278acafd1e29) (w 0x283c5994f1b9666 0x22a278ec6150fb6 0x267c4fb8f151e36 0x18443ed87e7141e))) (q (q (w 0x3c5600080b89153 0x39d63088e750fb5 0x26ce30a89b318dd 0x1d326decdbd051d) (w 0x18ac31683790776 0x2b347028a4709f2 0x1f6c507877709be 0x2fd23a6c7e50f32)) (q (w 0x381278dc01b003e 0x3c7e5078777069e 0x2cc2790c4df1a8d 0x25e6af80d9012e) (w 0x3c8e0b281750d15 0x3c964fb85ed051d 0x12b2793c6110fce 0x1d1433386230c5a))))) (q (q (q (q (w 0x1f6c50780970d86 0x179c14740978c22 0x18443f389f70d87 0xfee0bb83fa9e53) (w 0x1f6c5078f290ccd 0x1c0c0fb4f2b8c22 0x126405a8c248e07 0x3cbe6378ab89e5b)) (q (w 0xcac11f817910dd 0x267c7974f318652 0x742797c6110fce 0x93454841d18446) (w 0x3c060108f008447 0xef4280824b0801 0x1b1c6af4401865e 0x60469f821118a2))) (q (q (w 0x2ccc51d421182da 0x1b1e30887db141e 0x100411c83770b29 0x1f9c4cf832f077a) (w 0x357e1f187e50f32 0x357a564c63b1591 0x18ac31685ad0422 0x283c57f8acd0cd2)) (q (w 0x137c3ee899b0fb6 0x8461f1834f0836 0x1142795c4df1e55 0x21ea799c01b003e) (w 0x2cfa79ac88306ee 0x3282795c91b1e56 0x23dc45f4ca19e52 0xcac12585449e53)))) (q (q (q (w 0xafc5e84f378652 0x21fa795cf2b124e 0x3c1a79cc88708ba 0x38e44b44f078c76) (w 0x3cf622e88349e77 0x2d472085e715bd 0x34c61b08d3095bf 0x2fa79fcd0715f9)) (q (w 0x342429640bf894a 0x14f2684c51d06c2 0xaa27a0c5e30cc2 0x13f2778cee31de2) (w 0x1d0c1944c5b98b6 0x301e60386109e87 0xd643cd4f4595de 0x1f6c3bb8e048f37))) (q (q (w 0x3d1e1bb8ca50c1a 0x21227a4c5e50ccd 0x3d242254ca7994e 0x15127a4ca0f0eee) (w 0xcac194807b046a 0x344e05a8d129e97 0x106c1b08d87170d 0x108c049844e9b0f)) (q (w 0x3d363b6832a8127 0x137c5778f330421 0x18443ed87771e42 0x2ccc64788069e9f) (w 0x3d4673b8834991f 0x11321e1c3c30cfd 0x147465d4f5389be 0x3124791832a9977))))))) (q (q (q (q (q (q (w 0x27dc14b4f559b7a 0x23da7acc7e71eaf 0x27dc7aa4f5b9552 0x3d763fc8f55933e) (w 0x12142134f5f978a 0x132442c8658884f 0x2aca242c0bb05ee 0x10441cf4f61849a)) (q (w 0x347668e832a9ec7 0x3cd643f8f351e41 0x4f62f385e30279 0x243a79fc27b1e7d) (w 0x3d243ed4f659c1a 0x2a027b3c61106ee 0x282c3064a818086 0x2ec605d8bb09417))) (q (q (w 0x3a6a7b4c0210201 0x3aec2264f6b8b4a 0x14f42f18bc09d77 0x2a1a29ec7ab141e) (w 0x125c5844f6d86c2 0x113410888d49613 0x381457385e5166a 0x1ddc5078f33159a)) (q (w 0x184426f87db1372 0x26e45078e428423 0x3dbe79582ca9c87 0x14b27b8c3611169) (w 0xf9c4954f7386d6 0x2b9c334862b190e 0x12543b04f759622 0x18ac316874d0e96)))) (q (q (q (w 0x3c8456683e306f2 0x1f6c3bb8a0f1e3e 0x3544d7474d8c22 0x3c827bbc29d053e) (w 0x23447bcc3771a62 0x324c4b24f7b91b2 0x3ca432c8a610912 0x1cec3ca82ef0c76)) (q (w 0x3cec6478a6d1476 0x334c41d891d128a 0x1c5c5ce4f2989be 0x3ca449a8e431e77) (w 0x3b62794c4df1ef6 0x19a276cc7710bc6 0x1c943ff87b7159e 0x323c51d4acf94da))) (q (q (w 0x3ca27bec2ef1ef7 0x201c7394f29839e 0x3e064ac8f7f984e 0x278a794cf291069) (w 0x3ca444b4f838c42 0x23bc6598f209e53 0x73c4824cb386ee 0x224c4658cb31f0b)) (q (w 0x39a4794890111fa 0x3ca67958f6f08ca 0x390c757897b0999 0x13363d589b90376) (w 0x298a4bdc07d0a89 0xf1c2984b139626 0x3e1e1b38a471edf 0x278a794cf291235))))) (q (q (q (q (w 0x73c4ae4f898c46 0x3e2e38b89b911de 0x3d3e46e8f4f11b1 0x10c27c6c2110e99) (w 0x34fc56a84f90776 0x16b420081810d1e 0x2bfc334862b0c5a 0x1e4c40080d7159a)) (q (w 0x1c9c69987390ed6 0x210c4b388ef1c86 0x106c7c6894b124a 0x254a4b3c4df1e9e) (w 0xdfc4b389570422 0x84679580e108ce 0x23344698a6d11a1 0x302c30887dd1032))) (q (q (w 0x119e41a89271e56 0x259e1bf85330e99 0x249a3a7c74f06f1 0x6047ba496792ce) (w 0x1edc4bc8401036e 0x1e64111862b0c5a 0x26e43bb8a0f133e 0x1f9c3f28a0d1622)) (q (w 0x255c30884df0fb6 0x23544198915127e 0x14cc233837f12ce 0x225c47d8f2b0422) (w 0x205445b8ace8423 0x100626f88bf1162 0x29ec4ca87a31d65 0x9341fc8a910ffe)))) (q (q (q (w 0x137c4b28a6d06c2 0x10045308acf0836 0x9e44be84df19a6 0x24841fc8a5a88cf) (w 0x28524b3c34f069a 0x28561f38947049a 0x296e00d8d331659 0x298450a896708cd)) (q (w 0x106c26f8cd30802 0x100613c8a5b12fa 0x3c0d980a50e9d 0x77c0ec89a11e42) (w 0x39ec37e899513fa 0x298449b824d1522 0x1004486892f116a 0x106c13c897d14b6))) (q (q (w 0x119e61388068803 0x10043a7c621159a 0x334c4a744019efa 0x1194200893109be) (w 0x25a2200cad11cd2 0x38e449d8cb3039e 0x119456884011f02 0x32cc48244019cd2)) (q (w 0x232c47e89011446 0x11947958f290802 0xac2108c8970422 0x246a200c3c708da) (w 0x18047c442118422 0x285631d865892cf 0x1ada3a7c74f0cb1 0x22a41778a3b13f6)))))) (q (q (q (q (q (w 0x13243a782ef05ee 0x3cac108845d15a2 0x33d404b46b7912e 0x1ddc4cf849b089a) (w 0x1f9c7938bed012f 0x237c30884df0fb6 0x357a3a7c0e111ba 0x22a60db8f750302)) (q (w 0x25e422586690446 0x3c7c266894d0f6e 0x18b44dc8777141e 0x28342f286230c56) (w 0x137c3088b110fb6 0x25c24a6c27914b6 0x11744a6c94d1efe 0x1d3e22e84290e9e))) (q (q (w 0x1d3a4fdc24b1c89 0x39d4453474f823e 0x1adc3a78acf914a 0x23ec108845d1e56) (w 0x117460589608d6f 0x1adc79588d70422 0x1ade7958ad08423 0x1d3e00d801d0545)) (q (w 0x2bfe49382111e5d 0x220a659c16d1d61 0x21ec26f8cd3039e 0x3916734846510e2) (w 0xddc126835d1931 0x3c84334832f0862 0x1ddc507899f1336 0x1e743ca862b0c5a)))) (q (q (q (w 0x106c27e8d9f0f26 0x2354468849909be 0x26821aec179119a 0x73c4a94c99816a) (w 0x322c49884df19a6 0x39a42328e4506ba 0x326c1088f2b15fe 0x59c7bb435d8422)) (q (w 0x2b9c219801302ee 0x137c20d8a4709fa 0x126446588f911fe 0x1f6c50789b910ea) (w 0x1f943cc87dd1336 0x242479589010c22 0x344c1bb8f8482cf 0x39a426f88fd1202))) (q (q (w 0x224c43a816708ca 0x59e1088f2b06ba 0x5d61258175065d 0x250c48c88371ea9) (w 0x240c4b086110fce 0x59c44f82111102 0x2d47c589a082ef 0x39a444f88d712a2)) (q (w 0x3cac0b3888102ee 0x22a414e41678422 0x2b9c334862b0c5a 0x88c4bc8e05159a) (w 0x28344dc8777141e 0x137c30a8cd30fb6 0x203443e887710f6 0x5de4388f3910da))))) (q (q (q (q (w 0x3c7c2258d5f0cd1 0x18ac3168777141e 0x185458887db0bca 0x5e449384df13be) (w 0x116c108842902ee 0x88e795816708ba 0xfec1de82151a7d 0x1e6414e8979065e)) (q (w 0x1f944dc8777133e 0x18442f387db0fce 0x226426f81791622 0x2254408888f114a) (w 0x3cac0bb82231136 0x117422d84290422 0x6ec546416782ce 0x246c0b388fa82ef))) (q (q (w 0x1adc605892682cf 0x88e24a85948423 0x2d41aece8f0655 0xea60dd83a8877b) (w 0x604619816d1715 0x19a4197862d0b52 0x283c4cf8a670cce 0xfee3c9879d0f2a)) (q (w 0x19e243aca2b117d 0x6dc0d9800f00ea 0x7640ef89a112f2 0x1bf44ca872713fa) (w 0x9e412683fb1522 0x38bc32b400f8836 0x205445b800f07f7 0x3c4c31d82ef1162)))) (q (q (q (w 0xd4c78f8e228cf3 0x19a2007c00f069a 0xf8c1f38f2113fe 0x1c9c0078a548e4f) (w 0xbbc33c8a6114b6 0x73a007c2790c76 0x3c35b467986f6 0x18bc2338666801f)) (q (w 0x137c35b800f1476 0x201c5ef400f906a 0x22a60058467984e 0x10d605b836b0869) (w 0x137c00788a90d6d 0x56408d400f9572 0x22a60bc8d1c8237 0x2a92007c00f09be))) (q (q (w 0x1dac21848b785ee 0x23fe05289e491f3 0x225a481cd3f0d75 0x352c69f400f801e) (w 0x19a433385a90bca 0x32c476b8cd093bf 0x6bc3db49e59ace 0x2a4669987c893ff)) (q (w 0x2602007c00f11f5 0x14f24c0c7250ffe 0x308c21f453d8b4a 0x237c7af88710176) (w 0x237440c88cd11a6 0x184c26687da954b 0x121463e88aa899b 0x18443f38f5510e2)))))))))) (q (q (q (q (q (q (w 0x237440c88cd11a6 0x3c6058aff9e56 0x22a44434c2382ce 0x308c46184df090a) (w 0x3c57f827912fa 0x152c450448582ce 0x6bc1ba85390b3e 0x283c3db844b0cd2)) (q (w 0x1f6c2f289b90eee 0x229426f86111622 0x12167958485111e 0x2fb43ed80970fcd) (w 0x3d7c20c84df0c22 0x233446988df154a 0x10a407088dd1032 0x3cac2428acf129a))) (q (q (w 0x1a3a04bc00f02ce 0x16bc2ca87c107ee 0x86c29c83f79246 0x25e422586690a02) (w 0x1ddc5078799053a 0x1794315862d1372 0x2c443ed87e50bce 0x2ec2242c4df0c22)) (q (w 0x283c737450186b2 0xf5c2cd45958e72 0x14042c783b8910f 0x196c1eb8bb1084a) (w 0x365c31d82ef0992 0x14044be8a6a8a03 0x390c43a450184f2 0x25f4798873909be)))) (q (q (q (w 0x46c170487584f2 0x17ec212847b05b6 0x282208dc2ed0c76 0x26c08d843f0912) (w 0x1cec3ce89851342 0x2ae40bc8c6f184e 0x2cca08dc50110ea 0x46c51d8c27100e)) (q (w 0x25c00781670d6e 0x31244fd400f912e 0x267c4e6832919ea 0x237c73988070ffe) (w 0x25e40c88cd11a6 0x399400584f70655 0x25e0078f2b012e 0x223c0078f7f114d))) (q (q (w 0x3e47d8f2b012e 0x324a04bca871209 0x3c48d411b89be 0x9342ba8ea4801f) (w 0xb863ec828e82cf 0x15e41238a651259 0x11ee2d28b60887f 0x13de1a683530a59)) (q (w 0x14061f383e50cd1 0xa722fdc0a5193d 0x3c843348ae70a72 0x1ddc4dc84df0e9a) (w 0x1d3630887db141e 0xa4a3cecd2b0a05 0x277c7ba4875816e 0x19a40c083770436))))) (q (q (q (q (w 0x12143a689791e42 0x26e43a7877709be 0x18443ed8a0f0a02 0x1f6c4dc87b71e3e) (w 0x121635b8f2b0c22 0x2dc1b58ab110e9 0x23ec24289268e9b 0x153c45f4485906a)) (q (w 0x3c8433483770b3e 0x22a626f8777141e 0x230e3b58deb0861 0x230c4dc89ff1151) (w 0x22a620d88b51ee2 0x167c29c854f0ec9 0x1edc7908669035e 0x39a44dc8777141e))) (q (q (w 0x6044f248c389be 0x352c08d8d530916 0xd2c4878a5507f2 0x22a453088c30f26) (w 0x9e452d8e6908ca 0x137c393841b0c76 0x29ea0c0ca9101ae 0x24d41b0843f0446)) (q (w 0x86c29c854f07ee 0x6bc315862d0b3e 0x1edc7908acd0cd2 0x26e43bb8a0f1e3e) (w 0x1c9c20d827914b6 0x3cec54880d709be 0x3dec73484650302 0x3c56584848303)))) (q (q (q (w 0x60635b84850302 0x3cec3bb8a231e69 0x88e6478a3b05de 0xfde2bc83f9118d) (w 0x2b2c16384650445 0x60435b800f090a 0x6040bc83bc8303 0x60641a88fb0d6e)) (q (w 0xbdc51d8de71565 0x2a111c90105de 0x60641a81811c72 0x2b2a1decdbd0d15) (w 0x604007821108ba 0x6062128d3c801f 0x84614789d51529 0x246a242c0b50a89))) (q (q (w 0x26e4589400f801e 0xa440a084848d6f 0x267c4fb87210656 0x2acc4038251047a) (w 0x3542390c62f1636 0x1c9e2d287ab141e 0x3c2c03d81650779 0x1eda1dec3290656)) (q (w 0x26e450786870a6e 0x188c79d853784f2 0x1f242238bde8f27 0x188c4dc8a0f0a6e) (w 0xde63a58378888f 0x26ba007c00f167d 0xde45fa4537806a 0x1d2e5278b9c86f3)))))) (q (q (q (q (q (w 0x22a60528aad0bf5 0x33d46d68ea70651 0xf061e08f6e9187 0xd3448a8b4510ad) (w 0x136c33348c786a2 0x2a2a482c62d1203 0x18ac6364923801e 0x283c573494d8bca)) (q (w 0x165c32d49798e72 0x27962f3829493bf 0x38d24fdc3670871 0xcac14687390bce) (w 0x246c491817f015e 0x33c5484923906a 0xa442478c7093ff 0x1d82530c9851cc2))) (q (q (w 0x2e2c1e38553091e 0x311c57a84d302d2 0x1fcc332832b1892 0x1c5c4ca8a0f0e7a) (w 0x36b47534a658c46 0x248e49188fa94f7 0x1bca543c36b0fb1 0x77a379c75b06e6)) (q (w 0xd342974a91847e 0x346a74aa586a6 0x2b2e4cd8b9e9563 0x30820e5c1cb0ec9) (w 0x31ac5cf4acf82fe 0x2c4e3cc8c5695ff 0x248a5d8c0c70bb5 0x308632f83250852)))) (q (q (q (w 0x193a5bcc60916f1 0x8b42ef4c23891e 0x106c7614c578f1e 0xd3c1a9853a98d7) (w 0x1986330853a98e3 0x1d9263ecca51509 0x73409c47878f0e 0x2e5c34341cd97ba)) (q (w 0x29e63d5851d14f2 0x178c3d586611e91 0x2e5e1238d248cc3 0x290a645cd93086d) (w 0x324e230804306fa 0x177c2f0858b0b89 0x2a7e54f83729937 0x1c8264fc42f052d))) (q (q (w 0x273c4f6472184f6 0x32d459d8a06939f 0x27342b58a6093db 0x12840578ce506c6) (w 0x51479b4a619796 0x3aba59dcc490656 0x284c6864cb1819e 0x284e2d2824d0652)) (q (w 0x1512668c57515e9 0xcac2d4814504a2 0x267c3328bdf0652 0x188c3f687f9141e) (w 0x34360b3889699a7 0x70a233c46711a5 0x34ae1688d13834e 0x732699c5cb0651))))) (q (q (q (w 0x343452a41cd85d6 0x1acc5cb4d0d8016 0x1bb439e86fd049a 0x5a464046b38e7e) (w 0x32060a28544972f 0x32da69ecd31089d 0xcac11881610ff6 0x34fe206845f0652)) (q (w 0x34fc0b084b3196d 0xfac6d24d4f8656 0x180c5a34d5188be 0x357e6108a8b168f) (w 0xddc6cc80d91a79 0x328c5b687a10d8a 0x160420d8d6b014a 0x37ec61d8d6d0ade))) (w 0x6cc62306c2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,2150098839976533167854894152990724),(5,2064508),(7,139653010686105),(10,4888538611627161988944775149690944),(28,812168457568843949980946464772),(29,9740205143287027277828),(34,92369178460297),(35,8120655892),(39,11068555393318043099165),(43,6936768500368374202512),(47,14942214005766452543494),(54,609124836751509062139663032454),(58,1585320401456734217),(63,126940162754778232313184264),(68,941353488532947089),(69,105015240040582),(72,72845197015620544632070284),(73,188021186142227),(75,1603407924066549824),(76,124824616366432827151122451),(79,118780098020886115820675078),(86,136904701427878),(95,69827377668125),(98,1204362756497374834079510194077332527252709382),(108,172884213855175602739984053182718724522008),(110,10604445847),(111,12215107735),(119,55617081717386495095152791),(120,92369782481033),(123,8117414157133614899221),(137,3501383072076922303766703468594704344324210706),(139,8080529691580627828893),(141,12987079847173117673545),(150,995364245246484544),(151,3137851),(153,314468810017930061360973086726),(154,56826376431345803499569292),(158,1007724),(160,96725650673923516201844767),(166,15495688377875262816278),(167,797232802361991302),(171,10403119255),(174,106115691405438),(179,572025879736623145),(186,1441187617638162449),(187,1612345296346865705),(192,1139531116745236628),(195,1013405584475791494),(203,572025880273846364),(209,557139516568430222437820596368),(214,15975321748086563586083),(224,10846928735012546469922),(225,10847144907794660253730),(226,252563344060155608334577418256),(229,100616656707686),(230,38385920971447441230312734699885371540),(231,1121523314097307816),(232,126455314186407),(233,100067236438119),(254,292758717542432788),(255,9335119983065339117739),(264,69827377381421),(273,5131974574335942536392242470117460),(274,1540282755311919129),(276,126456656478375),(288,1333090231464894472),(297,1582186420220897410657437207363590),(301,1085464828586475654),(303,1085464828318040198),(309,619042866131027395395489865862),(314,8855234388183685071007),(321,14499438109751106387972),(322,1396146123604959251),(326,436884901338488852),(340,855785096552431766),(344,245139331487481008941919420420),(362,14499438098204019703812),(363,14130642861308592693321),(364,855787295844155546),(367,8892235968219786322073),(368,1788098381285998596),(369,1148520721598988442),(385,7121289991997915218074),(386,869299743993495686),(387,229254349103124),(393,9076640358562769789097),(394,75564800543959785789448349),(398,631423775762676315617599103120),(399,869292046204256390),(400,77078282130753756113256606),(401,102266796187702),(412,7822248237555686514823),(421,67),(426,1613958),(427,199),(428,1728646),(430,35737819152404),(438,11953868503918762827780),(440,13691846853),(441,14228750533),(444,14463787640941647036438),(445,1638599),(446,1884359),(448,106398090135933532204769349),(456,65289410679062857581273236),(467,14942340130748496445506),(468,1612349146650828841),(469,1679494),(472,3121172),(473,1794182),(474,1925254),(476,128657491853447),(478,792374716600069180099431473158),(480,23891517517),(481,269896318663066720822047588356),(485,130567973429475023482552332),(487,995414278663643334),(490,14832795845),(492,13423386765),(494,837765198806908986),(500,1080978823225868432),(501,16711876807),(502,1004400035360940166),(503,1076457628526428294),(507,13577312598339336282157),(509,1139548157295591468),(511,12396644407632368042000),(512,2211027787641230243066889319268356),(513,12396716473473078755344),(522,1008921229187940496),(523,7),(531,14228807835),(534,229254349103177),(538,46734747557893),(543,4169401056556357263405),(547,1860056473481830455),(563,819724959559172175),(571,124834135071054884078067732),(573,572019281995628589),(574,1148553159742546110),(575,77077913200375880677007494),(578,15952460147367850859896841408696418310),(579,1139532766214004890),(585,208915598630941),(596,2150173130585465956269840052797468),(614,572023680042197033),(616,77078355922232001445683334),(617,208915733127260),(618,1148553161084821670),(624,262472608284849956899566780422),(625,1720444884831969311),(628,12913288357932669026334),(631,123160269373598),(632,139652943790238),(635,2916419),(640,25636626511),(641,12987016787981905764384),(647,2498849),(648,1612358493171146790),(658,15237474508084322025507),(667,12961453738228705761251635348446978052),(670,15237582624166085640230),(672,4058747605464318885929),(674,1947304454500553425822304321011718),(679,1121527164602728614),(680,1071983718196240550),(684,195720519704644),(687,8518914125059426593619907929661485),(693,208915598811243),(703,1040442027123482777),(710,3137913),(714,11843818601702145081398),(723,13577312601638340780073),(727,13503521126143666995246),(728,13503584177088541573166),(729,13503584176538450182190),(734,140203773485158),(736,1080995317913796782),(737,1144046262788374702),(738,1144045712696983726),(749,1825580282690812405835944039596036),(759,1544801748974714930),(765,186922681532435),(766,1148553159004086455),(799,8744815141316982169778),(816,1860056473347612742),(828,1121523314231525544),(829,140203706269886),(831,207996898847158477818741964804),(832,14352044320389790793794),(833,12483739769),(834,169330495414297),(835,1860053722890649650),(836,14794766178158820032578),(837,14610172612439680614406),(838,15089733908562725355524),(839,15089787958356128956422),(840,66526158290964),(841,169882935984220),(842,3481897),(843,3514653),(844,16040427691),(845,3547417),(846,8117522257817988202537),(849,3252489),(850,3318025),(851,3350793),(852,14315015690164528848900),(854,14351918195407746891782),(855,138005420974249),(856,129660319644891343849947155),(857,97025373862551897061564457),(858,3800344563597367943203),(859,15238118617399303823415),(860,1333105625097642009),(861,1878068121400131634),(862,1896082519909613618),(863,3252501),(864,3350805),(865,2523259),(867,102263105200225),(870,3449113),(872,3514649),(873,208915598884977),(874,23891640371),(875,2576145813759862172041821817110553),(876,427414925790639929659021419506189495140375),(877,3383611),(878,3547421),(879,1945622115810689074),(880,9187491964736656031880),(882,170428262178838),(883,3350817),(884,3481929),(885,3481959),(886,3481969),(887,14462706750640181534754),(888,3252519),(889,65289816597522066475122840),(891,3350823),(894,3449129),(895,1391652420253458457),(896,3547433),(897,2150128550537476016981492537360390),(901,3481901),(902,3547437),(903,869292046472691846),(905,9224218816401341014189),(906,122105640140007374858846224),(908,986394433817075869),(909,69827377725490),(912,21103786600415417569862739890404524038),(913,136902688120985),(915,1860056472676524102),(918,3547447),(919,16711606441),(920,3416379),(922,66527701934153),(923,79),(929,2629753),(930,3219805),(931,69822587350213885338714246),(932,3252549),(933,6577225783),(934,46734747516933),(935,20804198407),(936,33249260510078235318992964),(938,3514697),(939,3514711),(940,2292174757820739162940198795452420),(941,972894081235075208),(942,255045572327589054522597621764),(943,10330613560679854186504),(944,14499618272979467206722),(945,15053020595190753755202),(946,1884262),(950,2629691),(951,3449173),(953,3514709),(955,3383639),(957,2892119),(959,7121285486748617646214),(961,68726724976660),(962,462804623993757532755614960456840637448198),(963,108863933456486),(967,95668115996806),(969,572025879065673783),(972,3514721),(973,120960574455942),(974,34155733486834876093431840),(977,3449189),(978,3121509),(981,3383655),(983,572017632728588361),(984,990909028023566470),(987,20804198438),(990,68727597793339),(996,20804198422),(997,990909029164671124),(999,628931877490787143324993323153),(1000,58337570675921678262050950),(1001,4605269958905727660757503216924642522507034628),(1002,1112493574183149722),(1003,1860053723494629426),(1004,1787965339372404740),(1007,1582191373794443236556237485244420),(1008,2548021),(1012,382836207446597654),(1013,3691167764),(1015,27985420396),(1016,58337570702943275355152518),(1021,72845935074565467380719792),(1022,58337681405925716353351833),(1025,1724939137335443526),(1031,609123930057148854766536884358),(1039,12949965645805820968966),(1040,1657394489444884528),(1042,1085497267669303441),(1044,517249969199395741771411336494911381028870),(1048,554626153516774707917492453380),(1050,1736788),(1068,1130524467246309524),(1071,12215083159),(1082,169330495340549),(1084,415961757322706005379592093700),(1091,1080994218401898668),(1093,1396148323769245737),(1094,6346436628220253446184),(1099,1376296),(1108,46733807992851),(1111,5704810521),(1113,8154447273364238590130),(1115,1139543211641249949),(1116,1531277205727518740),(1121,4237577169921632248848668246507116816924778502),(1123,186931205046339),(1127,1333095729023180808),(1139,227053111009305),(1141,6287740115727451741438544630120452),(1142,106179065807071620372715647736749119029252),(1143,170431214968873),(1144,614076597093140545822916870296),(1147,175926222889001),(1148,1855533629716447300),(1149,1572928),(1151,186923151433747),(1152,1720444884831969371),(1153,4649878253620737060843973688481582715680980998),(1154,210015244525659),(1159,1638472),(1160,170428262178841),(1161,544759510679549847462653173900),(1163,1139548158973976733),(1165,1835104),(1167,999920077515260000),(1169,1144037464883069055),(1171,2031736),(1173,2271904730338006148787891343589382),(1174,1603343595455717421),(1184,954858789118541908),(1188,169330495340569),(1190,6896333739492785170225323514757140),(1191,1121512867796664404),(1203,9187518989081454288951),(1207,208922041376893),(1211,175929444278317),(1212,176480139853875),(1213,1947311891812675323878802223988742),(1214,35737483714601),(1215,8523224525002375504008),(1216,15348799081836796919863),(1217,2271823009066154195719340926566406),(1218,3416373),(1219,991291),(1220,122610177753243),(1221,991340),(1222,69827377963116),(1223,3121273),(1224,68727665008748),(1225,208915598770235),(1226,3449141),(1227,1139548160517742805),(1228,2150158270771006118228631549427716),(1229,3416405),(1230,2793793),(1231,3547457),(1232,20669980692),(1233,3481957),(1234,169881795051588),(1235,1013405584475758726),(1236,14647012050793696116740),(1237,9924645567924050903044),(1238,1148527868960636979),(1239,1582191373794258791636246970105860),(1240,292760366809874440),(1241,66526963572765),(1242,25300574240),(1243,8120705056),(1244,3383607),(1245,2629943),(1246,2941285),(1247,495455339551318057),(1248,828759099802067089),(1249,60453080175277036731432984),(1250,66524413354022),(1251,8892344075504718184593),(1252,1148554808472903833),(1253,1121531561441157273),(1254,3416445),(1255,1445724208050642973),(1256,4612235510913945837593),(1257,20670013460),(1258,3121461),(1259,563009333223710740),(1260,17114800312),(1261,136905708019881),(1262,1085473624947933318),(1263,9335178522163913654445),(1264,2531449),(1265,9076838524639196954679),(1266,20670537748),(1267,11068532857727250309137),(1268,136905708019865),(1269,1148524020670529670),(1270,34155290679404314486874137),(1271,2793781),(1272,4612235511464171552818),(1273,37782068178780597851987990),(1274,247711724877283336),(1275,3547445),(1276,10330613552982870097937),(1277,1531274456545730580),(1278,3449175),(1279,69825498374169),(1280,135255433863337),(1281,210560168116249),(1282,9335178530960543547549),(1283,11806425149668885504025),(1284,1585336894333091872),(1285,2941049),(1286,3449209),(1287,3383679),(1288,136903694672041),(1289,38387564200842629881339929),(1290,139102986404027),(1291,37783101313557162728202281),(1292,35737349390356),(1293,1535780805556273184),(1294,4612235510914550038560),(1295,436900846270685209),(1296,37782916796572980434305056),(1297,16711999672),(1298,9335174021313602404500),(1299,1139548158973935773),(1300,16711876819),(1301,16711999704),(1302,2150158270771006118235229424582662),(1303,247715573369323540),(1304,2548009),(1305,1337599329254555670),(1306,3137889),(1307,8892199939422498898056),(1308,2576128492272046993798200480104454),(1309,1523770),(1310,136903694753945),(1311,136903493427353),(1312,9187347835804684288040),(1313,8892344072204908544136),(1314,136902688047257),(1315,66526628192324),(1316,2629941),(1317,292761466791264276),(1318,88521223381088),(1319,20737441860),(1320,53880633573396),(1321,2531629),(1322,1966192),(1323,106114751733872),(1324,186922681532436),(1325,572010482681397255),(1326,1139543211641413805),(1327,990912329042010260),(1328,8458074323887858613781440915251206),(1329,170428262178854),(1330,51344007512722741726054617409961271302),(1331,3416421),(1332,3023205),(1333,1409068),(1334,126034095746024245295595526),(1335,4612235516958776598540),(1336,66526628192285),(1337,53332018651161),(1338,101166412267655),(1339,869295345141883030),(1340,8377244288424808178396406110371910),(1341,4237311743859676034839742205266676305816174598),(1342,2924885),(1343,1612345296145539113),(1344,972888031773270150),(1345,9408924976504311513222),(1346,1720444884832100455),(1347,14647097638431291236358),(1348,23958274068),(1349,1245208),(1350,196819494182950),(1351,9224480051020600803506),(1352,1333101226849804296),(1353,208915598639163),(1354,208915733127213),(1355,66523675041830),(1356,66528037625901),(1357,140204713017564),(1358,1040432130579177608),(1359,139104999866565),(1360,95668787273831),(1361,139104999022685),(1362,23891640387),(1363,17114800344),(1364,2629652),(1365,8120623124),(1366,22884532244),(1367,8892159402078050238600),(1368,1582216129874555527191914881294342),(1369,4685981958109330366512),(1370,9076667381809868628118),(1371,1148522920890466438),(1372,1277980),(1373,8121016388),(1374,1139548159779242141),(1375,8892344074403931488409),(1376,65289853292827638014066824),(1377,136902687924377),(1378,110512261243000),(1379,9408947465916891193494),(1380,139102986395805),(1381,1878068670753316884),(1382,210015244730465),(1383,572010483352559641),(1384,1490998),(1385,869299743725060230),(1386,123314344747336099095494722),(1387,1080995317913796785),(1388,13577375657532561612880),(1389,136905708019895),(1390,208915598639155),(1391,68725986992157),(1392,1076461477756739720),(1393,2924594),(1394,1007684),(1395,210015244501043),(1396,1414200105942532138),(1397,1531393203801456665),(1398,1477220814650114065),(1399,188022797279254),(1400,4686022494356213743686),(1401,12483239956),(1402,208915733127276),(1403,13577312604388260708369),(1404,51509674117993261630986199001559252996),(1405,23891640423),(1406,2523195),(1407,3791295484243229327861710073166652096009961492),(1408,23892369506),(1409,76471679362600695548346502),(1410,905324691983769753),(1411,1085478024068276377),(1412,37782732329132242936193065),(1413,990912329042010308),(1414,114859316620732015485100038),(1415,1139531116543770772),(1416,69827176636510),(1417,235851754364960),(1418,68727665008753),(1419,123149664657433),(1420,869299193029795985),(1421,1720444884228038715),(1422,9224241334949502181530),(1423,20670226457),(1424,9335174021313602289812),(1425,991282),(1426,1333122118241820680),(1427,57430913249737598852890775),(1428,1333122118241878057),(1429,208931101057132),(1430,170427993702407),(1431,25569009712),(1432,8120582164),(1433,210015244525627),(1434,1396172513025081385),(1435,61151141045592448820792002771354681392),(1436,1711563579860025436),(1437,6490608786370943529355360279396358),(1438,4464440851152175808532),(1439,2080894),(1440,23891632173),(1441,16980598910),(1442,1531270608053633049),(1443,136904298651801),(1444,10330505466592283009044),(1445,136905708282057),(1446,29319144575492042384416788),(1447,486439342995742740),(1448,186922681573396),(1449,1441214007527940128),(1450,1603468390025429012),(1451,195720653889581),(1452,136905708085401),(1453,12544222866020493402132),(1454,1531277205324767261),(1455,23891681387),(1456,508967237944999981),(1457,2810137),(1458,1121531560635859097),(1459,1603340847884705865),(1460,486445388296224809),(1461,1771072096254703075336),(1462,14610298737421724516418),(1463,66526628192276),(1464,139102248345788),(1465,16711688375),(1466,8121057383),(1467,544988885588246557),(1468,8523251547150365376681),(1469,4685981958109330333737),(1470,10000212018),(1471,1121531561441042585),(1472,136905708183705),(1473,1121531561441239193),(1474,1612358493171146822),(1475,1612358493171146825),(1476,17593863929864),(1477,14462598659850004201478),(1478,170427993702425),(1479,4612235519711582486576),(1480,15385021453372368330777),(1481,37783433354950489835978772),(1482,4612235516962065260569),(1483,119686534126683053747281926),(1484,382846104997404680),(1485,1008892082800304153),(1486,2523191),(1487,1531291499445788692),(1488,136904298799288),(1489,176475307655193),(1490,12101501001654193168401),(1491,3984938116670110089284),(1492,486442641530626068),(1493,25569362018),(1494,68726725247027),(1495,1261054627055607816),(1496,122512619338119789594256380648257753235460),(1497,1112510068736827588),(1498,170427993604118),(1499,136903694753961),(1500,1139548159443697773),(1501,9187586551327168585897),(1502,225197575232454664),(1503,2398292919958219440136),(1504,14093884496544566927454),(1505,35737819201568),(1506,1711437685778554909),(1507,1711436584387567645),(1508,136904701575352),(1509,68725651447833),(1510,414377900465602580),(1511,9334921800491069710505),(1512,16711614647),(1513,1139548160853246157),(1514,140203907670214),(1515,188026622459974),(1516,3088753),(1517,1396146124410462255),(1518,66497856833785376866992273),(1519,210015244755038),(1520,188022998655046),(1521,441392900354899976),(1522,8389599324),(1523,563016480384589849),(1524,27917819952),(1525,68727665008732),(1526,69827377963100),(1527,16711688246),(1528,13577312604388260913200),(1529,2941237),(1530,188022193176598),(1531,905324691513983129),(1532,68727597793372),(1533,124830667713696068486807634),(1534,35738087587860),(1535,208915598639149),(1536,9076653868811559428119),(1537,153933305774087),(1538,62870636635070971071570060),(1539,2809977),(1540,20670750770),(1541,991287),(1542,118761216090247),(1543,139104127131760),(1544,75262753561000464883122310),(1545,8389492828),(1546,869290396399935622),(1547,616552477171720317420596076678),(1548,188031454863442),(1549,210022760964218),(1550,837716264297431065),(1551,9924807708507631837218),(1552,123153825833025),(1553,1711436586065551445),(1554,186923151433748),(1555,3547191),(1556,225206372399366164),(1557,14610330273065281896514),(1558,7121289985950198530201),(1559,1914090321685004358),(1560,66526158184473),(1561,118790096367874039236640834),(1562,1720444884227678255),(1563,1720444883153936415),(1564,227057338966066),(1565,210015244730447),(1566,1720444884831445023),(1567,238049972150297),(1568,1531276106215890964),(1569,10330604558978157584404),(1570,1441187618107891729),(1571,1441187617638129681),(1572,175926222905385),(1573,175926222774297),(1574,186922681524244),(1575,2515281263158786803703400460992540),(1576,1531270608053706772),(1577,12987016787982040080461),(1578,7971828805501675551770195547144212),(1579,72845455337600367404908678),(1580,3448953),(1581,544988887534764064),(1582,175929444278313),(1583,238051851247657),(1584,66528037314601),(1585,175928370536473),(1586,66526963572761),(1587,1860086709849972795),(1588,1333105624627855385),(1589,1540287703718469705),(1590,6896326306411387140988765131210772),(1591,175928370536477),(1592,196819964190787),(1593,124829892900954307602407546),(1594,8892344075504718520480),(1595,10330361344806667583505),(1596,8892344075504718553248),(1597,118781131232248614313640002),(1598,572024231006445671),(1599,1333091880732401669),(1600,1947346554133775314525399619338246),(1601,1333095729492992035),(1602,23891640355),(1603,170436516528135),(1604,186923151433795),(1605,107606942218111462039650324),(1606,554629177676250378731163729936),(1607,8523620411),(1608,229253878808581),(1609,8892366595150847484057),(1610,1396148323769114649),(1611,13208440772759500111942),(1612,169330495381533),(1613,76776124683524217620529326),(1614,4686022494356549386310),(1615,169331032498245),(1616,68727597703253),(1618,3137657),(1619,1134981331656056926),(1620,572025880273657885),(1621,4685981958108927680553),(1622,572010482949873689),(1623,140204444491977),(1624,1396172513025007641),(1625,123616244075262640916799494),(1626,84627943648315082530856985),(1627,9187564039927376715936),(1628,4612235508165166833709),(1629,195721459195949),(1630,169882935853115),(1631,68725986992201),(1632,68727664902194),(1633,68727664943154),(1634,1720444884832075873),(1635,68727664943207),(1636,68727664820269),(1637,56628540153864),(1638,886442146373812688432195690566),(1639,2892057),(1640,208915733127281),(1641,63307059474795447727063013204907196422),(1642,508963386433052713),(1643,193138595101796555179694358532),(1644,32039596730626463573786628),(1645,169328146358297),(1646,8117540287063797629128),(1647,2941239),(1648,1112512817314111641),(1649,22885007428),(1650,229253879201817),(1651,508963388446547988),(1652,136903694753975),(1653,46732935405590),(1654,423385097908404249),(1655,9408965512754080579751),(1656,4169459600602197000224),(1657,1445717610041311280),(1658,175928370536479),(1659,76473782453572829649191112),(1660,972894631594885268),(1661,1139548159779446972),(1662,33249260510085931900264473),(1663,10330613560679719968788),(1664,1148557009912217778),(1665,3468357198620704030740),(1666,1121531562246709432),(1667,1391679361644118066),(1668,463921344858964041),(1669,46732935372822),(1670,1135039058768027713),(1671,10920981438529142071321),(1672,2810165),(1673,10847144907794861588519),(1674,7121289990348245041297),(1675,2693449837285099118612),(1676,463917495762739225),(1677,1585336894333091920),(1678,69825297129504),(1679,136905708183753),(1680,136904701550793),(1681,139102919499964),(1682,1657386792661680173),(1683,13577312605487772540976),(1684,136905707937961),(1685,6369404561165725216498173058809895),(1686,5172633493308537641615927313563680),(1687,136905707823257),(1688,188573157072969),(1689,1441214010615504961),(1690,572010483352281110),(1691,10330613570576129957913),(1692,9372031486712725946576),(1693,1860047126156558406),(1695,96723253133210261218992193),(1696,519972560441794387891579454375607220174854),(1697,14647043595235762790406),(1698,1441214007527989280),(1699,188022797279302),(1700,116558433329173),(1701,34155733495848673559027785),(1702,65288783480757152201777297),(1703,96723253133210260077781057),(1704,9187564039926101377176),(1705,12987016787982039982112),(1706,76473782476090827786043592),(1707,7969822186295729070103),(1708,1121531561642483865),(1709,136903694672025),(1710,62126769528873),(1711,9187302777263858655256),(1712,563017031214563376),(1713,292751569643028488),(1714,4686035998008270135321),(1715,2576145827663652890332513010057222),(1716,1121531561441304760),(1717,46734747705364),(1718,8389492804),(1719,5704851481),(1720,572025879401349165),(1721,1711436585126092892),(1722,136904701305001),(1723,195721459277927),(1724,23893278828),(1725,563012079049842696),(1726,1032479776197312552461947576326),(1727,1788098381286154246),(1728,136903493345433),(1729,35736074264584),(1730,195721325019204),(1731,4685981958110672658452),(1732,6789090952341407989793),(1733,1441205211434917905),(1734,1616842849465811012),(1735,29058670640),(1736,980563363679120083354257047618),(1738,208915598680155),(1740,6912663593),(1741,1261038134381191176),(1742,12618036863913096044569),(1743,4686022487209388245024),(1744,188021186387990),(1745,38387896215203361088258056),(1747,463910897484898329),(1748,14462814860124271362078),(1749,314474552452502754392403271705),(1750,208915598762029),(1751,1085498367919104169),(1752,3375225),(1753,1657386792527208457),(1754,75264709028462819206832230),(1755,23893278788),(1756,991331),(1757,1612345298024538159),(1759,990910679573217378),(1760,8523220017553987543176),(1761,66526963736605),(1762,208927879831644),(1763,13135613063733839429652),(1764,25502392427),(1765,20669734931),(1766,114860497212369227316109332),(1767,75566940577960761782386870),(1768,16845856892),(1769,1531292598487195668),(1770,1261048029985841157),(1771,905329640322965649),(1772,9372031483412445790382),(1773,7951650389209365051927854758100998),(1774,9408965512754818982063),(1775,7121289991998519304368),(1776,1085497266058690705),(1777,101166882300039),(1778,990910679573217414),(1780,15906537669),(1781,139104999669853),(1782,1121520015763841193),(1783,16711614590),(1784,208919692550252),(1785,1085484072389091504),(1786,905332389906620425),(1787,76473634758007105168793752),(1788,9408681751338913300631),(1789,3137604),(1790,12987512183940916576288),(1791,9408965512754617909466),(1792,508963386097508372),(1793,4612235516961259495449),(1795,262470492037462823641966329862),(1796,119697676230361337695944770),(1797,229256563884124),(1798,572019281996030025),(1799,136904298897534),(1800,12483289211),(1801,572019281995890733),(1802,9076667381809868628134),(1803,1531270608053674004),(1804,68725986992153),(1805,16712130686),(1806,195719647010821),(1807,12101573075742717714500),(1808,1139548160450330797),(1809,27649654852),(1810,238047488974886),(1811,7969822186293514903625),(1812,463917495762599956),(1813,1400686560898859058),(1814,4501446951832281038873),(1815,139104126631980),(1816,1121506819946389657),(1817,169337273163801),(1819,209465488916577),(1820,69827377766485),(1821,15973802119),(1822,16711876734),(1823,136904298537113),(1824,53332018610205),(1827,208915598680141),(1828,1139548159376588957),(1829,9187564022333042925728),(1830,75264524615074624495427752),(1831,13540261456164526620678),(1832,10330613552982870114321),(1833,132507124736176),(1834,572019282331623472),(1835,21103786607843360405955800021114101766),(1836,1531274456545771545),(1837,2301972),(1838,436889298781052953),(1839,119857371897885),(1840,229256563752980),(1841,139104999809212),(1842,2629687),(1843,4362526768),(1844,136903761911961),(1845,35737349365785),(1846,195721459277892),(1847,14094321378694710378550),(1848,20804198425),(1849,210015244755041),(1850,69827377963105),(1851,139102516633757),(1852,1135043461646319725),(1854,1116976278525354005),(1855,973123632967559873774552662020),(1856,1121502422638190758),(1857,1391629878721429524),(1858,900819986737045558),(1859,900819986736922649),(1860,20737663084),(1861,1603350194404630533),(1862,227052842434582),(1864,8855446078255549882480),(1865,136904298930375),(1866,9335047913369357680668),(1867,62129319591981),(1868,62129319632941),(1869,508967237945139245),(1870,7248601138),(1871,2924603),(1872,7248601147),(1873,8117414157133011845148),(1874,572025879401078832),(1876,66524413141017),(1877,1333092430890999816),(1878,572025880273756189),(1882,1139540463197839517),(1883,117108257234972),(1884,76473634758005455833989178),(1885,115465033918162785513750550),(1886,7010591510957521068184),(1887,13208440776058034642985),(1888,1711436585461579853),(1889,1540287703718445129),(1890,5704704025),(1891,1441214007527866385),(1892,1139548160517480635),(1893,229255758536749),(1894,34156213174254880596557897),(1895,1121523315103834265),(1896,1531270608053674009),(1897,9076640358562769715350),(1898,139103053717532),(1900,187474987810884),(1901,136901412847718),(1902,1121505171081592934),(1903,16845856894),(1904,1391659019605188633),(1905,104465954168967),(1906,1135023662652006425),(1907,1477295581642145800),(1908,8389492786),(1909,128657491853509),(1910,4612068869479046815764),(1911,140200551833658),(1912,57430765657765662059315344),(1913,121510330073116),(1914,9408947465916823945366),(1915,5172559199072495879951453772742790),(1916,277332120513269112250800029745),(1917,9187518999530573209753),(1918,1121520014555685017),(1919,111225344864155832655814697),(1920,905319193217540233),(1921,1148557009711120574),(1922,1139548160517644384),(1923,139104060137645),(1924,1121531560635736217),(1925,175929444278319),(1926,869290396399902854),(1927,68727664902242),(1928,4990044749133920792454660816437382),(1929,572008834085003305),(1930,83418980732527781374738439),(1931,139104396091436),(1932,23891746924),(1933,22951927815),(1934,69827109331003),(1935,227057674756163),(1937,119686534126683053747314694),(1938,3547219),(1942,186923486978077),(1945,22952001543),(1947,53171067135856878346886160816244195334),(1949,3375159),(1950,136903761535060),(1951,67076786634811),(1952,13208440781555593109542),(1953,8120705072),(1954,66526762410006),(1955,572023680042541129),(1957,6490608781232529090569229977190406),(1958,4362559520),(1960,139100771557460),(1961,1540300898059304982),(1962,130869097962632419138052102),(1963,3547156),(1964,3088404),(1965,35737148137492),(1966,115153062307642239866871814),(1968,4685981958109330366505),(1969,8892303531561723240584),(1970,900789752046608481),(1971,572023680042516553),(1972,7969822186296669536391),(1973,572019281995767853),(1974,195719982653513),(1977,195719647109125),(1979,6287740115727451741438544965664772),(1980,572013784035139657),(1985,9261373537517409656887),(1987,195721190613069)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2296210,get4 s2296210 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2296210 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b161a9874b1199 0x2f7c33284e701b2 0x36631183611bf6 0xf8c1f383e515e1) (w 0x357c2e380d88f43 0x36644b3893481b3 0x36442d8b4711a2 0x14b206ccc2106f6)) (q (w 0x193c2f587f30f46 0x119a4b3c6230e36 0x364686446787ca 0x20ac5328b1e81b3) (w 0x29966b7892f121a 0x311c62484e70d15 0x1fe4507899f17be 0x299406c44e78fda))) (q (q (w 0xdcc1e78cb681b3 0x2e841cb839f01f2 0x269a1b9c40d08be 0x17842eb8cb70442) (w 0x2bd426985670912 0xfac1b94221881a 0x11e44cf8d3e86e7 0x88465b85190ff2)) (q (w 0xfac1cf802101f2 0x103422f8ba11aa2 0x308468680d901f3 0x8864cf8d4e81b3) (w 0x1dd41e7c9f7163d 0x2c06c88968baf 0x269e2618ac881b3 0x52c4954a65909a)))) (q (q (q (w 0x399c33386650496 0x1c5c4dc87b7036e 0x124421b492b973a 0x1c1421a89a88923) (w 0xb4416981f7012a 0x399a21acf071476 0xbdc32e4af1849a 0x1adc39c4ca38986)) (q (w 0x35245328a3a8d6f 0x2fea686c29715fa 0x22a4218874d0802 0x17a428e88630c02) (w 0x268c298852d0bd6 0x1c5c38f871d0ee6 0x10a41b08ae51a1a 0x215c4048c2101b2))) (q (q (w 0x21c2200c85b10ba 0x2bf405a8a3b134e 0x14b43d489f7052e 0x22a66cc83610a3a) (w 0x151451680b50921 0x161419380350286 0x12461b0823f03be 0x159c2488435117d)) (q (w 0x1f243db8531036e 0x1dcc34a89a30e7a 0x148428f89b90db6 0x1c7c38e89950bd2) (w 0x2b9413c874b0e2e 0x247446c8361173a 0x13cc454883b128a 0x23446cc8934886b))))) (q (q (q (q (w 0x118c5a38a2b086a 0x100661080d90802 0x1b2c21ac99b16a1 0x38bc32e4491996a) (w 0x22147b088829153 0x10066b7840095cb 0x2fee51d89a710f5 0x23da200c401121d)) (q (w 0x2d47ad4d0d8e7a 0x221423d88829a7b 0x317269ec23f1a7a 0x357e4ca8d3f8e7a) (w 0x2bea6c9c0b5052e 0x25947838d978ace 0x1c744d18d931182 0x39526c9c0b5052e))) (q (q (w 0x220c783824d0ace 0x34f46c9886f110a 0x2cd446d4d3d934e 0x259438b8b471372) (w 0x9ec6ae8afd10ca 0x117c5158d3d1476 0x34f606c8c210802 0x10a469e83731aa1)) (q (w 0xdce610840108be 0x220a69ec41b0d75 0x269c1268a131cd6 0x7f44604a139842) (w 0x268c57d85671e0e 0x221458f81710e3a 0x35444d38a1312ca 0x100422f8a2b01c2)))) (q (q (q (w 0x308406c8373015e 0x1ee40f985889427 0xd9c3b183a70d1a 0x3dcc296841d083e) (w 0x3a7428e85571e7e 0x2ba441f894712ca 0x1b6c61c89a31aba 0x9ec34287170e3a)) (q (w 0x191c5098a3b0c5e 0x3846a8845f1456 0x308420080d906e6 0x91c75240d9912e) (w 0x283c33243738aea 0x15d43118af50fda 0x2fc66944018b4a 0x1ddc5078c3b1e36))) (q (q (w 0x30842798af50fda 0xef205fc5750c46 0x10da1dec99f13ee 0x59451683670946) (w 0xca41958251047a 0x18b414889950e7a 0x2a142f385e50c56 0x2d41de8775100e)) (q (w 0x2fe05f800a8947 0x1fe22abc2791291 0x15d457a8a13879e 0x117c5084cd3817e) (w 0x364c673893a9b27 0x280c5424ce7815e 0x266c4a64da584f2 0x33c5c68ceb0e4a)))))) (q (q (q (q (q (w 0x13cc4a6c279015e 0x36946decced1842 0x308467388df04f2 0x266c6364ce781b2) (w 0x2e34675872518db 0x199c2d1841b019e 0x2bc61084f30cca 0x36f413c8a0304f2)) (q (w 0x25a46ba88df04f2 0x36405f8cd319ce 0x308477e8864817f 0x106c3c94a0381b2) (w 0x334c50188da99a7 0x118c1638bc912ca 0x280e06c8c2110ca 0xd842eb8a4f15d5))) (q (q (w 0x3646108d93126e 0x3b1446d4a4f8a3a 0x26144c04a4f949e 0x18046ba88db1342) (w 0x280c0578a4f12ca 0x36405f896d0c46 0x9e44a68cec817f 0x2d2c1bd89e2929b)) (q (w 0x106c3c988630c02 0x38fc311872f10a6 0x29e23c9cc2101b2 0x26061bb877717ae) (w 0x37ca4f1c72f01b1 0x10341cb8a4303c6 0x6bc2cf854e9407 0x26e450782a30cca)))) (q (q (q (w 0x2d444c0876a8a9f 0x341c3424a4f8836 0x175c5a84a7984f6 0x2bae76288d08baf) (w 0x280c5d04bd79ade 0x10a41be8bd708be 0x14cc3c980d91842 0x175c49a49e393c6)) (q (w 0x2bc15e8d751742 0x117c51588d88baf 0x35bc501caeb1d8a 0x308406c87930bae) (w 0x1daa05fc0bf13c6 0x3b442ebca4f0cc2 0xaf45d0893b06ee 0x21a4057841b0c06))) (q (q (w 0x253471646619c7e 0x147433088df04f2 0x106c71f886909e6 0x31b2330cc2101b2) (w 0x38b467587250a3e 0x25340678b8d19da 0x25a46ba88df04f2 0x21a420d80af0cc2)) (q (w 0x36471f84f3017e 0x38fc54540bf9842 0x2a7a330cc2101b2 0x10345a583970be2) (w 0x117c515479388be 0x28ec2518a64929b 0x202442b885d0e42 0x389a4f1c4f310ca))))) (q (q (q (q (w 0x3644f18463058e 0x175c5a84a4f9842 0x36430182bd06ee 0x175e05f8a4f015e) (w 0x3c1c1c285671d99 0x2e140b888ab01d6 0x236c43885a51ed6 0x2c6c51d89a7015e)) (q (w 0x1ffc36587ad11b6 0x175c6ce836119ca 0xd845278ce50ef2 0x21ea1c2cc21017e) (w 0x24bc61089a70946 0x29e22ebc90d1056 0x106c2eb8a3b0c5e 0x364c5a3893710b6))) (q (q (w 0x175e28e8c2101b2 0x243439084a317f5 0x2b0c49b892f1056 0x2b42251c4f313c6) (w 0x3642eb84a31d8a 0xe1605f83851842 0x28ec4d383bd1105 0x2d443ba89f70d0a)) (q (w 0x20ec48e8965015e 0x2d1c6ba8863128a 0x175e71f88528947 0x1c861de877516a1) (w 0x215c42e884d1a92 0x1c8242ec4291012 0x20ec48e8883016a 0x118c1638bc9128a)))) (q (q (q (w 0xb1c511472190ba 0x214242ec96510ca 0x1adc55e897705ee 0x28ec43186011f06) (w 0xdec3908e3f134e 0x21741bf8c2101b2 0x308406c84a30bae 0x19942e58ba88baf)) (q (w 0x25242f385eb0652 0x236c5a8877513ee 0x33943ff873b015e 0x128c2eb8ec506c2) (w 0x24d2251cc2101b2 0x216a2ebcd931aea 0x24d235bc863129a 0x118c1638ac31792))) (q (q (w 0x1c8450186b68e43 0x175c35bcc2101b2 0x36461083850946 0x1d2c4294385817e) (w 0x4ca251c3610a3a 0xe242d585ad077e 0x2ea4635853b15da 0xd8428e88cd06ee)) (q (w 0x1de43a98d9d1e36 0x128c0578ce50f5a 0x2bac42d413386c2 0x14cc1be81330f26) (w 0xe143978e3f0852 0x2fe61080bf01b2 0x4ce4d089ef16a1 0x2fc35b8d6f0cc1))))))) (q (q (q (q (q (q (w 0x192a05fc0d90e5e 0x249a06cc4a10b02 0x30040744385817e 0x267c59d86668947) (w 0x175e3ed87e7141e 0x1e12330c5e515fd 0x1ade33286670b52 0x1c86315862d0cc1)) (q (w 0x26423c2c6090ec9 0x183c3f3899f1a66 0x183c3ed8a0f0cca 0x182415548518c46) (w 0x218e0bd8ec690bb 0x214652a88510709 0x1c9c2f38449053d 0x214400544498cd2))) (q (q (w 0x8f424282908e4f 0xcac2f3814504a2 0x27dc33286690652 0x1f6c3f38a0f133e) (w 0x308427985a50c1e 0x12160b889b6828b 0x1ade3338c430d6d 0x74408824d03b9)) (q (w 0x9fc14848518032 0x2de43b249e3814a 0x280e2f4843693df 0x172c78d8aa50779) (w 0x2d414885e70cca 0x27dc53385010652 0x1f743bb8a0f133e 0x249c30787db0fce)))) (q (q (q (w 0x91c7a14a4f817e 0x15143618c3c94cb 0xca41958251047a 0x14044fb899f09e6) (w 0x1c0442887db141e 0x2fc493860f0fce 0xfaa361ca4f1842 0x18ec76443eb9d26)) (q (w 0x2a7e1448ad094f3 0x3bd255ec607158d 0x17fc7814ac78c0e 0x2bfe25d891a95d7) (w 0x17f259dcded1c99 0x17d450045fd8c0e 0x2d1e0208f629403 0xc7218ac2890629))) (q (q (w 0x18c42af431d8576 0xac61a982b08abf 0x25ea558c0711561 0xad4788497b87c2) (w 0x1c863118720970b 0x36aa57cc74f15f1 0x181c18e4ba99d8a 0x157e2b6855e863b)) (q (w 0x2e122b6c0191561 0x90c23d4ab18c12 0x2e1605b8e7e88f7 0x320253dc23514f5) (w 0x2f26195832900f6 0x9ec333812f0281 0x4be2a28bc90c5e 0x50617782ed10dd))))) (q (q (q (q (w 0x514334801d1e81 0x14043d585a5150a 0x51630787db141e 0x2f242a2814315dd) (w 0x944195881510df 0x2f725fdc329047a 0x2f243c78ae71812 0x2f76280883b107a)) (q (w 0x73404d8b51121d 0x2fec3898bdd0afe 0x51455c84c3062a 0x283c4fb899b0a02) (w 0x1f6c3f387dd0eee 0xcac11e81610c1e 0x18ec15d84f30652 0x2fc54586c3124e))) (q (q (w 0x293c4bb81411842 0x249c3a185c70e4e 0x2f243334145817e 0x252c09741cd8c5e) (w 0x4be1958a3b1086 0x140445688150399 0x20340e68872862b 0x207443741cd8a02)) (q (w 0x140461084f30656 0x274c07b82d28d87 0xbdc361862f04f6 0x27dc18a81cd0986) (w 0x1f9c36d8777141e 0x25dc393860f0fb6 0x8f4097832b02c2 0x293c0a2832904a2)))) (q (q (q (w 0x2fc2e38c2109e6 0x4be57e8a3a81ef 0x3dc0e6c73b130a 0x112454240f7828a) (w 0x322a0a2c9b90b4a 0x1b7a18ac3670aee 0x70c0d48c330c5a 0x283c4a58925028a)) (q (w 0x26e44d1841b0f6e 0x1c5c38e89f70de2 0x9e44d08f231716 0x2fc46e88431296) (w 0x8f412880b501ee 0x20641de444982ca 0x1f9c4fb89a1119a 0x140405a80f70c1e))) (q (q (w 0xcac62e8449194a 0x18441c244498652 0x1126224873d141a 0xe1207bc0f715a1) (w 0x34ac53146c398c2 0xa7a40ac2810c5e 0x20760a18c3d0bce 0x1bb440e897b0ba9)) (q (w 0x183c3ed87e31372 0x21ce3168c7a90df 0x70c0d48f871205 0x17c37a81450836) (w 0x6a62248ab8828b 0x5165338a0f0289 0x130c31d8bb910dd 0x3dc4dc874f05de)))))) (q (q (q (q (q (w 0x249c30787db141e 0x13cc22480bf0e4e 0x3222437c5c71842 0xefc3a287630956) (w 0x1b8c373862b0c5a 0x60c33285cf0ba6 0x2074437805b0b52 0x266c4dc8647065e)) (q (w 0x14043f186ed0fba 0x6a430787db141e 0x112405f892701ee 0x171c3938c2109e6) (w 0xd2c06b81448353 0x8f413c87c90f6e 0x1d3c28081a904a2 0x1f6c3ee89b9141e))) (q (q (w 0x2fc36189270c1e 0x2fc493874301ee 0x94440e8544828b 0x26e43a783290656) (w 0x183c3ed8a0f0a02 0x2fc2798449124e 0x21ca07bcc2101ee 0x19942e786e31042)) (q (w 0x35142d4818311ca 0x16c02e823d186a 0x283c376850101ee 0x249c30787db0fc6) (w 0x30842798449028a 0x1760a281cd017e 0x1c9a07bcefb1421 0x1c8435b41458b8e)))) (q (q (q (w 0x308427981450c8e 0x14043ee899b0d36 0x267c43187db141e 0x313402e86110fce) (w 0x266c3f3869b1806 0x51602e86110fba 0x6a6472862f18cd 0x2bc1c284850289)) (q (w 0x1bdc3e0405d80ba 0x86c2ad88150b5e 0x283c5318ae90cca 0x51614089b90db6) (w 0x7e00f801d0a7d 0x44a0e6cca90015 0xe1441a4113878e 0x77c1c385d484a3))) (q (q (w 0x299c37e86ed0a62 0x15e439d873d0e7e 0x14747158b34865f 0x17ac5d58af4870b) (w 0xe1e3118cc30aea 0x1f22224c463001d 0x201c4dc8dc91256 0x59c61387170ff2)) (q (w 0x33da0b3c623173a 0xd62255c5f30be2 0x3d74438455b9036 0x188c24484bd0c9e) (w 0x193e40c88cd08ce 0x1124327855b1b7d 0x197c192800f1b02 0x14746cc8a8b04a2))))) (q (q (q (q (w 0x223c2238f3a8ab7 0x2a2c1288d810ab6 0x20ec4a281668ab7 0x28ac6c088a111b2) (w 0x197c19284490ab6 0x3a2adca8b04a2 0x156c32f83251c7e 0x11246ad455b9516)) (q (w 0x1ade32f83250c9f 0x36fa361cd9915a1 0x225a371cf3f0832 0x1ade54586b70d86) (w 0xbb4455832f11ed 0x18ec690865911a2 0x93446c88df0976 0x28ec197c24d1cce))) (q (q (w 0xc9432f800f1aba 0x35c1b28f768dcf 0x23043e489e70a62 0xbb44dc870b1346) (w 0x1c5c38e89370ace 0x34844cb8659110a 0x18ec73b8279173a 0x248446d89650976)) (q (w 0x3dda37bc96d128e 0x8fc06b82050096 0x1c2c45f87c913ce 0x1c742b385931372) (w 0x2e744cb88830e2e 0x236431d8f5104f2 0x28ac4b48945123a 0xc9400784290dee)))) (q (q (q (w 0xbc29b46f78cbe 0x8fc1258702805f 0x147c01781df0a6f 0x2540a389370dc6) (w 0x1f244458d210366 0x236c4b284bb0f6e 0x1a5461c896d128e 0xb4c4dc8c870e3a)) (q (w 0x2bf438b86db05a2 0x32dc49a470384f6 0xc9c0ef8161005e 0x30e4371851f0a6e) (w 0x1cf438e869504f6 0x222c5158945132a 0x6cc57e87171372 0x1edc3e48095028e))) (q (q (w 0x28ac4b488d90976 0x321c16982d10e06 0x2bf438b89b90db6 0x1bdc51d862f04f6) (w 0x1b9c32f8325001e 0x256192865f0892 0x31ca0a3ce6512ed 0x225a29bc71702c2)) (q (w 0x156c35b8d81012a 0x186a04aca8b04a2 0x2c25d8ba10956 0x3c2248095058e) (w 0x2a2c128865f064a 0x3cfa04ac9270ab6 0x164c65142518c5e 0x156e2f98dbe8957)))))))) (q (q (q (q (q (q (q (w 0x368a2c9c5831ae1 0x16046b646b7819e 0x11bc25446e786be 0x17b4774871b0ade) (w 0x2bd43d28afa88df 0x1ddc272844a8def 0x9f413f87ed1c0e 0x1c0e4b3871b09a6)) (q (w 0x112c4fe880117bd 0xddc38184a908da 0x360c23786f70ade 0x341a237c6e7006e) (w 0x20d2373cd7f0fb2 0x36640b346f7817e 0x8f611e8b9682cf 0x1c0e23684210895))) (q (q (w 0x28aa385c4df1ac9 0x1adc48c472188aa 0x1c2c49946b7919a 0x254385891a8e4f) (w 0x1e960678d348e8b 0xd643e0c4bd1bc9 0x20866d08b8c902b 0x5c40538aa90655)) (q (w 0x21be301861690c7 0x35f2439c6f708aa 0x1cec1f2801b1e3e 0x318c6b28d630e72) (w 0x25401b891b02fe 0x25443987270c46 0x11bc39088d88e4f 0x119c2148ba91032)))) (q (q (q (w 0xd34362446f89e6 0x59c468446f88de 0x235a0b3c4671056 0x21ce38586c59752) (w 0x59c01b846f0d6e 0x25439384670c46 0x205443641678dee 0x218c22a872f1026)) (q (w 0x119e0b386f7012a 0x30ec3d08f25100d 0x1ade39d8c6288df 0x254385872f113d) (w 0x20140bf8b128e4f 0x1e863118c3b1286 0x59e0b384670e4d 0x236430b851d0ab5))) (q (q (w 0x11544388721097a 0x2e7461c871688cf 0x11bc23382791752 0x119e279862310c6) (w 0xd4c46682791c59 0x188c3d0887306a2 0x1bdc04a816708ce 0xd46424881482cf)) (q (w 0x2222233c51d0dc5 0x59c005435186a2 0x5c4053835c82cf 0x11be05387ea86bb) (w 0x156e4dc87771041 0x156a371c2c90c3d 0x274089455b819e 0x2bd4549814908ea))))) (q (q (q (q (w 0x27341698bdf13a6 0x1cec36d8a0f130a 0x44e13d86230e72 0x1c9e0b880a717f9) (w 0x21c443b887d1751 0x20162f987c08f43 0x44a410cd7f172d 0x9ec31187391872)) (q (w 0x1d9c20141138e4e 0xf6422144038d5a 0x59e0b389268ecf 0x35fa410cc491041) (w 0x15cc3b14873930a 0x27343468af50b0e 0x9f413f84e50156 0x25f47898f5b0e76))) (q (q (w 0xf1c254457391ee 0x2bd42698dad115b 0xf1c2368ef89207 0x21fa495caf509a6) (w 0x248c01b89a71b06 0x252e32f8325113a 0x35524b3c72f11a9 0x24c24bdc4551452)) (q (w 0x25ea4a5c0bf1296 0x218c43d497b8c76 0x1bf4548814092fb 0xdc195873d10c6) (w 0x19644318ed493fb 0xa324fec63b13fa 0x137c0538c6f12f2 0x2e6c4fe8896851b)))) (q (q (q (w 0x252c4bd84291ea2 0x25ee0538b8892f3 0x10a47a8897912f9 0x2fc4aa494b9296) (w 0x2c84204837092f3 0x3ac26b809b0a26 0x1cf450786cd0cce 0x25f625d84550e72)) (q (w 0x27f64388da71105 0x2bf2506cd5d12f1 0x18bc7a685378a6e 0x225c50684bb08aa) (w 0x1cf437e81de941b 0x28a601b824d18ba 0x293e4af817f1e99 0x227c1fc84df143d))) (q (q (w 0x28365068a4f1452 0x3843938e950d39 0x25f4195469d8c8e 0x115425d85370c5e) (w 0x2fc317894b0d3a 0x14de2798037141a 0x3d3234ec65f1245 0x225c29b897d962e)) (q (w 0x1c8423389348a6f 0x323c49984550976 0x18bc05f85371262 0x59c04a894b1476) (w 0x14de567895e88cf 0x29524a5c0bf1139 0x33c3f5495f80ba 0x287e0538967141b)))))) (q (q (q (q (q (w 0x2e34392898515f9 0x28ec13d89671453 0x25450f887f134e 0x1a7619280bf0d3a) (w 0x259e0b880a7145d 0x1a76233869d02cd 0x355250fccad15a1 0x115430b85f30be2)) (q (w 0x2e1a527c69d02ce 0x25743e48a9199be 0x23444ff89329553 0x235c14688709627) (w 0x27fc4b38880851b 0x3d44146c28d019e 0x3cea4b3c4290e5e 0x235c0678aa90a9e))) (q (q (w 0x1b5c2ca454f8c5e 0x47c2a7817f18c6 0x75429b8b13051a 0x2ec229bc62f06f6) (w 0x2f0c0a286e5037a 0x30dc3338dd508ea 0x1b3464382d31cde 0x26e436d8a0f1e3e)) (q (w 0x5fc63187390e7a 0x9ec146811f1236 0x14dc2e3862f1626 0x293c4b38a3b0e5e) (w 0x119c0ea8167012a 0x25da0a2c9270d3a 0x3b8434241678eda 0x2fc46a44678836)))) (q (q (q (w 0x273436945378c06 0x3d844468ab28a9f 0x1cec4398b6c8b2b 0x1a762b58a070926) (w 0x1a74254846d0ccd 0x2bd4269856b0af6 0x25462f87f9100e 0x188c48a893f1066)) (q (w 0x1a765d488d48af7 0x5142bd889d1b26 0x245449f809509e6 0x3e40a2457b817e) (w 0x2fc4ac857b12aa 0x3e415e869c81f3 0x24fc48a89591742 0x2fc2798145012a))) (q (q (w 0x180c3598c5c8af7 0x231423d832f12d2 0x39ac51d888905d6 0xe1c453824d1aba) (w 0x354452a80950af6 0xcbe0a2809501c2 0x2ea2273cd7f09cd 0x1e822bdc8ab1162)) (q (w 0x15ee2bd82eb10c6 0x188c61d854f0ffd 0x153c1b9857a8a9f 0x9ec2ba8ee886e7) (w 0xdcc34eca3b0a9f 0xcbc6c9809509e6 0x2e7446d4373828a 0x1fe44cf89f71a9e))))) (q (q (q (q (w 0x15ec1008a9505fe 0x364c04a84f3064a 0xbfe1b98145065e 0xd744cf8d4f10f9) (w 0x30ec4698947100e 0xcbc6c9809505fe 0xbfe1b98623028a 0x353c4908ba911b5)) (q (w 0x2540a284f30226 0x251c110880686bb 0x28ec17d835d1876 0xc94311837305fe) (w 0x2c0a2832f1b26 0x1c9c1768a3a8443 0x88c7b5887f1176 0x2fc04a832512a6))) (q (q (w 0x51422f82211456 0x5047b588828447 0xbbc44b824d1cd6 0x16540b388be8283) (w 0x9347358ae482cf 0x59c17b88970b8e 0x28ac04a81411476 0x5060a2845f0442)) (q (w 0x289404d8a0d15a1 0x5046c986170be6 0x117c11080950446 0x29c7ab4141828a) (w 0xbbc57d88850f52 0x9444cb8a3b0ace 0x14746df84190bee 0x35444aa89650976)))) (q (q (q (w 0x28ac05f809501c2 0x5040a2845f0442 0xdf43c9895482cf 0x68a111c45f1456) (w 0x236a0d1c40d168e 0xc940d18251941a 0x68e0a2809501c2 0x68c0988cb704a1)) (q (w 0x88c25d8a250136 0x364c30b837d0be6 0x28ac05f809502ce 0x5040a2845f0442) (w 0x50605f89588263 0x32320b3c7a511bd 0x2bd46e484710b02 0x312c36d87f305a6))) (q (q (w 0x1c5c4ca8c471892 0x9ec57e81130e36 0x22f444082eb1476 0x24644a1857310c6) (w 0x188c04a889f106e 0x44c38580948227 0x2f1405383b08227 0x44e09881128347)) (q (w 0x8865338b010739 0x137c68e42238052 0x44c4b1809502fe 0x246427341138262) (w 0x1fe44fb889f106e 0x188c3f68a0f1876 0xbee098874484a3 0xbfe48c89430d89))))))) (q (q (q (q (q (q (w 0x50422c8a1102cd 0x25408982fb12c6 0x248a089c131028a 0x4c40a0c65f064a) (w 0xbee22c886e82cf 0x1f220b3c14502ce 0xcbe0678b9d0fc2 0xbbc146435d91ae)) (q (w 0x59c1ae8acf1476 0x44e0898131012a 0x1224098c3591bc9 0xe1c52a4167943a) (w 0x51404a80e11aa2 0x2547358350851b 0x25b4126814508be 0x25407080f91aa2))) (q (q (w 0x3e614688a7028a 0x201c4cf89f71041 0x12a42368bdf1a3a 0x2bd46e484d30b02) (w 0x20dc48c894304a2 0x2fc04a870b10c6 0x3e6005889701f2 0x254c5bd85370c2d)) (q (w 0x3846a8894b12f2 0x117c51580bf012a 0xdbc77540bf828a 0x18dc31c8251887a) (w 0x117c25d8cfb0bee 0x44c0a280bf051b 0xbec05fc14101f2 0x25407086e3028a)))) (q (q (q (w 0x51405f8459064a 0x35a46c98140817f 0x51405f8603057a 0x506200800a81f3) (w 0x25a448e8ba911b1 0x3e42798141128a 0x20143d04141812a 0x237c40d88631696)) (q (w 0x13cc0a28459012a 0x24844a38ba885f7 0x1f0402b435192da 0x15842e2859d044e) (w 0x78c1b785e10bbe 0x2d1c1cb85f30042 0x10345d08b4b1486 0x197c0a082fb06a2))) (q (q (w 0xdf405f8113012a 0x1bdc279814508b2 0x188c0b3405781f2 0x237c40d817f09be) (w 0xbfc4b140bf91ae 0x5044ff80be8283 0x116407c809500ae 0x246a02bc1450dee)) (q (w 0x59e0a28113051a 0x15a0f1caff0cb1 0x2b4202bc6f702ce 0x15c4ff816781f2) (w 0x206c40a4057812a 0x3e404a886310e2 0x2fc0a286f708b2 0x1bdc22c80f9012a))))) (q (q (q (q (w 0x1c840a040bf828a 0x15c37b80bf13fe 0x246a02bc09501f2 0xa3404a816713fe) (w 0x51437b80570226 0x284c53d4057924e 0x256195832902d2 0x14ba05fc3750731)) (q (w 0x6f43ef40f98bd6 0x44e14e829f037e 0x14b20a0cd3b0fb5 0x59e64f81459b72) (w 0xc940078c2110c1 0x3ad443d428d8cbe 0x51429583610ace 0x73402b42fb9b72))) (q (q (w 0x15c0b384d2839b 0x143c0c141678016 0x27340b3418384aa 0x1f9c3ee89f714ce) (w 0x17720b3c0570c22 0x135c334859f1c5e 0xcac11881610a32 0x95620684610652)) (q (w 0xd845a88123148d 0xbfe25887fa8247 0x5121a8c0b5052d 0xbec474435d86c2) (w 0x15c47b805d04aa 0x21ec25588b485f7 0xd441ae82fa86df 0x36da17dc05715fa)))) (q (q (q (w 0x15fc649435d86c2 0x30f45e488791056 0x2dc2f3827d15ce 0x13cc11a8297051e) (w 0xcac03d89e30a02 0x9541b743738652 0xd441ae805d06e6 0x27dc533895f05f6)) (q (w 0x1f9c3ee8a0f133e 0x15c14686110fb6 0x3dda12aca8b02ce 0x207479b42838506) (w 0x1d3c2808c490656 0xdbe266805685f7 0x13cc3f3899f05f5 0x183c3ed8a0f1372))) (q (q (w 0x7360e68ad100ae 0xe9428f8f730505 0x17c5c587bf0b5e 0x174624832b02ca) (w 0x283c28087dd14ce 0x1d3c3f3899f02ea 0x15c30787db1372 0xe8c2c48aa482cb)) (q (w 0x6dc02f87b91eee 0xa7c14e8f730296 0x19a42f385e30c56 0x1d3c1b781650cca) (w 0x17447b817515a2 0x299c3f3899f1372 0x1f6c50785010fba 0x73432380570c1e)))))) (q (q (q (q (q (w 0xbec5684165851a 0x26e4507899f02ca 0x13cc30787db0fce 0x2b420b2c057051a) (w 0x85c0c141cd84aa 0x60e03d8665187a 0x2afa091c1230655 0xcac118816105fe)) (q (w 0x266c09142838652 0x183c3f387dd133e 0xa0a17dc0570247 0x243c3a1840d08c2) (w 0x2a2c02b828d05f6 0x3d2a0b3c95f02ce 0x283c4cf832b103a 0x14043ed87e71372))) (q (q (w 0x1f6c4dc8a0f0e9e 0x15c14684f30c1e 0x1512141c167039a 0x60c40e85e717b6) (w 0x1404194832b00f6 0x26e4507899f0e9e 0x183c02e87db0fce 0x15c14684f30506)) (q (w 0x59c0e6825502ca 0x2dc14b405d906a 0x274a0b3c2e102cb 0x2ae20c1c27b1a0e) (w 0x7cc57441cd934e 0xf3c3f34255850e 0xa1e02b82838c22 0x308a146c2b10a59)))) (q (q (q (w 0x128476042e18c4e 0xbfe2c3865285f7 0xbfa1b7ce1b0c39 0x109c2fe42ff8942) (w 0xe1e6038d4686e7 0x31121c6c6e90719 0x15ac17d8a2d1052 0x13b4541439785c2)) (q (w 0x351a1cec6770cea 0xa1c59f43a387c6 0x32ec71287a8874b 0x89468889a08763) (w 0x33c74143cf815e 0xe5a200c0af0aae 0x246a1cbc73d0fe6 0x38644b044279c32))) (q (q (w 0x12ae70c88d688db 0x19415e80dd1de1 0xb8e1b982e2857b 0x1de463543738aca) (w 0x2d8c60144bb94c2 0xf941d144cd9e36 0x296429381828747 0x1c7c3b980af0836)) (q (w 0x1a144ca87f30c9a 0x60e31086411476 0x10ca273c1b50a49 0x1f1c2e84501883a) (w 0x159411385c08a1f 0x195c2b08a8e8a4b 0x19d432c847d1cc6 0x35d415e85c088fb))))) (q (q (q (q (w 0x181c67782b2857b 0x16442658a9a8a4f 0x151610086988a6f 0x2b421cec8250739) (w 0xb8a2b2cb3104f2 0xa2423e82ed0d32 0x9ec5e642e395d6 0xbec17088288ad7)) (q (w 0x15ce2608c7885f7 0x15ee33985b5151e 0x274419585e71745 0x85440f457f82fe) (w 0x89415183e309d2 0x3c6c4dc80cf0ab6 0x27c62a42258eee 0x15740d584e90f16))) (q (q (w 0x26d204fc4750292 0x271a0d5c61502c2 0x2952151c57b0966 0x3c6c04f447594ca) (w 0x266c3ab82d105a6 0x1cac1f283530e62 0xa7c6768e2d0e4a 0x18a420d80cf0502)) (q (w 0x2cd466f8a7e813f 0x2adc0c382a287cb 0x61e33986770b76 0x44a151c7a90a61) (w 0x2372016c033005a 0x30c44b041139d8a 0xa1c11244b38956 0xb8419487db09e6)))) (q (q (q (w 0x5ec0b487dd139a 0x18443f3899f0656 0x12ca112c92715a2 0x896112846d18ca) (w 0x30ba0c3c641030d 0x351c2ef877d0b3e 0x28ec0c384d70a12 0x252434282770bd6)) (q (w 0x2a9c1bb82871c36 0x13a46dd881e88db 0x310406480330eba 0x2fd46ea80eb18a2) (w 0x1eac368877318d6 0x2bc38b871f0eee 0x11b2259c3770836 0x310c635446d9036))) (q (q (w 0x1c7c25987770da2 0xa1c118846d0e2e 0x2bc469881909e6 0x1cec4c28b1e88db) (w 0x236423683270967 0x1006200887111a2 0x10e42508403071d 0x351c21a87788807)) (q (w 0x9dc51d818709ae 0xa1c70d89490d0a 0x1a1a0c3c0af1036 0x1e2c3ec87610c4a) (w 0x3241b1875d0f1a 0x29646288c4109d2 0x1ddc3b98c6b17ea 0xddc0c387170e3e))))))))) (q (q (q (q (q (q (q (q (w 0x234446c80af0836 0x233440c88d310e2 0x13cc20081691d8a 0xd8c2014187850e) (w 0x6f40df817b1062 0x1dcc01687b7177a 0x1c5c38f89b90eaa 0x342c2ab80cb018e)) (q (w 0x250c41b80af04f2 0x15fc499895d1232 0xb62e381870956 0x20a20c3cf0b072d) (w 0x128419481bf9426 0x1cec3658c43091e 0x2bc53084bb1796 0x234c46888d911b6))) (q (q (w 0xb476288cd1032 0x32bc76284aa805b 0xfac5ea402d805a 0x5a450982fa872f) (w 0x298439d832b0652 0x206446988d111b6 0xbee1cb8ec5119a 0x6bc26a81871d21)) (q (w 0x26544dc873d0f6e 0x342c2ab80cb0e2e 0x15fc48c8943106e 0x386c21480e10956) (w 0x32bc17d40cb850e 0xb6112802d0196 0x150a065c283124d 0xddc10b82150a3a)))) (q (q (q (w 0x2bc26688a11306 0xd8c37341878f5a 0x19343b98555168a 0xa5c50986250e3e) (w 0x61c11c8b97145a 0x2bc266841b012a 0xca45e584a1091e 0x256195817b02d2)) (q (w 0x61e44a80371731 0x106c04a899b1da1 0x1df401b838c812b 0xf841f183a31136) (w 0xe7204ac187012a 0x19344d685670306 0x189429189f70dbe 0x8e451682971426))) (q (q (w 0x243449789351132 0x5ec1188095105a 0x181c195832902d2 0x2bc266841b0b8e) (w 0x5ee5e584a1091e 0x60e33b8c190a4d 0x9dc51d8641062e 0x1ddc4c289490d0a)) (q (w 0x106c0bd87390e76 0x2f5439786071696 0x149a0bdc0cb07d6 0x1a1413b8a3b0c82) (w 0x2f543b242259292 0x25244d6822485f7 0xe36773851686c7 0x31ac22784d701c6))))) (q (q (q (q (w 0x106c0b087790ea6 0x6fc4b240e386ee 0x5a448e89451076 0xf863038d28873b) (w 0x317444d8a6101c5 0x12841ce84cd012a 0x61c5e58489091e 0xca4195872f015e)) (q (w 0x24dc62e8898812b 0x5ec3978095195e 0x37e204ac02d0196 0xaf42e08225044e) (w 0x19d433b837309da 0x1a1451d8641062e 0x38404a873b130a 0x32c0bd86070852))) (q (q (w 0x22540df4095805a 0x133452a8c5d1136 0x2bc5e5848f0942 0xcac0b483291aea) (w 0x25425980cb02f6 0xa240c1402d805a 0x28ec18b86070c82 0xb60168426812b)) (q (w 0x2a020c0410735 0x9ec464402d805a 0x12544fd40cb84f2 0x3b147428a5881c7) (w 0x18440898caf015e 0x1c7c4c287730fba 0x44e4d380cb1292 0x1cf40b4cc631235)))) (q (q (q (w 0x32c4a4817b932a 0x5a20c1c1131592 0x44c05783070e76 0xb455c81830912) (w 0x18c431986608227 0x15742388c4e82d3 0x5a434382d105a6 0x309462888c70746)) (q (w 0x1b6c3bb87730836 0x1a1413d87170e3e 0x10a407089a71476 0x13cc057802d0c8e) (w 0xc5c17141699572 0xa2423e41838c0e 0x61e30382ef062e 0x61c51d817b0d09))) (q (q (w 0x44c143802d1686 0xcaa016cab902d2 0x12140164113939e 0x2b2c39d4169924e) (w 0x44e252832b0226 0x2d2c5eb417b914e 0x61e14381691c36 0x2a449b84911145)) (q (w 0x15ac3bc8094837f 0x106c45384a5060e 0x8960548dd2812b 0x1a6c04a8cb506c5) (w 0x894061877513ee 0x106c01680a913e6 0x386c5a581870e5e 0x24ea04ac28702d2)))))) (q (q (q (q (q (w 0x2d2c21480951dca 0x25614381691c36 0x24d47508aa30ad5 0x2d0c0c18a3b08ce) (w 0x2a42148b4b012a 0x5a41438e1b005a 0x89204ac41b030e 0x32d44b686cb1336)) (q (w 0x44c49d422793da 0x2a40b8817b044e 0x89e13d8d1682f7 0x2264126827b1495) (w 0x60c51d81bf08ce 0x25341cb817b1686 0x10a40c380951aea 0xa1c01680a902e2))) (q (q (w 0x3b1446b409582d2 0x3cb44ce8c6282f7 0xcac183873a830f 0x2a40b8817b0932) (w 0x258a0bdc095005a 0x5c460e4187830e 0x44c0c38b430306 0x5c4214809502f6)) (q (w 0xa1c0b4802d0152 0x25624084f0805b 0x28ba016c02d0749 0x10bc1464113819e) (w 0x1f220b4c4950916 0x20d20b8c32b1376 0x33c0b8417b805a 0x197c70d8d0482e3)))) (q (q (q (w 0x61e4dc8e708307 0x6fe5b686271b21 0x274a143c0a70225 0x249a146ca9313aa) (w 0x115448d42bd954e 0x5fc0b88ad085c7 0x5ec49382bd05c6 0xaf65cd811282e3)) (q (w 0x225c49383e102e1 0xd8e6078f0682e3 0xdce30881870fb5 0xe5e1f38e4f0b61) (w 0x1f221ceca0b1519 0x15c48543a38296 0xe9618b830112ea 0x29d21f0c4250239))) (q (q (w 0x8c7b443e38042 0xfae2c18b2a87cf 0x2dc53381690859 0x184c34887dd014a) (w 0x90c0ec440186c2 0x109653e8b508807 0x109e1d683b70b35 0x10b614a87a30da9)) (q (w 0x279221ac9bd170d 0x2ca2227ccc71d12 0x21aa233c3a90b96 0x11b602b895b005a) (w 0xcc2238c0a919fd 0x7ec181447d82f2 0x199a181c2eb182a 0x19e20a4c2d30292))))) (q (q (q (q (w 0xa2442e448196e6 0x125626f84508923 0x2822255c57d0ca5 0x10446ec44b38f2e) (w 0x34e2043c08700ca 0x2e4436544bb880e 0x33fa266c41b08e2 0x5f407444d5814e)) (q (w 0x93c0ee40e98066 0x17ac78741dd806a 0x3aea127cee9027a 0x14c2284c777141e) (w 0xf162c28205078a 0x4c228bc5f3151d 0x33c23741318772 0x149e4dd88ee88df))) (q (q (w 0xa3a2a1ccaf124d 0x17fc68f45558196 0x206c1978a8a8aaf 0x200c335455d93d6) (w 0x288c3d789528ad7 0xd1a2bdc95b1262 0x17fc6ee8f0d08fe 0xb141378de30d5e)) (q (w 0x38fc4a8859f0af6 0x105223fc2c51586 0x11fc72985df1382 0x2554561826f1c7e) (w 0x27a223fca3f058a 0xddc1f2457b8c06 0xb145228931129e 0x22742bd88d504f2)))) (q (q (q (w 0x23b21f2c47f147e 0xb4c57481090216 0x32742b5447f8c5e 0xd040cd83048ad7) (w 0x127c255457b8692 0xa5452982048957 0x28045bc457f8486 0x9ec31786868b0f)) (q (w 0x61e0c3876a8b13 0xde22cac4831311 0xb845b640c98192 0xca2170cdad05fe) (w 0x267c6bf832b047a 0x299c1f5423d93ee 0xb402e42ff939a 0x4ea1bcc4290657))) (q (q (w 0x93a181c2eb0606 0x24ac33243eb8aea 0x14c22cec62317be 0x12ca2d7c6550ace) (w 0xc2c18f44b38ede 0xd022d8c3490686 0x6641a445b584c2 0x1096212892c8be7)) (q (w 0x31fa30bc5950275 0x1234325462b8486 0xba46ef448d8c4e 0x2141ca8c568cc3) (w 0x8a40f5439582a6 0x9bc1a08349072a 0xe56160857a8453 0xd0c1a482730609))))))) (q (q (q (q (q (q (w 0x305418285b48cd7 0x16d6173866b032a 0x1a1631d82e90cb1 0x305a348c57d142d) (w 0x99c18246998572 0x11f2359c3490686 0x15d4329447d849a 0x18343ee89cd092e)) (q (w 0x1b4e24b8a928d8b 0xb940e88191164d 0x2ad418082890fe2 0x38820e8c2c51d02) (w 0x1dcc5cf46d785e6 0x1fdc3d38b388dbf 0xc0414482da8dc7 0x1ba625283068dcf))) (q (q (w 0xc1237bc22d0b89 0xba42bd834304da 0x12f44a0470b8582 0x167c2a8412d825a) (w 0x945e08663107a 0x18fc1dc4551804e 0x267c63188fa8cc7 0x211448d86110fce)) (q (w 0x398c45986628e37 0x1c6c17486590cae 0x18403483dd0512 0x206c30185f100ce) (w 0x137c3018845194e 0xf74563884b1236 0x94033806100d2 0x3a331c81b0046)))) (q (q (q (w 0x2b1c331880b056e 0x19c030806907ba 0x206c7718023004a 0x2ae4670805c8cc7) (w 0x204c30787e71eaa 0x202c15b82bb11f6 0x212c413882f002e 0x21140118025158e)) (q (w 0xee238dcee30c06 0xb6c08b863f03fe 0x45e03482ef140a 0x1c0c2548523192d) (w 0x1ddc413882f06ee 0x8f442041ff8f56 0x7fc41684531486 0x212457a8bed078e))) (q (q (w 0x20bc00b811f022e 0x13cc0138021104e 0x1a4033802d1282 0x27343f387db00c2) (w 0x45e47d86110fba 0x45c0ffc4851571 0x212c14488fb108a 0x17c40118025158e)) (q (w 0x180c38d86090eca 0xddc01b838c822f 0x31f4422423d8332 0x188c30487650c06) (w 0x1a41ee8ac71096 0x8c012806700c2 0x20b463a88411036 0x184c3f28755047a))))) (q (q (q (q (w 0x3b8c15a88130e36 0x18243b28603108a 0x2b1c38c84f10332 0x269c4248023004a) (w 0xf74331881b022e 0x4b4033806100d2 0x180c42289a71092 0xf743318117064a)) (q (w 0x206c033806100d2 0x4b67ac8612822f 0x45c55c823d814e 0x1a41ee86630e36) (w 0x180c422806700c2 0xcac41a41179036 0x115c0d581028657 0x6ae42280210046))) (q (q (w 0x6ac1c6c4851515 0x12a642281ab8656 0x23ec254800f0719 0x2502254c8451096) (w 0x19c0308c21144e 0xbbc42588fb00d2 0x17c42548ab9039a 0x13942d588ac839b)) (q (w 0x2734333866515ea 0x2fb43ed87dd141e 0x209c41783790c22 0x12a608f84f30c46) (w 0x1d9425481ab1571 0x246a0d5c8451092 0x73442481ab1cea 0x45c18082a511f6)))) (q (q (q (w 0x212c3048603108a 0x18403483dd158e 0x206c011802500ce 0x2fb44568af4822f) (w 0xb4413882f023e 0x139456687dd139a 0x283c33285ab0cce 0x23ec02b86110fb6)) (q (w 0xa2415986230602 0x8c0128ac71096 0x7361c680568357 0x2ae40d5854b1079) (w 0x283c332859f039a 0x9c54586110fb6 0xc0447d80570c46 0x2b1c42582890566))) (q (q (w 0x175a0d5c023004a 0x204c30887e71eaa 0x38400782bb09e6 0x20bc00b86230356) (w 0x23ec02b8ed3104e 0x212c14482b30602 0x6ae0118025158e 0x3d5455c81931581)) (q (w 0x204c22b86110fce 0x5c00782bb0656 0x3b4c0108827105e 0xacc18088fb00ae) (w 0x94563884b0512 0x39dc4a041cd8046 0x23ec0e68a8b005a 0x8c01282b30602)))))) (q (q (q (q (q (w 0x18403480670512 0x2a2c0ff81ab1092 0xc0447d8057039a 0x2b1c42582890566) (w 0xf7408b8023004a 0x206c034806700c2 0x21120d5c987022f 0x206c15c81cd930e)) (q (w 0x67c41c41ff822e 0x26c50780fd159a 0x8c3088b310fb6 0x27dc4e942a58042) (w 0x20b2254c7e7071b 0x276442245ab9ade 0xb470789408baf 0x25f4030806900ce))) (q (q (w 0x21142eb82bf1516 0x2cfc47d81171036 0x18fe6328a8a8baf 0x15a0d5c1ab0bad) (w 0x23ec0d585d7930e 0x64455c41ab822e 0x1c0e17a8ab88cc7 0x7340d58adb1035)) (q (w 0x16342a841ab822e 0x15467548a8a839b 0x180c4228117056e 0x45a2c6c81b0356) (w 0x6ac30188450aa2 0x211413d82a51036 0x181c425862f0c06 0x206c2c681170356)))) (q (q (q (w 0x73430742a59572 0xee426f858b1082 0x398c26184b71236 0x21142f886570cb2) (w 0x181c425862f0c06 0xbd408b881b0356 0x184442241cd854a 0xee640d81ab0c06)) (q (w 0x16409a809b0951 0x19c03085f304d2 0x20e40cc8573059e 0x283c5ef84d7159a) (w 0x210415283b90fb6 0x212c31781ff18fa 0x73442481170c0e 0x18243b28603108a))) (q (q (w 0x2fd209ac81b0356 0x106c36c86870a6a 0x205c1e3890304f6 0x4d4178864d09a6) (w 0x2f7c3328acd09ca 0x1b6c3bb8a0f139a 0x21241dc87db0fba 0x20bc152811f039a)) (q (w 0x18bc3048765104e 0x206c0d586071096 0x175c47d4135822e 0x181c4258117026a) (w 0x302c08bc81b0356 0x6ae1788a6a826b 0x2ac14941cd8272 0x8413781e683ff))))) (q (q (q (q (w 0xdc59241e7804a 0xee62b38a78854b 0x1621e3c3d307d1 0x123c280405985e2) (w 0xd0c13182cc87a7 0x16dc71d44a9868a 0x140634387da89cb 0x28da29ac2791d39)) (q (w 0x1d946d388130586 0x20b4016882309ca 0x118c22f88351516 0x45c012802108aa) (w 0x197c71e8135108a 0x7a2272c135108a 0x23ec0b8880b058e 0x9401081d503ce))) (q (q (w 0x45a2a8c135108a 0x369c54545738e96 0x19ea2ebc1170b1b 0x15042cf86730642) (w 0x19c277827906ee 0x21142ff829900d2 0x13941d68117026a 0x15445ea87651026)) (q (w 0xb45454321804e 0x30342a0c83508ca 0xc844168d1f080e 0x4d442285ff11f6) (w 0x2ae429b88488643 0x9a440b84cd0762 0x2a2c41a85e10462 0x17fc3918d1f080e)))) (q (q (q (w 0x21145ea87650376 0x204c08b8027026a 0x8c461443b18aa2 0x133608b8279080f) (w 0x9c5ea858d0ec9 0x20b42a88813022e 0x139448d83210762 0x21142ff832113d2)) (q (w 0x3de448d43b1826a 0x211401080230dc2 0x4d442580571046 0x12ee1d784ba89cb) (w 0x45c0dd84cd0bb1 0x202a266c1e71026 0x20b426680af09ca 0x1a429985c50976))) (q (q (w 0x212c02b8823075e 0x20f2266c1350762 0x9426684e5815a 0x133609a8845004e) (w 0x211401380250159 0x175c3b240ad826a 0x15c41181e71026 0x211451f81351096)) (q (w 0x4d442580571046 0x250405684bb105a 0x19c03083b1099a 0x15c42543b180d2) (w 0x4d40f3855111f6 0x29e46bb884883cf 0x19c0308a6307ba 0x299c3da872d00d2)))))))) (q (q (q (q (q (q (w 0x45c0dd85110f5a 0x1b84706891a87bb 0x4d442280210046 0xf743b244bb9096) (w 0x212c01380250a96 0x210403483af0b86 0x28ac41e44cd8762 0x4d442281171b4e)) (q (w 0x369c33c883c8a6f 0x4d442281170532 0x246a2a8c37f03aa 0x22ba2c6c11714e6) (w 0x117c20283a106b6 0x4d442280210b1a 0x19ea2e1c551105a 0x17042a184ef0aba))) (q (q (w 0x1842e189411a42 0xeb414c806900ce 0x211426683b1075e 0x20b408b80e1026a) (w 0x2c2451d455d8aa2 0x37fc5a186411092 0x1a451187650b82 0x197c1d783ad022e)) (q (w 0x272441a82c50bfe 0x8c01086e11236 0x3022e1c135108a 0x170c40545c58322) (w 0x13361d884cd0aba 0x1d4c3e28b371079 0x5c2b98a6d0a3a 0x9340128827105e)))) (q (q (q (w 0x4d442280571c36 0x15761b083f911f6 0x45c293c52718b9 0x210426688fb0eca) (w 0x9c0e743b18762 0x4d442281170532 0x2efa1d8c3b103aa 0x133608b80cf02fe)) (q (w 0x40c1f381930181 0x8c016880b058e 0x20d409a88450042 0x3045db88228183) (w 0x144a1f3c135108a 0x186c2788bb3079a 0xeb403382c30306 0x4d442284550972))) (q (q (w 0x204c16183e28973 0x15ce09a88450762 0x4d442282c303d1 0x204c0f4c0250042) (w 0x150622c85408be7 0x4d402b8171167d 0x211416383e28c13 0x182440583e3826a)) (q (w 0x204c2b9864d91f6 0x12ec3b243b18762 0x4d45c188448977 0x934679847c8ae7) (w 0x3c190884107f2 0x20b455c857311f6 0x11145d983a10176 0x4d4422802108ba))))) (q (q (q (q (w 0xf441eb83db0ace 0xf8c409891b0762 0xc842ae88408ae7 0x4d447d8057167e) (w 0x8423283988643 0xf5c09a8845004e 0x10c22aec3b107a2 0x212424b836119c6)) (q (w 0x19e61d885670b22 0x12ea36cced90861 0x19e442085c3039e 0x157441683210836) (w 0xf8c4098573106a 0x45c14c80271016 0x73e48d8135108a 0x79c40985d709c9))) (q (q (w 0x73c0708027004a 0x17ca012c135108a 0x45c05687651b4e 0x1332190c1cf03cf) (w 0x23ec304824d006e 0x12ee42081e707c7 0x94420832107c5 0x20b2012c1cf1236)) (q (w 0x9c01080250736 0x961d883d107ae 0x9c010845f0731 0xf441eb8135108a) (w 0x20b20e7c0250762 0x1b8454581cf0a6e 0x4d442280230042 0x12e41f34321804a)))) (q (q (q (w 0xc8601283211026 0xc8447d805706dd 0x35aa1b7c135108a 0x202c0c98ab9016a) (w 0x73c416802d0836 0x33c6814193804a 0x26c07984191516 0xf5c1ed8445087a)) (q (w 0x3ce08b81610762 0xdbc07981931069 0x23ec28d851309ae 0xec41e883db0642) (w 0x154440940f3804a 0x2bc0c38b508327 0x118c22a8a8b106a 0x4d4422811701e6))) (q (q (w 0x960e7882d004a 0x1d92079ca230ec9 0x14cc1be41cf92fe 0xdbe2db87648643) (w 0x1d921bec5470ec9 0x15243b243998a9a 0xf8e2a587648763 0x1d921f3c5330b81)) (q (w 0x18143b244198c02 0x13362df87648973 0x1d92272c5b90ec9 0x28ac3b241c98392) (w 0x14de3a387648a27 0x1d922a3cd750ec9 0x34843b24549953a 0x153676787648a97)))))) (q (q (q (q (q (w 0x1d922a8cab10ec9 0x3dc3b2455d9402 0x15ce2998c9a81ef 0x27f22dbcdc10ec9) (w 0x14cc04b45b98a66 0x161e2c38764812f 0x1d92240c4810ec9 0x14cc29244918922)) (q (w 0x21e29980868a4b 0x8a22dfc53315ad 0x14cc0e842298a66 0x14ce29986f683a3) (w 0x2112056c0ad0ec9 0x15c71e85c1826a 0x150a2e1c13511f6 0x299c57d4543826a))) (q (q (w 0xf7475f85670f5a 0x152c37943dd822e 0x9c2a18b3f07ba 0x843708897004a) (w 0x962e085c30046 0x243c1eecda70901 0x2a2c44b8117004a 0x8c01085c30dc2)) (q (w 0xf7408b40258b82 0x843708a8b112e 0x170459d890f0046 0x170c0128a55004e) (w 0x945db85c0804b 0x2a2c70d8b7e87bb 0x23ec30480570182 0x4d401281d507ba)))) (q (q (q (w 0x117c2d540258b82 0x1a403384551282 0x942318a8b00c2 0x25042c680258b82) (w 0x306030806900ce 0xce424b82f50015 0x26c012891b179a 0x84011841b01fa)) (q (w 0x18403480671282 0x6447208ab88673 0x9448d833907bb 0x18403480671282) (w 0x120613c81168673 0x120406083391515 0x40c2e281008673 0xd22080c0210046))) (q (q (w 0x6ec04d80f5080e 0x3f207ac11704f2 0x9e408080f507ba 0x840118339015a) (w 0x3045458897022e 0x18403480671282 0x5da07ac0251236 0x20bc00b8a6d0f5a)) (q (w 0x9448d8117104e 0x23ec02b8dee8203 0x3d607a85c1026a 0xce608b85270159) (w 0xce452a810105f5 0x3c47d8897004e 0x170407a82c5004a 0x19c4a080c11516))))) (w 0x30c06100d2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,2150098839976533167854894152990724),(5,2064508),(7,139653010686105),(10,4888538611627161988944775149690944),(15,196819494387719),(18,1843335),(22,5704785945),(23,1582208708279871308746537518120969),(28,812168457568843949980946464772),(29,9740205143287027277828),(32,7674750867053080813713),(34,92369178460297),(35,8120655892),(39,11068555393318043099165),(43,8523808833),(44,7527140880715965661325),(46,116556755902488),(47,14942214005766452543494),(48,116559507939401),(54,609124836751509062139663032454),(58,1585320401456734217),(63,126940162754778232313184264),(67,9372031467465299009639),(68,941353488532947089),(69,105015240040582),(72,72845197015620544632070284),(73,188021186142227),(74,139654822879390),(75,1603387027372933184),(76,124824616366432827151122451),(79,38085775436271543822770201),(86,1106022),(95,7969930299079092404295),(96,14228185113),(98,1204362756497374834079510194077332527252709382),(100,118487348354593972522524691),(101,12483739699),(108,1711436586065502285),(110,10604445847),(111,12215107735),(113,1531277205324800020),(116,10330613570575056158737),(119,55617081717386495095152791),(120,92369782481033),(121,16711614566),(122,116560581951623),(123,1121496923871846502),(124,195720318058547),(137,30238717452308),(139,1105974),(141,12987079847173117673545),(145,544982289055490077),(150,991252),(151,2523322),(152,8634067138275356352716),(153,46734143578132),(154,1106041),(158,1007724),(160,1697917539571220550),(162,23891746884),(163,62126769496109),(164,115464000900499602628034591),(166,15495688377875262816278),(167,797232802361991302),(171,10403119255),(174,106115691405438),(178,20670226437),(179,1788098382561558534),(180,7220778007378277638523527838613508),(184,1148483880039546905),(186,1441187617638162449),(187,1612345296346865705),(189,14227611673),(192,1139531116745236628),(193,1148554809278374072),(195,22884573209),(201,92368037027865),(203,572025880273846364),(209,572025878662586393),(212,1860088912900251715),(213,106115556941868),(214,15975321748086563586083),(223,980563363679048020811141709890),(224,10846928735012546469922),(225,10847144907794660253730),(226,252563344060155608334577418256),(228,96218610196582),(229,100616656707686),(230,66498041242679318873800748),(231,6789226074625289551974),(232,41377211319469384053566601882498023527),(233,100067236438119),(238,10920981438528873611281),(241,1139548158973935712),(243,106111932375065),(244,12953395335),(254,292758717542432788),(255,169328146325509),(264,69827377381421),(272,15385557445507485335650),(273,15385557445507485024265),(274,1531292598487195673),(275,2693490369681745453076),(276,40047395153614816484032994724730159207),(286,8120410137),(288,1333090231464894472),(295,1024108),(296,70730277996751719241498825),(297,1582186420220897410657437207363590),(298,1414200105942491171),(301,1085464828586475654),(303,1085464828318040198),(309,619042866131027395395489865862),(314,8855234388183685071007),(321,8120868889),(322,1396146123604959251),(323,30238717485081),(326,68725651234836),(337,28991914052),(338,10920936402533539455001),(340,855785096552431766),(344,29924234800717893378031620),(350,8264843942301568016404),(362,14499438098204019703812),(363,14130642861308592693321),(364,855787295844155546),(367,8892235968219786322073),(368,119697676230340995455664173),(369,136903762026592),(381,140203907399782),(383,27985420333),(385,544751954856225219438200324230),(386,869299743993495686),(387,229254349103124),(393,9076640358562769789097),(394,107606942240629460176576532),(398,9408663734191557648528),(399,869292046204256390),(400,1630311),(401,102266796187702),(405,14228119617),(407,450585),(421,67),(424,20670226461),(426,1613958),(427,199),(428,1728646),(430,195733739970633),(433,139100771688560),(438,11953868503918762827780),(439,140203907735654),(440,13691846853),(441,8120623129),(444,8523522113),(445,1638599),(446,135255903748198),(448,106398090135933532204769349),(450,4501469469830417891369),(451,66526762410054),(454,29058621460),(456,65289410679062857581273236),(458,58337607614447471155159174),(459,311994743918519630106273644550),(460,135253219131494),(462,66527366291494),(465,170430678097951),(466,9298019303495060914296),(467,14942340130748496445506),(468,1612349146650828841),(469,1679494),(472,135255903486054),(473,1794182),(474,1925254),(476,139101174456429),(478,130870389288761325701537798),(480,23891517517),(481,269896318663066720822047588356),(482,1603446399255838765),(483,1080978822956974221),(485,130567973429475023482552332),(487,51682751209497),(489,1531292598890307604),(490,14832795845),(492,13423386765),(496,959382731590189211),(497,130855172620390),(498,1121502420355907668),(499,1080995317913337959),(500,1080978823225868432),(501,1024113),(502,1004400035360940166),(503,1076457628526428294),(507,13577312598339336282157),(509,1139548157295591468),(511,12396644407632368042000),(512,4464548961736045699078),(513,1333127615128870950),(522,1008921229187940496),(523,7),(524,16712130662),(530,508953492036362260),(531,131957301928108),(534,231467868061716),(538,1607854893543776329),(543,4169401056556357263405),(547,1860056473481830455),(548,1144051209113960601),(551,563012083076882452),(563,108209781836967635380002857),(566,1144030863786180673),(567,3691225113),(568,10330613577174139248665),(570,131949516038189),(571,124834135071054884078067732),(573,572019281995604009),(574,11806425167262682259485),(575,3501389872573015413989355802946627718971703300),(578,66524815794201),(579,1139532766214004890),(582,1711436585126076507),(584,7010605022307299934310),(585,208915598630941),(586,1540300898059206678),(593,5679683812952524867488520520015880),(596,614076597166954547014389727384),(597,14020088508101597437981),(601,1535797298432016416),(604,17114783846),(605,1080938134113951769),(614,140203772993638),(616,77078355922232001445683334),(617,208915733127260),(618,1261061225668911129),(624,262472608284849956899566780422),(625,1720444884831969311),(626,132507191599206),(627,15237474508084322050083),(628,12913288357932669026334),(631,123160269373598),(632,139652943790238),(635,2916419),(640,1697924136305311794),(641,12987016787981905764384),(644,15237582624166085640214),(647,15495773989154304163888),(648,1612358493171146790),(649,16711876710),(651,9224425999028509573298),(658,131957435752551),(665,1144045712696664167),(666,7248601143),(667,58337423106461691351711846),(670,15237582624166085640230),(672,136903761928257),(674,16040419373),(675,136901479964774),(676,824251650810118246),(677,136903493492838),(678,1121513416546263142),(679,8389533755),(680,58337423065929294168506470),(682,20671054006),(683,140204444393673),(684,195720519704644),(685,227053849206809),(686,100617327812710),(687,126941380505638513257439277),(690,12214804500),(693,4686022494356817821766),(694,23576857594766550171230217),(697,76776124683512120845123687),(701,58337607614451869671432326),(703,34156139126037918580375564),(707,855785096552456294),(708,1860056471669719099),(713,69827377774637),(714,14966800539),(718,945901042652929926049672216625),(723,13577312601638340780073),(727,1603420572343828548),(728,58337607600940520563802246),(729,13503584176538450182190),(730,8892199941072772898950),(731,6752301057431114416230),(732,55011880640527521374502937),(734,140203773485158),(735,1080995317913362535),(736,2031751),(749,1825580282690812405835944039596036),(759,1544801748974714930),(765,186922681532435),(766,140201826934967),(779,67405731857687003958321292),(789,10920981423135710715909),(799,83571004678209),(806,105564458770472),(807,1144051207436165273),(816,9334921798841802350768),(817,106113677860892),(821,72844901921773406295163014),(829,140203706269886),(831,207996898847158477818741964804),(832,14352044320389790793794),(833,12483739769),(834,139102986444987),(835,1860053722890649650),(836,14794766178158820032578),(837,14610172612439680614406),(838,15089733908562725355524),(839,15089787958356128956422),(840,4612194975768184725545),(841,169882935984220),(842,3481897),(843,3514653),(844,75262753561000464883097734),(845,3547417),(846,12483272817),(849,3252489),(850,3318025),(851,3350793),(852,14315015690164528848900),(854,14351918195407746891782),(855,138005420974249),(856,129660319644891343849947155),(857,58337607614451869470163078),(858,3800344563597367943203),(859,228704928669721),(860,1333105625097642009),(861,1878068121400131634),(862,1896082519909613618),(863,3252501),(864,3350805),(865,12214657065),(866,563016481458888789),(867,102263105200225),(870,3449113),(872,3514649),(873,1711436584387780667),(874,23891640371),(875,1139548160450371757),(876,4538385481475545514052),(877,3383611),(878,3547421),(879,1932111866281762836),(881,235303877836892),(882,170428262178838),(883,9224241334949502181546),(884,1878069769794723860),(885,3481959),(886,3481969),(887,14462706750640181534754),(888,3252519),(894,3449129),(895,1391652420253458457),(896,3547433),(897,139101174472732),(901,76471679376103796976590982),(902,3547437),(903,869292046472691846),(905,9224218816401341014189),(906,122105640140007374858846224),(913,136902688120985),(918,3547447),(919,16711606441),(920,3416379),(922,66527701934153),(923,79),(929,2629753),(932,3252549),(934,46734747516933),(936,33249260510078235318992964),(938,3514697),(939,3514711),(940,2292174757820739162940198795452420),(941,972894081235075208),(943,10330613560679854186504),(944,14499618272979467206722),(945,15053020595190753755202),(947,8117526774614976528525),(953,3514709),(955,3383639),(957,2892119),(959,7121285486748617646214),(961,68726724976660),(962,16577388646),(963,108863933456486),(967,95668115996806),(972,3514721),(973,120960574455942),(974,34155733486834876093431840),(977,3449189),(981,3383655),(983,572017632728588361),(984,990909028023566470),(987,20804198438),(990,68727597793339),(996,20804198422),(997,990909029164671124),(999,628931877490787143324993323153),(1000,58337570675921678262050950),(1001,4605269958905727660757503216924642522507034628),(1002,1112493574183149722),(1003,1860053723494629426),(1004,1787965339372404740),(1008,2548021),(1012,382836207446597654),(1013,3691167764),(1015,27985420396),(1016,58337570702943275355152518),(1021,72845935074565467380719792),(1022,58337681405925716353351833),(1031,609123930057148854766536884358),(1038,14094708658021261910047),(1050,1736788),(1064,1333157856262234119),(1068,1130524467246309524),(1071,12215083159),(1082,169330495340549),(1091,1080994218401898668),(1093,1396148323769245737),(1099,1376296),(1108,1139531664621174828),(1111,5704810521),(1115,1139543211641249949),(1116,1531277205727518740),(1121,4237577169921632248848668246507116816924778502),(1127,1333095729023180808),(1139,227053111009305),(1141,6287740115727451741438544630120452),(1143,170431214968873),(1144,614076597093140545822916870296),(1148,1855533629716447300),(1149,1572928),(1151,186923151433747),(1152,1720444884831969371),(1154,210015244525659),(1159,1638472),(1160,170428262178841),(1161,544759510679549847462653173900),(1163,1139548158973976733),(1165,1835104),(1167,999920077515260000),(1171,2031736),(1174,1603343595455717421),(1207,208922041376893),(1213,17594132406280),(1216,1022612828176856451694967013449),(1218,3416373),(1219,991291),(1221,991340),(1222,69827377963116),(1223,3121273),(1224,68727665008748),(1225,208915598770235),(1226,3449141),(1228,2150158270771006118228631549427716),(1229,3416405),(1231,3547457),(1232,20669980692),(1233,3481957),(1234,169881795051588),(1236,14647012050793696116740),(1237,9924645567924050903044),(1239,1582191373794258791636246970105860),(1240,292760366809874440),(1241,66526963572765),(1243,8120705056),(1244,3383607),(1247,495455339551318057),(1248,828759099802067089),(1249,60453080175277036731432984),(1250,66524413354022),(1252,1148554808472903833),(1253,1121531561441157273),(1254,3416445),(1257,20670013460),(1258,3121461),(1259,563009333223710740),(1260,17114800312),(1261,136905708019881),(1262,1085473624947933318),(1263,9335178522163913654445),(1264,2531449),(1265,20670226451),(1267,11068532857727250309137),(1268,136905708019865),(1271,7010591510958326489190),(1272,4612235511464171552818),(1274,247711724877283336),(1275,3547445),(1276,10330613552982870097937),(1279,69825498374169),(1281,12544231877068844466196),(1284,1585336894333091872),(1285,2941049),(1287,3383679),(1290,139102986404027),(1292,35737349390356),(1293,1535780805556273184),(1295,819724957679837209),(1296,37782916796572980434305056),(1300,32439284416537),(1302,2150158270771006118235229424582662),(1304,2548009),(1305,1337599329254555670),(1306,3137889),(1308,2576128492272046993798200480104454),(1309,1523770),(1310,136903694753945),(1311,136903493427353),(1312,9187347835804684288040),(1316,2629941),(1318,88521223381088),(1320,53880633573396),(1322,1966192),(1323,106114751733872),(1325,572010482681397255),(1326,1139543211641413805),(1327,990912329042010260),(1329,170428262178854),(1330,66528037314605),(1331,3416421),(1332,3023205),(1333,1409068),(1334,126034095746024245295595526),(1335,4612235516958776598540),(1336,66526628192285),(1337,53332018651161),(1339,869295345141883030),(1340,139104060186811),(1342,2924885),(1343,1612345296145539113),(1344,972888031773270150),(1346,1720444884832100455),(1347,14647097638431291236358),(1348,23958274068),(1349,1245208),(1350,196819494182950),(1351,9224480051020600803506),(1352,1400689310684733513),(1355,66523675041830),(1356,66528037625901),(1357,140204713017564),(1359,12550823990),(1360,95668787273831),(1362,23891640387),(1363,17114800344),(1365,8120623124),(1366,22884532244),(1367,8892159402078050238600),(1370,9076667381809868628118),(1372,1277980),(1373,8121016388),(1374,1148520721666203798),(1376,65289853292827638014066824),(1377,136902687924377),(1378,110512261243000),(1380,139102986395805),(1382,210015244730465),(1384,1490998),(1385,869299743725060230),(1386,123314344747336099095494722),(1388,13577375657532561612880),(1390,208915598639155),(1391,68725986992157),(1392,1076461477756739720),(1393,2924594),(1395,210015244501043),(1396,1414200105942532138),(1398,1477220814650114065),(1399,188022797279254),(1400,62126769496105),(1401,12483239956),(1403,13577312604388260708369),(1404,6287802016356599320188744995307524),(1405,23891640423),(1406,2523195),(1407,139103053717600),(1409,76471679362600695548346502),(1410,905324691983769753),(1411,1085478024068276377),(1413,990912329042010308),(1414,114859316620732015485100038),(1415,1139531116543770772),(1416,69827176636510),(1418,68727665008753),(1420,869299193029795985),(1421,1720444884228038715),(1422,9224241334949502181530),(1423,20670226457),(1425,991282),(1426,1333122118241820680),(1430,170427993702407),(1431,25569009712),(1432,8120582164),(1433,210015244525627),(1438,4464440851152175808532),(1439,2080894),(1440,23891632173),(1441,16980598910),(1444,10330505466592283009044),(1445,136905708282057),(1446,29319144575492042384416788),(1447,486439342995742740),(1448,186922681573396),(1449,1441214007527940128),(1450,1603468390025429012),(1451,195720653889581),(1452,136905708085401),(1453,12544222866020493402132),(1454,1531277205324767261),(1455,23891681387),(1456,508967237944999981),(1458,1121531560635859097),(1459,1603340847884705865),(1460,486445388296224809),(1461,1771072096254703075336),(1462,14610298737421724516418),(1463,66526628192276),(1464,139102248345788),(1465,16711688375),(1466,8121057383),(1467,544988885588246557),(1470,10000212018),(1472,136905708183705),(1473,1121531561441239193),(1474,118789505977485336154120198),(1475,1612358493171146825),(1476,17593863929864),(1477,14462598659850004201478),(1478,170427993702425),(1479,4612235519711582486576),(1481,37783433354950489835978772),(1482,4612235516962065260569),(1483,119686534126683053747281926),(1486,2523191),(1490,12101501001654193168401),(1491,3984938116670110089284),(1494,68726725247027),(1495,1261054627055607816),(1497,1112510068736827588),(1498,170427993604118),(1499,136903694753961),(1501,9187586551327168585897),(1502,225197575232454664),(1506,1711437685778554909),(1507,1711436584387567645),(1508,6490608786370943529358109058465798),(1511,9334921800491069710505),(1512,16711614647),(1513,1139548160853246157),(1516,3088753),(1519,210015244755038),(1520,188022998655046),(1521,441392900354899976),(1522,8389599324),(1523,563016480384589849),(1524,27917819952),(1525,68727665008732),(1527,16711688246),(1528,13577312604388260913200),(1529,2941237),(1530,188022193176598),(1531,905324691513983129),(1532,68727597793372),(1535,208915598639149),(1537,153933305774087),(1538,62870636635070971071570060),(1541,991287),(1544,75262753561000464883122310),(1545,8389492828),(1549,210022760964218),(1551,9924807708507631837218),(1554,186923151433748),(1555,3547191),(1556,225206372399366164),(1557,14610330273065281896514),(1558,7121289985950198530201),(1560,66526158184473),(1561,118790096367874039236640834),(1564,227057338966066),(1567,238049972150297),(1568,1531276106215890964),(1574,186922681524244),(1576,1531270608053706772),(1577,12987016787982040080461),(1580,3448953),(1581,544988887534764064),(1584,66528037314601),(1585,175928370536473),(1588,1333105624627855385),(1589,1540287703718469705),(1591,175928370536477),(1592,196819964190787),(1595,10330361344806667583505),(1599,1333091880732401669),(1601,1333095729492992035),(1602,23891640355),(1604,186923151433795),(1608,229253878808581),(1610,1396148323769114649),(1612,169330495381533),(1616,68727597703253),(1621,4685981958108927680553),(1624,1396172513025007641),(1625,123616244075262640916799494),(1628,4612235508165166833709),(1629,195721459195949),(1630,169882935853115),(1631,68725986992201),(1632,68727664902194),(1634,1720444884832075873),(1635,68727664943207),(1636,68727664820269),(1637,56628540153864),(1638,886442146373812688432195690566),(1639,2892057),(1640,208915733127281),(1642,508963386433052713),(1643,193138595101796555179694358532),(1644,32039596730626463573786628),(1645,169328146358297),(1646,8117540287063797629128),(1652,136903694753975),(1656,4169459600602197000224),(1658,175928370536479),(1660,972894631594885268),(1662,33249260510085931900264473),(1664,1148557009912217778),(1668,463921344858964041),(1670,230901804277801),(1671,10920981438529142071321),(1673,10847144907794861588519),(1674,7121289990348245041297),(1676,463917495762739225),(1677,1585336894333091920),(1681,139102919499964),(1682,1657386792661680173),(1683,13577312605487772540976),(1686,5172633493308537641615927313563680),(1687,136905707823257),(1688,188573157072969),(1691,10330613570576129957913),(1694,1878068121400156210),(1695,230905025667113),(1696,519972560441794387891579454375607220174854),(1697,14647043595235762790406),(1700,116558433329173),(1701,34155733495848673559027785),(1702,65288783480757152201777297),(1705,12987016787982039982112),(1707,7969822186295729070103),(1708,1121531561642483865),(1709,136903694672025),(1711,169882130325545),(1712,563017031214563376),(1715,2576145827663652890332513010057222),(1716,1121531561441304760),(1717,46734747705364),(1719,5704851481),(1721,1711436585126092892),(1723,195721459277927),(1724,23893278828),(1725,563012079049842696),(1730,195721325019204),(1731,4685981958110672658452),(1732,6789090952341407989793),(1733,1441205211434917905),(1734,1616842849465811012),(1735,29058670640),(1738,208915598680155),(1739,23892697191),(1740,6912663593),(1741,1261038134381191176),(1743,4686022487209388245024),(1747,463910897484898329),(1748,14462814860124271362078),(1751,1085498367919104169),(1752,3375225),(1753,1657386792527208457),(1754,75264709028462819206832230),(1755,23893278788),(1757,1612345298024538159),(1761,66526963736605),(1762,208927879831644),(1763,13135613063733839429652),(1764,25502392427),(1765,20669734931),(1766,114860497212369227316109332),(1767,75566940577960761782386870),(1768,16845856892),(1771,905329640322965649),(1773,7951650389209365051927854758100998),(1776,1085497266058690705),(1778,990910679573217414),(1780,15906537669),(1781,139104999669853),(1783,16711614590),(1784,208919692550252),(1786,905332389906620425),(1787,76473634758007105168793752),(1790,12987512183940916576288),(1792,508963386097508372),(1793,4612235516961259495449),(1795,262470492037462823641966329862),(1796,119697676230361337695944770),(1797,229256563884124),(1798,572019281996030025),(1799,136904298897534),(1800,12483289211),(1801,572019281995890733),(1802,9076667381809868628134),(1803,1531270608053674004),(1805,16712130686),(1806,195719647010821),(1807,12101573075742717714500),(1809,27649654852),(1811,7969822186293514903625),(1812,463917495762599956),(1815,139104126631980),(1816,1121506819946389657),(1817,169337273163801),(1819,209465488916577),(1820,69827377766485),(1822,16711876734),(1824,53332018610205),(1827,208915598680141),(1828,1139548159376588957),(1829,9187564022333042925728),(1832,10330613552982870114321),(1833,132507124736176),(1834,572019282331623472),(1835,21103786607843360405955800021114101766),(1836,1531274456545771545),(1837,2301972),(1838,436889298781052953),(1839,119857371897885),(1840,229256563752980),(1841,139104999809212),(1844,136903761911961),(1846,195721459277892),(1849,210015244755041),(1850,69827377963105),(1851,139102516633757),(1852,1135043461646319725),(1854,1116976278525354005),(1859,900819986736922649),(1861,1603350194404630533),(1862,227052842434582),(1866,9335047913369357680668),(1867,62129319591981),(1868,62129319632941),(1869,508967237945139245),(1870,7248601138),(1871,2924603),(1872,7248601147),(1873,8117414157133011845148),(1876,66524413141017),(1877,1333092430890999816),(1878,572025880273756189),(1883,117108257234972),(1884,76473634758005455833989178),(1886,7010591510957521068184),(1889,1540287703718445129),(1890,5704704025),(1893,229255758536749),(1894,34156213174254880596557897),(1896,1531270608053674009),(1898,139103053717532),(1901,136901412847718),(1902,1121505171081592934),(1903,16845856894),(1906,1135023662652006425),(1910,4612068869479046815764),(1911,140200551833658),(1913,121510330073116),(1915,5172559199072495879951453772742790),(1919,111225344864155832655814697),(1920,905319193217540233),(1922,1139548160517644384),(1923,139104060137645),(1924,1121531560635736217),(1926,869290396399902854),(1930,83418980732527781374738439),(1931,139104396091436),(1932,23891746924),(1933,22951927815),(1934,69827109331003),(1935,227057674756163),(1942,186923486978077),(1945,22952001543),(1950,136903761535060),(1951,67076786634811),(1954,66526762410006),(1955,572023680042541129),(1960,139100771557460),(1961,1540300898059304982),(1970,900789752046608481),(1971,572023680042516553),(1974,195719982653513),(1977,195719647109125),(1979,6287740115727451741438544965664772),(1980,572013784035139657)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2296210 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x386c0308b59121d 0x3d416288fb00ae 0x170409a80c11516 0x19e4ff8a8a80c3) (w 0x2b02034ce0d0159 0x5fc55c8a8b08ba 0x84011816102f2 0x8e012891b0b82)) (q (w 0x1e7424d84e11aa5 0x9448d8827002e 0x8c19887410f32 0x2b40dd85a703ba) (w 0x1bb477f85d50aa6 0xcc439e873f0dfa 0x18408b824d0046 0x9448d83f9112e))) (q (q (w 0x2b62cf83e2802f 0x33c2060c057167d 0x386c5a18d2d0b3e 0x15c1268023167e) (w 0x18444b85c1026a 0x8e012891b07f2 0x2cfc4e481e71515 0x8c47d80610b82)) (q (w 0x10645c1806681eb 0x8c47d80f51c1a 0x1842e080251236 0x1a448d4023822e) (w 0x12ec5454067804a 0x23ec0338b3f1392 0x171c011800b002e 0x1842e080251236)))) (q (q (q (w 0x8e22e8e3c802f 0x23ec0c98a3f1515 0x1842e0813500ae 0x5dc61387b4804b) (w 0x9459f806785f6 0x45c013801714aa 0x155c59f4017912e 0x5c48780610b82)) (q (w 0x14741108724804b 0x8454580cf0542 0x5c4878459004e 0x225c0dd80610b82) (w 0x170451f811704f2 0x9402b88fb00c2 0x5c487854b026a 0x193200bc5c100c2))) (q (q (w 0x5c0f4801703aa 0x179c2f68b92802f 0x1dcc3f98dcc8043 0x8414a871f132a) (w 0x2682010c4a5016a 0xa5a012cab9014e 0x12f43cd80278136 0xb441a84851572)) (q (w 0x5c30887e713ee 0x106208804080c3 0x26c0538ef30f35 0x39dc55c4069802e) (w 0x121447d802d106a 0x20d40348af311f6 0x3d632388fb005a 0x196417a8ea91571))))) (q (q (q (q (w 0x40651d863501ea 0x246c01b817f1711 0x4c422c8455121e 0xb40b8883500d2) (w 0x34041458b7311f6 0xecc1da8101124e 0x5c32383590756 0x115c57f81308203)) (q (w 0x18448d411789e6 0x1863f3899f18c6 0x2b4207ac32501e9 0x18430841359816) (w 0x5de2fe8a3a80c3 0x17f407280cf15a1 0xa347308a3b0d96 0x122425e891b02fe))) (q (q (w 0x1104098809b017a 0xeac1aa83b3076a 0xb441a80e106b2 0x39600b8057167e) (w 0x1adc4c289cd1b89 0x20d407284551236 0x5da0c9c927005a 0x44c5de8ad104f6)) (q (w 0x64c244879b0136 0x246c487817f006e 0x5c4072845508b2 0xd644938057167e) (w 0x18400b802d106a 0x39dc0c182bc80c3 0xed414c8dcf0592 0x38419283ab0766)))) (q (q (q (w 0x5c40ea86351c36 0x1a43058057167e 0x18401688350016 0x89c48740e5802e) (w 0x5fc05e844108b2 0x28ec0808aff0992 0x1a40728ad10bfa 0x182c02b8b3f02e2)) (q (w 0x2c070835906aa 0x5c016883500c2 0x1a407a892680d3 0x172030c0610016) (w 0xeac1d983b5022e 0x184545865f001e 0x1102007c017064a 0x127c5fc406988b2))) (q (q (w 0x3d600b878e81cb 0xfb2080c0170609 0x5c4ee4113802e 0x5c600b83ee822f) (w 0x203a0bbc01704b5 0x5c045417f802e 0x60e00b8ad28117 0x1f420c9c0170fe1)) (q (w 0x5c1ac41dd802e 0x7a600b83b483cf 0x1ec2110c01706a9 0x5c3874227802e) (w 0xa2e00b8b0284b7 0x14da12fc01704bd 0x5c60842a1802e 0xb2600b8de4857b)))))) (q (q (q (q (q (w 0x53a036c01700d9 0x5c18f414f802e 0xc7e00b877e860b 0x3c3219cc0170aa1) (w 0x5c77b4355802e 0xeae00b84d086b3 0x2a021d9c0170f35 0x5c13543b5802e)) (q (w 0xf7600b857a84d7 0x8a2181c0170605 0x5c1ca4229802e 0xfb600b866a872b) (w 0x1a621f7c0170b69 0x5c3594407802e 0x74600b81d08823 0x16c2220c0170e15))) (q (q (w 0x5c00a4455802e 0xdd429c83e2802b 0xace3c282b2802f 0x96a22ec26d1809) (w 0x120620883dd0312 0x12ee0dd80cf0fd1 0x134631785ad0ad5 0x149e2fd80b70561)) (q (w 0x3ca29bcecb0f59 0x119428945398586 0xaec0e58bf68a87 0x154e06d82a88aa3) (w 0x60a1ccc1af0731 0x15ae1a1834904e6 0x60c1a3457b856e 0x161c01e81828b1b)))) (q (q (q (w 0xba41ca43398672 0xd041848354872b 0x71c07745878af6 0x3be160835514ee) (w 0x196a176c2ed03c5 0x27040c145a795fe 0x11fe12a847e8b57 0x9422d6caff1429)) (q (w 0x9740a745b195fe 0x19841808b1d0686 0x53e15a863b05d2 0x161e2c38189022d) (w 0xa520afc15f0685 0x45418145b58d26 0x7760ee825b040e 0x2762103ce1b13b5))) (q (q (w 0x2d47764303858e 0x170e28e82fa8b83 0xdea2e2c583049d 0x15263c385490086) (w 0x38522ebc19b0541 0x88422145f38f0a 0x6bc0f7822e8bf7 0x26e4140829d05a2)) (q (w 0x2eb42da422f8db6 0x17f620d8d6a8b6b 0x1c5c300c9b911dd 0x182615f81048c0b) (w 0x29fa05ec11f0179 0x95a1c1cb250706 0x95e03d8711172e 0x2c32240c2e50901))))) (q (q (q (q (w 0x1f744e687e713ee 0x198603088fa8c9b 0x179c566466b9516 0x1f6c50780a71662) (w 0x30447d46798c22 0xb260f382c88d33 0x2bf447a46b38912 0xc7e18f8a3a8d6f)) (q (w 0x1b865ce8bf30751 0x246a22fc45f1235 0x383c48d46f39696 0x18dc31c85b08def) (w 0x159c78c45b18bee 0x183c3ee8a670caa 0x114e229891a8e17 0x246a0ccc1991235))) (q (q (w 0x115c48d446388c6 0x1416282891a88af 0x246a261c4c31235 0x101448d44bd897a) (w 0x12fe25f891a880b 0x246a260c4c11235 0x13ac48d44098812 0x13b6276891a89d7)) (q (w 0x246a283c5071235 0x103c48d440d881a 0x1436286891a881f 0x246a209c4131235) (w 0x118448d440b8816 0x142e285891a88c3 0x246a0cfc19f1235 0x12c448d44af895e)))) (q (q (q (w 0x6360c6891a8963 0x246a0c5c18b1235 0x67448d41a18342 0x146e28d891a833b) (w 0x246a28ac5151235 0x13cc27745198a32 0x1056279841489df 0x133a234c4f308d1)) (q (w 0x13cc0d244cf89e6 0x13ce57f8e94834b 0x11522d8c4530b61 0x66c22e4455856a) (w 0x161e15b858688bb 0x29b2387c5791315 0x1cdc20047118e6e 0x52631781488803))) (q (q (w 0x1b8a00ac3250029 0x67c28d46e38aea 0x13942ef471988c2 0x78a272c0f5022e) (w 0x10342f0471b8b62 0x1c9e11084448e43 0x12c4283815f09e1 0x2540aa815e8e57)) (q (w 0x187a04ac72b0cb2 0x117c30f415f88c6 0xed623083b48e57 0x270a39cc18d01e9) (w 0x96a3a2c26d1bae 0x1d1e1a183490616 0xa5a2bdc5870af5 0x23ea2c3c2430dfe))))))) (q (q (q (q (q (q (w 0x1ac13a46ff801e 0x1d2e05a88d484eb 0x146a3a7c05711f5 0x6840c1475d8676) (w 0x1026204851a8ecb 0x1db603181951225 0x2be23b7ce7d12ad 0x1cdc34547798e6e)) (q (w 0x1df639b8b6c8d17 0x17a356c7370d59 0x1cdc5c5405f8e6e 0x1a3e39b868e8eff) (w 0x1d823b1c7370ec5 0x1cdc34447618e6e 0x1a0639b86808d13 0x30ca1d3c737074d))) (q (q (w 0x1cdc3e9478b8e6e 0x1e3e39b8a2c8f1b 0x23aa062c7370189 0x1cdc66b47938e6e) (w 0x1e7639b8cd88f37 0x35023d0c737135d 0x1cdc6ed47a58e6e 0x1ee639b8ad48f63)) (q (w 0x38223dfc7371c0d 0x1cdc12947c18e6e 0x1f4639b8cb284a7 0xac23e9c7371eed) (w 0x1cdc2b642b18e6e 0x1f7e39b88c28adb 0xba3f4c7371791 0x1cdc1de402f8e6e)))) (q (q (q (w 0x1fc639b8998877b 0x30aa0b4c73702d1 0x1cdc17048038e6e 0x71639b81c485c3) (w 0x11fa293c7370a4d 0x1cdc12b447f8e6e 0x193639b864c84af 0x18720dfc737037d)) (q (w 0x161a30ece1b08c6 0x6342724587814e 0x1962272c40d0342 0x117c1bd44f389e6) (w 0x1f3c1728e4a8e6f 0x177c7298415011a 0x402046c2630586 0xb9420883410342))) (q (q (w 0x97e12f85de8f9f 0xa72402c98f178d 0x6ec14082a51462 0xbc61788406854b) (w 0x101e13c8a3303b5 0x11239bc7371db9 0x116206839f010e 0x2fe2043c40d073d)) (q (w 0x68407a480b8aea 0x12c432c480f831a 0xeb41db85988963 0x166c1db84ce875b) (w 0x42c08787f0876f 0x60c0d084548217 0x204e18283468b33 0x502279c63b09e5))))) (q (q (q (q (w 0xa5a0a0c61306ee 0x72455748158026 0xe8620683a08393 0x86c2ac85c9072d) (w 0x2d9c57683890296 0x31ac5fa8a8d0a76 0x1ddc3d58a670eaa 0xd843ed87dd0fca)) (q (w 0x2d920a5c3770a3a 0x1b7c5ca4397858a 0x125c05785750dc6 0x17263498b9c8ab3) (w 0x1fc2349c75f0f41 0x280c7b946df86ce 0x1742059c0b306d6 0x2ac4d0475f8b66))) (q (q (w 0xad40e585f2902f 0x36dc6a181be9037 0x261453389cd051e 0xd020dfc24f0ade) (w 0x207e15a826f0b32 0x16640c683050681 0x77a2ccc2b508aa 0xd1a125c0350496)) (q (w 0x6bc0564821833e 0x1f603e84f8815b 0xa7422581af002d 0x19a457385e50b3e) (w 0x26e43bb8a0f159a 0x13f200bcdb109be 0x1f427e429d895a 0x7ee0fd8a6a80fb)))) (q (q (q (w 0xd521bec35706f9 0x354226425d84ba 0x77447944ad8846 0xe420eec8851182) (w 0x103428d439188c2 0x115c39345e588a6 0x91411a868a9047 0x20962b08656846b)) (q (w 0x2d0a11ac2350651 0x176016842900ba 0x59e4e6816705c1 0xb863f387dd13ee) (w 0x6760ce818b01e9 0x126c30781bf0fb9 0xf42c6482797d6 0x79615d81e501de))) (q (q (w 0xce2212c0b50849 0x3bc1a343398576 0x20a601e81830576 0x17d441481e100d9) (w 0x29547008a6a80db 0x3f404d826304de 0xaec182818901b6 0x7b403682770672)) (q (w 0x13ba036c2bb00da 0x144449e482988f2 0x118c493482d926e 0xc741868b18905f) (w 0x3843a2406d80da 0x1b44b98e0d0576 0x974077431d8672 0x2cfc26f853c81df)))))) (q (q (q (q (q (w 0x249c29ec60d0fb6 0xcd406d82a9035e 0x1b419c82bb060a 0xc723a2c0ef08aa) (w 0xd1c0d781830a7a 0xce415d874503ca 0xc7639780ef00da 0x3d229ec5ab068d)) (q (w 0x36e06d82a71632 0x79418283350aa5 0x79607784550576 0x3bc15d8a570a79) (w 0x7940e380da854f 0xa9e18e82a681b7 0xc7602184610205 0xaec01e81e10b19))) (q (q (w 0x20b20f0c1e501de 0x20d471489391416 0x26c0d7834704de 0x14f419a81ec8a7b) (w 0xa9c18e846308ae 0x79422a806d0672 0xaec0f080fd0206 0x2cca036c0ef01b6)) (q (w 0x16145d340db8ffe 0x9ec70040ef86be 0x40e185855281fb 0x181c0f0c4631ab1) (w 0xfdc5348b5683cb 0xc2e6c484fc854f 0xcd608781090f1d 0x21e0218461010d)))) (q (q (q (w 0x314462087611b51 0xf5e1eb865a8673 0x1d8c34681f30359 0xa542c285710126) (w 0x147413d8afb1c3a 0x299c3da89f706ee 0x2a343d987570f5a 0x6b605a8aac8127)) (q (w 0x1c743b989a31b8d 0x158429941f38e3e 0x1f5222ac5df0bc2 0x6841a344fd9d7a) (w 0x14f439c83468a7b 0x11fe140847e8a7b 0x144a024c04b0092 0x10644f4455388be))) (q (q (w 0x12d625a8b0a8b1b 0x36322d5c4631479 0x167c3a8853b09ea 0x34c463584d70ce6) (w 0x29e41ed83b68d1b 0xf3428d43b78d0a 0x2d7c24687be87b7 0x27346e58c850a62)) (q (w 0x1ce62ba898514ce 0x321433f85eb03fd 0x299c39c852b0a62 0x20541e141ff9b96) (w 0x36dc6bc827d04fe 0x86c0e043c3851e 0x7fa0e0c53b0a7e 0x63408b41ff8aea))))) (q (q (q (q (w 0x1df229fc3430682 0x10f2312c6250c4e 0x19742fb8637110e 0x1bc4345473983c6) (w 0x1d1631488268de3 0x16c62fb85b10ecd 0x1f744c88a671b09 0x17923a8c60d0aea)) (q (w 0x56c27744e589ca 0x18dc32c44838906 0x97612e84408ecf 0x247a220c8b90fe1) (w 0x19745b883df0c2e 0x261c49346178992 0x185c51d813105c6 0x78c27986370c72))) (q (q (w 0x23ec264811f0332 0xece26483b289e7 0x249c0238f511475 0x8540e240478136) (w 0x76c0ef8c8502d6 0x2bec01b8b4913f2 0x239c36886951346 0x1c5c38f871d112e)) (q (w 0x26c545828f13b6 0x17c42b3827b0176 0x1a1451d865d122e 0x23ec27984c9008e) (w 0xbd447d40478766 0x1e92023c835008e 0x152c48740bb87ea 0x28ec2b38ea08767)))) (q (q (q (w 0xbd434283b30cba 0x20d402388fb0992 0x17dc2fd43b3924e 0x13ce1248af68993) (w 0x70401c86a50de9 0x107c20e87f08073 0x1f4419641c18862 0x15c457d432d8ec6)) (q (w 0x299c3f3899f065a 0xd7c1a6801f0fba 0x86c3bb8be11576 0x2a3428e83770a76) (w 0xcb630687db0f56 0x13843c487d10539 0x2bec2b886890ec6 0x1f74533832d048a))) (q (q (w 0xd3400f87e50f32 0x2f8455d835f06c2 0xddc29d821b0eee 0x1f6c3d58a8d0a3a) (w 0x2f8410d87df0c1a 0x1ddc1bb8a8d0a76 0x1f744e687e7133e 0x18343ed87ab003e)) (q (w 0x2aec1af834d0a3a 0x5b60b689b6848b 0x1f9c4cf8c6f0489 0x16143b042458c1a) (w 0x3343c7429d8ae2 0xddc76184510842 0x1a1c2398ec2819b 0xa5a196c7770842)))))))) (q (q (q (q (q (q (q (w 0xeac59f435f814e 0x3b5432c43ab856a 0x1146171861a883b 0x195c239c2f314d5) (w 0x29aa270c5670af2 0x28ea179c2f31d2e 0x29aa2fdc56714f2 0x185e2b385791e0e)) (q (w 0xd14344c2e514d5 0x2f4a352c2310486 0xddc34646f5898a 0x1a3620d83610a3a) (w 0x2fc23c4c26914d5 0xb0c30d47b38aea 0x1eac6668c6a8f6b 0x192a3e8c3770eee))) (q (q (w 0xa2c535464b892e 0x2d043df852c8517 0x113446785e90842 0x1ddc5338695095a) (w 0x113636486cb0d9e 0x2ba2367c2e90e35 0x395c33442818502 0x1f6c50786b90b96)) (q (w 0x15a430a87e70e02 0x67428c46698aee 0x18345ec8bf0833b 0x148e291855e8a33) (w 0x2ae22afc57d0b9d 0x205600587df8986 0x232416c2e30c3d 0x8443d78a6b0b3e)))) (q (q (q (w 0x1940e9408d8cbe 0x394c044c4150112 0x1ebe2cf82118bbe 0x2222418ca1b1e59) (w 0x1cb423886e5063e 0x137c57787810d36 0x11640678959040e 0x237c561861f10d2)) (q (w 0x187a18fc2c317a2 0xc7c16180e108d2 0x16409b44718852 0x13c4031815b0272) (w 0x146c2228a5f079a 0xb8c0cc84bd0a2a 0x274728869280b3 0x27d422684070156))) (q (q (w 0x211c15c88df019e 0x3ca031c0371252 0x88c392409d9b4e 0x6ec28e8cb1080e) (w 0x229c067854b0642 0x237a055c93b08b2 0x1164055813799d2 0x2dcc48540ab9276)) (q (w 0x2720adc60b00ae 0x15c48584df00c6 0x242c05588df0c16 0x56c453860b00ae) (w 0x13540538e5a80c7 0x2ae65e8afc813b 0x1c620adc57d1981 0x10641cc4223881a))))) (q (q (q (q (w 0xe661ab89270376 0xd121e6c7370a25 0x2092134c26905ca 0x10340ce42e58c6e) (w 0x175410b85cc833b 0x188c4c88056842f 0x27dc12283c2880f 0x183c3ee8a670fce)) (q (w 0x113674f892c848b 0x692278c1830681 0x77a2bec06500d6 0x1a8401d877f1d56) (w 0x1c6605b8c908d27 0x24a396c2431a49 0x24e210879d036a 0x3ba210c5ef0895))) (q (q (w 0x6bc1f140ef87e6 0x1f6c3d583a887e7 0x17c38a43a98c1e 0x17be1aa83468897) (w 0x2c4238ac231152d 0x13fa26dc4db0c5a 0x1ee1fe85d300f6 0x1f6a106c20d14d5)) (q (w 0x1b0405c44ff8c02 0x180610d87b68ba7 0x20c212ec25d0729 0x2b421cac49909be) (w 0x14dc288462d80da 0x2d741cb89368a23 0x16ac4b545378c06 0x25b42c180208d83)))) (q (q (q (w 0x28ec2408a6b076e 0x14dc3ba89f713a6 0xb1405a8429023e 0xede48386c112d6) (w 0x1b020d6c2790359 0x3cb229bc1ad1e5a 0x14dc46d41ad835a 0x39221dbc907076e)) (q (w 0xe343ba45378c72 0x2dba1c6c4a50872 0x8b41f344398152 0x1b0674687168c73) (w 0xbe2120c0310481 0xbac53542f98402 0x99e1338a6a85d7 0xbf2132c26514d5))) (q (q (w 0x84c53542fd8402 0x83e1078a6a8427 0x29aa2cbc59714d5 0x98c535405580aa) (w 0xbde17b8a6a84c7 0x29aa2cdc2010b35 0x82c535458f8b1e 0x96612c8a6a8417)) (q (w 0x29aa104c20914d5 0x1c4c535405380a6 0x5de0bb8a6a8e27 0x29aa0c9c19314d5) (w 0x96c535473794ba 0x1e063fe8a6a84b7 0x29aa15ec2bd14d5 0xd6453547fd979e)))))) (q (q (q (q (q (w 0x9ae1358a6a86b3 0x29aa412c8b714d5 0x1044535436386c6 0x12a62548a6a8823) (w 0x29aa418cdaf14d5 0x5453541d183a2 0x1b5e36b8a6a802b 0x29aa3a3c74714d5)) (q (w 0xbb453544818902 0x9d6100827485db 0x29aa178c2f114d5 0x277c53547cf8f9e) (w 0xb7e16f8a6a906f 0x1ce2213c201084d 0x9a453542018402 0x30630580c084d3))) (q (q (w 0x1bdc236473991f6 0x18dc36b446d80ae 0x20e60f38cf88daf 0x14741b087d111f1) (w 0xa6c42947d18836 0x26043438bf5151a 0x10c43b587770f56 0xddc20d83610a3a)) (q (w 0x10c60308a8a8537 0x16e643d85b91099 0x140e2818ccf1691 0x15dc0b485210381) (w 0x2d7c2988b550a5a 0x5ee0bd8a8a8383 0x12ce0b984b31849 0x28e20f80a30865)))) (q (q (q (w 0xd1a1eac43b07a9 0x37a4020441f88aa 0xae44ec40419bc2 0x10ce47d8ad1167e) (w 0x10ee42d84bb1131 0x10ca22ac2c50bdd 0xe32219c3250cbe 0x276c44b438d816a)) (q (w 0x7aa343c5ff0bdf 0x19c34341d383a6 0x19e219837f06f6 0x118c1c484f51a11) (w 0xddc713841b18d6 0x1d543cf877706c2 0x243a0f5cf6d0f4e 0x29cc545406780ce))) (q (q (w 0x1c8c32f8e3d08be 0x10cc0338557106a 0xe262318e3c80cf 0x19c47d84310cbe) (w 0x13d6033866a8867 0x2a9c033854111f5 0x21a4016895880cf 0x6ec3608b9c8a83)) (q (w 0x144a0ddc8d1019e 0x223a2abc2fb1cd2 0x20d20dac1bd036a 0x197e27a85ff1702) (w 0x27c2181c30309e9 0x1a1e13d8629092e 0x13d415f81eb01e5 0xdec2e186871276))))) (q (q (q (q (w 0x19c219865f0836 0x366418188a68d83 0x170c34386c111be 0x197c20d806706f6) (w 0x19c1bd82fb0866 0x1a1e346893a8b87 0x2b7c2b3826b10f5 0x366412788d10b8a)) (q (w 0x1a1c24b87d11132 0x170c51d86410bfe 0xdec17d865f0866 0x13d217dc30300ce) (w 0x19c48743038aae 0x197c21985ff0d1a 0x19e17d86350606 0x3de41f242fb967e))) (q (q (w 0x23ec391860311a2 0x171c30582fb00ae 0x15c47d82c50c32 0x1a6217dc60b05f6) (w 0x1632181c60b00ce 0x275457e42fb85f6 0xbec39c43e58da6 0x193c47042fb80ce)) (q (w 0x19c30588fb00ae 0xbee17d8463147a 0xc0a060c0670181 0xb140f544338b56) (w 0xe16317838489eb 0x28ec1f78e4110f5 0x13d449e841b070a 0xbec0338279112e)))) (q (q (q (w 0x20d416280f30866 0xe161818a3f0606 0xa7a1c6c3610719 0xe643db429f81ae) (w 0xe665ce87171372 0xd9c2508d730a5d 0x1c8c34c44338b02 0xe16033860b070a)) (q (w 0xa6411682110b19 0x9bc39182c705f6 0x8b61c28bb708c6 0x3ec0e48ae10421) (w 0xbec14c822d068e 0x118c1378723058e 0x394a07dc385176e 0xf420a83af0a66))) (q (q (w 0xd5413781d3083e 0x3ec29c846308aa 0x23ec3918bb704de 0xe141638b3f00ae) (w 0x19c30582fb0532 0x1f04723862481f7 0x10842b880928393 0x147413d862f1d3a)) (q (w 0x180c75c409386ee 0x3bc5f183650126 0x203443b84df06ee 0x18c1d98e5d0b72) (w 0xdc1bf81d50c16 0x2b42031c51d1ade 0x30447d82f11b4e 0x24c72e8ab88127))))))) (q (q (q (q (q (q (w 0x35bc41a80f300c6 0x37bc06088fb01f6 0x12ec5684063921e 0x187c5b98459106a) (w 0x30447d80f300c6 0x24e07d8a8a80c7 0x18e07d80631515 0x1c7c077c7731e59)) (q (w 0x8b605782970423 0xbee17a8a7310e1 0x8b417d8229112d 0x30447d861f16e6) (w 0x346421d422981e6 0x11a45db8ce9111e 0x23ec114842901f6 0x24c03180f30182))) (q (q (w 0x8a423888a68453 0x24c03180c111f6 0x24ec3d78cfc8453 0x1cbc18f84df11be) (w 0x18c6f788a704de 0x23ec079851d0126 0x15f42b9422d8182 0x245c37a8089083e)) (q (w 0x9bc357872f08b2 0x3cc07d8067176e 0x20d444b80c111f6 0x18e0318229045a) (w 0x20d407d8d6f1515 0x243c30f806305c6 0x2b42031c0630e56 0x38e4031408993fe)))) (q (q (q (w 0x187c22c88350e56 0xfb2114cdef121e 0x1702116c1010342 0x30fc3ba42fb8836) (w 0x1f3c0578a3b16a2 0x8a406088fb0f12 0x268c07c8294863f 0x160c3ba877113ee)) (q (w 0x17a44d2829481f3 0x2bc07c8ed10bda 0xc7c07cc58306c2 0x20d218fc0630452) (w 0x33218fc31f105a 0x1dec24a40cd974a 0x223c1bb80cf1412 0xbc450f8a3a870b))) (q (q (w 0x147418f859307de 0x23ec07980631bde 0x1940e942f18182 0xd040a981a5010a) (w 0x1e241a480fb05e2 0x37bc28e831f0b26 0x30447d80f300c6 0x21b424f8384875f)) (q (w 0xd240b082f1075e 0x147418f85930f12 0x3cc11480631bde 0x21b21c2c0c111f6) (w 0x18c1c2872f0346 0xe16178831f1bde 0x367c3ff849b037d 0x203443b84df1ce6))))) (q (q (q (q (w 0x5841c2803712f6 0x164c3c486230692 0x18c6f7851d063e 0x30447d80f30452) (w 0x134406641bf85e2 0x137c1bb87770eaa 0x203443b87170e3e 0x68c57e856f0b02)) (q (w 0x232066c27b1d3a 0x9ec1bf886d0e5e 0x164c3448a3b019a 0x23ec17881bf0a3a) (w 0x37bc18f80f30182 0xa32046c0630452 0x28ec046849f014e 0x14742c981bf0d12))) (q (q (w 0x30447d831f01e6 0x18e0498def00c6 0x2fba022c45f0089 0x23604980371996) (w 0x11607d80670089 0x18c15c808d0375 0xc840ea80450126 0x19c305846c811b)) (q (w 0x156c38b40c181f6 0x29c02c886c819b 0x20d406689a10136 0x11444c83771a32) (w 0x19c190808d111e 0x23ec16182b90126 0xb0c1e680630182 0x18c06088fb0572)))) (q (q (q (w 0x33c01b89f4808b 0xae40444059814e 0x3ec5458063008a 0x1161818067167e) (w 0x18e0c982890bad 0x1f3a033c045124d 0x268c496408984c6 0xc2412c8340811b)) (q (w 0xadc239828b06aa 0x1842060ca8b0127 0x1b7c29640cd85c2 0x1f5a07dc5e30c66) (w 0x188c60d41a38c62 0x6fe2c187bc8377 0x9a2114c22d0a7d 0x8543db422d901e))) (q (q (w 0xd12145c6010b9e 0x244447a428d84b6 0x66455c42e190d2 0x13e121804e8333) (w 0x56a0fec17903f9 0x1caa0adc27b0c52 0xae422842f18572 0xc262ba844e8607)) (q (w 0x78218fc4bd1571 0x186449341e19c36 0xebe70d8bba870b 0x3aa1d9c2b51b69) (w 0x13521e6c17d1b66 0xfb630887e70d36 0x18721f7c2c30111 0x6ac55c4415858e)))))) (q (q (q (q (q (w 0x107e0228a548357 0x3cf4210ca3d0e71 0x98c23983488877 0x204244876c889f) (w 0x87c33380f505ae 0x14dc1a4834304ea 0x390455c819105ea 0x64613d862f09be)) (q (w 0x108210fca4d1571 0x75c3db42d788c6 0xe3c3e287251a4e 0x1c443a9836107f2) (w 0xe8c40e8d5283af 0x1a3c3dc811a8843 0x75c2d485a30842 0xd43ff87950e4a))) (q (q (w 0x1d4c1b083f9071e 0x112428940358e22 0x188c71b864a83af 0x2c2ba843b071f) (w 0x2bea16bcb3f05ae 0x1af413d8a3b0c2e 0x1ffc4008a670836 0x1e92224c51d150a)) (q (w 0xfd43d58a0f18e2 0x1e7c00e82370492 0x2d5c2888b611c26 0xff405d42378b4a) (w 0x7c6388dbb15b2 0x1e8c3d58a0f0f8e 0x147457d8e550f3e 0x18bc51d86170b4a)))) (q (q (q (w 0x2cfc16b843b0892 0x115616284808177 0x130c234c3511571 0x2b24234446d8876) (w 0x2bec3d489f708da 0xb5c05d843b0c2e 0x11b613d8e9688d3 0x67c23980950a29)) (q (w 0x224a04ac463058a 0x232c47e86e11586 0x15c30d86031b0e 0x224a238c5a50c16) (w 0xafc16388cb0dc2 0x25447d447188e2 0x11a451d846d00ae 0x2cfc16b80bb0c16))) (q (q (w 0x182c02b8470812b 0x2ae405a85ab0b4a 0x10ec59f80950986 0x25616b80bb08c6) (w 0x75a05dc3a70e0d 0x2542c641d7812a 0x2560228a5503ae 0x385a0ebc51d0f0d)) (q (w 0x294438f85e90ee6 0x194a16bc361052a 0x107c452443b892e 0x11c602b890888d3) (w 0x125646f8b69114d 0xe1a25ec1df114d 0x9dc5914387869e 0x2fa44c281668987))))) (q (q (q (q (w 0x21a4123880910ae 0x114066886682cf 0x215c434816710ca 0x14740a041679012) (w 0x225c1ab808689a3 0x29c449340878862 0xd5e2448815106a 0xd5c54d44f58c8e)) (q (w 0x18d432380451e0a 0x144657f84f486af 0x262c493452f808a 0xd5e02283570ace) (w 0x4c657f84570261 0x262a299c06d112d 0xbd401245378ace 0xbd64c38a3a804b))) (q (q (w 0x14dc297865d05d2 0xb4c0f883348a5f 0x2a423b433585a2 0x114297892688ef) (w 0x14de0cf8c2c8a5f 0x1bfa280c5010c25 0xd5e1ab8b3f0a5e 0xb4c0fb810f0175)) (q (w 0xb0c40940bb85a2 0x21a41e788de821f 0x150448541f792b2 0x7ec40784a88a5f) (w 0x15061ab893a8a7f 0x1ba225bc4b71571 0x1f845314557816a 0x73455c455b973a)))) (q (q (q (w 0x298c3f08c98839b 0xace0d782b28ae3 0x8e619482390f1d 0x29c05780471571) (w 0xca61378536808f 0x14de00c801d03b5 0x14c2280c6230a01 0x1e3a1ddc3bb077e)) (q (w 0x1fbc3e240d381a6 0x1d621dfc57907ee 0xbac55c43f78022 0x15ce650883485d7) (w 0xd621bcc379167d 0x3224472809b0912 0x3bbc33b4359989a 0x1741bc81350c0e))) (q (q (w 0x2c4c384d7106a 0x15cc005457d8ae6 0xa3c3ec82348b1b 0x1f9c4fb8165133e) (w 0x3ccc67a83870c22 0x1f9c4cf87db0eee 0x28ea0b2c8350c22 0x2e1211ac2bb157a)) (q (w 0x1ab43dc88b90362 0x1a4c34f86a70f16 0x77c03a87190076 0x266c016824d03b2) (w 0x1df203aca6716be 0x22e41498b55150e 0x2940b4830a870f 0x10c1c3809b016e))))))))) (q (q (q (q (q (q (q (q (w 0x3d140618abd11d2 0x100403a88970576 0x29546298f1b16be 0x1c043ed8777104a) (w 0x5b43f2879914ce 0x1f9c4fb8afd06b2 0x5941bc802d1516 0x2ae430887dd1336)) (q (w 0x8d203ac8351b86 0x1ab211acf450186 0x1a8434f82d50362 0x9340ec81df0076) (w 0x1ddc0168f1b07f2 0x18443f387010fb6 0x38bc1358a3a8363 0x8d444b81b114aa))) (q (q (w 0x13e447f8307016e 0xd6403a848900fa 0x2a2c0b2816d15fa 0x27dc6e18ab9005a) (w 0x1e643ee899b0fce 0x1742be86110fca 0x17641a858d06f2 0x27dc03acb9d15a1)) (q (w 0x17602e813480fb 0x6c00e8bb51031 0xadc5ce88dc82cb 0x4a4025810a82db) (w 0x2843f84129824a 0x1cc09241b18162 0x125c4eb4073824e 0x8e2093c9570ede)))) (q (q (q (w 0x20da11ace471b2a 0x1144904239898a 0x114432426b924a 0x13ac59f430b90ce) (w 0x372467a823486b3 0xde6033896a846b 0x10064218045107d 0x131649c8045126d)) (q (w 0x13ae32c81e309e9 0x1d7227ac35714a9 0x187227cc45105c6 0xb1c0af457d858a) (w 0x164e5058b8682bf 0x344a041c083078d 0x79404a43c78432 0x40e15b8102812b))) (q (q (w 0x19920f2c6890821 0x1e240ee44118c46 0x168e239841c83bb 0x7420cec4610339) (w 0xfc3ad41d180da 0x1061388040807f 0x7fa138cc4d0671 0x181c59f41ff8ab2)) (q (w 0x16a631e8b3e8673 0x2cfa25cc4b9167d 0x19c459f4317862e 0xdbe1b78b3e8b73) (w 0x2cfa2ddc5bb167d 0x19bc59f45c18cda 0xc361868b3e8b87 0x2cfa266c4cd167d))))) (q (q (q (q (w 0xc4459f430f861e 0xc6e18d8b3e8623 0x2cfa18cc319167d 0x13b459f45bd8b7a) (w 0x175e33d8b3e89db 0x2cfa2f4c675167d 0x19cc59f45ff8cee 0x181e33e8b3e8c03)) (q (w 0x2ae2095c12b1571 0x132c55c4115822a 0x131e2638ab88997 0x2ae202ac0551571) (w 0xbbc55c42e785ce 0x63e0c78ab885df 0x2ae20cac1951571 0x61455c405380a6))) (q (q (w 0x13062608ab8830b 0x2ae217bc2f71571 0x4ec55c41398272 0x46608f81188277) (w 0x133a17ec11f05f9 0x47c0d244cf823e 0x167c268836e823f 0x13462dd85e8834b)) (q (w 0x187630086390bfd 0x7ce2bc81f31341 0x14ac3c580c90561 0x1dcc4d183d315f6) (w 0x1c5c38f871d0eee 0x1fc2064cd6f015e 0xa5c14780b704fa 0xf4e28486c88563)))) (q (q (q (w 0x1e5c5af8e571aa5 0x1b2c366849d14ce 0x5cc69b8b6b0a06 0x181a24ec037014e) (w 0xb72284cedf062e 0x158c10946078906 0x149416d4563841a 0x1112284c3170a12)) (q (w 0x17a2311ceb7063e 0xfe43484625862e 0x2b8c2984631893e 0x27dc53383c28c6b) (w 0xdc231cc7e70fba 0x14c09d43d787ae 0x190634288fa8c7b 0x19721f1c36f07c5))) (q (q (w 0x198c1a4464b8e06 0x2ab45ad464f8582 0x9bc327465f816a 0x2bf42fd8d788cdb) (w 0x1f744fb8a670bf7 0x19be033860f0fce 0xdf2338c6791515 0x17fa1bec36f0972)) (q (w 0x175a339c339061a 0xcac47d46758b76 0xe441ea83a08cef 0x3d21c8c4610086) (w 0x11721eac311061e 0xf5417e84130416 0x82e194835702ba 0x2fe2194c3a906dd)))))) (q (q (q (q (q (w 0xd5c00543a98912 0x19e625c85e888bb 0x19d62838675101d 0xea2312c3390c49) (w 0xd5c00580670ace 0x203c18786748753 0xe7c2768f008ceb 0x106c0c38e58873f)) (q (w 0x19ee3d18d78830f 0x19f63fc87f313ee 0xcd233dc9950cf5 0x178223fc47f06d2) (w 0xf6475145e18752 0x3e007800a8d0f 0x169a346c6ff0015 0x1c9a2d3c6370b1e))) (q (q (w 0xbbc32c46919d6e 0x188a34cced50d27 0x2e7446f46878d0e 0x13f4189469f80da) (w 0x7ec16d41c7838e 0x1a9e186834689fb 0x2562356c36f0bd1 0x9cc1a346af947e)) (q (w 0x1e3c03b8d9a84e7 0xc1203bcdc91c8e 0x5cc62d46bd89da 0xc3419c85e88d83) (w 0x1b3602980f48d93 0x1b4e175811505b9 0x13f676f831909f9 0xc6e76f831b0da5)))) (q (q (q (w 0xab619c83170559 0x11457f82e30401 0x1804282861a8403 0x165409d46df9c36) (w 0x9b41ea413b923e 0x1b860d08d1484db 0xd041a18259101d 0x1bd60ca80f48dd3)) (q (w 0x6140ca825b09e1 0x15475144f18e8e 0x120c2eb4055898e 0xca62cf83288907) (w 0x131e48f83a90bb9 0x1c9e3a387650dd1 0xd12325c7df0c95 0x37ac72c472f87aa))) (q (q (w 0x17442cf86c88e73 0x1d4e0ae85e88e8f 0xf5a089c1130681 0x4623accb0f08b6) (w 0x11f208cc5150316 0x2d0c349418b8e86 0x13b412d46938fbe 0x386c0ae85ff068a)) (q (w 0x1a4618f86908e87 0x102c20783e119b9 0x1a1a1f0c31f0c7a 0x102e18f84571d6e) (w 0x103e13182b5067d 0xd0c343c31104b5 0x198c16283490eb7 0x4ac106475d8356))))) (q (q (q (q (w 0x61407a81fb05b2 0xae4278412b832a 0x10241b8420d8356 0xb9c16d43718bca) (w 0xb9c1a1440982ba 0x11423b2c19902ba 0x1db670d876b8586 0xe7a3b7c3391395)) (q (w 0xc5c31285ff0b76 0x103423083391dbe 0x676276819c873f 0xe8602182210741) (w 0x29da248c3170921 0x1b40c6880f01ba 0x12be25787fa8ee3 0x88a395c2c30e55))) (q (q (w 0x71c40742238722 0x1b41808689081e 0xc6426841c7856a 0xfac52a43199dbe) (w 0x25446d439180ce 0x3fe42f80fe89a3 0xc6c27e86cd1d45 0x189676f86248d9b)) (q (w 0xa5c0a2842f15b9 0x27dc53389cd051e 0x10be30787e70fba 0x87c1b847758722) (w 0xdc622b8623063e 0xd6c1b8875114a9 0x1dd441a84570c46 0xbdc32c477b8722)))) (q (q (q (w 0x25b43c3cb430fbe 0x23440f089388f1f 0x1ea46af8b9d06ba 0x3a8a1aec24d1b1e) (w 0xc6c07a8053102a 0x26c51d827709fa 0x1e9614b8afd051e 0x2bf43d282eb1475)) (q (w 0x17442cf83b08f4b 0x12e440a851b07e2 0x25446f47af95f6 0x87c6af87a48f73) (w 0x1dec033878f11f6 0x1e3c3c388a68f1f 0xd842d7478f8ef6 0x25b42628b430fbe))) (q (q (w 0x8fc6c7835d0f52 0x26c014860886bb 0x2e7414b81df11be 0x16be11f89f70e02) (w 0x236a304c5790f5d 0x25ac2a981e11b32 0x1bb40ec81af0c12 0x2bf438e86951346)) (q (w 0x118400586931476 0xd7611f821f06ba 0x25b42d785790545 0x9ec31a42a392e2) (w 0x3c1434c85671476 0x188c42c835b0546 0x20d418f8eb708ae 0x19c3c7821f06ba))))))) (q (q (q (q (q (q (w 0x2292151c8fb0ef6 0x2a151c2a30712 0x3a8a1aec77b0f0e 0x1c3c52a45af8136) (w 0x11741ae82a30c13 0xd5c30442a38ef6 0x1841f5830a86bb 0xa8e151866a8d27)) (q (w 0x1d7a035c06b0339 0x1eec01d805b00f2 0x1b6465c405b8d42 0x1f4a03cc58306c2) (w 0x9ac13c829f02ea 0x1cf438b89b907d6 0x1dcc21b836b132a 0x129420d83510e3e))) (q (q (w 0xfac4b584d1016a 0x5d641a842f00ce 0x67649c80b50bf9 0x10be46f8d990aa5) (w 0x3ec03980d30d61 0x32c79f810b0c66 0x6d40dc86171476 0x10bc2a9851d15f6)) (q (w 0x2cc18a8437069a 0x1c7c3b98697016a 0x1c5c4dc81650836 0x9340ec89a316be) (w 0x1ce1a8871d0d2a 0x1952059c39911bd 0x2cc5a185531b2e 0x1c744d180730912)))) (q (q (q (w 0x355c193407386a2 0x1cc46e82cb0fd6 0x1cf412681df0052 0x2d45a8890f132a) (w 0x1c7434a871f0ee6 0x1ce0338a5506a2 0xa8c0398095124d 0x11840ce407391f6)) (q (w 0x1ce151807308c6 0x20d4059c9e106a1 0x20d4151817500e6 0x106c03c407391f6) (w 0x34e27a800a80f3 0x20d401680731515 0x13a4256407391f6 0x3543c88099021a))) (q (q (w 0xbc34780a10846 0x9e40ef81d9036e 0x38f44b5402f8eee 0x1cc1f5845700ce) (w 0x2064466864c8133 0xe7c0d2890e81ab 0x354312836f0642 0x1f9c4fb812f1816)) (q (w 0xa8c6308a550c1e 0x2fe204cc8fb0132 0x34fa07dc4a70b02 0x2d0c78285670cf6) (w 0x25c20bac8df021b 0x2bc40ba876f021a 0xbe14f802e821b 0x18d20bacedf05d9))))) (q (q (q (q (w 0x4c413d84b506b6 0x5d42c785971476 0x2d0c782856708ae 0x1cc04c810c833b) (w 0xbc262410d91f6 0x154c4f389b90d2a 0x2da438487170e3a 0x236c33d8b9d04f2)) (q (w 0x6740f08567047e 0x25b44b58b431e0a 0x26447d82a300ce 0x434200826b00e6) (w 0x1f9c49483bc805f 0x2bfc385410d8c1e 0x1c04428810d1686 0xa8c069860f0fce))) (q (q (w 0xbc47d809900e6 0x223a017c8fb0862 0x19343074073812a 0xbe01788968133) (w 0x17fa086c36f1061 0x115c08c419d86b2 0x1ac12f411995fe 0x6d60af892680d7)) (q (w 0xbac18d84fd01e9 0x7862ba898a8373 0x159c086814b121d 0x21c0f08a551316) (w 0x1ddc78d81e114aa 0x6d40ea86110fb6 0xb454588350016 0x21e01788fb106a)))) (q (q (q (w 0xc72086c415124d 0x43401740df81be 0x52e20f8926821b 0x336415890d0199) (w 0xdbc066840d00d5 0x29542c18b750e6a 0x23ec086802f14ca 0x5ec04388350016)) (q (w 0x6d4545406b91f6 0x13aa066c02d010f 0x5ee0af8b4305ee 0x5ec09183b5121d) (w 0x1ac066802d1516 0xb601788fb106a 0xbc47d80cd1069 0x23ec1ab8474819b))) (q (q (w 0xb603580cd005a 0x121a035c10d0cd5 0x33609883590232 0x1aa086c4570741) (w 0x2df422241199816 0x202c1ad85e70912 0x2432091c751162a 0xc003834d0072)) (q (w 0x1d5400f8099069e 0x183c3ed87e50f56 0x72c56841318a3a 0x7541bd813107c6) (w 0x6d640c809882f7 0x29541b8810d02f5 0x115c035802f0246 0xbe08c800b005a)))))) (q (q (q (q (q (w 0x2a2a08cc4d70959 0xbe47d8061005e 0x2d0c0f1870f05ed 0x332091c35714aa) (w 0x3c142cb858f02ea 0x48c1ae84311686 0x23ec016806b005e 0x13b425c85fe805b)) (q (w 0xd14352825b16d2 0x249a017cedf02ba 0x336016806b8eba 0x1e3422f81190a29) (w 0x10ac3bb885b0346 0x1224247836106d6 0x304c31a871701b2 0x28ec3148afd0cfa))) (q (q (w 0xc2c4308575005e 0x213c43488671012 0x6ac0cc8279019a 0xadc278402f805a) (w 0x6ac3ae88dd019b 0x219c10688528233 0xbe016802f0232 0x3b7c0ae87430951)) (q (w 0x48e197802e8233 0x5d646a820d12ad 0x128431a836b0191 0x28ec0658afd13ae) (w 0x206446681190aea 0x664022820d11b6 0x249c05780e10356 0xb4017812302ea)))) (q (q (q (w 0x25c410688de805f 0xbe0168123005e 0x13b412d83e10e5d 0xb8c08c85150a36) (w 0x6640d5831f0eba 0xe4c07f4119805a 0x102c311851b0272 0xb40cc84571d6e)) (q (w 0x1a1c1a440ff863e 0x46407f82cd0952 0x3fe01681990356 0xfc42e8867b0f8d) (w 0x39e42eb891f0b3e 0x96c3c484ed12d6 0xc3418183450462 0xbc18f80ff0672))) (q (q (w 0xbe01681990356 0x218442d83610c69 0x160c01685ab04f2 0x466391802c81ff) (w 0x268c3c58b4100b5 0x123c6bd836b0f8e 0x335431a867b0e3a 0x21845ce85c90486)) (q (w 0x46442788570616 0x9e42c180ff06fe 0x28ec226893a80b7 0x25b416287650e46) (w 0xb402d89591516 0x15fa02dc045005e 0x226434082410d52 0x2bc07c848f06d6))))) (q (q (q (q (w 0xf045a085310d2a 0x1c744d185831826 0x343c49840f9851e 0x1a5452a80f9113a) (w 0xa3c38e89a3154a 0xe8c13840f98b06 0x26e420d83cf1682 0x268c38f87730e2e)) (q (w 0x2bc13c828f0e3a 0x249c02d8835005e 0x9dc76f840880b7 0xd8422686351476) (w 0x14435586a30076 0x80c038800d03de 0x4f406c8709040a 0x160c33e8d7b0cf6))) (q (q (w 0x1344185400d8486 0x1ee45454071808a 0x218404a88d481b3 0x34039884e81ff) (w 0xb403880d901fe 0x3e2006c05b005e 0x322038c5830daa 0xae440c88db1d16)) (q (w 0x10cc038845f0c3e 0x26544d187f3154a 0x1142c18b1f0e3a 0x237c178893a80e3) (w 0xbc0168d6f00e2 0x3641a800d00b6 0x249a017c37d12d5 0x18d2006c6f7001a)))) (q (q (q (w 0x1aac3a487d906da 0xac10283c900a2 0x35ec3848031006e 0x160c1218c130cf6) (w 0x3600689268057 0x8202dc3b712a9 0xedc18540218aea 0x8452a40718042)) (q (w 0x360068835008a 0x2a2c77286f31275 0x249c70d800d0712 0x302c006c9270dee) (w 0x16a42de85e880e7 0x7d419a40c98972 0x1ccc38482d1009e 0x3662bc867b027a))) (q (q (w 0xc8a07cc2b715a1 0xd1a07fc15d061a 0x67c276825b01f2 0x1e241f382a081f3) (w 0x17e42d4826704b2 0x2b4415b86730d4e 0x3fc0cf80f90bae 0xd1207cc00d005a)) (q (w 0x4660cc80ff8356 0x1ce03980f91515 0x262a07ccaa10205 0x1cc00681238b06) (w 0x27346f840738016 0x5d62ba860f0fba 0x4620bdc5e1123d 0xc34276825b047a)))))))) (q (q (q (q (q (q (q (w 0xb40068073026a 0x19cc76f82f480e7 0x34039802d026a 0x5ee209817a80e7) (w 0x1ca0d1cb8d11b5 0x36005800d0246 0x41c09084890399 0x274c16986510136)) (q (w 0x18a44c28731139a 0x23742d5885280e7 0xd1c16088668243 0x74a0e6c305021e) (w 0xf618282c1007a 0x1de4430841b0e99 0xf443388570eda 0x1f240d780d70762))) (q (q (w 0x32c01684ed0f6e 0x1cc392812100de 0x16e451d80cb0342 0x5741ea830f0b86) (w 0xf652a8575005a 0x1db413c82fb10c1 0x7340cf886710a6 0x13b4182803d0232)) (q (w 0x24e201ec067005a 0x115c2318957071a 0x732033c0df1a9a 0x3532039c30d0ee2) (w 0x68441780d78582 0x2184226885a8243 0xc2c3b6872b03df 0x28ec01e812110ce)))) (q (q (q (w 0x13b403983d502ba 0x1ed201ec02d001a 0x67c28588671c36 0x34016803d039a) (w 0x27c568403d89da 0x57451d876d106a 0xf4006892700e7 0x142c30f403d805a)) (q (w 0x27e27682c3021e 0x1a2429f8e5f05b1 0xf404f8926821f 0xd1201ec02d001a) (w 0x1a9a04fc19905ce 0xc1401e82b50ee2 0xf6006802d09da 0x107c0d5815f03dd))) (q (q (w 0x4cc42941218e56 0x19c6a4886110b6 0xc44395876d0242 0xb0c1ea86e10342) (w 0x19e039815d1476 0x218442d84a50535 0x1cc701883480e7 0x57c2df83470332)) (q (w 0x17fc31085a90a72 0x386c02280670bae 0x107c2ba872b0eda 0x16a42df40678586) (w 0x19cc2a385d7068e 0xb0c033830d0ee2 0x3401e8927008a 0x424378403d805a))))) (q (q (q (q (w 0xb4416981f1078e 0xd040c6817080cf 0xb0454540738686 0x4ce2ca863c8243) (w 0x4cc26085631b9d 0xc140ae85c500a6 0xd641ea81a10622 0xccc18685c10b86)) (q (w 0x336a0e6c02d001a 0x184c3f389f70196 0x340ae8121039a 0x48601e802d061a) (w 0x48437085c50355 0x48601683d5001a 0x104c2ee820b1515 0x736188830507aa))) (q (q (w 0x7340f7c17514a9 0x2b420e6c02d02ba 0xc3401e81cd08de 0x484016800d0b72) (w 0x5740f7803c8243 0xc44182817b005a 0xb41ea81a1001a 0x171408c41218242)) (q (w 0x157c17f87c482f7 0xc1427685d70b3e 0x5ee0bd823104c6 0x6342fa819d021d) (w 0x1a2429f84a905b6 0xb042e2810f9dbe 0x2220bdc17b0c16 0x1f1a0bdc17b0b8a)))) (q (q (q (w 0x175c2cf855f18b2 0xd1c118830509da 0xf4090800d005a 0xb40bd8174831b) (w 0x5d6090803d001a 0xdf40bdc58316e9 0x27c160810f033b 0x22204fc60b04de)) (q (w 0x2261be809f02f6 0x104c13785e10a35 0x38cc0d2885a813f 0x43c2298040821f) (w 0x3d4209809f0bbe 0xdf419082c104de 0x214a020c4ed005a 0x16ec719809f845e))) (q (q (w 0xb0408c8a3b0082 0x184c3f389f70fb6 0x247a020c02d04de 0x43c390840d0752) (w 0x46416080410bae 0x9bc30987e713ee 0x22451d8629005a 0xa1c5684041805a)) (q (w 0x46402081611516 0x67401682c104de 0x340ba8a550242 0x18a404f4041807a) (w 0x17dc2f4409f90aa 0x89441a8bb3087a 0x299c294835b013e 0x184c3ed87dd1336)))))) (q (q (q (q (q (w 0x14342ee85670a3a 0x66433a85d70a16 0x14f441083470b76 0x9bc1be80890082) (w 0x34016817514aa 0x295201ec121007a 0x1a9c131826f031a 0xb401e82b50ee2)) (q (w 0x2952006c00b001a 0x15f4493403d86fa 0x373a044c02d0083 0x386c25886d71cc6) (w 0xccc0ae8b43059a 0x141474b8512813f 0x166c2b086010346 0x1c5c32c8e631372))) (q (q (w 0x32c1478e1b0cae 0x2d0c1998357059a 0x574044809f1516 0x13aa04fc02d001a) (w 0x373a087cb430c16 0xccc08741218dae 0x27e016800d013e 0x43e4798cd51121)) (q (w 0xd5c087846d09e9 0xb423984ea821f 0x166a0bac00d1686 0xb940bdca791cc6) (w 0x6762b0859a831b 0x17a434182e90319 0xd5c2be81751686 0xb404f8089001a)))) (q (q (q (w 0x43c23688da8347 0x12e427582e91476 0x68c2be83571686 0x34016857d02ea) (w 0x13b4283828c821f 0x249c21c88348347 0x1f7c0d185ff1c36 0x11cc0f186590912)) (q (w 0x2d0c04f810f1516 0x373a0d1c00d005a 0x12fc0c686570ac2 0x28ea0c6c3570cb2) (w 0x3417480cb1452 0x161c46841a5805a 0x69444788db0de6 0x17a40c68703059a))) (q (q (w 0x27c0878a8b06ae 0x68c006802d1686 0x386c166418d86b2 0x636087818d0347) (w 0x17fa0cece630339 0x27c087818d0346 0x195a04fc00d1686 0x1444006410f833a)) (q (w 0x5d41ab810e831b 0x340168b430d92 0x3143b98476833b 0x90c2bc87170e3e) (w 0x210c4b5895706be 0x261c0d1c8a5124a 0x25ac2c38938839b 0x114c4c381ef914a))))) (q (q (q (q (w 0x15842cd83d10a36 0x28ec0c681cd1e0a 0x67438182e90676 0xadc3648a8b02ea) (w 0x2d0c016809f0572 0x13aa04fc00d06ae 0x27c5a184730586 0x255a0bac00d005a)) (q (w 0x6361ae88dd1d8a 0x249a0cec46f11b9 0x295416181750e1e 0x341ab802d013e) (w 0x196408786de813f 0x27c00683571686 0x4ee3ef813a82eb 0x210c4b580cb01b1))) (q (q (w 0x73651d88a5124a 0x1bc18683570d06 0x20409d826702ea 0x68404f8349011e) (w 0xb4006815d07aa 0x175c28386588103 0x1ce5a1834300e6 0x27c006802d0102)) (q (w 0x5d674388d48103 0x186c545845f065e 0x27c70d84510afa 0xd5c0e6802d061a) (w 0x204174870308e6 0xf54037830d001a 0xd7423941a1805a 0x3401680810342)))) (q (q (q (w 0x117c0d281748343 0xd5c0d18e1b0c36 0x1c0c51d8473013e 0x2040448a8b05d2) (w 0x7ba0bac02d001a 0x249a0d1c45305c6 0x68c57d84b90c36 0x268c0ba8f050ace)) (q (w 0x2245458afd0e3a 0x11cc04f83571686 0x20417487031476 0x1a0a044c00d005a) (w 0x34040808905d2 0x133433c4089805a 0x37606e82a882eb 0x8c430c8c291149))) (q (q (w 0x3740d7822b0a7a 0x9ec0208a8b014e 0xba43818a3b013e 0x1b2419c81a10102) (w 0x2d0c044867309da 0x9ec591802d001a 0xb404082e91476 0xf540394041801a)) (q (w 0x109446840738dc2 0x1b406f8c0b11aa 0x113c1ab8a55033e 0x2a2c0398703033e) (w 0x27c0208311010e 0x3f2040c02d001a 0x12e42bc85350e96 0xd1c18284ed0bfe))))))) (q (q (q (q (q (q (w 0x67c2278b430102 0x9743818a3b14aa 0x1b404f807306ae 0xb4020800d1516) (w 0x37c06b83e88103 0x146c1e8851509da 0x20422b8f0515fe 0xb4545806d033e)) (q (w 0x27c00683571686 0x12e41c240818082 0x11cc1ab8a5501fa 0x1c0c05382e91476) (w 0x182c0c6408780e6 0x21e0398473010e 0x22633986bd0d4d 0x10404480870101))) (q (q (w 0xb40068b43013e 0x2954387819c810f 0x1db4381847306ae 0x27c020808900e6) (w 0x3404380811686 0x11b40ba4081805a 0x28ec040880f066e 0x2954039847305d2)) (q (w 0x2d0c1ab809f0082 0x2a006c02d001a 0x8d2016c41f07d6 0x265439e87f31b16) (w 0x24944218041973a 0x16344b888a511ba 0xb6006802d11f6 0x1ce11f8b2f17fd)))) (q (q (q (w 0x6e40bb80530121 0x31ba040cedf0da6 0x204043c5570e76 0xc5c349841f12d6) (w 0x125c0558a3b0512 0x1cc1f58cbf098a 0x13644014073892e 0x2bbc1478d790fb2)) (q (w 0x1ddc4c28a670e32 0x6bc0ec86f90df6 0xa2415682ab0186 0x24a44238339074a) (w 0x25c4022896d057e 0x2046af86b68103 0x25c4022896d049a 0x20d400680730a5e))) (q (q (w 0x3402e802d11f6 0x236a016c89711f6 0x104039c8dd008a 0x1061f5826b0802) (w 0x22611f85831441 0x23ec006805d0081 0x25b439e8b528123 0x25c45ce8045132a)) (q (w 0x23ec04888df0b1a 0x2460168161001a 0x21c04fc18f0371 0x1a4c1f28a3b0512) (w 0x20d40b080890ae6 0xcc452486b6810f 0x1144b6824d0102 0x14bc006858d12e2))))) (q (q (q (q (w 0x58441a800d010e 0x225c04888fb005a 0x105c1a58234805b 0x1f9c4cf81b900de) (w 0x183c3ee82ff139a 0x130c02040818082 0x2044d98040810f 0x27dc2aa4081810e)) (q (w 0x10430780810fce 0x2061c087be8083 0x174a043c76f124d 0x4c1a68763093e) (w 0x36dc6ca827f15ba 0x299c4e6828f052e 0x1f742b7858113ee 0x226307824f0fce))) (q (q (w 0x21e0068429010e 0x10404380890d25 0x23ec0168429001a 0xb633088970016) (w 0x10601b84a318d1 0x2b42043c09f0d99 0xbdc1fd408995e2 0x2265a180890123)) (q (w 0x356c5f88465121d 0x159c33d89270f8e 0x1745a182f70cae 0x27e126800d0852) (w 0x2a2a055cb430121 0xb404480ab013e 0x8441a8408991f6 0x1072044c00d0112)))) (q (q (q (w 0x1a2a04fcb4305ee 0x3bfc6a9821b09ba 0x9f43ec87f10496 0xf0c0ec8577069a) (w 0x1e646db828f16be 0x299c37e867b0dda 0x2840588019130a 0x1cec39e873f0e82)) (q (w 0x93423e8a191362 0x340a5801982f2 0x30e0c5800c8157 0x2ac061836305e9) (w 0x22441a88fb013e 0x19ec6864089805a 0x23ec044814b0af2 0x17476a870a813f))) (q (q (w 0xb45a1800d013e 0x2d40fe402d91f6 0xc2c0118378813f 0x3404f88350032) (w 0x8fc006802d16ee 0x225c33088fb0112 0x8e32488268033 0x6e2016c58d0295)) (q (w 0xbac1098053153e 0x2cb461c80228113 0x27e32489b904f2 0x400280b9052d) (w 0x27dc0e480230d7e 0x18543ee89cd0fce 0xaec01481ce8003 0xd4c466838b0072)))))) (q (w 0xd3c0018007069a 0x7545f2809f0002 0x1eac2148a5504ca 0x18543f287550fb6) (w 0x1c9b3049e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,20771641875601600813054577835061248024),(1,289948659661568718161275729293013032468504),(4,2150098839976533167854894152990724),(5,2064508),(6,1032288),(7,8523841601),(10,72844901795638527639855148),(11,69827109330999),(12,12886278270),(15,196819494387719),(16,68727060733981),(18,11364333866226364637209),(19,2523285),(21,2535581000295214683745001041764358),(22,138552693096545),(23,1116961984874414182),(26,2576145823432228040729776598884358),(29,9740205143287027277828),(30,8456634470),(31,7969948313477736243345),(32,49187115527854839822308368443194474521),(34,2040049),(35,1139450842194321429),(36,6368991072266055986874060854370310),(39,11068555393317841739805),(41,79724055724060),(42,64382863906313925277614108),(43,8523808833),(44,328793012119511065),(45,72543371285481724534325277),(46,116556353511489),(47,1823983139865886726),(48,532505),(49,7121285486197787639852),(51,427414925648586301687399480421953937997830),(52,9187437930890198024340),(53,7121132332472160583708),(54,106115154387097),(56,72540161403374866694119448),(57,100063612108854),(58,2523318),(59,34713786161094040770075742652590171019020287025158),(60,563000536661041197),(61,911230258555625579643121926161),(62,3547318),(63,126940162754778232313184264),(64,58492968661093355453208483919164489734),(65,131955422724237),(67,4462595634781988593258027175739420),(68,71333523232249495953965084),(69,12819243169),(70,1914091969744281645),(72,1139548152194760732),(73,1139516820878991404),(74,136901479833696),(75,1603387027372933184),(76,563016478304215046),(78,53330005172249),(81,1531274456545337363),(86,108859101069351),(89,8120868893),(93,427414925729758034899561697379515650818077),(94,10201767965),(95,7969930299079092404295),(96,1139516820878098456),(98,147016938048966238748752583903136675209222),(100,129205367980134),(101,12483739699),(102,7121289989797414535196),(105,8322416736),(106,1697957123465855005),(108,2292075711131325144510002528124934),(109,228706942197819),(113,1531277205324800020),(114,563016481123344413),(116,10330613570575056158737),(119,235851754414109),(120,92369782481033),(121,16711614566),(122,11678236816),(123,1121496923871846502),(124,58337423088455540186226791),(125,68727597539357),(126,508963386701488148),(127,7121298993148848341020),(128,106115691405456),(129,869295344537821337),(133,2150123604822501335320604474130436),(134,8892290020760895037536),(135,9335178533161311633453),(137,67404735742515324019654817),(138,102815008776220),(139,132504104607902),(140,7121298993144553373724),(141,12987079847173117673545),(143,5940563244048148340765),(144,5132068674100496912952375085809708),(145,8389599277),(147,614082338162361406035296264251),(148,3166850113202586542088909032765238270226497542),(149,477902286077406522609798316060),(150,991252),(151,2523322),(152,495213799110591033410188451864),(153,552187755378171936425761931292),(154,1491065),(155,9298280528217038094390),(156,8117414157133414563868),(157,626460530957835909031850147868),(158,1007724),(160,544996034964373577),(162,23891746884),(163,62126769496109),(164,14094726672420039966751),(165,983152),(166,15495688377875262816278),(167,1139516821147672745),(171,10403119255),(173,68727060521005),(174,106115691405438),(175,136900540309600),(178,20805238791),(179,9297843607026580955160),(180,881442627853793625710046265348),(182,11364311348227960152184),(184,131403519107230),(186,1126004372192346214),(189,626473226597619437231255543853),(191,74355948493304303560368272),(192,1139531116745236628),(193,106115691372688),(194,106113677910044),(195,50583239581721),(199,88520954880028),(200,23112670992447621615118604962494909432013227778093),(201,7121285486198257819692),(202,106113677795356),(203,572025880273846364),(204,106113677393948),(207,106113677860960),(212,1860088912900251715),(213,106115556016156),(214,53332018651165),(216,262470491963644302907947524102),(218,6715177859308581208093),(220,6899884003474337529884),(221,210022760964221),(223,68727597391917),(224,59157542111497766378037926722977972228),(225,10847144907794660253730),(226,30829600855720030204313616),(227,7121285486198861332524),(228,1783634368037396546),(229,100616656707686),(232,616568495623311162791795941420),(233,55617303109844975584608359),(235,108863933456483),(238,66498041319215767084171292),(240,8389599345),(241,1139548158973935712),(242,869297544769044524),(243,211),(244,235),(245,9187307295158345310281),(249,4169347004013771857940),(251,9298113876336376250462),(253,102816082649132),(255,1032535084664312454229017174022),(256,9335174014714853982253),(259,136902151053438),(260,130304007315500),(262,1121502422368616476),(263,1062952877965000748),(267,1657386792527724591),(271,88520954478620),(272,197),(273,596747854579260895320201175136),(274,1531292598487195673),(275,120960574709908),(276,8892199941622730260576),(278,72844901930780604878290988),(283,572019281996029997),(284,9335178518315622957100),(288,1333090231464960017),(290,36573806509517064408244230),(295,1024108),(296,70730277996751719241498825),(297,158471136067117589551607054342),(298,1414200105942491171),(299,980482362844958496334863867910),(301,106114751643692),(302,1139516821147558041),(305,106114751733804),(306,132503030800428),(307,106114751537196),(308,8892199942722241691692),(309,8053981251),(310,869299743322611838),(313,8892199942722040365201),(314,1080961228623568941),(320,1414200105942573098),(321,8120868889),(322,1396146123604959251),(325,13578199816264370020399),(334,1769974582980657197),(338,3800358074396250021913),(339,4169428084751191253037),(344,762603104054810818032907206662),(345,7010587004608040452135),(350,9187347846801814454316),(356,14765719765),(362,14499438098204019703812),(363,46734143537172),(364,855787295844155546),(367,8892235968219517755436),(368,11438116335070802313271),(369,136903762026592),(371,106115557187612),(373,103916398542876),(375,139100906020892),(377,9334921799936548593714),(378,1523833),(379,139100904849436),(380,1135012671898730541),(382,1135011022428807197),(385,9187586551326631714912),(387,229254349103124),(388,68727060881428),(389,83570937692184),(390,106115691372670),(392,106115691176062),(393,9076640358562769789097),(395,105015911309438),(396,1108018012035080318),(399,121510329843740),(400,1630311),(404,8892407073116298600489),(405,14228119617),(406,15237474529527886061618),(407,450585),(412,16577388670),(421,67),(426,106114550341785),(427,16980516960),(431,20669767705),(433,139100771188780),(438,11953868503918762827780),(441,8120623129),(444,16643981424),(445,1638599),(449,108209781791911845615296553),(451,59157542594297102225228791312753524742),(455,572025879401341013),(456,1024120),(458,572010484694515741),(459,1121531560635932825),(462,66527366291494),(465,170430678097951),(466,9298019303495060914296),(467,1824016129241743426),(469,9334921799391490941054),(470,138554573168859),(471,9187437925941187518590),(473,75264709028467767009157222),(475,72541194421057839245557789),(476,139101174456429),(477,23891419213),(479,4612194978516494196781),(480,23891517517),(481,1603450797772308486),(482,1603446399255838765),(485,130567973429475023482552332),(486,911208497890863509114091372561),(489,10367642188706764013590),(490,106115691053182),(491,9335178522163578183868),(492,13423386765),(493,8117540282664878342240),(494,7121289991998519247001),(501,1024113),(502,544988884917002265),(503,9187347846251118592044),(505,130855172096039),(507,2292174757820739162940198795517965),(511,12396644407632368042000),(512,8053981191),(513,1333127615128870950),(514,114912724066400),(515,69827377856577),(516,75564985011397773568753692),(517,64382679438873188518068252),(518,132505178546272),(519,58337681405931213911490604),(520,210015244755054),(521,132505178087520),(523,7),(524,16712130662),(527,2039920),(528,7748752072079032011749951346761759),(530,508953492036362269),(531,131957301927981),(534,231467868061716),(536,1245249),(538,1607854893543776329),(541,1711436585126076501),(543,4169401056556357263405),(544,462801633251024664778421683349437343121412),(547,1860056473481830455),(548,9334624525527502610517),(549,277317913421027124641863434246),(551,9334921797191528087596),(553,119311307448416),(554,1121502422637944876),(555,119311307055200),(558,16174252128),(559,136903761928288),(563,108209781836967635380002857),(564,92367030714408),(566,62129319665709),(567,3691225113),(568,136352327786616),(569,139101174472748),(571,124834135071054884078067737),(573,572019281995604009),(575,28683385896014485192328611236446287119212634832902),(576,869297544768987180),(577,1071961175321722977),(578,66524815794201),(582,1711436585126076507),(584,6899911046515263520870),(585,208915598630941),(586,76169042007237382651043888),(590,2576145823431785287333064537743366),(596,614076597166954547013517246508),(597,14020088508101597437981),(599,596753900057039821689136218208),(601,38386973855492672858562580),(603,139103053766684),(604,16576921702),(605,463917494554664985),(606,10921607491109450547208),(610,109959216758856),(611,72846562281873971820626016),(612,138003474981012),(613,139103053651996),(615,8154442781860312129565),(617,208915733127260),(618,1261061225668911129),(621,69827109331035),(624,1139548157631144045),(625,1720444884831969311),(626,72845898158551074480111712),(627,15237474508084322050083),(631,122610177523809),(633,13577312604388260683793),(635,2916419),(636,616568496619552450109003767904),(639,207264854499369),(640,4686036011202678243378),(641,279803768724151291762180300820),(644,41543364935319440515957450990722990183),(647,15495773989154304163888),(649,16711876710),(651,9224425999028509573298),(652,4464621031975742414896),(653,990910679237263456),(657,15495773987504701005869),(658,131957435752551),(659,841829150948890830025529663494),(665,106115154255912),(667,19864559623),(668,136902151053414),(672,1085477469681352776),(673,136902687793254),(674,16040419373),(675,136901479964774),(676,100616656592998),(677,136903493492838),(678,1121513416546263142),(679,8389533755),(680,905324141758062694),(681,136902687375456),(682,20671054006),(684,563012082338537497),(685,3959873574),(686,100617327812710),(690,12214804500),(693,8892199941622528925856),(694,2804112281281264459785),(696,382838407610810397),(701,1085473625686335641),(707,4169292948172920037401),(708,1860056471669719099),(710,138552693170273),(711,139104127639596),(713,572023680713678921),(715,139104127393836),(716,869298094457823328),(717,1080994218401955885),(718,945901042652929926049672216625),(721,9335178518314816471068),(723,9335110964320070795308),(725,136902150922336),(726,1139527816331092064),(727,8117414157132474056725),(728,76473819347059323438211168),(729,13503584176538450182190),(730,68726725246996),(731,6752301057431114416230),(733,132507191599230),(738,1024045),(747,130856783429758),(749,1825580282690812405835944039596036),(754,8892321552557503938656),(756,1126035162746306686),(759,136905708019752),(761,7121285486749557244006),(765,195733741347009),(767,1126035161672564862),(768,1126035162746568830),(770,169881459154985),(771,75566091829558493723377761),(772,16107118637),(782,75566940604991156847100007),(786,130854434562174),(789,10920981423135710715909),(790,106114214731830),(792,37783101264007119117819933),(794,7248314418),(796,207263579570182),(799,83571004678209),(800,139102986395712),(805,1139540461049610268),(807,7121289985950198472732),(815,436895897998475293),(817,106113677860892),(820,21103948884454977020546824830655340550),(821,1573016),(822,8892199941621522047004),(823,16980517057),(824,684616970469646365),(825,1126021965586817150),(827,14228652159),(829,3448940),(830,3121260),(831,207996898847158477818741964804),(833,12483739769),(834,139102986444987),(836,106115557187628),(838,12885942396),(840,972894627768827932),(842,3481897),(843,3514653),(845,3547417),(846,12483272817),(847,11364329362625395892348),(849,3252489),(854,9224480054867011813478),(855,9298280515569970020436),(857,14497259613),(858,3800344563597367943203),(860,1333105625097642009),(861,1878068121400131634),(863,3252501),(864,4464548966684787187737),(865,12214657065),(866,563016481458888789),(867,102263105200225),(868,1126030761679839358),(871,9335011878531535167584),(872,3514649),(875,139103993077804),(877,3383611),(878,3547421),(881,235303877877852),(882,170428262178838),(883,9224241334949502181546),(884,7121298999747529146412),(885,3481959),(886,3481969),(887,14462706750640181534754),(888,1328587180855132166),(890,869290396399943708),(894,3449129),(895,16980115583),(896,3547433),(897,139101174472732),(902,3547437),(903,8121098285),(904,15385021453371764654086),(905,9224218816401341014060),(906,97314899566630),(908,27985092613),(909,1139527817203515488),(913,136902688120985),(915,7121289990349184041004),(917,1121506821087240288),(918,1657386792661655593),(919,7121289985949594419326),(923,1139543211641413676),(924,102768029845748043523702809),(930,37783396411912299880079366),(931,7464545762500880278402556114894896),(932,3252549),(935,12885942392),(937,9224480053217946198142),(938,3514697),(939,3514711),(940,5132068666242516037503223275397268),(941,58337607600937221424660524),(944,1769972933713297474),(947,139103993299132),(949,9187586551326631600224),(953,3514709),(954,1024085),(955,3383639),(958,1783483732595408962),(959,1765436344710070278),(960,58337681405923516726059052),(961,68726724976660),(962,16577388646),(964,132504104607788),(965,14500744185531498930242),(969,767542773662326462449925095428),(972,3514721),(973,19948973277232295430979588),(974,3911083584179220299780),(976,163424709428498568361369796612),(977,3449189),(981,3383655),(984,970660447901533819813264228358),(985,13577366650332568428592),(987,20804198438),(991,32039854962521649080057862),(997,990909029164671124),(999,7121285486749086908460),(1002,1112493574183149722),(1004,1787965339372404740),(1007,139103052759068),(1012,792310642867488260306873024518),(1016,262470491963644302907209203716),(1022,9334921800491069677612),(1026,563016480384835613),(1029,68727597834332),(1035,169328481869829),(1037,869297544702009446),(1039,8892199941622461702240),(1041,990909026278735968),(1044,122610378850401),(1050,1736788),(1052,118761551626388),(1082,169330495340549),(1093,1396148323769245737),(1099,1376296),(1108,1139531664621174828),(1111,5704810521),(1116,1531277205727518740),(1144,614076597093140545822916870296),(1149,1572928),(1152,1720444884831969371),(1154,210015244525659),(1159,1638472),(1167,999920077515260000),(1171,2031736),(1174,1603343595455717421),(1207,208922041376893),(1213,17594132406280),(1218,3416373),(1219,991291),(1221,991340),(1222,69827377963116),(1225,208915598770235),(1226,3449141),(1229,3416405),(1231,3547457),(1232,20669980692),(1233,3481957),(1236,14647012050793696116740),(1237,9924645567924050903044),(1241,66526963572765),(1244,3383607),(1247,495455339551318057),(1250,66524413354022),(1254,3416445),(1257,20670013460),(1259,563009333223710740),(1261,136905708019881),(1265,20670226451),(1267,11068532857727250309137),(1268,136905708019865),(1271,7010591510958326489190),(1275,3547445),(1276,10330613552982870097937),(1279,69825498374169),(1284,1585336894333091872),(1287,3383679),(1292,35737349390356),(1296,37782916796572980434305056),(1306,3137889),(1308,2576128492272046993798200480104454),(1309,1523770),(1311,136903493427353),(1312,9187347835804684288040),(1322,1966192),(1325,572010482681397255),(1329,170428262178854),(1331,3416421),(1335,4612235516958776598540),(1337,53332018651161),(1340,139104060186811),(1342,2924885),(1348,23958274068),(1349,1245208),(1351,9224480051020600803506),(1352,1400689310684733513),(1355,66523675041830),(1356,66528037625901),(1365,8120623124),(1370,9076667381809868628118),(1373,8121016388),(1377,136902687924377),(1378,110512261243000),(1382,210015244730465),(1384,1490998),(1391,68725986992157),(1395,210015244501043),(1405,23891640423),(1406,2523195),(1407,139103053717600),(1410,905324691983769753),(1411,1085478024068276377),(1415,1139531116543770772),(1421,1720444884228038715),(1422,9224241334949502181530),(1425,991282),(1433,210015244525627),(1438,4464440851152175808532),(1440,23891632173),(1441,16980598910),(1444,10330505466592283009044),(1446,29319144575492042384416788),(1447,486439342995742740),(1448,186922681573396),(1451,195720653889581),(1454,1531277205324767261),(1455,23891681387),(1456,508967237944999981),(1464,139102248345788),(1465,16711688375),(1466,8121057383),(1475,1612358493171146825),(1479,4612235519711582486576),(1486,2523191),(1495,1261054627055607816),(1499,136903694753961),(1506,1711437685778554909),(1519,210015244755038),(1523,563016480384589849),(1537,153933305774087),(1541,991287),(1545,8389492828),(1551,9924807708507631837218),(1554,186923151433748),(1555,3547191),(1556,225206372399366164),(1560,66526158184473),(1564,227057338966066),(1588,1333105624627855385),(1592,196819964190787),(1595,10330361344806667583505),(1599,1333091880732401669),(1601,1333095729492992035),(1602,23891640355),(1610,1396148323769114649),(1621,4685981958108927680553),(1624,1396172513025007641),(1629,195721459195949),(1634,1720444884832075873),(1635,68727664943207),(1636,68727664820269),(1640,208915733127281),(1642,508963386433052713),(1646,8117540287063797629128),(1652,136903694753975),(1677,1585336894333091920),(1681,139102919499964),(1687,136905707823257),(1694,1878068121400156210),(1700,116558433329173),(1701,34155733495848673559027785),(1709,136903694672025),(1712,563017031214563376),(1715,2576145827663652890332513010057222),(1716,1121531561441304760),(1719,5704851481),(1723,195721459277927),(1724,23893278828),(1738,208915598680155),(1740,6912663593),(1752,3375225),(1755,23893278788),(1761,66526963736605),(1762,208927879831644),(1764,25502392427),(1765,20669734931),(1767,75566940577960761782386870),(1768,16845856892),(1783,16711614590),(1786,905332389906620425),(1787,76473634758007105168793752),(1790,12987512183940916576288),(1797,229256563884124),(1800,12483289211),(1801,572019281995890733),(1805,16712130686),(1806,195719647010821),(1807,12101573075742717714500),(1809,27649654852),(1815,139104126631980),(1816,1121506819946389657),(1817,169337273163801),(1824,53332018610205),(1827,208915598680141),(1838,436889298781052953),(1839,119857371897885),(1846,195721459277892),(1850,69827377963105),(1867,62129319591981),(1868,62129319632941),(1869,508967237945139245),(1870,7248601138),(1873,8117414157133011845148),(1878,572025880273756189),(1883,117108257234972),(1894,34156213174254880596557897),(1898,139103053717532),(1901,136901412847718),(1903,16845856894),(1906,1135023662652006425),(1920,905319193217540233),(1924,1121531560635736217),(1930,83418980732527781374738439),(1931,139104396091436),(1934,69827109331003),(1935,227057674756163),(1942,186923486978077),(1955,572023680042541129),(1961,1540300898059304982),(1970,900789752046608481),(1971,572023680042516553),(1974,195719982653513)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2296210 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d1442a8c0b0111 0x202442b89b30ace 0x2954132824f0006 0xa5c13f8f148007) (w 0x72435f828f0786 0x233415d8b04800b 0x27345ce8005121a 0x1f9c3ee89f714ce)) (q (w 0x26cc21482650c1e 0x1e52a814b0006 0x2024011c6390c1d 0x52c00180070852) (w 0x89c0434003805a 0x341f58002800f 0x18400588fb0032 0x181c284400391f6))) (q (q (w 0x12e46978926805b 0x1e75b80068073 0x1c6e787590301 0x196c2c782391d6e) (w 0x1e17b8b431daa 0x19aa043cb430cad 0x110a044ce1b1a5e 0x27e58787cb0a2e)) (q (w 0x12e4003855107ad 0x27c1ad85290a3a 0x196c53385670b1e 0x3b5411c8eb70fba) (w 0x2d0c006805d0c22 0x224493843105ee 0xe47d80030032 0x1e4938e1b1a5d)))) (q (q (q (w 0xc4d980611516 0xe47d8019001a 0x412044c14711f5 0x5fc0218465031e) (w 0x24ec04d83a50512 0xb1c5108a1911be 0x27dc01340ab924e 0x10c23287f9020a)) (q (w 0x15e446f88d10876 0x27ba013c2c7087e 0x9c1448317005a 0x171c76f80ab02c2) (w 0x10fc70d82470af2 0x237a016c927058e 0x28ec236815b01ee 0x1840b38927005a))) (q (q (w 0xc044883511f6 0xfa016c019001a 0xc842e2893b08ca 0xa2418b89ef02fe) (w 0x15e40558161004e 0xb1c21f8e1b048e 0x23ec030883502ce 0x640068089124e)) (q (w 0x9e001802d05f2 0x189c10283f70ba9 0x331c184870d0f8e 0x24343d487a30b42) (w 0xa9c5ab8e9b1276 0x91c2bc854d1e12 0xefc1d7885a805b 0x9c016886910a6))))) (q (q (q (q (w 0x18404489271c36 0x23ec0018019001a 0x124447a40278296 0x237c15d81cb130e) (w 0x48c42382451816 0x9c47d858d0852 0x18fc00c800d0006 0x9e006802711f6)) (q (w 0x18454580070031 0x27a00cc8fb000f 0x19542c8858b0442 0x17476a8eb71686) (w 0x182400c8027001a 0x19ac47d80190006 0x66190839a8007 0x3400189b3000d))) (q (q (w 0x183c6e186388007 0xe00188fa800f 0x193a013c58301c9 0xb04381834304da) (w 0x2c1c001402d8cc6 0x295454c8ac4807f 0x98407c403f807e 0xc3402ec347022e)) (q (w 0x27dc5ce816d11ba 0xadc02e40898f52 0x52c3318135061a 0x17652a8003007e) (w 0x2374055ce1b072d 0x28fc21d889c8173 0x2352061c8a5114e 0x1c8c49340d7947e)))) (q (q (q (w 0xc02e8a9901bb 0x9cc07c80f480bb 0x37e15b830d06aa 0xc643648b4305f9) (w 0x25ac2bd80df0b76 0x366403983390e46 0x2ac45240e588d2 0x1b242cf8b608157)) (q (w 0x2e439189711686 0x12ac055824319aa 0x3945ab87a30fe6 0x39601f88968173) (w 0x8a07bc5bb01bd 0x2d0c36480f7107e 0xc6417e402386fe 0x37e19c80df0af6))) (q (q (w 0x8c06f883f000d 0x1b0c05c837f1b86 0xc01f805d01ca 0x17405c8a99001a) (w 0x1e01f8003001a 0x28ec3d187f31325 0x25c417385831976 0x27a2011c02d0c9e)) (q (w 0x176452803f9c36 0x25c205cc003005a 0x15e421d893b03d6 0xb045ab87a30fe6) (w 0x24e43d9897081cb 0x8c11887b281f3 0x1e8c3e3893912e2 0x5741a3402396ae)))))) (q (q (q (q (q (w 0x1ecc4c982311476 0x8c51f893112b2 0x1f1c3f9857901ca 0xb043318b570f46) (w 0xc00680b90186 0x1e8c3f98579000e 0x1ad43df402396ae 0x2e61bb8e1f065a)) (q (w 0x1c49c851d001a 0x30e28e87ab003e 0x30c51f80b91261 0x1eac00f8007001a) (w 0x249a05cc0030a3a 0x2d405080b901ae 0x28ec06580fd0a46 0x1d543cf806d04ba))) (q (q (w 0x8c5ab87a30f4e 0xc02e80030296 0x25c45ae86ae80bb 0x8c255805d1276) (w 0x1e9c3d187730fe6 0xc006814b16ae 0xfc0014023800e 0x2e607b86c880bb)) (q (w 0x1e8c46e87c70e8d 0x2d5c1218cd507f2 0x1741bc89390af2 0x1c001800d1686) (w 0x22465d40c38046 0x2260ea896b12e2 0x20d44b6849700f1 0x304a03cc045147e)))) (q (q (q (w 0x2242c18663093e 0x226262807912e2 0x1e8c3e3803f01f1 0x30c0448b570486) (w 0x1c001800d0046 0x8c605862c8047 0x2e4447403f8006 0x29545a18c0b007e)) (q (w 0x2e201fc0230006 0xee434140899686 0x24da05cc00316ea 0x1b24044859f0282) (w 0xc003851d0172 0x8c01f81d51686 0x237a01fc0231532 0xb9c60588c9037e))) (q (q (w 0x237a044c06d0cda 0x1b40448c0b004e 0x9c09188a6804f 0xb9c2bd402794aa) (w 0x237c47a896d01be 0x27dc380838315fa 0x2aec3ed87e70f56 0x7542e2893b0c1a)) (q (w 0x8c01f8a99004e 0x1e0038003001a 0x29c011c0fd1475 0x17fc0aa86f4804f) (w 0x5741738319068a 0x81c493403f9dbe 0xd040aa81708113 0xb9c3a985ff0686))))) (q (q (q (q (w 0xa05ccedf02ba 0x1d4c2aa40898112 0xba401340c38d92 0x2d0c061810f0e06) (w 0xc0228007109e 0x1ea44fb88a51c36 0x9e044846916ae 0x15e4013824f114d)) (q (w 0x1022013c08908d2 0x28ec36482890a4a 0x171c66a846d11ba 0x3a72044cb4306f2) (w 0x159c36487530196 0x11470d8087021e 0xc01387030112 0x2d5c1bc40899686))) (q (q (w 0x219c1af871d1346 0x122427381288187 0x161453c86551476 0x268c5a0852b0ace) (w 0x1c5c38f871d0d2e 0x10041af8173014e 0x11428e886504d6 0x27dc1af8a8a81af)) (q (w 0x30c06b8b570f52 0xc0068b430112 0x25c2044c027000e 0x17144b640c38b8a) (w 0x167c39640d7808a 0x11b451d8edf0ea6 0x35c5ab87a30f8e 0x9c04480c31c36)))) (q (q (q (w 0x11c1e140278006 0x27dc5338297003e 0x1f6c3f387dd0f56 0xc9454586130506) (w 0xc00380270a3a 0x2a40518440808f 0x151424140898932 0xfc2fa87d505b6)) (q (w 0x28e0ae8edf05ce 0x45c09a81151639 0xd7c4b682e70146 0x27dc57e88f51dbe) (w 0x171443486130fce 0x3401380471532 0xf52003c0070006 0x9e1a08349032a))) (q (q (w 0x43c18888290c01 0x229416283430cb2 0x343318703005a 0xc3378b430972) (w 0xb144524047800e 0x19c3db40a38582 0x19ec38b87331372 0x19e13d828f027a)) (q (w 0x227201cc0070071 0x2ac51f88990cbe 0x3413d8039114a 0x5c201cc003008e) (w 0xf743a9834304ea 0x28ec0ae825d05d2 0x2d0c25c80a30072 0xe600380030cde))))))) (q (q (q (q (q (q (w 0x18042f4831109dd 0x1c0c043810f084e 0x19bc5a184b9001a 0x5ea023c0070006) (w 0x2ae0ae82e90192 0x3415c809d111d 0xc0038539109e 0xe402389270c32)) (q (w 0x249a01cc0070972 0x27600380030a72 0x11a44538579049d 0x131201cc039013a) (w 0x2944d5407980f2 0xfd4415893100a2 0x148400883f907fa 0x33245378b8f06a6))) (q (q (w 0x90c00586290f06 0x2e451d80790af2 0x249c1628a3f0e46 0x1c25c8003001a) (w 0xba008c0470072 0x249409384290056 0xbe2c188671086 0x1ab44b585590055)) (q (w 0xbc51d8edf02ba 0x2494421897110ce 0x325460f402b8972 0x9040f8856d00a2) (w 0xf1425e84030c56 0x268c64282050406 0x1c7438489b90d2a 0x21a457e867b0e2e)))) (q (q (q (w 0xbe121857903aa 0x4401580d70a9e 0x340038039008e 0x152c0fb40518006) (w 0xfe437e850e80f3 0x21a403c893b0d72 0x35c2bc83eb0486 0x17fc15c859f09ae)) (q (w 0x3b7c0ae80b90ea6 0x4401580511476 0x12e4001800d008e 0x2aa008c039000e) (w 0x1c001866f1686 0x11e022805a8057 0xc00384b913d1 0x3cb441a4051924e))) (q (q (w 0x131438f854b0ee6 0x16e1858e5d06be 0x1a54201801d01b1 0x9ec38b871d1872) (w 0x279c0158a3b025e 0x15e433d813d0e12 0xe4003800d00b6 0xae02889270022)) (q (w 0x1464ac86311261 0x126405a8b4f1275 0x11c2bc805100e2 0x340708a3f0e46) (w 0x1460228003064a 0x25646428b410111 0x1c742a587731346 0xd7c025893b0e3e))))) (q (q (q (q (w 0x21a402782051cba 0x12ac38488471252 0x90c2bc867d0cf6 0x249c015805101ae) (w 0x1c00680390022 0xc3378608800f 0x17140054007800e 0x3b7c3a94007800e)) (q (w 0x25c4022896c8023 0x249c16180268057 0x1c0d5889704c6 0x1ac00140398006) (w 0x12ec41a4051800e 0x249c1068ad11516 0x2a2c539883480b7 0x144493820d15a2))) (q (q (w 0x1ae0038003001a 0xb6001802d112d 0x1ce2038cc311515 0x2d0c03888530836) (w 0xeac30987dd1336 0x1c44b88350356 0x1762016c02d0006 0x3c5c3c48ad10652)) (q (w 0x1c600180070126 0x299c03cc4e115f5 0x1c452a860d0fba 0x1c6001802d1686) (w 0x2265a180070121 0x3a8c02982090e5d 0x1e82048c1ab0cba 0x96c03d81d9027e)))) (q (q (q (w 0xd142cf84d70462 0x48203dc5e90bfe 0x12dc5a1809d82ba 0xc00380910996) (w 0x24403d8ad08123 0x13dc04d80a502d2 0x6ac0b28719025a 0x12e45a18003000e)) (q (w 0x1f9c38087db1372 0x1f943cc87dd14ce 0x3430687e30dda 0xc00380930cc6) (w 0xb40388089106a 0x2a2c1418834805b 0x98c327402d805a 0x6ac06640718356))) (q (q (w 0x1ac016800a8113 0x1ff40cd83d4805b 0x28c44b806b889e 0x2682048c0070006) (w 0x2372055c0b50c0a 0xc003809300ba 0x2ac02e89568187 0x234202ec0910186)) (q (w 0x23741cb84e1169e 0x2d424c83b7035a 0x12e40498b43064a 0x3402e88350cde) (w 0x1760018007005a 0x20d2035c2c100d5 0xb402e800d1b86 0x1c744d1807880bb)))))) (q (q (q (q (q (w 0x1e66a48b431342 0x52a048c4790c39 0x133a03ccad100f2 0xeac03c40918122) (w 0x249a03cc473112e 0x2ae44b84b913b6 0x19cc0ba82b90225 0x30e1868927057a)) (q (w 0x219a03cc0790155 0x1962055c8dd0976 0x21c2cb858f0122 0x2465a180451c36) (w 0x3ac27d83751be9 0x1eb436587950a76 0x24e41ad859f09ae 0x22bc3648673060e))) (q (q (w 0x219c05581731ade 0x11cc5a1851d0122 0x12646a480070006 0x32c7204091801a) (w 0x133c23c85ff02ba 0x3404385970cb2 0x12e400384731686 0x24406180030122)) (q (w 0x1c00184731686 0xc0168079106a 0x4b203cc05d000e 0x1e4016805d1a92) (w 0x1e6391893a80bb 0x274c38f877316ba 0x25c422a80879476 0x2aac46f4091816a)))) (q (q (q (w 0x2466e180908157 0x2dcc434818711bd 0x3424c800312e2 0x25640488dc312b2) (w 0xc006802d00ba 0xd5403d402d800e 0x2c405084b902ea 0x57438087990dda)) (q (w 0x1f943f18aab16ea 0x225c30682f50fce 0x24c035892715a2 0x12242d1800d147e) (w 0x195c71785670cb2 0xc2398b430696 0x2743fe405d800e 0x11cc5a183ab0586))) (q (q (w 0x2d3444b406b9c36 0x2a3c487827700d6 0x8840f38e1b00d2 0x11cc6918239014e) (w 0x1a65a185a30dae 0x135c33983ed15a1 0x2f403489270d82 0x168c244805d1516)) (q (w 0x345a184730cb2 0x14aa02ec0070006 0x299c34a86eb08ce 0x32c428e87250e52) (w 0xb402e800a80d3 0x9c331875a805b 0x213c161886680bb 0x98c427406b8146))))) (q (q (q (q (w 0x1ee0d5805d004e 0x6e42cf85f50021 0xd1411882670b9e 0x225a008c15d0356) (w 0x6e2048c0030582 0xfc25485f5032a 0x4aa04ec15d0356 0x2a2a05ec15d0356)) (q (w 0xc03d80918122 0x2b7c006407b800e 0x42412940c3805a 0xc941ea82d300de) (w 0x175c0b08dfc80df 0x17342cf806f068e 0x24c41fc8d61042e 0x249c51f8ac31066))) (q (q (w 0x1fd437687ed0db6 0x15d432987f70f32 0x1c131800d093e 0x9ec01686290006) (w 0x397c1d6820e80df 0xd540c481fb05b2 0x28ec0ae86890f02 0x1c001826300de)) (q (w 0x1be2e3802d0c8e 0x52c0378a411149 0x1be061800300d6 0x1ac0378def10cd) (w 0x262037c07b0006 0x28ea061c8571012 0xc0068481100a 0x244061802d000e)))) (q (q (q (w 0x1be016807b00de 0x2a2c00182c5124d 0x249c51f804680f7 0x11e0288003064a) (w 0x11e02383eb0059 0x386c18580b90d39 0x20442d405190ce 0x2d7c7368c8508b2)) (q (w 0x1fcc05087a30c36 0x16d443087570f32 0x127c01086e30ca6 0xc2c70d857500a2) (w 0x1ec023880910ce 0x11e0168003001a 0x183c56884ff0079 0x1bc0238003056e))) (q (q (w 0x8ec2d985cc807b 0x4c1b6851907f2 0x1df414987bb0e92 0x123424d85eb0ec2) (w 0x35dc5af84f70a56 0x1b142ba8e6d1016 0x299c3f389f7007a 0x1f8c37687dd139a)) (q (w 0x1bc023800d0c1e 0x172009ca8b005a 0x1e24013403d8356 0xf454540518356) (w 0xf424f8dc4807b 0x1f9c3ee89f7139a 0x3402380130c1e 0x4e01680070006)))))))) (q (q (q (q (q (q (q (w 0x9a01ec2b9124d 0x9e0d5831104b6 0xd0c0c2825b0681 0x77a013c1ab004e) (w 0x1dfc0be803100ee 0x2b443b08c951116 0xae46ca8dc91c8e 0x1b4434a87f3124e)) (q (w 0x1c7c38e89951372 0xb40068afd0e2e 0x9ac00980390006 0x1e2401f40318802) (w 0x107c166896b0672 0x4c07080311476 0xe40ea80070006 0x59424d81fe8063))) (q (q (w 0x1f144dc89f71c16 0xe62ba87c30f9a 0xe4008833d0179 0x153c51d89270572) (w 0xc00680310aea 0x9c009802d000e 0x2322008c0070006 0xd140ae830d06e6)) (q (w 0x28ea013c7890356 0x1e2430580e1013a 0xad431288908063 0x65407a85bb0062) (w 0x295457e8027030a 0x9e30887e713ee 0x1e2447982890371 0xc3407f403184ce)))) (q (q (q (w 0xfc51d40398062 0x2f4479403f8672 0x2bf40188039007e 0x38401381d5059a) (w 0x18443f389f70c16 0x44001800703c2 0x2952013c02d0026 0x44013805103c2)) (q (w 0x4601680070006 0x223a013cbe70295 0x1a2416e40318586 0x28ec13b8edf02ba) (w 0x49408389d70522 0x194c3fc89f70dba 0x5cc24f80270aea 0x1c0168011014e))) (q (q (w 0xe009800d0006 0x1e20c82b91ad1 0x122447182ef0cb9 0xfc420d8d1b0b12) (w 0xd6c47e80430032 0x299c3cc80971eda 0x159c3ed87dd0fca 0x224c28e8b750c1a)) (q (w 0x1952006c00306ae 0x3adc5ba85670992 0x242c00688351daa 0x15aa006c003001e) (w 0x1b415b88a70e06 0x295400681350cc6 0x302c2a488ca801b 0x46001800f1126))))) (q (q (q (q (w 0x18443f389f70d3d 0x2954008866f114e 0xa006c14b001a 0xa0c54540118d1a) (w 0x9e05783868027 0x1c0c32e8ed51069 0x4c5ba85670016 0x360a5800d0022)) (q (w 0x229c40d898711e9 0x302c008866f15a2 0x360068a550296 0x40a016c7030af5) (w 0x8c408b8a97035e 0x23d41738301067e 0xe615b8663005a 0x24dc780808f0031))) (q (q (w 0x4547a3821d01ea 0xc043738b1d067e 0x25b447987030c76 0x198c56882b70072) (w 0x27dc57e84ff0022 0x2aec1ad860d0fce 0x7c31c40198006 0xfe28e87db0f56)) (q (w 0x8cc1478a3915cd 0x21a4120803f0d72 0x27dc50780130bf6 0x7c5a087e70e02) (w 0x161428e87db0f56 0x18343ee8a6715f6 0x440018abb069a 0xe403a40198032)))) (q (q (q (w 0x18343f389f715fa 0x6bc38a40398022 0xadc18085f3067e 0x23cc3818c0b15a2) (w 0x44331803912da 0x18343f389f715fa 0x205c3c940398032 0x38c013403f84f2)) (q (w 0x24a44348639015e 0xe4008866f108e 0x1f744cd8a671682 0x9e30687e713ee) (w 0x1dfc64289050539 0x104119816b038a 0xc0401386b918d2 0xfc56887850512))) (q (q (w 0x24a443488f50482 0x283c4dc866f108e 0x299c380869b0fb6 0x1f9c4fb8afd0fba) (w 0x4400c80030c1a 0x166a00cca550072 0x34a013c4050ece 0x48c0a5800d0032)) (q (w 0x6540c1400d8296 0x1bc200cc3410692 0xa1406381c301d2 0xfe48081b08073) (w 0x161401f801b1ea5 0x179c2f6827d069a 0xa5c6db8b411af2 0x283c4fb8a67051e)))))) (q (q (q (q (q (w 0x1f6c3f387dd0eee 0x340a580030c1e 0xa006c5c501a6 0x654080401b88fe) (w 0x179201fc3490682 0x23ea020c199063e 0xc02b804381ba 0xc11b800c808f)) (q (w 0x11e0238a8a80a3 0x14e4447803d0c31 0x1be4ed889c80bb 0xa2c3c585e30f61) (w 0x1d645c852b079a 0x1cb43c5821b0ddd 0x1bb445c8403190a 0x1c743b986951346))) (q (q (w 0x1d203bc5790e3e 0x1dcc4d186ed02ca 0xd344dc8a0f0da2 0x7cc38b871f0e3a) (w 0x342bc82991342 0xc203ac0af0006 0x106402e4031807a 0x249c02b88fb00a2)) (q (w 0x176023800300ea 0x300c45c8d670e59 0x1dcc3e384e313f2 0x1e9c3d18a0f0d36) (w 0x17ac295879f0f52 0xd9c03b82930bce 0x17423d88af069a 0x11c2bc80af00ea)))) (q (q (q (w 0x11e41a800d0006 0x249c00682370a95 0x4ea02ec0470006 0x9c28d407587be) (w 0x171c38187df0c96 0x9e22f8199001a 0x23ec2bc8ce90929 0x229c121800300ae)) (q (w 0x23ec3958553001a 0x9c22f800300ae 0x15c47d805d124e 0x1c0c38d40278006) (w 0x9e2e2802680bb 0x3203bcd3d0ffd 0x2654216407b9d32 0x58c1d1814c8103))) (q (q (w 0xe9c01d80d10222 0x1c1c35189a900be 0x2d0400d81f90e0a 0x26e434a89a303be) (w 0x1c5c38e81b70366 0x9e4614813d0c6a 0x279c0278733173a 0x1c24102804b0406)) (q (w 0x342bc82430102 0x13c641867e8037 0x2c405087090d2a 0x6c33d86350e3a) (w 0x90c2bc8b9d04f2 0x3bc037403b801a 0x9e46a482950e3e 0x1443918419004e))))) (q (q (q (q (w 0x249c001805711f6 0x17c018861880bf 0x15c47d80510832 0x225a02fc9270006) (w 0x15c47d805f0e56 0x1da202fc9270006 0xa541ff804b0fb2 0x2d402789e7040a)) (q (w 0x356c46a404b8486 0x17441af804b1516 0x1c343e3801f18e2 0x1ea43d187ab13ee) (w 0x147457d89bf0f3e 0x9c1bf85790b4a 0xc006805f0486 0x154c493804708be))) (q (q (w 0x225a00fc927008e 0x7c4938459176e 0x9e001805711f6 0x11e001847b0019) (w 0x11c00f854b124d 0xe416a401f804e 0x14ac3d883650a42 0x13cc10b84210a62)) (q (w 0x20044dc86d11346 0x1c7c38e87970f8e 0xa3c33d813d0e2e 0xc70982790af2) (w 0x46a013c00d07f2 0x1d201ccacd146a 0x1ec29c404796e2 0xc02b88fb1132)))) (q (q (q (w 0x213a025c927003e 0x171c4ed889d0322 0xfe470984191476 0x23ec0358927001a) (w 0x176a027c00300ae 0x52412a82d3120a 0x1b6c50780a5016e 0x2564496879f05ae)) (q (w 0x3413c8027009e 0x12c0018a3b0c5e 0x9c4ed8894804f 0x12c1fc8e130832) (w 0xc02b88fb001a 0x1440794027924e 0x7c49388990586 0x13e001805711f6))) (q (q (w 0x171c31d81e902f5 0x15c47d82e7001a 0x204401340518006 0x106400589db00a2) (w 0x249c02783f91c26 0x34001805711f6 0x12c32f806e804f 0x23ec013807b0832)) (q (w 0x9e4493800300ae 0x2bec0578a88804f 0x24c40af85391516 0x166a025c2791132) (w 0x1a1432c8637008e 0x6643ef87030c96 0x15c47d800d0b8e 0x23444e40478006))))))) (q (q (q (q (q (q (w 0xa3c20c89db0e3a 0x249c02582791d2e 0xc02b88fb003e 0x32025c00d0af2) (w 0x12a028c003170e 0x8c400c4027804e 0x24b43d187c70baa 0x384c29c889d111e)) (q (w 0x15e4027870307f2 0x23ec00680270062 0x66493800300ae 0x14e405a814f0045) (w 0x8e44c893111a2 0x22744968a7d16b9 0x8c1fc8e130a72 0x15c47d800d0032))) (q (q (w 0x9c493801f0006 0x10d457d40198016 0xc00685790063 0x14e4212889c8097) (w 0x3402380230096 0x15c47d8927003e 0x1eac02840238006 0x237c49685470f3e)) (q (w 0x8c4ac88a71276 0x7c49380270032 0x20043334019801a 0x15e426f867b027a) (w 0x1fa011c003001a 0xfc40b782490066 0x226440880670092 0x1c5c3998c3909f2)))) (q (q (q (w 0x4f451d84190a72 0xba417980250cf6 0x15e41008aff008e 0x23ec493801f001a) (w 0x9613c800300ae 0x15e449d80310a25 0x249c00f8003001a 0x14e4012888e804f)) (q (w 0xba40538a3b01fa 0x33a40138201008e 0x28fc01182e31516 0x15c47d800d0032) (w 0x662e289270006 0x24c402380b50035 0x7c49d882b121a 0x2a2a00dc0230032))) (q (q (w 0x11c2c380258b56 0xc02b88fb001a 0x9e0118019124e 0x25644968c270f51) (w 0x6e006801b004e 0x20ac486803b008d 0x8c00c801f1276 0x2682018c01b0852)) (q (w 0x261404182e70b5e 0xbc37d851b1476 0x161c35c8199063e 0xb8c5458031004e) (w 0x171c66a801b147e 0x3400c8243003e 0x15c47d89270046 0x11dc062401b8006))))) (q (q (q (q (w 0x1c7c6fb87731476 0x254545835f0e2e 0x234402382b90c06 0x24ec415890d1262) (w 0x64121801f0af2 0x23ec4938023001a 0x6600d800300ae 0x640138ee50049)) (q (w 0x15c47d89270046 0x9c46f40198006 0x641718ce911a2 0x23ec4938023003e) (w 0xfac00d800300ae 0x1c3c0064019801a 0x38c4493400d8032 0xcac47d800d04c6))) (q (q (w 0x115470840198006 0x6449c893b0892 0xc19588fb0296 0x2b0c4984019801a) (w 0xcac021401b92ae 0x3cc49c401f8006 0x28c00d8019003e 0x66001832b11f6)) (q (w 0x6445287231131 0x66001832b11f6 0x11cc22486210cad 0x159c005800d0006) (w 0x107c1fc85a51d9a 0xc19588fb124e 0x34ba00dc8350032 0x6e00d89270832)))) (q (q (q (w 0x266c35d852716a1 0xe46a587ff0916 0x18bc20d84df1666 0x11540498a3b0196) (w 0x2044453889d06c2 0x6400d8469114a 0x34001832b11f6 0x15d41c780028033)) (q (w 0x64493841f106a 0x2a2c0148bae8033 0x2c6c403869b03da 0xc131803f1476) (w 0x34227816108e6 0x98c0e9401b8586 0x34227808500ca 0xc1c3ff401f8586))) (q (q (w 0x12640a78a3b1636 0x6c6a4811f003e 0x343fe844f02a6 0xc19588fb0586) (w 0x27fc001401b906a 0xc3178cc4803f 0x1474317827b00ee 0x1bd2011c0030b4a)) (q (w 0xc4c55a840f02a2 0x180c0118a3b074a 0x6ac161801f11be 0x7e43488fb001a) (w 0x21a400f81730729 0xcac00c801b12b2 0x14e44938003083e 0x249c001832b11f6)))))) (q (q (q (q (q (w 0x38cc0d54019912e 0xdcc568881f038e 0x3430887e713ee 0x107c4938a551516) (w 0x740de879c8037 0x26344e285010ade 0x18b455580b101f6 0xc0388a3b0a3a)) (q (w 0x34240806d0196 0x23340da401f8582 0x6ec1bd83f28047 0x36c44dc8a0f14c6) (w 0x28ec036801f0046 0x3403882c10902 0x67c111401f8006 0x7c49340238582))) (q (q (w 0x34c20f801b0046 0x7e335801b94aa 0x7410d899f0fd1 0x4c41ce81410fce) (w 0xc48786131ece 0x20e2011c29901c2 0x72c2ae82af01da 0x23ec01187850b6e)) (q (w 0x994069837b03ae 0xc00d847114aa 0xaec0068457083e 0x295415d82df003e) (w 0x102a011c01f001a 0xbac0654025843e 0x206404c8b23004a 0x111c012c00d119a)))) (q (q (q (w 0x9e001860f0fb6 0x283c3db80ad0821 0x9c0128db11372 0x11c4069800306f6) (w 0x7c20f80030036 0x295400f810d0046 0x7e0f0801b912e 0x249c011c6030605)) (q (w 0x4bc1f78926804b 0xc66887f913ee 0x7c47d800d0036 0x2bfc3428554803f) (w 0x3400584730b32 0xc7c2d88ea2804f 0x1f9c4fb80268053 0xf6404f40278c1a))) (q (q (w 0x2bfc75180550052 0xa600682f70b4e 0xbe00f802711f5 0xfbc34485ad12e1) (w 0x14e454882e08063 0xc4b8893b11be 0x249a018c00d0062 0x11cc0f185f10ed6)) (q (w 0xbc47d80250062 0x10c400d800d003e 0x6c0f08026803f 0x7c0af8025924e) (w 0xc20388fa803f 0x6c00f80110aea 0x7c3958024803f 0x65a013c011004b))))) (q (q (q (q (w 0xc2ba84530d66 0x1d3c00f801b004e 0x6e44b8003004a 0x7e2fb864504a1) (w 0x1a2455585ad11bd 0x9600682f5014e 0x2a013c09b0ac9 0x940cc80270052)) (q (w 0x8ec3cd40259516 0x9e35c8b3d1c3a 0x9f401385ad1275 0x1a241498c770bd6) (w 0x1a6c00682f5014e 0x13dc3f389f70e02 0x6c30787dd14ce 0x164c1598c68804f))) (q (q (w 0x55c49d87cb0306 0x4e401483d900a6 0x66414b809b1d46 0x94013831f0356) (w 0x1c044fb8a8b001a 0x6c001860f0fce 0x31fc2e58664804f 0x14ac29685770cfe)) (q (w 0x211c2f385eb04fa 0xbd405386cf0526 0x1c043ed8a0f0852 0x27dc6e587dd14ce) (w 0x6c001860f0fce 0x174005402986fe 0x9e54580270052 0x387410a87d904ad)))) (q (q (q (w 0x3435c8c691692 0xd343f387010d36 0x1f7453385eb0a5a 0xbe2a089368053) (w 0x744fb80290525 0xa63f3870118d2 0x3a8c02981830231 0xc7c0d581990063)) (q (w 0x8c4014809b014e 0x1c04012802f0d72 0x6c006860d0fce 0x1c6a012c0271516) (w 0x94055802f88e6 0xce54580a7001a 0xc041168dd10e25 0x25b401982f50d12))) (q (q (w 0x94013800d005e 0x94017896d0082 0x6c2012c00d004e 0xd34053827d1012) (w 0xa5c14784931b92 0x23c2013c14501f6 0x7740cc81ab0c16 0xc7c57e800d07d6)) (q (w 0x1f7453389cd004e 0x75430787e713ee 0x462017c01b004a 0xe600680338602) (w 0x23a4014809b0061 0x6640d5801b0072 0xa618f800d03ba 0xbc014803310a9))))))))) (q (q (q (q (q (q (q (w 0x2bf400683eb03ba 0x299c4e68027063e 0x183c3f389f70fba 0x10452a4029804a) (w 0x27341f580270052 0x1f9c3ee89f714ce 0x2a012c0250c1e 0x2bfc45440278b5a)) (q (w 0x10f41ed8cdc8053 0xeec02683ca805f 0x2ec2bb83690782 0x222c06381b30012) (w 0x343728a630502 0x265af80030c5e 0x1a242d680591275 0x2a2c00d800d15a2))) (q (q (w 0x28ec0d480088063 0x1b6c4d181650062 0x1c5c38e89f71372 0xc56889a104f2) (w 0xc654580a70036 0xa64b684730051 0xc7c0cc81e7005d 0xa401182e30062)) (q (w 0x340128927008a 0xbc0348552805f 0x8c5688a8b0036 0x9449380450052) (w 0xc61f5802f801a 0xce166822912d5 0x25ec07381430895 0x1c7c368800d18ee)))) (q (q (q (w 0x76c10a80a7052e 0xa5c38e869503be 0xc2c26280a7006e 0x9419280310802) (w 0x107c01940398036 0x340d5801b03aa 0xce01280310072 0x1a543f9859d03bd)) (q (w 0x1c5c38e8995141e 0xcc51d8afd054a 0x9ac001802f00e6 0xc418584c5006e) (w 0x247a017c01b004a 0xc040c184130266 0x8344b58789068a 0x6ac0cc8031005e))) (q (q (w 0x940068039063e 0xc2c2378072805f 0x14ea019c0250062 0x11142cf80f1017e) (w 0x14b42b3835b0bba 0x13942f2851d15f6 0x12bc206845303aa 0x1eac2298789081a)) (q (w 0xa5c38e89a30e2e 0xc400d830b014e 0xde012800d005e 0xc401b802312d5) (w 0x1ca011c0250066 0x25ac15e854b1b32 0x1040d581990062 0x34012802f0046))))) (q (q (q (q (w 0x1a24013401b8036 0x8e00683eb05ea 0x8c006845d0051 0x1f9c61380d48047) (w 0xbd2011c0230c1e 0x3400d819f0326 0x28fc49340238046 0x9e0808268804b)) (q (w 0x249a014c1a70175 0x1a4400d8a3f0046 0x4400dc01b08ae 0x8e00d88fa8023) (w 0x1f744e6896f0591 0x4600880030c1a 0x115c54584850045 0x10c401140118022))) (q (q (w 0x7e321801e8047 0xc7c0118eb71045 0xc00d874f0022 0x6e00186770023) (w 0xbd44d0819315a1 0x6c0cf800d016a 0x4c30787e713ee 0x462009c011106a)) (q (w 0x11ac104811d02b2 0x2943f88ea30272 0x21d414983670136 0x5940658c850a62) (w 0x1f7c32e80890ace 0x66400681ab0016 0x2d7c4fb87db1372 0x299c27b82831516)))) (q (q (q (w 0x4c30787dd0fce 0x8c0c9807c8047 0x183c3f382831516 0x34c0098199001a) (w 0x23ca017c1e10047 0x664006801515fa 0x183c3f389f70026 0x131a00ac02f0046)) (q (w 0x10445ef859f09ae 0x343c480270826 0x295400180130332 0x8c30787db141e) (w 0x20d400d8015005e 0x86401440138022 0x18bc00685710502 0x15dc2b4827b0006))) (q (q (w 0x6e2448c24802b 0x24ec00a845f026d 0xcac47d802b12e2 0x5600980030022) (w 0x54239801b0cb9 0x1b6c6b780a90ace 0x23ec13d862f1872 0x3400180110656)) (q (w 0x300c08582d2802b 0xdac28f827b0152 0x18d42958c8506ce 0x1b443b989a3002a) (w 0x1c7c38e86db1872 0x2a2c097827b0e2e 0x5651d80030c5e 0xc2c38f87730449)))))) (q (q (q (q (q (w 0x4c00a8021025e 0x6e0098926802b 0x3449383ef112d 0x44195801311f6) (w 0x22c0f240218006 0x1a2416687cf0dd2 0x9e2a9890e8047 0x75414c84bb0046)) (q (w 0x23ec00a80211ade 0x3400180110656 0xae439340219516 0x1a24010892715a2) (w 0x4c47d800d002a 0x4e00180110656 0x5613182c30691 0x225c6b784bb004d))) (q (q (w 0x6640d5801b002a 0x4419588fb0026 0x56545800d0006 0x5400d820d15a1) (w 0x4419588fb0026 0x6a009c00d0006 0xcac47d80130b56 0x4441a80030022)) (q (w 0x4401a80028023 0x24a446f886900f2 0xc19588fb108e 0x4421487750032) (w 0x11545454013924e 0x296c01a40159476 0x32ac5458543121e 0x9ec00887750032)))) (q (q (q (w 0x10a419588fb002a 0x6e00689270006 0x150c468871101b5 0x4442988190892) (w 0x249c00980150c5e 0x34214832b11f6 0x388a009c01b0006 0x4c1a683530352)) (q (w 0xcac47d8015059e 0x10a400689270006 0x75402d8eda8027 0xc19588fb001a) (w 0x64493801301c2 0x5600884290eea 0x5200cc7750015 0xcac47d8927041a))) (q (q (w 0x5600680030852 0x21c30181d100c5 0xc19588fb10d2 0x2d400884290eea) (w 0x4c0068927002a 0x23ec00680130182 0x12cc00184290656 0xc00a8499016a)) (q (w 0x249c0228a550022 0x7041b382b08027 0x2d7c4cd87e713ee 0x1f7453384f709b6) (w 0x4400980030c1a 0xc00b8012802b 0x5200bcad10022 0x27dc38c89e30a6e))))) (q (q (q (q (w 0x18343ee87e70e02 0x2a2c00b85330026 0xc214832b11f6 0x6e0598012802b) (w 0x52010c14f112d 0x5652a80130506 0xa0c00a802d1515 0x6c00b80130032)) (q (w 0xc214832b11f6 0x237451f88528027 0x9441a401591aa 0x5e09a8a8b0026) (w 0x5c545800d0111 0x66244801e802f 0x6e568832f002d 0x2c0018e750021))) (q (q (w 0xeca005c00b0722 0x8451d401f8c06 0x4478e800b0036 0x19a431c40218006) (w 0x4c52a85371316 0x1cdc30687e70e02 0x44005800d1daa 0x20d400b80210006)) (q (w 0x834493400b8026 0xd2c006800b0036 0xc007890a8017 0x6e00588fa802f) (w 0x860088a090005 0x273426980010009 0x1f9c3ee89f714ce 0x4c03080030c1e)))) (q (q (q (w 0x2c00b801b0022 0x2c0018017131a 0x600580030dfe 0x43088f1f0fb5) (w 0x44001800b0e9e 0x4433880028003 0x18c36340058002 0x4d40088003001a)) (q (w 0x64389400b800a 0x64c0b083550042 0x24ec17a845b0d12 0x1f944e68799178a) (w 0x347a3860d0fba 0x24c00880030002 0x4d4002800d0016 0x16009883511f6))) (q (q (w 0xc0008ead001d 0x249c002c0050022 0x2f1461387f88017 0x3e00180010022) (w 0xc00285ef0e9d 0x21a200bc00b0832 0x1d3c51f801113fe 0x140a00cc003000a)) (q (w 0x12244878173014e 0x443208a8b06c6 0x1d3c51f80570002 0x360068003000a) (w 0x397400e80090989 0x2a2c4dc86db1346 0x1c5c38e89f70ab6 0x152c006812f1476))))))) (q (q (q (w 0x5c0058a3f0032 0x40088279001e 0x2600180050e9e 0xc3a789db111d) (w 0x3600288dd0832 0x3424e854b11a1 0x206400a807311ba 0x400980110012)) (q (w 0x2600280030e9e 0x137c26a80cf07a5 0x2a2c00180110002 0x143a78a3f083e) (w 0x2b44004800b0006 0x225a004c013106a 0x143a78927003e 0x11647b2400d8006))) (q (q (w 0x3e00180110c36 0xf420f8603001a 0x14001874f124e 0x295420b849c801b) (w 0x28fc0038a8b121e 0x4008800b008a 0x3400280030e9e 0x3c52a40018012)) (q (w 0x2c02282b90c06 0xc002874f0002 0xd2c00988350012 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h18 h26 h28 h30 h31 h43 h44 h50 h52 h58 h59 h64 h66 h73 h81 h82 h113 h116 h122 h128
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2296210 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3883,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1076,Z2034,(R u121 Z3027 121)⟩,⟨⟨(R u71 Z363 71),Z3973,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u57 Z1248 57),(R u101 Z2316 101),Z3318⟩,⟨⟨Z596,Z4070,Z596,Z596⟩,Z1580,(R (R Z2460 u44 44) u64 64),Z3515⟩,⟨Z778,Z1819,(R u50 Z2770 50),Z3724⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3909,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1165 71),(R u57 (R u43 Z2076 43) 57),Z3105⟩,⟨⟨(R u26 Z446 26),Z3994,(R u26 Z446 26),(R u26 Z446 26)⟩,(R (R Z1365 u28 28) u59 59),Z2346,Z3352⟩,⟨⟨Z659,Z4095,Z659,Z659⟩,Z1600,(R u57 (R u50 Z2497 50) 57),Z3570⟩,⟨Z804,(R Z1870 u116 116),Z2807,Z3776⟩⟩,⟨⟨⟨Z186,Z3932,Z186,Z186⟩,Z1194,(R Z2167 u122 122),(R u121 Z3144 121)⟩,⟨⟨(R (R (R Z491 u66 66) u73 73) u90 90),Z4013,(R (R (R Z491 u66 66) u73 73) u90 90),(R (R (R Z491 u66 66) u73 73) u90 90)⟩,Z1437,Z2370,Z3420⟩,⟨⟨(R u7 Z707 7),Z4115,(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1654 u128 128),(R (R Z2619 u52 52) u59 59),Z3618⟩,⟨Z938,(R u37 Z1910 37),Z2855,Z3825⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3951,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1217,Z2267,Z3225⟩,⟨⟨Z546,Z4049,Z546,Z546⟩,Z1498,(R u43 Z2389 43),Z3469⟩,⟨⟨Z758,Z4150,Z758,Z758⟩,(R u50 Z1726 50),(R u101 Z2729 101),Z3668⟩,⟨Z1002,(R u37 (R u7 Z1962 7) 37),(R (R Z2911 u116 116) u128 128),Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3895,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1118,Z2051,(R u121 Z3040 121)⟩,⟨⟨(R u71 Z367 71),Z3978,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u121 Z1274 121),Z2329,Z3324⟩,⟨⟨Z602,Z4076,Z602,Z602⟩,Z1584,Z2466,Z3530⟩,⟨Z790,(R (R Z1839 u44 44) u52 52),Z2777,Z3746⟩⟩,⟨⟨⟨Z141,Z3914,Z141,Z141⟩,(R u71 Z1172 71),Z2117,(R u57 Z3112 57)⟩,⟨⟨Z453,Z3998,Z453,Z453⟩,Z1388,Z2351,Z3372⟩,⟨⟨(R Z678 u30 30),Z4099,(R Z678 u30 30),(R Z678 u30 30)⟩,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3577⟩,⟨(R u1 Z827 1),(R u101 Z1889 101),Z2815,Z3783⟩⟩,⟨⟨⟨Z261,Z3936,Z261,Z261⟩,Z1198,(R u43 Z2188 43),Z3166⟩,⟨⟨(R u43 Z497 43),Z4034,(R u43 Z497 43),(R u43 Z497 43)⟩,(R Z1441 u90 90),Z2374,Z3432⟩,⟨⟨(R u7 Z720 7),Z4125,(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1658 u128 128),(R (R Z2642 u113 113) u116 116),Z3635⟩,⟨Z950,(R u37 Z1914 37),Z2862,Z3829⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3958,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1223,(R Z2271 u107 107),(R (R (R Z3236 u31 31) u59 59) u64 64)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4053,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1530,Z2406,Z3477⟩,⟨⟨Z764,Z4160,Z764,Z764⟩,(R u50 Z1731 50),(R u50 Z2754 50),Z3691⟩,⟨(R (R Z1020 u82 82) u116 116),(R u101 (R u71 Z1988 71) 101),(R u57 Z2926 57),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3899,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1126,Z2056,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z386,Z3983,Z386,Z386⟩,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z2336,Z3331⟩,⟨⟨Z612,Z4083,Z612,Z612⟩,Z1589,Z2474,Z3547⟩,⟨Z796,Z1851,Z2793,Z3757⟩⟩,⟨⟨⟨Z158,Z3920,Z158,Z158⟩,Z1182,(R (R Z2138 u44 44) u58 58),(R u57 Z3123 57)⟩,⟨⟨(R u26 Z457 26),Z4003,(R u26 Z457 26),(R u26 Z457 26)⟩,Z1392,Z2358,Z3385⟩,⟨⟨Z690,Z4105,Z690,Z690⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R u50 (R Z2567 u18 18) 50) u52 52) u58 58),Z3591⟩,⟨Z918,(R u101 Z1895 101),Z2830,Z3789⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3941,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1202,(R (R (R u43 Z2195 43) u44 44) u59 59),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z505,Z4038,Z505,Z505⟩,(R (R Z1469 u30 30) u31 31),Z2378,Z3437⟩,⟨⟨(R u71 Z736 71),Z4133,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u37 (R u1 Z1677 1) 37),(R Z2646 u113 113),Z3652⟩,⟨(R Z966 u81 81),(R u101 Z1934 101),(R Z2882 u52 52),Z3835⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3963,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1227,(R u37 Z2285 37),Z3257⟩,⟨⟨Z583,Z4060,Z583,Z583⟩,Z1540,(R Z2434 u107 107),Z3501⟩,⟨⟨Z770,Z4165,Z770,Z770⟩,(R (R Z1761 u66 66) u114 114),(R u50 Z2760 50),Z3712⟩,⟨Z1025,Z2011,(R u121 Z2935 121),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3905,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1141 7),Z2064,(R (R (R Z3100 u116 116) u122 122) u128 128)⟩,⟨⟨Z410,Z3987,Z410,Z410⟩,Z1341,Z2342,Z3338⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z4089,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,Z1594,(R Z2486 u128 128),Z3564⟩,⟨Z800,Z1866,(R Z2800 u114 114),Z3762⟩⟩,⟨⟨⟨Z162,Z3926,Z162,Z162⟩,Z1187,(R (R Z2143 u44 44) u58 58),(R u121 Z3137 121)⟩,⟨⟨Z462,Z4007,Z462,Z462⟩,Z1427,Z2366,Z3394⟩,⟨⟨Z701,Z4111,Z701,Z701⟩,Z1637,Z2613,Z3614⟩,⟨Z924,(R u101 (R Z1904 u69 69) 101),Z2839,Z3816⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3947,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1210,Z2263,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z514,Z4045,Z514,Z514⟩,Z1494,(R u43 Z2383 43),Z3449⟩,⟨⟨(R u71 Z745 71),Z4138,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u101 (R u65 Z1703 65) 101),(R u37 Z2712 37),Z3661⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R u101 Z1938 101),(R (R Z2907 u116 116) u128 128),Z3854⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3967,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u57 (R u26 Z1239 26) 57),(R u101 Z2304 101),(R Z3261 u128 128)⟩,⟨⟨Z589,Z4065,Z589,Z589⟩,(R Z1548 u90 90),(R (R Z2456 u44 44) u64 64),Z3508⟩,⟨Z774,Z1788,(R u50 Z2766 50),Z3718⟩,⟨(R Z1049 u5 5),Z2028,(R u121 Z2941 121),Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3884,(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R Z1098 u18 18) u30 30),Z2035,(R u121 Z3029 121)⟩,⟨⟨(R u71 Z364 71),Z3975,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u57 Z1250 57),(R u101 Z2317 101),Z3319⟩,⟨⟨Z597,Z4072,Z597,Z597⟩,Z1581,(R (R Z2461 u44 44) u64 64),Z3519⟩,⟨Z780,Z1822,(R u50 Z2771 50),Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3910,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1167 71),(R u57 (R u43 Z2080 43) 57),(R u57 Z3106 57)⟩,⟨⟨Z447,Z3995,Z447,Z447⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2347,Z3353⟩,⟨⟨Z665,Z4096,Z665,Z665⟩,Z1605,(R u57 Z2499 57),Z3572⟩,⟨Z805,(R u37 Z1874 37),Z2808,Z3778⟩⟩,⟨⟨⟨Z187,Z3933,Z187,Z187⟩,Z1195,(R Z2168 u122 122),(R u121 Z3149 121)⟩,⟨⟨Z493,Z4014,Z493,Z493⟩,Z1438,Z2371,Z3424⟩,⟨⟨(R u7 Z710 7),Z4118,(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1655 u128 128),(R Z2620 u59 59),Z3619⟩,⟨Z940,(R u37 Z1911 37),Z2856,Z3826⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3955,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1219,Z2268,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z551,Z4050,Z551,Z551⟩,Z1499,Z2392,Z3470⟩,⟨⟨Z759,Z4151,Z759,Z759⟩,Z1727,(R u101 Z2736 101),Z3670⟩,⟨Z1013,(R u37 (R u7 Z1971 7) 37),(R u57 Z2923 57),Z3862⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z3896,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,Z1122,Z2052,Z3052⟩,⟨⟨(R u71 Z368 71),Z3979,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R (R Z1282 u73 73) u81 81) u90 90),Z2330,Z3325⟩,⟨⟨Z605,Z4077,Z605,Z605⟩,Z1585,Z2468,Z3531⟩,⟨Z791,(R (R Z1842 u44 44) u52 52),Z2781,Z3752⟩⟩,⟨⟨⟨Z155,Z3915,Z155,Z155⟩,(R u71 Z1174 71),Z2122,(R u57 Z3116 57)⟩,⟨⟨(R u26 Z454 26),Z4000,(R u26 Z454 26),(R u26 Z454 26)⟩,Z1389,Z2353,Z3375⟩,⟨⟨Z680,Z4100,Z680,Z680⟩,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R u50 (R Z2563 u18 18) 50) u52 52) u58 58),Z3578⟩,⟨(R u1 Z830 1),(R u101 Z1890 101),Z2817,Z3784⟩⟩,⟨⟨⟨Z264,Z3938,Z264,Z264⟩,Z1199,(R (R (R u43 Z2191 43) u44 44) u59 59),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z499,Z4035,Z499,Z499⟩,(R Z1442 u90 90),Z2375,Z3433⟩,⟨⟨(R u7 Z723 7),Z4126,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1659,(R (R Z2643 u113 113) u116 116),Z3644⟩,⟨Z952,Z1931,Z2863,Z3830⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3959,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1224,Z2276,(R (R Z3237 u31 31) u59 59)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4054,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1534,Z2411,Z3479⟩,⟨⟨Z765,Z4162,Z765,Z765⟩,(R u50 Z1732 50),Z2755,Z3707⟩,⟨(R Z1021 u116 116),(R u101 (R u71 Z1997 71) 101),(R u57 Z2927 57),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3900,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1128 u82 82),Z2057,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u1 Z389 1),Z3984,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),Z2339,Z3333⟩,⟨⟨(R Z621 u5 5),Z4084,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1590,(R Z2482 u128 128),Z3548⟩,⟨Z797,Z1857,Z2794,Z3758⟩⟩,⟨⟨⟨Z159,Z3921,Z159,Z159⟩,Z1183,(R (R Z2140 u44 44) u58 58),(R u57 Z3124 57)⟩,⟨⟨Z458,Z4004,Z458,Z458⟩,Z1393,Z2359,Z3386⟩,⟨⟨Z696,Z4107,Z696,Z696⟩,Z1633,Z2594,Z3593⟩,⟨Z919,(R u101 Z1898 101),Z2832,Z3791⟩⟩,⟨⟨⟨Z287,Z3943,Z287,Z287⟩,Z1203,Z2260,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u43 Z506 43),Z4039,(R u43 Z506 43),(R u43 Z506 43)⟩,(R (R Z1470 u30 30) u31 31),Z2380,Z3439⟩,⟨⟨(R u71 Z739 71),Z4135,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u37 (R u1 Z1678 1) 37),(R u37 Z2703 37),Z3653⟩,⟨(R Z969 u81 81),(R u101 Z1935 101),(R (R Z2884 u52 52) u64 64),Z3837⟩⟩,⟨⟨⟨(R u7 Z336 7),Z3964,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1228,(R u37 Z2290 37),(R Z3258 u128 128)⟩,⟨⟨Z584,Z4061,Z584,Z584⟩,Z1541,Z2435,Z3503⟩,⟨⟨Z771,Z4166,Z771,Z771⟩,(R (R Z1763 u66 66) u114 114),Z2762,Z3713⟩,⟨Z1028,Z2022,(R u121 Z2937 121),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3906,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1148 7),(R u57 (R u43 Z2067 43) 57),(R (R Z3101 u122 122) u128 128)⟩,⟨⟨Z440,Z3988,Z440,Z440⟩,Z1355,Z2343,Z3339⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4090,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1595,(R Z2487 u128 128),Z3566⟩,⟨Z801,(R Z1867 u116 116),(R Z2802 u114 114),Z3763⟩⟩,⟨⟨⟨Z163,Z3929,Z163,Z163⟩,Z1189,Z2161,(R u121 Z3138 121)⟩,⟨⟨Z479,Z4008,Z479,Z479⟩,Z1428,Z2367,Z3401⟩,⟨⟨Z702,Z4112,Z702,Z702⟩,Z1644,(R (R Z2615 u52 52) u59 59),Z3615⟩,⟨Z926,(R u37 Z1906 37),Z2841,Z3820⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3948,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1212,Z2264,(R Z3209 u122 122)⟩,⟨⟨Z525,Z4046,Z525,Z525⟩,Z1495,Z2385,Z3456⟩,⟨⟨(R u71 Z746 71),Z4139,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1712,(R u37 Z2716 37),Z3663⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R u101 Z1939 101),(R Z2908 u116 116),Z3858⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3968,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u57 (R u26 Z1242 26) 57),(R u101 Z2307 101),(R Z3262 u128 128)⟩,⟨⟨Z590,Z4066,Z590,Z590⟩,(R Z1549 u90 90),(R Z2457 u44 44),Z3509⟩,⟨Z775,(R Z1813 u107 107),Z2767,Z3719⟩,⟨Z1051,Z2029,(R u121 Z2944 121),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3885,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1102 u18 18) u30 30),Z2048,(R u121 Z3036 121)⟩,⟨⟨(R u71 Z365 71),Z3976,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u57 Z1251 57),(R u101 Z2320 101),Z3321⟩,⟨⟨Z598,Z4074,Z598,Z598⟩,Z1582,Z2462,Z3521⟩,⟨Z787,Z1825,(R u50 Z2772 50),Z3742⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3912,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1169 71),(R u121 Z2096 121),(R u57 Z3110 57)⟩,⟨⟨(R u26 Z450 26),Z3996,(R u26 Z450 26),(R u26 Z450 26)⟩,Z1374,Z2348,Z3357⟩,⟨⟨(R Z675 u30 30),Z4097,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1606,(R u57 Z2503 57),Z3574⟩,⟨Z806,(R u37 Z1883 37),Z2811,Z3780⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3934,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1196,(R Z2169 u122 122),(R u121 Z3150 121)⟩,⟨⟨Z494,Z4015,Z494,Z494⟩,Z1439,Z2372,Z3425⟩,⟨⟨(R u7 Z714 7),Z4122,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1656 u128 128),Z2639,Z3620⟩,⟨Z943,(R u37 Z1912 37),Z2858,Z3827⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3956,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1221,Z2269,(R (R (R Z3233 u31 31) u59 59) u64 64)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4051,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1528,(R u43 Z2394 43),Z3472⟩,⟨⟨Z761,Z4158,Z761,Z761⟩,(R u50 Z1728 50),(R u101 Z2742 101),Z3679⟩,⟨(R Z1017 u82 82),(R u37 (R u7 Z1973 7) 37),(R u57 Z2924 57),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3897,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1123 u82 82),Z2054,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z369 71),Z3980,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R (R u26 (R Z1309 u18 18) 26) u28 28) u30 30),Z2332,Z3327⟩,⟨⟨Z606,Z4079,Z606,Z606⟩,Z1586,Z2470,Z3534⟩,⟨Z794,(R (R Z1843 u44 44) u52 52),Z2783,Z3753⟩⟩,⟨⟨⟨Z156,Z3916,Z156,Z156⟩,(R u71 Z1175 71),Z2126,(R u57 Z3117 57)⟩,⟨⟨Z455,Z4001,Z455,Z455⟩,Z1390,Z2354,Z3382⟩,⟨⟨Z685,Z4102,Z685,Z685⟩,(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R u50 (R Z2565 u18 18) 50) u52 52) u58 58),Z3579⟩,⟨(R Z833 u18 18),(R u101 Z1891 101),Z2824,Z3786⟩⟩,⟨⟨⟨Z265,Z3939,Z265,Z265⟩,Z1200,(R (R (R u43 Z2193 43) u44 44) u59 59),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u43 Z500 43),Z4036,(R u43 Z500 43),(R u43 Z500 43)⟩,(R Z1444 u90 90),Z2376,Z3434⟩,⟨⟨(R Z728 u31 31),Z4128,(R Z728 u31 31),(R Z728 u31 31)⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2644 u113 113) u116 116),Z3645⟩,⟨Z961,(R u101 Z1932 101),(R (R Z2880 u52 52) u64 64),Z3832⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3960,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1225,(R u37 Z2278 37),Z3253⟩,⟨⟨Z574,Z4055,Z574,Z574⟩,Z1535,Z2418,Z3486⟩,⟨⟨Z768,Z4163,Z768,Z768⟩,Z1734,Z2757,Z3708⟩,⟨(R (R Z1022 u82 82) u116 116),(R u101 (R u71 Z1999 71) 101),(R u57 Z2928 57),Z3873⟩⟩⟩,⟨⟨⟨⟨(R Z61 u18 18),Z3901,(R Z61 u18 18),(R Z61 u18 18)⟩,(R u7 Z1135 7),Z2059,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u1 Z398 1),Z3985,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R (R u26 (R Z1313 u18 18) 26) u30 30) u58 58),Z2340,Z3335⟩,⟨⟨Z628,Z4085,Z628,Z628⟩,Z1591,(R Z2484 u128 128),Z3550⟩,⟨Z798,Z1862,Z2795,Z3759⟩⟩,⟨⟨⟨Z160,Z3922,Z160,Z160⟩,Z1184,(R (R Z2141 u44 44) u58 58),(R u121 Z3132 121)⟩,⟨⟨(R u26 Z459 26),Z4005,(R u26 Z459 26),(R u26 Z459 26)⟩,Z1425,Z2361,Z3388⟩,⟨⟨Z699,Z4109,Z699,Z699⟩,Z1634,Z2606,Z3596⟩,⟨Z921,(R u101 Z1899 101),Z2834,Z3792⟩⟩,⟨⟨⟨Z293,Z3944,Z293,Z293⟩,Z1205,Z2261,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u43 Z509 43),Z4041,(R u43 Z509 43),(R u43 Z509 43)⟩,Z1487,Z2381,Z3445⟩,⟨⟨(R u71 Z740 71),Z4136,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u101 (R u65 Z1692 65) 101),(R u37 Z2706 37),Z3656⟩,⟨Z970,(R u101 Z1936 101),(R (R Z2885 u52 52) u64 64),Z3840⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3965,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1231,(R u37 Z2291 37),(R Z3259 u128 128)⟩,⟨⟨Z585,Z4063,Z585,Z585⟩,Z1542,Z2437,Z3505⟩,⟨⟨Z772,Z4167,Z772,Z772⟩,Z1765,(R u50 Z2764 50),Z3715⟩,⟨Z1032,Z2025,(R u121 Z2938 121),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3907,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1158 71),(R u57 Z2070 57),(R (R Z3102 u116 116) u122 122)⟩,⟨⟨(R u26 Z443 26),Z3990,(R u26 Z443 26),(R u26 Z443 26)⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2344,Z3341⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4093,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,Z1597,(R u57 (R u50 Z2490 50) 57),Z3568⟩,⟨Z802,(R Z1868 u116 116),(R Z2804 u114 114),Z3764⟩⟩,⟨⟨⟨Z184,Z3930,Z184,Z184⟩,Z1191,(R Z2164 u122 122),(R u121 Z3142 121)⟩,⟨⟨(R (R (R Z487 u66 66) u73 73) u90 90),Z4010,(R (R (R Z487 u66 66) u73 73) u90 90),(R (R (R Z487 u66 66) u73 73) u90 90)⟩,Z1429,Z2368,Z3408⟩,⟨⟨Z704,Z4113,Z704,Z704⟩,Z1649,(R (R Z2616 u52 52) u59 59),Z3616⟩,⟨Z932,(R u37 Z1907 37),Z2843,Z3823⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3949,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1213,Z2265,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R (R Z541 u73 73) u107 107),Z4047,(R (R Z541 u73 73) u107 107),(R (R Z541 u73 73) u107 107)⟩,Z1496,Z2386,Z3458⟩,⟨⟨(R u71 Z748 71),Z4148,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1723,(R u37 Z2719 37),Z3665⟩,⟨(R (R Z995 u28 28) u52 52),(R u101 Z1940 101),(R Z2909 u128 128),Z3859⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3969,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u57 (R u26 Z1244 26) 57),(R u101 Z2310 101),Z3263⟩,⟨⟨Z593,Z4067,Z593,Z593⟩,(R Z1551 u90 90),(R (R Z2458 u44 44) u64 64),Z3510⟩,⟨Z776,(R Z1817 u107 107),Z2768,Z3721⟩,⟨Z1058,Z2031,(R (R u121 (R Z2945 u113 113) 121) u122 122),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3886,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1105,Z2049,(R u121 Z3038 121)⟩,⟨⟨(R u71 Z366 71),Z3977,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 Z1253 57),Z2325,Z3322⟩,⟨⟨Z599,Z4075,Z599,Z599⟩,Z1583,Z2465,Z3524⟩,⟨Z788,Z1831,Z2773,Z3743⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3913,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1171 71),(R (R Z2112 u73 73) u107 107),(R u57 Z3111 57)⟩,⟨⟨(R u26 Z452 26),Z3997,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1384,Z2349,Z3359⟩,⟨⟨(R Z677 u30 30),Z4098,(R Z677 u30 30),(R Z677 u30 30)⟩,(R (R (R Z1627 u28 28) u30 30) u31 31),(R u50 Z2547 50),Z3575⟩,⟨(R u1 Z823 1),(R u37 (R Z1888 u5 5) 37),Z2813,Z3782⟩⟩,⟨⟨⟨Z247,Z3935,Z247,Z247⟩,Z1197,(R u43 Z2183 43),Z3158⟩,⟨⟨Z496,Z4016,Z496,Z496⟩,Z1440,Z2373,Z3427⟩,⟨⟨(R u7 Z716 7),Z4124,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1657 u128 128),(R (R Z2641 u113 113) u116 116),Z3632⟩,⟨Z948,(R u37 Z1913 37),Z2859,Z3828⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3957,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1222,(R Z2270 u107 107),(R (R (R Z3234 u31 31) u59 59) u64 64)⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4052,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1529,(R u43 Z2401 43),Z3475⟩,⟨⟨Z762,Z4159,Z762,Z762⟩,(R u50 Z1729 50),Z2753,Z3689⟩,⟨(R (R Z1019 u82 82) u116 116),(R u37 (R u7 Z1974 7) 37),(R u57 Z2925 57),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3898,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1124 u82 82),Z2055,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z370 71),Z3982,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),Z2335,Z3328⟩,⟨⟨Z609,Z4080,Z609,Z609⟩,Z1588,Z2472,Z3545⟩,⟨Z795,(R (R Z1844 u44 44) u52 52),Z2788,Z3756⟩⟩,⟨⟨⟨Z157,Z3919,Z157,Z157⟩,Z1177,Z2135,(R u57 Z3118 57)⟩,⟨⟨(R u26 Z456 26),Z4002,(R u26 Z456 26),(R u26 Z456 26)⟩,Z1391,Z2356,Z3384⟩,⟨⟨Z687,Z4103,Z687,Z687⟩,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R u50 (R Z2566 u18 18) 50) u58 58),Z3589⟩,⟨Z917,(R u101 Z1892 101),Z2829,Z3787⟩⟩,⟨⟨⟨Z267,Z3940,Z267,Z267⟩,Z1201,(R (R (R u43 Z2194 43) u44 44) u59 59),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u43 Z503 43),Z4037,(R u43 Z503 43),(R u43 Z503 43)⟩,Z1447,Z2377,Z3436⟩,⟨⟨(R u71 Z733 71),Z4131,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u37 (R u1 Z1672 1) 37),(R Z2645 u116 116),Z3651⟩,⟨(R Z964 u81 81),(R u101 Z1933 101),(R (R Z2881 u52 52) u64 64),Z3833⟩⟩,⟨⟨⟨Z334,Z3961,Z334,Z334⟩,Z1226,(R u37 Z2281 37),Z3256⟩,⟨⟨Z577,Z4058,Z577,Z577⟩,Z1536,(R Z2430 u107 107),Z3500⟩,⟨⟨Z769,Z4164,Z769,Z769⟩,Z1749,(R u50 Z2758 50),Z3710⟩,⟨Z1023,(R u101 (R u71 Z2000 71) 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3874⟩⟩⟩,⟨⟨⟨⟨Z88,Z3902,Z88,Z88⟩,(R u7 Z1139 7),Z2060,(R (R (R Z3099 u116 116) u122 122) u128 128)⟩,⟨⟨(R u1 Z401 1),Z3986,(R u1 Z401 1),(R u1 Z401 1)⟩,(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),Z2341,Z3337⟩,⟨⟨Z635,Z4086,Z635,Z635⟩,Z1592,(R Z2485 u128 128),Z3563⟩,⟨Z799,(R Z1865 u116 116),Z2799,Z3760⟩⟩,⟨⟨⟨Z161,Z3925,Z161,Z161⟩,Z1186,(R Z2142 u58 58),(R u121 Z3136 121)⟩,⟨⟨(R u26 Z460 26),Z4006,(R u26 Z460 26),(R u26 Z460 26)⟩,Z1426,Z2365,Z3390⟩,⟨⟨Z700,Z4110,Z700,Z700⟩,Z1635,Z2607,Z3613⟩,⟨Z922,(R u101 Z1901 101),Z2837,Z3805⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3946,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1206,Z2262,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u43 Z512 43),Z4043,(R u43 Z512 43),(R u43 Z512 43)⟩,Z1489,Z2382,Z3446⟩,⟨⟨(R u71 Z742 71),Z4137,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u101 (R u65 Z1698 65) 101),(R u37 Z2710 37),Z3658⟩,⟨Z976,(R u101 Z1937 101),(R (R Z2906 u116 116) u128 128),Z3841⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3966,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1235,Z2299,(R Z3260 u128 128)⟩,⟨⟨Z588,Z4064,Z588,Z588⟩,Z1546,Z2439,Z3506⟩,⟨Z773,(R u43 Z1773 43),(R u50 Z2765 50),Z3716⟩,⟨(R Z1046 u5 5),Z2026,(R u121 Z2940 121),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3908,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1163 71),(R u57 Z2074 57),(R (R (R Z3104 u116 116) u122 122) u128 128)⟩,⟨⟨Z444,Z3992,Z444,Z444⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2345,Z3351⟩,⟨⟨Z652,Z4094,Z652,Z652⟩,Z1598,(R u57 (R u50 Z2493 50) 57),Z3569⟩,⟨Z803,(R Z1869 u116 116),Z2806,Z3775⟩⟩,⟨⟨⟨Z185,Z3931,Z185,Z185⟩,Z1193,(R Z2166 u122 122),(R u121 Z3143 121)⟩,⟨⟨(R (R (R Z490 u66 66) u73 73) u90 90),Z4012,(R (R (R Z490 u66 66) u73 73) u90 90),(R (R (R Z490 u66 66) u73 73) u90 90)⟩,Z1430,Z2369,Z3415⟩,⟨⟨Z705,Z4114,Z705,Z705⟩,Z1653,(R (R Z2618 u52 52) u59 59),Z3617⟩,⟨Z935,(R u37 Z1908 37),Z2850,Z3824⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3950,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1215,Z2266,Z3211⟩,⟨⟨(R (R Z545 u73 73) u107 107),Z4048,(R (R Z545 u73 73) u107 107),(R (R Z545 u73 73) u107 107)⟩,Z1497,(R u43 Z2388 43),Z3463⟩,⟨⟨(R u71 Z751 71),Z4149,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u50 Z1724 50),Z2722,Z3666⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R u101 Z1941 101),(R (R Z2910 u116 116) u128 128),Z3860⟩⟩,⟨⟨⟨Z360,Z3971,Z360,Z360⟩,(R u57 (R u26 Z1245 26) 57),(R u101 Z2311 101),Z3317⟩,⟨⟨Z594,Z4068,Z594,Z594⟩,(R Z1552 u90 90),(R Z2459 u64 64),Z3512⟩,⟨Z777,Z1818,Z2769,Z3722⟩,⟨(R (R Z1072 u69 69) u81 81),Z2033,(R u121 Z3026 121),Z3882⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
