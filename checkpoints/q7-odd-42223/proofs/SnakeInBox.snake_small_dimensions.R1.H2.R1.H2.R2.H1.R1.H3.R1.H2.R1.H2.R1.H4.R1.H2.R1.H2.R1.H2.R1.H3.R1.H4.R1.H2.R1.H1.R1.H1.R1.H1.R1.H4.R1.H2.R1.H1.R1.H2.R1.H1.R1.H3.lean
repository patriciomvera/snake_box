import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2471332 : Store4 := (node (node (node (node (node (lf 1204357) (lf 1761491) (lf 1204357) (lf 1204357)) (node (lf 53330676293657) (lf 1153045214162190496) (lf 53330676293657) (lf 53330676293657)) (node (lf 96218878664867) (lf 17248886993) (lf 96218878664867) (lf 96218878664867)) (node (lf 106115288719513) (lf 3162443) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 1433745) (lf 9076798002144061571222) (lf 1433745) (lf 1433745)) (node (lf 7084274890716363292816) (lf 127558718603428) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 11879702701) (lf 2023603) (lf 11879702701) (lf 11879702701)) (node (lf 4362592311) (lf 1490998) (lf 4362592311) (lf 4362592311))) (node (node (lf 118208171548823) (lf 778331) (lf 118208171548823) (lf 118208171548823)) (node (lf 95119098552453) (lf 57731273498665) (lf 95119098552453) (lf 95119098552453)) (node (lf 12282405043) (lf 7986798679) (lf 12282405043) (lf 12282405043)) (node (lf 141300197744829) (lf 139648178307096) (lf 141300197744829) (lf 141300197744829))) (node (node (lf 972878684850667656) (lf 140202833862875) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 819750800968704162) (lf 876645) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 64875347238962) (lf 140203773386943) (lf 64875347238962) (lf 64875347238962)) (node (lf 1753287) (lf 126455917625396) (lf 1753287) (lf 1753287)))) (node (node (node (lf 13221568645) (lf 1769682) (lf 13221568645) (lf 13221568645)) (node (lf 123705863954585) (lf 15504023779) (lf 123705863954585) (lf 123705863954585)) (node (lf 3288703013) (lf 140753462165680) (lf 3288703013) (lf 3288703013)) (node (lf 101716973658265) (lf 3342667) (lf 101716973658265) (lf 101716973658265))) (node (node (lf 10805715081) (lf 1777753) (lf 10805715081) (lf 10805715081)) (node (lf 8338730055520019054755) (lf 1892455) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11879686313) (lf 1859795) (lf 11879686313) (lf 11879686313)) (node (lf 106115691372719) (lf 1867876) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 118209782210711) (lf 14967070875) (lf 118209782210711) (lf 118209782210711)) (node (lf 125905424130181) (lf 860261) (lf 125905424130181) (lf 125905424130181)) (node (lf 12282388627) (lf 17114783959) (lf 12282388627) (lf 12282388627)) (node (lf 141300197728433) (lf 100066832859176) (lf 141300197728433) (lf 141300197728433))) (node (node (lf 119857371906203) (lf 140202699579551) (lf 119857371906203) (lf 119857371906203)) (node (lf 57177826205732) (lf 1957999) (lf 57177826205732) (lf 57177826205732)) (node (lf 100617327796375) (lf 9445881521099197104318) (lf 100617327796375) (lf 100617327796375)) (node (lf 22146793562) (lf 139650191573046) (lf 22146793562) (lf 22146793562)))) (node (node (node (lf 92919001325701) (lf 1761367) (lf 92919001325701) (lf 92919001325701)) (node (lf 123705863938201) (lf 15504007331) (lf 123705863938201) (lf 123705863938201)) (node (lf 11879702695) (lf 974899) (lf 11879702695) (lf 11879702695)) (node (lf 864792845495894168) (lf 3252619) (lf 864792845495894168) (lf 864792845495894168))) (node (node (lf 14027202705) (lf 6510288921) (lf 14027202705) (lf 14027202705)) (node (lf 55528894341157) (lf 9076870068535266394310) (lf 55528894341157) (lf 55528894341157)) (node (lf 106114751733905) (lf 2023543) (lf 106114751733905) (lf 106114751733905)) (node (lf 140200686117023) (lf 94568200896536) (lf 140200686117023) (lf 140200686117023))) (node (node (lf 5905784852) (lf 745501) (lf 5905784852) (lf 5905784852)) (node (lf 125906229436549) (lf 128108608659625) (lf 125906229436549) (lf 125906229436549)) (node (lf 3557064724) (lf 16577650871) (lf 3557064724) (lf 3557064724)) (node (lf 9445602264933595480224) (lf 139649252048936) (lf 9445602264933595480224) (lf 9445602264933595480224))) (node (node (lf 103364831715468) (lf 6510338081) (lf 103364831715468) (lf 103364831715468)) (node (lf 97318121824393) (lf 17114718439) (lf 97318121824393) (lf 97318121824393)) (node (lf 9076653869361651925142) (lf 17249067201) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14027432133) (lf 125358687682646) (lf 14027432133) (lf 14027432133)))) (node (node (node (lf 86321394720901) (lf 119311441649815) (lf 86321394720901) (lf 86321394720901)) (node (lf 106113677861009) (lf 6778560549) (lf 106113677861009) (lf 106113677861009)) (node (lf 16040452263) (lf 64877763379250) (lf 16040452263) (lf 16040452263)) (node (lf 103915996946589) (lf 1277980) (lf 103915996946589) (lf 103915996946589))) (node (node (lf 151734483877909) (lf 123709622509721) (lf 151734483877909) (lf 151734483877909)) (node (lf 99517413499043) (lf 9076870068535266164902) (lf 99517413499043) (lf 99517413499043)) (node (lf 1466419) (lf 974903) (lf 1466419) (lf 1466419)) (node (lf 4362584112) (lf 117657945423896) (lf 4362584112) (lf 4362584112))) (node (node (lf 119307280507017) (lf 53332690034775) (lf 119307280507017) (lf 119307280507017)) (node (lf 127005875314855) (lf 1925227) (lf 127005875314855) (lf 127005875314855)) (node (lf 103366241173668) (lf 2089087) (lf 103366241173668) (lf 103366241173668)) (node (lf 21744091205) (lf 139649520484396) (lf 21744091205) (lf 21744091205))) (node (node (lf 14966579355) (lf 123709622460577) (lf 14966579355) (lf 14966579355)) (node (lf 8560081976655523119240) (lf 1144045712696983726) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 106115288719541) (lf 3227925) (lf 106115288719541) (lf 106115288719541)) (node (lf 14027432081) (lf 126458870415456) (lf 14027432081) (lf 14027432081))))) (node (node (node (node (lf 10872832132) (lf 1794259) (lf 10872832132) (lf 10872832132)) (node (lf 106113677910173) (lf 1859683) (lf 106113677910173) (lf 106113677910173)) (node (lf 129204227498147) (lf 17248886961) (lf 129204227498147) (lf 129204227498147)) (node (lf 101717107875993) (lf 3195211) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 1433759) (lf 9076770979996205891734) (lf 1433759) (lf 1433759)) (node (lf 11208532131) (lf 1044961022799544484) (lf 11208532131) (lf 11208532131)) (node (lf 106114751783081) (lf 2056419) (lf 106114751783081) (lf 106114751783081)) (node (lf 8523358271) (lf 1572928) (lf 8523358271) (lf 8523358271))) (node (node (lf 118209782161559) (lf 745555) (lf 118209782161559) (lf 118209782161559)) (node (lf 125905692598437) (lf 860263) (lf 125905692598437) (lf 125905692598437)) (node (lf 12148170915) (lf 7986798647) (lf 12148170915) (lf 12148170915)) (node (lf 106115691389089) (lf 117658213859356) (lf 106115691389089) (lf 106115691389089))) (node (node (lf 972878685320454280) (lf 140202833862871) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1035923583082487970) (lf 876589) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 64875347238962) (lf 9445881521099734106334) (lf 64875347238962) (lf 64875347238962)) (node (lf 1884359) (lf 105565330604086) (lf 1884359) (lf 1884359)))) (node (node (node (lf 13221601413) (lf 14497235140) (lf 13221601413) (lf 13221601413)) (node (lf 123708011454623) (lf 15772459235) (lf 123708011454623) (lf 123708011454623)) (node (lf 846773498580123812) (lf 140753461969072) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 106115288604825) (lf 3277149) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 11879456905) (lf 729175) (lf 11879456905) (lf 11879456905)) (node (lf 1351717) (lf 531485236149411938) (lf 1351717) (lf 1351717)) (node (lf 106114751766673) (lf 1859763) (lf 106114751766673) (lf 106114751766673)) (node (lf 106115691372703) (lf 1884262) (lf 106115691372703) (lf 106115691372703))) (node (node (lf 963857191877664914) (lf 14698569883) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 99517413499013) (lf 7047258153) (lf 99517413499013) (lf 99517413499013)) (node (lf 1482805) (lf 17114783927) (lf 1482805) (lf 1482805)) (node (lf 7121298999747529801888) (lf 105564391079976) (lf 7121298999747529801888) (lf 7121298999747529801888))) (node (node (lf 119857371898002) (lf 1008928926708973726) (lf 119857371898002) (lf 119857371898002)) (node (lf 6979657764) (lf 201218077835366) (lf 6979657764) (lf 6979657764)) (node (lf 105015642742935) (lf 9445881518900173848766) (lf 105015642742935) (lf 105015642742935)) (node (lf 1794253) (lf 117660629778496) (lf 1794253) (lf 1794253)))) (node (node (node (lf 92919001391241) (lf 531476438982516818) (lf 92919001391241) (lf 92919001391241)) (node (lf 106113677893777) (lf 15772442787) (lf 106113677893777) (lf 106113677893777)) (node (lf 12819243183) (lf 811091) (lf 12819243183) (lf 12819243183)) (node (lf 106115557138605) (lf 3187075) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 7674638256168252833928) (lf 729113) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 95119098552483) (lf 9076870068535266394278) (lf 95119098552483) (lf 95119098552483)) (node (lf 12953460905) (lf 1040503) (lf 12953460905) (lf 12953460905)) (node (lf 140200551833775) (lf 98966247473176) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 5905842201) (lf 794653) (lf 5905842201) (lf 5905842201)) (node (lf 100616656707747) (lf 15638257833) (lf 100616656707747) (lf 100616656707747)) (node (lf 846777897163571364) (lf 17114816747) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 9445602264933327044768) (lf 117659287601196) (lf 9445602264933327044768) (lf 9445602264933327044768))) (node (node (lf 10805829783) (lf 436900846807679008) (lf 10805829783) (lf 10805829783)) (node (lf 128104447385737) (lf 16040911023) (lf 128104447385737) (lf 128104447385737)) (node (lf 9076626847213796245654) (lf 141304358772929) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 13758931085) (lf 126458199326806) (lf 13758931085) (lf 13758931085)))) (node (node (node (lf 95118293082253) (lf 122609976533143) (lf 95118293082253) (lf 95118293082253)) (node (lf 123705863905425) (lf 468429893160960036) (lf 123705863905425) (lf 123705863905425)) (node (lf 1450033) (lf 2056439) (lf 1450033) (lf 1450033)) (node (lf 105565801250972) (lf 1376296) (lf 105565801250972) (lf 105565801250972))) (node (node (lf 100615582834835) (lf 15101272217) (lf 100615582834835) (lf 100615582834835)) (node (lf 125905692565667) (lf 9076870067985174806694) (lf 125905692565667) (lf 125905692565667)) (node (lf 3691421747) (lf 8523800679) (lf 3691421747) (lf 3691421747)) (node (lf 4362584096) (lf 123155503644696) (lf 4362584096) (lf 4362584096))) (node (node (lf 119309428072601) (lf 69825498701915) (lf 119309428072601) (lf 119309428072601)) (node (lf 100617059360931) (lf 909419) (lf 100617059360931) (lf 100617059360931)) (node (lf 103366442524836) (lf 69826438225983) (lf 103366442524836) (lf 103366442524836)) (node (lf 15369609413) (lf 100067638165556) (lf 15369609413) (lf 15369609413))) (node (node (lf 8191210140627843104918) (lf 1153045214564909264) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8560118005452542083208) (lf 17248936169) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 101717107974313) (lf 3326229) (lf 101717107974313) (lf 101717107974313)) (node (lf 15101206673) (lf 126459138850916) (lf 15101206673) (lf 15101206673))))) (node (node (node (node (lf 9463472261) (lf 1728659) (lf 9463472261) (lf 9463472261)) (node (lf 123705863954589) (lf 6913040483) (lf 123705863954589) (lf 123705863954589)) (node (lf 128654538793122) (lf 15638077617) (lf 128654538793122) (lf 128654538793122)) (node (lf 106115288703145) (lf 3244363) (lf 106115288703145) (lf 106115288703145))) (node (node (lf 11678236816) (lf 9076798002144061472918) (lf 11678236816) (lf 11678236816)) (node (lf 11476983971) (lf 125909249589412) (lf 11476983971) (lf 11476983971)) (node (lf 12953460911) (lf 2056403) (lf 12953460911) (lf 12953460911)) (node (lf 69823350956087) (lf 1753174) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 100615985488019) (lf 14967070931) (lf 100615985488019) (lf 100615985488019)) (node (lf 99517145063557) (lf 7047274537) (lf 99517145063557) (lf 99517145063557)) (node (lf 12148170899) (lf 7986667575) (lf 12148170899) (lf 12148170899)) (node (lf 141300197744817) (lf 126454307012636) (lf 141300197744817) (lf 141300197744817))) (node (node (lf 87421711769747) (lf 140202833862815) (lf 87421711769747) (lf 87421711769747)) (node (lf 1035927981531652258) (lf 827437) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7919296562) (lf 9445881521099734106302) (lf 7919296562) (lf 7919296562)) (node (lf 6980042820) (lf 117659958689846) (lf 6980042820) (lf 6980042820)))) (node (node (node (lf 13221798021) (lf 1720516) (lf 13221798021) (lf 13221798021)) (node (lf 88521223381137) (lf 15369789603) (lf 88521223381137) (lf 88521223381137)) (node (lf 792728653582860428) (lf 140753059315888) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 864792845495992488) (lf 3178861) (lf 864792845495992488) (lf 864792845495992488))) (node (node (lf 14026940553) (lf 5973401625) (lf 14026940553) (lf 14026940553)) (node (lf 29140078370853) (lf 531485236149411938) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953460909) (lf 1728691) (lf 12953460909) (lf 12953460909)) (node (lf 140200686117047) (lf 2080894) (lf 140200686117047) (lf 140200686117047))) (node (node (lf 963870386419851410) (lf 16846119067) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 125906229502117) (lf 860201) (lf 125906229502117) (lf 125906229502117)) (node (lf 3557179428) (lf 16577781975) (lf 3557179428) (lf 3557179428)) (node (lf 9445602264933595545776) (lf 117659019165736) (lf 9445602264933595545776) (lf 9445602264933595545776))) (node (node (lf 1286173) (lf 1144037465621479582) (lf 1286173) (lf 1286173)) (node (lf 6979715113) (lf 16040943847) (lf 6979715113) (lf 6979715113)) (node (lf 7010591510958326464662) (lf 9408965512754617893054) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1925325) (lf 125357211287616) (lf 1925325) (lf 1925325)))) (node (node (node (lf 83572548509828) (lf 64877092331602) (lf 83572548509828) (lf 83572548509828)) (node (lf 123705863938193) (lf 1876069) (lf 123705863938193) (lf 123705863938193)) (node (lf 11745452199) (lf 811059) (lf 11745452199) (lf 11745452199)) (node (lf 106115557138589) (lf 3219847) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 945853788618670227) (lf 15101272279) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 99517145063587) (lf 8781695141208057757862) (lf 99517145063587) (lf 99517145063587)) (node (lf 11879653521) (lf 974951) (lf 11879653521) (lf 11879653521)) (node (lf 140200551833759) (lf 100065759117336) (lf 140200551833759) (lf 140200551833759))) (node (node (lf 88520954929289) (lf 191321466421276) (lf 88520954929289) (lf 88520954929289)) (node (lf 100617059377319) (lf 15638241449) (lf 100617059377319) (lf 100617059377319)) (node (lf 103366442524850) (lf 17114816731) (lf 103366442524850) (lf 103366442524850)) (node (lf 9445602263833815416992) (lf 125355869110316) (lf 9445602263833815416992) (lf 9445602263833815416992))) (node (node (lf 12819112095) (lf 123710025179345) (lf 12819112095) (lf 12819112095)) (node (lf 6789194545579406164104) (lf 17114718383) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 9076653869361651826838) (lf 17248821441) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1712209) (lf 139652339056726) (lf 1712209) (lf 1712209)))) (node (node (node (lf 112711552966797) (lf 9076798002144061571270) (lf 112711552966797) (lf 112711552966797)) (node (lf 123708011454617) (lf 128108474179749) (lf 123708011454617) (lf 123708011454617)) (node (lf 35737416605737) (lf 2023651) (lf 35737416605737) (lf 35737416605737)) (node (lf 103915929829532) (lf 1409068) (lf 103915929829532) (lf 103915929829532))) (node (node (lf 118207768879251) (lf 123159866687640) (lf 118207768879251) (lf 118207768879251)) (node (lf 125906229436579) (lf 7047274597) (lf 125906229436579) (lf 125906229436579)) (node (lf 434227) (lf 8523800663) (lf 434227) (lf 434227)) (node (lf 4362469408) (lf 125354526933016) (lf 4362469408) (lf 4362469408))) (node (node (lf 828750302635278472) (lf 69825498701911) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 127005875298467) (lf 876643) (lf 127005875298467) (lf 127005875298467)) (node (lf 1499191) (lf 69826908110910) (lf 1499191) (lf 1499191)) (node (lf 15369543813) (lf 105565196386356) (lf 15369543813) (lf 15369543813))) (node (node (lf 1318945) (lf 1153045214564909216) (lf 1318945) (lf 1318945)) (node (lf 8560118009301034123400) (lf 16040927441) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 101717107974297) (lf 3350935) (lf 101717107974297) (lf 101717107974297)) (node (lf 1728595) (lf 139653278580836) (lf 1728595) (lf 1728595))))) (node (node (node (node (lf 11074084997) (lf 14430134419) (lf 11074084997) (lf 11074084997)) (node (lf 106113677910169) (lf 7181492323) (lf 106113677910169) (lf 106113677910169)) (node (lf 1417261) (lf 140753462165712) (lf 1417261) (lf 1417261)) (node (lf 106115288703129) (lf 3260747) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 9731940489) (lf 9076798001593970114710) (lf 9731940489) (lf 9731940489)) (node (lf 12013854883) (lf 127558718357668) (lf 12013854883) (lf 12013854883)) (node (lf 106114751766697) (lf 2056371) (lf 106114751766697) (lf 106114751766697)) (node (lf 8523341879) (lf 1835104) (lf 8523341879) (lf 8523341879))) (node (node (lf 118209782145171) (lf 16846151899) (lf 118209782145171) (lf 118209782145171)) (node (lf 125906229469349) (lf 7047274537) (lf 125906229469349) (lf 125906229469349)) (node (lf 12282388643) (lf 17114783975) (lf 12282388643) (lf 12282388643)) (node (lf 141300197744801) (lf 98967321215016) (lf 141300197744801) (lf 141300197744801))) (node (node (lf 120407060603027) (lf 140202699612375) (lf 120407060603027) (lf 120407060603027)) (node (lf 1384489) (lf 200118230614060) (lf 1384489) (lf 1384489)) (node (lf 7919353911) (lf 9445881521099733975230) (lf 7919353911) (lf 7919353911)) (node (lf 57180510879812) (lf 126456051843126) (lf 57180510879812) (lf 57180510879812)))) (node (node (node (lf 92918464454789) (lf 1769668) (lf 92918464454789) (lf 92918464454789)) (node (lf 106113677893785) (lf 15772475619) (lf 106113677893785) (lf 106113677893785)) (node (lf 846773498580074636) (lf 974947) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 833265998702641304) (lf 3211631) (lf 833265998702641304) (lf 833265998702641304))) (node (node (lf 11879587985) (lf 794713) (lf 11879587985) (lf 11879587985)) (node (lf 55528894308389) (lf 64878166204514) (lf 55528894308389) (lf 55528894308389)) (node (lf 11879686289) (lf 1126035161941164210) (lf 11879686289) (lf 11879686289)) (node (lf 140200686117039) (lf 92369177608216) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 1253401) (lf 794715) (lf 1253401) (lf 1253401)) (node (lf 125905692565637) (lf 15638257893) (lf 125905692565637) (lf 125905692565637)) (node (lf 3557179412) (lf 16577781943) (lf 3557179412) (lf 3557179412)) (node (lf 9445602264933595545760) (lf 126455112319016) (lf 9445602264933595545760) (lf 9445602264933595545760))) (node (node (lf 87971467575436) (lf 1843297) (lf 87971467575436) (lf 87971467575436)) (node (lf 92919941079177) (lf 17114718443) (lf 92919941079177) (lf 92919941079177)) (node (lf 9076653869361651925158) (lf 17249067233) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15705260236) (lf 126456722931776) (lf 15705260236) (lf 15705260236)))) (node (node (node (lf 92368641532036) (lf 64877494992983) (lf 92368641532036) (lf 92368641532036)) (node (lf 123708011454621) (lf 6778806309) (lf 123708011454621) (lf 123708011454621)) (node (lf 12819226791) (lf 679987) (lf 12819226791) (lf 12819226791)) (node (lf 106115557073053) (lf 1245208) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 29139004497941) (lf 14564384921) (lf 29139004497941) (lf 29139004497941)) (node (lf 125905424130211) (lf 9076843046387410583718) (lf 125905424130211) (lf 125905424130211)) (node (lf 12953460881) (lf 974935) (lf 12953460881) (lf 12953460881)) (node (lf 1581121) (lf 105563317338136) (lf 1581121) (lf 1581121))) (node (node (lf 119307817394327) (lf 1826911) (lf 119307817394327) (lf 119307817394327)) (node (lf 127005338443943) (lf 128108541542568) (lf 127005338443943) (lf 127005338443943)) (node (lf 101167217918116) (lf 139654822969562) (lf 101167217918116) (lf 101167217918116)) (node (lf 1613893) (lf 126455380754476) (lf 1613893) (lf 1613893))) (node (node (lf 12819095707) (lf 123710025113761) (lf 12819095707) (lf 12819095707)) (node (lf 8560118009301034123428) (lf 140203773485287) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 9076653868811560468630) (lf 3285391) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101206733) (lf 125359358771296) (lf 15101206733) (lf 15101206733)))) (node (node (node (lf 1302673) (lf 8191327264458147414166) (lf 1302673) (lf 1302673)) (node (lf 123708011454609) (lf 127558718603460) (lf 123708011454609) (lf 123708011454609)) (node (lf 106114751783085) (lf 2023635) (lf 106114751783085) (lf 106114751783085)) (node (lf 1564735) (lf 1474612) (lf 1564735) (lf 1564735))) (node (node (lf 100615985504407) (lf 1794139) (lf 100615985504407) (lf 100615985504407)) (node (lf 99517413531813) (lf 7047274597) (lf 99517413531813) (lf 99517413531813)) (node (lf 450611) (lf 8523800631) (lf 450611) (lf 450611)) (node (lf 106115691421873) (lf 126454038577176) (lf 106115691421873) (lf 106115691421873))) (node (node (lf 972878685320454294) (lf 69825364451415) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 127005875364007) (lf 1126030764498763946) (lf 127005875364007) (lf 127005875364007)) (node (lf 4161200178) (lf 69826907979838) (lf 4161200178) (lf 4161200178)) (node (lf 125358017388676) (lf 117659824472116) (lf 125358017388676) (lf 125358017388676))) (node (node (lf 35736342732825) (lf 1153045214564843680) (lf 35736342732825) (lf 35736342732825)) (node (lf 8560118009301034107016) (lf 16040927409) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 106115288719529) (lf 3227973) (lf 106115288719529) (lf 106115288719529)) (node (lf 6107619411) (lf 139653412798566) (lf 6107619411) (lf 6107619411))))))
set_option maxRecDepth 65536 in
private def p2471332 : Prog := (q (q (q (q (q (q (q (q (q (w 0x100616980d901f9 0xc32201c13d0299 0xb5409a80ff005a 0x101e0fd827e880b) (w 0x532202c0c70809 0x3341504409815e 0x22c04f80248817 0x29605280e4881b)) (q (w 0x532058c0b10299 0x2ac0a640e5815a 0x104609f8164881f 0xd0c156831502c9) (w 0x104e1028208855b 0x55210ec2010439 0x8041114415828a 0x10660d3835e882f))) (q (q (w 0x106e0c381890795 0x82220ec3290415 0x50c0a9441f8406 0x108e09180248843) (w 0x109609180d501f9 0x92213c1a902d9 0x44e089807580ea 0x10a6069814702d9)) (q (w 0x6a4215c32102e9 0x582213c0d5084e 0xd2c1b2442d8276 0x51c0b9442f835a) (w 0x2e40ac443181a6 0x10d6144829e8867 0x3fa21bc0d50049 0x9221cc0fd0146)))) (q (q (q (w 0x82221dc1af0362 0x80410443298652 0x98c1a48366887b 0x11060638156887f) (w 0x110e19f81a702c5 0x60c00280270029 0x92002c0f701f2 0xd92222c137024a)) (q (w 0xfc01244478646 0xbb414782b08893 0x3240ee82a28897 0x4c40c581d2889b) (w 0xb4407b444f8132 0x5861a1816088a3 0xe1a072c13d01c9 0xdde1c581e906ee))) (q (q (w 0x5ba1c3c1db0549 0x15407a438b81a6 0x114e16882a080ab 0x5c21ffc33507fd) (w 0x1fc0dd44558086 0xe161c281e888af 0x5ca1f4c33907d1 0xb3c1504459808e)) (q (w 0x1176066815888b7 0x117e063818502a5 0x6f2230c0d902dd 0xa141554463823a) (w 0x119e0c9815288cb 0x47e095811f0049 0x532095c34502c5 0xc6c0b741638276))))) (q (q (q (q (w 0x55c196820a88d3 0x5b4077815688d7 0x5c408b807488db 0x4ec0b2407582e6) (w 0x11be01b814e822f 0x56a1c4c38903d1 0x80411e4471830a 0x109a239c20d041e)) (q (w 0xbc4158442782fe 0xe441bf4475868e 0x7fc12c821286ff 0x11de09981d284b3) (w 0xda223cc28908e9 0xca18dc36b0636 0x6d401240338026 0x4c421143698366))) (q (q (w 0x58e056816286d7 0x108e21d82650635 0x11ee16682c3079d 0x920b0c19f02c1) (w 0xffa23ec1ab0352 0xba41ae43ff8666 0x3540b7447f833e 0x5bc01f84368903)) (q (w 0x24151443782e2 0x4ee09d84088907 0xf92242c07d03a1 0xfa2243c3370672) (w 0x111c23a43e98666 0xc7c112447585e2 0x30c153421f843e 0x12260c781d4844b)))) (q (q (q (w 0x122e1d780af0779 0x12361a8804902e1 0xe3a247c01300c5 0x7a41758383072a) (w 0xe0e12b835e85d7 0x48609781210049 0xe041c9838d05cd 0x11c0b841e983d2)) (q (w 0x2a614680a885cf 0x42a089c02f0225 0xdc40e943818206 0x454052438d835a) (w 0x4560bf8424814b 0x10da09fc13f0885 0xe441bc438f8306 0xdee1be837a86f3))) (q (q (w 0xad615a831d0571 0x78a15cc32d0419 0x87e10f8221069a 0x88611782330775) (w 0xdf611582330771 0x6e21c8c3250411 0xa141574393823a 0xb061a182c1072b)) (q (w 0x115a1ddc1d70535 0x6ac22244258346 0x110e0d1835e886f 0x5640ad81410321) (w 0x5040bc81548923 0xe4e0d183928927 0x6f224ac33907b5 0x10dc0e741bd8102)))))) (q (q (q (q (q (w 0xe8221bc17903aa 0x514001449782ca 0x9561bb82548933 0x110a0d3c1a706b9) (w 0x33423343778666 0xa4406e82b28887 0x4740de4467869e 0xabe18982ae837b)) (q (w 0x752205c2890815 0xc2a24dc12d0326 0xa097c12f03f2 0x3820fcc1470292) (w 0xcb410440a7814e 0x127e0ee8002893b 0x127a250c289056d 0x55c23581450286))) (q (q (w 0x82c004806088d7 0xc4e18982aa893f 0xaea251c25704e5 0xd1c178836f088e) (w 0x111e12783848577 0x10b60d2833f0859 0x592252c3170429 0xd0c1168215062e)) (q (w 0xd0e094830882cb 0x4dc22282ff0845 0x7ec132802485ff 0x11e2211c30b0636) (w 0x20c0124479859e 0xbb414782b2894f 0xbb604984a6851f 0x1022205c2cf0815)))) (q (q (q (w 0x1cc0304315862a 0x8dc20b44a780c6 0x5d220bc04306a2 0x48c23e8025007e) (w 0xf220bac18b0262 0x61c0aa44a9815a 0x2f421044ab828a 0x5b6215816c8843)) (q (w 0x10ae06480b70005 0x3ea22cc14908b1 0xa015c0f70056 0xbd41b244ad828e) (w 0x65424944af835e 0x2d406280028927 0x12c61578214818b 0x3fa1c5c1470715))) (q (q (w 0x1c07e44b38182 0xcb40ab40fd81ee 0xbb2062c205018a 0x12d60ea81cd035e) (w 0xe5225bc2e1088d 0x11c11342bf857e 0x3c07f4227840e 0x5407d400f8262)) (q (w 0x1234012402b8056 0x5408a40fb88fa 0x1c07b41318042 0x45406a81230262) (w 0xd3c16884a0822b 0xc74150413181b2 0xc4e1898214863b 0x5a246c31f0411))))) (q (q (q (q (w 0x129c02644a18052 0xe0605d8380894f 0x1162113c351044d 0xa2422d445986a2) (w 0x12be1b884ae88b7 0x11d2237c13d08dd 0x5fc08a4475868e 0xbfe18182fe822b)) (q (w 0x108a181c3410625 0x4c02e431386de 0x6040b844238316 0x95c0cf835e8973) (w 0x12f60ee82b88977 0x100a25fc327095d 0x2ec1c344c18156 0x59c188815e870f))) (q (q (w 0xfec05783e082bf 0x54e0bd815282cf 0x11c21f0c0af01d5 0x340ef4471817e) (w 0x1152261c20d053a 0x5f40aa445586a2 0x5f40ab44c58282 0x81400144c78282)) (q (w 0x132e0d181ba8993 0xaa123c247065d 0xb44144842b089a 0x10ae21584508057) (w 0x114606182890541 0x382266c2f10565 0x67c0dd40e18146 0x134619983ac899f)))) (q (q (q (w 0x134e10082350411 0x1356040823100a5 0x116a26bc08100a5 0xfbc26cc14d0156) (w 0xe9c19a831109aa 0x136e20483f687df 0x13761f7831109aa 0xfbc26e840907d9)) (q (w 0xc4426c43ed8622 0xfb61f6839a87df 0x11e60f0847907e5 0x11e426cc40907e1) (w 0x134c19b83350622 0x9ea26ec3ed09a2 0xbc418d836903f6 0xcd41e7823506de))) (q (q (w 0xf3413183390792 0xfb4268833709ba 0xacc21780a684f7 0xa2417882cf065e) (w 0xcba053c4af06e2 0x10241fe43ed851a 0x12bc1f783fe895f 0x10ba257c3330622)) (q (w 0xbc421742f785ee 0x80405344dd86e2 0xcd413d833108f2 0x76c0f740a7866e) (w 0xbbc133847309bf 0x6b41b8842f06ce 0xcc405383e707e6 0xcdc19a827b009e))))))) (q (q (q (q (q (q (w 0x121a053c4af0672 0x137413d442f89ba 0x11ce25783390742 0xc4423981670299) (w 0x29e05383350296 0x59e1fc82530789 0x137c1e2c3250419 0x12bc053835306aa)) (q (w 0x4b40fa830a87f3 0xbc40eb83d503ce 0xb341e280e506e2 0xf56188840883cf) (w 0x136c13d823103ce 0xfe425780a70622 0x29c1ea83fa814f 0x82a053c33507f2))) (q (q (w 0x51c00181e783ba 0x80411a832f0292 0xffc14483e90662 0x29c199833707ea) (w 0x102611a839087f3 0xfe4199833707ea 0x10bc1f943f9814e 0xcdc19a8373087e)) (q (w 0x10be13d80a707f2 0x98c20684070049 0x6b40d881af090e 0xfe41b9842f080f) (w 0x11e2206c27b014e 0xcdc1fc842f866a 0x8d426f820a88e7 0xd4c19280a708e6)))) (q (q (q (w 0xfe61fc840d06aa 0x2bc18783bb041d 0xcdc1fa82350596 0x29c19983fd0666) (w 0xd4c17b430f87f2 0xbfc06f831285ef 0x78417884750576 0xcd41b9848707e6)) (q (w 0x102421f40df866e 0x29c187837301be 0xc3c1b9840704f6 0xc2a053c27b014e) (w 0x7bc22283c503e2 0xbdc18d835504d2 0xf3c1b882f109ba 0x6b419b83cd066a))) (q (q (w 0xf4413d83390792 0x5da053c333014e 0x137c15140df899e 0xbc40f082b484d3) (w 0x121c06c827b85a6 0x37a151c4d1014e 0xcc404082090432 0xa640f240df8402)) (q (w 0x37c1fb82c9029a 0xad4110832b0512 0xc4419880d90566 0x29c16982a3009e) (w 0xce41d084d105e2 0x133206fc3350756 0xe8a10cc2d10512 0x3f40fc40df81be))))) (q (q (q (q (w 0x240fc40fd81b2 0x53405580f50572 0x5b40b7804906d6 0xcc406c81ad02fe) (w 0x13441d080a70622 0x2619c82a301be 0x88619a833707e5 0xe3416a811505d9)) (q (w 0x134402781670266 0x37c19c83e702fe 0xa8e0048335014e 0x7340cb80b107ad) (w 0xfec0b383710266 0xf9c0d6817f0546 0x37c00483350672 0x2626880a70622))) (q (q (w 0x8d419b843d07e9 0xccc19b83f50012 0x24269827a8163 0x29e05880a701b2) (w 0x29c00484d3090d 0x8d40f1821c814f 0xffc11082630662 0xbaa004c0a70012)) (q (w 0x44c02e40a785b6 0x3640b6817301fa 0xe3a058c0110306 0x37415b40df86d2) (w 0xc1c01883088227 0x10400980248063 0xd0a020c05f00c6 0x21c012416785a6)))) (q (q (q (w 0x33c15242a38132 0x3640ba40cf83ba 0x11642568172856f 0xfbc1ea83fc8577) (w 0x2c415d42f78666 0x10c0c180d905a6 0x2c417b83d08163 0x241e083e90662)) (q (w 0x2c6199833707ea 0xaee24583110299 0x13640588337085d 0x10f417bc3370622) (w 0x39c00482ba85ff 0xbdc17f83ef046e 0xbde11b843c8577 0x10c11b849f0005))) (q (q (w 0x36413d80b085ff 0x9ee19b82bb079a 0xaec00482f7075d 0xcc410c42bb84f6) (w 0x86c0bb42198162 0x14086417786da 0x4d40a681050156 0x5dc1b483b10366)) (q (w 0xacc191832b05ca 0xb4c14782b508ce 0xcc410c83bd05e2 0x9ec05880090622) (w 0xbfa002c2bb01b2 0x11640b9832d028e 0xcc400280430306 0x1615d80d904f6)))))) (q (q (q (q (q (w 0x121c00482f70769 0x105a002c339000a 0x241df822103c6 0xcd419c800507ce) (w 0x261488112800b 0xa058c25b05d5 0x85a089c0bd01a2 0x23402e413584ba)) (q (w 0xabc109408d8026 0x2bc20141738586 0x17c014807482ef 0x94c1e1402980c2) (w 0x86618a829a80eb 0x77a10dc4c90411 0x32c0ac400b8016 0x96e15e84648443))) (q (q (w 0x56a13dc32b02ad 0xa3e210800301a2 0x1182148c28b0541 0x19401a429b869e) (w 0x1240124065808a 0x2e0f9800a8093 0x220f9c19308e1 0xa341c34009869e)) (q (w 0xad604c8422855f 0xafa15dc2cf08a1 0x52403242eb8682 0xbfe002811680cb) (w 0x37a15bc34f056d 0x5ec14d40df8696 0x83c10184de860f 0x360068002861f)))) (q (q (q (w 0x432188c1dd041d 0x7fc109410d8016 0x129409541ff8482 0xb6c14382aa8257) (w 0xa1e17182548427 0x642053c241014d 0x2bc10c4191817e 0x5640c881548433)) (q (w 0x50405f81528323 0x4ae1a2812a82a7 0xa7a189c0b701ed 0x524173429f89be) (w 0xc560ff825485cf 0xc8e0a0817902dd 0xcc606382d501fd 0xd0e1f882e507a5))) (q (q (w 0x1821a2c2e50751 0xb541864369894e 0x5040bd844086db 0x84e10981e8870f) (w 0xccc1af80a706b9 0x10ca1d8c1a3014f 0xb1c07643bb8286 0x1419b83de858f)) (q (w 0xefe04c81d4877b 0x774068827b0549 0x81c01e822281a3 0xb4c07e829a8447) (w 0x3e064800e81fb 0xc6213dc28908a5 0xb8412a82970486 0x562121c13d000a))))) (q (q (q (q (w 0x57a05ac143016a 0x5040ab42978342 0x6ac1b5429b82f2 0x44a152c1d5039e) (w 0x121413941138826 0xc2c12b81f5060a 0xbb417a831b0612 0xdc4096819703a2)) (q (w 0xbb6069831284e7 0x113c15184bf01bd 0x4cc1b8838d0696 0x15c21340df82fe) (w 0x90c0a640578546 0x4cc1b64243827a 0xb3e16783aa860b 0x78a189c4010755))) (q (q (w 0xaa417c41e38552 0xa2614483aa85f3 0xeaa178c2f10755 0xacc1d542b18562) (w 0x38e15480e28567 0xeaa052c2a90149 0xaa416b4319869e 0xb4616883aa85af)) (q (w 0xeaa169c2d30755 0xd1c1d5434d869a 0x36606c83aa868f 0xeaa179c2f30755) (w 0x35c1d540dd81ba 0xaa6154847a81af 0xeaa1a7c4670755 0x102c1d5436d88b6)))) (q (q (q (w 0xae01583aa8783 0xeaa1e1c42b0755 0x10d41d540098012 0xaee15d83aa878b) (w 0xeaa0b3c1670755 0x4c41d542b7856e 0xc1e18383aa8263 0xeaa1e7c44b0755)) (q (w 0x9ec1d540fd81fa 0x8041a6832e84f7 0x1cc0178024869b 0x5ba017c1cf0222) (w 0x1ce06e834f08fe 0x5b2056c0ad01d1 0x7141b580dd807e 0x6041c640e98316))) (q (q (w 0x37e0d680de8223 0x11f20e2c47d03a5 0xca1a7c0fd0026 0x10e41518027005a) (w 0xe2c0ba81a908fa 0xe3a013c18b01a6 0xbc41b1402d88fa 0x6a6043844482eb)) (q (w 0x1721c5c3270971 0xad4151847d08da 0xad60a0817d084e 0x29a04cc099091d) (w 0x5ec0ab40a7834a 0xd3c18941a58282 0x35402a84268627 0x64c0aa40558546)))))))) (q (q (q (q (q (q (q (w 0xdb21a7c1790282 0x25c1d3438d881e 0xdce1b983a6812f 0xe9a11dc23b074d) (w 0x2541d3437586ea 0x24604883a6812b 0xe9a1b7c36f074d 0x98c1d341f783ee)) (q (w 0x98613083a684c7 0xe9a132c265074d 0x7ec1d3427784ee 0x9e613c83a683f7) (w 0xe9a13ac275074d 0x8d41d342398472 0x27604e83a6846b 0xe9a045c08b074d))) (q (q (w 0x2141d340898112 0x27e04f83a6810b 0xe9a04dc09b074d 0x9f41d342818502) (w 0x9fe13f83a684fb 0x9b2135c26f04d5 0x9bc11e426d84de 0x89616a8224847b)) (q (w 0x1062137c17f0549 0xcfc0d342a5867e 0x2660c58098834f 0xc4a19ec33d0269) (w 0x62c02a43138316 0x7ae0f5829e80ab 0x8620b9c33b02e5 0x6fc07b42198596)))) (q (q (q (w 0x31c22f830701b2 0xcba14fc14105a2 0x91a125c24b049a 0x6ac08f4245848a) (w 0x11f2123c1cf03aa 0x11640f04307813e 0xa02197c13101b2 0x28c07143a783ee)) (q (w 0xe161bf83848147 0x9a20bac34702e9 0xb6c0f442698522 0xf460fd830a8757) (w 0xf4e0fd82790389 0xf56045809f0049 0xd7a1ebc1210615 0x7d4251435f8666))) (q (q (w 0xb4c09480f683eb 0x3de05f817b01b2 0xf9e23e809f04dd 0x976115825d02e5) (w 0xaaa0bac26102e9 0x7e401642ab8586 0x2340328024805b 0x8ec10440658076)) (q (w 0xf6617283d8811b 0xa421f4c3750935 0xdd41e943ef818e 0x11f424080fa87a7) (w 0xb6c15540fb86a2 0x8dc0f342db85ba 0xf9e1ba83e685bb 0x4cc1f383750399))))) (q (q (q (q (w 0x2740e943e782fe 0x48c15143f186ea 0x62c09981ca8247 0x26c044802487e7) (w 0x15400981c48113 0xc4a04dc18301ea 0xc8401642b7856e 0x172016c0110026)) (q (w 0x60c1b58087007e 0x5a402e4313805a 0xb418980f500aa 0xc741c7402d8306) (w 0x60c16a80ff0026 0x5a60e081c9005a 0x77c08681ed0209 0x60c032819d041a))) (q (q (w 0xad402e80110006 0x10a421381c900ae 0x60c0168171063e 0xff2082c1690382) (w 0x6403a82eb04ba 0x44418080330006 0x35406983f1004a 0xfc02c80f501fe)) (q (w 0x15c0b481050076 0x70422a81c9056e 0x17200cc02d0306 0x11f400980f502d6) (w 0x15c0c1813307e6 0xe3c24680198032 0x3a407a801308fa 0x17a016c02d0306)))) (q (q (q (w 0xa8c0c180990892 0x6600c802d01aa 0x8ac16183350961 0xce0918054805b) (w 0xfc0b5844f0049 0xdac0df80dc80ab 0xcc13781830136 0x6402a40578032)) (q (w 0x71202ac05701aa 0x640c1801301e2 0x15402e80570066 0x5b200cc1830066) (w 0x60c077801308fa 0xa8c02e40138032 0xce01d8183084e 0x15604e823b00c5))) (q (q (w 0x78c20b825d0685 0xadc00c80c90182 0x1761ec83fc80af 0x32406f80c100ae) (w 0x15e0c180550032 0x60c02a825d056d 0x2cc05b834280ab 0x105c00c80550006)) (q (w 0x15c01982b703c6 0x2dc06f805c80ab 0x15400180190166 0x372019c03300ae) (w 0x7ec14040558356 0xa02ec47d00af 0xcc009803b000e 0x16410440638032)))))) (q (q (q (q (q (w 0x18c0798027063e 0x4e01980130032 0x1a200cc0110965 0xd411380770492) (w 0x60c021820700ca 0x4411b8060804f 0x9a008c0430306 0xb9c06a80d903c6)) (q (w 0x44001814908b2 0x60c1a880430862 0x28c18c4011874a 0xa2013c16d02e2) (w 0x10f2014c17d0282 0x7ec1864033846a 0xdd41ea81d280b3 0x1fc119805280c7))) (q (q (w 0x1a61ea827e80cb 0x9fa03ac14707d9 0x2ac075407783f6 0x22c2224099859a) (w 0xbe01781cc8137 0xdd40e7809b0399 0x2ce16680ea8137 0x30610082290411)) (q (w 0x1aa069c3390821 0x80402640018002 0x80411e404d840a 0x1d61a8807480d7) (w 0x1ae106806b041d 0x18602f84a100c1 0x37600884170799 0x76206fc2350439)))) (q (q (q (w 0x4b41ce40e9870a 0xcbc06c802a81d7 0x36614b83dc8057 0xe72061c0c30739) (w 0xcd412d40bb8176 0x3c6120825481df 0xe72079c2970769 0x4bc1ce40cd819a)) (q (w 0x3fe23e81cc81eb 0xe72082c2c50559 0x43604e818707d2 0xe2088c2330765) (w 0x21c020412386f6 0x3b2043c18b0046 0xe72059c0b30212 0x6641ce40ed8326))) (q (q (w 0x4b60cb839c8213 0xe7205fc0bf0739 0x32c1ce41298252 0x2e605c839c8197) (w 0x66a097c1070339 0x43c1ce4107820e 0x42e085839c821f 0xe7200ec01d0739)) (q (w 0x40c1ce4127824e 0x406080839c8207 0xe7200dc01b0739 0x47c1ce41218242) (w 0x5a6221839c823f 0xe720b5c2af0739 0x11741ce416d8702 0x64e0f9839c82fb))))) (q (q (q (q (w 0xe720cbc2bb0739 0x8941ce41998442 0x54e0a9839c8337 0xe720c8c1910739) (w 0x9cc1ce419d8776 0x59e0b3839c838b 0xe720e4c3c10739 0xd3c1ce41f3848e)) (q (w 0x3de07b839c840f 0xe72067c0cf0739 0x641ce421d87ae 0x88605c800c8033) (w 0xa112c0cb0991 0x562119c1450196 0x1322112c19d044a 0x83205cc0cb0172))) (q (q (w 0xa42065c2b9044a 0x40c16f424185aa 0xdc12141038526 0x5fc08a80628487) (w 0xc32123c13305aa 0xb041d4425b83ee 0x9ce129839884df 0x10ec0e1801b00e1)) (q (w 0x9cc09684b5038a 0x8c41d6837101d6 0x2e605c820a8387 0x7820e2c1fb0439) (w 0x2fc0d242938422 0x62c20d83c6855b 0x25c1cc42af836e 0x5c00f804c812f)))) (q (q (q (w 0x7e20a828e802f 0xe6406681090921 0x9ce0ca8272809b 0x2a606d81010151) (w 0x3e206dc41f03dd 0x4b41cc41018232 0x24604883988233 0x1252096c1750759)) (q (w 0x3641ed4175800a 0x1419f83da851f 0xcac0038482856b 0xabe15783f0800f) (w 0xade09e84a90299 0xc3418582d705e5 0xb0617983088577 0xdf207dc17f01f5))) (q (q (w 0x2e2060c04f0182 0x61c23540b98442 0x92c01a42218476 0xe62125c0470402) (w 0xc1c04d42cd8926 0x26e0bc8375086e 0x16623e81bf00b1 0x232038c0710731)) (q (w 0x127411241bf8406 0xcb411242038412 0xb7e1938468844b 0x53a131c2630759) (w 0x13540a7c13d0486 0xb418b838c8487 0xdf400283a5042a 0xeb2002c04f0066))))))) (q (q (q (q (q (q (w 0x9c407842f386de 0x4a4169801881e3 0x2b608e80ac8033 0x7aa138c2ff0741) (w 0xbc0b841eb83da 0xbe0bc81410646 0xeb20b8c2430751 0x140b841ed84c2)) (q (w 0xa4c098400589aa 0xd4417341318022 0x1560c0805482e3 0x452067c28b019d) (w 0x5fc14f41158026 0x98616a83ee8487 0xa82054c0bb0151 0x31410442938176))) (q (q (w 0xa7e1a082aa818b 0xaa155c33705b5 0x4c123402b8262 0x1660e080588263) (w 0x5ca0e0c1490495 0x51c03941738456 0x91e1a583ac80e7 0xeb2125c3490759)) (q (w 0xd541d642db86a6 0xbfe1a383ac85cf 0xeb2180c3710759 0xbc41d6430786c2) (w 0xbbe17783ac85e3 0xeb217ac2f50759 0x99c1d641ad835a 0x6d60da83ac84cf)))) (q (q (q (w 0xeb20d9c1b30759 0x6c41d641af835e 0xc4e1b983ac8363 0xeb2132c2650759) (w 0xd941d643178636 0xc761b383ac8637 0xbe218fc3630759 0xd6413642f986b2)) (q (w 0xc861ac835684db 0xe62033c0670731 0x6541cc401d803a 0x23e0478398832b) (w 0xe62049c0930731 0x20c1cc401b8036 0x25604a83988107 0xe62042c0850731))) (q (q (w 0x1bc1cc41098212 0x4be036812e80df 0x41a050c06d0141 0xb5c178406d80da) (w 0xb5e17a8024820f 0xba41788285053d 0xc2c083830c850b 0xba418b410784ea)) (q (w 0x8b611681e484eb 0x1c2191c3250119 0x98c10f43258036 0x3f210fc201046a) (w 0xb0207ec17f0266 0xb6c0f742c1824a 0x6b418e432f85ce 0x4b40f7431d848e))))) (q (q (q (q (w 0x92096c2f3065e 0x11aa19bc1b1035e 0x92c06f43398476 0x92c18f40df84c6) (w 0x2c038433f84c6 0xd0e08482028683 0xd1e0d6831303a5 0xd2617883010635)) (q (w 0x4de09b830103a5 0xd2e1f5800507bd 0xd121a7c005073d 0x50c0a28003097a) (w 0x4a40874353869e 0xc25e800b0922 0x6dc15c800d009e 0xd3c1a981450286))) (q (q (w 0x8d42438496836f 0x4e40db810904a6 0xd4c19682090282 0x9941b54139869e) (w 0xba407782f0836f 0x3be1798263062e 0xbfc19b832f0691 0x6b4123831a846b)) (q (w 0xd2609f83da8573 0x8ac1de8257042d 0xd4e18b826307be 0xaea1aac1f70615) (w 0xaee04a80250242 0x3fa1abc0930049 0x7cc0418093023e 0x6b4123802e81ff)))) (q (q (q (w 0x1a60fb8068805f 0x85c181825704e9 0xbc418441f3833e 0x7600e807083ef) (w 0xbc213ac3410195 0xc2a082c2e9020a 0xd060e8830384ee 0xefa1acc1d703c9)) (q (w 0xc9423e4361888a 0x73c0d8811e86c7 0x7da1b3c1d506cb 0x7de09982d30626) (w 0xfc2021c043043d 0x98c025421f8302 0x5bc16f8149063a 0x22c1ea80d5084e))) (q (q (w 0xc4c0bf8013048e 0x10c0ba404b835a 0x40374043877a 0x2c0ef826503da) (w 0x24417983a704fa 0xaea000c23b041e 0xea2037c279010a 0x1bc13a408b82ee)) (q (w 0x22c1ee81090406 0x141cb406f85e6 0x25416b821c8117 0x80c13a8279010a) (w 0xe7a042c2f30212 0x403780850116 0xf1a037c3a905ca 0x41d78005010a)))))) (q (q (q (q (q (w 0xea4172806f0796 0x99409081068003 0x21603684c480df 0x22e1d48177073d) (w 0x214263803b0171 0xe82014c2470052 0x22c11d8029052e 0x92014c3a30002)) (q (w 0xee0d981b5038a 0x3cc22b81a10741 0xe9c07a80a0810b 0xc5c197826500de) (w 0x1be01480010636 0x67c037839505e1 0xe5c03f82470376 0xea400082cb010a))) (q (q (w 0x1ba045c3a30052 0x22c19a82f10076 0xe8c0148085048e 0xbcc1d482e50002) (w 0xbc40b340018736 0xee084815a8053 0x642037c0bf0312 0x62406240858212)) (q (w 0x24611d80010117 0xea417982bf0051 0xb9404880430002 0x54a021c3970752) (w 0xf7a042c0850212 0xcd40f180df062a 0x44417082f30052 0x13c1d48001010a)))) (q (q (q (w 0xe8c0218139000a 0x10c03283a905ca 0x60407f40018746 0x10e07584888053) (w 0x99401f838b0639 0xba032c347023e 0x4140e2409181da 0x25618981b1066e)) (q (w 0x4ec189810506a5 0x2561d48001012a 0x2741898057066d 0xbbc246831a80af) (w 0x7b40f782db0143 0x9f40008313074e 0xebc04e823b00ae 0x2560008313012a))) (q (q (w 0xc4c04e818706cd 0x71419b40bf81da 0x3ac18981d10362 0x6bc1a08316818b) (w 0x41407580c507aa 0x3b405f83af0626 0x2561a28001012a 0x3160d6817707b5)) (q (w 0x3561ed80eb043d 0xea405f80c502ee 0x4640e840bf8002 0x5dc1d940c5812e) (w 0xea400083130122 0x2fe04a80bf076a 0x6b40c0809d00c9 0xc4c1e483af048e))))) (q (q (q (q (w 0x38c0a384b880cb 0x19201fc03f00aa 0xd1404a8001017e 0x7ec183821c80ab) (w 0x27c0fd827f00cb 0x418981b1066e 0x744076818e812b 0xbd410e40bf83a6)) (q (w 0x2fc071c3d504ee 0x13c1898265023e 0xf5407580be81eb 0x25407a831705ea) (w 0x25602780010626 0xa1418981ad06a5 0x244131817707be 0x15404a83a90626))) (q (q (w 0xbd403440f58002 0xb9c0d6831703de 0xc4c04a831d05b6 0x1a602a80f50002) (w 0x9941898065066d 0x99418980e280cb 0x38e23783c6812b 0x31404a80bf0122)) (q (w 0x3ac027831300ca 0x27c03b40658002 0x1de0008313066e 0x18c05f817901c5) (w 0xc5c06282f507aa 0x1a4075806500ee 0x15402780010626 0xf4202ac3a905ca)))) (q (q (q (w 0xcdc0d8836b0626 0x1dc0008055060e 0x1a610b83de80cb 0x1de0f180df06f9) (w 0xee2048c18b03ee 0xa141ef4095850a 0x2561d4809508de 0x1a204fc2eb0771)) (q (w 0x31412b809f08de 0x4cc0c2818b0626 0x40fb83350752 0x1a404a831680d3) (w 0xc4c062818b030a 0x24407780010266 0x19417280010752 0xc5a034c3a900aa))) (q (q (w 0x18c0e982f50606 0x4189813300d2 0xd1a000c06500aa 0x1560bf804b0266) (w 0xc4c18e81b7068d 0x1a6129800080cb 0x93c1c482530245 0xe7c05782e102a2)) (q (w 0x77a048c0010752 0x5540cc805b003a 0x4241018225041a 0x8cc02d803a803b) (w 0x834005801d00e2 0x4240ce82250406 0x94c1d482e5003b 0xe6c1cb80910002))))))))) (q (q (q (q (q (q (q (w 0xe8c26a80008077 0x12640ac403b8076 0x694079405b816a 0xe414c815080e3) (w 0x8bc25b837903ca 0xe5c129806f073e 0xec00083a90592 0x94c042839e8073)) (q (w 0x4e4002804f0076 0xb941d180390002 0xfc01240398752 0x6b412382a3026e) (w 0xfe17a803b8302 0x1be0d88361066d 0x73a048c12503a5 0x1be03781cd0352))) (q (q (w 0x7340ea8093066d 0xb9c22a826a8127 0x20c1ab4095864e 0x65401783a08107) (w 0xa608c8028805f 0x27e049808f06c9 0x27c0498127075d 0xe6a04fc3010232)) (q (w 0x27c1cb80390316 0xc5a04fc3450072 0xfc01182b9012a 0x3ac04940238076) (w 0x9c201fc1190602 0xe40bb839b02fe 0xd1401c803f0752 0x43a034c39f00d2)))) (q (q (q (w 0x32c00581f10986 0x41411283090616 0x3b418080eb005e 0xd14034809f0072) (w 0xbe180806e8017 0x2e00082530015 0x401c83450385 0x12ec11340018016)) (q (w 0x11bc08c400b82e2 0xccc08b403987ce 0xe41d040698002 0xe61cb834500d2) (w 0x1a610b835b0255 0xd14037c193073d 0xe0c13e40398072 0x67c08682b50476))) (q (q (w 0x4094809d03a6 0xdd40c583450026 0x132c1ee40398072 0xe5c0a783a88127) (w 0x41998394812b 0x2d61d4809f857a 0x3dc04a83b107b9 0x401c8345016a)) (q (w 0x38e0d183dc817f 0xf8a04ac095051d 0x3d621280ef827e 0xfac1f18069053d) (w 0x2034c0c10666 0x3d404240f781de 0x25407b8139010b 0xe41cb8345017e))))) (q (q (q (q (w 0xbac1d440958002 0x2410d40bf8022 0x78405f82d30032 0x8440c183450476) (w 0xe8a004c0950022 0x10b41d040118072 0x440458001073e 0xe6c00480950476)) (q (w 0x109407881ba8013 0x4600081a306ee 0x2bc0a88037072d 0x63c1ba81d48033) (w 0x3ac04b81190296 0x240738019068a 0xd8c06240398752 0x3ac04b811906ea))) (q (q (w 0x2400c8039068a 0x41a480198752 0xb2c1ac80ca8073 0x3b400480c10752) (w 0xed201cc039068a 0xe601c8001027e 0xe4045c207073d 0x56a00cc019068a)) (q (w 0x3b40c384ab0172 0x9f412b82a48073 0x6411d809d0002 0x17204ac3a106ea) (w 0x5740bb80d506ea 0xe404e80090752 0x2541a280190476 0x109401cc3a30033)))) (q (q (q (w 0x57a02ec001072e 0x131c07b83a10346 0x41a284130172 0x2541f0839e812b) (w 0x6402e83a90596 0x1fc029405d8012 0x8ec1cb803900a7 0x4202ec05d0452)) (q (w 0xea401c839705c2 0x24c078835e8023 0x75c10c82e101c6 0x4411d820f003a) (w 0xd1400083a900ba 0x872004c0190012 0x9c41cf401185d2 0x3ac1b181ca8033))) (q (q (w 0x7608c808f0302 0x2c201cc0d30741 0x240d382a505c2 0xe8413780010752) (w 0x9c4037839a80bb 0xc9202ec34500ba 0x3fc07e847d038e 0xe6c1a2811902fe)) (q (w 0x22a037c0b500ba 0x1740378177068a 0xec4000405d8752 0xea404f805d0746) (w 0x412980088003 0x8d2004c2950003 0x4fc17883010062 0xa2416781eb0742)))))) (q (q (q (q (q (w 0x99c13440318002 0xc7c01080e103c2 0x8d419782b30562 0x7ac17f82f10602) (w 0x1760008289059e 0x2037c1c90001 0x31c02d404d809a 0x414482d1089a)) (q (w 0xf2c05383c880b7 0x22e063827a80ff 0xe8a03fc00100fe 0xe4c0774095837a) (w 0xc4147806f00fe 0x42402d804c80ff 0x22c000404f809e 0xbc4158408b8736))) (q (q (w 0x7ac1e7812c813f 0x417f8289059e 0x22c04a803303c2 0x1b402d404f809e) (w 0xa44096405b8736 0x414482cf03d6 0x1bc02d82530132 0xc4147807f009e)) (q (w 0xac41a681e08063 0xb3c17881eb065e 0x13e00082ff0512 0xd2402e81970001) (w 0xf406b83c280b7 0x21c02f804106d6 0x411b818b011e 0xf40f0809e807b)))) (q (q (q (w 0x416882ff0512 0xf4097802e807b 0x16c1a4805d0316 0xc41d983db01b2) (w 0x40c3801e805f 0xbc018839704e6 0xce411d8112803f 0xc41cb8187003e)) (q (w 0xeda00fc001005e 0xb74001403d81e6 0xcb40a2814303c2 0xb3c178804f0562) (w 0x1fc00082ff0512 0xc4017801f007a 0x404c836c803f 0xc603c826c805f))) (q (q (w 0x3401380450889 0xb041e2805900c6 0xb3c18c807306da 0x94c04d800106ea) (w 0x5e416682430666 0x2006c0010282 0xb540004027818e 0x1061458000807b)) (q (w 0x2022c28d0001 0xa84000405b854e 0x17e0ee800080bb 0x2036c29d0001) (w 0x240ec406f83b6 0x1e605e800080e7 0x203fc0c90001 0x11340004087816e))))) (q (q (q (q (w 0x23e00481e88117 0x204ac16b0001 0x137c000409982da 0x27e0f380008137) (w 0x2053c30f0001 0x66c00040af8622 0x2d620280008163 0x2007c00f0001)) (q (w 0x2410940b78662 0x2f61c380008173 0x205fc0d10001 0xbb400040c786da) (w 0x32e13080008193 0xeaa068c2690001 0x2407440d58012 0xae01580008013))) (q (q (w 0x206bc1690001 0xa4c00040bb8176 0x336066800081b3 0x2070c17d0001) (w 0x2a400040c38186 0x38e09880008153 0x2074c2410001 0x1c00040ed860a)) (q (w 0x1d603a8000800f 0x2067c0cf0001 0x341cf40018442 0x504027400d803e) (w 0x3600f839f001a 0xf2a015c02b0735 0xbc015817b0762 0xe7c0068141009e)))) (q (q (q (w 0x1304063400d803e 0x704001400d801a 0xae02f806a803f 0x11c11380310069) (w 0x7e0a48201003e 0x9f2017c0e50735 0x5c030403183da 0x5e057820906d2)) (q (w 0x10a027c2530231 0x34c1ed404386ea 0x10602081ee80c3 0x4c01d83010121) (w 0xee00681ad0302 0x12e025817f00c9 0x6c052801501f1 0x30c087805f0216))) (q (q (w 0x3409981190162 0x22c19580fa80cb 0xf7c0058003001e 0x32419d81e304ba) (w 0x3401e817f0266 0x7bc03380348017 0x1bc0fc8003008e 0x3a4100802b041a)) (q (w 0xe9409e814d0156 0xf4099825d0192 0x64009800b02fe 0xd2005c253001a) (w 0x11c11380410492 0xc03781f9003e 0x8040f1802b00d6 0x1ea007c00d06a2))))))) (q (q (q (q (q (q (w 0x91423e80250092 0xc84041801b049a 0x1d404c80a9021e 0x6e02281470176) (w 0x4641008351001e 0x7c09a83de803f 0x3ac006833b0222 0xf1c15480b304a6)) (q (w 0x3ac00d401f801a 0x13c00783510402 0x25404c80da801f 0x13c075802b0436) (w 0x94c00c800f047a 0x3c005802e801f 0x2e0058019003e 0x3e006825d07bd))) (q (q (w 0x37200dc2530039 0x340f1825d01ca 0x340f18417001e 0x2e00c800b0036) (w 0xfc0c7803d00c9 0xc5a007c2530016 0x20c17a830b03ea 0xc0407581d100fa)) (q (w 0x3c0d6822f0232 0x20a007c2530016 0xf409981d3022a 0x2cc1e3401b82fe) (w 0x3c16183010036 0x340058019035a 0xc0400d802e803b 0x3c00e800b035a)))) (q (q (q (w 0x8a007c2530032 0x6b40c080130602 0x2c0078019001a 0x38c02c83e68017) (w 0x5408082f8801f 0x4e006805f01d2 0x2c01e800f0031 0x7ec008400f8736)) (q (w 0x67c0d5847d06ba 0x25c021401186ea 0x4406240198232 0x64008c37501d6) (w 0x3c07383350016 0x94405c4019801a 0xb1419a80190037 0xe7c072800d001e))) (q (q (w 0xa40304019801e 0x5841d0401d86ea 0x3ac00880c5027a 0xcd400e800d06ea) (w 0x29c1044011801a 0x94404782d90476 0x3941cf40118022 0x64007800b0022)) (q (w 0x340f180de801f 0xf7c0f9812a8023 0xcbc02583db0022 0xb0c01e813304b6) (w 0xc4c19a83c70222 0x46006800b001e 0xc4c19b81fb01d9 0x7603b800c8033))))) (q (q (q (q (w 0x2c02a82710021 0xcba008c39b001e 0xf7c19f811b06aa 0xf6c0b28105058e) (w 0xc4c138800d0766 0x7e005800f0022 0xc4c07280eb0189 0x7c0058011035a)) (q (w 0x142008c39f001e 0x4400e8397006e 0x46005800f073e 0x39c0998019055d) (w 0x8e016800c803f 0x98c11c8057062d 0xf1c082802307be 0x7e1ed8313003e))) (q (q (w 0xc4c0c5801908ed 0x40c10d4023813a 0x7bc17782db019e 0xc4c11d8031074e) (w 0x58c1cd4025813a 0xadc00f8023004a 0x3c00f8023004a 0xea00fc00b0022)) (q (w 0x3c008801f013a 0x4c02d400b8016 0x61401380b50612 0x3e01e81330016) (w 0x8ec05f80790435 0x600581870002 0x8400a800702ad 0x4cc05b801900c6)))) (q (q (q (w 0x2c0138185007a 0xb8c1288008800f 0x2c16680388013 0x4e1ba801184a6) (w 0x35c00780b30735 0xb0c01c814102f2 0x3e00680130016 0x8341e9806d0619)) (q (w 0xa6c00881790412 0x132409280390016 0xc4c14d80790146 0x91c0d6816f0022) (w 0x2c01c81790282 0x5e405f4013801a 0x1c009800b0072 0x2003c00f0022))) (q (q (w 0xe8c000c0070022 0x24a005c34f000f 0xe5c00380050102 0x2c1cb40058002) (w 0x3e05c800c8017 0x3c004c009050d 0xd2c0b9822d04be 0x3419d82c30066)) (q (w 0x161cb80050002 0xe5c11884d7000d 0x2f40198068801f 0x4013805d0506) (w 0x141cb803d001a 0xaac1f54011801e 0x134128808f0066 0x4008800f000a)))))) (q (q (q (q (q (w 0x7fc0044011801a 0x4401983eb045a 0x3c060833b0586 0x26000800d072e) (w 0x4e400282ad0109 0x4600083970012 0x26c11f805304a9 0x30400882e300b6)) (q (w 0x9c0048397001e 0x4600280cb007a 0x4400284250099 0x160008009072e) (w 0xe4c009c3150799 0x304171833b0066 0x14029800d072e 0xe5c00780c10022))) (q (q (w 0xb0c00d40058012 0x4e40384009866a 0x334084804d01c2 0x46000800b000e) (w 0x3419a831507c9 0xb8c01980bd01a6 0x440078005003a 0xcd4009400b8016)) (q (w 0x4741634013801a 0xcc171800b0026 0x440078005003a 0x1c029800d000e) (w 0xe5c002800f003a 0xbdc19e83a4800b 0xb6c081400b800a 0x82c001809b05de)))) (q (q (q (w 0x8dc04f8223083e 0x140f1824b0402 0x96405c400f801a 0x3c19a83a50586) (w 0x792005c00b001a 0xb0c223837f00e6 0x8bc005800d05c6 0x34404d841c8017)) (q (w 0x2c0df823b01d2 0x1fc10d400f800a 0xf40074011810e 0x2341028016801f) (w 0x14005823b05ee 0x440074013831a 0xe6c002800b0476 0xf7c1158214801f))) (q (q (w 0x8240fe8033066a 0x34002800b0476 0x600080128023 0x22417d82fd0501) (w 0x8ec05480d90206 0x2b2009c0050016 0x4009800d058a 0xca4001809b0022)) (q (w 0x2bc1c8820f093a 0x6fc003823b0826 0x14005800f01ce 0xd7412880d48003) (w 0xcd4005823b0686 0x68c00680050002 0x3c0038393000e 0x8ec00483428007))))) (q (w 0x14006800b0002 0xe9c05081ee8003 0xc8c0df823b05e6 0x140cf807d0016) (w 0x3c08e84630372 0x380030002 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2471332 : (runProg 5 (evenMask 217) (s2471332,get4 s2471332 0) p2471332).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h3 h28 h29 h30 h33 h56 h58 h60 h62 h64 h74 h93 h100 h106 h120 h122 h126 h188
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u9 := (R u3 (R u1 Z9 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u23 := (R u7 (R u3 Z312 3) 7)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u61 := (R u62 (R u57 (R u29 Z3112 29) 57) 62)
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
  have u97 := (R u3 Z3912 3)
  have u36 := (R (R u3 Z3915 3) u100 100)
  have u39 := (R u3 Z3917 3)
  have u103 := (R u3 Z3918 3)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have u54 := (R (R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64) u190 190)
  have u46 := (R (R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64) u190 190)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have u38 := (R u54 (R u46 (R u37 Z1913 37) 46) 54)
  have u110 := (R u46 Z2329 46)
  have u118 := (R u54 Z2753 54)
  have good : Claims4 f s2471332 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R u121 (R u106 Z2093 106) 121),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z777,(R Z2487 u110 110),Z777,Z777⟩,⟨Z1050,(R u120 Z2902 120),Z1050,Z1050⟩,⟨Z1426,Z3661,Z1426,Z1426⟩⟩,⟨⟨(R u71 Z321 71),Z2219,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z805,(R (R Z2589 u118 118) u122 122),Z805,Z805⟩,⟨(R u120 Z1212 120),(R u121 Z2938 121),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u29 Z1554 29),(R u3 Z3905 3),(R u29 Z1554 29),(R u29 Z1554 29)⟩⟩,⟨⟨Z526,(R u46 (R u37 Z2278 37) 46),Z526,Z526⟩,⟨Z902,Z2651,Z902,Z902⟩,⟨(R u121 Z1265 121),(R u57 Z3013 57),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1636,Z3959,Z1636,Z1636⟩⟩,⟨⟨(R Z596 u74 74),Z2411,(R Z596 u74 74),(R Z596 u74 74)⟩,⟨(R Z964 u67 67),(R u62 (R u54 Z2758 54) 62),(R Z964 u67 67),(R Z964 u67 67)⟩,⟨(R (R (R Z1363 u19 19) u28 28) u155 155),Z3257,(R (R (R Z1363 u19 19) u28 28) u155 155),(R (R (R Z1363 u19 19) u28 28) u155 155)⟩,⟨(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z4029,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R u106 (R Z2166 u74 74) 106) u110 110) u122 122),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z791,(R u121 Z2516 121),Z791,Z791⟩,⟨(R u54 Z1089 54),(R u120 (R Z2907 u118 118) 120),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1434,Z3670,Z1434,Z1434⟩⟩,⟨⟨(R u71 Z365 71),Z2223,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z859,Z2594,Z859,Z859⟩,⟨(R u120 Z1221 120),(R u121 Z2942 121),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z1584,(R u3 Z3927 3),Z1584,Z1584⟩⟩,⟨⟨Z538,(R u101 Z2317 101),Z538,Z538⟩,⟨Z906,(R u60 (R u36 Z2661 36) 60),Z906,Z906⟩,⟨(R u121 Z1277 121),(R u121 Z3037 121),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1647,Z3982,Z1647,Z1647⟩⟩,⟨⟨(R (R Z649 u69 69) u93 93),Z2427,(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,⟨(R (R (R Z992 u19 19) u28 28) u148 148),Z2806,(R (R (R Z992 u19 19) u28 28) u148 148),(R (R (R Z992 u19 19) u28 28) u148 148)⟩,⟨Z1381,Z3261,Z1381,Z1381⟩,⟨(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39),Z4049,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39)⟩⟩⟩,⟨⟨⟨Z181,Z2170,Z181,Z181⟩,⟨Z797,(R u121 Z2529 121),Z797,Z797⟩,⟨(R u71 Z1161 71),(R u57 Z2922 57),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1445 u124 124),Z3854,(R Z1445 u124 124),(R Z1445 u124 124)⟩⟩,⟨⟨(R u71 Z370 71),(R u60 Z2242 60),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z882,Z2641,Z882,Z882⟩,⟨Z1225,Z2999,Z1225,Z1225⟩,⟨Z1589,Z3941,Z1589,Z1589⟩⟩,⟨⟨(R (R (R (R Z570 u4 4) u11 11) u28 28) u140 140),(R u62 (R u46 Z2339 46) 62),(R (R (R (R Z570 u4 4) u11 11) u28 28) u140 140),(R (R (R (R Z570 u4 4) u11 11) u28 28) u140 140)⟩,⟨Z910,Z2677,Z910,Z910⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u121 Z3041 121),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z1656,Z3998,Z1656,Z1656⟩⟩,⟨⟨(R (R Z704 u74 74) u110 110),(R u46 Z2439 46),(R (R Z704 u74 74) u110 110),(R (R Z704 u74 74) u110 110)⟩,⟨Z1002,(R u120 Z2837 120),Z1002,Z1002⟩,⟨Z1390,(R u120 Z3299 120),Z1390,Z1390⟩,⟨(R u101 Z1932 101),Z4141,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩⟩,⟨⟨⟨Z284,Z2205,Z284,Z284⟩,⟨Z801,(R u54 Z2560 54),Z801,Z801⟩,⟨(R u71 Z1174 71),(R (R (R (R u57 Z2929 57) u58 58) u61 61) u185 185),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1543,(R u3 Z3897 3),Z1543,Z1543⟩⟩,⟨⟨(R (R (R Z462 u2 2) u9 9) u42 42),Z2256,(R (R (R Z462 u2 2) u9 9) u42 42),(R (R (R Z462 u2 2) u9 9) u42 42)⟩,⟨Z895,Z2645,Z895,Z895⟩,⟨Z1235,(R u60 (R u57 Z3003 57) 60),Z1235,Z1235⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z3952,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩⟩,⟨⟨Z581,Z2383,Z581,Z581⟩,⟨Z952,Z2700,Z952,Z952⟩,⟨(R (R Z1339 u74 74) u122 122),Z3211,(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u38 38) u42 42),Z4016,(R (R (R (R Z1737 u2 2) u33 33) u38 38) u42 42),(R (R (R (R Z1737 u2 2) u33 33) u38 38) u42 42)⟩⟩,⟨⟨(R u71 Z746 71),Z2479,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1019,(R Z2858 u103 103),Z1019,Z1019⟩,⟨Z1421,Z3415,Z1421,Z1421⟩,⟨(R u120 Z2053 120),Z4148,(R u120 Z2053 120),(R u120 Z2053 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u121 (R u106 Z2096 106) 121),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z787,Z2488,Z787,Z787⟩,⟨Z1056,(R u120 Z2903 120),Z1056,Z1056⟩,⟨Z1428,Z3663,Z1428,Z1428⟩⟩,⟨⟨(R u71 Z330 71),Z2220,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u65 Z840 65),(R Z2591 u122 122),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1213,(R u121 Z2939 121),Z1213,Z1213⟩,⟨(R u29 Z1557 29),(R u3 Z3909 3),(R u29 Z1557 29),(R u29 Z1557 29)⟩⟩,⟨⟨Z529,(R u46 (R u37 Z2281 37) 46),Z529,Z529⟩,⟨Z903,(R u60 (R u36 Z2655 36) 60),Z903,Z903⟩,⟨(R u121 Z1270 121),(R u57 Z3014 57),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1638,Z3972,Z1638,Z1638⟩⟩,⟨⟨(R Z598 u74 74),Z2414,(R Z598 u74 74),(R Z598 u74 74)⟩,⟨(R Z966 u67 67),(R u62 (R u54 Z2762 54) 62),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R (R (R Z1364 u11 11) u28 28) u155 155),Z3258,(R (R (R Z1364 u11 11) u28 28) u155 155),(R (R (R Z1364 u11 11) u28 28) u155 155)⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z4035,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R u106 (R Z2167 u74 74) 106) u122 122),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z794,(R u121 Z2519 121),Z794,Z794⟩,⟨(R Z1124 u118 118),(R u120 (R Z2909 u118 118) 120),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1437,Z3746,Z1437,Z1437⟩⟩,⟨⟨(R u71 Z366 71),(R u60 (R u36 Z2231 36) 60),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z864,(R (R Z2615 u35 35) u179 179),Z864,Z864⟩,⟨Z1222,(R u121 Z2943 121),Z1222,Z1222⟩,⟨Z1585,(R u3 Z3929 3),Z1585,Z1585⟩⟩,⟨⟨(R Z541 u67 67),(R u101 Z2320 101),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨Z907,(R u60 Z2662 60),Z907,Z907⟩,⟨Z1288,(R u121 Z3038 121),Z1288,Z1288⟩,⟨Z1653,Z3984,Z1653,Z1653⟩⟩,⟨⟨(R (R Z651 u69 69) u93 93),(R Z2430 u103 103),(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨(R (R (R (R Z994 u4 4) u19 19) u28 28) u148 148),(R (R (R Z2829 u23 23) u39 39) u56 56),(R (R (R (R Z994 u4 4) u19 19) u28 28) u148 148),(R (R (R (R Z994 u4 4) u19 19) u28 28) u148 148)⟩,⟨Z1384,Z3262,Z1384,Z1384⟩,⟨(R u101 Z1891 101),Z4071,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩⟩,⟨⟨⟨Z184,(R (R Z2191 u35 35) u171 171),Z184,Z184⟩,⟨Z798,(R u121 Z2532 121),Z798,Z798⟩,⟨(R u71 Z1163 71),(R u57 Z2926 57),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1537,Z3866,Z1537,Z1537⟩⟩,⟨⟨Z386,(R u60 (R u36 Z2243 36) 60),Z386,Z386⟩,⟨Z891,Z2642,Z891,Z891⟩,⟨(R u120 Z1226 120),(R u60 (R u57 Z3000 57) 60),(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨Z1597,Z3942,Z1597,Z1597⟩⟩,⟨⟨(R (R (R (R Z571 u4 4) u11 11) u28 28) u140 140),(R u62 (R u46 Z2345 46) 62),(R (R (R (R Z571 u4 4) u11 11) u28 28) u140 140),(R (R (R (R Z571 u4 4) u11 11) u28 28) u140 140)⟩,⟨Z945,(R u120 Z2680 120),Z945,Z945⟩,⟨(R Z1336 u122 122),(R u121 Z3142 121),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z1657,Z4009,Z1657,Z1657⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z2460 u64 64) u176 176),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1012,(R u120 Z2839 120),Z1012,Z1012⟩,⟨Z1391,Z3300,Z1391,Z1391⟩,⟨(R u101 Z1938 101),Z4142,(R u101 Z1938 101),(R u101 Z1938 101)⟩⟩⟩,⟨⟨⟨Z287,Z2214,Z287,Z287⟩,⟨Z802,(R (R Z2565 u58 58) u178 178),Z802,Z802⟩,⟨Z1182,(R u121 Z2935 121),Z1182,Z1182⟩,⟨(R (R Z1550 u93 93) u126 126),(R u3 Z3899 3),(R (R Z1550 u93 93) u126 126),(R (R Z1550 u93 93) u126 126)⟩⟩,⟨⟨Z522,(R u106 Z2262 106),Z522,Z522⟩,⟨Z897,Z2646,Z897,Z897⟩,⟨(R u57 Z1239 57),(R u57 Z3010 57),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z3953,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩⟩,⟨⟨Z591,Z2385,Z591,Z591⟩,⟨Z954,(R u54 (R u37 Z2703 37) 54),Z954,Z954⟩,⟨(R (R Z1340 u74 74) u122 122),Z3231,(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨(R u106 Z1755 106),Z4017,(R u106 Z1755 106),(R u106 Z1755 106)⟩⟩,⟨⟨Z754,(R Z2482 u110 110),Z754,Z754⟩,⟨Z1020,(R u120 Z2890 120),Z1020,Z1020⟩,⟨Z1422,Z3420,Z1422,Z1422⟩,⟨(R u120 Z2057 120),Z4153,(R u120 Z2057 120),(R u120 Z2057 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R u121 (R u106 Z2100 106) 121),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z788,(R u57 Z2490 57),Z788,Z788⟩,⟨(R (R Z1075 u69 69) u93 93),(R u120 Z2904 120),(R (R Z1075 u69 69) u93 93),(R (R Z1075 u69 69) u93 93)⟩,⟨Z1431,Z3665,Z1431,Z1431⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z2221,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u65 Z849 65),(R (R Z2592 u118 118) u122 122),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u120 Z1217 120),(R u121 Z2940 121),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z1560,(R u3 Z3923 3),Z1560,Z1560⟩⟩,⟨⟨Z531,(R u101 Z2313 101),Z531,Z531⟩,⟨Z904,(R u60 Z2656 60),Z904,Z904⟩,⟨(R u121 Z1271 121),(R u57 Z3015 57),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1641,Z3975,Z1641,Z1641⟩⟩,⟨⟨Z626,Z2418,Z626,Z626⟩,⟨(R Z969 u67 67),(R u62 (R u54 Z2771 54) 62),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R (R (R (R Z1365 u11 11) u19 19) u28 28) u155 155),Z3259,(R (R (R (R Z1365 u11 11) u19 19) u28 28) u155 155),(R (R (R (R Z1365 u11 11) u19 19) u28 28) u155 155)⟩,⟨(R (R u36 (R (R Z1842 u4 4) u35 35) 36) u164 164),Z4042,(R (R u36 (R (R Z1842 u4 4) u35 35) 36) u164 164),(R (R u36 (R (R Z1842 u4 4) u35 35) 36) u164 164)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R u106 (R Z2168 u74 74) 106) u110 110) u122 122),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z795,(R u121 Z2523 121),Z795,Z795⟩,⟨(R Z1125 u118 118),(R u120 (R Z2911 u118 118) 120),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z1442 u124 124),Z3810,(R Z1442 u124 124),(R Z1442 u124 124)⟩⟩,⟨⟨(R u71 Z367 71),(R u36 Z2232 36),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z875,(R (R Z2616 u19 19) u179 179),Z875,Z875⟩,⟨(R u120 Z1223 120),(R u121 Z2944 121),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z1586,(R u3 Z3937 3),Z1586,Z1586⟩⟩,⟨⟨(R Z545 u67 67),(R u101 Z2322 101),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z908,(R u60 (R u36 Z2667 36) 60),Z908,Z908⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u121 Z3039 121),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z1654,Z3991,Z1654,Z1654⟩⟩,⟨⟨Z652,(R Z2432 u103 103),Z652,Z652⟩,⟨(R (R (R (R Z995 u4 4) u19 19) u28 28) u148 148),(R u120 Z2833 120),(R (R (R (R Z995 u4 4) u19 19) u28 28) u148 148),(R (R (R (R Z995 u4 4) u19 19) u28 28) u148 148)⟩,⟨Z1388,Z3263,Z1388,Z1388⟩,⟨(R u101 Z1892 101),Z4073,(R u101 Z1892 101),(R u101 Z1892 101)⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),(R (R (R Z2194 u11 11) u35 35) u171 171),(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨Z799,Z2541,Z799,Z799⟩,⟨(R u71 Z1167 71),(R u57 Z2927 57),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1538,Z3868,Z1538,Z1538⟩⟩,⟨⟨(R Z436 u74 74),(R u106 Z2250 106),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z892,Z2643,Z892,Z892⟩,⟨(R u120 Z1227 120),(R u60 (R u57 Z3001 57) 60),(R u120 Z1227 120),(R u120 Z1227 120)⟩,⟨Z1598,Z3943,Z1598,Z1598⟩⟩,⟨⟨Z577,(R u46 (R (R Z2351 u38 38) u42 42) 46),Z577,Z577⟩,⟨Z948,(R u120 Z2686 120),Z948,Z948⟩,⟨(R (R Z1337 u74 74) u122 122),(R u121 Z3143 121),(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨Z1658,Z4011,Z1658,Z1658⟩⟩,⟨⟨(R u71 Z739 71),Z2466,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1017,(R u120 Z2841 120),Z1017,Z1017⟩,⟨Z1392,(R u120 Z3310 120),Z1392,Z1392⟩,⟨Z2011,Z4146,Z2011,Z2011⟩⟩⟩,⟨⟨⟨Z293,Z2217,Z293,Z293⟩,⟨Z803,Z2583,Z803,Z803⟩,⟨Z1193,(R u121 Z2936 121),Z1193,Z1193⟩,⟨(R (R Z1551 u93 93) u126 126),(R u3 Z3901 3),(R (R Z1551 u93 93) u126 126),(R (R Z1551 u93 93) u126 126)⟩⟩,⟨⟨Z523,(R (R Z2274 u100 100) u124 124),Z523,Z523⟩,⟨Z899,(R u60 Z2649 60),Z899,Z899⟩,⟨(R u57 (R u29 Z1242 29) 57),(R u57 Z3011 57),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z3954,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩⟩,⟨⟨(R Z593 u74 74),Z2388,(R Z593 u74 74),(R Z593 u74 74)⟩,⟨Z958,(R u54 (R u37 Z2706 37) 54),Z958,Z958⟩,⟨Z1341,(R (R (R Z3233 u61 61) u64 64) u191 191),Z1341,Z1341⟩,⟨(R u106 Z1758 106),Z4019,(R u106 Z1758 106),(R u106 Z1758 106)⟩⟩,⟨⟨Z758,(R Z2484 u110 110),Z758,Z758⟩,⟨Z1021,(R u120 Z2891 120),Z1021,Z1021⟩,⟨Z1423,Z3613,Z1423,Z1423⟩,⟨Z2064,Z4157,Z2064,Z2064⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R u121 Z2106 121),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z790,(R u57 Z2499 57),Z790,Z790⟩,⟨Z1076,(R u120 (R Z2906 u118 118) 120),Z1076,Z1076⟩,⟨Z1432,Z3666,Z1432,Z1432⟩⟩,⟨⟨(R u71 Z361 71),Z2222,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u65 Z851 65),(R (R Z2593 u118 118) u122 122),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1219,(R u121 Z2941 121),Z1219,Z1219⟩,⟨(R u29 Z1566 29),(R u3 Z3925 3),(R u29 Z1566 29),(R u29 Z1566 29)⟩⟩,⟨⟨Z535,(R u101 Z2316 101),Z535,Z535⟩,⟨Z905,(R u36 Z2657 36),Z905,Z905⟩,⟨(R u121 Z1276 121),(R u121 Z3036 121),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1642,Z3981,Z1642,Z1642⟩⟩,⟨⟨Z632,Z2420,Z632,Z632⟩,⟨Z970,(R (R u54 (R Z2776 u38 38) 54) u56 56),Z970,Z970⟩,⟨(R (R (R (R Z1366 u11 11) u19 19) u28 28) u155 155),Z3260,(R (R (R (R Z1366 u11 11) u19 19) u28 28) u155 155),(R (R (R (R Z1366 u11 11) u19 19) u28 28) u155 155)⟩,⟨(R (R u36 (R Z1844 u4 4) 36) u164 164),Z4045,(R (R u36 (R Z1844 u4 4) 36) u164 164),(R (R u36 (R Z1844 u4 4) 36) u164 164)⟩⟩⟩,⟨⟨⟨Z179,(R (R (R u106 (R Z2169 u74 74) 106) u110 110) u122 122),Z179,Z179⟩,⟨Z796,(R u121 Z2525 121),Z796,Z796⟩,⟨(R Z1128 u118 118),(R u57 Z2920 57),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z1444 u124 124),Z3820,(R Z1444 u124 124),(R Z1444 u124 124)⟩⟩,⟨⟨(R u71 Z368 71),(R u60 (R u36 Z2240 36) 60),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z879,(R (R (R Z2618 u19 19) u35 35) u179 179),Z879,Z879⟩,⟨(R u120 Z1224 120),(R (R u121 Z2945 121) u122 122),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z1588,Z3940,Z1588,Z1588⟩⟩,⟨⟨Z546,(R u62 (R u46 Z2332 46) 62),Z546,Z546⟩,⟨Z909,(R u120 Z2674 120),Z909,Z909⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u121 Z3040 121),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z1655,Z3994,Z1655,Z1655⟩⟩,⟨⟨(R (R Z700 u74 74) u110 110),Z2435,(R (R Z700 u74 74) u110 110),(R (R Z700 u74 74) u110 110)⟩,⟨Z999,(R u120 Z2834 120),Z999,Z999⟩,⟨Z1389,(R u120 Z3298 120),Z1389,Z1389⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z4074,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103)⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),(R (R (R Z2195 u11 11) u35 35) u171 171),(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,⟨Z800,(R u54 Z2548 54),Z800,Z800⟩,⟨(R u71 Z1172 71),(R u57 Z2928 57),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1540,(R u3 Z3895 3),Z1540,Z1540⟩⟩,⟨⟨Z452,(R u106 Z2253 106),Z452,Z452⟩,⟨Z894,Z2644,Z894,Z894⟩,⟨(R u120 Z1228 120),(R u60 (R u57 Z3002 57) 60),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z1606,Z3945,Z1606,Z1606⟩⟩,⟨⟨Z579,Z2382,Z579,Z579⟩,⟨Z950,(R (R Z2697 u100 100) u124 124),Z950,Z950⟩,⟨(R (R Z1338 u74 74) u122 122),(R (R Z3155 u93 93) u126 126),(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨Z1712,Z4012,Z1712,Z1712⟩⟩,⟨⟨(R u71 Z745 71),Z2470,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1018,Z2843,Z1018,Z1018⟩,⟨Z1393,Z3324,Z1393,Z1393⟩,⟨(R u120 Z2051 120),Z4147,(R u120 Z2051 120),(R u120 Z2051 120)⟩⟩⟩,⟨⟨⟨(R u71 Z320 71),Z2218,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z804,(R (R Z2588 u118 118) u122 122),Z804,Z804⟩,⟨Z1210,(R u121 Z2937 121),Z1210,Z1210⟩,⟨Z1553,(R u3 Z3903 3),Z1553,Z1553⟩⟩,⟨⟨Z525,Z2276,Z525,Z525⟩,⟨Z901,(R u36 Z2650 36),Z901,Z901⟩,⟨(R u57 (R u29 Z1248 29) 57),(R u57 Z3012 57),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z1634,Z3955,Z1634,Z1634⟩⟩,⟨⟨(R Z595 u74 74),Z2394,(R Z595 u74 74),(R Z595 u74 74)⟩,⟨Z961,(R Z2748 u118 118),Z961,Z961⟩,⟨(R (R (R (R Z1362 u11 11) u19 19) u28 28) u155 155),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R (R Z1362 u11 11) u19 19) u28 28) u155 155),(R (R (R (R Z1362 u11 11) u19 19) u28 28) u155 155)⟩,⟨(R (R Z1761 u97 97) u100 100),Z4026,(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩⟩,⟨⟨Z770,(R Z2485 u110 110),Z770,Z770⟩,⟨Z1022,(R u120 Z2892 120),Z1022,Z1022⟩,⟨Z1425,Z3635,Z1425,Z1425⟩,⟨(R u57 Z2076 57),Z4161,(R u57 Z2076 57),(R u57 Z2076 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2471332 ok2471332)
