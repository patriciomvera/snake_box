import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s1723602 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 126458065109076) (lf 286725) (lf 286725)) (lf 11879653541) (lf 119311307530437) (lf 16980345020)) (node (lf 82209907429036952849055752) (lf 11879702697) (lf 121510330736797) (lf 3522845)) (node (lf 1279072873855819802) (lf 139100905971885) (lf 1892455) (lf 3359063)) (node (lf 2617548835) (lf 12101424440460528091144) (lf 9298226494919463764140) (lf 125354526933016))) (node (node (lf 11074117765) (lf 129205167055019) (lf 14564368537) (lf 70927023841377)) (node (lf 14161191059) (lf 12148170899) (lf 140202833862815) (lf 3391789)) (node (lf 2214846491) (lf 140200686117023) (lf 15638257893) (lf 3473761)) (node (lf 29140078370853) (lf 5436448837) (lf 16040960233) (lf 98967321215016))) (node (node (lf 110512261111941) (lf 8707709976289488486540) (lf 999920078253867162) (lf 3482023)) (node (lf 7822230220957885309060) (lf 1482921) (lf 1013431976714764496) (lf 3350935)) (node (lf 14966841503) (lf 12953559217) (lf 7315742763) (lf 3309933)) (node (lf 125905424130181) (lf 15906611405) (lf 1007699) (lf 1474612))) (node (node (lf 112711552966797) (lf 12819226795) (lf 68725718491165) (lf 3326223)) (node (lf 32437539397651) (lf 846779546229620890) (lf 15772442787) (lf 3162443)) (node (lf 87046200935750735069642768) (lf 1026932878649892996) (lf 68726792233005) (lf 3391869)) (node (lf 127005338443943) (lf 1728595) (lf 8389615723) (lf 105565599039546)))) (node (node (node (node (lf 1335443) (lf 139653010145376) (lf 1335443) (lf 1335443)) (lf 1400875) (lf 990910679573217476) (lf 70927023792191)) (node (lf 10805715081) (lf 11879686289) (lf 8265136760400524181660) (lf 3178789)) (node (lf 121506840682651) (lf 1564735) (lf 108203214782563847118569510) (lf 3490135)) (node (lf 11476967587) (lf 119310502125765) (lf 69826438291503) (lf 92369446043676))) (node (node (lf 13221798021) (lf 1053944579064422562) (lf 1008925627771322520) (lf 3162371)) (node (lf 86321931657363) (lf 169328347856932) (lf 139652943790238) (lf 3375413)) (node (lf 2080595991) (lf 1144019871287591070) (lf 15638257865) (lf 3375461)) (node (lf 55528894308389) (lf 6241755205) (lf 16040927409) (lf 123156577386536))) (node (node (lf 1155085) (lf 3288719399) (lf 53332555816989) (lf 3178761)) (node (lf 10604437650) (lf 1384601) (lf 1013430876934635680) (lf 3506497)) (node (lf 53328528793625) (lf 55531042054213) (lf 15906726115) (lf 3309935)) (node (lf 125906229436549) (lf 53331750395977) (lf 679987) (lf 125356405981236))) (node (node (lf 148437157003280) (lf 16040583343) (lf 139103322218715) (lf 3408153)) (node (lf 10404369013426501148690) (lf 139101174472891) (lf 59930162274341) (lf 3293515)) (node (lf 123705863954585) (lf 179227241021511) (lf 16980484331) (lf 3506557)) (node (lf 22542605918217) (lf 745555) (lf 8523833403) (lf 126456320278586)))) (node (node (node (node (lf 4630585349) (lf 139654889193596) (lf 4630585349) (lf 4630585349)) (lf 58827831861283) (lf 990910679573102740) (lf 115457138711704186634747966)) (node (lf 14027071633) (lf 1466419) (lf 8523620447) (lf 3408169)) (node (lf 121506840682637) (lf 69823350956079) (lf 1071984270166769830) (lf 3342685)) (node (lf 15235080355) (lf 8560262138234951729288) (lf 17114718443) (lf 102265050841116))) (node (node (lf 40133852209157) (lf 11068262641749675245580) (lf 6241869851) (lf 3252619)) (node (lf 117108525703317) (lf 169328347856932) (lf 12986944728738600452128) (lf 3506485)) (node (lf 6375858207) (lf 70922862583841) (lf 15638241481) (lf 3506533)) (node (lf 55528894275589) (lf 7315496973) (lf 130857723297968) (lf 98967589650476))) (node (node (lf 42334217805837) (lf 4228243495) (lf 53332555767885) (lf 3195149)) (node (lf 1261025489527685128) (lf 11585104751532957909034) (lf 6778806307) (lf 3342661)) (node (lf 53328528777241) (lf 55531042021381) (lf 15772442795) (lf 3391859)) (node (lf 8412526040113556504708) (lf 1513262256791060496) (lf 1728691) (lf 1572928))) (node (node (lf 1187857) (lf 35737416622125) (lf 139103053766813) (lf 3522841)) (node (lf 102814874558611) (lf 103916399599773) (lf 13134568224772871192612) (lf 3244369)) (node (lf 106113677893777) (lf 1646665) (lf 16980484325) (lf 3408255)) (node (lf 10920940892388331929636) (lf 14698569875) (lf 14020102025499227553884) (lf 116561655005256)))) (node (node (node (lf 10000343173) (lf 129204361732267) (lf 1540295950055555094) (lf 17114710238)) (node (lf 1812127763) (lf 3959840803) (lf 6376087583) (lf 3522857)) (node (lf 8117414157133615939724) (lf 106115691405487) (lf 57731273498665) (lf 3342687)) (node (lf 24741763391523) (lf 1925325) (lf 17114718383) (lf 123155772080156))) (node (node (lf 40134926016521) (lf 130303739076749) (lf 14832853147) (lf 3350935)) (node (lf 117110136348821) (lf 12685058197) (lf 123710025212113) (lf 3211583)) (node (lf 14966595743) (lf 1441222253865320480) (lf 15638012073) (lf 3424615)) (node (lf 99517413499043) (lf 14027432077) (lf 974947) (lf 116559775957036))) (node (node (lf 95118293082253) (lf 11879702695) (lf 68725987057693) (lf 3211535)) (node (lf 10805780617) (lf 105015911211163) (lf 15772459235) (lf 3424585)) (node (lf 35736342700049) (lf 125908377247941) (lf 59930565189677) (lf 3449251)) (node (lf 56628003282983) (lf 123709085524113) (lf 974951) (lf 1867876))) (node (node (lf 5435957257) (lf 35737416605713) (lf 139103322218701) (lf 3326235)) (node (lf 981871590655615122) (lf 106115557073053) (lf 1062977070778040484) (lf 3424597)) (node (lf 123708011454609) (lf 44535120437257) (lf 16980484269) (lf 92369177608216)) (node (lf 11342766245) (lf 186923151433810) (lf 1711438235534458972) (lf 138551887888456))))) (node (node (node (node (node (lf 141839281831940) (lf 139652204838996) (lf 141839281831940) (lf 141839281831940)) (lf 11342749833) (lf 121510599237829) (lf 139104060407996)) (node (lf 9731940489) (lf 12953460911) (lf 139103053717661) (lf 3178785)) (node (lf 1279072873855819788) (lf 139100905971869) (lf 108203214782563847118798918) (lf 3408215)) (node (lf 2886000675) (lf 12101532526851584983048) (lf 1957999) (lf 126454038577176))) (node (node (lf 13221601413) (lf 129205167022243) (lf 15101272265) (lf 70927023841345)) (node (lf 10403111059) (lf 12550824099) (lf 140202699612319) (lf 3440941)) (node (lf 2214846487) (lf 140200551866543) (lf 128108608659625) (lf 3490145)) (node (lf 24741763391493) (lf 6241787981) (lf 16040960209) (lf 1376296))) (node (node (lf 756688309946753156) (lf 8707709976289488437388) (lf 1810525) (lf 3514795)) (node (lf 17044108140563) (lf 1482905) (lf 1013431976714764448) (lf 3375425)) (node (lf 1318945) (lf 869299194305052832) (lf 7449960547) (lf 3211631)) (node (lf 99517413499013) (lf 15906480269) (lf 1007667) (lf 109963242962996))) (node (node (lf 918828891648401540) (lf 16040452267) (lf 105180088500219139439820828) (lf 3490065)) (node (lf 50031738724379) (lf 855786745484361882) (lf 1053968771944571042) (lf 3195211)) (node (lf 87046201075363972919820304) (lf 1026937276964839556) (lf 13429720636300764741676) (lf 3416479)) (node (lf 95668787273890) (lf 696403) (lf 8389615707) (lf 109963645616186)))) (node (node (node (node (lf 10872832132) (lf 126459138850916) (lf 10872832132) (lf 10872832132)) (lf 32438747504683) (lf 990910679573217428) (lf 70927023726687)) (node (lf 11879456905) (lf 12953460905) (lf 1826911) (lf 3227943)) (node (lf 86322065875085) (lf 35738356244527) (lf 1071984270166999238) (lf 3539287)) (node (lf 12013838499) (lf 119311039013063) (lf 1648378493627318318) (lf 94568469331996))) (node (node (lf 7231862348606289805445) (lf 1417261) (lf 1794139) (lf 3187075)) (node (lf 99516339626131) (lf 169328347856932) (lf 1843297) (lf 3391797)) (node (lf 4228112411) (lf 1144019321196232862) (lf 15638257833) (lf 3391845)) (node (lf 55528088969221) (lf 7315497029) (lf 16040730801) (lf 125355600674856))) (node (node (lf 15944059559941) (lf 4228259887) (lf 68725718605909) (lf 3211529)) (node (lf 1253401) (lf 105565197238424) (lf 1859683) (lf 3522881)) (node (lf 53330676293663) (lf 46734143692805) (lf 15906726059) (lf 3342703)) (node (lf 6641602578041397330052) (lf 44535388905489) (lf 13651140118577370775602) (lf 126455917625396))) (node (node (lf 1302673) (lf 8781505959783715651750) (lf 123709890977949) (lf 3424537)) (node (lf 87421711769747) (lf 103916399665325) (lf 13134568226422340206660) (lf 3342667)) (node (lf 123708011454623) (lf 1638599) (lf 15906726061) (lf 3539325)) (node (lf 57727649128487) (lf 679955) (lf 8255135803) (lf 109964048269376)))) (node (node (node (lf 4630618117) (lf 10994736874783114616866) (lf 1540295950055653446) (lf 115457138711704186634616894)) (node (lf 14027202705) (lf 3959857203) (lf 6510338079) (lf 3424553)) (node (lf 121506572181645) (lf 69823350956063) (lf 1071983720075411622) (lf 3211615)) (node (lf 15235113123) (lf 8560262142083443769480) (lf 16040943791) (lf 105563585773596))) (node (node (lf 40134925950981) (lf 11068532859376786292772) (lf 6376087579) (lf 3285391)) (node (lf 117110136316053) (lf 20669964324) (lf 12987084341976450695200) (lf 3522869)) (node (lf 10805829787) (lf 70922862469153) (lf 15638241449) (lf 3539301)) (node (lf 88255274378863047984037892) (lf 14027432133) (lf 130857723101360) (lf 1409068))) (node (node (lf 9887797112474236461060) (lf 7449468967) (lf 68725987057749) (lf 3244301)) (node (lf 153933775577096) (lf 11585104751532957909018) (lf 7181492323) (lf 3227975)) (node (lf 35736342732817) (lf 11953940561512800755716) (lf 1071986469458690218) (lf 3506547)) (node (lf 8412526040113757855876) (lf 15101206733) (lf 15168323762) (lf 1638472))) (node (node (lf 1140957193) (lf 35737416622121) (lf 123709890928845) (lf 3195163)) (node (lf 120409073885339) (lf 139100906021037) (lf 13134568226422339960868) (lf 3342673)) (node (lf 123705863938193) (lf 44535120453701) (lf 15906676941) (lf 3441023)) (node (lf 10920940888539839889416) (lf 119860996235410) (lf 1711438235534573676) (lf 123158724870216)))) (node (node (node (lf 11074084997) (lf 102815948431523) (lf 123709622493385) (lf 17114710206)) (node (lf 5570224147) (lf 3959840787) (lf 8523603999) (lf 3195179)) (node (lf 8117414155484147122316) (lf 106115691405471) (lf 57731273269289) (lf 3375457)) (node (lf 29139809902627) (lf 1925339) (lf 140203773485287) (lf 125354795368476))) (node (node (lf 40134926082057) (lf 6936768500368374268044) (lf 14967070931) (lf 3416479)) (node (lf 117110136283269) (lf 12148056213) (lf 123710025179345) (lf 3244351)) (node (lf 10671579287) (lf 1441222253865205792) (lf 15638012073) (lf 3457383)) (node (lf 125905692565667) (lf 14832738501) (lf 974931) (lf 123156845821996))) (node (node (lf 112710479126669) (lf 12819243183) (lf 68725718556749) (lf 3244303)) (node (lf 7969714099905612644488) (lf 855787295844221098) (lf 15369789603) (lf 3457353)) (node (lf 53328528744465) (lf 117111747289221) (lf 68726792478765) (lf 3187075)) (node (lf 1324114368627277863) (lf 14027399313) (lf 1908953) (lf 1884262))) (node (node (lf 3288604689) (lf 35737416572945) (lf 123709890863261) (lf 3391773)) (node (lf 981886983952621714) (lf 139101174472877) (lf 1044961022799544484) (lf 3473749)) (node (lf 7084274890716363292816) (lf 57729259970569) (lf 15906480301) (lf 1245208)) (node (lf 11879653543) (lf 186922681647172) (lf 139104127525053) (lf 139651399532616))))) (node (node (node (node (node (lf 1204357) (lf 125359358771296) (lf 1204357) (lf 1204357)) (lf 11879653513) (lf 121510599237781) (lf 139104060407996)) (node (lf 10805715085) (lf 11879686313) (lf 139103053652125) (lf 3359011)) (node (lf 88521223397525) (lf 139100905906333) (lf 108203214782563847118798886) (lf 3424599)) (node (lf 87650737709102135901454371) (lf 12101532530700077023240) (lf 69826438324327) (lf 138548666662936))) (node (node (lf 11074183301) (lf 1053937981860438178) (lf 15101272217) (lf 70927023611969)) (node (lf 14161240211) (lf 12550824083) (lf 123160269373598) (lf 3457325)) (node (lf 4228128799) (lf 140200551866527) (lf 1908967) (lf 3514795)) (node (lf 55528357437477) (lf 7315529805) (lf 16040960177) (lf 109962437656616))) (node (node (lf 900812294652502148) (lf 1433647) (lf 53332555817045) (lf 3547567)) (node (lf 1677910035) (lf 1581225) (lf 1013431976714698912) (lf 3408193)) (node (lf 35736342749213) (lf 1613893) (lf 7449960491) (lf 3244399)) (node (lf 125906229502117) (lf 8707854109071898083468) (lf 811091) (lf 116560312827956))) (node (node (lf 253969) (lf 12819226791) (lf 105181121531399715726917660) (lf 3490067)) (node (lf 32437673615379) (lf 106115557187757) (lf 1876069) (lf 3244363)) (node (lf 106113677910173) (lf 1630279) (lf 13429788191944845393964) (lf 3441021)) (node (lf 1384489) (lf 6107603027) (lf 8389615675) (lf 123157785346106)))) (node (node (node (node (lf 872488965) (lf 139653278580836) (lf 872488965) (lf 872488965)) (lf 32438613270563) (lf 972894631594852500) (lf 70927023595583)) (node (lf 14026940553) (lf 11879653521) (lf 6510338139) (lf 3309863)) (node (lf 121506572230805) (lf 35738356244511) (lf 1071984270166999206) (lf 3359067)) (node (lf 15235063971) (lf 119311039013061) (lf 1648386740300103726) (lf 98966515908636))) (node (node (lf 1122313) (lf 26941055131661) (lf 6376104027) (lf 3195139)) (node (lf 117108525670547) (lf 20669964338) (lf 53332690051153) (lf 3424565)) (node (lf 4228112407) (lf 1581121) (lf 1908965) (lf 3424613)) (node (lf 29140078338053) (lf 5167947789) (lf 15906709713) (lf 126455112319016))) (node (node (lf 24740957921293) (lf 7449485359) (lf 51133398294557) (lf 3326217)) (node (lf 153933775577110) (lf 1531963) (lf 6913040483) (lf 3547567)) (node (lf 18143888220177) (lf 55530236715013) (lf 16040943843) (lf 3482023)) (node (lf 8412526040113757855906) (lf 53331750363153) (lf 1859795) (lf 139650057355316))) (node (node (lf 1433745) (lf 1450033) (lf 139103053766869) (lf 3473689)) (node (lf 102815008792731) (lf 103916399665309) (lf 13134568226422340206628) (lf 3178833)) (node (lf 88521223381137) (lf 15436677319) (lf 139104127639781) (lf 3359103)) (node (lf 57727649128457) (lf 14698586323) (lf 2072701) (lf 123158187999296)))) (node (node (node (lf 4630814725) (lf 10994736881380318601250) (lf 1540295950055653398) (lf 115457101795695841518534718)) (node (lf 7674638256168252833928) (lf 3557187619) (lf 69825498701855) (lf 3457321)) (node (lf 6936696433977169445004) (lf 11732696719620923834398) (lf 1908841) (lf 3244383)) (node (lf 8338730055520019054755) (lf 181426532859980) (lf 17114718439) (lf 109961632350236))) (node (node (lf 22541666230281) (lf 11068532859376786292748) (lf 104576584825608357357961242) (lf 3293443)) (node (lf 99516339626117) (lf 12685058227) (lf 12987084341976450596896) (lf 3359035)) (node (lf 10805829783) (lf 1441187619047604256) (lf 1908937) (lf 3359079)) (node (lf 99517145063587) (lf 14832771277) (lf 130857454665904) (lf 102266124582956))) (node (node (lf 9887797121270329483268) (lf 7449600047) (lf 53332555767837) (lf 3326221)) (node (lf 10268876937) (lf 11585104749883086422042) (lf 6913024035) (lf 3375433)) (node (lf 53328528777233) (lf 11953940565911115702276) (lf 1941613) (lf 3539315)) (node (lf 1368103) (lf 14027432081) (lf 8523800679) (lf 1736788))) (node (node (lf 2214731785) (lf 35737416605737) (lf 139103322218709) (lf 3244315)) (node (lf 120409073868947) (lf 139100906021021) (lf 130307497681093) (lf 3375445)) (node (lf 123708011454621) (lf 40136939708425) (lf 15906676909) (lf 3506559)) (node (lf 10920940892388331929608) (lf 1744981) (lf 1711438235534573660) (lf 125357748158536)))) (node (node (node (lf 13221568645) (lf 129205167038635) (lf 15101272277) (lf 17114579134)) (node (lf 10109185075051814371347) (lf 12550840499) (lf 12913288357932669026334) (lf 3244331)) (node (lf 8117414157133615890572) (lf 140200686117051) (lf 57731139051561) (lf 3408225)) (node (lf 55528088969251) (lf 15705260236) (lf 140203773452463) (lf 139648446742556))) (node (node (lf 9740061028098951421956) (lf 8707709976289488486564) (lf 14967070875) (lf 3449251)) (node (lf 7822230220957885309074) (lf 846776247694688404) (lf 123709890961617) (lf 3277119)) (node (lf 12819095707) (lf 12953575613) (lf 1925227) (lf 3506535)) (node (lf 95119098552453) (lf 15906480325) (lf 974899) (lf 125355869110316))) (node (node (lf 95118293049477) (lf 16040468655) (lf 51132995575837) (lf 3260687)) (node (lf 1269787) (lf 855787295844221082) (lf 15772475619) (lf 3490121)) (node (lf 53330676293657) (lf 125908377182341) (lf 68726792429645) (lf 3219847)) (node (lf 1324114368627269666) (lf 15101206673) (lf 1900760) (lf 2064508))) (node (node (lf 5436088337) (lf 11215841098488869093392) (lf 139103322218653) (lf 3440925)) (node (lf 1286173) (lf 139101174472861) (lf 1062975421309026468) (lf 3490133)) (node (lf 8265006124671624741008) (lf 57729796874249) (lf 139104127590573) (lf 109961363914776)) (node (lf 11342766217) (lf 1531274456545771588) (lf 16980476124) (lf 123159530176596))))) (node (node (node (node (node (lf 1335429) (lf 126458870415456) (lf 1335429) (lf 1335429)) (lf 8560081976655523119240) (lf 121510330671253) (lf 2089087)) (node (lf 14026940557) (lf 12953460909) (lf 9298167940976811344076) (lf 3457315)) (node (lf 88521223397517) (lf 7084401006900703232156) (lf 108203214755541699262988326) (lf 3473751)) (node (lf 11208532131) (lf 12101532530700077006856) (lf 69826438324271) (lf 139648178307096))) (node (node (lf 13221666949) (lf 1053944579064430763) (lf 14564270233) (lf 70926889394241)) (node (lf 7748434236364146507923) (lf 1482805) (lf 139653010940062) (lf 3309873)) (node (lf 6375612447) (lf 864796144299262110) (lf 15638257865) (lf 3539297)) (node (lf 29139809902597) (lf 5436448781) (lf 16040927441) (lf 116559507521576))) (node (node (lf 900812294652559497) (lf 3288719403) (lf 68725987057755) (lf 3383707)) (node (lf 2080579607) (lf 1581209) (lf 1013431976446263456) (lf 3440961)) (node (lf 35736342749209) (lf 55530505183301) (lf 16040960235) (lf 3285391)) (node (lf 125905692565637) (lf 1712209) (lf 811059) (lf 123157382692916))) (node (node (lf 385041) (lf 16040452263) (lf 123709890978005) (lf 3375385)) (node (lf 10404368998033204142098) (lf 106115557187741) (lf 57731139264581) (lf 3260747)) (node (lf 123705863954589) (lf 6912811079) (lf 15906726117) (lf 3473789)) (node (lf 26940786663461) (lf 5704933395) (lf 8523833451) (lf 125356808634426)))) (node (node (node (node (lf 2483101701) (lf 139653412798566) (lf 2483101701) (lf 2483101701)) (lf 58827831877675) (lf 990909030104334484) (lf 115457138711704186634747998)) (node (lf 11879587985) (lf 12953460881) (lf 69825498701915) (lf 3375401)) (node (lf 121506840682645) (lf 69823350956091) (lf 1044962122311188646) (lf 3277149)) (node (lf 11476983971) (lf 8560262142083443769540) (lf 16040943847) (lf 1277980))) (node (node (lf 22541666164741) (lf 59926672416805) (lf 6241869907) (lf 3227907)) (node (lf 117110136283283) (lf 169328347856932) (lf 12987084341976450695248) (lf 3473717)) (node (lf 6375596055) (lf 70922862583857) (lf 15638241449) (lf 3457381)) (node (lf 55528894341157) (lf 7315628109) (lf 130857723298000) (lf 139649252048936))) (node (node (lf 24740957888517) (lf 4228243499) (lf 68725718605853) (lf 3178765)) (node (lf 153933305790472) (lf 34638576115739) (lf 7181475939) (lf 3227973)) (node (lf 35736342732825) (lf 55531042086981) (lf 16040943787) (lf 3359091)) (node (lf 8412526037914533249156) (lf 1513254010118275088) (lf 1859763) (lf 1523770))) (node (node (lf 11678236816) (lf 26941189365801) (lf 121510733455517) (lf 3490073)) (node (lf 120407194837147) (lf 139100906021045) (lf 13134550210374361710628) (lf 3211601)) (node (lf 106113677893785) (lf 1884359) (lf 139104127639725) (lf 3383707)) (node (lf 10920688686960707141640) (lf 14295916691) (lf 70926889492573) (lf 125357211287616)))) (node (node (node (lf 9592613182895642705925) (lf 102816082665643) (lf 1540295949250248726) (lf 140203773386943)) (node (lf 1204243) (lf 3557187603) (lf 8523604059) (lf 3506473)) (node (lf 8117414157133615939732) (lf 11732696719070832476190) (lf 57731273498697) (lf 3318163)) (node (lf 1351717) (lf 1794253) (lf 16040911023) (lf 116558702215196))) (node (node (lf 40133852274697) (lf 11068532859376786243596) (lf 14967087323) (lf 3326211)) (node (lf 117108525670533) (lf 12148170901) (lf 12987084341976316379168) (lf 3440955)) (node (lf 12819112095) (lf 1441222253865320496) (lf 1908905) (lf 3408231)) (node (lf 125905424130211) (lf 15906513101) (lf 129757943038128) (lf 109962706092076))) (node (node (lf 86321394720901) (lf 11879702699) (lf 68725987057741) (lf 3162383)) (node (lf 14563877013) (lf 105015911276699) (lf 15504023779) (lf 3408201)) (node (lf 53330676293661) (lf 125908377215173) (lf 68726792478821) (lf 3252619)) (node (lf 56627600613411) (lf 15101206729) (lf 1040503) (lf 1835104))) (node (node (lf 3288473609) (lf 26941055115281) (lf 123709890928797) (lf 3277083)) (node (lf 837756402579759250) (lf 139101174472885) (lf 1062977070778040516) (lf 3391829)) (node (lf 123705863905425) (lf 44535120453641) (lf 16980484301) (lf 3539327)) (node (lf 10920940892388331913224) (lf 1531274456545771588) (lf 1711436586065690716) (lf 126457259802696)))) (node (node (node (lf 10000375941) (lf 102816082649251) (lf 14564368585) (lf 140203706269886)) (node (lf 10403094675) (lf 12148170915) (lf 140202833862875) (lf 3309867)) (node (lf 1302559) (lf 140200686117039) (lf 15638257893) (lf 3440993)) (node (lf 29140078338083) (lf 1679437) (lf 1144045712696983726) (lf 94569274638376))) (node (node (lf 9740205152083120300036) (lf 8707655931444491223180) (lf 14698569883) (lf 3457285)) (node (lf 7822230218758660702340) (lf 1581237) (lf 123709622460577) (lf 3326271)) (node (lf 14966579355) (lf 12953575601) (lf 7449976939) (lf 3539303)) (node (lf 99517145063557) (lf 13758931085) (lf 1007715) (lf 139649520484396))) (node (node (lf 112710479093893) (lf 11745452199) (lf 68725718556701) (lf 3293455)) (node (lf 32437673631771) (lf 855787295844155546) (lf 15504007331) (lf 3539273)) (node (lf 53330676293649) (lf 954875284611965060) (lf 68726792429613) (lf 3375485)) (node (lf 127004935774371) (lf 1008921229187940496) (lf 8523849851) (lf 2080894))) (node (node (lf 5436219409) (lf 11879702701) (lf 139103053717709) (lf 3490077)) (node (lf 1279039888305635340) (lf 103915996946589) (lf 1062977070777794724) (lf 3539285)) (node (lf 1335331) (lf 12101532530700077023300) (lf 139104127393965) (lf 116558433779736)) (node (lf 15637749927) (lf 186923151433796) (lf 16980476092) (lf 125358553464916))))))
set_option maxRecDepth 524288 in
private def p1723602 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x235614f88d492cf098c4b3465d8cba01a2456c297052a069c318462d8c5a000a3a7c2d305561aa435ac76f0d69023e04788ac85131dbc3a7427f851209fc037467584360b6a317c0030c5e19d2371c3950b161b8c3ae8742932310dc30e48ab91560ab24c7c8b70be926362e685529317164430d49898ef206a43c048af915e187c4708985851e0f742d9497985ce26144bc49878936125c4454985863a0b9c14186e101da0b7c16e82a312ce186a341c68300d10dce257837308251a0e32b875b0d05260e2c185b0865701b4035832a8e8f177c2fa465d8e8e197242ec28702e221724c0c1a90f7921761ed885c92ff016408a497d8bbe184a4bdc2e512f30c741a145278a4e16542da49778aaa13fa356c5df0d5925d62da85b7078225ce2a3839c92e30eec1da838e92df0b9c3c7496d835e06843d548af8972128437085b28dfb1bf445785f892d70f8c20b490189ae2292356c6ad120217d24b4c4d709b2167a4b3c54f044925961f4848d0825258e2ef86210c2518a63ad862900051b3e3ab86ce914b165428547058966229438249618e6a1a3a4afc2ad12bb21941fc495b88b217d2375c6eb0729256614e82eb05791aae22986aa90cf15d427f46ab81a6219c35549578a6a108c2ee495581a2244c19d4953888618024a8c0d310d20ab24a7c3cd070925364a488f10be9252e2e882bc916319c427644d587c60d241fd88b109d5134e26984d51041252622983f8926317041fc46f7869224c2355c6ab0dee251e15788ab8b920fe234ac8ab0d2925162fb88b791e20fe2397c3670a0d19c645b872e8cdf22bc337466b8eb219aa322c6450ce1196632c806885530a4c0d482a9128721a40694941868a0e0a07dc13f01f514a629485dc8c83190434a493f879e01a4376875b0cad095e12b8226927b20ec0fb46938eb21a4a49dc1c5057924e628f84f8907720ec349493790761b62372c6e5072924d634a874d0cd924ce43386f692631334275492f82ba0332496c4ef0b8a0fea495c455105124a61e984c8924f0d24450492585fa1812491c151123924861a283fe923f108c29885dc923b00ec069491b85f6181248cc5390b6d1c3e2bf86048dcf068c0fb46338e1e0e5431986e6922f018412149158e4a19ba412c4d9104a17f2489c83b0cd518f635686af0c7a19043b2872f0bee16fc27649118526217a487c4ed0b7e17ca486c4a10dc1242e313815d10fe17ca380c475083a10420e9c76f0e0107360e6800703a51af603483170cba1d1c35e42f785ee1802484c1c106ba13ea3b6c76d0ede1aa2140c28100dd1b86147828300dd18ae31586e10729241e26684ec920b177c2f9490385260ac442985f292031d643b245438a7e150c27548ff87c6105247ec38300f20dfa47dc2ad11f317241fd48f78b7a170c30948f58b7e170c27788f3906a0aaa478c7650df31d6437c48ef8b8617d21fec3e508960ff233fc6e30729190e321867e91db0c8c192806e8c8f191c35a82d291d7086c170431b86320c6a474c4910c25236e16e82e1026e236a473c2f50c01085611882370a820852472c5350bb9238e17e860091c30c7c190806e91bf21941fd48dd90ca0ac246dc26100dd236644c833a91af135c27b48d58602234e0dc82bc91a3211c081467b8ec619ea467c33b119b226415948cb8ae213e2464c555088617f2463c2850af216da462c4c1099204e40bd48c3877a0eec2fe48c18b2a186a45fc5df0abe17ca45ec5e50be922ee2e085f491731c7425a48b78e9a1d9a45ac35709f522ce41a84ee86370c6c03748b18e5e1d3437d48af8e4a1da2456c25b026e01ba455c6410d5d1a0632286808d4b1d34352472b8ec61caa454c31d0c39229e2bc85fe914b18f438f48a388b2040a450c3e307f519ce3ae86728d431d8c350489f8d5a1d64351489d8afa17fa44dc3350552226640b86c48d371d7434d4847908e19ea44bc3d7072522561eb84c88e5b1d6439648938a421772448c8790e35223e26d84fa911b04fc07c488b80d20e5432c875d0dc5222629285dc8803173420084fa910f11dc2054885883a220e29685dc9103120c300487f908a0cea43ec6c90e471c94391476189661d843b1871c90df21bc3b647398eb21ce243dc53309f121e63b7876c90ef1ce43ac877290eb124425948738ee61d64382487187da174a437c76f0d8521b62ba82890486021c2db46b38c8a1aca435c5a3098921a635588678ec619a2432c8510d61218e22f85f48e9f1d3c2e5464980d200fc32b875b0c91198605c82bc8c7301a431c866090c31164259485f83420aaa42ec0590129216e0d782aa90b314b42ba84f890af0a4c0d482aa90ab057419c4853903a1d92428c6430df9213e34088290c8a1bfa31dc63b0dee20a2426c2930559212e1218241031208a2424c8450671211e3b186c4908b1b14421c7630ec121061ee84c4907f1ca439ac76f0e6920f60c684e290771d643634839800601a4316875d0cb118c6001862f8c6218ba41bc4ed106b1abc419c74d0e5d20c641582ac905f0a4c155482d8dfe0cd4365c6450d9520ae35886430dfa20a61f183f8904f1d8c37b482588d211e41ce482380d601b4193482180060e5431787570dc9207e23a85fc903b18f4356481b8bca17ca40cc3dd051a16d240bc7630d55205617882d90481204e0b9816700dd) (ReplayFast.packedGroup 6 0x108c264409985a6026416882d30a82039c33c86ea93b7053c48e49d987ca112c4e385f48ea3148426b850f0a1616740f18007030e24e43a884fa93af0f8c22988b70be127563c789d3816a002a4e8c2ff01560af24e7c6d90ec927362db85af0506167a4e3c7650df20fda4e1c275121526f618689bd0671270614c84d10cb526fe2f28862937b048416941dd83ba07ca4d1c5910c31265e37284d10c6124b626c84fc91f309cc18883368e831cac4138351035624b22b1c563072b0e543a045878b0e1842319c27b02b20cea231c63308c51b9e01786e68fdb056431a47eb805e06ac0fb418183ee06040fa47e987ce0fea3f3c3d30989053601a814d01a51f8e1eb84c48fc315c43de47938e1a1b923abc295052e069c31889b88eab00d40ac80d28e63055c19c468b861e240a222c4450965195e1d183a107fd11361fc83a907f510d61f280e3089a0aa421a44e7828e0c3419c434f84e60c2c19b412f828e04bc06642a987ca10b41fc41638d06058a13bc04f0f4509be08183ff00920d1401541ed895610a2027c04f0fb907ae0d4899e81871a2c0ee404f809e1f52028c3030c01013e3bd87570eaa030c02780510a5a2602028c51500a214d429685250fc61f9c3f481498692133404ec4ef0e661cc4359885111f20aba028c53505260ab435886af0a5a20cc42887d3133e1f62027c0c30f66068415986a90d621abc35a88510d4a20cc4d081490f9e1f64300899f05fa1f4c3c781eb0bfa155413b804f00a213b427985bf099e13441a786e506a20a4c318809d01c20b52028c51903da1f6c4448423055205443eb404f83420acc35786a50d6209dc11b823300a2013c04e41eb87ca11341fc414983420acc35788330d4a1ac442889150fc21fbc4cf85dd0fa6108c3f6815b07c6269c1fd83f906a20d3c22289a30f2609bc0f584ed099e134437286eb0c6218e40628149019907ae137815b052606840f681eb09ce0aa40678149018a18d4318820d0cad1e4e11b823300a6083c315864e81871e4c296891b0fc21fbc14981a90a6a0abc3f586b10d5e2144419899e813b0a4c106820b041e1b9437586310c720f9c07080c301391e4e4df8601060a0bec3f087ef0f260a4c0d485dd055a1ac435788511066267c3f5842312561fb23aac755132e14b44c082b30d621abc4288833137a09d43de8535133e1eda4dec52d13020acc40b86c50d5e190428a89c703e20cdc0a38159029e09444c082b30d5e190428a81f7007617f42aa853513020acc35786a50d6221444e147e5856621a448e47b5909a0c3c4de475593421f9413d827504e6265c3da89810f7a0a4c42686b10d5e177448a88511066267c3db84230f7605744a8892f005e07b406380c50cb218b42fe84d10ea91f964d089c702ba051c0ac814f13821f9c3f281a90bba108c15987e30d5e00ec28e89cb8c8207da4e0c84d0d621abc40b88510c821a94362833706120c3c18585fd0aaa15e44c085dd1396108c3dd8659046e0f8c4e049cb8aaa26044e1803b139607da4c0c1a11301272e28d851d1016230440649c987a616da4e3c8d90fce06a446746958d2a07da4e2c0c50c61270e3db865907c6068411b89c18ca20fec00983ad00a526fe2be85fc91b3236442649bd91320ce21b2c3650b06142a4ddc1a1119d26e618883130c691d5e3ab87c083cf079c19d49b3899a146427647578eae26ca4dbc383136b13bc39586d68ec71bec41984ee8eaf1dec300830106061ecc3c782750ec61d5a4d9c76f0f8126c62f4830f0d9926be0d284ec935b05740a7879893570f8c49784151353074c33349a788aa0fe24d2c5e90d9924e626b8938934715542fe49a18ae217f2439c60f10e6104a474c34909dd1b362eb88e886d318d43668368933f14741a4892c933b15d429685b082b700d40ad80d284ef09dc0268236933715dc1ce491b8af2246a4ccc6990dbd265e2bc85fc8e5f133439749958cc619b24c9c3050d3f15e4302421380061a7c109490384ea0cda3b7c2bf0fa11d8e13a814f06761b1436388270cd6034c01d87d3084624ac3eb475d86121d6e245861c8eb316b42fe4757829e0cec363866b01a600ec47287d28eab155427647538a42135c27d84f90ea30ef41af459b9226034a040c04d079a020209dc1a503ed03262cd850a814704ec05180c88e9b0f742db47198c721c6239dc2a501e20b72392c3ef08111c5e15282a300151c3614a82970c6118a631482dc8e130c6c03780ed05bd1a2621c86890dd30a8c17046dd8ba2103a36dc78903521e6a344c00b0c520a94170462981ea002a0d9c6290c621a24372855d03651b4e2b5839c8d83179448146378d8218da35fc6c10d7d19e636086788cab1b0432a464d8d8219321cac717072901a638b806880071c5c001468b8eae1a2a366c7570da519fe3ae867e8c5b1d7431646518eba194231fc75b0c7d1a6636686988db31d6436c465b8ec6196a04ec7250139020639280808d0f1c9438446858e4a1b7232bc74d0cad005e3a680168ccb1d3439d46638e9a1b6a21ac76f086906163b781848b971d4c2e5465f8eaa172a32dc7510b9510d63868434872b1ba41ca41858d0a061232bc68703090276332809c8103198c04040698cbe01a231fc65700d118d632d8068802f18fc00b40038c6a000a31bc637000525e64bc828712f5)) (q (ReplayFast.packedGroup 6 0x1ecc28c89e292c721544b186c295771dac55cc6b305652ade2ef8a79120a17d42ae84471115066e0d3819b0c611a0e288850b09be16740f141618d0605824fec69313f904ee28e813a94db1bfc1fd4a1b81e6046a4fbc455106124fe2ee8537059523fe07984408bd711b42fe43a18ae6286a1b9c4530c42177c2fa875f10f227840e983e30bae12443b286f907ee1da439183730d9a095447f812d096612bc03e83a1127d10d62f5843482ab17644fb408182aa0202384c2e70e1129463138a5093b315ec53640898a6a02224e8c5e313b11bde28b86f6933b0a1c4ce49b18542274246bc62513611f862b888d689bb15e43f040c989ba0322521c301114d24ce22f8932933326641c24507899a0f8c1b383490a0e290c1fd4995932a034255ac21d05c115662ac858c956715bc2ff4ab18ce217da557c34d036213ba546c6271447114c4ae4629899a145c276431986320b840c4822481eb03d41528009000a0e6c3148a8d05c127de0e987351446105a291c52313ed2ab617e84850c092aae1e6815f096d2aa64b484f6954f0bc4078811a8e5f145c3974aa5868e0d3441049838aaa260a551c5b10b6a0edc04883de951316dc54485b4954320fc28145cb8d0e172a368c4190b061b4217cc78f05f21eca54cc14109492426484835d1532136454fc48108de0e7254ec40d08160eec1b04a9b8a9a174a54cc909016e17342074a978baa0c442c4861086c70d8c1de85b68ee7055c22a87728dfb117c37e83f8952b117c4c74a93853a0bbc16e4a9188861154028878e951f102c057800a951b0984112431f863e2a2e2cc861a8ee71dcc2594a898a8e167a543c03101a52a1624f861c950700741b14a8188be20a253fc4590ec121ce2ef895a81830d9c2eb8491018216fc2e2887294fb0a4c2f2874e930b09841328194921b1ecc0d087a2912b159c2c8898511c20d0c486861e8837106c44a4a7b85fe198253cc5e10aae17ca53bc3fb0b8a13aa224c449091e12ca4cbc4cf132d10ce219862f01d1292e2278a4a916706bc2af82ab0b8617ca2cec59d063e186a282c409068a22cc159424d81fe040c21880e884930934124850494eb0aac2e384ee91af147c46b4a73835213ca538c4850aee180a535c17114d529be2c784dd0a1929b6142891694d7059403749018a3e2402534c59514cf18640a0861a94cb17842ad85f294c70574313833a94c3107452e48bb9086209c22986271176252252fc5851115297629b85dc94b7111c22b867e94b311dc44381750812132405b83b306c1295e143857509ee13e42db81c707660d7a52ac5251149294e33586c70c6529460ae8a4f88a612ca526c5950a21022621183d7071e0e4c00e80430112022c33c84c7086e25d2452c5951182229428884df04ca078a448c613112212ca4a5c0b91296221a249c5e312ca124c2fa4a4b8bc617d2524c5f50be60ebc22386e4948f1cdc41383f6948b09ec0af833a8927210c381448d892612344454a438cca1bea4f3c48b13cd29062c189e0947f053c4a1c943056528f646683389477107c4724a398c6a1c341564a37899a278a4aec95d0ed61d9435986f91155257647785f5055a17044ae4767835213cc47a8766946b0c44189888a915b0acc45682ac929b0f8c229894c94670f8c4a447618ec217d24b1c87912c5244e19c891301a128c6121823b0a9608a243bc52b0a211dce3b9871c8a1321dc2844a2f8922124c35e4a2d902e0aca447c52d111d283e507885490fb21f425a4a13942613da515c63f0c9e014a514c3e30825289e1bf85030e6a1b52512c413144717142814a2188da102a50fc1a90fc9287626687350a05286e29684f7076616dc2d7825d0b3d28662db85af04ba25a24d9c1a91365285e43c86cc942b143c0c38266942700a41af41e98a2e13340f44a1186ce140a368c48b0c3118de1a986370da1283e44c82ac90d3107c2944773904e0fe239cc2b310d2248a0f4c7030e0e1cac331866509de0e0c0f485068183140c39e87390d0e1dcc20985c113c102f605e8005018128361f183f90826209c381409d8a3a0d2404e4a0b83420aca09cc139095124ce0a783f912660332504c2890d51281e46f82b2940b10942ee4a03882a26a40664a019352105a4ffc5710bfd27f6363833493f711d430049358a3a00ec0fb893501a11c86331872093cf279c30c49f98a5a13da4fbc4d70a1d24f649e833a919714bc46549f58f9e17943ee49bf82960ce2432c8650559233e0ae8950916f117c45b89be851b0ce444c884c801f233c19d800f0b35097e12f828c855f19440698669102e209c157801507f527ce0d882ae8ca3003c00886508ceb0a8c33a428d831e0892140c28d05010db62ee85250a6a0db242ac62510a923ee40b882711f502760d4809d0b8e1714328c8df055d04ae0808103025601543288658813b06a404e49f1804e0d82494c473125127be01780d293db0fa41f5882089331b9424c86349073031c062883893d70d5c27d85cd081921fe43f85f893d3146c1b385d907060e141a283c709ee16bc26589e78b06140a4f2c28705f20d0a4f1c9af0abe1d9e41987670be527862eb84910c1d277e42982aa86cb175c0e9887908260d9430749dd909a214c45e49cd89ee13e4014835f07320f4c4e649af8abe26ba133c50f0a16099c0f1467987ae) (ReplayFast.packedGroup 6 0xacc40e87650d62214448a86a90d6a0a4c370811f05161e8c06e810b01de04fc53e82d5041e082c06b87df0c421d1c2238457058e222c0ad877a81af1b8408f832d0c0e187c11383150b4a16ac1ce86b9073e0f1433f834506b20ff43ea405f86860a2c3d186e104da02840d2855f01da012408c813f00be1b043578641106626cc3ed80d70fae18840e887de81af130c3f180d70fa61dec01d813a81db157c1a1828b0f46069413682370d4620744268968804b181412a8577073a018c0778118800b0a2c3d186e104da1ecc01080eb0f9e028415f87c1121a009415987d90d621abc42886a51066001400580b7003e1f5408c899f01de1f4c33c87d701da1f743028255133503b62298688800b00843d980a1000a027c08c804900c608dc1e1855f155a1f72012c52d004a002c0e5809f0232018c1df83c309fd00960128027003e13fc08c85670ae603bc1ce40eb80421ecc050831b158a1f7407587d906861b8414180ed0e12046400f806307320efc1e1822509b6062427e40eb92d2157c18d81af05661abc352834304da0a0c11982090e11017e149885a8043028408b8021063603b4370834280430084050811d07862ab43ee87cf0142047401083b90786017c1df8049022e1ecc1fc80eb027a002c1a1826d05161e8c15f87c11222243435786a5046e157c3ec852d09b613da1fcc6e100de0d0c17bc2690b650086050811701ba04743d9806300421b841a1830911c20c6c3ef87cf0bd20bdc3ee82bf058a1f044868a7c85ef27fc17b87d90f8206bc149874e8043028408e80230042045c02480ed01de04f41ce87cf0f660d0c136828b0f4609543ee82bf0f822434149885f0d5e1a9411b85550abe24b43ec42558ad21812113c5910c3d07462ca861e8317017412141158c260954307410d80761f4a050c96903a2089c49087d7031604343ea844301420b141fc8343080e04543e789dd090e18843ef41158636016408a881508720f041ce4487861204340c580a10bda25e447087cf13ea0164149884d022a1aa406e8646880f110c4a343f988860a1c4a34227821a062c3ea82c50f46089c29a852d04d71f4c04e87d8844f0e642f6839b090e1f5416287a30886089c48f87d9035208a641582b2844f0b143d187d50fa602743ec889509b2089c1b5858f0a15089e2b389cc83a3062c2218477153e1f5c11382290c421d1c0e8876b04da0a2c1438699121a1e8c51d82c70fa61dec01d81ef03ee075428a851b14de1f6a114c7df11c2262a113c18b153e11dc3eb846f00d60a3c0e886210fbe1644252861883a3043416287a306860c240c58a9f08ee1f5c2f6844302221d7c43c81d112f21f7c0ffc5df0d9907463b586b30ebe1ad43e789f50526244416882ab0f6608240cb856b0479044645e874707f21f3a086c18b14d6059437081750fae043c084811102e217b422181d107320e6c24382210f9e0a4c45e875f0ed621e4359810d061223844d287de821b164c1cc82ab03fe08642a5810d121907fe0cb859304d608ec3d9890d035e07fc3ec8aa309b222d2110c31b04420b7a111c5350a6e1f4c48e87a283a3062c54f87d502ea1f5c535810f08862572089c5b30b6214d41ef410f8c420c7c3ef410d8b6616c429c83de8143043c050810d044625e4113854b022617fc3ee4113821a043c050822312f2089c2a8854b057e1f043e787b3088617b4344811304521f6429781d084470afc3e080a115821f743ef88af07360e643ee82bf0f82043405087b3088625dc24380b7015a101c00581890446223c3e786890fb125de15f87c10142110c23b87d5058a251e415885c915f110c45787d7124311ac23d839c915f18843a3876b0d660b1442ec90d0565095e4138946845325e411383990736152c2a788af090d089e113825704c20d0a086c2bf0219062e56087dc82271f0448687b308861a2441781130fb21ac42aa8851031614b411484ff09ee00940c681ca84531f5422189208317101c54f84d913f104363e080a10f660434221818b04521f5424180b7015a101c54f87dd0016138437487cf0d121f642b384fc8d13157c0d78112845302843d9810f08862b043ee82c5121a0acc358881d10a21d9411487d90abe044c2fb87cf0bbe0fe64bc87de845314b41fc83ff0b820d144bb85f6839f159c27c418b821a0284012818b039e06340048025058a0b1c0e680bf0a5a074620384f6839f009416281ca8317065c3e084430aaa0f040e787dd02261f3c344839d0ace0b840c581d0839f0f0455f41138bca2b32050c11308860a1c42e80a10f9e073c2aa85790fba27d4114823b032e2b2c3e08acd905e214c2fb4acb8156275e0dc800a845315e43ee8555021e08241148969857e1f02114c443052617dc3af89e50d6a0c2416841cf81422174143810f022609041218189001602ac4f28261058a08a40e7854f1339028642e8287021e044c4bc89d70482090c10d800b01560284152821704360b140e7899d12d2174a4ebc7df0aaa15e41e0856b0fba0e742ef846f08d61f543eb862113ad2176143810f0226001c05a80b7004a00643e087d5048608ec2ba856b0fb2279413082c504521e8c18d809d10ba1f4a564c0f305b92b1e2a582da958b17fc561c5770ad20e74238860085ef0bdc560c5ff14e22afe2388abd8ad20e724f1c4cd0f46))) (q (q (ReplayFast.packedGroup 6 0x11b423f839c808b0bc4079871711d500ae18e82da804311f43004005800a05c4010831b0f9e23843ef85e914d609a41328261061205d43eb81650dc2028402287db0056155430087dd0c4217cc50b875e805717a43eb86050b6616c43ee852d0a6a14dc31087d907be278c0308240804300140ba87d714d6028402387b312361f7408780a1000a050c0b7817514d6059437080210056011c3d981970f9e246c4fa82bf0f820a4c3ee82ab103a1d9435889150d5221e43eb877b0be6155418f87df1482088c2d84047814200140b7817514d60594370802100561dec11581970f9e1f5c15f82c50f820734149852d008e27fc2d887dd13ea160c2cc82ab0fbe1aa4310887913c100ae00280210f9e05d43eb816f0ef60594370817114d6028415f87c1052600ac3d982c50f46243402386050fba27d415586af103a20cc3b2805b00ae1f6202dc55f136617cc3ed86210b3a1f7a02bc52d09fe16dc2ee83b3071a0f7a023c2c50f461f3c14987d70286155430087dd13ea0aac358881d122a1d942fb84530faa28ec48e87d2805700843e782bf0f820a4c050891b13ea028448d87dd000a05d43eb81650dc205c453582c50f4600ac3ec81a905561abc40e88330eca011c2aa89b30bee1f6c22985250b2e1f5451d8aa2808f08f448b8263022500ae4ce857504c608f2012c45313b900860028a6b063e1f7c0028a6b02ca00940b8822102ea02843038021073a236c2e884a711fd0086002817502ca1b84535802102e2009411082df04be087c4b380450fb60b143d182bf0f821f5c050802b0fb2011c2ed85350fa602743ea80570b662b0c3ee86210bbe278a02bc3b90766046c39280b70015011e2da83b70b61011629285110b6a2a8c1c585dc805714b42b985b0804b001453581650dc200840ba87d7014203cc01286050fba0c7c3ef85df0c420b1401585b10a5a149402b402b8fbe177c2c982630b2e0e743ed89e30fb20e842e782da804b001408380f101e6041453581650dc200843d981750fae05bc0b88143014200941ce85730aee0ef43ee877b057e0b143e0890d039a0114023802b0016087c16d40478ef600b402386ab0faa107c208404585461b7400587d5005600b435540258aaa2b1c2b4856705220a743ee87d9063e1f040d787df0c42277c4824021842e0b7c0798107003f00841204005800a279400f8005050e028418d80590232205407980218af61b4a00fc0a1000a246c14387cf13ea0afc3e08293003e047408b805901ba0d0c184813d05a601bc35b8269103a0aac162899d0f4606a43ec401f800a028448d87dd0f9e27d415f87c1052621340128059050e0d0c47087df0d521ad418482d105a6018400f881d0eca1abc419887904560b1416387a30ef6020c3eb86790fa60114010805b0faa0d7c04e87d9133a15d429682691551016e33c841d09860db40a0806f04ca09a44ce87d914b226cc2e685130fb500863e98293109a1aa435a834306120b4410486b110a2245407e85550bde08f40cb805b0faa02b420e800b098606ec0c6814114b201bc21d82690041016e01d829305a61f944af83ff019e04841f283ab0131011607e85f302220ebc2a0843108c602742b140258d521ad408c80dd05a60c244f240218aa60e72002c0a10f6600141478025022e037402287df12f20d0c3e7830900421f7416282bf0f461f040d08a7c80af1f6c4f187d8808b00140508025023a016c08b828f0c0e01143ee825506860e74079832a808b181c00280a1004a045c0358045108210f425440458bbe181c00280a1004a047402d8117051e1ecc3eb862106860c2419582bf01e61f041ce853d00c5009615f80210fba1f0401287df0bbe1ecc002828f01420d0c184832b00ae046404f80f305b20b5c02283d507ba0e743eb853d0c42018e03185df0107188436640638eee1dc4359884305660ab4524805f835a1c32022c7c1051e025402f80d500321f6405f800b00c628ec022406389b606dc0fe819480af1f040128005051e0d0c19587df00421f743d980a100b6015c0858083010e017c3ec806301ae15542b38905073a1dac07a87170d66002c18c82e10566063c486852f040d018e147834306561f7c03586210fae210426482c7083a02fc07a84a880bf06bc159881d0eca22fc31087d709920b1433c841d0f461f4c04e87d4804b00843ee87b3000a0a3c03880a112f20d0c3e789f506120a4c42686a90d5e207435a88330eca0b44169820f0416083406e811900b6021c02f87d9035e009202fc063073a017c2aa80d78a5a16da02fc05f0bed018e2b385910b65017e02f86170a5a16d202fc441098a0fb43eb84530fa900963ee87b309ca157c3448431004a16042a385b50a2a13cc27683a9099a222c3ed80e50a4e2a943e940258b6616dc2ca8515120e1f6a010c0a10c0100164b480eb0f9e001447087df0bd20cfc184802101420a4c42686a90d6a0b4c06e8119003e018c1cc83c3077216cc2db82f70a4a167a002c7b3004203ac3e780a1068609b414586e10f4600140048007004a1f7415f87c100be243415987d90d5e190406b80ed0162106c3bd87d3083a00ec44981f70a361f6a06bc7b3004203ac3e78343000a02843708007004a1f744fa828b057e1f0402f87d909b6243406b811900c60efc1e189f881db0b1c05f40d78fae) (ReplayFast.packedGroup 6 0x1d4618183050f611d3e1b5800687bf0a940788ab50739066e3ea878f09220f7c0cd859d0d990f7e31283df0fba114c4be87710d4f210c3a343df8d4e1ba20cdc6e90fba114c2ef86250ec2057c4dc83df034e066c386872587ce257a353c6250aa60cfc3d9427d80d21a9c13e470983860af22b2c079096d0e561ca856480ff10843eb87d100fe18943c781110fa91ba616187c08dc721243a3407f884201fa2dcc3af085a265a003c521000d01fe03f87d68afb0cfc3dd41eb832e13ba03fc42700c60b0c2ed87d10f461f5403f81eb0d9a0dcc2ce87dc83d7001c31287c10fa61f641b985b90fba1f3c0f582f50d8a18042ff8903026a061e2b787b2800f135c133850f000e061c3a944f38afa0ef203fc7c10fb61f4c1b983670b721f7427987cf0b2e0bd44ff87d880f701ec03f46cd861e1f3a360ca5b0cb11ab601c848c8b7f17942d7c2930b5d07f62e185bf03f91aae1f084128d470bcc3d8469d825a105221fc43f07e51a2631288730c8f1dac286c6cb0d661432302c69d102e1a8413a81a10aa6217c18889b9052a013410a450d915a051647c81450672143419d460388b2015a2f7c4cd0a3226ba2dec3050c0516ee31284fd11f2177c3a385f308ae111c2b1888b02be144a03fc07f096916e646b8777091f1acc4264445891e11122d7ca09105d169617988a68b3b0bd45624597869207a22c9c9f70b862532257c5df092218943a3876109261da40a5815f0e46222c1e484ae8b1f205c41388aa8b03229c3c5455384ea0cdc36186c510f2205c47b885e82c30cdc19c827b02c11546078897f00dd149e0ab8a7e8a2709d419d450d84f626e20a2c14502a618d227ec313137d13ce2488a28894f235c3c843bb8776129a0f5c72b104e07aa270c14b0965129e3f0857106be00a449c44878ce213ca21bc1a90692281a08ac1150dc6183a218c7770ee21acc3958a7488371cc4203c86f11ad0ff62ef8a7e87f309d44dd43d583420f521efc5df0c4a114c55d85f487ab20bc44c868a878b175c3fd43c3815e02ec00543bf83f6175c3e6403d870623f401e43b9916217ca0fdc3b903f60b243bd43b98772072a1dec2f30bfd0ee611e83bd07720efc294823c877f08f40318a54877b0dac52a43b983f61dea049c5af012616c20bec8ff073904d623884850739046e41a84f0810b045c08d8135010a05f21acc3590739074624081d08767028415543a98ad2266a1d1c59900dd0cae3fe847d0f2d0bde2ff86010b4215a44cd84370c31097e3fc8255914e1eda103c5d7040d07ee17b825505ee0cac2dd85bd055a1ac442881fb1292097c1d141fb85ee095417b81fb04be16f419582ad0d6221442dd83a387f60d142dd836b0fa617640b787db0fb2135c29181f909f5097e29d835b0bb907ee06581fb05ee12ac0e582c50b7a0cac15685bb0d6221444d3895f08860e8c214825e874714ec2ee85d90fba1e3c3ed860105ea16544608a6905020c9c2938265071621da19fc305114d0bde3d185bb0b7a0cac15686b110a20bdc4a483a285ef0cac19f82f706b609aa1d1c32b0b7a0ab435888510b76257c22180cb054e0b2c4d387dd11c61e3a19fc23d05ee07ec0e585bb0b7a0cac4af833f08a60d6c3a8838d81ae1f5a1adc4230fad0cfe2dd832b0b7a257c22189a10fb90cae0fd87d48653061c0f1431b8b2a143217bc5dd03f616ec2de82f70f4e0ab435888510a5a1eac0b785350f490bde2ee81fb0a4a14b418d85350652027417b431b8bb2200216bc305113907ee0fd82d7058a1f4216bc1cb0b7a0b5c2ed841f06d61f4c3d1823d00760c6c3ec851d03520aac357864103e60754526431b847a107c1b5890085af222411e4283888610420fdc1cb06360cac2ed841f06d6088414185d90c4e1f6c4608595061221dc30c81fb091616d41e382d686570cb406582a7127d0ca62ec87f686370cb40e580cb054e16e42de82210506057449f85db083e1f742ec82d50fb6165453482810b6215542bc87b3055a254435788330fb206bc27887d306f613b2110c32d04410c6618c87a50a2e1eb218cc51d0a321fda18ac46d07da06b217bc5d910150b661f6839c85af057443e833885ab26842b88291880613dc26c8046850708e412fc5dd04ab14ac11ec5d90fb508e620e87d6844f0c14440422392da26043cf422181960a9c16542178c4e256a107c12d0d79081e2ec880e83fb20dc15541d1816e0d6c20841cb8bae1f7a0dbc2f51101009e2048027081506b6204840b118627c20cac5ff0af21eca002c7d1000a1e3a0c7c6ad055506362aa8765017d062e3ee87d509061e3a0c4c4b3074612d20b8c30f067105be1a483fa82cb0ba42ff412186ce104a08cc0b500ba046a089c3a3111504461f184910ee5043e00e8042821707144ac410784ea298a082c1bd031503be13c888a81db227c11940eb835223cc4d940e589b606dc43d40d788460daa06ac337108a22fa05fc62312090286357881d10661d9448740998e5a13b2022c13d011e096c037808b0146036a00fc2f10cea007c022813d04fd011610d82f10dd1007e04c821b000e0114178801e8133086c003804505e20a8c0308059073a0c6c47684e10dd204f4194898504d208e42a94095837229ea041c6cd0fad018e213836a80b717fc1e08600807300e44a74057902e210c47782ac808f)) (q (ReplayFast.packedGroup 6 0x7542c1836503e20cbc30a41e38bfe180402d8569036711a41ce419188fa239a0b0c03b05661f9435783331395045e35486b10e6a1a144f4401380261f72089c3990741036631186ff0df21acc3b282ad0566241445f8a79052a0a5c0d881b280271e8c0098957002102ae1b683d7084614d41c7839301b22a0c4b886788027004c11080ab002503562ef818f0bea171c3b2872d09dd02ae3e98011013a1f642968a050ef5004e3d185870156004c065832d0595004e292801112ae004a030c0610f65004e1fa874f0fb2004c28e87d280270fd43a78011002607ac06a836b0fa61ecc311834913a200ec1dd85df00220f8c03087cf022621e44be86110936160c288850b03aa064426581e314da0a2412286cb0d320a6c14c863303e618d40d5863080c30bfc14e801f02c2018415d80f308d6045c0b988da83d7188c2ef857c81ab188c13a80d50fb1004e2ef862306121b343ec87d30afa0a74176851d0692004c564844500c102ae2c380cb002202ac044c42306da0222055c58703d61f0429680ab0fb6188c2ef83e3152a0fd43c787d30a5a188c01d852f0d96240c19b87b304da071417f82428157188c2ef83e3152a0c4436687db0fa61e3c28d803b015614bc3d984e78d3209d437384e68a5f1b7c39f876b13d2155448244e78d96191434c8633030220e406741eb8b0e07ac3e043f183862562030c78f05da1ecc00f816103860aec005852f154e01841ef41eb8fb20c643e987db0c460d24222803b07c6177c1b387b30b2e0e0c0f5896b0daa1b7c36b87cf10f21b2c3a089c1152e16ea0f5c7d3069213342be83f106ce007c1c1816103d61b5a089c03b0c461b0c36a875f0c66139c47c83870e8e29e408945bb8c6620e2009c6230025141e0a7850710c5161e3e0857f85861dea2bec7d90fa61e3c1a483f08adb051c3f644658e161bfc1f18413089a125c23245398d9614e2009c14f08be004c4ed41278ebe1dac43c86cb024e25f2289c79f0a2625622a9c03b03e911962328828802b005438645398d6618cc1568757056514be235847b07bd05863c789b113aa2562093c8f90672049c0b045078cde03321ddc14f0775129e4228862892b11e42fe43f187c60fc2243c52f0ae2209427b4445917e157c0d2848687e3117c4e3886286e714e444b41eb8e5607aa12bc3e3024106fe2b88825119506d622585f481e3145c28340a7814e06d40df800a814f1e7c0e189d6810b03c40428aa7014e01841f883de802300443eb42438aea14b427f89170486008c1af40118c0e0cb41fa80110c0e0cb41fa837308a6189412b86a70e39004600887dc8157007c055810a86e7004400e837284af124452840db84c6212a008c0110fad00fe4b589a9019d004601f825700220bbc3e7844508aa0c3c06d444586060bbc3e7830f02ba189419c86c310f2129a06dc15d0c4a036a008c25702ba189401f8195088a0c2418787cf152603742b284550aa6040413a867d0cf619ac37c871d01a600441ff444582ba18942b2845501b71cc424a86c90e46057431280db08891596562878e8a271e243cf801f015702ac4e944958d8e1b2433587230aca034a06dc625092a036c448871d096f209c4984445896e111436186c50d8e21e4413866b01a60ffc32b85128ac7003451545538676211c080451386f20f3c37786ed0cfe18fc2f3858689c309d409d403f81461f02008c011007d004e334866b0cf6209c363810307fe0cec19c88f90c66004c1d682750255137e3108a22845315fc1ce407988aa08a201fc3ff096e034c03c865706f20f3c01f83e78c9a1bca088c5330221028e3e880a30fa903be53280ee87cb06a40d085628147028c3eb43bb88be1b8a051c0a3151a1f721b9c3730f09028e05187d486a326841dd87e085c309d40d088cd0669039e1f283e701cd028e05187d6850715f43cc405f855a017c15940a38c4a095c0ae87b50f9e0a0c17a80a30f1d0a0e12b862502ba254c2c7871d10e9095e00e877a844f205c12b421d8d8621e447b41ff8c5a192c01f41df852e1c9200ec01d0fbd074643287e880ff14ac26f807e8337216c42988be82bf0fb4510401d85920072088c4d90ada13e2084c35111be27ca06dc49509c102c6417876d11ad028e312811080ff077c287401d8fae1f443d1801d0dd1011600f82f1016217441f683ef09fa002c0e8805d073a08741708045102a08ec2aa8029050617c200ec227003a1f74344878e803b089c0cd807f03fe0c2418983110d9a1f7400e87b302be1b1440b8a0a803b02c4178801f09fa102c2068a9f0e76087400582df003a028c08480da89fb007c17885d107da0fbc00582db03a208741ce415f8c4a1ecc42e8513103a057c3b28ab714ca16ea0ffc19b0162089c03f86250fba177c0ff84910eee1dc42a986cb10860cdc27e88f90bea17cc13d844308ae111c55b840b0822158c3ec83ed0a7a0d62113c7a3044e1ba2302c2db0fc60b82113c19b044e1b342ce878f0922189436681570f9a1b1440b830f115a18143d647cd8a261eb2113c4910c4a154c3d985a50f9e106c113878e8db71b6c417441b8c4a106a1cac3a50729066e3e8819b0f451bd637a83f68337066c3e687dd0d121ba23f1c13d01f11f3637481570c4a1ed41fc87cf0f5b16943d947918ea2229c3d84773914e1ef23a9c8890f95) (ReplayFast.packedGroup 6 0x157437289ed03d218c4062841683bb1d7c3b587350d96079c08c40e78baa039c0c7c49112c503561b3803b0a321334311814f127a09cc13d80d5089e11840c786670d1e27bc06881f303ae20e20c7c5d50c461cd443c85030b0a261c51a897c81ab053c01d85df0c46088c3a3834d0ebe1dac39a86cb0c8a04640a280d103ae2712001c51d0352188c0c780d50e8e0a5414b834d0ed6000c36586990d1a23e40ee425f8c4606a428e8257007628fc12f82770aae07ec1b382bb08c610b42098ab90e150aee28e81a901aa07ec0c78747052a0a5c3af8aa503a6125c2094277817e19c44d9425f8b920ecc0c78557085e118a12bc51d068e15743b342558abe270a121c4910365084630381cb0489073e26c81ce802709ec00940298052002a00ec57f0ef60074303832d0486220a022c5090c2100763ec877b059215fc3bd801d065a181c1218126803b01142bf877b04221f0400e87a2837f06fc1f08504803b0cb40fd8607003a090c28c81a9099a1f7423a881f0a0a07562bb856905b101163bd82c90fb215fc3bd8607065a090c022812791121f6a022c57f0f821e8c26685df0c46088428c81a90ef608440fd8607065a00742bf82430f66095428283e103d61f3c0228a3b0fa501161f081fb0352177c3118607065a0074255812703aa01143c742558bbe188c22184770bea191c3c741278d9a0c240d483e109fa07543c74045824e0112108c21103f6091600887d4842315fc10887c4848710941df801c83ab14742ef862303f61434399876b0cbe13b45578a4b14f215743c940e78622189428d83670182039c2c2845703a9039e3128367018207042c28a35007224dc5224085810a120423780e68447146426684ef0ce217d2110c519146d084600886070395082e2ae84ea840b029421f406180c21f5a101c21b0c09080617a82f30f1503be13880ee83f3188455b406180c21e3a0f7c62107f907ae0fd85be83ab175c25741c1888e124a0dfc1fb0b5d01ce03985628367189c293418d85e215420bec6270e610586187841a81e3176407841538bb2095a08cc5d90e5d039e17883de81af0bfc08c4095853e0252061c0d706d9010617786a28027054c19d401180220fd400980410a66030c07381bf0ae2121c0e0816106e20d7c1e98113840216da073c0110026010429980e709ae224c06b852303f21f741f181ea81cf1f6c061c0410026004430383f50a020dbc06181bf0ae2121c0e088250365030e00887dd03aa188c06180130082257422183e30bbe2a543c785010a660dc408984cb0bba05f407341138a66181c1fa811303d6065c0e082b306be20740c684f682fb004c00880410a66181c2e684d902fa28642aa8573017e0e743af88ff03a6122c12b417d87a612ec0be41eb89f213ec2aa8345017e23c41fd41b382260d7c211820306e501063ec8041018606cc0b081e3924e1bfc359884d05661f3c0d787ac8367004406181b303ab255c3e941b3869223ec39b87030dae0d2428b84cd06ce135412b850311fa0dfc2c28589074a261a0b0c16100210086181802081b3152427140418fb21f7406180410022004c0f280d902c31f4c21181098a521f6a020c501002614dc00881e507ea0dbc0848423008104263e980d98c46257422580d9124d039e3e780df8526282442640c3802602ae16087c080830f5c1c78373040a01041b1401380261e8a01ac2f3077a07542b781b30c01004e0088013123e0044009842307ea02ac04440138022004c30383f503a2030c00981eb021200d43e780df0f2a039c3db830504a9039e00887f503520acc35486b50bd20c3c14982d105a61acc2f684ab05c2082c0a381590c721974388867701ce16bc266836908c9037e0f5810901861fd40d482b30d521ad401a87cf0bd20c3c14982d105a61ac44288915029e038407180df113609cc13d8659105227bc22e862d0422222a01ac0c30022004c08485ed03221e540a7803504be0bcc3db4035818604240f587f503520acc35786410d62245435481d304ea0b841fc83110626183401a85010eaa0da45144035862206a43fb83190fd607dc0f8803503ae0f8c41c84148187004400981eb0212181c1fa809d007607440f187cf052625440a7879b08fa264c0848011002607ac01d809d07ea181c0e881e30f9e0a4c4a880cb0bda053c3cd847d04ee0ccc2f4830f109a1aa435a82d10d5e190411187bd02c207bc105820d0a36030c2b641e38322078c3cd82f3044628fa0f5c0110026181c1fa81d102121f4c00981eb0f92004411087cf061e17a42f682450f221ec43c68243114d091601d8275034a04ec34888270e56267a121c3490a3a00ec19680fd13b60c1c33386690cda08ac35a88270e56198c1fd843514ee0e1c2e483950a820b42110c3490a3a06443c689db0cd2209c39583ff119229da0f5c7d9044207ac2b2422186061e3c0f5c9db0cd2209c49341d588f21c3a0a4c3090d9a0a7454982db0c0217fc02d84390a960e72084c0110026181c1fa858703a2042421288890fa61f6c28d87d903520522084c3f50c0e0044009858703a204243be41d18a5a15c441284f909ee00a41af83990e9e0e82084c0110f02262428e8349086223d415986a90d621abc4288641106629cc27784cb0b8e171426687831112149406b81d107ee0424287850b0b72)))) (q (q (q (ReplayFast.packedGroup 6 0x12ac01d860702920efc00885e90082013c20e84750396050c0a784c30916184c3bb86cb0d661a2c0fc86db10ae1ef426e85bc83f31e443c641cb8b360ce2027c5ed01961f1412b832b009d05263e981490395030606087a88397072c0eac0fd060615920e5c78f02c21f5a0a4c149095611d401081cb03aa00ec3c7814f0fb2039c3d941cb86021a7a0a4c0cb0396052421486071112081c12241cb8c0e0f1400887f08293181c0e580110f4e1ffc01d8a430f72039c0a780210f2d039e13a89fd0275010610880e7037e167402087a50f861fd43f987950352189412a40418422039c0df859d135a010431287a90f8e287c40240418422039c0df859d135a01040a481d50f1206562488731043a283a0a4c59d022200ec179833913021b1c12a86930f36138410040418082044602d85ff0c0215a4236839c8083063c02040e784220bbc4fd87d90f461f4c3eb851d0076057431280e7032900d6001801d061e1f3c01a81490582181c1df80110f821f540f487d702ba189424889a10886011c25981110e4e065c55c41e988ea26820a2c14503f617541a887ca82930074001830f0f9e032c1968149059505160088607065a1f140e880a2806b1f4c01a82c10c0e0efc00881450c4a079e3ea81a794c21f5a0a2c59d006a0b040a287c114c226b43d687d90fae06bc3c7849112860acc01886b10d5e24543918833019a062422484b5018a265c1be837909dd051630382c100d70efc12240358196181c19681450c4a182400880350fe21fcc0db841d08ea207c2ee81ad0b5a0fb446284c100d612a201ac14502920cc431287c1034e00d401d89430352079c4c041a7828a189430481490f820044198896d034e1f940eac7a9037f107423a881f03aa06b20d3c607065a1e9c051803b032228fc3cb41458292069c0a285a50f6d05160df859d0289079e1798772828b05142d2879e828b05141008580806b1ea401a879e828b00ec0a241bf8f62010445341a782921f643d187d30f8206bc28e803b01ce28fc0ae878f03221f5a0c7c7a10f92147401d80e682930bbc0a4407f853a01fa0acc447022b15842ad86ea81cf0694121407f85da198203dc3470aba0e0c4e785f2808b18fc37683d080071f74001801d042206fc02280e70fae02ac0c7836b0a6607941fa84e506260c443e981e90f1e242403d87db09ae01fc00583ef054a174a03dc6230bbe05742488761088e115c1b381150b0a01ec4f040bf8ae613da022c1bf00060074022889303f2181c0e5862306260c443d187d30fae1f6c01d815d017d01160df82110006007402280e78f9e181c0e5830f03cd03062038854808b0dac0ac80c10f4601143eb80e70fa5056629084d7142a099c20082a30ba503060fc860703960dac311831306221e8c3e087d30fae0a7401d815d017e1f6c29084d7142a10042e940bf89220d9c28d822101aa03041e483cd14bd01160c781fb0bbe188c3f9880706ce146c0d380bf0b12076402240bf82b2051c01d856d0c7e1bb445686b1103a1a143b28383070a02fc1d583d0834f0b6415d407b8eee1dc43ba86cb10861c8c5318a6500f50456372888b0d9e00dc1e684b50e4e1c7c32286d9150e0d541c040e78c46177c0ae84910ec2111c22b849103f6177c31181a701ce1dac3bb811484af053c3da41bf8422221400141a78c4614e20a2c14f147e254406981a70289000e00187dc823b13340df4099816e0472001c0030fb101ee03d827c8007000c04c8211003a0d943e982570bbe188c18983110fae0574248876108ae111c12f81b106c5097e1af827704bd0d9620e8a5d0f450d8e1b18a790aae1dac3b4890b0d661c8c03d8a3886c71b9451a870d006e25421afc1590c4628b424883cd117109de28b83670c4607ec0ae8a2d092203040e0871d031212d42c283cd1469097e18883130bbe188c0fd806905661d24354881d10f21d9405f8a790aba162c4c3860e80070264108801d0fb20fd43e9825f0006095e3eb818f83f6063a001c03b0352188c12b82770fae14041598003088e0d7a12fc4ab07ea097c111435f8922177c31181fb0d52207443c8765022b278408a853f017d0b662ef862306ce146c0d3803b03f60ce448986c30d8a1b1c0638879102e210c36c86110c262a5c51c80bf070a161424b83cb07c90aee3118a3c828b19ac38686c7028909de2ef862304ee05742488761088e188c28e81a90076057449e827b06220c4c12b888b0566155c050427784be201a12ac14f1479026604c87dc848709d449e409981321f62013c027151d08864b284470e09035625a87210709026604c80d483f3181c0e581e7831e1f5a06ac0ab0f4502663e980d5003a0844303836b039608841118099032e06943e087d70f1e1ecc24880b912b21b344b140998076147430381cb0fb614940f381e50bbe188c3eb878f02ba0954248893d0f66258c3b0827304f602541898457088e07e4133888b0eca132c2ab8098844707743ed42218fb607743eb81e98bbe090a0f3c5d70a3a00ec2ef862303ba1f1c0ae8491127a258c3b0827304f60c4c22b844703f228d43b28557099e02620eec41d1111035610887d3003a188c2ef822101aa1f043d9878f01ce02e417f80950fae1074443894b07de070c00540d581aa17542ef862306ce06740d5814f03ba17cc53c8a4b09d2) (ReplayFast.packedGroup 6 0x227205ac9db0fa501c602d80b4804301c418480dd004203bc4d683e3061218742458a0281df0c241818a710c02186c23880ed8b220e72010c30901ba0f8c30e802109161e3c0a78a0281bb230411e4071861204b4060861b118218742c887db047a122c07687d7152207543c7815d07c60c244d38a0d0dfe1be41b386450d021c7c0ad8071020612c406e83a7079e2a4c37687cf061618fa076c0cb006a2a143e9839d007601940a9401d803a1f72073c577092902d64b985fe80e31154080401d800600743ef405980ae1b1200ec01d061201643e0829300e2029a058c74f0fb501c61f1807080b3007402c80a78f822a343eb409f824a04b4501405980b2170c2e0801d061201c630d859506de164430e848b150a1f041ce87db055a0f4c35486b103a621440a983fb0fa60d142118535071d016604f801d00b20c2430d85910c3a1284542832f065a032c12787c1073a0f4c03882cb050214dc2db40718aaa15ec2b987b30fb206bc07682b280b30c2404f861b0b2a08f430e848b0662000c02c83e3140601c4107409f803a0c2419680cb013e094402c83e3131e186c5428a95088616442ca878f073a1f6c0b986790fa603c43ec8573014e0b2a04fc3090c3a186c2458595047a027c092812d07c6280a04fc3090006027a053c61d0942016414085370e99027e35e807100b101961b387070b2e198c33287d90ae6018629689e880b3187430d84a10745007600187df003a1f3c186830b06120164313861d0916186c06587d7150a128416080350b2a16642c887a30fa61f6c037839d0076146c1b3815300e20e7c38380450cc60e1202cc01d0f9e0c2400e830b00b217943eb815d08a61d6c3b040598c3a186c542848b09420f8c45b878f00c21ecc17f85990b2209fc037839d00b215ec425406185821e8c06580350b2a1f4c3ed803b0a36054c273870a803b007419786270612000c1fa80cb00ca202401a87fb05821ebc01d80610f3a117c4ed863b0cd1018616087af053a0bb439d82dd05b6082404f800b014e01843df409f832608142e94061816a018415e880d032e157c09d82330d421a42032c331053a0c241fa8065013e0bac30e861b016200244b382e301ba1e3c22f884f020102c614e80a505c6259c0c985d308760fca052c43d1119027e14e82dd05b6187430d843d027e098c2a780f90012089404f80a512760af42e985951079019614e830905da1cec0328675014e002a032c29d05da0fd403240a7816a1c22030c0b503920af200ec01d02ba053c030801d029e000c05382ed0f1d029e184822b053a0fd43ef878f00cb2b2439d861b05b60fcc4b381930ba5007600e806508be0f8c41486fd131e029c37f86f90ac2178c09686cb0eca03bc19d40658182007407380ff06761b144218a6501621b1c33588270d42000c3c782ed00c903fe22d856110fd019614e82cd06120b6c10486eb01fe1afc0338065062d03fe37586e50d9e19544f78053046a08c42af8199123a18c41a987e881cf007413a80c185821e8a00ec01d01ce1b14060824b0675039e22f863a8183007422f80c106761b1441388431262218a060c45f01821dac3b286450d021be4069810307fe01dc00683ad0255030622f88630bf224c437f86450d02034c0818077001a0ec409540a78a0e1704499401d8612032c053824b06761b14363866b0582007445d891d0fae00d43e940a7814e04c403088bb0e3a293a053c00306120b0400e82cd0d7a294c3aa401d803a1e2439d80a70a2502c62f181b4802b005415940a380ee09f2046c9c90113284c27c408388d22682035c6310e1a067c155404f8b8e13c2021c07705c209c432440038006084200dc4db0785006620f85310031000e51d800280330d5c1c8838f011a010c00d801913d5010607480fe806b0b04044401d85da0bac3c540118076039a001c041006a000c00e8011009e1f3c03585e90fae020c42a404f8b3a013c035c6250fad013e3e087d7032a1e3a008c04f14c20042027c0410c0e01aa020c2c1002300d4001801d0082013c3e78607065a03041df80110162028c08ec5710a5a220c14885fc818302c44ff83030fae18944d685e90672020e3618879010502c6303888503a1013e3d1804f028a07a406087c30fe618942ce84f30f2a02c43db40c183d200ec2ce84f3135a047431287c701821eea08ec9ad039503060d089428163068412a404f85de27fa020c0350006007430380410f9e17a40a483bf0022013c3d287c30fea1fc40d480b10fe6107423a81dd0fee0c6408e404f8c0e05241df8011009e1e9c0df80c0809f052401d804f028618943e388050352087451f82750505050e0a1815d135a1f1c19f83d50f75050e0a181710d861b1443c881710ae235c40241438f8e05840c781f88147181c05187c4809f00ec3038149077e00442f48041009e060c20e847503ba08040a1814f066624a426484c3078e122c103821d1016057c3cd851b06ce02dc1c283610daa10240e986aa843b06a428e869510ad081e3e4875303f214741b38999027508062f48607077e00440c1803b04020a4c4a8415f883a1c040af88c3157a207a100c475065a1f2430080e70ea20c1c2bc881e830700ec3e287ff052606a428e88570d521ac435786b5122a190416881f703e6091c13d833303062a1c41c80d0809f)) (q (ReplayFast.packedGroup 6 0x123441787610d52207422386b50d8e26f444540618ac2156c313815d03f609e4138822f091a0acc35486b1103a074c48a87230d8e12d42598339088e1af433f812d0dde10640688377079d017e02f806514c5017e313815d03f609e4138805f055a1aa440e81d30d8e1d9419c85f3145e1af42e0869c80bf189c0ae81fb0b8617242f9875f0ed6074c3658339145e1a7435e40518bca189c2f9848f0ed5003e3d98015001e01442f680fd065a1f543d1818b0f8206dc2fe87cf0aaa26843ec81af105e1abc4198a3b0fa60dac31487db11821654534832704ca21da028c05109060b043d3400f802a017c0ae87d50fba1e8c3d9862701821f0400783390d8a1b1c40b88430cd622cc3ec8533121222cc3ec8a6503f628ec3e9836b150e24043ed8367038201842aa856101ca1b94005809700d5018603085f2801f1f7431380150faa1ecc184800f0fb2157c0d78a3b0fa623043ed85170c52028439687651165003e00a87d50a66242400740658d8a242c40b80618b860ab2007c3090fba07ec31380150faa1ecc0ae84ab14761f4c1b589010fb60d9c0e0806114c6003c36186c50d92074c40b88430e4629943ad81fb082610640c4809b00d61b92030c7dd0f6600543ea827904e201843e789f501de0c3431c81150be61dac35982ac80c30c2430382cd0d7a186c30e811f094a03cc38b887105c6136c4b3405f8f46016600a81e6808710ec2544015800600543ef4021830207d40ec8838803b01bc4768a8a802b0cb406580430596032c01083f50a6e1774214837103ca00540a7801d00b21f043eb87d913ee24ac14a82970dfe1b2c3598645066a0acc0698077036207fa02cc0cb00420fd429b85dd0852005405387dd029e03f400e89a10ae2016422189910f821f5c2c789f70d8a03bc19a88ed04da030a021c021002a010c52182c1004200540a7801d0fae1e8c3d983e304ea20b44d34043829e00743eb87dd0c4e010a02cc9a1091215c446183b5022613fa026c05906710086010801507ea255c073804d00be15c429688250111017e3e087d303c61f62026c0e712ae03043e989db007619a403088271346249c1ce80830fb10086065832d016a017c00a80650fba08f40a7845f07c61f6c41489330f821f4c37f80c7018a01344af83670c8a1a0414a8a0d150e10cc01040b5802a255c3ee845f018220a437f86450169010e22f8339008612dc36240c387b62462021c4a7067100563c78015065a037c021848508e2027e061839c80870cb400e8015013e037c30088e7060a1f3c077884d0d62207448a88510d8e26843eb815d119e24bc19a83e31142031c32887b30fb20d2402140df88fa17f40c880f90ad2037c1ce8167093e2a1430c8269064d03be14987ce81bf11f42fe80f90ad20e7424f886b0c31027e04f87c0818716444d18a990c35027e3c781d50029023609b8326802b00543ee40718bca037a01ac4a30c39005601a8015014e0cb4032c0c314aa14dc2ca88c110ee20640f088ed14d20c9a00ac32d01960054053805f8846177429d82ca802b029c00184ab047a00540a387c10f1e1f4c3ed83e306ce017c35486b103a621440a9896b11421134154849d018a0d2c26987150e261c3433f85e10511017e159884d032e1f3c038848b093e28a4381882711f6249c1a287d90a5a073c27f85730739005611e84ab003a000c3e0878f0fa61f6c02f83350d861b1436381d3102e209c47d866b02a60ab41548015025e1c5424e405f8956000c136805f0d521ac403281d3122a04bc0a9405f909a017c3e7853700e21e8c01d806080cb0d9c1f186a90d62074c39a891510a2054c4b58a8701a6228422682a9018a00dc1bd84d3093a092438c405f8bba0d9c156884d0b8e1f3c038848b097628a42da870b0e061c1c2c1864511f61994281837b01a500d63ee878f006a00743eb815d0c4e0ce445d86c4806b03040f283f5065a032c061803514aa08f43e987db00760d9c28d806100e21f4c30c861d0b0616442cc8823102601bc02f813d073a11ac22084c50b9a0f1c2d385ab0b460e1404686d5143a1f62030c1e5018629543ed8367047a122c24f8a290e0e01942cb86630cca0e743ec856700c101c630c861d0b3223b4409807080e726541c1407180e211ac42040718c3216441ce805f88f61f9a00ec003003a1f7a026c29312bd00860a78100803b0084184801d0c3a122c0fd80ef135603140ae83e3013e186c038804d0f9e0c2c42682930d521ac4357895f055e25444fb81d310a21a9422184510f1e104c45085fd060a0dd42aa80730f65013601080030612007430e848b03f603bc4d580c502ba186c026806700be151c092878f12561bfc07886b305e617ec15989a10f6606bc3ec405f8c3a122c0fd815d09560fd42ff85fd077a0bd4221899109121ecc2c78829141a0e7c334871d0dfe034c25886b306ee017c37883ce809b0b34184861d09160f8c0fd809f0206151c092878f009a1ecc17980f0824b04d44734103859a17fc1de82f50f6601343c74073854e0cb4115830701fa01cc0818235046e08340d78636820701dc13a864881df0c2400e861b0fae2a14077404d862e1af435d86b9009a017c33986b10c86093207fc71d096503e62bb84850bf9008600e80210f8103c630d80718c02264403840ef8b22039c1ce40dd8602) (ReplayFast.packedGroup 6 0x144127800d0d5e282a006c1a10d4a08c4119800d0762156c02986530c9e195438689df0c56178c05f400184ea189c19d814b148a0cdc0d086590c6a1a6c000870d055620743b280030c4e0cdc19d814b14ca1af431380c28003189c000800d05661abc40e86a50eca085453280c2836f0a4c4fb40659106100c0324155801e1de2086ca3b153901f608687a280eb01f403a40b1859202c20a9c5d906ce074c39a89e702a504c6098888a828b09cc0ec81db069d04c6313815d0076155c53c876b0eca191439680d10c52042e01d851b033a06ac41c802103b206da07fc5d901a2199c0e986d102a900860628631018e18d4139802081e3042c07f80f107120e2c2da8145026107fe14387b2825b04b427041fd83ba0c541d441e987c60d2428e84cd06ce17640f4416b82da0e7209ec56b02d500ae015813c807b0f441f3803c82db16440fe89a28133186430d83210131043e08781c9037a060c0b641fd8c3607e60a0809883eb122c09041f1832e24f2089c0ed0226047a0f7c2390bb907a62cb8153091618642c18a270a0612b4523410986b604220f3c8dd125506fe129858c835b133428b88e881930dac064418d87560e941bf416982ee05a4037418b87de002a0b6c18b00dd02a617880a90e7623b4191832502da063209cc2391022059c1b884e502721d642ee408b8abe022a09cc23902ce06b40de81bf07da04e2045c1af0115078e11c804083c306244ba41dd82ce17f20b5c5911346060c0b54007871a0d6c00341db907601da0e5c1f1036f258408c40a3899a028c246812082f70c344df4179860217fa06dc0db048105ae13f85b2821f05ac0bc806e80d706241c7839300d6043a0b9c15f036e072a09dc1830c2e0a042da413382e6067c1ce4055874e015207bc1d9091902c609d80b0816700543bd402b831605e40e740278472220a004c3ed033e0724013840b03b61104004829f016602e415c813301ee05ec037821f0055076e0e48091037d075616080ed06d6047a018c397006101362ec804c80e307ec03840a5863a0292090c5d9024107462558488839f131c3eb41cb898a1f5a0e4c4c30fad06fe26087d6837b13243eb417782ee1f5a0bcc1790fad05a60b487d682d705ac3eb41b788d61f5a0dac4690fad067e23387d6833712ec3eb4195897a1f5a0c8c4bf0fad063e1ee87d683170f643eb418987ae1f5a0c2c4b90fad060e25087d68303127c3eb417587a61f5a0b9c4730fad05c623b87d682cf11d43eb4161884a1f5a0afc1750fad05664bc831f14d5052611187d68227044c1b5414780061f7a07cc0bb07e1029618f80f90149051612c8328825b1a4439585ee81f329ac4bc40f181e203e409641438606220209fc0ff0c3100d6470803500dd024e07f81030c3618642d88093028223b412d8326827b238430e413b884e042209bc0090436007c302405989220162098c0f901e213ea097c45f025e0ac4358881d10a21d9449885f6825f170c2e4894481bf140406f406b8a0201aa055c0ab0fb504b618d87da81b3140406c4007800e1f6a095c5010631047e45287da822b23043ed411390d21f6a085c9010fb5032606487da820b224c3ed41038a561f6a07fc5950fb503ee280883c81f3135c3ed40f38a020dba078c51f0fb503b629287da81cf0c7430d40e58b06187a052c61b0c3a03944b382db05be0a9405240e580120a8c05282dc81bf09a42cf407580ea0e12065c2fb1565030e186830b0d8222f2060c4830ae2249204cc4ab0949017602e8098817f17d40ac85f2816b05444a140af887a03ea053c0a70bdd02ae29285950d05029e2af8ab081470fac1f489ed154a082a050c119107e18a204fc2fb114d026e54d861a812f03bc155408b876607f42e383b8811318840cd40858a3604644b081f2810715bc11440778a36154a00ec8ed003a187409f82dc80db07ec2668519154226ca035c08b00da0f6c54440698ec6249a032c52d10cd018614f88d280bf136c42c405982a207ba02bc5e10aae17c2028c157067501060018803002a1e1a01bc1e5001f00540078041006e1e9c2bc85fd103e17ac23f809e806f003c02080370a6e15e414288c70bfa17ac2d883b501d90136385873f1449010602087a280370a7417581c50216006c03f80af078621c4101401b8036042a020c051015601343e7800f04561f743eb815d0c4e0102028ca61006d013602b803714ba10744d680ab0f1e1f743eb84590c4e01443ae804c80af00dc007801f00ae0bc4142805f037a017408289d900b21b4a02fc00f006e297420e80cb065a007c02b800b05e20a94042405988de286a02bc0b7015a002a020c0410519014622c805701fd0106186830b052623640518950806f00543ea403186b202fa007c7a300a2003c3c787b30582053c30380150faa079c3e0853714ba28ec25581fb05aa1f4c3ec81af056628fc35486b10d5e207401880370e6a245432188330d8e033406280c700b20c2419a8271107218e432c8069052a13443a586730d1a017c3ed81db0b2a29a40c28619094a0834116842b0081017e28b83670c52156428140598c3623042c187db099a145c50840518fba1ecc02c806108b2189c30380c10f82015c362805100be298a030c00f0f1d017e0ae806500c10146028805e80cb15842ad82930bca189c13c8271045e))) (q (q (ReplayFast.packedGroup 6 0x19040fb804d80761dea025c36b01550126163837106d601140f280ab0ef60d9c0d484cd0a3a00ec4db834d010a07640eb82b312861ac448a8685019e01d441c4045858a1e8a018c607065a006200dc39b02d900663e882c500321f643ef803100361f52018c7a303520acc35888511465006e3d181a90fa20b1c51d81130ef61f4c095807d099a0d9c04289b703ae07641a3834d0036160c07380ef01d602d42af82f90009006e1b384cd03f6140c03687370e7a155c39586850d0e00e405140198fa2220c162852d058e1e8c3ef877b003600643ea8a3b0fa601f428d836700460e6c18f8035051e00c42c18045036616dc1e38091010e0e1410686df01b6191449182f8808b0d9c28d81a1016a1e3c0028159067a025c30e86b309160132018c7d10b62186c0d9833d034202d4002402382da28ec3e98367058a1e8c28d82c70ef601f429681fb06b20e742b98031022e13fc2658197013220bc2c187cf0a06056439f878f0c8a248a00dc52d015603c41b5401988a6006445480ef10610066163877b08a60b143d1848b10521bfc37c86b30c8a1a0438f884d02b61f3c0ac878f02a222b450588a313de12c43298054802f006c3e84013857e011415f87d100061f7c0248019053e0a842e8800b038602ec14e80130bba103415a8023031208642d48a670415004e00c82c3053a173c0258017083e004c3bd803700ca11bc240816a8027107c00c829f05420b0c00581c301760a74025832d002e1b741ae802300ae0b040c4801300ba035c04680af0c39015e00c829d0096005c0da806680330064438804900960b0c02d82c100c2015c51d8065802e004c0e2821e80af06d405c805680c3080407c81370315016e00c85d28027004c3e7405780c208a415e4049827605e4300805b08da061c1ce40198096012400c817901ba082406c40198096005c0248057036a03cc10082c30b9a019c0e282c1003205543c787dd0ef61f4c03e851b06ce01cc03286c30d8e102c20787350db2176c27a89e880e7189c0ab817d06760c2430e848b0a5a06ec1e380d480cf1f3c1618a3b0582004e0aa878f00ce004c31387dc80271e3c2ec87dd002605ec1a785e50ef61f643e9807d0a320d9c03d81c10261019e36288430fba27d410b405780921734025801704360af407d839b013615340fc861880930f0c15c82c10326136c0dc817f0096176416181550172005c3bd878f0fb2015c2ee8a3b002e1e3c3e982f70fba0124245814a80af14640ae8003083e10143e9807d0c02248c1b387dd0cd203fc3138459108603140e0806700ae2a92024c0170c3a186418485a90b420814024878f0fba055c22c88d102f9012e1608112802f012c11c8127002e06d43c7822300960b0416182bf002e0ae43e881550c0e08e42ee8515004e1dec3ec814f14761f4c03e8067068a104409989a3030a04f2033c367099a17641c18073136e1b5436b80c5033a06ac08587350e5618b403385030e86150c2c6404b857e01163e882c3003500861f184cd0692054c37a401b81661f5200bc0830fba088c11287d50472002400b87cf053a03e400d81370786062c08640098302002200bc2250faa08e4093876f0586088c16082250faa08e404a877b0f1e053c2ec85e502aa181c2ee85150a5a28ec3ec87d300fa13341b3802106120c2c186804507c2038414c80c70536005c0684045808a0adc069809b0cda04cc331894108110116205898b0265005e02287150c62034c025834d0356005c33640e18bb2196c09f8737091603942814045859e034c333866903a619ec0908101089e1272010c367029e176402281190042075c0ec85c9018e034413d859b066903461b384cd1072042c1a689b6818f280406840458e7e1cf436586450d0a0cd40688383070a09ec13980c7068e0112010c367099a176408c850303ae076401082d105a6038407182128043053c35b86b50cd61a4c36189ef01a20cd413d8020842715145528213035626da114c1c30315089615f82250afd0626114861b04ba098c0c4422984c2096c0c44225802a1f42034c34900d1088e0a3876e812b08e40da822302e202e404a85d107de104401482bc844705c405c82390815017602e87b28107020c3d940bf817e1eca032c0650f6505e60bc87b2815302a43d9413d827a1eca06ec0dd0f65036e06d87b2814b08ac05240f981f21eca09bc1370f65032e06587b280bf017c3d9406180c21eca04fc09f0f65006e00d87b2844313cc3d9421f90b21eca10ec2d70f65007e00f87b281af035c3d9421b92761eca04ac0950f6503d611580f4843328c43d9421594ae1eca108c9e50f65083e48d87b2841b25ec3d9420b84fe1eca104c8d50f65081e10c87b2840b08fc3d941cd84560732101c56b0f65080617587b2837306e43d941c383861eca0e3c1c70f65076e17887b2836b0bfc3d9418984761eca02ec05d012a26c40054083860205e430081b5010504fe2e5841282770c043d94103899a1bdc064c1530e51024e09f81030276060404983b7031203241ce41c5838a1eca0a5c62708b2055c0a541bb84da09d42db81b38aea1eca0a5c1b30966170438d81d30241041643687b2818711fc2fe40bf850e0b941a14007800e0412029ca3b0ff5014640680030fdd00ae0dd87b2801b06040154001800209d43138a45066e) (ReplayFast.packedGroup 6 0x8600b81fb0002008c28a85350f461f4c01080270fb21f7c3948707099a157c04580eb0e6a00d42e483670c16104a013c8330041008e00b80f30022008c0f787d4804725b415986af106600843d281ad0f5500862f787d8802f14b400d87d1058a001c00e82bf0fba005c3e0401d8a5a006c3e889ff0ae226841a085b7032a220a003c1ef000d005e00d87d1058a005c3d1401b801200040138040802f14b407981e50022005c3e94011801200040084017865a06840fd80150a3600ec1b380270faa0acc3f2803f0d621abc091868510a2190403a8a8103e607640b1401580121dea008c35b00d5003e2af8349035e003c0b785c90b8a046c42d400f835e157c37f86fb0d6620cc027885a801b068439c400980020b1c0a387d08003003c37480170f4600043ec800d002a00240f480210fa500360078011001e03b4164811e8003000400687d1003a1f3c00a800900921f72000c00d0fa200240108015001e0fd405882c9003a1f3c000821d036e1e3a000c0ef00361f4c3d1851b000206dc3ee878f026a268200ec009001e006c164801507ea02c4010800d0fa21f4c3d1801d0342008c3ee812500f21e3a011c51b0c4e114c00085c711de054c3af401d801e14b400a8009001a1f4411080290fba189c2c9878f0152076c011800b0b9e071c082801c805300ac02f40238a5a06cc10f802909ed005e164800e802b003c3ea842111061f6401087d30faa003c16487a3001e1084093801702321cfc35982c30f82177428a800d0fa206a40e5885704ea1f3c3d680150fb9005e004801b001e0b0c3e08421024e005c01180370aaa155c02587dc806f06a41b3862901d601b439485c90b06074c0fa8618804700f40074017801e0b2416187c1002e06a43d14017801e0b243d186070012003c21081270bba145416187c103f60b2401184cd06ce00cc00b83eb052e076407582ab0d521ac40e9868502420634356401786ce133431880170e8a18a43948735006d00ce1a689b700661e8a00bc367099a18c400b874512ca1c1c3328037837e140a011c1d70f45005e4108aa5136a0632008c063024d003e00b800f00461dea007c0110f9e003c0108009001a1f441608013022605543ee82750c4e1f4c3bd807d0a360574083814506ce255449e86c70332068c36c8039107100060d0827505561abc40e86410d8e00040fb40118ef600440078021001200343e88037022605543ee86270046004c03f87d304ea057401d851b03e1008e00680230fa100460078021001200343e8877b006e044c0aa878f0fba189c00880130f82180c33489230fa500463e9862708b2041c36288430bf215842ad86c90e461b1c349827502ba01dc55580f710c1003e3bd800d0fa200443e78017023a008402682ef0f821eb4004815d006e25b400787e50fa501360888016809717ac061839c80230084004800d0fa2005c08e80110f821f4c3bd87d902ba287c0074011802e04740108009001a1f44160801303aa050c0aa82750f1e055c3e9877b0fb2146c01d81a509c224d400881cb0d2e0c2c0eb8915010227bc41c404988a6189c4ee4023806e0b2a010c8e5084e28ec00bc00d002d002600c800d001200840f28023059500d628d8a108047008400487c102c2049c3e980230092262c30d861d0b32060c0b4806f031e00d40de404982c2220c3ec40238042058409387d30a36220c00487c10fb213340d480490096170c07788ed02ee063c0de8443014e1f740b380228097133428d885b01d61aa42aa855f02a61f740ee87d48093008400487c102c2220c09387d3009a01243ec81a9099a268c0c185910a3604f4101818f030a23b403787cf040e2634282804a809b060430c859902d207240e7819f031e23b43e787d90097146c26688570d52054c3ea4049809205d41ce40498fa605840938883004200243e0804902d2023c13483230b6603bc2aa80eb0fb101260de87d9006b146c26681a90266008e03487d4804300343e8800f00421e94164877c8043008c00687d1001e008401a803d85921e8a01ac77f034e1de2011c00d0fa2003c09381610ef2024c08a402187ea00343e880090f82008400b82c902c2220c3d54021899a145c01080c90359008600781b10a2e0d2426683670042054c08183af0daa23f401e837e802b0d9c0d481fb0232072c05080850e7e1cf413d82730aba155c01986b30d0e0aac2e4870d0932104a004c7d300120b0c00982c1001a005c00687d102aa044c11c88830fb2013409640098fba0b0c00687d10ef600543ea823903ba00241d4401986b62392006c023001a0a3c47086e10c3a060c14580190f4500360228023063e003400cca3b0faa0afc3e08535065a181c00c87dd013e00d40d080a5000a03bc0f3400d8a6a0d6c087800d03c100d62ee82fd05d20d6c3c78031836e1f3a011c7d312d20dc402482c7058a01543ec88830a5a012c01883970ae616dc0ba802303d900c602d8591073a166402a80490fb214b41968607006a00c42db818f00ae26442fe805c80af0cf44ff80568063011402487d911060cb42aa85710366168c0d080610fba00c411c81730faa04bc3c740618c0e060402ec0190fb9016e02a80490fb214b444185b50b6215c430c819b00af00c43ee4055858a0b1c1b881ff0682029402587a304da068428d80970d5e)) (q (ReplayFast.packedGroup 4 0x10ac07a80cd04de0404005812901d205fc317400f800e1f5415f87c10ae2059401840078032005429681ef001e004c3e08011004600542968007003a1f740ff81b30b6216dc00087d5042a132c26c888301be064405f87cf07c601c200ac0230f46003c00987c1002a09ac3ea40158046052400a812b0fb1005601187a30fa600440118149001e027c3ee80130f8207ec00a803b0fb213340d48017088605c43c782b302661aa4358863d010a0d9c29e81d3122a15740ec81d7006627b400d4017801e004c3e081a90292133400a803b047200440fd8023000214141f080170f1e0acc35486b1010a0d9c0e9891503b2075c019801b882e053441c401782be072410881410085004600780130f82008c00a800900021f44001804100361ebc4068239029228ec28c81a9099a1fec01d813906ce28fc4db879d068a05c42088409016e02b41f0800b03d6007c3e7400f8012000400b800f00221f440288003008204e4029401180460084013853501e60042013c0230f46003c3ee80170fa60afc3e087d9013a1f5411c81fc804305243ea82bf0f82008c00b810907c61e8c3ec84370fa5003e01080270f82005c0a487d502121f6400787d2804f002400082bf024e078c3e840218046000401082230f81008e00480010a6e0b143e881ef0081) (q (ReplayFast.packedGroup 3 0x143ec82f905fa02243ee400b857e1f0400480fd001e002c022832d000e000429680c10fbe00143ee834105ce0be42ef86210f9e068415586a9103a21e43b289e11306206a004c00b0f1e28ec0058009008a0afc3e0800700021dec3ef87d300b200343ee820f0196011a005c2bf0f82001c00087d500160cb43ef80050f1e0b9c17e87cf0fba1884012400f865a03bc4b780048017000400382bf0f821f5400587df09be1f72005c0090ef60afc3e087d5000e00c4007800702a21f5400482bf01fa02f43e08455008a0b1416687ad05d218040b281cd12da282c1e08227016a077c35881d10cd200b4017864310a2) (ReplayFast.packedGroup 0 0x143e8800300021f7a002c00700020afc3e08009001603f4007832d0fbe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1723602 : (runProg 6 (evenMask 217) (s1723602,get4 s1723602 0) p1723602).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h27 h28 h30 h43 h44 h58 h91 h92 h120 h122 h123 h124 h125 h128
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3905 u27 27) u91 91)
  have u67 := (R (R Z3906 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u39 := (R (R Z4039 u27 27) u91 91)
  have u103 := (R (R Z4040 u27 27) u91 91)
  have good : Claims4 f s1723602 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4135,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u92 Z1007 92),Z2145,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨Z360,(R u120 Z1215 120),Z2373,Z3458⟩,⟨(R (R Z675 u10 10) u30 30),Z1544,Z2594,Z3716⟩,⟨(R u1 Z814 1),(R Z1840 u44 44),Z2804,Z3954⟩⟩,⟨⟨(R u65 Z67 65),Z1064,(R u124 Z2265 124),Z3267⟩,⟨(R u65 Z422 65),(R u121 Z1271 121),Z2418,Z3528⟩,⟨(R u7 Z707 7),Z1589,(R u124 Z2675 124),Z3761⟩,⟨Z875,(R u37 Z1906 37),(R u120 Z2886 120),Z3981⟩⟩,⟨⟨Z183,Z1126,(R Z2325 u125 125),Z3335⟩,⟨Z492,(R u124 (R u92 Z1435 92) 124),(R Z2482 u128 128),Z3613⟩,⟨(R u71 Z751 71),(R u92 Z1643 92),(R u37 Z2710 37),Z3816⟩,⟨Z906,(R u101 Z1939 101),(R u57 Z2924 57),(R (R Z4017 u27 27) u91 91)⟩⟩,⟨⟨Z293,(R u71 Z1169 71),Z2349,Z3390⟩,⟨Z605,(R Z1498 u125 125),(R u121 Z2532 121),Z3661⟩,⟨Z780,(R Z1761 u97 97),Z2773,Z3874⟩,⟨Z950,Z2064,(R u57 Z3110 57),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4152,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1023,(R Z2164 u122 122),Z3218⟩,⟨(R u71 Z365 71),(R u120 Z1224 120),Z2377,Z3488⟩,⟨Z682,Z1553,Z2619,Z3722⟩,⟨(R u65 Z843 65),Z1846,Z2824,Z3960⟩⟩,⟨⟨(R u65 Z71 65),(R Z1075 u69 69),(R Z2271 u107 107),Z3317⟩,⟨Z467,(R (R (R Z1309 u10 10) u28 28) u30 30),(R (R Z2434 u103 103) u107 107),Z3563⟩,⟨(R u7 Z716 7),(R Z1604 u91 91),(R u124 Z2681 124),Z3775⟩,⟨Z879,(R u37 Z1910 37),(R u120 Z2892 120),Z3992⟩⟩,⟨⟨Z247,(R u7 Z1135 7),Z2333,Z3351⟩,⟨(R (R (R Z545 u67 67) u91 91) u107 107),(R u124 (R u92 Z1440 92) 124),(R Z2487 u128 128),Z3618⟩,⟨Z765,Z1726,(R u101 Z2732 101),Z3824⟩,⟨Z910,Z2022,(R u57 Z2928 57),Z4028⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u71 Z1175 71),Z2358,Z3433⟩,⟨(R Z625 u5 5),Z1530,Z2560,Z3668⟩,⟨Z791,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u120 Z2781 120),Z3878⟩,⟨Z973,(R u57 (R u43 Z2076 43) 57),(R u57 Z3118 57),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4167,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1041,(R Z2169 u122 122),Z3233⟩,⟨(R u71 Z369 71),Z1235,(R u43 Z2388 43),Z3509⟩,⟨Z693,Z1562,(R Z2645 u123 123),Z3749⟩,⟨(R u65 Z853 65),Z1868,(R u120 Z2834 120),Z3964⟩⟩,⟨⟨Z156,(R Z1097 u30 30),(R u37 Z2285 37),Z3322⟩,⟨Z479,(R (R (R Z1313 u10 10) u30 30) u58 58),(R Z2457 u44 44),Z3569⟩,⟨(R u7 Z725 7),Z1616,(R u124 Z2687 124),Z3782⟩,⟨Z884,(R u37 Z1915 37),(R (R u120 Z2907 120) u128 128),Z3999⟩⟩,⟨⟨Z267,(R u7 Z1146 7),Z2340,Z3373⟩,⟨(R (R Z571 u28 28) u44 44),(R Z1469 u30 30),(R u57 Z2497 57),Z3641⟩,⟨Z771,Z1732,(R u101 Z2745 101),Z3835⟩,⟨Z915,(R (R Z2035 u39 39) u56 56),(R u121 Z2944 121),(R (R Z4035 u27 27) u91 91)⟩⟩,⟨⟨Z334,Z1184,Z2365,Z3439⟩,⟨Z631,Z1534,(R Z2566 u58 58),Z3691⟩,⟨Z798,Z1818,(R u120 Z2790 120),Z3882⟩,⟨(R Z992 u28 28),(R u121 Z2109 121),(R Z3179 u58 58),Z4105⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1053,(R (R u43 Z2195 43) u44 44),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨(R u1 Z398 1),(R u57 Z1253 57),(R u43 Z2395 43),Z3515⟩,⟨Z702,Z1581,Z2651,Z3757⟩,⟨Z865,(R u101 Z1892 101),(R u120 Z2841 120),Z3973⟩⟩,⟨⟨Z160,Z1121,(R u101 Z2311 101),Z3328⟩,⟨Z485,(R u92 Z1326 92),Z2463,Z3608⟩,⟨(R u71 Z740 71),(R (R Z1629 u28 28) u30 30),(R u120 Z2692 120),Z3787⟩,⟨Z895,(R u101 Z1935 101),(R u57 Z2920 57),Z4008⟩⟩,⟨⟨Z287,(R u71 Z1161 71),Z2345,Z3384⟩,⟨(R u92 Z589 92),Z1487,(R u121 Z2519 121),Z3654⟩,⟨Z775,Z1755,Z2760,Z3861⟩,⟨Z924,Z2055,(R u57 (R u43 Z3013 43) 57),(R (R Z4044 u27 27) u91 91)⟩⟩,⟨⟨(R u7 Z341 7),Z1196,Z2369,Z3449⟩,⟨(R Z647 u69 69),Z1540,(R Z2589 u122 122),Z3710⟩,⟨Z804,Z1831,(R u120 Z2794 120),Z3940⟩,⟨(R u92 Z998 92),(R (R (R Z2140 u10 10) u44 44) u58 58),(R (R Z3184 u30 30) u58 58),Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4139,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u92 Z1010 92),Z2154,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u71 Z361 71),(R u120 Z1217 120),Z2374,Z3469⟩,⟨(R (R Z678 u10 10) u30 30),Z1545,Z2615,Z3718⟩,⟨(R u1 Z823 1),(R Z1842 u44 44),Z2806,Z3955⟩⟩,⟨⟨(R u65 Z68 65),Z1067,(R u124 Z2266 124),Z3268⟩,⟨(R u65 Z424 65),(R u121 Z1279 121),Z2424,Z3530⟩,⟨(R u7 Z710 7),Z1594,Z2677,Z3762⟩,⟨Z876,(R u37 Z1907 37),(R u120 Z2888 120),(R (R Z3982 u27 27) u91 91)⟩⟩,⟨⟨(R Z188 u67 67),Z1128,Z2329,Z3337⟩,⟨Z494,(R u124 (R u92 Z1436 92) 124),(R Z2484 u128 128),Z3614⟩,⟨Z758,(R Z1656 u128 128),(R u37 Z2712 37),Z3820⟩,⟨Z907,(R u101 Z1941 101),(R u57 Z2925 57),Z4022⟩⟩,⟨⟨(R Z296 u69 69),(R u71 Z1171 71),Z2351,Z3397⟩,⟨Z609,(R Z1499 u125 125),(R Z2537 u97 97),Z3663⟩,⟨Z782,(R Z1763 u97 97),(R Z2776 u56 56),Z3875⟩,⟨(R (R Z964 u67 67) u91 91),(R u57 (R u43 Z2067 43) 57),(R u57 Z3111 57),Z4053⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4153,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z1025,(R Z2166 u122 122),Z3219⟩,⟨(R u71 Z366 71),(R u120 Z1226 120),Z2382,Z3501⟩,⟨Z683,Z1555,(R Z2641 u123 123),Z3724⟩,⟨(R u65 Z845 65),Z1849,(R (R Z2829 u39 39) u56 56),Z3961⟩⟩,⟨⟨Z87,Z1076,Z2276,Z3318⟩,⟨Z472,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2435,Z3564⟩,⟨(R u7 Z719 7),(R Z1605 u91 91),(R u124 Z2682 124),Z3776⟩,⟨Z880,(R u37 Z1911 37),(R u120 Z2895 120),Z3993⟩⟩,⟨⟨Z258,(R u7 Z1137 7),Z2335,Z3352⟩,⟨Z546,(R u92 (R Z1441 u91 91) 92),Z2488,Z3619⟩,⟨Z768,Z1727,(R u101 Z2736 101),Z3825⟩,⟨Z911,Z2024,(R (R u57 Z2929 57) u58 58),Z4029⟩⟩,⟨⟨(R u71 Z320 71),Z1177,Z2359,Z3434⟩,⟨Z626,Z1531,(R Z2562 u58 58),Z3670⟩,⟨Z794,(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107),(R u120 Z2783 120),Z3879⟩,⟨Z977,(R u57 (R u43 Z2080 43) 57),(R u57 Z3124 57),Z4067⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z1046 u5 5),(R (R u43 Z2191 43) u44 44),Z3234⟩,⟨(R u71 Z370 71),(R u57 Z1242 57),(R u43 Z2389 43),Z3510⟩,⟨Z696,Z1563,(R Z2646 u123 123),Z3752⟩,⟨(R u65 Z856 65),Z1869,(R u120 Z2836 120),Z3965⟩⟩,⟨⟨Z157,(R Z1098 u30 30),(R u37 Z2291 37),Z3324⟩,⟨Z482,(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R Z2458 u44 44),Z3570⟩,⟨(R u71 Z733 71),Z1626,(R u124 Z2688 124),Z3783⟩,⟨Z887,(R u101 Z1932 101),(R (R u120 Z2909 120) u128 128),(R (R Z4000 u27 27) u91 91)⟩⟩,⟨⟨(R Z269 u5 5),(R u7 Z1148 7),Z2341,Z3375⟩,⟨(R (R (R Z572 u10 10) u28 28) u44 44),(R Z1470 u30 30),(R u57 Z2499 57),Z3645⟩,⟨Z772,(R Z1735 u33 33),(R Z2748 u125 125),Z3840⟩,⟨Z916,(R u120 Z2051 120),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R (R Z4038 u27 27) u91 91)⟩⟩,⟨⟨(R u7 Z335 7),Z1187,Z2366,Z3443⟩,⟨Z635,Z1535,(R Z2567 u58 58),Z3696⟩,⟨Z799,Z1819,(R u120 Z2791 120),Z3883⟩,⟨(R Z994 u28 28),(R (R Z2112 u97 97) u107 107),(R (R Z3180 u30 30) u58 58),Z4107⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1054,Z2260,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨(R u1 Z402 1),(R u57 Z1254 57),(R u43 Z2401 43),Z3519⟩,⟨Z703,Z1582,Z2657,Z3758⟩,⟨Z866,(R u101 Z1901 101),Z2843,Z3974⟩⟩,⟨⟨Z161,Z1123,(R u101 Z2313 101),Z3331⟩,⟨Z486,(R u92 Z1328 92),Z2466,Z3609⟩,⟨(R u71 Z742 71),(R (R Z1632 u28 28) u30 30),(R u124 Z2693 124),Z3789⟩,⟨Z897,(R u101 Z1936 101),(R u57 Z2921 57),Z4010⟩⟩,⟨⟨Z288,(R u71 Z1163 71),Z2346,Z3385⟩,⟨Z594,(R Z1495 u125 125),(R u121 Z2523 121),Z3656⟩,⟨Z776,Z1756,Z2762,Z3866⟩,⟨(R (R Z942 u3 3) u27 27),(R u120 Z2056 120),(R u124 (R u92 Z3098 92) 124),(R (R Z4045 u27 27) u91 91)⟩⟩,⟨⟨(R u7 Z342 7),Z1199,Z2370,Z3452⟩,⟨(R Z651 u69 69),Z1541,(R Z2591 u122 122),Z3712⟩,⟨Z805,Z1834,(R u120 Z2795 120),(R (R Z3943 u27 27) u91 91)⟩,⟨(R u92 Z1001 92),(R (R (R Z2141 u10 10) u44 44) u58 58),Z3204,Z4113⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4147,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u92 Z1013 92),Z2156,(R (R Z3210 u122 122) u128 128)⟩,⟨(R u71 Z362 71),(R u120 Z1221 120),Z2375,Z3477⟩,⟨Z679,Z1546,Z2616,Z3719⟩,⟨Z833,(R Z1843 u44 44),Z2817,Z3958⟩⟩,⟨⟨(R u65 Z69 65),(R Z1072 u69 69),(R u124 Z2268 124),Z3274⟩,⟨(R u65 Z431 65),(R u121 Z1280 121),(R (R Z2430 u103 103) u107 107),Z3531⟩,⟨(R u7 Z713 7),Z1595,(R u124 (R u120 Z2678 120) 124),Z3763⟩,⟨Z877,(R u37 Z1908 37),(R u120 Z2889 120),Z3987⟩⟩,⟨⟨(R Z191 u67 67),Z1129,Z2330,Z3339⟩,⟨(R u43 Z497 43),(R u124 (R u92 Z1438 92) 124),(R Z2485 u128 128),Z3615⟩,⟨Z761,Z1712,(R u37 Z2716 37),Z3821⟩,⟨Z908,Z1957,(R u57 Z2926 57),Z4025⟩⟩,⟨⟨(R u7 Z304 7),(R u71 Z1172 71),Z2353,Z3408⟩,⟨Z611,Z1528,Z2541,Z3665⟩,⟨Z787,Z1765,(R Z2777 u56 56),Z3876⟩,⟨Z970,(R u57 Z2070 57),(R u57 Z3112 57),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4157,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1028,(R Z2167 u122 122),Z3221⟩,⟨(R u71 Z367 71),(R u120 Z1227 120),(R u43 Z2383 43),Z3505⟩,⟨Z685,Z1556,(R Z2642 u123 123),Z3733⟩,⟨(R u65 Z847 65),Z1855,(R (R Z2830 u39 39) u56 56),Z3962⟩⟩,⟨⟨Z141,Z1079,(R u37 Z2278 37),Z3319⟩,⟨Z473,(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),Z2437,Z3566⟩,⟨(R u7 Z722 7),Z1606,(R u124 (R u120 Z2684 120) 124),Z3778⟩,⟨Z881,(R u37 Z1912 37),(R u120 Z2897 120),Z3994⟩⟩,⟨⟨Z261,(R u7 Z1139 7),Z2336,Z3359⟩,⟨(R (R (R Z569 u10 10) u28 28) u44 44),Z1447,(R u57 Z2490 57),Z3620⟩,⟨Z769,Z1728,(R u101 Z2738 101),Z3830⟩,⟨Z912,Z2029,(R u121 Z2942 121),Z4033⟩⟩,⟨⟨(R u71 Z321 71),Z1182,Z2361,Z3436⟩,⟨Z628,Z1532,(R Z2563 u58 58),Z3689⟩,⟨Z795,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2784,Z3880⟩,⟨Z989,(R u121 Z2096 121),Z3158,Z4072⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1049 u5 5),(R (R u43 Z2193 43) u44 44),Z3237⟩,⟨Z386,(R u57 Z1244 57),Z2392,Z3512⟩,⟨Z699,(R Z1578 u27 27),Z2647,Z3753⟩,⟨Z859,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u120 Z2837 120),Z3968⟩⟩,⟨⟨Z158,(R Z1100 u30 30),Z2299,Z3325⟩,⟨Z483,(R u92 Z1315 92),(R Z2460 u44 44),Z3589⟩,⟨(R u71 Z736 71),(R (R Z1627 u28 28) u30 30),(R u124 (R u120 Z2690 120) 124),Z3784⟩,⟨Z892,(R u101 Z1933 101),(R (R u120 Z2910 120) u128 128),Z4001⟩⟩,⟨⟨(R Z270 u5 5),(R u7 Z1149 7),Z2342,Z3380⟩,⟨(R u92 Z586 92),(R Z1472 u30 30),(R u57 Z2503 57),Z3652⟩,⟨Z773,(R Z1737 u33 33),Z2753,Z3841⟩,⟨Z917,(R u120 Z2053 120),(R u57 Z3010 57),(R (R Z4041 u27 27) u91 91)⟩⟩,⟨⟨(R u7 Z339 7),Z1193,Z2367,Z3445⟩,⟨Z644,Z1536,Z2573,Z3707⟩,⟨Z800,Z1822,(R u120 Z2792 120),Z3885⟩,⟨(R Z995 u28 28),Z2117,(R (R Z3181 u30 30) u58 58),Z4108⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1058,(R u124 Z2261 124),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨(R Z410 u10 10),(R u121 Z1268 121),(R Z2406 u39 39),Z3521⟩,⟨Z704,Z1583,Z2663,Z3759⟩,⟨Z868,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2850,Z3979⟩⟩,⟨⟨(R Z162 u3 3),Z1124,(R u101 Z2317 101),Z3333⟩,⟨Z489,(R Z1339 u122 122),Z2472,Z3610⟩,⟨(R u71 Z745 71),(R u92 Z1633 92),Z2700,Z3791⟩,⟨Z902,(R u101 Z1937 101),(R u57 Z2922 57),Z4011⟩⟩,⟨⟨Z290,(R u71 Z1165 71),Z2347,Z3386⟩,⟨Z599,(R Z1496 u125 125),(R u121 Z2525 121),Z3658⟩,⟨Z777,Z1758,Z2770,Z3868⟩,⟨(R (R Z943 u3 3) u27 27),(R u120 Z2057 120),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),(R (R Z4048 u27 27) u91 91)⟩⟩,⟨⟨(R u7 Z343 7),(R Z1205 u56 56),Z2371,Z3454⟩,⟨Z652,Z1542,(R Z2592 u122 122),Z3713⟩,⟨Z809,Z1837,Z2797,Z3948⟩,⟨(R u92 Z1004 92),(R (R Z2142 u10 10) u58 58),(R (R (R Z3205 u122 122) u125 125) u128 128),Z4133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4148,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1019,Z2161,Z3211⟩,⟨(R u71 Z364 71),(R u120 Z1223 120),Z2376,Z3483⟩,⟨Z680,Z1547,Z2618,Z3721⟩,⟨(R u65 Z840 65),(R Z1844 u44 44),Z2821,Z3959⟩⟩,⟨⟨(R u65 Z70 65),(R Z1073 u69 69),(R u124 Z2269 124),Z3280⟩,⟨Z436,Z1288,(R (R Z2433 u103 103) u107 107),Z3550⟩,⟨(R u7 Z714 7),(R Z1600 u91 91),(R u120 Z2679 120),Z3764⟩,⟨Z878,(R u37 Z1909 37),(R u120 Z2891 120),Z3990⟩⟩,⟨⟨(R Z192 u67 67),(R u7 Z1132 7),Z2332,Z3341⟩,⟨(R u43 Z500 43),(R u124 (R u92 Z1439 92) 124),(R Z2486 u128 128),Z3616⟩,⟨Z764,Z1724,(R u101 Z2729 101),Z3823⟩,⟨Z909,Z2011,(R u57 Z2927 57),Z4027⟩⟩,⟨⟨(R u7 Z305 7),(R u71 Z1174 71),Z2356,Z3432⟩,⟨(R Z621 u5 5),Z1529,Z2544,Z3666⟩,⟨Z788,(R u43 Z1773 43),(R u120 Z2780 120),Z3877⟩,⟨Z971,(R u57 Z2074 57),(R u57 Z3116 57),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4161,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1032,(R Z2168 u122 122),Z3232⟩,⟨(R u71 Z368 71),(R u120 Z1228 120),Z2385,Z3508⟩,⟨Z691,Z1557,(R Z2644 u123 123),Z3746⟩,⟨(R u65 Z849 65),Z1865,(R u120 Z2833 120),(R (R Z3963 u27 27) u91 91)⟩⟩,⟨⟨Z155,Z1089,(R u37 Z2281 37),Z3321⟩,⟨Z476,(R (R (R Z1312 u10 10) u28 28) u58 58),(R Z2456 u44 44),Z3568⟩,⟨(R u7 Z723 7),Z1615,(R u120 Z2686 120),Z3780⟩,⟨Z882,(R u37 Z1913 37),(R (R u120 Z2906 120) u128 128),Z3998⟩⟩,⟨⟨Z264,(R u7 Z1143 7),Z2339,Z3372⟩,⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z1459,(R u57 Z2493 57),Z3635⟩,⟨Z770,Z1729,(R u101 Z2742 101),Z3833⟩,⟨Z914,(R (R Z2034 u39 39) u56 56),(R u121 Z2943 121),(R (R Z4034 u27 27) u91 91)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1183,Z2362,Z3437⟩,⟨Z629,Z1533,(R Z2565 u58 58),Z3690⟩,⟨Z796,(R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107),Z2788,Z3881⟩,⟨(R Z991 u28 28),(R u121 Z2100 121),Z3172,Z4073⟩⟩⟩,⟨⟨⟨(R Z61 u10 10),Z1051,(R (R u43 Z2194 43) u44 44),Z3257⟩,⟨Z387,(R u57 Z1245 57),(R u43 Z2394 43),Z3514⟩,⟨Z701,(R Z1579 u27 27),Z2650,Z3756⟩,⟨Z864,(R u101 Z1891 101),(R u120 Z2839 120),Z3971⟩⟩,⟨⟨Z159,(R Z1102 u30 30),(R u101 Z2304 101),Z3327⟩,⟨Z484,(R u92 Z1317 92),(R Z2461 u44 44),Z3593⟩,⟨(R u71 Z739 71),(R (R Z1628 u28 28) u30 30),(R u124 (R u120 Z2691 120) 124),Z3786⟩,⟨Z894,(R u101 Z1934 101),(R (R u120 Z2911 120) u128 128),Z4005⟩⟩,⟨⟨Z284,(R u71 Z1158 71),Z2343,Z3382⟩,⟨(R u92 Z588 92),Z1485,(R u121 Z2516 121),Z3653⟩,⟨Z774,Z1752,Z2758,Z3854⟩,⟨Z921,(R u120 Z2054 120),(R u57 (R u43 Z3011 43) 57),(R (R Z4043 u27 27) u91 91)⟩⟩,⟨⟨(R u7 Z340 7),Z1194,Z2368,Z3446⟩,⟨(R Z646 u69 69),Z1539,(R Z2588 u122 122),Z3708⟩,⟨Z802,Z1825,(R u120 Z2793 120),Z3886⟩,⟨(R Z996 u28 28),(R (R Z2138 u44 44) u58 58),(R (R Z3183 u30 30) u58 58),Z4109⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1060,(R u124 Z2263 124),(R (R Z3262 u123 123) u128 128)⟩,⟨(R u65 Z418 65),(R u121 Z1270 121),Z2411,Z3524⟩,⟨Z705,Z1588,(R u120 Z2674 120),Z3760⟩,⟨Z869,Z1905,(R Z2858 u103 103),Z3980⟩⟩,⟨⟨(R Z164 u3 3),Z1125,(R u101 Z2320 101),Z3334⟩,⟨Z490,(R u124 (R u92 Z1433 92) 124),Z2479,Z3612⟩,⟨(R u71 Z746 71),(R u92 Z1637 92),(R u37 Z2703 37),Z3792⟩,⟨Z904,(R u101 Z1938 101),(R u57 Z2923 57),Z4016⟩⟩,⟨⟨Z291,(R u71 Z1167 71),Z2348,Z3388⟩,⟨Z602,(R Z1497 u125 125),(R u121 Z2529 121),Z3660⟩,⟨Z778,(R Z1760 u97 97),Z2771,Z3873⟩,⟨Z947,(R Z2059 u103 103),(R u57 Z3106 57),(R (R Z4049 u27 27) u91 91)⟩⟩,⟨⟨(R u7 Z344 7),(R u120 Z1212 120),Z2372,Z3456⟩,⟨(R (R Z673 u10 10) u30 30),Z1543,(R Z2593 u122 122),Z3715⟩,⟨Z811,(R Z1839 u44 44),Z2799,Z3951⟩,⟨(R u92 Z1005 92),(R (R (R Z2143 u10 10) u44 44) u58 58),(R (R (R Z3206 u122 122) u125 125) u128 128),Z4134⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1723602 ok1723602)
