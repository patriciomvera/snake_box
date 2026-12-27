import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2486091 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 17046757502) (lf 286725) (lf 286725)) (lf 15369281699) (lf 1695949) (lf 1925227)) (node (node (lf 253969) (lf 117660629778496) (lf 253969) (lf 253969)) (lf 7449485359) (lf 414377900465750036) (lf 8855513644349823500462)) (node (node (lf 118208171548823) (lf 126459138850916) (lf 118208171548823) (lf 118208171548823)) (lf 1531963) (lf 68725987057693) (lf 69827176415294)) (node (lf 6375596055) (lf 4362584096) (lf 123709890961617) (lf 3277089))) (node (node (node (lf 4630585349) (lf 131951596797976) (lf 4630585349) (lf 4630585349)) (lf 127005875298467) (lf 14832771277) (lf 68726792478765)) (node (node (lf 5436088337) (lf 16107724912) (lf 5436088337) (lf 5436088337)) (lf 35737416622125) (lf 999917878962077846) (lf 141303419347153)) (node (lf 14563877001) (lf 106115557073053) (lf 139103322218701) (lf 141304358969569)) (node (lf 35736342749209) (lf 46734143692805) (lf 59930430971973) (lf 3195211))) (node (node (node (lf 319495) (lf 139649520484396) (lf 319495) (lf 319495)) (lf 10994736874783114616866) (lf 1712209) (lf 139104127639725)) (node (node (lf 1220629) (lf 15033172047) (lf 1220629) (lf 1220629)) (lf 16174686381) (lf 136903762026697) (lf 2072805)) (node (lf 120409073901723) (lf 69823350956063) (lf 105784551419033653416149022) (lf 3162371)) (node (lf 123705863954589) (lf 1630279) (lf 468430992672604198) (lf 3342687))) (node (node (node (lf 13490135177) (lf 139650191573046) (lf 13490135177) (lf 13490135177)) (lf 486413501586505740) (lf 132506252353681) (lf 62129856897071)) (node (node (lf 117108525703317) (lf 131955623329876) (lf 117108525703317) (lf 117108525703317)) (lf 34638307581975) (lf 6107586587) (lf 114248139091603012690067514)) (node (lf 121506840682637) (lf 140200686117039) (lf 53332690051105) (lf 3326221)) (node (lf 2617548835) (lf 468418346611163204) (lf 136904835916005) (lf 12885426183)))) (node (node (node (node (lf 9518817198302440767492) (lf 102264782405656) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15369281669) (lf 1794255) (lf 7181459499)) (node (node (lf 1302673) (lf 131954281152576) (lf 1302673) (lf 1302673)) (lf 7449468967) (lf 52232641470487) (lf 1974385)) (node (node (lf 6715326495144419672198) (lf 139653278580836) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 105015911211163) (lf 68725718491165) (lf 141304358756543)) (node (lf 12819112095) (lf 12953575585) (lf 9445746397716005191840) (lf 3195179))) (node (node (node (lf 10000343173) (lf 100066027552796) (lf 10000343173) (lf 10000343173)) (lf 1368201) (lf 13758931085) (lf 68727060930637)) (node (node (lf 10805715081) (lf 16913031292) (lf 10805715081) (lf 10805715081)) (lf 62126769446957) (lf 122060220711062) (lf 9445818464107209818288)) (node (lf 32437539397651) (lf 864795044787617948) (lf 121510330736797) (lf 141304358772929)) (node (lf 35736342732825) (lf 97926090784102505085681668) (lf 468429893160960036) (lf 3342667))) (node (node (node (lf 1368199) (lf 13087719478) (lf 1368199) (lf 1368199)) (lf 102815948431523) (lf 53331750363153) (lf 139104396091597)) (node (node (lf 1946329107) (lf 15436734566) (lf 1946329107) (lf 1946329107)) (lf 12953460881) (lf 136903761928345) (lf 17249018073)) (node (lf 981886983952621714) (lf 69823216705583) (lf 140202833862875) (lf 3252619)) (node (lf 123705863938201) (lf 98531217821735768159698950) (lf 130857454854342) (lf 3309935))) (node (node (node (lf 24740957921293) (lf 13893058618) (lf 24740957921293) (lf 24740957921293)) (lf 130303739125925) (lf 5839167571) (lf 110620845065368920025317422)) (node (node (lf 954848893111279748) (lf 123159664394326) (lf 954848893111279748) (lf 954848893111279748)) (lf 34088551759894) (lf 14967070875) (lf 8389607532)) (node (lf 8117414157133615939732) (lf 140200551866551) (lf 436900847076114464) (lf 3260687)) (node (lf 3615787041520735256611) (lf 119311039013063) (lf 132506789404873) (lf 14362001415)))) (node (node (node (node (lf 1597573) (lf 109961363914776) (lf 1597573) (lf 1597573)) (lf 56628540137507) (lf 1925339) (lf 16040943787)) (node (node (lf 1187857) (lf 14227767363) (lf 1187857) (lf 1187857)) (lf 11745452199) (lf 47834259308566) (lf 62129856716849)) (node (node (lf 18143619768341) (lf 138554572243056) (lf 18143619768341) (lf 18143619768341)) (lf 103366643761306) (lf 139103322218715) (lf 140754602934462)) (node (lf 14966579355) (lf 581699) (lf 6913040483) (lf 3277119))) (node (node (node (lf 11074117765) (lf 16644276252) (lf 11074117765) (lf 11074117765)) (lf 1908873) (lf 663631) (lf 68726792429613)) (node (node (lf 7674638256168252833928) (lf 117661166649416) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702701) (lf 123709622509769) (lf 1007699)) (node (lf 10404369013426501148690) (lf 35738356244535) (lf 9298154428528259072156) (lf 141304224686273)) (node (lf 35736342700049) (lf 117111478853765) (lf 1062977070777794724) (lf 3227987))) (node (node (node (lf 40133852274697) (lf 116560447045686) (lf 40133852274697) (lf 40133852274697)) (lf 129205167055019) (lf 123709085556937) (lf 139104127393965)) (node (node (lf 1677893637) (lf 16912449615) (lf 1677893637) (lf 1677893637)) (lf 450611) (lf 9150593986187843141784) (lf 8389615723)) (node (lf 414348759850500108) (lf 96114251527134608856825886) (lf 140202833862815) (lf 3326211)) (node (lf 123705863905425) (lf 8486466157489704943750) (lf 1071984270166769830) (lf 3219847))) (node (node (node (lf 9887797121270329483268) (lf 16644522042) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8707655931444491223180) (lf 5839151123) (lf 140203907735787)) (node (node (lf 30238650343447) (lf 16644751446) (lf 30238650343447) (lf 30238650343447)) (lf 1581239) (lf 68725987057755) (lf 16980484317)) (node (lf 1302559) (lf 140200551833759) (lf 53332488618016) (lf 3227927)) (node (lf 1351717) (lf 8560262142083443769540) (lf 15638257865) (lf 15301640199)))) (node (node (node (node (lf 1597587) (lf 117657945423896) (lf 1597587) (lf 1597587)) (lf 15503515811) (lf 6241755205) (lf 68727060930667)) (node (node (lf 2214731785) (lf 15033172035) (lf 2214731785) (lf 2214731785)) (lf 16040452263) (lf 122610110881943) (lf 508967238281003056)) (node (node (lf 13745371906056) (lf 139654889193596) (lf 13745371906056) (lf 13745371906056)) (lf 139101174472891) (lf 139103053766813) (lf 141304359002353)) (node (lf 8191210140627843104918) (lf 1630403) (lf 6913024035) (lf 3227975))) (node (node (node (lf 13221798021) (lf 116559775957036) (lf 13221798021) (lf 13221798021)) (lf 32438613270563) (lf 1712335) (lf 132507057873125)) (node (node (lf 10134659219) (lf 139651399532616) (lf 10134659219) (lf 10134659219)) (lf 16174686383) (lf 119311441666201) (lf 67076786634802)) (node (lf 102814874558611) (lf 35738356211759) (lf 69825498701911) (lf 141303956119745)) (node (lf 87046200935750735069642768) (lf 8412670172896167502018) (lf 61029808365607) (lf 3277149))) (node (node (node (lf 13490004101) (lf 126456051843126) (lf 13490004101) (lf 13490004101)) (lf 1417261) (lf 132505178579089) (lf 1957999)) (node (node (lf 5704425477) (lf 117661971955796) (lf 5704425477) (lf 5704425477)) (lf 3959873587) (lf 6241869907) (lf 8523833435)) (node (lf 103914654638235) (lf 106115691405471) (lf 140202699579551) (lf 3227913)) (node (lf 8264866511433774596240) (lf 44535120453641) (lf 57731273498697) (lf 12214255623))) (node (node (node (lf 95118293049477) (lf 109964048269376) (lf 95118293049477) (lf 95118293049477)) (lf 1433647) (lf 51132995510293) (lf 140203907735727)) (node (node (lf 47832447049751) (lf 131956428636256) (lf 47832447049751) (lf 47832447049751)) (lf 1581209) (lf 53332555767885) (lf 2089087)) (node (lf 6375612447) (lf 1581121) (lf 123710025179345) (lf 3244315)) (node (lf 6778363941) (lf 8560262142083443769480) (lf 136905372803273) (lf 2031751))))) (node (node (node (node (node (lf 286727) (lf 85772107743256) (lf 286727) (lf 286727)) (lf 125905692565667) (lf 1679555) (lf 7449976939)) (node (node (lf 385041) (lf 123158187999296) (lf 385041) (lf 385041)) (lf 3154468903) (lf 50583239688212) (lf 9372026984762365821102)) (node (node (lf 118208171532435) (lf 131956697071716) (lf 118208171532435) (lf 118208171532435)) (lf 549473243359494186) (lf 68725718556749) (lf 69826371108926)) (node (lf 6375858207) (lf 35738289045536) (lf 141302345474265) (lf 3178789))) (node (node (node (lf 2483134469) (lf 16644243480) (lf 2483134469) (lf 2483134469)) (lf 8486322024707295297670) (lf 15906513101) (lf 68727060930661)) (node (node (lf 5436219409) (lf 2031683) (lf 5436219409) (lf 5436219409)) (lf 62125695688749) (lf 122060287959190) (lf 9445818464107210014928)) (node (lf 7969714099905612644488) (lf 139101174472877) (lf 123709890863261) (lf 141304358969537)) (node (lf 53328528793625) (lf 55530236715013) (lf 59930162274341) (lf 3244363))) (node (node (node (lf 581639) (lf 102266795671606) (lf 581639) (lf 581639)) (lf 10994736881380318601250) (lf 62128917192781) (lf 139104396091621)) (node (node (lf 15944596496403) (lf 15034081376) (lf 15944596496403) (lf 15944596496403)) (lf 106114751766673) (lf 136903762026649) (lf 2072789)) (node (lf 120409073868947) (lf 34638576148527) (lf 105785658228184424664121374) (lf 3187075)) (node (lf 123705863954585) (lf 56630687899719) (lf 495453140528185382) (lf 3309933))) (node (node (node (lf 7379382255801213173892) (lf 105565599039546) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 486415151055273996) (lf 8265082710607389065360) (lf 69826572574767)) (node (node (lf 117108525670533) (lf 16644735060) (lf 117108525670533) (lf 117108525670533)) (lf 34088551858214) (lf 8255135771) (lf 2072701)) (node (lf 121506572181645) (lf 140200686117023) (lf 53332689952801) (lf 3162383)) (node (lf 2886000675) (lf 360328107062231048) (lf 128108608659657) (lf 12886007872)))) (node (node (node (node (lf 1106053) (lf 105563317338136) (lf 1106053) (lf 1106053)) (lf 125905692565637) (lf 1925327) (lf 4501501009324950700074)) (node (node (lf 1433745) (lf 16644571200) (lf 1433745) (lf 1433745)) (lf 7449600047) (lf 52232641372183) (lf 62129856946225)) (node (node (lf 7895918115861830975622) (lf 16644882534) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 104466222637226) (lf 105180088500219139439820828) (lf 140203773386943)) (node (lf 14966595743) (lf 17248559295) (lf 9445746397716005126304) (lf 3309867))) (node (node (node (lf 11074084997) (lf 105563585773596) (lf 11074084997) (lf 11074084997)) (lf 1908903) (lf 15906611405) (lf 68727060930605)) (node (node (lf 11879587985) (lf 17046683715) (lf 11879587985) (lf 11879587985)) (lf 62125695672337) (lf 123709622509781) (lf 9445818464106941382832)) (node (lf 50031738724379) (lf 1135011022429847708) (lf 139103053652125) (lf 141304224751841)) (node (lf 53328528777241) (lf 97926681079912863791333380) (lf 486444291670442020) (lf 3178833))) (node (node (node (lf 1630343) (lf 109963377180726) (lf 1630343) (lf 1630343)) (lf 129204227498147) (lf 62128917192721) (lf 139104396091565)) (node (node (lf 5704425491) (lf 16107823216) (lf 5704425491) (lf 5704425491)) (lf 16174817457) (lf 9150593986187843240136) (lf 2040025)) (node (lf 1286173) (lf 69823216705567) (lf 123710025195679) (lf 3260675)) (node (lf 106113677893777) (lf 127008023060679) (lf 130857454854310) (lf 3342703))) (node (node (node (lf 24740957888517) (lf 116560715481146) (lf 24740957888517) (lf 24740957888517)) (lf 130303739125901) (lf 6107603027) (lf 110621361578709332567638062)) (node (node (lf 1237015) (lf 125358687682646) (lf 1237015) (lf 1237015)) (lf 12819292327) (lf 122060556427418) (lf 8389607516)) (node (lf 8117414157133615939724) (lf 140200551866543) (lf 53332622934048) (lf 3293455)) (node (lf 11476967587) (lf 128107132035271) (lf 16175145191) (lf 14362402902)))) (node (node (node (node (lf 1204359) (lf 10201194520) (lf 1204359) (lf 1204359)) (lf 56628540203047) (lf 1053962173398220994) (lf 130857723322538)) (node (node (lf 1140957193) (lf 14228676692) (lf 1140957193) (lf 1140957193)) (lf 12819226795) (lf 51682885550102) (lf 62129722499121)) (node (node (lf 18143619768329) (lf 139654083887216) (lf 18143619768329) (lf 18143619768329)) (lf 104466155389082) (lf 123709890977949) (lf 1153061708313116862)) (node (lf 12819095703) (lf 680003) (lf 7181475939) (lf 3350935))) (node (node (node (lf 13221601413) (lf 139648446742556) (lf 13221601413) (lf 13221601413)) (lf 1044931881714614408) (lf 647239) (lf 59930162339885)) (node (node (lf 1204243) (lf 131954818023496) (lf 1204243) (lf 1204243)) (lf 106114751783085) (lf 136904298930391) (lf 1007667)) (node (lf 87421711769747) (lf 35738356244527) (lf 1826911) (lf 141304224555201)) (node (lf 53328528744465) (lf 125907571875973) (lf 1892455) (lf 3277139))) (node (node (node (lf 9740205138888510980100) (lf 117659958689846) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 837765199746654370) (lf 132505178579145) (lf 9298240007368016167116)) (node (node (lf 46730922074117) (lf 16913129596) (lf 46730922074117) (lf 46730922074117)) (lf 483379) (lf 9150593986187708924056) (lf 8389615707)) (node (lf 414347110381682700) (lf 96114251522628260181950494) (lf 140202699612375) (lf 3350935)) (node (lf 123708011454617) (lf 1646665) (lf 130857387475110) (lf 3277179))) (node (node (node (lf 95117487743109) (lf 138550948364346) (lf 95117487743109) (lf 95117487743109)) (lf 8707709976289488486540) (lf 102157552558725185994768402) (lf 132507192090799)) (node (node (lf 47830836387863) (lf 138552827412566) (lf 47830836387863) (lf 47830836387863)) (lf 16711688375) (lf 68725718605909) (lf 16980484285)) (node (lf 2214846491) (lf 7084410014100092207262) (lf 123710025212121) (lf 3277079)) (node (lf 3020202019) (lf 7969930299079227113608) (lf 132506789388489) (lf 16107044871)))) (node (node (node (node (lf 1597603) (lf 123155503644696) (lf 1597603) (lf 1597603)) (lf 12282355879) (lf 7315628109) (lf 62129722712109)) (node (node (lf 3288473609) (lf 15033983072) (lf 3288473609) (lf 3288473609)) (lf 16040583343) (lf 119311441649815) (lf 508967238280806448)) (node (lf 17593863946248) (lf 103916399599773) (lf 123709890928845) (lf 141304359002337)) (node (lf 1318945) (lf 1613893) (lf 7181459491) (lf 3260743))) (node (node (node (lf 7231862348606289805445) (lf 131952938975276) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 58826892337187) (lf 1695943) (lf 139104396091627)) (node (node (lf 10403094675) (lf 14227767375) (lf 10403094675) (lf 10403094675)) (lf 132504104607919) (lf 136903762043033) (lf 2072825)) (node (lf 120407060603027) (lf 35738356211743) (lf 53332690001951) (lf 141303419248833)) (node (lf 87046201075363972919820304) (lf 7822338331541218279556) (lf 61029808136231) (lf 3211615))) (node (node (node (lf 10268844169) (lf 131953610063926) (lf 10268844169) (lf 10268844169)) (lf 216197523944275980) (lf 132506252353737) (lf 62129856929895)) (node (node (lf 86321931657363) (lf 123159530176596) (lf 86321931657363) (lf 86321931657363)) (lf 3691405331) (lf 6241869851) (lf 8523833403)) (node (lf 121506840682651) (lf 140200686117051) (lf 8265145767599913156766) (lf 3326217)) (node (lf 8265006124671624773776) (lf 57729259986953) (lf 62129454243913) (lf 12214919222))) (node (node (node (lf 112711552966797) (lf 12885549120) (lf 112711552966797) (lf 112711552966797)) (lf 3288719403) (lf 50583239802948) (lf 140203773485287)) (node (node (lf 84023517438318590189256710) (lf 16644833376) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 2040001) (lf 68725987057749) (lf 69826438225983)) (node (lf 2080595991) (lf 35738356162593) (lf 141302345490649) (lf 3277083)) (node (lf 6778298373) (lf 8560262142083443753096) (lf 16712081641) (lf 16912449543))))) (node (node (node (node (node (lf 286739) (lf 94568200896536) (lf 286739) (lf 286739)) (lf 11611185285) (lf 1794253) (lf 7315742763)) (node (node (lf 385055) (lf 125357211287616) (lf 385055) (lf 385055)) (lf 4228243499) (lf 990910679573102740) (lf 9372026984762097385646)) (node (node (lf 118209782145171) (lf 16644866148) (lf 118209782145171) (lf 118209782145171)) (lf 549473243359494170) (lf 51132995575837) (lf 572024230268092478)) (node (lf 10805829787) (lf 4362469408) (lf 9445746397716005191888) (lf 3211559))) (node (node (node (lf 4630618117) (lf 138548666662936) (lf 4630618117) (lf 4630618117)) (lf 1368229) (lf 14832738501) (lf 62129722662989)) (node (node (lf 10805715085) (lf 2031811) (lf 10805715085) (lf 10805715085)) (lf 62126769446959) (lf 118761685827734) (lf 9445818464107210014896)) (node (lf 1269787) (lf 139101174472861) (lf 139103322218653) (lf 141304358904033)) (node (lf 53330676293663) (lf 55531042086981) (lf 486445941139456068) (lf 3260747))) (node (node (node (lf 1122439) (lf 105565330604086) (lf 1122439) (lf 1122439)) (lf 102816082665643) (lf 53331750395921) (lf 132507057823949)) (node (node (lf 1677893651) (lf 15301640271) (lf 1677893651) (lf 1677893651)) (lf 132504104607917) (lf 136904298930377) (lf 1876181)) (node (lf 981871590655615122) (lf 34638576148511) (lf 105785658223678075989245982) (lf 3195139)) (node (lf 123708011454623) (lf 98530627489893313900199942) (lf 495452590436827174) (lf 3211631))) (node (node (node (lf 1155085) (lf 12482797626) (lf 1155085) (lf 1155085)) (lf 97318390292645) (lf 8855378520966094717072) (lf 69826438324327)) (node (node (lf 954848893111279762) (lf 138552693194836) (lf 954848893111279762) (lf 954848893111279762)) (lf 34088551858198) (lf 14967087323) (lf 68727732019293)) (node (lf 6936696433977169445004) (lf 105015911309487) (lf 53332555735073) (lf 3211535)) (node (lf 6644097059) (lf 468414498119122952) (lf 15638257893) (lf 14227767303)))) (node (node (node (node (lf 1204357) (lf 10201096216) (lf 1204357) (lf 1204357)) (lf 1368103) (lf 1794243) (lf 16040960235)) (node (node (lf 1433759) (lf 138551351017536) (lf 1433759) (lf 1433759)) (lf 12819243183) (lf 51682885648454) (lf 62129856913489)) (node (node (lf 7896026205551489900678) (lf 138553901154406) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 104466222637210) (lf 105181121531399715726917660) (lf 140754603065566)) (node (lf 10671579287) (lf 9445602264933595480224) (lf 9445746397715736690848) (lf 3326251))) (node (node (node (lf 13221568645) (lf 116558702215196) (lf 13221568645) (lf 13221568645)) (lf 1908901) (lf 15906480269) (lf 62129722466349)) (node (node (lf 14027071633) (lf 17047249022) (lf 14027071633) (lf 14027071633)) (lf 62126769446929) (lf 119311441764553) (lf 9445818463007429755056)) (node (lf 10404368998033204142098) (lf 1135012671898615964) (lf 9298167940976811344076) (lf 141304224751809)) (node (lf 35736342732817) (lf 125907840344261) (lf 486445941139210276) (lf 3211601))) (node (node (node (lf 1122313) (lf 12214460470) (lf 1122313) (lf 1122313)) (lf 129205167038635) (lf 101553310987325458780586000) (lf 132507057627309)) (node (node (lf 1946361877) (lf 2031695) (lf 1946361877) (lf 1946361877)) (lf 16174686353) (lf 9150593986187843240088) (lf 17249018089)) (node (lf 144131132739452940) (lf 69823216672815) (lf 140202833862871) (lf 3285391)) (node (lf 123705863938193) (lf 7896134315035445444742) (lf 1071984270166769830) (lf 3252619))) (node (node (node (lf 42334217805837) (lf 117660227125306) (lf 42334217805837) (lf 42334217805837)) (lf 6936768500368374268044) (lf 5704933395) (lf 110621361574202983892762670)) (node (node (lf 30238247673875) (lf 126458199326806) (lf 30238247673875) (lf 30238247673875)) (lf 12819292311) (lf 1810525) (lf 68727664902236)) (node (lf 8117414155484147122316) (lf 140200551866527) (lf 436900847076114464) (lf 3326223)) (node (lf 11476983971) (lf 114912455614601) (lf 136904835915977) (lf 15033171975)))) (node (node (node (node (lf 1335431) (lf 13892780056) (lf 1335431) (lf 1335431)) (lf 10847144907794593103878) (lf 1679437) (lf 1941613)) (node (node (lf 2214731789) (lf 14362001475) (lf 2214731789) (lf 2214731789)) (lf 16040452267) (lf 423386199232135190) (lf 62129454063665)) (node (node (lf 144128933447761928) (lf 16913465468) (lf 144128933447761928) (lf 144128933447761928)) (lf 106115557187757) (lf 139103053766869) (lf 140203706269886)) (node (lf 14966579351) (lf 811075) (lf 6778806307) (lf 3178821))) (node (node (node (lf 11074183301) (lf 100067101294636) (lf 11074183301) (lf 11074183301)) (lf 1400875) (lf 778319) (lf 68726792233005)) (node (node (lf 1812127763) (lf 16644636744) (lf 1812127763) (lf 1812127763)) (lf 132503030849709) (lf 123709622509721) (lf 811091)) (node (lf 102815008792731) (lf 35738356244511) (lf 53332690034775) (lf 141303956250849)) (node (lf 53330676293657) (lf 117111747289221) (lf 61029942616103) (lf 3342675))) (node (node (node (lf 9731907717) (lf 123157516910646) (lf 9731907717) (lf 9731907717)) (lf 1053937981860438178) (lf 132506252353741) (lf 8855504637150434525356)) (node (node (lf 5704458261) (lf 17046683727) (lf 5704458261) (lf 5704458261)) (lf 417827) (lf 1794139) (lf 8389615675)) (node (lf 414348759850450956) (lf 106115691405495) (lf 122610245099679) (lf 3178761)) (node (lf 123708011454609) (lf 44535120453701) (lf 1908841) (lf 10200743943))) (node (node (node (lf 95118293082253) (lf 139650460008506) (lf 95118293082253) (lf 95118293082253)) (lf 8707709974640019669132) (lf 1744981) (lf 140203907735783)) (node (node (lf 47832447000599) (lf 139652339056726) (lf 47832447000599) (lf 47832447000599)) (lf 1499289) (lf 51133398294557) (lf 139104127525053)) (node (lf 2214846487) (lf 9371810785588483047582) (lf 123710025212113) (lf 3162395)) (node (lf 6778298403) (lf 8560226109437932765320) (lf 16175145189) (lf 16107233392)))) (node (node (node (node (lf 873787397950718084) (lf 125354526933016) (lf 873787397950718084) (lf 873787397950718084)) (lf 15503581351) (lf 7315496973) (lf 68726792478821)) (node (node (lf 5435957257) (lf 15301640259) (lf 5435957257) (lf 5435957257)) (lf 8781505959783715651750) (lf 122609976533143) (lf 508966138500743216)) (node (lf 17593863929864) (lf 139100906021037) (lf 139103322218709) (lf 141304359002305)) (node (lf 18144022470681) (lf 46734412161093) (lf 1876069) (lf 3342663))) (node (node (node (lf 73735) (lf 16644407340) (lf 73735) (lf 73735)) (lf 58827831877675) (lf 1827023) (lf 132507057873069)) (node (node (lf 10403111059) (lf 14228774996) (lf 10403111059) (lf 10403111059)) (lf 12953460909) (lf 123709622493385) (lf 2040037)) (node (lf 120409073885339) (lf 69823350956087) (lf 69825498701855) (lf 9482770504547611443392)) (node (lf 88521357631641) (lf 8412634141899923931268) (lf 495453140528414790) (lf 3277151))) (node (node (node (lf 110511187435657) (lf 16644489270) (lf 110511187435657) (lf 110511187435657)) (lf 486415151055323172) (lf 123709085524113) (lf 69826572574827)) (node (node (lf 117108525670547) (lf 125358553464916) (lf 117108525670547) (lf 117108525670547)) (lf 3959840803) (lf 8255168603) (lf 8255266875)) (node (lf 121506572230797) (lf 106115691372719) (lf 9371954918371161129118) (lf 3178765)) (node (lf 8265006124671624741008) (lf 57729796874309) (lf 62129454227529) (lf 12482723847))) (node (node (node (lf 918820095555379332) (lf 13893107776) (lf 918820095555379332) (lf 918820095555379332)) (lf 3288719399) (lf 50583239802900) (lf 140203773485231)) (node (node (lf 84023517546408279781031942) (lf 138553498501216) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 2039961) (lf 53332555767837) (lf 69827176546398)) (node (lf 4228112411) (lf 35738289045536) (lf 123710025179297) (lf 3326235)) (node (lf 10773348923200854310916) (lf 876621) (lf 16175145161) (lf 16912539772))))) (node (node (node (node (node (lf 548899) (lf 100065759117336) (lf 548899) (lf 548899)) (lf 15369347237) (lf 1925325) (lf 7449960491)) (node (node (lf 9961593105864873607174) (lf 126456722931776) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228243495) (lf 1761367) (lf 9372022478413690945710)) (node (node (lf 118209782210711) (lf 138553766936676) (lf 118209782210711) (lf 118209782210711)) (lf 549471593488007194) (lf 68725718556701) (lf 141304358887647)) (node (lf 10805829783) (lf 12953575613) (lf 8302034753247350751392) (lf 3227943))) (node (node (node (lf 2508919334607006007301) (lf 139648178307096) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 1450151) (lf 15906480325) (lf 62129722662957)) (node (node (lf 14026940557) (lf 16912449603) (lf 14026940557) (lf 14026940557)) (lf 35737416605713) (lf 999917878962077846) (lf 8892402629997261095088)) (node (lf 32437673631771) (lf 139100905906333) (lf 139103053717709) (lf 141304358904001)) (node (lf 18143888220177) (lf 55531042021381) (lf 486445941139456036) (lf 3293515))) (node (node (node (lf 1237127) (lf 12214362166) (lf 1237127) (lf 1237127)) (lf 129204361732267) (lf 62128917192777) (lf 132507057823917)) (node (node (lf 46730922074131) (lf 15302516836) (lf 46730922074131) (lf 46730922074131)) (lf 132503030833297) (lf 123709622395033) (lf 138555109966036)) (node (lf 981886983952629915) (lf 69823216705591) (lf 123710025195735) (lf 3227907)) (node (lf 88521223381137) (lf 98531217785703672605851654) (lf 131407143297191) (lf 3285391))) (node (node (node (lf 24740152582149) (lf 12482895930) (lf 24740152582149) (lf 24740152582149)) (lf 103915460059301) (lf 8855446076609906966672) (lf 69826438291503)) (node (node (lf 954846693886673028) (lf 139652204838996) (lf 954846693886673028) (lf 954846693886673028)) (lf 30239925518358) (lf 14832853147) (lf 68727664902236)) (node (lf 8117288054694580748428) (lf 105015911309471) (lf 53332622934096) (lf 3244303)) (node (lf 6644129827) (lf 119310502125765) (lf 136905372803303) (lf 14228185172)))) (node (node (node (node (lf 1335429) (lf 13087473688) (lf 1335429) (lf 1335429)) (lf 30239724199971) (lf 1925315) (lf 15906726059)) (node (node (lf 927837191354318982) (lf 139650862661696) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040468655) (lf 51682885648406) (lf 62129856913457)) (node (node (lf 1253401) (lf 16644964464) (lf 1253401) (lf 1253401)) (lf 855787295844155546) (lf 123709890978005) (lf 140754603065534)) (node (lf 12819095707) (lf 565315) (lf 9445746396616225063072) (lf 3178801))) (node (node (node (lf 10000375941) (lf 117658213859356) (lf 10000375941) (lf 10000375941)) (lf 1450121) (lf 8707854109071898083468) (lf 68726792429645)) (node (node (lf 14027202705) (lf 116561655005256) (lf 14027202705) (lf 14027202705)) (lf 11216124826914795126800) (lf 119311441764505) (lf 1007715)) (node (lf 10404369013426501156891) (lf 1564735) (lf 8265136760400524181660) (lf 141304224686305)) (node (lf 53330676293661) (lf 112713432342661) (lf 15369543845) (lf 3342673))) (node (node (node (lf 40133852209157) (lf 13893025846) (lf 40133852209157) (lf 40133852209157)) (lf 102816082649251) (lf 101553901283135817486237712) (lf 130307497500845)) (node (node (lf 46731190542357) (lf 2031823) (lf 46731190542357) (lf 46731190542357)) (lf 132504104607889) (lf 9150562459341049888920) (lf 8523849851)) (node (lf 414348759850500116) (lf 69823216672799) (lf 123710025162911) (lf 3293443)) (node (lf 123708011454621) (lf 8486430125394151096454) (lf 127558852591782) (lf 3187075))) (node (node (node (lf 9887797112474236461060) (lf 123157785346106) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 8707709976289488486564) (lf 6107619411) (lf 132507192090855)) (node (node (lf 47830433718291) (lf 131955757547606) (lf 47830433718291) (lf 47830433718291)) (lf 104465886920854) (lf 53332555817045) (lf 8389492828)) (node (lf 8117414157133615890572) (lf 140200551833775) (lf 53332622835744) (lf 3211543)) (node (lf 93469629776035) (lf 128107668906183) (lf 16712016103) (lf 15033491552)))) (node (node (node (node (lf 1335443) (lf 116558433779736) (lf 1335443) (lf 1335443)) (lf 11745419427) (lf 6241787981) (lf 62129722712165)) (node (node (lf 3288473613) (lf 14362894422) (lf 3288473613) (lf 3288473613)) (lf 12819226791) (lf 122610110881991) (lf 508967238281003088)) (node (node (lf 17593863946260) (lf 17047683198) (lf 17593863946260) (lf 17593863946260)) (lf 106115557187741) (lf 121510733455517) (lf 141304359002361)) (node (lf 14966841503) (lf 1614019) (lf 7181492323) (lf 3227973))) (node (node (node (lf 13221666949) (lf 105564659515436) (lf 13221666949) (lf 13221666949)) (lf 32438747504683) (lf 909391) (lf 110016382146554406048989228)) (node (node (lf 3025491222364862709779) (lf 138551887888456) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12953460911) (lf 136903762043081) (lf 811059)) (node (lf 120407194837147) (lf 69823350956091) (lf 69825498701915) (lf 141303956250817)) (node (lf 53330676293649) (lf 125908377182341) (lf 57731273252903) (lf 3195229))) (node (node (node (lf 10268778629) (lf 125356540198966) (lf 10268778629) (lf 10268778629)) (lf 1053944579064422562) (lf 123709085556881) (lf 9298226494919463764140)) (node (node (lf 5704491029) (lf 17047347326) (lf 5704491029) (lf 5704491029)) (lf 417811) (lf 6376104027) (lf 8523833451)) (node (lf 88521223397517) (lf 106115691405487) (lf 140202699612319) (lf 3211529)) (node (lf 7084274890716363292816) (lf 40136939708425) (lf 62129454243941) (lf 10201653272))) (node (node (node (lf 112710479126669) (lf 13087801408) (lf 112710479126669) (lf 112710479126669)) (lf 8707709976289488437388) (lf 51132995625029) (lf 132507192058031)) (node (node (lf 47832446984211) (lf 126458870415456) (lf 47832446984211) (lf 47832446984211)) (lf 2039991) (lf 68725718605853) (lf 1153060608667254972)) (node (lf 4228128799) (lf 9371806279240076607646) (lf 141302345490653) (lf 3195163)) (node (lf 3020201989) (lf 8560262138234951729288) (lf 15638241481) (lf 2031623)))) (node (node (node (node (lf 1089541) (lf 126454038577176) (lf 1089541) (lf 1089541)) (lf 15503646887) (lf 14027432133) (lf 59930565189677)) (node (node (lf 3288604689) (lf 16107044931) (lf 3288604689) (lf 3288604689)) (lf 1450033) (lf 122060287959238) (lf 132507192107217)) (node (lf 10805780631) (lf 139100906021021) (lf 123709890928797) (lf 141304358969585)) (node (lf 35736342749213) (lf 55531042054213) (lf 57731139264581) (lf 3162443))) (node (node (node (lf 188423) (lf 138550008840236) (lf 188423) (lf 188423)) (lf 10994520702001000833058) (lf 1958095) (lf 130307900350637)) (node (node (lf 84672462880915) (lf 14362001487) (lf 84672462880915) (lf 84672462880915)) (lf 11879686289) (lf 123709622493337) (lf 2040021)) (node (lf 120407194820755) (lf 69823350956079) (lf 69825364418591) (lf 9482761497348356702400)) (node (lf 106113677910173) (lf 8412670172895966150788) (lf 495453140528414758) (lf 3318163))) (node (node (node (lf 13490069641) (lf 138550679928886) (lf 13490069641) (lf 13490069641)) (lf 486415151055323148) (lf 132505178546321) (lf 69826572574823)) (node (node (lf 86321931657349) (lf 126458065109076) (lf 86321931657349) (lf 86321931657349)) (lf 1499191) (lf 6376087579) (lf 8255135803)) (node (lf 121508719730843) (lf 106115691372703) (lf 1843297) (lf 3195149)) (node (lf 1335331) (lf 57729796874249) (lf 132506789404901) (lf 12483354682))) (node (node (node (lf 918828892453707908) (lf 116561118134336) (lf 918828892453707908) (lf 918828892453707908)) (lf 4228259887) (lf 46734747664404) (lf 140203773452463)) (node (node (lf 118207768879251) (lf 139653010145376) (lf 118207768879251) (lf 118207768879251)) (lf 136352328237208) (lf 68725987057741) (lf 69827176546366)) (node (lf 4228112407) (lf 4362584112) (lf 141302345490641) (lf 3178785)) (node (lf 11611185315) (lf 12175328519692063703106) (lf 16712016073) (lf 17046683655))))))
set_option maxRecDepth 524288 in
private def p2486091 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10dc3364545886a15122a0c4350a81150e21a854287530e3c1d44053807a014a1e4c04307910f1e02183c6878b010c1e2444d8862113207ec03f01f903ee01f80fa877717ac51e4063872e0eea022c04500c5119621c846488c710e423144678872119a085c047021504260238108821b011c086493f852224fa340c43f0d01088e02482228abb10f42ae43b9872e0ee21dec39707791a0e21f86828d0b10fc342455b887a156a1e8c39907a10f361cc83cc8d0f10fc34343cf87320f3a522c2951489270e21e89c29297011c4a54aa788ba023a552ca0d0dd52a8e2a68588954311a407a848e942f0f2c50b4a9f8ee61da63b48086853b087414e47458e8a002254ec24b04dd2a6e299871492f702ac4bd4a998a9a116c2588584952f13ec532ca6514212a5609c830c856b0b1c15a808e952709141854a9184920c2a547c24b03dd2a3615f808e8e8f04b400487470ef11f1622e85868f430ffc33487a10fa21f123c4c29b011d1dde3e887770f1204b40028240951713943884a898a9a1c52543c6790d512a1618d8a7a950719c438749b7863626da540c6470b6129fe53f808687ab159c1ea848c94ff1d8c3e7877e94fb191c530423184620fca53dc24d061529e633d870e94ef04042a784a08f2310f421c858c894f0f2c253435186a21e4404347698f8e1da253ac539147129ce273830c94b319343544a5394a629621dfc397077d29c62f486750d5529be0cd838c94db017c0584a6b8ce218f43544a698796127a533c193017d299635886e694c703fc2514a61840e16c252fc425085616c252ec2950625296e36786ea94b31aac356842b0c1a104a52bc4e5093d0d7e212842107e10d761af835d011d29562a6849e94a70e5c1cc83f0856f0b2415b437186de0dc40474531880e14c2524ca490b55294621f84390d55293e2348490949b087433f85ca949703ac2514a4987360fea523c0eb0a66128a522c61104a9290e0ff824904d929060ff8219049207ba51fc13902d128f610e86770b9528ee2378535091928e636787008e831f3c3a080088f2f1f343cb4a3789f61bba51ac0f502311d663e68758946711a427d847a946319d42e44a2f8966128a516c0d7145711a423e4a298a021baa3d4c7a907fd289e35f88e6944b035408e4a2384aa0c4a510c6bb122d287e16882e6943b08a41774a1b8a3e12f42424a19873e11fa50bc06107ed28562ed83a1142617042de82110cb624ba509c5970b3224ba508c4fb08f9283e1e585c8941b1ac423e4a0b81e203b449949fd873e27f2161c0f505c90ace16182b3011d282631186e88ecb1d940434a078b2216f2502c1910291280e39588fe9403111c2b847a38f460ffa4ffc46908f527f62c885a493f7158408b49f9873e17742d649f7836a045a4f2c0bd13c927d606b89f092d725ac2d449f3873e25d24f8c4fd13df0e7c24149ed81aa11fa4f5c2cb0d591e963dc874d87fe1d343d249e980f609da4f3c29103da095a4f2c18d0291278e18e824d04e9250e0e189428bc70f2c2f185ce93c300fc02082e693bf169c4eec6af0dd10d561aa830c86a7021c1a987918ed21f1c3c849db8c761a8a4ecc66f0b91275e2a3849e93ab066c1c049d3867a0dfa4e8c2b9011d273e2fe86ac8f3f0b3c15d808e8e871d0c3cf83fe939b16442d349cb85ca0b8c07b8213042224ca4e4c3d10be20f324e3c30d09d21c524e2c6cf0dd1270e0c884e90ab92706234848e937f1b6c18149bd80ea26da4ddc67905721aaa4dcc34705c926de4d5808f136b04d41b3830c935709144d549b3879612a24d8c139017d26be3d083fe935b0b64198830493570d9418549a986d60db404749a78e3626962a6871092fb0d5c4be49a38a721c024ccc30d062206244cc49a184b6098c3028242933f11442c7499d88b6131c2c7499b86c20d8c04749998526023a4cbc2c10c961ab24cac5850b1e062c0eb49938cea1c3a3cdc7c70f352646198837c931f0f2c252498d8d9e18c4374498b8daa1baa4c4c4810d621baa4c3c1ff0562261610b823293071aec4464981803a25fe1cb839907ed25f61ac808e92f70a340c4808e856f0adc047497987f20fdc20f83be92ef14040aa497588d211fa4b9c54d094525c628386ec92df0f2c2e7476f8ede25b63e8877692d71ad423f483b90760af41608888907720dc165883a92d3081c2fb823292cf1f443c44893912600724b2c45b07f1258e17e82f9111525863f388bd011d257e16586a492bb16d437f495b91b6239c39088e292b3132425c88f092af0b2c35545b98b721bfa4aac1910289254e1a3870092a3021c1ff87650fa21e824a7c0eb017d25362f285ca9297063405e810892930bf44084947831e13aa2d0c6ef0b4211ea4a2c5070dd5250e0e8808e8eab021c02987630f9e1d523b6c07504ed1d4e04387530ed92506280856a927f07b4111493d841a08ca49dc4bb116124e62fd86ac83d709dc13981eb04ad24de0da8380926b11842c549338012021c3a287d10ec91d2600487478e921d1a498c08901160dca497c00907fe1d1c3e687a28a631044298492d8daa1ba2495c461059a1aaa3a8c0090ea61d42494c2c10d49249e04382af0ec61f3c3c74925839a070404749238cf21c3a490c70b0d51103e207801c8d6f1adc171491f81ea124248ec2130cc216fa48dc2a906fd) (q (ReplayFast.packedGroup 6 0x1ba420d84f10f4514ee1bf838516de0ce40db89508a6b14ec29a8950841714cc1054ba58d5e16925d1c0cd035204725d0c0d515492e7619f834112a1186630c8b9c973f0a944e48951173b1b443744b9b8cc619744a84a1188d20354508494183562502503c5d70cbe281a5ccc5390a760d4a5cbc22105dd2e5633a85d290d71afc43540b9894a127c0ca80b902112e4e56386af0b792e461e784b707912e3e3b1875d00dd2e36223856e970f1b5c5c34b8b88d212325c4c33f054a0e0a57ac61715e92e1e36c8950970b03ac2504b838d6a16f255ac44b15692e061cf89ed16ff1ad42d54b7d850a0d4a5bdc6ad0d460a3c3434b79819a045a5bbc0d513f527c60d7838481d3033c4f840e581ca00340744b758d6227b25b9c1ab022d082e5a9870c8407080c105840e96e30c4c185831702892dbe19d8b6d834a0e025b5c1b514492da614b82990e1d2d8e1488b6296cf034408e8b65804211fa5b1c1ed04a9274616689d08b4707d40fd85a296c3033c0d4811696bf0b4419e82e494ab12cc52a4b5d81ea045a5adc14f02aa05f4038875f0ec92d6622d83fa954f16242c78551154d24ce07980ef12652966163845914b12d5e392836915052d562998aa110da153443a86cf067a1c025a9c6590b792d46162832107192d3e39a845b098a163a5a6c305016a0c0c1828605025a1df43d44b4b89e61baa551c72109662a8a5a4c0d508f92d1e082898e968b13ec3734b43824e06740a74345868a0d0c3a747a591821e925a0c46d08fd2cfe2998a38967b05d40c0856a82e70cd41c0817306092cee14087a09673164c2d245978b2e1ae2592c2d901e22c9259bc6710e192cd63d185950e911f0e1a386fe8c6f18dc1ff87c28f4b1fb444c89508a171e94285417b82f60c12599c5030c521b9a598c431086a159a597cadb160e2542596c1b107092cae028811c8cb7196c2de4b298d621b7436f8b0d0f512c9e03d842e964b0d141724af995da2be431287b08b47189430b85a30f521d4423680c708fd1f36469801b002200643e64783917a1e0a591c4550b15007632586511196006c008801900392c8622d858a963f0cbc3874b1d869e0d343b24b1b8362047258cc1af07012c5e26b847d162b2c343dc4b138e361c6447c4b11886210d42b74b0f888613e42b34b0d88fa106423f47b98e9a1ee42864b0b8e8a1e12584c4d70a812c1e1c9838f08fd2c160d0833507012c0e0d08181022d135e23584d708f92c060bb81790e012bfe53f81ba95fb10dc21a86fc95f70e4c1ca86b886971b6c29e834a86931b6c1a486630dfd2be657685ad074a1ec257bc6590b952bd631287a295e7197c37e4af18176039a577c4410add2bb630b85930b4d2bae075811695d311ac277847c86970d2c3804ae7824a14cc2754ae5809a0472571c71b11f51e0e008878295c3083407582ee957321f455c4adf866e0e0256ec39f12d52b6e01f803d02312b663cc83c50b792b5e19f83410e9d2b5636d833713452b4e05c810a8f6f213c00d801100321eda568c0cf09fa11f2567c6db13452b3636d8ac695970e7c2d44ac989de13e43d44ac78cbe1bfa562c74f0f320f1a4fdc0f508d22a844fd847c95871b044824ac1831e065c2754abf86462af632586f6955b004455645378a6e14f44a841e9847216640f44abb88da11f255cc01b003200443da4ab78c4e27e255ac44312a12ace2f385ca8edf04b43b780fa8f07006c3c14ab18f7a1502557c2c315420cbc2998710955b006c00c87be95570e842414aa98a0206bc0a74a61863601d41364a5388c21c942c749c9854a18644a849af88c21c94356493f841a0b9c075822902451db618d876c915b1d4c3e048a994f60062452c0bb061922862a384ea91370da418942d585aa0b5c3a448978fce0c32449c369061521de02a80b09093164c35c480f85a20b923fac2d105c51f9e0a1840c8fa722f4124824d00221e0e00c87b283fb1d043a487830f4618bc0fe47d190fa0934008887d0492093400c87b4803b1fd400e47cf8fde1f3a3e6c7fd0f991f1e3eb87c68f7f1fe43df47b78fb61eda3dac7e30f691ece3f388928f271fac3d9441390021e4a1e8c43b13910e6602583988093012449f43cf88760f421e6c43b07990f2621d83ce872310cc1c843c788660f1a1e2c43307890e461c883c8878f0e441e343c587220f1200dc01b08250046008841280330064209401d914200723e7c89b00391f36454801c8f8f203c00e47bf914a00723dbc84900391ed643b801c8f67225c00e4793915a0072206c40d00390e661cc801c8807100c00e4397872e00723c6c7930f191df63c9877c8ec31e4c3b0475b8f261d6a1ffc7bf07fd021e3df808680131efc004474b8f8e1d2a239c7cd08e51e1e3e687868ee31f343b847998f9a1e623d8c7d1135d1d163e887448f4f1f443db475f8fa21d7a3b1c7cf0ec51dd63e787748dc31f4c37044738f6211ca3b5c7b508e51d9e3d9847287ff1e9c1ff40878ed6021a3b1c763010d1d3e3b3808680131d3c004474b8e96002250ac39d1429284e5288a52941700fc50547a1886e1e824dec395142525fe18d89bc92f325fc4bc4755807a1d5251ec5e514c1278e32089e293930e644e449b985b226e210ac041042911ce1c984728cd710dc335444f8862113a1d5c38f075519a621b86688cdb) (ReplayFast.packedGroup 6 0x1aec42e4c458c62310e36a86ec988308b43524c3f848a09b261ec13d0619183e307830a98771da43b980fc9873242419e8856985b18bc5bac4ff0ddd00ae4f48459005529fe3678bd1138a1bac31784f112a120fe53f81b88ffb003408447cd85ee0bec35f88e50f9a223442f80eb05fa209406a8b5f13ee246447e89a5065e203a3e6cb750d7a1afc2fc890711ca128c17e8825185a110422d845f08a623f43e6883f058230ec3fe88d30ab2154c0478c330cf21a923e6c2fb111a06d417b885f01aa14cc3fe88d10ff6234c45381f918722dac48c85590aa627dc574856913a2023c3e680f109f209e433c86010d4a254430a82a70126098a616c4a30ffa234c61e89d10a9e15646164c3d96ea1afc47286bd120e17e425283c1131e243417e882501aa0bdc42f84a3187a20fc0fc82fb111a164446888a70d5a1aac30a860d0cae19642d5842b084e17141d383fb0422084c0268b6b11fa15345a7891903360cf408a837d054e282a61ec2c10d5a30cc2a38553185b30ec47e4b75894a22dc1e486bd120e128c2998c2d0a9a153c48c86bf11ca0e7c2f387fd11a60bf417d82f707762094446885f011e0cf4495865916ea1c1257bc20d15ed30b635f88e511fa30b433a8c3b923230e617e82fb05ee2094446885f186f0cf449b4c2d8d7a241c45b85e711fa14cc2e582fd05f60bdc1138825111a217c06a8c2c986b0bf44124c338c9a18f43e64c31827a05b2617c24d0c7a19bc3094c2d85a206d446888a713ee2f8408e804d00a230b40f881f50466282c106833905c530b61cf896b07be15ba615c2f710bd28b627e8a2c979304f427542678116099a58bcb07162d21b6160886c8287004c0a14b9f89f6296a5cdc2ad173d09a6218826884cf012c1334b17886a2c5a50ac38f14292e665888bc896cb10d45cc4437886e2e6a55ac431156914d621a8534926700fc4994aa781b22d923c8c791154d14de21a85368e830e3c3a048738c9a21ca5fac6d3169507a616e81e893fb17644fe4b918e4e2fd2518c5e7146127262f489c8803b190400e4abf8e622afa556c8cf15591e760258b9087a3012c1e843cf80960f3a1e4c04b079110be46b8011085d196e235846d0ea21e743d483c50cb52fde126831096e30cc4407469181ea2dca2a1c3a303f616a2298c7c10a8510be46b801b0032104a134c6930d21099e34083c908ba16342c281cd0a6109962c885d90b4d00ae039800d007200ac133826504d20c34058842f02b6051244bc313031a2dc20a1c143002e0034208889717ee0c42614c5db07862e0a613c0a1013e1a6a5c1cb830921308610f8c20984b038c3df4a1981aa2862611c6c312290fbe25483ef094525be10f85f112dd30862f285ce879b012c1e64c1f864a14ac37b4c1d8d7a215a60dc2190b9530661508be4982f08f43054acb8bb216445654449889206dc2b84c15863604e40b64ba797a22e9a2bec6bb122115e62be85790161304e31381f917e130461e185bc981f0cbc3884c0d8a2613aa605c3b50075302605e889a97c718ac4e240bd817a2f8a333c33f0cce1bfa603c3bf084e1ab2602c1af09fa15aa601c0cf1803141c23e4bff884e0efa5fec6590b992fee43f82a910711cde39b888f0e3e22225fcc7350e722222566c34715992fde149825497eb0d844914b1d963a1d945f9c53d0e012fc62c885d70b4d2fbe35f88168e6f1c8c39b891297db1af44634beb887e10f43864be98c1a1a1a5f3c5910bae16fa348cab50d22182a5f2c7690ef6254409686dd06092f8e0c6810a97c30344027811c97bf1524388402d805a0efa5eec0d7019a205a514c6cf14512f6e398895697b3233c324863b155917462f883cb0ba12f5e149829703dd2f5600c801b07321e4c2a684a9093e12d40844bd3817613aa54ec63d15392f46368861d0dd12f3e23f8bab8d6a169259ac59316691e5627b8baa8e831d043ca83a895d7087c57582ee979b19d42e54bc984fe15c42b580a303061d3a5e2c28104fa16fa4c9c71913252d560fa8748855f07e415749c98cde283a43ac66f0b9521ce16089e890e312b424f486d8c8e081c51e827700661b14214806290cf1e2443848658136027434e48438a9a1c9438648098cea1c340cb870e8fbf17f435547dd80be0fd23c4c80905ee210c5aa878905f6218c19e880f0227044c1c0478990ea1e2417d88628f131e2443388650fba1aec43982f710861f7c5aa809b10d224dc404486986720cec3a987630f1e21a427884ff173e1ea4157886b8da2188437448698ec61e3c37586ef0da21b4c4e489510c6a0aba3efc80917761e26437886b06f21c8440482f7108621a43ef82d1155e21b4259878896ab0bdc42188690fbe2d5417d886317922f1443684b313a621d439087898a9a1c4438684a31262064c3c44bc985f6218c5aa880910de2eee0da838496ab2f144368bc910de12cc435880905ee210c16886bb10e60bec4318b55094603ac5dd837b05c92f2e31189c4979321ac40486bb10e62f1e27d8ba0978b21ac40482f710862f0e07a8bc181aa04625dfc2d1058519963328950977b0ab44e4c62913912eee404811501aa21aa5dcc7bb0a852ede0c98710818f046406380d30e892ed627989509767173c5d8c20d0fe9202617e8808975f13ec3754bad89e22eae36986ea975318a43774ba78dd6))) (q (ReplayFast.packedGroup 6 0x2aec3fb88cd067a2d7c54fc37f16de0a9c1508a9f01f51d2e04080fb041e2a7a265c8e30996222a042c0cb168102063a8874b0e8a1dcc07d808501022cf458e86d71591132e6878d0b05ea0cf468684cb12b22c644188cab15aa219a655c32700c22a3467d87bf040a01e44f18cab102a04f406f8cc70075343625c84871a160cf43608b5f18f622d4482839f0fee23340878b6f06fe0e0413e81b71a19344610282329a1f238c685883d11160cf468784cb12b214e45fe8c7b19c21c0c2f88d1097fb14e419e8bfd18f633843818d118b76242a687c33d021e121c25c88b50d8223343fb8905073e2d7c63d8b6f06fe0a9c13e8d0d8ed21dcc07d8d03019611fa685c6bb1a112ade0fc8ab69a130bd442e4c3f856230fa680c561170e1c02637c4e514c531b6636880e956b0c2c68083108cd30cf46374445956a19a43d087cb088a1d4a523c2e5148e28e2683c3b30b613416525880e9a0711a423680fa9577032c55d4abd864e2af2680c18f02892ff63fa8ce117fa1c0a67dc31f01b604e454a8311049a091467d816502d201ec28c801899ff04e45fb8018970b0f045c2481581be205267ec09d0ae129460d28a5085d300fc02082e8877b00cc1de4cfb83120dd267cc0a1107d33b604f8cec99ef1b546794cf58d7e236a678c5fd19e133ce16986b899e3117c1fc4cef82fe123a676c0a30add33ae15f808e99d31aec47944c391e2130c46c4ce7863e0bbc0f6830a825f08143d940b7825e02da672c19f035a1d3a671c56b082e13bc3d84b6d86822db2670c53917152b162198ac499bf194439e4cdd807e010c52787e899b7087c2f585ce969b1b3c4a2417b82f62d3266cc19103160592661c0110036330a66bc45f14e1335636188e299a7035c41842cf859e1ab2668c82306f2258a494c5eb1251333e41e864d0c7a2ab2666c6450c722ab2665c5530e1933266558830998f0ebc55648cb841208043df45e38bca12e41e580610bc6263c1fb821901fe232a662c64f0c7e2ab2661c0190f8d330619c82a506fd23e638f872111f12f560088bd4801300243e44cbf81be036c3df4cbd8cb20f42057c6a3015e1a9265dc6c511c532e628d8aac844308842e74cb789da163a5fec20d07822ff265acbdf155932ce38d870c87a3174c1e885ca996326ec0474c2581ba3092657c641155932b60478135194132ae28c852b155932a63288aac994f19145564ca586d20bba651c5590945328618f830c933f146c25e899e993f004400c801b0f251f3e00c801100361f3a64ec44f0acd326e3df83b58a520ed264cc6751085325e22d8c8e94d312c45344c9588aa2ab2619c8f10a9a30ca649c521192314445564c8f8cea17a43514c8d8c92114c3514c8b808e012c2524c8986e21c443878559190f19e40474c858796263c2e7849f032a0424114800d12f11e46492879098c7318c39c872311fd280e6428a031231321638b872111f9320e2a984a897db0aa45dd4beb8e1a099c1b842b78c322cba00ec01d056d2a3600e8a8c97ab00745ea49d1803a2742008c01d0021006600e80189153007445442b3803a0aca00dc01d00350d7600e835c92f700744bd4371803a0dc24d4c01d1351266e00e899a856b007415a479f803a1e7a4bfc01d12fd250e00e8942933300744cc49b7803a26da4bec01d12f9023e00e808e924b007449243b581c60ed424241fd97a207d40fe4b8381aa27da46bc2a90709234e2898bc8919f185462e886691970ecc1cb48c9922a23f425988f28f9b1cd43e648c78f9a244239ec6f70d761cf220bc56b082e15ba461c6bf11c90076467801d11a521f62ed83c301ea2e0a21fc39b07e910f60db840b855a0e1200ec8cf17da102c43e801d11ae10fc21e87230e1900765e5801c909f0f0c246443b89b62ef221cc6d51411102e20588d708720cf442782f7119d10e620588d7138a007431188c711ae1b3c467843b158e2322205c40b07022fac4678721118606d421c481580f205b2366c6290a121bba2f0c62b0dd110ee2f0843a88730bf440a401d990600744658439087e233c36686a7053e1c7c46b8c8510fa0bdc4e9884e9907233c00e88cb087210fc6414c8585f6233a641c5fb0d45102e21e843f08153176292831f0ded312e11582ee986712ac24f4a51836e1d4a45ec20518951026102802f04ed100616c8c5c803b232c2048401003a30cc16088cf0bf6294439a871f1186235c5cf86bf11793206153895091a71aec469443b887610fc2e44c7b85a20cf4171440198f61002205c32f0e29100620584010cae1af44674c7f8f620a84153876498fb1be41ba4c7b8d76233a63cc6bd120d31de26284b3079931d60bf811698e7237406a881c98e323844108bc711f12e5e00b8b97023e042a48fc469123d31be5af8c6d948e1c02635c0d510452a46168885c951b0c6c5468a9098d309cc136861503e2169a5ebc905121e188c48a4a8d802a2f5c1468c69031e2a32634c24906360c425ebc249002a0c6c0ff8a6106222f5c0c7808e98cf06a41c24c658ffe1c843f64c63911e1c844414c6190c21c8442a4c5f922e23ec392890e98bb0d1c1714c5b86ae0c3a62cc6ab08461a9262bc6390ce21aa262ac13d02d5314e27d848298a30b2c1c64c4f8c761bda626c295061d312e03c827684a30d5c128830a98931afc42e4c4790be) (q (ReplayFast.packedGroup 6 0x153c0474665997a1dfc17b86cf0d12199441a88b1067a2d345df8d1d105d22c63ed8859077625145d08d17105120d64258d2b116119963678afd131a0e7c66e8665067a274c5af83810dfe0a040788d208ccb03544ba885283fb1dfc4c686cf0bf632f417e87350df20de42d982f703fa12cc332845b0cd220d416086ad0d56193431e86870f6e022c04685470b1a161428981d68ccb16cc1e4849f094a14cc07580d50d9e2e845fa850316be045c56d8afd0cce1bf442381a1036219920fec2f70b661dfc2fd8cbd0e6a11d41e781fd098a22da0fec1fd118a34ac42548c581aa27ca0fecba109e61b3c57e8591131a22c43f488950bb20e7c0fe48b788b60fc44b2889d845e0164603477f8d9e17ec65e82fd113a207c17b877f100d227665e82fd0d9e0bdc403833d12ba11a440c87f1896631b22f7ccbd0bde244448186cf0fe2227445b82f710b522de19e8bbf18da23ba44ec0d5098a12cc45989f311dd1fc617e88208bdf32f445b89070fe2227446286cf13462e1448085ef05ee215c3bfcd1f18ee1dfa5c2cb331a51268e17e881c916f32f423a89a3021e2e145e5890d0bde0bdc42f833d1a4e1ac450c88b7098a34ac64288f29a570b4419e82c2970b268c32f8bcb05ee217c19e8b850e05268e5e58c348eff19a44d141fd810a27f42a181fd0b511dd609687750efd34a63678ac69a4f17bc65e8d27116e0b4437f8659141e34a2693c3d30dfe1c0432c85331a4d34a616188f29a4f172463b8d0507992e1616885d7197a157c2998bbf119223cc2618b8505c9331e0d08cc69a4b148432886f69a47149419386f68f9b157c46487cd11e534860d889269a2f249468b4d1f867a2eca68ec3811a36066c2898b4e9a37116c26285f90e6a0dfc1c0829f0336284c5a74d198612059268bc4ed169d05e60bc883e9a2b0c0c0f182149a2724940b54d0f8272342c0b44b338d9e0d045998b4b173634362818ba096670d0419f8b329a17144c2918cfe9a03148c0b74cfd8d561ab431d868697572eac2404ce79216337e2ec8ac292cb17f44b2484f88d2213a01bc6bb104500a6014803716b11386270846d0261106e150841a998f06c43b2476f8ede100265ec6f906f211d400f4cab85b2219a650c03300c530ee01f8c3a993b191c3564c81820a128a63fc5f512092c5611a830a83d70a540f548ad915a1502506cb1514190e0e156838298ab0e3c0108437073a014a61bc281124d2db61ca838f0b56227200fc081003e202c441887f16da2f1c4464bfd89f606cc67e8a24973f2ba44a84b938ea614dc3d78c9c96db1aec00f888a883721ac640401f8836007c040881711b624dc19e82f710a1106e5a0801f16da2e7c47e841b067a2e4a20dc6cf0dfe0e041bf89c514b60a040d881a10836180c27987a4976b26dc163876c973f007c5a08b6d178e24dc19e8c2a973311b435c4b6d81022db25c9c2f710a92cce36783850362296c599861917691a2e36786ff06fe1a2c4e24b6d90362e7c4124b418d76007a59ec33712352bde320824d04dd26d628c8c5481fb09f4493402b874a120a00fc8e3003e020447d8823178e245200fc081104623ec47181b515be219c07e84ed09fa13e427788310d82241400f81f9107a00ac39ecc3710b900ae47d81b500560cbc1c0401f91f606d456f886710620c7c360890501aa1fdc45188cd070a27dc08e8b6d126e03ac04d832f067a0cfc54a885d12a200ac673830b107a1efc11a861f003e2e3c130402b8ff226dc18f89b5151a2a545428ca106161efc09e80110ca21cf415a802a87270e9c4f640fd8102208c47d88e301aa06d43fb8b6d126e0e144fb856b067a2e6429c8771157603f20a8c393071e22444f6880c819305440648130953f2dbc54f408181022b3e17e8916953f31fc29d4a478c621bba040c08105fa23ea4d1c33d18f61bfc1068cbc92bb1b3c2dcc2d1067a1ae42dc8c7a8ed70cf44ae8c7a8987197c5c944bb83fe086411944458d622c345c34081888a020435f888a895f1d443b5444581021afc22282f5095e217419e891514ea23c2257c08105ea1114257885d067a0b445238914895f12bc23a885d067a245453a84c2888b1b0c040c44510fe0bd4428833d0102239425d8a7511b112ee17a844510a2020447184bb10fe239440ac6cf0cd11dbe57b86fe89970a7c1bf444585fa02045cf891481031aec4718081111502d609e851909d502060408d0b021e0cf405a8327163220c205ac33d088a13f4418831f10ce1b6c4d180b4888b1114265883c888b2d0441e40819a160cf458c8831010223c440780f9099620f429c87f711462334685833d05ea31ec67087010e062b3c2dd86d70db20a244338445167a13b42b344cb8a720cf45fe8c7b19c21c0c2dd890b0bca17c42f58905116a2adc48740b58db60b4419e8b5f060a0d2c38080b509be1dba040cd0b067a2c6441884cb021e2a7c41e86c1010213b440a4b3d8d8232ac5468cfb0f7e015c10280df00f200ec1dc887319bd205617a8b5f01d619a436d8867151a33ec40a49c381b20e9c23f48158f7e20544e184a2810331ec5af89050e96043c55d80808e9703641d3848281032cf407584870fee228c46680810e960844224890b131e22d254fc4870fee228c466833d16be0dfc1c08b6f153e0a9c15080cb08da2aec5868d009683) (ReplayFast.packedGroup 6 0xe02242c6bf03f90ef61de848483fb00a437c8379003e07f447282f710a20cf45df88d90966136659f8d04835b18bc0d6434988aa193459342d585aa1ae20d6c9df14b6187426c850a82eb143c65c402980521b0c1a486f906f2208c040855f119a1fdc3bf81ad05ea05d442e41ad80521b143bf8349122a1b3c46687f71146241426f885d14b613dc28487f516be28e437f838117a20a240c081ad12a100a61a4876b122a1b04014417593a60e043fa809f04fa05d23bfc3490efe208a3b5c34911c61be41bc88230102157c46687f70ed61b3c19e89450fea1c0437f828902f11dae1a488b080530d244718035121e1be41bc882301021fe4014890b0bd61e1c39787a1098e116c3b586a30d562f644e88511038626723d0c3490df20de4411808111c600d448787870e5e00a448585eb120a1fe445a87a103f220f432589971252118422a866f0cee023c55689430a22152c37b8589064e12d441888f101ae27ca3d0c34910461be41bc808111c600d4487802905ea217419e87870e5e242c2f587f90fea083445b87a10d5e21d42e586590cee1dac382894308aa14cc55685110b111e8645b834910461be41bc808111c600d4487878700520bd442e8b5f01d60cf43fa820d121617ac3d088f110ea172c251876b0a8e32523d0c34911c6241445a839f08d227cc3d08cd2916f0d2447188230df20de40408035121e00a417a885d067a1fd4106890b0bd612d41e685ce8f430d2441186f906f202044718035121e1e1c39789050b561114467478786921b1a3bbc6cf006a0cf452d84f30a061fd437f89d317a209f43d0476b8e5e1fe433786771286324c2c746d98e5e30bc18e8d2519221bda014c349120a238c01a890f0df20de441180810ff216cc2c886d9122a1cbc26f885d0eee1dac03085fd08b62d644cb839b107a07e45af85ab01d618543518b7b080e19cc1df89430052048a3b5c6f90692208c4718035121e16cc2c8877706f202043fc88b50792339c1cf876b0b5223c448189d10f0d1fc618e86f68f0f0d240fc883d11c600d4487864b067a0d2437c8379104602043978b5f01d6128429987010e061b6c32c88670d520c742ba86f68eef0de404088e3098e12d445a88f119ce1dae1cf872f0b5227cc0fc80d7107a20c43258d228db30d2447184df10ba0d2437c8379104602044ae846911e212d440a44df86921fc2222c6db19e50d2617e81fd17dd07862898aac806b07f4222803503c2219c3fb88cd15be1b6c59e82d3035206844df830506921bfc38084df198e19743bb4445806a0cdc4334071843e0bba01ac76b00e21e1c0f0810f0df211d41bc8cbd03fa20c436c8525063e1fe4546803506ea1efc03c8445057e0ac40478925026a05aa1bac7f902722a541888293049a24941ba816b15ee065c03d8bd31559111618f87f9040a01e453b826d04ee09143288925136a2ab201ac525063e1fe44db8445039a01d415f816b02de04e418480e7006a29823b5c33d065e01c43c38cbd03fa20c442e831f06161b0411a8905116e111441e81f90c4e0972222c31f187a2a543fc89b7151a1dac53d82bf088922de18f8c3d152a0a7c154883d151a1dac53d84458f7e32a4204407183c206a41c0832f03c206a45c4878703fa1fdc45188cd070a0aa441e831d061a04941568ad703c2033c0d483410ea61f043b2875f0eb20aa465e855f067a111408e811700e22c2461d86fd1576021427a8c5480e3033c2348975161a0084038814c905f12c41e440b58a8e02d23c3c6890f9916e608289b082eb05d441f41e183fa22dc65e855f105e07842dc885d19822cca2dcc1e1105e1a2445b87cd03fa32f437c8379104620c40e485250b721b6648d883c8b730c7c2dc417582ea2c0435982e48b7333ec54684c3997e16e20f2c2d90db6345420041e1916e0dfc1c0819f054a0ab406b882f197a157c34488b70f9a07f442e87f7114623341688b5f19ca1d943a987710f0e1f046818c7b03c21a3c22286fe83c3233445184c3042a1b040f081e5120a2be436c86b8966b0e943128baa8987197c2618ac69667219c3fb88cd02f21b6c380417987020dfc04f81788cb711a432d4b318be232121c1c1b70705285e2f88a169623108421186f693972cc45c942e985d2272a334c6cf0cd12bf65888ce2886310c467c4395872a2cd257bc31b1a1d285e25c8a16958b0c6c68549b5863e26d253bc31d15ed010e0218ac4941b017c6784965863633fa483c725192d240e25a8a76877b10a41de4901804a01c2083c047020e023a45bc33d03fa22c6684882290bf0ab441ac1ad07091f360fe868b1229130e38184c30d661b64172848b0a811a2e0fe890f0f9a1a2a417c1fd0fe30bd441147cd83fa228c3fb88cd0f9a2ccc41147cd83fa1dfe19e8d088ed70c6c3b544d79606135c597476b951a1fe461e830b152a091412687bf124a2ab403c8d008cd31b5c36c86658d6228322dcc16f08ef01e43df43e58a0618bc37341fd8d7a07f2089c33d0d9e2e8440781130b721dac63d86ff08ee16ec1f241fd8d7632f417e81fd103a241c36786f905ee215c61c8bbf0fe223aa2f7c6cf10d61ec43338cc7070107f665e85ef05fa07f441287cd05ee34ac42f41fd8bde32f439a86cf0efe07f417b86650966322c3348b4d174213b442c8829077624942c7858908c2)))) (q (q (ReplayFast.packedGroup 6 0x24544c6883d016a0ca425e86cf030a137c41882d50226219a16ac51f0ff20a045468365184a249416a418583fa00a44828915131a20f405a8329097a0cbc19b8341067e219c140883103520e140fe80290fee23344c6883d1796243c16080b50bfa116c43386cf021e1be41bc89270122296c4e284ed0c2a1a9c32c86fd0a66161c0eb8187030a02340388687049a0c4a194c1fd11c632f40fe8915065202d4471802906920d9c42e8bbf11e212c426c4367869207f401a88cd0fee00a42428867075e0d9a242c1fd06922d344188035121e1fe41d7883d040e191c5da43af805207f4301434983fa00d4487833710ce2d344188349107a081c1608647047a0c6c4f4434980520d240d882a707090d2619f83410d9e07f446687f711461d4c5a581ad13890ca60fe88e3197a07f448288e3122a02d419488f109620d2440a885c869307f419488f1119a1fdc014898d006a243c05a845b0d9e25bc485834907020dfc0d081b10bdd0d260fe8035121e263441e82c1016a17f436786f9065e0cdc4338945106208f418d8a8500f6193413986a7048a1a1a194c1fd0052263441e88cd0fee00d448784691a562d345d0885d106213b44f6839b069208f4194886706cf2b7c16981a103620dfc493827b137d0ca63fc890306ce0d94492423d83fa0cbc19b890310cd08861e58b470bd208841f883f90f7e0ebc01641fd8d7e1aec0fe410588b628344ca40b5820a1b0c11e84850b7222d408280290df20de4471801f006a0354487872f0d8224141cf80b510ce0cdc36d82d3060a120c09284ed0dee22845ec40b5890a1be41bc801f020a238c01a890f005222d411e86c1120a1cbc2dc88cd0fee228c05a883116c2135c075883d0c961bdc36c83c9094a15cc25440b58e5e317405a8bd8847b04143618029090a22d446687f7020a1be41bc88e3003e00d406a850510ce0cdc36d82d3060a0c0c11e883d064e20c40d48127023a0df4028827b124d08f6433855f11c622d446688a30dc6096411e832902962b0c06a81f9073e286424186b508d616ac31987b88a0b121408288e3116a23343fb88a300520c7418f883d10622b0c26bc1a901aa00d40fc839f1746014450c848312d61ac435a846b0a0a17642d5861f173a0df41508b3b09ae1c122dcc1050d82121448288f1020a16e466a4667984a0b522dcc029090a231445a44858d7604121dac0cd0239041601484850fee233448a8105076a217419e85b9090a0ed442e81050cce32ea345c94b09d5199e19e8029122a180e46687f711462e8427986cf07020dfc0d081b105421d4c0d686e888ef19142d843b5890a245408288cd0fee00a423b83b50b7332ec367803507020dfc37f81a1036230da1dac485020a245423b85b9090e32ec01488cd0fee0ed45d084f307020dfc51c81a103620a8445645ef958e199c49345b9820a121423b83cd1842242c65d80290b3a245436788cd0fee228c01a8ba109e6140c4e285ef0c6e180c37f4477820a121448a88b508ee32ea268c4f1035911de197833710ce23343fb88a3005200d44878b4d106213445d0850309e6035423b8051163511de19f834108ed134641e8207063622da23bc86b12a10b56546831b02de2bdc23b41ad8c6a18843d44105890a00a408288fb0e7a121448a8905119a1fdc01482d503590ed649b802885ab00a4242810511f606d41c08029090a041447d8905122a043c37c8379065e0b5400f898d107a28a44188a8d0636240c03d8529184a16e40b6816f0f7e04d40ee80a9040a302a16ac32f0052121408288fb122a241408784d1145232f441888e3131a20f4140c903151a14a403d83b505a904162428905122a23343fb8029020a06b643383370d9e2634089cadf160a0dfc0d88bcb124e0a0437f4105890a245448288b5114600a4082885d067a34ac478811311c612ac26c411382261dda082c485120a24543fc8029020a137c41881ad11c6147c4c6883d06362a344bf89ab124a30940b741ad8052245426f88310d1606b44c6883c835b2e8427688ce820b121448281ad122a0cbc4c6883d0ed6242c0388a4101d604143df82050f4220c418d890310e61f3447184ab07691e863d080288ed7121401487f7119a2454482898d107a0cbc0d688b50b660f244a188e30956129407581050ed620c45468c9b12051dae5e5898d067e0d040d480cd0ed5250e4828bcb121e00a445187f7119a263441e86cf174203545a686e917ea13b428188310c3a0d9c5ce819b165506b62428915116a00a447888c511c606b426f88310a3e2f2c487898d107a233e4ea8366916f21cc4814367951a0c6c16087f9119e240c1b38365011e118403a8877116e05aa481c31b150a30f455648cf951a0c6c03d887302d6081445bc1390f7d06b601488f1118a238c3fc810f065e263441e81ad121601c407580bd0f4220c418d851f150a30f41878aad048a22c603d8d128f4306a45bc41ad8052228c3fb88cd131a20f419788c511c6157c5e5890f035a20c418d851f150a2a3461e8aad10e601ec10282d58f7e037460a41ad918a06a4066811d009e06b40fa82d48f0f336c485477f80ea34645304375958a0dd23b5c385022a0144493450b8c9a1ab216acb2b067e24cc08b41ad8bb216444c68bcb067e0d04367804f00a2249c56b8c6705aa06b44ef44df8352) (q (ReplayFast.packedGroup 6 0x1a0426a89d704f2022c0468299052a0a3c1ee833510ce0c2c44d813d09ce075c196858707d60fb44c38d1113010a1603b868904720cbc202840708a21a0413c808d052a0a1419a88670616226c0a2815f02b2161a142c415119a1fdc03b823905be0adc41881a905090ade20a88cd0fee0b7c291858703360a16205802906a61b541c28b4b1735041e2a688cd0fee03545d0850509da141c41883af020e0adc33d8aad1792219c36a833305090ade5d08507106223341e986590d120cbc48583c90bb60adc13c827f06661a0434c8867150a18ac41e42b78a0a0ada083c0d5075e2e84283883109e613b41e986590a9a1fe434482390dc6101420383b10cfe087c49285b904fe0ccc4338ca5020e115c2c3849b18422f5c48285dd0d3116e630c86328763101c46686890d020f2413c82b6875f05dc63a42b79742140c27980d5095203ac08b81a1056d01de11c807705ee243a03bc239065e2e84276850705ee1c9438786710cf21c442a889a517be11d408787f9155a20c423b892508aa01dc1d78a52868313145064239847215cc19d833906ea0cbc1a086d30da21acc23a810f0b7231c45e388c111321fb411083b08b731c7c388870f0ce219e45e387ef155e23a42a985590f9e023c20a80910f490d0611c857306760ce41a08bc7118222643f6861904422fd45cd8b2d0f490d0611c83410ae72f1c42a434184720cbc1a04375978e23ea1a0c10f08ea31c45e382d111f61fbc47c87110e1e2abc37486710cf223a430a85530ab21f3c04784590bdd08e61a082390da61b44358855f065e00a42dc885d109a211c3ec8c6101aa0ca438888530a6625d4515822119de1b942b9874317361eac1ba45b9865e0ce419d82210ae50ec636986d1076115ce2b98435119a0ca4219457381aa1b4c3688505165d08e61a0823910ba282460e45058362102a11cc32f06720cec11c8721114613663fb88cd08890a1630c8ba11696140c1d842398abe269438885330c3208845fa86e9154200a411c8337117e0a145de8b2c8683141435886d10da616e419783411a1a13621a0c725134a1c3c33a83cf0ce21c442998bdf0abe21741a087b710b2115442789ed10960e6c26285f907e11366392832f0e2214cc4d28339067615cc26c8aa1050b22fc142463391461fdc4668aad082a2542301c0d516b917be4e889388a0b14142dcc32f121e216c1948721181e23bc2998aa08a0b0cbc39289a5021e11d43888533128a1bac37484ed0c2a14142b987da8a0b1c9438786710e2215445ef847713a214144d785fb155915ce009800b002a2a843c945058e4a1c442a8847713a214144d785fb1061141622a87250e1e19e43888551134a11dc4e88925135e01dc52983ad0bf6133a26cc09108ed135e662883c890b24942918934886710cc5c588be88ef1c94388870f0aa2321a222cbf507bb186411083b192a22e6c59643af899e0eb64e88a6c869313a44aa4285912a1fa44a8425f8a060d22037c2850f521d84011c25f04ba008c03743938c222d8a1bac08305161a6c34c83dd08990cde4518899066e22aa1b3c8fb151223c21b2cc5f134a23c21a0c85d0682214a1a4c6350ddd0d0647c89a4867f05f404b8352867b2fd45e889510a0618bc3774337912a0ca639089a485bb2dfc24042398fee1ffc3f68c65134a1fa2110c5031751085e1ca85a883fb0b7411c89be83df085c0f741dd88c221da089c2890dfd04162148ca081fb0eb423b403585c60b941098211141500a607e86c301fa1b0401a81fd005202d6087837905fd00d60fe88e3006a243c07e88cd114602d401486f906f2044c0828b4101aa157c397845b03ba20c4292858f0b0a066c299837d053e17f435586590cd21c120eec02903fa238c1bc86f901fa2d0401a890f016a1cbc22d823d01aa0414089890503520df419488f10442242c19b811501d6116c39781dd17b2151c25143378b2201340ee86150bfa29220eec29f139d041601480b503fa03f44718035121e044c197833710ce0de437c8b4103ba041441841dd8e5e0772082c18508b61cbc08783790296319c14f85fd0d5a2f6431d85110b0a04142c789950a8e13a42a583cf172e022c511432988d200a44f683a7169213b406a8b0d03fa00d448780fd119a1fdc05a83d303522e8c5b084f506fa03bc0798395088a219c194883d0c961fc2194c09b05421d52089c1fd11c6241401a890f01fa233445180b500521be41bc8b4101aa157c39784b111e211a408984df1062149433483810e02066c2998b20847b24140fc883d0bfa265a089c0fd03fa00d4487872f119a02d41e98029065e0cdc1a0833f10ce061441e81131062077618f8c5d187a2f620c2c72f0c960c7453d8d250dee29cc556411398ce2e8c15383930ea903f619486c5005207f407e88fb036a24141c0811303fa24544c6883d065203f447d832f066e28a443382811061044e0fe802911461fdc4668915131a20f419480fd11f61b3c05a810f06f212b44788a7514522b543758341067e20c443384ed151a0c6c11e8c2500f605b40b7813503ba024453f40fd81fa1b1419440fd865207f448a88cd0fee02d401486f906f224144c6883d0226217419e84df179620c40c2886707020dfc5828c7b036203f20c2c7f9151a0c6c6128a1b07620dd41cb411383fa00a43fb88cd120a) (ReplayFast.packedGroup 6 0x6160c288ec845708ac47b43ef88be273a1f4c4a309520fbc26983e90d5914161b8847689b32d5c1b48cb4885b10b4254449b82aa107437643ef89520fbc1e4442d905e128a11fc4550cea17ac62c87130d4625ec11f43498c2a18c463f89ae867b1fe419e85490aa2023c4e8846114a6133c1a485fd075a19c44d7842d1559114638c8717121d111649b88fa820f041c087847502a2035456d82d3004220f447d88f1036a2dac5c18ae908d20df404d80ef01e62c3460c4435845621ba219c6dd0dbe199220dcbbf11d100ae27c802a882f1edc5df8c9e8817216c5df88ee831306241b944078042233445187f7121e2e841c0837f09e6140c0d08b9a8217228c010838102160dfa1f9c7251531042e03b81a1119a042c48743eb8792008452a83eb108e1f64426884b10b2216c42980d5109e2e8458184f30a062e6c1bf43eb8042203c5df803f01e222fc44a88ef066f3304222415986ea0fac19b815887d7008442e880f01e20faa19bc02110ba0cdc40788f101d6153425884a287d7228c42e890f198213620acc3eb106232640ac43eb80420f764788337977e21720c2cbbf10b10566392868906f2121c2a683dd0336061419b854d090e1c9446989a510860db40ac43dd80422334451885d116a242c06a82d1023a01440278034876303d416c82e4807b00841c0837f034206c401e8926872716ac1d3874686cb19142f986a2866f0d942a687f9066d0d96010893711f600a41b243498bfa24aa19ecb21099e162219bc8430ce20a6c1b98925031e06146068aac847f10ac2c5422b804224da0c2c523164505663388bd4821708845fa8b9a80df20f41548c5e807b097c5fa841a80430084014806f14422462010c0210d7608fa010c22b030a06d40d881a901aa0084234815900ee08fc037832f119a228c41888fb0e361c4438785330aa200f4433833305a6331c3a9847d0f4e27045868b290a1a1ae426d830703ce24cc4e18ac2807b121c087831f152a042c01e422b830a06d4010823f11f6217438d82d1155d01fe38c8abc807b1fe4243847500e232941e782290456086c113803d063e0c741c9889b09d206441a4808f0ab6003419b8681080e01fc2bc86c112f224144f988b4807b224c01e86110d01061645188cd01aa0084234815900ee045c08e818510ce0ccc169838516ce11f404d89330ea62c3459486b90b36079c59784db060d061601080d5022e03ac301885d090e08fc1978ca50456089c0c2831f063a20c441e833d06cf235c487433d8ff21c64388870f0a660e4c602889b11f613a423b833797b226ba0c2cca5043601c4449830d007a243c19b8a7b0d021c5438789c70322061219bc83d07260aa45dd8ae30e1d061638d855a807b0c3444987190e221c3c2748191072606142ad4021847e0cbc01089a711e1008601081b511f50086478833d007a008216bc7f919121c442a9870f0ce22ab422c8bd9055f045c07583368043228c46687f7047e03541978029075e045c08e838504fe026c010875318760d4c48782d708da2aec4c98ac912161b742cb402181aa047408b83af055e0b4c1c288d701361d943a98c3b00422ca44b3800508da090430486b8855f00a421e8352807b0cf4197823f06620ce419d80d5022e03b4574810f08ea054408e803d00520e14466886701361d943a9896d0f8204c42a282850ade105c57e8831063e00f404d87630f561e3c18582350d820084482844f055e164c1cf83df0b510cf6197823f134e23ea19bc2ef0456089c356423f866e08fc0378c2a847f01bc19b8029047e0b445bb8a03155d08fe19d8339066200a419b806f11a21fec06a832f04d206d45c18ae916d60e14170809b0ec61d4c3d587c10a8a15bc20b833d1222235c11f433d8e3e0cf43874021836a03540148020867b19643448675089e24341ec83df0b850cde0378914865b112c2b842c78c220a5434042b788d611f2134c8f311fa0ca448a423f810e1e2c3b487bd0e9e1d6408e8ae90042151411f8b8d0002014a010c7690f7a2ba408e8b070a8a15bc5c68755004211fc35886b504d10a1627e814e80df00a4037891705ee00a403788ab11aa1ffc430833906761af41428908851f115435686150c9a109c4208b5903f22e0445c428581aa0cf40d8838504f3026c08e4239834206c45be41d7884621da037c06f047205c617b837482bf1164163850a828b2da40474107886a10ca037c23905ee01ba03bc48719b901be083846902b22e84283850309e6121c03b8239065e043c45187f7119a20c428283dd04fe0ccc433814500e202f4186831b107a18ac30c806e828b01dc0838469174213cc281850702b21fdc45188cd0a0a0f74199886702be09e434486810289057e13f8831119a228c1978601150a20f4315806e82b3060c67741459216041c24383cf0fee228c03b88cd0ff22e84279846901aa0cbc38a870f0a6615442bf857b19de0f7413c808f109e22d402f83f3073625d2083c10705ee08e2083c32f0abe0d9c478854d0ff223343fb8029066e01dc11c8107116a12c464081d7082219f4308815f088a05c419a88670616226c0ac814482bf1fe411c832f04fe0ccc433830b11360564633883082b3056409a815f0f8a023a0ebc54d00ee041c45a84b1047225bc64082850ff223343fb86890dc60cbc1bc810f155a))) (q (ReplayFast.packedGroup 6 0x13b455141b18042230c010821b004208f41808021036233d219ec631066f07e413241b183621afc0cd8021177e236455184ed0d7a291c46e41b183620684010832f06720dec19486bf11761f9446c876505a203d44b386bd11ba18c40fc82e704ba21ac0f1824285df008465d42eb8ff21c3c5ef84770ce20b3416bcca7135d0a3e35f88e0842f02d410b82698d7e00841bc8bfb0709085e05a8021042e086a11ec6bf1071086e35f8850842f008447c8cf5042e031406886bf0702008419783390676303c387832917be154432c88bb0fca224447088d90bf619e4338867512c21e0c46f8091039a0b344d785230e9e2d3c3228749115e23742ca85d91821085e1c08021065e0ca435f81e196ba23620c2c8e301d603d447884ab12e505c60fd8b5482bf086c1b782ee82b3312c0af414589f213bc23c82168217023c49282bf0efd041e25183e7095103be5468a9506160c342018245026a33ac45e407f840a01e461f892504da09dc12686530846148c43b858b0aa2023a02ac139158a2a544b2836b1161011e2a984a2807b0154102803a804300a401e8917008e1aec48c802105ee2182010c021101e03c401e8029122622ac46a87ff066d011e01e8029122e0bdc014803d0042011c49b88fe808f00f4014802110c22efc47a880f01d628bc2a7854709661af448487350fea08342fd8047100227441dd8875011e10bc230828f0d5a02a4215858e808f00a401e802110c22efc47a880f01d628bc2a384b3094a346c1e4403d807a011c03f802105ee042a03fc021007a078402388f108d201fc487803d122a228c46687f90fee0084085826701aa157c083836906e2219c04882d3118a11f44e18b0d028a1ae418285950b26136c49780ef02522c5c4e04145965210cc3ad81a900a60472083c71b11e211a43888533020e242c03888f101d6123a083c8f108d216442eb814480ff0084023803d02160bdc0108047007a042c13380d508ea043c48a88f10e32056447d84cd00fe219c1b48993079e05c203fc15911f6011c4788469007a245406a847d145a13b4418807f020d05c63fc87110e1e19e433889f713e603ac45a8c4b05de08a450683f9011e114c2ab8aac82b3011c478803d122a099c0ac8675196615245ec88c5120e22d20acc04711e200f4010810b04ce0f3c0ac41458e221c3c2998659028905663fc850508c2035446288b500be17f421f89748217311c1ee8bbf19d100f60238021178e00f40b8841a807b042c17b810b0e421af401e80d5008e0084205823d02b211a45df8c0317421f6c41484ed13e6212c26285ff0f2229340c282690b22196467b870f06d6219a134c021008e102c35e823d0c460f3c0c283eb0b22175c26285ff0b4a0e6c1f884410d2d056601088530fd222fc44a880f01e20cda085c03d008e042c478403d807a0dd45e3804700420bdc20d4145891e2b842df403d82b20bdc0ac86bd0e4a011c010823d04d200f42348bbf0fb60b5c33a85e71012172c495814485af1f6c39283cf030a164467b886706da26a423087db0bde18544fe8341109500f6023802110a61fd4106803d0cea2aca01ec04710a600840c2804700421a2445f88950fd200f2134c72501aa1c3c33a83cf04d22efc4f987db10960d0423b42698e4a1c3c33a81850b222f7c338841708aa1c442a88853117e1fac44a82d108ee02442f780350c2a07ec1d385aa847b23ac5df885682b31c9406a8047004211d408787f907ba23c42828469011611f427685071062073419e404782b2008402381e183c21aec22241e1926e23f2023c15904ce03540f0802106f2153411e804714d209a435d87f7119a228c48788b5073e177450c896b179e11ac2d1426985ee2452023c54d08ea10b4023826905da269a134c54d0abe121c48a88c904d229543908bea84cf099c35d8ac284cf31e448a423d8a9a043c623880f01d628bc17f422b811e26a449141e18d1205640f086bb0e3e1b2c46341e182b207843448021122a23ec22881b5045619d46658bd906fa0a7c2f586a484571fe40108159122a03540f0868908a223ec05a8c8901221b0448281b51146233423a810f1216164411583d308be08f408e8b8305ae0df40758369053e099c1f484350c2a1bc45ec82d30b5613ac1d3812500a60c143ad8b2884cf154c5ec89208457035447d8475021e134c1e484a501d627da0f0c6890e4a078435d84b3118d07862a68c99085a1c944d28193008e210c33c808f01d62cdc0f08b611061056623a810f02b208ac1ba8c7105ee00842b98bc7101e03c444c88c10fda0cda115c1590dc6008423a854d04561af41948a550e4212cc517819300961c34075829b011e099c53482ed101e215c42d884b0c460e7c2ee8ba5141108ae203815982b208ac1ba427b89461e74254422b84561c7c01085e70cea172c387820d05d61fd42b9422b8d1205c4010857304562f1c44c88c10fda00f63fa82130079056623a810f0e4a153464c8843134a19e421680eb03260564023808f0d7a29542598461079216342fc897b01520bb41fd89af0212109c00683be82b300843fb87f9119a228c06a81590352141c407808f10ba02441b488670daa0b4c182830302aa2d0c1be86ed025609ec302841d12a105663fc8725166e20c40ac850503c31fe4492848503c224d220dc41b10a9) (q (ReplayFast.packedGroup 6 0x28ba038c02111c61b0c03840878ca232ba038c087088a021c48a806f00e2008447188a3119a1fdc37c855f18be026c0cd81a90342059c418409b8702021e03780710042238c37c809b033606a40da883111f6317c0b98867010e245204dc915016a0b7c46687f70df202f447d809b019a14044c5838504fe25dc19f8aa8813701c41bc80bd0e7e1a2447d832f122a01bc05a88cd0fee096441880ef10ce0ccc19a80f311e206c406880c5131613fc2788385124e33b429987150cea242c04d89bd0236122467b40f380de02d40388379017a1cfc41880ef10ce245436a88fb0042238c45188cd0fee121c07980d1018a262c27f84f10d8a24145d3839508e633da079c07106f206c439f40bd80de01c405a82df0df2157c62f80bd02be23c43fb88cd114624545bc815901e60e1415282ad06a5057e05e802111c612ac2a684a301d62de20acc33513160e1428484f7173502f648a802111c6043c41888a3119a1fdc12c80bd11e206140af8174817b12ac36282d5120a10e44334071868202d401088e3114623343fb806f122a05644878071017a066c0d481a1036a20c447d816782e6219c16986d513160c141bf843b0dd102f603780b502b20e04038c02111c601c40cd81b511f606a4418817310ce245448780878daa05f4471407180e223c448a890f114623343fb825902ce021c087886702be0cbc3878659121e0084471821714f21844485889b017a329410686c517ce24120afc2451812057a10bc831019a1c3c575868082cf0cbc388807111e22454487802111c6228c46687f704b2059c0c2c867010f0ccc19a82d30daa262c1c282ad010e1864374878b177a11bc26d8cf7060e079c12041678ff226dc18d808b011230f40ba855a80e32454487807110620cbc38889a50a6623ec28083850ada1a4c3774071922a0084471832f121e228c46687f70e1e1c444d288fb00e2219c19a816682fb1b14504890482cf262c1c284ff09e22e6a038c7f9136e0a04542808b093201c43404159922a059c26f815882cf2454197806f016a05640d480cd0e2206c4299886702ce250447d41678ff2141426c84610c9a0aba0acc06f016a0084471810f106206140ac88fb036a059c1c041598a3e0b043fc81590a0a0734230893514d61c2c2a48a59155905665ef80ef0ff21c3c3888505042e19c42a88aad15a605620b3c06f016a20c40778867066a0ccc19786d50d12008447188cd0ff21fdc12c870f0e2219c433c81b10182085c47d86eb09da059c0be808e82cf155c0c8818b155a01ec0b342178e1e19e416085050a3e24942308bdf00ea059c05889e5143906c619a83330d1223343fb806f04b20e1413c8926830b008410b88fb036a06141c040ef86d203ba0c2c06f016a0cbc0778867066a0ccc010821711f61a2446687f90fee0964644817d8122249c5dd40ef8ff20c6c481864d01dd05d63fc892502e7147c546866680df01bc17b818480df0d040be88f1036220c40d4883d114623343fb818505be1be448a817502e601bc1c24175922a05f447881b1106206a441e88a3119a1fdc0c282df0df205cc47d83670042238c10d84bd116a0f3410f890b0ff214141668461069205d411c83371209087e10f8b9484731fe428285f5047a0bac2a484eb065e0da409288670daa0b4c1824173835208e40b98384847b118416685f518ae0b5a10dc7f90d8a141448282cd0c6207e410d8a0d19ae0f3a10dc8b5079a09943c3417589da05d45ab8c5710ce3114482417d836206141a08831035220f446b821b122a20c40d4883d119a1fdc16f86f918be14040668381070a0a9c150898b06a605f4554421b906206a441e88d710622454010890f042e23ec28088e3107a1b145238904842f121c47183d907be08fc1e44185830a1aec1a081858362061410d8021042e06a4134421b830a00844618185004208f40d88185051e00841b7821a851f008447c821704360a3c06681a900422d741f38cf50d7e326446c43e78d7e236c46c854d04f6303c075880e842f1afc4164185836200843fb88cd114620f442e8831122a06a4066821711f6061408b423f8cea1fe42a68ccb166e08fc55643df8a9a0fcc59b817487b330cc47142179776085c58c42ef84221d220b9c17307b108e649683e6836306c417b802111c61b0c0d8883d122a0bbc48281f90c62228c46687f705be1be411c81b517da24b44ef8bbb07021ba443586ef054e0a841a981830da613fc0bf87b10f5a046c2b783df089d08e641e89150c6208e41f4c92d10cd08e648a8301107a07e4318802111c623343fb82df0df20fa412e838504720dfa1f4c36911f620f43fc86f900de0aa4387890f0cea19e426c890b124a267c13288b482e718d431082d30daa0a9c15086eb09e205cc4a843d98c6a18845f681b5054e0a8429a856f0ad60e0427883530f6205fc3d6849302360f6422743e7977606d415382a107021ba45b283530d6233ba0d8c1b10d7606c41a0c02119a906c61a081b10042086a0d8c341004206c411e4375977610f443441b183620d041b7802111850dbe49b86bf004222ec3f28891042e2eea1a0c1b1036a1fdc46688a3107a217448a8bbb0702085e15388688363085c05a819b004206c4433821b004233d4010823d0042230c35f86d505b20cc401086bd11ba18c416186ed11b2) (ReplayFast.packedGroup 6 0x1236005897c811f002c047401d80160072244c5070ddd12160668b7288f317f422f87dc858f19e41b0871284d316cc13442658b660b1a10bc21704c911de5e6826488e71dbc132446f93b20992228c5b319f9113e60d8264888b12ec132444399b6099221fc5e304c910ee4a68264886b24a41324433991e0992217ca1704c90f461e88264885b129c132442993660992211c5d104c910764368264883716cc3ce441797660992209ca0f04c9102e4e48264880f21d41324403901209921f9ca3104c90eee1dd8264853b0a7413243ed947a09921f5ca7104c90f9e4c78264843b087413243df8b8e099210cc21904c90f2e1e5826487b319dc13243cf8cfe09921e4c67b04c90ed6337826486eb17ac132436f8bca09921b3c5f104c90d5e2f6826486a717a413240498b6601221a4c5b30d01088e2d982228683174c132433f8b9a099219bc5cb04c90cd62e782648667172413243298cea0992183c5b30d090bae2d983ce85af16cc34342d58b660f2215bc5df04c900562f38264802700a403784128017002c4008029056e1f8a005c7f9002a002c00982b70f6a01bc17e87d6856f0bec3fc42af8c721a8a152c2bd07190a3e27982b68353006c12b40bb817606a202dc05b02450a0627d898a84f705c43d1427992fa32b2132c265110e0bec485426988be022c2fe86ab17d20fba132c90b0d7e237c010881f05fa242a11fc6d309e21b9a11ec6db12a508e6078819d022d08c627d8a46843f1bac26886e8843706ac1da42178bd219bc35241018202048a0f0c5dd03bb00e444541b590d6097c5fa87a28103127c4eb8553010106c62fb8d06835313a450241a1806610a41df417f81fe129207dc2e705c605fc07d419f84620fc20c2c6190f2a1b344a88b9b10690606010806f11ce1afc48b417d8db61f0a0bac2930c25007e3958717003d05ce36a86b8807322244b185fb0d9600e20b3c0cd0d21015624b83cc808f034c5554039901600e4023888310f21afc35d86bd10fe223444280d509f627ba023c03910f2202c44486bf0d761af443f888d110a011c1e683c907760e7c06a81670fc6120c2768507105605d4492849d0b11011e17b884505a20e7c40580d5111a157c3f0887b13e6220425280eb0906203c08b82e70232141c1d7828701322bfa01cc6bf05ee22240238167108a21fc40580d508b61f8c35e805511022cc40b9889d007227442a78a2f030e163201cc6ab0d5a2ffc007803904660a6411141739112059c06a86bd110a221c2c8805511021aec446845b0fc605cc1f8804d00be08bc1e086ab0cb217145e080eb05c209ec0be8533111e1b3c382405588b603d44ba839b07e20f0452740478d7e0bdc405888310fe007c0c281670d76223444486bd03021f8c422819f0ce219e402389d1011e117c50683ef07f60f3c5ff8427001a0154008404782ce22240238ab908a60fe41e78559176e128a023c1670aae1c441978193008e2efc440419f81aa059c44487e30e1e1c340cb89d10d4a185454b41858d7622344448a310796284444041819112060435f801f04522f320c0c05f02ce220c026880b11121f8c35f86bb10fe007c44680d5142222040be80eb023105f613d84a50ab20fb4658417591120e7c1e981670fc612cc25184a50a9e0f241dd8925011e118465b848282e713142fc8b58803f007c447416791121cdc38f8bf90d7e007a0afc62b0ddd056622f86aa825f0d5c549411b8d321a74330843082231e541bf8381033e2e6a085c06f104503ce01488e70042209a077c40508221952068c4050822195a021c48f091a03e402140c58dfa1c0c13f8b86817b17d464e409b8302203a03fc33905420dfa038c6450d5901be03886bb007901560848046807b01c435f803c809716ec34b403d807a0bdc038403d80fe0304010807100de043c428804b11b22f74416803d10ce0cc45df403d8df20084546831b007a066c0da88db12b6015457b836b06da1ecc0058205021500f618d8a8d0042239446c88910fca1be404d871f12b60e04470832f06722a543d9820500f230fc01e8961026a05b427685710ad6186422584430a6900f603c820500420c6c47282bf0eda00f430a813d02da02d627686ee8137008404d838080ab0154388409b86362a341978c0f152a1ecc03c8055013633642ad409b951630c202aca8d06362a543d9820500f230fc5ef8551007a2582025c02110a201fc038806f05a2012c433833107020444172404b8042043c0608bdd105a012c46d805501360cbc49b409b86362a3454a87b300f202d4364809a816b252c084818702c9026e546831b152a1ecc1028079187e011c01e8ca312c100f603c820500790156010810f01822f74416804b11b624dc18d8a8d065e303c54a85530ab21ecc1028079187e258401ec2bf0eda00f453084270fa5012e18d8a8d14aa1534194804b11a60dac1b6810b00aa04ba03fc07105ee00844728851013601fc0da81e080ff01bc01088e510a2026c46c80f516e2219c5df832f0df2236c4ad8bdf181e154405a8021033606a4416831b151a2a543d9800b040a01e461f8961057e29840ee876d00fe193c3e940b58042078204dc0710042214444887e51176026c0da8bbb07020cbc43483750122238438f87110e1e156433c89608137214437c88db12b61534607880f01d6))))) (q (q (q (ReplayFast.packedGroup 6 0x6841fd47c586ea1aaa3e1c5c70e550b1e39382c70e6a162a3e0c5c907d5147629985390a3a12f42df845b0b09107e1b3841e8f7b17242c347b9907a0bec3de87b9106d1ef640282fd10791ee6014806f108111463988450875b117c1d647b78956127a3d9c54709d506360c684ea8f630bd43d6c8230f5a222a3d5c2f510461eac3d6c02900de245a3d5c2f111151cbe2fe872e88ef1524288858a868311dc1948353079a0d023d4c66917711cbe03084c70e5d1e9e4ac893b11691e962e3890e86e307440e1808e83131c343888371094a0a6c0c447a388ba093a3d0c45d0b1d1e7e15382a10c6d16d610685d50cb216d419b442d898a10b43cec20d0f3703ac50f4793897a1e4622d858e8f1f171c6284099813218123c3c5cd0b151e0e0a0830e814311c407b848e80870284234847b07aa010a050c56b0142159a3b5c66f15610d46318876a850f171c4af411985c20a1c06682390232045c04c83508eff115403141c583aa071404783d9043a10ea3bbc48d07191dbe03a84f68edb13ec06a8a648ed707e44ef40c78c12031c32b47698a9a1d96259849e8ba317e42e84763841a0cda39bc671166e154439b4761839a023a3adc0eb07cd1d660d68b748eab123418547538a9215e2201c5790806156a2a7c1c50a9e093a134c2cd04d11d3e2fe89ba8e9b17f41658a128e87024401a44218b121084127473f825204ac372473d879a0cca39dc2c1139d07ae0f582728e7312c42c24737856a1aa239ac1c503aa023a399c5fd0d49002e18c8c4f0a5e0944005472f88b60fe2396c4610d511cae2fe85d08e53017c119472593ba16aa2f4c45b06a612c41e585cd0bd2163c1fc835f005917362e381d5038a1732061c1290186053a390c1a30ce91c6e3cd87bc855f0ed415743a987521e5c31c424b8496190413747018a9a172459b46ff8e9218da13dc2d3164a27ec161860317860d0c04c867e807b00f413d421f807a087a0dac03d03691b9e01e8af4818b00f40624185807a0612088c03d0221051601e8144835b00f40d646e5807a24ba01ac03d006905e601e81788db300f45cf46cb807a249a364c03d153d1ace01e8b86872b00f41ca46a7807a2942351c03d107d196e01e865a8d3b00f45d34697807a2b22349c03d17c91a4601e8b1c8d0f00f45c7453b807a14ea342c03d10d105ee01e817a86a300f41a84681807a2d6a1a2c03d068919fe01e8afe8cf700f44a84677807a2be233ac03d165d0ffe01e83fe8cdf00f43a64669807a1ec2333c03d0f51199601e87528cc300f43b44657807a1d92329c03d0ec518e601e87a28c6f00f43a74633807a2852304c03d14150ba601e82e88c0b00f43aa45f198d6238a2f7c4550b1d174e2b885d2803f1cb400f45ed8a9a12d424f415f89f6057a2f5c45d03aa093a2f4c3cb09620fc22f3c51b0b1d1796230849c8bc70f2c43845df8b1202b42c245d38a421bda2e8c45b0d59107e10c84c487ef0fe41fb841f0021173e2c2858f031607542e6c08f09320f6435545cb898e074c2c741e5868e07921d6c089075915ee25c857a86cb114c1b242c78e4e0b1a2afc5f514f9134e2af84d2899b157c26641d98abe07620edc55f03b514be2af852e8a5b157c296458d8abe1cfa231c55f08c5119e2af84668abb157c2ae455b8abe156a127c58d049d162e2c5824e8b13162412745858b0a093a2c7c58f049d07460e8824e83ab075412741c18382093a0e1c1c3049d07160e2824e8a8f151c12745138a26093a288c511049d143e287824e83a7074c12744ab8956093a25ac4b5049d12c6258824e898f131c12745818b02093a22bc457049d1186230824e88bb1174127445b88b6093a2bac575049d153e2a7824e8aa31544127454b8a96093a2a4c549049d15362a6824e8aef15dc127445588aa093a28dc51b049d148e291824e8a43148412745c98e4a093a28fc51f049d07260e4824e839b073412745258a4a093a2e3c73b049d160e2c1824e897f12fc127451d8a3a093a2dfc72f049d16ee38d824e8b731ce412745b38e52093a259c4b3049d073e0e7824e8b471c8412745718e66093a25ec4bd049d14d61da89da898b0f2c19a403d807a2332239c4c5049d00f623986e305fa0bec409887b005200f446a44738d762342051c5710ad6028c29a43af868e11ca15fc3af17e509ee13d863685630afc158808e825f0c540974009801219aa2cdc24d0c7e09d20a6c065029905ce16c8172884b109421083fa8b2f035c600457f9722023a127c8fb049e15fc17e881a849f093c47d458786521c3a2bfc02900de23fa2bdc3cb02fd15e6194870c8ae70dd419f44ad895a0f9a2b6c3c10b7914361da86128a170dd439882cb0c760ed43524215880226e410a80ed161514163448b1306520dd4057c70f0e1a1a940578197094a0a341b88372832704240c3c193030e0e3227bc48d061909e6048808e849f0bec441424985f60bf44448821005201bc48941ef849e07ba00bc01704922a3455a411382261fd2005c00b04f108ae005822a89bf002c2f743ad80160eb221fc00b087d080e005820289b3002c4e844d180161f9a159c00b05650e5e0058396881b002c20644bb80162602207c00b081d0d76005835c894f002c4bd437180160dc2252c00b13511276005899a856b002c15a449980161e7a24bc00b1331) (q (ReplayFast.packedGroup 6 0x1afc40b80150152170430a89fd10a102ae34482fb00721aec35f83f3021201bc40b84fb0152170438f85fb002a02bc30a8aa513fa1f1a00ac68905f600e408486bb0d7e0fcc38f8329002a02bc30a806f023d02a605486bb015502a617e80a908a6117c34482fb00721c7c3c484a5020d02ae17e82fb0d7e1a240558038820f2a0c3878711002619e42ab808e81530bf434482fb00721aec05488670d7e02ae08483f30daa01bc5d78816815308c435d80a90bf21afc34482fb00721c7c252822b15061c442ab82fd07e6004c05586ad0c8a1654083810881571c7c05484a50b0e08ac388855905d60bf434482fb00721afc1f386bb0bf2042403780ab045e0fd2055c39b015508c605485f90d7e1a2417d80390e3e08c431e86470c960ad4252822b0b0e1c442ab85590026004417584c917fe0fc215ac2fd10ce0bec35d82310c2a1afc3448039125a0fca118c71f0e7502a635d86bf0152132417d805f0d1200e425b84c1011217e4084871f04620ad41f5841b07ea0e6c03780aa84631a2417d803902121afc05484c907e60bb42ca8107820e08c440b43f3904a008447242ed8e3e022426f80a90212132435f86150c86041c412811f946e205a083c68905f601bc01c40ab904a28cc40b40a980be1c7c0548711065e04242fc80890d7a1aec1f986bf0d120bec01c83f907f60bac08382ed09960fec04486ad08062ffc08f87fc81531c7c35e85f90d7e10cc05480ab0af20fec35586ad0aa62ffc2138671002110ce2fc86bd0d7e0b3402f84038f9a02c21f9c32908260fac219840301a20ad2084c2fb0e3e0fcc2fc847308b626ec3b481090a9a15242bc858f059a284a2bcc0a901560fe417583ea82131c7c17d83f308e6116c2fc89bb0ed2022417e86bd0d7e15e4388824f094e02a42e883f907f62ffc1758107001a0bb40844769811e15440c4824e8b83204401088ae87470e8c30943f38d120bec01c806f12920fcc34482fb007201bc3b482fd17dd0e8e123808e80130f0c16885910df207e42d483a30b820b942de8211042603dc00447698d120bec01c806f05aa1ee417e876910311ee623a82fb0e3e1ee417e88518d7a16523dcc5d90f711fc606b828a8f8f1af46394759819a2d7232dc00f04ae09c2009c01b002516b642288510042201a2cac75911b911b61d3865a828b2bb42d6896b0b5218940a2859508d9034e1d380d312d5004e00c801100261f1a3dcc59104151d663ac8884862b0c543dc425984b21fc2077c25901dd1cde39b87b88e771cec3dc41eb83d61ee2125c24b0f71166e2cd87b8802f005c3dc42b185621ee21f6c3ed0f71111622287b8886b10d43dc42a5854a1ee220ec41d0f7104be09787b881a309640684859951e1ee205ec0bd0f71215e61f87b8810f021c3dc455f8abe1ee242acbf70f71130e26187b890a729dc3dc484d951a1ee2204c4090f71212e63487b8828709640a14847953a1ee2421c25916c5080e10187b890832d443dc47d18fa21ee241fc8a90f710ace15987b8907b2afc3dc483994861ee215ac2b50f7120de4f187b8906b265c3dc465592d21ee203ac0750f7101ce03987b8848f091c3dc426b84d61ee2126c24d0f71190632087b88c7f18fc3dc465184b2195203cc0790f710c9e19387b8857b0af43dc425584b20952129c25904a509d613a87b884e309c43dc427384e61ee203dc07b0f71193e32787b88c9b19443dc426f84de1ee213bc2770f710cae12c832a8c7b18f43dc464b8c9a1ee21a4c64b0f710c7618e87b8840b08143dc41ff83fe1ee2160c2c10f710c8619087b886370c6c3dc42498492243a1a1c32f0e8612320cec29b0691060e23480cf16ba2efc5e181a7033a0d0c553860482f305e40c187a88fff11a427d87fe8517141c2414245848a1ee2144c28905161fd204dc183013509b613687b8905f0b6435c482d8a8e16222e6c45b06a61732396c63b0ce2184c59b870f0526154404784d90e5920a62e4854d0e25207e2fd80290d5a1c7c41346478c8e1ee2107c343041e1fd240ec3c116a5017622f805d07f51f5e22d87d68f070d643c1481b8b96139412748139452262c27888128b97116c2e548158a221dbe2908aac862b0c540e78513027a1dbc0b5481385a21b3c1a3898b125a26e427f817a8733006c008801907311e764c588668eb3008440e421f90d6087c36987590a7513061e987a709820f9e40c802111b10d5e25b83cb06ae0f9c3ce83348a7314e45504207840e1ee2404c45b0b9216123ebc371049d1ade16c8347137d170e54087b88b83170c2e08659163e1ada105c3c30416213a162c2c50f710fce38f832907e61f5c3864805862a1ee2400c4690fff0e7c23d47378c7a1cda3fdc5010ddd1fe61b5830a851b0a3438747f1948a094c148833686470c8c3dc465b8b220e7c1d2865a836f1d2407c8636834b06940db86568eff13bc23d446d88f611b423586e48e7f1b6c18281fd0e7d1d860e0876081cf116c3bf402f805e039a3f7c6bb11c51fb607a87eb866a083450f47e98f5621721d7c6db075d1f9e302834d0069156e16c83470db60c14573823c832313a40c8855a8e671a2441d87328fcb247410983390d6d1f8e19d82e4865b06dc19647dd8ae21bda3edc68b09451f5e2a683cc8fa708341e6848701f51f3e36886d30c710b6e16d8b988f9b) (ReplayFast.packedGroup 6 0x244878bd7125a219c08481f912360aa452385e10e4a0cec19c83850da61b4420c867b012a098a084c88b0af60614004890f02161b8c2ce8bd70fee228c37784ed02120444143410986360724118402786060c14120812b0a3d002606980130af60614013818900121c0425a854d155a1154127858506e210ac33c86a9094e20a2004c0130fd2004c0c4810905d6002439788b480130424013801300122ab422a88f101a601bc48a833d0c9617641e185910b7a196416086a88213004c2bd818502121fd410683408213004c2bd8185065e1ef2004c0130af606140698671166e154426c800906ea11fc39e400981a6004c2bd818515060cbc59b85510fee0624478810910ba1804451868905d61cbc45a85d900121cdc31e846102ea023a084c0130f61009e009857b030a222c2a480270212208c01088e30a1e12f4404410988b6004c2bd818501a61524263874f0fad009e009857b030a034c01388e3031212fc084418980261eb2084c50f0311034e00986890b8e15ec62f4027802622d4013882301a6061417c857a81a7004c45a802710461d4c16a85d90b2217b410588f0804f0e7c26a801300de24543fb88a30212008406a888b0f562174168811f050e073c18a88410a260c84433832f0daa2c9418287f506060214092812d03c605ac3bc874900ca05c4027802680df004c037818501a614440c788670ab61fa20c7c5bf01a614440c783190dee185423b845b107a004c360890503f201bc12889cd06321754165826917b6114414a875484a316fc0698511031e0c6437b861508ee116c361801311c6094401b86c10b9a17a42c588f10a6613a4550835510b911de0698511031e094400986c30be220f4360890503f2238c45a839f082b2f3c1fb85aa858f0f64352428d86321dda133c5470e71094617c818e83a3152c4a3418f80de0614009857a81a701bc0c280130af616fc00980d30baa2f64165818f0d5a22d422a8aad19be142a069c0d304a2074414341758ce605d2128c5bf0a4a0c9462741d181a6074443383190c7616fc12887350dee13b437182670d86004c47188a306f21eac42e850b12c61e3c16880370e960d0a0e8c0d30c761b0c00988e300de0614371826703a207c40fc87ab06460b1442e826f046a1ada0e8c0d7002616fc56e88b5031f0b2c39540d38b7e004c5ec8aad0a42307c360883d050e24140fc80d303a6172c2f788b5097e238c06b8adc81a7004c2df85210d8224142e9831910ce0b4c41e81f9183e0a1c20a87f7114601bc0c28037031e1b0c47180d30e7e0d1c3f4418f8b26187c2d3406f8026063c037854917b101be0e8806f0b7e0b1c2f2871083a3063c009851117b106e60098aac831f01bc17c806f0d8616fc146818f0e6a06e416381d10aa212643e141b9851a16fc037818f0e6a11dc0dc80130edd0a360378461093a16fc38885510afd074600982c70b1e1534267418f85762a1a037c5bf0026063c24481d10a4211542f7828d06e200dc037888a851b19e414686a883a306e40098aad031e16fc0e841898a920622244c18f0b7e004c5ec81d18a9214440c4c5890bbe06220c7c1b90026063c2a481d10c922ab20e8c0130d86074401b84890042238a0e8c505031e153400988f100261b0c471818f098e14cc42788b4831f06e42df801303a2115423085810e221c3433c808f031e13ac55641d183a21226009888a83a312242df81b9002617e4010803703a2162c23b876e8bf3004c66a44898372004c40a85bf0312162a0dcc5bf0e59020e04181779042004c4114083904a0aa4406837f070a05dc315847500521864377822117ea122433783ff09f61e043e481b90106309c3368c1310a2208a2e8c0d5145516b6158820504d916561ba83368b0f081442b457b8052222a2bcc48d061d11fe22d87c088171d4c0c243f78d6a167c23f43eb897201842fe840b07960fac04083f68aaf11e4047451f87fe1e2a26fc1c9050d130e009824881c303841434185922e130c513411199821b340c2833b0221132619082868987130c56788268987008448b82fb111d13061cf8bce896f06cc432811c894b1444416445984022612219c84d050d109e25c83ea883f2dbc31b441b8a3e0a1a201c4bd0b9a1e421f9c1cf050d0a26402830c84ff0a2434c827d04fe1fd2125c5fd02b1089e125822710b10fae1b38061083e15ec25d42ed8dba212215ac5c70b950a1e143883085170a6c1b8428785fa0bec401882b00de00a44194231909a32fc51f84c2845f163c2c58547099d08ae1da828680e31154038421f8b8e12ac28785470b121cd424f82d50775047e06a828a815f0d1c433401385fa004c34482fb015e00e2084c631073e07e45bf8a1881f3035413d40f38d3a30b43e740af8d7e03ca055c0f90fc502a6353821e802b0e7c3f8401385fa02a400a82d50d120bec01c81090d761afc1f9871f00de205c27d80af01562cdc08f8711065e0db4252836909b216b4009881f0c2a1bba009c2d108b2004c64180eb05c9047e35f868905f600e403788170d76042408383f281571a2417d803900de02bc35d86bf07e6042440b80ab020f0a0443340af8d7e205c34482fb0072042435d83f3015217041f386bd0ffe1652055c0ab0ce202bc34482fb00721c7c2a98559002608ac22c84de815f1a2417d803900de))) (q (ReplayFast.packedGroup 6 0x101c256c5e5003107b62e4873106a614d40f68407095907b61a981ed07be11dc646801a8a6b17241a983330b921cc41da84ad8bca006a148c6c30b921cc41a984ad0522101c2f7429186a61cc429a845f08a600441da863b08ee002c352829104a60b1229ac3530e6214d42f180108bdf00442f2c4530bc719242e644ad80261efa239c4ad08e6178a2e4c6c30b92179400987310d8201bc48288e30bda27d42f445ed8026238c1cf841505f217c220ac34903f2185420a45e9864a062437b45e58d120f522e4c50b0b9117361ba89ea8b931a241ea801311c6004c360890500262ab403787310c9227d4192852b0ded16fe27684fd0ae70c9437b415986a6056200fc01f11151346194857288f312ac13484a286d30c44274858b014e20e42d684d081df14442bd83190dee03bc105c10904150bfe1b6801306d6023c1b4845f04960fbc41a83290c2a190c48281f90b22017c22f82ff0b560e6c23c83fb0b0f12e4175456d80ea05aa2aec53301d610a22a4c2130cfd11ce0ca855c803f007c1abc6bf067d0a4e32c855a84f719642ac41e18272215201cc56d0941007e01c86bd110a007c43c839f03c2258c40580d50d7622343118bce83b3189c5e741d1838e023a00fc983003e0bf45e3880a803f007c17b88448383017c22e80750161007e35d888d0d7a221401c8bcb0d760b7c0ec801f03a2218c01c86bd110a2234311847300261f8463182fd1016035413d8c43110213b41ab8269033a07042a4857c803f00e435e88850d762234311801f0a0e0bf440585d1138a25c444082690d5e0d5c2e4857d0bae20720ecc0390d7a22142ff8c1306ae220417e880b0b7e1fb20e8c31b0b0e0c34188829303a21f4403d852303b205aa0e8c51309d6074463e82348b0f0c6c09a8139027a0ac400b87b500b201e42c3808f039a1174058401f88ea007c6318b4d1119172e03d8276833b15f40ce85648b9309a43b245bf87820f2c48f88808b7715440474199826a06622d9c31b026a0c320e0c5890bbe070404745a389b21f7a297c3750665125e28b855a83b3073424b414b829607620edc14b03b50cae0a5852e850f052c195407d829601f20a3c14b028d03960a580e482cb0594143416b82d60a1a0b6c16d050d05a60b48286864f0c9c14341c183820a1a0e6c1cd050d149629282868a47148c14345138a260a1a0dec1bd050d06fe0df828680eb01d4143416182c20a1a0b1c163050d01e603c828681bf037c14340e381c60a1a0e5c1cb050d071e0e38286863f0c7c1434317862e0a1a192c325050d036e06d828681bb0374143407b80f60a1a294c529050d14ae2958286827b04f4143415b82b60a1a0aec15d050d04de09b8286826b04d4143413382660a1a0abc157050d04ee09d8286827304e414343778df20dda2aec6f90ab90c1e37c830685af1be416b457f8df21a0a0c2c715030915f638681848acb1c440c2455b8e1e06122acc713030915462a881848aa716cc0c2454d8b4606121e4c3c90309152633e818486d70dac0c2436d86da06121b1c36303090d861b081848a43154c0c2451f8ab206121e7c3cf03090d6e1ad81848a331c240c245178cf20612286c67103090ca619481848a0b1c2c0c244db8e0e06121b4c3690309133e3938184897f1c640c244a78e3a061224ec7170309126e391818484f7008413d400b801601ba07cc02101f1122e2e38786844f07fc113402389fa008a201c2d9080508c636e823087530e3c1d44489898e1f5a166c46b0efd092e166824a856f0b2c3e142af856e0aba05ec2c101790fbe16683ee88ff004c66740fd8be603f223dc013199911de31d850c836308240d8445180262f6221ec2fb067d107e009857c867f0cfc43f40a999820604154891b04c60e1419d809501521a8a20cc2d106621b544c589ad125a0b9426d862902f5044628380d713120e3c088400385a2278400143fd9982107a1eac8b5002622ca1c8c761050d0cb6284849a86271fdc00987f284b72a6c0c242358a9206120f3c4410ad1074e4518013113d064619f8043804200da020c5bb030900fe24583908047033c0d58154800b034c263845b03a6206a001c0050662000a002c01312360922001c01304920aa419f803f070a0ce419d843d0c6e02a44f886650cae1d7c01188670052000c00281f715761d22002c339067610f415489f1070a199432b875f0046259c4d0800501b2009424140058cae259c4d080410d0e0ff4121400386720cec31b87710f2e0b4415489f1065e06140108001000a07cc020823503c608ec0f38313143e03ec68184870d72064423d8003161e1c541ea80430cb22f9c1d5404184ba096c3168686804713e434b85650c361a6c3038022807f228c009889f0d76057c4534007807e010450f87d88007001c00184dd0dc2198433784f90659100e19882e280e702241588073040a09da1a0c34103090bbe177863684fb2784171827d03490d56024827086370c6c1434341848a1fe219fc181102e0bf4471418180520602190c24d0c250c562e48184859f1b541698afa84d315340c24251945a27d43d3416f82de0a1a127c3d9052e0cfa118c61f182d082e402830a839f12c42a3824e8393117c167418f8b8e100a0c4c519050d05d628b828682170ed421a4109848a1cd415240098dc61fdc451859d1116) (q (ReplayFast.packedGroup 6 0x8401b86bb00de092402083bf009612d40c3828b012b205460983c8809702dc00f833f0d761eac42e803900de092447887f711460aa41df8627004200dc0fc8c1305a202ac12e8263156e22d4025806b00d2025419782e305ca0a0c0f180f70dfd025602085650ab615441b8404b806e0ef44338991046e02543514039816e007c19f83bf004200dc35d806f0492010417a885d009609a425a81870aca0a2c32c832f102a203c1e480eb0b22175c01c404b804200dc17a82210d7621743fb88a301ae01bc12488f113e622d402581c282a70b442c886b916e20bb420186df01ee0844372404b85a211a42c886b90bae1f94055885f0096199426e853080970b4423485910d72175c3f280ab01ae27cc42f86650ca618dc3d7875d0096185c312867b09ea138c0a989010901012e2eb859108d2169c2d28171074a03dc22684950096287a0e1c4c70d7601041b382f70afa0dc41e481c3102a162217bc85d05a201042a883710ab60cbc3b182e2844301bc02083270a4a1bdc320864d0d762ab411a84eb027a04dc2be8565033a0f3c1b941cd86521f1205bc01f077e02dc1f8833f0042208c17b833f00420d040bb8623104612cc2a687d504d2201c496811110ce08840c385df039a144c29185c1198627f41e443f188be0efa1f3c45b07e21caa004c7ab001102de22f80b705ee1eaa05bc3e7067e008440387d5101a0d040bb8623125a044405b85dd0856277a22fc2f508bd096618d82588013002448a445f88be0bf448a445f85fa0026004885c839b07343d142978ab60f4414b8372844309a40c382210ac9110e361833e886b0ca421a43df8a9a317a0cac6c303290dc626383cf07920dc404788150f410f1e2868186811b02341ef428b808209a40c38589051615921a0c03710490a6e18d886684b30d0412c808e84ab09641a0825502dd088614d836d011d02de1688469078e07d40fd80ab17ea088430c866f0dca1dec06580f7016d0f1e234862305a2277c39285d7074a167c35c80ab0da61b443e787a90f320f1c5c5442b873e188c40080850a0605c43e786e8881727c458c82a70d0910161b5849687e303442c243df8aa212220dcc2cb06ea154c0dc43d9838e06f4047831b06810f360e581bf0682023a1dfc905077e06044d143bf85f622121dec52500820c7c37b84df00de131c2c4858f0aa22c4422e8651011e0dac30743b58c1a104a12bc13d04ae0cd21ccc64d0b950cd609e856d02d61234135830e851b04f419a8257839613da044c56504520e3202fc511057a04bc39a82a5051a2b041b4845d00be0222007c00f04ae16b21afc35b0ab50d4e09f8564866b04bc09e856d0269091e162884704de09dc123816102c6057403a8079011e0e34533840e858f14942b942bb8a5201ec0b7413589ee04d404741b986521aac23081b884f714cc13d42918396023a12cc36d0b65095603a808e80fb0cbc2ad403184e609bc018807c84a715442b241b9827e06e2114c551003908661348564842f143430941e7849224142ee88b4839f0ca42ad41c98666061c1e641b98652133c2ad41958d7e24520c6c41b09560fcc1de816e830f09a42be415984d21eda068c06f0026245430a80b4800b01bc00989150b8e1854276868908b6034423d85f30d8a1394273800511c605dc62185d110ce23c425881cf0bd6153c39a848d0932297435540d180de004c48a845b0b8e1854276868902b2139c28780d1000a238c0bb8c430ba2219c47888050962073c2a78735071231342d14159802610ac556860d021904fe1b18361011d04362fe845b0b8e255a058c315081604fa044c26b0161002e39880890652156c1b1849906c2023c0ac857d001614841e6852e81131cc42e4835301120434379895e827f0e64199410d81120c942e4806f002604341e586c3039104360f383d90b92117c0478453076a0224192806f002604fc00886c3021a15540e4410d830e0f642e481e708be023c22983b5027e00440c686c301120c940378013021906360ca818c827f061c0f383d90b92117c0478453076a022419286c3042e06e400c813f09d6065405f41b98b920d4c1da81e708a606e420682190669085e17c80e483cf079c379808883cf1cc42e64187811217241a987310dea079c0c385cc83cf0aec1634187888201bc2e481870a2a11cc293808909da0c8c18c81e704a611dc64f851d0acd079e0c385150a4e142c00d41878112004c27683250b920d4c0378689030e0f2c10b84b902ee238c0d580cd023a013408b848301d60e6c21483f50a66079a10bca5706be0caa0f6cae507e9061e044832500de004c0e440898b9202241e583c100261b0c0c3806e8327104404682550f05061e4718ce111e1022617c85c906a60cd411486c3002601bc2e483530e621b0400584050666022434f802d099a0cd420883491086110c165820d07ea2ffc0068193095213a418887e90802219a044c5c906a61b0c005833308860f6439886c1002601bc2f486f709ca0224086c4a9039100b61f8802d07f1022616581ed0112061c047408981120be408641ed8596101452b84b90326003408183bf0aad07264718a2d11e1002e2e483530e6207b4148800b08de12b2005c1ed0d8617241a987310a6a0f7c64683990c7611dc0e4821700160964162453583da0a442e483530e62) (ReplayFast.packedGroup 6 0x524478895901fe298c09184db0316071c1d1414988d204044e187510d2d0036006807902de05b40de8148828b002435d83bf11461fdc05a88670662100c1088cc109da040209dc1ff10b104de03c820504ea09dc30882b10a3e15f2080c74b15761d1411440df8bae33042c8839f010a16a40fd87510e8a1a5c0d28a00816b0c9c21980b50197078420740b580f2081441b4095864e025201dc03d0d8600ea01fc521085100ee01e801f03220cfc01e8327003e002435d80b510ce00ec201820d0196332437b803f06ce0cdc1e784db01be01d403d808f155a04dc27540df90ce0cc426581ea807f0efc34488b503ce00fc1cf86171671032e0048403041a18041e483d1084600fe3fb88a30d120efc45a81e7073e021401f84ef09f218e40b88add0b5203641ca403f866200fa01dc01f007a1aec05a886706621fdc19f832705be002434483bf0c2a1934320808719921354065848708d200ec06f813b116a079c08040df85a211a44e187f71146030406d8b7108fa077c07b84f901bd04ee1b380610c82332404380b5064e070c1588145088a1efc09d829702d20f3c0e841c3837a04dc0b4414586ce018415884450f7e04ec0b4816d09d6071c135851909b60a74047410193860cc41cf803f010a13e40a240df85da1b9201dc0df00f2015c102816f007606f41dc87f505620d9c49e40cb89aa219c3448009077e23c429084eb026e040421381e70195040606f8100819723c419887f7084e22d41cf803f09f22f3c1cf80d9019605161ca85a4820301e402b82050b5a003c01d89e7052a108c1dc40b5864e10cc05a8cc901e7025406dc0df01b61efa070c1c7037a023a064c4b9020102d632080a0807b007c0c0803d186a2452020c39f059a1b9c0b88add01b2051201fc447073e0e0c1fe880f07c2159c3cc803e807b007c00483bf008200f2051c07504b100f612484c302ee074c18987e905a200f419f80a30c2a18743178b6f175a199c334853b0efa082c1c083310d0a219c04b80b50a0203244bb40b5838614a40ba8aad0a1a0c82051c6ef02ee140407084ed125a219c18d8094807b13ec01e86eb0d62168201ec31303a605dc01e8a370c3a18bc27d84c30fd20b4418981d3175a1bac07983ff0cd21abc3cc87c90a7602d410583810672028a105c37b04f902d61ea84c3049223c41e283eb0b7a2f14335403d89f60e7c3a58abb17ea1bbc30e862f007a0e542d44041877e002402086230ff501061df8009041601041df80090416188c1f483bf0c4602d40e14229834a0e02105c623146e0cfa0e1c31b01c202520c1c49d097e243a050c3c9064102561ec825481132174009885a8013028436180090aa60284044838704320c641df832510ce0be401b82f105f6060a044c0a100120be401b82f105f6154c1df86c3012a08640e1808910ce060e478885d11c623140c140898aa60fcc04441c38012154c050809504320be401b82f105f60de418080a70fee23c442e80f5101e046450f40a78aa6070c114810c812b00240508553014e0be401b82f105f601bc1978389012a1bdc1ee8269030e162c306820a81cb219c478885d0072238a04ac0090142154c36180a705f200dc17d806f04920efc27682e7012a061a053c0a100120be401b82fb00de154c1df83230d860bd4134821906b60d8c09f83610712039437b85df0b16185432084b1014e079c0078147019a238c26088b4828f15b4578816e81cb154c17a8219027e0d8c1ad832f06461b0c17c82f105f6149428880e5028e1bc4039881510ba089c407894f081d0bd62a9832305f200dc17d837105ea1bdc2b28235010d0bd636182f486e30be401b82f105f6088217ac4ed05cf23c42e888e284430cbc1ee420b96221942050c0a1017600220eac2bd044102ee17d8914816f01d42b680bb02dd028605b80090142070e2a98564816f0efc00480a105f60cbc1ad813f06e2070c05b88f08387219c17d87e905b21b5445181c3101e01dc471850705c60c0c4b883e5188a078c141861d004d070e0488553009622d40dc84ab0836177a0dcc10f05b21b543fb88a311c617c41cf880f010a03c41718303051e0f941418692814300241b882f505f609a42a8801d0142075447881b906021fa42a9828714de1d620dcc3bf001214cc1348551003a0dc40ea87e90c6223c42a983f3007207e4471841b03721e4c1248bf1038506e61df81f90c621fa407a8009116a0cf424781b90d6a079c2d341d591e21fa407a87f70aa60de443382d105860b9c08c810d87e60c5c1c640a184d20efc004837105ea0bec47887e901ea1fdc4518551003a08d42998553044203345508bbf05a2238c173820b10ce1b5405088b5097a075404781c30b2208440b98471021a09245eb85d717e2310c2d281fb0a121d02086c517021907560ea845d0b1e13b43a68bd70dd9028607a8a350142123c249805107b60f5c35a834502e216a2105c553100a082a17ac00906e209a417a82fb016f02dc3f4437180120bde17d8cd085eb0bec478428b8da61b441d4422187e613241c641c3897a154c2ad8565079e0f242a882350e6a023c556845d0bcd02de197835b19560b0a03bc0eb01ea11e4478404b84d2154c25885eb06a500e603b80f8801300e4361800880831afc411400980720efc35f8008807300e405b801f067e)))) (q (q (ReplayFast.packedGroup 6 0x1f407588b5073619a41b383cb007e18041fa8b11155900de3f782f1188e13f40418689057a2f7419184a7012e07c40fd8037071a156c2b28265031609b4052814a806f0b4401b815100d5025e2eb82d10b22129c4fa85a9071e0e9c35d882300da01ac1494083894e130c124817706920b9c0558083094e0fbc04b835280d70cbc3a1813e80b7000c02d8001099200241df80bb05f201ac35d87ab11c6208c2f8809d116a134c46288f1015a13b44f740ad8dee021c29087da813b1aec3d5882306ce02742ad8413044102763d585f11046238c3f483c919921bdc043809d13f623c204ec5210d1600fa035c003000201ac17c86bb0f561aec47180091046000c00082bd0be2228c344805b09920efc6238a91015a099404e82d5116a134c4f988f1093e14842828087071a1bdc0b08272815b13242ad835f0afa0cbc09f8389012202dc276874b006902761e980030002132415e85f11046238c451868900120efc32c826500da07c4137839904da1904043807503420674233852105d613340cf406d8bae16444fd802b15d22bb456c863880d7016c26483790986092441d8013069220f466482470a1a310202dc49b094e2452012c32f14dd004e48a801312210006000805b077e000c00482fb122a1404523400180b60efc0fc800300120be417d88a3122a18c4056847506a21ba44968c2d17a208fc35788670cce16ac036878d049217741d48001004a098c13082a30485016e35d805b010200241df88a30fee208c3f48cd502ce03340d584fd13ea008c1428a2515761d2c11c8ae900d201f4302896d0e8a083c098405b80060bec66a800305f61fa40408823064a129c035800b077e092431381f9001203544fd88f113f2016c45a8367098a083410e8a1f0fea03ac1978429071a147c148409585b20d1401a406d859602ca035c3bf0102000c0048095013a01ac60984c280d707e42c88915104618c419e8501035603340aa80ad0b561bb4035806d08ea0a2a04ec09d00260b2c48a8631125a219c059c4cf06b60c5c202838d0aca062c14840ad8be22a5c4714095877e00240018081012a129c04e80ab8d12004c36183d50bda17c447185bf13dd025604a809d9826092204ac0130fd21b0c168868902ee0c4c0e98013094e16442f888e313f623c40158ae90106025c2be85650cb20cbc1ad813f05c60b944338091042603c4118867a8107129c1b0849680b7129c164801d027e016a040c2f90007000c00f407d8eae1eec0298545013a15a2032c32f04b5016e28f8564807b0fec2c383f4801b02ac1744003801a06040018823006e020c1ab4003801a0efc004800300b6019401e405b8886016c35d89f5145a22d447883eb0492019615489f080b700ec06b84fd035e304c12484c303a60c4c0c189f5145a0f54478828502aa01ac034805b10ce2644201812702520a84177405b8bfa0bfc20280970ac9015630280c68007007c0018181006e0efc006800300120194361801f00261fa403e880f01d61fd4344831303a612fc0fc833f00aa0f4c2fe805b0426084404a88f10f4e020428b84a3012f12fc290851f08a20fbc0474095901e0b4423480ab01ee270c3a487450f3e06941be40818b2212fc009855b0afa14cc0cb84d90d4a185422885a70a4216dc5c588f080fb12fc009832f0662219c18f807d0a1a332437b830d027a114202dc5fd067e004c19481cf07d615f412588f10a66065c0478b8b0782093a02ac0130fd21a241ea8acb06ea0ca40e7844f0afa0cbc06d8197101e1fd426c80eb041a073462c84d108c602b402a805a80cb000c01d801f001a092415483bf0c4e07e4001891b065e0cc4433831f162a0972021c3670989000e0068009077e007c001803d8986074c18989150fd2291c27f84f117a21b22001c00d0012000c3f486bf0012003400187e9003e060419f82fd0105000e1df81f9003e189c16f800716da02a448a86bf0005003600483bf007a007c006804304920d2425f84350dc6107c18987e900ca0c744338443035e13f406b8403050a05544c88213024e025c36540658dc6107c0c08823035e092416083490dee1b0c276833f01ae28b4478815504a227d403283d504ee01842fe81ff040a109425d8c6f0655010e12482c1097e0d24371841f064e1bdc2958189155a1eac28680b50d4a1aa42ad85fd1262118a006c03d001a00ee35d87e8801b007c004803d001a00ec18e886706622c6201dc01f007a00ec3618043067d00ee00f8009001a00f41df803b0bae330422181af05be13f406b838113e20cc419d82ad000e0a1459a86570d0225b41d384e1090100ee00f8009001a00f41df84430d7628b44fa89f104a223c445a829f084e0f2c2178205006602040438276801b00f400f803b001a1b0c0c8400d807a1b0c1df803d064e007c004833f001a1aec45187f7199202cc04a88670662037c4788b7101d603cc03d8aad0a42128c25484b905a903ce07980db03fe132c13b40f393aa05ba04ac43301b60252059ccc90fee228c19386150c9a2ab4059886713fa22d406f88f112b214845258b7081bf100c1088331198211a408089c309f211a40a940b3886603ca006c009077e330419386010c821aec45187f7016a219c201820d0422037c45a8061028a1bdc09d886706621fdc45186010822036c006840f0166) (q (ReplayFast.packedGroup 6 0xb7202ac3bf0c4a185c013405385f61fa2013c2d300021b6c001834708021adc1418026807701bc1248003000200a400f832305a61b6c1df8afb0fba00ec30a834708021adc5df89e100260a0c0f181e5042a1e140fd83a712ce16ac2c98240802700041a383bf13fa004a013c1e3004d01362dc87a4808703dc0db40418052007a00ac015032900c606e807c802b01a426180010af60be400a402d8c7a042a00ac2490b8e000c160803109861fa43d58823002a116c02984bd0bfa0adc1f380cd01a211fc0c787930a8e066c47882eb01ea0fe40268114802b208c18981d30b8e000c16083d5002a0104016804311e100b61ba85c7000612ac016821f08fe042c556404186ea000c00088050082219c478834709561fd4016820d043e101c556401585a2208c00085c700060b0436783bf08ea16442ec82d500aa23c40368015019a1ae42a1805b10ce0d0c3c7810903360c3c42581250299016e1a389b90802016c182406d877e17642c882d100021b3c00184c9100a219c67b8347101e1fd4182854300b703b4108812b095d01560018041008700940ea832f177d00963ac8025177d01060018001100a02bc5df401589560052018c249098601bc48a402d8b8e146c22a85ce802b02e40c6400b8056000400586cf077e238c00a86231689005600388230fd2238c3fb88a300160efc2f8802d073e0052016c00b11c6001c2f88c52802b000436783bf0eda187400a834d022500561df8001074a13ec3678bfd057e272a005c0010052007c17d80010052007c00182bd000e0efc45187f711c61fa448a8823002a002c12480310bba03a406a804109da13bc27c804310ce00b40f88adc805b0c8c1cc88530059010e1a5817d047a10dc2b08b2a80830efc06a89ee806322d400088e3000e208c3f4853911e200c427e81ab090a15742b540318fd2001c41188e3000200a400f853911e20d9c020803110cd01063f480071046238c000853911e20f2c1a384168063000c15e8055044a010a00ac8e3122a1fdc45183bf002a09242eb8031073e27f404280408063000448a80150492197c0018029003e001c41187e911c61fdc45182bd077e00c406785d700da07d403940318002197c4118003122a0c8c3f488a3077e035403681f10732016c018886680e713f4568846d0905016e566800080ab0c8c1cc803190a63324016c28d1559005600180010052007c003882311c60efc1a487310b7e0b9c05580010052007c3988003107a0d2419182bd0e660fbc39d8453002a000c000832b0062104414a82d6802b1cc441e834906460af46648227048e19cc3088205011e09cc20781030266058c05f4007800200a44b14003800200a400f82fb002a06544718007116a000c55b83be800f001c015c0550001001e00a8c23000d004e1df85910002197c16c86db00260c14503870508d6049c1e2871b0a81001e48a8003077e1fa44718c1306ce0f4c0008029003e1a2417b80070ae200ac47884b1079601cc433831900b610b42e986f70aea00b2039c75b137100ae00083bf08d22a845df8bc30c06270c29f834d0131001e471802b000d01a600086cf14120efa02dc413076a131414c857e80ab00a402a400781aa0efc0fc80010006189c16f81d9071e001c57485a7096e09fc33b86af0d21015617d801e80570efc00185d70baa000408781f907a6189c45187f711c617c43f4853911e20f2c01583f70b560e6c1d3805b00aa01a434d84410ac607b202dc05b00e61a3422586fd0e061b5c1a6834f0db101ce574869b0ade198c32e81b30e4101a632c86fb1762108a02ac53d05460aac347853700aa1acc11d860a80b70aac34a868f0ade068c06240538b8e0fcc20d879280470ad400282b680271b6c4174009847a15744dc400380020024261801319aa004c26183bf121e01bc00180010052077400589f509fa035c0e987e905a20be40bb823900461d2c10d80690fcd00de21e88e28007000c0098015800200264c683be8007130c3f482d1000200a40ee824905960efc18981d300de1cc400582f90d8616440bb80ab11c617c40158ae900060024246834307de0e9c20a40098e620c941c6830d02b604f422886f680070b441df81f90002219c36d834713720c140bd82db03fa2c941c9400180b600dc000800300120efc0398501002a188c377401589861eac06681ab0a02130c0e9890f0112133c0b3814f024a0054433835b0511005606681ab12ee14040a786d50186310c095832d0c2a187421a86690cde16443ab81730ece0054512874b0126014a041c157061d01f607187be80e7000400183bf006e020c3118097013a219c03e80010866000c26482bd05f60c3412c830b027204f403a824d0f7e2ab40eb8072813b0efc21c8036812f0d6c1f440838002000c264805b077e00dc00484c304921fa426782c50166219c04182a5033606fc0e5808f0a2e1564299892d0c2a2bbc3544083858a02cc43386d505a2133c264832f027e0e240488075075a0f540dc808302ea14a4556847f0a1a310413b40838ada049418240818a2e1a9203ec4c90799016e17b8002806f065401b80bb000500de04080010006016c00483bf006e020c03e87ee81070bcc3d5407d8d76217427e8bdd0646129c41182e709fa1d2c2e881ab1146047408b823913ea120c0158ae9009a) (ReplayFast.packedGroup 6 0x219c01d8aad0a4600a431582a9123601fc1c2832f06761a8c053809101aa309a014c31b005100ee004800f1116245442e8001012e243c00388e30fee228c20c8867005a00841e4803b0552246c03f8385065e0cec3518185014e02442dd403b801202ec05040398fee0442016c009000e238c007888b122a000404b890f10ba1fdc0888001001e222c00482350a26245404b890f10ba228c20c80e910cd003e48a82f9001d008e11a85130b11003e00388e30002002404b890f1046003c283811f0b2e0e6c35886ed0c2a18ac05c400f805a208c0118007001200042a988e3012e243c42e83f30016219c01c88f104d2003c3158c4309da162c00480010aa6061c10c83c9027e115c556400f8012003a016c0090002012c1b380071046217447188f101ea247c1e087ea8047217416880090002154c00388e3114608d42b2832f06b604fc43380910daa0ec440788f101d600fc3fa8303060a22d414181e3024a182427584ed008d00260188009122a008c05586cf0af6018c48a800711c625142f080bb0075002648a802301561b3c2bd800900be00b4031c867075e217202fc00711c600044a28512805b24542f0800711c62014071894504ad002648a885d0d9e15ec00388e30fee000402f82f910462514289802d10ce03e4004405f80462f8c48a402d800e238c40289450519008e2bd802301560004026890f059601c455680c30455008e000857b121e0134003885d00be219c1a3802309da034427282f90b9a203c411858101d6128c17340238af6017c4338001121e008c016804d016a0be442e8347116a001c47188a30fee0004411822f177e203c22088f101d6151c25486b703fa0f0411b82150742013c1f1405f800e238c000890f01560be441185f1009a0eec03184ed01a2139417384830b9a0e6c230858100be023c2518103016d018e48783bb0002008c01682f9016a0134003822f08c20b2c246808f021a152c0314023921e0b2c000804d0156217400388e308b61cac01180d10186208c24582670a662a84478409786520dd418a80f308b6025c05980b08117016c045406389d62b040a082870f1d00b615e80c50156001c2e3807100b6024c01680a50776041403188050cb503ce1948315039103a609e84ea801f00040058553014e0e4400382bd018a132415280e306c604fc036808700ea09b400781a90a26051a06ac65901a902b62a982bd03aa070409f4065862e144c12b400180622454077888b000e238c010857b09f621743fb82d1000222d455d806516de01fc0af8449121e1984194837501d21dcc3e9833280cb001c471891501de222c27d8aa501ae03042bd800711c6008441189150156029c06280e10146041a000c85d01de222c00388e30042208c48a857b015a019400088f080cb001c471836702be243c19480e9066608341e087f500ca2e2a056c0ef111615ec1b3800711c60084411891509f6029c00080c511e228b455280e101821e74051c31b002e02b427380a302c902b6056852c81df245400388e3178e3342074c3290b29000e3cb8002814f0f3c05340e3800e031415e80e3017100ee26480c5057a00ea045c08b01c7041413b40a7843a029a02ac0550491037e18b813d02d5037618b814281ab023c2a88184800310fc00040cf81fa0002038c0710001031e22c8000818b081c00040c388f6000205ec203000102ee26b800081730fb400040b79196000205ac1c5000102ce1578000815f166c00040ad94be0002055c36f0001029e21d8000814b1074000409d8362000204cc0bd0001025e1b280008127157c000408b8b860002044c6550001021e31f8000810b080400040838412000203ec5af000101ce1d980008007000c1d5406d8c9e0002034c3b70001017e2d8800080b7191c00040558bea0002018c6c1000100ae2fb8000802b1af4000400b86b6029a003c6c50001000e2ce8001800e002c0ca8001000628a400340038002010400188a3002a1afc4484009801223c2001c00300561eaa009c07504ed000e00981950026312400380010006004c03484c30492016c2648433006201540df81cb00a6023c246847f048a04f41874055858a132400b80550c7a0934139807502ba15e202dc81310cd015600b82bb02ea2ab2029c4c9037e072c159848d011e09140418272807709dc03a8026805310cc06d8016802b11d4009c00b000f005401b8007000200a400f82fb0025009e264812f0269004e00986e3002a1b1a00bc16f02d201e409c813d002e1efa009c0010052007c00987e905e6311a009c0010052007c17d800300020054014801f05a20b7c1a0801307e6132448a806f0ae2149416382a5010e1934197833515820ddc045802700760b0c478403b89621292013c465045d004e0008b4d0682004c06780010052007c01382fb00060004014801f068220141df8915010e0af403785710a2203bc02f8389091a0d6445a8369118a0c243d988f0804f0004014801f05f62454037800300020054014801f068220141df8915057a1f7409784ed102a0b9c12688530c2607c4112822d060e131445a81e715b9004e43383bf0026141c62186230c3a18bc16784c3004e1fa2009c0010db60efc014801f0682033c1698afb017601bc124803b09da28ac02984010d6e278414181e300aa004c10a81fb074e))) (q (ReplayFast.packedGroup 6 0x23c40168a3b00c20f82001c00506360314004809b0006147c036807b056209da003c0050056005448a80c5011a219c21980a1014a028a001c005155a148404d4001802a245400a890f10ba0064060800111e2000c00f8005009e00544878019004200ec02382d111461fdc45a802d16de001c03f84910892010c3328057009a1f2c35c80350da219aa003c2c1000e0c6c046886680070054478885d0032008401d804711460f4c00d8003013d006e01f805b018a0b040448049011a0a6c1374019803e011c00a88a30fee017c1cd8bad0dd61bbc04986d10c6a1b22000c48700aa0054487804710ba000445a802900ca0b04003802106361e72000c01f0002005442e82d111461fdc00c840b090e016401f801b05721364053803c803702140638233014e018a00cc005010a033c2438059007e016c1608089041a012410b801b0a421e6c2514001800a121c0238015005e00fc02c80010f7e012c0338019007202fc28f807d131601744338097027100be243801510ba00cc45a802900b6031404982c10026022c1cb827100f2012402282328003001401f809d00e6030c00085210d421a7c2be4019800a033c2438059007e019c28f852109b2030c00c82330092085a014c01f008e0054032803b00de0b4445187f716de01fc22486610cae1dcc3a2804d00ed004e02d80930582004a003c007005d000e0018036801700a400540a3800e028a053c0e1001502961ec800a8143036c005404182be00da01ec0c900150006005803d000100360068000800b0014020409f93fe00da00fc005003d026e0ce80008133137c0054097800a076a04ac111006d003e007817880bb0174005408d850200da045c0070209021e25a800a810700142c64081898e002a024c049000101e60bf800a80ef003c07d4075801e046c0004071801e10c2037cabb006d01ae000884f006d01a600786a280cf298c0054065954a00da031c93f0015018601b86330001017e4c4803680b3256400540578b320002029c503006d01462798036809f11a401b404d84220002025c0ff0015011e27d8036808b0484005403f80c2002a01dc0d9006d00e6091800a806b1714000403385aa0002016c3c30001009e2ed8000804b141c01b402181ae00da008c31b00f202bc008401d800e024c0738098802f002c18a808d002e1364068872a802f002c000831508b6131c397858504d20baa009c00b0002031402b803306aa08ca007c10f0017001400a87ac80130c6c2198087026e032a002c01505f21eac00780011046001445a801311c6002c42e82d1007600242a988a3023e141c1d082e700d60862009c82310ba004c004803b0002001445a82d502b223c41e180770aa6203c1978c2904f6124a009c7ab0076243c037891510462174009800b0042000401d806f122a002400287f705aa056447882cb0049002e01d885d05a2208c0048553000a22d445187f70016219c00380e5164a011c10c40138076243c013800985f21eac004800f80622452004c01710ba208c00288b5114600ec004801d001e2f8c433801300ca02ea00ec0010cbe21f4022400980021b3c42e82d11046001445a88a304920024066800711c6047c4b8828f047200fc1cd83a1073a024c01a8621069a19d2004c2490596005c367885d05a2208c00288b511461fdc01d8379005a001c47185f1051e00744338347137200e4592830503fa03b409680090e8e1df4033809f03ee06b4131401d80020b441bc810d065e12341a1880f0fea02445f080f10a91005e42e8823114600ec026801703360fcc0668b5d0089005e0008005116a00ec026865f10ba208c00b887d11e1005e01d804d10ba228c2438045000e003c4338be30716000418b803b000a0b5400b85230a2615dc2c18aad107e12841268896802f132406282bd0866005c00e80bb081209dc3df807b107d011600086cf15e6026c022404780020de4197813f00d60b8c048854917c1002e01d800a804b1b8c01d855306f203d40128bbf143e0a1c1808118804f016c2a980550132118409f8253004d01163ca86190d9a1daa01fc1a7165500b62e3809908c2015417c81d509920d74016403980021fa4168882311461fdc08b811d01da01440278095006a1d2417081f303d100de0038036805b00b401c403b806203ba009c05309920a9415e80c50026123201cc00504920b2c017c0c504920154045402d80020b2c00284c900b6024c062827700d209bc03a8049008a08ca002c03105f6245417c80048007097c00181b4800b001c00288230043238c2838ba111c5001600a8004803b2294010400585f20012007cacd0001001607789151046003c3d58005121e18ac00389c50016012c07240058f560fcc00380d308b60adc00280c30b16151c00e80e4801f0004016890f07e61fa43d580ad001e197c0be8866805b016c15b402789320204047401d81ba0074042808308190076000813d01ba10440158317004e064c206801d00b208cc111884318b5009e09e841100560c5c0f7813505921ca44218310804304f418b80df005e05a2007c00100560af4062812f004e10cc1118728800300543d5800080131dd40dd4001806200040048097121e217400388e3122a003c44580390002001c471800f1116008441184df005a24540048097121e217445187f70832) (q (ReplayFast.packedGroup 3 0x1c403480750d36024401385b5116a287c01f808101d600e405081ef011e15440cc4007813210cc18d800b0a26148c55681e1017a00443df4003800a0054487800107be217402a8003002a24540038021004a0192003c01f000a0054451807f121e005c45a83df05a2001c478806b0a6621ac004806500760034198800f10cd003600f800d054e0dfa007c00511461594002801f065e0db41b582790019002600f8005002a228c3fb805300a2003a003c0050132243c1ef808704d20f1c01184211559000e009801c8003005442e8001003e005448a80410d12020c3fb8095008e001c04688b510ce009c223800300de) (ReplayFast.packedGroup 1 0x150f5600c400f8005002a217445187f7122a00040018095013210644338007055218ac05481f11982246c1c2832f0676))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2486091 : (runProg 6 (evenMask 217) (s2486091,get4 s2486091 0) p2486091).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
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
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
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
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h44 h58 h59 h60 h64 h84 h92 h122 h154
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u154 := posOk (f:=f) (i:=154) ((endpointIff z 25 (by decide)).mpr h154)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u206 := (R u154 Z3563 154)
  have u207 := (R u154 Z3564 154)
  have u209 := (R u154 Z3566 154)
  have u212 := (R u154 Z3568 154)
  have u215 := (R u154 Z3570 154)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u181 := (R Z3809 u216 216)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3832 u216 216)
  have u185 := (R Z3841 u216 216)
  have u210 := (R u209 Z3861 209)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3334 u211 211)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3454 u210 210)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3530 u210 210)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have good : Claims4 f s2486091 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3938,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u84 Z894 84),(R u101 Z1889 101),Z2700⟩,⟨⟨(R u7 Z304 7),Z4071,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1139 7),(R (R Z2142 u58 58) u170 170),Z2855⟩,⟨⟨Z526,Z4153,Z526,Z526⟩,Z1447,Z2345,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z723 7),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2472,Z3472⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3956,(R u1 Z39 1),(R u1 Z39 1)⟩,Z958,(R u101 Z1933 101),Z2762⟩,⟨⟨(R u7 Z343 7),Z4096,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1184,(R Z2218 u105 105),Z2899⟩,⟨(R u92 Z592 92),Z1540,Z2369,Z3296⟩,⟨Z764,Z1727,Z2553,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4016,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1046 u5 5),Z2011,Z2788⟩,⟨⟨Z440,Z4118,Z440,Z440⟩,(R u84 Z1221 84),Z2263,(R u122 (R u121 Z2977 121) 122)⟩,⟨Z641,Z1563,Z2404,Z3317⟩,⟨Z788,Z1765,(R (R Z2618 u59 59) u179 179),Z3757⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4049,(R u84 Z187 84),(R u84 Z187 84)⟩,(R (R Z1101 u30 30) u150 150),Z2057,Z2813⟩,⟨⟨Z479,Z4136,Z479,Z479⟩,Z1358,(R u37 Z2294 37),Z3129⟩,⟨Z693,Z1588,Z2439,Z3380⟩,⟨(R u1 Z814 1),(R (R Z1839 u44 44) u164 164),Z2675,Z3909⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3944,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u84 Z906 84),(R u101 Z1895 101),(R u37 Z2719 37)⟩,⟨⟨(R u71 Z320 71),Z4075,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1148 7),Z2183,Z2859⟩,⟨⟨Z540,Z4157,Z540,Z540⟩,Z1487,Z2349,Z3247⟩,⟨(R u71 Z739 71),(R u92 Z1638 92),Z2484,Z3519⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3963,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u92 (R u84 Z1004 84) 92),(R u101 Z1938 101),Z2767⟩,⟨⟨(R u71 Z365 71),Z4100,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1197,(R (R Z2222 u105 105) u123 123),Z2909⟩,⟨Z605,(R Z1547 u90 90),Z2373,Z3300⟩,⟨Z770,Z1734,(R (R Z2565 u58 58) u178 178),Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4037,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1054,Z2029,Z2793⟩,⟨⟨(R u26 Z446 26),Z4123,(R u26 Z446 26),(R u26 Z446 26)⟩,(R u84 Z1225 84),Z2269,(R u122 Z3090 122)⟩,⟨(R Z651 u69 69),Z1568,Z2411,Z3322⟩,⟨Z797,Z1791,(R (R Z2641 u113 113) u123 123),Z3824⟩⟩,⟨⟨⟨Z261,Z4055,Z261,Z261⟩,Z1109,(R u57 Z2067 57),Z2829⟩,⟨⟨(R Z492 u90 90),Z4140,(R Z492 u90 90),(R Z492 u90 90)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u101 Z2317 101),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z701,Z1592,(R (R Z2457 u44 44) u176 176),Z3386⟩,⟨(R Z833 u145 145),Z1849,Z2679,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3948,(R u65 Z23 65),(R u65 Z23 65)⟩,Z932,(R u101 Z1901 101),(R u101 Z2742 101)⟩,⟨⟨Z334,Z4085,Z334,Z334⟩,(R u71 Z1167 71),(R (R (R Z2194 u44 44) u59 59) u171 171),Z2869⟩,⟨⟨Z547,Z4163,Z547,Z547⟩,(R (R Z1498 u89 89) u125 125),Z2358,(R (R Z3260 u123 123) u125 125)⟩,⟨(R u71 Z746 71),(R u37 (R u1 Z1672 1) 37),(R u57 Z2490 57),Z3610⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3977 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u92 (R u84 Z1016 84) 92),(R u37 (R u7 Z1962 7) 37),Z2771⟩,⟨⟨Z386,Z4106,Z386,Z386⟩,(R u84 Z1209 84),Z2254,(R u57 Z2924 57)⟩,⟨(R Z625 u5 5),Z1554,Z2380,Z3305⟩,⟨Z775,Z1753,(R Z2590 u113 113),Z3701⟩⟩,⟨⟨⟨Z159,Z4041,Z159,Z159⟩,Z1064,Z2048,Z2799⟩,⟨⟨(R u26 Z454 26),Z4128,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u57 (R u26 Z1239 26) 57),Z2274,(R u57 Z3110 57)⟩,⟨(R (R Z676 u30 30) u142 142),Z1577,Z2418,Z3327⟩,⟨Z802,Z1817,(R Z2645 u123 123),Z3868⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4062 u60 60),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1125,(R u57 Z2080 57),Z2834⟩,⟨⟨Z499,(R Z4144 u60 60),Z499,Z499⟩,(R u92 (R u84 Z1425 84) 92),Z2332,(R u122 Z3201 122)⟩,⟨Z705,Z1598,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3425⟩,⟨Z864,Z1865,(R u84 Z2683 84),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3952,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z947 84),(R u37 Z1910 37),Z2755⟩,⟨⟨(R u7 Z339 7),Z4089,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1174 71),Z2203,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4167,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,Z1530,Z2365,Z3292⟩,⟨Z754,(R u101 (R u65 Z1698 65) 101),(R u57 Z2503 57),Z3645⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4008,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1028,(R u101 (R u71 Z1988 71) 101),Z2780⟩,⟨⟨(R u65 Z415 65),Z4113,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u84 Z1215 84),Z2258,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z631,Z1558,Z2388,Z3309⟩,⟨Z780,Z1759,Z2607,Z3746⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4045,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1076,Z2053,Z2806⟩,⟨⟨(R u26 Z460 26),Z4132,(R u26 Z460 26),(R u26 Z460 26)⟩,(R u57 Z1248 57),(R u37 Z2281 37),(R u57 Z3117 57)⟩,⟨Z681,Z1582,Z2427,Z3353⟩,⟨Z806,Z1825,Z2650,Z3905⟩⟩,⟨⟨⟨Z290,Z4067,Z290,Z290⟩,Z1129,Z2135,Z2841⟩,⟨⟨Z512,Z4149,Z512,Z512⟩,(R u92 (R u84 Z1437 84) 92),Z2340,Z3211⟩,⟨(R u7 Z714 7),Z1606,Z2466,Z3445⟩,⟨(R u26 Z882 26),Z1869,Z2690,(R Z3934 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3939,(R u1 Z10 1),(R u1 Z10 1)⟩,Z897,(R u101 Z1890 101),(R u37 Z2703 37)⟩,⟨⟨(R u7 Z305 7),Z4072,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1141 7),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2856⟩,⟨⟨Z532,Z4154,Z532,Z532⟩,(R (R Z1469 u30 30) u157 157),Z2346,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z725 7),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2473,Z3488⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3957 u60 60),(R u1 Z41 1),(R u1 Z41 1)⟩,Z969,(R u101 Z1934 101),Z2764⟩,⟨⟨(R u7 Z344 7),(R Z4097 u60 60),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1186,(R (R Z2219 u105 105) u123 123),Z2906⟩,⟨Z594,Z1541,Z2370,Z3297⟩,⟨Z765,Z1728,Z2560,Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4034,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1049 u5 5),Z2025,Z2790⟩,⟨⟨Z441,Z4119,Z441,Z441⟩,Z1222,Z2265,(R u122 (R u121 Z2978 121) 122)⟩,⟨Z644,Z1564,Z2406,Z3318⟩,⟨Z791,Z1773,(R (R Z2619 u59 59) u179 179),Z3816⟩⟩,⟨⟨⟨Z189,Z4050,Z189,Z189⟩,(R (R Z1102 u30 30) u150 150),Z2059,Z2815⟩,⟨⟨Z484,(R Z4137 u60 60),Z484,Z484⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u37 Z2296 37),Z3158⟩,⟨Z696,Z1589,Z2444,Z3382⟩,⟨(R u1 Z823 1),(R (R Z1840 u44 44) u164 164),Z2676,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3945,(R u65 Z19 65),(R u65 Z19 65)⟩,Z909,(R u101 Z1896 101),(R Z2722 u181 181)⟩,⟨⟨(R u71 Z321 71),(R Z4076 u60 60),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1149 7),Z2188,Z2863⟩,⟨⟨Z541,(R Z4159 u60 60),Z541,Z541⟩,(R (R Z1495 u89 89) u125 125),Z2351,Z3257⟩,⟨(R u71 Z740 71),(R u92 Z1639 92),Z2485,Z3524⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3965,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u92 (R u84 Z1005 84) 92),(R u101 Z1939 101),Z2768⟩,⟨⟨(R u71 Z368 71),Z4101,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1198,Z2250,Z2910⟩,⟨Z609,(R Z1551 u90 90),Z2375,Z3302⟩,⟨Z771,Z1735,(R (R Z2566 u58 58) u178 178),Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4038,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1056,Z2031,Z2794⟩,⟨⟨(R u26 Z450 26),Z4125,(R u26 Z450 26),(R u26 Z450 26)⟩,(R u84 Z1226 84),Z2270,(R u122 (R u92 Z3094 92) 122)⟩,⟨Z652,Z1569,Z2412,Z3323⟩,⟨Z798,Z1799,(R (R Z2642 u113 113) u123 123),Z3825⟩⟩,⟨⟨⟨Z264,Z4056,Z264,Z264⟩,Z1112,(R u57 Z2070 57),Z2830⟩,⟨⟨Z493,Z4141,Z493,Z493⟩,(R u92 Z1372 92),(R (R Z2325 u105 105) u125 125),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z702,Z1594,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3388⟩,⟨(R u65 Z843 65),Z1850,(R u84 Z2680 84),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3949,(R u65 Z25 65),(R u65 Z25 65)⟩,Z935,(R u101 (R Z1904 u69 69) 101),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u7 Z335 7),Z4086,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u71 Z1169 71),(R (R (R Z2195 u44 44) u59 59) u171 171),Z2875⟩,⟨⟨Z551,Z4164,Z551,Z551⟩,(R (R Z1499 u89 89) u125 125),Z2359,(R Z3262 u123 123)⟩,⟨(R u71 Z748 71),(R u37 (R u1 Z1677 1) 37),(R u57 Z2493 57),Z3613⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3979,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z1019 84),(R u37 (R u7 Z1971 7) 37),Z2772⟩,⟨⟨Z387,Z4110,Z387,Z387⟩,Z1210,Z2255,(R u57 Z2925 57)⟩,⟨Z626,Z1555,Z2382,Z3306⟩,⟨Z776,Z1754,Z2594,Z3703⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4042,(R Z164 u20 20),(R Z164 u20 20)⟩,(R Z1070 u69 69),Z2049,Z2800⟩,⟨⟨Z455,Z4129,Z455,Z455⟩,(R u57 (R u26 Z1242 26) 57),Z2275,(R u57 Z3111 57)⟩,⟨(R (R Z677 u30 30) u142 142),Z1579,Z2420,Z3328⟩,⟨Z803,Z1818,(R (R Z2646 u113 113) u123 123),Z3870⟩⟩,⟨⟨⟨Z285,Z4063,Z285,Z285⟩,Z1126,Z2086,Z2836⟩,⟨⟨Z500,Z4145,Z500,Z500⟩,(R u92 Z1427 92),Z2335,(R u122 Z3202 122)⟩,⟨(R u7 Z707 7),Z1600,Z2462,Z3427⟩,⟨(R u26 Z869 26),Z1866,Z2685,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3953,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z948 84),(R u37 Z1913 37),Z2757⟩,⟨⟨(R u7 Z340 7),Z4090,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1175 71),Z2205,(R (R Z2883 u64 64) u184 184)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1534,Z2366,Z3293⟩,⟨Z758,Z1712,(R u57 Z2506 57),Z3647⟩⟩,⟨⟨⟨Z87,Z4013,Z87,Z87⟩,Z1030,(R u101 (R u71 Z1997 71) 101),Z2781⟩,⟨⟨(R u65 Z418 65),Z4114,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1217,Z2259,(R u122 (R u121 Z2973 121) 122)⟩,⟨Z632,Z1559,Z2389,Z3310⟩,⟨Z782,Z1760,Z2613,Z3752⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4046,(R u84 Z184 84),(R u84 Z184 84)⟩,(R (R Z1097 u30 30) u150 150),Z2054,Z2807⟩,⟨⟨Z467,Z4133,Z467,Z467⟩,(R u57 Z1251 57),(R u37 Z2285 37),(R u57 Z3118 57)⟩,⟨Z682,Z1583,Z2430,Z3359⟩,⟨Z808,Z1828,Z2653,Z3906⟩⟩,⟨⟨⟨Z293,Z4068,Z293,Z293⟩,(R u7 Z1132 7),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2843⟩,⟨⟨Z515,(R Z4150 u60 60),Z515,Z515⟩,(R u92 (R u84 Z1438 84) 92),Z2341,Z3231⟩,⟨(R u7 Z716 7),Z1614,Z2467,Z3446⟩,⟨(R u26 Z884 26),Z1870,(R u84 Z2691 84),Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3941,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u84 Z902 84),(R u101 Z1891 101),(R u37 Z2710 37)⟩,⟨⟨(R u7 Z314 7),Z4073,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u7 Z1143 7),(R Z2165 u105 105),Z2857⟩,⟨⟨Z535,(R Z4155 u60 60),Z535,Z535⟩,(R (R Z1470 u30 30) u157 157),Z2347,(R (R Z3237 u59 59) u191 191)⟩,⟨(R u71 Z733 71),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2482,Z3500⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3958,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u92 (R u84 Z998 84) 92),(R u101 Z1936 101),Z2765⟩,⟨⟨(R u71 Z362 71),(R Z4098 u60 60),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1191,(R (R Z2220 u105 105) u123 123),Z2907⟩,⟨Z599,Z1542,Z2371,Z3298⟩,⟨Z768,Z1729,(R (R Z2562 u58 58) u178 178),Z3666⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4035,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1051,Z2026,Z2791⟩,⟨⟨(R u26 Z443 26),Z4120,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1223,Z2266,(R u122 (R u121 Z2980 121) 122)⟩,⟨(R Z647 u69 69),Z1565,Z2408,Z3319⟩,⟨Z794,Z1787,(R (R Z2620 u59 59) u179 179),Z3820⟩⟩,⟨⟨⟨Z247,Z4051,Z247,Z247⟩,Z1103,Z2060,Z2817⟩,⟨⟨(R Z489 u90 90),Z4138,(R Z489 u90 90),(R Z489 u90 90)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u101 Z2304 101),Z3166⟩,⟨Z699,Z1590,Z2450,Z3384⟩,⟨(R u1 Z827 1),(R (R Z1842 u44 44) u164 164),(R u84 Z2677 84),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3946,(R u65 Z21 65),(R u65 Z21 65)⟩,Z917,(R u101 Z1898 101),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z330 71),Z4077,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1163 71),(R (R (R Z2191 u44 44) u59 59) u171 171),Z2865⟩,⟨⟨Z544,Z4160,Z544,Z544⟩,(R (R Z1496 u89 89) u125 125),Z2353,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u71 Z742 71),Z1656,Z2486,Z3525⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3971,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u92 (R u84 Z1011 84) 92),(R u101 Z1941 101),Z2769⟩,⟨⟨(R u71 Z369 71),Z4102,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1202,Z2251,Z2911⟩,⟨(R Z621 u5 5),(R Z1552 u90 90),Z2376,Z3303⟩,⟨Z772,Z1750,(R (R Z2567 u58 58) u178 178),Z3690⟩⟩,⟨⟨⟨Z141,Z4039,Z141,Z141⟩,Z1058,Z2033,Z2795⟩,⟨⟨(R u26 Z452 26),(R Z4126 u60 60),(R u26 Z452 26),(R u26 Z452 26)⟩,(R u84 Z1227 84),Z2272,(R u92 Z3096 92)⟩,⟨(R (R Z673 u30 30) u142 142),Z1571,Z2414,Z3324⟩,⟨Z799,Z1813,(R Z2643 u113 113),Z3854⟩⟩,⟨⟨⟨Z267,Z4057,Z267,Z267⟩,Z1123,(R u57 Z2074 57),Z2832⟩,⟨⟨Z496,Z4142,Z496,Z496⟩,(R u92 Z1373 92),Z2329,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z703,Z1595,(R (R Z2459 u64 64) u176 176),Z3390⟩,⟨(R u65 Z849 65),Z1851,Z2681,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3950,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z940 u20 20),Z1905,Z2753⟩,⟨⟨(R u7 Z336 7),Z4087,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u71 Z1171 71),(R (R Z2196 u59 59) u171 171),Z2878⟩,⟨⟨(R (R Z567 u28 28) u140 140),(R Z4165 u60 60),(R (R Z567 u28 28) u140 140),(R (R Z567 u28 28) u140 140)⟩,Z1528,Z2361,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u71 Z749 71),(R u37 (R u1 Z1678 1) 37),(R u57 Z2497 57),Z3632⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4000,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1023,(R u37 (R u7 Z1973 7) 37),Z2773⟩,⟨⟨(R u1 Z398 1),(R Z4111 u60 60),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1212,Z2256,(R u57 Z2926 57)⟩,⟨Z628,Z1556,Z2383,Z3307⟩,⟨Z777,Z1756,Z2601,Z3706⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4043,(R u84 Z179 84),(R u84 Z179 84)⟩,(R Z1072 u69 69),Z2051,Z2802⟩,⟨⟨(R u26 Z456 26),Z4130,(R u26 Z456 26),(R u26 Z456 26)⟩,(R u57 (R u26 Z1244 26) 57),Z2276,(R u57 Z3112 57)⟩,⟨(R (R Z678 u30 30) u142 142),Z1580,Z2421,Z3351⟩,⟨Z804,Z1819,Z2647,Z3895⟩⟩,⟨⟨⟨Z287,Z4064,Z287,Z287⟩,Z1127,Z2117,Z2837⟩,⟨⟨Z503,Z4146,Z503,Z503⟩,(R u92 (R u84 Z1428 84) 92),Z2336,Z3204⟩,⟨(R u7 Z710 7),Z1604,Z2463,Z3441⟩,⟨(R u26 Z873 26),Z1867,(R u84 Z2686 84),Z3932⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3954,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z950 84),(R u37 Z1915 37),Z2758⟩,⟨⟨(R u7 Z341 7),Z4091,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1177,Z2214,(R (R Z2885 u64 64) u184 184)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1535,Z2367,Z3294⟩,⟨Z759,Z1723,Z2541,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4014 u60 60),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1032,(R u101 (R u71 Z1999 71) 101),Z2783⟩,⟨⟨(R u65 Z424 65),Z4115,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u84 Z1219 84),Z2260,(R u122 (R u121 Z2974 121) 122)⟩,⟨Z635,Z1560,Z2392,Z3315⟩,⟨Z785,Z1761,(R (R Z2615 u59 59) u179 179),Z3754⟩⟩,⟨⟨⟨Z185,(R Z4047 u60 60),Z185,Z185⟩,(R (R Z1098 u30 30) u150 150),Z2055,Z2808⟩,⟨⟨Z473,Z4134,Z473,Z473⟩,(R u57 Z1253 57),(R u37 Z2290 37),(R u57 Z3123 57)⟩,⟨Z687,Z1584,Z2432,Z3372⟩,⟨Z809,Z1830,Z2659,Z3907⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4069,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u7 Z1135 7),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2847⟩,⟨⟨Z519,Z4151,Z519,Z519⟩,(R u92 (R u84 Z1440 84) 92),Z2342,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z719 7),(R (R (R Z1627 u28 28) u30 30) u160 160),Z2468,Z3449⟩,⟨(R Z887 u20 20),(R u37 Z1876 37),(R u84 Z2692 84),Z3936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3943,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u84 Z903 84),(R u101 Z1892 101),(R u37 Z2716 37)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4074,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1146 7),Z2170,Z2858⟩,⟨⟨Z538,Z4156,Z538,Z538⟩,(R (R Z1472 u30 30) u157 157),Z2348,Z3245⟩,⟨(R u71 Z736 71),(R u92 Z1633 92),Z2483,Z3501⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3959,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u92 (R u84 Z1001 84) 92),(R u101 Z1937 101),Z2766⟩,⟨⟨(R u71 Z364 71),Z4099,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1196,(R Z2221 u123 123),Z2908⟩,⟨Z602,Z1546,Z2372,Z3299⟩,⟨Z769,Z1732,(R (R Z2563 u58 58) u178 178),Z3668⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4036,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1053,Z2028,Z2792⟩,⟨⟨Z444,Z4121,Z444,Z444⟩,Z1224,Z2267,(R u122 (R Z2998 u90 90) 122)⟩,⟨(R Z649 u69 69),Z1566,Z2409,Z3321⟩,⟨Z795,Z1788,Z2639,Z3823⟩⟩,⟨⟨⟨Z259,Z4054,Z259,Z259⟩,Z1107,Z2061,Z2824⟩,⟨⟨(R Z490 u90 90),Z4139,(R Z490 u90 90),(R Z490 u90 90)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u101 Z2311 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z700,Z1591,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3385⟩,⟨(R u1 Z830 1),Z1846,Z2678,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3947,(R u65 Z22 65),(R u65 Z22 65)⟩,Z928,(R u101 Z1899 101),(R u101 Z2736 101)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4078,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1165 71),(R (R (R Z2193 u44 44) u59 59) u171 171),Z2866⟩,⟨⟨Z546,(R Z4162 u60 60),Z546,Z546⟩,(R Z1497 u125 125),Z2356,(R (R Z3259 u123 123) u125 125)⟩,⟨(R u71 Z745 71),(R u37 (R u1 Z1666 1) 37),Z2487,Z3545⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3972,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u92 (R u84 Z1013 84) 92),Z1957,Z2770⟩,⟨⟨(R u71 Z370 71),Z4105,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1205 u20 20),Z2253,(R u57 Z2923 57)⟩,⟨(R Z623 u5 5),Z1553,Z2377,Z3304⟩,⟨Z774,Z1751,(R u122 Z2587 122),Z3696⟩⟩,⟨⟨⟨Z156,Z4040,Z156,Z156⟩,Z1060,Z2034,Z2798⟩,⟨⟨Z453,(R Z4127 u60 60),Z453,Z453⟩,Z1228,Z2273,(R u57 Z3106 57)⟩,⟨(R (R Z675 u30 30) u142 142),Z1572,Z2415,Z3325⟩,⟨Z800,Z1814,(R (R Z2644 u113 113) u123 123),Z3866⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4058,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1124,(R u57 Z2076 57),Z2833⟩,⟨⟨Z497,Z4143,Z497,Z497⟩,(R (R Z1393 u89 89) u123 123),Z2330,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z704,Z1597,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3424⟩,⟨(R (R Z859 u89 89) u113 113),Z1852,(R u84 Z2682 84),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3951,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z944 84),(R u37 Z1907 37),Z2754⟩,⟨⟨(R u7 Z337 7),Z4088,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u71 Z1172 71),Z2201,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R Z4166 u60 60),(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,Z1529,Z2362,Z3291⟩,⟨(R u71 Z751 71),(R u101 (R u65 Z1692 65) 101),(R u57 Z2499 57),Z3635⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4002,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1025,(R u37 (R u7 Z1974 7) 37),Z2776⟩,⟨⟨(R Z410 u137 137),Z4112,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u84 Z1213 84),Z2257,(R u57 Z2927 57)⟩,⟨Z629,Z1557,Z2385,Z3308⟩,⟨Z778,Z1758,Z2604,Z3743⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4044,(R u84 Z181 84),(R u84 Z181 84)⟩,(R Z1075 u69 69),Z2052,Z2804⟩,⟨⟨(R u26 Z459 26),Z4131,(R u26 Z459 26),(R u26 Z459 26)⟩,(R u57 (R u26 Z1245 26) 57),(R u37 Z2278 37),(R u57 Z3116 57)⟩,⟨Z680,Z1581,Z2424,Z3352⟩,⟨Z805,Z1822,Z2648,Z3896⟩⟩,⟨⟨⟨Z288,Z4066,Z288,Z288⟩,Z1128,Z2122,Z2839⟩,⟨⟨Z509,Z4148,Z509,Z509⟩,(R u92 (R u84 Z1429 84) 92),Z2339,(R Z3208 u125 125)⟩,⟨(R u7 Z713 7),Z1605,Z2464,Z3443⟩,⟨(R u26 Z881 26),Z1868,(R u84 Z2689 84),(R Z3933 u60 60)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3955,Z35,Z35⟩,(R u84 Z952 84),(R u101 Z1932 101),Z2760⟩,⟨⟨(R u7 Z342 7),Z4095,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1182,(R (R Z2217 u105 105) u123 123),Z2888⟩,⟨(R u92 Z578 92),Z1536,Z2368,Z3295⟩,⟨Z761,Z1726,Z2544,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4015,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1044 u5 5),(R u101 (R u71 Z2000 71) 101),Z2786⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4116,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u84 Z1220 84),Z2262,(R u122 (R u121 Z2975 121) 122)⟩,⟨Z638,Z1562,Z2401,Z3316⟩,⟨Z787,Z1763,(R (R Z2616 u59 59) u179 179),Z3756⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4048,(R u84 Z186 84),(R u84 Z186 84)⟩,(R (R Z1100 u30 30) u150 150),Z2056,Z2811⟩,⟨⟨Z477,Z4135,Z477,Z477⟩,Z1341,(R u37 Z2291 37),(R u57 Z3124 57)⟩,⟨Z688,Z1585,Z2435,Z3373⟩,⟨Z811,Z1837,Z2674,Z3908⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4070,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u7 Z1137 7),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2850⟩,⟨⟨Z523,Z4152,Z523,Z523⟩,(R u92 (R Z1443 u90 90) 92),Z2343,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z722 7),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2469,Z3469⟩,⟨(R u84 Z891 84),(R u37 (R Z1888 u5 5) 37),(R u84 Z2693 84),Z3937⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2486091 ok2486091)
