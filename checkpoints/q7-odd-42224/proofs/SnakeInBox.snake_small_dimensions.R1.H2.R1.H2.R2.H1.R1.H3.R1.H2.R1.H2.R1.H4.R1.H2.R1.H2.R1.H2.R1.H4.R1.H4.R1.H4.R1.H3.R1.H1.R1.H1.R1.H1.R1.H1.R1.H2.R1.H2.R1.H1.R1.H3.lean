import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2483662 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 57349) (lf 57349)) (lf 100617059360931) (lf 5839167571) (lf 69826438291503)) (node (node (lf 647199) (lf 94568469331996) (lf 647199) (lf 647199)) (lf 35737416622125) (lf 68725718605909) (lf 16980599003)) (node (node (lf 100615985488019) (lf 12482895930) (lf 100615985488019) (lf 100615985488019)) (lf 139100905971885) (lf 141302345490653) (lf 3211529)) (node (node (lf 53328528793629) (lf 139652339056726) (lf 53328528793629) (lf 53328528793629)) (lf 14564335813) (lf 1908967) (lf 3342663))) (node (node (node (lf 2483101701) (lf 3441023) (lf 2483101701) (lf 2483101701)) (lf 32438613270563) (lf 14832804051) (lf 1974385)) (node (node (lf 5436219409) (lf 139648446742556) (lf 5436219409) (lf 5436219409)) (lf 3959857203) (lf 123709890977949) (lf 141304224653501)) (node (node (lf 32437539397651) (lf 15033172032) (lf 32437539397651) (lf 32437539397651)) (lf 69823216705583) (lf 6913024035) (lf 3326235)) (node (lf 123705863905425) (lf 1794253) (lf 16040943787) (lf 3539285))) (node (node (node (lf 581639) (lf 1105999) (lf 581639) (lf 581639)) (lf 11068262641749675245580) (lf 999917878962077846) (lf 141303419347121)) (node (node (lf 10403111059) (lf 100067638165556) (lf 10403111059) (lf 10403111059)) (lf 12282282134) (lf 53332690034775) (lf 140204578824383)) (node (node (lf 1279039888305635340) (lf 16107044931) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 1441187619047604256) (lf 125909316706469) (lf 3440941)) (node (lf 1351717) (lf 15906513101) (lf 68726792429645) (lf 3440993))) (node (node (node (lf 1253513) (lf 98966247473176) (lf 1253513) (lf 1253513)) (lf 7449485359) (lf 6376087579) (lf 2056403)) (node (node (lf 14295670941) (lf 12214337590) (lf 14295670941) (lf 14295670941)) (lf 11585104751532957843482) (lf 140202699579551) (lf 3162371)) (node (node (lf 4228112407) (lf 16912449615) (lf 4228112407) (lf 4228112407)) (lf 13758931077) (lf 131407143297191) (lf 3522875)) (node (lf 15369412773) (lf 62128917192781) (lf 139104127590605) (lf 3441003)))) (node (node (node (node (lf 9518817198302440767492) (lf 3187075) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879637157) (lf 14698586323) (lf 132507192090799)) (node (node (lf 1433745) (lf 10469507100) (lf 1433745) (lf 1433745)) (lf 62126769446957) (lf 68725987057749) (lf 17114816699)) (node (node (lf 7895918115861830975622) (lf 123157785346106) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1135011022429913260) (lf 141302345474257) (lf 3211535)) (node (node (lf 53328528777241) (lf 139653010145376) (lf 53328528777241) (lf 53328528777241)) (lf 972891882010476680) (lf 1974505) (lf 3260747))) (node (node (node (lf 9592613182895642705925) (lf 10201653272) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 102816082665643) (lf 52232641372183) (lf 62129856716849)) (node (node (lf 11879456905) (lf 11543248940) (lf 11879456905) (lf 11879456905)) (lf 1482805) (lf 139103322218701) (lf 1153060609606910140)) (node (node (lf 10404368998033204142098) (lf 16912449600) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015911309487) (lf 15772475619) (lf 3490077)) (node (lf 1008894837687255184) (lf 1794243) (lf 62129722712165) (lf 3473751))) (node (node (node (lf 1630343) (lf 14362001415) (lf 1630343) (lf 1630343)) (lf 130303739125901) (lf 119311441764505) (lf 8892402629997261095088)) (node (node (lf 14295441555) (lf 13087703092) (lf 14295441555) (lf 14295441555)) (lf 450613) (lf 69825498701855) (lf 1153061709118554302)) (node (node (lf 10805813403) (lf 17047249022) (lf 10805813403) (lf 10805813403)) (lf 1614019) (lf 1044961022799544484) (lf 3391797)) (node (lf 55528357404677) (lf 15906611405) (lf 132507057873125) (lf 3391845))) (node (node (node (lf 42334217805837) (lf 10201096216) (lf 42334217805837) (lf 42334217805837)) (lf 7449600047) (lf 14832853203) (lf 2056315)) (node (node (lf 954862087519223940) (lf 13893025846) (lf 954862087519223940) (lf 954862087519223940)) (lf 855787295844155546) (lf 9371950412022486253726) (lf 3227907)) (node (node (lf 12819112095) (lf 117661971955796) (lf 12819112095) (lf 12819112095)) (lf 125908377247941) (lf 1071984270166769830) (lf 3408193)) (node (lf 8412526040113556504708) (lf 12396716465226540220432) (lf 9298240007368016167084) (lf 3342703)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (lf 96768164659336) (lf 14698569875) (lf 140203773485287)) (node (node (lf 1695919) (lf 13892812828) (lf 1695919) (lf 1695919)) (lf 11879702701) (lf 68725718556749) (lf 1711436586065690716)) (node (node (lf 10805780631) (lf 138550948364346) (lf 10805780631) (lf 10805780631)) (lf 1564735) (lf 9445746397716005126304) (lf 3326223)) (node (node (lf 53330676293657) (lf 139653278580836) (lf 53330676293657) (lf 53330676293657)) (lf 1044953874766004360) (lf 7449960491) (lf 3211601))) (node (node (node (lf 1155205) (lf 12080021511) (lf 1155205) (lf 1155205)) (lf 837765199746654370) (lf 1540282755446259734) (lf 13577312604388730732592)) (node (node (lf 14027202705) (lf 116559775957036) (lf 14027202705) (lf 14027202705)) (lf 1499191) (lf 139103053717661) (lf 2089087)) (node (node (lf 120409073885339) (lf 14227767363) (lf 120409073885339) (lf 120409073885339)) (lf 140200551866527) (lf 1876069) (lf 3162407)) (node (lf 87650737709102135901454371) (lf 5436448837) (lf 59930565189677) (lf 3244381))) (node (node (node (lf 9731907717) (lf 15301927012) (lf 9731907717) (lf 9731907717)) (lf 8707709976289488486564) (lf 15101272277) (lf 1007715)) (node (node (lf 10537345157) (lf 117659824472116) (lf 10537345157) (lf 10537345157)) (lf 4362510361) (lf 105785658223678075989245982) (lf 141304359002353)) (node (node (lf 121506572230797) (lf 14362992726) (lf 121506572230797) (lf 121506572230797)) (lf 1613893) (lf 61029942616135) (lf 3522869)) (node (lf 12148056227) (lf 647239) (lf 130307900350637) (lf 3539301))) (node (node (node (lf 112711552868493) (lf 116558433779736) (lf 112711552868493) (lf 112711552868493)) (lf 16040468655) (lf 14967070875) (lf 8389615675)) (node (node (lf 47832446984211) (lf 125356540198966) (lf 47832446984211) (lf 47832446984211)) (lf 1126004372998013082) (lf 1585320401457348688) (lf 3350935)) (node (node (lf 14966579355) (lf 131955623329876) (lf 14966579355) (lf 14966579355)) (lf 12027664488512300269574) (lf 7047274597) (lf 3547567)) (node (lf 10846928735012479320070) (lf 132506252353741) (lf 1957999) (lf 3457393)))) (node (node (node (node (lf 1597603) (lf 3539325) (lf 1597603) (lf 1597603)) (lf 127555161342088) (lf 186923151433810) (lf 8855513644349823500462)) (node (node (lf 2214731785) (lf 125354795368476) (lf 2214731785) (lf 2214731785)) (lf 16174686381) (lf 105181121531399715726917660) (lf 208915598770268)) (node (node (lf 10805780617) (lf 647232) (lf 10805780617) (lf 10805780617)) (lf 69823350956087) (lf 6913040483) (lf 3326231)) (node (node (lf 123705863954585) (lf 138554572243056) (lf 123705863954585) (lf 123705863954585)) (lf 876635) (lf 16846266603) (lf 3391829))) (node (node (node (lf 13221798021) (lf 12483354682) (lf 13221798021) (lf 13221798021)) (lf 1417261) (lf 122609976533143) (lf 132507192107185)) (node (node (lf 10109185075051814371347) (lf 126455380754476) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 105015642742935) (lf 9298167940976811344028) (lf 1720444884831944766)) (node (node (lf 837756402579759250) (lf 15033983072) (lf 837756402579759250) (lf 837756402579759250)) (lf 1144019321196232862) (lf 13134568226422340206628) (lf 3326247)) (node (lf 11476983971) (lf 7315628109) (lf 62129722662957) (lf 3318163))) (node (node (node (lf 1122437) (lf 17046683655) (lf 1122437) (lf 1122437)) (lf 8707709976289488437388) (lf 1008925627905638552) (lf 811059)) (node (node (lf 14295441541) (lf 131953475846196) (lf 14295441541) (lf 14295441541)) (lf 1531963) (lf 140202833862871) (lf 141304291885296)) (node (node (lf 1302559) (lf 15302516836) (lf 1302559) (lf 1302559)) (lf 11953868503918561476612) (lf 13208337187768711561254) (lf 3473719)) (node (lf 12148121765) (lf 1695943) (lf 132507057823917) (lf 3457383))) (node (node (node (lf 918828892453707908) (lf 126454038577176) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819226791) (lf 1810525) (lf 8255266875)) (node (node (lf 118207768879251) (lf 139650191573046) (lf 118207768879251) (lf 118207768879251)) (lf 103916399599773) (lf 1585320401457250336) (lf 3514795)) (node (node (lf 8191210140627843104918) (lf 125358687682646) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 14027382981) (lf 15638257893) (lf 3162439)) (node (lf 15503515811) (lf 16174948497) (lf 62129856897071) (lf 3252619))))) (node (node (node (node (node (lf 155653) (lf 3473785) (lf 155653) (lf 155653)) (lf 127005875298467) (lf 6107603027) (lf 110620845065368920025317422)) (node (node (lf 647215) (lf 98966515908636) (lf 647215) (lf 647215)) (lf 62125695688749) (lf 51133398294557) (lf 16980598971)) (node (node (lf 118209782145171) (lf 13893058618) (lf 118209782145171) (lf 118209782145171)) (lf 139100905971869) (lf 123710025212065) (lf 3244301)) (node (node (lf 53330676293663) (lf 125359358771296) (lf 53330676293663) (lf 53330676293663)) (lf 14027366537) (lf 16175145189) (lf 3162443))) (node (node (node (lf 4630585349) (lf 3473791) (lf 4630585349) (lf 4630585349)) (lf 58827831877675) (lf 14832804037) (lf 62129856946257)) (node (node (lf 10805715085) (lf 98967589650476) (lf 10805715085) (lf 10805715085)) (lf 3959873587) (lf 139103053766869) (lf 141304224522429)) (node (node (lf 50029725442067) (lf 15301640256) (lf 50029725442067) (lf 50029725442067)) (lf 69823216705567) (lf 15504023779) (lf 3391773)) (node (lf 725166411895472272) (lf 1925325) (lf 16846250155) (lf 3359063))) (node (node (node (lf 1122439) (lf 1695879) (lf 1122439) (lf 1122439)) (lf 11068532859376786243596) (lf 999917328870719638) (lf 132507057660081)) (node (node (lf 14161207443) (lf 102266661453876) (lf 14161207443) (lf 14161207443)) (lf 104465886920854) (lf 69825498701915) (lf 140204578693311)) (node (node (lf 1279072873855819802) (lf 16107724912) (lf 1279072873855819802) (lf 1279072873855819802)) (lf 565315) (lf 130307497435301) (lf 3457325)) (node (lf 55528357404707) (lf 14832738501) (lf 68726792429613) (lf 3490145))) (node (node (node (lf 1155085) (lf 100065759117336) (lf 1155085) (lf 1155085)) (lf 7449468971) (lf 6107586587) (lf 1859795)) (node (node (lf 14295670917) (lf 12214362166) (lf 14295670917) (lf 14295670917)) (lf 105016045559979) (lf 9371954918371161194702) (lf 3187075)) (node (node (lf 6375858207) (lf 16913129596) (lf 6375858207) (lf 6375858207)) (lf 15369674949) (lf 1071984270166999238) (lf 3277119)) (node (lf 15369281669) (lf 53331750395921) (lf 139104127590573) (lf 3457387)))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (lf 15637733541) (lf 14295916691) (lf 140203907735783)) (node (node (lf 1695889) (lf 10469531676) (lf 1695889) (lf 1695889)) (lf 62125695672337) (lf 53332555767837) (lf 16846250171)) (node (node (lf 7896026205551422750854) (lf 125356808634426) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1135011022429913244) (lf 9445746397716005191888) (lf 3244303)) (node (node (lf 35736342732817) (lf 126459138850916) (lf 35736342732817) (lf 35736342732817)) (lf 1044949476048404616) (lf 1925227) (lf 3342667))) (node (node (node (lf 1122437) (lf 10469212167) (lf 1122437) (lf 1122437)) (lf 102815948431523) (lf 1540282755446358086) (lf 13577312605488510992464)) (node (node (lf 14026940553) (lf 13087637548) (lf 14026940553) (lf 14026940553)) (lf 169328347856932) (lf 123709890863261) (lf 1153060609606779068)) (node (node (lf 10404369013426501148690) (lf 17046683712) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 105015911309471) (lf 15504007331) (lf 3522845)) (node (lf 1335331) (lf 1925315) (lf 68727060930667) (lf 3490135))) (node (node (node (lf 1122313) (lf 14362402902) (lf 1122313) (lf 1122313)) (lf 130304812916909) (lf 15101272279) (lf 9445818464107209818288)) (node (node (lf 12147990675) (lf 12080242740) (lf 12147990675) (lf 12147990675)) (lf 4362526745) (lf 69825364451415) (lf 1153061709118423230)) (node (node (lf 103914654638235) (lf 14227767375) (lf 103914654638235) (lf 103914654638235)) (lf 1630403) (lf 1062975421309026468) (lf 3424565)) (node (lf 55528894275589) (lf 14832738445) (lf 139104396091627) (lf 3424613))) (node (node (node (lf 9887797121270329483268) (lf 13087473688) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11879702699) (lf 16846135515) (lf 8523849851)) (node (node (lf 1237015) (lf 116560447045686) (lf 1237015) (lf 1237015)) (lf 1126004373065261226) (lf 1843297) (lf 3252619)) (node (node (lf 14966595743) (lf 123159530176596) (lf 14966595743) (lf 14966595743)) (lf 125908377182341) (lf 1071983720075411622) (lf 3440961)) (node (lf 1368103) (lf 15101206733) (lf 8855504637150434525356) (lf 3375473)))) (node (node (node (node (lf 1335431) (lf 3441021) (lf 1335431) (lf 1335431)) (lf 127555161342116) (lf 8043744303020015894674) (lf 140203773485231)) (node (node (lf 927837191354318982) (lf 116558702215196) (lf 927837191354318982) (lf 927837191354318982)) (lf 132503030849709) (lf 51132995575837) (lf 208915598884972)) (node (node (lf 10268893321) (lf 139650460008506) (lf 10268893321) (lf 10268893321)) (lf 35738356244527) (lf 9445746397715736690848) (lf 3522835)) (node (node (lf 53330676293649) (lf 131956831289446) (lf 53330676293649) (lf 53330676293649)) (lf 647245) (lf 109412288176133265261609002) (lf 3244369))) (node (node (node (lf 13221601413) (lf 12080701492) (lf 13221601413) (lf 13221601413)) (lf 1053937981860438178) (lf 119311441649815) (lf 132507192107241)) (node (node (lf 7674638256168252833928) (lf 117659287601196) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4228309015) (lf 139103053652125) (lf 69826438225983)) (node (node (lf 102815008776339) (lf 14228676692) (lf 102815008776339) (lf 102815008776339)) (lf 140200551833775) (lf 57731139018789) (lf 3211559)) (node (lf 11208532131) (lf 6241787981) (lf 68726792478765) (lf 3277149))) (node (node (node (lf 9731907717) (lf 15436144742) (lf 9731907717) (lf 9731907717)) (lf 8707655931444491223180) (lf 123709622493337) (lf 1007699)) (node (node (lf 12147990681) (lf 123157382692916) (lf 12147990681) (lf 12147990681)) (lf 532533) (lf 123710025195735) (lf 141304359002337)) (node (node (lf 14832345229) (lf 15033172047) (lf 14832345229) (lf 14832345229)) (lf 55531042086981) (lf 61029942616103) (lf 3359031)) (node (lf 15369281699) (lf 778319) (lf 139104127639725) (lf 3359079))) (node (node (node (lf 95118293049477) (lf 117657945423896) (lf 95118293049477) (lf 95118293049477)) (lf 11745452199) (lf 14698569883) (lf 8523833451)) (node (node (lf 84022336846697872777953286) (lf 126456051843126) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 103916399665325) (lf 12986944728738600452128) (lf 3416479)) (node (node (lf 12819095703) (lf 138552693194836) (lf 12819095703) (lf 12819095703)) (lf 12027736546106338197510) (lf 7584161895) (lf 3178821)) (node (lf 10847144907794593103878) (lf 123709085556881) (lf 62129856929895) (lf 3482023)))) (node (node (node (node (lf 873787397950718084) (lf 3359103) (lf 873787397950718084) (lf 873787397950718084)) (lf 127555161325704) (lf 186922681647172) (lf 9372026984762365821102)) (node (node (lf 3288473609) (lf 126454307012636) (lf 3288473609) (lf 3288473609)) (lf 132503030833297) (lf 105181121517887267174711324) (lf 141304224768189)) (node (node (lf 972865490711134344) (lf 1695808) (lf 972865490711134344) (lf 972865490711134344)) (lf 69823350956079) (lf 7181475939) (lf 3408153)) (node (node (lf 88521223381137) (lf 139654083887216) (lf 88521223381137) (lf 88521223381137)) (lf 12175328519692063703106) (lf 15906726059) (lf 3424597))) (node (node (node (lf 73735) (lf 524295) (lf 73735) (lf 73735)) (lf 26941055082509) (lf 999917878962176198) (lf 132507191877809)) (node (node (lf 1237139) (lf 131952938975276) (lf 1237139) (lf 1237139)) (lf 104465886920854) (lf 9298154428528259072156) (lf 1720444884026638398)) (node (node (lf 981871590655615122) (lf 15301640259) (lf 981871590655615122) (lf 981871590655615122)) (lf 1144019320927797406) (lf 107598382910851810972958756) (lf 3195179)) (node (lf 15235080355) (lf 100344827939109294114897932) (lf 68727060930637) (lf 3342687))) (node (node (node (lf 10268844169) (lf 17046757502) (lf 10268844169) (lf 10268844169)) (lf 3288719403) (lf 1794139) (lf 679987)) (node (node (lf 14295670937) (lf 138550545711156) (lf 14295670937) (lf 14295670937)) (lf 34638576050203) (lf 123710025162911) (lf 141304291885280)) (node (node (lf 4228128799) (lf 15436734566) (lf 4228128799) (lf 4228128799)) (lf 11953940561512599404548) (lf 13208364209916567142438) (lf 3359035)) (node (lf 11611185285) (lf 1827023) (lf 139104396091597) (lf 3506535))) (node (node (node (lf 253969) (lf 131951596797976) (lf 253969) (lf 253969)) (lf 16040452263) (lf 53332555817045) (lf 8255135803)) (node (node (lf 100615985504407) (lf 12482773050) (lf 100615985504407) (lf 100615985504407)) (lf 139100906021037) (lf 1585320401323032608) (lf 3522821)) (node (node (lf 1318945) (lf 126458199326806) (lf 1318945) (lf 1318945)) (lf 14564253893) (lf 15638257893) (lf 3211591)) (node (lf 12282355879) (lf 132506252353681) (lf 69826572574767) (lf 3375481))))) (node (node (node (node (node (lf 286725) (lf 3506553) (lf 286725) (lf 286725)) (lf 127005875364007) (lf 5704933395) (lf 132507192090855)) (node (node (lf 9961593105864873607174) (lf 100066027552796) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62126769446959) (lf 68725718605853) (lf 17114816747)) (node (node (lf 118209782210711) (lf 116560715481146) (lf 118209782210711) (lf 118209782210711)) (lf 139100905906333) (lf 123710025113761) (lf 3326221)) (node (node (lf 18143888220177) (lf 126458870415456) (lf 18143888220177) (lf 18143888220177)) (lf 15638143185) (lf 16175145189) (lf 3195211))) (node (node (node (lf 4630618117) (lf 3506559) (lf 4630618117) (lf 4630618117)) (lf 10994736874783114616866) (lf 990910679573217476) (lf 62129856946225)) (node (node (lf 14026940557) (lf 100067101294636) (lf 14026940557) (lf 14026940557)) (lf 3959840803) (lf 139103053766813) (lf 139104127525053)) (node (node (lf 50031738724379) (lf 15435874368) (lf 50031738724379) (lf 50031738724379)) (lf 69823216672815) (lf 15772459235) (lf 3440925)) (node (lf 1008894837821505688) (lf 1794255) (lf 9224444023324234498218) (lf 3408215))) (node (node (node (lf 1237127) (lf 14227767303) (lf 1237127) (lf 1237127)) (lf 103915728511147) (lf 123709622509781) (lf 9445818464107210014928)) (node (node (lf 10537345171) (lf 12080119860) (lf 10537345171) (lf 10537345171)) (lf 4362526773) (lf 53332690034719) (lf 140203773386943)) (node (node (lf 10478164982626875817996) (lf 16913031292) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 581699) (lf 1062977070778040516) (lf 3178801)) (node (lf 55528894275619) (lf 15906480325) (lf 59930162339885) (lf 3514795))) (node (node (node (lf 24740957921293) (lf 102264782405656) (lf 24740957921293) (lf 24740957921293)) (lf 4228243495) (lf 104576584825608357357961242) (lf 16779067602)) (node (node (lf 810733705035399300) (lf 13087719478) (lf 810733705035399300) (lf 810733705035399300)) (lf 105016045559963) (lf 8265145767599913156766) (lf 3195139)) (node (node (lf 10805829787) (lf 17046683727) (lf 10805829787) (lf 10805829787)) (lf 14295801989) (lf 1071984270166999206) (lf 3350935)) (node (lf 125906229502117) (lf 62128917192721) (lf 139104127393965) (lf 3211631)))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 1204357) (lf 1204357)) (lf 11879637129) (lf 14698602707) (lf 132507192058031)) (node (node (lf 1433759) (lf 13087506460) (lf 1433759) (lf 1433759)) (lf 62126769446929) (lf 53332555702301) (lf 16846119099)) (node (node (lf 1253401) (lf 126456320278586) (lf 1253401) (lf 1253401)) (lf 1135011022429847708) (lf 8302034753247350751392) (lf 3260687)) (node (node (lf 53328528777233) (lf 131956697071716) (lf 53328528777233) (lf 53328528777233)) (lf 1044953874094915720) (lf 7315742763) (lf 3457357))) (node (node (node (lf 11074084997) (lf 10470088732) (lf 11074084997) (lf 11074084997)) (lf 129205167038635) (lf 1540282755446358038) (lf 13577312605488510992432)) (node (node (lf 11879587985) (lf 11543371820) (lf 11879587985) (lf 11879587985)) (lf 12685058213) (lf 139103322218653) (lf 1139548160517701820)) (node (node (lf 102815008792731) (lf 1597519) (lf 102815008792731) (lf 102815008792731)) (lf 140200551866551) (lf 15772442787) (lf 3359011)) (node (lf 2617548835) (lf 1925339) (lf 62129722712109) (lf 3539287))) (node (node (node (lf 13745036271621) (lf 15033491552) (lf 13745036271621) (lf 13745036271621)) (lf 130303739076749) (lf 123709622509721) (lf 9445818464106941382832)) (node (node (lf 14295474323) (lf 13893009460) (lf 14295474323) (lf 14295474323)) (lf 532535) (lf 69825364418591) (lf 1153061708313116862)) (node (node (lf 12684861595) (lf 14228774996) (lf 12684861595) (lf 12684861595)) (lf 1728707) (lf 1062977070777794724) (lf 3473717)) (node (lf 10773348923200854310916) (lf 15906480269) (lf 132507057873069) (lf 3457381))) (node (node (node (lf 95117487743109) (lf 10201194520) (lf 95117487743109) (lf 95117487743109)) (lf 11879702695) (lf 14832853147) (lf 8389615723)) (node (node (lf 47830433718291) (lf 117659958689846) (lf 47830433718291) (lf 47830433718291)) (lf 1126004373065261210) (lf 53332690051153) (lf 3285391)) (node (node (lf 10671579287) (lf 125358553464916) (lf 10671579287) (lf 10671579287)) (lf 8412670172895966150788) (lf 1908841) (lf 3506497)) (node (lf 56628540137507) (lf 16174948557) (lf 9298226494919463764140) (lf 3408241)))) (node (node (node (node (lf 1335443) (lf 3473789) (lf 1335443) (lf 1335443)) (lf 1044931881714614408) (lf 1744981) (lf 140203773452463)) (node (node (lf 1187857) (lf 117658213859356) (lf 1187857) (lf 1187857)) (lf 16174686383) (lf 68725718556701) (lf 208915598884956)) (node (node (lf 14563877015) (lf 548928) (lf 14563877015) (lf 14563877015)) (lf 35738356244511) (lf 9445746396616225063072) (lf 3211543)) (node (node (lf 88521357631641) (lf 138553901154406) (lf 88521357631641) (lf 88521357631641)) (lf 745551) (lf 16040960235) (lf 3342673))) (node (node (node (lf 1351813) (lf 12214255623) (lf 1351813) (lf 1351813)) (lf 1053944579064430763) (lf 122609976631447) (lf 141303419363565)) (node (node (lf 3422773267) (lf 123156845821996) (lf 3422773267) (lf 3422773267)) (lf 3691307031) (lf 9298167940976811344076) (lf 1720444884832075870)) (node (node (lf 120409073901723) (lf 14362001475) (lf 120409073901723) (lf 120409073901723)) (lf 140200551833759) (lf 59930162274341) (lf 3260711)) (node (lf 11476967587) (lf 5436448781) (lf 68727060930661) (lf 3211615))) (node (node (node (lf 10268778629) (lf 16107233392) (lf 10268778629) (lf 10268778629)) (lf 8707709976289488486540) (lf 14564368537) (lf 1007667)) (node (node (lf 14295474329) (lf 125356405981236) (lf 14295474329) (lf 14295474329)) (lf 434201) (lf 140202833862875) (lf 141304358904033)) (node (node (lf 14832607389) (lf 15034081376) (lf 14832607389) (lf 14832607389)) (lf 46734412128261) (lf 13208364209916567371846) (lf 3408183)) (node (lf 99517413499043) (lf 909391) (lf 139104396091621) (lf 3408231))) (node (node (node (lf 112711552966797) (lf 123155503644696) (lf 112711552966797) (lf 112711552966797)) (lf 12819226795) (lf 16846119067) (lf 8523833435)) (node (node (lf 84023517438318590189256710) (lf 131953610063926) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 103916399665309) (lf 1585320401457348640) (lf 3449251)) (node (node (lf 14966579351) (lf 139652204838996) (lf 14966579351) (lf 14966579351)) (lf 15503909063) (lf 7584161893) (lf 3195205)) (node (lf 11745419427) (lf 16175079633) (lf 69826572574827) (lf 3359091)))) (node (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (lf 1400875) (lf 1531274456545771588) (lf 9372026984762097385646)) (node (node (lf 5435957257) (lf 131951865233436) (lf 5435957257) (lf 5435957257)) (lf 16174686353) (lf 123709890978005) (lf 139105067180253)) (node (node (lf 1269787) (lf 14227767360) (lf 1269787) (lf 1269787)) (lf 69823350956063) (lf 6778806307) (lf 3522841)) (node (node (lf 123705863938201) (lf 139654889193596) (lf 123705863938201) (lf 123705863938201)) (lf 1695949) (lf 16040943843) (lf 3473749))) (node (node (node (lf 188423) (lf 1105984) (lf 188423) (lf 188423)) (lf 59926672416781) (lf 999917878962176150) (lf 141303419347177)) (node (node (lf 1269907) (lf 138550008840236) (lf 1269907) (lf 1269907)) (lf 12752183462) (lf 9298167940976408625308) (lf 141304358887615)) (node (node (lf 981886983952621714) (lf 15302418532) (lf 981886983952621714) (lf 981886983952621714)) (lf 4362592305) (lf 13134550210374361710628) (lf 3244331)) (node (lf 15235113123) (lf 14027432133) (lf 68727060930605) (lf 3375457))) (node (node (node (lf 10268844169) (lf 85772107743256) (lf 10268844169) (lf 10268844169)) (lf 3288719399) (lf 6376104027) (lf 1666398938913718322)) (node (node (lf 12147990661) (lf 139650057355316) (lf 12147990661) (lf 12147990661)) (lf 11585104751532957909034) (lf 140202833862815) (lf 141304291786976)) (node (node (lf 6375612447) (lf 16107044943) (lf 6375612447) (lf 6375612447)) (lf 14295867589) (lf 13208364209366475784230) (lf 3391803)) (node (lf 15369347237) (lf 1958095) (lf 139104396091565) (lf 3539303))) (node (node (node (lf 385041) (lf 138548666662936) (lf 385041) (lf 385041)) (lf 16040583343) (lf 68725987057755) (lf 17114833147)) (node (node (lf 118208171548823) (lf 12482797626) (lf 118208171548823) (lf 118208171548823)) (lf 139100906021021) (lf 123710025212121) (lf 3547567)) (node (node (lf 18144022470681) (lf 131955757547606) (lf 18144022470681) (lf 18144022470681)) (lf 14564253833) (lf 16175145191) (lf 3227975)) (node (lf 15503581351) (lf 8855446076609906966672) (lf 69826438324327) (lf 3408249))))) (node (node (node (node (node (lf 548869) (lf 3539321) (lf 548869) (lf 548869)) (lf 8486322024707295297670) (lf 14430150867) (lf 140203907735787)) (node (node (lf 1302673) (lf 102265050841116) (lf 1302673) (lf 1302673)) (lf 35737416605713) (lf 53332555767885) (lf 17114816731)) (node (node (lf 6715326495144419672198) (lf 117660227125306) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 851282596235411612) (lf 123709890961617) (lf 3162383)) (node (node (lf 35736342732825) (lf 131956428636256) (lf 35736342732825) (lf 35736342732825)) (lf 1044953874766020804) (lf 1908965) (lf 3244363))) (node (node (node (lf 4630814725) (lf 10200743943) (lf 4630814725) (lf 4630814725)) (lf 10994736881380318601250) (lf 1761367) (lf 62129856913489)) (node (node (lf 10805715081) (lf 102266124582956) (lf 10805715081) (lf 10805715081)) (lf 3959840787) (lf 139103322218709) (lf 1153060609606910172)) (node (node (lf 10404224882845128286226) (lf 16107044928) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 96111964126363120197550110) (lf 15369789603) (lf 3473693)) (node (lf 1008894837821505680) (lf 1925327) (lf 1941613) (lf 3424599))) (node (node (node (lf 1368199) (lf 14228185172) (lf 1368199) (lf 1368199)) (lf 95119232770189) (lf 14564384981) (lf 9445818464107210014896)) (node (node (lf 12147957907) (lf 12080144436) (lf 12147957907) (lf 12147957907)) (lf 3691421721) (lf 69825498701911) (lf 1153061709118554334)) (node (node (lf 1279072873855819788) (lf 17046683715) (lf 1279072873855819788) (lf 1279072873855819788)) (lf 680003) (lf 1062977070778040484) (lf 3309873)) (node (lf 55528894341157) (lf 13758931085) (lf 68726792233005) (lf 3375461))) (node (node (node (lf 24740957888517) (lf 10201071640) (lf 24740957888517) (lf 24740957888517)) (lf 7449468967) (lf 14967087323) (lf 3080296)) (node (node (lf 954848893111255172) (lf 12214460470) (lf 954848893111255172) (lf 954848893111255172)) (lf 138001528627387) (lf 9371954918371161129118) (lf 3219847)) (node (node (lf 10805829783) (lf 17047347326) (lf 10805829783) (lf 10805829783)) (lf 15369543813) (lf 1044962122311188646) (lf 3375425)) (node (lf 125906229436549) (lf 12396644407632502292496) (lf 9298240007368016167116) (lf 3285391)))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 1335429) (lf 1335429)) (lf 11879620745) (lf 14430134419) (lf 140203907735727)) (node (node (lf 1695903) (lf 10469629980) (lf 1695903) (lf 1695903)) (lf 11216124826914795126800) (lf 68725987057693) (lf 2072701)) (node (node (lf 1261025489527685128) (lf 131953878499386) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1135011022027194524) (lf 9445746397716005191840) (lf 3293455)) (node (node (lf 53330676293661) (lf 138553766936676) (lf 53330676293661) (lf 53330676293661)) (lf 1044953874766020744) (lf 7449960547) (lf 3178833))) (node (node (node (lf 13221568645) (lf 11543830572) (lf 13221568645) (lf 13221568645)) (lf 102816082649251) (lf 1540278906820018198) (lf 13577312605488242360368)) (node (node (lf 14027071633) (lf 13892943916) (lf 14027071633) (lf 14027071633)) (lf 12617949348) (lf 139103053717709) (lf 1153060608667254972)) (node (node (lf 102814874558611) (lf 1695939) (lf 102814874558611) (lf 102814874558611)) (lf 140200551866543) (lf 8634112179769926238370) (lf 3178789)) (node (lf 2885984291) (lf 1053962173398220994) (lf 68726792478821) (lf 3359067))) (node (node (node (lf 1188959098322862084) (lf 15301640199) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 6936768500368374268044) (lf 14564384921) (lf 9445818463007429755056)) (node (node (lf 14295670931) (lf 116560312827956) (lf 14295670931) (lf 14295670931)) (lf 450585) (lf 105784551419033653416149022) (lf 1148555359906676926)) (node (node (lf 14832345243) (lf 14362001487) (lf 14832345243) (lf 14832345243)) (lf 1859779) (lf 1892455) (lf 3506485)) (node (lf 11611185315) (lf 663631) (lf 139104127639781) (lf 3506533))) (node (node (node (lf 95118293082253) (lf 13892780056) (lf 95118293082253) (lf 95118293082253)) (lf 12819243183) (lf 14967070931) (lf 8389615707)) (node (node (lf 47830836387863) (lf 123157516910646) (lf 47830836387863) (lf 47830836387863)) (lf 1126003273486385306) (lf 53332689952801) (lf 3326211)) (node (node (lf 12819095707) (lf 126458065109076) (lf 12819095707) (lf 12819095707)) (lf 1630279) (lf 62129454243941) (lf 3522881)) (node (lf 56628540203047) (lf 14027432081) (lf 9298240007367613317292) (lf 3441009)))) (node (node (node (node (lf 1597587) (lf 3506557) (lf 1597587) (lf 1597587)) (lf 127554490237064) (lf 1531274456545771588) (lf 9372026984762366017742)) (node (node (lf 5435957261) (lf 123155772080156) (lf 5435957261) (lf 5435957261)) (lf 11879686289) (lf 68725718491165) (lf 1711436586065690716)) (node (node (lf 119307280507017) (lf 1597504) (lf 119307280507017) (lf 119307280507017)) (lf 69823350956091) (lf 1859683) (lf 3277079)) (node (node (lf 123705863954589) (lf 139653412798566) (lf 123705863954589) (lf 123705863954589)) (lf 876623) (lf 15906726115) (lf 3375445))) (node (node (node (lf 1613957) (lf 12214919222) (lf 1613957) (lf 1613957)) (lf 1053944579064422562) (lf 118211661586583) (lf 132507192107217)) (node (node (lf 5570256915) (lf 125355869110316) (lf 5570256915) (lf 5570256915)) (lf 11437260579116744491030) (lf 8265136760400524181660) (lf 1720444884832075838)) (node (node (lf 120409073868947) (lf 14362894422) (lf 120409073868947) (lf 120409073868947)) (lf 860289795624386718) (lf 13134568226422340206660) (lf 3309863)) (node (lf 15235063971) (lf 6241755205) (lf 62129722662989) (lf 3244383))) (node (node (node (lf 10268778629) (lf 16912539772) (lf 10268778629) (lf 10268778629)) (lf 8707709974640019669132) (lf 15101272217) (lf 811091)) (node (node (lf 12147957893) (lf 126455917625396) (lf 12147957893) (lf 12147957893)) (lf 532505) (lf 123710025195679) (lf 141304224686305)) (node (node (lf 8117414157133615939724) (lf 15301640271) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 55531042021381) (lf 13208364209916567371814) (lf 3424567)) (node (lf 125906229436579) (lf 1712335) (lf 132507057823949) (lf 3424615))) (node (node (node (lf 918820095555379332) (lf 125354526933016) (lf 918820095555379332) (lf 918820095555379332)) (lf 16040452267) (lf 9224371956933029675162) (lf 8523833403)) (node (node (lf 100615582834835) (lf 138550679928886) (lf 100615582834835) (lf 100615582834835)) (lf 139100906021045) (lf 12986944728738600452128) (lf 3482023)) (node (node (lf 14966841503) (lf 123159664394326) (lf 14966841503) (lf 14966841503)) (lf 8486466157489704943750) (lf 132506789404901) (lf 3227973)) (node (lf 12282290339) (lf 15101206673) (lf 69826572574823) (lf 3391859)))) (node (node (node (node (lf 872488965) (lf 3408255) (lf 872488965) (lf 872488965)) (lf 32438747504683) (lf 186923151433796) (lf 9372022478413690945710)) (node (node (lf 5436088337) (lf 138548935098396) (lf 5436088337) (lf 5436088337)) (lf 1080961229026328720) (lf 139103322218715) (lf 139105067180221)) (node (node (lf 32437673631771) (lf 14362001472) (lf 32437673631771) (lf 32437673631771)) (lf 69823216705591) (lf 7181492323) (lf 3195163)) (node (lf 123705863938193) (lf 1679555) (lf 16846282987) (lf 3490133))) (node (node (node (lf 319495) (lf 1597575) (lf 319495) (lf 319495)) (lf 59926403915789) (lf 972895731106496662) (lf 132507057856689)) (node (node (lf 1728659) (lf 139649520484396) (lf 1728659) (lf 1728659)) (lf 12752183446) (lf 1826911) (lf 141304358756543)) (node (node (lf 1286173) (lf 15436636262) (lf 1286173) (lf 1286173)) (lf 4362592289) (lf 13134568226422339960868) (lf 3326251)) (node (lf 1017906985415508131) (lf 14832771277) (lf 62129722466349) (lf 3408225))) (node (node (node (lf 1187977) (lf 94568200896536) (lf 1187977) (lf 1187977)) (lf 4228259887) (lf 6241869851) (lf 2056419)) (node (node (lf 14295474309) (lf 102266795671606) (lf 14295474309) (lf 14295474309)) (lf 11585104751532957909018) (lf 140202699612375) (lf 141304157569248)) (node (node (lf 6375596059) (lf 16107823216) (lf 6375596059) (lf 6375596059)) (lf 15369609413) (lf 131407277777123) (lf 3506491)) (node (lf 12148056197) (lf 1712209) (lf 132507057627309) (lf 3359083))) (node (node (node (lf 647185) (lf 139648178307096) (lf 647185) (lf 647185)) (lf 1450033) (lf 53332555816989) (lf 16980599019)) (node (node (lf 118209782161559) (lf 13087752250) (lf 118209782161559) (lf 118209782161559)) (lf 103915996946589) (lf 123710025212113) (lf 3383707)) (node (node (lf 35736342749213) (lf 138552827412566) (lf 35736342749213) (lf 35736342749213)) (lf 15637995657) (lf 16175145191) (lf 3293511)) (node (lf 15503646887) (lf 1728595) (lf 69826438324271) (lf 3424633))))))
set_option maxRecDepth 524288 in
private def p2483662 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24ce4998a6f127128fe53b811d01d6027404c80950046012c00e8a3f1192233446a8a6d119e29bc4698457023606640498a7904da2b3e1378acd857629c253cc21903f629c616688c0947f04fc06d8a3f148628dc0f08a79018e006c0fb8a7108ae2b2e5638ac9859a23aa563ca6f15770b344774a7183c229e4063811b146e09b414f81e114e2006c4d185490a8e06e41af86430baa17241c7830d07b2024c1d781690d1a0bc2521c95912da29bc4c1845702360664521809304da085a51fc21904362aec0d981e108ae28fc562ca6f13052b0e24a8ac18ce21a5255fca71055e092c2a34abd8f3620043924abb8432011c10d80c7155626c253bc04d14ee219a546c243151a1a4a55bc7f3102929de15a80eb013a026404a80210046012c00e87d314ed2a76558892294cf0d8c2a447d3907a245c55b8a670ada16242c08587124e2494491851915621f1c37f87d30aae17dc49582c911c22aec48e80c915392aee41e891b14de248422b811b0332024c55d83330575299e55b883d14ce247455781cf042e07dc55c4a67956e20f448d8a6701260a4410c8abb83f62ae616488e0956f20f448d8917118a295c0ec8a6f1242115c08d8199018e024c00d8ab585222ace0fa821094cf29bc490845714cd2ac628c85710a792a4e54987cc947f24f451f896c955f11540648aad80362aae1a4834b07192aa61ce892f07ae0f641b6838a879b093c12883cd00ed2a9e37c8804954b1f343f9879c954707dc15d47298e521f1440b4a7794ee22a2550c5190a7a1f263e48a818de61ff43334a77803e008c010809b14ee16242c08587124e249429d892294ef0074025801f0046008404a8099013603ac53b88c5107a246c48b804d00f6000c00082c901e6238438a86e71502247422a80c914da046c00d8a8503ee0aec54fc26f152b05a40494a818e3e026c04c807b0042008c00f80031502117c2498a94953b006c54dc1f705812a6647a853b11e52a5e4b8853b12dd2a5651a812b04820a843a18a9385561bdc3a64a9187ae0f641c74a81828e1c9437a874b0f360aac32d841c94ef22a453b8923152216242c08a809523245c41e82a914ae268c48d8a4b1242115c08d8199055a024c10b826d04352a3e37e872a951b20543f987429497292c5284a8b93721f22544c7ed150f20443e44a6d86c629b42a480c903a6006a542c21b043206cc0f44a83928614ec49f4a81924e14ec4924a7f83a20aba53ec7c90de61fb43184a7b930a14ec4c34a778b0e078453b8a7986920d3c2a44a77946e161c0f08047055229c42a385a704861d0c37b8727028e295c51b858703c2086c1368495053e17544944a5b94b6107a53ac6f30f7e13ea539c38f071a0ef41b64a718a4e031c00d4a6f94a2122c52d4a6d8a4e28fa535c401083529a612081470e861fcc3934a678332046a532c375071d298e2b685810a7a146443c4a6190161c7a52fc11b14bb115c22a844f11a6233c468848b1472296e27d8a27944e1e6252cc8a90532249a52bc8c501b6247252ac8a301b622c2525c48b1495294e2f186a894a3122c20f4a4f883629364e587fc94971e6c37a8725028d28d603e80050e760e6451a42b580f601f402682b50e692926499801a948f07842a64a4587ea0e3a521c8d5127a268251fc0c9003514ee28c85b90ade090c51f853a948311541c64a3f8e8223fe40087ca907323fc41c801a947b1b4c4904a3b946e248a51cc401083928de2c381e1042d0e661cc8125044d28d63c2871f00fe01ec0038003025628ce111839a8e6b0014001800101e607c438b87e70e69280e50183409463286c3de417182e204ea517c08507361c244058784945b0af41608173021128ae33e86a88f871f143e14a2989ea203c513c8110f7d2896203843e9447277c3f64a2194361faa501ca0310351f5e40087d6943f03dc15f4a1d8916063c27a4a1b903a206a50cc2af019e26c250bc801104128563418664942720043ff4a118a4615ec2b24a0f8aae28364ec87fa9417131c27a475790021d5a504c1ff057a159c2b4852904fa186a503c42d140b20843d3c8010f4d280e40e8766825f04bc1774a01895612841d749ff8dfa1d424fec40708751fd632e86950fea207440649fb93ca1d3a4fcc4950d2927de0d0809293eb1fd432e49f38802125420c4711810a1bc438849f1891e13d24f7c06f016527b614c821293d70d4420d49e98bb207942a349e7937e204a4f2c6f90f3d278e12c8255036a08da4f0c76913bf204440749dd8aae276e3e389d9903a1f4a3a9c81d0ea5275e0f089d58b0a0a7410d80ab0c9d274e3ff88010ed527460a3814300ce048408f870380120214372880b0e111bae0a3814300d6048438186e980121bac37449cf8fe61f323b7c6fd0edd27361968306939720443cc49c9893e12a41d749c7810e022419b49c580120e6c37487f90f0d270e25386a693830eb425d49bf8dea1d2a377c0090de21bba4dec6710d2526ee40789b990221ff24dbc2990c8d1d16042828f0e0e20243a249b583b20aba4d9c6850d0e0eba4d8c1d103be006a4d7c57f03fe08621d5c3ab003526b61f0848d09f5130623f84c109e926ae1b184249353269c4c585731319269e2ba857113252696478857511e9268e15789a1818e035c0e8801a933f20dc165c2cd10790b1616282cb10c1) (q (ReplayFast.packedGroup 6 0x1bcc37a86f90f7e1d043cf84fb048229ac243847b04461bc407a4ad789b21b2a559c9230aea249a0a6c14d05da28fe0968092883b046c0ca80c51565090e0118099013603ac169824308aa113c46788d114d610743cc414985fa1a0c08d8149147d090e38c801d0096025407582d31066233446482cd04862302548c22b05dd295609883ae8fa70cac15f47359522161c52a4719824e03ac04d8099003e2b5c39a88888de31c641cd86f10f151cd600f8099013603ac0938ad7118a0074025801f0046008404a809901360274075812715ae013403e807b000a000c00081410e4a1c9c37a86f70e961d0c16482ab01e61cd415087150dce1cec09487d311512b7e26386b895bb07ec15d4ad795ae2b6e16988829567024c00d8291039e2aca51fc2ed05de05a451f4ad785a62b5a56cc29101252b5e0a08723083b0b3437988c105b71da41a0822f86220afa0a6c0c5003608bc175814d05e10ad619682be8487046c0ca80c50126006c0fa82c0844f07ec19482ba82530904121858d044d049e02681290132049c15a885d0136008400f80e110e210743cc879b0de61bd43b4874115aa0bd417f886510be219c16d824095ab032c569c82910d626c41574a5b8912296a566c2af019626c2094c12701a604a238fc311068104a602580950132027415a8127009a01ec06d8893083a1e6437987bf02521186166888882532244416888d01d60074001800101e6221438a86e70e3e04a4230889708ae046c06381991362006c04982bf03ee09bc1084127809a049c27bc86105a6219a230c46108be13da093cacd118a0ad40938acf11112b4622a891c824f000c03d82b50002013416480f30e2a1b9c38f8127054200844fd841c959f035448e4acd856a03ac04e8099009a01ec025800300020b3416980f311061c54373871f0252118422f8a7711a613dc3df86f30f32107406a88ce883b0ad4026807b0046000c0008a6b01ea1c54373871f0252118c22f841c9597286c4064ac7843206cc10d4ac583f6024a55fc29504312a8614c81dd043529de22b819d023529a60628aa893f727ec1554a3f84ea024a51ac1d3042d28660ea8a428733204439142b5809a008401182b5073215b42c0858710f22a8443b4399809a0ad451f886107320074414886b14ee012c50c82ad042e033c00d81f70e530b3443146ff8baa151a1dcc2990bba193a1ccc04d056a21c41cc80230132027453b8a6f10ea112c439840108361e6c37a87410e4a1e5c37f881b147e218404d809500f6008400f804b0006000453483f5156a217c12182410e52051c2d383b908f212543228a3510fa17c437386a70e2a19a433e80f310fe0c6435b4a69859a2a8c4314399856a01340118099013a29dc4388a6f10ea28fc430813f0136025403e807b0042007c02580050006000416680f310c61c54373871f0e762a8c1fa8ab510be1ca455f8479028e29a439183990de604ac3b482db85b60d0255fc50b0a2a05ac0d147298daa1b5c43f887d092a19ac0a387290d292ad60ec8aaf8532086a551c0eb10f62a8c15d8217043209bc0ec829e954721bc41480eb03fe07ec43c80930ae629ec43f85f7153318bc54bc7ef15071bd43ff866694f70cd415f4a79878a0f0c3534a5d83fe085a521c301055d28fe1698a76856b29dc16982b493b7115c227896b14d625da499c67d0d4d0ad60108023056a15b449985810b0e235c55088d4926703ac49980470582267a499ca7701d6027404c8023003a036c4ed845712662b2c56882c093b7012c07582b50b0e036c2c0856d14ee027404c80950042008c00e811b018e28fc0ec89db14862a8449f4a4381b6046c06381d900362954521813f034e05a45518aca93b7256449e89db0036290e0cc8ab5012528fe15a85870b02162404d80210046007c51f893d150622aa51fc0eb0096046c00f80230042026404d809d14ee0ad42c485810b0e036c51f8199018e025400e801b1362290c52a809303ea084413782bb059a2a644524a55873a0f5c1ec836d0711290e53b80eb012a012c4ac809303ea0844166826f057623c251fc9db147e29bc54b8a54947f29ec45a49db958a25b215ac09d0132008c025801d056a20fc0238049106628dc06d884714e629bc22b884c856b29dc15a80eb013a026404a80210046012c00e8a3f148629744ed4a6d8d120bc2527c375087d276e08d8a4f13b62abc0e7821715a6086a4edc8d5119a23244678a7314de0dbc469819901260a4410c81fd13b6235a527c8cd11920774536821b119e0a4453780930332234a521c0db03b2085c10d829914f2115c2278933157e290c1668ac712d6261c4bb85750802293c3334ac794de25c4475857503fe199c4b78803139e2ac253cc1d90436036c5558a79157e290a52fc66b0b861a4a51fca77056a03ac04e8099012a0084011804b003a28fc5638a5f14ee007402580230042025404c809d01d60ad451f8ac70a622a144668ad3159a06645678092959b04fc0758095034e05a45664ad3919a09b4049819911a629bc4678aaf03ee29c2563c0db14f2115c49989a1042e2b1c063801b03ee2b22563cac715a3031c554c1f7003529e629880db1552046c0638aab1362006c10b81f514f206640494a798a62006c53981f906de29e453789db12dd29e64c289db8ae2146455889db0ab1) (ReplayFast.packedGroup 6 0x159435e82bc966707fc030821896631ffc40087ee965f01841c84b2d8a561992273c43f088210342734a7594ea203a595c48f0d292ca616b887e964f1e2c1cd4b2584660bc2591c4a308ed2a5616082bf04f22a52590c16b08ce140c2734b1f83f60af2585cb0b16292c760688b1b818a006a58cc7cd0a712c5e030838c962b122420c4b138ca61062588c2ff055d2c3e2008b0d88322c2e3cf87c5102e1a5234bc69701321062584ca230c612c1e0fb8a2c960b1f3429b4ab7831213ea3e6cab70f991c762da86928dfb1bf438e47098e120212581c5190aa92c061f48aff810a1e3c404870695fb1dbc1a04af184d608d256ac67d12562b5442d89490d060b3416b88f910fe2bc403080c701ae006c0fb82c1057a084407d826f06712bee0ff82bc95f30c044da4af78cce2a2c3794af587820efc3574a4d949a1062579c1e1055d2bc633e89a190b625244d047878f0e0e6a577c7fd02992bb607f843e95d70c4415e4ad58cfa2b5446e4ae98cbe2b9e2c3854695cb040c1604ae381fe0afa570c44f02352b761af854495ab19f45514acd81ee006a551c2d312551e260fb82bc8ddb0e6c3768788951b07ac2ac4a7d84e606e411b49c98cbe14944e486a694df0d9c2a449f7833227da531c0ff0581296e29183750af2159a52bc57b0425292e33584c7091228fe35c8acb0d2928ee29c86510d2528ce33282f1081205b409d49e7903a1e8a4edc0bd08da04ea3b1c70d0fce1d8a4d8c5750b6a268e33389bb0d25225e0b580ad01251f2e0f088988f07078c1b585488e97181c3a4c5cb0c891d0e269840d08751d0620484248e770a5404947358a4a151202bc05706ca0e32393c35114d51c8e2c4864e8dc71b8c3c1839a8e3303fc52746f58bee131c35d46f38a3214e2373c3e50c61171e2c083768a7719ac34942db85420aac4f386928353200440941a5834a021c0d44249880210b2120c5190aad050633b82dc824f195435c40f38c1e0a54326409b84f609c410c4099902601ee400879a809b0ffc21e40218042024c096832b05d900861148240800b08a451f4001809a00140008866803f17dc31540078a4e151a000c04d000a008c010809b013a14ec43e80010ada16242c3887b10ee16d453e8a6280030134002801f0046026404d809d01d6049c29d887d0492050442e82d310c200041668863000e01ec070887080f7296c5358875089621ca003c7990de60b6a000c04d000a007c01080990136049c29d887d0492050442e82d310c21bd417a82ff10ca217c3388a8d0b4e170c43b81e1000215341b1887080030134002804b003e008404a80990136049c011809d05a62184124814110ba1bd417f885f0a7621f417a88650ce22a342e1887703c2171c2d985a710de21ac03f807b000e000c0008a5b10ea0b3407988630e2a1b9c3c28aa307ea0e6c1c8845b06be151c29283ae8def1e141cd46f5809a001400f8099024e09240a0885d05a62b54430453b800a013400f8127013209240a0885d05a62184435882906062b32124c7230de61da402680050132026c0758341059a0c4415f886284870bcc176424186520baa0a4c24902ad04a61958092800b049c0758099012a0084011801f009600740a4800501a620f41548a570252248452588888253036c22b8889122e046c38c81410332031c39280931362006c37a81f50f9628ec10b8ab100fb160449240058292034c0a480db013a0264011800508ae01f4416884714de213203ec005089e115c075814901b6049c04e809b0132013403f807b0042008c00f80070006000403e888d1126225c44a8a5b14d6227c3cc879b059a1bcc37a89a301e61efc3a082f706021c5427c84fb110e2204373845d090e09043c28a3280fb050439187250de61bd43b4879b00fa29bc4ed40058096052406d812701320084011801f003a001441f8047009220b451b814110a229cc39285810dea214c3e58ab0800b03ac0a480db024e026c04c801f000a224c0a087230de61da403ec341059a0c4415f88ea800b007402580eb0292036c38c80c70236049c04e809b013202540108023003e090c29d82d901d60524093809b0132013403e807b0042008c00f8005000600040a087230e4a1c9c37986f50dee1da43cd874314d603d438a83410dce0b34188873b02521cd41a5834d087e24da39ac2bf114a0bcc4d14719925e1cd2121c0c70236090c29dc88d1362006c29d809302d20afc37cc2cd110914ee0fa8a370422085c44c8291052a1604440889d0a76226a121c14114de1c8c39286f30dea1da43cd8a6b0682090c1668311057e237a121c1410e461bcc3b4811b06820b3418883170486069c4778a7b1311090e063811b0332024c56e88e511da23e44d8801b09b207d421e82110cc209c436741498e32090c462883d0291107615082aa829b15b43334149803a008c0108149012a026404e844f08aa115c20e814d12391bc61978331012505364908a5b122e246c490891f125229ac17e86830f32053437987bf09f20b2426388e1065a24aa20ec44f08aa247448f88fb14d60a844fd4149809602540758917013a02640118a77159e246c490841d14b60524494441d81d6012c53b80eb013a026c04c804d012a01fc03d80210046007c025801d000e000c000841d159e22a447d892105420aac3a4874b0e9e))) (q (q (ReplayFast.packedGroup 6 0x1ff40a9822d124d054e02d8089135e187c0a9401d803a09bc1888051107a1a3c20a87e7157212f452c829716c6024c495832b02e619ac489880d103a206c35b85f7124a018e0ff82c0803b0144444868f082a1f9c25c84790552055447d830b05aa219c00e883d02f627dc13a8ac110321dc43958751028e107403181c1049d00760aa88fb0ce20a84347805105520c2c1888889107a245441d84150fce2ae425e84790f462d8c4958ac1101a206440e87710eb6206c3a882dd05be1adc20e821d035e16441318121038208941e6873d003a1ba23d1c15511f619c423c8089010e016c19c84b5124e26c456086099246203c0ee881115de086a25ac68f082a014425c8ab900b611e436a84570f4505561888051107a1a3c20a87e709722ae423c832d06520cac49580930cd61a54406880f103a204440d87fd0d6e0b5443389f70be220f448b805b02a6249c2fb892503fe084416081cf03b62b320a9c3fb029a02cc0a9824d0435054607f8440825f2a840494051896a2ae425e8479122e246c5008051025e2e7c47d815514b104be02884b51236245c500883d157212f423c831105aa219c52c829716c604a449588fb0cd604bc5658ac080a312d448d891714022ae423c82d510ce01445cf88fb02a21746493815596ba08b20a8c15502a108b65a88b9482a32ae425a891b122e280416a886700a22e7c47d8671095611e4560880d101e2074408881b0ffa054449586d51735054648d8917140217340ce883d029a054c2f885a10c121ad412a84bf00de054404980fb02f1054e32385090c9101460aa8050825f20f448d89170d6e17c42fb892503fe14a42b5856514c6171a028c311033a246c48b8a01107a1284255847900a223ec15086711582203440e875b05ba0874097892b16c626cc0378b5b04aa142427f85950d8d04be5ba89270942245c48d883d1402014447d86710622054c2e889b1124501460ce868b045a04a4097805096eb0c4448d8917140220f42e68b7b125605540a9c66b1236245c23c8b7511f60a84560880d103a1d6c16e821d02a609525cfc2f9173b1a2c11682ea973726cc30386c896f71b545bd8b6297332a043484b91958215b45404b49877e0f243254aa1808a011c15d44b58d1e105425a8ab908f220f45508b4911f619c4560880f10221ff416a886716a224940ff8b9105220a5c04980fb05812e460ff89b11246077452b4b49907a1a3c20a84b515720b544338129052e2d22590c22b00352a8655c84bd08f2249c5c888fb1582203c16a881110ce1ff452c86670ada01844d78aa116412e5e2b88922972b2bec4924b9386ea24925c8c83d0d1e105425a8ab9097a0b544338a59169204a6562832902512d2617c8b49163b01bc5a18b1c96f70fec5bd4b8f8b0a193a5c6c4cd099628ba5baca01045a1a2c12a82f916e92e2e2ec81dd0a992e2630886c8937726ec34a491388f22b045bc8912970f0dd422047e7873a0e9425d47638ec60212386c7e70e192e162638b3a9707070412c4005800a095225ac39d074a12d25c0c9091226131c48349ef87f227ba5bfc1db04350db61a4836c943f287c1b6839096fb15f4305864c96f7181c2e6864a96f319ac34a4b778d160eba5bac15105dd2dce07c843c96e31ffc40088130d312c864918571124912f655c8479097a0b54495866b0d2a204c400879b10ce1064030891b07fe100448f844f01fe10f4590811a96df0f741ec856896db03ac1244ac5857e0af407d8ac496d700d40744b698be21ada5b3c06102352d9648f8b3588021062554c0eb0585287e1a4834b070d12f650f82d515722cd425e88668a071b3436583dd0b3e0af40ff8618897b20f448d823908f212f4554850303422d92554c917123620f455484790f46141c27e8b65053a2d6c1e589b30d8e181c1d784a1006300c403c4b6596c61b343078b5701252aa602d805516c60afc15e80f715512d8e199833501251e8e41e891b122e046c07580ff01f6247c20084190f2e20743d1842d097e144c1fd83f1012626cc19986ca897b20f448d8239124e16f434c880f10221ff4333856d0aea15cc49189250a4607fc57d806108ae12f42b2821913ee1b1414f8b6187ee144a59ac4790daa249c2de8699101e20443fe86670ada15d42b98923124a148c59a4b5f93ce1fea532c06114c92d764dd8ac096b7016c05949c1874627025aac58516a717242928546943f0b5420a868f09722d245a98b5510ce2ae441e891b16b6161441e891b143e0ccc19a809301a2031402d8ac70035287e41e8061167a2b1c0f18a1f00352d6e14e829501262d6619a8b5781f60afa5aacb5308f20b5443389230b861a64164880f11c220443fe8667107a246c2b68571124a07fc030821916820a54049833505792d4e16a847910ce249c2de8699101e20443fe86670ada15cc49280610592238457d81ff065a085c47d81c105b719c416d4b518ae6199a5a7c6950ca6105a5a6c401085d2d2e1b385870a992d261cf83a909692d1e34c8a819502203a25ec1fd0c2a159225cc4bd074212e20d4c1a90d292d162d0823287e7078c2a3405180de2d0c00d805103b602cc12783f3045a0eba5a1c1cf0456093a5a0c29d00be086259fc2b904312cf616a821b00c2219a59dc66b0d712ce640486e100111dde3fc8776966f15d43334b3583fe) (ReplayFast.packedGroup 6 0x1ffe196868905d51fe628d81488fef14740a44137826e0ea23f9c0170fcd1fc600b87d880430be4010401b90aa006a3f2c84d0fc91f8e42b87e28fc320a43f047df906e1f7a3ecc83d0fb11f1641987c48fcf211c52447b990961ee23d7c8530f5d1eae41687aa8f4721443d1479f90b61e7a3cdc82f0f351d8634087608b8f0f642e343af90860eba3b2c8410ec90d2e024834a86ef0f641bb477f90861dfa1b9c3d106e50dc61e8837086e70d141b94371868a0dc21d7c83f075d006600c83ae802300441d74017802e0eba00dc94300351f9649c801a8fc7251400d47e190d6006a3efc8e500351f6648b801a8f8b232400d47b9926e006a3d7c93f00351eae446801a8f4724f400d479f9292006a3cdc8ab00351dfe497801a8ecb24b400d43a98752006a1a5c34b00350d361a6801a873f0e7c00d43498692006a1a7c34f00351ce63b287388e431d9439047058eca1c12042c7b901091df63dc877e8ef31fe43be46f790161bda004c80b00111dd640587748e0f2024383473190121cc23b8c8090ef102e63b880b880531dc4014465d902219723aec8110eb91e363e287aa8e171fcc38543bb8fe60eea396c7f30fe11c4e3f987d88e1f20743874465903a11920d8c81d036119763fb865c8b271f842c9470f8fbe164a385c7e30b2511963d7846487771e341dd41b18e5a06c205cc7130171021638780848e0f1c1c04246fb8e160212014c6fb005116461ea85908f332aac539478b869e27223b1c58916811d862048b2280af115402b474b8da21d2a379c5710de5171e1a585c68c07018451b41f1807e07c20f9c03f03e50fa61e783e886b70d0c1ad44d187aa180a267c3d309a10d661e984ce809f0d0c1ac403b8076013a1b9c04106e50dc6020837087cf0f3c1f340f5807a03d22e8c32d0ba11d6e1ed889687fb0f5c1fe4109808a0422085c0450215041e02281068c330f7430c4207808e081a209c34d0825185e1ee86168c370f7430d461d87ba1872297c34f0a5d13a61ed84e889cb0f6c27244e387b6138a1bbc34b06ed187e1ee861e8ea309dc5a2414f829e276a39fc5f704811cbe3ff87fd1002204440987990e1b2c4c34a445f88be199a372c3750ac51b861ba8b168c131c3404245d18d121b3a193c763064d163605d817880131b94004445f8bee1ffc50b86b6873712fc36742558ee21d82094c81d0eb500160028ab9107a246c09480ad045a0b545628866845b02b454f4225901e26e45a841298252001455c883d12360b541168866843b0a5c56c4129800a09bc55c883d12360074347812912420b544338299052e2d8c04986d902ee115c28741cd8a4e06fa094c1cd025223ea0e6c00504de2ae441e891b06561742002c00500a106be32c853882a7040c15f4005800a23ec0d78889092a2b0440c87710ea210740e08153150106be00288fb1572073433388070ee21d440d7800511f62ae441e8917083a0704068821d00b629a4108421d907a246c56241af8ce21ffc40088130d2a12443fd881d0eb60a8418882df08be06ba0e6c83d122e054c0ed81cf163506be1888671054220f448d8919122a08e43fd87ff100e207440087710eb6206c409875105ba1a4c20e821d0b4e16340e081af04a60e6c037878b16c61d94495873f0d6e098c112412989122b0440988010f3620643b88751101e20443fe880d103a1d6c33882a1122a20ec11c831102520b720a9c56d167904a6244841d162a107c33381af080a14cc0138009039a1b84404872e800b2ae441e891b000a04a40d089f706522b12094c91b107a04a4444849502a6044415f4153924205ec347831102d20cb40d3892b0db602bc3358695101a203c40e881110361efc3fe86b709f6199c2f886270ada19344934129833604a2002cab9000a249c0a98889092a095415f82bd01fe07fc48f8925080229345a84255924e20f448d832d06520cac49580930cd6016c34a89b10c11054e55c883d1236245c17c8b1d0251001655c883d1236245c00e82a9000a09544908153057a0afc56281f701ee0fec00d806d16b5054e41e891b082a0ca4195809307f6115c0a94255907a246c48b8255057a0afc56281f701fe03dc02d891f003610040ed8b1504361e163cf8aa70299095641e891b06220cb4194832b1256024c525805b123e091e07f8ae0800b0be400283290656024c037825502ae177c2e68a54829320744fa400582920012039c22b05d5001617c807304aa001403a82470f09001617c800502ad095617c806f04aa03140688b208f0b0ba4175813116ed052617c85df0b9a0ebc098814905d11cf634582ea80e70be412c825100e608ac58d472b80ba27ba2e8c297012516461cd86030f0a202c3f244bd94361fea00ec4bd003a22a2284c055023506a63ff866b035100c65ad83cb006112e608282be896b11ac23386ca879b0f241e5825486172c7c281415380b62d6c08d806d01ee03a200ec01d00a30b54433401d82a62ae4028801d107a1a3c20a87e7045b0a5c56241539572014400e883d0d1e10543f384b905aa219c0a981a1158905560ed821082a72ae4028801d107a1a3c20a87e7158a2ae4347841500a212e400e87e7138211e40a9815511f612d42e84155907a245c0a98689057e0af407b81f7003601b45ad850909fe1b2a0a9c479125619ac34a880f1022)) (q (ReplayFast.packedGroup 6 0x314624a8b0c989f1a0c17b82ec989b22141818b75910a032c15781d116e928a619f8a2898970f141b64c498be215a2623c91f051222ca5dbc401098e2edc2fb81eb140d311648e82891161310e4928289117131064f2881318212ede2fb8c2f176e1f5c0758821057e0c4437a4c3f884a033c1a44c3d880212542e18696987716d461cc5190ade14e25ddcbbb09e90ace26389e7143609241598ade8c5318a42ab4c3782021f82616cc2d058e2382616c2d1185930d61ee83db0d8d30ce2ca861e976f131c2fb8c2f0fb61f5c3c68821176e10b2618c2a3063e0ada617c5190ade155a163c8c5058e219a616c2c5118130ae02f821a82db05b40844c2984060b02416c4bf147d0cf633585f70a762e7c406833d105906be0d782aa984f00bc1b64c25842602a410b4c23875a168417780c1027530860c7866b183f123c5144b2b8cd62caa60ec52303c6074c1a5856698370cb4186481d9122207260cc58106ea15a260bc6830d1a2c8260ac27504f206fa609c1d7055d304658986908837106c32b853688ff11fc26184f497db0b4c47d4a2581f60b0a224c0ff0892289258ccb1914bd12162428bec96732ce43b9804e981f03ec08d4c0d80c2086a605c1c50dd130262ee8306980f181429486e4980b1814294856497d32fa43494c038c161b1c0bb86c898030f7c3264bff8b1219325fec05f071529d653a86988b6719b42d986928b7716d429d45ab914e170c485428d851a16ec2d54bfb8d7228c427a49b393661ada5fcc81f150e14da5fbc85b0bee26ca5faca1b10b52fce4f38b4c97e317dc4874bef88fa2fb6337869497d703ac1604be98ca214da584cb090d312f9e2de86988bf717ec2fa8a2e961710042448b0a945328a434a4be5805600d410b4be38d7a09f419c4be183d6156a5ddcbbb0f7d2f7e0758b4c97bb15bc2fb8b028e7f15bc39f4bdb8ca22e625ecc0eb02f6046a5ebc38917ab0d4429b4bd382f61c7a5e8c6ab0c7a1ab25e7c3c306d92f3642d86510aa92f2e31488430ce61ada273c44109ce05dc25c4a27944e13d2503c2bd05820c440758a070d752f163398bc4979310042154bc7880e10925e2c675145d2f0e32b855490870f944214bc18c9e1914138861e977f16e43164bbd8d02128c3554bbb939610625dcc4c709e12ede3298b94976b100420c842b13961e92552c537154a105a5d9c4070cc92ec61e1854c975f077c0e888388dff161437f4bad851216f41a089e10d252eae13c827b0d912ea613981b904651cee14e873a974f076417982ae974b0d441c44ba383d62baa5d0c3710ef21e1a083c167020d1dd61fa83908e03013c3ba87008c27184c3644b9f8a76288e511862c9737273c40a8692972b131c35a4b7b8a6e195c20b4b778a4e27a25bac88501ba1f7a527c103081e293a0bec11f02fa050a1c2c511070a143a0aec12502b91476152851d0cb9222e30386850d8d20ae415888b145d2d7629582030ac917fe2ff86b696b709fc3164b458bea1ada5a0c3cf07a613c21a3c3470686105a59ec3cf07aa18aa49dc5230af2151a427c9571276213c5174b238be61552500c9c9140216dc37b4aff8c5a18c41338aff07cd2c864b180190022005c3f147f3929a1fca58fc5d50d4d2c7633f868110812136577884c963721042ed8926962b17742f28ae095df17542f08ae192be00640088017003521364c689590bb60064008884c95b323642ea88d4959b22742ea88988fe31fc44544ac1831a13ea435c63110d60f9438444999492106437684989557032c06e87e0954f0c0c4444a9f898a13d251eca3d12552a26544899b0dae2622544c6d30da2261a539c3cf07aa18ba1d9c3b30762107a536c301060622023fbc34d069e1992371cb270dc61bbc3b982a50fee0d6a3d9c3cf07a613e2376c419076e106a24cc6ed0f6612622c7c58f0d69120e2018125090629242324a698622216a52ac3470686106a4a9c9530dae2572525c92b0da2249a524c40308ba10620aec40308f6130c232415b82b6057435c4a3787aa0f4c35a49b98cee13244dc486b8c6218b41f0886a942f19dc19085fb0d6d28064e4853f06a61bda4fac3170d7127be18b889693b717dc35a49c98b52146c29c49c1880611ec20c49b986461ae248bc917103d26ce510862c8fe700443f949498be21b224a2c3030d55210648d8840903b004440e494386360c7437d493f87d21b8c3c7493d8cee0c5c56f4847919a211a49cc5950c3124de15e82c102e624be05d8108925b23a400c8011002e1f7a48bca870a71244e544862c91cb122c20c48c98cee2b7a455c015001e039a44bc67710b5223635a8a05085521ae2fa86f690b717dc35b4829802220a242ac5dd0d5d214626184c9145d13be27786308363088429081b0907f22bc45d85db002220fa426c0170f45212e2028418908f006400b80110f89210600c801700221f623f8c6ab0d021abc2f285d31236210400c87f083ab0754157484387c228ba420c6ab0d5e19fc34085e5002120fe00b80190f3520be2d38630905b286c35b48298032005c41c481d8032005c3d5404d897e01323f9c0190fe51c0e10f870290371e5c3de8811883e13ec1a883df0721203e30885628b570a142d58a2e9017073c0fb82c1057a03ec194809300b60a5c108473d84561cf400c48098a4a1992400c32d14d9) (ReplayFast.packedGroup 6 0x20a65408ac2835306a433345638b6a15d464d43dd8cd626c21ecc3d907ba148c2bd856287b70f6c48d45d1974e22ba1edccb3037a0f6c2b689130ae6256a1edcc9f07b20f741ed895b03fe15ac160852b19690f6e0de8c9f074e0e941ce895f10522e9c45785bd05120f741ed85d112ce17dc5cf4b43851216f45cf4a03950620824afc68f193e0b644af895916e6078415780d701a6031c186877f03ee149c0df82c1048a044c108495f995a26c40de49518b7a1a4a4a6c4c7049120761ed83dd0cfa1b3a31eca03112d0f5e20084c71775026620b80990d210c260f086fe837b06f443782d7123506f65b783dd07ae06f44af863d0c8a0c2436a845712360f641ed881d12a2110407f8cb2903b258c4b3866b12360e941d3839d05a62334069881d01b62bfc4a6430996de0f741eb81bd12be18f4322864916860f6c1ee8c9d0db6174465c8299061132e614c8cb781a60c32655c0f7058132766588c9d11992dbe1ee83d7037a257c31e86450c921b4436b891b16de0b4c16b88cd10de32761578a7f03be32aa5b7c95504fe259c48d83a50122023c1d3839d059a0b4c16b88e9119a21bc17b830312060ce440e8317031e0d043b38a1b127a2b8c4a84a91811e053c176419383261c4231ec58912bd06f64af81bd074a2c5452a8b6f0bb225642d38a910c7a0a6464e8212995b0e941d383db073a0f74338866b105217444b34c9d83b232b2548ca9112b615c464e4b6f92be06f41d28b1514aa0a642d383d707ba2dbc326856d193b268c334866b186a259a5b7c95f037a17641d28b1514aa18f465888cd16de1ff464e88e9059e2ad4030886e993b25640ff8c9d12b52dbe4ef85a7174e26f448141bd923606f416982d7059a233443788e903ee2dba65ac0bb0efe035c5b94cb3859a23a2655c0c70efd06f64af83a7073a06f42f6891b1956078464f4cab874e0e742f6891b0b0a085c16688e90582044c5b941bd92be06f46558b430122023c659867d0da230d257bc57115ed32ce19c82bc995f1f2429c4cab995e32c446682af03a232aa658c2d3123532be17b8cad993e246a655c91b0d060b4c46682ef055e077c05e877e837b0e9404883a7037a2c5411a8233194e246a654c2f7055d329e1698c7b119906f61d3839d037a2ea42f6891b05a60b5c466860310dd327e16988cc96e70b5c43741bd92be06f4115891b05a60b5c466886f16df031c06b877e968723a4166891a922707fc5b741bd92c602441d38237046a06e40de8912952315fc5b749138bb22564489895b120619c42d385711345244e1ec83dd0ad51cf60e981cf0bd50cee14485b9190215bc48942e9985a320c049425780ea084a10ecc9f1871008654882f9002608ac01082e9168608b40e7821d04ae04b439e42e985f208ac010833b05d12a4617c8a910456008400c833b16e5329600e891c9517080c15e473d8792055a345c68b0d12186a03ac2710c35008654882f900ea008439e433b825a0876009821d1685093654586f2804308ac0098a9105f201d403780190de214b45b9868b02de008419d8c1504fa09342d24ca38d520f243554a9185f204c43468a90994319d426186b50c4613c264fc5f7122532762b88666993712245cc4b75827e2dd25e5c6b904d21ad25d0c1df0fbd2dce34582ee9643103c5b94aff892a2c3a13acc2d057a06fc13a833894e712fc2e84a558bbe1734590480b879e2f2a371c03f14e5126652a8498868b0d145d045ef8026202a0b0c4890cd61a544068a1b172a279c20084c70856204c03d8417102e1f0c56f8269049205841ea803d09ea13c404f86fb0ef20dcc1d887070f1e17dc1f445e98bd20e8c2f7434386861b8a539ca7315fd12661e984988bf70f542fd4843879e210a5c6c3d31719120e33d848290a30f4c4284ba187a62e82611c68b18452ce61a18b389057223c4154a9598d22a5238cc44f0e3130762bd8c1c960f004c583415d8cf605720d8c2a50361055614b815498c7161c6314c5d8b0e317241fcb15107d301e2be8c069557034c5554b158ba62c52577c5cf15dd203e294880e9053240c4144c178d16305a2e3c0490b8d0dde02483769647115c3ba46ef880610143778781164e0dc45914c9988ce13a264bc0bb0235325614c86489927123c34c410b810e016c085811a9787279c4ec8bc3085d323e16a8c8e9923161c10d415580be05525eac5a717a9323e16b88c49743131c2618ba0991b161c2a2473586c6161c39a4c8b94262d42644c67f0b9e1aa2643c5bd131d32163eb8821112d28b66348a2c990707ec19482bc9903071c63fc5b9187131f629581f90ac931ee17b8a7e960f0054583470f84461c3a63cc66b0d6d110e2078103088530b6160817305790b1661682c498ef19ac35a4c758c9e30cc3264bf381d62fca639c689065a1b222c9c5f30446164a638c401092a1a5a637c4130cc931b63c687ce952716e40e38a93187131ae0e881df069929d6247818f14e92d3e4e589df169d31a602280470581319e1098c25053d30ee0fd833305792e6e2da8b9b187531962ce866498c701641b3838a98c317c450346018b7a14ea0b6c0c102d90b161628862858f0c6c30086b6858b0b141634c5f820229ea62ec05918b7078c10d4c59878a193a62bc4011777063c2458bba98ab07440ef879e98a717dc2b785b5173d)))) (q (q (ReplayFast.packedGroup 6 0x2a024bfc1d103be1f9a486c1d103be1ee22a8c7c3100908be08b8cb5089e1154117896f12f6131c2a8890d01a624f4518889a8aa3131c4b780d30aa232e2117c06108aa32d42278377045e131c4b4897f17020c5c65f80d3112a063c2458ad10cce15c44bc896313e92b4618b86770ff6201c4028a1b0ede1f0c4f786b7068213ec4be85f104fe0f7c10d86490716077c0f08c4a92ff11544b4806101a622540c7848b159a25fc33586951026205c03d8a130f86199c27d856d07be0e2c1a8841e959b0bdc53f89f5818e035c3dc422f88aa2b443338b510ada15c462b80d3045e32ec0308acd13ea25c44b6860303c2258c2ea8b1a93eb27d4518ca3114392b360308acd1132180c0f089631637011c5748ca693eb10045dd8b1a845f08bc48389f50f79315e0698c570aa232ee65d89731842224a65dc40102c22eec44f4c5792d22254117897909161efc0f089df055e0bdc5bc897e95a31fec4028a1b0f862b44069822f163624f450e890495a320143e187fd13be034c117855115a225cc595889295a320143e18a1d02c2227a2a8c2f714fe031c06b87ab18ae1f9a117c969143a225208bccbb022e131c227891e822f32ec65a8925045e03ac07f80f701f6045c568891f107a09244f387fb0cce2d442b68571124e248c2f7896318ba1f62117ccbb196a24946628889089e2b4448f848b08022ed420c87971396286c3fe86670aa208bc35d4cc5997632d4492844f123e018466187fb143608bc3954cc38cce15b42b8892312c6034406287d88e57018441e88c90d761bd459d88fb0be2249c49482270b1203443e985ef01261cac54283f90baa192265dccbb08aa330616988ce93eb286c4fa4cbd82c2236a65dccbd01f603dc02280eb00c2113c65a8cbb19821fec4f3894d04e533063338b510ada15c416988d511b2258c2f78c5d0f8932fe2b686670ff6286c2c48bf1098e2e044f7897c915f2a8445782c297e315b42c486670ff6286c35c86bb0cee2fc265ec44f058207dc65e8273098e10045dd8ada997b03140688ad699770b4c46b49f58cee27d265cc16113292b163418ac484e70b4c468405d86520b0c13982ea8087010c02e4b698cee2da265ac1ff022a0b02659c27d0ad532c606380d70fb1307e0c78c1e980309fc6004cad98d21a0c653c0c7193f035c3fb4beb89162cd23bec91f098e07fc4f38a1b0efa194c5f5842c993b0b4c4694c4982aa1f1261ac0d10f89305e26389e717d609225c3c22d04211df60ff8aeb15bd1cde3be8736807b00f40208b4d10912c6e44a893d110d2b5e16987c4949f060c27a4a05898e23245028248946b07fc1608c2d022e2a5248dc5670ad214a403a480f83fe14ac0e88274805b00b401c838a8e33033c07187f68883136407f844d087a198422080490da6246c56b827d146a0fba270ca95124d014e2278052840b12bc101c01100322c6a029c0ff06ea1c64527857914b62e1c407840d008e081410184e1069a024c0298010973f0fe45be4b898d0a2e225b9c1ff058526de2bf89b696df1a1c26f86c696c705dc19b4b6186be152258dc0170fc12b1617d86a88d87198415f86c308792a562f789ae952318542b54a35873a2d8214dc29b0e57066c3954a238c8a02c43234a098bc6152a4fbc09307de12e24b3cc6907de0f624b1c1f71469257e04481a680bb0174049495b94461a4a284c0550a1208b401a821092ab0dbc624491b8cfa1b4c363456b8ad6171c2b249038c2214a42b548e98b9e152a404c68510112336291866486d712bc1b542bb865a0aea457c1fb01252246207866486d7005c00880190fc90da61b5836910df0ebc40ec01700320d223c5c5270cc91dfe305857d0c891cee49385cb16351c7e07581eb06220b0a378c16d05d91a9630585648b4712bc42042e98b4606fa045c08b05d10086045802089cf022c27345ef81161cea008c08b0021005e04580168ba3022c2f7401981160062116c08b04590fbe0458b6287b7022c37843d981162b12097c08b025d0e9e0458a94874b022c3c5439d811627da0dec08b1411024e045809280a7014c1b083ef0721064660e8a56829f00dc2124091815602c410c408f806e0e22045c1bd07b2246c65888cd011632cc1ed8963037a18841d3839d15f2023c4818c1705ee1ab415781e10bd5023e0de891b07b6258c57c88af0512201c3b787fb14360b64047881d12ce19f461a86d312aa063c0c8889101a621ba045c3db12c632c4466891b100e1dbc3fd8a1b074a0e74045814f0ba20b34474808f12ce30d436986a3096e29fc06e80cb0efd023e481891b037a024404786b113de0ce457d895a8ba3240c0de891b0ff6286c1ed89630122023c33e8ad5067227bc4ad82cd15f623a20a7c91b0ba208e41ed896305ee0e7460b8091011e0e9c6538233029e0bba045c3db12c606f448d839d0962129c4488955031e1a940458c1705ee1c7a045c3db12c606f4048808b074e0e74481881d04fe0a24457830103b2278c1288077001e08da352c3db12c612c4448891b094e25540c781bd0d4a240c40e828915f222ba40ec3db12c620741a046a587b6258c34e86a50962224448d84a712aa063c0de871f974e22bc54882890e3d25661a8838a8e1717d4385481d86220c5c40e896687cb0f9456049138ce226c21eccb510cce256c2ba83d912b1) (q (ReplayFast.packedGroup 6 0x237c33b8bfb098e23b425f81e1005e0d043b3876b0eda286c50987c30d6e199c27d862711ea1bfc2938b2101ae1f7a017c27f051223d42ea85850dfe153410d8527164200bc3ef4983809a1fa24afc04d11c21fa44608c4d031e122c42a811711be19dc5fd84c71213113c476485585ee29fc06b80c70fbd202e0e88ba08fd30b4c470477d83a61f7a0b7c2eb02de0bba268c84309a216443f483e30e211d1e18288548deb210c27d416f82de04ea147c2eb055e031c06b81b50fbd02863358a290cd628fa042c0a1010a202c3a3828e86d71e6401c838c8327128c1b541838306064a273c1e5055d045e18c831711bd0136026811701b6138655188dc822f013408b8974829b0c4457e411780c2013427088dd022e031c62a89890dea228424584e71302100406b84190f3e272c0fb87fd029a085a37ac0d311b913860268aa2832b0f7c5d2404d809a036c37a8921009a20f408b891d032a33140ff877d123e30b43fd84c7080231844918061166e13820cac061022e013406386f5124a248448e883d09ce0ddc48f84c7032a33345038bb7124d1bd6030804d018e036c37a81ff18d230b454a8581037a29740e881df069522d6063838d0f32180c4b18367008e0d2237ac117009a031c63484e706ee33340ca86f51306261c4c28b810ae617dc33387fb1006276450d872d185e27bc0f589090422022c13f82970c5a16e445a46f586ee031c50684c70dea262c4b7899312be2cda37ac4c7140e2b3c4b88b510dea1fea567c4c7176e26a433387fb13ce286c124893d02c203ac4878999153632b2503c96d131a26a420085f716a2281c3fd81eb13b2286c2ab865113b506566668589032a1e640ef821a941b0ddc063894f109224d44bd896912f214642b880d30cce225406b87fb0ffa20140c7848b0f321ee44ec89cb0f86107c2c481ab083213ec1d883570dde25f2273c0ff09ce2a6c65d495f900a1f0c50e872b81a6226a13ac1f70f12149c13a82e3037d06562f7829d01f60e9c607404d95a2045c395895f107a24a40268cd90efa1fec406866700c228345958888809b24a43358117124a06544448b2b091e203440988171436284c3e1804d06ee247c26381610cce276c278891d0ae2249c1ef8cb91245013607f8061159e046c48e817b161a013427a4195924a19ac41e811719960ddc48f84c7032a03dc07d806102c224746648cd31352249c559c667097a276a4afc72b12be2acc13984c705a6220c61088da95671cac4af80d504e60b4c65e88ce92bf045c07f84e719962a6c4af89d3819203641a5495f85a6233c44188db091219ac65a8c1e8e57045c4e9883d0e56336448f84c70efa1fec3338061141a22245ec891d159e03dc4af4a0d907a2834062895f81f632cc54a8ab28e57045c492895f06ee247c3958c1711112f662458beb0f2e01ec4f387c104922f6427a4c17898e20f466689230ae2199c3fd87fd13ce286c4e58beb123a2b3c07580f701f610b4669865313b6249a567ca9b142b032406c87d88e57131c50a4195898e0184661811b0ff6066c0ca8a1b115e0c443954a15907a3334506892301d615c433387fb13ce09245674a0d818a2a6c06887d892bf249408b8ccb12bd15462a8866692bf03fc08b82c103d6139c1b7895f141a248a4e9cc1713a62852659c1ff0af6307452e49d3822e31a466c82d31106063c0ff82c1185a0af407b89d300aa016c3e280930a5632ca4e9c1ff057a0c4416080f7185a2a5446c858114ba086460e827f11aa0d044e98b36982f045c50a8c6919b203540ff82d311a2233c60b84c708021fec63088d5166e23640308a95032a303a630c1ff18c2284266cc1ff01fe139c5728b73153614241a54ccb818a332a669c06119a50cee2fb833a99a716242f7805719a533460308cc986c6161c1c6498b9316161c1c6896306ce1eba50ac117142a01846648cd106ee0b4c46b88d1110615c4263818f0cce1fec40287c309f20f7c37a838f19af162446c4cd58b12331a669cac71559334650a811701fe139c1b782c103d60b4c46b8a0d8a3215c42ac8a0d0ccd333e50685589993285408b80c51996035406282d311ae234446785710cce1fec60b81f7186928566348117199228541bb8ba3199b01842c38963071e0e341b38aad01ee046c05783a6942b045c5d1895f80c203fc08d8c6915c6257c1168ccd18ba032450a4ccd8b0e018407f811b0d062b8c1d3822d015e317410d839101d2150405f8664999331a408b8cc91745332e07f84e7153603441a54cc980c203142c3896301a22ab25d1c2d311a91bd62fb89d9143630bc5d186f4998f0fe41c744e781fe139a2d1c4a30b45331607f84e7185232fe0638cbb81ae0d2a45ec2f3117929362008a4d0ccd285634180ff080e0b0463487f70376285265cc3630b060e1a65ac04d161932761ef84fa97c327645f047858b7222fa08bc117089e26044c48c9d11ba115403089750802031c06980d718aa22843cf848b03ee1e12653ca810d29327608b8aa298af073c1088291052e024a4afc16912be0ce258dc1fb0421045e08a8b1b022e031c06b8a9b0fc92e060e881df0fc92c6e08b8ad1993a2482399c0090e6607c2117c1d103be1f6208bc22f022e113c48f845500c2247420080c701a6035c44487d9091607dc0e8878588321e1410b4a318ae2) (ReplayFast.packedGroup 6 0xac01b877488c7118c202812a88870c5c432831910c60c4415782bf057a02ec01a879501cd075e18b81d708860e6426189110602229a261c2f71179110e42f8af910f9075e18c831703ae0f5c221811705e62292221c3170622110c45380c71542035c41c81f7057e03ec0898c5688870c4417982f5110219ac15f80ff15fe22ca1ebc86505e6217a0ebc1d707330abc1bdc0c7047707640e881df0f35075e18b8865174e217a042c0850d620024050c2d710e9001e0eb8006810b1ac44af800913c60b5c55d80a1010a1ac4004887d10da21a441381c1059a29c4431867715f2281442f885d031e122c1eb85ff17f621cc25f84c304760d043b387690ed61db450d839914261f0c35b81470cce13ec03480970c4e110a11dc85d0916063c0e0841504760a240a3887b0e4a0dec03d8a1310ee294429986669577028404286b100120c5c53ac1c114e328a465482d710c928a616b887c81431ac4004895f13c60b5c24480850d6200241668863014213244368827091219ac0e086b1055e2de440688191026286c547807b1426107c33383510ada14cc43b82750a92153455585230b4e217443c8a75031e051c5a882c70766025c58044e785e6139a042c6b1082a02123cac2f5055e06cc555423d8bb2193a097c40f020610f2042c23d12be00244f1808506220c6418b831d06360cfc16b886d104e21f44318865091205845bc88731026205c25c807b14261f0c15e8c83025e199c27d81ff012a21e438885730f2a0ecc1f4408585ae021436d800910fa19ac24482cd16f2218c40688191026205c50d876f14261f0c35b86670be215b4538818f10ba28a41568aab04ea2d7443b857110f129c65d6834109f6300443d408585ae002443e885f0912028426184c903b202140c78b1110b90216244866b104e21a44368b79101a206440b8a1b0ede1f0c35b80850681293e64e864a93c70b5c43043cd879a0f2c5a4827713c51e3e0ef81d100351c1e61685ef042117fe2648a4f17f61efc4e58b1288870fa43c8878f0dee1c1c33985fe847b0b5c004895f10c221d41668863140a2174245823d06220c5c15f886501760bdc569423d95f2217c514830305ee0ab442e8865031e0f5c33b887317f612fc11e887b05120d043b3876b0eda286c50987c30d6e199c31384fa847b21741bd8877047a21e42bf81ff17ca2b94073437b8baa161437f854d0cc600dc07380bb08860dec21e4a29855e29fc0f08a07155621dc42e818f07ae21cc57281ff10f208f62b88667100e1ff43b78a8f150e0d040a3823d0de5281e0e881df0fc128161818a7f1555257e004890985a60142477c2650aad17962f2884091d312cc252884090370d4c20f43e1890e0f8427d44998bca1ab2142c6530ce61262026c709050a17ec316400980120134408c8f9059a24aa3aeca7f0eb3031c06b879e8eaf23bc16689208eab17dc4ec8a1b17991c5e06387e487e7149447443e38a4a173c1f94009801224840268aba8013002406d804d07c61c564708609859223121f1c00901b601341ddc2d314e10026026800901eb2a8c47540098776002402683e311c220f4494848902c20b245bc891f118a204c03d8a130cce15b4227806101ea034c44482ad018e035c5288aad06a207e40dd89250a922e5a1f1c2d30aa60f8c166806109122de440b87c31026284c03d88c10cce15b40698885031e20422c8c2cd11d9154e16688f689a3031c3f143bb801201341dd855309a20eec166855391c223dc2448553110a063c5958813102e01ec50987c30cce13ec2b683df083e0d44597455385a62dd446043bb87760f8c268c2c9141a23121f1c2cd077723dc0b0890886ab16e44d9402f851216e45fb40098012281c48e4009945200bc0268a0712be23145068aa705ee122c47d8677063e00242638a0517f603ac0bd8b668013283417b88fb05460c7c18088a9154e122c48f80090ff6199c2b6806101ea07ac1aa82b701d6046c0bd881a86ab15b433b848b1076245448c87550eb21d5c3ae882105be05044dc86b7024a087c11185f106aa248c2ba85710b22134403483530b8a0eea1aac1e1043609b41aa89250a461b921aac54f10b6081c49385270dfd03d6030856d0c06085c491836b0ae22e4a004c91f05460c7c33b883b122a246408687530252286c0ae82df028226e435b8121043e088411183e30f7e1f044e58a130cce154c61880f50e2a002437b835514a1154e2f881eb0aa6306449243e3824226e448f831f0cee122c41d89151232043457e8c3101ea1c5438b86f70c120f8c5604afd8d6e17c40f580611832249442d89270b120ab410b4ad187fe10ea567c5711605293e2648a4e810b13ec1308084945300bc5148aa3859a2472532ca7f018e28fe06b87e69453257c0178a07118a283455382f7091623ec2278677123e1004159c2b30f2e1062506ca7f1961281e166802e93070f541e986ba92bf0b24017477d83c61df2017c04d11c223ac4af8983118200bc4c3caf9114900be42a8117189a063c24588df0cee2fec26388ed099212fc01788f1130e0d043b5876d14261f0c33384fb0ada15c41ef8a6511e5261e590880b0916063c47388e3106a09fc1408289050e23d4383878f130e1f7c0d589d10e4a0e6403d87bf14a213ec1a983e8930f01542c4821a805f215408b8c4d031e))) (q (q (ReplayFast.packedGroup 6 0x188447889a510aa237c44b88230e5a023c4c3409b8cd6216c40f89df037a27e419e403d8e52003e04286b1082a039c01e82d31066003c0ff84570b02018410c81d701ee03ec659809b01fe0b1a04dc061043217bc22b809a83af2dcc116811a811f0a245df400f807a039c05a808508ae018400780ff023606841d3400f80c2021422b82d311ae20cc275841506ee333423189a911aa236433385f7088606f43fd87fd0cee286c4e581d70d76320c0478015001e03a409f82848137026c30d809307462f941fb8a1e858f07fc2c0856b16ba2f941a74195818a30d201ec0e7010a1ac420a803d06aa06540ff8c69057a0b0461680f7008e15ac13e83390126016c54a82c6832b02141aa837712f6115c03080c708c6262c4d389930cce1ff440189cb13be1cb419f899515f222e46218a6b0b720654318433f8cd627e439542c78c361a2c1d68c6e808f197c2958c9e807b039c05a8085082a153c023803d06aa035c1bb845700c2161c45a404d83ee180a01ec415010a153c1aa8377058e194c33986750cee0cfc0698af901ae115c03080c708c622d44d483a50cce1fec40387fd1006279c50d876f13962a1c396803d1306130c2998ca911fa229c4878bf1110e1bb414385b9099a1bdc0264533838208ec63f878e89871e8c63d890a8903169c37943a5959a241a19fc54f0d620d541bb898f0ae2115c030866708c61fec3fe899913b2286c4e585f70e7e1aec0f584bf067d0e160e887e2867f115c03084630db2031c42b841501ae2c4c45a87e308f207441c28b87067d0d5607f83a5153632fa163c54f010a0ddc26180d315f2115c030846313520d5420086670ff6201c3fe89e714361dbc4e5803d13061adc16386b910b617f426584cd128222ec376889d050e28ba1aac54f12f2120445985f7188e0d52249c49306a6105a143c18b050d130e2a78377131e15c422b80610cce118c3fd8bf513310e9622680ff15da31a454d80d7018e0d32143c2870681011e07380b5010a0e9426180d7018e115c03085870c06258c0238aac898719ac2a78085098627e422b8061018e14cc231837701fe2a6c53b80d70f5514ce069889c8987153c40688131436284c59d84bf0cce15b44d483f508ae01841c780c700920ddc07f843d1536035c1a6448186ee25f4231c58914890e963358442837b15bc0de433d81a622620dec5b50679039e35882d310c2039c43e8af9074a21e40ff82bd08c621ec0de887703c215ec508827d18cd118e0ff8c2d058231a42bf8533125d06f60ff82c101d618842c081bd06de0dd44398b3716be2d321d2c0e710fa0b4c4308085090221ec36b846310ee07842ea83a50dfd118e04280e710fa0b4c430848110f61b5c05a85710a3216241fa84c3089631a429981eb03ee07ec231838f0eea0dbc1a885590faa1f5c5438821156214dc0e085a714e22da432244c3810a039c240887b10fa0fd42c485710dae153c1bb86670ff61ff44ec8a8709861d8c63482bd185a17bc049827d0c99130e2c4851903d6155c2f886450c9a169c10689590a6d1206169886110fa2be442f80b50ae6120443b81e114e2280c44b4481851216e45fb821d0cee29d2073c2d310c202d433580e710f207fc63482c1185a03ac240887b0afe17bc299821310e607840ec887710be297c40689e714362d344aa86b6890307fc16080eb0cd61ac43108581037a0dbc1ba8873169a279c3d387fb10422cdc35b88770be2284222fc9b110ed039e1698861016a117c073887a88c7112c02c805f09021f82073c66b010a10542318c690896162429981f71556130c42e80e7092a20b40974533985a2b942f78a070425120604984db025d118e335808510e610042c483f508c621dc0f082af161a125442e82f505fe2aac0fb8527000e084c0df85c915e1118e33585710cce1fec3fe8a1b13be1adc3498a5f0be2169c64a885e88bf19ac05a84438ae6117a18dc4810d2902d618c80b5051e02d41888117057a0c445718aa1010a07dc0ff81fb06ee023e1ce845700c2303c08d809301760fdc0478ad6851f0b4c4604233906e07f40fc839d192e1f7a0ebc2d31185045e1698860816b0c6418880b503ae045c43188f705ee1a0c14741d7816a075c11c831706220c6c22182ad018e2ebc0638aa1006a034c0e887e307560ea43418c4f05d604ec04682328887219443e82f70d06313c01a82eb017a06d43f0431b816a0c5c18d82af06220c5c22180d7018e1e2441c444385ee0cfe06b80c70f121f8a18dc865195221f205ac1d70886118c05a4123818e202a05ac33f0632238c47388350cd60c7418d808509d6034c06b80c7110a1f7c24a81ab0d2a203440c881314362a3c03d814702862cd4033806900ca250c38886e90f76101409180b5145e0d642c787f488c7110c3928463018e034c2998a7f0ecd118e22181d70bfe034c2314725855a1c923caca5f0b861da63e686f28ecf077c3d5472588861a3c0eb8239196e110c0eb82f50bfe118e1888aa101ae031c3d581f7057e03ec0898211042e17bc2b684628bff110c299c66b092a1a54409807b0622035c0638b35057e03fc3c487b888c70c443d5889d151616f419e889a888719ac18b8865082a075c22182f510ba125434a881300f62064547886d104e0cfc18e831b062e051c0a180650e12298423184188987) (ReplayFast.packedGroup 6 0x1bcc492807596ba30a4545859501f6273403a472580a22312210c9c3118a00d421041e98e4a24ac4e188c503d2249c01a805101921f6416481b311c21d8c4b347258ffe248c0f489271386231401a81c10d62014406480090fb2114c0e788a9059223844fc86b1001220f449485c305b623ec3928a5f0ed22492392c57f0e4a2a2a131c32105ba098c35b4a378afe1a923ffc9c3118a00d43ff41e99386231401a81e9039e10820f4c9c3118a00d40f487ff83a610863ec80c900a107a64548a371386231401a81c103d200540d981b5036e039449185b90c420b244708a45124a2bec6148c2d01fe15ac13e87ff11f62f8c19c82db0d822cb449484210d551ffe3ff8c230c35291616488e10de61f1c3e888ff143627fc40982ab0caa0a8434988fb12521ffc341892b14d20baa51bc9c3118a03540284a1f87420eb42f54a038d061aaa4fcc9270dae129c35786ab0d021cea4e1c0cf045d1dd655886f306a2169c2e189290dae270a163c20f041220f4004845717ca0b1c00a80c7017607a408d829107390b1e4958925041e08240e0892304fe20f45f287d9039e22a410e89270bde0b1c00489f9045e231416488e108ae1dd24fcc00d002a031c0f442c790ce0b3c61688e0843b16e410e407583fe018407f80f7152a086403a82c69387129c4e1866108491aee35a86bb04be2f124ddc48f194d269e0fb8012847b161411e49a5924624a445488fb0b8626f24cfc5c3147526660fe8a908b571a5434c86710b55261e0b381088a831504332498393762d424acc583198d25560d08008928716d44b643f383ba0fca4a0c1d3042524463c4879a921f0a240478c870c5923f60e58c0a907f2c5441f85cb117523ce23784e8917b0e442e383888e470fe439148b5845a029c10c481b890e206a426caef109a172c4c648a782d20cda2d0c32d057912d636486ab096a328c35485950d1509de2d082770c311a2e1d7868a8807100c20c468b802e1a2a440c48b028521d61e9869f87a22f244a7417188e205c22ebcafb0c3112462d08ba888c70704157435f89220d4c5a7431b8cde0c6a18cca370cd62582110c2a504420502085c35f0bad02d61818a64805f003c43880b5010a042c017896c80930c04532402f8d620b3416988eb119e2be406b88b114ca0bdc4828677063225bc0248571005d0c66031880f01ee1f9a0dec589037901260248970821725b418c8049859a0b4c47588cf08ae162403080c708c625fc024810a863325cc33589b112e102d61888317063202d40078871120a23ac6608aa101a60bdc62780c714fe035c09b869f01f604ea05ac0b5010b1ac4004808510e109b619f896c837b018455a40b586320c4405a887112da23ac4b98afb12de06f4136897090df07dc616485b8d060bdc3564857829e10941ae886e90ab17f435b48398cc614ac3eb48338bee023a261c56f098520b6416888305f2228a416c2f505e62202093c677023e132409382de8feb0a240c546ef8cc219fc34086ee8baf175c2a647cd838e1f323efc51f0aa91f5e0a78c3e8f9b170c58c47bb80c21624557478f8b1217bc56347758332303a100c20105851c9619583290bde0e74049805b167e046a383c0390691042e22b806108c62974085837684db115c0308ae315f609b2377c36908491bb650d8bca81bf06f446c40cd819a037c3f046e181c6033c3f0438583be0e12020c041007e156234fc68305ee0bac627869f055e29fc5508035017a0eaa34fcaf917520b0a345c01100321fda33ac53711fe204c38e463d989a2302312c85511810dee1bd8a428bff1004377427583a609d22c9c5ad0b2517d62c085f4843b15bc10e450998d21c1a005c00b0a11022e634808a8b2719e42c940138026315a2fac44f0dc116de02f8cd4832b034c0ca4193894e064a2c8c5dd14a9163e2b68b33135115ee02d8210808b011408280928a67035c26844c390b614645fc44bb87ae218221bc5dd1589106e2cb852e877707ac39f43a5929e10041e883d507a622321aac7bb06b10cfe16b800e853f29e41b642338c9a193c2e5861e83170c5c31e41238b1217bc04d81fb0425026e2c485ef1856024a01ec1f70425003e05a800f007a1ca41dd82cd01360a14042812300c2115c2bf821701ae08ca04dc08508ae1604030809b03c2148c301854906ce08ca04dc621082a238c4738835010a23c44d2809b0aa6215462688df0cee0cfc2c88b37053e1fec40385a90b6e286c3b786b70d72285c3128b8d03160d0219fc0610b02115c1ba80d70f310a7e33b8401166e1fec3fe81291436272c54386b70d72106c2fa84cb06a60d5c1a182a702420b7a04dc621134a2a0433589f901a6221201ec00f016a00f4073809b0775039e16688f28137267c042809b050a039c0f0845700c2042c136c37708c5039e04d8285133e0214358841501ce09b42a94285859a23d2136c06108ae16241fa84630dae2c8c1bb810b03be312c1b683a31781042e2c4806108ae042c10b40e7810a026c16680e68217086c13685ef073a03f408d40e780c223d447885890a3215c455a8b23114a0d4452f85c31609026e4cf8085082a188422b80610136180c0f08587043609b41ce820701a6046c00a8c130a4e001c2a483c504960a7c08583f7071e10dc21c86650a1a1a7c23584ba8137026c2a982cd0bee)) (q (ReplayFast.packedGroup 6 0x1fda004c2cb05ae1f843588009073e0ea41d5881d10a5266617b8a02903b13ac2298193075d1d3e2c483f917f91a5e2be81ff0acd0aae24a869705561d3c4df8c408d2f195432d86968a9f153c40e47938a9e1e4a054c54f015109de2a7827681cf266407342bb8a9e0aea381c70301cd26de51b80e68d4b1a9407349398a9e24e241cc83901cd075e0eb80e68467153c11949b398fa039a20dc54f0835011e02380e6935f2bec073491b9236039a4d4ca3501cd265e65980e6901f203c073405380a6039a4caca1101cd264e5cf80e6931726dc0734985952a039a4bdcb8901cd1dfe3bf80e69207240c07348cd919a039a2fac5f501cd018e03180e68ad715ac073496f9516039a0c8c19101cd254660c80e692833074073493b8a9e2f02372c6e501cd249660380e6922f301407348fd94ba039a474cc0301cd235e49d80e691732df4073489b965a039a440ca5701cd20de52d80e683fb07f407345618ac2039a0fcc1f901cd0dd61ba80e68c1b183407346158c2a039a308c61101cd181630280e68a5714ac07341ff83fe039a2c0c58101cd15e62bc80e68afb15f407346198a9e1862103c54f040d15a62b480e68acb159407345678ace039a30bc54f0c2d1cde2a789a88c17182c073461d8a9e18722afc55f01cd14be2a7852e8a5314a407345238a46039a1bbc54f06ed187e2a7861e8aef26bc07343738aee039a0f9c3730e6e07ca165c2cb106d21e62ea8a46906f31a441b4853867e1f9a41ec67112a1207613e861e8fff16d45b88b368e171bec3858a2e8fbf123c5a347d183ba28223d7c45519a11c2e47e89c88d7717ec35d862c81cf039c38588d68f270fe404485890c9a30cc391479180aa316a3bac1f712810e765a787be81cf24941ce80e68e871b44499472b8a4a0c22386c66f08fa1a422bfc48b156d057e03d815e8883170c5f4439d924a0b5c43c87430afe2614386844107391c6e06b829f07110e7649282d710f2031c429857f130a2494395896f05ae21e43a18c3b073a035c4b3897b0e1a1b4c38d87af0af607dc54d81150162309428a856d0e9b11e4526470d924a0b5c43c80d3124a2654395896f05ae21e43a1857f130a226c24a870d0e9a1a2419682b505e62b8c07588b912f6100459a879700f6279c409842d17ce12fc4c986d50d951d36386830d124a0b5c43c874312ce035c043805b018e269c3d74743932e2494395833f12dd1cae39580db10f11cae16b89248e430d4429f457f924a13ac2bf86b100121c822bfc925132e1cac39080c715f222e44b3805b01ae034c44d818f0e361ebc3c481f715360c4428480ff022a264c1bb857f13151cae49287210e561d0c0e881df018e1eba3a1c0c7124a26540c7848f12ce021c02d813f0e861d3406b87ae8e9b1e242bd89a706220cb413f834113c216aa3a1c96700b6021c57980d7018e1ebc3c489a718351c8616b88788e1b249416b870d10f1049e19181268e37035c0e887ae8e1b0abc063803514fe1eba2bdc1f70af6259a385c2d312491bb63358b790dda2032382cbdb0a711c0e0308581042d112607f84491536274a34ac40d08761d0c26f8008878f19dc111870a806700cc1e3836c887f0a8433b814881f3103c07c843e8cdb123c5f346138cee0b7c0a0811f02421c0a2f2cb85103e277c595457f8aea10c6144834115061daa1b2c68518ca1b22083c1110176041a1aec36506ba2072210c6850c250fa602f838886370c6c45443b5859e23821d7c3af0032004400b8349069a10921adc4950d22205c4f2841e8637174c2f241b79112172c47440a9815202241fc8c7482bf1f04505412b93ce06da05ec0bd05d9025e17a888880d701d4157404b91120abc065822e804b19b42d786908007062424a8919122a0b1c3df84fb13e200943d0807b151e204c440814715860c6c34c869502be025c1da866d164e1bdc38287210f2204ac001806b0b7a0fa2012c495083e0624589869510322a3c0a38025058e1efc27d809706a227cc48f83b307be1ff438d8667059e15b4470804b00c624944c1857107d20d6c187c7770f25012e075810f00960e44219838a858f272c4ef870c85771a2417582770d9108161fc864c83d305ac47941b7898e10c2007c00f10e106d62518204836717cc3ef407d857a1d8c1f7407583d2270c46281c10842074c0d981cf036a06dc03a82c700a215b446289231152005406a8453061e0c1c34182bb125601f416482ab11c2195432c8bb30afe24943a687c919011d362c489268aff15b42bf8a8b0ad6249c18885f10b72245c35b407d8e9a273c3ba8927190201f23bac7750afe249215dc68305762ae2163c9c3084206dc0da81cf0366005416381e88ed30b544624075938610840db81b5039e06cc00a81e900ea13ac163c8c505aa0b2443388e101aa0024183868905770aec1968a3280eb270c462842103a606dc0e781e9038220f449087690fa223fc4ff87ef05920aac47082d50542219c47d80d508a60c3c253868317661ffc353807506ee074c030838f158e0fdc4b382c68fff073c45481d312461b5c36989270aea16e40308ac704fe0b1c31685f116b91da649088c5124622a439280d5061e0c1c2538683059223843b486a70dae28f449385750b72320429c89250ca22d746148a8b0be20c444d9811304fe2b1a3b4c83d0b4e) (ReplayFast.packedGroup 6 0xe5404087b3109e0f541e880ff00a615cc5a887fb17c20b02429c0e712c21e344a58a350f7a279c50d88750632259448c851305ae0b4c166886d1196239c57180ff089e30ec19a86bf087a04bc429809a909b035c3b2482b8f1a252c36a888f12c91fd629181e10af2151a3edc95d0f6715d454b87b2885715c421547b381ce25841ea83cf0b6a15d431542cb87ea11442698375124a0b2c1c3442b8a3227e21f3c1e116a50d8e3058b6f1499061e28780af0a15039e48c83e706c6039c4ae89530856129c0c38a0312ca1364445442b87ce24641b1842b09b228444b2478d943224620c9c1930dbe172c353442b87ce039c4a9895d085615761fa850a885724641f38363089a28da0c3c3e709522972073c0e712320f9c1b18a0911960f541e786210ae6061c4b2867d0da6136436586c704fa24e43548301115a0a2454c418792320f9c1b18a0911960cfc4a58407094e11143eb8a7f12320e5c03f808301020e4c1ca80e71412232c19f894b01c220ac06d886d030e0c0417b88ad0fea24021f3c91906c6039c50488cb072e0e541c98083010201fc1e983d507a20b3416b88e710da112407f80d314c62a6c06b894b105607ac3b2833f143a103c56a87bd0cca276428b855c86c7039c50488cb072e0e541c98083010201fc3c6894b07ce15b42b9857112ba213c1b1887887cf10ac48c894f01ce282446587db0f7a0b5c3d9886d031e0f9a3c6c91907a20f4c4a7842b1792279c3de8a0911960b5c50e83e710d910ae4a7878d1232039c1e983d11432252c16b840110da10ac4f387fb16a225741fa866712a6115c2858085093e06644264a758c6e1b1a50cca091432232a3c6c78d14c3259448c8a1194122984465478d89aa1374369894f109a1e323edc3d307a228423c6c6d30cfa0f4c1e88a750faa1f6c543878d179210ac4a583ff0cae114425389ab0d4e10945ea8956909b039c2b685730ae2257442685ef15070fd43274a7581ce28244658397072a0e4c041808100fe0f541e889f90ab614640f5884f12320b5c301886c81cf039c50488ca81cf160448c80e714c3223c4a58a1981b628da447c33f12310f9e069888e81cf246453a894b05ae21b44b2867d072e0e541c98083010201fc1e980c701a6035c41587650a56226c1ff8a7d08260eb45dd82cd0da6298450c88e7055a039c0fb83e718cd29f629581f90acd29de1c7838d077a004253ac0db146529a616688e6946728cc4364a618d56328c52ec49f1499296e36f8a57894e1aaa469c8d30ec91aee59e86ba948f15bc3e442638cee098a399c03f0e65064e22881928e2f113c38b437b84720dea36fc451148d1b6e2c28b8a89d713ac36d445989d611620d3c4eb034d12de27584b68dbb13ac36e451389d61b7a1fec4eb07f9069627581a489cb13ac27244e389d6138a042c5130109143628680848a231444042450f8a1e0212285c50b0109145628a8084834306840424197832e02120ccc1990109134e269808489431284042449f893e021224ec49d010911162228084889b1134042444b8896021222bc4570109141e283808487f70fec04245058a0a02121fbc3f701090fd61fa808489ff13fc04244db89b6021226ec4dd0109135e26b808489ab135404244d989b20212280c50101090fc61f88084895712ac04244a9895202121f5c3eb01091b5636a8084833b0674042419f833e0212256c4ad010913f627e808488a7114c04244a7894e021236bc6d701091b4e369808488a311440424a5587922ec23a4c6050e91257e36886d712bd293600c801700221d92523c6610cfe1a040c9456786ea159a522c1dd11ad28de16b886c946b12245a04a3385ae2462508c9e713b210ac32b89f89417078c4694a0985a62462501c33f129527e61e883d50aa927de622897093e30a5c14880928903125439740ab8e4612044c940a5814a02ac1298a7d04290aee19682ba93c303dc15a49cd80b6259a4dbc5891819268e53e825287cf14ac0fc89b6861f0ec4027830f07cd26264d889778ca232ba4b5c671134508962de82250d3124860fc870291a7161c53747e5892a2d1a3e6c5710a321f323abc06112851a96293834e86e70dcc29186a48e2f0dd407c40a18c161b1a042c9cd11a6021405082ad0e2d02164e688d30142043449080c701ae036c3f2896b010a26243ab81f712ce2a6c2bd805b184a03fc08a80b10ada25dc2e386670ffa272c5d28a6a8e2f27344698a7f0e2d0286050892090af149c1844717939a234c06b87168327064c42b49d38cfe14a430285a4887310e408d419183fe233420581908e6b173c39a46138442184a4e6c2d31241270e36486c70c8e288c0bb83db04de0fbc19b45e983fe1c0a0b7c0c70035008600a822b004205ba1aec2390bd10b2e165835c80fb0b2c03e470785961c1a45ac2cb116920e6165883883af0b2c0eb478f85961e3a04dc2cb01351f5e16587d682470b2c09140478596011a4d4c2cb135126fe1658ccc930b0b2c4fb49438596261238cc2cb0e31214e1658c6a8bdf0b2c2f74137859604da1a4c2cb06910d3e165834e87530b2c1d4481d85962ab21d5c2cb07550d36165834c873f0b2c1cf422d859608b21f7c2cb07dd0f6e16583da87b30b2c1ec475b85961d6a049c2cb012513264a1897082b713240ad84f4888f111c21d47f78596))))) (q (q (q (ReplayFast.packedGroup 6 0x12445885a909922a0441e44c9862225c44b98303123a27dc449818f06821dac5098b51099116a62ba8049116226bc33387fb0ffa200c50d89df0e5a20f44b9891d13de023c4ba8ad512910c3e2d48049116224744fb897112da0b3416b88eb10e200bc4d78975061e259a2d4c97112da0124458891d13ee1c044ba82cd11d60fbc264830f96a2146404a85750b721ff44018a870e5a1bcc29b863103920c3a264c2cd0dee23aa090c121024a15121e6c2d710e10f2e53281e590e20b5c48e4049908a24c45d3890503ca169c264897306021abc354867f0d0211e40668ad50fe625b425984a911260f344b883cb0b52012443881890cce1fec4028a1b0f8626e450b8ca10de90f362648973060207942d386a90d5e19fc34087f3174e0f32264c4c912391cf6306860b06711cbe0ec81ff0afa27b2385c33509ba1b2a264c4c90e1625c2264c0f503ca188426482d710e2013606b80c7009a1f9a388c301145507965d3890503ca25cc338891d0d26204c509871112e20b344758b5103b207fc61689f111022cdc4b643cb8aea15cc4b681d911ad07960f283010d52033433f868112da1fcc57a83cb0ada15d41dc897087970c040f286a915aa1abc33f86810fe612a42598893079603344b68479174e24144228931009221c43978971079b0a641e6472f8312199c3fd87fd100a200c50d8a870f861cb44dc8a1709f611fc4218473139209fc5c141e583ca2be44b9424b8a72145c33241e5974e241439785d912e22a8c475873d03ca24744da824b04361dd401587e705ae031c438473d8ce21a4c4098a1316a215e2397cba7120a19c438886931026284c4b68b3712e1179e1d083ad0bcd1c4648e870b85ae06f44384709805e247225ec4bd0d691c0616b802e8dff134c28546fb819a2c7a37bc1ff123a0b5c1698871119e0b0407b897f0e051bbe2c486468d7b0fd41c7469f8b122a0a34ec4d90d95139e32786bd0c910b8e4b884e705ae0b4c438802f119e035c57981e105c6031c3f381f70399139e16b82d3135e00bc46785730bee139c5a188b0888f127c25480e48597101c1ba84470afa0b2a309c2d711c117fe0278777078500ee380803a80a7014c309455180a61c2a2a5c053127d151602989c4899f014c3a2418380a6060a193c053064d11d602985fe88e7014c435443b80a628ba1a1c053068510ae0298a0087ab014c37b43d380a62c9a1e8c0530e210f3e02987088787014c3c343a580a61bea146c05305190e7e02989d0873b136c288439787e21452066c397073a03321cac1ff13290336066839515aa1a0433f86690cbe005c00c88470e0e15142bc858504162b8422182c906220af43be439d819a197c2c38adc872f07841ca40cd8d0219fc2f080170022006456a80cd0fe60cfc3ec4395872a033456a8397067e33021cbc6810cfe21042f08ae8872b197c1b485e10a9600dc066867d055e0e5448e82d7059a21c447580c704ea0d221cac65f06d217842a5803715aa1a0c334833f11f61bfc46b892708860c4418f88e10f120afc05d839e86d32b54340867f01c903362c380cc81cb210400b801900220022066c67f0d020da432f85450a921e0c2f085d50e7a078400b834b01ca1ebc64780cc81cb19fc34085e10d3a005c00886ef08aa03921c9cb3514d6122c1a8845706e70fdc1c4431988e611d433241b381a60c6407380cb01ba06cc3ec43638b0a2dda18cc0d301ce034c16b80dd01961f840d9c2ff03a9039e42f82d71151020e33889ba8103133c02987b70f6a1de437b8371036501fe244872f0ccd014e1e783d300fe02040418393072a0e5c07389610f1a252c0298a0911960c64244855109e215b42b887bf109e272c4ef81e1073a0d442a685a718210c6648c805307a20f4c3c6894b0632253c5e4839700fe020c1c9839501021ea4389842b109e0ddc16b886d059a239c22b89be86330c6426c8a6086330c6447382cd12310c66225812f1466282446580ff15362132029c05312ae1f6c18c869f0f1a252c073896107a60f541f683f5146a1ef44f38a1b10ea31dc492836312c90c663c6894b01ce25841e1857d06e6277c21d89650cd60c641d288250eca1f0c51a443b8d3e039c4b088b90efe17bc2d388e90cd21a4a1e1c351073a15f41e1439d81ce25843c6894b09120e7451a43c386a2014c34f878d0786309c3d9843b0c9a208422b8a3290431a7c073878d12960f4c1e8838f06ea253c2008bc90f4a1e9c4e58821082e0c6423c89650a16145426a822d12f6293221dc78d1296039c4b0860b0b2a10ea3d9c69f0f1a252c07389610c8a1dfc302843b92ca293433583a509a610341ba844b08750f0e34f878d1296039c4b083c3078a1914327860b0c1a259433583a5089614543adc75b0a15154607389610f1a252c2a88a348ecb0dd4225838686e715f43c6894b01ce25843d287bf10ea28d41ba844b07ea0e1a029ca3306e6014c47387b30592031c465437380a6239c16486031195014e0738765129e0f441e9878d12962f243d38821063225940ff837312ba014c48c47b38a460b2446581e103f2234a3b2c8370e2e07e42fa83670ec91a7e429882b12ba039c48c86d914d2014e3c6894b05ae21b41cb807f01060e4c1ca80810f66213c1e980530d3e279c16987fb11962d440ff860280a70e5c03f80830726) (q (ReplayFast.packedGroup 6 0x113c3be817b074e08b407c86c3056a02540d080af06de23ec2458195124615c428c85590fba1f544ff8a8f1396107440d81c70396071437541958b0e086c2a08390830703fc54d8cb081630654441407190f2247c038801503ee2734058842b0a1102c61c08979030602c403881f70ae2146427c88b306a225f42dc8537150e1ff45a8418380e207dc27c88790b4230ec3c48015123e14ac2b58611046a1b02038c0b100e232ac01b834880e302c40388349123e035c139407183fe01c411c838110f203dc4f08a7b0306048c4be80c710a5060e058838110f2259c02d836d077a0f1404a80f7057e07fc1bb81eb00e225e448f820b0412139c4be856f051216e40c1407181620e0443c891f11660e344f08cab12ce0a5c1b6807103b209ca1b6c00d01920db2038c3a3078a01c44d1438d81620e341a4447b8ade14642da86710ce90e3601b80b1871a02c42c4897c81630e044bc838d0b8e15b443c891f098a22cc62385b90f7201844b380b1012a07ac0c1cb510a3224d442487fb0ffa201440189d9150e1f0c3968c2f0ab214dc31885f30bf20dc420283b10ef61e0422a845707aa0f440c1896908f62a7a058c87919560e3403085c7123e259c16082d311a2243410880b1022a0e223dcc4c5123e0e342e3887903fe240c6558c3b135e168411a86c1008e09ca360c56b0d820b4c46880d7121a06fc3fb44f990f232ac4e68967185a05544d387b8898b21e4030888b11a22d644d389f4871b21e44b3882f12fa0e044bc891f071a07fc3818cab08572434139438d812a018449a884906ee14642b7838d0716115422b83df016202445a88969043607ac3fd87fd100a07044ec8a870f86155c2ac85f906e21dec3c0842b07a2060c26284f8905f21e44b3807d0e9e0ddc0ff438190f201841df8377105e25f41c0874f12cd0e0643c8061077e0ddc4df858712c60d9c1c087b912ce30ec07b8087053a0afc04d85438a86139a417c91f00c20efc1bb85870ae62d44401872d1172086c13f88ad071615341ef882e9173078413948ad80c2247c2c3896306ce1ee40638272911f31740588c6290f3260444588d1123e036c43c488b85a6247a440cc0f128521e619f896885230a4458d48758af60a744b3486d83ee074410b486b80aa2dfa42cc1fb012507360fb81d3039a1dd413585ef053203ec161832b16a608d2429c8d1120e25e442788b2849b2d442dc824c909f0a84549484d950e211e3fe8b36908b291c640482b80621452412c5730bee110c410c6670ca2283a408c06108ae046a400c46709c90b1e24a82c68fb706840cc80928f5f018422487af0faf0ddc1df47bf85ae105456a80cd005d1ef611c830687b71b1c36583ef07b609f445347b783420fdc04247b387ea14423d4c4510f3f0fd428a479387420fc4288817709d104ae09587fa8f1b21c4070885c812f025c47d47878f060aba04fc09f09e91e0e17b88fa8eff0b243ae42b385920acc3aec2cd11890ace16682cf0eba10044338a0d02c224a455382f7091623ec33b82b28ebb0b3416488c5059a0b3c48e875981b6219a278c5d50d59027e04f84f0886f257c21b475587ea067422b85148e8b257c36e46f78b0e299a0c8c1ff119a0e542bc8191185a102c13885ef13e225046334623802a11443eb41ab925606ac594453f8b861a62264c1a30112026a202c3df0c462f5a0d5c061099226440d589cb0ffa199c59b87548357018406d89750a7e0d443bf87450f061e144cd866710061cb406988a10356125437b899d0eba24ac18088bf05120b3431888f907be1df445e41ab80c214fc1a8877f0f061e144cd874501b625d4264899106ae0d4c4a388590cce1fec4ec8759080a2cd420c81ab0a36260423a85f48f0b16241fa8390880b251c42c8759080610640d584050a891df612380ff0ef91e0e06d89750efe1d1406988a1091614fc1a8806109922644495818f0cce1fec40289d90f8613ec1ef8391071216041b785c70a32156416681eb14c623e23bfc0db12ea115c227898101a62fac450477d92aa0e9a3aac57113361c24408453f8a7e1d1626489910ae21d140fc87588e8b13244c8857113421c0a38fc1fd157d1c260ff8c2d128514fe38487c900c213244c885370a7e14640e0858111fa2042384c0db12ea034c45086f7083d16a62e285b10b511bde2d380db12ea13244c88479092a122c4ce8ad50eba1a9c180878515111bd62be81ff122d192e4e5841e8b53070c2a2455b93962a1c5bd44c9818e161c40880d70f3e01844b14421894e1a9a1e5c5f713b22f0c3aa871f0ab50efe03180f7132d0c3e2f7864a809b3304024c91d079a2474024804d15910c2e0cf809281e712944a24049809203cc48e82d7059a21c401788eb12ea0b8e5ac875683cb0a743c940f58382048a079c1e5009203cc1fc80f505c6259c4ba42e3821a1c22079c10d01e61c244ba40f381e624745ac8ac881e725b42b885190092162403085ef01e6193410c821b012617c40f581c113ba02aa079c58901e50aee137842082e3143c1df8084818312a4353401f803e288444b404981ea2474024830f120a0304380897481830cb415d89ae80930c3c482896d00920bdc17a8973123a27dc060832d05c625d2060c971135e314c4ba8c73056a0c2c13b8801018205c2187c0f512e20c3c1e5896d0aea) (ReplayFast.packedGroup 6 0x78c19f88bf01ce32ac12d8a6d16b2091c199804307de298c4598603047622dc2f481c506ee1ff44e5839284b722a40f1833f117e091c19681b30619091e07382bf01ee035c48841e38732039a0e2cb37024622ea0cdc177100106662518740832b019c03282a300a5060e29682e90cc9047e2c381e118cd04664fd8bea80f316242f7809b012601e454240d98016109c1bb80b18b1204aa03cc3f9005901c60fb811880db135424f851080ab29b444f40338126010c0d0837302360dbc5ef4031857209e404980430389007e0388079003e00cc01881ca806701c422b403180b6021c4d389f1034203dc3e2806d07ee02ca00fc07100f2068402d808700aa007c0058427006223643ab85ef07f60ddc05980330e9d00c6451800b084e01c402a88d500f200c42ba85b9084e2cdc3fe8803150e1cb429b808f0a2e14642f881ff0ad501e602a810d003e00bc0ca403180b60d4422b83f71179007e02a80710016109c06c80c901aa1f14030811f01f604444d3801f01621e241fb88d50ae214641bb88a308a600c414e88d90b720e241a884230a6e143428a88ff0d7e1fbc41988dc806302cc018882b00f214341d086bf09d102c600f806101b203243e2811f01f6269c45181f700e2114c02a88d50016109c4a1852b0ad623642f885750b72023c3f68a8707ee1604381839103821c8200fc11f01f6036406487c503ee002c2138093003e14ac4b7827d0ad5007e038800b00aa235403080d901921f1408f80fb134e0354213896711ba024c0c180b111b6129c2b6811103ee114c64183d911860c1c188826f042207040cc8351084a198447986ad17a214342d388d907be007a0ccc8d51562291c66b411f80c201c422981cb074e046a06fc73907a502c62c480df0b0101562c3800b023e01541df842706ee078c10b81fb0162223c04940b1823e021c06c80b0832b259c46e411f823e0cfc3d788ce8257018422b86bc823f01c446e811f03ee1f1407b89670342204208fc8dd19561f1408cc587023d01c608c87af00e1047e0e98c2512cd01c6005807101f603ac46a811f11ba0664049805b033606540ff89430432236448d8b3706de04aa0cdc00b023e2374263807101d615b433387fb13ce286c2168653172a1ae4188819a8333002c08f88dd098e235403880fb01d606642b686670ff6279c50d842d127a194c4618b950652066e4d785f719ad0666030818383f6085c10c81c104fe17bc4f8826f11b2228c10e89ae823f259c0c188d500e203ec02d819503fe1d5c47e811f11b207044518b370aea16e43fe8803150e1cb429c808f0a2e17c42b241958016046403880f7084e0ddc02d845500ae0e3c3e281f70121060e08c807101f603dc2b680610b12236406c80d50f8a220c3c489a7031e0c4421888a2823f03ec07b805b02aa269c3e24119919e01c407b810d023e00bc08c81990572060c0ca8c4883330464044810d00e2233c005811f005e237446a80eb01ee1e243e2819911b22cdc2ba87fb1006279c4ec872d049212fc28185130cfa1b3c2f8808f114605540f58c2f03fd066608c808900e2002c07d84270eae0ddc01cc74f0072026a0c1c8a311ba01c4005811f11aa03ac1888182832b046402d810d00e2233c005811f005e237446a80eb01f61e244d383111146060e0a8807d11b1054659b85750b720a243fd88030862279c39684ef04910466038811f01f60464049411f81f603dc005842700c2161c1df896306ee1f140f1888f10b2085a08cc10d005e30ec46e40b192ce03e2038c2bf058207fc0fb83111062231c0058119056a0fbc46180950162063c03888cf0802122c0c186590ca2148428f8195082e1e5c3d0807b02521dbc54787c102a20b741a084c109f6047c12d8843073e133a0cac8c71062194458588db0a32235428b83510fa2228c245818f032a0ec427d8c8d0f82322c56c41958a3e063c0ca876d0ebe0d040a88281024a047c21d4195891610044f2841883070b040fb8119016201c4467848b031e07fc0fd81eb0016233c20083ef00b60cd421383770622060c0ca88070ffa20143b789cb0f860d0420b84fb06a20f7c3a7838b11b215b431441958cce2d442b6857111b223543a7809b07f217bc2a141838faa27644e587fb082e2d441a8874f11b1054632c865105bd046607c807181920b040fb80d90f89002e038844f001503e6467833f11b902be06b8cc0801701c407f8a9b02a2002c57680f90699002e0a8807114c607fc224824701fe0e9c057819b02320664116820900162a6c1a5840f018e2c840c1877d0ada1b0c35f86c5032a193439b415180e2298c0ff8247023207ac0cc822d0016035c01a821b0ada09cc0a8836f18ba199c3fd89d90ab214645d142738332091c1168071023200d410d856d01ae112407f83a7033608240058183897e1df433386bf100a01343e18182848f01c407f8b66841301c407f844d03960e9c40841cb80b607160d0811a83332b8c0384183943a2b6a005c07101fe2a6c0c187d9006e00d402a80ff048e113c005892318ba161c5a5822d015a0e44457864307820ff40cc400b80aa091c01b85f5089e00d407f851915c60154005822d02d207ac0fd821b012615b405783890cce0dbc667418380e2060c4628915107603fc572840f02a6031406481eb03fe222448e8061048e))) (q (q (ReplayFast.packedGroup 6 0x167436384fd0147028c1b9426f822e13dc13a830310ce0b3443181e311560ab4036887f07de2b5414f87e10176018c20d852f0d4e167436384ff09fa028c1f441e3822e13dc146806d15aa00b4253842103c619942cb82bb0bd629e41378b070dc10aee0f1878b0dc109d608b806d15aa21fc016887b04ea1aa43558a5710ee11e40ee88710b2a1b1c26c8873166e1ff44e58b34851b045c0368ad510fe13dc38883010ba6077435541178da6045a140c4d30a1d09d61408c8903b900b6016811790fe01b608b8866805b1b5c2c4802d03ba172c303874b0c8e288c27f82bb01261b3419a8276805b09d42ed85cb0406135414688670dae142c036867d01422c7c2c482cd10c61b2c1f7833508a2112c05383770716312c0168122851b176c2e5820309aa19f436b8a7484ef09c443142758dae24ca138c2cd10cd09860bd806c84af07845b0422383fe1f245588351071602de1c8844b06ed028e1f7805f06de0fdc128837709b204bc05188770b0e0e444b183671039028e4338335024621ec1f782510ae60fdc196886506660c4415888690a32028c43e867108f62e6c38e8027101a04a44ec82230ab217e40d68733054e052405b82de814715cc33e86d30d8e02142f8893904ee08b40518acf04a6276402187eb011d09460ff85811849088e2b8887b0e3a16d45cd805f101a256c0e089d904fe079e120821083bb127c2548202836b15f4372418b83ce15e4537411d8cfa2242048c37503fe07142c083f901222b94612802d0fc1003e08e82d310c2003c53f86e0823b0b4c430818b10fa045c358830310ba047443b8503036906462e585db01c9062e335868f022e003c3588909059a21840c588630322010c12b81dd10ee10941114191936a0a6417f825110ba15b44dd4117801e1ac408b887d0cd606440218909059a218443181d904c22e9c18b86e1101e07dc221887b0532162410942618086218425d89b48323045c43e819110ca095e335800f12120b34430886303ba21dc4d8842510f607fc045c7630115077635881e1055e09d43704191822e21f411c800f05b206442128877121221840f082af01c20c320c8c72905b2003c35889090446218208bc1170dbe003a08bc117001e129c0c88877033221ec0ee885b10ca19dc18b84430fe907760ee800f094e064443b85cf0bc2139c07241dd88a2003a0ccc6d7163d06460c8800f059a2424431886103c6226c3704191801e14642b886670ff61ff44018a1b150e1cb40cc887b0bee27bc0478865008607742288190833315c433387fd150e146400786d70842169c2e585db0a6e03941a88451033109460ec821303ee1b820eec2f705f6218419d80428323129c27784990b4e174c072853706a206620c5c87b10fa19ac22f887d0cd621ec358818b0be206442b982770c3a185c2218b43137609c42ca83170086217443281dd05f209420c8c18b0d6215e448482cd03222184431859f03c207fc12b41b5819a06d40c8c00f059a064443141b58316003c35887350c2d062e43d882710d2062c43e866b036a1fec3fe8803081e286c4ef872d16f214ec30085a7008629142fb85730886276c18e84ed051a18ba0dacb5104c1062e35886dd001e062c1408c890369062e0c5885d0606045a0c5c87b022e063c18082f700862194144818b04c30e54394411d90fe003c48482cd10c2218c17b811d0cce15c4111c80f0dc10476484886105ee219418b86770602010c1668863031e003c41388690ff6201c402812914361dbc3e188c90d721adc1a0828710e612fc2f8826104fe0a2443d85890866172c35085db0c9a03941ef876109f6047424682e104462142219c4070be2142432386490d360f7c33284fb091a21442fe883903fe018c21985688a1311e43518a4e8a07045c00788570dc113e62ec804289df129c356441787ea105a274c2d710c20b3400fc01f118112f625e866689cf10244d544cf85ae21da262c9e90085130616b88728947289c5f5447d819a294a23ac9ad087511260ee8042840f2b1c10344398b7a18b2215c51f0b2510965188a5e882f1f6c042440f900a1f0c3fe89df0ff6286c23e8ca10e190506151831f02810ff61fa86ff03250de62538bc709b21b4c4fe83790a1503be07786ba87f72b1402143f987de0af2095c8e1123e0acc49540a98b06033436b845707ea1a9c3278645093e12a413888410fb6181c3a480850152024c09584db06ed02a62c18087015213a421c8958878b0fd42be8764877b14641a98474877726c444c436986d210821d8c44513f90e9e431862511bd0e7e31e88f684d31e34430426584d223ba0f8c26503e10e6633b82df04420482185c19706150e4e426824a871b201c3fe81af93fe2a1c0d7438185161b9a1b6c61310c5039e0e980e6869b16fc315434b8c42296437743078be22d6a174c06119210ae64af86fa8087010c15c88a485bb0fd432642b9859a22a2140c0cd0d5500ce2008457011227ac0194273935e0eec15e404391520b4c021424183d609040ff426f888a2f1a133c5550ab2099c0f8425b821205b40468b24848f1e2438c423b8cc2078e20380db160e1c620ddc6650e3200540dd8a2c838b160453e40e78a4e1bda021c8a9008622c407382d710bd039e06d88a28087228c073804303ee035c063879a8063115c01840439152) (ReplayFast.packedGroup 6 0x217444282b511060cfc45080ab113e035c1bd800b0f7e031c3fb887503ee1e2454d889d062203ac0a8860311310ad6169888880671c2c3fe89cb0ff6279c019824307de2eac36582c3097e2db2121c7fd13961fec4f38033012502ae44482d30486122444180ab11120b5c42e833f0d32228440982cd142622145a8866716b222742b887cb0245090e44486f904860ddc44a888905ae217422b82b50ae226fc44c42b591120cfc45080ab0cce1fec3fe89e713be26f434988870b420ad40f580eb104209242f88a72850b0cfc450424391120b5c42e842700161be2055c88915b6090c444833f11420b5c42e828505520b3444281d912ce02ac14b805b110e2e4410d42858b4e222416b885d0b7a170c44e82851131090e44485a705ae217412185bd0b86227444c82d311060a16063858501ae001c3d542438912222419f88a105ae21741698883059a221400581d918762d6404984a300b6086c2b6828481570cb43448883105a090c063807301ae2d64055451f97960c9a284c5c30555140e00588ec84a719f417d8420840f081c10c4237846e094a01cc0870e461d3c01c8c4a802300640084423884600dc5e744f786a2018422b83890f0a13fc27b891f003615bc23c86670ffa272c568841889ef006c2b7874c89df1784254893289db127c42044e78ae215d425a801a877b0b8447d415f82be2cd200bc3570779004600b8011099f0b5c3f0425b899e248a0d9cac303662222021c86b008508e611c825a89bf08e450f4079847201e208fc239023d0a46148804289771eec02144998932010a21bc437008512d6397804286c70d8c02140218042010a251c9f100850296052804283ab075402144919316010a246c2390b5511f64d38042847b08f4021447b847226921f9c3f30085117e36d8042886b1d1c0214433847212420dec1bd00850dee1bd80428027004c021429b8536010a207c591008501ce039804282ab055402142438486010a1fecaf900850fe611c8c6687d317440214005800a010a1e9c2390ea10ee65ce804286cf08e457843659486010a1b0c3b9008501be0378042848b091402142938526010a19dc5d300850c7611c85ec862f08e42f5422b8456010a182c305008508c611c8230846b08e411a425384a6010a12cc25900850c3611c830c8603173402142ff8bbe010a17dc5dd00850be62f1804285e70bec02142e185e6010a0edc1db0085073e0e78042852f0a5c02142998532010a0ecc1d900850b6617c804285770bfc0214275865a26ba0b7c66b1731053613e86188037249c16c8927057622740b7818f05a623644b882d709160cfc43d899b059a09d447a80d705ae21ec00582d311b2031c156801b166a15ec3c487a104fe053213ac0d704e905be1708971124e0cfc49382d710f6266c0b782cd11ea002c5ac8967050b199c3fd87fd13ce272c019416f924e0b4c46c82d710f60a142b680d712ce016c436816e85c3249c16cc2d905ae21ea16cc92705a6036c46c42bb857621ec16b89268577034c146c92705a6236213aca7f02dd09c65d3804284df11f40214261990a1cfa114c2290085093e24584c709450936127804280af1c5c1ba80610b02071402b881c8447002c470420b8cce1ff44e589c083c717dc2b984bc83bb19cc5a2413b925219f439d8420826f0fd45c7401d803a1d54444411d86c20a7a084c4a7080e0ff205ec49d108102ae09b813a8147003c43340958602010a016c02d10cd02462b984c70cee2aca016c00f10fe19f4347890910c200b44328a7105ee0cb405e8a06805b2424430800f10fe00b41f78335012221ec36885ef014607040f08877132602ac2b887c8812300ac048802d062224244308af90086281449b885d03fe063c04a4091801e21fc048890910c22be4021800f10fe19f408481c103c207445038877023a2b94297841b04161674126887b0da2270a084c02d062224244308af90086003c43f802b140a21740c780a3012a21ea051c335024502562b98430805b24244308af90086003c43f8c3b0056209c4348789135e00b4368887b0ae6028c0a989850fc2025406e80e310ba21c40c78b5108621fec3fe880514260c5418989cb0f8610ac1e88483135a0f4a051c90910c226bc007887f005a1b4443d8573057e0af461d867d16a21fec4ec80a30d9e17c430c89390482167443b81e115cd028e0ba892e805b0afc33e86cb02ea24bc33e86c9005630ec4d784b506060afc3658175005a181c049878909be054c21a8203140e19942ed89d50a5d00b633e86cb0d92186449c83a3075a0d9435384b7080e1392015c02d022e01b443f8ad500561b2434e86cb09ba09c443182bf187626bc084861901860d92015c11710ce01b456a887f005a0b3443183330056028c40488cd03ba186435386c70bc2135410140a389ee09d41818867059a218c0f188ab0cc602fc50587e08057045c27b827510ce0c441668863005a21ec146804300da21fc1f781e310ee09bc1118303115602fc3f0802b006e15d41fb80a3089610c413084128147028c1f742238aea070450380c305820fdc02f820b044509be0368ad50cca045c27b827510ce0b3443181e300da21fc1f7830315aa0ab4455826f006e00ac15d86a7083607fc49b8c2509b2157c36342bb822e219c166886300da21fc1f78ad503ba)) (q (ReplayFast.packedGroup 6 0x2a424f8681015a1a9c321851109ae17ba056c6d70152127c34086ab015a08b405081ab0dae02a424f86fb0d020564079819100da068c0b2816702d61d8438082cf057e23820c8c2950fb5056611680a103561b5c054849f0df618840ac810d0fb60674149826b0f7a0644229819384a600bc462801d1239064636b80a9093e1a0417884710a16190c3534159858a17bc1168167057d04de0fc81be821302340d140a9814206ac0c886d7061e02840d580a90dae04dc07283f1021215f43274109814206ac084813701ca111c0ac86d70e020684015829508ae064a0d0c6d70d5e0c0c1f880a90afa193c0e985ef073a06820e9c10d015202b40d1816700c60ed20d0c0a101521b5c0e987930341074e11681a1935e0ed20c9c3f10eb60e5a0acc6d70a62042405081ab0e02231436b813701ca0fc412980a90c4215f41368360826f1b5c054867f0d5215f408480a10dae02a4298860513a61884323826b048a0d0c17b89b30461042605480a103561b5c37d81a1088d02a605081ab0dae042437d85d5094e111c0ac80a901f216145aa83e3026e074c10783ab052a0b4401584570fb6325a054c5d5118a02a4484415982121b5c05081ab0df61cac223410981421b5c1fa8159094e1ea422881930a1604240f4415987461b5c1fa80a103561884380873b07de02840d586d700921c0441d891504a614642b883fd0b1619fc35386a908f21e0c5538275123e112c36b86a708f20fd405081ab0d3e16242f7864502b217c426d811d010a0dbc0bd85550fba1f5412a8a8f1396051c20c840300d20194033865b07320c8421d42758cee20ec48a851908022cd43cb879d0292273c15382a505ca0f6c092827485cb100433b835306ae0b940dd43db9076245428c8571153a14dc0e485a88747028436b862108120e8c2e5836907b610242e586d70155119636b80ab01421b5c31083430a6110261fa80a103561b5c07285db07df162449d43db8686330448e43438356094c380826d11890c3e36f842085cb048413ac4cb08c909b600e890884a709b449141a18dae06820ddc35306ae0d0a0d0c3f50afa1d2209dc51b0b6214e2050c13b014212a43a1413b8bb60286050830f0cfa1b5c34584d5093e143c0c383da81430c3c31080a109aa04ec2ed873b08ae004209dc0a109fa1d0a050c67d0dae028428386c70c6e1d0a050c67d0dae1b2c33e86d7061e1a3c31083ef01120b942768511034208b418580a1123a094c09d827503750666167836c8143105433e86d701420664225808906ee00e2172c2d708ae00aa13aca5705ca1d820ddc67d138e14c452b8275081206ec3de43ef87de0c3c29d84ef093e12a4166892c89df19f436b84ee8a7b0b34478453b8cfa1b5c18784ed09df0f6c28844ed893e12a44204199861e19f436b819909de13b2187c6d70c0e19f418786c68a63013448e430f8b96181c187451f8982247a187c7430b961b5c26e84ff061d14264628ca51251125e16487e8890b1d74460428f8efe0a3c47040e181c200ca150c9df090a16cc54385c30a7e267c3498497039219442ff8536823b0e1c1c7811d184d04ae0698b35091600ca08cc6d714b63024210405d8bea23b200ec531035610543808927003a14c420a8701038e04fc41d841505520b244708223084e01745f584c70232093c3cb8655054206040c68a1b0a3e2b7a02ec0b106ee07fc2f48cab16d5007629881ab082a1c042848541003a249c28c857d0cae194428b81ab05c6247c09584c70a7607fc1b785650be2223200ec5310356105438085090a82249c00e81c705920172171c44f00c21624492837505c61a5453b405d8a62105438088e1124e088c030842700ba0ddc384405d80c2162420a853100ba15c44d4836b0bd1017620080330a62105438086670ff61ff44f3843f150e253447d853d01d61a0c17e835100ba1f4c3a780928a8300cc29884150e02249c00e84ad0ea914ee28b85190d2d007629884150e0224a416482ab0446058400e42ab8b86071c1554509838e14c40d584150e02006c4af853b00661424494453b8036257c29881ab082a1c042758929033a1f3416488e108ae0184440452d8fe212a424f8b1d06361aa2295c19d0065138628a8c990109126e06a80328503127c1404461889e0b8a1ddc45700c2303c12141ab83561382104c209084e115c03087d7137d08162c48204876f111409743798b8615c44b5403391120b4c0198882856b0edc02785ff0eee1ec42d9849a850b2c1c02a40338066224c16b80db10b909d6222837882a314e429b81c903862ce202ac0db05ae1b82019c03300aa221c444833f059a228413a888480ab054402a885d05ae222202ac055113e19c415a8883050a00cc0ff860307750b8e2c08061038a1c5c40e428591120b5c42e8033113a0cfc45082e30df1015602a815188c2221202ac055006609d4142888880ab1a3c0198151056a220c553805505ae0cfc42e88a1059a22140ff800b1956109c06b80470f5615ac0e8857b037e18441b345218cf21fe20a8c8890f7e2b6c16b885d018e0abc06b81d10fed00ce44482cd006502ae14c869e8067222419f88a1056a220c0a880ab113e1b4c442888905ae21743df80d70016031c3fb81d110ea22740198b5082a3222416b885d056a220c0a881d1018e1d9a0a8c88905ae) (ReplayFast.packedGroup 6 0x277c12380ad0eb1091e49185bb136219a433888fb047a091a115c44f06ed00ce0378032829b04440a64131840208f41504021809a08ac010813105dd0cd6100823d03550ba6056886681a30ba4068419f897e0a92059c19f00be0fdc03780b28667073c0ed87d886630abc53f832f806a1f6405d8062865b037406587d8829b0a9c0a682a481a3028442040c581a203143ec40b784ea024a03ec58907ea024c2f7832d00be01f405b432d8bde162403e874e865317bc5ff4321847a23ea09fc13f0f790c3609f830c834f04fc0d341a5827e12da074c13f01d1055e09f81a480ef04fc03b403382ae00ca15dc2bb00650c161828032832f065c019419f833e00ca18cc4ad00650c3e255803286171284019406f80de00ca068c0d10065037606e8032860712c401942fd85fa00ca17ac3030065031606280328197032c01940d381a600ca174c4b3006504c60988032825b04b401942e78d621b72172c6b109d50b76358833885b31ac427142d18d62187a15ac6b10c3506ae36781aa854f1b1c0d542a58d9606aa150c6c903550a7636681aa853713740d542978c2206aa149c32f03550a0619881aa84eb0ccc0d5426d866a06aa135c6150355095e30781aa84ab181c0d542458c1606aa11ec32d035508ce36881aa841f1a1c0d542058d0a06aa100c689035507a6313840480730a7401c40a5852e0292001c2d7000501c6245807081ab19e406a403b88ae105a011c02300750796205862283a716b41e3414b804e052a0e6c29d0409062e291818a836b16140e641a383c20ba20d0c4570f6d06762c283e6833315f438f4193853208f20c3c29d0e45042e2c1810a83070cfc0034165800e247209cc139125105662c3825682ab198406d80cf01c6219c3ec83b503ee30b4035865f00ea033c3ec81f70f12060c0df8c1505ce08d40a7c0930027017c009414b918a0b2411141438a3211e427b8aa48273007400d4119861600ca08bc5f1073606aa088c4d50355041608284db087902d62578498815f1b4c0d540878286051c033812080fb0fc462c40718312051a013c2d309d1001e56483cd000e06ac01380af00e21f9c0638cc0809b0b64019403185ea00ca013c027159100be38b80470369009e043801b000e06ac01381ff00f9009e043801b12da00c400381ab126215c433387fd009a009c0178972804f277c54385c3088228ec29f8bef0542009c15a404d810e006c00381ab0daa0132043c96d00620b4c467808712e615d416b887101a600cc4988b3705421ff2043c2d3119e021c16b8033016a21c2043c2cd079a00c44b68575000e06ac04386d30099021e4758007035619f40c782d30862233c18882bf0f12035c07b87f6806325b416b8871010e00c400381ab059a23ac08880af0fcd04460e781f70af630b425140319592044400381ab1956317c07b8531057e00c4289837b198104462b8800703560b3447589e112ce241429886d10daa25cc33889bb053600ca043c2d7010e21c2021c2990afa010a043c00703562b240ff89671956021c02d815508fa1f9a017c6d10099002602f8372800f1c0416b8ac9001e001c00d82d3119e161406b80c7039a1f9a003c0070d1e1ac431086d90099001e16b85310d6225cc0038745119e1b74007802f018e215c51f400792e60b5c0178531022e0b4c46780c701ae299400486a10b0e001a084c6d5035503fe26c81aa80af115402b40f9818e1e8a07ac737124103ce30682790ad103562d8870e815303dc3d140a1894a00ca036c50b07d60ebc3f94049945224a200ec049003a13a4169801d803a012438a401d8dae02a424f86fb014206ac06a8701003a0bec07c401d814206ac36b80a9093e1bec06a82530092231448e8621003a0b5403640d581aa02840d5804908a601b43b480a10356035422982d700d903560248c8f0092028436b80a9093e1bec310802b01e610d406a80fe81e702a407a846f09ae00ac079804901421b5c24f86fb0d0218841fa84e10fb603e417d80ff019204640a78329022208041d440ff832606aa07cc0490dae02a424f86fb07420da423240f58dae02a424f855c81e702a4269840d01e600ac07f844d087903ce02480a101ea03cc054849f09a61a0420684770dae143c0a586aa81eb0434054849f09a61a0420684770092028436b86a70d560bec3de813501e6143c0c381a281e7111416a80f91189012636b80a9093e1bec34083ad01e6056402484d3081a11dc056831901ea0594225828081eb266409c8015020614bc03140ad821a0662024c159021a06640548681093e05640868049097e1b5c3d98109014203cc05680f48093067436b80a9093e1bec05081ab0e021a040ac80f3021a02b416788e100921ecc07a8109930e05b4208847681eb0fd42c48063046607940844049814202a436b849f0df606ac0ce825309ae266405680490ada15c44d7873d05b9012605080a90d021b5c24f86fb03561a9c2d3819d04a60124380891f08de135c05683ad01ea1e9412480eb00c60fd42c481e50c9a153c45740f5950e03d4125419d82b2043436b80a9093e1a0435580f307ea1ea4228850b09ae0ab4264419183fe28b20acc02b01521a0436b849f01e626640ac84d3081a113459084770a1e059409c41598dae02b405883770afa0fd405880610c9a158410c40ad8dae)))) (q (q (ReplayFast.packedGroup 6 0x50c35384df017207ec28583eb067e210205cc51908020a8c2ba85b90f5a1e943d389cb150e197421584930a6e1bcc33d83570386151409080f10171011e22b80b7125202bc56a8047054e09ac14b87db09da143a023c0b7125202bc56a88e10592231450682f7020a02f414d80f9018e011a07cca0d01f209ac14b823519620ab409b40f9854215ac13c8336816f059405e80070d1e02dc084801b01f223841118b370ffa277c23d8c83075603ec12140f98aea170c16488c50fca034a05bc007017a1a3c0b28301016e0aac46280c705fe08bc49380f9024502de03084570a56034c6078509018a14543c483f7016d0c063478165017a001c47082c9118a034c18082ff124e0c6e1fa80b106ee03e419083288603034c07f81a104a60c34506425381fe080418e825305490b0e06b846083f710040308457097e2f24216836f01d62044282871a820b03fc18e82a504fa229c19b8173102102f605e8929015e0ee4462833912120414088c07502c9041605e8929015e0ee4462833912122b5408282a5034209b405b4105817a24a405783b9118a24241d08ad502220c6c35384bf00c2115c23c84ff176a0dbc2118388817b02f40fd80db041a038c11d82bd019e0b0c22281050fb2128c01e837f08f90af60718b07019e1f620fdc8c51212231405e81df80ea0ce20b3c1fb075102f60038165057a077c0ec8301124e04241f7820d07ea02ac09180bd053609b415f81670a210fbe180892714b2001c0b282bd03be07644db4301800e059415e82ff8aea0f1a0efc495118a0e8459a89cb0ffa2cdc4938a5902120fd42c480ab0c9a0c0417f82571082044416a81de857b0fbc069832d041a07dc15e82c1126e30b413a804500be11f21f7c16507cf001446243e3848a12420d9c32d0366008447d4011841e081400843db8be204c21e7c0bd081e044428543cd854e0a940d0826b079309b4049437384ea0dcc04943c7892a0f1a19ec201026208f419e82f0878f16d45a343b9812a14b207cc08d01f10ec622b879e85db00ac43e42e181ba133a12dc2f50d550086100802084a709f40eac2810125045605e850a81f30a6c01d40079246001c01340a9847a0ee2039c1ed0361001e003892280b715cc2fb8b51166210e2003c07305da0754003805b131e1254054848d102601ec4f982cd11e2002c12d40a98a7a075412d8253047a0eac3c482e080b714f412d80d70152075412d800b084e035c1298ad504da09d4049805b01f202bc14f80c70f462a6c43681150b8e0dca07cc2ed03aa096c06b825304ea09b404980f90ed6016c188800b084e01cc0c7834105122634119870906ee00e207cc05b1426199c2b6886d01f102a615f878901510ebe0828122875708f415f43a984ea0af219ac031040208f419a82eb067b10cc15e407380e6075606d825a80e7096c03981bd131901ce29e80731216075419e82ed07561e2219ec25b03aa01cc48583a9067a0eae129826d04b6001c31084a30b1e20a21d4c25b057e0b8607b80d70f4501ce129825b04020b8416688f1047a035c03980f887470804140812c84530804149822883ab263c04a825b01ae031c0ea87a285db034c12d412d809a04b417643a1829624221cec6670ff62014401812914361f0c3968127142e0f9423983cf0b7e16b41ea439b8a8a048433d82de86bb02f41ae439981fe0a921cac2550b490e3e12282a0845308a4175433b85aa21f2179c33b004d02d617980b486771c0416b80e581b6028a05ac683016a0fec5de833b01c9074653f8054807b074401e436981b628a218ec0ff054d0b0e07f83b082eb0c3415740bd8792007416180bd05860f2400e817506c20c7432089b6863b00741e482c306c205d44db801d07920b0c1b0817505320a5431f831d01ae031c352854906920064233803a86c3078418e81d882eb05d410642c38b9205d416143438aa624a219cc02715710b0e106827788ae01842118784841b02b413b40bd8672009c05e41df8076219a0bac3c9003a0d0c0ba86f506c20a6431c8395063905d60ba801d03be01241a183c90b4e083427c85c906d211ac2368469093a0c2c0b28339055e0c341c782c30cd6060c638891f072f048c2258104871f172427c85850c721dd410983d303f60bc4168823c841b05d400e81df00920d0c1e485a708f2096c2b8838f06d20c742358299041a18cc31a821303f60b44152826d02450e3e2b8801d0092169c2cc859504190b0e08482a6841b08340b782a6841b05bc084417583be0f24280846709fe13f41b486f50b2a0e5c32685ef02ee05d426d82c306ee08341c74397803a077c024856d0b4e11e45a343618afa07fc10943438382077c1e4801d068612741b485c90dea0c041b08397001f0b5c007439792521e544914369802221021b0c1090b32165415082a704da13fc19443438382077c1e485a7003a0ce40ec81e1063a096c57b86f483bf0f2400e836106720d0c0ec81d103be078418e80c707550d8606d802700e90d0e06c85e8867f16541534339804e14220e5c1cb115d0c8630685610ec6024a177c575011d09fe15e8c2d182a0b7210eca1b15d6225a03aca1503ee01d408982c080eb28540fb807500c2085c108858904fe249c3c480db118a285403a80e70bd2248c42781c7043a0c82089c0fb022611f2123c6670ffa) (q (ReplayFast.packedGroup 6 0x1aac050883e8073095415082a704da1392015c6a70b46095415082a704da2002010caa715aa249c525825b036e1aa2009c0b9000d00260048021002600cc16b802a80670b4c166801f81b6007a009c00905ae008400480330072218c009804710c203840e8830d047a1e2402a404785a60022009c2d310c2059c02a81f715362c1c6168013008900e616680088067002401380db0043002416b802115aa02bc01582d30072109c00580328073008400e801b000e15d401c800905a60a242dc816505ae00ac0578ad5059a140c59b87fb100e200c4f3876f0e5a18c404783df0be2007c0fd8457010a2f4c14e40398042002416b802b06f6009a019c2cd0c4a0412010c00902ca0b5c0038021006624241768861007203fc225820d025e059c09b8a070126048c128805f0036011c16b82ed066a0de44324039801200cc003816500420b5c17689090b862184106816700de006c08483f5013615c41bb8b47007211e424a81970125026e0ff8245185a0ca2037c9b105fe19a43388865047a00c40d7403380420594019842700160d0c019844d01fe01bc00d810901560a5401d406f801200cc013844d01fe2c84213800b00c2034c166880b0586011e023820102e9011e24a80070a32170c144856f17ce2c244068819102620544ec876f11fe1cb429b890f06a617c40f481ab06de0c442ac8341050e05fc3714033801200cc1a1802702ce1f6c22b8061017a035c0638c0f0fc60e143c780f50ccd00ce00480070066059c3ed80bf0036042413b83b0806700cc00d8109063500ce169848505fe034a010c009000e011c053820d0042006c01381d9026e059c04d4021814e00240b282d7000e011c1068621004e076409b81670946024c05982bb023201bc12c824d01ba032c2f3859b0fc2080c010830f027a00ca059c2d705fe0bb2053c0070012011c213800b0686011c0b280a7021202dc00d40ab87ea045434f40a7859a03fc0d08253089a109c00581050cc2083c102843d125a041c0b8404782ca0b5c05381090036050c17685b5166e1ff44ef89bd10ca02ac11e82ff040204b402384a30165050e05f8343016f0bfc03640a782ca0b5c05382ed098202ac05b801b0532009c0ec84e70cce1fec09189d90b120fd4616864d01d717c412040b785ae15d459b85b50ff61ff44f389d913be26f44328201047a04c415285f1097e0904554824881570b5c39440a782ca029c05580bf016e006a05fcb3702ce02f63ed83bb001502ae03684950ffe006c05585a7168e139c01340a7814e0d0a05bc29908ae0fd41e7869e814f01b401382ff00fb06f400d406d81a6009a023c04d074608a40494009800e02f4023814300fa002405781091252006c2e185750fca059405b85750b8626c44bb81c7057a2312004c143008e02f40048415014e2b5400e84a70842137c05f80ff088a01b418e40bf894e219c3b480e3160e07943ec40a7801201f40a180bd014e02de21380ff076e02dc071806b0fb20c3411e8788814f002403e8143008e02f405388c500d6072c18640a7808e0142004c07d0286011c43380bd000e059411a892915aa007400480ff063a0a9413e826d01260b5446280bf0d4e165449c831703fe0f045728511045e029c1168210817f050c00380bd008e01f40b282351252007400d857510ce2b5400480ff054a0b54462831d04fa09b404985f108f213b42ce866511220ffc117844b00be0fdc20c80850f2e08b44ec81e68013001c05e8047028601f40b282351252007400d85750b722b5448f816700121a9c26f80bf054a0a9c1368939012616040ff83f7116a144205fc167160e001c25f829b012603ac20d8665017e104a075c0630322094407580c303820924636824a8013247c00e801b0aea2b5423c84ed166a1e5c4f389d900120a9c2f8859d0482199416080c31459002623c8167080215d42dc84bf053613f41248bc9012603ac1b780630a322a941a88008846b0aac46282ff124e08d407f81370896048c097822e846b247c61e867111f6072e19e816d075501f6023807d15aa02bc18c825b0e4901f60238867028602f4003892900fa042400d81cb01fe112c09782d5118a08bc19a813702ce23ec049837904a1072e4948007166e1ff44ef883d08f61c9411e8201012e06be37883aa826f09b425c407d808e219c16a88c5035e249c0a1858907ea04dc0cb85ef0652048c34f825504ae091403e8360832f065c14d87b2835f24a40238867028602f4003862105aa23140d780ff089604bc19a822f11f60de42c081ff135e09d41fc41af9252001c5838b370ffa277c41e847b012e080411e813107a60baa0a1c04705d101b62ca806c804b0d7c4ef8a871396170c425855b0e0a00943488357038619bc2a24137817a0c2c187835d108209543224047808e01d40238ab901f3036c46240b98aea006a05bc3a11189011e05b892915aa02bc22b8061008e002c21380b9118a031c06b822f0fb20a7c2f481f70f120ddc616837281730594023800b0802001c05b8929003a006c2ba80bd0b7202bc56a81c7017203e41e682a5109e08f45f640f98016115c25f829b085a03ac40881cb04ea1f6a05cc7ad035e1e92023c457000e02dc494801d003615d405e85b9015e2b540b289151076238416488c501a6283417b8783020a247c200804706ee) (ReplayFast.packedGroup 6 0x18400d8ad500720084004802f0066006c06d8165091628343c18007122a20ec01588e10082009448f806d0b8a16c403981c3039208fc29a812114722af40a24073803600cc003800900560084017883b122a28343c180db02ca23840208025123e01b42d885c509162fac3cb87a1151e01cc043406d88020a8c24585710a322a941a9806d038604ac3cb87a10a42023a036c5190ae22a941ab835305461bcc3e387cf0a4205244f2867b109601b2012c23315aa01842c48075004a17bc0d38089040d01060178a0d0f0623840b28021001208cc56a80070ae201842c48915107600ac0bd8075123e01e4333848b0ffa01044e5884a80f31004151848b04662b542b8851900c21624552835106a60d5c02883ed15ee07040e189b7042e18ec32181eb0d4e0694233812b053a1e5c18887530252148415b80f1073501d6030844f023632c407e878e807300e406b80c70fed01b60398544808306340c0848b082a1ff43fd85a70b8a16c4353864b06a214d41ab805107da069422d843b0a8a07bc0d84033803600bc462804112520b24019811111c1010600d80210056002456a823300820914171838f039a0a9c042817701260a4c09f86aa8083006c1198ad5005e2314030802b07420ce42138377012e0a8412b8b5700f100be0048007004e0084015802f0c4216e42ba82d70082029c289887d19260b34054881510c61cb40e882ef07b60c32020c02f004e00840158009000e01b407680410b02018420a80750686035c43684d080db009c0178021005600240038ad501da063c24585750862199c188880510061f0c39684f5022e0bba020c0ed0a3215d42dc818f09162d442188af70ff61ff440281c3039227644e587c3008209941a3884b07ca13d43748163074900be0048007004e0084015801b00da00bc04d85c30091026e02f809b02ca15c43ef83688137105402482cd014100be003800900560084013806d003616240c7806101b6059401785c301661c241a1402f80c201b400d8589031e122c04d8245005e1c2416683430a06324c409807b13e501b600d818f014e01b4076c0db02c901b6030823315aa1624245806d0b4e1a9c0598245005e0212059c48b0ae2199c3fe88050f8613ec32583df06a20142036c06104662b542c4806d0bde026c122838f02ee0a9a04dc5710cce1ff4402855b0f860d4427d83df00a101b6030823315aa162410c89b703822bdc12281ff00da0e3c0cc809a80db0804122838f033207340ea4051872208ac1c5402582d605a41524021804a02cc02888c505ea008403688670056001c07682cf06622382076c5750b7214645a887fd150e118c29c405180da0144059c06d004a029e16b802d0e5101b6012806d014e0bd450640a7800e00ac03688c5038e029c49380130b72199c3fe880300c22a1c3968c810a72160428b82c911c207fc10c83070ac9029e03688c50592238403680610072031204bc02b04da09d403c403983ee30b43c74025805600240038025003600e404b80490b86009c15482cd0142105416b826880bf083438489af02ce017a050c16506da12245a381670ae21c244d7805f80be0f2204bc06d0073009400d802b0012001c01c8909118a038449488670b860b3c4708167015215c438481ff00be30b4049403981a624a4012801b016e00ce4628009000e00ac2e1848906722d1c2b88061128607fc1368a24804b001c015800900720094514857505a6278c2dc80e1015100960038575001200ac4948033118a091c48a883b000e15d40b28489004a211a01cc02b00da00e203ac1650aea16e40534039800e24a401988c5141a244c04b40338aea16e40e38988805700ac01983fd004d00ae0198009000e01d41fe88c51212006c17d8a4b14b22b5405988e10446109c01c80a100560592050c3e30ae22fac3cb89d900c216241a580eb043100e617d8ad5060a1abc06880a1007102ce1fe860880eb01d4076803280eb02cc0b2803310ce03d403a88e081eb016430440b3806602cc076c2d5017f0ff446240b984ce03b41b840b38012001c2ba803310ce199c3fe89cb00b2231416488e104462fac041c0c502262a6a03ec1ff19560ccc2f44059812a2832026c3530ab500ce02682d7009a016443e803300b221f4026802700fa0594004805910fa013401380070aea199c3fe89cb059a23dc095800a80b30134041801b004e076414c81bd041a048c2c4826d007a086c15f8059186d020e0268009000e16d42ba8083004e08340b380a9050a015409b81f7029d02a60b280a789122d1a041c2d309d202a4069404d8012001c494804d014e02e400d80b3010615c425a83b4810709c447d808301c102e64948007001201340538575048e002400380b38ed20132053c009000e059400182d5118a029c27380ac814f059416a88c5150206ca026c867014e059406d8867014e059449488c5009a006c52c80b9091e0ce41d080b3084e329c33888fb047a26bc1ec837708aa16da05cc867014e02de24d816481572b1c383404d92521884289804d0153123c3ff404d8b6a15d431088c50672199c3fe89df137a23ec0268131190608f405485d6814f24a4053801b037a02aa059c57100c215da055c3e71251029e24487fe81372d8c153408f951e021a042c245071e066c153406f81960b82023c3050d52))) (q (q (ReplayFast.packedGroup 6 0x449488e104460bec4af80610b12131c1a58577043217c42b881eb104212f2000c001000e00841ee80088003008c00482f30002238400b8009004218840038b370ff61ff45438013135e07fc49b85810ace2544294827d0569004e4ec802d00120bcc49480210c42004c00385b90bee30e41208463043a1e0a00bc02d00120bcc4708929004218840098a0d01b6035c3c180c702ca1f6401f81f70cce08743fd40018562083401680ed00120bcc494802d141a1e0c18f82a30cee0184011845701a620ec48a80210c42004c0038415002e1604161891f01ae10043cc866706de1fec40387fd0252279c50d80250a42272c28e82df04c606545e480f1092604940908b8d037607240008028804700241798929009600b400482f30042188400980070b72245441d88e10046028c33387fb100a200c0948a1b0f861cb41c0802f02ca01ac55387830312049c01c8a1708fe11d2017c021000e16e431080130012199c401872d07021fec50d89d913ce1ff4179883b122a082c0178033123e131c077894c806700b400482f3122a00843108007084e09cc18881dd07861de41b88bdd0b02018c0ff810312a208bc13e83f8804716e406d8a0d02ca2a9c01180328097002415982b1005a0bcc01086210026001c494891f041a16e45068aa70046015c0198164807f16040ff84150042188400982230bd2115c030836b0432199c1b781d717e61fea01cc0210012001c28d81d2805b002417988c5000e008431080130072199a00bc0070042002418f8261007e005a012c7530252279c6188141044210bc10f81f2802f001c010856f0a320a8c00486770b72225c13084c3103e208c0f6865d0e26005a010c01b009a00940108165005a0b2c08680ad03fe24da010c04b0012013433580070b86009416b802d004231c41ad891f06a20f12010c02d001216240108053135e07fc3848c2d01160df40284053815a0132010c025009a00b402f802100a5017e16b830f0616210437a80ac80430084012804d05ae00b42c48119052a07f410980cb045d014e012804b0d1e002402682d7005a0fd428684bf015a26bc0ff831101162cec565847a809b00240518021005a0024025866b000e170c01280d301b6115c058806102ca1c041ba8785092a247c1a88401013100b6016804b8056009600d8021004a0024179804b11c2059403580e3019e0ab43ec886f0245012e1678009004200940728164804b002420a8701004a001c02589290006058421280a3123e17d401b84608097002420a8701004a012c0c4848b02be247c0868021009a014c0e2820d065e0aba029c009082a1c040c4848b000e057c48f810d004214642b886670ff61ff440289d9150e00bc3e184f5041a118c157813b045e0d145468ae4809b002420a8701004a162402581890916057c48f810d00420bdc3c1804d06ea083403189af02e6014607982dc809b06240038009082a1c0448a883b091614642b886670ff6201c3fe88050252057454789cb005e1f0c03888e50afe13d403380650cb6014c2a586b301a9012e0108009082a1c040518a0d00121054380802500421e0c00484150e0220ec48a848b000e32c4156858900c221b410b88e103f20acc18f8571123e199c03a87fb100e05ec0948a8f032a051a012c02502ca0384010402d800e109400440258012009433580070b86008464d857100121054380832d01a6032c0e2819104190096010800905e624a417a804a804301044848021004a006a010c021005700241798138804301040048021000e071c01585c30592009c41d83a10cd62cac40b87c3091e203450d815b0bca131c376809f05b60c9a015c02105aa006c01582c5005a0cea015c007038e052c026802b084e199c1bb87fd0b1201844e58a8717d62ac40b283511481013e16a80a2809b001c2b8802a80430084020c027118900be24385c50099009600480070f9a009414740218042006c004800705aa1f340518025067100864848021003600ae00482f305922384012c061128603ec0314021803600241798929016e002400e895f000e15c428c81c715ee199c2d387fb0ffa201454387c3153a0d442c4806100a20f7c164822308022ee421f847911f60bf43574009805e00840158009000e00942ba804112522a0433640418082219c56a80230b0215d42dc862105aa2314106806303fe059c1fc81c1045e030c1c94041804615d42dc803302ca2cdc07c80398aea16e40e3838c8067122c33387fd1396156c1a885f516c9008e48a883b004600cc43340238a3215d42dc818916a22bdc3fd88070ffa201440181c30392276437e89cb150e1f0c3968537135a0e0401c8151009e008c3b9810f0ee21cc416780b88073005c4724033908a231448a883b01da15d42dc848b16a22bdc3fd87fd038627644e5855b002e1062012c01b004a017c0178009000e00840158571007200bc012886705aa231400d804102ca01b401982bc80db00bc01282e88083006c119802f00420094433800905aa231456a81890b12105424582e902ce00cc48f845906ee2cd408e85b700f60f7c04987c109e609b40cf403382ce08cc56a8589005e04dc2f78123012600f4117818708362242012c01b0b1200bc0198025048a26cc6584025805e00840158009000e15c401280399252170c3ef40258066) (ReplayFast.packedGroup 6 0x276c21d83d5051606143da806d0c5e0d6404e83cb0852043a027c0a3191e02b4012c23b004a055404c404b81460b5c0358031124e003c072809102ca2d443fe89cb009e012404680b1012a1ab402580aa809f01ac2408b5080970b9c23c8447083e0d4405a400f81460b5c07180070062006c00780a301c2059401e804905ea0aba01ec06b0ae6199c3fe89df0ff6286c41d85f70cd6033c02d80db18f220f425e80d5051613341678326801f003c027804b118900c6073800f0c42019409c866b0146059407180070062314405683ff08020e5c28f403181c6021c3108013000e028c00f80ad055e00ae04f8031005607dc01e8367037d007e060801e80cb01ac07380c900920024007891502ca028c0718621000e004c0438079005e0d441fe80890312122c0af80ad14a2147c65487970f4201ec47d803714362a3c3e0867702ba0d2403884fb02a60194034831110aa152a044c08d05ea034404440c981ce059407180a3000e000c05682af013e00c401581f704fd005e3108013002e017c14c80670c8e03241c1821481cf024407140e5809e2312071cc8f0145037e03583ad0299037624a80c28193032403540db80d616f4335805b0886078c0b782830516058c22e83d106a90356035825d04be2092067c06b0ae619ac2de8c9a806b00d407440cd87660d32065c005162d032613d82d08123024401240c3844a01aa060c0cb005603741a740858cbe0084345406d8916082c1ce406b80da021403681ff00d624da042c0610109010604680410181027e037832c80db0a3c106858100da0144063800703f2010c04f8348809b023402640bf8692010a026c041009a1a2a009c0130035009607180cf004900063528000817b042c00040b996aa000205bc209000102d61f980008167112400040b185f20002055c26f000102a60ac80008143047c000409f8316000204dc2b9000102663c58000812f06d4000409181ce0002047c1a3000102360668000811313c40004087833a0002042c3bf0001020e1b1800080fb1e44000407990ae0002039ca55000101b6291800080d720dc000406783260002031c9d70001017e22f800080bb2d4c000405992c6000202bcc6300010156184800080a71bec00040518c060002026c5cf0001010e2a480008083178400040338a8e0002017c54d000100ae293800080431494000401f898a000200bc4f90001004e2c2800080131754000400783c20002002c587000300041798008800300140b2802100560024003800100660ac406d88c5008215c400b868f005e23ec1118091124e296400940178056002400f8017091e06a2020c0210066000403e4033892e00ca017c02b000200bc004403381f20086010804f001100be21b82e7016900860028165041a231400080330056002400f8001000e19ac07180cf137626c43ec856d14b200f200fc00502ca00ac0008009003e0c1418182f30fe20b9c4af80be803f007c169801f005e002400b866b00420ac401580070002010457b81c11212088c26381e30976249a020c021000201f4484801e805f007c1698017000e16d400f82a9051a169c004866b00560b940108001005e15c4484814b098e12f42f8834a805f000414c81ff0afa242402182131956073c3ec401f805e0084158800502ca007c017800f001100be002816501c22312010c009015a028c24b80d30081005e00482f3125100160158415000a005c0048005082a1c04000802112520ff464740218012028c0178005001210543808001004100be0048007005615d4333802f0ffa272c20a870117d601341588223014501360038575005e00ac00486670ff6286c24588050f861ff44e58b1302b6107c1a884190cae206c5f589c107ca0d1c4258a8713b21054380883b0bf6154435b8265064a0174431402f805e0ac4004802b082a1c0400080a30446013447d809100f901361f480c4805f001400484150e02000424b802101450016004866b082a00ac0038563000900ae026800900561c04462802f000224240418338809b00bc000804b83b200e615d82ae805f00bc015816500121c040008039003604e433581bd007f1254587814a807300bc0158165000e002438080010aea00e415483c7004100e6004802f0056059400387010002231419c8b37100e27fc03080bd011a0a4423e81c103b610743ec88fb01ee089a017c00900561c04392802b00121c04000802f00670ff4494402f8056059400487010002001c24a81d9041a0bfc273801b14b2199c0b783f50b121fec2d3864904262764075402b805600b601680db008100b615482d303bd00ae004802b000e0f74004800105e624a448480be805700ac229800100360a642c480610976032405587848057083400480a305ae006c015802d0562162422883f500020a6448a891f005e12d4392402f801219ac00385190ae20ddc33383870ff61ff41a889d914362a1c55885370b4e16bc2e086490be231e42ab86b5035a132c06f81f0805b11440008407005207641d7402992120102012c0550fb1001600b800900361c0400280a305aa231400080090e02001405184890cd6001c16788e109ce329a002c001000a06f446240058002001200bc0090e02005c0008023817e24a2010c92900b2231200bc2c9000200243808a5900362424009c009000e)) (q (ReplayFast.packedGroup 5 0x32c4001403f818e000a01ec44300d500de5068002806b287400f403181ae000a017c42b00d500b6585801e8053292400f402596a201aa010c05100050076245801e802f106400f40158ae601aa004c495003d00164628009000a0e840358003003e109c1bb8b510ffa115c4e5872701950016035801f118a00245a887fd13960e841478beb0006001403080590041003605b80028013000c0068029011a006c0048027118a257c354809b004a0054009828f01ee007400b83ab027d0076001801f051e002c213802501ee0034014808d0036002400e8027118a257c354809b002a061c010813f049e089c0bd809302660cac0bc846705b100860628002802f023400486a905fa03440108255072a191c14a8230801b00a400d8027118a257c0128015001a10dc04680470012004c02f80b30532019c05c8a790c8e029400b825700ee08da014c027005100460088182805301ac001801b005203641474029803e000c4948025002a0a3c07b800b02c20eac47d8671007e0312012c027002201ac001801b00260a3c0058097084e03143ec8377006a00dc03e80570c8600ba00fc165002300b4001400f821a000e008803102ca0094001800f014e01240148007041a0abc16b801f061a125410083ab047a030c05d878910f6042404383990471007e106800f0052059c003800300de2a6c58381f7008a00146124011806205940128029041a000c00780a70092001c15782d7091201fc061856d10f6017400f80bd061a048c008808b075608f4080813703ee08e2012c06b0052001c15782bb0006029c02482d707ae00c40b28ac3102601ec24a8671004a107a018c091005100964c1835100be21ea001c00f10ce000c3108909015a23140038025055e0594018803d008203744948a3d005700140154041800624244628867015a003c0128165007a059c310809f03ee028201ec06b000e0abc2b982bb07fa0ef44148928806301ac2b9891500fe199c49487fb100e1ff440282f50f06276454789cb0f860624245848307c213d459a817d010100ae020808d01be013404280328007219c0078927121202b400988c5000e0abc00f8003003a0424015830d040208f41d5833d073205b2015c3f500cd000e43380ad12122314007802502ca249c009801f02ce001c0ab8031000624a4004805300f200bc0318073006e024c0d287d904da119c236858c803f001c15780870056007a018ca4b000624a2007c0a305ae01ac01889270ae617dc41d89150146003c0258c8f000e013c0b2803d16a201243fd88070ffa200c5098a1b0dfa272c39680cd015a32a447d86770906285c44b83230856) (ReplayFast.packedGroup 4 0x50006000400580250ffa272c024800c800300140018031003600fc0038013008e000405f4003800a002400b80110042002400282a9002e0b34007868f073e238c41a80030032006c00a801d031e009421887fd100a284c18a831313961f0c01783e5006a26b4014843a802f007c00b8005001200860578019000e00aa00fc005000e00243c388e10032006c18f86770079005e0028009006e0bd400c801b002a023400e86670ffa272c00b8040803300fc018800100a9002600183430032007c00480c2803f0134002401986860014003803f0006006c00980b90062013400080330086008402280a90c820d240dc81f50bde29fc00c830d0d1a04d41788281045a05dc008866b00a200ec016891e802f005c1ff8098800700140ec8365004e006c00281d90072008c01287fd003e000a011c023059a009c00d8015000a076401c82710686012c46f4023804e006c00a800503b200e413882a90046012c47d4027804e0012001c003009e2a6a013c03f0106017c0188348800b009c002401f858e007a001c5330005014603a8002809f044c001404d81a6000a025c829003d012600f812b000500ee01d80028017002c0014047812e000a022c08f0005003e00783a68083))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2483662 : (runProg 6 (evenMask 217) (s2483662,get4 s2483662 0) p2483662).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h58 h59 h60 h64 h74 h84 h89 h92 h96 h100 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2483662 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3861,(R u1 Z3 1),(R u1 Z3 1)⟩,Z954,(R u57 Z2067 57),Z2824⟩,⟨⟨(R u7 Z315 7),Z3961,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1184,Z2335,(R u121 Z3137 121)⟩,⟨⟨Z531,Z4054,Z531,Z531⟩,Z1544,Z2464,Z3352⟩,⟨⟨Z762,Z4146,Z762,Z762⟩,(R u100 Z1855 100),(R u100 (R u84 Z2683 84) 100),Z3651⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3883,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1028,(R u74 Z2150 74),Z2859⟩,⟨⟨(R u7 Z344 7),Z3979,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u57 Z1242 57),Z2359,Z3199⟩,⟨⟨Z605,(R Z4072 u96 96),Z605,Z605⟩,Z1568,(R u57 Z2503 57),Z3449⟩,⟨Z802,(R u101 Z1891 101),(R u101 Z2742 101),Z3715⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3919,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1097 u30 30),(R Z2221 u123 123),Z2900⟩,⟨⟨(R u65 Z424 65),Z4017,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2383,Z3252⟩,⟨⟨(R (R Z673 u10 10) u30 30),Z4095,(R (R Z673 u10 10) u30 30),(R (R Z673 u10 10) u30 30)⟩,(R (R Z1630 u30 30) u64 64),Z2577,Z3530⟩,⟨Z864,(R u101 Z1934 101),Z2770,Z3760⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3942,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,(R u7 Z1139 7),(R u37 Z2291 37),(R u121 Z2940 121)⟩,⟨⟨(R u74 Z485 74),(R Z4035 u96 96),(R u74 Z485 74),(R u74 Z485 74)⟩,(R Z1471 u30 30),Z2427,Z3317⟩,⟨⟨(R u7 Z722 7),Z4128,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u100 Z1751 100),Z2639,Z3596⟩,⟨(R u84 Z905 84),Z2025,Z2796,Z3805⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3866,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u84 Z997 84),(R u121 Z2096 121),Z2836⟩,⟨⟨(R u71 Z321 71),(R Z3965 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1197,Z2341,(R u121 Z3144 121)⟩,⟨⟨Z541,Z4058,Z541,Z541⟩,(R Z1548 u96 96),Z2475,Z3384⟩,⟨⟨Z771,Z4152,Z771,Z771⟩,(R u100 Z1866 100),(R u100 (R u84 Z2692 84) 100),Z3666⟩⟩,⟨⟨⟨(R Z61 u10 10),Z3896,(R Z61 u10 10),(R Z61 u10 10)⟩,Z1051,Z2188,Z2869⟩,⟨⟨(R u71 Z366 71),(R Z4002 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1288,Z2369,(R Z3206 u122 122)⟩,⟨⟨(R Z621 u5 5),(R Z4077 u96 96),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1590,(R u121 Z2525 121),Z3456⟩,⟨(R Z810 u96 96),(R u101 Z1898 101),Z2754,Z3721⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3923,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1112,Z2253,Z2908⟩,⟨⟨(R u74 Z470 74),Z4021,(R u74 Z470 74),(R u74 Z470 74)⟩,(R u60 (R u28 Z1398 28) 60),Z2392,(R Z3259 u123 123)⟩,⟨⟨(R u74 Z679 74),Z4102,(R u74 Z679 74),(R u74 Z679 74)⟩,(R u101 (R u65 Z1692 65) 101),(R Z2591 u122 122),Z3564⟩,⟨Z883,(R u101 Z1939 101),Z2780,Z3776⟩⟩,⟨⟨⟨Z267,Z3946,Z267,Z267⟩,(R u7 Z1149 7),(R u101 Z2307 101),Z3105⟩,⟨⟨(R u74 Z491 74),Z4040,(R u74 Z491 74),(R u74 Z491 74)⟩,(R Z1494 u89 89),Z2434,Z3321⟩,⟨⟨(R u71 Z739 71),Z4132,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1755,(R Z2645 u123 123),Z3615⟩,⟨Z915,(R Z2034 u36 36),Z2801,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R u84 Z1017 84) u92 92),(R u121 Z2109 121),Z2843⟩,⟨⟨(R u71 Z332 71),Z3970,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u84 Z1209 84),Z2346,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u74 Z573 74),Z4063,(R u74 Z573 74),(R u74 Z573 74)⟩,Z1553,Z2485,Z3390⟩,⟨⟨Z777,Z4157,Z777,Z777⟩,(R u100 Z1870 100),(R u37 Z2716 37),Z3690⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3903,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R Z1070 u69 69),(R (R Z2195 u44 44) u59 59),(R Z2885 u64 64)⟩,⟨⟨(R u71 Z370 71),Z4008,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1341,Z2374,Z3211⟩,⟨⟨Z635,Z4085,Z635,Z635⟩,Z1595,Z2541,Z3498⟩,⟨Z833,(R u37 Z1906 37),Z2760,Z3745⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3928,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1124,(R u100 Z2260 100),(R u57 Z2923 57)⟩,⟨⟨(R u74 Z477 74),Z4026,(R u74 Z477 74),(R u74 Z477 74)⟩,(R u28 Z1406 28),Z2408,Z3292⟩,⟨⟨Z687,Z4117,Z687,Z687⟩,Z1712,Z2600,Z3570⟩,⟨(R u84 Z892 84),(R u37 (R u7 Z1971 7) 37),Z2786,Z3783⟩⟩,⟨⟨⟨Z289,Z3951,Z289,Z289⟩,(R u71 Z1165 71),(R u101 Z2317 101),(R u57 Z3112 57)⟩,⟨⟨Z509,Z4044,Z509,Z509⟩,(R Z1499 u89 89),(R (R Z2456 u44 44) u64 64),Z3328⟩,⟨⟨(R u71 Z746 71),Z4136,(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z1787 u36 36),(R u60 Z2649 60),Z3620⟩,⟨(R Z938 u20 20),Z2051,Z2806,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3879,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R u84 Z1021 84) u92 92),(R (R (R Z2140 u10 10) u44 44) u58 58),Z2855⟩,⟨⟨(R u7 Z339 7),Z3974,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u84 Z1221 84),Z2353,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u74 Z583 74),(R Z4068 u96 96),(R u74 Z583 74),(R u74 Z583 74)⟩,Z1560,(R u57 Z2490 57),Z3430⟩,⟨⟨Z791,Z4163,Z791,Z791⟩,(R u37 Z1885 37),(R u101 Z2734 101),Z3708⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3908,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1076,Z2214,Z2889⟩,⟨⟨(R Z410 u10 10),Z4012,(R Z410 u10 10),(R Z410 u10 10)⟩,Z1384,Z2378,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R Z646 u69 69),Z4090,(R Z646 u69 69),(R Z646 u69 69)⟩,(R Z1603 u96 96),(R Z2563 u58 58),Z3506⟩,⟨(R u65 Z849 65),(R u37 Z1913 37),Z2766,Z3756⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3937,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,Z1128,(R Z2272 u124 124),(R u57 Z2927 57)⟩,⟨⟨(R u74 Z481 74),Z4030,(R u74 Z481 74),(R u74 Z481 74)⟩,Z1447,Z2414,(R (R Z3312 u96 96) u124 124)⟩,⟨⟨Z705,Z4121,Z705,Z705⟩,(R Z1734 u36 36),(R Z2618 u59 59),Z3577⟩,⟨(R u84 Z901 84),(R u101 (R u71 Z1997 71) 101),Z2792,Z3789⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3955,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u71 Z1172 71),Z2329,(R u57 Z3123 57)⟩,⟨⟨Z523,Z4049,Z523,Z523⟩,Z1534,(R (R Z2460 u44 44) u64 64),Z3337⟩,⟨⟨Z754,Z4141,Z754,Z754⟩,(R u100 Z1845 100),(R u100 Z2676 100),Z3642⟩,⟨(R u84 Z947 84),(R u100 Z2056 100),Z2813,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3862,(R u1 Z5 1),(R u1 Z5 1)⟩,Z958,(R u57 Z2070 57),Z2829⟩,⟨⟨(R u7 Z316 7),Z3962,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1186,Z2336,(R u121 Z3138 121)⟩,⟨⟨Z535,Z4055,Z535,Z535⟩,Z1545,Z2465,Z3375⟩,⟨⟨Z768,Z4147,Z768,Z768⟩,(R u100 Z1857 100),(R u100 Z2685 100),Z3661⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3884,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1032,(R u74 Z2161 74),Z2862⟩,⟨⟨(R u71 Z362 71),Z3999,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u57 Z1248 57),Z2361,Z3200⟩,⟨⟨Z606,(R Z4073 u96 96),Z606,Z606⟩,Z1569,(R u121 Z2516 121),Z3452⟩,⟨(R Z805 u96 96),(R u101 Z1892 101),(R u101 Z2746 101),Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3920,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1102 u30 30),(R Z2222 u123 123),Z2901⟩,⟨⟨(R u65 Z428 65),Z4018,(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R Z1392 u92 92) u123 123),Z2385,Z3253⟩,⟨⟨(R (R Z675 u10 10) u30 30),Z4096,(R (R Z675 u10 10) u30 30),(R (R Z675 u10 10) u30 30)⟩,(R u37 (R u1 Z1666 1) 37),Z2586,Z3531⟩,⟨Z871,(R u101 Z1936 101),Z2771,Z3762⟩⟩,⟨⟨⟨Z247,Z3943,Z247,Z247⟩,(R u7 Z1145 7),(R u37 Z2294 37),(R u121 Z2942 121)⟩,⟨⟨(R u74 Z486 74),Z4036,(R u74 Z486 74),(R u74 Z486 74)⟩,Z1475,Z2429,Z3318⟩,⟨⟨(R u7 Z725 7),Z4129,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u100 Z1752 100),(R Z2641 u123 123),Z3610⟩,⟨(R u84 Z906 84),Z2026,Z2797,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u84 Z1000 84),(R u121 Z2100 121),Z2837⟩,⟨⟨(R u71 Z322 71),Z3966,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1198,Z2342,(R u121 Z3149 121)⟩,⟨⟨Z545,Z4059,Z545,Z545⟩,(R Z1549 u96 96),Z2482,Z3385⟩,⟨⟨Z772,Z4153,Z772,Z772⟩,(R u100 Z1867 100),Z2700,Z3670⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3897,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z1054,(R (R Z2191 u44 44) u59 59),(R Z2880 u64 64)⟩,⟨⟨(R u71 Z367 71),Z4004,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R (R Z1313 u10 10) u30 30) u58 58),Z2370,(R Z3207 u122 122)⟩,⟨⟨(R Z625 u5 5),(R Z4078 u96 96),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1591,(R u121 Z2529 121),Z3458⟩,⟨Z811,(R u101 Z1899 101),Z2755,Z3722⟩⟩,⟨⟨⟨Z141,Z3924,Z141,Z141⟩,Z1117,(R u100 Z2254 100),Z2909⟩,⟨⟨(R u74 Z472 74),Z4023,(R u74 Z472 74),(R u74 Z472 74)⟩,(R u28 Z1400 28),Z2394,(R Z3260 u123 123)⟩,⟨⟨Z681,Z4114,Z681,Z681⟩,(R u101 (R u65 Z1698 65) 101),(R Z2592 u122 122),Z3566⟩,⟨Z884,(R u101 Z1940 101),Z2781,Z3778⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3947,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u71 Z1158 71),(R u101 Z2310 101),(R u57 Z3106 57)⟩,⟨⟨Z493,Z4041,Z493,Z493⟩,(R Z1495 u89 89),Z2435,Z3322⟩,⟨⟨(R u71 Z740 71),Z4133,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1758,(R Z2646 u123 123),Z3616⟩,⟨Z917,(R u100 Z2048 100),Z2802,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3876,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R u84 Z1018 84) u92 92),Z2112,Z2847⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3971,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1212,Z2347,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u74 Z574 74),Z4064,(R u74 Z574 74),(R u74 Z574 74)⟩,Z1555,Z2486,Z3410⟩,⟨⟨Z778,Z4158,Z778,Z778⟩,(R u37 Z1873 37),Z2722,Z3691⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3904,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1072 u69 69),Z2205,Z2886⟩,⟨⟨Z386,Z4009,Z386,Z386⟩,(R u28 Z1347 28),Z2375,Z3231⟩,⟨⟨Z637,Z4086,Z637,Z637⟩,Z1597,Z2557,Z3500⟩,⟨(R u65 Z840 65),(R u37 Z1907 37),Z2762,Z3746⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3930,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1125,Z2262,(R u57 Z2924 57)⟩,⟨⟨(R u74 Z478 74),Z4027,(R u74 Z478 74),(R u74 Z478 74)⟩,(R u60 (R u28 Z1407 28) 60),Z2409,Z3293⟩,⟨⟨(R u74 Z696 74),Z4118,(R u74 Z696 74),(R u74 Z696 74)⟩,Z1729,Z2601,Z3572⟩,⟨(R u84 Z894 84),(R u37 (R u7 Z1973 7) 37),Z2788,Z3784⟩⟩,⟨⟨⟨Z290,Z3952,Z290,Z290⟩,(R u71 Z1167 71),(R u101 Z2320 101),(R u57 Z3116 57)⟩,⟨⟨Z514,Z4045,Z514,Z514⟩,Z1531,(R Z2457 u44 44),Z3331⟩,⟨⟨(R u71 Z748 71),Z4138,(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z1788 u36 36),(R u60 Z2652 60),Z3632⟩,⟨(R Z940 u20 20),Z2052,Z2807,Z3830⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3880,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R u84 Z1022 84) u92 92),(R (R (R Z2141 u10 10) u44 44) u58 58),Z2856⟩,⟨⟨(R u7 Z340 7),Z3975,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1224,Z2354,Z3188⟩,⟨⟨(R Z597 u92 92),(R Z4069 u96 96),(R Z597 u92 92),(R Z597 u92 92)⟩,Z1562,(R u57 Z2493 57),Z3433⟩,⟨⟨Z795,Z4164,Z795,Z795⟩,(R u37 (R Z1888 u5 5) 37),(R u101 Z2736 101),Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3909 u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1088,(R Z2217 u123 123),Z2895⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4013,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R (R Z1388 u89 89) u92 92),Z2380,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z647 u69 69),Z4091,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1604 u96 96),Z2564,Z3519⟩,⟨(R u65 Z853 65),Z1931,Z2767,Z3757⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3938,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u7 Z1132 7),Z2276,(R u57 Z2928 57)⟩,⟨⟨(R u74 Z482 74),Z4032,(R u74 Z482 74),(R u74 Z482 74)⟩,Z1461,Z2415,(R (R Z3313 u96 96) u124 124)⟩,⟨⟨(R u7 Z713 7),Z4123,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1735 u36 36),(R Z2619 u59 59),Z3589⟩,⟨(R u84 Z902 84),(R u101 (R u71 Z1999 71) 101),Z2793,Z3791⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3956,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1174 71),Z2330,(R u57 Z3124 57)⟩,⟨⟨Z525,(R Z4050 u96 96),Z525,Z525⟩,Z1535,(R (R Z2461 u44 44) u64 64),Z3338⟩,⟨⟨Z758,Z4142,Z758,Z758⟩,(R u100 Z1846 100),(R u84 Z2677 84),Z3644⟩,⟨(R u84 Z948 84),Z2057,Z2815,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3863,(R u1 Z6 1),(R u1 Z6 1)⟩,Z961,(R u57 Z2074 57),Z2833⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3963,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1191,Z2339,(R u121 Z3142 121)⟩,⟨⟨Z538,Z4056,Z538,Z538⟩,Z1546,Z2470,Z3380⟩,⟨⟨Z769,Z4148,Z769,Z769⟩,(R u100 Z1861 100),(R u84 Z2686 84),Z3663⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3885,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1046 u5 5),(R Z2164 u122 122),Z2863⟩,⟨⟨(R u71 Z364 71),Z4000,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u57 Z1253 57),Z2365,Z3204⟩,⟨⟨Z609,(R Z4074 u96 96),Z609,Z609⟩,Z1571,(R u121 Z2519 121),Z3454⟩,⟨(R Z807 u96 96),(R u101 Z1895 101),Z2748,Z3718⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3921,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1104,Z2250,Z2906⟩,⟨⟨(R u74 Z467 74),(R Z4019 u96 96),(R u74 Z467 74),(R u74 Z467 74)⟩,(R u28 Z1395 28),Z2386,Z3257⟩,⟨⟨(R Z676 u30 30),Z4100,(R Z676 u30 30),(R Z676 u30 30)⟩,(R u37 (R u1 Z1672 1) 37),(R Z2588 u122 122),Z3545⟩,⟨Z873,(R u101 Z1937 101),Z2772,Z3763⟩⟩,⟨⟨⟨Z261,Z3944,Z261,Z261⟩,(R u7 Z1146 7),Z2299,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩,⟨⟨(R u74 Z487 74),Z4037,(R u74 Z487 74),(R u74 Z487 74)⟩,Z1476,Z2430,Z3319⟩,⟨⟨(R u71 Z733 71),Z4130,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u100 Z1753 100),(R Z2642 u123 123),Z3613⟩,⟨Z908,Z2031,Z2799,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z1002 84),(R u121 Z2102 121),Z2839⟩,⟨⟨(R u71 Z330 71),Z3967,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1202,Z2344,(R u121 Z3150 121)⟩,⟨⟨Z546,Z4060,Z546,Z546⟩,(R Z1550 u96 96),Z2483,Z3386⟩,⟨⟨Z773,Z4154,Z773,Z773⟩,(R u100 Z1868 100),(R u37 Z2710 37),Z3675⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3898,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1058,(R (R Z2193 u44 44) u59 59),(R Z2881 u64 64)⟩,⟨⟨(R u71 Z368 71),Z4006,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u74 Z1331 74),Z2371,(R Z3209 u122 122)⟩,⟨⟨Z628,Z4083,Z628,Z628⟩,Z1592,(R u121 Z2532 121),Z3477⟩,⟨(R u1 Z814 1),(R u101 Z1901 101),Z2757,Z3724⟩⟩,⟨⟨⟨Z152,Z3926,Z152,Z152⟩,Z1121,Z2256,Z2910⟩,⟨⟨(R u74 Z473 74),Z4024,(R u74 Z473 74),(R u74 Z473 74)⟩,(R u60 (R u28 Z1401 28) 60),Z2401,(R Z3262 u123 123)⟩,⟨⟨(R u74 Z684 74),Z4115,(R u74 Z684 74),(R u74 Z684 74)⟩,(R u101 (R u65 Z1703 65) 101),(R Z2593 u122 122),Z3568⟩,⟨(R Z887 u20 20),(R u101 Z1941 101),Z2783,Z3780⟩⟩,⟨⟨⟨Z285,Z3949,Z285,Z285⟩,(R u71 Z1161 71),(R u101 Z2311 101),(R u57 Z3110 57)⟩,⟨⟨Z497,Z4042,Z497,Z497⟩,(R Z1496 u89 89),Z2437,Z3324⟩,⟨⟨(R u71 Z742 71),Z4134,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1763,Z2647,Z3618⟩,⟨Z932,(R u100 Z2049 100),Z2804,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3877,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z1019 84),Z2117,Z2850⟩,⟨⟨Z334,Z3972,Z334,Z334⟩,(R u84 Z1215 84),Z2348,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u74 Z576 74),(R Z4065 u96 96),(R u74 Z576 74),(R u74 Z576 74)⟩,Z1556,Z2487,Z3424⟩,⟨⟨Z785,Z4160,Z785,Z785⟩,(R u37 Z1879 37),(R u101 Z2729 101),Z3696⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3905,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R Z1073 u69 69),Z2209,Z2887⟩,⟨⟨(R u1 Z404 1),Z4010,(R u1 Z404 1),(R u1 Z404 1)⟩,(R u28 Z1349 28),Z2376,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z641,Z4087,Z641,Z641⟩,Z1598,Z2560,Z3503⟩,⟨(R u65 Z843 65),(R u37 Z1909 37),Z2764,Z3752⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3932,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1126,(R u100 Z2264 100),(R u57 Z2925 57)⟩,⟨⟨(R u74 Z479 74),Z4028,(R u74 Z479 74),(R u74 Z479 74)⟩,(R u60 (R u28 Z1410 28) 60),Z2411,Z3298⟩,⟨⟨(R u74 Z697 74),Z4119,(R u74 Z697 74),(R u74 Z697 74)⟩,Z1730,(R Z2615 u59 59),Z3574⟩,⟨Z895,(R u37 (R u7 Z1974 7) 37),Z2790,Z3786⟩⟩,⟨⟨⟨Z293,Z3953,Z293,Z293⟩,(R u71 Z1169 71),(R u101 Z2322 101),(R u57 Z3117 57)⟩,⟨⟨Z515,Z4046,Z515,Z515⟩,Z1532,(R (R Z2458 u44 44) u64 64),Z3333⟩,⟨⟨(R u71 Z749 71),Z4139,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u100 Z1799 100),(R u60 Z2658 60),Z3633⟩,⟨(R u84 Z944 84),(R u100 Z2054 100),Z2808,Z3833⟩⟩⟩,⟨⟨⟨⟨Z35,Z3881,Z35,Z35⟩,Z1023,(R (R Z2142 u10 10) u58 58),Z2857⟩,⟨⟨(R u7 Z341 7),Z3976,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u84 Z1227 84),Z2356,Z3192⟩,⟨⟨Z599,(R Z4070 u96 96),Z599,Z599⟩,Z1563,(R u57 Z2497 57),Z3439⟩,⟨⟨Z797,Z4167,Z797,Z797⟩,(R u101 Z1889 101),(R u101 Z2738 101),Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3910 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1092,(R Z2219 u123 123),Z2896⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4015,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2381,Z3246⟩,⟨⟨(R Z651 u69 69),Z4092,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u28 Z1611 28),(R Z2565 u58 58),Z3521⟩,⟨(R u65 Z856 65),(R u101 Z1932 101),Z2768,Z3758⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3939,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u7 Z1135 7),(R u37 Z2278 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u74 Z483 74),Z4033,(R u74 Z483 74),(R u74 Z483 74)⟩,(R Z1469 u30 30),Z2418,(R (R Z3315 u96 96) u124 124)⟩,⟨⟨(R u7 Z714 7),Z4124,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u100 Z1749 100),(R Z2620 u59 59),Z3591⟩,⟨(R u84 Z903 84),(R u101 (R u71 Z2000 71) 101),Z2794,Z3792⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3958,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1175 71),Z2332,(R u121 Z3132 121)⟩,⟨⟨Z526,Z4051,Z526,Z526⟩,Z1536,Z2462,Z3339⟩,⟨⟨Z759,Z4143,Z759,Z759⟩,(R u100 Z1853 100),(R u100 Z2679 100),Z3645⟩,⟨(R u84 Z950 84),Z2061,Z2817,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3864,(R u1 Z7 1),(R u1 Z7 1)⟩,Z969,(R u121 Z2093 121),Z2834⟩,⟨⟨(R u71 Z320 71),Z3964,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1196,Z2340,(R u121 Z3143 121)⟩,⟨⟨Z540,Z4057,Z540,Z540⟩,(R Z1547 u96 96),Z2472,Z3382⟩,⟨⟨Z770,Z4149,Z770,Z770⟩,(R u100 Z1865 100),(R u100 (R u84 Z2689 84) 100),Z3665⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3895,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1049 u5 5),Z2170,Z2865⟩,⟨⟨(R u71 Z365 71),Z4001,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u57 Z1254 57),Z2367,(R Z3205 u122 122)⟩,⟨⟨(R Z620 u5 5),(R Z4075 u96 96),(R Z620 u5 5),(R Z620 u5 5)⟩,Z1574,(R u121 Z2523 121),Z3455⟩,⟨(R Z808 u96 96),(R u101 Z1896 101),Z2753,Z3719⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3922,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1108,(R u100 Z2251 100),Z2907⟩,⟨⟨(R u74 Z469 74),Z4020,(R u74 Z469 74),(R u74 Z469 74)⟩,(R u28 Z1397 28),Z2388,(R Z3258 u123 123)⟩,⟨⟨(R (R Z678 u10 10) u30 30),Z4101,(R (R Z678 u10 10) u30 30),(R (R Z678 u10 10) u30 30)⟩,(R u37 (R u1 Z1677 1) 37),(R Z2589 u122 122),Z3550⟩,⟨Z882,(R u101 Z1938 101),Z2773,Z3775⟩⟩,⟨⟨⟨Z264,(R Z3945 u96 96),Z264,Z264⟩,(R u7 Z1148 7),(R u101 Z2304 101),(R (R u60 (R (R (R Z3073 u44 44) u58 58) u59 59) 60) u64 64)⟩,⟨⟨(R u74 Z488 74),Z4039,(R u74 Z488 74),(R u74 Z488 74)⟩,Z1477,Z2432,Z3320⟩,⟨⟨(R u71 Z736 71),Z4131,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u100 Z1754 100),(R Z2644 u123 123),Z3614⟩,⟨Z910,(R Z2033 u36 36),Z2800,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z1008 84),(R u121 Z2106 121),Z2841⟩,⟨⟨(R u71 Z331 71),Z3969,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1205 u20 20),Z2345,Z3158⟩,⟨⟨(R (R Z568 u10 10) u44 44),Z4061,(R (R Z568 u10 10) u44 44),(R (R Z568 u10 10) u44 44)⟩,(R Z1552 u96 96),Z2484,Z3388⟩,⟨⟨Z774,Z4156,Z774,Z774⟩,(R u100 Z1869 100),(R u37 Z2712 37),Z3689⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3902,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1060,(R (R Z2194 u44 44) u59 59),(R Z2884 u64 64)⟩,⟨⟨(R u71 Z369 71),Z4007,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2372,(R Z3210 u122 122)⟩,⟨⟨Z631,Z4084,Z631,Z631⟩,Z1594,Z2537,Z3488⟩,⟨(R u1 Z817 1),(R u101 (R Z1904 u69 69) 101),Z2758,Z3733⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3927,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,Z1123,(R u100 Z2258 100),Z2911⟩,⟨⟨(R u74 Z476 74),Z4025,(R u74 Z476 74),(R u74 Z476 74)⟩,(R u60 (R u28 Z1404 28) 60),Z2404,(R Z3263 u123 123)⟩,⟨⟨(R u74 Z685 74),Z4116,(R u74 Z685 74),(R u74 Z685 74)⟩,(R u101 (R u65 Z1704 65) 101),Z2594,Z3569⟩,⟨(R u84 Z891 84),(R u37 (R u7 Z1962 7) 37),Z2784,Z3782⟩⟩,⟨⟨⟨Z287,Z3950,Z287,Z287⟩,(R u71 Z1163 71),(R u101 Z2313 101),(R u57 Z3111 57)⟩,⟨⟨Z500,Z4043,Z500,Z500⟩,(R Z1498 u89 89),Z2444,Z3327⟩,⟨⟨(R u71 Z745 71),Z4135,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1765,Z2648,Z3619⟩,⟨Z935,(R u100 Z2050 100),Z2805,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3878,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R u84 Z1020 84) u92 92),(R (R Z2138 u44 44) u58 58),Z2853⟩,⟨⟨(R u7 Z338 7),Z3973,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u84 Z1220 84),Z2349,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z581,(R Z4066 u96 96),Z581,Z581⟩,Z1557,Z2488,Z3427⟩,⟨⟨Z788,Z4161,Z788,Z788⟩,(R u37 Z1880 37),(R u101 Z2732 101),Z3707⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3906,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R Z1075 u69 69),Z2211,Z2888⟩,⟨⟨(R u1 Z405 1),Z4011,(R u1 Z405 1),(R u1 Z405 1)⟩,(R Z1367 u59 59),Z2377,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z644,Z4088,Z644,Z644⟩,(R Z1600 u96 96),(R Z2562 u58 58),Z3505⟩,⟨(R u65 Z847 65),(R u37 Z1910 37),Z2765,Z3753⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3936,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1127,(R u100 Z2267 100),(R u57 Z2926 57)⟩,⟨⟨(R u74 Z480 74),Z4029,(R u74 Z480 74),(R u74 Z480 74)⟩,(R u60 (R u28 Z1413 28) 60),Z2412,Z3304⟩,⟨⟨Z702,Z4120,Z702,Z702⟩,Z1732,(R Z2616 u59 59),Z3575⟩,⟨Z899,(R u101 (R u71 Z1988 71) 101),Z2791,Z3787⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3954,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1171 71),Z2325,(R u57 Z3118 57)⟩,⟨⟨Z522,Z4048,Z522,Z522⟩,Z1533,(R Z2459 u64 64),Z3335⟩,⟨⟨(R u71 Z751 71),Z4140,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1817,Z2674,Z3635⟩,⟨(R u84 Z945 84),(R u100 Z2055 100),Z2811,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3882,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1025,(R (R (R Z2143 u10 10) u44 44) u58 58),Z2858⟩,⟨⟨(R u7 Z343 7),Z3978,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1232 u96 96),Z2358,Z3193⟩,⟨⟨Z602,(R Z4071 u96 96),Z602,Z602⟩,Z1566,(R u57 Z2499 57),Z3443⟩,⟨Z799,(R u101 Z1890 101),(R u101 Z2740 101),Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3914,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1095,(R Z2220 u123 123),Z2898⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4016,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2382,Z3247⟩,⟨⟨Z652,Z4094,Z652,Z652⟩,(R u28 Z1612 28),(R Z2567 u58 58),Z3525⟩,⟨(R Z859 u89 89),(R u101 Z1933 101),Z2769,Z3759⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3941,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,(R u7 Z1137 7),(R u37 Z2285 37),(R u121 Z2939 121)⟩,⟨⟨(R u74 Z484 74),Z4034,(R u74 Z484 74),(R u74 Z484 74)⟩,(R Z1470 u30 30),Z2420,(R (R Z3316 u96 96) u124 124)⟩,⟨⟨(R u7 Z720 7),Z4125,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u100 Z1750 100),Z2621,Z3595⟩,⟨(R u84 Z904 84),Z2011,Z2795,Z3801⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3959,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1182,Z2333,(R u121 Z3136 121)⟩,⟨⟨Z529,Z4052,Z529,Z529⟩,Z1543,Z2463,Z3341⟩,⟨⟨Z761,Z4145,Z761,Z761⟩,(R u100 Z1854 100),(R u84 Z2680 84),Z3649⟩,⟨(R u84 Z952 84),Z2064,Z2821,Z3860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2483662 ok2483662)
