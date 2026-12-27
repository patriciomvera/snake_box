import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s2072467 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 11437260579116744491030) (lf 2056403) (lf 141839281831940)) (node (lf 117108525703317) (lf 1441187619047604256) (lf 3408153) (lf 117108525703317)) (node (lf 14966579355) (lf 990909030104334484) (lf 3539303) (lf 14966579355)) (node (lf 128104447402149) (lf 12986944728738332016672) (lf 116559775957036) (lf 128104447402149))) (node (node (lf 7231862348606289805445) (lf 12416639145) (lf 2056315) (lf 7231862348606289805445)) (node (lf 118208171548823) (lf 1884359) (lf 3473717) (lf 118208171548823)) (node (lf 88521223381137) (lf 53332287348761) (lf 3441021) (lf 88521223381137)) (node (lf 97318390292621) (lf 1071984270166769830) (lf 1523770) (lf 97318390292621))) (node (node (lf 918828891648401540) (lf 9224227823600260169882) (lf 14093884496544902529118) (lf 918828891648401540)) (node (lf 6789122479188201341064) (lf 15906513101) (lf 3211591) (lf 6789122479188201341064)) (node (lf 8338730055520019054755) (lf 14832853147) (lf 116558433779736) (lf 8338730055520019054755)) (node (lf 16040583343) (lf 1941613) (lf 139652339056726) (lf 16040583343))) (node (node (lf 10403111059) (lf 69823216672799) (lf 3252619) (lf 10403111059)) (node (lf 121506572230797) (lf 14698586323) (lf 3408215) (lf 121506572230797)) (node (lf 100617059377319) (lf 139103053717709) (lf 126454307012636) (lf 100617059377319)) (node (lf 864788446912544912) (lf 7449747505) (lf 864788446912544912) (lf 864788446912544912)))) (node (node (node (lf 10872832132) (lf 11437512784544503480342) (lf 1728691) (lf 10872832132)) (node (lf 954848892909928580) (lf 12953575585) (lf 3522841) (lf 954848892909928580)) (node (lf 1318945) (lf 103367511405016791359471638) (lf 3408241) (lf 1318945)) (node (lf 8560118009301034123428) (lf 15504007331) (lf 126455380754476) (lf 8560118009301034123428))) (node (node (lf 2751602697) (lf 12953526425) (lf 16980599019) (lf 2751602697)) (node (lf 819742003801809042) (lf 12101532535098593296452) (lf 3424567) (lf 819742003801809042)) (node (lf 123705863938193) (lf 5973385241) (lf 3359103) (lf 123705863938193)) (node (lf 1062946280693907596) (lf 7047274537) (lf 1572928) (lf 1062946280693907596))) (node (node (lf 1433745) (lf 1024059) (lf 14093884494345342271550) (lf 1433745)) (node (lf 7969822190145161576584) (lf 15906611405) (lf 3457353) (lf 7969822190145161576584)) (node (lf 10773096719422698307588) (lf 9224371956933029675162) (lf 126454038577176) (lf 10773096719422698307588)) (node (lf 4362477615) (lf 139104127639725) (lf 1884262) (lf 4362477615))) (node (node (lf 1677893651) (lf 140200686117051) (lf 3482023) (lf 1677893651)) (node (lf 990879889489084556) (lf 981902380739747986) (lf 3539287) (lf 990879889489084556)) (node (lf 127005875364007) (lf 9298167940976811344076) (lf 100066832859176) (lf 127005875364007)) (node (lf 417811) (lf 1657385143260282928) (lf 417811) (lf 417811)))) (node (node (node (lf 9463472261) (lf 855785096552530070) (lf 8523800631) (lf 9463472261)) (node (lf 30238650343447) (lf 5704884293) (lf 3309863) (lf 30238650343447)) (node (lf 53330676293661) (lf 999917878962176150) (lf 3506545) (lf 53330676293661)) (node (lf 8560118009301034107016) (lf 108203214782563847118798918) (lf 117659958689846) (lf 8560118009301034107016))) (node (node (lf 92919001325701) (lf 105015911276699) (lf 16846119099) (lf 92919001325701)) (node (lf 10330573015638421454868) (lf 181426532859980) (lf 3350935) (lf 10330573015638421454868)) (node (lf 8265006124671624773776) (lf 15101272279) (lf 3473791) (lf 8265006124671624773776)) (node (lf 4228243495) (lf 15638249640) (lf 117661971955796) (lf 4228243495))) (node (node (lf 3288473609) (lf 1024045) (lf 2089153) (lf 3288473609)) (node (lf 102814874558611) (lf 6510223377) (lf 3244363) (lf 102814874558611)) (node (lf 1368103) (lf 68725987057749) (lf 94568469331996) (lf 1368103)) (node (lf 4362477585) (lf 8523735147) (lf 139653412798566) (lf 4362477585))) (node (node (lf 46730922074117) (lf 105015911309471) (lf 3244303) (lf 46730922074117)) (node (lf 2214846487) (lf 12544200349672429731860) (lf 3408225) (lf 2214846487)) (node (lf 22542605918217) (lf 69825498701855) (lf 123156577386536) (lf 22542605918217)) (node (lf 12550824099) (lf 974931) (lf 12550824099) (lf 12550824099)))) (node (node (node (lf 13221601413) (lf 106115288719529) (lf 1908953) (lf 13221601413)) (node (lf 10256777044239291965458) (lf 1630279) (lf 3506473) (lf 10256777044239291965458)) (node (lf 87045020344130017658339344) (lf 1777753) (lf 3187075) (lf 87045020344130017658339344)) (node (lf 129205167038635) (lf 128108608413863) (lf 138550679928886) (lf 129205167038635))) (node (node (lf 92369178402948) (lf 1126004372998078634) (lf 139105000063196) (lf 92369178402948)) (node (lf 119307817394327) (lf 7315529805) (lf 3473729) (lf 119307817394327)) (node (lf 11476967587) (lf 1008925627905638552) (lf 94568200896536) (lf 11476967587)) (node (lf 12819226795) (lf 15906726059) (lf 123159664394326) (lf 12819226795))) (node (node (lf 11879587985) (lf 69823350956087) (lf 139654889996480) (lf 11879587985)) (node (lf 88521223397525) (lf 5839167571) (lf 3424597) (lf 88521223397525)) (node (lf 10847144907794660253730) (lf 121510733455517) (lf 116558702215196) (lf 10847144907794660253730)) (node (lf 106114751766697) (lf 139654017663206) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 86321931657363) (lf 9371810785588751483038) (lf 3211543) (lf 86321931657363)) (node (lf 12819112095) (lf 119311307530389) (lf 3514795) (lf 12819112095)) (node (lf 10920940888539839889416) (lf 53332690051153) (lf 139649252048936) (lf 10920940888539839889416)) (node (lf 169328146415636) (lf 1007667) (lf 169328146415636) (lf 169328146415636))))) (node (node (node (node (lf 1204357) (lf 11437512784544503578662) (lf 2056371) (lf 1204357)) (node (lf 117108257235077) (lf 106115691389089) (lf 3424537) (lf 117108257235077)) (node (lf 12819095703) (lf 990910679573102740) (lf 3391851) (lf 12819095703)) (node (lf 128104447402121) (lf 12986944727638820388896) (lf 117659287601196) (lf 128104447402121))) (node (node (lf 1122313) (lf 12416639129) (lf 8523849851) (lf 1122313)) (node (lf 118209782161559) (lf 5436399685) (lf 3506485) (lf 118209782161559)) (node (lf 106113677893785) (lf 5973401625) (lf 3473789) (lf 106113677893785)) (node (lf 130303739125901) (lf 1071983720075411622) (lf 116561118134336) (lf 130303739125901))) (node (node (lf 385041) (lf 532539) (lf 14093884496544902529086) (lf 385041)) (node (lf 7969714099905612644488) (lf 14832738501) (lf 3342663) (lf 7969714099905612644488)) (node (lf 1351717) (lf 14967070931) (lf 117657945423896) (lf 1351717)) (node (lf 8781505959783715651750) (lf 8389501035) (lf 1835104) (lf 8781505959783715651750))) (node (node (lf 14161207443) (lf 106115691405495) (lf 3326211) (lf 14161207443)) (node (lf 720662262378037388) (lf 14295916691) (lf 3424599) (lf 720662262378037388)) (node (lf 127005875314855) (lf 121510330736797) (lf 138548935098396) (lf 127005875314855)) (node (lf 1466419) (lf 7315529777) (lf 1466419) (lf 1466419)))) (node (node (node (lf 1089541) (lf 105015777091735) (lf 137454121795762) (lf 1089541)) (node (lf 1237015) (lf 12953526433) (lf 3277083) (lf 1237015)) (node (lf 53328528793625) (lf 103367511432038939215052822) (lf 3441009) (lf 53328528793625)) (node (lf 8560081976655523119240) (lf 15772442787) (lf 138550008840236) (lf 8560081976655523119240))) (node (node (lf 2751668233) (lf 12416524441) (lf 16980598971) (lf 2751668233)) (node (lf 963857191877664914) (lf 12101460473105837752328) (lf 3473719) (lf 963857191877664914)) (node (lf 123708011454621) (lf 6510288921) (lf 3383707) (lf 123708011454621)) (node (lf 1062944631225090188) (lf 7047274537) (lf 126456722931776) (lf 1062944631225090188))) (node (node (lf 11678236816) (lf 532525) (lf 17114718399) (lf 11678236816)) (node (lf 7969822190145161560200) (lf 14832738445) (lf 3490121) (lf 7969822190145161560200)) (node (lf 95119098552483) (lf 1810525) (lf 138548666662936) (lf 95119098552483)) (node (lf 4362477613) (lf 139104127393965) (lf 2064508) (lf 4362477613))) (node (node (lf 46730922074131) (lf 106115691372719) (lf 3514795) (lf 46730922074131)) (node (lf 990878240020267148) (lf 1744981) (lf 3359067) (lf 990878240020267148)) (node (lf 1035923583082487970) (lf 1826911) (lf 102265856147496) (lf 1035923583082487970)) (node (lf 12550856883) (lf 1657385142991847472) (lf 12550856883) (lf 12550856883)))) (node (node (node (lf 10000343173) (lf 828762948696850582) (lf 7986798679) (lf 10000343173)) (node (lf 47832447000599) (lf 5704818693) (lf 3326247) (lf 47832447000599)) (node (lf 53328528744465) (lf 972895731106496662) (lf 3539313) (lf 53328528744465)) (node (lf 1400875) (lf 108203214782563847118798886) (lf 123157516910646) (lf 1400875))) (node (node (lf 92919001391241) (lf 105015911211163) (lf 2072701) (lf 92919001391241)) (node (lf 10330573011789929414664) (lf 1794253) (lf 3375425) (lf 10330573011789929414664)) (node (lf 8265006124671624741008) (lf 14564384921) (lf 3506559) (lf 8265006124671624741008)) (node (lf 12819243183) (lf 1925227) (lf 1736788) (lf 12819243183))) (node (node (lf 9731940489) (lf 1024029) (lf 2072801) (lf 9731940489)) (node (lf 120409073885339) (lf 6510223377) (lf 3342667) (lf 120409073885339)) (node (lf 30239321546787) (lf 53332555767837) (lf 100066027552796) (lf 30239321546787)) (node (lf 97318524526761) (lf 8523735143) (lf 139654889193596) (lf 97318524526761))) (node (node (lf 5704458261) (lf 140200551866551) (lf 3260687) (lf 5704458261)) (node (lf 4228128799) (lf 12544182333624451366932) (lf 3440993) (lf 4228128799)) (node (lf 57727112224777) (lf 1144037465621479582) (lf 1376296) (lf 57727112224777)) (node (lf 12550824083) (lf 974899) (lf 12550824083) (lf 12550824083)))) (node (node (node (lf 11074183301) (lf 106115288719513) (lf 1777849) (lf 11074183301)) (node (lf 100615582834835) (lf 6912925767) (lf 3522857) (lf 100615582834835)) (node (lf 88521357631641) (lf 53332287348821) (lf 3219847) (lf 88521357631641)) (node (lf 129205167022243) (lf 1071984270166999238) (lf 139650191573046) (lf 129205167022243))) (node (node (lf 95118293082253) (lf 1126004372998078618) (lf 2089087) (lf 95118293082253)) (node (lf 119307280507017) (lf 6241755205) (lf 3506497) (lf 119307280507017)) (node (lf 15235063971) (lf 104576584825608357357961242) (lf 100065759117336) (lf 15235063971)) (node (lf 16040452267) (lf 16846282987) (lf 1753174) (lf 16040452267))) (node (node (lf 7674638256168252833928) (lf 69823350956079) (lf 3162371) (lf 7674638256168252833928)) (node (lf 88521223397517) (lf 6107603027) (lf 3490133) (lf 88521223397517)) (node (lf 96218610196643) (lf 139103053766813) (lf 117658213859356) (lf 96218610196643)) (node (lf 97318390276241) (lf 139654017663150) (lf 97318390276241) (lf 97318390276241))) (node (node (lf 117108257235091) (lf 9371810785588483047582) (lf 3227927) (lf 117108257235091)) (node (lf 14966595743) (lf 990910679573217476) (lf 3424615) (lf 14966595743)) (node (lf 10920940892388331929608) (lf 53332689952801) (lf 100067101294636) (lf 10920940892388331929608)) (node (lf 1499191) (lf 811091) (lf 1499191) (lf 1499191))))) (node (node (node (node (lf 1335429) (lf 11437512784544503578646) (lf 1859795) (lf 1335429)) (node (lf 117108525670533) (lf 12953575609) (lf 3473689) (lf 117108525670533)) (node (lf 14966579351) (lf 103367511432038939215151174) (lf 3285391) (lf 14966579351)) (node (lf 128104447385737) (lf 15101321377) (lf 123156845821996) (lf 128104447385737))) (node (node (lf 22541666230281) (lf 106115288604825) (lf 8523833451) (lf 22541666230281)) (node (lf 118209782145171) (lf 4765294601) (lf 3522869) (lf 118209782145171)) (node (lf 123705863938201) (lf 6510288981) (lf 3506557) (lf 123705863938201)) (node (lf 130303739076749) (lf 1908841) (lf 117660629778496) (lf 130303739076749))) (node (node (lf 148437157003280) (lf 483373) (lf 14093884496544902398014) (lf 148437157003280)) (node (lf 7969822190145161576596) (lf 15906480325) (lf 3408201) (lf 7969822190145161576596)) (node (lf 2751766563) (lf 14967070875) (lf 123155503644696) (lf 2751766563)) (node (lf 1450033) (lf 8389501005) (lf 126458870415456) (lf 1450033))) (node (node (lf 7748434236364146507923) (lf 106115691405487) (lf 3350935) (lf 7748434236364146507923)) (node (lf 8117288054694580748428) (lf 14698602707) (lf 3473751) (lf 8117288054694580748428)) (node (lf 127005338427555) (lf 139103053717661) (lf 139648446742556) (lf 127005338427555)) (node (lf 450611) (lf 1657385143260479568) (lf 450611) (lf 450611)))) (node (node (node (lf 2483101701) (lf 105015642742935) (lf 8523800679) (lf 2483101701)) (node (lf 17044108140563) (lf 12953460897) (lf 3211553) (lf 17044108140563)) (node (lf 53330676293663) (lf 119311441649815) (lf 3457393) (lf 53330676293663)) (node (lf 8560118005452542083208) (lf 128658297348258) (lf 139649520484396) (lf 8560118005452542083208))) (node (node (lf 84122371432581) (lf 864792845495894168) (lf 17114816699) (lf 84122371432581)) (node (lf 963870386419851410) (lf 12101532535098593296392) (lf 3506487) (lf 963870386419851410)) (node (lf 106113677861009) (lf 14564384981) (lf 3408255) (lf 106113677861009)) (node (lf 1062946280693858444) (lf 860201) (lf 138551351017536) (lf 1062946280693858444))) (node (node (lf 1187857) (lf 532509) (lf 2089213) (lf 1187857)) (node (lf 10404224882845128286226) (lf 6510223437) (lf 3539273) (lf 10404224882845128286226)) (node (lf 95119098552453) (lf 53332555817045) (lf 139648178307096) (lf 95119098552453)) (node (lf 4362477609) (lf 130307833036972) (lf 2080894) (lf 4362477609))) (node (node (lf 5704425491) (lf 106115691372703) (lf 3547567) (lf 5704425491)) (node (lf 990879889489035404) (lf 51132995510293) (lf 3318163) (lf 990879889489035404)) (node (lf 1035927981531652258) (lf 69825498701915) (lf 105564391079976) (lf 1035927981531652258)) (node (lf 12282388643) (lf 1657384043480219696) (lf 12282388643) (lf 12282388643)))) (node (node (node (lf 11074084997) (lf 855785096552431766) (lf 7986798647) (lf 11074084997)) (node (lf 47832446984211) (lf 14228750533) (lf 3424553) (lf 47832446984211)) (node (lf 53330676293657) (lf 999917878962077846) (lf 3252619) (lf 53330676293657)) (node (lf 102816082665643) (lf 108203214755541699262988326) (lf 1490998) (lf 102816082665643))) (node (node (lf 83572548509828) (lf 138001528610971) (lf 1711436586065690716) (lf 83572548509828)) (node (lf 10330573015638421454856) (lf 1925325) (lf 3408193) (lf 10330573015638421454856)) (node (lf 2617548835) (lf 14564368537) (lf 3539327) (lf 2617548835)) (node (lf 16040468655) (lf 109412288176133265261609002) (lf 126458065109076) (lf 16040468655))) (node (node (lf 10805715081) (lf 1564735) (lf 2072769) (lf 10805715081)) (node (lf 981871590655615122) (lf 15034097868) (lf 3375445) (lf 981871590655615122)) (node (lf 30239724216359) (lf 68725987057693) (lf 102265050841116) (lf 30239724216359)) (node (lf 106114751783085) (lf 8523735087) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 5704491029) (lf 140200551866543) (lf 3293455) (lf 5704491029)) (node (lf 4228112407) (lf 12544200349672429617172) (lf 3473761) (lf 4228112407)) (node (lf 10920688686960707141640) (lf 1144037465621446814) (lf 126455112319016) (lf 10920688686960707141640)) (node (lf 417829) (lf 1007715) (lf 417829) (lf 417829)))) (node (node (node (lf 13221666949) (lf 12953526455) (lf 15638143161) (lf 13221666949)) (node (lf 118207768879251) (lf 179227241136199) (lf 3375413) (lf 118207768879251)) (node (lf 106113677910173) (lf 48934106603545) (lf 3391869) (lf 106113677910173)) (node (lf 1053937981860438178) (lf 1071984270166999206) (lf 105565599039546) (lf 1053937981860438178))) (node (node (lf 95118293049477) (lf 1126004372998013082) (lf 69826975096895) (lf 95118293049477)) (node (lf 101715094446217) (lf 7315497029) (lf 3522881) (lf 101715094446217)) (node (lf 11476983971) (lf 14967087323) (lf 102264782405656) (lf 11476983971)) (node (lf 12819226791) (lf 16040943787) (lf 126458199326806) (lf 12819226791))) (node (node (lf 1204243) (lf 69823350956063) (lf 3195139) (lf 1204243)) (node (lf 121506840682651) (lf 5704933395) (lf 3539285) (lf 121506840682651)) (node (lf 100616656707747) (lf 123709890928797) (lf 123155772080156) (lf 100616656707747)) (node (lf 106114751766673) (lf 7449976913) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 117108525670547) (lf 1581121) (lf 3277079) (lf 117108525670547)) (node (lf 10671579287) (lf 990910679573217428) (lf 3457383) (lf 10671579287)) (node (lf 10920940892388331913224) (lf 12986944728738600517712) (lf 102266124582956) (lf 10920940892388331913224)) (node (lf 34638307581975) (lf 811059) (lf 34638307581975) (lf 34638307581975))))) (node (node (node (node (lf 1335443) (lf 11437512780695877238806) (lf 1859763) (lf 1335443)) (node (lf 954846693886673028) (lf 12953575601) (lf 3490073) (lf 954846693886673028)) (node (lf 14966841503) (lf 103367511432038939215151126) (lf 3375473) (lf 14966841503)) (node (lf 6789194545579406164104) (lf 15772475619) (lf 1409068) (lf 6789194545579406164104))) (node (node (lf 1677860873) (lf 12953526441) (lf 8523833435) (lf 1677860873)) (node (lf 118209782210711) (lf 5436383241) (lf 3359031) (lf 118209782210711)) (node (lf 106113677893777) (lf 53332287332377) (lf 3539325) (lf 106113677893777)) (node (lf 792728653582860428) (lf 860263) (lf 123158187999296) (lf 792728653582860428))) (node (node (lf 1302673) (lf 483357) (lf 14093884496544365527102) (lf 1302673)) (node (lf 7969822186296669536392) (lf 13758931085) (lf 3424585) (lf 7969822186296669536392)) (node (lf 2751766533) (lf 14698569883) (lf 1245208) (lf 2751766533)) (node (lf 3288719401) (lf 8389500973) (lf 138553498501216) (lf 3288719401))) (node (node (lf 1220629) (lf 106115691405471) (lf 3449251) (lf 1220629)) (node (lf 990879889489084564) (lf 14430134419) (lf 3490135) (lf 990879889489084564)) (node (lf 127005875298467) (lf 139103053652125) (lf 94569274638376) (lf 127005875298467)) (node (lf 417827) (lf 1657385143260479536) (lf 417827) (lf 417827)))) (node (node (node (lf 4630585349) (lf 855785096552530086) (lf 8523800663) (lf 4630585349)) (node (lf 30238247673875) (lf 869299194036617376) (lf 3178789) (lf 30238247673875)) (node (lf 35736342732825) (lf 999917878962176198) (lf 3482023) (lf 35736342732825)) (node (lf 8560118009301034123400) (lf 1892455) (lf 105565330604086) (lf 8560118009301034123400))) (node (node (lf 92918464454789) (lf 1531963) (lf 16846250171) (lf 92918464454789)) (node (lf 1253401) (lf 12101532535098593280008) (lf 3522871) (lf 1253401)) (node (lf 123708011454617) (lf 119311441764505) (lf 3441023) (lf 123708011454617)) (node (lf 3288719399) (lf 15638257833) (lf 139650862661696) (lf 3288719399))) (node (node (lf 2214731785) (lf 1024065) (lf 2089185) (lf 2214731785)) (node (lf 102815008792731) (lf 794705) (lf 3195211) (lf 102815008792731)) (node (lf 92370051022980) (lf 53332555767885) (lf 92369446043676) (lf 92370051022980)) (node (lf 3288670225) (lf 1957999) (lf 138553901154406) (lf 3288670225))) (node (node (lf 1677893637) (lf 105015911309487) (lf 3211535) (lf 1677893637)) (node (lf 1302559) (lf 12544200349672429731908) (lf 3375457) (lf 1302559)) (node (lf 1384489) (lf 69825498701911) (lf 117659019165736) (lf 1384489)) (node (lf 12282388627) (lf 1007735) (lf 12282388627) (lf 12282388627)))) (node (node (node (lf 13221568645) (lf 855784546461073558) (lf 7986667575) (lf 13221568645)) (node (lf 10256777031044749778962) (lf 13691822212) (lf 3457321) (lf 10256777031044749778962)) (node (lf 53330676293649) (lf 999917328870719638) (lf 3449251) (lf 53330676293649)) (node (lf 102815948431523) (lf 131407277777095) (lf 126456051843126) (lf 102815948431523))) (node (node (lf 92368641532036) (lf 855786745484361882) (lf 16980484317) (lf 92368641532036)) (node (lf 10330573015638421438472) (lf 15705260236) (lf 3440961) (lf 10330573015638421438472)) (node (lf 11208532131) (lf 15101272217) (lf 85772107743256) (lf 11208532131)) (node (lf 11745452199) (lf 16040960235) (lf 138552693194836) (lf 11745452199))) (node (node (lf 11879456905) (lf 69823350956091) (lf 1843393) (lf 11879456905)) (node (lf 981886983952621714) (lf 1728595) (lf 3391829) (lf 981886983952621714)) (node (lf 56628540153895) (lf 139103053766869) (lf 105563585773596) (lf 56628540153895)) (node (lf 106114751783081) (lf 69826438324271) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 5704425477) (lf 140200551866527) (lf 3326223) (lf 5704425477)) (node (lf 10805829783) (lf 121510599237843) (lf 3490145) (lf 10805829783)) (node (lf 10920940892388331929636) (lf 1843297) (lf 138549740404776) (lf 10920940892388331929636)) (node (lf 303125) (lf 1007699) (lf 303125) (lf 303125)))) (node (node (node (lf 13221798021) (lf 101717107875993) (lf 15571026104) (lf 13221798021)) (node (lf 100615985504407) (lf 1753287) (lf 3391797) (lf 100615985504407)) (node (lf 106113677910169) (lf 6510288983) (lf 3416479) (lf 106113677910169)) (node (lf 1417261) (lf 1044962122311188646) (lf 123157785346106) (lf 1417261))) (node (node (lf 112711552966797) (lf 1126002723126591642) (lf 69826438225983) (lf 112711552966797)) (node (lf 119309428072601) (lf 7315628109) (lf 3547567) (lf 119309428072601)) (node (lf 15235113123) (lf 14832853203) (lf 105563317338136) (lf 15235113123)) (node (lf 16040452263) (lf 9224444023324234498218) (lf 138552827412566) (lf 16040452263))) (node (node (lf 10134659219) (lf 69823216672815) (lf 3227907) (lf 10134659219)) (node (lf 121506572230805) (lf 14430150867) (lf 3359063) (lf 121506572230805)) (node (lf 127004935774371) (lf 139103322218653) (lf 1277980) (lf 127004935774371)) (node (lf 106114751733905) (lf 7449976881) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 86321931657349) (lf 4362592305) (lf 3375385) (lf 86321931657349)) (node (lf 12819095707) (lf 972894631594852500) (lf 3506535) (lf 12819095707)) (node (lf 92919941079177) (lf 12986944728738600517664) (lf 105564659515436) (lf 92919941079177)) (node (lf 65425170161703) (lf 679987) (lf 65425170161703) (lf 65425170161703))))))
set_option maxRecDepth 524288 in
private def p2072467 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x135c05946ab89ce12b2353c5ed07d517ee2fd837c8ce30c9c1a886a708690c7618e867082270c9c16981130c2d1aa6193865a8d4f148426c82f48d4b077426140f181e202ca351c28f0cea1222340c027016d187e1018681040911be1b5844487530fb430f82d308dd0d361a6837e859b0b341a7837c85770bc415d82f286770b6c1a6836d06750b7616c82dd0752026230fc3ed07ce0b3430f46a1848616b234fc38107c20fba34ec2db069a0bc21bdc3eb06f60fba053c0a706251a6e1b880988d33096c12e84628d2f017c055410f822a043c2ae4685839a045434240a7814e0dcc18746958882179c18242b1869a0d3c158461f87a212fa265c40f0c3d128620683d3088511a614f839e82f301cc0fc84a108d200ac318807303f2128c2508487099611a4193869100560eb432081790c6e042c0aa84768d270db41b885f68d23009408980b68d1f00ac1d6817c899b0b74178449b89361332344c6890c6d1a361a783828d1710440aa83d5040617a4221468988e21212343c2cd0bed1a1614084b70976120c26384f7064e00ac1d682cf0c820abc176c2ed07051a0e015832b0c6d1a060aa81530cad0a4e14982f48cff00ac059467d892a142a23bc477053919ee07e8061015918e601d81a68c3b100417e460583b618722efc1eb02960574109820f013e09bc025803303b6061a295c26304360a3c244809f0c09147e0ec8225051d146e0cb8677056d11ce0f98473056d0d2621883488a2f08cc14381a88a2b079c0f4845e8a1f143c16581a9058e0c02287c2c9058a0c02286c1eb04e6140e216823883ab07540ee84fd8c12012c067823689f307c411f44ed83ca0812275c1e50405133e19585de891f105c24744b1838218e2000c4b10001124e2588492808b13b4022447b8a2a11ea25fc51b099d117628d845c893712fc24d44c78a2e131a1dac51f0769139e27c84e6899713e426544c98a1e143223ac50f09f911c628784c8867714ac19d43b58a060ed219dc4eb0675011623a804488c711c4022400188c6000231cc44b076e0f6a151c31f0545184e10f86128bbf0eb42ef462983d618a2247c31d091d18160f582108c030f2431c427783d609da28cc2190c01123e16c8093060d08f611e8044875300041d4847888bb1174000445b87ca0fb41e881cf0bed016602c8604829300040a4845b0a32123a33cc197047119de21782388ceb029c10842cb85920b2c0d4450583d611ce21781990471100e12982490aa90a8e1be82a3060908f62828472846f08f420182368ce70794319467185b20bc2309c211041e027c309426d82c2083a135c26d04d6012a2ffc1df0bfd19be16c83088cdb022c188466b8296065c0d34669832e0502333c03b024203b20d7c1af0405138e04780b288cf119c271433f81ce038c19f82cb06d1181e10c86068ccb0c4c18a82e506e5198e2e884150b3519862e084170b35134e12785ae8563134c158465f83ca081a32ec36505f90b4616882ac8c07084c10881bd0c0518be217862e8cb70d4417846518046194232cc3f705e1195e048808f08c119560f281f88ca707e41ff82f08ca305440bd464f8126105c102448983ba075402544838a2e120a236c46d091111be2378044892f00fc0d5446988d2125a31dc3cb0c75125628b84948baf05f414085d7092919362eb84c68c970b3c1c14649814a084a268c4d10561177e08a81cd005605f405b84970a1e121226bc5df09ad191e05183128c8b08841084643864e045405840d780c2035a320c329005602da1cdc21f042106fe1cf839b037e0f6a31fc07305e518f612a81c5051d18ee01f81ac81af03f406b448789f2121a31cc199035518de1d682cf055918d605182128c6710540ab82028c63055c1d5817889bf14ac26f462f83d6098c11d4449813e012a1ddc3bb08150ea628d845c83770edc1ed81c1037608e21c9c41104b20f4c1d48392868b01440278280820304041a28372888f0b6418343ef88920fbc223462d87e60fe422241b5837e06d40c7462b8a42136628b84d88c5309dc0258627819e09c411d4277832a09da312c3d307c9133e26782b084ef09bc11c427584ea09dc0254623832e08fa310c08106ca0b7c17e460984ca182230fc36f0889062e11d823f01f2062a30ec1d30095186e20282fc8afb092c121857c8c33063c09b81908c2f0d441c1461584c60842309c16100951846127854a8c1f092c127858a8c1b07cc0f88008831706e4025415b8296074c0ad818a8c1705740f682128c13099c025460782c209ac10a46058366180e07c804a8c03075c0b0818e8bff075c02545fd85c20bf2233c46709e517c62f884d68bf711042fcc52909dd129e05884a70a5611fa2fbc045056211bc28d84ce8beb083c1098103015513de27c84f68be70cd420f451d8a3a17c628f84f08bdf0b7c18945098bba14222f6c5290a0d13ee28b84fa895f11b425745298a5614a22f5c42b081517a629784a98a2e12a22f3c52f0bcb145c27145e385c2102a252c46d0949178616f830e8bbf147c240446b88d6128a26dc07b05c60bf2261c03b035911de2618465808a119423b446b88d6136a2eec51f0a39176e25985d98a56129a2ebc517096d1186000804508ba146c237445f8002118422f44bd88da12f22eac51f09ad127e28f849e8727055c1c983fd0405) (ReplayFast.packedGroup 6 0x93c2c743098612093c29f46f985121bde304803b00b606a416082d48af315c42b785790ae91bd6217840a8de7093c2d24497849e16a2161c1b303aa09ea06fc6f3032e001430681e105860bec1b180df07720ada161c19703e2001414b82c505860b1c24b81a902760164074823508151bce0cb80050c1a19e428d823708560d8c01f80cf05f60b140d484890d9b16a4267c24f0b9505962bb84cf0a9504f609b813d02ca18e427e462386660a7a168c02905a115e61c885788c1b034c218860d0c451ae603982f0899b01ac26641c7839e071c349450384d2140a33bc1b9034d178e114808689d317542ee84e889f3175432943b9885e13e2120c3b90ced04fe2e682590b29029e0f582df0bde178405381010862178c19e8241027e1ae205ac02b0169117e0a3814508bd04a60938667025216b42a585c7039a13ec25b84950d1d19a60f88389029619a2360c4110d810d260698348804f0ca401343ab86561b321cec3af07390afe1b782be82f307940bc42ad87560ab2369c4170da50b3619282cc8d73101435c415d843205722efc21f0bbd146e0f8851a873b08841ce41d78432075a375c3270dd518c611086ee836b08840da459d849e167219dc4270675126e07680e7007a0344004416b827a05aa156c63109360ab2373c0f701591b960cc823e8613055c1d583088d7f0e442dd4343820e0d0c1b9448f86de123a2fac26303d6083a28cc2870c91075e28c816103ae1afc00a818880c70e7c1d0840700c617d235fc049006a146233ac26b0cea012a35dc1eb02c209bc10746b985f60bf400e805f00111ace1e086b28d63055435c82fa87230e9c1e98390873b0e7420f41e185fe0bf41618296831b06240c681e08c93062400a818e8c5f076c017814d03210fa612482450b15077e030864882bb07ac1318211041e05840ae84ff03b2077c02584fd01fa18bc0ce43e187820fa2088c11106a60f821eec31b06a20dbc211852109e614bc21a837d07ba1ac20e5c5a90396161a27fc415051d1386193836f0dd6138422343e3851e070c20a43e189fe0dfa1efc42306de0f8c35883e107be14721f1c52d0a66177427b843507c60df234ac1150d75192607e80aa82cf07b40b382128be300dc0644013818a004c064446987320a821ddc003000e053a0c6c18900ae06320dac163075e06d41dd820f080e11a21ddc3af0776058c0e0846907b7058c22043bb82c60a7c37341ef84a61afa031c1ef041e0704225821300c611041dd83da836b058c0da83bd83de19220dac3af083e0e740b183bd031a063c0da816308820e7c1868213042a07b40f5828700121b940a6804703c111062038387041e112c1ed439d82c60ebc373839d061a101c10943bd875e107c0b18441061a084c10a840703da0e7400484b10896070400a802f0022062413583db03c20ef40d5444182c60ebc373839f080e0e24109820f0012040c0e0802f00950fee2f8837c87eb0fdc22043918536103c18f836f07220fd41fd86948d7700ac19580b6828306e40de814089d3196421a44e5859e0df2230c22503be075c135804b013e085207bc0cb01ee031a20ac127023a012a1cac32d083d055616f832d05f9054e0aa815308c10c2620a809306460a6c272830907fe0fec10386bb0729139620a84e909ca12bc23a820707fa0e522fcc4450bf20dfa054c2df065a17842f780a9020a0bf419e83728de3020418146ef875e107a312c12301020312284c423086a1424312446788ce0df2376c3d507a217da375c2d900e6196a374c2cf074e1892373c3af07411b9622581c104f113fe27f84f085df0a4415442a389ee0a8c177451d886a14741be446788ce0c12371c2a105d91b460f68167042d1b2603f80e2894f129c27640a986260c3c082805f015105f60be84f28ccb0f3c2f6c3ef0bda1b3a1d4c3e10d0e109422142bf896e13cc285852f05020fbc265810d022e0f541e884270bee0ea434382bf06f912b625684a909ce14bc368417d892a120c05b81f702f90bb618a83130cca1024083867485570a0436483e8804f045416781d1004e0a0425b84bb0906131c27b80b705da0aaa370c30d073d1a9e12d83d503921a9c1f742cd869e0a4416685f18be20bba36bc4250dad1b7e16c83048dbb096c0e482808db70b7c17d46d987a612841f784250d251b5e21385f68dab0e1c205468785a61a1a369c0930642193c1ff83068da30c1c1fb84ca86170a6418545db8502176c27646cf859e0eb41f544ff8baa0bc227dc11505010e461c884ff09f6139c297830507ee1ac2270c5d509c119fe049867e8d9b04540e6802b059e0eb405b84850906132425b84f307d60a0421f838086c30d5c1b04501853614022f4c5e909411a3e0e6868e8d97102417e436186c20ada364c4c909711676124859c8bc30cb42f046c3836e1b0a33cc1f10cf11b1e0f980d104751b1614084bb09ee1aae1678380891f193c355848e8d8704f40ce46c183ca096410246bf849a16b230ac1eb0c291af61c783b08d7711d425546b9803a0a5a35bc3f90885112610d826b041e08440b484488c6707b40f780088a0310541d5850107fa0fec31986ab0609140620a8157072a140427f84af09ce18cc1ff83048d6b120c27946b389920fb2358c40f06de1102357c50907c90bd619282f50d3a1ab614885f689af)) (q (ReplayFast.packedGroup 6 0xe8a053c32d0356098c1cc80a687b3091c2d042d585aa16ca1dcc2490b410b5616a83a3076f115c2e142d5874610442ca821d05aa0e9e22a85ca874701a42d442d586a2092401582d50b42022c30a42138dc2084a1bdc46b03f101a6127806886bf090c2d04309849a156a034c06908a6172a034c0690b850b561f880730652135c35c4099849a1572034c32b00d207dc1d540698d1e0b540348115039a126424a848709ee12dc140843d07020b4c04c42d587e607e425184870d2902d621584388133097408a840f08221a6423d809901690b0e0f5821285830ebc11585f2856b0dbc25642ad8442107a13ac1eb047109ce091851e84d30b3c1d383510a11086e10d8123051d09962f48672841301cc1d5417d822a07341d6802b02fa1aaa100c62b0869062608b846482cb08840c441418b96050422a85a88283019c09ec24b0b0d04de1c885828257172435f85c281eb0e5414f40bd86620a7a033c1a50009016e07a80b080730ec420f40358b6601cc2a34005832e00d4286812b056a04ec1ec849704c6001201ac12b056a04ec0cb814103e204f40ea85030cd6069c165814307b2001412a8609024e03b403385950ae617240f281f900721272002c197028207540d38137025606a416082cb006a001400383e3038613f420a805b01da02f4043412b8282065c002860d056e0ee406781650ae608042d480050c1a065c28d8255027607c4281812b04c616542e485cd0ce6108c2f440398a52176433980390b350806127813a836708241f98200834b04ac09ec497027504ae22b819703e2140c09d812b08461732095c12b006a00140cb814103aa183409d843304ca06940d483c1027a0e2413982c103661824258826900b509ce0958035000a065c0a081d50c1a04ec0d281a9078204f41c482b70a360edc304826905aa016a134c02307460a642b985c304d2131431b83250b6509a62ee843506a216ca132c2cb06d104ae0cb81d5028200d409d812b0246105413286790842170c0d3814303520f042a385b3045b01cc1a88327086a149c29084a509b2194a0d9c005000e03b42f1828e82770014306813b05f2172a0d5c21d0be904ee2e58197028206a40ea85a9085610e40cb81410352075421581ab029607c411c81b3047e03fc12a813b026e00d4002860d000e0d7c1b382b7077e112c13d840b05d2082c2a385b30b861a142b9420b844618d20ddc4b70a160dec1404141800a183401f81410a3506960af866882cb18143354035806a1be422b86cc81bf093c2bb40398846128201ac3e50df207c40cb80050c1a00d4040833501be10142008239047e050407f803902ca06a40d38143026e1bec33d81bb04ea09a4333812106c6030c15b8023034a133c2d385a50b1e15b42d5831f059e0a6c15641bb866a056c1d8841f045211620b2c0ff00b206cc02580570186032c105867a807305040cb866b0bbe076c13a82c2806b001430680350a3619e41f28197046e077c20080cf01be06ec21684210df216a40b2822d060200e412785d2807300e412c824f0b3100e601c84b30a52132c12785be845b1b44180824f0ba61bdc2df41658df200d433c8197046e100406f80050c1a146c06781bb0b5200fc0e2850f0cd6069c0338143045a093c0b2422d839a15c20ddc4890a1e036420d828e806b065c01a81d50b5205040cb81bb0356050c01a8059045a03fc0d9804b03b607540e282550df20c2401c8272861312dc24a824f0aee1a3c2a541bb806a065c0ea86f90376143422c4301849e171a0ddc3c1006a050402c822d01fe06cc02581db032e07540e2825507ca1be40dd806706020c2413943018b4e0c042d243e585be0cb406f4309807212e426482cf05ee0fb2180c31f059e0bdc1f68513097a11b418480390a7e19fc2c7403980720a0217bc3ad0ae508b60cb80050c1a03a41dc8363056d06ee1e08197006a07540d98059038a050412a86f903e2001430680ed01c60d2c1b1823501fe0adc025838b03b6102c11682df05ee107c1d286f3037609ce2e3824f0b4d06ee18f82cf07da141c28885d909ee0e0c01c853f0b1e04a60f2864e8073045430840358282095437c81f1032e00143068035074a04a401c81a9034e0f0409b813b0762069415b8363058a06ec1608049008e016c0848415060208fc205815b01b20b7c1398303053e0e8c1e783e50b7215bc2d282cf08390f9618c810906120f942a285930b4e024c20b81cd0bb50f9616783e50a2611b420e853f0b1e024c05a441d839a0aaa180c1f1080210b406f830104f60cb420e8697042506ee304827502b608d407480f90265056e20581bb02b5069621783b70816056e1d182df053d05060cb80050c1a07c401f803b056e182413a838b077210bc07f862904f605040e081a5077d04a60cb80050c1a07c40a5866b0c7200fc15b838b0772050437e4035832e00143068129029619ac31c803f006a0adc0ad83b90dfb03fc02541298df2065c09486fb8a1a098c22c46f78722173a379c6f30b7d0a0e2d385af072216aa094c00500721be40cb8129045a0a0c37b46f9800a1834215836508720be61e583c9056d04a61ca829f083e001401c825503e2065c37c8459085a09d431c8143026e04ec1cf840b05ee0be409483098aee093c2b64129807603b409485bb0612093c2d543098612) (q (ReplayFast.packedGroup 6 0x1fc13c80c7002a0162088c223083e0e941bf830d0b6a16f4121831b05b207341b785a1022207ac21585610c4e05ac12a826f057e012c24a85e50242111c04582c30ca20322186c35f06a60c3403f807904960d3409b430d844600b4186437f85420bb611180a305d90d360338008805b07ac21580670c4e09dc0b5804b024200b4065430d849604da0b3c0a302ce0022182c2eb048a0d3417e40c5819e0c3202ac1eb018e0314182805500950df61b2861d08710d361b0855883730db41a6405980b206e4137857d007a069a01cc5cd0072170a1a9c391061104c607c813104f10bce17985b282370d4c08d804a86a700cc09080c0862f0b5c1fb846f062d083e1c88560836f0e442ad416b83d608e410781b702d500e601c85c906661afa186c11b01c50c161378215036e08e2138c35b01cd01d61b786de80cb04341bf402d84e2012c0168053080e002201cc065043e058c31183af007101961998065066a0c6418285af0b4a169c2d1855706de0b6403a835305e2136427984e4860b0c141268564860b026419a8305049a1562182c31905e716ec179855e86030934125855085e70dbc20a40658b9a0cd403285a706020a8e12185a104960ba42c2406580ca16a206fc2d90a5a14cc2ea84e70545019619a806501be0d7c17481778496159a0b4c3d1056101961af8335049e092c03285bf05d2160a032c24b049e088c19a831906de01941748581070a07341d682d904aa0afc24a84d90bca111c182808b058605440bd8177054a07dc1794065844607ac1868335063216dc2c58067067e0194004803d01da038c1a58169005a0304045844709be0b3c277837c82d3033c0f58629009608d40b4820e861b02e418642e9885607ac0338629067e00ec090866701c60d6c1b380d105d2091415b4385885607ac363823b041e08e406986c305d2091219fc079070901960f5809b01a201941de833e882b0b64088440781a2038a1f1c0ed00420d9c14a43bd817e0c360908602848b10a436a40a5814a09141de41a581a20192088c0750221063e1e581ac830701fc01681210185041e0b1846080d3058c230818e80c704b408f804a80230044031845708a2041c034841d07c610b40d240698022114422a8063020e060c2e582490b42151c03480a30c29060e2288455080e018c20a8183049209442d081eb089204b4295830d081e160a203c5d3081e16fa083c229043a041a008c0110b51075e26481d6802300441ecc24f07b10f6e1b286f0870b01fc0044131809204c219cc325063e16c2105c02d0195075e0e686ce8023004403441a58cc61034208859680d301a42e641838cc210442078590820f1534208853a8023004403181070a7e16bc206840f0b5616941998630820f041c0d281d7066e18c40518221055a0a84323831508120e1410581830191075e19b863107c5041e1108063020e069419980a305da0ab40e0c3af054106960318107083a069419c835e834b018c318841c820f08841f183af02c61054318862300730e7c1d08407041e07041ed4011802210f40838039066e075c2d7840d081e16ac2d280a303de07b410981a5024a11020ebc011087a041c01c833703ae07bc0f68213049e103c09280670b7e028c220c0c5002601e40044107887a018c083443d88a6004220ac54d081e150a122c39905d900e60318038820f088c01cc6110a7d004620a8063002210741f183330071004620a843d088216ec19980a3083e0bb41cc820b042a0b0c20486330b420574188807f0486091408380c5018e15fc13c8059002a004433b4441881e173221ec0630a8d10b6199842181461b8a1f1c3e3081a103c2de441d8a9a10342a4441580c6088c2a3433185be0cc2209c42b03d608ec28280d3056e0f2c1b380b482bb057412682430aa90fce1ad8367056d0fc60b186490c650f96123856284030d4410043e387ca1742031c06308a2125c1f143e5882617021f1c06307b3113422884cf0b590cc61b28439003a0bec1e58296861b163412885d280c7018c2e642138c1e16b4128857e83df16842ce86a083db07bc2b1824f0aad075e26985d282bb0f642ab40f580fa021400440bd86ca0d840cc8550814f0dac1f7401d85f6007417e406380c601a6208859480c701a420680630aea02f405385ce817b10341278253049216ac2b0815d0b41029e0538419081a018c053840f0b7a0cc42e2832d0b6a01a42ba822108aa16ac121824b07c616842c4834b06a607ac21580b50ac20f240028629071a18bc20582e70011018e0538069081e02bc07a8331017a15bc11083af02c6018a07ac3e502c60ebc11080f5014e10ec05783f1073a058c1de845903ae11041cf8213061a07b410a851900110fc620785bf049e16940d583b887cb03d4034840f0ade15dc1278253049209442b6854f0ad6159c10e81eb0356098c0b484150d4503d605383e508aa03d419c85a1048616a219cc16304420e741d781eb0d760f6c10940f5814e0f9411083af015e058c19c832d01ea018a1f2c0690ae5029e20880a70b29080610086a8814f103405385c887c70c9c1f886b909b213cc08a864a874f09342a943a3849a153a053c069014e0b561d78572814f01a4156857280d310342e484110b2a0b541d180690b520e9c21d8457043a0e5405383b8874f103c2dd43a3874e) (ReplayFast.packedGroup 6 0x3c0a18573044201640c881c1083201540954077809a18a2021c115064e010c032c4b509e2045a021c49f0baa0c9c0398115048616840f581fb004e019c21580f90286010c2b986290076076c2618601078201641c6840b05ae1ae415d81310b9101661d7816302c9010e19380730d3a04540e68147028a13ec25b84b90976120c26484f70c8602dc032817306960d3c05a83c101860f9c04680ea804f092c08a82430b420c9c039820901ee15ec0f284a70086127c01381f90a6a12f423684af0dba0a0405b820300a20162021c115064e12d424080770235009e0398327022a129c04581e5091e160c048849f0baa07e434e802706960d3c05a83c10186010c0e882d305020aac25983d307a21764158820309260292061c6ed01fe04840614027864e0bc41fb831708860a641ea83d1004e0bd207bc567022a090c2d0842b064e01cc0fd81eb0442189c35d804b009a046c2ea800f028604dc2c480f70a6a12f40e5828081ef045419380f706960d3c05a83c1026104de11083af02c60632098c3d30db20fbc090c1c906f20aaa07bc2f1063a0fdc2c184a1088603dc2c4411b896a13c429681178dba0a040dc869f06e203fc1d4868c801f04541938073093e17540fc80f90a6a14cc23684e709ee190c00780b680cb019416e82f081f31a740fc865307f218b41a7844306e21bb207bc3cf073903ae0008168817f00142a340b986ce0f2c21c409d869e03fa04ac42b08720f2c1e482b701a6054c075803b034604cc07c823680f7127c27c4077868a02da03ac42504b20f5c2218535097a12bc0d7828080b30034016c1350cad003e1ff81e703d218fc007845d08f20a9c152838100ea1a6a00ac3af07120252002c5cd0b8611640168005002a01642d282c1050501660028015065e08ac010402d88b2001400a833504560b040108335049a092c0168059041e0c22010c13105be17842f7810506e60acc1ab86b0800b11642d985a9064a09341118015000a008400a822b0dde027403d807706bd01ee107855a80ef0054002824b0866161c09d807700f502761af80150abe04f404e8433027601ee004814d00f501562158313062a10240808343047500861af833300aa092c1798259022e022c21980210b0d0156199855b01ee10cc09d8077017e0cfc00480b90176015207bc24b0b0502fe2198021827601dc19f80210011029609a815880cb0dc40324055829a0152010c14d006200f40108055017e046c14a81d30c75027611582e7013a107c0e08312812b057c1cf407b845600c403f803d01ee032c01081210096074c0c78294802b00542e1401989ee0dbc18f84e4802b16a42678019002a04dc1d1805902ed006600c8015026e02941af815d04960c0412682590ab60dbc0e680950ac205ac0c4818305fa007403d8008830710ac1b080bd070e0f24106416b8856102417082e3007202f40cc843907960ada01cc239007208fa0aec0590279029600a8137000a0292088c2c507990296125857b049a154c02cc05902220b8417c4019800a04dc00a81830c42092c0b5824d02ba188416f85510ac2062405282df0312055417f830506c207cc0048019003e18020c4c38902cd060e31083a682cf07c42f54117856a13b200ac0150b51043623b82ee81ff1bb436b844281870fbc22284270dd9005600a857280db0c943254015849a005201cc0ff01a900562af84590b6601b4111835f06de16ec09b83ad02d607341b7837106da0dac12c8325059e005425585d9095211c4259852f03760a041ea83d1022e11dc35682a8802b0b3c01c81cd04b2092c360820501160c44172858700ce00240c18015085604240c5828101ba12e43598438802b00f403f80ed01860d9c00a8601056d01b60368222812b09641e983ef0a6a14c42578475072501b6192806c80ef10ac03c81f301a21b1c11f8199032a059c07180e7007e0d6c15b406d815e07340f2825900da0eb40eb82cf0bda0b6415f810d022e1a9c1e882cd0952136404a85f700ee1a7204bc1f301a21b9415b406d84b2075c1d682cf0d4e07342f683d100da0624158406d84b207341d681d7059e13942f6810d022e1a9c27784f107a208f42ec85d508fa1b0417a806d012d088e0028594841b19941df420583c610243368204807301e401c41d7839a1b120d2c24d0abd06260868188826f170c2b980050b52165431183330b760eb418c825906de14042e48419039a0afc2f684a9079e04dc275416b84b219cc1e981d7095500e60f9809d0071059e07c827a82a7034c13840958406081404a815282b70f3c09bc1510741015601e83e280730b9c0d240058b9a00e4002863100a9029603d80a48263070420f40558072001402a812a814b020c00440598102197202ac21f084100b609b8588800b116405285a70072016400282430b3e00b402a8098805b0934151855c800b088c126855d0486092c2cf8585005a001419f4059814a169c1118039083e0bb402c82a0814b16a422c835f014a04c401c824d0abe015611181eb085602041b283db0c4e0bf430d80b500aa0b84162815b041a090415b413184460ec42f9411181020df2052c459044600e420f80a505aa0dfc2bc40a58072088c088841f00b20d7c052833905e50296174813c80b3088c01c80a3014a0bb40b3846900260854161813101f2)))) (q (q (ReplayFast.packedGroup 6 0xe622885cd076e0274054816100c2018c01c85bb0722016201cc21f014600e407b40a9843e11840c3803304d60184309409d843e02741358287006602a204ec21f013a027c05d85ff015310640c8409d873601860f58455021d016605880590162087c0308033030a02a404e4061812a0182087c3b90b95041e17180088203003c30440fd88be118a047c15103fa0c2c047406f828e01bc32a40fb88360bfa039c32706a201cc11683f906f6196207cc0110cbd03de135826d0ce903d609c800c805f000422a802e81e70b7c3584005882e0012034c3ad00d1003e112800e80e308bc03840eb86ee116206fc37706d103561bb8372818f0ddc1ba40c3825e170a05fc35d0b8502f609285c281730cdc2e140b7889e170a05ac455002a16a2011c0d10045003e096800e807300cc0644007800e065c033803881671bbc2e4405980b21722058c1070b9102a61f885c880c301842e440a785821722052c2d50b91027622485c881330e642e44097872e172204ac3af0b9102461c7816c811f0e842e4408d870e172203ac38f054101b613182748047008c073405184c6086a027c03d011d01160f7821300ce0cfc028400b812601cc0f2801109aa13742ec84df094a11b409482070cde07e405980b1001606c40278045053612440364013802617c2038c40307c901b60b880a480d300a40e7817a805f114c226802e80b701c4149402f812216ba013c19903aa06a2010c19b0471007e37380c6803b04d40a4401587b200042e6400b81e6016a002c09306420dbc15a864f00161b4a000c005015e133c0008075002a114c196843b0042088405482a1005e0d7c04e810f01320e9c195801105be10ac126824b003a0d2c21b80bd06c2192c1c383bf048a13bc2ec8529079e029c102401d85be1b6c05a801d058a0a5a00ac075000200bc2678005004e0d7c036829f025606d400a83af0b7601a408a836f0d5613bc00f859480d310ac21d824d0aba092c1b280f50b0a10e405c83c9037e0adc202834902a603ec1ba400180d2133c0468453087609f40088001065a09342a7809d06bd02360028069005e133c013835f00ea0cb404e810f039a0a0425d84f701320cac04686ab0532025203ac0750b6501a601784cf000a114c036857305ee01a408a85c280d300ac0e682810bae12dc24181f7016d00be267800504ae168412c843b00d200bc04b832d08a60084110809d074d00be034825904aa02bc04b824d08a602fc0178594817f156c2a9855d036a083a034c069012e0cb40d2809d85be10ac1b28331010610e436d81670716044204bc43b04fa0044229800080d3096412a80af0876004413e8453000202741268309012e01a42a7409d805e164c2b480690b2100be209802e812f114c2ae402f83d610ac1b2802f087208e40ef82410d86085a04ac36b0bc1024600880008107020c17e408f810a03b2034c36f00d102360e686830c9a13ea041c01d00fa0022036c32b064616e200fc0930bb201b40ad81b2801b007c0044005801a004421d827d004e001203bc0830415009619b801100090036127854b002200342a08025048614f42298011001a150413e824b049a14e429b806701ea0252012c3650049008e1b18359004501d6008800c80db10442ec85290d6e193a034c32b02f9019618f80de80c30864034405584be1a2a010c32d00410146033849a8087103c270402f885608ea016c01109d50036006802788a6133a012c24d0a6d008e04b842f056d003e01980ca801b10ec175827d0001002e2f3862c800316a422c85b30b860004125824d04b2095405f8115048616841938073001612042788643016e022c006855303d6084411083ab0a9d003612a842b064e04540dc825b04ba096401183270af607ac1088217047208843618567076600942fb86870d19002e000827f0496093412d825d04b2095405f811504861684215832700e6001400585510aa607ac11d8101001a0b4c007848509061324279838307020d2c21f83e10871003e19386430d22022c322854e801b090c2d0842b03d608ec13b8679064e01cc00781430412153c11081b50422077c07e80610096181400480d5054200bc0c8834708320c3a005c0bf04861684000825508561b1c002832700e60034026858700ce02e4004800b007a009c0a1860107e60adc069823b01d2102409980fb0691009e2ea869d093e10ac03d81f906960d3c0f183f907fa145421c823909a20f040c983d10769003612185a104aa096c12e8259001a008e209813e801f175434e849f085601ec0fc834b069e078c1fc83fd08721bb411c83c103260ed42fb400d8486168421585d500e610cc2bd846503d608e410485670282088435d819d07660ac417a4001849a157c05f8115064e01cc01180010a6a14b425e84a508da12bc36e82810c8602dc028800f03ea00342ca802d0405003e0398655001d000605f8073064e0454011800103a20a0425b84830d01000608a832700ca04541938073093e175407c81f50b2a129c0478091004e12cc25b84bb0bb2120c27b8203016e04d400680010cae01d4158806c804f0c9c039869d022a1b7404e81150dba0c9c03982f107ee110c22283d106e20bd2011c0bf022a090c2d0842b004e0c9c03981fb00ee010c29a852d097a11b41408643016e07140e6808b0046) (ReplayFast.packedGroup 6 0x8f424580cd00660f0c1e282f50bee0cec26a4033864e108c1a8820109d219c416d852d052203fa013c2cf08460d441e984a104d217ec29683c306e2175417a4023816a172c2a385950037002c0f2842300de015400bc32700c1004e0098077068208cc08a80de801302d42e583b90452005c02c828f0236011411b80f7021e01dc03180570011005e02c811304520a1c304803b003615cc0888033002e031c00480570101006e304803b050e095402c81130b2a079405780b50b96000421185b302de015413283ad00460f4401383c1022e032407980770776006c07b800880d70f040a1807280c300ac03c817900d603f2014c0290b5100f601e805380a60184004402f8c1200bc11a807e807b019c0098037007900be01d807f0026013c01b8061000e0022000c001005d01be0f2801108fe12042ec849f00de187a041c051007e004a01ec03d0011020601b807680ff00ec03a407d81ee001c027823e804b14a426f801101260dbc1908025060e0f3c1fa402589be1764049836f000a009407c4069859e0c941a8815704d20f4c2118055078a0f0c2fd8693038e02c40344079865200ac078864080ef038c2af407581d2157a033c0e70abd019608e855e807700ec2af403d807a157a031c07f0abd0186042855e80bf03642af405b824e157a02cc1230abd015e03c855e80a701f42af403f807e157a028c3630abd013e069855e809303742af404781c2157a022c0cf0abd010606d855e806f03442af403188760352017c0b70b9900a622885cc804b07fc047401f8d96026a003c1f1000d0066194805a802f06440c380910129004e076855e801f0d642af400388a2000c0128455000602e42e68017001e0ccc0088025063202bc2dd83ad0b96017c16782d901120dbc211835107be0f7400985a100460944032846707f6125426c85e5079e044c26582a50cb610642ca808f03ee05d200bc00f00060ccc0088025017217342dd857306de02d42e5842306a2004c12880650146047a001c5cd0006000600083b70b51000e00b843301d608a40078017015e173400c80b305ee15cc01183d507a2009c1e083c70026092412985a10abe019c0018049024a00ec06184ff029e045c364400380ce1824001828f0012046c03f801e804f0c941678351084610d428e85210a460dc41b7836d098e132422d80290219008e16783510846008c357843480470c941678351084600041e283c3002217ec1b8836f06da071c25f83eb098212342858511053a131c27b82d104a6046430b4019801e005c2e680750d7e0f4c114841f074a10341a88423000202bc1928269059e0f1c1e283c30bf60dac1b8836d062a004c05080190236185c25f848d0492094c14785a102320134304401987a6108c27784f50a521324250863d07d5005e2e5800f05d600bc2e6400f817611542e5800f066a16ca007c4330b9a000400780170b4604c405f80bd0089005e1db800f801e16ca009c1230031003e00b843301d608a41ca82df001e004c35e83110bc2028404c809704a2092408d85a100460a3c304807703c2094c083402380c6030402c401984a6157a00bc43301d616ec00780170046006200bc34b0266005c1aa855e802f08a404081230c4a032c17e85fd002e00dc023805700a6027c072805101ad00662e68423003210d2011c00f04a6008c2af40198b9a0064292402384520f1c1e0808102461894065803106c60d64011803d056e038c01380d6804700c41ac804100ce008c004404181ae038c01d80368063013c36585fd0c3a039c041800701ad007e01e80c4801f1734007801f078e00c201cc0a90bc100c612982490abe168409680810201007e211843500c2029a007c03904520d2c1aa813309b6157c04081230c4a0554007801f015a19ec018810301ca04b4163804082670d2c1aa8303020f02042af4083820e020a048c1bd012104c621981ec80bf09242e54003800600dc02f412f858a0b2417d4007800e161a011c0230b0d013e0278586804f009c2c3412d84e6161a033c0670b0d04ae317858682531a8c2c341258d4a161a090c4730b0d047e28f8586823712242c341178a2e161a08ac2cb0b0d044e2958586822319ac2c3403b8076161a087c1a10b0d04160cc8586807b00f42c340f7832e161a07ac1d90b0d01060cf804081e706a42c3403f807e161a064c1ad0b0d031e0a68586818707742c3406b80d6138a060c1950b0d02760d3858680bf032402f80ca80530b3c16881cf07da0a7423b84c10052027425f40bb8b9a00042d440b18cfa1b3a054c1c10729028e12a84ca8027004c06380d505660cf40794013808e047c0828012804310bc0f88020813f0b8c16f80ac813b0af415c82ae811b023437a409b85fa187418182e301ea08e2038c6910d6a044a005c32700161baa030c52309921ba202cc0630512070a01cc21f0072028c30380a900c6018201cc03900b2114404d80b88073016401c80710186114404dc5bb01130e442e640398072061415640718072087c065801b013a027c2ff809b011206040d585a100e2115419f814b07d101c62d0845500e1022610f86190be60cfc044409d843e181c03180a9019202a404e80b8815300e410f817f006609ac10a409d8c0e018c10f80c108a2087c30a85a10c16016419f8247036e1592030c3330191)) (q (ReplayFast.packedGroup 4 0x16ec055836f0c2a0e4435580110b29000e00485a9000a00f40078051056e10bc082806d0b2a014c0014005801216a40f880f700fa1004218842f056e00fc0288075005e011408d828f01e6106c0974003801216a40418003007a00bc0338021009e0ada001c5a90012020c00782b7085e04140038003024208e411b8409008a011c08d809d051e003407d4003801216a400185470052000412a828504ce002c00280310ae600e42dd4011804a13ba005c5a90012020c05a85cb0052108c0008255005e18241328005001e00ec2dd82b700ee0b7c118808c801302d42e58001005216cc2d480090a8e09242d0800b05120a3402d80650096030411b8041013a01ac079400b8012151c2d98001016a172c009800b043a07ac30a81290116010c2dd400b802600042d980090a8e00d405a85cb0b2a004414780f5023615cc07780170015004605a85cb0b66000400485470b2a00d411385730022005e19380708023006c130800b8846079402a800b064e0044034802b002e11dc3444013801200d42a385b3000202d42e58255050a0a1c3048263009a00ec2ca8013004615cc1a88249064e108c008802707aa110c29a852d095e175403d802d099a006400e402786a2108c1938057009a009c01980a500ba04ac043405782160dc42fc403386a2) (q (ReplayFast.packedGroup 1 0x2d42e58251002a02d42e583b9005200242d480010006042402c828b05120a3402d80650a8e012c0608237006e0124020805f013a007c18c81550832) (ReplayFast.packedGroup 0 0x202d412985ca8003)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2072467 : (runProg 5 (evenMask 217) (s2072467,get4 s2072467 0) p2072467).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h36 h50 h56 h58 h64 h90 h100 h114 h122 h123 h124 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3927 u50 50) u114 114)
  have u67 := (R (R Z3928 u50 50) u114 114)
  have u33 := (R (R Z4091 u50 50) u114 114)
  have u97 := (R (R Z4092 u50 50) u114 114)
  have u39 := (R (R Z4120 u50 50) u114 114)
  have u103 := (R (R Z4121 u50 50) u114 114)
  have good : Claims4 f s2072467 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R Z1362 u28 28),(R u121 Z2940 121),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z479,(R (R Z1631 u28 28) u64 64),Z3433,Z479⟩,⟨(R u71 Z746 71),(R Z2168 u122 122),Z3792,(R u71 Z746 71)⟩,⟨Z1000,(R Z2460 u64 64),Z4008,Z1000⟩⟩,⟨⟨Z87,(R u124 Z1429 124),Z3105,Z87⟩,⟨Z526,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z3568,Z526⟩,⟨Z795,Z2230,Z3876,Z795⟩,⟨Z1105,(R Z2645 u123 123),(R (R Z4059 u50 50) u114 114),Z1105⟩⟩,⟨⟨(R Z296 u69 69),Z1499,(R Z3232 u64 64),(R Z296 u69 69)⟩,⟨Z593,(R u101 Z1934 101),Z3644,Z593⟩,⟨Z859,(R u101 Z2311 101),Z3951,Z859⟩,⟨(R u71 Z1175 71),Z2753,Z4146,(R u71 Z1175 71)⟩⟩,⟨⟨(R u65 Z424 65),Z1572,Z3322,(R u65 Z424 65)⟩,⟨Z687,(R u121 Z2096 121),Z3718,Z687⟩,⟨Z948,Z2372,Z3975,Z948⟩,⟨(R Z1232 u120 120),(R u56 Z2869 56),(R Z1232 u120 120),(R Z1232 u120 120)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R Z1366 u28 28),(R u121 Z2944 121),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R Z491 u90 90),(R u128 Z1642 128),Z3439,(R Z491 u90 90)⟩,⟨Z758,Z2194,Z3827,Z758⟩,⟨Z1018,(R u121 Z2529 121),Z4012,Z1018⟩⟩,⟨⟨(R u36 Z160 36),(R u124 Z1439 124),(R u121 Z3136 121),(R u36 Z160 36)⟩,⟨(R Z540 u67 67),(R u36 Z1839 36),Z3575,(R Z540 u67 67)⟩,⟨Z799,(R u36 Z2238 36),Z3880,Z799⟩,⟨(R Z1126 u94 94),(R u56 Z2654 56),(R (R Z4073 u50 50) u114 114),(R Z1126 u94 94)⟩⟩,⟨⟨(R u71 Z321 71),(R u30 (R u26 Z1507 26) 30),(R Z3236 u64 64),(R u71 Z321 71)⟩,⟨Z597,(R u101 Z1939 101),Z3656,Z597⟩,⟨(R Z887 u50 50),Z2325,Z3955,(R Z887 u50 50)⟩,⟨(R u56 Z1191 56),Z2788,(R (R Z4153 u50 50) u114 114),(R u56 Z1191 56)⟩⟩,⟨⟨(R u26 Z443 26),Z1583,Z3335,(R u26 Z443 26)⟩,⟨(R Z702 u94 94),(R Z2112 u97 97),Z3724,(R Z702 u94 94)⟩,⟨Z961,Z2376,Z3982,Z961⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R u56 Z2883 56) u64 64),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1390 u123 123),(R u57 Z3012 57),(R u65 Z62 65)⟩,⟨Z499,(R u36 Z1723 36),Z3505,Z499⟩,⟨Z774,(R Z2219 u123 123),Z3831,Z774⟩,⟨Z1022,Z2615,Z4042,Z1022⟩⟩,⟨⟨Z181,Z1485,(R u121 Z3150 121),Z181⟩,⟨(R Z569 u28 28),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3613,(R Z569 u28 28)⟩,⟨Z808,(R u124 Z2255 124),Z3884,Z808⟩,⟨(R u7 Z1146 7),(R (R (R Z2696 u100 100) u114 114) u120 120),Z4132,(R u7 Z1146 7)⟩⟩,⟨⟨(R u7 Z340 7),(R u30 (R u26 Z1518 26) 30),(R u128 (R u124 Z3297 124) 128),(R u7 Z340 7)⟩,⟨Z631,(R u36 Z2029 36),Z3665,Z631⟩,⟨Z917,Z2341,Z3961,Z917⟩,⟨(R u56 Z1202 56),(R u56 Z2808 56),Z4161,(R u56 Z1202 56)⟩⟩,⟨⟨Z455,Z1591,Z3385,Z455⟩,⟨(R u7 Z710 7),(R Z2140 u58 58),Z3759,(R u7 Z710 7)⟩,⟨Z973,Z2392,Z3992,Z973⟩,⟨(R u121 Z1279 121),(R u57 Z2921 57),(R u121 Z1279 121),(R u121 Z1279 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1425,(R u128 (R u124 Z3095 124) 128),(R u65 Z68 65)⟩,⟨(R Z519 u3 3),Z1765,Z3514,(R Z519 u3 3)⟩,⟨Z779,Z2223,Z3866,Z779⟩,⟨Z1058,Z2630,Z4048,Z1058⟩⟩,⟨⟨(R (R Z191 u67 67) u100 100),(R Z1495 u94 94),(R (R Z3209 u94 94) u122 122),(R (R Z191 u67 67) u100 100)⟩,⟨Z579,(R u37 Z1908 37),Z3617,Z579⟩,⟨(R u65 Z843 65),(R Z2271 u100 100),Z3941,(R u65 Z843 65)⟩,⟨(R u71 Z1169 71),(R u101 Z2736 101),Z4140,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z368 71),Z1560,(R u128 (R Z3314 u120 120) 128),(R u71 Z368 71)⟩,⟨Z679,(R u57 Z2067 57),Z3710,Z679⟩,⟨(R Z940 u3 3),Z2362,Z3971,(R Z940 u3 3)⟩,⟨Z1219,(R (R Z2853 u103 103) u120 120),Z1219,Z1219⟩⟩,⟨⟨Z467,Z1603,Z3424,Z467⟩,⟨(R u71 Z739 71),Z2147,Z3763,(R u71 Z739 71)⟩,⟨(R Z994 u28 28),Z2437,Z3998,(R Z994 u28 28)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R u57 Z2925 57),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1363 u28 28),(R u121 Z2941 121),(R u65 Z21 65)⟩,⟨Z481,Z1638,Z3434,Z481⟩,⟨(R u71 Z748 71),(R Z2169 u122 122),Z3803,(R u71 Z748 71)⟩,⟨Z1006,(R Z2461 u64 64),Z4009,Z1006⟩⟩,⟨⟨Z141,(R u124 Z1430 124),(R u57 Z3106 57),Z141⟩,⟨Z529,(R u36 Z1819 36),Z3569,Z529⟩,⟨Z796,(R u36 Z2232 36),Z3877,Z796⟩,⟨Z1112,(R Z2646 u123 123),Z4070,Z1112⟩⟩,⟨⟨(R u7 Z305 7),(R u30 (R u26 Z1501 26) 30),(R Z3233 u64 64),(R u7 Z305 7)⟩,⟨Z594,(R u101 Z1936 101),Z3651,Z594⟩,⟨Z864,(R u101 Z2313 101),Z3952,Z864⟩,⟨Z1177,(R u56 Z2755 56),(R (R Z4147 u50 50) u114 114),Z1177⟩⟩,⟨⟨(R u65 Z428 65),Z1580,Z3327,(R u65 Z428 65)⟩,⟨(R Z699 u94 94),(R u121 Z2100 121),Z3719,(R Z699 u94 94)⟩,⟨Z952,Z2373,Z3978,Z952⟩,⟨Z1235,(R u56 Z2875 56),Z1235,Z1235⟩⟩⟩,⟨⟨⟨Z35,Z1373,(R (R (R u121 Z2945 121) u122 122) u123 123),Z35⟩,⟨Z493,(R u128 Z1651 128),Z3446,Z493⟩,⟨Z765,Z2195,Z3828,Z765⟩,⟨Z1019,(R u121 Z2532 121),Z4015,Z1019⟩⟩,⟨⟨(R u36 Z161 36),(R u124 Z1440 124),(R u121 Z3138 121),(R u36 Z161 36)⟩,⟨(R Z541 u67 67),(R u36 Z1840 36),Z3577,(R Z541 u67 67)⟩,⟨Z800,(R u36 Z2241 36),Z3881,Z800⟩,⟨(R Z1127 u94 94),(R u36 Z2657 36),Z4074,(R Z1127 u94 94)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u30 (R u26 Z1511 26) 30),(R u128 Z3246 128),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z598,(R u101 Z1940 101),Z3658,Z598⟩,⟨Z891,Z2329,Z3958,Z891⟩,⟨(R u56 Z1197 56),Z2799,(R (R Z4156 u50 50) u114 114),(R u56 Z1197 56)⟩⟩,⟨⟨Z444,Z1584,Z3337,Z444⟩,⟨(R Z703 u94 94),Z2117,Z3733,(R Z703 u94 94)⟩,⟨(R Z966 u67 67),Z2382,Z3983,(R Z966 u67 67)⟩,⟨(R u121 Z1274 121),(R (R u56 Z2884 56) u64 64),(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1391 u123 123),(R u57 Z3013 57),(R u65 Z63 65)⟩,⟨Z503,(R u36 Z1727 36),Z3506,Z503⟩,⟨Z776,(R Z2220 u123 123),Z3832,Z776⟩,⟨Z1023,Z2616,Z4043,Z1023⟩⟩,⟨⟨Z184,Z1487,Z3158,Z184⟩,⟨(R Z570 u28 28),(R u101 Z1891 101),Z3614,(R Z570 u28 28)⟩,⟨Z809,(R u124 Z2259 124),Z3885,Z809⟩,⟨(R u71 Z1163 71),Z2700,(R (R Z4134 u50 50) u114 114),(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z361 71),(R u30 (R u26 Z1519 26) 30),(R u128 (R u124 Z3302 124) 128),(R u71 Z361 71)⟩,⟨Z635,(R u56 Z2031 56),Z3670,Z635⟩,⟨Z919,Z2342,Z3963,Z919⟩,⟨Z1209,(R u56 Z2811 56),Z4167,Z1209⟩⟩,⟨⟨(R u26 Z456 26),Z1592,Z3386,(R u26 Z456 26)⟩,⟨(R u7 Z713 7),(R Z2141 u58 58),Z3760,(R u7 Z713 7)⟩,⟨Z986,(R Z2432 u103 103),(R (R Z3993 u50 50) u114 114),Z986⟩,⟨(R u121 Z1280 121),(R u57 Z2922 57),(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1426,(R u128 (R u124 Z3097 124) 128),(R u65 Z69 65)⟩,⟨Z522,(R u36 Z1773 36),Z3515,Z522⟩,⟨Z785,Z2224,Z3868,Z785⟩,⟨Z1067,(R Z2641 u123 123),Z4049,Z1067⟩⟩,⟨⟨Z287,(R Z1496 u94 94),Z3211,Z287⟩,⟨Z581,(R u37 Z1910 37),Z3618,Z581⟩,⟨(R u65 Z847 65),Z2299,Z3943,(R u65 Z847 65)⟩,⟨(R u71 Z1171 71),(R u101 Z2740 101),(R (R Z4141 u50 50) u114 114),(R u71 Z1171 71)⟩⟩,⟨⟨Z386,Z1562,Z3317,Z386⟩,⟨Z680,(R u57 Z2070 57),Z3713,Z680⟩,⟨Z944,Z2365,Z3972,Z944⟩,⟨Z1220,(R (R Z2856 u103 103) u120 120),Z1220,Z1220⟩⟩,⟨⟨Z470,Z1604,Z3425,Z470⟩,⟨(R u71 Z740 71),(R Z2164 u122 122),Z3787,(R u71 Z740 71)⟩,⟨(R Z995 u28 28),Z2444,Z4000,(R Z995 u28 28)⟩,⟨Z1341,(R u57 Z2926 57),Z1341,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1364 u28 28),(R u121 Z2942 121),(R u65 Z22 65)⟩,⟨Z484,(R u128 Z1639 128),Z3436,Z484⟩,⟨(R u71 Z749 71),Z2191,Z3823,(R u71 Z749 71)⟩,⟨Z1012,(R u128 Z2471 128),Z4010,Z1012⟩⟩,⟨⟨Z158,Z1437,(R u57 Z3116 57),Z158⟩,⟨Z535,(R u36 Z1822 36),Z3570,Z535⟩,⟨Z797,(R u36 Z2234 36),Z3878,Z797⟩,⟨Z1121,Z2647,Z4071,Z1121⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u30 (R u26 Z1505 26) 30),(R Z3234 u64 64),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z595,(R u101 Z1937 101),Z3653,Z595⟩,⟨(R u26 Z866 26),(R u101 Z2317 101),Z3953,(R u26 Z866 26)⟩,⟨Z1182,(R u56 Z2767 56),Z4148,Z1182⟩⟩,⟨⟨Z436,Z1581,Z3328,Z436⟩,⟨Z700,(R u121 Z2102 121),Z3721,Z700⟩,⟨Z956,Z2374,Z3979,Z956⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R u56 Z2880 56) u64 64),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1384,(R u57 Z3010 57),(R u1 Z38 1)⟩,⟨Z494,(R u128 Z1652 128),Z3470,Z494⟩,⟨Z768,Z2205,Z3829,Z768⟩,⟨Z1020,(R (R Z2537 u97 97) u114 114),Z4016,Z1020⟩⟩,⟨⟨Z178,(R Z1441 u90 90),(R u121 Z3144 121),Z178⟩,⟨(R Z545 u67 67),(R u36 Z1843 36),Z3578,(R Z545 u67 67)⟩,⟨Z801,(R u124 Z2252 124),Z3882,Z801⟩,⟨(R Z1128 u94 94),(R u56 (R u36 Z2666 36) 56),Z4077,(R Z1128 u94 94)⟩⟩,⟨⟨Z334,(R u30 (R u26 Z1512 26) 30),(R u128 (R u124 Z3291 124) 128),Z334⟩,⟨(R Z620 u5 5),(R u56 Z2025 56),Z3660,(R Z620 u5 5)⟩,⟨Z902,Z2330,Z3959,Z902⟩,⟨(R u56 Z1200 56),(R (R Z2802 u114 114) u120 120),(R (R Z4157 u50 50) u114 114),(R u56 Z1200 56)⟩⟩,⟨⟨(R u26 Z450 26),Z1585,Z3339,(R u26 Z450 26)⟩,⟨(R Z704 u94 94),Z2135,Z3756,(R Z704 u94 94)⟩,⟨(R Z969 u67 67),Z2385,Z3984,(R Z969 u67 67)⟩,⟨(R u121 Z1276 121),(R (R u56 Z2885 56) u64 64),(R u121 Z1276 121),(R u121 Z1276 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1392 u123 123),(R u57 Z3014 57),(R u65 Z64 65)⟩,⟨Z509,(R (R (R Z1759 u97 97) u100 100) u114 114),Z3510,Z509⟩,⟨Z777,(R Z2221 u123 123),Z3854,Z777⟩,⟨Z1051,Z2618,(R (R Z4044 u50 50) u114 114),Z1051⟩⟩,⟨⟨(R (R Z189 u67 67) u100 100),Z1489,(R (R Z3179 u58 58) u64 64),(R (R Z189 u67 67) u100 100)⟩,⟨(R Z571 u28 28),(R u101 Z1892 101),Z3615,(R Z571 u28 28)⟩,⟨(R u1 Z814 1),(R u124 Z2265 124),Z3886,(R u1 Z814 1)⟩,⟨(R u71 Z1165 71),Z2722,Z4135,(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z365 71),Z1553,(R u128 (R u124 Z3303 124) 128),(R u71 Z365 71)⟩,⟨(R Z647 u69 69),(R (R (R Z2058 u100 100) u103 103) u120 120),Z3707,(R Z647 u69 69)⟩,⟨Z922,Z2345,Z3964,Z922⟩,⟨Z1210,(R u56 Z2815 56),Z1210,Z1210⟩⟩,⟨⟨(R u26 Z459 26),Z1594,Z3388,(R u26 Z459 26)⟩,⟨(R u7 Z722 7),(R Z2143 u58 58),Z3761,(R u7 Z722 7)⟩,⟨(R Z991 u28 28),(R Z2433 u103 103),Z3994,(R Z991 u28 28)⟩,⟨(R u30 (R u26 Z1293 26) 30),(R u57 Z2923 57),(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u124 Z1427 124),(R u124 Z3098 124),(R u65 Z70 65)⟩,⟨Z523,(R (R (R Z1791 u3 3) u33 33) u39 39),Z3563,Z523⟩,⟨Z787,Z2227,Z3874,Z787⟩,⟨(R Z1072 u69 69),(R Z2642 u123 123),Z4050,(R Z1072 u69 69)⟩⟩,⟨⟨Z290,(R Z1497 u94 94),Z3230,Z290⟩,⟨Z586,(R u37 Z1911 37),Z3619,Z586⟩,⟨(R u65 Z849 65),(R u101 Z2304 101),Z3944,(R u65 Z849 65)⟩,⟨(R u71 Z1172 71),(R u101 Z2742 101),Z4142,(R u71 Z1172 71)⟩⟩,⟨⟨Z387,Z1563,Z3319,Z387⟩,⟨Z682,(R u57 Z2074 57),Z3715,Z682⟩,⟨Z945,Z2368,Z3973,Z945⟩,⟨Z1222,(R u56 Z2862 56),Z1222,Z1222⟩⟩,⟨⟨Z473,Z1606,Z3427,Z473⟩,⟨(R u71 Z742 71),(R Z2166 u122 122),Z3789,(R u71 Z742 71)⟩,⟨(R Z996 u28 28),(R Z2456 u64 64),Z4001,(R Z996 u28 28)⟩,⟨Z1358,(R u57 Z2927 57),Z1358,Z1358⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z1365 u28 28),(R u121 Z2943 121),(R u65 Z31 65)⟩,⟨(R Z490 u90 90),(R u128 Z1641 128),Z3437,(R Z490 u90 90)⟩,⟨(R u71 Z751 71),Z2193,Z3826,(R u71 Z751 71)⟩,⟨Z1017,(R u121 Z2525 121),(R (R Z4011 u50 50) u114 114),Z1017⟩⟩,⟨⟨(R u36 Z159 36),(R u124 Z1438 124),(R u57 Z3117 57),(R u36 Z159 36)⟩,⟨Z538,(R u36 Z1831 36),Z3572,Z538⟩,⟨Z798,Z2236,Z3879,Z798⟩,⟨(R Z1123 u94 94),(R u56 (R u36 Z2653 36) 56),Z4072,(R Z1123 u94 94)⟩⟩,⟨⟨(R u71 Z320 71),(R u30 (R u26 Z1506 26) 30),(R Z3235 u64 64),(R u71 Z320 71)⟩,⟨Z596,(R u101 Z1938 101),Z3654,Z596⟩,⟨(R u26 Z878 26),(R u101 Z2320 101),(R (R Z3954 u50 50) u114 114),(R u26 Z878 26)⟩,⟨(R u56 Z1189 56),(R u56 Z2768 56),Z4151,(R u56 Z1189 56)⟩⟩,⟨⟨Z440,Z1582,Z3333,Z440⟩,⟨(R Z701 u94 94),(R u121 Z2106 121),Z3722,(R Z701 u94 94)⟩,⟨Z958,Z2375,Z3980,Z958⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R u56 Z2881 56) u64 64),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1389 u123 123),(R u57 Z3011 57),(R u1 Z39 1)⟩,⟨Z496,(R Z1653 u94 94),Z3488,Z496⟩,⟨Z770,(R Z2217 u123 123),Z3830,Z770⟩,⟨Z1021,Z2594,Z4035,Z1021⟩⟩,⟨⟨Z179,Z1447,(R u121 Z3149 121),Z179⟩,⟨Z546,(R u36 Z1844 36),Z3579,Z546⟩,⟨Z803,Z2253,Z3883,Z803⟩,⟨(R u7 Z1135 7),(R u124 Z2682 124),Z4078,(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 Z339 7),(R u30 (R u26 Z1513 26) 30),(R u128 (R u124 Z3296 124) 128),(R u7 Z339 7)⟩,⟨Z628,(R u56 (R u36 Z2028 36) 56),Z3663,Z628⟩,⟨(R (R Z914 u90 90) u114 114),Z2340,Z3960,(R (R Z914 u90 90) u114 114)⟩,⟨(R u56 Z1201 56),Z2806,Z4160,(R u56 Z1201 56)⟩⟩,⟨⟨(R u26 Z454 26),Z1590,Z3384,(R u26 Z454 26)⟩,⟨Z705,(R Z2138 u58 58),Z3758,Z705⟩,⟨Z970,Z2388,Z3991,Z970⟩,⟨(R u121 Z1277 121),(R u57 Z2919 57),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1393 u123 123),(R u57 Z3015 57),(R u65 Z65 65)⟩,⟨(R Z515 u3 3),(R (R (R Z1761 u97 97) u100 100) u114 114),Z3512,(R Z515 u3 3)⟩,⟨Z778,(R Z2222 u123 123),Z3861,Z778⟩,⟨Z1054,Z2626,Z4045,Z1054⟩⟩,⟨⟨(R (R Z190 u67 67) u100 100),(R Z1494 u94 94),(R u128 Z3198 128),(R (R Z190 u67 67) u100 100)⟩,⟨(R Z572 u28 28),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3616,(R Z572 u28 28)⟩,⟨(R u65 Z840 65),(R u124 Z2268 124),Z3939,(R u65 Z840 65)⟩,⟨(R u71 Z1167 71),(R u101 Z2729 101),Z4138,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z366 71),Z1557,(R u128 (R u124 Z3309 124) 128),(R u71 Z366 71)⟩,⟨(R Z651 u69 69),Z2064,Z3708,(R Z651 u69 69)⟩,⟨Z926,Z2361,Z3965,Z926⟩,⟨Z1213,Z2821,Z1213,Z1213⟩⟩,⟨⟨(R u26 Z460 26),Z1595,Z3390,(R u26 Z460 26)⟩,⟨(R u71 Z736 71),Z2144,Z3762,(R u71 Z736 71)⟩,⟨(R Z992 u28 28),Z2435,Z3997,(R Z992 u28 28)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R u57 Z2924 57),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1428,(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u65 Z71 65)⟩,⟨Z525,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z3564,Z525⟩,⟨Z790,(R u36 Z2228 36),Z3875,Z790⟩,⟨Z1076,(R Z2644 u123 123),Z4058,Z1076⟩⟩,⟨⟨Z293,(R Z1498 u94 94),Z3231,Z293⟩,⟨Z591,(R u37 Z1913 37),Z3620,Z591⟩,⟨(R u65 Z856 65),(R u101 Z2307 101),Z3945,(R u65 Z856 65)⟩,⟨(R u71 Z1174 71),Z2748,Z4145,(R u71 Z1174 71)⟩⟩,⟨⟨(R u65 Z415 65),Z1571,Z3321,(R u65 Z415 65)⟩,⟨Z685,(R u121 Z2093 121),Z3716,Z685⟩,⟨Z947,Z2371,(R (R Z3974 u50 50) u114 114),Z947⟩,⟨Z1225,(R u56 Z2863 56),Z1225,Z1225⟩⟩,⟨⟨Z477,(R u30 Z1608 30),Z3432,Z477⟩,⟨(R u71 Z745 71),(R Z2167 u122 122),Z3791,(R u71 Z745 71)⟩,⟨Z999,(R Z2458 u64 64),Z4002,Z999⟩,⟨Z1359,(R u57 Z2928 57),Z1359,Z1359⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2072467 ok2072467)
