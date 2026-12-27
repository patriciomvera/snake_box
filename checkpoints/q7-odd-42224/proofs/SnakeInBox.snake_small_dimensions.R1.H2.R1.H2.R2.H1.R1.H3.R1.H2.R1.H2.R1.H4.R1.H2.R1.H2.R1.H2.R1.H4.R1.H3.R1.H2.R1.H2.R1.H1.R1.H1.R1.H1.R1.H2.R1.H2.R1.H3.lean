import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2478241 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 16912449543) (lf 548883) (lf 548883)) (lf 99517413531813) (lf 7315529805) (lf 2056403)) (node (node (lf 9961593105864873607174) (lf 12080242740) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 59926672416811) (lf 123709622493385) (lf 3285391)) (node (node (lf 117108525670533) (lf 136354475212896) (lf 117108525670533) (lf 117108525670533)) (lf 12416622757) (lf 1585320401457348640) (lf 3359035)) (node (lf 14832345237) (lf 680003) (lf 8121032745) (lf 3408241))) (node (node (node (lf 1409392645) (lf 136349643374616) (lf 1409392645) (lf 1409392645)) (lf 30239724216359) (lf 1712335) (lf 141303956185305)) (node (node (lf 5436088337) (lf 136351656640566) (lf 5436088337) (lf 5436088337)) (lf 12819226795) (lf 104576584825608357357961242) (lf 3260687)) (node (lf 100615582834835) (lf 9076653869361651925158) (lf 7181475939) (lf 3457353)) (node (lf 2214846493) (lf 97926681079912863791333380) (lf 16040943787) (lf 3473785))) (node (node (node (lf 581639) (lf 138548935098396) (lf 581639) (lf 581639)) (lf 10920940892388331929608) (lf 696403) (lf 1007675)) (node (node (lf 10134659219) (lf 14227767363) (lf 10134659219) (lf 10134659219)) (lf 3288670225) (lf 51132995575837) (lf 3277083)) (node (lf 119307817394327) (lf 1531963) (lf 128108474179749) (lf 3490133)) (node (lf 725166411895472272) (lf 113263053914246) (lf 68726792429613) (lf 3473791))) (node (node (node (lf 92919001325701) (lf 100067101294636) (lf 92919001325701) (lf 92919001325701)) (lf 32438613270563) (lf 117112149942421) (lf 17249050845)) (node (node (lf 46732801187861) (lf 138551887888456) (lf 46732801187861) (lf 46732801187861)) (lf 12148170915) (lf 121510330736797) (lf 3326251)) (node (lf 87421711769747) (lf 102266662387868) (lf 8121032805) (lf 3539297)) (node (lf 55528357437477) (lf 8560262138234951729288) (lf 202317388120144) (lf 12483354682)))) (node (node (node (node (lf 1335429) (lf 94568200896536) (lf 1335429) (lf 1335429)) (lf 125906229469349) (lf 7315628109) (lf 1728691)) (node (node (lf 1695889) (lf 125356405981236) (lf 1695889) (lf 1695889)) (lf 11068532859376786243596) (lf 119311307448473) (lf 3416479)) (node (node (lf 7822122132367603810436) (lf 138555109113976) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1499191) (lf 141302345490641) (lf 3375425)) (node (lf 2214846487) (lf 1728707) (lf 136904835899561) (lf 3506545))) (node (node (node (lf 10000343173) (lf 98966515908636) (lf 10000343173) (lf 10000343173)) (lf 3691372583) (lf 1712209) (lf 1153058410315186392)) (node (node (lf 10805715081) (lf 109963645616186) (lf 10805715081) (lf 10805715081)) (lf 3288719405) (lf 68725987057755) (lf 3211543)) (node (lf 819742003734659206) (lf 101717107974313) (lf 15772459235) (lf 3195211)) (node (lf 2214830097) (lf 125908377215173) (lf 8389501035) (lf 3219847))) (node (node (node (lf 1630343) (lf 102265856147496) (lf 1630343) (lf 1630343)) (lf 101716168335497) (lf 679955) (lf 16846250171)) (node (node (lf 29138736029715) (lf 15301640259) (lf 29138736029715) (lf 29138736029715)) (lf 97318457409680) (lf 105181121531399715726917660) (lf 3178789)) (node (lf 119307280490633) (lf 16845889723) (lf 1044961022799544484) (lf 3424599)) (node (lf 2885984291) (lf 44535120437257) (lf 139104127639725) (lf 10201653272))) (node (node (node (lf 110511187435657) (lf 109962706092076) (lf 110511187435657) (lf 110511187435657)) (lf 10994736881380318601250) (lf 990910679573217476) (lf 3129466)) (node (node (lf 99516071190675) (lf 15034081376) (lf 99516071190675) (lf 99516071190675)) (lf 12282388627) (lf 6510338139) (lf 3375413)) (node (lf 981871590655615122) (lf 138550546104476) (lf 860233) (lf 3457381)) (node (lf 29140078338053) (lf 12175328519692063703106) (lf 1007715) (lf 13422878792)))) (node (node (node (node (lf 1335443) (lf 10201096216) (lf 1335443) (lf 1335443)) (lf 125905692565637) (lf 14832738501) (lf 25233924200)) (node (node (lf 1695903) (lf 12214362166) (lf 1695903) (lf 1695903)) (lf 8707655931444491223180) (lf 136904298930329) (lf 3547567)) (node (lf 1677910035) (lf 1396146124410372118) (lf 9445746397716005191888) (lf 3506497)) (node (lf 10805829787) (lf 55530505183301) (lf 128108407095464) (lf 3424627))) (node (node (node (lf 11074183301) (lf 13087506460) (lf 11074183301) (lf 11074183301)) (lf 100617059377319) (lf 53331750363153) (lf 1153058409375531192)) (node (node (lf 14027071633) (lf 123157785346106) (lf 14027071633) (lf 14027071633)) (lf 401455) (lf 68725718605853) (lf 3375385)) (node (lf 1261025489527685140) (lf 136901614297257) (lf 1876069) (lf 3391821)) (node (lf 6509830169) (lf 117111747289221) (lf 68726792478765) (lf 3441021))) (node (node (node (lf 40134925950981) (lf 11274936360) (lf 40134925950981) (lf 40134925950981)) (lf 128104447385737) (lf 1744981) (lf 1711436586065690716)) (node (node (lf 15944596496389) (lf 16912449603) (lf 15944596496389) (lf 15944596496389)) (lf 3557187619) (lf 139103053766869) (lf 3227943)) (node (lf 7969822190145161576596) (lf 16980074677) (lf 6644359207) (lf 3359067)) (node (lf 11476983971) (lf 12101532530700077023240) (lf 139104127393965) (lf 11275395112))) (node (node (node (lf 7379454313395251101828) (lf 125355869110316) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 129205167038635) (lf 990910679573102740) (lf 17249042680)) (node (node (lf 117110136283283) (lf 16644694136) (lf 117110136283283) (lf 117110136283283)) (lf 1482805) (lf 6510338079) (lf 3506485)) (node (lf 18143888236565) (lf 21475229728) (lf 7047028777) (lf 3408231)) (node (lf 88253503491431971867082756) (lf 1925325) (lf 811059) (lf 14227767303)))) (node (node (node (node (lf 1089541) (lf 13892780056) (lf 1089541) (lf 1089541)) (lf 8412526040113556504708) (lf 1695823) (lf 25233924200)) (node (node (lf 2214731785) (lf 13893025846) (lf 2214731785) (lf 2214731785)) (lf 11879702699) (lf 1117015867454455960) (lf 3178765)) (node (lf 3691175955) (lf 105015642742935) (lf 9445746397715736690848) (lf 3227973)) (node (lf 10671579287) (lf 55531042086981) (lf 7181459499) (lf 3375481))) (node (node (node (lf 1105927) (lf 116558702215196) (lf 1105927) (lf 1105927)) (lf 26940786663461) (lf 123709085524113) (lf 8389615707)) (node (node (lf 1812111379) (lf 13422362691) (lf 1812111379) (lf 1812111379)) (lf 3288702993) (lf 68725987057741) (lf 3490073)) (node (lf 88520954929301) (lf 136901614280857) (lf 13134568226422339960868) (lf 3375445)) (node (lf 123705863954585) (lf 8412634141899923931268) (lf 8389501005) (lf 3359103))) (node (node (node (lf 40134926082057) (lf 125355600674856) (lf 40134926082057) (lf 40134926082057)) (lf 8560118005452542083208) (lf 1531274456545771540) (lf 208915598770268)) (node (node (lf 46730922074117) (lf 116561655005256) (lf 46730922074117) (lf 46730922074117)) (lf 3691405331) (lf 123709890928797) (lf 3457321)) (node (lf 1269787) (lf 12148121757) (lf 196819561267238) (lf 3408225)) (node (lf 29139809902627) (lf 128106595131529) (lf 16040706222) (lf 12080701492))) (node (node (node (lf 86321394720901) (lf 102266661453876) (lf 86321394720901) (lf 86321394720901)) (lf 1053937981860438178) (lf 188022797254678) (lf 3187075)) (node (node (lf 99516071190661) (lf 125358553464916) (lf 99516071190661) (lf 99516071190661)) (lf 1387137825643986964) (lf 53332690051105) (lf 3424567)) (node (lf 51129505521685) (lf 21475229728) (lf 66527500738633) (lf 3539303)) (node (lf 125905424130211) (lf 1925315) (lf 2023651) (lf 15301640199))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16912539772) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 95119098552453) (lf 5436448781) (lf 2056371)) (node (node (lf 1187975) (lf 13893009460) (lf 1187975) (lf 1187975)) (lf 59926672416805) (lf 136904298930389) (lf 3293443)) (node (node (lf 117110136348821) (lf 138553498501216) (lf 117110136348821) (lf 117110136348821)) (lf 12416622741) (lf 12986944728738600452128) (lf 3391803)) (node (lf 8117288054694580748428) (lf 811075) (lf 7047028777) (lf 3441009))) (node (node (node (lf 2483200005) (lf 138548666662936) (lf 2483200005) (lf 2483200005)) (lf 3154452519) (lf 1695943) (lf 141303956185273)) (node (node (lf 5436219409) (lf 138550679928886) (lf 5436219409) (lf 5436219409)) (lf 12819226791) (lf 9224371956933029675162) (lf 3293455)) (node (lf 100615985504407) (lf 9076653869361651925142) (lf 6778806307) (lf 3490121)) (node (lf 2214846489) (lf 97926681115943859833552900) (lf 9224444023324234498218) (lf 3506553))) (node (node (node (lf 1122439) (lf 94569274638376) (lf 1122439) (lf 1122439)) (lf 10920940892388331913224) (lf 6107603027) (lf 16980599019)) (node (node (lf 10403111059) (lf 14228676692) (lf 10403111059) (lf 10403111059)) (lf 401425) (lf 68725718556701) (lf 3326235)) (node (lf 119307280507017) (lf 1414197357163462698) (lf 130307497435301) (lf 3539285)) (node (lf 1008894837821505680) (lf 1646665) (lf 68726792233005) (lf 3506559))) (node (node (node (lf 110511187370117) (lf 102266124582956) (lf 110511187370117) (lf 110511187370117)) (lf 58827831861283) (lf 121510599237829) (lf 16980484317)) (node (node (lf 46732801122309) (lf 14227767375) (lf 46732801122309) (lf 46732801122309)) (lf 12148170899) (lf 139103053717661) (lf 3375405)) (node (lf 102815008792731) (lf 138550948823212) (lf 7047258185) (lf 3375461)) (node (lf 29139809902597) (lf 8560262142083443769480) (lf 202317388120112) (lf 1105987)))) (node (node (node (node (lf 1597573) (lf 98966247473176) (lf 1597573) (lf 1597573)) (lf 125905424130181) (lf 100344827939109294114897932) (lf 1126035161941164210)) (node (node (lf 1302663) (lf 136351522422836) (lf 1302663) (lf 1302663)) (lf 11879686315) (lf 136903762026649) (lf 3449251)) (node (lf 7822230220957683957892) (lf 30239992635415) (lf 141302345474257) (lf 3408193)) (node (lf 6375612447) (lf 1859779) (lf 128108474212521) (lf 3539313))) (node (node (node (lf 11074084997) (lf 100066027552796) (lf 11074084997) (lf 11074084997)) (lf 88858040197222780681601030) (lf 5436448841) (lf 1153058410315186360)) (node (node (lf 11879456905) (lf 12482895930) (lf 11879456905) (lf 11879456905)) (lf 3288719405) (lf 53332555816989) (lf 3227927)) (node (lf 1253401) (lf 101717107974297) (lf 15369789603) (lf 3244363)) (node (lf 53328528777233) (lf 117111478853765) (lf 7315742765) (lf 3375485))) (node (node (node (lf 1122313) (lf 11274838056) (lf 1122313) (lf 1122313)) (lf 128104447402121) (lf 14698586323) (lf 16846119099)) (node (node (lf 46730922074131) (lf 15302418532) (lf 46730922074131) (lf 46730922074131)) (lf 1466419) (lf 105181121517887267174711324) (lf 3227941)) (node (lf 119309428072601) (lf 9224227823600260169882) (lf 1062975421309026468) (lf 3473751)) (node (lf 2886000675) (lf 57729796874249) (lf 139104127590605) (lf 10469212167))) (node (node (node (lf 110512261243017) (lf 13892943916) (lf 110512261243017) (lf 110512261243017)) (lf 96218878664867) (lf 990910679573217428) (lf 25636585566)) (node (node (lf 117108257235091) (lf 15301640271) (lf 117108257235091) (lf 117108257235091)) (lf 12550824099) (lf 6510338139) (lf 3391797)) (node (lf 981886983952629915) (lf 105015911309487) (lf 860201) (lf 3506533)) (node (lf 55528894341157) (lf 1695949) (lf 1007699) (lf 1695751)))) (node (node (node (node (lf 1597587) (lf 13087473688) (lf 1597587) (lf 1597587)) (lf 125906229436549) (lf 15906480325) (lf 25233924200)) (node (node (lf 1695919) (lf 13087719478) (lf 1695919) (lf 1695919)) (lf 3288719403) (lf 136903761928345) (lf 3383707)) (node (lf 30238650343447) (lf 170427993604118) (lf 8302034753247350751392) (lf 3522881)) (node (lf 10805829783) (lf 55531042054213) (lf 136355079848104) (lf 3473779))) (node (node (node (lf 13221666949) (lf 109961632350236) (lf 13221666949) (lf 13221666949)) (lf 783718705347707014) (lf 5436416017) (lf 2056315)) (node (node (lf 14027202705) (lf 125356808634426) (lf 14027202705) (lf 14027202705)) (lf 3288703017) (lf 53332555767885) (lf 3408153)) (node (lf 1261021641035644936) (lf 136901614297241) (lf 13134568226422340206660) (lf 3178833)) (node (lf 6509830161) (lf 125908377182341) (lf 8389501029) (lf 3473789))) (node (node (node (lf 22541666230281) (lf 13892911144) (lf 22541666230281) (lf 22541666230281)) (lf 6789194545579406164104) (lf 51132995624981) (lf 208915598884972)) (node (node (lf 29139004497941) (lf 16913031292) (lf 29139004497941) (lf 29139004497941)) (lf 3557187603) (lf 121510733455517) (lf 3375401)) (node (lf 7969822186296669536392) (lf 12550774941) (lf 196819561496646) (lf 3277149)) (node (lf 15235080355) (lf 12101532530700077006856) (lf 1067481769849749676) (lf 11543085063))) (node (node (node (lf 24740957921293) (lf 136350985551916) (lf 24740957921293) (lf 24740957921293)) (lf 102816082649251) (lf 5570617367) (lf 17249042656)) (node (node (lf 86321931657349) (lf 16912449615) (lf 86321931657349) (lf 86321931657349)) (lf 1387137825643986964) (lf 778331) (lf 3522869)) (node (lf 51129505521691) (lf 2621488) (lf 8121032805) (lf 3424615)) (node (lf 88255274378863047984037892) (lf 1794255) (lf 679987) (lf 14228185172)))) (node (node (node (node (lf 1409359877) (lf 116558433779736) (lf 1409359877) (lf 1409359877)) (lf 8412526040113757855876) (lf 663631) (lf 141303956300009)) (node (node (lf 3288473609) (lf 116560447045686) (lf 3288473609) (lf 3288473609)) (lf 11879702695) (lf 6376104027) (lf 3162383)) (node (lf 3691241495) (lf 135802505322663) (lf 9445746396616225063072) (lf 3375433)) (node (lf 12819095707) (lf 55530505150469) (lf 13355992207901063921706) (lf 3408249))) (node (node (node (lf 73735) (lf 123155772080156) (lf 73735) (lf 73735)) (lf 22542605918217) (lf 941365585509941392) (lf 8389615675)) (node (node (lf 1812127763) (lf 13423370312) (lf 1812127763) (lf 1812127763)) (lf 401453) (lf 53332555702301) (lf 3522841)) (node (lf 84122774184073) (lf 136901614182553) (lf 130307766132963) (lf 3391829)) (node (lf 88521223381137) (lf 8412670172895966150788) (lf 8389500973) (lf 3383707))) (node (node (node (lf 79790579942186610048679940) (lf 136350717116456) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8560118009301034123400) (lf 1531270608053633044) (lf 139105067180253)) (node (node (lf 46732801155093) (lf 123158724870216) (lf 46732801155093) (lf 46732801155093)) (lf 3959840803) (lf 139103322218701) (lf 3522857)) (node (lf 32437673631771) (lf 16980025517) (lf 196819158614054) (lf 3440993)) (node (lf 29140078338083) (lf 8560262142083443769540) (lf 7315726385) (lf 12214255623))) (node (node (node (lf 918828891648401540) (lf 12080144436) (lf 918828891648401540) (lf 918828891648401540)) (lf 1053944579064430763) (lf 188021991850006) (lf 3195139)) (node (node (lf 117108257235077) (lf 136353669906516) (lf 117108257235077) (lf 117108257235077)) (lf 1387137825643986964) (lf 53332689952801) (lf 3473719)) (node (lf 10805813403) (lf 21475229728) (lf 66527500738601) (lf 3359083)) (node (lf 99517413499043) (lf 1053962173398220994) (lf 2023635) (lf 15301927012))))) (node (node (node (node (node (lf 1106053) (lf 85772107743256) (lf 1106053) (lf 1106053)) (lf 125905692598437) (lf 6241755205) (lf 1859795)) (node (node (lf 1302673) (lf 116560312827956) (lf 1302673) (lf 1302673)) (lf 11068262641749675245580) (lf 123709622493337) (lf 3326211)) (node (node (lf 117110136283269) (lf 136354743648356) (lf 117110136283269) (lf 117110136283269)) (lf 12148056213) (lf 1585320401457250336) (lf 3522875)) (node (lf 1302559) (lf 1614019) (lf 66527500509225) (lf 3457393))) (node (node (node (lf 4630683653) (lf 92369446043676) (lf 4630683653) (lf 4630683653)) (lf 3691323431) (lf 1827023) (lf 141303956054201)) (node (node (lf 9731940489) (lf 12482797626) (lf 9731940489) (lf 9731940489)) (lf 16040583343) (lf 1810525) (lf 3178773)) (node (lf 6715326495144419672198) (lf 9076626847213796245654) (lf 876643) (lf 3539273)) (node (lf 6509830175) (lf 117111747322053) (lf 1941613) (lf 3539321))) (node (node (node (lf 1237127) (lf 98967321215016) (lf 1237127) (lf 1237127)) (lf 92919941079177) (lf 5704933395) (lf 16980599003)) (node (node (lf 7748434236364146507923) (lf 15033172035) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 97318524526761) (lf 68725718491165) (lf 3178785)) (node (lf 88520954912905) (lf 1414197357163462682) (lf 1062977070778040516) (lf 3359063)) (node (lf 1335331) (lf 44535120453701) (lf 139104127639781) (lf 3539327))) (node (node (node (lf 110512261111941) (lf 11543273516) (lf 110512261111941) (lf 110512261111941)) (lf 10994520702001000833058) (lf 119311307415701) (lf 1153060609606910172)) (node (node (lf 83418980732527781374738436) (lf 14228774996) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12550856883) (lf 9298154428528259072156) (lf 3391789)) (node (lf 102814874558611) (lf 138550948823196) (lf 7047258153) (lf 3391845)) (node (lf 55528894308389) (lf 876621) (lf 202317119488048) (lf 1597575)))) (node (node (node (node (lf 1204359) (lf 100065759117336) (lf 1204359) (lf 1204359)) (lf 99517413499013) (lf 14027432133) (lf 16712130743)) (node (node (lf 1433735) (lf 138550545711156) (lf 1433735) (lf 1433735)) (lf 15906250925) (lf 136904298930377) (lf 3482023)) (node (lf 1237015) (lf 170427993702438) (lf 141302345474209) (lf 3440961)) (node (lf 6375596059) (lf 1613893) (lf 136904835670185) (lf 3359091))) (node (node (node (lf 13221568645) (lf 102265050841116) (lf 13221568645) (lf 13221568645)) (lf 96218610196643) (lf 6510223437) (lf 1153058410315055288)) (node (node (lf 14026940553) (lf 13893058618) (lf 14026940553) (lf 14026940553)) (lf 3288719401) (lf 68725718605909) (lf 3277079)) (node (lf 13745439023113) (lf 136901614297269) (lf 15772442787) (lf 3260747)) (node (lf 6509830173) (lf 125907571875973) (lf 68726792478821) (lf 3391869))) (node (node (node (lf 22541666164741) (lf 13087604776) (lf 22541666164741) (lf 22541666164741)) (lf 101716168319113) (lf 14295916691) (lf 1135045110511911098)) (node (node (lf 29139004465171) (lf 16643981379) (lf 29139004465171) (lf 29139004465171)) (lf 3691421747) (lf 123709890978005) (lf 3309861)) (node (lf 6789122479188201341064) (lf 12550840493) (lf 1062977070777794724) (lf 3490135)) (node (lf 6644097059) (lf 12101532530700077023300) (lf 139104127590573) (lf 10470088732))) (node (node (node (lf 6198790635083801870468) (lf 116559775957036) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 102815948431523) (lf 972894631594852500) (lf 3129438)) (node (node (lf 99516339626131) (lf 15302516836) (lf 99516339626131) (lf 99516339626131)) (lf 12550824083) (lf 794719) (lf 3424565)) (node (lf 981886983952621714) (lf 105015911309471) (lf 8121032777) (lf 3539301)) (node (lf 55528357404677) (lf 1679555) (lf 1007667) (lf 1105999)))) (node (node (node (node (lf 1597603) (lf 109961363914776) (lf 1597603) (lf 1597603)) (lf 8412526040113757855906) (lf 13758931085) (lf 3080313)) (node (node (lf 927837191354318982) (lf 109963377180726) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288719399) (lf 1117015867454554312) (lf 3227913)) (node (lf 2080579607) (lf 135802505339063) (lf 9445746397716005191840) (lf 3547567)) (node (lf 12819112095) (lf 46734143692805) (lf 1925227) (lf 3539315))) (node (node (node (lf 13221798021) (lf 10469629980) (lf 13221798021) (lf 13221798021)) (lf 819750800901554310) (lf 6510223377) (lf 1024123)) (node (node (lf 1204243) (lf 136351925076026) (lf 1204243) (lf 1204243)) (lf 26941055115281) (lf 68725987057749) (lf 3424537)) (node (lf 1261025489527685128) (lf 101716973658265) (lf 13134568226422340206628) (lf 3244369)) (node (lf 87046200935750735069642768) (lf 8412670172896167502018) (lf 7315693645) (lf 3506557))) (node (node (node (lf 40133852274697) (lf 116559507521576) (lf 40133852274697) (lf 40133852274697)) (lf 8560118009301034123428) (lf 51132995510293) (lf 208915598884956)) (node (node (lf 46731190542357) (lf 13422420040) (lf 46731190542357) (lf 46731190542357)) (lf 3959873587) (lf 123709890928845) (lf 3408169)) (node (lf 7969822190145161576584) (lf 16980074669) (lf 196819561496614) (lf 3318163)) (node (lf 8338730055520019054755) (lf 128107132035269) (lf 1135037413930401964) (lf 11543830572))) (node (node (node (lf 24740957888517) (lf 138550008840236) (lf 24740957888517) (lf 24740957888517)) (lf 129204361715875) (lf 6375923735) (lf 17249009888)) (node (node (lf 99516339658901) (lf 16913129596) (lf 99516339658901) (lf 99516339658901)) (lf 169328347856932) (lf 778271) (lf 3359031)) (node (lf 51129237069845) (lf 2621472) (lf 7047258185) (lf 3457383)) (node (lf 95119098552483) (lf 1925327) (lf 1666398938913718322) (lf 15033171975)))) (node (node (node (node (lf 2483101701) (lf 123155503644696) (lf 2483101701) (lf 2483101701)) (lf 1368103) (lf 647239) (lf 141303956299993)) (node (node (lf 5435957257) (lf 123157516910646) (lf 5435957257) (lf 5435957257)) (lf 12819243183) (lf 6241869851) (lf 3211535)) (node (lf 84022336846697872777953286) (lf 135801968320663) (lf 1859683) (lf 3408201)) (node (lf 12819095703) (lf 55531042021381) (lf 15906726115) (lf 3424633))) (node (node (node (lf 188423) (lf 125354795368476) (lf 188423) (lf 188423)) (lf 10920688686960707141640) (lf 1008921229322190992) (lf 1007723)) (node (node (lf 3422740499) (lf 1695811) (lf 3422740499) (lf 3422740499)) (lf 3288670225) (lf 68725987057693) (lf 3195163)) (node (lf 119307280507029) (lf 833265998702641304) (lf 128108474425541) (lf 3424597)) (node (lf 123705863938201) (lf 1630279) (lf 7315497005) (lf 3408255))) (node (node (node (lf 79791760533807327459983364) (lf 138549740404776) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8560118009301034107016) (lf 12544200348022960848916) (lf 16980599021)) (node (node (lf 29139004465157) (lf 125357748158536) (lf 29139004465157) (lf 29139004465157)) (lf 12282405043) (lf 139103322218653) (lf 3195179)) (node (lf 10404224882845128286226) (lf 16980025501) (lf 1908841) (lf 3490145)) (node (lf 55528894275619) (lf 7969930299079227113608) (lf 7315529777) (lf 12214919222))) (node (node (node (lf 918828892453732493) (lf 13087703092) (lf 918828892453732493) (lf 918828892453732493)) (lf 1053944579064422562) (lf 188022797156374) (lf 3227907)) (node (node (lf 117110136316053) (lf 138552693194836) (lf 117110136316053) (lf 117110136316053)) (lf 169328347742228) (lf 53332555735073) (lf 3506487)) (node (lf 10805813397) (lf 565315) (lf 57731139051561) (lf 3285391)) (node (lf 125905692565667) (lf 5436448837) (lf 2023603) (lf 16643981319))))) (node (node (node (node (node (lf 1204357) (lf 92369177608216) (lf 1204357) (lf 1204357)) (lf 99517145063557) (lf 7315497029) (lf 1859763)) (node (node (lf 1433745) (lf 123157382692916) (lf 1433745) (lf 1433745)) (lf 11068532859376786292772) (lf 136903762026697) (lf 3350935)) (node (node (lf 6641530511650192507012) (lf 138553766936676) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 828761849185206420) (lf 1585320401323032608) (lf 3350935)) (node (lf 2214846491) (lf 1630403) (lf 136904835899593) (lf 3482023))) (node (node (node (lf 4630814725) (lf 94568469331996) (lf 4630814725) (lf 4630814725)) (lf 3691307043) (lf 1958095) (lf 136904835801273)) (node (node (lf 10805715085) (lf 13087752250) (lf 10805715085) (lf 10805715085)) (lf 1450033) (lf 53332555817045) (lf 3195157)) (node (lf 711652314142883974) (lf 9076653869361651826838) (lf 811043) (lf 3162443)) (node (lf 2214830105) (lf 125907840344261) (lf 7315742821) (lf 3187075))) (node (node (node (lf 1368199) (lf 100066832859176) (lf 1368199) (lf 1368199)) (lf 128104447402149) (lf 745555) (lf 16980598971)) (node (node (lf 1220629) (lf 15033983072) (lf 1220629) (lf 1220629)) (lf 97318390276241) (lf 105180088500219139439820828) (lf 3244321)) (node (lf 101715631349909) (lf 12819325099) (lf 1062977070778040484) (lf 3408215)) (node (lf 2617548835) (lf 44535120453641) (lf 130307900350637) (lf 10200743943))) (node (node (node (lf 92919001391241) (lf 13087637548) (lf 92919001391241) (lf 92919001391241)) (lf 10994736874783114616866) (lf 121510330671253) (lf 25636585566)) (node (node (lf 86321931657363) (lf 15033172047) (lf 86321931657363) (lf 86321931657363)) (lf 12282388643) (lf 1826911) (lf 3522861)) (node (lf 102815008776339) (lf 138550948757660) (lf 991337) (lf 3424613)) (node (lf 55528088969221) (lf 876635) (lf 1657384043480219696) (lf 13422362631)))) (node (node (node (node (lf 1335431) (lf 102264782405656) (lf 1335431) (lf 1335431)) (lf 125906229502117) (lf 15906513101) (lf 2039929)) (node (node (lf 1433759) (lf 102266795671606) (lf 1433759) (lf 1433759)) (lf 15906218149) (lf 123709622395033) (lf 3514795)) (node (lf 30238247673875) (lf 170427993702422) (lf 141302345375905) (lf 3473729)) (node (lf 6375596055) (lf 46734412161093) (lf 136355080077512) (lf 3391859))) (node (node (node (lf 13221601413) (lf 10469531676) (lf 13221601413) (lf 13221601413)) (lf 100616656707747) (lf 6510223433) (lf 1121531562716496056)) (node (node (lf 11879587985) (lf 116560715481146) (lf 11879587985) (lf 11879587985)) (lf 3288719401) (lf 51133398294557) (lf 3326231)) (node (lf 18143619768329) (lf 101717107875993) (lf 1053967672365564066) (lf 3342667)) (node (lf 2214797329) (lf 125908377247941) (lf 59930565189677) (lf 3416479))) (node (node (node (lf 40133852209157) (lf 109962437656616) (lf 40133852209157) (lf 40133852209157)) (lf 128105521160357) (lf 981901281160872082) (lf 2072701)) (node (node (lf 46732801122323) (lf 16644595832) (lf 46732801122323) (lf 46732801122323)) (lf 3959857203) (lf 139103322218715) (lf 3211559)) (node (lf 7969714099905612644488) (lf 12550840477) (lf 7047012391) (lf 3539287)) (node (lf 11208532131) (lf 12101532526851584983048) (lf 130307497500845) (lf 11274616839))) (node (node (node (lf 7379382255801213173892) (lf 123156845821996) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 129204227498147) (lf 990909030104334484) (lf 141304224751841)) (node (node (lf 117108525670547) (lf 16643981391) (lf 117108525670547) (lf 117108525670547)) (lf 6863008549520194945170) (lf 6510338079) (lf 3473717)) (node (lf 1286173) (lf 105015844126878) (lf 8121032745) (lf 3359079)) (node (lf 55528894275589) (lf 1794253) (lf 811091) (lf 1695879)))) (node (node (node (node (lf 873787397950718084) (lf 10201194520) (lf 873787397950718084) (lf 873787397950718084)) (lf 8412526037914533249156) (lf 15906611405) (lf 25233924200)) (node (node (lf 1187857) (lf 12214460470) (lf 1187857) (lf 1187857)) (lf 3154468903) (lf 1008925627771322520) (lf 3326217)) (node (lf 3691192343) (lf 105015642841255) (lf 9445746397716005126304) (lf 3178821)) (node (lf 14966595743) (lf 55530236715013) (lf 7315742763) (lf 3252619))) (node (node (node (lf 7231862348606289805445) (lf 13892812828) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1384489) (lf 101553310987325458780586000) (lf 8389615723)) (node (node (lf 1543675923) (lf 138550948364346) (lf 1543675923) (lf 1543675923)) (lf 3288703017) (lf 53332555767837) (lf 3473689)) (node (lf 1261025489527668744) (lf 136901614280873) (lf 13134550210374361710628) (lf 3342673)) (node (lf 88521357631641) (lf 7822338331541218279556) (lf 7315693613) (lf 3539325))) (node (node (node (lf 40134926016521) (lf 123156577386536) (lf 40134926016521) (lf 40134926016521)) (lf 8560081976655523119240) (lf 1531274456545771588) (lf 1711436586065690716)) (node (node (lf 29138736029701) (lf 13893173320) (lf 29138736029701) (lf 29138736029701)) (lf 3691405347) (lf 139103322218709) (lf 3424553)) (node (lf 7969822190145161560200) (lf 16980074653) (lf 1612345847780524070) (lf 3375457)) (node (lf 1351717) (lf 119310502109321) (lf 16040935630) (lf 12080021511))) (node (node (node (lf 9887797112474236461060) (lf 100067638165556) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 129205167022243) (lf 188022797254726) (lf 3162371)) (node (node (lf 117108525703317) (lf 123159530176596) (lf 117108525703317) (lf 117108525703317)) (lf 169328347856916) (lf 1843297) (lf 3408183)) (node (lf 18143888187405) (lf 21475229728) (lf 7047258153) (lf 3506535)) (node (lf 99517145063587) (lf 1794243) (lf 2056439) (lf 15033491552)))) (node (node (node (node (lf 4630585349) (lf 125354526933016) (lf 4630585349) (lf 4630585349)) (lf 30239321546787) (lf 778319) (lf 136905775456441)) (node (node (lf 3288604689) (lf 125356540198966) (lf 3288604689) (lf 3288604689)) (lf 11745452199) (lf 6376087579) (lf 3244303)) (node (lf 87421443301523) (lf 7010591510958326464662) (lf 827491) (lf 3424585)) (node (lf 1318945) (lf 97926090784102505085681668) (lf 15906726059) (lf 3449251))) (node (node (node (lf 319495) (lf 136349911810076) (lf 319495) (lf 319495)) (lf 10920940892388331929636) (lf 1728595) (lf 1007707)) (node (node (lf 5570256915) (lf 1695939) (lf 5570256915) (lf 5570256915)) (lf 401449) (lf 68725718556749) (lf 3244315)) (node (lf 101715631349911) (lf 1116994424494424216) (lf 130307766132933) (lf 3473749)) (node (lf 123705863905425) (lf 598087) (lf 68726792429645) (lf 3441023))) (node (node (node (lf 92918464454789) (lf 98967589650476) (lf 92918464454789) (lf 92918464454789)) (lf 1400875) (lf 121510330785989) (lf 17249050861)) (node (node (lf 46731190509573) (lf 136352864600136) (lf 46731190509573) (lf 46731190509573)) (lf 12550840499) (lf 139103053717709) (lf 3309867)) (node (lf 10404368998033204142098) (lf 16979959965) (lf 860261) (lf 3514795)) (node (lf 29140078370853) (lf 8560226109437932765320) (lf 7047094321) (lf 12482723847))) (node (node (node (lf 253969) (lf 109963242962996) (lf 253969) (lf 253969)) (lf 1417261) (lf 1540282755110715414) (lf 3252619)) (node (node (lf 99516339626117) (lf 125359358771296) (lf 99516339626117) (lf 99516339626117)) (lf 12148170917) (lf 1585320401457348688) (lf 3522871)) (node (lf 14832378013) (lf 581699) (lf 8121032777) (lf 3375473)) (node (lf 125906229436579) (lf 6241787981) (lf 2056419) (lf 16644104312))))))
set_option maxRecDepth 524288 in
private def p2478241 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27da36bc79f0dad2b6e1218379127324e436b4ad9885e141a0b5c19b02d51cae39583e88d6f0afc02c8243026e1b643c386b692e725cc39d4ad794061b5256ac4930c5d2b4e1c985750a712b4610e823e959f06c4098416d818605b2566c39313f52b2e15d837a959317dc563c48d158b161c3144ac380b204da560c333157f12443164abd81b6116a55dc56d0c2d247648e8614957308bc1904ab7923a186255ac3af0a951cb63a9868187d21a043964ab384420c320b6c19902d92ac630c81310f461ae63af86b8899f17fc29484cf0cc92abe0988aad86e22aae49c86b495530b3c4b14aa79506082c12c85470a92104c01683b692d306e44b44aa5844a0c32551c55d1543147c299491d923a0bda54fc65312a325441b94a9d807a00fc1884a9b8aca089411f4a998bda27524a0c2cd128105a6305834b089606640b44a9783622a564de86529527247417a4a8589a22a12548c4d7090611c2547c0db05f91d1627685e508ee1dfc10dc7bb0e89085610a800904352a362b985b312492a2e490865295131624543c20b04b11a9600180e50cee1e9c3524a85889611ba541c20b07661522540c19f06e929fe22584688f731ee43dd86e894fb14a42a2472781f611b2031c06307560f8233cc6790e4e0fa253dc4ed0cd929e616782f494ef147c29a4227861e0c3408c8229044e24da53ac7a90cf529ce3cf87b0922f15ac48b4a71888211e204ec3cf013a0f32537c0db05ee17cc22d4a6d8c820d0a535c5ed0cd529a62f485ed0a6e299e49982f494cb222c0f2890494c717dc3174a618f621cf63cf873c943b064c50e4a5f8752285442c468b8d161e7430a4a5d8bda195252dc3a90a8905960b289de8e531ca41f44a598b4a295e31a865294ab082418346898d121cec22d4a5383ea094a528c91d0c291abe35783e90d0f1a1c3974a4f89da19aa526c23106d60c7a525c33b0b1a28e2524c0f7029d291e14282890b2e09a24b0c60508d51c4e1bd809b8e26258430a4099813602641bd4a45932a1eaa521c51f0a6d272612d81cf04b91dbe4e4876e948308c404a4a3f891603dc0a94a3d80360bf251dc60d0c5d28e62498630946f07e412c4a3580920f02519c20f146317342a34a2f8d121e6c30a4a2d894a19920cbc5110a36065c0e04a2b882610443324a29892227aa4edc2fd0dd7276c3754a27923e0f841f183a70879289631a85c10ca5255e1bd89570a71288e50a876513dd28862618a1f8c7619524a2c9450a6d287628781c294371e1c3d94a198752152250bc22f05ce0c9250ac51f0ac214da509c01714230e141c383e0941f24cc29b4a0d8ed21e1c39f43278bfa0c9a505c22f05ce0c7a504c29d140f065404a4a058d1a1bba48fc42108460f8a3b2c91f0ec9280e3d787648433097412d81cf04312806225846a87770f8c1f0840d077527fe28389fd8d161d6a4f0c6050a56278423649fb8882116a4fcc68b0f3a184a4fbc3790e26258430949f58912055235ec7a90d791b963d786e4936326c439d495792ae1d924f9c91b0e1527c624480eb02a51b763d486dc93df158430948c39186005a4f6c87f041223724f5c66f0c6127a6249848911f5279e2b3861293cb0ea42a2860508d1278e3f988e501292786075801693bf113406247678f3e1d9a453c8a70fc2005a4eec0fd0912054a4edc6890e160dc24ecc339066a216a4ebc58b066a082412c49d593420dca4e9c32d13a3183431649cf866e162431849cd932a1d5a4e5c93d0da527263dd877e8deb04c437a87bb0d61271e04083e90d3a1ea439449c586420c940ce81268d271a4c37a49c386ea24fc18746938d261c241ba49c189b211aa4dfc48309ae11aa4dec95106f525064a0837293771c443aec75f0eb926e6310854108d926de19c89b5891618ba4d9c5010f5a26c63d78758935f0afc1b949ad834e0dd24d5c55d0bc526a64a78780934f1c3c4d2c68d0f0a178a4d1c9950efd26864bc8668933f0de44bcc9790f711dce3cf87728dff1a4437f499d835a0dd24cdc5890a8d266625b81ad0a01265e0d68376932b1eec3dc4993857e0de24c8c7730f3e1efa4c7c2dd064526363cf879c931713b42804989834e0dea4c3c7130cce1a443e249858f7e1be63cf86f8930711e44c0c7bf12ff1e7c3a4497d8896182a4bdc1b106f125e63dd870892ef1a4437949758dd625ce3d786b292e31694329496f8d1e1bc24b6c0eb089a11aa4b5c4c30ca925a60df80948f1b1e342fa496783ae151a4b2c4bd0a01258e0ef82f492c31a443d2495f871a116a4aec1e505e91d0649387b08d1f1a3c3a0495b859e0bda4aac1b112a925664a8837492af1ebc385495586ea254e32a89518e16253e3d787ac929b0ccc4a5c48b0c592526196862a928f0cdc31549458ec6250e3dd876e92830c3449fc709127b1eec37a493b86ea1e7449cc79f0e1924de00180810cf61ea434e467f800619f633f867c926b14d4499c6ef12631e1c3b4492f859a0bda496c6910e25136e3d7873a899f133c26d83fa9257000c1f4867d0f2e1caa494c4d70cc9249e34586ec924b194c491c61312431eb448fc7af0f3524763cd891b8f5e1baa48cc8a9116622bc1c9845687f30fe400b4917844a155448ac5f10619244e114855489df046c277891188f217cc187490f895613a4280490d875211a2485c2bb06e5) (ReplayFast.packedGroup 6 0x234c4248b859706201a469c8d316fe218c5c1c2d517032c244d64b7f834e03541598b7d86f61c3435a811702612dee2a48547161f104c1db4ae181aa069c0cc4ab386f62aac09b419986ea1c24386893d0d6a04c409b804d00b2014c45c88d51152066416a8b01043e0c32469c809119f203c15982d511972b841b948c7927a2a92461c8af113621b442a88391036069c1598b0a83330b5455940c38332030c09448bf8c0211aa45dc8c511ce1fd449b4893856216a44e34249843a0c44086814f0492054243ec2e504da07d411781d50bf20c94190812306d6025403382c704a5047e0758121023e053452680670129219e16687a905ee213648d86f6906314a4305481385a20b4c33f47f38a461e32176c5b310b1047e176844d023e059c06247e58cb2194c25884c50c6e1caa3e6c60108d91eee304846e8f5f20940f2883c8f530b3418747a7859a0c323cfc38508dd1b2633b867f0d921cac2df81f2870f108c1c340178fee005a3cac8030f291e4e3e487928f231ffc3c8478f8fba1e3a3c3c7d90f0d1e5e3f988c28f0b1f343c2477b8ff61dea3afc7d10ebd1d563ea87548e531fa439443fb8fde0fea1e0c42307811c1e3f7870687f71f941fd4015802a0fea005c00b07f5004e00983fa802f231c00b479591a6005a3c9c813002d1e4646780168f1f224c00b478790fa005a3c2c831002d1dee46580168ebf213400b475590ce005a394c8bb002d1c1e45f801687ef0fdc00b43898712005a1f6c3ed002d0e161c2801687170e2c00b46858e0e1a12361c7070d851a5e383869681031d5404040038eaa000a368c7970da11b2e3cb86ca8d571e5c35547158f521ca233dc7a90cf51a9e3d486a68d371e9c34d46db8e2a1b6a373c7150dcd1a8e3cf86a28e3f1e7c38f469f8f5e1a7a205c7af08151c0e3d787028e9b1d7c3a647238ebe1c8a3bac7870f091d463c387748e431e1c390459b8f76166a250c7bb094117d63c985f48e631e542fa46a38f2217d234fc78f0be9166e3bd859a89431d44250440b8e62102a040c6a301011a6e34d80808d071a7c04040038d06000a342c685000529061978a40960300f458046b78b061ada553c00b154d28461c18b0e8f3b15fc3ce49e1871627821ddca1107752b8e4fd89e8946b135457144cf8716133a1c3c3871469018e244806296f3158453b4a4d85ca293250ec0b11439275e16a830e931f01ac4eb422b807e08aa08ec03d02390e861be83a087470df41d1439f86fa0e7a02ec03b00b9016e01d805a886f106c21b45d78c1a263a1dbc385076d01c6021807080db010c036406f808601ba21dc421087510f6210843c824f01140934129808a04a2092c045024908ce0238232846b011c11a444f8712113a1dac38507690ee61c283b8884f109c2eb45d9884e1762297c38b0a5d0f061c383c0828b010c0a24b6f884a10845b74b778a3e15525bac441022e11e2350c6a1010129d60018a750d511bb626186ec96e70b4c16881e30cfd19ee33d800280bf017c1294b718e061ebc3de4b6f8a2623a25b6c9310a711c1638a870496d70d1437487018f761c02504c0af14112da629581d496cf17c429a4b658b0a185a3c6c7bb0f191cee06789368d7f09bc0ea467d82be000c33e86be8dc32cdc343c9950f310fa613383e90d0e1b82379c7a50f361c543d786f30e762bee57d82f694c3298432a4a73915a29ca5b1c80703ca207a5b0c5790c2d2d7e27a84f3138d1b16362808096bb13fc1e284768d8b1a6c3d386c496b708142a646ed81c21bb25acc425084214625abc6350ca913961f583f309c92d5633c87168efb012c0a746a18efa1a825a9c1e510e12d461668aa4969f13b44584b4d8e2a0b3437982f68af715ec0f28ae496970be436c823e9693110422c4a4186460c840918a40968f07ac0ef8858968b15b42b7884e9687086c3cc4b41888211ea59fc42f0bcd2cf62c08612950f019454346ed8dda0bda59dc6350f5b1eb432a4a738fc20252376c6ed14e6195259cc44709d211da59bc6350cd519de3d3867700051c663cb8718966b043423d46958f2e1a524fec569077e0f3423b821b0e351d2628089fd0e9105160548029028a01ba599c9430f551b4e4a186d296630bdc4b7c96f08b12cbe4968374965b18543cd87af0e76038457d891c965718ec25e86548e5f1cbc1f44b29866e18ba593c6730c592c960f285770485263e196898e96472ab409a4ad78a3e159454d8ad70a6925d64ba82f696430b341884b1f8bf611a258ec4e308d52c6e26c848108e128be21883d0940f0c9419182a3140d1eb651787ac963324ec30a4b17856627da4ffc3070c1211b23cec42f0c3227fc3ce4b158ed214d2589c4410726116c50685329623124c2c6806b07c12c3e292852712552c3625a845896170b541b88b09927e2bca583c48d0c612c162f5845896070b3417a4b018226043c49b4aff843a0c92550c39315412bf62d2854a95f717cc22c4a05951e1b6650286d894c3298422c4af98ca62bde4d485e695eb08bc4e24af3822e0c3a50dc3bf0aad1da650d87688d7716cc32946b58f3e1ad2348c6910d752bc615d89f695df1c2c1ba469d8d3a0202576c975026d2bae1df8ae98a3e154a573c33b12952b96549861695c7180428d840d08d12b8638686f915492b7e246862c8d1b1a3436c4add835a)) (q (ReplayFast.packedGroup 6 0x317c03f4c61859e0d1262fc58118bb0afc62dc61318b31e9462bc92d06e53156221845909933124264401d847e00741204c53894e1402628c03d007604d2627c41b0bc91fce1ad835d104d19e62c082bf13ed0e861c4838b0c150b6e39786790d0a1c5c16d87f30741313620d841f0a09312e21684b309fd312622c840508b5132634087530991311e1c0837d08b531160d18374855b0ab41b94c4380a606bc09b4c41857a06bc1bc4c3f8346063c09844438886126c22c4c3d81b6256a250c443094e13ac2504c3b831619aa60fc38107061e3203fc07f183e217260ec853183930e606d8c37822e219a61ac1b1185130ce3e087510aa530c628f8c2f975630b635187be985726844d64be1822e13b45f04c2996120dd2613c0db17ed30962d28664983f212460f8845100e0d7441281a7183e21145d587c5125a0ddc611c2bb06b6210a610c35d1049307e42a8c1b100d3076005801500261d7a60dc0db12b6305e5e986e880ff01fc60b4c1992f20dd260bcbc5116d30563c485e49793160c59f407f80fe2f222d3c5a70a4214d2609c443094e1162608c5a70bc5303e5cd85b703c21c2c5018a76981b139c3354c0b97562f964d185e297932f1445a407f80fe2f144574b5595de258a179cb55073d01fe03f8bc905e62f92603c28114d930162d285e297ef30144ad4b5388822f7a469c00b11a52ab60ef8b5292cf1bc43478abc85e70afc4b38aad05e622cc0f28aef151d2b4e01e803b02652ab62ae82bf01b6161c17988a900b2302c1af882d034e2ab45614967857e2fdc06d8967180e06c40d382f3111e22c4459882d0c1a07941af862910c6123454785b711521bbc4988ad2980f301c45981e513b5259e15f8bf701b6259c0d881a705e6223c458882d0c1a18a424688a900b2160c1af8c0b90c6077c54786d904853026088867e92cf301c5fd85cd0cca276c2ff8966980f1bac4ad4c0593e60dd25fbc66f01b60afc5fb88b1169e300e0d88c01857e0de45ffc70917fb26543364be383620d7c5f14bfb90c62fe60ef89da97ef2bbc4ad4bf38a3e159429a4be597ca01fc5f94725877e1104392874f0ef20f441e7847708f6154c215839509e604445084bf58db61a445f64bf397920afc5e2888f10f21834196862d0c5615745f9870b0e1a136c35a86d717da0164454848d116211041ae8bdf10592fce15f835d06f6069c4164bf18b9617145dcc88317712fbe0f0853497db0b74121824103ae08741838325018e04340994beb843a049e1908325033a03040934be98362069c41d4be79132005400580130f1d115615f81b108a92f963378bc9178a21e445882bf03622d3c1ae837b105a1c4425b875d0a012f8e1bd882d0e16136c5ef4be188822b3c23c821b0d6108ce15181cf0465115622a837a8f131d743c44bdf81aa12dc22c499f933e2eaa5eec2a304652f6e3848bd9932a2e7a5ebc98706e52f56196862e97a726545d54bd192f20dca22ac7110eba1c3438f86b508a92f3e15f80590b06090c5e6c68d0e1e0dca5e5c1b1172719045c9837897932f144074bc1857e2f025e3c667130211da5e2c2bf13a92f0e25384b30e5d2f065778a7893ab19044ea473b836607640f1873a977f280c3c085e2977b1c7c3c14bbb8a3e155a5bfc00b16fd2e3e0058b8e856b01642c1824280e70ad4039828897730054009800b0f0d2ede4c2866891870d6c445407f918601fc47e8823116e0bce06d88cf12b501fe166807f115e203c1798863176a2e9e1598aef92361c2c1b942f3859a0d7c5da882d1236069c577407f859a2e9c5db88cf176a1fc446088e310da2e6c0ef870905e624f4380899501a6035c03f4bb790122ebe5cd870b1236258a5d3c2cd175e0d7c4678ba7176b036c17b4baf859a206c1af880501c20bdc467c91b0e1626ba461c8c3175e22da03fc9d7021e01fa130c5b715a501fe130807f119d2ece273851497630b843ca4baf975a208a570c4f70ce5230e461835f15c12eb616a8af30df21efc5d5c6410cd12ea621689c6974f20e45d2c9ad161319044d04ae195c2230e58488c297470d744414b0996122e861ae887896132c241ae880a96130b541ae8b0910bd11560d88454973f1904527445580b2160c2178ac307a611542834b9d90de2e6e159837297330b545794b97932a19a2584c2b31611230e18488c2919f0b5446789d695c32b84411835b10152e5632082bf06e62e4e3848b8d932a293a570cae1116e2e161ad887896ff005400988a695c32e0c414835b1081234e00a80130f09233e580830c9187230c4248847170a2092461c8d31186233c439880910c2209c06a8ae1135a1234386886f0d6a045c56748cf91a6230c46788a1101a20ac06a82b3034e0dec38687110d6a1d7409b8059112a12345c648cf91a62dfc4674b91896e06b44c54b7f96fe230a580c22116012dfe1598b7f116a20fc5c3c1a716152dfe1598b87091a2dfc416883b03622c2a5bec0d5034e2df25c3c2b315c22e1c416426185aa190453683450cd6098433ec49f0cf92e3e00a80130f212c0610f8b009717078453b48d39186234c43088a11146211c406888f10560acc0d3837b0e221d743848995171619bc5c6c89d096e262a5c5c6410cd6139c276851511392e2615d85e691a7234c413882d100a20941598b8785aa2c26584837291a7) (ReplayFast.packedGroup 6 0x1ce41df8cac92cf1144459866f0882259c3158d0d0bee28b24b3c66f0882259c454848d0c5217dc3068665111e129426e882d1a02203c08b80d5034e11644b981309a030cec19c884910f22d2e0f28225059a0c3442682f492cf11041c98967101e0cec19c8333109221e4447857d03ca29a416682f50a3e2a6e3c686e892cf0e4c2208967105a03540d389fb0e861a4465481311092045c198888e92cf0d741af887910c607ac4b346b78cde15044598d010cca17dc35b862b0c5212442468441101e22a41c98b4a8d6f075c459866f1a2618b4248848d0882203c4548393153620b41ae86b69537110454d80d508b5344e0eb8301049e21e4424821506be20b4688c0e1119f233c17e4d0183ae114433785411166129426e882d1a0211046868a9b15be343e220845112312b7e2c6848d109218b415f860d111e232e54c88ca9537157439f89310a3e2a6c29b888f0726183456f88a895371cfc49887430db6157428f8537072622a42c68a9b10913436337862b13d61834248848d111e203c4548919022e0efc63b87389a030c046804a9b857e2a6a680c1d710f2038417e86f10d1e2d225a5c1d706021ade4b388788a8319bc45684cf0a8222bc35b88490b12151c104820510f20d8426e86650bee18a431584910662203c61c888e9593036c43345418cde22b4267848309ae199430085f71a0211a42a0862892cf259c54746b78cde0afc35b880f0ad62b244548b4b10f22afc306888f077e332654c8cc896970afc33784910ad62b244548b4b0c5a0ccc4478d0b859a232e15f88ca969715ac306888f059a0efc6644ac98cde22b42678587158e2c1c56485470c1a0ce433281d7111e21e426e82cd044a20b40708b4a8d6f08dc33788ad099e04ac35b88a90b0e2b1c58385470c1a318e180833c8d6f04ac22882370c9e3354416835d09ba0d7c43c886301b6077c35b819f18c5342607c80e9114d341e241862c8f1312dc21781ad0f1134161df8bc69a071c341b9429f8e1a016414f4d01915a19143218ce7156a2dfa57ac2e106522bd2675c8ad09a233aa677c5470a9a17e4232862e94730ce44a48a3919dd33fe3a6877699fb32fc5ee85d68e8b0efc3a24cfb866e08242c483070bfa18aa55fc339157d1e2628387890bcd33e6306832d0cc218b267bc2bf056933d666f837a99e707f410883f899cf22b42e285cb16fd24e649c824093ff0c1c4ff82e305c2339a678c21303fe229c2268209109211b45ea83a919df223c4548b4f196b0efc65a4ced8c1211aa675c4df16fd33a6244846c99cf0ecc1c24ce5834a0dd2594c58d1651338e063819f02ad33861bb85e719bf1dd43874a95857616ec54a429f8d6a04da0e8c29f03a10be60f782f899bb2bcc6518b7484f3038443341d183a209e266dc3930a3e0efc4fd8cad0e710f1e384870d0e1e250c35a87750aa604dc1e385e499b3246c26d8a6e99ab33543888988994f1acc26d86b104361a4406a8441077e2d244fd8c49168212bc1ca81111422329a66bca110aa5335635c8ca899a7139c0cf851499a307941668b4a999f24f44a18916824b064c0924ccd89b2332e07b846a999308945528cc78ab233163a886fa998700cc1dc40d1809a034409b4cc18bda19a265fc2dd06560c9265ec447089224aa13bc27703a932ee17382e9070932e608a8111126d32de0f082b70b6e2b5a16cc2d705b219ea65ac571196a17c42f78aa5194611da65ac2250aae1de43bb86ff0e9a2a942f98476991f0ea42a48bcd8c0a11b24dec9bd0cb111562ae88af08aa22c45e68879191e22cc2c388a900b20afc62b88ab0fbe1c92647c1e5119e2a3a5e6cc8f0aba32cc4598587115218d45e64ca7877e1de42a94bcd80b20afc653888f044a2f341204ca780b218341968bf50f6e329c32a886309860d644164cb3857e32ca647c2bf0aba188431a8c570f161f142f286670852323a659c55d196316cc4d2ca570f6726943d94455915e06c425a82bf08aa0dec454870b0b0e253c45985b30cb132be49887b30ca51d062d981e50ca61d0417a4ca7877e16ec3298ca70f5617bc656c9430aa508f616e832d026a04dc08680c7064a327c10e81d7047932ae2e08bee929318344a4459786860d142cb815f0d861cba654c0d5034e2b0a653c5bb15f2194c21487ab0a2e086c2738476960f161c5834af98b760adc57c4ca58b0e12345ea4ca38e9a1bf24d1c9a30bc9328607f872897ab18345ea4c9f865a327616e8306989f106c20e8c4f177a0f424c4c2bf1311255625a8954952f0afc54b4a8b9516185264ac4b50f59322e4738c8a9883310464a4c9b8d0e19aa0c3c18706e9326607f80ed0f2d061e0c3834482270b54089830e992f17bc2ab42af855e178a291c72b0a4619fa64ac2ad188a271a649c5b31165324627a89c6991f139c2894c8d85c21e4a645c7f5118a271a396c83b06b221ba263c72d098d322641d80ed01fe005a643c4bf0b721942642c38106fa115a03fcc63109201fc63dc56718f5320e15d8c8198b2185263fc2bb108531f6485884295e3069c5784c7b8c3231e65e9879898ef086c23d4b01861a2c041874c75835e1a0a639c52b0a95079e02681e7048531c63d2892d173531be47a80150016004c3ca4c6d83620dd2635c6430c8a2ee2634c8130e55319e07680ff114d319649689ae98c7))) (q (q (ReplayFast.packedGroup 6 0x41c45886d9115210bc2b4859e8a8315042f2493f86f224fc3d4495d93760de236cc1971092041c4588a4b0db2203a4abc8af111e036c5f046d98362189e1bc819992f229ea0cbc10711620afc0cb888f033222bc3138879059a1b64416835f16aa218a3a2c42f0b06179236cc1ad01c20dec346c9f305ed189e31388b3033222bc15f810711620d7441684b7035a0dec385871109b61d743468ad911511a36458858714722d4c4074627832e223c346887906b6189a346c1971696223a231caef08c5198e2db85e28333065c44782bf020e22c40cc88b30c4e0d6c1af8879105a118c0d686ea88c70b344ae4199832e223c15f8107116206641af882d035a0dec66787088333065c44782bf020e22c40cc868d09c633ac41683610a5206b41bd870f0eea198c2a2854708c6119c678468d832e223c0cc82bf020e22c445686650bfe19143218b7f06e60ebc38785450eea198e2ae868c83330afc08388b10b4a198c673844b0d6e0dec38787750db2203c0cc8487179222a20ccc46b121a031c0cc46d9891611ac07b80fd06c11ade0d881ad101e20b42458cca8c4f32dc43141978ad6065a2e8c4db08b1065e3068197101e0ccc31681071162124c454842f057e167e2f28c570f15065e15f8107116206c467a8107116206c42cf860d057e0dec385891b0ba222cc34689490c5218ac43c86271152121c457819708822f8c431468d8b0e22a4313c42f0bc917462db886306b60d7c43c882d03ca034c17e459f8c1a0afc08388b10b3e2524314862b10f20ccc40781b10ba222a424388af0882036c5f18bfa8b3f183415f81071162167c4318627101e0ccc316894b092622bc454878906be20b2313c2bf020e22c40d8861f99ea178a2e8c1b1057e10bc670459f8ba2167c45445d1857e161c459851f177e2fba2cfc60d057e041c458842f0bce1e2c34886db0b3e203c0d8805919ee08f40ef88788b3f10bc3068333129622bc22087448b3b17842a0c76f0aa514fe2a987770ee61d343df83d588ee0ec62f58a4e85df079429b42b5915e051e245880e820f19bc0a38107115e120c31886290bf618344df888f018e0c0c43c8867059a045c17b880f0dd20cec49e8aa51091085634786fc820f19bc08385a5042a1234454824f1166173443182bb0ad209f2127c563049d08560a381070cde18c410a82ef056a22ca177c55f04290ad62e688630ad60aec424837315320cdc19d870b10f2203c48d8bb4842b051c33786290c1a223c31881070b4a085445985cd05690856680880f022e2b2443c833706b6212410a8862856b218c15d827d934e0dca127c51f088209f41c984a50a66085e5068456828f041c3318217115e19bc0a3855d0b4a2b7c45483bf04fa22cc2e6858910c6212415d824f101e1244316860d1992223a127c2bb0fbe22ac127882d06ba21e40ef8a8f0db20ad213ec3bf0882147c1c98b130a661d8c3b5821b0e4611ec23b83cd079e139c214812d0a2212444074217828e041c337848309ae18b42fd8469137e14fc209803315be0ee20a3c55d020e189c30f814719ce17342c3853f0b12198c43188a91092085c53f88ae842f0aec33787df1156085c43c835d157e20b4407824f994e32a210bc1df032e1bbc346823f056a0894127419783be09f44b141479166051c457819706b6334443c4197828e22bc45981070b4a218c0cb876d12ee0bbc43c8337065a085c42442ef83d60bd413eca8f1a1d093e686880e832f218c2ae8aa3072622a42c68b8b1091051e459861f0c4e157408385a5115a135c0cb8147066e0cc419d858d10f2223c40788a9059a147c127838d08260ee42998007001200cc3b682ef12c225dc4be82f516fe07ac2e48862849f0b3426b8a9108d2031c21f82f70dd2045c1df8c76828f135c0838627116615742d288ad1092051c4078339066621e444781e5059a0bd437789310a720e34548846901ee112c1b085d10b922dfa0a3c849020e22cc2d2814706b60cb44318217911e08560f082b315ad065e45686010c8a190c234841316fd051e42488b310f2079426b86270aba041c2d288ad028e065c2e885c906be2dfc416844b01a611a417e838d16da1bba0cbc8b310f2079426b86270aba041c2d2866f10c60d841598197042a146c2e9859f0b3a085c5488469018e03bc080860905fa229c37781d50d1a2b4210bc55d071a0f5429c88a90eda1b6c15a4215820e16940cf817d15220e344ab419789ae19bc209840f152205f428d4147851e0852083c66f115a150435b88af0906135c33286010bee191432188bf08d218a43168b7f06060ec420a840d146a051c0be8197020e0d8404380af002209f4148824f042d1ade2a088b30d6e259c4b98cd110f20cdc1ad832d1092218c65b888e99a33344424833106761634447880f11520b341c98bb519b21bc43de868f0cd217ac55e4cd18aba3342687c80f059a3436199888e99a3147c15f8d0d101e0ccc668888f105a32dc1af88629a1b079406d82fd0dde249c498870d0a6a16dc431835f131220b2668c339066621e444780e1044a33424b9c9670cde22cc22089730c5a1244246880f11520e4c68686650c06343c22d8abd018e0c1c43c4d0f8aba1ce44a18aea9a1b22a42ae88b309ba20b4516c0d519b525ce33789670aba22cc2fb8665094a147c56f8d0f1152) (ReplayFast.packedGroup 6 0x295c32a8c870b5212b46204a05940a33da5f1ca5d17692f863ba8744979319a42d98bc897bf253c52b4bd1857e245c1b94bc9948a295a4d8c33313621834248862f177b2b544548ba98aba041c45b86350fbe229445583bf166622cc2c48849057e26942d48ba10b722d3c5af8bc70cce17bc6194b4f80ae10cc5a78bbd0bc92e861118b8b8cd226442ac4b338b662bac5998a56970b02dc08e4b4f8ad20efc1e847b5888222c425a8b4f0c6a19543d587b10f6a086c39e8b5d8eba2d7422b4b7783ca08fa574c55f15d12db62af8b7695df03f410789fe95c30afc4d24ad5820e22dc2c3858d116632cc42449bb820e2b824d8c1070ce5268e57782fc92f3041c45b86350d75255e19c8ad48ed3327c0eb85350ed219624a3c10308d524fe6848c9e922f1c244ca8107116e244631a866891970afc46546fd897a2d5a2efc95914ad13f615f851f0bbe1d9c27e45df995614d443181e510f20d6441681ad097a26f227ec5e70e1a1ec432c84fd06ed0e3e08388b7115e12d422088a9077e15743ef88ab0e361c7410d894309b62d0459c8b0d08ae02dc1c7802519ad065e29585490a8e172c1db4115885e1412083c107022a177c0cb46f58dea1ea2346c68d18d9177e458842f169e177c42485831221177e19d83370662203c43c888f0362045c28287a90dfe1d820cbc115020e22c40cb86fd10920cec19b8331101e21e444781b1169e045c21685050bbe24fa37ec56b032d1af633486b78bd2154a312c3c1056b18f43344197915204540838b4f032e0ef415a82bf10920cec19b8331101e21e444781170f52328c23e42b59152065c1de8107169e0ad4457844108ee12864bf84a0856b041c5a78197077a041c45884a112fe11dc21f85eb0cd61f144968379035a251c35b4197832e041c5a781150c4a188c32782b506760ccc424888f0d33128437c8773122d12863df866c856b22c440782b5057e212419b833110f2223c166811715e60ec637e86f906171d343df83b0856b22c440781b106f6203c38687110d6a1b5c3ae85050a0210a425283e307b6012c0168135026e045c063888f06620cb4424806d10f2090c0548b2503ae01fc64788b2828f0c9408689830cd901de34d869900ed045608388b1022a0ad40a3830b09e2069421685050bbe189a216cbfd0ead051e0838b4f020e22c421689bb0942312c28288af0362051a250c11513761284457848709ff15a445444a18eb2136c4dd8107116211042508c491152124c4078bdf01b62e8441643d38bd619aa15ac9bb020e22c427583d3056a1af43ab42b58a0a13fc0d884a705691af631f8b8c8d47181c19143d389d610bc58988a90eae124c243880f115e06c4629430b822a26ec08388b1061622a4249880f169e06c41e9863d149e1f143e1892d0eba14142ef837687a706c43ef88a511561c541e985050ec224b4568869d0bc30b0c1bd43d38fbe22944558b1307821c24568430b8ad204520aecbd10cd904560cb89bb0c42041c18588b10fbe22944558957022a06940d881ad0366203c249848b115222bc217844109421784341869d0d2a1af41e9815d0e29178615889a30cd91286259838f189610d64d8845682bb18fc25384ff0eae086c2508a71017605721e9c441085e18f452787bd0f861f0426d87230eea17942f082bf07a6116c00d805a822b25e42178435085a22a42498487101e22bc58987090eae2b4428084a708821f7c45288ab14f61f0c3e087bf0e9a1d445ba8a71111e043408a89c70c7a1494351855515ff0b2c57f4b13932a29ea51cc63d14712b7e22084768bc3179415f8849071a0e4c45985e50bc20aec2d28b5b10c52b661e6855315af250c38d4ad185620de24fec43513f92a8e086815493fb06cc1618c150a0926ee0cb8107061618bc2ae89fd109216344dd49fd820e28344fe4a398c7e271a506c2bf17a127f65a7866c9377244445449798cda27342824975854e094a488c8b1169e29ec1df87c30f821d343a884770e4f17bc2a9461d81f611b401681528c371344235454f87561c9a1e0c43517510c2e45887e10c1a0f0430d861d111e2d3c53d87c50f821bfc3a88917109222c453d87c50dfe1f0c3a68973101e1f043ba875112220c2c186854f08ee17bc2208553115e15a42af88a911660ea4588454f843a0efc2a788a900d60f8c12d8429054e1792185c5ed0be217cc166830b178e21e42aa83bf0abe22a4459806b04120f8c51380b304b925ce08b8af30be611e24a3c4e310591b660f28bf28b3f31b43848503843626541d8c3b108f1065e08388b1032e212428186d9115210bc4a3862b0b1222cc2cf880f129622bc1c9844112ae27f22cfc59f0576218c5c28107116206c436c88a9085e167c15d886306be0efc41680d309da259e28287570ec2086c4bb84770be60bda4abc107169d251e2cf82bb10c6065c424833b101e0cdc43c8331111e0b3408388b10362045c1af882d01a625d409846d98a06065c42481071162163452586290c56251c40784870662255c43c4503832e212408388b10c1a223c5a78a7b0f8a1f0c37f874d0a0622a452586d9101e0cdc08b87a910f1140e08388b1085e15a428146d98b1a292c318880f090e2dd44574503820e22c453d87c10eea1f0c3ae8b4f0bee167c15d88630bc21694332835f094a20b40d685028b3f)) (q (ReplayFast.packedGroup 6 0x41c45b86350b1a255c2fc8af71829093e407824f1092245c08388b70c6a30541578ad50676041c45b8ab30c5e17e457bc5a50b7616cc43188b30402151a559c107156622da56ac2af127d2ace2c48c92927f21e419d8247111e041c45b863506e60dd449f8589179222ca49fc19f054e0b3431a84fd0dd20bd417b81d7018e09545db824892331efc33447b58b1218ba157c107055e22da3c4c5fb08d91da6254873f8c72195238fc6550ca61024254872a8b3b1c2427ec9951221115e186823905e9115631a82cd08ae0c3411c82f50dd2249c4ca87b108a9115e31a86f70df2253c3df84558caa110e27c8b36871f1dc426d8456855f124424587b5115d0a7e31a85b3057e2a7a127c247111e0efc2b88225020e22dc31a8b8a848f110c127887912921574306832d0c5a041c45b824710920a7c15788a9091a121c2c388b1115e22cc25a851f0ed2031c5a4873f0eea13f2157c24710920abc407838f03ae2f3a1c7c24f10f2091c42482af101e016464f838f055e203c12388490886093c43c8949020e22dc1b38103030205f422a438f849e21e464f80c7055e203c123884906b220b40d382bf15650a7e157880f048e212412788790886252408388b70b7616cc43188b306b2083c2c3882d193e22a44c481a7018e0a7a157c60d049e21e4221832d0c5a25242ae8107116e252c2498491115e22a44588441085e246445983bf071e0f341c682af0b4a16ec431820f18e624fa157c443049e21e4196860d0c5a124445884931152252c4578247109225242ae82af01ea20b415f8788855f041c45b860d049e21e4221832d0c5a124445884931152252c4578441123222cc21784b5048e21244a4855d193e083c43182b715a9091e1278879065a110c4a4858d11522ccc4598107116e16cc2ae82af115e2a843b387b10ed61a3c3b1821b0726183416e89fb018e327c12383250ca604342f583bf08f50abe2218b331166093c43c89490c1a0cb431684830b3a22c2127c24f10920cc4157424f820e22dc31a8443049e22bc4a6880f0fbe2294455871f057e22a42c189a50b7216a45704aed8e120dca570c583057e0efc6648b4f174231045af8986958b034c0d38a7795da0bf24a6c60d129929a606384a508d5281617e82f501ae204a4ddc69d0d0619ec40980c905ed26a65b382f48e3f093c45784430c1a1c7c45884830c520abc1988849020e22dc5628cb311651c7e157833110920afc199880f020e22dc12788af088618340d8837b0e16280c35988a9090e2b1431488b30aba16cc0f28a768d670afc0d8837b17c21c3a157c24f115e110c306862d0c56252c24384830aba203c45488b103620efc276871e849f26ec5708491101e110c12788b31666212453488a9020e22dc3ef88a51156016406d858312de12b425f8a0515ee1acc09981d903c61cac6218cb90b5232ac4d482ae966718341988b0d8b1218aa57bc0db00b22814359813303b2078c6044ae194d222a408387b5116d2b5657b865894d326ec08388b70926123440788b113a312d44b7424f9376041c45b85b3049e22a4249848d101e22c458684b50e7a1ec432c424f820e22dc2d984430882246412788b092330e4c2ba83c30b6614c422884b512321cfc39e89310f6214cc2f4865092df036c4b787b70f6225dc39e8afa92df036c52e8655176a17ac4b749bb8886183431489bb0666203c06d8107116e0cc44248451088618343ef88a5115627444598ac511521acc5618a69033e1d0c39e845512ee1ec42528be28d671acc35a894f0e1a2fba534c107116e1144561819f08aa1104252845893a3157408388b703ca147c54786ef126216cc29a49bb888627424d8c7670f62295a3f0c1e50a7229a465746238aee2dda221c7e111522b5459989bb11621f84454848d0c4622bc08388b70c6a26c4407860d0fbe2294455862f17aa0cc443c884901b62b842dc85a90886245c5f744438f561edc3d88995125a1cf4333844318812cce4dd88b10fc222a4246860d0aba18bc198856b1091279634e81e303b20b4c33d47e18ad2041c45b8bd11092279431188af088226c440787df114a1f8443c8b3314ae1edc3d889770e7a2a3c5da8abd05a20b4c1c9839500061b340f98ba985762692599c107116e16942dd85b310c622cc102854d0a8e0e3428e83bf19b21dc42a947e1820e22dc5e888490c4622bc31a87e1043a08bc1df8b330ab222cc3b88209129e327c32a8c67098620b2311c6230662333a311c623115226ec45884830c1a2ea43174ccf97a221224f2c55d020e22dc2c48b331165188e4dd88b1090618343118ad50c5d188e4dd88b10906041c45b83310c4621244f28951857e2542665c0c705f9279631a865514ae12942d285b313ca22ca664c44709e63412654c58d195132ae2d48caa996f0ac444989c7195718dc3294ca9890e18ba586c44101b62c324d9c9b30ca9329e4ca8b3695570dd4555813492cf00a401882588fc30cc430682dd0fc20c9238fc42f022a259c3ab875b04361c7c23e812d07a1167608388b70b6615742c688a90a3e10bc1df859c98ef1624102825498af157c29a47e193620b7408388b70c1a1f844e280c1193e080410488631166314e2e08c338c6a305652b8bfb972e1eaa3acc21d0ab117462e8875897e716343174b7385ee2dcc17e4bef8c6a) (ReplayFast.packedGroup 6 0x22d608388b480a715ac15f823e809b014c0268b489acf2bcc37f87309acb01ac1dd4d63821a067c0a8476b877e110428f8563072614dc3b1876b04361c8c347847b079e116c086804b018e054a6b0c5f916f534c60308d311511357e1dd8d5d81f2356e10383069ab3122c003860d0bf603ec030833b1aaf18745f281288153054405480709aab17e42c38a189aa7006c3524d518bfa0cdc1834d4f875211b250ec06b02ae0f8c50e81529a9b10bc2b483cc8d271a4c3d34d49844a35226a5c08500ce04a40aa4397872e07bc29b4d498ae20c42666c5fb1999351e67d887e9a8b33ec46e4215842a2bca3f0c5b30fc1350e2b48727877e086c4a1872708f535062fc85469a7f0e3406d89fa881f162c1d68065081e153269ec2e90f21017e101805e950f162c5434d3b8b16151253ec3a90b1629f24afc10101de1e1a28ec51d0bde257c2a449c59a56271269cc0ab00de096269bc2e504620dac1904d358eba0452699c1eb0b6e315a67dc5690a7d2c3e2c489cf161a082467d85f9005215242a38465161d00a6004802912ce34c612e829b046929165228baa9937326c3de4bbb8ac62eea218c4310a09286e2b1851f14350e461c8839712550f5627683d4833b0c940ce83209a330d3c68c497583ae25d2697c44d1a5a18241834d2d83ee081c1c44d2395060ecc691852909c2134c0054d199a32194a208c46d08d610441dc4d2b808a011c19240ed85c603b41834d2984aa02ac1644d2783ae0c1a692ccff08f52ae61738ab89a472a0c0808c978c0a11ba3b7cc9708f50f7e3b785e280cb01941d683de9a4316ec52b4d1f8852012c1ef4d1d80ca082c12e440f881e10f22e8c1ad096e17424f5c48d13d5310631a85b31881346e1048a189a3318ec0834d178882345606a84c314c1344e1c689fa9a1f0d445c981069a1b19045cf8d0985aa30b267ac44109da33d410e81469a0b0aec4364d01857621c24d8c5b31362334267acb6d0ee633c63df8a7a99c311ac23480f1070933462d98c578a3e315a2e8c5d10a01333e4e48234998b13b465cc4b7139932be3178caf0c5532ce2dd8860995f12343394c9b929e2892185c4ed16da1ddc3b9830a99270aec4044c678b1a01ac12e4c4383660d0c0e48293126d2b0e0d88ac2959305440148154815709540558258927f0384069881a91a712f44d94327906e234a18fc327063d1f7e3b987bf0eee1d341e9c3d308ed14fe1df84ed0a7e17a42f78bc68ecb326c30a473f91e217142e58b8e8c6f191c3258c6e8c2f21840ef88468b5b18dc2d686528a4707ac57285f10eca185a290c5210a4512c6258873e8e2f07ac2e0893f05e919de33b8717073d1d963b28534848f041c45a8247115e1584070851f0fbe229445586130f4a25dc17e81dd03de2b225dec1a716312cb625b8b2c848f091c0f781dd0a3e041c45a87df114a22ac2b08ac98c261e944968ac906e5091e5de8247020e15cc45a4c09865e048c0aa4be582ae064c0a94bbd977a0f0c28f8107116a1f7c45282f505fa0b4416980dd0cee1c5c2b98451020e22d4309879b140614dc29a8407073d091e48d879b048d283e2358469018e0e3450782fc977b2ef408388b5115215e428f82470f4a1e6c4bb8a0305ea0bf429b80c701c2034c1c688af101e091c3cd894f0f4a24b45f2899d11612f962428471094a135c52e88b697a326545354bbd820e22d4454857918b6147c08388b50af207bc0ee87df114a22ac564c6130f321e944a1892d12ee0dd40d081a912f21a0c33f8813127525e614a85548af717c42bd494783ba07bc409867b1277033417b45df92761862127c2f50be214da123c1070c2622d2097cc9708ed041e6048107116e18d45e88849025e16244598bfb12f104be0978107116e18d4564824f0fbe229445582470e121eac1b98c6d01320dd432a8947034610245f24247848e223c0978ac900962f44424893d177a0a9c1b9870b1236310c10e825903ae177c58188788bbf2f4442481070bbe22da621c247111e093c08b8312977b091c4478ac900962f444248107116e097412d821d0f4e21e42efc20904022ef2097c247111e041c45b86351592012c5e88849049e194c3d5893d18860a9c12d821d0bbe04bc1894c43820e22dc54fc635153d16c631b85b10ca52b2608388b7159216741b94c418abe245a5f2c4ad196d2ef643185c111652b265de824f048e223c08b82bb10c62b2443c8359105a069c5554bbd97ca251e45788b11812120c5de862f0bf6091c447824f115e22c408388b70c6a120c5f78879172e093c08388b70e121eac1ba8655034e12944a3882c9813091c4478bd11092093c08388b7066e21e45f7c2cd0c6a2edc5794be5849e06c4123888f17c7045c5554893858616e44494be18b66177a5e7c221043e24da534c2f714d219525bbc38d00960f82188c117077e2ddc23d85f30bde0c44662855696ef1d3c3a586ff0ea20c442f88556923325fc48c4b67889a27025a4c2d90d392bde2f9847a939b19ac4e6850095ab045c1df8b409567040c4e049cb8f7a280c29940d98482272c18940cb8196036433d4957895a271a49fc5ed0ca5245e5f28668849f091c447824f1196212222bc2cd125a25dc37f845706e51b5607b8470855f253c36a424f849e22a44078493020e22dc157859d127d0abe12788a9101e)))) (q (q (q (ReplayFast.packedGroup 6 0x235c26385871a7e0f6a036c09111061a1440c87b3009a1084212806d055e23a433788f5057e26f44b7819f11ca120c6cd42af8d0a206427682bf03622574280406d8f6601b447685b7127221aa036c685046e108c04484210e7a1d6c4748cfb055e01b446b475b8122220c3428819009a08dc45e87eb083219bc47a86350b5216e457088d712de161c6e588e48e7b024444186851032013439e88e90cde120c47a896f11c91cf634288190122220c67d84ed11ae121c47284411af61cf43ad81b10a011a1634284930922235c67d88e8927316cc1af88f48d0b0ccc30680911106013449c88f50cde18bc474855d055e1a1447649398c9e1ecc0268421084a19cc0de8da1094a25445ab42af8b0e0aba3d9c7b31b2e23d23f7c4a516ad1ece02683eb07e60fd4193866f11d214660d68626812301341f983f507d60afc04888f506ba19bc1a8832711d222b40d6899e812315ac15f8091009a1fbc1f983f507d60a7c4768519069e0d34193886b0b76269c4c48819123e239426187b30cb1247e07e8339091626dc4ff89b903fe084c328c44d071114665e288ac89cb110427685d0892f15ac15b81c18b762692048c60d030101360c0804d057e3774441809101121084212860d065a252416e862d0aba125c40c81c10a3223a4683848d0a2e235c272805906a224e228cc3eb07e60fd402683271bba220c15f84971032069c306832d0c5a25242ae837b0e161c3426d86b50dae2fb402c88d7090e2d4c47244978c1a0cb431683eb07e60fd41938abf129a124c47488e511ae06b425b842f12ba141a026cddd110601344e9818191962262026c04d11d20afc0c0889909da125c40c897b0e1224f410d8972892f124c157ccfb11ad060602688e91bba220c4a4855d0302124c46b835d06b210bc47a886b0c6a2be20c0cddd11060b744a4832d009a23a448f804d11d220640d88ddd110625242ae82bf11ae125c02c8103193e075c56d404d9bba220c0c0833910320cb444c804d091a352446b404d822e0afc45e84190842109428c8511033e13641bc88e50e121c3449e821b0d6a0c4c5798b75026a088427a804c830337744418421084a06040de8819055e235c246817f0a210abe6f080590b06067c15f817d1a4e2b6a0c0cddd110610842128b590a2e123424884dd11ae206447a8de1094a0d640c0834f10d60c1c45685bb03ae18ec32882af19ed378616e8d491131247e306848711ca33d42c388ec80db0f6c48f83ad00d9377e0cf807e9bbb183c15f872f10d6365c47a89d516ab0d5445a472f95322d52342c2bf06e61c3c3ba870d0dae1c2c501891b0e12265445e87eb083207945928c1105ea0bf42f88a6b05a20b4c00d853509d61a142da872e9273024c048836f06420dcc10e89389bb70b7419583069bb304841924dd783be0bf26eac2a706e5374e25e8b3a9ba30b541864dcf89ae14426e6ca031541372e21180890842121c1ed891f075601b26e4c06b123d371e15c89c69b8b024c16e82e10469370e19882549b8303fc383493383ca1b644998a789b6b0d5c6da4dbf925a242a4cdc52b1335174e0fc81f50ba536f615285d89b7736ec4438db310dd36ee6a38dbb177e36da6ddc2bb1b6d36e64378db799f621a26a2cd4511fd299e1668d3303d6299a6dac34f06a6223443a82bb177e241c29581f90b12151c2a484130baa09dc10e822f1282228a5dfc5b71a66157c5df499b83f2266a6d9cd330ece1e0c6d8c55f1b5f16dc15d85e29b5b067469b80949b5722242d98c57977e315a6d4c8f901b6207a6d3c9f3125d1b1e49e8312836b1b1c0da4da5934226ba6d1c7bd0cd136862488512990b3214067867a94eb29d45c24a5194a20bf2549c613059a2a4a6cfc9050b6624226cec4f30cd5366e26c85129b3326546c84d978b3a26ba6cac2bf10892ad60fe85cf1569364e15f88569b2318d45274d8f945e15d442c4d898b8e36226c6c8dd169622526c5c90319f62382313c2bf0c4d36262e780149b0f215c67d884e9b0b293c44e49b190b226c442e4d838ad6157c42c4a2f8aee160c46e49db81a6069c4ed405780ae28ba6c0c91b129e297417b4d7f81ba204a6bec487121935ee06d84589af30ecc3dd4921924228926bbc2cf123935d60f286c89ae712e432c45bf8c6a16b452b86550b7e12a44e34d71897a06b46b7c4ed139935b6261844114c135ae0ce832103aa0a841b7464d87420fe41fb864c9ad3078c0ec867e8d8b1b140da4d1d99820c32648c1fb041a1e52552ca6b1549189630285448837106c31247258ad21c9262acc4718a92d3e1bf8c9085830b045a7411f801a047a57ac00f15e921f6007887c961f0cdc58742778a5a09da66dc4b50c6a19545c687aa85b70df416d4cb7858632da1e3c569078d08f6306823c98ab107c62a4c91883e32425a7c583169d167e276859e809b00ec026439186fa0e421e0c41b07812f3e01f8bce96bf107c5af411f865e047a207c20b081d28b62af8a2c8cef0df433b41978012065a664c63f19912bd60088af4997b0e0465e4aa78ad2336a43ec32f10f9281e6958a06950f2a1c5534d1b8b16346a587cb33161d2bae2af8aea80bf0b1c02f4aa18ac62a82032c58b00c933362c58d1c98cf0cec633427785d609da64cc48519992e3e0818c9896ff22b45bf4b4991e22e3a31bc6490c6d) (ReplayFast.packedGroup 6 0x53407980e70f21294e02f82c714a61e4236ac4e30da929fe26a8b48948317342a54a3b8a96173c2e38b49099a29fa51bc22f146d01e61058079006d282604381c280d301a45044a35834a310a516c069012928260dd8156940f0afc3a249738eea25ca4fcc0611592054c383803104a526f60b983449373129425e846b01ee20fa4dbc94f16ad269e0d68bf693370d7c5cd887292e71c3c4d749698b8a152a49ac4df11d923d622881d304f523c6118809491db004c0058015002d23a61d983af07f6004c00a838491cb0eac23848d785ce34f245ec045008e0c7a456caa111fd17262e48c1c91330aec4bd4883984a14d243eca35183921ae26b83fe90a72d1c556884288bf181422f854a906f18142d285468c4b0ea43128d7c8007000c6d64819800636223f5c0031a45002e001800a8027000c009411f8006047a3adc00310f9005600180148e0f000c50446eb80062902366c003140d133e00184ce8bab000c4b4409580060252212c93505e9108e06d8ace884311a4019846a8833134426f8b4887ff11a42358a2b19850fd615d86eb17690fce05680b304b50fae1a288b487af0eb41c243b7875211c21c7c8fb107e138c48443278a020ffc282427b91fa210427084d318dd074e27184d109be0c9a044c2e50649000e00188f101121852001c00311ea1084212827b11d219bc0e988e50906373a0e9c38f04f623a40e9881908460cc419b88991872220a1c7c27b11d20e3c0e98819000623d4337862b13d6183446b8899077e15a456a874f0e961bfc3a88af30be2154a1c7c1d31032000c47a84230b12163447688d7145a2a9c41b80db1745074e00188f50cde108c2108425067612440e98a290a22235c2c484a509ae0efc47688e515d20e4c220838e876313b41d8427b99f6235c0e98819046b06c460c8a7a83e30cc451d41d3884616342498dc882bb2c4c3cc40ff892202fe337862c8113022444180bf18f222b205fc00306a223d2049c3bf1a990226044800311ea1e944968093106e242c1af886a8127000c47a8375033e069c0d6881911d2121426b8b6e81131e944bb892d000623d4472890b10d60d541af88ad106e03844ad404d83661782001c635011223b42d986530f6e24b4001890b10d5000e07f889902ba0d34456863b05aa022447685b30ca61eac3808343068a1ec43b3827f05e2013445e87eb0a3e157c66885330f1a009c0e480bf00061b340f840898832108c0ae820901fe2264044864f0b120cdc6a086350cd20fd43e2834d051a1bfc45683f318ed02263278423011210642c480ff02ba09ec1048337005218bc1fa809304b20524657806e8127108c2c483370c5e0824014809307d608d40e9899b0a920a34232825d07ae0eda1fac4230b12024c1fa83eb0baa34a44cd8234883323c42b38419115a23c42b386130f4a24b40ae837305760d344354423809a214a20cc0ff1132184c3cd894f0f4a24b43cc8701117a1fac20c863b05aa061c492875b0ca909ee07f889902ba22f43f5841904f622b431d82d5084623b438388f10ace257630989250f321e943cd85b912731c04496894f068a0dcc0c38655093a32da383c04d10a608242c48337060e181c17082e31b8a2a1c383442384f624e445643f3843a374213dc63502ba0b7c026885304f623b41a6820910d60c1c2dd8337151623c213dc15d069a314c43540ff84f60134429815d0652193c07f855d0ace15a44788caf11ad03fe0ae83f507e60fac07f8b7f069a0704435427b87ea0fcc1f580ff16fe0574306834d11e221ac2b381c18576070207fc0ff0c1a31ec478410993f21efa07fc15d05ba01344298329127223b41048307012603fc2ae810906b209ec1178d2882130134429815d065224e447682dd04120c1c07f84230c9e0d044ae83f307ea0fac1938367134e1c1c1178108884701344298423084201942b488d681ff193c0ae8341127223b416e804d10a60ca41048307018e18d41f983f507d603fc117827b064e269c383810512e5269e063863502ba03c44b9cd6d11c909ee0768dc081ff257416e804d10a60ca4104830701260fd4192810d018225cc1ac80ff04f62da4383497390320b7402688530652082418380c707e60fd41f5832706ce069c08489670b122ac4478410985ba0134429832904120c1c0448707021214ac0ea8d1b051601bc129495d85ba0134429832904120c1c07c80f501d20d9c383822f0a560754192828b12a304ec12949398c6a16cc52286528f670efc23b475b868a0dcc24e88928e7b0ac44dd415d8c6a057460c866882bb220c31a8c3302ba145e5fd8b5682bb12940cf88bd0fd6106428b81a509f212a4449815c8a2f16ec435804d10a616cc47682050b4a18d4210842511d22dbc28b88f11b42162424188190a9a23941c6866919b21ef2342c63517f5145e3278421084a183c3388517094a2cea262c1c7126d0f6e2dc8d72809b0afc02688f1055f316459e41818b72131432c40919afe0bf2026c181009a13b43428c03103101b615f895d0229013603686851032013445e87eb083223a433788f50c6a0afc048848d0906235c4728583097e2b842d489a481230244441804d11d219bc47a82bf094a1ecc0b788bd0fd6108c20c8421084a144c0cf837b0e121c2c4ca84db129e32ac52b84090b6623b43338ae109e6)) (q (ReplayFast.packedGroup 6 0x122c47b802b120618d40c28c9f018e03d46b6883a830b015c01589030c6a01b45a2849311b60efc24588f70c1a0cac16e8185098620ec3968141042e04340908b410e8e253c51288ff042607fc00b42178c1a2e4a0c2c1d708820efc42b85710c1a195410b87ab11fe086c0ff8b41021a33f2015c05710ae01b45a2835b10de0acc307860d06a222d4320835d1076124c46d83bf0ae2122c47b802b095e13041198c9f027a175c65f82a306de06145d089170b560b046454233877e18345d587c30e9a2d0408685d7046632fa015cb450c1e01b41a888b500ae122c47b8441092600ac063845917a61ce2015c85711b615c43068c9f03ae085c47f821303fe005c09085d7197e0a8c01542178a3e0e4c10b8536968b015c42b806d120215bc30c87990f4a26544968b9d1222240a02bc06d00ae384442d84930916213c42a84ed08820efc23b897f0f7e2e7c45a83511a45015e03680570926122c71e84930c1e2d142768cb919b623844208749877e06b425b874915bd32e61a788b5173e336c3e188e10e9a0efc56f4b938bae32fc1518d88968b124c307835d06a222d432084ed173e1f0c3a68adf1c3622ae0d68cb880af01b47208b9300ae27a471d88de80af13b430a87990f4a1e6c3d1821b132a24b44a787230eba389c70b82ad19ca391c2448b4500ae22ac0d68e0d12ca21d41a68de4915713b459b884080af2e7c1a78359116e22ac4548de30c6a2cec32983bf0b62170c2548057138d391e59b88fc97270d747238b931c69391e723835b06a238642448b450c322b7656e8799056626546f14e4786ba0d443434e1990da15bc70c46878c2a1a1c6f54e419c82390e7088dac9c8301b41ae8e111c6720fc5c9c1ad1725388e06385d080db388c03688871202215c199860d0926122c46d88f7077e15c472089031c66390a722c5250d3e368a719c85714c238cc41d4a6189862982720c9011c82390e45a8d9313a9390642b849311b615c41df848b11ee0ccc42b860d1c6238fe1aa886e9c6738c41a9886e80db388c036888b0926351a036ce2300da38ca5eec2e501122f741914e318566077c7188b9a9c6738cc4f48e390916215471ec8d91c7715c429f4e3993d238de67d88de9c6736b42498cfb1afd38c6384870d04361b5c5a0823f021a0874044406d9c4601b442d84931b0d01b67118e311c6627a471a806d091638ba036c1ad13d2237c276806c9c6b20fc24588389c6738cc2498d3c9c6732bc41f4afb9236136c57d4d3d99f634f2718ce2306ae2e52717ccfb11b109c613885a29c47388c7088e2d920638ae30a84fd0f3138a627a837306ea0af436246e18dc21852221c44316ad389e1bf838109da11da712c6150f3226546c888fc9c47384444388e7118a1fd442b86150f4a24b44bb8e23107603346fc8dfb855a37ea711c8870c2a1e9449687990e02215c3fa88e7025605bc6fb8357116137de32082cf06ea0ab46fb4e219736215a70fc1ad163138760ae86189c370efc4194e1985662b7270bc03d008211f26e7cdcf1091385634386149c2718545fe87989c23057430a4a2d808628b2707c5cd18e52e761ad8b9c91a706b44694e0d85660dea015c32b05ba0c8c1a8802b06dd382e1a6837306ea0acc0d68826805700ac1834d239a4621726c4c0f506560b741918d89029938265cd872c9c0f0b3c320837512b638160b883449c071e643084e018f3218526ffc4ed043626545388b9f021a022443c4dfd816e1a92558c023156110c62f68a4e835706ac21841d98c2a1e944bb85f30892247417a81e303b21a926fdc375034206a43414df99ad20242066c2d3019a24726fbc18706e637d604f86c49be7317c42b40bd970a047405e891c95bf13b456f4df1932a086c1bf83d49bdf18543d2892d0f3226544ce8dea9bdb0aec389409181220bd26f5cb9f105937a60d686789b9f373c30a4de78c2a1e944968799132a379459d844388860dd26f2cb9f116d372e4468d998c2a36643cc4dc98c2a1e643d28995125a25dc6e58de3155237226f1cb9f10c5378643f88790b0a377630c8dcf97b21e626e5cb9f109131c663886149b932e6c431473b94f21cec4ad4c958c6a32525c9c35b06a221cc45a82b3172537162288494805702140ca814d005601c26c4c0f5069e0c1c1b7802b1b1137061ae8dad99b6242221ac4ed0882336c42088e1120e06b425b8393086a14026b8c6351ae1366e2768b9f130229c26c4c08500e135fe66d88e09af713b46614d738c6a35b269fcd3f11f9352627681ad00d934fe65788409a7b32bc4194d29995e20f2693c855104a32be2768cae9a47336c42a4c0393e629e25aec4410f7a1f0c26d874d16b905060a08c0299a333445cd4d1b9b321c22621c88b11f6336c6214d07916a33de5ed899c99a31c243858995123629ac4b14cc3911623ec657c44116d12e565ca88b482cb0b94090816498b321cc5fcc2b317f1298607086350dda17cc5304c4392120d7c1ab8873116a30960ef8ba714f1052e0a58c0383761b325d1c1f7040e1e425bfc307040e104204ec0f1020a0e8202dc3cf013a016a5b7c1eb10dd2da607085d0946b0dcc1ba8a3505e902e605c8a3496b3137c570c00b002a2b825a9c58518b92d1e2e3854a95f30ecc108854a946308145184ae180261e4a567c2b106e52ac605c86a4955b) (ReplayFast.packedGroup 6 0x3d407c813d142e1e5c1d087850c6622aa0b5c48b0926327c1048e2f05ba124c306832f02d5085e64d8b9e814f0064306802b065e029c09e8a170916124c10b82c181e6039c16d4217876a113a053c0a70032122c24982c11c5d05ae67a8d4482970cbc0a6831b029606dc10b8232814f006401580a702d6122c24983f1089f21fc442882909da1d221f8c48b09260ed669e8e2e82d70cbc30682e906460c94118800d000e122c249831b0d5a02540a6836d02c2091412580c50c0a10fc5bd8107092605ac1678d4682d719042768b9f0f7a1f0c34f874d0a3e11dc1df88dc814f00ac19780190c1a285c245816b076a01840b5802b065e00643068a1709160c240a680a706920c7c19182310c0e0b2c1da81070c82067c24584930256180c05785af0a3e13b45cf87bd0f861a7c3a6875d0882385c626888511b2156c41c40af961a162412e80af0ce628c41644349832a28241b740a780560cbc0a6816b0032183450b848b05ca34ac19186cd0e0e029c1a483b58f0e1e5c65787848693122c2498603006e09742c483b507de0fc4227852f0692182a301c48b0926082c1018dbb0b5f222469488f882d70064015860d0286041c1978a170916124c0b580610f2e1ca424acb9f053b0efc3e1874d15bd05ae015832f0032183450b8143020e0c6c249814d033e05040db860304660dbc10b8317053a1574310858904a635140b582db99f61ca20b5c51f03ae190410184ed173e27343de84a51406220c1b141638462094a0a1c32f06360b94526816306da34ac04a401980560cbc00c814305ba05ac090813d040e0c1a0b5c14305ba0064480802b065e05ac03582db01d203e41038017045e282c50b82590bf215740ea8611068e0e763cc8bd311610b6e00c802b028605ac24488f7088224041e187f511ce0cbc64e81d704020824103886f11fe02d42b086110f321e6c4ca8a03129e2de450a8a25080e16bc1ce890306a222c43208d9d05b5081e0fb8207002d05ae16e8901065e236c2b68495077e03f418381d703ee0804103820910de005c47f89df0c221e643cd89431406253c5dd8a15144a08741c68903063e0d741a88a8502d5103e07480f9002d050e00c89010056221c30a879904362654556810d024204f40a183870e4e122447b8a7109ea103c41d8d8981c23622207c6150f3226542078dc5975622c2207c32f081e15742b088ff146e01e400b440f82de18543d2892d0f321fd4473832f0256103c00b875b10de25e61ba8373013e0aa4362440f82de250c4bc4079875a01e420749798fea239c1ba8373054e027c66686c511fe147c4bc4727920218543cc88db0ada1c9a556c9010c2a1e644ca8aad018e3626660891c854703cc1514d6d8eb634d6485886e92eb25d41b94aad920218543d2892d065e34d40358aac8d5b0c6c3564d35920218543d187230f4a25dc496879912861c043fa88e7065e236c24a856d077e23c441d80cd07a613cc27a89e906ea0dcc0cf81a9029a012c1e883cf07fa009c508855712f233f60e388ba95630cbc52687f700c2019c00b809506da282a4f4c6150f3226546608ae487a726541e948f188a21fdc3fa88c5025605bc0b288b10c820b3c53c834512b60d0c0e48ab08a7f008c35242a381ce005a0e8c2dd065e0a8c18381f7040e1e5a00cc0190056074429f89e909da370441f89990eae26545cf88b506a236b229fc2dd065e237c24a80fd060e082448285630a7d074600c88f109da12240e889e69973210448385d10412031c18341d18f321e8c4ca875d197207446f58b9f133222ba0e8c35d03a132e63cd894f069e0d4465c88fd0dfa20e265cc7a30eba266466d884091e313b4015801905e2125416e832f01fa0c1c65c86110f32086c4ca88f100321e641a8879f932a086c59b879f11c132e62b6856113d90f4e10d83d298330184079831b029a1ab60db8094803300647088e3882cb0cbc07b831b149a05940b1836d0129156e0d684ed077e19045cf82cf0f8a1f0c3e0892d0e0a1d343ae875106ee0d1423e84770356056c05d85ef023a1ab435082950ab52cbe0d68c19077e0f540d68b2f0e9d0d2e4ca866683a32cdc6f241098ada04220b1c2e5065e0c6c50588bd063e08cc19181b702c617dc0a6834b06a601841fc81d099171e64609c21b132a19ac2f584788173008c16786410f321e94380892d068a0dd405c8372973b26743434b93833e2c625a2c87f15c70efc2b681090c221e6410d83d491e319ac32088f0955b2a040a648f191521e7e1df83d48baf0efc1e744af87121e7a18dc0670376053200cce4300320b0608684ed14e225fc67842a389da29c45a18614803300ac6e2806b08a20cbc00c8e11111623bc3fe84ed0882330c41f82a3029a031c1ab88b50c820b3c5cf8d9b0f8a1ef44bb870509b61a7c17d834515c6304c62480bb004e2842151c7ff00d60cbc0dd81b70466025418d8707149a096c45a858b0c820b3c5cf890500af1ef428f869e803300ac6e2806b08a20cbc70888ef0ffa13b42208cc3107e0a8c16582e905ce0b9446b88b5003203cc3208b9f1b36015c3e287bd0966129c382869f068a02ec50842a3865e0c940a0822f155908ce45e88f1063d085e172831706de0a7412d41858bd21552036cd350f85015e3c888b500c219040a6819f139900ae0368057168a))) (q (q (ReplayFast.packedGroup 6 0xb741a881070c8218cc2c384ed149e1f143e1892d0eba1a8c0d6837713320afc42a46a38d4620e2319c0b5048a0d44083835d0c8213b452787c30e9a1d742d381ad1332141421788d88b4f20e470d8ade848b02d4122894d0ce602d41228633108a1f3c425860d066626d42ae83091b0e161c42c851f0e4e041c32082cf173e1f143de87c10e0a280c34f8751068634cc2248b6d052e072c11586cf0dba19ec13381ef0b4d1c9e05a860d066626d46c3858710b22c4c3b18d330dfb0d5442146bd83ca2f02357c35510bd16be1ba87090e16265448d85ae8c67283453d42cb99f620ca122c007016a0914199860d164d091605a8007048a183419988550c5e361c220858710b2147c67a82cb05ca041c3208c2e848b001c05a860d066618bc34382e506ae18cc17286af107209143e28a7a8d5f13b4306844116d234f42c386a399ea20f2343cbc5020d18ce4428d4719ea161c44446218dfa156e3db8141925a25dc0a043df93e60bf21a5c7a507be0d2a227c7a50c2502e63d2897701710fc65cf887886971e944bb8829105a20bc3e588350173256c05c8a7884bb0d3443a424592ee24b447187f11182050205ac0b51be624020ecc6350c2605865cb8798828337ec6fc82d3127502d60b080b5172a216a05ac161016a050407b86871bd2373a0a0c1611bce058405a84510282001c0ec82dd06ba0c1c1ad81d70d4621244128641173e13b40d689cd0f7a04242528a03109e11c41c68a5e83b309742ad4161816a058406380fd01ee076447788cd0ffa216c445883f035a188448484bd0dfa36043db870b12ee0dec1568ce50c65076605a816101ee113c0b080b501fa03dc2b786190f4a24b44ce83f11051058605a8141000e058427681d9121209141a7834d107e21cc25e834b0c0716ec32c434b8c6a0d2a122c63509da0914221c8d3107d091642d863509da09140cf835310e6261c706424590b6054408686031b210766003816110b602d422883510885058605a8245081e05841a7834d0ade18643d287a3125a1d7427681d9035a2594706887482c3058459e87a5125a26740eccd99108105866e58b3d0f32086c2768e171c4e05bc228812b02c204340ec4245848a0d5c22740b5816a1a267088dad11f502d605a86890d5e216c445835d1c651abe2ad835d06b61abc42a8e1910711abe3518849104a19040d68cc48d4715bc30a8add0d0d1a261a8888b06a222144228b3d09da1e8c3ae899908630d5c41440b58862384447788cd0ffa216c05a88fa88630bc42188e1f1af510c670882ef86ae20fa0a0c43110b62e540a0843111f60cac42d82ef01ee20fc0d686211ae22422319c2fd05ee0af44f246219116031c5fc835510e5180e27687bd0f86280c4a7874d16ae1294238838d0bea2414532851f0aca14da2fac3a91372237c21f83bf08fd0bbe0a08431000e17d448488fb0656222c276885b166e1ef4501894f16ae1294238838d0c06147c2b282ee8c0723ec48283a91c6d17d621881410656216c003844386ae20fc0d689930e121c2c38889951236280c3ae84ed11f6222c22185710aca237c2fa89048887110c47d4407880e19da2fac3a908e22a14236873f08be075c2d7ca6b05e9110e0d684ed165e140446f84a508e20e341d4890514ca290a218c4310656110c2adc84510f215bc6ee44438862156c2078b3d0f36253c3d2892d0f3226542218de48ab710c40a0825d9b9e15bc59e87990f4a265449689770db62e74095816f0a5e3094452825c8a5f0d7c6f14431848a10c4227ce1f10490d2e1a587aa886309141ab840f9b3221721f8cb3d0f4a25dc0638799132a10c417b43df925a26720ecc1d908f1097615981df12c6090c17e82d105a600ec6a9424582ba2cf20b0c00706a615bc59e87a5125a1b6c12282b303be38340b08242848b2cf43cc89951b2221d20b0c19f0ef902d605a88b48297077c5d382fc828313b41958451028238440a4ccc3107d05061958451023b3844621885a816b2e7c3e2892d12ee0dd41568ce50e7502be6018374814f250c4ca86bc80572b5c1e7401983ea094c16282c70129001e015832f00321834249848b014e236c47b8141142e001c65f821d015e103c64f40af83ae082447f851f0ac60e4c4a28a1a800f00ac19780190c1a029c0a08a17091623dc220849311b60efc46288e7061204ac4438007018e052415181430ad2332455388ff015e02d408540af92ce00c4019821d04ba15342ac82a70b4a0f7a003c0190916029c47b802b065e18340a08a170882124c46d83bf0fee231447383090256001c41d80e1028615a46648aa711fe02bc00b80b5816a0ba4192821d0ab21dc43bb87730fbe136c3a687bf09ea31245a08669023a18f435740af865e01840a6860d1512082c118825d015e1c1c35141438882162409e88ff0ee20e4c34441418926236c1df848b11ee04345a0874b12fe1d443df85690d7904f62c48aeb11fd001e00c848b014e23dc220849311b61fdc306802b065e0c6c0a1800705d205041928323029a0874118824b048a02541b681611162031432082cf0c0a2dec47f851f027a286a0a1c02b065e00643068a170916029c47b84410926236c00b814300c222c40a58641059e162447f816b8a3e2bac09ec7510be9029e00c802b014e13b40b5832f0c1a0b74695848b01d2) (ReplayFast.packedGroup 6 0x1ed41c38161149616345888a1d00660eea0b0c3b5019b01e405a8007019a0184033806b02c201ac0338061065e183433a87b5136a03dc10684110496094409086050c120e240018d6a82c3001c05a832f00f2183433a8165021a048c0b0809482cb18341978a1705820544366814985d20b6a066c007016a0cbc03c860d0cea03344a680f7041a2f940ab810d0ce606ec0ba8095087e34dc08384ed13062e7a066c007016a0cbc03c860d17e6001c05a8079065e183433a80cd024604343da8165012a06ec0ab84ed018e0cbc160815b045e00643a7897f1b6e25dc3df8d4503d605220b2c60d02c334dc08384ed173e1f0c3a6815a819b0cbc31983870c1a054c50b80f3070a2c4416040a3865e02f203cc0a3120201e471640a182c2185203cc0a3110e01e441d89010fea239c05a832f000e18543cc879b132a280c05088f7070e033446d806b07a623fc5d58d331c7e22c2066c6150f461c8c3cc8943019a15b41df849513d213cc0b2804b079e0f441fe802719ad05961df856d0c2a1e94496879904360594086847b0be62adc671837482cb1e944968a8102a9028630a8799132a362203cc0a3000e02d40b78901110e1fd4473812b0c2a1e643d28701043624b44bb807906be23c40ba886f021a10fc23c84f512f101e600380b50146240444387f70142059403c88fe82cb01ac17d81230c2a1e944bb87f7065e059406382a305fa08bc00c8b6e82cb01ac19786150f4a24b405eca8102ad028600380b50146240444388f702ca13d422086150f461c8c3d2892d0f32086c0b783090256236c2b683bf08f6043417d804b07a20dd405e80a10d5606d217dc7f7065e054c0aa80c70546067c0dd81b717ee282c04a836b1161059630a87a5125a1e6410d832f092a29c446d810d00d6054c0aa80c70546067c5fb8d6d1161028e05180b5000e3844484863509da110c4848165021a336c47d80f709da18d419782fb0bf626e45ab89b30f56067c10d815708fa01ac1df88de85f724240b2810d19b623ec07b84ed065e0bec0ab806b11be0efc23e89811b210bee48481650246043466d88fb01ee13b431a87ff065e067c0dd89b3012a129469b8471116a2e7c3de87c3129e1d3452b85f51b3d059666d88fb0ffe08346c881650bf61ef445a89b9129e287a106c0f7065e054c0a8831b00c21b343048cbb08d9052653582fa814702d41978007014617ec10683d71c221ffc44584ed029233ec46f806b06920484091831d0a9e1e4400c8424869301ac19789f10c3a05543c88a0b069212ae3ad84259b6621ca1ebc20d070e02d40038e11120a13b40a48cfb11be0f5603583d38752162c1f042639c360f4a10cc1f904a5083605185fb000e05d41068e11111623ec28f844106ae1c9a106c387016a0cbc003820d00d618cc70887ff120a162c1f08a3707ad083600380a30bf608340bac0f71639056e538847d077e2362051c42501461b3c44540a3800e02d4197842507aa01ac10c86a30cea1b3c41f8733021a048409181ad09da147c3fe88cd11de1cec1238641059e2e7c4e687c50f7a1f0c25d84ab125a25dc382869f0eba0ddc1a28a6d089214140ad81750526028c4e382fb0d3a098c0f7867a8e7734dc04a830b162608743b18a531a6621ca399c06b065e285c0a989f101f61e42367c15d13dd1a8e276814909da18543cc821b1c3e20e4538810d0a5f2e4c0aa42a586920c7a10cc0b507aa01ac2128531065e19d400386330d4603dc27186d506be01a45f2815708d622fc4b083ab074a02540cf860908960e841188d370dd600546b5870705420a940eb82190b4615742d286d5071a14e43b1876d132a24b4565852e8d470cbc03586330d46222c442856109da18443cc821b1bfe29c41178231021a30643c346a38d4623ec28f84410d9e1c9e45a8641059e30b45cf46cf865e0b9467a46a3865e01ac31986150f32086c4ca84ed173e0d5c4578a71021a285c0a980f3114d0f5635183d486970d2c30a46a39c6e18543cc899506ae13b45cf88a9077e0f4a212c0b5065e19d4003842507aa0e1c34d89051c3e20f234dc06b065e162c51b83e307c20eb45098cbb0242055405886cc87ab38dc30a87990f4a086c4ca892d07aa267470d4425816a0cbc33a8007084a01e4708890480f30cbc03586330b1628dc50980f3070e01e233ac045008e022c04688bd01120dba319c12101ce054a212c42509ff241457188dc892b18541df83d30f3110960038675041a03dc27186d508d622fc22586650b8a23a2106c35707b21854106879917b213fa1ecc8df11f6125445a420d99f6237c6ee88a8833b29e437489270e021c346fb40b5833a02d43068333000e2c9a0cec19d10ae02d43068333000e18bc106835d00e220ec47b83511162190415f855d0fea239c5d589170f8a1f0c3e0892d0e9a1d443ba83770bca06a40d0840107b20f0c2c3843711fe1ccc5b682230d350f663fa88c511b611041df84771742154c2928b5e841b06741068886848b17b42f48424841b215c15f8bc511620d54397886e833b02d43068333000e18b40ce867283f70d3410681fb08221134326419d816a001c122863300e30d74306833305ba34ac5ea80fd19f20d44183847108d600d42268389039e0674190836f0692021c0ab83d900e118ce05a860d0666001c122835d17aa)) (q (ReplayFast.packedGroup 6 0xc7442587cf108e215442d84b70c2a1e643d287a3127a2654496875d06f22664487850709e2106c14a8d1c863b04740d683d7063a23ea221c8fb1116103e07083d99b4e0dd21ebcde9023b0474708883e823b1a241ae811c861b07fc1098790803b007402e4161800e0b6a06fc0df091612240b0885712022d4c46d41ab89a224d20b0c0df091612242288161000e0f5c1ec885110961f3c423885b109e13b40d687650c2a17b43cc87a50f4624f410d892d0eba0c34277837903560c9c14a8a3887b3037c245848902c211441eb81ad1a9219e446f43d79c6a2094419815d82ba2d9206fc00701be22744658856849724f45a8420d83520de206fc16101be215441284b7035a08342498d27109e2114276824b139a21741ddc64106370d44083420d835a2c6442d40df82c2001c06f8493041a0eec18d82a3933a0a8c38843bb835a226c18ec4b709da14043b0892d13250836249882b041a20ca0e1c95916ad037e0b0831d1c2223bc46688fb107e12dc0d684ed088226644e687570ec217b449e821b125a1744277837901be0af40e143b5807a00fc189431d800e228444d882b0c2a1e8c151c75d1721058600381610916122418e889d10ae240446d8585054618621cec359110d0c760b0848b063a0e74207885a873b122c7088909069328346c8431d82c2122c1ae831d10b60d5c6e7431d82c2122c244835706be0c746e48de0863b0d5c45a8bdb133500be01783b882c305bc0038161113a215c6858887069e3824458870905aa231a151c7a5125a0a8c22b8886854705bc704416182c2124c1518d8685f708743e282a58dfe1e9a151c161000e124c0bd82fb05460a9447e8d910f8a24b45cd835910d90a961068d7e85470a941518884854b0a9443f824b11190a9666d82a511c10bee0bd849306ba0bea18dc20d11b10bee27682fb196a21fa187c03d07622a72185ccdb114505ee24981d082c305841858e1102f623ea185c00705b6384444582fb96a21be467842db9c222282160c4090a710a961df8b5119462b7a151c8fd08ae1f146c8428b86ae041a125c4ed096a2d746c8420d89da32d20e8ccfb1129070e186830f02322f3a0bdc34f06ba0d6445a890910e619045cd84b512a505260a4816189da384c42d4149800e384405a4143927a2654552413d842607fc3af40b591962282025c023038e1a92019c2d105a61a92003c007016a0cbc019813b0096183459487b517aa18b43398d4506b6050c47b88db10de04f42db8771140622b20a1c60d1c5e0b7467a413b85ba0cbc06680790369012e01982dd016a0cbc0038161009603360358061008603f418381f704121944208404b816a0584033803305ba0cbc00381430bf6012c0748121018a05440c8817b0385012e035804b0276074415184ff09da158424a80cc827701ac16e832f04120c1c09d814912022ac41ce89e6828702d40b0806700660b741978007028603a409082078d9a05420a1c0b502c201ac0258033040e050c0e8c90111ee236c47f8561077e0e4c30883cf0e421e820a1c06b00ce018402182dd065e050c1ec8791045e000a0a1c4ed0286125446c4143888213b419784950e52050c50b810d03a1081e035806100860b741978209060e04ec0518cbf0716092c5bd416180660b7405a832f000e01e40b081b581fa054c1838d5d008a07dc696838508d9058600380b5065e00cc03c82dd02c206d42fc83871aba08342ae858b054a005c47f8901040e08bc12981d513ce0a9c14587a110de1dd433142a5870e0cbc16e8d5d041a157403c8e1d054713b416e832f174623ec6e0883f060e1104711420d865e01e41f083bb065e263c51b83ad008e0e120dac161000e02d4197803300f20b7433a83870d3606d447f8901040e159c30887990f42250c4ca877516da2eac10e88b104a6000c15382c70bc616dc43741b589da06d410682639c2223ea106c2dd065e33d20dac2dd065e241447c85670882279c0a38799043a05964a189950aaa17a43334161800e02d4197803300f20b740a4890111ee236c103856d08820efc1838611018e03d407c87991076005c10d8d73045e11ec481810d06a20a940aa414999f6237c2b380cc8287031c07a85d11065033627688df11b218443cc87a3132a1d745cf899911520d3c13140a3845e2ae42958d6b068e075203cc0e90242054a019c007016a01e4197860d0cea1ed41848033118a1fd444388ff0146012c033806b11b6033447b89b5049604f43b987bf175622c41728002819b0efc2b1812b08820e4c3b583cf03ba07bc38d871d0436136c5a0847708b6063c05b8a748147001c05a807900660cbc30687b511fe028c4a689b51952236c339813d1b761dcc3df8bab06aa22c2051c32f0c1a23dc0518bf311b5028e197860d0c5e04f40a18779018e24b40514033806602d419780790c1a001c5f98d46806702d419780790c1a19d400387b500660184033806b019a26d4125825102920484091813b012a104469b86050c1235ac1c44149942e052419240cd816a00cc03581608067033405a832f00f2183433a80070f6a00cc6548d4502ca04340908123036a33ec1858dbb0e52087400c41b5865e18343da8ca91a8a0594091810d01f6055c0e1830b1b76087402f4165865e054c50b80eb01f60b6a019c0cd016a0cbc03c860d000e) (ReplayFast.packedGroup 6 0x12e166830f0c2a24743cc87a5127a37c449689770f4e1ea44ce8b03016e012a034c69d0d06251c04840578102015c0348e2511f60a8c034805711fa020471288fb028622146c887bd129e35c441c835910da289412588f8828701a4003889b00ae23f446087f1025604f61668d711b221f144bb86ff028501a6040806900ae0a8c0348057027a336c185808102be2232125c673161d057e22084ed11c223cc468824b020e379432082d51b3634343e28b5d0232046c38284b7094e29b41a2859902be1b0c5e1424b888213b419d834f05be10d42988cb8827b015c034830b0496336c69f810706a604f2185c00706150a8e3398a4a827b21d4479880111a204f2034ce4300af015c151806886970d5c1af8107069334144ea42a389da0a8c1ab835f020e21b415ccb9f1b7e1f120ccc19913390a8e2fa8838853b01ac2c68b1107c61034145c43d010e02cc66783f280af0a8c02b4263857606ee2db891680af015c040806906760ae41c38263037620a41a887f3057633ec0838d0f1066366c0cf806b154506ee19d835d06ae0a74083806b0b1a2c446cd83e3021a103421e81bb02a9098e125828b04c50ae624982b9053a0d741a88deb0f861d342d3429d905221fc1ab829d07e10af62ba85b7085e2e2215cc2cd061e092c083835706aa20d4417813d104d092e166830f0495098e1c3833b063a34f4086806b0b1a2c440aa83e30162103421e424b89da110418e8b9f088a343408c87c5070624b44bb870512b6038c12542398e12242a0bdc5750a6501a6131806901cf0d741a880e71a0e20fa073c35106ba37ba034c26700ae01a41af8355069605ec41f406981ce12dc11c88ef119a1ff4439883f06ae22d43208b8d00d108e630a8b190f3213e45fe40e7859a08e418e811b1c22039c43942679c22222a073c7fd119a23bc07340698dd21c244978ce5019e01a2125c641146908e606783d683c729e43dc8b9e82f706b42214149883e19b209ec31d02360464073cb1300d31ba4384892f16060dcc07181db05720aa449b4057800e04f402b887706a2078c083806905760d6c43040698c8206b42c2837680af04f404080071136015c430817b057632bc4158069177e227a034c33b0b120e1c0e8806b144e06ec03480e71a9503ce105814880af001c44d8057195e20aa02bc007010204f419d817b043e227c44d864f047203cc3c78db5020e19041678d850882015a079c33b00c203cc5f2812902a508e6003808106760d5c07381070c8236142768d9b0f8604343ae815302a201ac0cf81151129087e3da85890b9a08146a0413d800e226c10f800711422cb409e841b1055087e43b81e3035a12dc1a8888f0c8235ba0f1c35d105504f6450889711221f6c09e8614829307e43c7413d8f4a24b46728799132a0dcc1ba82a905721a0c34e813d096613e451c866a827b1e6c26d87a512ee1bcc0718c851026076c17a412f8b762a7a08ec63508ad02060408857000e232c44e40df8ae20efc09740a58c12113409e830681030204052885d01be35c441240df800e020442380a510ba052408e845101be04ac0b78d910f8a24b44bb86ff03c60d3c08389d706ea04340cf847c83c71f3c4258845059a050e17a87a90f4e24bc0e381190a7d02060528149023a037c003808103c6087c0a18239133a20a407e83391b22382c3e281070dfe275c6b18374847322344208cf71c16041a10fc8a31ae220aa0f1c081014a04740a480df000e078c10f8d1b01be05240528081000e04740f18b9b047217440834239869e0d4c42f421f911a13b41a782250976041a0f1c7db1122225c3ee88a310ee18d419c8d850f8a1ef4496894f17360dcc67282ad10c20af457785bf113d020600380a50102078c10f824b0e11087e4ce84551081078e3ed8891112e228c310882a810304740b780a502921144003812b06920b3404087090e1624f448d83b50f521e9c10f8239059a0bd449781e31bf908e64688635183d0206166816f1736115440088f30a3213b40838de50c8212ec156837506e633943e2821f047206cc4bb86ff0e0a0bf435080810f520d0c1a280b70d821b7c0af83e704cd11561b9845506e914661a9851886930d24451451997360dcc1ba845510e902960038519023a052406f80a5108a0d440838cf71841029627680a5104a17d65ff899c814b211c16680f70daa138c1ab81070c822e7c3e2892d0dfe1c141ba87a9068a067c0868159029e060c01680a50be70d7c03dc41500f5174611284ed0975146628c84ed0d31050e38484ed028514660a480070a321a1a2c2c709132a361228cc4ed180206b41ab882a89e3161c52d43b19b32228a18ec3b10f51047608e8007063a211c42a84f1035a103c4228d2309da215425b81ad07762732278c31d1a4613b427844ff947219a2278c31d104a13c41ae884489e30c7442a8007108e0b343e7884b10a219b43e287bd0f8624b437f874d0eba1e9c1148375034a06cc2208adf1896154451c869e89df0b3449e878d0f4e08a451c431d8a320c7225dc6411ba2261433544b5830a19a218ec4ed0639115e22b84958f8a19a223ec0f50672054218ec6990639111620e84a115bd0c76003889b105613b4003831d088a0d7443b444599a2106e1af886087af1114598431d914612d459b89b70f790476003811d035a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12c15c881d07ce0d7c1d843e790de0f5c083835707610f5e61e89270e1a242a1d8cbe906ea1c243858995123633045da43a58e16246c54c8bb4871f16340f842b985720e060d880db06ea1a3438485ed17190ae615c804b06be0d54402880f127e269a187c99d06171c24385899505b7246c160ccc105ed0a8e4d782bf05450ae60258809195e20141ab82b9101d0ad654c82f6854b14a42a342a38e16246c54c82f4816f012c05b881b11ee0a5447d40b7816e012c1518e2d12010a8e15189d1052a2422151c821192a208a14ecbd10e1102de05b804b104223ec48081b1184e22d414e84b705dd0a7602580b71042240447d80db15f61c2c63640b7809602dc40e88f70c2a1e944968977187a22c41ab822597d20dd205cc5eb0c7a315205bc04b0c2a1e943cd892d0d22136c05b8173044a012c59682950172201214ac6150f4a092e4968c6c81731854025881701710896636881a817302e41ab880e832f065c2658753056a1a020cbc63f09d619aa0b9c38106fa230455e881082c3101416040b7807a1fc421187c6813f33942d88dc706e501ee01187a9016e01ea048c0fb13c1014e112805280f70dcc1ba87a7013e0a54262404b800e020402587f70122240c0cb8161110e03f419a8d2f1c562404245824b08d60e1c03d4161832e012c04889030c6a001c44e8081059a05cc480848b09fa1ba43d58a690bf60582145c5db14ad065e0258091120618d447b8197110e2fec5ab8a57098616ec39642678c0e0c1a0dac0090369098e5b88a6c832f02040258007113a0244481819711ed087e1538c66832f1fd446288e7046e04ac09ec441019b18d416686ed1c8a2e5c37487090f562c0c49780cd14ae2d5c01180cf095a12fc3648a11038e0a9439840cd86ea25e40c48c3b130a1ea2048c04b0102001c09e8197110e0cd4066890109160e1c048824b01cd0336003804b113a02040cb888706a222c416a813d066a03f410f824b019a055c0a9819f021a270a125c3350fee03f469782e305c2005c0308d56843f0d6c437848911b60216042890a832f04f402580070fea23144738081032e122c19d83870122236c2b483bf014e1ba4384890b10de087c47f8aeb00d21dcc41d87bf06ae3712034c37306ea2b3c04f81a100d1065e0258901000e22740b9c2cd0c2a1e643d2893d125a25dc3d487a70232046c48e837306ea2c0c0118295013e33f209ec04b000e02040b9813d070e099c46d85690496221c1a8819711620d6c47f864104c621ba125c007009623dc44e87f511ce04ac166824b04a222c2133c33b053909463208bab13aa1f1416182b1125a25dc382837505ee061c06e424b8096001c44e82cd11ee1fd446288e706ae20ec070840f05ee06a40d086e90de2249c4ca868f0e1a19a456781e38bd6312451c4173809605cc44381db86a222c41ad81b710dd065e19d85890412065c0da8017039b0b8c074830682ff19040b54173800e012c0b9817f116105ce44e82cd11ee110432081cd107603842078b3105ee05cc5b541cd836e0d7c43741b7857627520dac589067634c20bfc0070096227416688f7027a110424988db0fea231447383571076038413c840f16620bdc08c811b0352130437486f1124e24f4347870d0f4e116c1b98295072a22ec51c81cd0f1905d62948968827b012c47b89010c2a1e644ca813d110e0d446e2413d8096001c44e86150f3224f43fa88e702560b343d487a70c2a1e94496837306ea247414a809f0312037607086c480f704f40a140578896186a025c0570102001c03d804b01fa0cd406e848b070e05842fe85fb028604f423541618ce62b9a09eca4b00d6163450e817f02ad037609e80dc82bf08244ff413d827a35c46cc883f1b220d3c1ac87c50f7a22d4439892d0e0a253c16a8373180e295a09ece11121103761d888a08097015c040800700960e1c06e80911a8d037602b804b010201ec1c3800701ba04f46b880910676122c33982cb15ce18c407b85fb1ab21624208413d870e0cec245809109da066418e879f1082043438480f71502054206ec08100ae01ec025848b000e04f45738a4b0bf6037209ec07b0ce5037627688a30c6a234c41580f708d612945ab879f0f55012e03d8057000e0374228812b05b6012c46687fd027a2422025c4510256012a06ecdcb111501ee02b8081000e01ec06e848b06760e1c0488d4701fa039c2fe860915ce198423540e781fa03340da844d0285037607380dc82870c1c1048b7e81bb01ec13340858e1a263455d406d80da2e7a03dc0570102001c03d8387012207441668085059606b44ce86930e121c2c388803f127a265448d875d0f5213b452781190c7a18fc2d7892f038e03744ca81491be20c9c49540858676122c07b81750daa138c0a1844d018604a404281b717ca060c03085f282870cec24580f702ea138c51f81510c0a18242fd844d008601840cf86ad136a12bc1ba822d04a20754384825f04e61c04536810681230cec245806b0b1a2c441f183a5051501ee0488161059a015c22880810256012c276831d021a17d43278451107e0e3c07b86d506be0d5c45a8641173e1f14496870506ea0d140cf8159029e060c030806700f50246095805708a2058402582cd061e23340cc8e35063a04641ab835f116a21cc5cf81e303d2076c3e286a51699) (ReplayFast.packedGroup 6 0x2c8a164c635059230521c0c94f19560e020e1c0f50c1a028c15f89d5020e365c2fa888d01b6070c18d88e10ae2335442041c38386241a2fac8f3100215ac306810f0a02241c65288e100b22fd4392431b891a161c317425d869a0d3c41340f58c1a028c27b80f504ba201c42287cf10a22174248862f0aba07044218251020e29841a9882484a30b3c128425d863603d430680a31b2e208c40088d111e6223424882bf0ad618bc4ea8587020e23841df8e3110ea09740a085f386a6210212ec3bf0ad61d3c3bc878b0d6e09722b8c353029621d218dc31b094f217423ec63505db0bb460a431b81ea183433a80a31b2e208c44689070922079415f8bc1020e0b94140876b11c2123c1b58321043a0ae65b686d30c450a0606381c383ca233a07ac0a301ea327c0e18ca5041e0a0442e884f10860b242b48ba8850303d464f81c3042607fc30682811b2e1e545e2812117ba041a0e1c0f5193e075c0e189b081eb028c15c80f5194a238442782bf0ad6275408389a5069a16ec43440f581ea070e6c18d97120e0afc4ea81c3021e041a15cc0f5050215c418d847d057e129c15c431b857e0c6a07ac80710ba03d441285db8c6a2fec4b5428190460afc2b58bc5101e0a044d245d190460a7c40f453f92ce34e2164c6350b76210c1ac834d104a041c522896a85371634594806b0bfa0e1c6af4029892208242c487b50052319c6a0838700d6263c14d83e3051a10e41644235892208d42fe8d5d08a20e1c22085d1112a238446e853f0a3e19046848baa8ba316346b24235817e2ca44704029841216243da8235005235422dfca250b8216c63d88767154116be6d785b71b9a1e0211ac2090b1208d22d3c06702ad0fae2f48cac817719a43e287c30f821c143a687511682154c2ac810d0be2284410e80bb01120faa2ccc9430a3e2eec57f878c8b0b1644317448f891e17540a88157024628b22a0c60d09221ed229fc351115114662db8c0a8a0315940e144eb91ba20cc512835910d1139641e835910e112de4398359107d0ae633687c30e9a0ae2253c63f0c7a17ac2f488f311a2028c18484e7077e13d405385530a821c2439c8777085210ac1bb874d0e2a067c23d86a91b422e142528b0488fb18340518491017e23cc46888010cd21f0c3e0874d0ea21dd412ec2bf077e0ae427a8ba104b9115e1bf83830aa50c6e31a86690f821dd4051849117aa15742f284290f861d343de894f0f8a24b431a80a30caa0ddc252819f1b42139c15cc4410f65076e5a18b40828f028c337860d017e123440a83bf088225242ae880705ba205c40887c7057e029c3bf82b9064a051c08684f503b62d04111874b0ea2097215cc3bf043a15643b987bf17560d444074281869a16ec404425d877e15a466485e50bc6154c20084330a4a271a0edc56903b508d66b087b483b70efc5a08cff0ab1070e0f08456822722f43758067037e055a087c35104b9028e11a8451016e221c05181db1205028e11a804b103a114405b8887063621bc46287f511ce043c44e80a30571043e11a8451016e221c025881d03860d3c458816f0c6a231447382d505021c24385893d0e02253c4eb8113068a1954329810f093a12fc2cb4281846a114405b8887009620740e1834f11620b5418d886f06e60a0437b8af2850318d4381894f14da0a0432940a3846a11f442b8451016e221c19b804b103a070c0b7831b10de0b7430684a70e16253c51288ff0412028c6448c9e894f114405b8235110e012c40e831b1a690ae6480861516761e943cd84bf095a24b44a7837306ea0aa40d182b888fb114405b8235110e012c40e831b10de0acc23e8c81120111f611a804b103a114405b8887063621bc11b847d12060d74272883a88fb114405b8235110e012c40e831b10de0acc0e183730e16253c2dd8d18888706bc34e431b86b60d640e18902861f1c243868995131a18545d588b48497203419b88cb100d08d62288235061e012c411824b18da1c244ca8de48497114411a80b708860c3c12584b7069e2102125c451046a0c3c02588230496114411a830f009611f4411430f88a20c6c11a804b061d110e025888d0c6a2554405431b8c6a255211ac235094e110c1ad886f0576275418d44e586a222c432081a710ae0acc4d0837089970d6c4374443894e08d422189010c2a1e94496835d135a20ea264c7a5125a26b2262c6150f4a24b471044b389922c12253c2350886129c1ae835103620dd438489951bd5129e06a84e485b30b645804135935a20fa04cc0990269124e2c485cd16b508d605b8443046a221a125c24b0ec111f60d8898a88b706c431344578b6e315a22ac3510d0d110e05b8443009620744058351020e0d7467b8804888b232c4064443809620747088820887b324c1b944358d2e1cda15cc5b11b8d02de05b82b90096206c207c8f711fa0f9e31a89a118d9070e41d8be90986070a1c0c91b1b020bdc2568c68816f0ae405b804b07ce0e0402583e701b619cc48186351b2e215c207889d084724bc20dcb970dd1103e31a8b33179223fa1f3c81d061f336c41142b98572012c1f388f7103620e4069830f10710fc64ca82c0856b1c2c48d82b487cf05bc15c88f70096206c0d888e31182193c63684ed032d0c7608b831c832f1c443ae8709132a0c9c0cb850087631c641cf42b9816e)) (q (ReplayFast.packedGroup 6 0x41c37d834d0775114e33487c106b60eee3ba8daf10d10e662c689ea8057158c015412d814619bc03f860d0662110c315855d025a21fc1ad8869057616dc1dd8916825b01fc19880a30cde1834315855d00570efc220839300562bac553812d1a4908d619d8452828f028c03f80cd08ba051c327839904691176337858d149627ac229c337101508d640a887f067608d21ccc3bf0726158c28f80a715b21c243b183730bba2a820a3c66f088618bc40a880b06b6051c404427998722252132c2cf153630f20c4c441159a1ce41df821b166a16620adc63508a502e616680b919b9033606680a302b6041c32081891112099420d8c3c84cb23ac3fc84f704a106260c48261183622320c4c0a309ee098440088f304a222320adc0cd06820e6448387f9119223ac444815b01b618d433487c50f7a24b44a78d8106e609941ba415b8c6a23ac3fc807f014613dc22886690f8a1ef43e1892d0dfe253c3a6837306ea25ac16182b10d8a062c0c487a9113e110c0ad40b9859a036c08b8af304f21bdc26d80b8888712341c7441f8346110a1ccc26110022344479888d1b6621d41a988410703038403487430f8a19a42f685eb0c7a18fc17b89270e1a0dcc1ba82c3056206844e3839909821172034c92d12ee01a2130c5b3186508ae368822a819b033403f80a304c2041c20f890711d623243fc83811755107e08386411756157c3e287bd0f8224b44a78775135a36bc35d887506b22102130c34d04c2241c14dc8711a0204ba130c34d069e09842c6848d17aa0a6c43a884111460aec5be429b8abe18d40e08d17104d033603f80a3019a041c320807f066e028c2288bab0f7a253c2d784eb083e123414d45af920e348451084e489d72eac3de894f09ba238451084ea89bb19041d2441f8d76208a066c33708a20d3420f848d0536033220fc34d069e098613088e111ba314c434426184c2210441e85bf104d09862b48261120e100e0e0887084c3051c43a863512d616cc2d841478ad216ba066c823103e314c404407f828e033432780a308a2100c42284dd025609840838c27033e069c03f4261828e028c06682610806211426e80db0cde0d5c1aa88251086069c15d83f506f617c420f860d158e0f1c42744dd8806211442887cf0cde13dc403862f108e0944083835706aa209442180e108ab369c485440386a2041c61189d484c3051c05180cd04c2100c4228455124e1c34095864f08a2118c0838c27135a067c03fc82509ba01fa231c35706aa209442188530576276a22acc3d151e041c1aa88528807028c066814706a2041c1308451080610d442382d5170204ac3278825185213746ef440386a2041c3208859091a213c1d2c66913222baa130c14701460334403885904c2041c0a380a3019a19bc317884705aa19042208c3084c319bc317884706ae20941a88845059a038417b89270e1a0d5463e4147814603343378147080604ac1308ac7160e183422a833c84c309841d2840284c303341308686886b183419680be88070334051866f028e100c5638b070c1a111419c84630c65100e06680a30d0e360c1ab82610806303c21a865186aa209a21ac1e51a21100e337881f0c5e01ce465889e80bb078415985770b6e2e6c385870d0e1e1b9436b877500e60a2412185e700ea100c02e8435086d09861a8835511123654280885e828f051c1d2826088b3041c1ab883284c3051c066845510fe36544ea8cd50862041a015caeb077e00aa0a3c0a3019a19bc0a3826108b218bc231c8cb014613dc44b87db04a2041c1ab882b01c20d540a5886088b3028c40a84450c1a160c15f881710221f1c33784f704a2041c17284590b4a178c331878a88b3191c40b88110f8e114426783570cca182c40284a5087e24fc0a0874308b1098633786510c5e3634328866f0c5e0afc13082cd06e6118c5d7870b10e2246c581892f01c20d7c3d74261913e07946328bc10eda041c130867b86aa2182328c7c71022205c40a881f16c62f0408386510eda198e0a0865386ae2012328c26106aa20220a3c0cd028e232c22a88768c67232c43b414781460334337862f10160cb40a3441f9872211a20ec441083a107c5e3462f8c1a2b02316c98513ad188e311870c8c3b1c2c0eb84db0c39189e0d18c748c471ad436b8bec83871eac3db8995125a070c59b462183de26ea30ecd130a91186e1a688428beb062c6fa459b807600fc12040f586fa23242bb87e0819b03d4066885d1196228c1968333111a0e9441144bf89b627ea1d2c2bf074a0dca066c0f50c6a365c3e7884b10a212fc42280cd08a7036c33487c50f7a24b44bb894f1b020dcc1ba8c3d04cb321c25682b10346224c161869d0dba0aec65b87150f561edc292859b12ee09941688bb4819b214442587cf0c6a028c27b88070666211c06686690f8a1ef44bb894f125e114c32a44bf90a2212c3e786350672201c33483818f8a1ef4496894f0c6a321c1b98acf06ea195465582c30346255a07ac0f50702129e42e83959196228a1c0c0f50c6a365c42387cf1096214433487c50f7a24b44bb86ff129e34844b58825055a2114164cb030f520dd4497807b831201ea156c3591085070e1568e2881eb028c30680f503861f3c425885110ba18d41648845094e0c6c4278da312de12fc06d8cd9072a0e0202ac1af00aa) (ReplayFast.packedGroup 6 0x41e01580a309ee041c46888f3121205ac30a87990f36265426d815b01b62ef405cc0b90cd1056e083815b111905ae083815b02d622320dac7990f4a24f44968977059105ae40088f30056242406ec0a309ee159c30987990f4a265449689770cd219b41b983750bda062c16182b101ba0bda0adc1070056242430a87990f4a26544968373057604f63348641021e22da083c635014200ac3fe88ef020e23340ad802b00fe21cc47787fd020e028c27b8685027a094445a413d8c6a25ac1a9883e825f06bc2f0410b8cd2147c4e541078c6a00ac2ed80a10d0a03cc690887281e720fc1ac888a817318f431f85eb096502665e288b480ff0aec097402b813201fc0158589014602e43378b33019603cc61c80a300fe00ac2c480b90cde04cc04c8b33019603cc06d886107ae0aec085810704f20d5c563882b0bf2069c4ed861d06f504ce2e684cf1461042e051802b013202e403f866f1666162406580f301b60f5c15d810706ae20ac0d383f506f617c41e340f389ee11443e38817101a0944083835706aa2014404893f08a9032e19d8a28817303cc065809900fe00ac2c480a3070e036c27b810b091a0e3c0b58173026602e4334410b91c223543f388b902b503ce04c807f046e028c27b80f306760cc441187c71022205c09e880c81e7032c051807f005602641788589070e13dc22880f3036a2004479882311c209442488a4b00d62c4408383e3075a143c0aa815701821e546da810a836b18d40da8215972e1c243d5828b06e503ce2c48387042a203444a88a30922292c035863507c619a428787c502aa055c49680c106e603cc10f42158886150440a41738c6a108a065c0cb0132036c095807f00561624228856908820efc05386b10e121ce43bf8ad312162af40b98c49071a08544798875040a153428e85a50aa6178c3b987df05860ac43df84f509fd085631a841d02b505ae45188970fb622440ad40cb813201fc065833b0662208c40685690369032e0b58309014600ac03f8589078602642288569036a208c1df8491014e1c2448580cb10e906d631a86690f8a1f0449689770dfe1d441ba892f16061ea41da8457083a01ea0b5c3c300fe00ac2c480a308a215a40b58569014600ac03f854110461f1c40888170c6a11041df8cc90d0a2f1c0538a5709ea1c24449837282d7228c40681c109222184065c7b5040a06d46b0409980fe00ac05180990cde2ccc05d80c310ee045c0658107019b18b45d540c38cde0cdc1cc8b0e817719bc2c4845d161e08d4514880a8133028c03f802b017603342c48387018605ac43d87d71102223443b887f0c6a045c24686690f8a1f0c49686910dfe1d34579831316ea0b5c11484f5013204ce3e28691022e09945bb813282d701fc0158209066e1624051816b04aa238418d85f91aa21524063838d04ca19a42f6821513f5099625f87bc84ab045c22086350cd21f143de87c3125a1bfc4a7874d06ea2b3c1da8c8716ae32ac5ba847b035e12b45a7416b9146095444a40c3870e03342c48451046a05ac132888d101621fc31a849114960c6c0358b110cd2298c2fd83e3074e0eb43e287bd0a12142c28786ff129e05540ab8d21021a030c060885f13ae0c4c2518787040a041c10e8277177109962c48451041200a4411881504ab18d418d86691a821ef42d28bde82d708d4406802910ed0336298860d0662110c2a088e110fe20544f6863515ea327c2208d15106603b465040bb817604ac1e1802b00fe03340b58147043a04b20b5c88d10ee18d448c8ad4828f162419b82091a7214fc1338a86825b15a41df8311171618d445140cd81760efc2b48cc9014e1eac384802b00fe0dd41b981a703460a9c15d80cd10f61f5c440888d1126295a066c589041209746e18107043a19045c540bb80fe08d41e1802b0b12028c22880bb077e033424880290f6a22342fc86350ad22e2c0e0821d10be2a1c1028b7a819b208c4058635041215a45c580a7043a1c246ea8254817701fc11a802b014618342a08823101618d410482dd0ad20efc5c58beb193d00ae01580a3019a19bc03f812d111202ec44f814711ba292c61c881e828f00ac09688890176227c61c8569005602ec44f80a3019a04b444488eb0ff213dc128810706ae20f41df80e1014e1ba449740bb81460334015812d1112114447587f90cde01fc307860d0662110c317862b11ba207c6d4855d199211041df80a70dd21ce45da8a8f14de31242f68027017504b601580cd06b60d4468089d5020d00ae066802b028e028c03f816b025a099460d810684cb30e40c4412d8cde13dc0968a4b11aa1f9c45c8251070211620b5c51f014619bc03f84430c5e2054220816b020e1904132416b91721f9c46a8357070220ca0a3c0cd00560e4c0a38cd90e8e05ac56a839319b21ef45d58107031336cc33d416b805603340a380db0ac601fc3068331077e2b340c483eb0e71051e051807f025a124419d84410ed607ac0a381070c820b3c0b5414786ae0d5441380e1154d04b627b87c71022205c12881070702194a065c3570d5e20a415d81a701aa2aba04cc0cb083e026434e402b819a051c03f80a3025a00ac220851f077621dc2af84530bda19045798107127a08e435744538cd2359c3e082d50eea041c6d786ae87770cdc1cc88950abe114c2f6864115e6))) (q (q (ReplayFast.packedGroup 6 0x3f43e880a515de11ac42184a50c05039e235808102ae143455f8a4b0bfa039a040c06b00c21042016c0fd0c6a122c130866910b21fec3de8d2f129e11ac23684a50cb216ec4388201060e354417082e3129600b43bd400780e200a40038237020e020407e81fb0729081e2db81e10e161c343878a030dae1dd429c82430792179a0fdc0ff0bf626fa016c50d005906ee0fd8306805b00b40ab410780e200a42458007020e18d446582bf0ad61f7448b8aef1965041e00388cb057e310444f4029817201c4003804b0176215401488f90abe098447e835106b622d44368d050a3102ee465889a80e3001c17880b910362084222880700e2208c1ae8351100a203c32080bb19ee207205dc0bb0732207c1d2881480e301c42228635100e098440f87b5041216242fe83071aaa14fc40a8087843a01e61df8569171501c622288070906121c40e881509da01c4411835d100a06b41a8806d101d01c6241881d1b2235c43de8805129e040c1ac8809144a207c10485890fd60c1c0768c8c800f02e403c808700e223ec42d813b090a001a038c08700f202e408381bb091604ec42e80e100e106ee30688fd01fe001a083c2dd0c1a34ac05c808700f2041c4a6848b123e04ec23e410790aa012c14580f984c223e2043c0790172206c41088070c1a32a440a808710460384054ccfb1039021e3068807010e1ed4130881e810f183416e8483103a2bd4054810714aa207a03cc2dd05e202e403c80f9010e23ec48480fd043e0c1c1a888b50c820acc025848509ae25b418689050aca06ea043c0b900f203e416e860d1a5608dc025862f092203fc47e80fd123e0c1c4838585091e021c10381211922084e1c0887481f302e403c881b104203e44114107820a03c43c940f981c220742b580e917aa03e467d881f0b0e205207ccb130efe36bc1ad880881d3121c67d881481c3120c21a40db8812165a054c4ed0c6a234c402834f06b2203c10b880880f3036c02580b900f202a430688fb193220fa054c07901b6012c16e80b901c203a418381ff041e084c24b84b7104e1d54436848b16cd01e606d804b046e0b7405c80f90bf6183447d856b057e03f42428cb1060e11b44828213061a0ea409080a900f103e60b780db0c9e08dc16e80b91a560384074830703fe083c109836717ba048418683a1070a1e5c24587cc81d3125c04c82371b060afc658834d10e10386025863501fa03e4074879711f612442b582bf1882125c5ea88f910da161c0ff852b069a2364188821d077e2e2a06dc0b91036208406d880506b2125c40440db8c1a18d432785d10ad60afc0e08809041e0d3464f880f020a03c45d5899f0f261f143de87c10a560c44382894f0ea208742aa85f1137a195206ac0ab00050106020803f0aad02e604d80e101b603545de80b881ab038406a809b183622d2070c0d501c221e432080a101c20eb206ac0e1020e026c06a82ef0172036c2184235846a21ca177c02b020e0bbc06ac09b034e2c6404d80d501c20eb418589ad01350eb6015888a87270d540f142419116316442d41e3834e262463f837a81c3041c07086150f4a24b40f1890b0fe502e630a879b09b6311c30a8799132a05243cd84db014613dc083864f0171078e070809b0c2a1e6c26d80d5188e1e9434881a718a224b45688799132a052409780a10cda30fc0f140cd819a22d2079c35d107d038e49e899519822bca070c02b020e0d7441f809b020e00ac1ad88730576069c1bc8709132a2eac1a888b481bb002c00a83a0819f184c3cc89950769026e070809b01ba1c24385870d0e02265448d898d01e6263430a80cf005622d43fe88cd0c820b3c4ad8a790cd60d0c1a280e303920902079c1070056185441f835d1115037606e809b01c2028c27b802b06e60b0c15881870ace00ac05184f701c2026c06e837305860ac40c3890b020e184c3cc899507260d7c0a487cb01e620b21c9c14910c61f4c079418786ea22d43fe88ef030d037604d80e1014613dc083802b06e60aec06e8e1506e60aec1588149075a0d6c43c87d701e719041c940dd81e621ca04dc0e1020e00ac177809b01b90c3e2d3809481bb041c070830f00560bbc2b386130f3226540a489430cd2037401f818487070d5c328430f820e242c12a425186e60dd44d782c3056221443e78849030f1b141c18641059e19ac5b881868483063433e40e184820c3c120837304a2159c30987990f4a26544bb80e10c261e644ca82bb020e0eb41ad83b5975621e21d6cbab10c50946083824106e60aec05184f7005622d43fe88ef10e60d6c128888a874f185463c880e872719ac1c1c3750bea0dca0fdc20f03f50e0615b8500862718f4722400385ca000a17fc1fd1c1d07ee17f81fa844f0ed4113431185ce35aa089c32f02250b5e2af8c5681cf0cd407342c987061482160c00513f1000e6958002856b15ac5d04019801e0062145c3330a8109e6244854e80f30cac03c42778b0e1892133c52b156906ae26b81aa84cb0f0c6c7402f882a00ba0c5c37306ea0b0c15886c5031619b2120c265020e00ac2b3824084cb041c01582410c261e643d28995125a25dc1b982bb04aa038607082c084ab0d44357424186a20d54445887301c208d648582bb0569087e4618872819f033c0b5c2d305ed00ee01d803f0f9e0afc0adc5810481) (ReplayFast.packedGroup 6 0x218410285470b4a295c4d287ab054e250c3ac8c7681d3223443f86350ad20efc0538b8b0e1208741b982a7057631dc42f407b800e00a405a807300f6012c02e80e90cde253408d8107109e15a41df80a70e120dd4485819f1086173449486430c8a21f208dc4d70cde2b1c2fd8d7c820f0afc465856b178a22d41aa86470c2e24a42d285cb0b8a178c5f3878b00ae25dc66540e9800e00a405a807300f6017408d885d072a200c025860d066626d415f89d5116a0b94397887501d2133426a8637020e31ba08dc007005202d4039807b009613dc02e8d970236211c27e86e90e121eac581892f06e60dd452b8b57050605e4421882506a6094208dc84b10a21f44025860d06660c6c4da884f0aba07041df884301fe212417280e9099a135460e8649020f20c42e3844d19e6117a07fc1c10c6a0b3c5d580a717161f143d5870514ae32ac5ab8345068616e424e81cb052e0fa2074c96d05ca03a408d80ff084e36f42d081070645046e4b682e501d203fc302811b0b8e09c208dc44b11d211c407d838904ce005207fc4690a7a182a074c6010c92192c073c8e908d101ee025884500f62234337894d0c6501ee4228635009621ec3eb805d057e232c2b588770c1a0ccc18d887f077e0ad403d85590aa608742f78525134a16e433480a70f861c243bf87ab0e9a0ddc2f28b57033e10cc2528b5f12da11fc086832515920b9c3c3407b8c6a250c3b9877f0f7e178c2f286670b5216e42198b5e80e702d4014805d009601ec073890700e6216419d80be80e700a405a80e7009601ec483866f129a01ca073c07b000e00a405a80e70096017408d833b017e03fc45182cd0096200446888f314ce21d408e884100d21de40748a4b15d6238208ec33b193203dc1a989c1195222d421f817f11c103a640088d111e60cec42080690ef21f14574866d077a2bac23a88e110ce16340638a1c817f19bc26b839901d202fa07fc04b06761834221867501fe23845758db30ee621d43df8bab116a34dc3ad85d5023e04743ca416189ae19bc02b8a91117e28ac2e4892882bf242c4f98b028237001c01480b501ce01ec08d804b09ee36cc0af88510f9e212c42e884306aa22d45d587c5125a01a4128415f9b6607944658bc111462d54430411b80960174306894d066619d4337858510ba079415f8bc1057222dc10e82e505020c841b5848e80f7001c01480b501ce017431a811b04c21fe446488eb02be227c0b986690f8a24b44bb86ff06ea2c0c03d87a882bf012c47588c9067608dc31a83090c1a110c0f888dd0aba0efc0e088710cd2029c5c587c50f821eac10e87050ea2295c5ab8cab0aa616e425285f10a4e25b40af88b5068a0d0c24e829704561caa0afc75b0006017c3bd411d80c203ec0ab411b8236365c42c411b800e00a405a847d005a039a083c6050c020d4c0b440e780ba22240258261111a19bc26b80e706760e6457380e98bf617dc1ff40e784c22234025866f129a032e3198844816b00a402e80b5009600ac073889b01d2041c47e811b0b12032a08dc8cb10a9041e0158635023a215419d85890f6a01fc334886d0f7a08144a78a591a8103a601580e71136230447187f1009613dc47c826111fa2d2c42a833b0732236457587790ee624b403487bf0315039e015804b0c1a0ccc07f88fd0c6a039c47c828b1b4a2152073c02b0666183402580ff04c223f2016c1e5005902d600380a58172221202ec491009500a6003805d100e00a405a8823014a039c40e802b103633ec53d88150f8a0ea449684930879039e2c4802b103619bc26b8629026617ec404890d102a0efc2b4890b0153029c38440a5800e202c02e8807005202d440f88230152203440b88110f8e029440e802189da147c166855f14f61f143de87c112ee1bfc50187510f522ba4489811b08e627f4189869f044e18fc51c81ef05f200841e085b502c20e6c20540a58a3e00ac40d80a9101a19bc26b80a50c5217ec2fb89bf08d21994063838d0b4a24bc37789310abe14ca052c58d102a36cc1d288090c820292054c60d071e0cc405f80a9102902d6014805d100e202c015881b04c2207c2c481f1101a13f4038c2cd0c6a1ba43d58b0314d2295c0eb883680bb202c0148d9710461114015881b00e2207405a82bf00ba137c26884e315c220142e28529035a0dec387877509e2281c40a405d816a01c440e802b10360afc2b589730e8a01742f140b5903e08dc5b18db317822024052c355101d01c6306802b103619bc26b86290aba01c45e2880f05ca191c332853b0b9617144be8ae080e300ac40d866f09ae207c11b8b630a3e283c30086650b4a1b64499876d101e24b44bb86e706ae0d5417e880510120acc144817706e1017640a85a504ed00b631a85770e8216cc2f88b1514ad00a6015881b090603a440e4007800e00a4410832b016a2762014c32d0672092a003c0b900e2001c47d87ff01fa012c27b8485005224241ae84d7107e25b423586091a5e0c1c1ad885b061a21cc48282b30aee0dcc103805c805301c405c800711f6012c24280fd0ffe00a442d815f04c22412014c0710172001c47d8635009612143ff829f120a2bbc43989a11735001e0388029000e00b4025848b01fa07ec401885d1a5e041c073402d809603f431a848b005a041c5fd80a4820f1ed41048d50814b)) (q (ReplayFast.packedGroup 6 0x234447986690f8a24b44bb89d5025e311439e41fb81d20364483810703d621d40fd8006844317cc10fc1a701a60f620fdc80111a223cc1a98841034e034c03483750f8a0b6c3854107800e041c6d9887506a606ec420417f843a2db207fc17f08d503a606c80e9000e365c1308217000e21640fd83310c1a23743fd88eb119218d4003812b090607c42ae83bf01fe070445a887105ca34dc10f836d1716025410e8127138a017c2268410843f0b941a98323107a04340d380d31a861ac4098421983ba07bc0f581a701a60dd4385891b129e0bdc52b85ad09620b4c364421797de227a0f3c3e717de2272080c0ef0202005a0ddc1a701a60f7c1ba40d98376223447089070aea0efc57489430ee61dfc3df8daf175621d41a688b480ab01642be80d904420dcc55580550e121c3420f893d0dae079c16c41c385662b6a0ddc2611112001c07481c310b207ec46e863502560efc0dd889f022e19a43e287c30dfe1d34103caf715e506ee19b848311ba15a43fd860d05ba2bd4201834d03760414078864c8387001c0e181fb87ce23fa0e1c8dd000e01640e181c5907a0d6414d41c3834e070c5f1889e8387120c306832d17aa157415f86231311063e2108ce0830f13644e0817f88d21084077838482f30f9c42b417390ee221c0b8c1170b3d057e0d38824823b18d454a40f98936111c23b40e9805602d607c88fc81332fbc44d40918562189a03dc4cd14fd01d601783b908260a42003c0070052222c410807b013202d403a804b090a135c0bf896d0f2203a442d87ff03ae024448281eb10e60d5445a84f711de1ff44668bab13aa1f1416182b1125a01a40c340e9911629940ef83a905fe21ca05ac09900ea075c0148821009601ec24287ff121202d442d811d01230ea42c58a190122323a05ac09900ea075c0148821000e222c025807b090a1ffc53281df02be0ea4439811313c228ea04cc0291042001c445804b00f6121405a80e909ae044c0b9852b0132216c0c788b502f2190416788a103860d7c5d5883f0f8a24b44bb870506ea0d140b8892e838700a40c788b5036e21ca0c7c0290132216c05a882100f6001c445804b01d2237c03a81d711de1ff4466835510e607a415d81c3114225041b98709127a1ea43878775132a15a405386690cda17942a885eb031e10ac21984ee8387135c1aa8873090a05cc175852b038a237c3ff88ef0ffa0cbc11781d504e617542b483bf014e1dfc2f285e3068e10a421585ab0386282a04cc029000e222c074807503be21cc1aa809881d300a4003888b121203a445a88df11de23340e5c569077e03fa0bcc0070052222c45a82cf00ea075c46b822f03aa097c0e540e98052242431a80e9094a145a074c0b50052242431a8007111601d40eb8821009601ec24281730a560bac07488a100fe21cc13681d505f619a2074c029104201ec0258485016a05cc07489090eb601fc4394173822625b43c840e9805219c4003888b12122084025807b090a23bc3fe88cd10b6057c4d780e90e1220fc4ca81bd17662cda0afc0070052222c484807b1042012c47787fd119a129426c8b570ab620fa05ac0750052001c44588ef0ffa233448281eb10e605cc1af883f06aa22d403487c5175501d60038029111601d445082cd016a057c439835506be22d45d5883f0c821f1449689770e0a0dd470282fc82bf00a4003888b00ea057c4504107916a305c53c40758052208403d804b016a135c242896d02f20cbc03a817f00d61e4408389050b1628da083c029104201ac03d80071116012c26b848512da05fc3c8822f065e041c00c8424820f06e4604407582f200a4410807b000e222c02580b509ae12144b681070226235c3c8822f03f214ac0ea825f00ea22d416781cb84c62eaa03ac02902f202d4410804b020e01ec26b848512da044c3c881f911be0efc2b488d7045e14ac0ea80a70efe1b8c12f81c5065e1ffc47787fd0eb609cc43985d505760a1c14283570bca16f42d58347107e10a450580750387144c0868cbd09ce128423f41078052241446f8107033b137445a4107805220840bc832f00f6012c05a84d7090a1ffc172819d020e0db41b585d5061d06760148905016a05e4003888b104201ec025848509ae25b407d84ab0f2105fe07d88e482f300a4003888b0546216a089c3b3022505de3bc8aea816b00a44848635000e222c0bb807b02e602d401489090c6a001c4458821009612145fd8655094a25b40bc817f116a29e427e86e882ff0cbc02584850ffe0db41b585d5012a019c0aa81570632031c07d89a30f220a9c10c4179809612144b68179065e031c07d89a30f220a9c11781f912a2282a0bccced020d05de450841b160505ce0148169921204766cf8c32822703ec2384107890a044c2fd846a816b00a44848635000e222c410804b00f6121422884f711de1ff4466885b016a2414074883f033a070c07b84d9116a295c32a8471138210241d7844b16920d4c2ca8873098e13cc66840e98c6a050424a40b58052216c4848029000e00b44454035806a0e1203dc02900e702e447d4029800e00a402e80b500e601ec19d8589070e012c51483d501d216240f88107114623842b483bf014e1c24485837310ea0a9c63b821d198e1e9a083c5890f6a17e40f88635020e2e5c03841078b1222542b483bf0382) (ReplayFast.packedGroup 6 0x236a065cd4519f61fd446288e70196221a05fc06d0152013c0378007090602fc1988115116a135c2418641026204b444a41318cde2e64320893d0df21c243df866b19a60dd2096c3a5113d045624180bf0662191c1ab814506aa10fc0708227022e045444480e7107904561df8d2515d5038643b8189113d01b6037804f0152030c003812b01c2051c10e804706a20d7445a811500da374449e8709135a070a08ac60d15ea05e2070c06f009e02a4061800706a222d407088db173e06c43e2892d06b62b2c43440e1818619041d28d4481870cdc0618483017d02a60548197009e01bc003802b0162221433780e10b12086409982cd15e621b449e823881cf069c06986f481c300ac44288f901c220e41ab819c81c3230447187f1019701a40bb40a9809e01bc05480c306a222d405c88f706ba33dc41c40a980de065c01588f906a2067202ac0b911b1013e0378007009e015445a8bc5005621546c3866f0906135c043892913aa173463f40878c02190c32280e680ab01544278357104a0efc06580a9072501561a8820700aa021c22d88da810f015404380e106ae2fa2070c2bf0b06016456d81df06aa36e2036c1d111390156323866f06ae24a41aa805510fe20cc098886880ab16942c182bf04f9013e0378007009e22d402a806d109e21fc35e88dc816302dc442406d80aa01b408a8059010e0afc4d787090e1a265436b8b9f164a23fa036c05500561904337806d108a215424184d7015e067c28a84e70cd61f1449689771216256c42180c702c102be2418bf7015e031c0b0885280db015402c806d09ae120c3378641057e02c40cf851509ce2f5a036c02b110a1af447c4055825a015442782bf00da2f2c46d406d81c20d7444a8b871065015602a806d00aa0d7402c864117d20afc1bc8b230e121c344ca86b50dae08f408b8d8480ab04b41ae80e100aa20945c1884680ab03843208a2f00b20afc62780b1034e20f43e5882f1056045c02a40b189ae120c33783790e121c344ca86b50cd604dc27380c70a2a1444548840d016210ea096c12d032d092e01588f6832f00ac46c412d8c8200ac1d288f881db13b4069899d053a1a32027c0ed06a2092c228864f009e213c43f88d51172237446d82bf03ca13b40d8897b13b6065a08ac85709da06c42168114810f1acc443404f86ae0d545f483750e121c344ca86b502923144043812d10a62164412804f10ad021e04382548497191c3378483028a17ec2c88628844f21fc46e8833022221a2076c3510056215444280ed11b10896323866f06ae24a41aa882b0b4a21840d385690576187a10cc89b016e19bc599420780562154442835706aa20e44368131834e034c5fc4111857607ac4ed404f89da034c53b82fd009e1bc437786b90eba24c40988327121e141408882c907960f2429b41c3859620ea096c265057e04b20a2c66f10d504b602c8be906f62b6c38681e50f5e1ad447f80d3158503b647c81e510aa01641ab8ac51071021e42288890afa0164043406f80de237c1df8007121218d447787fd119a16741ba8373034619a43de87c3129e1d3452b8b57081203e465b40d980fe242206ac2190375033648d8226810f07840e1406f80de362c03780d9010e02e447e84830b1207c44518007022e033405c88fd090616240f888e111460efc1038709025604b410e8147111a242c1108874810f01bc42e806f11c2160c15f83bf014e2bb2037c0d9000e021c0378145044a22d406a83e70b12227416a8bef15e6221c49e8209066e1c244d6883b0fd6040c076830705c2005a112c0d507ce04ac44e811717de221c0a38225043a1b1c3844225869e08920bcc58903e2082464f8465020a03c41c5854881b7063416786350e12307c06d414580de0514003406d90ae06c4276806c828b365c0bc40718a4a154a037c0d9010e120c0a2858903e201bc00386350cd21f143de8995125a253c038837506e6295c44a889711221f6c0d18cc9112506360d380d317ed036e16786350e121c2c38089951236253c1a28b3712b6295c50f818d093e032406d4145800e18d46d2866910a21f3c425884f0f8a1ef4496894f19920dd41b98a570346224a065c5690ad6213a037c0870906036400380cb0b1207c412588b500de21dc31a8bb7173101be241858903e204ac0a38209066e087402389ff0f6a0414078810319de17e42a48467070a0d9c14689c9028a01bc056851309ce12ec09688948497092c12f4207822e081a12fc6350cd21f14496837306ea0aec0d3825190be0d4c414424b8b12082419b82df060e33bc2d28c3283f7069c55740cb800e032c45a81c10c6a2f1433489d50f8a0aec4968843135a0d6441241c1978a2112065c1c103f6032a103c93d0436081a115c07f108507ee31a8d970cd21f1449683730576186a0e0c0870382072e6cb88448383120c5ea834d0aba365c0e0884281ab19cc599408781b2001c06a88b5010e00ac46c802b1182238c0e540d5810e00ac46c81fb0132162401586350c1a0cc42b483bf00fe2e2c436821d040a03520fdc02b03f5089e5028d6901922dca043c12b044e18d401588d9110a021c0a34227817207ee6cb885481d300ac44240d981d203644838007020e07bc0ee81fb044e22d20d7cc29034606bc60b880111a223cc4dd8acf01c61c22113c6411002)))) (q (q (q (ReplayFast.packedGroup 6 0x13c00380a900de02c40578173013202ec61a88b506ae039a05dc89d11fe045c05f884d0f510266243858d0176026205fcb03125e07ac069886f06be20ea058c00700420d4445a8c35000e01b4010835d17d20d4445a835b00de227443782bb161501be027800701520084036838f090e092c03780ae815300840278007025602a424380b10b0e02ec31486310c1a318c6aa40bb8cbe198413b40b1817e02c405d8021000e030c42c8c351b661bf445a40c3800e00b41aa8357018502fe02780a9016202ec00381b108a200841e188451112220443d8c3509da22d41ab825510520784159837b0e161c34387871114061ad43ba875d01a2243c19385770b6e3044179853881770084036800710ae23fc44381e51b262f044ed88b5016f0d5c41d40b181da0082054c06d015202be05b80e8815301b41258007004201be1a8802d986a22d2010c06d009e02e433980210b0e00b403780b1090e02661d486310c520e1c1f0824d1aa901be027806d0ce6008401680070172273c243840e805b013c010858700da19cc003812b005a0bc405b84870c6218a4306833c805b013c03686730042161c003802d090e18c4314860d1aaa0c040b9402d8172221442a894901750086036804f000e00b42c6806f016e121c0f881e711e623444008903120e0084451406f809e001c016858d00da19cc03784870c6207c419b817280df02e405a402d800e00b4036804f000e01bc2438099116a02a40e08359019502a65f48c288133360c04c816f069e02b44468889108a36540f08daa813319cc5f480bf13a60dd438489951222129a037c0b911fa23e447b88550c6a16cc54b406d809e0264337806f0056001c178812b0152161c08d8b07158e1834036834b067a20e40718133034e1c2468283788153013c24680990cde001c03780a909ae02bc2c684430c5217ec2fb89bf08d224a4063838d0b4a033445a86410262227c2af810a819b0bc461b80e0815f02a404c800700de033445a80cb06be2f140af80ae819b0d541ab84630187214c15f89db070636cc41e40a9813201bc015800711f20d2c6d9883910da06345aa409980de0bc4027809901520334061858d06c60d9410284d9143218146be40c38186013c04c806f05e202a406688030886228c00380d504420da206ac3a90b1a13643f58b1b1b6a35f40778388818718d40278099019a2fec06140cd819a241c03780a9020e07ac43a81dd03de013c22188a3000e08840d788b4819b013c0548443000e01bc13082168153013c0548587013201bc17880cd10ba035426c8d7d04ee181450c80db051e0d8a06dc3a91636031c2b840d5857e013c1d48007108226244ed870f03ae15ac3ba8c050a99033604c804f01521a14061ca5716ae169425282768153001c037802d805a241c42e81e5057e2f044ed88b510820d4c109402d800e18d405488b505da00b44d788eb01b502a605488510f9e212c42c80d5104a0d4c11540a981ea00b43fc88eb18ca1edc52b8d210b7221c405483531079026601588fd00de00ac00384f7009e030c42a84430131030e31a88c111c61fc40038c650f6e1f1452b8b57195616e405484c7093619aa054ccab131212c438580cd0e5501be037804f0152030c08d888909ae1234003855f021e110c43b813101c622d43bf8daf04a9043e0038845178a22d41aa835704aa20a46d78cdf03c5030e03780a9018603b61a8835b116a032e5e28c7f13a902a603780a9111a18d402780070196110c43b866904be1f1445a86ff1731032e03780a90396223205fc88d04c22222054c04f091a02a41d480bf06020c143c4831a817f161c2468d55191e0c0c18d40a9819602fc45a8007015221d41ac8ba5108102a6027848d000e02a459485fb15662c244d68261107902a632080a901da0afc1b9870b129e1aec27240ed855a2092065c0bf009e123413f836702062acc58d85fb071a2ca415d83730e16280c4a78d21120e21742db857703c214e205fc34f017e097441e8c53108102fe1a68007034e02fc0878be110e102fe003804f05760dec3848995017e110c48880e3114502fe15d837b0e1e1dd4385894f1a42241c42e85771b5d01be03788b5014a02fc1ad80b9069102fe003804f014a01bc45a80b9017e32945d6889a817f01bc45a8007017e02e447e883906b201fc43640bf8c8202e44d688fd11f21c2c4a786ba80df01bc1a880a4815b0974128406f80de001c0d380b911fa16741ba406f814a0d3c05c883880db1834015889a809f013c03688b500de001c056887306be2e9441f40ad80da06dc45a40a98c8230ac003406d809e01b4037835506ae20fc027888b000e034c11a407990e607ac601890a80db0d44037404f80de001c02780a9116a01e46dc835f17d2070c1ba8cf700da1c22054c3551b7201e64858709132a29ec036c8db077e15a4053404f809e02fc2c4806d015201bc003866f0906135c0998b330c52021c2fd8929137e11a42e58543019622d41b0817d0a2a146c273843b015a02cc12b821d0c8212ec03c88948197120c33785890c5217ec4df80c71666032c61b866f1666089444a40cb86ae21dc3578829022e0aec0fd40bf80da01bc00380bf019622d43208c3511b60e9447f40e781da045c18e80e7107503b643b889d01da20aa065c0cb06ae070a065c0cb0332) (ReplayFast.packedGroup 6 0x9cc0344005800a028a01ac005006901be002806e81bb001406e40ff800a03fa096c005031d03e60028d2e81df0014257409d800a0272053c00519e5025600289fe811b00141c2408b800a0e2a041c0050711014e00283ec808f00143834045800a1baa021c00513c1005e0028094801f0014007879307da0fdc1fc804b002e04b2007c007001e185201cc5ad01921c5c52e86550cb20bd407c863903ba35d2007c00f0f2a001401c87870f4a24b405c8797167612942578b8f026500e600286350f36253c3d2897701721e5c1c5838514ae169459d84a5095e031c17e81d70a962a343bd401789ee12140d580ee801f2ef4002864f01721e5c1c483f90f0a23d407f86150f320a5400b84810e5200361df856d014d00160038047000a1f6430a87e30fda00e40da400581060234045812f13c600143e480fd00a6121430a87a5125a010c0228a81029d001602386150f4a24b43cc893d01060234045800f000a00345cc8a73069e04ce4d68784825f1144097405380962c640078053000a00340d880168263083c2948b4681f3035c17c4089859a2ada036c1b50c25011e023804998f6001a023c7dd011a022c0418a730092003c0068005000e011c029806d00b20d5c4014047808a011c007800d000a001c04480430fc61fb401c804b197e0cbc09787d90fa2121407c87a502821e140de8a4881f32cf43e840599c56001a024c7dd0116020c0468a730c1a012418a80590ffe38ac4014059801e0034002805906ae1e1202cc7ff001e016402580f880b31ffc007812f00b203e65de805280b31ffc0218045090a14ba024c7dd0116020c0468a73026218343ff8133117a17ec046808b0106003c05c89e300920ca43e8856f0c321e8c39180f909b22acc5c7848108de1fa41c6805881f315bc30c87a5125a003c002800d13121e12024c00f001a00143ff812b067e0124036cbbd0f0901263ec86150f36253c3d287990106023404580b913c613dc02480430fc61fb401c816f06ae200c52b8b3b081203e43f4848107a601b43fd40f99286086c3f187ed0ada0efc07c8071098d04ce45e860d0ffe1f8c3f68039001e001400687c906560cbc3ec87d10ade184c3d281410f0a326409641318262012c3e441318fba18343ff800f000a003400b808b0106023453981b102620d546f687d4826313b43708802825f003c002800d025b02e43cb4127840a2902092c48907a9046e5de800682171e6c4a787a5125a042a051c44b08c2028a08bc4c90c25028e302844d01460e2208ac2cf0c762572036c977125a01b2048c37501220dca088c5b302f50326064816a821f1854003410b8302038a083ccab096206044e38cb70419030609c80c1024903d6304809881e715cc29140ef87f600540058013070a0e2423440ed83be08fa074c7190e69039e2688b588043183c01040e389620dcc1ba81a1196d038664b854a81b716cc2b98245124903662db82d681ab08bc00c405980b2175a068c2dd0652356a066c63b0c261e643d289390f35032e0df804a81870aa41b940b58b8e0a92058c37f06fa353445c40af89c2134c47640a98e5618e438f40a39032152a04cc3fb0026037203dc5c30cb101a611681d4809f02e40038069009e23e43f888e309ee15cc30987990f4a2654496818a80d302e405a88f911821fc4471807b10da0d6c44280070ae601a4227407b817623e203cc57300e70aec62d4053801a00143c9404f8096028c40d402d995a1e62003c021005a2284054804f10e60d6c44582cd000e2bcc49e870906be04d2027c073009e008403c8905075200b44508007015201ec268841909ae138c39f817514fa2fa40eb885b06ea1c3436b805280f701cc027802100f224141d480a901322404240807b121a11c4058844b018e222c39f814b015d0266010802d0132228205dc2bb06e61c3c3ba8db080f30084058888b005a22840038079043e20fa058c021005a22840548351116a0b541ae883f1702001a016c021016201cc054804f017621cc003812b018624041aa802c8177008405d888b000e04ac02780a900e602c4061827f120206c42768c35116a0d5c41f80d30482162c06981b10752226438687110d6a1d7409b8505070e347a05dc0070256013c01080a900e602c4061835d017620fa061c3a909ae120403d890d08e218242fd844d08961cfc2a58d3b061a00c419f8791039e049a058c021016220fc48280c3111601e6054802106ae0d7c03c88b48187008405480b101e502fe3b387831b5d02ee0108901015202ec00381a701520d441bb8bdb116902c601080a9000e069c48280b11116034c0888bf716aa21ca058c0a9004202c405dc2bb06b621ca058c0a906a222d400381a7133d02be69d885a8153008448480a912020f9c00340a980e600840278481015e0ea403d80a9111602c4439820f147502c601080a91116013c03980af1212120415d80b106e502a6027802100e602bc03d83a909021ffc00380a910e628ec10881fd03ae1e440dd844d030e20fa03dc4810c0a14a403d890c81631c2c387894f0eea16ec32c84a5121a1814226830d13562862037c3a90b1608242a48c8f0bf217fc03740af804205a2054c02101b101ce010807280db0dd41b9812f03460ac40368682813305c4003406f8a560272036ca0503ba1882010c02100da)) (q (ReplayFast.packedGroup 6 0x1e1a013c88500562214008812b1116013c0918121021a0cbc013806b0b1628dc1c38787041601940c68258804f21fc2b683bf03b61842008c0a500220cbc50580270f0e0ba407589df06461834445805d046603140c8887902d62e7c084887e80bb019c065814c804f0cbc03080fb02a61224245887f15c6222a008c011062e08c40528189000e00441178231065e1e1c068806101f60db4013814c802304ac11b801106d621e40528b9f08a2001c3df898d070e04244f7817080230174008878705d202940c4c0eb13be066c00b836f0196047a008c32f0022285c306888b014a03441b6801700ce032c0aa848916890346197887906de2e7c0ca810901a201ac4fa405d865e0b04030805d014a222c07d814d008e0654065825b002e15741b5818b10f102ce033815f02a9019666680b300c905e63d28977125a1e643808e0682cf08bc173832f1a6e09cc2fc85fb03aa07e4040415986da005a062c2e9149a059c00b80c506da17ec19140558ace0344641886902f221fc30987990e02015417480eb0242277c0ac832f031222a408f80cb02cd06263208c6082cf059c526801682f30cbc10081cc82c70b140b140d18ace183c19780b911b2063c394806101f6034443f86130f321e844ca8775175622a40cb80cb02f2000c2fc81890416080c46e8db310d106261298259054e163c2f183b315f905e610e8231031205e20cbc14d02ae043409984ed1825063e2b386130f321e944ca892d175622a43ad890b10d10636118801683173774099418989da05920c3c3bf0ada028c701417d91fa03ec3ca417b82be05e60a7801682ef11340414175826604bc4b641198892046423c4173891224320b8c8851016211443f8125111105ae035848902ad009e0658016804b009c01282fc80470b3c3cc87a50e0224b44bb834306e60dd453c895b01920a4c0e4816b004619fa074c56d15760efc01640978a3e025c2b9860f0b6e1e643cd87a11286280c3ba8b790a66179c0eb81ed01d20f141e18bbb0b1e08740554149832a05220b7c92316550526150801681a71c6406940a9829202a2036c14900d900e60a48038816f052405b409182920242085c1490215041e0a4810681c7052407140cd829203320b5c1490c4d027e0a4809e82d3052451c4141829205020b0c149072101de0a48076824f05244e340f182921c52073c1490d39034e0a4872a810f052434140538292224a007c007001e191c05c803198f622ba007c6450c8617fc474816901a6157404386430c8a23a4323860103ae00c400784df08de014c00380e7109221141678ae481cf003c26f86430c8a23a4018860108de039c029c1ff01e2014a073c00f09be034c2ae86430c8a23a4300846f0c321e944bb892d018e075c17e800f09be190c32288e90c0211bc0188b9b10be0bfc029895f01d620a44d6880a801f190c32288e90062004c00a800e81a7190c32288e90bfe19742a240318c8a190c30080310016137c23740878c86191447485ff024e034c043858b10d2191c0db88a8810f034c321864511d218042ff85450a922a0c2e5865b0ba60824009808708de1ca45f880c7090e0582069c6430c8a23a42ff80d30a8a152454185cb0ba6039a069c6430c8a23a42ff80d302d3152c2e58013002a002c00740d38b12190c322820b03f20824069816909be039e009800e81a71574321864702d6137c67581d30832039c63582cf01a62ada0b5c55d0c86191447486470c0211bc00380cf018e075c5284169810e33ec09941618c8a191c6738d770e7d04fe15585e4818304fc06083068293001c70a8148816f16cc05b404b8a26012a0afc1bf0095053e0dc804a829714340254147899a012a0a2c439009504e626a804a826f13640254135837a012a099c485009504be26b804a822b120402541118576185459d87130f3213e4653404387521224021404b8096364c42b8021055e2402080c2c7058a005a057c9250bda2ada014c60f0051012e025812e81170ba46ec404b815e23fc099804b0042240447388c50fea04041e180390116221a01cc5730b6602e44f780db124a1e943cd81ef03ba17a44bb8a03129e14cc0648039080a19da080c021120202bc47f85730266012c47387f511b618643d2879b12ee280c4a7808b110e036c0648cab151a07742f4863907220442045c359011502be09980b911ee008404580af022a0e72057c08b040a0ea42c58549016a181429580af020211ba08ac901011604541a988b0822b012c46d857f11ce23143fa811482672fa40108b19120104b616e8329060d03a61fe839f01d210da05bc5730c2624943cd85e91406253c29985350cb206043f2802709860ec204ec92116c1022e099800680f30e1c09240578a56022a025c007120602dc44384cb098a012c48180b7110e132c02b807911fd015e05b88870412207402b855d120602dc443835b06ba21bc578883a80af183c40e80b911ee027448180b7110e152450c8a330a8e0ebc46d849910de1714476857f0576015c0818be913ed027648180b7110e17e42ff86050c0e14a4295809d035604b423783a9093102de01080b7120504ce641886e81e716dc079412f8096207205bc90113ce1e644ca812f00962eac40e88b101a602da097c9e70f4a25dc1f8879881db0adc07640a38436250c3b7406985d6) (ReplayFast.packedGroup 6 0xdca018c031115e02cc47e40f7835a1c4a018c0070c1e0d0401840e3889604cc0a3846a81c3030c06640dd89a60342018c03111f5036e010888a81b301fc44640a3877e028a06bc0f701a103560c080e281a7122409d40d181a620b4010883f01a202cc715884081a7008463d883e8047190401140d18576340c010868b107d031629680c50b45032605c88f8808703242a340038086000a066caf90005032e13f8d04800b0014001409d813a000a05ac0b50005006600c80028193206400140a7814e000a062c26f0005030e2e38002817f0d7c00140b78b9e000a059c355000502b61a680028157080400140a586a6000a04fc359000502561048094813b14b435f409b8a5a08b413a81d4812f2cf40a087a480bb1e943cd897714060172046c08d08d901a606380888087083c07e83a900861f34098878900d2152a021c60504f2010a048c35b0005023e2d28b3e809f083c0014035806a33940278a5680fb001c03e8e2b104501f6003808f10161854048800306aa0d7c03e40919906001a047c00706a20e9a045c6110f4a24b41ad890b000501f64028179101d01ee010861511150026004887680eb1604003406f83fa000a034cd4f076e1824226844b082e0372033c615006a1e943cd892d129e030c04f84b900f5011656780450e1101961be80d30745018e0d281b301cd01861df8b3880bf113409440538756041423640358c7212a43d64003800e000c01a404f80a60dca022c943127a244c1148914803b00740ad40038092218c00182548073009c2b38006804f18ec16a89250b72033200bc0fd066a05aa001c00310c2001c43287d30ace01b2008c63b0c2a1e6c008894f12e100463cd894f0f4a25dc53c895b143e075c06384a501c1000e0038c5f000e009c3e9800310120044438801710d215e45b087a50f3625dc501894f007221d42d680c90d76036c2d985e90c7207740b08532802f005c43a8039800601144048357000e2ef441340178786004443880031012001c01c80268023001c29880031012009c3e9856713ce1e643d28943132a24b44bb86690bda061404882f505ee1b2c0e380d703e5000e001821d1086013c43883870256001c2b389e70f32250c04d816510da156423a81250021000e421804f10e2001c001855d0b16184c434800d0f31000e027887110860cbc02280030bf22a1c02f80610246048400b875503f201a2030ca4d02b20c7a02fc843065e013c4388045000617e4543812b00ce032c51b87550136047c4364003865e022c0018067015628dc1058754809f210c015886900d614c4197812b000e009c3e98561009e114430987990f4a1e6c4a1892d12ee280c0bf897500bb0bd412789a905a20b4c0128406808b0124431403990ca1f4c01c4027800e009c01ace2b10e900b66b88132804f009c43480070ada18643cc8995175609544314027817221b4013885f006a00b201bc223096900d6404811b0fe500be2ee8506805b001c05c886d0786217c16e886510ea00bc01a80ad1ba60454037802c806b217c05c886d005e0ca40138809000e0d9c081812d01f207dc14a8137022a03fa017c8431b2e21d2016c0b710e1009e42f84890276001c62f88428023061c02a4009804e04ac027802700220cbc00480fb01d61e1c016802f0246035401a8007006e183c02288890ac2147c1c3885f0266163c2db83dd071a02fc2994045828a163a01bc027006a00b4197800901f603ac3c3802f0246035442f822f08a22224008825b054e025c4f34035805a0cbc00480fb01d61e1c017812301aa03dc00b80351a6e0d8201ac011004e2224016832f001203ec0758787005e048c06a885f05ce005c003805d04c22234097822f026617e458f838d006a094c14c81d4806b15740eb80bf142900be016800901f603ac3c3822f05ce0044099802711120cbc05981550d9a0c7c0a781490bf203540ea885f03ae0aec06c402d804e2224035887f0057147c2b183bf000e00b45b04009802204cc197800900ce00ac00b8123029e0542015c00900c201ac0088133004e00bc01580350f0e11340404035811e040411882e703ea09ac0ea8075179900be030806b02660cbc09a813702a211c4090802f011a0ee40c1816707de05b2015c85f0012001c035887f004e2224008802b013a2232015c061026604bc0ba80ef02ce0d82004c0110266009c444832f02a62f940ab812102be005c11880090f0e001c130888d025e11c42358961071a17ec69b831103ae288a004c32f002204cc5f2815702be005c0a98121004e2224004802b03ae00d4101878908e2217c69b84a5025e052c43c888d129a18ec2e0888b0cae1ec43b38b7880570cbc008813317ca055c0af8017046204d4013888902c6094c42f80470056108409781390296223403e894d006e222c1d5809d10fd00ae30485fb0089009e003812b0136221403c887f001a3802008c027002201e46a340118022048c02f8017005613b4010888b002204342ae8c8b0c21017e27688890042222c0088123021a017c2ae86110a061e6202fc05d00d62d1202ec231065e096412d81d7054e040406c885e80572224010888b004e004409083870ac218443cc87a112861dd402e887f1436087401582bd10bd0176033832f0912018c1f18787045e0fca015c12302420cbc033805f01aa))) (q (q (ReplayFast.packedGroup 6 0x27dc3d281a5036625dc37386db0b3600240ef89631bae2aa4076824305a2088c00d8076801300044f387a10eea0afc2b78011017e007c004808f11c1007e00a80bf01ae11440168489006a33a4068827b0212113402b401d802a035c00082370022223408a80350179002600a803f000215bc008845101ae02fc446880111a2238459e87990f4a1e8c10d894312ee1c8c33c801d071a0094004803304f6075c029805c803b00fc1df83cd079e13ec02880df047600ca004c06500d5000670f801508a2035c00e802f022a00d400080090576159c30987990f461e8410d89430e461dd4014884f077e024c2178b3f167201c41e8801f0b7a009a014c5670c261e843ba87a30e461e944bb82bb13ee06cc0d2879900aa10bc59f803d0051002600a8009108900d600a8489016d000601f85670c261e843ba87a5125a1e6410d893d057627dc0228309006a2a4c044810503d2018c35380e5000200e42748118806b1e843ba87a5125a1e6410d8567008a21ec3eb887f00c200e2017c015003a0aec2b3801108a22234400885d13ce01e44fb87a50f461e8447081a5036625dc3918775085e2cfc014c13f0b7a021c1df8058803b005400880bf10ba01e457188e08023001c0888015003a00440d68003015a12f42b3816f0f3a22a200ec0110222027a008c0070ace004459e87991286115c01f8b3d0f4a24b44c981a5009a1e6c4a7876907b632ac11b86db00760afc05481270d2a088c0ae801c8023159c03989e70f461d743cd894f0f4a24b402d8011097a06b4014802f132d00464f387a30e461e642b38011016200f401a4055802a015444a4011802a00b403c801101fe212202dc015108a01e46a340598e321a5402c802500fd016601f83cf00b607a451e403f8256005201cc2bb0ace339402680390bc5008e2b385bb015d0056003807d007e00540d38dec802b001c2b3801500b218640488799132a04f200ac07d000e008c03d8799132a2eac43c80b31c56005201fc0071906027c03e80bf00b2005201ec03d007e028c3f340578f12014c02b406580ca02d202bc0a700ad01ae23785fb08de1eec3028601089605dc03780a500d6026205ec87f02ba2112033c00f00cd022e43f88b900da2252041c0fd009e376a033c0670106026201ac6150f36253c3d2892d0069015e02e846d0f9a022c07a401380ae004a052c0a50025025604a80128007000c00940a7814e004a027c04f002501be06680128087010c009406580de004a013c02700c900460088012801f003c00940bb82e6004a03cc079002500160028012816f0edc00940b598e6004a055c0b5002502860898012811b23a4009408b8186004a041c5c5002502060fc801280ff009c1d1406b816e004a033c5cb0025017e2a3801280bb152c00940538a52004a023c209002500b61d480128057004c6bc802a804f14c4009c02704c2004a014c4bd0cb1002e09c800a804f009c44480230052241401689070c2a1e6c4a787a5125a011c46487f901a9011e086807f005b193c0094027800e03240098053008e0174013881f01fa0cd407c802d08d5009e0138013008e069c08e405d80ba009a029c4a500be04bc483806702662d5c3db87b1125a2634309805301fa0cd407c80810179019e023881f034e017c0978907023a009a02fc013004e23243fc806680bb31c442c4047821e07144834027813e011c05580c900422414009864f0ff202b4459805d004e04b407e8117103d017601085671209011e0108905002623243fc809f008e042c30940538b02216201cc0e70b7a16ac0784017866a01ac069801700f2277424480fd0326241c02f846d00a60e340158a2303ae0302015c2e31761009e48388c9004e227a00cc7d710f600e406d401580462232009c10300260054483888d0046208c003880111a2022c03688a308a2023442e832f0c26020c45b85df033e047c01588e100ba05ac0eb81eb003205f2046c0070c261e6c50187a512ee008c0f2857b028200cc1cb805c811715cc0034083800e31e44f74075819e001a00ac0070026005464180b280932adc2f680a0802b005402480bb1111012600380f30091005600a8049809222ca00ac0070ae6184c3cc8995076a02fc0bc82468027004c00385670116001a009c007002a004c62e885c802700540098c5b000d004e0098007002a184c3cc8995020601d4041833501fa2eac45b82df01c2032c0d681328107005403a8823034e0aec04f40758bbe001a009c0150206001c03a80130bbd01d600386130f3226540658bab116d00560038573120d004e0cf81a7002e208a005c147026603f400580150026020c046404780ea216200cc22f091201ac00c825302463024023831e81a30374500409f813e034208ac4e301a1043e1ae80d082131384068401d8b02007204bc097000d038607c814280071224001404380de010a052c52901c1008e00386150f4a24b402c8bbd12160344084880111a2029401188b680ff01fc483410d81a2012405288b2821304ac08440bf817e0342084c007017e03445de807c80ef039c36e8a47021201dc1f2826882130a1c14285bd00ed041601e803f16421f6a081c0b9006104062b78b1681ff029406840cb869e0342019c2fd00660bd2018c031000e07640188635042900c6018870d131a043a018c0310196) (ReplayFast.packedGroup 4 0x1d2002c0150012035c2b389e70f321e943cd892d129e003c034800510ba01e40064005802a002406b80c713ce1e944bb892d0f36253c00782fd03ae159c55b85f10bda01a407580fb002600840118d811516001425285a50176017c2c980e900a9003e43d87d701aa2232004cc5f002a0004071813300420024097803508d633b44b085670bf6019c00788450b26213c02f80e903ae17c4572400f802a000409780e3026611c4046846b0bf633b40338175014203bc2b3800f0102026c2ec8073018900262b386130f36253c004885d00e61fbc008c0150002038c0998021006a25b405089610b26010c0774009802a159c309879900f20024006c00d00a900262b386130f3224f41848009020a0044468806c8023159c30987a512ee002458181d70f321e6c4a787ef002a24f41848105059a01e42b3800101c604cc4b680a108e233b4077808d013605ec124809d010a022a004c87b0fae223406c8019021603fc43c4001800e00040088091057603dc0044017866a0252008c0150012000407e8021002224240d6801b10ba005c023833511c20c1c3ce84a50055006e0108011121200240d6856f162e0054008800101060e52004c0210022006c4848c830011006e08780008013027c000c007001237a40004009800215bc15f801d13ce)) (q (ReplayFast.packedGroup 2 0x4007812f0fae21ec002856f0012035c59e800d0f321e840808943132a1dd40cf81a10352005415f8001026600dc2f285e30852100402581691819003e00a80090fae21ec00282bf0ade035c4468b3d13ee1e643d2879b0342250c4ca892d129e00dc08340058012031c2b38049000a159c641800d8166) (q (ReplayFast.packedGroup 1 0x40108003009e00442c980ab0015002600a80fd000204cc00b4005802a002406380d7000a15bc0068ab7167a17c43cc89430082115c04b400d802a) (ReplayFast.packedGroup 0 0x2e4018800719060054002800901fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478241 : (runProg 6 (evenMask 217) (s2478241,get4 s2478241 0) p2478241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h31 h32 h43 h44 h51 h56 h58 h63 h94 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u115 := (R u51 Z2594 51)
  have u55 := (R u63 (R u56 (R u51 Z2811 51) 56) 63)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u51 Z3010 51) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478241 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3935,(R u1 Z16 1),(R u1 Z16 1)⟩,Z901,(R u37 Z1908 37),(R u121 Z2940 121)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4023,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1080,Z2260,Z3324⟩,⟨⟨Z484,Z4150,Z484,Z484⟩,(R u94 Z1325 94),(R (R Z2458 u44 44) u64 64),Z3589⟩,⟨(R u94 Z697 94),(R u37 (R u1 Z1677 1) 37),(R u56 Z2665 56),Z3827⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3957,(R u1 Z40 1),(R u1 Z40 1)⟩,Z922,(R u101 (R u71 Z1988 71) 101),Z3095⟩,⟨⟨(R u7 Z343 7),Z4047,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1169 71),Z2299,Z3386⟩,⟨Z522,Z1389,(R u57 Z2493 57),Z3656⟩,⟨(R u32 Z761 32),Z1735,(R u101 Z2742 101),Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3978,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z995 u28 28),(R u57 (R u43 Z2067 43) 57),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u65 Z415 65),Z4085,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u56 Z1201 56),Z2347,Z3446⟩,⟨Z579,Z1447,Z2583,Z3713⟩,⟨(R Z805 u96 96),(R (R Z1817 u107 107) u115 115),Z2771,Z3884⟩⟩,⟨⟨⟨Z181,Z4000,Z181,Z181⟩,Z1028,Z2152,(R u94 Z3200 94)⟩,⟨⟨Z459,Z4112,Z459,Z459⟩,(R u121 Z1270 121),Z2373,Z3525⟩,⟨Z626,(R (R u94 Z1547 94) u96 96),(R u51 Z2649 51),Z3764⟩,⟨Z877,Z1868,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3941,(R u65 Z22 65),(R u65 Z22 65)⟩,Z905,(R u37 Z1913 37),(R u121 Z2944 121)⟩,⟨⟨(R u71 Z322 71),Z4028,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1102 u30 30),Z2264,Z3331⟩,⟨⟨Z488,Z4165,Z488,Z488⟩,Z1341,Z2469,Z3614⟩,⟨(R u7 Z710 7),(R u101 (R u65 Z1703 65) 101),Z2688,Z3831⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3962,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u51 Z935 51),Z2011,(R Z3099 u122 122)⟩,⟨⟨(R u71 Z365 71),Z4053,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u32 Z1184 32),Z2332,Z3424⟩,⟨(R Z545 u107 107),Z1422,(R u121 Z2519 121),Z3663⟩,⟨(R u32 Z772 32),Z1752,(R u56 Z2755 56),Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3983,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1004,(R u57 (R u43 Z2080 43) 57),(R u121 Z3149 121)⟩,⟨⟨Z443,Z4091,Z443,Z443⟩,(R (R Z1232 u96 96) u120 120),Z2353,Z3488⟩,⟨Z587,(R u94 Z1477 94),(R Z2591 u122 122),Z3719⟩,⟨(R u1 Z817 1),Z1831,Z2788,Z3896⟩⟩,⟨⟨⟨Z185,Z4005,Z185,Z185⟩,(R Z1049 u5 5),(R Z2164 u122 122),(R (R u63 (R (R (R Z3233 u31 31) u55 55) u59 59) 63) u64 64)⟩,⟨⟨Z469,Z4119,Z469,Z469⟩,(R u121 Z1277 121),(R u43 Z2383 43),Z3563⟩,⟨(R Z647 u69 69),(R (R u94 Z1552 94) u96 96),(R u56 (R u51 Z2653 51) 56),Z3780⟩,⟨Z881,(R u37 (R Z1888 u5 5) 37),(R u57 Z2923 57),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3946,(R u65 Z31 65),(R u65 Z31 65)⟩,Z909,(R u101 Z1936 101),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z331 71),Z4036,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1125,Z2268,Z3339⟩,⟨(R u43 Z497 43),(R (R Z1365 u28 28) u59 59),Z2482,Z3618⟩,⟨(R u71 Z733 71),Z1724,(R (R Z2696 u115 115) u120 120),Z3837⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3967,(R u65 Z69 65),(R u65 Z69 65)⟩,Z948,Z2029,(R Z3104 u122 122)⟩,⟨⟨(R u71 Z369 71),Z4058,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u56 (R u32 Z1191 32) 56),Z2339,Z3432⟩,⟨(R (R Z569 u28 28) u44 44),Z1429,Z2541,Z3672⟩,⟨(R u32 Z777 32),Z1756,Z2762,Z3876⟩⟩,⟨⟨⟨Z157,Z3988,Z157,Z157⟩,Z1012,Z2117,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z451,Z4099,Z451,Z451⟩,(R u57 Z1244 57),Z2361,Z3501⟩,⟨Z595,(R u94 Z1533 94),(R u51 Z2610 51),Z3733⟩,⟨(R u65 Z849 65),(R Z1843 u44 44),Z2799,Z3900⟩⟩,⟨⟨⟨Z190,Z4011,Z190,Z190⟩,Z1058,(R Z2169 u122 122),(R (R (R Z3312 u96 96) u120 120) u127 127)⟩,⟨⟨Z476,Z4127,Z476,Z476⟩,Z1288,(R u63 Z2392 63),Z3569⟩,⟨Z653,(R u32 (R (R (R Z1627 u28 28) u30 30) u31 31) 32),(R u51 Z2657 51),Z3786⟩,⟨Z885,(R u101 Z1892 101),(R u57 Z2927 57),Z3921⟩⟩⟩,⟨⟨⟨⟨Z35,Z3950,Z35,Z35⟩,Z915,Z1958,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u7 Z339 7),Z4040,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1158 71),(R Z2274 u107 107),Z3372⟩,⟨(R u43 Z509 43),Z1384,Z2486,Z3635⟩,⟨(R u71 Z742 71),Z1729,(R u37 Z2719 37),Z3858⟩⟩,⟨⟨⟨Z88,Z3971,Z88,Z88⟩,Z971,Z2055,(R u57 Z3111 57)⟩,⟨⟨(R u1 Z392 1),Z4079,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u32 Z1196 32),Z2343,Z3437⟩,⟨Z573,Z1436,(R Z2567 u58 58),Z3707⟩,⟨Z791,Z1761,(R u56 Z2767 56),Z3880⟩⟩,⟨⟨⟨Z161,Z3993,Z161,Z161⟩,Z1020,(R (R Z2140 u44 44) u58 58),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z455,Z4105,Z455,Z455⟩,(R u57 Z1251 57),Z2368,Z3512⟩,⟨Z599,(R u94 Z1543 94),(R (R (R u51 Z2619 51) u55 55) u59 59),Z3759⟩,⟨Z866,Z1860,(R (R (R Z2857 u115 115) u120 120) u127 127),Z3904⟩⟩,⟨⟨⟨Z284,Z4018,Z284,Z284⟩,(R Z1072 u69 69),(R (R (R u43 Z2193 43) u44 44) u59 59),Z3318⟩,⟨⟨Z480,Z4134,Z480,Z480⟩,(R (R Z1312 u28 28) u58 58),Z2439,Z3575⟩,⟨Z665,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),Z2661,Z3792⟩,⟨Z894,(R u101 Z1899 101),(R u121 Z2936 121),Z3927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3936,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z902,(R u37 Z1909 37),(R u121 Z2941 121)⟩,⟨⟨(R u71 Z319 71),Z4024,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1089,Z2261,Z3325⟩,⟨⟨Z485,Z4151,Z485,Z485⟩,(R u94 Z1326 94),(R Z2459 u64 64),Z3591⟩,⟨Z700,(R u37 (R u1 Z1678 1) 37),(R u56 Z2666 56),Z3828⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3958,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u51 Z924 51),(R u101 (R u71 Z1997 71) 101),Z3096⟩,⟨⟨(R u7 Z344 7),Z4048,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1172 71),Z2325,Z3388⟩,⟨Z525,Z1390,(R u57 Z2497 57),Z3658⟩,⟨(R u32 Z764 32),Z1737,Z2748,Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3980,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z996 u28 28),(R u57 Z2070 57),(R u121 Z3136 121)⟩,⟨⟨(R u65 Z424 65),Z4086,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u56 (R u32 Z1202 32) 56),Z2348,Z3449⟩,⟨Z581,(R (R Z1469 u30 30) u31 31),Z2586,Z3715⟩,⟨(R Z808 u96 96),Z1818,Z2773,Z3885⟩⟩,⟨⟨⟨Z182,Z4001,Z182,Z182⟩,Z1041,Z2154,(R u94 Z3204 94)⟩,⟨⟨Z460,Z4114,Z460,Z460⟩,(R u121 Z1271 121),Z2374,Z3527⟩,⟨Z628,(R (R u94 Z1548 94) u96 96),(R u51 Z2650 51),Z3775⟩,⟨Z878,Z1869,(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3942,(R u65 Z23 65),(R u65 Z23 65)⟩,Z906,Z1931,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u71 Z327 71),Z4031,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u94 Z1104 94),Z2265,Z3333⟩,⟨Z491,Z1355,Z2475,Z3615⟩,⟨(R u7 Z714 7),(R u101 (R u65 Z1704 65) 101),Z2689,Z3832⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3963,(R u65 Z64 65),(R u65 Z64 65)⟩,Z938,(R u56 Z2023 56),(R Z3100 u122 122)⟩,⟨⟨(R u71 Z366 71),Z4054,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u56 Z1186 56),Z2333,Z3425⟩,⟨Z546,Z1423,(R u121 Z2523 121),Z3665⟩,⟨Z773,Z1753,(R u56 Z2757 56),Z3873⟩⟩,⟨⟨⟨Z141,Z3985,Z141,Z141⟩,Z1006,(R u121 Z2096 121),(R u121 Z3150 121)⟩,⟨⟨Z444,Z4092,Z444,Z444⟩,Z1235,Z2354,Z3491⟩,⟨Z591,Z1499,(R Z2592 u122 122),Z3721⟩,⟨(R u1 Z823 1),Z1837,Z2796,Z3897⟩⟩,⟨⟨⟨Z187,Z4007,Z187,Z187⟩,Z1050,(R Z2166 u122 122),(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64)⟩,⟨⟨Z470,Z4120,Z470,Z470⟩,(R u121 Z1279 121),(R u63 Z2385 63),Z3564⟩,⟨(R Z649 u69 69),Z1590,(R u56 (R u51 Z2654 51) 56),Z3782⟩,⟨Z882,(R u101 Z1889 101),(R u57 Z2924 57),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3947,(R u65 Z32 65),(R u65 Z32 65)⟩,Z910,(R u101 Z1937 101),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z332 71),Z4037,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1132 7),Z2269,Z3341⟩,⟨Z499,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2483,Z3619⟩,⟨(R u71 Z736 71),Z1726,(R (R Z2698 u115 115) u120 120),Z3839⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3968,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z966 u115 115),(R u56 Z2030 56),Z3105⟩,⟨⟨(R u71 Z370 71),Z4059,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u32 Z1193 32),Z2340,Z3433⟩,⟨(R (R Z570 u28 28) u44 44),Z1430,(R Z2562 u58 58),Z3689⟩,⟨(R u32 Z778 32),Z1758,(R u56 Z2764 56),Z3877⟩⟩,⟨⟨⟨Z158,Z3989,Z158,Z158⟩,Z1017,Z2124,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z452,Z4100,Z452,Z452⟩,(R u57 Z1245 57),Z2362,Z3508⟩,⟨Z596,(R u94 Z1534 94),(R (R (R u51 Z2615 51) u55 55) u59 59),Z3746⟩,⟨(R u65 Z853 65),(R Z1844 u44 44),(R Z2802 u120 120),Z3901⟩⟩,⟨⟨⟨Z261,Z4014,Z261,Z261⟩,Z1060,(R u43 Z2185 43),(R (R (R Z3314 u96 96) u120 120) u127 127)⟩,⟨⟨Z477,Z4128,Z477,Z477⟩,(R (R Z1309 u28 28) u30 30),(R u63 (R u43 Z2394 43) 63),Z3570⟩,⟨Z656,(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64),(R u56 Z2658 56),Z3787⟩,⟨Z887,(R u101 Z1895 101),(R u57 Z2928 57),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3951,(R u1 Z37 1),(R u1 Z37 1)⟩,Z916,(R u37 (R u7 Z1962 7) 37),Z3083⟩,⟨⟨(R u7 Z340 7),Z4041,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1161 71),(R u37 Z2278 37),Z3382⟩,⟨(R u43 Z512 43),Z1385,Z2487,Z3652⟩,⟨(R u71 Z745 71),Z1731,(R Z2722 u55 55),Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3973,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z973,(R Z2060 u120 120),(R u57 Z3112 57)⟩,⟨⟨(R u1 Z398 1),Z4080,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u56 (R u32 Z1197 32) 56),Z2344,Z3439⟩,⟨Z574,Z1440,Z2568,Z3708⟩,⟨Z795,Z1763,(R u56 Z2768 56),Z3881⟩⟩,⟨⟨⟨Z162,Z3996,Z162,Z162⟩,Z1021,(R (R Z2141 u44 44) u58 58),Z3192⟩,⟨⟨Z456,Z4107,Z456,Z456⟩,(R u57 Z1253 57),Z2369,Z3515⟩,⟨Z602,(R u94 Z1544 94),(R (R (R u51 Z2620 51) u55 55) u59 59),Z3760⟩,⟨Z869,Z1865,(R u56 Z2872 56),Z3905⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4020,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1073 u69 69),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3319⟩,⟨⟨Z481,Z4137,Z481,Z481⟩,(R (R Z1313 u30 30) u58 58),Z2444,Z3577⟩,⟨(R u94 Z681 94),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z2662,Z3801⟩,⟨Z895,(R u101 (R Z1904 u69 69) 101),(R u121 Z2937 121),Z3928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3939,(R u65 Z19 65),(R u65 Z19 65)⟩,Z903,(R u37 Z1910 37),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z320 71),Z4025,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1097 u30 30),Z2262,Z3327⟩,⟨⟨Z486,Z4155,Z486,Z486⟩,(R u94 Z1331 94),(R (R Z2460 u44 44) u64 64),Z3596⟩,⟨Z705,(R u101 (R u65 Z1692 65) 101),Z2667,Z3829⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3960,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u51 Z926 51),(R u101 (R u71 Z1999 71) 101),Z3097⟩,⟨⟨(R u71 Z361 71),Z4051,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1175 71),Z2329,Z3412⟩,⟨Z540,Z1391,(R u57 (R u51 Z2499 51) 57),Z3660⟩,⟨(R u32 Z768 32),Z1749,Z2753,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3981,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z999,(R u57 Z2074 57),(R u121 Z3137 121)⟩,⟨⟨Z436,Z4089,Z436,Z436⟩,Z1209,Z2349,Z3469⟩,⟨Z583,(R (R Z1470 u30 30) u31 31),(R Z2588 u122 122),Z3716⟩,⟨Z811,Z1819,Z2784,Z3886⟩⟩,⟨⟨⟨Z183,Z4003,Z183,Z183⟩,(R Z1044 u5 5),Z2158,(R Z3205 u122 122)⟩,⟨⟨Z462,Z4115,Z462,Z462⟩,(R u121 Z1274 121),Z2380,Z3528⟩,⟨Z631,(R (R u94 Z1549 94) u96 96),(R u51 Z2651 51),Z3776⟩,⟨Z879,(R u37 Z1876 37),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3943,(R u65 Z25 65),(R u65 Z25 65)⟩,Z907,(R u101 Z1932 101),(R u121 Z3029 121)⟩,⟨⟨(R u71 Z328 71),Z4032,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u94 Z1117 94),Z2266,Z3335⟩,⟨Z493,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2477,Z3616⟩,⟨(R u7 Z720 7),Z1712,Z2693,Z3833⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3964,(R u65 Z65 65),(R u65 Z65 65)⟩,Z944,(R u56 Z2025 56),(R Z3101 u122 122)⟩,⟨⟨(R u71 Z367 71),Z4055,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u32 Z1187 32),Z2335,Z3427⟩,⟨Z548,Z1424,(R u121 Z2532 121),Z3666⟩,⟨(R u32 Z774 32),Z1754,Z2758,Z3874⟩⟩,⟨⟨⟨Z155,Z3986,Z155,Z155⟩,Z1010,(R u121 Z2100 121),(R Z3155 u127 127)⟩,⟨⟨Z446,Z4097,Z446,Z446⟩,(R u57 Z1239 57),Z2356,Z3495⟩,⟨Z593,(R u94 Z1531 94),(R Z2593 u122 122),Z3722⟩,⟨(R u1 Z827 1),(R Z1839 u44 44),Z2797,Z3898⟩⟩,⟨⟨⟨Z188,Z4008,Z188,Z188⟩,Z1054,(R Z2167 u122 122),(R (R u63 (R (R (R Z3236 u31 31) u55 55) u59 59) 63) u64 64)⟩,⟨⟨Z472,Z4121,Z472,Z472⟩,(R u121 Z1280 121),(R u63 (R u43 Z2388 43) 63),Z3566⟩,⟨(R Z651 u69 69),Z1591,(R u51 Z2655 51),Z3783⟩,⟨Z883,(R u101 Z1890 101),(R u57 Z2925 57),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3948,(R u65 Z33 65),(R u65 Z33 65)⟩,Z912,(R u101 Z1938 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4038,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1135 7),(R Z2270 u107 107),Z3353⟩,⟨(R u43 Z500 43),Z1374,Z2484,Z3620⟩,⟨(R u71 Z739 71),Z1727,Z2700,Z3841⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3969,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z969 u115 115),(R u56 Z2031 56),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z387,Z4062,Z387,Z387⟩,Z1194,Z2341,Z3434⟩,⟨(R (R Z571 u28 28) u44 44),Z1434,(R Z2563 u58 58),Z3691⟩,⟨Z780,Z1759,(R u56 Z2765 56),Z3878⟩⟩,⟨⟨⟨Z159,Z3990,Z159,Z159⟩,Z1018,Z2135,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z453,Z4103,Z453,Z453⟩,(R u57 Z1248 57),Z2366,Z3509⟩,⟨Z597,(R u94 Z1535 94),(R (R (R u51 Z2616 51) u55 55) u59 59),Z3756⟩,⟨Z859,Z1856,(R Z2803 u120 120),Z3902⟩⟩,⟨⟨⟨Z264,Z4015,Z264,Z264⟩,Z1062,(R u43 Z2188 43),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨⟨Z478,Z4129,Z478,Z478⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u63 (R u43 Z2401 43) 63),Z3572⟩,⟨Z659,(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64),(R u56 Z2659 56),Z3789⟩,⟨Z891,(R u101 Z1896 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3953,(R u1 Z38 1),(R u1 Z38 1)⟩,Z917,(R u37 (R u7 Z1971 7) 37),Z3084⟩,⟨⟨(R u7 Z341 7),Z4043,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1163 71),(R u37 Z2285 37),Z3384⟩,⟨Z514,Z1387,Z2488,Z3653⟩,⟨(R u71 Z748 71),Z1732,(R u101 Z2732 101),Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3974,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z991 u28 28),(R Z2061 u120 120),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨(R u1 Z401 1),Z4082,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u32 Z1199 32),Z2345,Z3443⟩,⟨Z576,(R Z1441 u96 96),Z2570,Z3710⟩,⟨Z797,Z1765,(R u56 Z2769 56),Z3882⟩⟩,⟨⟨⟨Z163,Z3997,Z163,Z163⟩,Z1022,(R Z2142 u58 58),(R u94 Z3193 94)⟩,⟨⟨Z457,Z4108,Z457,Z457⟩,(R u121 Z1265 121),Z2371,Z3519⟩,⟨(R Z620 u5 5),(R u94 Z1545 94),Z2647,Z3762⟩,⟨Z873,Z1866,(R u56 Z2875 56),Z3906⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4021,(R Z297 u69 69),(R Z297 u69 69)⟩,(R Z1075 u69 69),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3321⟩,⟨⟨Z482,Z4138,Z482,Z482⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2450,Z3578⟩,⟨(R u94 Z690 94),(R u37 (R u1 Z1666 1) 37),Z2663,Z3823⟩,⟨Z897,(R u37 Z1906 37),(R u121 Z2938 121),Z3933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3940,(R u65 Z21 65),(R u65 Z21 65)⟩,Z904,(R u37 Z1911 37),(R u121 Z2943 121)⟩,⟨⟨(R u71 Z321 71),Z4027,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1098 u30 30),Z2263,Z3328⟩,⟨⟨Z487,Z4156,Z487,Z487⟩,(R Z1338 u122 122),(R (R Z2461 u44 44) u64 64),Z3613⟩,⟨(R u7 Z707 7),(R u101 (R u65 Z1698 65) 101),Z2687,Z3830⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3961,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u51 Z932 51),(R u101 (R u71 Z2000 71) 101),Z3098⟩,⟨⟨(R u71 Z362 71),Z4052,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1182,Z2330,Z3413⟩,⟨(R Z541 u107 107),Z1392,(R u57 (R u51 Z2503 51) 57),Z3661⟩,⟨(R u32 Z770 32),Z1750,(R u56 Z2754 56),Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3982,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1000,(R u57 (R u43 Z2076 43) 57),(R u121 Z3138 121)⟩,⟨⟨Z440,Z4090,Z440,Z440⟩,Z1220,Z2351,Z3471⟩,⟨Z584,(R u94 Z1475 94),(R Z2589 u122 122),Z3718⟩,⟨(R u1 Z814 1),Z1825,Z2786,Z3895⟩⟩,⟨⟨⟨Z184,Z4004,Z184,Z184⟩,(R Z1046 u5 5),Z2161,(R (R u63 (R (R Z3232 u55 55) u59 59) 63) u64 64)⟩,⟨⟨Z467,Z4118,Z467,Z467⟩,(R u121 Z1276 121),Z2382,Z3534⟩,⟨Z637,(R (R u94 Z1550 94) u96 96),(R u56 (R u51 Z2652 51) 56),Z3778⟩,⟨Z880,(R u37 Z1885 37),(R (R u56 Z2885 56) u64 64),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3944,(R u65 Z26 65),(R u65 Z26 65)⟩,Z908,(R u101 Z1934 101),Z3052⟩,⟨⟨(R u71 Z330 71),Z4034,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u94 Z1120 94),Z2267,Z3337⟩,⟨Z496,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2481,Z3617⟩,⟨(R u7 Z723 7),Z1723,(R (R Z2694 u115 115) u120 120),Z3835⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3966,(R u65 Z68 65),(R u65 Z68 65)⟩,Z945,(R u56 Z2028 56),(R Z3102 u122 122)⟩,⟨⟨(R u71 Z368 71),Z4056,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u56 Z1189 56),Z2336,Z3430⟩,⟨Z551,Z1428,(R Z2537 u115 115),Z3670⟩,⟨(R u32 Z775 32),Z1755,Z2760,Z3875⟩⟩,⟨⟨⟨Z156,Z3987,Z156,Z156⟩,Z1011,(R Z2112 u107 107),Z3158⟩,⟨⟨Z450,Z4098,Z450,Z450⟩,(R u57 Z1242 57),Z2358,Z3500⟩,⟨Z594,(R u94 Z1532 94),(R u51 Z2604 51),Z3724⟩,⟨(R u65 Z840 65),(R Z1842 u44 44),Z2798,Z3899⟩⟩,⟨⟨⟨Z189,Z4010,Z189,Z189⟩,Z1056,(R Z2168 u122 122),Z3302⟩,⟨⟨Z473,Z4126,Z473,Z473⟩,Z1282,(R u43 Z2389 43),Z3568⟩,⟨Z652,(R (R Z1603 u96 96) u127 127),(R u51 Z2656 51),Z3784⟩,⟨Z884,(R u101 Z1891 101),(R u57 Z2926 57),Z3920⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3949,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z914,(R u101 Z1939 101),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z334,Z4039,Z334,Z334⟩,(R u7 Z1141 7),(R Z2271 u107 107),Z3359⟩,⟨(R u43 Z503 43),Z1378,Z2485,Z3632⟩,⟨(R u71 Z740 71),Z1728,(R u37 Z2710 37),Z3854⟩⟩,⟨⟨⟨Z87,Z3970,Z87,Z87⟩,Z970,Z2033,(R u57 Z3110 57)⟩,⟨⟨(R u1 Z389 1),Z4063,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u56 Z1195 56),Z2342,Z3436⟩,⟨(R (R Z572 u28 28) u44 44),Z1435,(R Z2565 u58 58),Z3696⟩,⟨Z785,Z1760,(R u56 Z2766 56),Z3879⟩⟩,⟨⟨⟨Z160,Z3992,Z160,Z160⟩,Z1019,(R (R Z2138 u44 44) u58 58),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z454,Z4104,Z454,Z454⟩,(R u57 Z1250 57),Z2367,Z3510⟩,⟨Z598,(R u94 Z1536 94),(R (R u51 Z2618 51) u59 59),Z3758⟩,⟨Z864,Z1859,(R (R (R Z2853 u115 115) u120 120) u127 127),Z3903⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4017,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1067,(R (R (R u43 Z2191 43) u44 44) u59 59),Z3317⟩,⟨⟨Z479,Z4133,Z479,Z479⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2435,Z3574⟩,⟨Z663,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R u56 Z2660 56),Z3791⟩,⟨Z892,(R u101 Z1898 101),(R u121 Z2935 121),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3954,(R u1 Z39 1),(R u1 Z39 1)⟩,Z919,(R u37 (R u7 Z1973 7) 37),Z3087⟩,⟨⟨(R u7 Z342 7),Z4044,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1167 71),(R u37 Z2291 37),Z3385⟩,⟨Z520,Z1388,(R u57 (R u51 Z2490 51) 57),Z3654⟩,⟨Z758,Z1734,(R u101 Z2736 101),Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3977,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z992 u28 28),Z2064,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u1 Z405 1),Z4084,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u56 (R u32 Z1200 32) 56),Z2346,Z3445⟩,⟨Z578,(R Z1446 u96 96),Z2579,Z3712⟩,⟨Z802,(R u51 (R u43 Z1773 43) 51),Z2770,Z3883⟩⟩,⟨⟨⟨Z179,Z3999,Z179,Z179⟩,Z1023,Z2148,(R u94 Z3199 94)⟩,⟨⟨Z458,Z4111,Z458,Z458⟩,(R u121 Z1268 121),Z2372,Z3524⟩,⟨(R Z621 u5 5),(R u94 Z1546 94),(R u56 (R u51 Z2648 51) 56),Z3763⟩,⟨Z875,Z1867,(R u56 Z2878 56),Z3907⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4022,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1076,(R (R u43 Z2196 43) u59 59),Z3322⟩,⟨⟨Z483,Z4147,Z483,Z483⟩,(R u94 Z1319 94),(R (R Z2456 u44 44) u64 64),Z3579⟩,⟨(R u94 Z694 94),(R u37 (R u1 Z1672 1) 37),(R u56 Z2664 56),Z3826⟩,⟨Z899,(R u37 Z1907 37),(R u121 Z2939 121),Z3934⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478241 ok2478241)
