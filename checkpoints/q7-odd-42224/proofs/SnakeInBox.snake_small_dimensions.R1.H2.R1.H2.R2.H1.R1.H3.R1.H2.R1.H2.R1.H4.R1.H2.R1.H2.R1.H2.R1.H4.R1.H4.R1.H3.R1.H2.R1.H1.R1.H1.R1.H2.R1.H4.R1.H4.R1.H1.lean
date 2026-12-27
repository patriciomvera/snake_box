import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s2447149 : Store4 := (node (node (node (node (node (lf 155653) (lf 30239321546787) (lf 120960776315076) (lf 3326269)) (node (lf 10805715081) (lf 4228259887) (lf 14832803997) (lf 125355600674856)) (node (lf 18143619751945) (lf 104465954168982) (lf 7047274597) (lf 18143619751945)) (node (lf 35736342749209) (lf 1630279) (lf 508967238281003088) (lf 35736342749209))) (node (node (lf 11074117765) (lf 127005875298467) (lf 118761685827734) (lf 3342667)) (node (lf 1946329107) (lf 26941189365801) (lf 53332690051105) (lf 1490998)) (node (lf 7969822186296669536392) (lf 368669) (lf 62129453998121) (lf 7969822186296669536392)) (node (lf 106113677910169) (lf 3837319128084159954952) (lf 901182) (lf 106113677910169))) (node (node (lf 84122371432581) (lf 101716168335525) (lf 5973385241) (lf 3178861)) (node (lf 86321931657349) (lf 106114751783081) (lf 6778806307) (lf 1736788)) (node (lf 6241361933) (lf 1581121) (lf 7449976939) (lf 6241361933)) (node (lf 6644080675) (lf 1941701) (lf 3178761) (lf 6644080675))) (node (node (lf 385041) (lf 95669055742114) (lf 1008925627905540248) (lf 116558433779736)) (node (lf 10256632915856673923090) (lf 3691405347) (lf 1062977070777794724) (lf 10256632915856673923090)) (node (lf 6375858207) (lf 55531042054213) (lf 1957999) (lf 6375858207)) (node (lf 6778331173) (lf 132505178546321) (lf 3244315) (lf 6778331173)))) (node (node (node (lf 1335443) (lf 56628540153895) (lf 120960574849172) (lf 3195205)) (node (lf 1204243) (lf 7449468967) (lf 53332690034719) (lf 105564659515436)) (node (lf 396334361072533512) (lf 106115288719513) (lf 62129454243881) (lf 396334361072533512)) (node (lf 53328528777241) (lf 179227241136199) (lf 141303419363561) (lf 53328528777241))) (node (node (lf 7231862348606289805445) (lf 1035927981531652258) (lf 5973401685) (lf 3227987)) (node (lf 1946361877) (lf 26941055115281) (lf 436900846807679008) (lf 123158187999296)) (node (lf 1270064574955225115) (lf 4362592303) (lf 128108608659625) (lf 1270064574955225115)) (node (lf 106113677893785) (lf 8560262142083443769540) (lf 17248944352) (lf 106113677893785))) (node (node (lf 92919001391241) (lf 97318121824393) (lf 5973286937) (lf 3342701)) (node (lf 702645114753925252) (lf 97318390276241) (lf 55531981545509) (lf 1753174)) (node (lf 121506572230805) (lf 4362477601) (lf 1941613) (lf 121506572230805)) (node (lf 11476983971) (lf 1062970472298741900) (lf 3162383) (lf 11476983971))) (node (node (lf 1433759) (lf 3288703013) (lf 6376087635) (lf 94568469331996)) (node (lf 100615582834835) (lf 303125) (lf 61029808136231) (lf 100615582834835)) (node (lf 12819112095) (lf 1459212463588810756) (lf 62129856897071) (lf 12819112095)) (node (lf 6778298373) (lf 5704933395) (lf 3227941) (lf 6778298373)))) (node (node (node (lf 2483101701) (lf 10847144912193109418018) (lf 423386749323591750) (lf 3211591)) (node (lf 3025491222364862709779) (lf 16040468655) (lf 6376087639) (lf 126455380754476)) (node (lf 101715631349911) (lf 101717040758936) (lf 7584161893) (lf 101715631349911)) (node (lf 53330676293657) (lf 15436792007) (lf 9445818464106941382832) (lf 53330676293657))) (node (node (lf 40133852209157) (lf 26940786663433) (lf 53332287348761) (lf 3195229)) (node (lf 5704458261) (lf 62126769446953) (lf 141302345441441) (lf 116561655005256)) (node (lf 10537361555) (lf 11732417495893667069982) (lf 132506789388489) (lf 10537361555)) (node (lf 123708011454621) (lf 8560262142083443769480) (lf 3195139) (lf 123708011454621))) (node (node (lf 900803498022609028) (lf 8560081976655523119240) (lf 123709622509769) (lf 3252619)) (node (lf 30238247673875) (lf 132503030833297) (lf 486445941139456036) (lf 1884262)) (node (lf 990878240020267148) (lf 141300197744801) (lf 62129722662957) (lf 990878240020267148)) (node (lf 2751766563) (lf 62127843385361) (lf 3293455) (lf 2751766563))) (node (node (lf 2214731785) (lf 97318390292621) (lf 53332555816989) (lf 131951865233436)) (node (lf 118209782161559) (lf 34638307581975) (lf 495453140528185382) (lf 118209782161559)) (node (lf 14966579355) (lf 15369576645) (lf 7449927727) (lf 14966579355)) (node (lf 125905692565667) (lf 51132995625029) (lf 3260715) (lf 125905692565667)))) (node (node (node (lf 4630814725) (lf 127005338443943) (lf 119311441649815) (lf 3195211)) (node (lf 84672462880915) (lf 12819226791) (lf 15034212566) (lf 109963377180726)) (node (lf 119309428007049) (lf 1400987) (lf 7047258153) (lf 119309428007049)) (node (lf 87046201075363972919820304) (lf 44535120437257) (lf 679987) (lf 87046201075363972919820304))) (node (node (lf 40134926016521) (lf 468396903785332744) (lf 6510288981) (lf 3244383)) (node (lf 83418980732527781374738436) (lf 91882494649641645491191824) (lf 9445746397715736690848) (lf 1638472)) (node (lf 6241361947) (lf 106115691372719) (lf 1080992019110461640) (lf 6241361947)) (node (lf 123708011454609) (lf 1810641) (lf 3285391) (lf 123708011454609))) (node (node (lf 95118293082253) (lf 1342130966160048171) (lf 123709622493337) (lf 92369177608216)) (node (lf 47832447000599) (lf 132504104607889) (lf 129757943210148) (lf 47832447000599)) (node (lf 6375612447) (lf 1153027620231053472) (lf 16175177957) (lf 6375612447)) (node (lf 3020234789) (lf 15101206729) (lf 3227927) (lf 3020234789))) (node (node (lf 5436088337) (lf 1062944631225090188) (lf 1567303803656110108) (lf 105564391079976)) (node (lf 963857191877664914) (lf 34088551759894) (lf 127558852591782) (lf 963857191877664914)) (node (lf 8191210140627843104918) (lf 15369674949) (lf 16108085422) (lf 8191210140627843104918)) (node (lf 125905692565637) (lf 414379549934632980) (lf 3195197) (lf 125905692565637))))) (node (node (node (node (lf 286739) (lf 56627600613411) (lf 990910679573102740) (lf 3277119)) (node (lf 14026940553) (lf 7449485359) (lf 1826911) (lf 126455112319016)) (node (lf 396334361072549908) (lf 101167352037526) (lf 57731273498665) (lf 396334361072549908)) (node (lf 53328528793625) (lf 56630687899719) (lf 508967238281003056) (lf 53328528793625))) (node (node (lf 11074183301) (lf 127005875364007) (lf 122060220711062) (lf 3178833)) (node (lf 46731190509587) (lf 62125695688749) (lf 53332689952801) (lf 109964048269376)) (node (lf 7969822190145161576584) (lf 173727132516380) (lf 7047028777) (lf 7969822190145161576584)) (node (lf 123705863954585) (lf 128106595147973) (lf 770110) (lf 123705863954585))) (node (node (lf 92918464454789) (lf 92919941079177) (lf 6510288969) (lf 3195245)) (node (lf 117108525703317) (lf 132503030849705) (lf 7181492323) (lf 125358687682646)) (node (lf 3394345040695296950284) (lf 4362592305) (lf 7315742819) (lf 3394345040695296950284)) (node (lf 3615787041520735256611) (lf 1613965) (lf 3211529) (lf 3615787041520735256611))) (node (node (lf 148437157003280) (lf 1417261) (lf 1008925627771322520) (lf 117657945423896)) (node (lf 10256777031044749778962) (lf 3691405331) (lf 1892455) (lf 10256777031044749778962)) (node (lf 3468267126628559306774) (lf 46734143692805) (lf 62129856929895) (lf 3468267126628559306774)) (node (lf 55528088969221) (lf 132506252353681) (lf 3326235) (lf 55528088969221)))) (node (node (node (lf 10872832132) (lf 56628540137507) (lf 1761367) (lf 3227973)) (node (lf 1543675923) (lf 7449600047) (lf 6510338135) (lf 116559775957036)) (node (lf 88520954929301) (lf 101717107875993) (lf 7047274569) (lf 88520954929301)) (node (lf 53328528777233) (lf 127008023060679) (lf 9445818464107210014928) (lf 53328528777233))) (node (node (lf 1122313) (lf 1384489) (lf 48934106603545) (lf 3277139)) (node (lf 46731190542357) (lf 62125695672361) (lf 436899747296051232) (lf 126456722931776)) (node (lf 1270064574955216914) (lf 4362592287) (lf 132506789404873) (lf 1270064574955216914)) (node (lf 123705863938201) (lf 7969930299079227113608) (lf 17248944320) (lf 123705863938201))) (node (node (lf 110511187435657) (lf 97318121808009) (lf 123709622509781) (lf 3244399)) (node (lf 954846693886673028) (lf 132503030833321) (lf 57731139018789) (lf 1835104)) (node (lf 720662262378037388) (lf 35738289045536) (lf 62129722712165) (lf 720662262378037388)) (node (lf 93469629776035) (lf 1712209) (lf 3211535) (lf 93469629776035))) (node (node (lf 11678236816) (lf 7315267629) (lf 423388948615282714) (lf 100066027552796)) (node (lf 118207768879251) (lf 3355738132) (lf 495453140528414790) (lf 118207768879251)) (node (lf 14966595743) (lf 1459221259681832964) (lf 7584210991) (lf 14966595743)) (node (lf 88255274378863047984037892) (lf 6107619411) (lf 3211559) (lf 88255274378863047984037892)))) (node (node (node (lf 4630585349) (lf 100616656707747) (lf 423386749323591702) (lf 3227975)) (node (lf 10134659219) (lf 11745452199) (lf 6376054815) (lf 131952938975276)) (node (lf 119307817394327) (lf 105565532782744) (lf 62129454227529) (lf 119307817394327)) (node (lf 53330676293649) (lf 1646665) (lf 9445818463007429755056) (lf 53330676293649))) (node (node (lf 40134925950981) (lf 26940786647049) (lf 5973401673) (lf 3244381)) (node (lf 1946329093) (lf 62125695639569) (lf 9445746397716005191888) (lf 117661166649416)) (node (lf 86871888846994) (lf 12953575607) (lf 132506789388457) (lf 86871888846994)) (node (lf 106113677861009) (lf 8560262142083443753096) (lf 3227907) (lf 106113677861009))) (node (node (lf 900812294115631236) (lf 8560118005452542083208) (lf 123709622509721) (lf 3187075)) (node (lf 47830433718291) (lf 106114751733905) (lf 468429893160960036) (lf 1966192)) (node (lf 990879889489035404) (lf 869299194036617376) (lf 13429734148749317144620) (lf 990879889489035404)) (node (lf 55528088969251) (lf 62128917192721) (lf 3326223) (lf 55528088969251))) (node (node (lf 3288473609) (lf 792728653582860428) (lf 51133398294557) (lf 1277980)) (node (lf 118209782145171) (lf 34088551858214) (lf 130857454854342) (lf 118209782145171)) (node (lf 12819095703) (lf 125908377215173) (lf 13503521126143666995246) (lf 12819095703)) (node (lf 95119098552453) (lf 46734814781461) (lf 3178801) (lf 95119098552453)))) (node (node (node (lf 9463472261) (lf 127005875314855) (lf 122060287959238) (lf 3244363)) (node (lf 1220629) (lf 16040452263) (lf 15034212510) (lf 116560447045686)) (node (lf 6789122479188201341064) (lf 12752076954) (lf 57731139051561) (lf 6789122479188201341064)) (node (lf 88521357631641) (lf 3837319128084159971396) (lf 6577340466) (lf 88521357631641))) (node (node (lf 40134926082057) (lf 468400752277372936) (lf 53332287332377) (lf 3277151)) (node (lf 86321931657363) (lf 97318524526761) (lf 9445746396616225063072) (lf 117661971955796)) (node (lf 2214830101) (lf 106115691372703) (lf 1080992019110461608) (lf 2214830101)) (node (lf 8264866511433774596240) (lf 1941713) (lf 3293443) (lf 8264866511433774596240))) (node (node (lf 95118293049477) (lf 11745468587) (lf 119311307448473) (lf 94568200896536)) (node (lf 30238650327059) (lf 450611) (lf 1062977070777794724) (lf 30238650327059)) (node (lf 6375596059) (lf 9445602264933327044768) (lf 132507057823917) (lf 6375596059)) (node (lf 24741763391493) (lf 16175079633) (lf 3277079) (lf 24741763391493))) (node (node (lf 5436219409) (lf 1062946280693858444) (lf 15101305045) (lf 109962437656616)) (node (lf 1253401) (lf 105015642742935) (lf 130857387475110) (lf 1253401)) (node (lf 1318945) (lf 14295801989) (lf 16040902830) (lf 1318945)) (node (lf 1026915284316102818) (lf 396363501956268052) (lf 3244349) (lf 1026915284316102818))))) (node (node (node (node (lf 141839281831940) (lf 30239724216359) (lf 120960776315028) (lf 3350935)) (node (lf 11879587985) (lf 4228243499) (lf 53332690034775) (lf 1376296)) (node (lf 396330512580509704) (lf 104465886920854) (lf 7584161895) (lf 396330512580509704)) (node (lf 53330676293663) (lf 179226167279687) (lf 508967238012370992) (lf 53330676293663))) (node (node (lf 13221666949) (lf 819750800968704162) (lf 1777753) (lf 3244369)) (node (lf 5704425491) (lf 62125695688745) (lf 436900847076180048) (lf 116561118134336)) (node (lf 7969822190145161560200) (lf 1564735) (lf 132506789404901) (lf 7969822190145161560200)) (node (lf 123708011454623) (lf 128106595147913) (lf 7382745150) (lf 123708011454623))) (node (node (lf 92919001325701) (lf 128104447402149) (lf 53332287234073) (lf 3244397)) (node (lf 117108257235077) (lf 132504104607919) (lf 6913024035) (lf 126458199326806)) (node (lf 88521223397525) (lf 4362592289) (lf 7449960547) (lf 88521223397525)) (node (lf 11208532131) (lf 1941725) (lf 3227913) (lf 11208532131))) (node (node (lf 1302673) (lf 3288703019) (lf 6376104027) (lf 123155503644696)) (node (lf 10256777044239291965458) (lf 417829) (lf 61029942616135) (lf 10256777044239291965458)) (node (lf 10805829787) (lf 55530236715013) (lf 7584211051) (lf 10805829787)) (node (lf 3020201989) (lf 5839167571) (lf 3178785) (lf 3020201989)))) (node (node (node (lf 1089541) (lf 56628540203047) (lf 47834326425623) (lf 3293509)) (node (lf 1812111379) (lf 11879702695) (lf 53332690001951) (lf 117659287601196)) (node (lf 101715094462613) (lf 106115288604825) (lf 7047274537) (lf 101715094462613)) (node (lf 35736342700049) (lf 14362935495) (lf 8892402629997261095088) (lf 35736342700049))) (node (node (lf 22541129293829) (lf 26940786663461) (lf 53332287348809) (lf 3342675)) (node (lf 1677893637) (lf 62125695672337) (lf 141302345490593) (lf 131954281152576)) (node (lf 87421711769747) (lf 4228309039) (lf 132506789404841) (lf 87421711769747)) (node (lf 106113677893777) (lf 8560226109437932765320) (lf 3162371) (lf 106113677893777))) (node (node (lf 110512261177481) (lf 6789194545579406164104) (lf 119311441764553) (lf 3285391)) (node (lf 954848892909928580) (lf 106114751766673) (lf 59930162274341) (lf 126459138850916)) (node (lf 990879889489084564) (lf 141300197744825) (lf 62129722712109) (lf 990879889489084564)) (node (lf 1351717) (lf 62128917192777) (lf 3244303) (lf 1351717))) (node (node (lf 1187857) (lf 3020201997) (lf 1810525) (lf 105563585773596)) (node (lf 100615985504407) (lf 1499191) (lf 495453140528414758) (lf 100615985504407)) (node (lf 10671579287) (lf 1459221260487139332) (lf 7449960551) (lf 10671579287)) (node (lf 95119098552483) (lf 12470404365078758055954) (lf 3227943) (lf 95119098552483)))) (node (node (node (lf 2483200005) (lf 127004935774371) (lf 396364601467912214) (lf 3342663)) (node (lf 10403094675) (lf 12819226795) (lf 12913153249393756520478) (lf 1409068)) (node (lf 119309428007061) (lf 12819194011) (lf 62129454227497) (lf 119309428007061)) (node (lf 87045020344130017658339344) (lf 44535120453701) (lf 811091) (lf 87045020344130017658339344))) (node (node (lf 22541666230281) (lf 216195324652584968) (lf 5973401625) (lf 3277149)) (node (lf 5704491029) (lf 62126769446929) (lf 8302034753247350751392) (lf 125357748158536)) (node (lf 1286173) (lf 12953575599) (lf 128108474212521) (lf 1286173)) (node (lf 123705863905425) (lf 876635) (lf 3252619) (lf 123705863905425))) (node (node (lf 900812294652502148) (lf 8560118009301034123400) (lf 119311441666201) (lf 3219847)) (node (lf 30238650343447) (lf 132504104607913) (lf 486445941139210276) (lf 30238650343447)) (node (lf 2214846487) (lf 1153027620231119024) (lf 1639371844329750572) (lf 2214846487)) (node (lf 3020202019) (lf 1513262256791027728) (lf 3178773) (lf 3020202019))) (node (node (lf 5435957257) (lf 1062946280693907620) (lf 53332555767837) (lf 94569274638376)) (node (lf 118209782210711) (lf 34088551858198) (lf 130857454854310) (lf 118209782210711)) (node (lf 14966579351) (lf 117111478853765) (lf 132507192058031) (lf 14966579351)) (node (lf 125905692598437) (lf 51132995510293) (lf 3244337) (lf 125905692598437)))) (node (node (node (lf 10000343173) (lf 100617059360931) (lf 999917878962077846) (lf 3260747)) (node (lf 1677893651) (lf 8781505959783715651750) (lf 14967029918) (lf 117659958689846)) (node (lf 7969714099905612644488) (lf 532525) (lf 7584161865) (lf 7969714099905612644488)) (node (lf 106113677910173) (lf 3837319124235667931144) (lf 7449862207) (lf 106113677910173))) (node (node (lf 9740205143287027277828) (lf 468400752277356552) (lf 5973385289) (lf 3318163)) (node (lf 117108257235091) (lf 106114751783085) (lf 6913040483) (lf 125358553464916)) (node (lf 6241394717) (lf 12819292335) (lf 1080992019110232232) (lf 6241394717)) (node (lf 1335331) (lf 1712269) (lf 3326211) (lf 1335331))) (node (node (lf 11611119757) (lf 11611234467) (lf 123709622395033) (lf 100065759117336)) (node (lf 47832446984211) (lf 417827) (lf 127558718357668) (lf 47832446984211)) (node (lf 4228112407) (lf 1153027619828400288) (lf 16175177901) (lf 4228112407)) (node (lf 55528357437477) (lf 132506252353737) (lf 3326231) (lf 55528357437477))) (node (node (lf 2951695242168969035784) (lf 1433647) (lf 123709890928797) (lf 116559507521576)) (node (lf 18143619768341) (lf 855785096552431766) (lf 1908841) (lf 18143619768341)) (node (lf 18144022470681) (lf 15369543813) (lf 1974385) (lf 18144022470681)) (node (lf 1026915284316102788) (lf 414379549934518292) (lf 3277117) (lf 1026915284316102788))))) (node (node (node (node (lf 1335429) (lf 56628003282983) (lf 118761551593620) (lf 3178821)) (node (lf 7674638256168252833928) (lf 4228243495) (lf 6510338139) (lf 100067101294636)) (node (lf 396334361072549896) (lf 106115288719529) (lf 62129454243913) (lf 396334361072549896)) (node (lf 18143888220177) (lf 179227241021511) (lf 508966138500743216) (lf 18143888220177))) (node (node (lf 13221798021) (lf 1035923583082487970) (lf 48934106603593) (lf 3342673)) (node (lf 15944596496389) (lf 35737416605737) (lf 436900847076180000) (lf 117660629778496)) (node (lf 1270031589472165906) (lf 4362592311) (lf 128108608659657) (lf 1270031589472165906)) (node (lf 88521223381137) (lf 128107668906181) (lf 141303419248833) (lf 88521223381137))) (node (node (lf 110511187370117) (lf 101716705222823) (lf 6510288921) (lf 3309933)) (node (lf 117108525670533) (lf 106114751766697) (lf 1876069) (lf 131955757547606)) (node (lf 88521223397517) (lf 35738356162593) (lf 495455339820105770) (lf 88521223397517)) (node (lf 11476967587) (lf 1810573) (lf 3326217) (lf 11476967587))) (node (node (lf 1433745) (lf 7315234859) (lf 6241869907) (lf 1245208)) (node (lf 87421443301523) (lf 417813) (lf 61029808365639) (lf 87421443301523)) (node (lf 10805829783) (lf 55531042021381) (lf 7584211047) (lf 10805829783)) (node (lf 6778363941) (lf 6107603027) (lf 3326241) (lf 6778363941)))) (node (node (node (lf 1409359877) (lf 10847144907794660253730) (lf 52232641372183) (lf 3342661)) (node (lf 3422740499) (lf 12819243183) (lf 6510338079) (lf 125355869110316)) (node (lf 88520954929289) (lf 105565532897448) (lf 57731273269289) (lf 88520954929289)) (node (lf 53328528744465) (lf 15436677319) (lf 9445818464107209818288) (lf 53328528744465))) (node (node (lf 22541666164741) (lf 22542605918217) (lf 6510288983) (lf 3178845)) (node (lf 46730922074117) (lf 35737416572945) (lf 141302345441489) (lf 1572928)) (node (lf 10671595675) (lf 4228309023) (lf 128108608430249) (lf 10671595675)) (node (lf 123705863938193) (lf 8560262138234951729288) (lf 3187075) (lf 123705863938193))) (node (node (lf 110512261243017) (lf 8560118009301034123428) (lf 119311441764505) (lf 3309935)) (node (lf 1237015) (lf 132504104607917) (lf 486445941139456068) (lf 1867876)) (node (lf 990879889489084556) (lf 141300197744817) (lf 59930565189677) (lf 990879889489084556)) (node (lf 24741763391523) (lf 53331750363153) (lf 3260687) (lf 24741763391523))) (node (node (lf 5435957261) (lf 7315234853) (lf 53332555817045) (lf 116558702215196)) (node (lf 118208171548823) (lf 34638307680279) (lf 468430992672604198) (lf 118208171548823)) (node (lf 12819095707) (lf 14295834821) (lf 7449960495) (lf 12819095707)) (node (lf 125905424130211) (lf 1744981) (lf 3309863) (lf 125905424130211)))) (node (node (node (lf 4630683653) (lf 100617059377319) (lf 423386749323493398) (lf 3162443)) (node (lf 10403111059) (lf 16040452267) (lf 123710025162911) (lf 105565330604086)) (node (lf 119309428072601) (lf 1564827) (lf 7047258185) (lf 119309428072601)) (node (lf 87046200935750735069642768) (lf 40136939708425) (lf 811059) (lf 87046200935750735069642768))) (node (node (lf 40133852274697) (lf 468400752277372964) (lf 53332287332425) (lf 3211615)) (node (lf 5704425477) (lf 91880723694654925561987088) (lf 9445746397716005191840) (lf 126457259802696)) (node (lf 18143888236565) (lf 12953575583) (lf 132506789159081) (lf 18143888236565)) (node (lf 123708011454617) (lf 22146793562) (lf 3260675) (lf 123708011454617))) (node (node (lf 86321394720901) (lf 8560118009301034107016) (lf 123709622493385) (lf 85772107743256)) (node (lf 47830836387863) (lf 132503030800529) (lf 129757943210180) (lf 47830836387863)) (node (lf 4228128799) (lf 1153027620231119008) (lf 1639370194860933164) (lf 4228128799)) (node (lf 6778298403) (lf 1513271052884049936) (lf 3211543) (lf 6778298403))) (node (node (lf 3288604689) (lf 1062946280693907596) (lf 1567305453124927516) (lf 100066832859176)) (node (lf 819742003801809042) (lf 30239925518358) (lf 1071984270166769830) (lf 819742003801809042)) (node (lf 14966841503) (lf 125907571875973) (lf 16108085478) (lf 14966841503)) (node (lf 125905424130181) (lf 414379549934633028) (lf 3309873) (lf 125905424130181)))) (node (node (node (lf 11074084997) (lf 127005338427555) (lf 122060287959190) (lf 3293515)) (node (lf 46730922074131) (lf 1450033) (lf 1843297) (lf 126456051843126)) (node (lf 7969822190145161576596) (lf 532509) (lf 7584161833) (lf 7969822190145161576596)) (node (lf 123705863954589) (lf 3837319128084159971336) (lf 901214) (lf 123705863954589))) (node (node (lf 9740205152083120300036) (lf 97318121824421) (lf 48933972287513) (lf 3342687)) (node (lf 117108525670547) (lf 132503030849709) (lf 7181475939) (lf 131955623329876)) (node (lf 6241361941) (lf 12819292319) (lf 1080992018976014504) (lf 6241361941)) (node (lf 2617548835) (lf 1810629) (lf 3350935) (lf 2617548835))) (node (node (lf 253969) (lf 11745452195) (lf 1008925627905638600) (lf 109961363914776)) (node (lf 47832447049751) (lf 417811) (lf 129757741613220) (lf 47832447049751)) (node (lf 6375596055) (lf 1613893) (lf 15906676909) (lf 6375596055)) (node (lf 2751766533) (lf 123709085524113) (lf 3195163) (lf 2751766533))) (node (node (lf 10805715085) (lf 3288719399) (lf 15101304989) (lf 117659019165736)) (node (lf 13745439023113) (lf 104465954168998) (lf 62129454243941) (lf 13745439023113)) (node (lf 53328528793629) (lf 125908377182341) (lf 62129856946225) (lf 53328528793629)) (node (lf 1368103) (lf 121510599237781) (lf 3309885) (lf 1368103))))))
set_option maxRecDepth 524288 in
private def p2447149 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18f616e82df0b650f1e31883c704ee0f0c2044631878a0f04204462d825e0cfc18d46298086021a15ec2bd059a18a2315c487091618842dc85c90b7a13042cd46298e261e74035460588861e22300c6050c01179e30285e68bc718142f145dd8c0a17722e3c6050b8d0ede31e83b680c718f403140058c7a0012306c63d0c1910b6326842c87db19441f645ed8ca217b22f4c6510bd1176632885d88c27194430946198caa18622d8c6550b61187e32a86428c13195431845f98caa18222e8c6550bf116ee32985ba87db18a41f645cd8c5a0fb22e4c62b07d90ede30f83b680c7174403145bb8b92018a2dbc5cd00c500162dd8004885b16dc0024395885a0e523f2c30b0fc91e2e21b878a905f10a43c84829885620a23d8c4410f61136e29484da8e93116c3a447458a021d1238ec5330e391c2e183870a8ddb0a4c3764297852e0982416c567105712f4276482987ca036420943af87160eba2e7c5cf00c51d0e00287430bad17562d08583054a167c2c1816105660cc62ea8330904f036417b45b18b620012412c0430499208e2b385a0900f082411c425984b2201a410c0cf08410a3e1b084d4810b0214147481f8b2e134240ec4d11037165c17542d18a9209e215fc2d1057e01aa40cc0cf03fe0bda07ac0f506010f1e1e283c704ed204e2208812902f0ccc1a94815809e0492409c0b10f4520462ad84e0901f0f9c2cd480d86220d723fdc7fb05e9124e24984910ded0fce1f983f690170e0421045e58bca018a1cac4a5072a1042404c0cf0ebd201e10081c2900b1684401c56109f520061f4859a832b018c0ca85e58b92194c2f247ff8ab6136a3fec2090ace13c23fdc0cf023d1fe605883f88fef033c015811c8bab175403145cf8c9a173a3fac31106a51fce0e686e08ccb10e422086648fe3078434747ef85b61ba23f6c32506b11fae186835c876300ac1d847e987ca10a41fb43f38b2a0fcc26944db83ea136a3f3c3bf078a136a3f2c30105fe03b439047e3842e0bfa3f0c3c50b251f7e01180cc8fbb033c20947db86760ce403547d986be0ea235bc1e703b21a02341c6b70a46142c34146b78d6e19ea3ebc0b50f211c1e16987068fab10f43c847d387ca10523e8c3cd0b0d1f3e29884d68f9b033c3e5c483083d1f2621e877c8f8f07b412e82728f8b09740e547c3809a0952242c3eb090a10423e0c059034e054a2d6c6530b5a0012305c6510c151efe13f85828f7b013c12a47bb81a204122e2c6510b891c36183870c8c4318841db47b983c2145411e47b783fe0c123dac2db05ed1ece1e7839e8e1f0c0c18082990e1d1ec60588108884f0f9421387af86c20fea1d7c04f075d1eb626184c50be51eae1c584f28f53035406885b48f4f078437047a5879a0e823d1c2eb0b320fe23d0c48308451e7e06c82f48f3b04bc18d479b835a1c4a15bc2cd057a01aa0d7c2b7035e018a3ccc18909551dd622287748b97172c0314797897a13aa3cac05d04f1188e03186230ca617223c9c21b05fd1e461f283f88f1f0c941ab478d8a4a13623c5c0ab0ee91e261e684aa8f0f03cc181461b8c360eda3c2c0f10841144e1b0851309a91e0e0ff82368f0310ec0c881028eff02d423a877a8efb134c2ca83fa8ef710dc3bcc36107f91dde07883008eeb06243b9443f887e1dce01d81088ee303c418583008edf14a426c476d80ba054a3b5c0b107f51da605882ea8ecf043c12647658a6e164a3b1c37909bd18760ed823c8b730edc2dc861c8ec3017413d475f80761124082475d8a420f341cf475b81e20c0a3acc38b0a4e13e23abc503041208da0fec2090a1e08e20fdc1fb000e07f2301c1b305a60c341ad45d58b9e193430140b9800a02e42d686530ba91d561bc84008ea70dcc29384dc8ea303b4035474f85b60bd23a6c3270b450b0e161806a8e9703142034749808e0dd41d7474786be1bea30bc2d9058a01aa148c085052201aa2d7c5af0c2e0eda3a2c4bd09a11d0e32a85b08e830f4c2c3473f80e601c41a5473d8a821514267473b82e2126a39cc3e508251cde2cc83fa8e6b0a6412a473386e6135a398c5670b011cbe09880988c3318641db472d867e0c02389c3350e251cae24585a28e530aec0354727842e0cf417e472584aa071412b472386660c02390c21700d51c7e18e86948e3b0b2c0fa82568e37086c12947198716108238bc0bd080d084e10983028e2b0b6c1794713866e01aa386c2170e191c4610982fc851f0a3c387c16900d51c3619c82fc8e170b0410b82548e130dcc26e4707858201aa382c5510b0d1c0e1f283fa8e030e2c27c45df8caa177a356c5510a221352344c689058e0b2c35646898d120b5434946ff88ea10e41fe46fd897a140426946fb87ca10a41fd45f18c9a17c237cc5690ac61bde03183b70b96195430c46f58a5213d2379c20909d91bc621a86b28d6f143435b45c180c600fc2e486530b811bbe276859705ed174e30a85bf80c616fc2e946ed839208a2375c2cf06b11ba610482f28dcf0b5c02482548dcb0f942cd46e383ba13422dac00500c616c432a85ca8b6700142da85b28dc30b6c17545f3800a0edc2d986510c3516f600285bf0b7906be2e486530be5067e0d7819f00d51b7e296821b04a91b7610484ed0b2e0bca36dc20d0ad213b236cc471090a129a36bc42f088e198a36ac3730801) (ReplayFast.packedGroup 6 0x96c13945e583be07442d941978bca065a3e2c1ed0f89198e28d8662932b0b6c10482f6932714442c24921806a2482222c037088920d604f883491cb1654472499185b61da23e8c5210fa1111622287b2931f1494497401f860e007a49bc55d126d24c62938930906b0b8c41a4981859226023e7c5590f9d2636214873883930724113498b8a120ac411b498986e6101a218c0d90862229a4c3c36503d2134a4c2c507070623de47b8414904b0b4c412498386660bfa4c0c1f310491c0610d852f0e01237e245848711bd25fe29a84d692fb14a427c494d83ae253200fc70b042e0b044be801f049d25f603380510e1503d63ed80f500d525ee10b833d05fd25e62a884fe80870b4c021825692ef085427a497581e6108a4b9c3cf032612aa4b8c3cf095125be098815092db0d942f94173860605cc17f417782ee108a0b6c55103ce13fa04bc09702d925ae2b388cc92d307dc12b49679132172c4b2c48f0b4513fe25e84ff09a1258e027825692c3013412b416d82da03e2018c0ad006204224afc2210605257608f801d0245245e28d891692b702d4054866092b30c7c357495783ee25560f7800a852b0a5414c81ca92a702d4417491f923e0bda4a8c1e105be0274175494f87f61654267494d899a22841f383fa929711c424384a68b9317242cd494983fe09324a3c3cd094922f625f88bc928b159c276494381e2113c2104941827604fc255493f88e2121c25247c986c21f2249ec5ad0c0e0da238dc30b0e3524ee2f685b69273075c2d94427816a109a49ac1ad126924de165876081cf039c08d4935833a01aa499c44d083524c63ac82250f5524be2ad81f509b124b603980750b0d24ae0bd8102925301d403884a8924f0b6c3cf492580ce0142491c383082d24860c781068b6b081410085b4923f08bc082480b819e202a48ec105013e02bc2d848bb9176041a48dc8d105ed24661938714922f0d8440d491583c21352489c51503c208da488c49110dd243e1af8408921b15ac2b286f692170074011825292130f342838730920f07fc278490580720f4448240e181160382482c50707060e7a3cbc4ff0ace1e5a416c4ff1059240e110830492030f3425440f78842106c0ba809301ed23fe0ec823c91fb0e0c27848fb87ca104247cc54b0c35023e04780e0883b033c20e48f78b2a13aa3bac0a90ee9215e0f0885691eb0e0420b484f88de213a479c38309d523c61b588ef8b7a183a476c3cd0a421612475c5ff064520de1558836903702c440d48e98b3a12a2473c6db0f5123961f283e909de238e2d8861107090b5e14982d691c307a417542d783920982161c2d70585236e16d832705e9206e0f0881b11b5237e1c288dd8c26186a46dc1e109a5236627684eb040e23623e6c1030f9a129a46cc5d30709235e0b380f691ab101c1df8404814f00bc053810891a70c243ed82ff0602088c3a848c58a9e2312069c0d701a616d2468c2e105c616c2467c48b09492336245859e90bb104442e859e844b0a6c11248cb899e16541fb470388561c0a3c8c42b0f2123262a2859a8df3161c2c183d30df1231e1f483fa918b12fc37148c382aa057c25348c185120a0c11b48bf8ebe055421f48bd8c3613042d948bb85e208ea0f1c36703c61df2323c0e5020d17de2fb82b88aa7154c1dbc3b70c8d22e603b81088adf15bc2d048b788921ac245ac5650b4122ce03c8586916303fc11c41d38982074a457c52709b122b601b81088c3b00bc30e41cf839e080411b479d85e61e7417a48ab831a16da454c02f03c608f2453c18902052296144823a914701741e448a18a96133431085bd07d2027c1fd46238b06161c144862307a9227e154823c913b00d40c3810891370a7c1ac4899865e0cb42e5489783c220720e9c1d309a122560ae8102912700d40c681089123062c25548498b0e21241e985ca8b7321fc2dc83f8911f08dc008823a911b00ec11c488b88de129a244c489094d18d6158834a8bff00142ff45b98b7218d423b488990fe16ec2e7862f0c7612541f2847707f1221e09e83f8910b21fc24a4883853e08da440c18102be040a43fc3e708ca0fe243ec48b01c911ae1f3846f090e11aa43dc3e507d21d0e3a180e490f316ec2e586070b620fa41b583fa82b3055c0ac85a290ef17940cc48499092160a43ac56b0b41032e00380ca90e717b41084871890621be2b3859e90db152c25f84d090d70f9c23783f8869b0c0c1a6830490d315942a585828f9f0dc43e7486786e2149c26b4865846e07fc27a48638306040a430c35d06ae0cec15b485f83fe033c18247f183b21fc242ec3810ac213ca42dc48f01c92166194832b0b6d215e25e850309a12156067810490a710ec055847507f1214614d8578909f029405b85f28fa30aac2a887d0909b11bc310484b8ac2160a424c5650c31211e2c385850a92158426b84f3108b0d7c1c0839a908716dc30983869083082428184bd09dd20fe28d883d86c21df241dc487091e1bda41cc035031e042241bc03b0a4208f241ac3e901a20242419c035056608f2418c3e907f1144e2a885128ebb00ec222875c8f3b081410087a88f1308040e782388de3174c1c4466383ba08f232ac33306120d4c15b80ed0601194e163830d06a5194632886f10cbd194621984490cc5193622384430cbd190e02583e1010d)) (q (ReplayFast.packedGroup 6 0x65a337c31f0cdd19a6149822689ff122c4c641738d921ce4360408f88ea1f5a00dc08f003627ac185821b05fe0c94353872b0d51023e365801b011e0c2c10d831f063a19a418187c509fe03a44c0800a822b086c395832505fd023e00d89eb022a1094185821b09c60bb407d83ef08be0e4c027852f011e095415d82c902e601aa441c18b12e1006e357801b0d95213e253846f0c31006e4e8801b08b6115421286c1107f1c7c08686c913fe122c4fd898d0016033c02d89f502a620fc4f7468d891623ea047c31d0d1a122c1f2898d08220e1c30886150bba20fc253846f0c32233439585450656023c2cd483f868a1caa00dc01b13a11e0e38f834513de0c5a00dc01b02290c5e06189fb029210241bd800a822b04d4360871f018627ec086800b00b627143e08153022627c200dc3ef08be03c400d811512be27fa00dc01b022e046418b877b821a1c7a18cc1ff11050c5e34283ef13f6117c07889d30d72002c291831900b6054c0a583bf062e00a418281cd0f050fce0f0836109a6010441f816f897e1304427404186c20fcc3bd401b87de117c07889f306060c0408d82230442006c03589fb0082002a00dc06502de006a500c12f00d60c5c11182fe863304344ff829f05620c6436949f3822627ca18cc10d13f6002c02d814b0632267a4ffc0bb13fb030400549fb81d21cba4fcc22313ef0cf418249f5822e27ce0d3870e93e3045c387473b81e6026439d897493ab03cc4ea809888330e0420c839f0056046a4f7c46d094d020e041858c93db030402081a7023927ae078895c8e970c2c10d82fc86ff0dfc3a549e986fe07e426f49e78366068403544dd86e21372077c11f024a03bc024806a93cb069c03549e3809601aa4f0c2b111d92576185821b06050216022895d02420214011824c916f110445b492b92560d4a4efc37909b91e2e3c586b8906f076441b49dd8a46146435a437586ea100a4edc15d020d27660fa84dc8fe307fc35bc32505f919d635b87f10ce9275e2ad873293ab1cec20f49d38e3e1aba1bec55f03f20df427049d192b219ca4e7c0b10f01009620080250809273622686d49397033c39149c98a2a13424e3c6950ab61b4a4e2c6c11387120433949c186c21daa15ac2b5069526fe03a858491230f4c44846018c020c8a4dec5bd0c2926ee1c1841080a704fc09d84a68037052c00d805293730c240d483528e73122c39c49b78bf60c8a49dc93b0421221e09d8886936b13040e149b3819e105a4d8c1e1047926ae01e85c50b6d269e10482f8933707cc4cd440d8b361034277487383b208da394c30901e21c8a316c33306ad188e0f082388bff0b8c06882f68a7f09a437044ff82e60c4e4bd806a822305ec1a540f98442002448182ff022203e2148c3e501b2105213cc0a50b61043608682790aba1b4a13cc10d04ba01744d7827904ee07b434286d3057e04bc316831b0a7e021404d814a821b097402e89af037a17fc08687c704ee09cc2a481cd0d9e1a1428882b1047a08dc27f89150b0e160c31180750ad60c9c4398858821b052436085ff00ba0a7c39481ed038a0a444d38325064e1a8417f83050626033c08680f10222054c364847f131a122c36549a7934e147c14f8729039a17fc11e8237037a0d2c39f85a10ad6159c4d582110dc21d3c05b80a502aa16d24d5c5ef02b2018a4d3c29f0e5207b434247298bfe097402e89af04f2152436789a70d0a1ca43cd812f0da20c6c2b383250b41269e28885870b0615ac2b386d1039607fc110823b111e1a8403a832705e60be41a588d102aa172a2ffc6af0523052412e805d135e06f409a8341057a1f1c13981cd04ee152413186c10d9e1a1428c87f5122a165c1b382eb064602942ff414984ba01744d78263037a04d40a4879b0d0a0a4419289ab039607344d38277133e152436786d30a321fd448a859705d6168400b856b0c461abc19183330e2617ec2fe86a100da16cc2e780db0e9d188e2d182b10696244c11e858700f205641cc84a30c45269e148805d010a269a4d5c29102921e6c02e868504ba26bc0ff81c504e60a7c04289ab02de0afc36789130da50a460a4879b00ba1a1412e89af0522071411082790c62026c29fc6cf074f1e9c350429184ba0c6c097848102921e6c02e8685135e072c0e686cf0a320e9c15e82bf0522054c04d80c30dc20c4c17f86a0874f09dc1e3854901362072148c291028a13d42028409074e14fa3cdc2150f8905263cd805d04ba0c6c097872902921a12394c7c705a30b24394414984ba1e6c18d89ad00ba08ac4d8809b018605140a482d08feb09dc1398549039a1342168c25d0d9e0b44368414984ba0c6c09782b702921fd2168c1e104560c4c37086a105fe215c0e282d0936301742408631081209e41af81cd0d9e1bf4368414984ba0c6c097805d056e0d6413b8273133e16a41e081c502920c1422580968f3701743cd89a7862e26aa3cdc25d00ba02144d3899f0f3605ec19286850d5e1b3631a86d28d3f1b343d3869e935f07c42af8278935b07c42af8762935326a41a549ab8902053a4d4c1910ccd269e02e87c6829310040a484068f6700e43d9494d816223844a682ea934b02bc0f149a3813e20c22f5c5b10bd608424d0c3350635267e2ae8276933b145c1b0843d129d266e02d827a9333168c145859e932f) (ReplayFast.packedGroup 6 0x216042841902e70c4c36440858d0a106400d830f010205dc15780fb08160384193808100360214153838b10420be2042c43913ba05cc21c80850d9d05de1878327063a236c34a80cf021a089c0bb800b023e016c0fc817b03361e5436642f985f207fc40242a7854e1a7c46d8227021a026c067800b008e0482157c32701f61af446d8715063a089c3d382010d16022c05c810d001a002a0b9c3270d6a1c540f087a702e6029405b82af0b6a123c3a6441980361a82113c0bb044d0efe05a87a307f20fa42f2408193a21b2c357808100361a84189844f0d910e761bc840881031b2c34280810d5d0e6e253866909490206040801b064e1a82113c0eb0e5d0206357822701010c4e245874c844f11541134293937a0e1a113c72b0d91020604086c0832725cc46186f1073a0e6c118834b0946168a040c08102df148c35c408583c20d843d3804102de134a040c01b01021a8422f8193084a1ae418e874f0e2a1c7c06781ff07e605dc08686cf010a1b4c4e3852509ae1e34013872f001502162128635079a27840bd84191005020600d80810726115439580850d890206341801b0d42117c20580fb01021b42112c4f909e60714112419780f2065a0c9c01b061d061603b822682e714641a58237047a06140c982050b6e171401e800f03c5045602d8153077e00a2042c0fb010a115434e867f01c314341938080810b1a6433d83270d06020610486e9134e1b7417185a30ae2123c07185d70bb623442e782af111d006e36580e100360204042830b022a1b22040c9d101020a4c04080e10616006c0b9853b01da191402483128c8b14ec07680c3061604940d383128a77030c185811f12a61c3a0b9c6c909160c2c36883a50d72013c29d80cf02e514ee185821313fe0482040c0e1003602044e84485818a002a1d4c52912ae1c6a042c21b061603c43c3874b0426021400540818616020405d83a8877705b434543a9861603c4040821313f90e96285838313661c42070c0e10d950e8e0ae8412867b24a411d40e181c21aba18bc46d0f4503860708177863e05dc33942a7863a1a42070c9d1062e038400d86d1085e122c15380cf131a1cac3c186c0854f1cbc153431793a20384364801b01e2275436882a793f21c7c086800b00b627b4035812f0e71038607086ca85331b6437b429586e614c41d44293885e1b22040c0f10242047c040870e846b030c4e840e181c21aba113c07b095103864e880e10e3e04d436089c5062d0386357831f0ce603840bbc77b13fd0386357843902ee122c1f287dd02ee1a1407d82ed0d1a122c4c6840b09c60e4400d872b0a1a0c94195872d0686089c08e817b09520f2c1d5835f0df602dc05282e901c208dc2eb82030b61089e01587b7047505de0bb86c8843b121c445417792be006c14c83a5043a05dc27180f1005601a419f830503fe089c08686950d0a0a9c0ec823482ef006c2718177043a27541d1421d8a76006c271817713aa03c408e819b034e01ac149800b043a0a54182429380d60cf418281ff051a0a4c1dd8645001a19d424286810a021e5c33644858a1a0c744c584850d1d0eee1bb84e107760eca322c05b04e514ee00d84e302ee2754078853b008e0e8c00581c5067e0c121d1c04701e20e8c4f1453b89c605dc4ea80f1023a05ec0cd81a700d60e8c01383b307961f2c25443a587021e1214cc01b09c605dc14c83a50f090a6600d84e302ee2754078811d0336069c03582990747002c10e89f6853310841d1838109fa138c0068299098e14ec2be86450052016c33a866d863a1212322c57d098e00340e681fb04c6121625e874509d615b42aa86450c8218f440785ae853310841d18381090a00a402d8299063a1a3a14cc4fd0a620a642b384f103fe208c1928304890b1b3c0fc871e85330c743494177871e1e1200dc01b0d95023e4a987208037006c0bb808f0906122c35380f108aa0e3c211408f82ee006c3558425011e033c07886a705321a9422d89230d450a664c686a6811f05dc00d86ab090a0c2c21282990cda19bc353808f0d4a116c351850b07061c4620885950b461fc4277408f8d4e1094047429982ee121438882990d491c46242830b07de19bc22f804f0e2119be242866f064a1dc2390c19b00d519be00d8455071e1f5a14cc30b0186254c3938299067e01aa0bbc83f003610943378177019e03c439086d10d92105c396c3830d7119be22d86c082ef20fc242801b071e05dc22f866f0e43122c364466f93a2030c39082998616254c396829882ef05dc227866e92a701240d3811a82ef0c2c10989ff02ed20fe41f845512be1b242458953019e26324afc31f0ce5254e242804f06161c46393871113fe046c0cd89e48e231c84388483f87de006c1c7845f01e21e8424283ef08be1dc4390c3250b450a6639082fc82ef03c41858301060627cc14c811b009205dc03547958ab60afc13d41c985260722242c4850d5d1cee25281590cd301e40ca44858d962744342801b0cd21cec360845b0d06109400d873b0d82116c36886c90d720e0c466872b090a1ecc2b6857106561bda39dc425107d19a622786c100361154341871f084a115435c83f30d9e0e3c078810d13ea27fc39d800b00b607e40a98953060a0f14334879492a70c943ebc7a10b451f1623a89528e73066c0a546a980e2))) (q (q (ReplayFast.packedGroup 6 0x17cc30980dd070e1052149c42907ca263420880dd052510de209841101be210a020c361086e145c3be80a5016e0abc0204345868a06520afc15f0e9d00360da89e7001919961c1850b09dd19160ab89da8c6b1ae4313c7530da117a62ac85928bc300dc03e43af86f20eba2dcc7a1120116b6067874e8b5707a449c42af88de0aba28dc1df0dc1013602683ac88ff1414276434987ce0fe2194c67308fe1b2a161c1571129067e161804d010d060602e815080bf01744b74003863e017c0c0844100060d04014871f0d0a2744367855d093e0434165899b001604c423f83290b460c940cf831a86530434165899b00160224058887f0652073449b432981621e8c175859905ba1dac1b3801080bf06042208003093e1b3c28c80b103c2017c40d87a3103a16842d183f10a8216e20c0c029063e146c38f80290882000c24f86730162224c19485ab0d72148c01d843f00be06041a485a10b46229444445ab8a620dc44084329816211040e687a305d611b42cc876b06be0ca228dc6850e3e14cc4974507821a1a1a20ec3710839140e18f86670a060c742f086728a070d0400680030cc113ae17982f5041a082c3d4443b86de100220ec55909c1067e12d805d033d0ebe2ac84d686eb130c275434b8a0e142433d434383fe20b2012c02508090cae1e18402804b009405f800a86530f6c2ae88a282e714d438440c5818a0dd2019c03302e50be605f80c700150ad636480f10ccd056e0ad85a284f302dc13c4041886e0102147c517051d08ce29782328287146c0a142478a060be2119c455075d089e29489d883db14944eb4197893e07b20c6c51f047500a6001849f032e1b4c01484410162089c0c6831f0b4622041194227864a0c9c350831f0ce6089c067871f06860c04182821b048e090436887610ace14142a48582844f02c42208345020507ae46882f480531b4c0cb80030682199c0f5871f13a206ac08689ff056a1a8411386c90b5a002c02281f300b600a40a9835f0bd1089e4ff81ab08a6089c005804511b6033c08e42b5821a27fc0d5830b10461b4423f843a83d7199c0018341064a0c9c194832b0d421dc418586c90f261b4438f89d1068607ac20e845d0d7106360c682b4832f0d042d58003093e1a1436982b1063e017c1a58197016211040c0818d046716842d1856b1111065e342800300be0ac41a5831f093e208c2d081590da215ac35487b9032e1b3a02fc31f06520cac31380b10882224c1a2885900be1ec431e823305d5189e3398667063a17860d58695021a27fc23f876c832f147c158834b0cce000c24f85a10b4605642b585e1032e1aa42c3823d0a92073426f88af06be1ae421e83a08bd311b43f445e1890605ec09d813d105e1b2422984b7077212e22e6c85f020d07ae08689ff0356049402285ad001500f601e81eb07a917160c088aa833f067c0a745ad826211fc0a64547807608ea29dc5370586137410b824e89bb14dc161896100d5128e024812488771f04500814c883b0e0c2b385071222161427583d109861bda20cc59d11ed0fce0ee897880070d041f78002815f00641fe405f815e017a0fcc1f90f290fb601d852304790f5e37f8109002600fa189c7d907ed000e00186ae85cb0a1c27642bb88ea1e8a01fc43b07fa12ac084807507320f5c01f81eb8b8e189a0e0c3670c7906fe4948106833718f41f6859a832307fc072c02b04a1017e0178108802316cc319847680071b04006866713a2274c05886cb03da06443c0810900be0b940088003064e0bcc4d4873f037d000e0c880b10212017c00882e5039a1e0418e819b06560ca4119868506261b3c00180370d7214d426e4003865621642ec85e903d6000c0e086e501c908ce00880b103c200d401d81d110f1066e0e680b1032204244d4829f04660c4c367855f0ec1017e058886b032204243c086e105d60fcc02f819b006a00bc31e8859057506fe0df827f0f510fce2cc82dd05be1dac00985b10b5a175c303836b07320e5c254868d10b50c4e0c880b1139e1ec402f80e105d6075c1f9832b10f60c4a1f9c0b105d6075c07089cf0626259443d43138ed613242cd405f8b320b7416f89c10ed60d9c2d885c30bae00fc02f887d12510aee2d085410c3508d624385a283db111c3328660833714640f0881d09aa134400b88bd12a20294330419383a221ea0b9c0390b69003600686ca822b07b410a8250811f145c39e401b8b7a1732006c00d00361abc04786a102e61a8438f832713a2236c11a80cf008a030402d81f313da064c08a408f92b21abc35086730e3e05cc11a80450182016c0f9808f0ce61c7c0cd8235844e0434005419b83e604520c9c17b03360d2c035829f132d05262b68546822f06fc10740e1816e238205cc0a5118d023e0898117011e021615d8996801b1b2c00686ae8103122c21784a6801b006c00681730d41003600d808501021a1420586a101c20c7c339831d07de03ec34a86cf03c21b84113814911b62464005808b0402003405c40e181f6038411a8405080e11b41af8373064e1ae4221852311b624641028192861f24342d0418b814a20c20a1c43707e504ae104850d09e21bbc1c0841c80df11d405a83bf07f217842db83e9031604ac255806f02850be6104882a855f0fd4153c8bd09a50216357831f010a19ca0bbc88f0079) (ReplayFast.packedGroup 6 0x1e41f283f7072a10da03cc079094d014e02986e089ef07fc17888f509ed203e48688cc900b082428684e7081a0bbe2cc82ef0825103620682f689cf122c2ca841109ce233203cc07909490cf624588050679201e2d381b706b52016245818487ab0c1c16a83d50b4e0d521eac5a707a91ffe08187ff0209200e183821b13051fde0ef80ad0dc107ae46881eb05e6034410085b08fc707843d14675806a19d2311c2db0c461fdc17b4789864a1fba3b2c58504d6160207ac7db0fc603d2146c28d0451138e2de84730c4100b6159802d04790ea627180e9075117e628588f289f701b427543a58866122c1d244d583fe0e0427d4369855607742888551073216ec2c3823d09aa0f341e9801306d217e44b343d58fb606e434f43998a2215440ee82ab047a13542c3892d00260e641ea42cb85961d923bbc1a5037201aa317c4790b5e18ba0edc20900761c6c2a3878903b60a8415487a88b2314dc2c8464b8c9615ca025c0f1061206dc091804b0fb61dda3ffc07110ed1fc61b8897e8f570f342b3890904d61612064c135019115a62b487aa8c2718e431b86130c320e141ba47338a4e1cca3dbc38b126516461ee8592896712cc25d816b037201ac30b85750b211d9e22e81b7097515be0c4856e868b055c1a2471b8a1e1c6a38bc30d0ecd1b2e22d87168ad30c243db45218a1215a201cc5210071067e032819e8bc314dc2f0416982d21fc2251c30d094503ae22a80ea8d3f0c1c34f400d80ce003224fc5330ffd031622d80c488bf127c22f4463893e118a0ddc49f0375118624f84608937127c24d4499893e126225cc4b90d9512d625a86ca896f12dc36544b389661b2a25dc4bb0d9506d60da86ca837306e436541a383461b2a0d2c1a50d9506de0db86ca8897112c36544b189621b2a229c4530d95114622886ca88bb117436543e387c61b2a257c4af0d950f7e1ef86ca87bb0f743654497892e1b2a256c4ad0d950f6e1ed86ca88f711ec36543d987b21b2a23ec47d0d9506ae0d586ca8b4f169c365445988b21b2a0d8c1b10d95115e22b86ca8d8b0e2c27c45f583ea1b422f0c2d50cd917161e785e08aa7031c240837b08110e5e3628552857301dc2fa85c5057107f637e81fd072e21023b3c9e7042e1d9c38647f182ce0c023f4c53712c5182e298870887ab0da430583d4894706cc25147bd83661d2a38bc37302e607bc0fb8717001519b618687bc857b0af415b8271025e19b23dbc7b70342185a075c38b01d51f7622687188d5b079c35647d98092048a3ebc7db0fc91f2e4f381228f7f0cb42b587bf0e291b7e0848105030e1ea2181c21b0dbe0c0c01588548f6f1eac1aa833913cd1eae184835706ba0b643ed47a1855621ca3cdc26f04d2160a3ccc30d069e1c1c3cbc0ed05f91ade2b385050706241c35b4795817202dc45e475784120b6c17b87ef02ba1d5c311828100e626aa166c2cd0c1a068415b466b847209a411d45078a0e19aa3c9c48f02b2129a3c8c0a9114d1dbe1558582809b14dc1f0804c8d6f159c4c280cf0d6e208a368c76f0da11a1e34386d08f1b25dc36847878f261b4208ac1150da10ea61d486d0844b089436846f58dea1b42113c2270da108ce11986d089c7257436841c989c6072207cc0f90da107b60f686d08e031c0436847858f361b423c1c97d0da11e064c786d08ef71eac368476d92061b423acc9310da11d4e3c686d08e9b2174368474b91a61b4239fc8670da11cf645786d08e732194368472f908e1b42341c4e30d05136e26d86d08e5b1d6436847198e321b4210fc21f0da1088e11186d0843308643684215842a1b42110c2210da10e2e1c586d08aeb15d4368421b84361b42296c52d0da114a629486d08a5f14bc36845278a4e1b42295c52b0da11bb627186ec8453138c11444fb89f61b4227bc4f70da113d627a86d089f313e436844f389e61b422bbc4e30aed0e4627183908af7138c2bd453989c614e21c7c4e3071d1b7e36f86d08a4b1494368453d89c614f2393c0b103ce1b82390c35906ae0b1c188471f846e01cc11c471b8076201a0dfc18f037d1c4605688e08e1f02c43c846fb81aa218a316c3090c591b9616a8358899313241f8859a8d9b16dc36686f682ff0f3449f848b0952220c0bf86b48227279c089870c8db3013c18682568d9b16ac43646c58b56186a352c4750d491ad6486859e8b53127c2d442cd86ba0d5c16687128d530d5c354835c8d570d6419983108d530b6438946a7861a1832351c3331371011602289688c3b113c2024607855618722ddc32d10e905f606a817d020515be22080ab0212040c37f886b0d460e6403a80d500260dac30385bb0b5e0cb42b746a582fe129a351c4750f311a7e1ae835706761c1a336c66d029d1a462af84de8d1f09ac13783ec8d1b063c01a84ab00f608f2345c5430b351a1e027852f04a51a0615282b30b9d03ae07584208c1b0d741aa81b30e25038e17b82f302ba038a085c10b0126235a117c3690c1a17ba08bc22f022d15a62b4820709e100e601c8675856608ea218c0a9086119be0e681e70d12095a312c93d09a5105606c83e5082a20a417b879f04020824102816110860e1c01a891d0c21151e28785468c17182c312465b821a196a2b1c48b082d0dd62b183748cdb24d412d89a08833106420b466988520f9414984910c36)) (q (ReplayFast.packedGroup 6 0x9e01387868bc710f433045d78ab61a52141c587050616020fac53503ea1b62284c86f0a12159c1e683d30916123c46c84c31076237c29045ad891e0cbc461815b02b2058a13cc36f04f116461ee876683e307c434a458983ea1a52246c7250451088e111806a874712341d14079933201e42e54577898a080c4a2456f90221a522b4c8610d29158e19788990b6a246a2a2c2090de61bbc26287a889cb0b3c34a42bf857e267a255c5b301be16da1f5c3831376105c1f580d70ded12962a7861888d31394255446788d2119c25244e7890e167a272c4650951132e13582690e890fde23783f685cb0a2c17244c9855a1d020b9c1ef02e512be3cd86e089470aac382449d87a2161a24dc449129a117a244c86b0be5117e058899c807f062423a80b105b615bc40983ab0f4e1c440eb86ff10d6268c01f84ab114216cc26583d30f7e16da094c5f30c4220d42f1812887c315f42d443df89ca1c621d5c183065e0eaa1ddc45d036e04921d9c1890c0909e623d8400848b16c4122418d889610120c5c5bf109902be0c585b104f202bc370417782ee06321d5c0d502b6123c0b1434f8006140a1a1c4570da90ce62d6811a86170124389417182e2126a16cc18309110a7601b87a8836706cc16c8086802b15d414e400f801e005411c42ff8992253a129c535009e13dc40c825285fb185c3f642fb81b21ed217bc1cd04390b8e03b88b2845b175c159822d0b96038c06f82f684971434379424985c62002122c8990f39090e2cf85a1065e125211fc61706b10876291888c834b169c1ab81a506a9085e0db845d00960d5c19d87db093a0f7a0d2c1a50c2d009e10d852f004d084e2d3859082eb11340ba41f786f2135a0e3c78706860bfa0e2c1ff1056086a0dac52f09cd067e243821d13321cea0bac38b0e32044c20d411f8a121ff2089c1750935043e1d9844d072103c62d3877706b503161f0819e809b112c2104027860e0cec3ed87070f850036364800d00421aba006c31f061603c43b8833f12f601ac024800d023619cc18580f1042627fa010c2490042092c1858243021e1512010c30b004e1d6c124804d075603a401080c50046002a062c04d09461f5a010c04d1006009c18585730e0e095412481c7022614dc010811f067215dc14e4021804e0c2c2b987070492008402683ab01d20312089c24903de071c0108113087201341d580cf004e0c2c2b9870704aa13f440181cd0a7206d42c481c5024a026c27f86c3107a1aca0e2c9e706a20a720dac027061615cc3838255049207bc40185690a71044e18580270ae61c1c124804d036e04941d580e9004203161f786a30fbd01360898027061615cc3838816804f0ccc1858249042e279c11f835280430c2c122870b13ce0714010800b01d20ccc17e8249047e06d2010c245069e1c2c4f3824910060c2c0fb8027004600842b1811f01da03c4383806b0722095431482fb0c0612bc22f804d01890d3e0e2870b13ce092418583bb0046158c0768707069e09520e2c2490616071439287070ae70cec3cb43bb8c02002a1d5c30b0ae503161c8802703e60eec22d80c507720eaa1ddc6bf07761af2300c0e9017a158a122c249048a0c2c4c145738e1a1f2a2b1c30b0e1a279c08d424384920c2c12180490fb60bf227bc04f08ba048a124c2490d3e207438b434f85f60d4a124c34f0ac6085c4f3830b0ae6048c024824909ed15ce2b1821713ce0c2c07682fb0e0e0d4a08fc9e70616128c3a8811e8ac70c2c3cc8717049a151602484f78fb60d4a25cc04912910d3e25c82d3069e1f9225cc1130616205a242c4850d8106d61858352834706d40d1806a87bf06d41ef84b889d307fc3da44e7842a1b12272c0cf0f6910de22b83dd0975104e3008620872b169c372433d8922104a177c45d10290af62f285b682ff19c415e8692822f05fc39583270d5e045c217832f091605ec0d489e7094e12a433984710796014c0e682ef0da60b1419e880509ce1a1418687e90d720e0c33282f10ac50cf636982c5039a15d419e868503c2076436789c710610cf6162830d0a5a086412742ef87a6203a0bfc72b064e1abc1778117085e0c942458395067a19cc02981cd086e15f42d48357061a1a140f086cf02fe18d221bc1cd0da6103434281e103b21b3c4e38752872b1cac19386af09ca045a19ec2ef022e030c217848b0e560c9c197832d01f604d41cd846d0d5e0fbc1928395125210dc35c83cf067a23342b084f709fa243c1d0433d885e0cf221bc0c308b623521cac48b064e0cbc196839b1132018c0ca86090c9e11e41da83eb119a10dc480857285df045c16d842f0e560cb4197832709161abc36087c5131a19cc17881a909d20e5421783e50a8a122c47d832508de0bbc37b833d8cae1b4c20686850a460cf232bc57d007216a4342830d06ad151646488cc85df0bbc46644e9822e1cac19386af0d821f1433981a909cb0c944b588050da61a14206c30d107d0bbe2cd84e7081906fe32b865b05f1045e217872b065a0cbc245840b0cce03644148431037e1ed420b86c100c617bc46682ef09d20e4c23089c5080a026c3708117020910362a288dd070d0bbe24580d9037e105c24582ef065a0cbc42184e709ca13a4206483f85aa0d4a418c5250b19207616089e6900b1cac245842f1009206e22d86d4872b) (ReplayFast.packedGroup 6 0x33c254810707960ec2237c2d50b4e1922046c46f0119196e2da8236875b054c339410f821e0eb232bc5590da503d618380f48cab11ec3aa44c384b61ddc261465380061aba1a1c5110a3a1b3c1a186b88347207c3b440ef8346114c077464f83b21b82325c4bf0a9e1342324c1b70fd50b0618682c106a51206364839b822e1a82139c39b0b09022e2d6808b04e616743f7439b879a1ae2168c8ff0d0909ce4cc839a83e70b440f98272857f096c15f408583e6021202fc48100bd190622689888c6b185c403462982aa0bd2119c2330d3918864cc864a8c17057c0ac8900835706ac33945f792d61b22061c0c30ce5009601286728b8305f43df86df125a17022fac6fb05b60bac388849b129a075c3df85f50f52170408245f5831e24b43d845e983a2080437088b10f690dde1bb82328bbf0a2c1a9447d88fa19ca2eec439016a21aa0d8c1b10ce506e6192871306a21d3c2d480cf0371174e13f82810e29171e2d3877707a506e622c830d0fb106962d381b90349170e2df863e87430f3422183a083eb175c3a941b5858e07d2075c1b501d6002a2d7c1b7068d070e10581c28b23169c2c843b7876e1552118c5010ace20b428484e7040e264c39882b30462152c41186450ded157e3de83468abb08d424389990661156e19983d282ef07c40bb455785aa0c1c181454587b617a2287c2db0d4112360aa887683731c4c0dc86a88007199c00186c08857143c4794255891a0952051c3e901460fe2200c42b09221d321e0c3c1078a10020fac1f50d290afe15f869485970b2c34a453f93d21a5202fc05f0d290b36166869485a30b4434a452f8bea1a52113c2270d29136e26d8694822b045434a44fb8f0a1a520f6c1ed0d29130e3908694810b021434a449f893e1a520c0c1810d2907e60fc869484c7098c4e944a78f021a52086c10d0d290df61be8694892f267c34a446b8fea1a52212c9ad0d29103e4d7869485af098c16b43d38dd61a521e3c6530d290ade15b869486b70f1c34a43478caa1a5219cc7c70d290a5e1318296866f1f0434a43138e3a1a5202cc0590d2909c6138869480b7016c34a425d84ba1a52163c2c70d290986131826084ef09dc34a405d80ba1a52185c55f0d2907ee13181fa84eb09d434a427b84f61a5217ec55d0d2907ce0f9869485930b2434a4035806a227a04fc09f0f750ba619284fb0e2500fe220803e859f0d9c2f942bd866e1c1a145c32506160ce212dc25b0d290a26144828b0e29057e0b0815e801f082400787a684e709cc34a413781d60e2c29781b50e92002a006c00d0e5219fa093c697001a19e2046c48708d61e4c03c886b094e177c09b808d024d092e2b380d4845b16bc320855681ff169c241849705fa168a038c19500e201dc11d40d581aa022c07f84530459091e241859e823f048c049812481ff03fc364811f132a103c43741db856626fa07fc39101160354104850d0d921b4c47e86b908ba0f7412386cf052a1b040ed80ff0d5d076e2d3842907ca23f435c845d07ba1644298846d062503fe19381da801f07840078756811703fc212808b045b082428686ef101613c20bbc6910d29022e104850d0dde03fc217824b0b2e035407d844309e20e1430a85dd01c6022c0ed815d048e10e436186bb0d661b840e6860b02ee1b1a0edc50d0db904ae36486b9139a1b0207fc50d0dba0c9c12585970a1a1b7410486ef02ba035407d80ff025608dc38f82810b9e176c08b80e3011614fa095c1d901ff092c26285970a1a1b7410486ef02ba035407d80ff039a08dc0ed86810bb604ac071808b0dc104ae0ae80dd045903fe09586290496131428686dd04121bbc0ae84f101aa03ec369817701ba08b407f8236845b0a0415985b70b66003c28d41778a1a08ac0bb8281056616fc30a838507260f3429e85810a92136207fc24b0986143436e82090dde0574278824701aa03ec07f80dd02ee0a0415985bf0c2a19241c283cd0aae16020bbc8ed0b0a0e141e986150b8e05da07fc1df0496130c26285970a1a1b74104824701aa03ec2d880fe8257143436e82090dde05742be81db039a04aa0edc2370e3e0a04031412b8d2a18a42ad850d0dba0824377815d01aa1abc167811709ce167c19686c9090604ac22786c100de1d8433940ff81fe0a0411640ff91da08ec2c1858500ea05dc2ab861f0b850356104850d0dde199c0ed82bd088e13c42ff80d50496131436e8621050218d41c2871b007603fc17487a5003215120edc2090a1a036437740ff8a1a0824310828101aa03fc1c286110c2a16c42df802f001e22e207fc28101aa0824286871b03b60ba407f8063068e1dca174c07705d21dca031c0630bed0af61ad850d0cce082433a85d30bfe1bbc2a3871b01aa0a9415e45d38a1a082433a85ff049613c437784c50c420e1406a82a50ba50d6e314835b0cae1b241c9838f0896082428688210ddd0d6e28682090cce18a4327822b05da1b0436980030d5e092c2d38595098a130c2ff86dd0dde13c419280d50c420a7c140865b0ce606c4188835a8cb702ac44e83f908e61bda327c4490c9e195e35c86c908f62732327c4410d8118d630886150b6216fc00788388c53091c36746218a8e223c47140ff81fe03f400788bb05021ea20f1c0b703c5180e3ed83548c030b6c28880e110da1d1426884c10cd1)))) (q (q (q (ReplayFast.packedGroup 6 0xadc3014145835a01aa076c0ed02f104ce21788ce8247148c0ee411b88a61b22085c0d9019e0bc410481eb0c221b243ee83890f661ae2075c03b0561039e01d8662812b1f14360409380b603041d6407f80421a1418480670556076411b81ff130500c635c844300fe256435086b90456019c1a080310126199a018c443076606240548791057e11c40188109064203443d680370db6239c0d786f7041611fc2a086f881270c342be83210b520b3203fc959008b0084183866713961e42021c00712160a3402240238d0a1ae43678535008601fc0758535004501fe34286b90a6a1b143648667086a01fc3608653004e024c350407f8e66189c0e680490d5e009c35086e1013618c2021c6cf0d0a1ae40ff821b0d42010c364809500fe086c35081ff0a6a1b2c02787b5019e03ac360834f0f8a1abc0d4830d024501fe10d86a1042a08640ff80e70d96013c22e86c1069e1abc3e2830d13ce1ed4067807f0235039e10d86a103fe025617d866680871b3c29a857d01ce010a033c5050a3e147434286b900ce042c333809503fe086c35082fb0d9211441ef410b8a3a1ae428886cf0a3e1a14282806709fa03ae064806881cf0ddc07540c9809e0ea4350845d061a06dc1dd84f7023e033c27486871216255204ac5050a221b3c27e851d0d721b1436480670a3e1a1433380490d5e009c35080950d820dcc1a18421044d025621a809385220e0427c40678a3a1ae428f86850a221b3c28284fd00ce1b1436480230cce10bc02486af004e1a8421880d90f060e043e989c50d82189c1b98409017e255a011c6c50d921b2c02783a90d821a841a780230d5e0c344f3866d0f8a1a1c38389570176039a033c51d0d72147c34285110d9e14140ff8219042a086c35080670d96013c1a786af061a279c0da87b5019e046c190807f818202ec005406980921aba033c5050a3e1a1428e86b909fa15f4021c66704361a8410c81ff0f6a036436485790ef5008e10c86c5022e1b2200ec6c10186007419082c6803b1b041a9810b003a06a405e848513ce068412f8133063500761a983550136019c00e807f035a008c0648009012a024c180831b0d4209842d482fd0fe609ea011c0070046010c41280670cce05ec04d84470206033c03487230d4101a61768229028900761a9806706aa01ac0b48165063601a4011801d04ae093437681458a5a16a2034c35300ce01ac0b486a102ce05ac1aa809b022e16a436482f908461b84028838f039a14b412b406780ce01a409a80c7017e0514005825f0635042e1aa83530eee12b4258897b0d42042c153841f0d910a9e04d82a70cce036421a892a854f06dc1a9428b864a0ccc49386a0824b008418686a10dc2026c09086b9024a06a414583c706a60d5c20687070da616a40978513029a11f4360428b80421a84370809b061a0a2a092c1210d72008435086e1061a028419080b3016a0b1c36082cd05ea04ec04d80210d42110c08b894b0d920a9c227835f080d048601086a10dc2026c186804f0776045c3648455024a04840d480cf06421ed40ff82cd0bc216a2234c45711a90e160f382c7039a1ae42d48537049e07fc1c2819d06a60c9419d87150d410e160ff86b909ba14ec10c86a1097a13bc08b838486570b6c40186a085eb11bc0db81b906a50b4e22788d4809b02a404d82db097a102c0268899038e063c1e784690b91071e23e844b036203d619583ac809b102c16d84bd07260e3c17a80cf009a08d42e440f18042199c183833301ea1c8c4bd81c705a6033c36980f10f2206b41a944c58b2e261a193c4c5064d0f0622583c084f3115c13c44c587860eb2251c32106511126184810d0c691086190847c883b199c36786b90156267216bc8b7087a197a06ac68501aa1a820eec36103ba1df214bc2d7052e13d2202c2d508070c340d4835c87ef0c8406143a18f2a133a138c73705d5053e0a7827106350cfe22c80c308fa101219bc0c30c390c9e061831f88fa100a089c1130841011e02380c102490c763d4874f05861ffa0bcc33f025e05e20ddc0a90b8104d609a81ba819b04d40664133826a04ca0a5c14b0ce5053e0a7867282a30544339414d829a19ca0cec19d0ce5016602c867280b7016c339405780ae19ca060c0c10ce5031e0638672828b051433941ad835a19ca0d4c1a90ce502ee05d8672817f02fc339405d80ba19ca097c12f0ce504b60968672828f051c3394131826219ca17cc44d083d01e63c980788593147c3b742bf888e1bea158c51d0741085e0f887628427145425141f387ce0fda0d3c309042d05fe272817e830311243b9415b865e056a013c307004d054e16a821280971174025401f8042007a088c53108390436184857280bf112435c4049863e19cc18e810d00be27fc17c86a1064e04440248153098a06020a9c10d026204bc005806b00b6096c0f94049821a27fc02c8049066e069c16483b9010d044634282bf0da60ac418f867300be0c7408689ff0a06017408881528a070c7c26242bf80be0c7c339831d057e13164e1834e857f04344ff8337030204bc02e82bf00d50be6339810d13fe03ec4fd800b0aa6140a02fc31f0ce60c74086800305f2017c2a9800a838321ac175877d0382186a1a7c34f0d8111fe262847e8ccb0a7c13d43b18a620eba083c44d0a561edc1c587190906) (ReplayFast.packedGroup 6 0x91c20d404d802e00141a784390da61b3c02086af0cce02c409186a1060e155c0ca8165097a14041b982eb0b36075c1c283e91379010635780210d41005e002834f08721b4c36782db01c2005c1b0877f008202e40eb88ea807b097c367401785b61b3c21c80e1000a0d3c00b8667016200fc1d586e110d6075c19181290bf612fc12485aa802f0d3c166830d0d9e1ae402785370cde0482009c5cb0b6e16c42f6820f0bfd0016002804d0d9e079c28980130fa20e62009c6cf009a079c024855100261d1400b401380261b3c02681e70a260e4c024857d05621544370809b06421ab4268886d0b2a130435786850d8204940e386670ca21b2404e80d9067a25b2009c6cf009a079c02485510e8a004c00bc41f0d5d004e026857d05621b3c0f38551079a0a0c264886d0e8a110c08b86e10642182c41d86f112020e7c0808156800b063c026857d05621b3c2a881e7000a0aac1cc81a304261ee4356892d002600f2002c18f000a1b3c0f3804d0aa21a84034874507e9001636781e7009a1b8404d83210d5a0d7c00286b90d82115c18f40058d9e01342be82b103ce154426884c10dc21ab400b87bf05b605b405880a50c02001421685ef0bb6083c071418f833e1b3c02683f3055615f41588551059215ac48987b903a61ab40098897031e17ac10880a5045d063e02686cf031e0da20cfc6b9033e0134367855103ce1d140e086a10d0a1c0436441c18d9e01342a881e70e8a15f4158848b085e167c2b5872b09a213242ca84110746210a0d5c2330ced067e35c818f0d82045c02686cf0aa2079c3a281750d91063e367804d0aa215f4158843903ce0b6c37080e1014a02341d041838ef6214436241238156062423a843907ad041e06784ff056903e61ae8355035a1c4a026c3210099039e4bd814480af063c2e2404d8d9e012402680f90d5e015c3698667036208ac0f384a30b4e002436084370d72039c14f86ab034900262d3866703620fbc3b4850f06660a9c0d082c5029a0c6c004826080af012402680f90d5e1b4c0d5822b03f61b3c25185910d72015c11486c080af169c251851903ce10f4091828f013609ac1d6814d046e068418a813103fe1c4c0e58057001503e6369819f00d2070c36785190092079c333844712a200d412286a1066603e41f6821d05f20a840c1893b0662172c0e98235094903e636781e70a3223140cf80690386199c22381c112a200d412286a104ce02b417380f904d60aba07cc667088e079c28c88c50382099c04d86b90a561b041998237136207fc0808305020e271404b814d0636067407c8296855f1b3c28c83df0dc5099e0f3851912a2225c175826b0b2e0b744548624848b0b6c2f487f70489067e369806903521b3c0f38519021a143c175809b0d42045c36488c502d60b4c360416b822e1b2404d80fb0d9e146402484390082078c05282af0d72067c22a816b0c45070e13386cf03ce1bf442b81c30cce1a3c4a8851903ce132c11b88a9040624f2133c6cf03ce146407d800f00d21a84369810d861206a41998353053e185c11b81ff0219013602486d30602013413386670d5e1a141b286cf00921abc19581b103ce10843608395064a1b843cf809b038e1b22210c7270d9d099e026830104ce01a420fc6a107eb200c34242678da61b3c0f382db022e01a434286670d920b5429684470e4e1b8438886c1013a05d435c85170c96099c2a483f509ce0f7c2b0859b0b1a0f2c23343f58d9e186c45e819a84cf1b3c28b81e707be1342026c3010da60124367804d0cce1abc342826706cb0f5435042678b4e06c40f382db0ed21b0423e84370d721bf41b282e90729013618086d300d201343508685060e0ccc4bd8145107d070e28081e708721d142a78667038302c40e0404d8d9e12f402481e705b6045c3a286e10dfa005c13383f50cce1b243608447013a070c49e85b1085a01321fac2db0d9e079c3b483f486031b4c024841f06021aba20fc6cf03ce01a420286a10d0a045c36481210d82030c16941218d9e010409086b88603169c180440580421a121fac6cf03ce10e437e8195097a1d142a782db0dc202941fa8267033e070c2f944038c3222621efc6cf097e130445e862b0b66188427343bb86660ece14f82a68753051c18d400f83c2146400743a1917a13420fec17b02f106463d4810503221ed207ec0cf01fa16e2007c1fd001d0e263c4835886ef078415d40a792a20bac05387750b2e0b7431243738c7a26da1b6c05d04f50d0e1638402864f033c06c87dd0d9105160ce81448603101434240cb88ea02ac05184888013002406542558e6a095212fc43906c207cc12f42fb816210e428885f4832b0d9c0f486fc82af0b6c3df819502ae18a215dc439016a0aea17cc03b0b9a087217ac0590c850b361a786ae85631b3c28886d2854f06c41ac429189ca2032146c30902c9097e21e83610a2e0e844ce4257860e0ccc11f897b0eed09361848806847f0b1c1838352829f04bc0a7422988fa116406183268327111c3c880a9007e11d442987a30f26064a10dc44701621da413882dd05be23c210cc447107216fc307836d01d5085618681a9029a04bc38385de83d701bc0af86a483bb21e43d4875e80c7174c03141a1825e06c411f4179938601741d6416b840217ca0b3c131029505962b4819d035a)) (q (ReplayFast.packedGroup 6 0x441f7800d002e0d3c055808f0ccd02ae002800d0da6139405586cf00220fbc00b81a906120d4c3ed80590c86050c35c40ab80220fbc0068017027a00441f7800d002e0d3c350808f00220fbc00680170d9e1e9c00881170d9e10e41f7800d002e14641a7800503c6029419185fb0bb2038c2d9400d87de0b3409082ed001a1b3c00884390a220fbc1a7808d023211d405588530dfe22442cc83670f2624342d08331050e0a0414288690b06032c26689b48233001409081190afa00442d48685060e0592090c0110d9e046400682fb0d41046609e8120801b1b3c00884390a22046423a889101460fbc1a785dd016a1f141fc85950f2604f40a782ed121a1b342d082e5001a049c333400d801a200c32c414f8d9e144408c813d002210e423a80b50f260ff41af83f90b2a1f143bf85dd1122028c48686cd0b420b94196865d03561a6209ec6cf06ee004208cc3ef069e1abc3338005023204b60d4834682431b3c0f0812081c7080417080e282470b7c05282ea8243004421c86cf0a22023443683ef069e001420941198cce1a842be80110b5200141f7834f0d5e0d0c34281a90d9e14440f087a710da05aa089c06d061d03de44c82050e29018e031865a818b166c16e82df0be615942ea4019829e0ada00ac89d0f51004e3df831d125a0b8c08440118226048c00c81b1000a031400886d30b4e069402e801507c606cc08c8329097500460088667002600641a7808e818b00640d886cf00221464009834f000a0784436808f0cce0d1c35086cf03c200143d385bb05b6029405b83230bf617f42d985f109820962047c6cf03c214640028441134a0dcc3b44011824600640d880050d9e048436984e50b4e1a143248667088202c4047846d0022117c07b86b900b20312047c0b10e1e023c36486b908a20f7429b87e1097500462a481530d72145c1b087c907f6075c0f483e707d20042090c685000a095c3678511003206c400281210d4204940e681288243199c09e86a108821b3c288812d11960d9c220812107ce1fe209ec66708821b3c28886a1025a110436780b103460b6c17f412d85b6253200cc0190227004c360408f88821de200cc12d0d9e199c22080ab00321f8c096866700321b3c28c80ab0882048c0028113011e225c3d38549027a040c36986a1019e13942d383dd0666163c2e3829b0609044e00c812d0cce1b3c48b86b8811f04b433386cf022600660918005011e006436985a707ba1a1417e82ca8243110436789a30a2201ec4094019825a199c36780ab0882144404783930246001434281210346095c4a7801903ae06ec350408f825a199c05584410d9e023c1fe83610d71023e09686670156110409186cf000a11cc0aa86d30d7213942d3851706c21a1420e87c9084e0fec1ea8549039a07a40eb827507d21a842f985b3098605f40478639064a22142d24155825a199c05584410d9e1ae43d78599093504b609686cf024606dc00280b50f4e0d1c350412d800a048c20286a1016a06dc37081cd0d0a04a618682c7078e0c9438984b90e2901ee36781d70b5616c42f988f90aca22d4434858100f62262091c013059904862a5894d0b320b7416f87f90ed611cc16741138a2202ac22089a5112e07844a8854b129a204c16e84e28027004c03440158e260f4a009c01500261b3c22c800503c216bc35081018dc2026c46a40f78e2605fc1ac40e5836211f41d6814d00b204bc1888713056e0d4a06ec305025a088a05cc2b30939013606e84aa805b1ae4350803b0b761b7a00ac279005a199c367801303c2001400a86b907da0a7c026809b015211f40d883ad00b21b4c3ed85a7054d013636781e105d61b3c28c81e10b2e00141f6821d0302261c13f863d057100b6333804d01720bb401680e188fa115c21d402d87261b3c009895103c214641a083ef01520bac2cb82dd1392134c49e802d11520a942bf85a10b3e058419840b9809a1b3c00986a10f4e026c234404d8d9e004c0f08667000a0054176804d0362017c1a086b902f20fb401d809b054a0acc084848d0209013602f86cf002607844a880a905d622742cb82dd0d72078428c83ed0ebe06044c382a501a605543a140158cce004c0028015036205e436780050136031c05f87a70a0e002a00ac0130d9e02a41d340138d0a09e40348015002600840db8005058e15f41e3864903721a82009c0490d5e00141638667002606c40bc804100ba0ce2020c0bf018e002a009c47b01521b3c00a805f000a095c16386b90d420b6c370871103ae010402680130ad6174c1968993124e168c1e586c90906112c25a401382fa1b7c01b8012809b05ec3bb8109020609f414e40418d9e14442be8539105a07fc25e80a900be1ae43508987041a082c37086df039a039200ac6d300921abc342846f000a169c272866707aa1a8416d8041009a02e4364879f104e0c940ff85c70986005205cc52d0896169c23d83db0965013636786670d421ae402f82db097a013436480d9070617e43cf859d082d0136225838f009a03dc0e3404d85b61b3c38885a7000a139405486e105d2073426183c104e9010600282fd02a5005e00b86c0807b044c20d40178d0a10e436986cf069e00143448017009a0e4c28b836103e602e402084630d5e1a841838667007a02c438183030f921b241c783970ada) (ReplayFast.packedGroup 6 0x6608b86c9003205d435c8443001a1b4c03383cd07ee010a00cc1170d920fbc00c86b9088600343698067079a010c05e80dd0909010e2278407108a00f2008c46d066d001e00386a1001a0c843338043039a1b8404d801108fa049a008c6d300ce16a408b84470d9205d400886b90d0a0f340aa8765015a158414f8151048203e2021c6d30cce04fc35c8043106e1a12021c15502ed003609b81ca800f003435086d30cce019c00381cd036a1b84342809d10660912003c6a10cce1b4c033813f00be001c02180a901ca1a142f487f70059039604281a2800f04fc35c86d300ce199c0de80070d0a16ec3fb81c10a9202e412287a9013a1d7a021c667027e017c35c86a107de010402186850b761fdc072811707561d740ee86c907021bc407e8920800f001c16381550f1a04544928578808702040c64023810a018a000c04300010016002802283bb001410c41d7800a086a0e9c00503b9032606480008223044400041cb875e00020e3c655000107161d880008387195c00041c1842e00020dfc1f5000106ee2a280008373190400041b58b1200020d6c1b5000106ae26d8000834714bc000419f8a7e00020cec0050459066e2078000832b07c4000412b825600020c7c98900010636113800082e705cc000417f84a600020bcc733000105de4ef800082db206c000416b8d9600020b4c7e70001055e3f8800082ab14a400041518dea00020a7c6d10001051e39e80008287149c000413f8c4e000209ec759000104ee3968000826f1494000413582ee0002098c4a7000104b639f8000824f0e740004125893e0002090c1f90001046614a800082170dfc0004103939a000207ac9c7000103c61be800081c7156400040dd884a000206bc709000103463e780008167001443c40ad8e5e0002055c56f0001029e1898000814307bc00040978a620002047c00506d50216185800081030de4000407b89ae000203cc4d90001018e26f800080b7138400040378a660002017c3710001007629a8000803706340d8814d075a025c02d80590fb61db406e800a8033000429381ed0305004615586b904e600ec3ae856109aa08ea007c0010c4e149c0e68738801b000429285d703ed0016263800180920034360800512b20002002c01b0032007439483090022001436483a50d72116c1a3817b011e003a00ec0190232006e35786a10002006c00886cf03c2006408b86e1013602cc050801d0156235200ec001027e04ec00886cf0a3200142218605128216b41e780628037006435080110d9e00340028117003a140434286c9058e0c3400d401d8d0a004408b86c9061a0014163800d0d9e04dc35c8517003704940e686a702520b4c1a8801c80330034360800100322564008801b088e199a00dc0110d9e00040068667031202a400d86850a320784053401b8002004419986670d9e1e440c48005060e03c4401823f13061b242808169026a071406b806d0ada15c414c40198002256433380110d9e00040028189088e02a435087a705b61a14175810312961c4416380d10032144403d4019800202a40088189088e040c06886cf05b61c4417581d70b6200344a584310036073408487a70d0a1b4c00c84bd0b350066015852d064e094435c81ff006e226438a4001800201a2007c081002100060078011000a1b3c22380850a320784000868d003208c442b802f076a121c2aa861f00f100be3678857097a254400880050f260edc2b684ed119a081c10188d90b6e03d42d9401980221b3c0428519001e038c22381e100021a34176834100320b642ae40198d9e021428c800f000a003436081e1000200bc25f89c509a215242a085a1064a0062017c61900221b3c28c84470d1a0034360879300f21bdc241848b11821b242d087b705020fb435c400181c6021400782ed005e1b3c00881e10a322544223800d08f218bc31984bf0bb213442a0859f119a123c2508001033500be3678011001e001400686c1010a14642368951088e121c11a83250032152417e81d3112e2454369809b015a24f40fe89008033017400b83ad0032010412e827680030004017864681eb131438840e7860e0ccc073823e81c7003c00886cf088e038c35082db0e22021428c81e112a20914490810b0e3d021636780e30d0a021425e8501000a0b1c367805d067211ac020825b028a05e2042c0e3000a1a144e1805d09f601040bc8151033a06b4098808500d5038e00686c0810b13ec042800a811f11b421d4017833a06b415b871300d6096c1d48276801f003400780f50cc1003e00780050259003e04786cf097a001400b80e30a02003c32c82c7037e05e40ce81ad00d61c4c12d831b028e11aa071c08f002e001400881a90186003c350811705b61a14364830d078e113c19287fa801f023c367800f0d41005e00686cf0cc21a6c0078016811f023c071811901eb00140df800502f206740d682b701e90466002855e81c7023c002800d0abe1982047c667011e038c00bc00d0022001433e801707c20d0a047c08f0ccd03d6035825b06b5023e04786cf0a3200440028341001a06a436086a10d92030c22781750d7203d4221846d007a188c2d68381064608143d985cf0bf9038e00281a9018605e2065c44f007902ae22d844f0d65023e1cd8010801b0fbc1a786af00220fbc0068017027a))) (q (q (ReplayFast.packedGroup 6 0xe4c01986670d0a111c286802d03b200d4013809b00820bac0de89c301a204ac36987a10c0e081c31e80d310c616da016c36f026a00b201cc0030a121cc2019c173005b0104013c9c3000f0dbc2044005803a06d406b400380d2000c00280070e96019401386d300fe157a013c309066618d2003c003000a0c2407d80070d82041c39140238c0e07640eb4003800e000c3578027000e0014176802310061b0433386b90d0a0b5c4ad803b0666060445f8105019e0c140ff821d03be074443d8886804f001c00186af000a00b4011c0050182008c013868503b2199c05884410286001c00182ed102609c4175835f07e2165c019854901c6070c04080670d92181c20080c48067050c03d402d8666200c06086670d721a14058852300761d7c067830503fe087411d81cd03b20a7c042836c80470214096401b88ea199c342881303be064a006c11f01990016002800700c2012401c86c10d421abc34280b505b6003435c816f087a0c8417581cd03be074400d86d30b7600b433381b700b600cc36483e50faa11cc03e80b9009a008a03ec68b033900ce16d80b505d6077c21e840b08a601f41a483bf014618e4055803280fb0b6c05a82eb03a2077c0e68321087a05bc236847300fa02e40118091096a120c35a832f01b622d4019409187960ef4332858680fb06742a08543048609242f2863880b70c84042402385b602d43a788990ac602bc1f481390121006e09b84e5002b0bf4011400d8642050c1c986a105b6001c36080b50d0a012435780290da6147c00d86e1039a07442dd80150cce06dc22e800d0a92020436483e5105e0a4c23681410906057c25a83cb0852221c05982b3125a01f2006c143001a016c3a386c8802b110400a891e8073001419080e48067186401c85f2800b0014034401b816e146a002c01b000a001c030809d0d821a8435c868505b6148c0ec87690dc2026c34281d90246199c35c81b1013e1b4c15587a105a200cc015815f065e05640ad8163019e037c08d811c813f169c0d8809f08160e3405d85610b420ca419281a10299027e2d3866703621b2422980ff065212da04ec6a1000a018400d80c10d0a1ae40d88341013e0274333409f887a148c01d87f70bd2027c47540c1800e1b0205dc13709e500e617082010072226417940a58b4e0a4200dc0690726001400380610362006c05d845d0d821a8434281d901821b4c03382ab0dc2026c05b80a5039e1e8416885bd03fe00ac30a813b023a0e1c36480cf08521f4a060c3290b2102ee00d8005000e018a00dc061003606c404ec3290127017404983ad0176002c12e819a8053169c1ee84e505fa164a00dc005000e1b0433386a10d0a0b6c2208393013a10543644005800a098c00386c1026200a4357400580c2006c002846f0da61a840608329042903060338155013602ec06086e100161e6c2b0878c818f0cd4160400580c2001400d80070d82199c35086b905ae01b605881b106821b8413781e503aa01b41ca86d30a3a004a036c3250e261d3c2d0806d05121ea2055c5650485006e042801a800b01a403081b102aa02ac06480c7072608ac00240c782aa0e542d383c507ba12cc22886c90516199a055c061072608ac0a98005800a1b4a04ec143027a1dec09d8195043e06fc2bc4099805e016a046c2db04de1da2035c43905b602c41d587f70dc220e40e881d3065a1e72030c061000e0b32030c48100c201ac2a480070d821a8407181c30872020403386b9011a0f3430584c9013901ae0558061000e1b043508439064206a4063868503b21b84091809b016e003435c852301321b4c09b806a81331a1415587a10c160262035c6b90d0a06a435080dd075a052c23683b9025e16b40b48617044a16341c085750f6601ac2da81b3005619aa06ec3c300f5031e0aa830d015a16a430682bd06ad02b6186840d064a1c4c38a81ff0dcd02ae00380610d82199c35080b100c61b840e6814e80c3021424080ad000e02ac00d86c10d421a1421c80c7057611d42ee81d103d602bc03080f6818f1ae400d86850a46001c36084390352031c2d486d3011a182c2dd80dd113623b442485410339037619281130e25031e09b84e501e2008c02e81cd032a1b84005809b02cd02b60428007032e02ac00d86c10cce1a8435c8685016200ec2918839013e091200dc1b5058e006c0d540ab8346003204ec90d0b01026601982d08103050c0c140638d82199c35086850162193a011c0ab00370f0c13d400f8d82199c3c58684801b050c1c58225028d001e0348007001e003418483ef13061c8c11080e9090a002c1bd84090642270a007c0070abe003633380070092006c35788030d0a003435c81790a92003a006c0490d5e200c00686848037008c003808500921abc401868502f21ae400d80a90ebe033c1998305010207fc17b8062803711f400d81c10081008e33380490d5e008c003880301321a1435c800d906e00343694099800e200c01186850d721dd404286b9000e200c34283ef001a1b4c075835f00c6065402089c50811010e079897502e2026201bc37b018e1022011c007006e05e42a4804900461a14007c1c300ce003a01bc08502f1008e01386ae801f0aac425800e803300dc369400780d2001c350801900460c8419f40238d42006422c8023039a0402011c0810045) (ReplayFast.packedGroup 6 0x592007c0030026002421c8001001e1ae428586670162005443586850076076445f883905a21da4150868f04ca165c0a486f6802b0c84024400f802600241f78001002a003c01786670da61a14058843f0ebe05ec067800309ca0ccc02e8359092e07241a640138006002421c80010682004c2b38505002e00bc1e6858500361a84125860b0ba606ba00dc07700e61ec43334013801210e41f780010036018c35c86a10cce1b4c287801905aa02c4009401b802a1a8401a8666802b1b4c16a80148017000c4dd85950855002600180090002002c358801b06120e9439486ba8037000c00d800b00021ac42218683071e118c330803d0d760e0c466848b088a15c4016400b8012008c005800300020e3c4a185f68017006c0118009004e000c000834b0afa14f435c86670bee1a1401c87750a9200ac4e2800a804700240148022805f000435c402980060004184838f12861ae41d286c88047008c013c3211386000c004801b00021a0c35c86670d0a00ec0ec82390666049c0ff830501362022011c6d3003600040118009004e270c000846105fa070401240278006000417e838f0052002c01e83ff033e009a014c2fd0381002e0008037005202fc005402d8ada0faa015c19500f100a6001838f006e009e021800a8037009c00d86c0804f000c000800900421934183857d0ace14142d484e7003e059435c827312120a8c156854d107618bc4a3401f8062000a00dc0010012008418386d300320b5400f801b06420124004401b8006049405382fd06f601442bd80828023000c2b384e7079a24242c2854d055a100c41140098012006c008800300021ae436086a1090203543428443089e159c2b887ef0216167419783211106014c07a85b703821794044800a8023006c00486c10006000407d83410d721a84240868508860044045401b8012006a011c6b90cce1dd4342401b80060004341864d0d721a8433380d50d0a17a43fb85710fde265410487a90b3a06142a3400980121b0200ac1b50da6006400a40098036002200ec2fd036a09d4376824e8037000c000838f01961202004c0090036000c00080308037000c0008017058e06d435c89090a920db200bc0030a0a00363d586b880131b4c00c800906420bf40da80788013199c35080010c9a143c369801900120b5435c8013138a0032009c0030dc207340f281d504da09a402b84eb065a0642006c09b024d002600182d500020bf409281b504f60dec13a80590dda01441284007800614143cd8812800b000c28284ae8003000c0098005000e003400486d30ace000406a83210b5d000601080008027000c0038667015200141c98341001a1b0422080090da6159c28280130d0a0c84125889d104621bc2ea8017058612440ce83310a860b9200bc0030a0a1104411886f058621fc30988848027001c190802c801300140048006801b001413c4001800600140db845d000e0074186804f05de000400640098642009a002c0090d92001c04a800300121b241c8800502d6116c342816d08da000c09983cb0a1204643694009800a1ca40018393000e1a8400486c1087211d405a80130d0a143410482bb03be074447283f88027001c19081ac8013001c1f7836f037202f424283210269001600480070cce1b2436b81890152001434287c50d820424015800306de122c25483cb0a12043c04b86d2800b001c04a800706420012004c667000e004c00486c10036111c02280068027001c33386a1001200fc3604009800e040c236844d0cce02a40c484470f99001e0018017000e004c00486850a1a008c36982ab0496159c350804b0d921e841688583040e076c2a6849310dd008e0018017000e16441ee85a7012e0f142c58561034e0352004c017000e11740d88021061a013c3508047023e0b6c00580a102fd001e00180170726199c00386850a1a0024369801303b200a422080b10ed20b7416f82710c0e008a014c0e10d81004e00b805d010a0ca41ec802f0791002600386850cce071401386c103b2110405883170011001e0018667036200b401486d30a0a001c36080130d420c1c2b385a1064a0d4c14f85830a92055a009c0030a0a02c4220834105b61da40ea81e5011a004a003c47d000e05cc020402981c6054a013c0970051005e00180170352016c01380210d0a14340ec810d0b5218b2013c003002e009c02d843901f61a8416d80330d0a035428681d9041208dc15082a90dd216741a2856d109e2262019c017061a00cc00186d3002e06a42d4878f104500ce0d4803280b7000c00b8027087203ec1a081ad00b61a1435080d50a1a08243f7899505120574038806104961b4a030c56105fa139404b858d079623a202dc017051a16a418481a909ca0d4c17a87da804f009c360404d861206a4394833309320d4c07686168067000c04b830d009e103416a8254804f116c061818e804723bc0474017802e009c1c980330092199c342802301a21b4a011c0030a1a008a024c333060e25ec0a2869f107e16a2019c017004e00cc0e6866713221a82019c0030872199c35080b10dc221ac088826904de1b4c28282bf0df1005e00180490666039c0428685002e143406880330da5012601386670d4200b401ac06b0d09009e01386c0806716a42b3850911361612016c1b5003a021404c40278006)) (q (ReplayFast.packedGroup 5 0x1614103807510460cc40b0886e8017000c0038567045616bc06a4007800e1b4c00185a703b2143400586a10666093418c84488017000c28681d904121fbc11b832506420eca003c6d309ca169c0db80070b5e1a82003c389000500060028009000e000c000866700be14341c786b900161b2400680a90ebe033c43884228017000c2b38383001624141ba85210925003600183410d92199c00086b90076017c28685670b4221bc32280110d8202c43d888850c7618fc34085e70b0a0f440cc40078012001c19080030012001c33380010d7200ec115850d0da6169c0d282d107760c42003c0010d7208ac36985a709ca001c0d882a7014a0cec3ed83e300b2021c0908054800f199c2d3822b015206040bd855b01490016001800900020014003800f0ace1414006800f0002004c21986b88027000c01085050002000c2b386b90d420e0c4c2882305e213c2006c67b08660e0c411898509e20bc433b83090d6d001e00280070d0a000c000840b0ca2159c333800d0006000435c86a1060e1ada006c003000203644c286b8800f0014369868500060024000840b0ca20f5433386b90d420364285838305b610643cf40058012003400386c90026000c0db85670d0a008418686a1000a031c04d80ee802706dc20286850d4206d409440078d92003400480130642004400185670cce1b04003859f104611940b0849508ee182431b40138d0a004c004800d000200544ad80170d72199c36082570d4205f400c80030ace167c4118885065a170a00cc1871159005e02f82d70cc1005600480108027002400680030ace00041a080110cce1b0402f80b10b3e208c43f8161092a18dc2e883228023112c0e3400d80120034007c6d308de1a12006c6c9001e0c8400780090da61a1400c800d00021ae4008805f0bc5004633386c107aa01b4350400f80121b4c34284e50b4e00640dd400d889611f401280a102ed00260018001001a0024282800f0d7201fc00886a0801f000c00485670afa16a400685f7001e1ca406a400f8002007c1a14009801a002400786d300260c8402640138006000435c850b0da603ec21c83410d420c840d4801301aa1a142b8856d03b208243f7808b0e3e0cbc0c54013803202b2007c00300120034000800f06121ae41d287290d91003e0018439001e1a8406a86850fde15c419780130bba01ba009c0030d4203ec1a081a9011611b4049400f80060c34369801905aa0072006c0030002003c282800d00060024009800f0afa16a42b3850509ce0bb400a802f079a24242c286670d0a0acc15280b101d615dc45f875f0b6e0d8c43d863d00f900560008307003e) (ReplayFast.packedGroup 0 0x34800300120d04002850d0002001c2b3824b00160aac0ec87a1047a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2447149 : (runProg 6 (evenMask 217) (s2447149,get4 s2447149 0) p2447149).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h58 h60 h62 h64 h90 h93 h125 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u125 Z3105 125)
  have u126 := (R u125 (R u121 (R u93 Z3138 93) 121) 125)
  have u127 := (R u125 (R u121 (R u93 Z3144 93) 121) 125)
  have u117 := (R u125 (R u121 (R u93 Z3149 93) 121) 125)
  have u109 := (R u125 (R u121 (R u93 Z3150 93) 121) 125)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3935 u62 62) u126 126)
  have u67 := (R (R Z3936 u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u39 := (R (R Z4128 u62 62) u126 126)
  have u103 := (R (R Z4129 u62 62) u126 126)
  have u63 := (R (R (R Z4167 u62 62) u126 126) u127 127)
  have u102 := (R (R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u109 109) u117 117)
  have u38 := (R u102 Z1905 102)
  have u59 := (R u63 (R u60 (R u57 Z3000 57) 60) 63)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2447149 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z919,(R (R Z2164 u105 105) u122 122),Z3604⟩,⟨(R u71 Z365 71),(R u7 Z1137 7),(R u102 Z2373 102),Z3993⟩,⟨Z557,(R (R Z1390 u89 89) u123 123),(R u60 Z2649 60),Z557⟩,⟨Z764,Z1765,(R (R Z2880 u64 64) u184 184),Z764⟩⟩,⟨⟨(R u65 Z67 65),Z958,(R (R Z2220 u105 105) u123 123),Z3670⟩,⟨(R u26 Z446 26),Z1183,Z2439,(R (R Z4048 u62 62) u126 126)⟩,⟨Z596,(R u30 (R u26 Z1517 26) 30),Z2666,Z596⟩,⟨Z790,(R Z1844 u164 164),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z790⟩⟩,⟨⟨Z178,Z998,(R u60 Z2239 60),Z3810⟩,⟨Z477,Z1213,(R u57 Z2497 57),(R (R Z4138 u62 62) u126 126)⟩,⟨(R u30 Z672 30),Z1606,(R u37 Z2703 37),(R u30 Z672 30)⟩,⟨(R u1 Z821 1),(R u102 (R u101 Z1937 101) 102),Z3351,(R u1 Z821 1)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z1072 u69 69) u117 117),(R Z2274 u124 124),Z3951⟩,⟨(R Z514 u3 3),(R u57 Z1250 57),(R Z2593 u122 122),(R Z514 u3 3)⟩,⟨(R u7 Z725 7),Z1726,Z2806,(R u7 Z725 7)⟩,⟨(R u26 Z879 26),Z2056,Z3445,(R u26 Z879 26)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z926,(R (R Z2168 u105 105) u122 122),Z3633⟩,⟨Z387,(R u7 Z1148 7),Z2386,Z4002⟩,⟨(R (R Z572 u28 28) u140 140),Z1426,Z2654,(R (R Z572 u28 28) u140 140)⟩,⟨Z771,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2890,Z771⟩⟩,⟨⟨Z87,(R Z969 u67 67),(R u60 Z2226 60),Z3701⟩,⟨(R u26 Z452 26),Z1194,(R (R Z2460 u64 64) u176 176),Z4072⟩,⟨(R (R Z623 u5 5) u29 29),(R u63 Z1562 63),Z2677,(R (R Z623 u5 5) u29 29)⟩,⟨Z796,Z1865,(R (R (R Z3311 u124 124) u126 126) u127 127),Z796⟩⟩,⟨⟨Z184,Z1002,(R u60 Z2243 60),Z3817⟩,⟨(R Z487 u90 90),Z1220,Z2551,(R (R Z4145 u62 62) u126 126)⟩,⟨Z685,(R u30 Z1620 30),Z2753,Z685⟩,⟨(R u65 Z849 65),(R u102 Z1957 102),Z3382,(R u65 Z849 65)⟩⟩,⟨⟨(R u71 Z330 71),(R u30 Z1087 30),(R u37 Z2287 37),Z3961⟩,⟨Z522,(R u30 (R u26 Z1305 26) 30),Z2613,Z522⟩,⟨(R u71 Z739 71),(R (R Z1734 u33 33) u38 38),Z2813,(R u71 Z739 71)⟩,⟨(R u26 Z884 26),(R u57 Z2074 57),Z3491,(R u26 Z884 26)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z943 u3 3),(R (R Z2191 u59 59) u171 171),Z3644⟩,⟨(R Z410 u137 137),(R u71 Z1165 71),(R u63 Z2394 63),Z4012⟩,⟨Z578,(R (R Z1444 u90 90) u124 124),(R u60 Z2658 60),Z578⟩,⟨Z777,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2910,Z777⟩⟩,⟨⟨Z156,Z976,Z2230,Z3743⟩,⟨(R u26 Z456 26),Z1200,Z2480,Z4105⟩,⟨(R u93 Z631 93),(R Z1574 u29 29),Z2685,(R u93 Z631 93)⟩,⟨Z800,Z1869,Z3319,Z800⟩⟩,⟨⟨(R Z189 u67 67),Z1019,Z2254,Z3854⟩,⟨Z496,Z1224,(R (R Z2563 u58 58) u178 178),(R (R Z4160 u62 62) u126 126)⟩,⟨(R Z703 u94 94),Z1642,Z2766,(R Z703 u94 94)⟩,⟨(R u26 Z866 26),Z2030,Z3388,(R u26 Z866 26)⟩⟩,⟨⟨(R u7 Z339 7),Z1105,Z2333,Z3976⟩,⟨Z529,Z1358,(R (R Z2619 u59 59) u179 179),Z529⟩,⟨(R u71 Z746 71),(R u102 Z1750 102),(R u63 Z2824 63),(R u71 Z746 71)⟩,⟨Z897,Z2122,Z3522,Z897⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z950,Z2205,Z3663⟩,⟨(R (R Z436 u89 89) u105 105),(R u71 Z1172 71),(R (R (R Z2429 u103 103) u109 109) u127 127),Z4038⟩,⟨Z592,(R u125 (R u93 Z1493 93) 125),(R u60 Z2662 60),Z592⟩,⟨Z782,Z1831,(R u57 Z2928 57),Z782⟩⟩,⟨⟨Z160,(R (R Z994 u28 28) u148 148),(R u60 Z2235 60),Z3753⟩,⟨Z462,Z1206,Z2486,(R (R Z4112 u62 62) u126 126)⟩,⟨(R u30 Z662 30),Z1584,(R Z2694 u124 124),(R u30 Z662 30)⟩,⟨Z804,(R u102 (R u101 Z1933 101) 102),Z3324,Z804⟩⟩,⟨⟨Z287,(R (R Z1047 u5 5) u29 29),Z2262,Z3940⟩,⟨Z503,Z1228,(R (R Z2589 u113 113) u122 122),Z503⟩,⟨(R u7 Z714 7),(R Z1656 u94 94),(R u102 Z2791 102),(R u7 Z714 7)⟩,⟨(R u26 Z875 26),(R u102 Z2048 102),Z3425,(R u26 Z875 26)⟩⟩,⟨⟨(R u7 Z343 7),(R Z1127 u94 94),(R (R Z2354 u38 38) u62 62),Z3984⟩,⟨(R Z541 u67 67),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R Z2644 u113 113) u123 123),(R Z541 u67 67)⟩,⟨Z754,(R u102 Z1755 102),(R (R (R Z2856 u103 103) u117 117) u127 127),Z754⟩,⟨Z909,(R (R Z2140 u58 58) u170 170),Z3599,Z909⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z921,(R Z2165 u105 105),Z3610⟩,⟨(R u71 Z367 71),(R u7 Z1139 7),Z2382,Z3994⟩,⟨(R (R Z569 u28 28) u140 140),(R (R Z1391 u89 89) u123 123),Z2651,(R (R Z569 u28 28) u140 140)⟩,⟨Z765,Z1773,(R (R Z2881 u64 64) u184 184),Z765⟩⟩,⟨⟨(R u65 Z69 65),Z961,(R (R Z2222 u105 105) u123 123),Z3689⟩,⟨Z447,Z1186,Z2444,Z4067⟩,⟨Z597,(R (R u30 (R Z1524 u29 29) 30) u62 62),(R u60 Z2667 60),Z597⟩,⟨Z791,Z1847,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),Z791⟩⟩,⟨⟨Z179,Z999,(R u60 Z2240 60),Z3811⟩,⟨Z479,Z1215,(R u57 Z2499 57),Z4141⟩,⟨(R Z674 u142 142),(R u30 Z1608 30),(R u37 Z2706 37),(R Z674 u142 142)⟩,⟨(R Z833 u145 145),(R u102 (R u101 Z1938 101) 102),Z3352,(R Z833 u145 145)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1076,(R Z2275 u124 124),Z3952⟩,⟨(R Z515 u3 3),(R u57 Z1251 57),Z2594,(R Z515 u3 3)⟩,⟨(R Z728 u143 143),Z1727,Z2807,(R Z728 u143 143)⟩,⟨Z880,Z2057,Z3449,Z880⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z932,Z2170,Z3635⟩,⟨(R u1 Z389 1),(R u7 Z1149 7),(R u63 Z2388 63),Z4008⟩,⟨Z573,Z1428,(R u60 Z2655 60),Z573⟩,⟨Z773,Z1799,Z2906,Z773⟩⟩,⟨⟨Z141,Z970,Z2227,Z3703⟩,⟨Z453,Z1195,(R (R Z2461 u64 64) u176 176),Z4074⟩,⟨(R (R Z625 u5 5) u29 29),(R u63 Z1563 63),Z2679,(R (R Z625 u5 5) u29 29)⟩,⟨Z797,Z1866,(R (R (R Z3312 u124 124) u126 126) u127 127),Z797⟩⟩,⟨⟨Z185,Z1008,Z2250,Z3821⟩,⟨(R Z490 u90 90),Z1221,Z2557,(R (R Z4151 u62 62) u126 126)⟩,⟨(R Z699 u94 94),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2754,(R Z699 u94 94)⟩,⟨(R (R Z859 u89 89) u113 113),Z2011,Z3384,(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u30 Z1091 30),(R (R Z2299 u61 61) u173 173),Z3963⟩,⟨Z523,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R Z2615 u59 59) u179 179),Z523⟩,⟨(R u71 Z740 71),(R (R Z1735 u33 33) u38 38),(R u63 Z2815 63),(R u71 Z740 71)⟩,⟨Z887,(R u57 Z2076 57),Z3500,Z887⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z945,(R (R Z2193 u59 59) u171 171),Z3645⟩,⟨(R u65 Z415 65),(R u71 Z1167 71),(R u63 Z2401 63),Z4013⟩,⟨Z579,(R (R Z1446 u90 90) u124 124),Z2659,Z579⟩,⟨Z778,Z1818,Z2911,Z778⟩⟩,⟨⟨Z157,Z982,(R u60 Z2231 60),Z3745⟩,⟨(R u26 Z457 26),Z1201,Z2482,Z4106⟩,⟨(R (R Z647 u69 69) u109 109),(R u93 Z1580 93),Z2686,(R (R Z647 u69 69) u109 109)⟩,⟨Z801,Z1870,Z3321,Z801⟩⟩,⟨⟨(R Z190 u67 67),Z1020,Z2256,Z3866⟩,⟨Z497,Z1225,(R (R Z2565 u58 58) u178 178),(R (R Z4163 u62 62) u126 126)⟩,⟨(R Z704 u94 94),(R Z1653 u94 94),(R Z2776 u38 38),(R Z704 u94 94)⟩,⟨Z868,Z2031,Z3390,Z868⟩⟩,⟨⟨(R u7 Z340 7),(R Z1123 u94 94),Z2336,(R (R Z3978 u62 62) u126 126)⟩,⟨Z535,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R Z2641 u113 113) u123 123),Z535⟩,⟨(R u71 Z748 71),Z1752,(R Z2829 u39 39),(R u71 Z748 71)⟩,⟨Z902,Z2126,Z3545,Z902⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z952,(R (R Z2217 u105 105) u123 123),Z3665⟩,⟨Z440,(R u71 Z1174 71),(R (R (R Z2432 u103 103) u109 109) u127 127),Z4041⟩,⟨Z593,(R (R u93 (R Z1494 u89 89) 93) u94 94),Z2663,Z593⟩,⟨Z785,(R Z1839 u164 164),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z785⟩⟩,⟨⟨Z161,(R (R Z995 u28 28) u148 148),Z2236,Z3754⟩,⟨Z467,Z1209,Z2487,Z4132⟩,⟨(R u30 Z664 30),Z1585,(R Z2695 u124 124),(R u30 Z664 30)⟩,⟨Z806,(R u102 (R u101 Z1934 101) 102),Z3325,Z806⟩⟩,⟨⟨Z290,(R u93 Z1051 93),Z2264,Z3941⟩,⟨Z505,(R u57 (R u26 Z1239 26) 57),(R Z2590 u113 113),Z505⟩,⟨(R u7 Z720 7),Z1657,Z2792,(R u7 Z720 7)⟩,⟨Z876,(R u102 Z2051 102),Z3427,Z876⟩⟩,⟨⟨(R u7 Z344 7),(R Z1128 u94 94),(R u102 Z2366 102),Z3987⟩,⟨Z546,Z1384,(R (R Z2646 u113 113) u123 123),Z546⟩,⟨Z758,(R u102 Z1756 102),(R (R (R Z2858 u103 103) u117 117) u127 127),Z758⟩,⟨(R Z912 u90 90),(R (R Z2141 u58 58) u170 170),Z3601,(R Z912 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z922,(R (R Z2166 u105 105) u122 122),Z3613⟩,⟨(R u71 Z368 71),(R u7 Z1143 7),Z2383,(R (R Z3997 u62 62) u126 126)⟩,⟨(R (R Z570 u28 28) u140 140),(R (R Z1393 u89 89) u123 123),(R u60 Z2652 60),(R (R Z570 u28 28) u140 140)⟩,⟨Z768,(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R Z2884 u64 64) u184 184),Z768⟩⟩,⟨⟨(R u65 Z70 65),(R Z964 u67 67),Z2223,Z3691⟩,⟨(R u26 Z450 26),Z1189,(R (R Z2456 u64 64) u176 176),Z4070⟩,⟨Z598,Z1553,Z2674,Z598⟩,⟨Z794,Z1854,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),Z794⟩⟩,⟨⟨Z181,Z1000,Z2241,Z3813⟩,⟨Z481,Z1217,(R u57 Z2503 57),Z4142⟩,⟨Z679,(R u30 Z1609 30),(R u37 Z2712 37),Z679⟩,⟨(R u65 Z840 65),(R u102 (R u101 Z1939 101) 102),Z3353,(R u65 Z840 65)⟩⟩,⟨⟨(R u71 Z320 71),(R u30 Z1078 30),(R u37 Z2278 37),Z3953⟩,⟨(R Z519 u3 3),(R u30 (R u26 Z1293 26) 30),Z2600,(R Z519 u3 3)⟩,⟨(R u71 Z733 71),Z1728,(R u63 Z2808 63),(R u71 Z733 71)⟩,⟨(R u26 Z881 26),(R u57 Z2067 57),Z3469,(R u26 Z881 26)⟩⟩⟩,⟨⟨⟨Z35,Z935,Z2185,Z3639⟩,⟨(R u1 Z392 1),(R u71 Z1161 71),Z2389,Z4009⟩,⟨Z575,Z1437,(R u60 Z2656 60),Z575⟩,⟨Z775,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2908,Z775⟩⟩,⟨⟨Z153,Z971,Z2228,Z3706⟩,⟨(R u26 Z454 26),Z1198,Z2471,Z4075⟩,⟨Z626,(R u63 Z1571 63),Z2680,Z626⟩,⟨Z798,Z1867,Z3317,Z798⟩⟩,⟨⟨Z186,Z1017,Z2251,Z3823⟩,⟨(R Z491 u90 90),Z1222,Z2560,Z4153⟩,⟨(R Z701 u94 94),Z1639,Z2757,(R Z701 u94 94)⟩,⟨Z864,Z2028,Z3385,Z864⟩⟩,⟨⟨Z334,(R u30 Z1093 30),Z2329,Z3965⟩,⟨Z525,Z1341,(R (R Z2616 u59 59) u179 179),Z525⟩,⟨(R u71 Z742 71),(R (R Z1737 u33 33) u38 38),(R u63 Z2817 63),(R u71 Z742 71)⟩,⟨Z891,(R Z2086 u33 33),Z3501,Z891⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z947,(R (R Z2194 u59 59) u171 171),Z3651⟩,⟨(R u65 Z418 65),(R u71 Z1169 71),(R Z2404 u39 39),(R (R Z4015 u62 62) u126 126)⟩,⟨Z588,(R u93 Z1487 93),Z2660,Z588⟩,⟨Z779,Z1819,(R u57 Z2926 57),Z779⟩⟩,⟨⟨Z158,(R (R Z991 u28 28) u148 148),(R u60 Z2233 60),Z3746⟩,⟨(R u26 Z459 26),Z1202,Z2483,Z4108⟩,⟨Z652,(R u93 Z1581 93),Z2689,Z652⟩,⟨Z802,(R u37 Z1885 37),Z3322,Z802⟩⟩,⟨⟨(R Z191 u67 67),Z1021,Z2258,Z3868⟩,⟨Z499,Z1226,(R (R Z2567 u58 58) u178 178),Z499⟩,⟨(R u7 Z710 7),(R Z1654 u94 94),(R (R Z2777 u38 38) u62 62),(R u7 Z710 7)⟩,⟨(R u26 Z869 26),(R (R Z2033 u38 38) u39 39),Z3412,(R u26 Z869 26)⟩⟩,⟨⟨(R u7 Z341 7),(R Z1124 u94 94),Z2342,Z3980⟩,⟨Z538,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R Z2642 u113 113) u123 123),Z538⟩,⟨(R u71 Z749 71),Z1753,Z2839,(R u71 Z749 71)⟩,⟨Z903,Z2135,Z3547,Z903⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z954,(R Z2218 u105 105),Z3666⟩,⟨(R u26 Z443 26),Z1177,(R (R (R Z2434 u103 103) u109 109) u127 127),Z4042⟩,⟨Z594,(R u30 (R u26 Z1511 26) 30),(R u60 Z2664 60),Z594⟩,⟨Z787,(R Z1842 u164 164),(R u63 Z3231 63),Z787⟩⟩,⟨⟨(R Z163 u3 3),(R (R Z996 u28 28) u148 148),(R u60 Z2237 60),Z3756⟩,⟨Z470,Z1210,(R u57 Z2490 57),Z4134⟩,⟨(R u30 Z668 30),(R u93 Z1590 93),(R Z2698 u124 124),(R u30 Z668 30)⟩,⟨Z811,(R u102 (R u101 Z1935 101) 102),Z3327,Z811⟩⟩,⟨⟨(R u102 Z293 102),(R u93 Z1054 93),Z2267,Z3943⟩,⟨Z509,(R u57 (R u26 Z1244 26) 57),(R (R Z2591 u113 113) u122 122),Z509⟩,⟨(R u7 Z722 7),(R Z1658 u94 94),(R u102 Z2795 102),(R u7 Z722 7)⟩,⟨Z877,Z2054,Z3430,Z877⟩⟩,⟨⟨(R Z360 u136 136),Z1129,Z2368,Z3990⟩,⟨Z547,(R Z1388 u89 89),Z2647,Z547⟩,⟨Z759,(R u102 Z1757 102),Z2859,Z759⟩,⟨(R Z916 u90 90),(R (R Z2143 u58 58) u170 170),Z3602,(R Z916 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z924,(R (R Z2167 u105 105) u122 122),Z3632⟩,⟨Z386,(R u7 Z1146 7),(R u63 Z2385 63),Z4000⟩,⟨(R (R Z571 u28 28) u140 140),Z1425,Z2653,(R (R Z571 u28 28) u140 140)⟩,⟨Z769,(R (R (R Z1788 u3 3) u33 33) u39 39),(R (R Z2885 u64 64) u184 184),Z769⟩⟩,⟨⟨(R u65 Z71 65),(R Z966 u67 67),Z2225,Z3696⟩,⟨Z451,Z1193,(R (R Z2458 u64 64) u176 176),Z4071⟩,⟨(R (R Z620 u5 5) u29 29),(R u63 Z1560 63),Z2676,(R (R Z620 u5 5) u29 29)⟩,⟨Z795,Z1858,Z3310,Z795⟩⟩,⟨⟨Z182,Z1001,(R u60 Z2242 60),Z3816⟩,⟨Z484,Z1219,Z2541,Z4143⟩,⟨Z680,Z1614,(R (R Z2722 u61 61) u181 181),Z680⟩,⟨(R u65 Z843 65),(R u102 (R u101 Z1940 101) 102),Z3359,(R u65 Z843 65)⟩⟩,⟨⟨(R u71 Z321 71),(R u30 Z1085 30),(R u37 Z2281 37),(R (R Z3958 u62 62) u126 126)⟩,⟨Z520,(R u30 (R u26 Z1294 26) 30),Z2606,Z520⟩,⟨(R u71 Z736 71),Z1732,(R u63 Z2811 63),(R u71 Z736 71)⟩,⟨(R u26 Z882 26),(R u57 Z2070 57),Z3475,(R u26 Z882 26)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z940 u3 3),Z2188,Z3641⟩,⟨(R u1 Z401 1),(R u71 Z1163 71),(R u63 Z2392 63),Z4011⟩,⟨Z577,(R (R Z1442 u90 90) u124 124),Z2657,Z577⟩,⟨Z776,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2909,Z776⟩⟩,⟨⟨Z155,Z973,(R u60 Z2229 60),Z3742⟩,⟨Z455,Z1199,Z2478,(R (R Z4077 u62 62) u126 126)⟩,⟨(R u93 Z628 93),(R u63 Z1572 63),Z2683,(R u93 Z628 93)⟩,⟨Z799,Z1868,Z3318,Z799⟩⟩,⟨⟨Z187,Z1018,Z2253,Z3824⟩,⟨Z493,Z1223,(R (R Z2562 u58 58) u178 178),(R (R Z4156 u62 62) u126 126)⟩,⟨(R Z702 u94 94),Z1641,Z2760,(R Z702 u94 94)⟩,⟨Z865,Z2029,Z3386,Z865⟩⟩,⟨⟨(R u7 Z338 7),(R u30 Z1094 30),Z2330,Z3971⟩,⟨Z526,Z1353,(R (R Z2618 u59 59) u179 179),Z526⟩,⟨(R u71 Z745 71),(R u102 Z1749 102),(R u63 Z2821 63),(R u71 Z745 71)⟩,⟨Z894,Z2117,Z3505,Z894⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z948,(R (R Z2195 u59 59) u171 171),Z3661⟩,⟨(R u65 Z424 65),(R u71 Z1171 71),Z2415,Z4035⟩,⟨Z591,(R u125 (R u93 Z1489 93) 125),(R u60 Z2661 60),Z591⟩,⟨Z780,Z1822,(R u57 Z2927 57),Z780⟩⟩,⟨⟨Z159,(R (R Z992 u28 28) u148 148),Z2234,Z3752⟩,⟨(R u26 Z460 26),Z1203,Z2484,Z4109⟩,⟨Z653,(R u93 Z1582 93),Z2692,Z653⟩,⟨Z803,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39),Z3323,Z803⟩⟩,⟨⟨Z284,Z1022,Z2260,Z3939⟩,⟨Z500,Z1227,(R (R Z2588 u113 113) u122 122),Z500⟩,⟨(R u7 Z713 7),(R Z1655 u94 94),(R (R Z2778 u38 38) u62 62),(R u7 Z713 7)⟩,⟨(R u26 Z873 26),(R (R Z2034 u38 38) u39 39),Z3424,(R u26 Z873 26)⟩⟩,⟨⟨(R u7 Z342 7),(R Z1126 u94 94),(R (R Z2353 u38 38) u62 62),Z3982⟩,⟨(R Z540 u67 67),(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2643 u113 113),(R Z540 u67 67)⟩,⟨(R u71 Z751 71),Z1754,(R (R (R Z2853 u103 103) u117 117) u127 127),(R u71 Z751 71)⟩,⟨Z906,(R (R Z2138 u58 58) u170 170),Z3550,Z906⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z956,(R (R Z2219 u105 105) u123 123),Z3668⟩,⟨Z444,Z1182,Z2435,Z4045⟩,⟨Z595,(R u30 (R u26 Z1512 26) 30),(R u60 Z2665 60),Z595⟩,⟨Z788,(R Z1843 u164 164),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),Z788⟩⟩,⟨⟨(R Z164 u3 3),Z997,Z2238,Z3757⟩,⟨Z473,Z1212,(R u57 Z2493 57),Z4136⟩,⟨(R u30 Z671 30),(R u93 Z1591 93),(R Z2699 u124 124),(R u30 Z671 30)⟩,⟨(R u1 Z814 1),(R u102 (R u101 Z1936 101) 102),Z3328,(R u1 Z814 1)⟩⟩,⟨⟨(R u7 Z304 7),(R u93 Z1060 93),(R Z2270 u124 124),Z3948⟩,⟨Z512,(R u57 (R u26 Z1245 26) 57),(R (R Z2592 u113 113) u122 122),Z512⟩,⟨(R u7 Z723 7),Z1712,(R u102 Z2798 102),(R u7 Z723 7)⟩,⟨(R u26 Z878 26),Z2055,Z3443,(R u26 Z878 26)⟩⟩,⟨⟨(R u71 Z362 71),(R u7 Z1135 7),(R u102 Z2370 102),Z3991⟩,⟨Z548,(R (R Z1389 u89 89) u123 123),Z2648,Z548⟩,⟨Z762,Z1758,Z2863,Z762⟩,⟨Z917,Z2156,Z3603,Z917⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2447149 ok2447149)
