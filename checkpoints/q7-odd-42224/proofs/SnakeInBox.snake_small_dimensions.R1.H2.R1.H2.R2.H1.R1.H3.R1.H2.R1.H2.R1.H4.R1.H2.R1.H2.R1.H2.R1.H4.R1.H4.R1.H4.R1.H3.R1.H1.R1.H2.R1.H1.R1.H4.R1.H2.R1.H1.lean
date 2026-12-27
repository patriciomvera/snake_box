import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s2446896 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3539315) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1351717) (lf 1958095) (lf 110016382146554406048989228)) (node (node (lf 1302673) (lf 13892780056) (lf 1302673) (lf 1302673)) (lf 11068532859376786292748) (lf 48934106603545) (lf 974935)) (node (node (lf 6641530511650192507012) (lf 125356540198966) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1107989974220161190) (lf 1826911) (lf 3416479)) (node (node (lf 51129237020685) (lf 117661971955796) (lf 51129237020685) (lf 51129237020685)) (lf 55531042086981) (lf 1062977070778040484) (lf 3211591))) (node (node (node (lf 4630814725) (lf 3539325) (lf 4630814725) (lf 4630814725)) (lf 12148056197) (lf 5704933395) (lf 140203907735787)) (node (node (lf 936836693155217544) (lf 116558702215196) (lf 936836693155217544) (lf 936836693155217544)) (lf 16040452263) (lf 119311441764505) (lf 2056315)) (node (node (lf 118208171548823) (lf 12483264570) (lf 118208171548823) (lf 118208171548823)) (lf 9224227823600260169882) (lf 9371954918371161129118) (lf 3326223)) (node (node (lf 6375596059) (lf 15033401440) (lf 6375596059) (lf 6375596059)) (lf 40136939708425) (lf 9076870068535266394278) (lf 3211601))) (node (node (node (lf 581639) (lf 1105987) (lf 581639) (lf 581639)) (lf 15503581351) (lf 12544182333624451366932) (lf 132507192074449)) (node (node (lf 15944596496403) (lf 116559775957036) (lf 15944596496403) (lf 15944596496403)) (lf 12282388643) (lf 16846135515) (lf 8523604031)) (node (node (lf 84628054252200188107194376) (lf 16107044931) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 12819325111) (lf 1013431976714764496) (lf 3359011)) (node (lf 53328528777241) (lf 1695949) (lf 16175145191) (lf 3244383))) (node (node (node (lf 24740957921293) (lf 15436144742) (lf 24740957921293) (lf 24740957921293)) (lf 1400875) (lf 103367511432038939215151174) (lf 679987)) (node (node (lf 83418980732527781374738436) (lf 117659824472116) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 34638441930791) (lf 51132995575837) (lf 8523849825)) (node (node (lf 32437539397651) (lf 14227767375) (lf 32437539397651) (lf 32437539397651)) (lf 1556640) (lf 15504007331) (lf 3359031)) (node (lf 15100813457) (lf 14832771277) (lf 16040943787) (lf 3457383)))) (node (node (node (node (lf 1597573) (lf 3424633) (lf 1597573) (lf 1597573)) (lf 29140078338053) (lf 62128917192777) (lf 132507057823949)) (node (node (lf 1433759) (lf 125354526933016) (lf 1433759) (lf 1433759)) (lf 15906218149) (lf 48934106505241) (lf 7986798679)) (node (node (lf 1237015) (lf 139650191573046) (lf 1237015) (lf 1237015)) (lf 9076653868811560468630) (lf 105785658228184424664121374) (lf 3522821)) (node (node (lf 10478164980977407000588) (lf 131955623329876) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 125908377182341) (lf 1062977070777794724) (lf 3424585))) (node (node (node (lf 13221568645) (lf 3441023) (lf 13221568645) (lf 13221568645)) (lf 125906229436549) (lf 14430150867) (lf 140203907735727)) (node (node (lf 1812127763) (lf 126454307012636) (lf 1812127763) (lf 1812127763)) (lf 3691421747) (lf 119311374647448) (lf 8523833403)) (node (node (lf 118209782210711) (lf 647235) (lf 118209782210711) (lf 118209782210711)) (lf 12550840493) (lf 6510338129) (lf 3211543)) (node (node (lf 10805829783) (lf 15301836900) (lf 10805829783) (lf 10805829783)) (lf 99135754527527676485877828) (lf 9076870067985174806694) (lf 3424597))) (node (node (node (lf 1630343) (lf 647175) (lf 1630343) (lf 1630343)) (lf 127005875364007) (lf 121510330785941) (lf 132507124990160)) (node (node (lf 46731190509587) (lf 126455380754476) (lf 46731190509587) (lf 46731190509587)) (lf 6863008549520194945170) (lf 14698569883) (lf 140204578824383)) (node (node (lf 119307817394327) (lf 17046683715) (lf 119307817394327) (lf 119307817394327)) (lf 12819292335) (lf 1013430876934635680) (lf 3178789)) (node (lf 123705863954589) (lf 1794255) (lf 7449976939) (lf 3490145))) (node (node (node (lf 95118293082253) (lf 1106044) (lf 95118293082253) (lf 95118293082253)) (lf 32438613270563) (lf 103367511432038389123694614) (lf 2023635)) (node (node (lf 99516339626131) (lf 131953475846196) (lf 99516339626131) (lf 99516339626131)) (lf 34638307581975) (lf 123709890978005) (lf 1024097)) (node (node (lf 120407194837147) (lf 15033172047) (lf 120407194837147) (lf 120407194837147)) (lf 680003) (lf 59930430972003) (lf 3506487)) (node (lf 2885984291) (lf 15906480325) (lf 68727060930667) (lf 3441003)))) (node (node (node (node (lf 1597587) (lf 3539321) (lf 1597587) (lf 1597587)) (lf 10773348923200854310916) (lf 123709085556881) (lf 1080994218401956012)) (node (node (lf 3288473609) (lf 139648178307096) (lf 3288473609) (lf 3288473609)) (lf 3154468903) (lf 53332287332377) (lf 17114783959)) (node (node (lf 47832447000599) (lf 12482895930) (lf 47832447000599) (lf 47832447000599)) (lf 3825639449) (lf 123710025195679) (lf 3211529)) (node (node (lf 14832345237) (lf 125358687682646) (lf 14832345237) (lf 14832345237)) (lf 1630279) (lf 56631493189671) (lf 3195211))) (node (node (node (lf 11074183301) (lf 11543085063) (lf 11074183301) (lf 11074183301)) (lf 56628540137507) (lf 14430134419) (lf 8855513644349823500462)) (node (node (lf 12013707411) (lf 98967589650476) (lf 12013707411) (lf 12013707411)) (lf 3959873587) (lf 6241869907) (lf 17114816731)) (node (node (lf 7896026205551422750854) (lf 14228676692) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1417373) (lf 123710025212065) (lf 3490073)) (node (node (lf 12819095707) (lf 139653412798566) (lf 12819095707) (lf 12819095707)) (lf 647245) (lf 7584161895) (lf 3359063))) (node (node (node (lf 40133852274697) (lf 14228185172) (lf 40133852274697) (lf 40133852274697)) (lf 15637733513) (lf 121510330671253) (lf 974947)) (node (node (lf 46731190542357) (lf 100067638165556) (lf 46731190542357) (lf 46731190542357)) (lf 11363446580124630417428) (lf 53332555817045) (lf 140203773386943)) (node (node (lf 720660063086346376) (lf 14227767368) (lf 720660063086346376) (lf 720660063086346376)) (lf 17114325151) (lf 6778806307) (lf 3326247)) (node (lf 10805813401) (lf 1925339) (lf 7181459499) (lf 3391845))) (node (node (node (lf 918828891648401540) (lf 94568200896536) (lf 918828891648401540) (lf 918828891648401540)) (lf 837765199746654370) (lf 9076798002144061571222) (lf 2056371)) (node (node (lf 99516339658901) (lf 12214362166) (lf 99516339658901) (lf 99516339658901)) (lf 93696104703966975552176150) (lf 123709890928797) (lf 3195139)) (node (node (lf 120409073868947) (lf 15435874383) (lf 120409073868947) (lf 120409073868947)) (lf 1728707) (lf 13134568226422340206628) (lf 3440955)) (node (lf 87650737709102135901454371) (lf 15906480269) (lf 68726792478765) (lf 3285391)))) (node (node (node (node (lf 2483101701) (lf 3391869) (lf 2483101701) (lf 2483101701)) (lf 125906229436579) (lf 1080978823360118928) (lf 61030076833839)) (node (node (lf 14026940557) (lf 102265050841116) (lf 14026940557) (lf 14026940557)) (lf 11745452199) (lf 6510288969) (lf 16577650871)) (node (node (lf 87421443301523) (lf 123157785346106) (lf 87421443301523) (lf 87421443301523)) (lf 11585104751532957909018) (lf 140202699612375) (lf 3211535)) (node (node (lf 4228128799) (lf 139652339056726) (lf 4228128799) (lf 4228128799)) (lf 963883583311200390) (lf 108203214782563847118569510) (lf 3342667))) (node (node (node (lf 1105927) (lf 12214255623) (lf 1105927) (lf 1105927)) (lf 11745419427) (lf 51132995625029) (lf 62129856946257)) (node (node (lf 14161207443) (lf 13087637548) (lf 14161207443) (lf 14161207443)) (lf 12282405043) (lf 6107586587) (lf 8389615725)) (node (node (lf 18143619751945) (lf 15033983072) (lf 18143619751945) (lf 18143619751945)) (lf 34638576148511) (lf 123709890961617) (lf 3490077)) (node (lf 8191210140627843104918) (lf 876623) (lf 7047258185) (lf 3539287))) (node (node (node (lf 9731907717) (lf 15033491552) (lf 9731907717) (lf 9731907717)) (lf 127554490237064) (lf 990909030104334484) (lf 1007699)) (node (node (lf 29139004465157) (lf 12080185396) (lf 29139004465157) (lf 29139004465157)) (lf 12148170901) (lf 68725718605853) (lf 1148555359906676926)) (node (node (lf 972865490711134344) (lf 15435874376) (lf 972865490711134344) (lf 972865490711134344)) (lf 140200551833775) (lf 15504023779) (lf 3424565)) (node (lf 15100813469) (lf 6241755205) (lf 16846266603) (lf 3539301))) (node (node (node (lf 647199) (lf 10201096216) (lf 647199) (lf 647199)) (lf 1417261) (lf 1777753) (lf 1126035161941164210)) (node (node (lf 117110136316053) (lf 13893025846) (lf 117110136316053) (lf 117110136316053)) (lf 105015642841239) (lf 1008927827197329564) (lf 3285391)) (node (node (lf 1286173) (lf 1015887) (lf 1286173) (lf 1286173)) (lf 55530505183301) (lf 130307766132901) (lf 3277119)) (node (lf 11476983971) (lf 909391) (lf 68726792429645) (lf 3359091))))) (node (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (lf 29140078338083) (lf 1712209) (lf 132507057873125)) (node (node (lf 1433745) (lf 116558433779736) (lf 1433745) (lf 1433745)) (lf 11068532857727317475340) (lf 6510288983) (lf 974903)) (node (node (lf 7822122132367603810436) (lf 126456051843126) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1107989974220161174) (lf 69825498701911) (lf 3449251)) (node (node (lf 10477894764999764770828) (lf 123159530176596) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 55531042021381) (lf 8707908163813707907236) (lf 3342663))) (node (node (node (lf 78582687194285503361908741) (lf 3359103) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 15369412773) (lf 6107619411) (lf 132507192090799)) (node (node (lf 1204243) (lf 117658213859356) (lf 1204243) (lf 1204243)) (lf 16040583343) (lf 123709622509721) (lf 8389615723)) (node (node (lf 118209782161559) (lf 139650460008506) (lf 118209782161559) (lf 118209782161559)) (lf 1532085) (lf 9371950412022486253726) (lf 3358995)) (node (node (lf 4228112407) (lf 139653010145376) (lf 4228112407) (lf 4228112407)) (lf 57729259986953) (lf 8781695141208057757862) (lf 3342675))) (node (node (node (lf 1122439) (lf 1597575) (lf 1122439) (lf 1122439)) (lf 15503646887) (lf 12544200349672429617172) (lf 132507057856721)) (node (node (lf 29138736029715) (lf 117659287601196) (lf 29138736029715) (lf 29138736029715)) (lf 12282388627) (lf 14967070931) (lf 69826438225983)) (node (node (lf 88520954929301) (lf 16107724912) (lf 88520954929301) (lf 88520954929301)) (lf 12819325103) (lf 1013431976714764448) (lf 3391779)) (node (lf 10625756950164884652048) (lf 1679555) (lf 16175145189) (lf 3277151))) (node (node (node (lf 24740957888517) (lf 16107044871) (lf 24740957888517) (lf 24740957888517)) (lf 25841543503907) (lf 103367511432038939215151126) (lf 13651140118577370775602)) (node (node (lf 86321931657363) (lf 123157382692916) (lf 86321931657363) (lf 86321931657363)) (lf 31339772698647) (lf 68725718556701) (lf 1040497)) (node (node (lf 50031738724379) (lf 14228774996) (lf 50031738724379) (lf 50031738724379)) (lf 1597507) (lf 15772442787) (lf 3408183)) (node (lf 8264866511433774596240) (lf 15906513101) (lf 16846250155) (lf 3506535)))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (lf 55528894341157) (lf 53331750363153) (lf 132507057823917)) (node (node (lf 927837191354318982) (lf 126454038577176) (lf 927837191354318982) (lf 927837191354318982)) (lf 15906218125) (lf 5973401625) (lf 7986798647)) (node (node (lf 30238247673875) (lf 12482797626) (lf 30238247673875) (lf 30238247673875)) (lf 31339772813337) (lf 105785658223678075989245982) (lf 3547567)) (node (node (lf 10478164982626875768844) (lf 14228095060) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 954875284410613892) (lf 1892455) (lf 3457353))) (node (node (node (lf 10000375941) (lf 10200743943) (lf 10000375941) (lf 10000375941)) (lf 8412526040113556504708) (lf 14698586323) (lf 140203773485287)) (node (node (lf 82814444134824463330082835) (lf 131951865233436) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3959857203) (lf 123159866687640) (lf 8255266875)) (node (node (lf 6715326495144419672198) (lf 1597519) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12550840477) (lf 106389051217826615441096736) (lf 3326231)) (node (node (lf 12819112095) (lf 139653278580836) (lf 12819112095) (lf 12819112095)) (lf 99135754527523827993837576) (lf 1908841) (lf 3473749))) (node (node (node (lf 1122313) (lf 1105999) (lf 1122313) (lf 1122313)) (lf 8486322024707295297670) (lf 117112149942421) (lf 132507124957392)) (node (node (lf 46732801122323) (lf 131952938975276) (lf 46732801122323) (lf 46732801122323)) (lf 1482805) (lf 16846119067) (lf 140204578693311)) (node (node (lf 88520954912905) (lf 17047249022) (lf 88520954912905) (lf 88520954912905)) (lf 12819292319) (lf 1859683) (lf 3211559)) (node (lf 10805829785) (lf 1925327) (lf 7315742819) (lf 3514795))) (node (node (node (lf 112710479126669) (lf 17046683655) (lf 112710479126669) (lf 112710479126669)) (lf 58827831877675) (lf 122610110881991) (lf 2023603)) (node (node (lf 117108525670547) (lf 12080611380) (lf 117108525670547) (lf 117108525670547)) (lf 93694038668630720082395158) (lf 123709890977949) (lf 925793)) (node (node (lf 120407060603027) (lf 15034081376) (lf 120407060603027) (lf 120407060603027)) (lf 811075) (lf 55531981545509) (lf 3522871)) (node (lf 6644080675) (lf 13758931085) (lf 62129722712109) (lf 3309933)))) (node (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (lf 11611185315) (lf 132505178579089) (lf 1067481769849749676)) (node (node (lf 5435957257) (lf 94568469331996) (lf 5435957257) (lf 5435957257)) (lf 4228243495) (lf 5973385289) (lf 17114783927)) (node (node (lf 47832446984211) (lf 13893058618) (lf 47832446984211) (lf 47832446984211)) (lf 1531963) (lf 140202833862871) (lf 3227913)) (node (node (lf 14832345229) (lf 126458199326806) (lf 14832345229) (lf 14832345229)) (lf 56630687899719) (lf 108203214782563847118798918) (lf 3244363))) (node (node (node (lf 13221666949) (lf 11543830572) (lf 13221666949) (lf 13221666949)) (lf 56628540203047) (lf 14698569875) (lf 9372026984762365821102)) (node (node (lf 14161191059) (lf 100067101294636) (lf 14161191059) (lf 14161191059)) (lf 3691405331) (lf 6241869851) (lf 17114816699)) (node (node (lf 1253401) (lf 14362001475) (lf 1253401) (lf 1253401)) (lf 102266662387868) (lf 123710025179345) (lf 3522841)) (node (node (lf 12819095703) (lf 16107143280) (lf 12819095703) (lf 12819095703)) (lf 745549) (lf 62129454243913) (lf 3408215))) (node (node (node (lf 9739988966106397196292) (lf 14362001415) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 15637717129) (lf 990910679573217476) (lf 974931)) (node (node (lf 29138736029701) (lf 102266661453876) (lf 29138736029701) (lf 29138736029701)) (lf 1387137825643986964) (lf 53332555816989) (lf 1148555360443678942)) (node (node (lf 7969714099905612644488) (lf 14362001480) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015911309487) (lf 7181492323) (lf 3522861)) (node (lf 123705863938201) (lf 1053962173398220994) (lf 109412288176133265261609002) (lf 3424613))) (node (node (node (lf 918828892453732493) (lf 98966247473176) (lf 918828892453732493) (lf 918828892453732493)) (lf 1053937981860438178) (lf 9076770979996205891734) (lf 1859795)) (node (node (lf 117108525703317) (lf 13087719478) (lf 117108525703317) (lf 117108525703317)) (lf 93696104730989123407757334) (lf 123709890863261) (lf 3219847)) (node (node (lf 837756402579759250) (lf 15436734566) (lf 837756402579759250) (lf 837756402579759250)) (lf 1859779) (lf 13134550210374361710628) (lf 3473723)) (node (lf 11208532131) (lf 663631) (lf 62129722662957) (lf 3309935)))) (node (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (lf 12148121765) (lf 1728595) (lf 110620845065368920025317422)) (node (node (lf 10805715081) (lf 13087506460) (lf 10805715081) (lf 10805715081)) (lf 12819226795) (lf 6510288921) (lf 1144050110474928310)) (node (node (lf 100615582834835) (lf 125356808634426) (lf 100615582834835) (lf 100615582834835)) (lf 11585104751532957843482) (lf 140202699612319) (lf 3244303)) (node (node (lf 6375612447) (lf 125359358771296) (lf 6375612447) (lf 6375612447)) (lf 1035941177349128326) (lf 131407277777063) (lf 3440973))) (node (node (node (lf 73735) (lf 12214919222) (lf 73735) (lf 73735)) (lf 12282290339) (lf 46734814781461) (lf 7584211025)) (node (node (lf 12013756563) (lf 11543314476) (lf 12013756563) (lf 12013756563)) (lf 12148170915) (lf 104576584825608357357961242) (lf 8389615709)) (node (node (lf 84628054252200188107210772) (lf 15301640259) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 69823216705591) (lf 123709890961569) (lf 3522845)) (node (lf 1318945) (lf 876611) (lf 7584161865) (lf 3359067))) (node (node (node (lf 10268778629) (lf 15301640199) (lf 10268778629) (lf 10268778629)) (lf 127554490237064) (lf 990910679573102740) (lf 1007667)) (node (node (lf 46731190509573) (lf 12080242740) (lf 46731190509573) (lf 46731190509573)) (lf 12148056213) (lf 53332555767837) (lf 1148553160883421374)) (node (node (lf 972865490711117960) (lf 16107044936) (lf 972865490711117960) (lf 972865490711117960)) (lf 140200551833759) (lf 15772459235) (lf 3473717)) (node (lf 10805780625) (lf 7315497029) (lf 15906726059) (lf 3359079))) (node (node (node (lf 647215) (lf 13087473688) (lf 647215) (lf 647215)) (lf 24741897609229) (lf 53332287348821) (lf 2023543)) (node (node (lf 99516339626117) (lf 116560447045686) (lf 99516339626117) (lf 99516339626117)) (lf 105015642742935) (lf 1008927827197264028) (lf 3293443)) (node (node (lf 15944730714125) (lf 1695868) (lf 15944730714125) (lf 15944730714125)) (lf 55531042054213) (lf 128108474179749) (lf 3350935)) (node (lf 12013854883) (lf 1712335) (lf 68726792429613) (lf 3391859))))) (node (node (node (node (node (lf 1204357) (lf 3375481) (lf 1204357) (lf 1204357)) (lf 55528357404707) (lf 53331750395977) (lf 132507057873069)) (node (node (lf 1302663) (lf 117657945423896) (lf 1302663) (lf 1302663)) (lf 15906218155) (lf 53332287348761) (lf 8523800679)) (node (node (lf 7822230218758660702340) (lf 131953610063926) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1107986125593821334) (lf 69825364418591) (lf 3482023)) (node (node (lf 10478164982626875818004) (lf 125358553464916) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 97926681115943859833552900) (lf 1044961022799544484) (lf 3375433))) (node (node (node (lf 10000343173) (lf 3383707) (lf 10000343173) (lf 10000343173)) (lf 15369281669) (lf 5839151123) (lf 140203907735783)) (node (node (lf 1543675923) (lf 123155772080156) (lf 1543675923) (lf 1543675923)) (lf 1071961176664260774) (lf 123709622493337) (lf 8389615707)) (node (node (lf 100615985488019) (lf 589891) (lf 100615985488019) (lf 100615985488019)) (lf 1532077) (lf 1843297) (lf 3522835)) (node (node (lf 6375596055) (lf 126459138850916) (lf 6375596055) (lf 6375596055)) (lf 44535120437257) (lf 9076843046387410583718) (lf 3375445))) (node (node (node (lf 1237127) (lf 589831) (lf 1237127) (lf 1237127)) (lf 127005338427555) (lf 121510599237843) (lf 1085498367919587536)) (node (node (lf 46730922074131) (lf 123156845821996) (lf 46730922074131) (lf 46730922074131)) (lf 12550824099) (lf 16846151899) (lf 115457101795695841518534718)) (node (node (lf 84122774184073) (lf 1015875) (lf 84122774184073) (lf 84122774184073)) (lf 12819325087) (lf 1013431976714698912) (lf 3457315)) (node (lf 88521357631641) (lf 1794253) (lf 131957033582820) (lf 3293535))) (node (node (node (lf 42334217805837) (lf 16107233392) (lf 42334217805837) (lf 42334217805837)) (lf 32438747504683) (lf 103367511405016791359471638) (lf 2056439)) (node (node (lf 99516071190675) (lf 125356405981236) (lf 99516071190675) (lf 99516071190675)) (lf 34638307680279) (lf 68725718491165) (lf 1040481)) (node (node (lf 10404368998033204142098) (lf 14362001487) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 565315) (lf 8634112179769926238370) (lf 3424567)) (node (lf 1335331) (lf 14027432077) (lf 9224444023324234498218) (lf 3539303)))) (node (node (node (node (lf 1335431) (lf 3473785) (lf 1335431) (lf 1335431)) (lf 55528357404677) (lf 101553901350691461298487312) (lf 132507057627309)) (node (node (lf 1187857) (lf 131951596797976) (lf 1187857) (lf 1187857)) (lf 1062944631225090188) (lf 53332287332425) (lf 7986667575)) (node (node (lf 47830433718291) (lf 13087752250) (lf 47830433718291) (lf 47830433718291)) (lf 3825655861) (lf 123710025195735) (lf 3383707)) (node (node (lf 10537312397) (lf 139652204838996) (lf 10537312397) (lf 10537312397)) (lf 1026932878448541828) (lf 61029942616103) (lf 3490121))) (node (node (node (lf 11074117765) (lf 10201653272) (lf 11074117765) (lf 11074117765)) (lf 1368103) (lf 14295916691) (lf 140203773485231)) (node (node (lf 10134659219) (lf 10469998620) (lf 10134659219) (lf 10134659219)) (lf 3557187619) (lf 1794139) (lf 8255135803)) (node (node (lf 7895918115861830975622) (lf 1695939) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1482925) (lf 123710025212121) (lf 3375385)) (node (node (lf 14966595743) (lf 131956831289446) (lf 14966595743) (lf 14966595743)) (lf 99135754527527676485877768) (lf 7047274597) (lf 3490133))) (node (node (node (lf 13745036271621) (lf 1695879) (lf 13745036271621) (lf 13745036271621)) (lf 11208532105) (lf 121510599237781) (lf 132506990739664)) (node (node (lf 15944596496389) (lf 11543740460) (lf 15944596496389) (lf 15944596496389)) (lf 1387139475112869924) (lf 9224371956933029675162) (lf 140204310388927)) (node (node (lf 119307280490633) (lf 647240) (lf 119307280490633) (lf 119307280490633)) (lf 17114325175) (lf 6913040483) (lf 3227943)) (node (lf 123705863954585) (lf 1794243) (lf 7449960547) (lf 3342691))) (node (node (node (lf 112711552868493) (lf 17046757502) (lf 112711552868493) (lf 112711552868493)) (lf 96218878664867) (lf 9076798002144061571270) (lf 2056419)) (node (node (lf 117110136283283) (lf 139650057355316) (lf 117110136283283) (lf 117110136283283)) (lf 93696104730989123407855654) (lf 121510733455517) (lf 3162371)) (node (node (lf 120407194820755) (lf 15301640271) (lf 120407194820755) (lf 120407194820755)) (lf 1614019) (lf 59930430971973) (lf 3359035)) (node (lf 2886000675) (lf 15906611405) (lf 68726792478821) (lf 3211631)))) (node (node (node (node (lf 873787397950718084) (lf 3219847) (lf 873787397950718084) (lf 873787397950718084)) (lf 12148056227) (lf 132506252353681) (lf 1957999)) (node (node (lf 5436088337) (lf 98966515908636) (lf 5436088337) (lf 5436088337)) (lf 7449468967) (lf 48933972287513) (lf 16577781975)) (node (node (lf 47832447049751) (lf 116560715481146) (lf 47832447049751) (lf 47832447049751)) (lf 11584834533905444192282) (lf 123710025162911) (lf 3195149)) (node (node (lf 8117288054694580748428) (lf 131955757547606) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 98530627489893313900199942) (lf 108203214782563847118798886) (lf 3260747))) (node (node (node (lf 13221798021) (lf 12080021511) (lf 13221798021) (lf 13221798021)) (lf 10846928735012479320070) (lf 8043744303020015894674) (lf 9372022478413690945710)) (node (node (lf 10403111059) (lf 102266124582956) (lf 10403111059) (lf 10403111059)) (lf 3959840803) (lf 8255168603) (lf 16846250171)) (node (node (lf 18143619768341) (lf 14362894422) (lf 18143619768341) (lf 18143619768341)) (lf 1564735) (lf 123710025179297) (lf 3195163)) (node (node (lf 14966579351) (lf 139654083887216) (lf 14966579351) (lf 14966579351)) (lf 876621) (lf 7047274569) (lf 3473751))) (node (node (node (lf 9740205138888510980100) (lf 14362402902) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11141415048) (lf 990910679573217428) (lf 974899)) (node (node (lf 46730922074117) (lf 12080144436) (lf 46730922074117) (lf 46730922074117)) (lf 1387139475112755220) (lf 68725718605909) (lf 1148555360443678910)) (node (node (lf 972865490711134356) (lf 15033172040) (lf 972865490711134356) (lf 972865490711134356)) (lf 140200551866551) (lf 6913024035) (lf 3375413)) (node (lf 10805813393) (lf 1679437) (lf 16040960235) (lf 3457381))) (node (node (node (lf 918828892453707908) (lf 100065759117336) (lf 918828892453707908) (lf 918828892453707908)) (lf 1053944579064430763) (lf 9076798002144061472918) (lf 1859763)) (node (node (lf 99516071190661) (lf 12214403126) (lf 99516071190661) (lf 99516071190661)) (lf 93696104730988573316399126) (lf 121510330736797) (lf 3227907)) (node (node (lf 981886983952629915) (lf 16107044943) (lf 981886983952629915) (lf 981886983952629915)) (lf 1613893) (lf 13134568224772871192612) (lf 3522875)) (node (lf 12013838499) (lf 647239) (lf 68727060930637) (lf 3342703)))) (node (node (node (node (lf 2483200005) (lf 3441021) (lf 2483200005) (lf 2483200005)) (lf 11611185285) (lf 5839167571) (lf 110621361578709332567638062)) (node (node (lf 14026940553) (lf 10469572636) (lf 14026940553) (lf 14026940553)) (lf 16040452267) (lf 5973286937) (lf 729145)) (node (node (lf 118207768879251) (lf 126456320278586) (lf 118207768879251) (lf 118207768879251)) (lf 11585104749883086422042) (lf 140202699579551) (lf 3260687)) (node (node (lf 2080595991) (lf 126458870415456) (lf 2080595991) (lf 2080595991)) (lf 48933166964805) (lf 131407143297191) (lf 3457357))) (node (node (node (lf 188423) (lf 12482723847) (lf 188423) (lf 188423)) (lf 15503515811) (lf 12544200349672429731908) (lf 132507192107241)) (node (node (lf 7748434236364146507923) (lf 11543371820) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12148170899) (lf 14967087323) (lf 1711436586065690716)) (node (node (lf 84628054252196339615170568) (lf 15302418532) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 11732696719070832476190) (lf 123709890896033) (lf 3178785)) (node (lf 18144022470681) (lf 876635) (lf 132506789404901) (lf 3277149))) (node (node (node (lf 10268844169) (lf 15301927012) (lf 10268844169) (lf 10268844169)) (lf 15570616456) (lf 1761367) (lf 811091)) (node (node (lf 46732801187861) (lf 13893009460) (lf 46732801187861) (lf 46732801187861)) (lf 99517749035156) (lf 53332555702301) (lf 1040509)) (node (node (lf 1269787) (lf 1015880) (lf 1269787) (lf 1269787)) (lf 9371806279240076607646) (lf 15369789603) (lf 3506485)) (node (lf 123705863905425) (lf 100344827939109294114897932) (lf 16040943843) (lf 3408231))) (node (node (node (lf 9961593105864873607174) (lf 10201137176) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 59926403964965) (lf 48934106603593) (lf 1040503)) (node (node (lf 117108525670533) (lf 117659958689846) (lf 117108525670533) (lf 117108525670533)) (lf 135802505322647) (lf 995415378645057692) (lf 3326211)) (node (node (lf 51129237069845) (lf 17046683727) (lf 51129237069845) (lf 51129237069845)) (lf 46734143692805) (lf 130307497435301) (lf 3547567)) (node (lf 15235080355) (lf 1695943) (lf 59930162339885) (lf 3424627))))) (node (node (node (node (node (lf 1335429) (lf 3408249) (lf 1335429) (lf 1335429)) (lf 55528894275619) (lf 62127843418185) (lf 130307900350637)) (node (node (lf 1433735) (lf 123155503644696) (lf 1433735) (lf 1433735)) (lf 11611185293) (lf 5973401673) (lf 8523800631)) (node (node (lf 7822230220957683957892) (lf 12214829110) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1107989974220062870) (lf 105784551419033653416149022) (lf 3514795)) (node (node (lf 10478164982626875817996) (lf 126458065109076) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 125908377247941) (lf 1062975421309026468) (lf 3408201))) (node (node (node (lf 11074084997) (lf 3408255) (lf 11074084997) (lf 11074084997)) (lf 125905692565637) (lf 102157552558725185994768402) (lf 132507192058031)) (node (node (lf 1812111379) (lf 125354795368476) (lf 1812111379) (lf 1812111379)) (lf 1466419) (lf 123159866687700) (lf 8389615675)) (node (node (lf 118209782145171) (lf 1597512) (lf 118209782145171) (lf 118209782145171)) (lf 1532061) (lf 53332690051105) (lf 3178773)) (node (node (lf 6375858207) (lf 131956697071716) (lf 6375858207) (lf 6375858207)) (lf 57729259970569) (lf 9076870068535266164902) (lf 3391829))) (node (node (node (lf 1368199) (lf 1105992) (lf 1368199) (lf 1368199)) (lf 127005875298467) (lf 119311307530389) (lf 132507124990184)) (node (node (lf 29139004465171) (lf 125355869110316) (lf 29139004465171) (lf 29139004465171)) (lf 12550824083) (lf 14967070875) (lf 140204578824415)) (node (node (lf 88520954929289) (lf 1597564) (lf 88520954929289) (lf 88520954929289)) (lf 17114325179) (lf 1013431976446263456) (lf 3522851)) (node (lf 10805829789) (lf 1925325) (lf 1925227) (lf 3318163))) (node (node (node (lf 9887797121270329483268) (lf 1015815) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 58827026571307) (lf 103367511432038939215052822) (lf 2023651)) (node (node (lf 117108257235091) (lf 126455917625396) (lf 117108257235091) (lf 117108257235091)) (lf 30239992635415) (lf 105180088500219139439820828) (lf 1024113)) (node (node (lf 87421711769747) (lf 14362992726) (lf 87421711769747) (lf 87421711769747)) (lf 581699) (lf 1876069) (lf 3473719)) (node (lf 2617548835) (lf 14832738501) (lf 1941613) (lf 3359083)))) (node (node (node (node (lf 1335443) (lf 3506553) (lf 1335443) (lf 1335443)) (lf 55528894275589) (lf 132506252353741) (lf 130307497500845)) (node (node (lf 2214731785) (lf 10201563160) (lf 2214731785) (lf 2214731785)) (lf 1433647) (lf 6510288981) (lf 17114783975)) (node (node (lf 30238650343447) (lf 12482838586) (lf 30238650343447) (lf 30238650343447)) (lf 3825655833) (lf 140202833862875) (lf 3178761)) (node (node (lf 121506572181645) (lf 123159664394326) (lf 121506572181645) (lf 121506572181645)) (lf 8412670172895966150788) (lf 57731273252903) (lf 3162443))) (node (node (node (lf 13221601413) (lf 10470088732) (lf 13221601413) (lf 13221601413)) (lf 30239724199971) (lf 14698602707) (lf 140203773452463)) (node (node (lf 10403094675) (lf 139648446742556) (lf 10403094675) (lf 10403094675)) (lf 3557187603) (lf 6376104027) (lf 17114816747)) (node (node (lf 7896026205551489900678) (lf 14227767363) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1482909) (lf 123710025212113) (lf 3408153)) (node (node (lf 10671579287) (lf 15436054630) (lf 10671579287) (lf 10671579287)) (lf 99135754527527676485861384) (lf 57731273498697) (lf 3539285))) (node (node (node (lf 40133852209157) (lf 14227767303) (lf 40133852209157) (lf 40133852209157)) (lf 15637733541) (lf 119311307415701) (lf 1007735)) (node (node (lf 29139004497941) (lf 139649520484396) (lf 29139004497941) (lf 29139004497941)) (lf 1387139475112869908) (lf 1810525) (lf 140204310257855)) (node (node (lf 119307817394313) (lf 1695816) (lf 119307817394313) (lf 119307817394313)) (lf 17114325167) (lf 7181475939) (lf 3309863)) (node (lf 15100813471) (lf 1925315) (lf 8255299691) (lf 3375461))) (node (node (node (lf 918820095555379332) (lf 85772107743256) (lf 918820095555379332) (lf 918820095555379332)) (lf 129204361715875) (lf 8191327264458147414166) (lf 2056403)) (node (node (lf 86321931657349) (lf 102266795671606) (lf 86321931657349) (lf 86321931657349)) (lf 93696104730989123407855638) (lf 123709890928845) (lf 3187075)) (node (node (lf 120409073901723) (lf 15302516836) (lf 120409073901723) (lf 120409073901723)) (lf 1630403) (lf 13134568226422340206660) (lf 3391803)) (node (lf 6644129827) (lf 14832738445) (lf 59930565189677) (lf 3244399)))) (node (node (node (node (lf 1089541) (lf 3375485) (lf 1089541) (lf 1089541)) (lf 15369281699) (lf 1008921229322190992) (lf 62129856929895)) (node (node (lf 9731940489) (lf 100066027552796) (lf 9731940489) (lf 9731940489)) (lf 7449600047) (lf 5973385241) (lf 16577781943)) (node (node (lf 84023517438318590189256710) (lf 117660227125306) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11585104751532957909034) (lf 140202833862815) (lf 3162383)) (node (node (lf 2214846491) (lf 14362312790) (lf 2214846491) (lf 2214846491)) (lf 98531217785703672605851654) (lf 108203214755541699262988326) (lf 3293515))) (node (node (node (lf 7231862348606289805445) (lf 12080701492) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10847144907794593103878) (lf 1744981) (lf 1974385)) (node (node (lf 12013723795) (lf 11543273516) (lf 12013723795) (lf 12013723795)) (lf 3959840787) (lf 6376087579) (lf 16846119099)) (node (node (lf 31337759301641) (lf 15033172035) (lf 31337759301641) (lf 31337759301641)) (lf 34638576148527) (lf 123710025113761) (lf 3244315)) (node (node (lf 14966841503) (lf 17046683772) (lf 14966841503) (lf 14966841503)) (lf 745551) (lf 7584161893) (lf 3490135))) (node (node (node (lf 84122371432581) (lf 15033171975) (lf 84122371432581) (lf 84122371432581)) (lf 15570616484) (lf 972894631594852500) (lf 1007715)) (node (node (lf 46732801155093) (lf 13087703092) (lf 46732801155093) (lf 46732801155093)) (lf 12148170917) (lf 51133398294557) (lf 1148555360443547838)) (node (node (lf 972861642219094152) (lf 15301640264) (lf 972861642219094152) (lf 972861642219094152)) (lf 140200551866527) (lf 106993846205060452603936802) (lf 3391797)) (node (lf 123705863938193) (lf 6241787981) (lf 15906726115) (lf 3506533))) (node (node (node (lf 647185) (lf 102264782405656) (lf 647185) (lf 647185)) (lf 1053944579064422562) (lf 9076798001593970114710) (lf 1728691)) (node (node (lf 117108257235077) (lf 12214460470) (lf 117108257235077) (lf 117108257235077)) (lf 105015642841255) (lf 1008927827197329612) (lf 3252619)) (node (node (lf 981886983952621714) (lf 16107823216) (lf 981886983952621714) (lf 981886983952621714)) (lf 46734412161093) (lf 13134568226422339960868) (lf 3244351)) (node (lf 15235063971) (lf 778319) (lf 68727060930605) (lf 3482023)))) (node (node (node (node (lf 4630683653) (lf 3473789) (lf 4630683653) (lf 4630683653)) (lf 15369347237) (lf 6107603027) (lf 132507192090855)) (node (node (lf 14027071633) (lf 13892812828) (lf 14027071633) (lf 14027071633)) (lf 12819226791) (lf 123709622509781) (lf 1693418338057388088)) (node (node (lf 100615985504407) (lf 131953878499386) (lf 100615985504407) (lf 100615985504407)) (lf 12819325099) (lf 8265145767599913156766) (lf 3293455)) (node (node (lf 4228112411) (lf 131956428636256) (lf 4228112411) (lf 4228112411)) (lf 57729259987013) (lf 9076870068535266394310) (lf 3178833))) (node (node (node (lf 319495) (lf 12483354682) (lf 319495) (lf 319495)) (lf 12282355879) (lf 12544200349672429731860) (lf 132507192107217)) (node (node (lf 1220629) (lf 13892943916) (lf 1220629) (lf 1220629)) (lf 12550856883) (lf 14832853203) (lf 2089087)) (node (node (lf 84628054252200188107210760) (lf 15436636262) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 11732696719070564040734) (lf 123709622460577) (lf 3244321)) (node (lf 18143888220177) (lf 12175328519692063703106) (lf 15638257893) (lf 3211615))) (node (node (node (lf 684626317392527492) (lf 15435874311) (lf 684626317392527492) (lf 684626317392527492)) (lf 15570600072) (lf 47834326425623) (lf 811059)) (node (node (lf 46732801122309) (lf 116560312827956) (lf 46732801122309) (lf 46732801122309)) (lf 1499191) (lf 68725718556749) (lf 8523849841)) (node (node (lf 32437673631771) (lf 17046683720) (lf 32437673631771) (lf 32437673631771)) (lf 1564833) (lf 15772475619) (lf 3522869)) (node (lf 15100813465) (lf 14027432133) (lf 16846282987) (lf 3424615))) (node (node (node (lf 1187975) (lf 10201194520) (lf 1187975) (lf 1187975)) (lf 59926403915789) (lf 5973401685) (lf 974951)) (node (node (lf 117110136283269) (lf 123157516910646) (lf 117110136283269) (lf 117110136283269)) (lf 855784546461073558) (lf 1008927826794610844) (lf 3350935)) (node (node (lf 51129237069837) (lf 17047347326) (lf 51129237069837) (lf 51129237069837)) (lf 55530236715013) (lf 1062977070778040516) (lf 3178821)) (node (lf 8338730055520019054755) (lf 1827023) (lf 68726792233005) (lf 3506547))))))
set_option maxRecDepth 524288 in
private def p2446896 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x290e339855d1486115a52ec47f14b710742204a598d2211c252bc4e30d79295626d848f08851cd640a873494a703b45204a5194921a7a527c21b04a92936403869e94971104524c9e5100d291e10d88c6926324c400a4a4590a2258c0454a4381ce0052520c42d01791f4e40587d2947f243441f8014947b077c4cd4a3b83be056251cc1df0a9128de33a8584946b15742c24a338ec220943964a3180fa0efc38c88150f2128be1808305036604b23e4c7cb0f9128b621484728fbf202c3ef476b8e161daa411c825104528ae4058808945315642df85a0944f27ec40241af835e02d40954a2590161d92511c4f309d60f4a50dc48b12a5284e385875e93bf10a423649c9827a20663ab881b0e5d1bce505875c88bf272431486250de6117a3edc0e7085a1152379c5ab108e253c3908641869a276a22fc95d13921894423894f0c52284c47a845f0de60c3c43e872106a2276c045864100ba076c050832f065a1ba44aa8a0107de01d4003802d04960952386c7f90cc51bce22f895d1392189450988f50c4218a430a86f30dae1a44386472194360d82386c95911ea1a2c4ef880f0e0e1cc440387010fa2201438687db0ec2254c423894f0e42022c40c887d13ab072c1b0481992b2044424589d5045a0d8440c8a218376012c09f4a1180fa015438b88130e1d1c864ac88f50d16277c40387010fa2201438687610e42254a4eac68b0b2a197c178472192b21a2c1b0809b03b60c8c40c887d121e08b408882b105e11bce31289590d16211c4a78927073618a44a68925108a0cd436689d5100a201c38687010ec21db43e88351068e022c487808d0d4e0ac417782ed021208b41198231062e0c6413080a9033a01f438c86f30de2000400b881900ba21f4088832d12a622ec23b87210ce619dc21881ff002920664ac8255043622ec390c2010446255c2a68a108dff01f437f872088bf25744e4862512b2284c47a868b0c52185446c830d1032117c51087570e02201c4ea4a2191ea0aa418682cd066a23d4154830d0d16211c4a782cf06a20074045808d13aa201438687610fb628824eac94f108e0d444ea808a94431a2c4a68925108a0bbc17680a5046608c400086f10b861bcc4ab87190f02153403e8593022a0e5222fc9c91032284c47a88d9061a257431289590d16188431486150dae1a444ef88070e02288448782a90d160c344ef88070e021d5c16682cf003a201438687f90fb61d844a9836108be170c4ab4a1b8396076c045445f8d4e0aa4186868b108e253c4a68925108a153410385930b2a198c119842508be000417786f106721bcc38c807d011a022c0e78a1a94431d5c47a88d905520c342e18957140e0c9445d4a0784160b3240cc8d9140e243c1a386d70cd2284c4ae89c90c4a256431086290d22206250cc1f90495206647a88d9061a1a2c4ef8805100e1c3438087571031277e4ef869e903323d446c82a9061a0b3410086670d1618543ed88190cae16541168256903323d446c82a9061a1a2c40c4a07942623d4154830d12ba272431289590d16188431486a71432199c33486911033254c423894f13be1a7c40288070e1a1c043fc875710320b3416782011436281c50fc1cf03c2022a503c847129e281c0458415140219342678a1d8bce1af250dc6e912a9281e4a78927140e254406e841d113a198c2a689570b02182431f83d309d61512503c94f124e281c2a18545094a103c43e83d3019e13340b4889c93bf254c423894f124e11e44ef89b908fe022c4a881cf0a8e150c20784e907a528664ae8a13139218943148a190dad27564ea86e903c2255250cc94f108e0d4404588f512b21a2c493839b13b6286443e49d58d3e1ba44ea84790a8e255250cc33505520c3450c87610e1a1d5440282cd0d3e080437489d508f2097c4aa809b0a8d2866154830d05da0bbc11681090222095c4a9820108ea0b3423c8a178ebe1a7c385881093b70d44045805d13b5285602e825c94271a4c1a686d6942317ec2b84a0f883a198a506c9d91039282e38387ac94130aac1674a0789d213bc1e94a0590362062501c22305b9280620a854493ff27e440249fd8f9e27ee41287da93f320943b049f7844627d62e1825f013a19324f9c18b030a018c0b0815f13e3000403e86f1102a1c6237bc0010deb1bdc37a49ef8fee1f524f6c42f08ed27ae15482ce93d311dc08482ee93cf0f8432649e590361e9a4e4c9c912b9278e00083bf0dea200c3c949c993921b4c34988f50d2219ec36c8847129e1ba44aa8351069e0d1c04589d5121e277c0f086490c961a9c2a385450bce16ac26783ed0d7a206438088070d3e0c3418788d910fa0cbc2e184a50c2627861e884fc93bf11e44dc89dd882a07842a349db84ba097c0f9824a93b31c0c3ac49d7882a192a37ec0010dfe1bf24e4c6d90da627244ae834f129e249c302860d07a61a4442389d70dd225541a8808b03c215142a384e90952017414580a093af25741a789d5908e253c374895506a2105404549d39032274640d880693931b641a786d9108e253c4e489cf86a2022a4e6c8071397206c3ab49c98c9210544aa89c78dd225724e2c6af0d620f4a4e1c5c1048609724e0c90f123624544dfc37b08790f3e1e78014937b118c33082ee9377120c24d8884937326e44c7848712a926e6241849912a5) (q (ReplayFast.packedGroup 6 0xc1c47f8683061a0aa45a68335068e0d3c1a8891901161a9c02e819102a2042417787650ec2202c4128771103a1d5418b86bd04fa2c5a5a6c43709ee13fe0e8836089f31b9c4cf44f789fe0f1427c4307869a1de4183823f13aa022a183c69306020c1c3388123023e1b5c25e851e83c704cc24b80d706222d342678b4f0dd21b9c4cf86dd134613dc16782d514120a9c32d8661055208041058919161e23fc4cd83410d66179c34986d713ea0c0c1b08327036a078a27bc4cf0dba268c4b58939086e1d5c3ac875d1036202c3e58807103a1eb434f843f0b56196420e86bd131e179c34884f7168e0f844e286d30c4a26744f3cae912a913de28c89e709ed2d3e32a865316692d3618880d7092e133c3d887570eb21d7440d880b0f96201c40e87ad088610fc20d86530cb2107434f86bd0dce1b742d585e70bf62d344da8b4f0a5e19325a7c497099e035c3ae87cb0f5a10fc20e899906221d5c40d88070ca61a7c2d5841b08861cbc4af85b5074e26c409e86950212193429c8470969b16ac5a28967134e256c2d583750b6a2a444d649678b56259c3268b4b8d220fec207853908e211b4022836f0736271431286d292cf16ac4c8893510aa259c1cc89530b6a264c5a4c55916712d1e2d5864c968b14bc289864d13291ec626782cf05aa282415386550cb61984154820104162c3c21f85e70bee1e943d3882510361ec4403869f0dba16ac5a2891f120a26d41a086b30d261b5c18185010a26042455c8994968b19341fd84150a7a103c2978b4510da248c53b8360968b2d0c5a286d30dae18a41a38351107e022a5a2c6670d2616044804b438d6624344e245e18ab2156c31a42738bc209ca5a0c2250b012cfe15582d2967b204c37680009677044409e471390061c4a524ca4908792ce634786250b3d2cbe35386bd0dce179c597414b813600940a5805e966f107459ac2cf0de610fa599c5e10c912cc622c845b085212aa3ccc799077d2cbe32689b4965b050440c82ce96570aa41784b298cd2114a593c0cf059d29b61888890903f0c14181829f14d91f563ea84cf0fee207c35e4b2585fe093416e4b238b8626aa590c2dd0cee115a58fc31101ae050258ec66506011cce32d865f0d7a1ccc2b84b1b8aa615544f14b198cb210fa58bc2a905992c56087810b13e12c4e1118584941f0dec5074b118cc210fa587c6bd155a10fa586c1110d1a0bba544c3930b2d28be11d8a2e8e672a243ea470b8e161cca38cc71900f92c2e2dc895e961315342c94add95ba1a7a583c66f0a920f7c2294b05823a02f2581c9ff0d3d2c06340841d15ff1a7c524843e87d70fac2c347d18b7a1602380c7d10e02201c34f86510ca615cc53a844095eb1a0c48447938f260efa3e8c7a70fa22bd2507c54d0add1fe62a6841d0d12110450787a5104a1fe257ec12308e5149e293813a95f70374246c4db09192bd62b9865d088112362468af495f314042954af786f6296a57ac37b08852bce10f858095e319fc4d84aef8b7e1602576c12706092bae06b844095d319fc2498ae78b6a1a7a3dec20b13551e560a382548e630dec4af46f984760c0213bc7bd077e1be43ca41f9853207e413b47058f961cc2381c7590eb61c0c382881d0faa2b9635e86570ae12b1e2ac85bf158d096e561822504b616042c283e900520e2a571c12306092b86341830d09321a7a56fc44b07152b764e682cc95b720943d8477983b60d82393c71d0fe21de2070c00101c21bb4409872695a710ac22c4ac3844a0e242c2478f905e226c44f878f0b562a64452889d0b7622ac2da88a90b72229c2ac8ad3081e2b0c56cc6250d1e27142cf86d30a260e6256bc5130da52b56090847095a71e3c44e85b5115216ec45585ab159e2b0a568c1cf06a20d82567c6250c952a3e0e781e1151d2b3630f855f0b3d2b2e08f808a9593143c3694ac7842e1602562c0f708ad277633686d48f1f1e3c54c88a48f1f277434188970d02228c33f88a90cfa22bc33d878f0a2622ac312834d0db527764ee8ac3915e2b0636e88ac93bb1a7c4ee88a3090e22724eec9dd114a126444e49dd8d22144c4ee8abf8f1e22aa4eec479113e226c4178abf138a1b4c36b862906a227740454abf88f2103c2a3854103be13bc437849711411e3e37388ac8ddf1bbc3c783be957b15342b84abb85de0bb40898233046227c22e4c5c90b9a15ba55cc41d08c52ade1d5809307512ad606b8495059e19842204ab38d520c5a558c6290c952abe150825c955b20743d4c80b0f512aae343833b05dd2aa60ec8360954f0a7c12e4aa58d320c0a3c8c55d0b011ce63c883be8e0f1c1c39c4aa38d260c0a550c5130d221b5a54fc21304a929de1a18a76953b0d541814a9b8ce6115254cc6e91159273e1a789ce83e709740f9825e952f0d041814a95847e022a549c21f04bd2a462ac857e951f18a40454a8d8d660c82545c6e711192a263fb881e950f08e412c4a8584760b041824a8394260b42540c23904a929fe154830d05a129f62a685ad0ae529ee1a686930da929e61a5836094ef0d140454a758faa1fdc3d54a73847e29ae535834914e319ac1834a6f84760b0417f4a6d8356022a535c34905fd29a611f825c8e771c2c39d4a678dd2262a4e8c9d10fa1299640d87d094c71ba44754a51891e294452a4a618856115252fc1df02a5) (ReplayFast.packedGroup 6 0x1b5c11f8b2f8ce20c023acc4370fe213dc2678341069a1b745b2886d1122248c56c849701ae0c4420a8b4f14121d5c3ac881b1016201c40e869f0b562cba4f0c43716d60d84165843716d62e843f889e115b12e8600580450006010c083815093c30d3421b8b6b0fe2278427b8b6500ba0d241a6841513861ec431a828b0c912e7e31486489707179c5cc4b7d8ce619bc2f24b458c421b524b3c3e107da19223d6c60b0b1101a60f184cf16fa01a445988bb061a0aa424987ad112603745c186dd0dce0b3c46388cf11961d5c568881b174a23223d6c6e716fa078c03488bf1172288c45d849311660c343418833099e10dc46583270dba233c31087ad11021b644e78809882a19223d6c8bb0bce180c463880908bf16e434f43078dba233a034cb7d086e1b9c36e83310fe20c1c47a883b120a242444b8b8101ba0c9447782ab08be2e241b089cf069e10543d8805d00d20a1c1458255097e130412f86490b36092c366876183fa1b6e0fd867888bf124c41d84cf169e0b3c3ab881b100e2ba434f89030b561b6a183c4cf0d060c34154832508be247c4ad88ab0d4e124c06e8b83059e269c3ab87590eba206c40587cb100e20743d68ae90d3e1af422189ad0b56179c183445f864a0aa418684370fe2133c3b08847121e22744af8b810d4e037416787570eb21d7440d880b0f96201c40e87ad0d7a179c4b3847908fe125c4a9887d0a26117c2a3866f1695259e06e830d0d06133c5c1869f087e16ac20d841d168a259a3b0c2a9061a133c2498b9f0ec220bc06e8b83059e21743ab8ad110362e944304761886e1fc4249830d0d062e045d0876106c12e964038ae88ec32e04154830d0d060cd44e784150c9a16ac34f8805102220943be87610ebe0bbc1678109017e037406b886f174701740a84ba18926133c21b85e70c16202434f8ae90b5616e436d89a490132024403880b103620743d386bd0cb21a9c4e04b9f89260aa41868683115e03745c182cf13561d5c3ae860b10361f2c40387ad0d3e2ba422185ab060e26c25cec69f13a7274c35e4b9b8b861932183c375060d2df60f18b7d0dd223125bec43716f92e6631286468e7b1cf403e4b978926123c4aa473d8e2e204c39e4b958d2a28a25c9c60b043e16225c8c08301020d7223ac62b0da911be237866908e92e3e11682ec8fe30f041e484fc8e4f04240aa433d867a1c9c03e471d8fe21c724eec62513ba2ce257ac67d15e92e36340868311f92e2e306864880d302841f7806909f92e26186831110e90e3e1b6838e921b24345118898970f05e427e4b858c4218143244b8381ba0aa41868683059e1d5c3ac875d1036202c3e58807103a1eb434f843f088619642b686bc970314c40f08a1f139e18a436c4b7f82120bc25bec33109ed2dee0718b67823205523b2c65d087615ca2c1c11d08e10c1e10f85590b05078e0f183070eca2d9a5bcc26b062d2dde20e843e96eb00a42c24a9586060c0408f8a94943b08043dec5c30b111d9613c82cb0dd21b744d1897f10da22444af81df09260d845ba89090d060c3415487650b56170c3de8adc8ecb25fc43681df06c22dd43b2833314ee017420a87b104be0fbc01680748ecb24240ef8361066a252c4bf84cf09d60c9c0c88b71124614e43538155021206cc177835d0eca0a8c4058647103a28725bac1df06820d241a583330116064c20a87b096e708fc1804b718c9619341f685d507a52dbe1a0833296db046c071815096d707440ef84f696d300c40834b67860e2d963738b638dba26d25b0c4bf097a11b2578c67d15e12b661a5834901151cce19388968e071ccc38182cc8db7189436d8ace95a3189434785bd0ab2168459c804706de0ff4567840f15b1220629786488db7105429789cf0db10c1e18381e304f20b2c36d869316ba21ec440834d15a22d7c36b4b5d83be2d361a6836095171a4c36c86d7080219c42ef8301048618c2496c35906b6022a36dc6db060e078c4968a8b04f20b2c29c853d169a01743bc815b068e06441994b4d8a7a0fec5a6492d8db6078c54586db060e09e449649db8dce24124e2cadb100924b616581df06c20d1c19981930f622d3437389768db70c1c0f1827905962d7436d81df06c20d1c19984f303261ec45a68401079624b432489db0c251ec602e80a08db709e45ae84cf086e21ec416888110ea1a0c18682a916c61b6c1a3834f10ee287c353854708f22d84326864b0bce0fb431086bd07a62084275877d10de1d7c06e87b08db721d4154830d0d062204416887b0db607842a3847916c219341f689c50dae1a442544b63910221ec28984bd110a11fc5b0864d0c960fb431083d296c316ac2e18add0416222236dc6db15a314c41b046db95a21b6636d86650db12b463148ad101152d7e35989c509e60cca5aec4cf05960fec20a853d081e14bc5a6887b105a21d443e89c5061a273c36c86d70c4a1884348888b07a622142da84eb10de03742498b00969b0d841a3834f06a20ccc0458191169927861e389e096b7170c5acc60316af156c2c043078dd20c1a4edc19113b62d36022804302a1276e2e18b5506c20d441a6834f0116276c5a6855907322ce25aac40107f6192a5a9c34706c12d4620e84648bef17ec2fb89a6969b01740a8825f03e604741128014860f078c443843709ee07444b58859099e))) (q (q (ReplayFast.packedGroup 6 0x28c25ecc96d1276216c5184bd7885e19e25eac05102812f4e30b859297a3144c2a24bcf85620c625e6c33905dd2f2e34982b9069a0c0a4b1c97b0026002400887e88fff258c3ff4bc986ea161a5e3c68115712f161558aaa97871a0c468403b807a00ec09f4bc186e20dcc33c43db87b6110a5dfc739177710fc1ec84408977107c0b184d7177612ea283cbbb0a0d2ef61b4836508812eee20f84af087d1cf639e81c297730da41b584fc89a3107c268843e8fff00243ff4bb782c20c724ddc00913752ed601e803b02792ece1d58573176329943c34baf8fb215ca583c8dd160d2eb6084813c975702b40964ba791f2004c00480110fc11cb656d872c96f702e433c4b71801e001c0814b6f86f615ca293c111083a12443aa875d15b61c145058526969f15342cb45278ffa149c21f49f1801227c2391c2690aaa1c8a38bc42102161c5a50dc00914352d2e210843e960f004c00880090f992aae06b82ce951b0aec3f44a1b8022004c3d149f18026004451f49bb802600443e247ff80261ffa4a5cb0d0ffa0cd428086d6928f09944f8494386fa110a49fc5850b020fa41c5493d8d0e0bb249cc68f0c56167a49ac66f08a924c620a864c925708b439382f0924f1f9c24587ca91e726ec4c7848b110d235e1548801059e22e64e5876291371adc266487b9122214624e895e909b213450d887c909b121c24e888490872104443849d12a9210624d849910f920be23784710d2a0a72412c55b0cf10d5615f835515190b1616382c50799206e0738b04902b0ab415786f690270fb41f484589017016405048038cde115a400c2a905dd169e15482ec8b47168c33385a682e305c41e647ff80221fea320c34f0c811ff63468b06802b219400a47f790b21fda3f4c8690fd11f9e41687e68fc320ec3f047cd906e1f323fdc85112611f2e42a87ca8f8f21843e347c5905e1f123ddc85d0f751ede43687b68f4720cc3d1479d908e1e723bdc03315550f4e42683d28733212c3bd436f80920dba1b1c84106c50a660238298872f0ff41cc429d87fa0a721b3c3f506cd0e561fa839486cf0d9c1cb439586ce0e521e9c84307a5004e00983d2801300241e9401180220f4a00ac94300291fde49c80148fd3251c00a47e790f600523f0c8f300291f3646b80148f9724d400a47c7927e00523e2c89b00291eee49e80148f6f252c00a47a3917200523cec92700291dee4958014879b0f3400a436f86de00521b1c36300290dc61b8801487870f0c00a436d86da00521b9c37300291d463bd87508e571dec39543bf8f8e0efa03ec7c700f900063e380008efb1f1c3e2474d90061d3239cc8150e711bc640a86f08e2b205438a470990261c220f8c77d03e102ae3be80aa80471df401147538efa1d4a3a2c80b0e891e2640587888e87206c3a1471b90361c6a3b7c81b0edd1e6e3e587b68f1b1f2c3c647258fee1c9238fc7f70e3d1e5e3fb87e08f171fdc3c54741904a1d0225dc82509751c8e41287228e2f209438b46638ffe198a3a3c8010cc51d163fe86628e871fec33145d38fd2174a3a0c7e70ba5155e3e6855689771eec25d44278f46109a1eec79b07b91c963ce83dc877f1e5c1df41f18e8e07c2391c74103e11c7e3a281f08e371d0c0f840ab8e4a02aa38bc723015501f638f807c8e131c5c03e46fb8e3601f2011c7090045000637d800095771a2455d4b15807a2c5212dc00904b52c7e2978b4a96370dac58d4b0188fe2c02521c3731485284601d8a10960f12045a74adf892e2c7a55ec4ef160d07160e28b7a921b244c4864aab86da2b7a549c5ad157928661588aaa8c6b170c5494235807e08d211bc03f046d109e1b484268aaf0dac2ab461d87f2187230dc3f90c35142e1fb850a8a0f0fdc283450987ee14221c2c3650709015601d805480a700ec029439780820e5a1cac041072910361f9840c822f00f408b45e1880217821c5c36d0715017e021805e88330fec20c441787f6105a096c045025904c6022813082570114095412f808a04ba14cc299143118c620086308497011c125452187fe148221ac37108690e361b6838c8c671004319456586e61592291c3ff0a45147e1ff851e87330dbc1cc439b880218d214ec36f073509ce14e82728297010c0a541af808a06ba5b5c91d0b6a243a5afc5130a852d3e20e811108c51c7638e807c8de31bc40004b458b86191a54fc05904a9288e02e8a9e93c318542ca47758efa1dd23f8c3190eaa1db6412876c8e1b15740ff46f58cda1682376c00104221bb4409874889fb20943864119823210cc05e430982ca000437a873683c7016c0ac406983c601a418484fc8eb301743d8815b07de00ac03a44fd8fe2224c06e88bf1172133c21b82cb13c221c43ac849706222d3c36e875f0d3e233c37385ab0d26232c3d384fd07c22dc24f0cb6b16de0d823f8c7f1117e22e416586dd0dd2233c37388c50d262d7c4658b4514451fc61a68306861301a4198830882531a6409483028eaf19c436b4309886e1fc427b84cf13c21d6436e8ba70a621d5c34986d70ce20c245d4c301047e287a3abc1bb10da224450f849701ae0c4453987570212206c397813a974f27843ac8360974b1d7c34f47a7898212f436b47578eae1e9a3afc811100e1df440d875f0f4f1e9c5d0cb11059d0c26022804710da1a4c1844a8b9516) (ReplayFast.packedGroup 6 0x40263bc2a90d062b72164c01100120f4c1648bc098eb03745804c73888219742b74c6b8caa197c635869e98e3027412e4b6b8d060c341548b6a8c0308b412a454f8a9e1802637c1230d3212845164c698d1e31a2565c697159531b61bd84930e0131ae4e8857098d318bc1a786d498cf047c0ac4c6182b606a40ab4c5f88d2248261ec69108d92f46121869706012ea62e08b38973f081c37b4b6b84162b725a4c37b14b92bce0ea8af29687187c2af85a095e7071c045483f8ab2182c57947218b7a2d22234c6e912321b9c48f86dd124611a439085e7122620fc4e04a8f82d213324e0c361107b2a3c50f8537173d1c862f38913107e0d3c4e78a1f082a24c432486210da22804390891500d2234c2e1891b065a319a390c91309de13a44f844698dba248c373891f0dd22464489883f08d2247441e89cf082a1c8241ec68f0c4a244c36a8b43081e1c862e08ace88d31c8448a86dd12461ba448c8469107a244c41f836103be287c43b830f062223bc4698693047e302a41ec913107e0d341a789cf11de287c187830d10ee234c252805d01f2056a234c83f0dd22464373891f0dba248c39089150b162f4448b890f0726121c5b5867f0d3e2014403880f13f22b6c502878d138230f4280850f08c2106c32c86bd099e11a4201853318be0ea2234c83f0b162f4448b84870cfe1a7c40289fb07262b6c230865d0b26165c14a84250836119c4038a6513f220f44858c610c92246c5d4856f152622d41ba837f03ce082c37888d30e9608d422c82e908d203e443b4c3d8e42245436e89230dce247c3748919122620fc36c8335069a0d3c4e788ef143e10545008547099e129435e88770cb62c324e0c721122a203c3c6880513f62b6c41f89130dd22464373891f0dba248c2c58bd1122e243c1c9848716d619fc30a86290b26270450f854b0cba15342678461123614042e18545080618fc61e83a898c3244c41f8c610c922fae4898bea98c3143c27486d918c2151262aca931887274434f4bd18d22144c24f829d13bd2706402880713f628142c9890d8cae1af2390c9c10dba248c373891f0dd224643908513122e143c28b8913107e243432586290da2287c1b04b11900a2ba2486c90f08fe244c41f8403082a103c4e7808b168627c431486470daa180c347891b123a2dac1bd854d07262ec2390c9c10dba248c373891f0dd22464489883f0e4210544e78a8e8e4310dc36e89230dce247c3748919122620fc567864b0c9a247414e86210c52287c2a28547099e0fb44868b4313e212fc3908335069a1b3447786410cfe243c249843710ee12a4068830f08ee2ba40848805100e27e44f28b1105dd1c863908aa1095127064e0890e9753244c5c28c5493831b9c48f8493175221dc2d58bd111a60cbc44c84e3092616ac21b85c30b82246c48e8a0f0fae1f4c505881d188627025e8c6e7123e1ba448c81df0dba248c5a688ef0d0620fc4898361139e1054186806905521a7c5008bd1100a2044280891715b6284c5e382cf021202fc5d14c438cb21af25d4c6dd12461b9c48f86e917522462547c361151e1b625d4c5ab122620fc2e185c1123624745078a65100e310c57488d3061e23bc349834d05722ea2633c5fb11690e961d2856e98cb0cd40dd83609393120408882a901ae27245554c638f7e1422630c34f143d31362678c4c844f182c2bf85810c9a089c1ef838a98bf0dd42294c078d160444244839318ba1194330865d05e2301c2cb4c5d8d161ee43da876b0f2e0bc432f859698b7144c236846f0cde10c409581b30dad11a60888b0d0cc211a262cc66108c9315e06280d50de1315630689f0976315bc5d883a898a715642ae824a98a319a422b4c4f8f2e1eaa3abc1a9035a1d5a626c37508b1312e2d983930759312605f8454988f03e45904c4586ea15ba3abc7570605310e1888ae8988311cc23681b5187f02b4095438f87ce0e3a61ec3750afd30ee20e846098730ea42c98c3793f61e1261ac4cf186710a42294c3180960eb2617c65d0b2530b62af86788aeb19742ba4c2b8f9e1534614c9fb0b2528ce1788a330279309e4f287b2984b282c3b44c2381ae235a53ac56f14ea10f2610c20b05a9307e27e8754983b118c396813a983710a433c4c19838204ea60bc79b0fc5304e16e8b21057a0aec6094c158ab21692609c38906d9304647786a7120d303e3a2881c981b0a7c15086d48f03194c20e84210b2e1bc43c0839497eb083c16847fd961a2fd43fe4ba997520d8255ac9cb13ca2ad2605c2b906012a5e15f8a96981306a40954c078f2e1d9a602c45318071154019838c980313bc207854897ff02dc0984bfd89d2143c2a1480390060f9c49a4acb95b20c04181824915952fee211842513c52e2e3148513143e151a209c41317152fe628989de8c5b18b436a4bf78ade197421e4bf58f361da25f9c895066222c25f8c2290f45296e2408a5a97df0ae416e4bed89022dda2e6c5cd09f90ce619c83370df52fae304860313e12fa621982bd0cf12f9e40e87a908852f96311864897c7065c18c4be18a9e15ba5e6c2b1021e2f325efc65d0b2d1fae31086af0da518063c985510ded0efe30083bf0fd5139e24e895084ef09dc2734aa3869a2a8a07dc32f065a224a074c8a501d203ec3fb4bdd857a1f825edc36906ca10f25decbb5177a)) (q (ReplayFast.packedGroup 6 0x1fda68dc9af0dd2267268cc389070e0f4c008801306d9345e3128a7a9a2b004400980090f8d344e067889299d3157433c460f870e183c2c44a9d8c4a2b5a15fc2bf1539336e009879c99330114024847298f318a40454c5b808a011c17f4bfb9336283c4ce4b9d834604fa5c0c6250b412d5624a8cda969f1a244cb45e38bc607fa1cec39d19d12c5e1ce8c7885930e741644af3873a2fea094c39d02512b661ce8c9893830e744e0483d873a20f2565c39d15e52a5e1ce8aca80130e740044011873a0042009c39d00252a561ce8ad8925b0e7449649cf873a273a53bc39d170129c61ce8a94903f0e7440f4a1f873a287a4bfc39d14ed19061ce864081170e74045497b892a25ec555496f8b7e25ba4bdc6f319b525de229803308a925ce4f7856e92df29c412b496b898a19e24a7c109152d24f64c588ad09ea13b44b1439d873a25ea489c30f161923e606180d30df90e76373839c91bb0c3458b4401872611821ffc42d06e10fee22c857b006a0e321cec39d12ee0fec200864887fb0ac449e43cb8942277a1e4c69118b50f065328a0e873b25dc5aa860b12de0f243c085e7073a0ff44b983c111f216b433f83fb07fe100436e86e912fe25ac19683250db22374489835f061a1a9c2a28547099e11e45ce439d92ee2d54305896f07921e042f3832d11ba0e741e0c3ff08021b744bf834d0db10e7620083fb0c96253c2e089730b56344c11683c907960ffc1e088f9061a0aa41ce85a7066a1b644bf893d064a27c21cec54d0ec61d9c4fc8a650f2e20142b78b4f073a1a7a689c67f0d0625cc12188f896ab25dc1e583c116aa184a688c5c30446095a67eccfd0eb52d562e18b5487fb17041fe42f3834604ea175c2f30caa0baa40cc8190275343e28983969a1b2f6c06586f09a172cf43874d0985522c3249ec33b1279341e1ef845a9a0b1ba44834d038ce23222680c6b319110f8e32583e30c8d33fe14e847699fb27bc5494cfb8c0618843244acf8b7a2b3a639c37b092631ca541ca83102133e631086d897bb0aec5ee4cf780fa1fca67ac2210fc132ee2fd8cba99e7180c2c34b3f8bf6082c506c6a7167e283435e4cf18d22147a677c5130b0710c42c14ce78c12180c4b14cc98a26128c2a14c238c52191a3c0c60d0c0a258a1b4c3690f012e2e2008b8a8e470c2c611435b8d260d6a159c3110e45031606282b2990b011c02485a287fb0ff420085a28f0319743c04bdf8d1a2f7a59cc68f1671320e6428c828c7716cc31d4cc38d1233ba640c365198526f634689bc89771ab425d4c2f8d1230ba5fdc00b190120fe2de883e964f0da45fd481f9942207a538c5bf14e128be0068a2e93930c3463b4757861627221adc35b0ead277634789dc8e470aac5934717856a1c8a159c2b30e2d283e2d78a0e86b31a4c1ac4ad78d222b5a57ec69915f91f462ac87d0978f11fc5e3481b8862206a576c69915d92fce34c8cc8943703ec5f949398abe24e245fc8bf143527c648989f0853b012414e4c938cca199c14d82a30bc92f4e4bf800919cd0e5620f84210dfa1e0c3cc839517a5313e2718c928e8f2c343b587468883153420e839308fa0dec2cb8c4f088133be23e8393083a15342d7837b0ae61f3c3eb8adb0f1a282c23283ab0882042402580bf02ad33b607a8c6184420b7262ecc6102611216088848518312f7e1788c5d0ece11943cb8bde99d7020402e813102b133a627484ef0025339e4bf801300221eda672c3df0831338e2a685af0ae133862d98393185f2b6c4fd8c2f08c9337e333858099bb090c34b8c1499b7035c66cc37b0881335e1a082bf060130562df8c1499ab29a411f8cd5004e095a1cbc049072d3356041805f14d104a656c812901150d4e15f823f06a60c02669c67708d9016602c825e99a30c4418788d0999f03442464ccd8ac208f42d04b4f8b5e2d3a517c00f145d1d06135874099970e3422c4cc98862049c23b4b6f8b5e15345b74a898b5e15345444a37804a00a451b82dc998f102c1d74cc585c6165a661c37906fe278a660c033071532fe323864b07c6027c20b4cbd8da20d8265dc37b195132e61bd84e319511c6e158854d0d1608c413482050b2e1c6c3ee4cb788ca32d63cd86629967185c658c26b0ba5293e5278836995f107427180d1161d04de09b8466995b10d433c4cab858604b2654c6bd103a1ea43e98bf696732ce4312839708d61b4a31dc37b0a9a283c3e78bb113f618ec2c94ca7885a329433b82dc994b0854110837099332b0c1c48c990ab613d427680089947115c22a83e707193286022804706090d6611f83590601305e34486570cb2165c60b8464993f095c013825c993b177433c4a2f858228ba64dc21d04bd1be616086f899332b0c07e867308b1325e21680ad08b132565ef846499271a9c5874c9184860c12647c22504bd323610a82210f6d322e22a845301da0db2644c34f0c521b52640c2c315b23202643c2bd0f6d3206640808a990b10041ff86d29907022c4e78361035a1b5a640c125060531fe2718bec98fb0b041b74c7b81ba033c4414aed85862bb2538c559044a085c1b785a49377272c50282cd0cb61af244fc89f13750bfe53882fe8fe30aac35387f105992f5e358869117ad0fae1f883ea93db0f343e5836f008a1a444f642c980260b22057c433015e133263cc0110012) (ReplayFast.packedGroup 6 0x1a246b7454f86d6153a69cc6971a7133863448ce099671aac65948d7816e235a56ec0b715b934ee3358d3a9a0f13bc6834b178d262c5a37ac6910de9110634484408e4702dc3914d978d12365a544c6891511096e335825a9747076c5d14801816e20022d3c0b70b4d353e3488d4e857f1a4c15f44758d1e11d26a2c68f1a892f7615c8bdc9b4f017412a40cb81960abe15782ce9b4b03d407287e895c71a645714af788fa27ac3798af69b47175c2b24da185522aaa66dc0110012336a5d7c1ed046d0d961b2836b0add008e031820d009e008c5d74d9f882a1d642a44d9d80ba056a5e0c66d0ac233b45e04d9b842a1fa26ccc4e1070210f26cbc41d08fa1002220c5af0881365620e847f087d1e4610c87909b2700842214d918c1619326c7c221042a00524f9c9f300c2062a6c6c21504421f9a6c5c2930b29362620f842102c935ee1578d7a9b0f1e341d64cc5872616bc2a68743196e1f746624d85857a039416e4d838dfa109a6b8c0f907fe35c4216841985ba088c20c4c03980630ca2bac7d30f5215d421e4b098b5a2c226c0c1e7046d2fd606f838317ea1bcc2214d7b819635ea5fac0df17e9198e50586629aff087c66f4cf5842a33d25a5c0cb169535f668580529af7108459a4d79843208a43e34cd38cd6334a6bbc0dd13d50bae01e803f05d525ce3d5865712e535d6463837b117500d6651803508ad35ce66189aa87ff016c02180f905ba085411183ff19451e2e3c5880c9ae303e40ab82dd19da011410a8ca506da115a6b7cab91add2d065a0838b0afd35be233839312a135b6004838a9ad309840ff481f8d32048c0ab81550136207a6b1c67718fa2bf2699c7ed0c3934b621280a508c933be10a82210fed3286378874b04692f1e4e28466974308a410c87f696ef272c4f28ba095e30e4c44e4041807a010423345038a062f1a56ac4db01ba2dda54ec03d00822d44429451d81e61472511c52108ed1f8607180ef0fd1147607180ef0ff5106616e82211945092607680ff178102de1248d2d0cfe1a0c48180b71116048c578867b069a0c0c62d851c84931a0c05b82cb0cf609246998ca1171a21d441d8513094633bc54e81df16be151c1f0841901061de409083470fc223ec03489068fc3064407b83330fc208f45114a9d8946144c31285c1153a1bd44eb86d90cde0a7c56a808a994319ec1248d331942144c58b4ca184921a0405b867b110a0d346ad877918b6047c650414584aa05142394d338d0634cc68288fe9a67092405b8d631a6635a26b5c3ab156e014a6b1c6811ad535766b186d69a670d346ae425b8cea090c12d8d329ad7263c37489969ad3221c6b3c6e9111d359646683311159345e09184a118de078c63e4c0d8012004c68b46558d5e1ac400942498d0219f405b8af5112221b44cc81230caa355c1248a6a8cab19f405b88910d02266457a812310da19ec1218d5b15da0c1454a82c100ba2e8c32a87b6958b0e24562451d85fe19c436b8c0d0a3a1de4045464f8d62193a23ac6af08e9358e28e808a9ac3016c0ad4d5f80ba2a526aec1231ab7090c17f4d5980ba05626abc1db0396022a6aac4571aa700a46514d518b82191a6a7c6b10a321b4a6a1c2410115345e00887e6824305540ad812100ba022a655c0090022004c3dd4ca184862b440458675170718bc6a44b558d623462568cca1125a29c24edc3350c2a140436c405780ae056a12dc5bf04b525ee02d81570cab00c412a40b7862202da327c5190dad02de33d8d170cfe1a0c4bd80b71a5a240c289834d0dae1be43388d431a9d02de68b897b0d0604cc32986550cf632ac2898b1711ea241c05b88fb15561d745058b5512022b444ed40b78d0619ec4bd8d17026632ac2898b17120e23d416586550852352c05b88971202033c2dc86e7059e241432785c1170532ae33d8cab171925ee3408d170cfa04cc33d886d15ea2bc44cc824312f6263424f89b70dce26d42e08b4319aa287c6a88c010a1a2f4a6a8c5c119aa287c12189c3193e017c04e854692f719f457a867b15e21a044cc8d511356257c329865512f535461218aed12dd353e1ac8a1f169932ae121834d162e0bfc1808517195535364e786d89a97127c0ec84f116bd193e33d8513093e10a423886510c9e1d6c4ec89ef103a15bc35e8375099e116c5af80ad039e04aa58bc243069a2cbc36b40b7816e1abc3588b168deb189437a44e7892e139a37ac5c10de935261cb85a89a4f13a46934d238b8218942d146f58dea2b5a58bcb171a45351e02582549a8b18ac2af85a89a87002c00187c69a7f262c68dc6e71311345e68b867f1a3534b633f86811325345e696867b0d0634fc47f8243069a0c043388d171a8313e44d04d3f8dd21a0c483867b1a5a090c1a683010ce2345c69ec6eb136534ee33a82430b4a327c63e48258d5e209269cc5bf0ab22b0c69986789a6b34d44d385b912b534de1ec83a89a6b16ec2db89569a67090c63e8c149a631ac4697cd190b0934b633e89a31a571ba44db4d29886219e263ec2c318f9349e277849f073a0024008836f13bd341e6838548962f13bc278849f1a322c5c22b4d2580220052691c49f1a3230ca05bc49f0a26296464c8aa1069a0d441a3834f0256287c05b8b5f17fa209427782c89a43065419381769a3f002400880130f95347600880090026)))) (q (q (ReplayFast.packedGroup 6 0x218441e8335139e1b340d08993053a27dc2f386bd161e205c20d89f913d120f619788a9135e0c8c48e86a710be26946458271130e125c16b853b06c10b5e430883d14ee0b5c1ce8cbd11010e762a38415139e0d8216bc4e310c2179c3048caf161e349c4c9841b15ae2c7c5c5427185ae09c416d80ff01da1f1c2ae883d08a233cc1ce483d90c2209441e850f138218243018d14907b150c2a086d90c7e20f216bc86105ad322e42f89a5065e22a443080bf01a2261c13882d785ae287e4128c8b0db218a450f8360991714d41b0482590c20d7c4e78ddd14021824301850f1a290b5e27784e90a7233ec68a4271865a218460982d71af20864114842d1916209470a86670cca180c31085e5110209c436c4971893e0f2242fce1712060c3c3418323123a26bc158832d11920cbc454897110be387c4ac8dc50bf60a744ac849d08be1b7440389b113ca1a445fc8dd1130d387e19688c9135e385c481830f0d060c8c48e82b1065e22a44c981110916387c4ac845f100a20444fc870b12263886632813a9c3f0c3c34182b112e2217c4ac8dc5819a03042fd86a70b72117c40288070eda299450286bd09ca13640be854f063a37142b74e1d900a27e430082ec9c371b9c4d64e179c2e26ba70cc8130c25385e43086dd0dd21b9c4d8899d125a26b2412c8251c2b115422b84e91a31384e37489ae9b031b744d84d278d621abc68a4c4d80960eba616c6030c1200224a1c5131286349a557c64113aa1de41b0808b03be053c5578cbe95df0c3c33f85b50726276a572ca65140a2b92508cc4d0aed0b463478c2c855f030c157407d8ab22bba00cc11101ae0aa405b87a50f5e27e456d8a130e1634241788b5105a204f409d82f3052600640478a1100fa0e4c3a78d809c23089402c4e0f8b8234ec5e84e0d8862047423949478d520c64559815f02c2251a0abcca308ae00140ab45f9884a108c5938c810bf127f654489fd19c5068e17882ed0346045a6eec9cf1bba2022705c2bd01da106264ec6af193a1b52604c143015a3022704cbbf059918b6357862c9b3733440888d9a9c0f02dc34088e09b9f16dc6e74e058ac6176c0ff4bdf87262f7a701c11316a1380635384fc88d711ac1cb49438a261faa06ac0d5128537fe0b681b895a70dd45694dad811e1cf24edc11115b61ff461789db08cd36ae19a85a68d6b1ad46d64c0f981e1af20abc02902ad35a613a81fe8ed70ac43ba876b05da0c5c1168d688c2f185c6d54ac98d622b226fec2ab140d37ee15c8a02863f03442424271863e0a6c1384df989361a7a22fc49d08bd37de2e08b818d1e2e02361c4670d8630ba6fac3c507a2184a6f9c5b91be30c4424e8adc9b23170c6c84b2f8d262cbc36a4def88ce271434f4ded800a00ac0988ba2954b0ae45524c5d88aa19dc6b8415798ba055a5c1c24117052d5622c882516aa19e26f5c7c70b5a1eea616c6af1859159635884cc898b147c26283d10ac937a6216842b02ed350e1118cf78b86097a496cb4d03c2287c496867106b12e7634083930b6a165a0ccc1991739289e243867f144e2a2264cc3f919ee187237ac49f0a2610a452c869119322fe43f58d271bd215040d4829d082a350c37a4b578c1219323c4c7890759181e3038b56903320644f54de9893e2d7a6f3c1090a02119a6d8cd191b6137961218d229bc7033c5cf4de1842e095a698c66d1a61377e61787ce9bbb1b445004ddb84ca0c5a6ecc5fb1baf082c6714dc584d609a46404bf9893e2fe25cfcdc513d52a3e1078b9e8a37146c5474dd58562244a6d9c69f13fe244a63fc42f0a3211c255ac0b7092e16e41bd869f156a201a63cc4c50a453166261852298af368445c85a6944f289c34f4c1f81a231fa496c693125a31e25e4c109083611da5dfc2a9055623ba54ec42f0a3236ca31dc3930c751ff63468c588e8f1a9c60f436b8a361b5a0d0c68d0d4e120420e845d02220ac417787fd0e8e1d8c3b483f706d61dbc4f2879b062e0c6454e81a08ba3094c05044b78446170c12f809d0c9507be2ae8bc8834312dc0d085d103de14243df8c57177d374e1558b349ba316e434f89d118e5373e1058dcd98d62b722b2c5650cf1372e00781fd0cf2130c21a4cad83fa003c6564dc9883e10fa5dac8ad09e62682396c48108ba2a743968bb485e706641794dbd92ca36f26e3c0d71b4212046e2c111103130760888c1c9a4b1abc35880090caa34926e1c5130cca19bc67f4dc187ea30ec4b24c798dae1b5428b8c789b7f08845f74aa5824e2a926dec93310a628c26ddc2b504d22aca60fc2ab183e282240ac6f7102a080c1664db98016000c3f34c299852201258ac2ed05de08cc1188b149b6f033c4f546738ce615846d44db5858e0dba6d9c477035e13322ffc5ff0be21e62384c7090f3e10326d8c6090afd36be07f80ed0fed36b635b8d189b57154c2c94c59822227e456d8c589b37033c46b40419b36115201dc03b0e5a010262ccc59161936a64bb8c8a9b37114c4bb80eb06d9343607f80ed002912be257842308c132ce06e8af680af03dc02b4c918b6a16b44ab4ad58442366a2fcc5f90add2b4634b8c90872b10741ca4023819a008a06fc0df1a1917ae2f58cb288f711ec56a4abb8d262b421cac65307290bae1758aba998b1a2466247478d1a1d1a011c37f00452f063338bc09adf) (q (ReplayFast.packedGroup 6 0x18f42e08ad703420e7c549477d90d21ba442c8483008601143be486d8006002c00688690bce1b9c43286e910b21b743db84830092011c02180451a8a188430181a115ae2174082851d106e212c1cf877d861e20b40ef877d05b60542425c04700862a4c1008254873f21542418683001a000c0058a65100e0e7c34f451d85520c34503820b19f909c627e880482ef125c5d24105801a000c00585ab020900e60068003001600e43fb86e910d104166f58625190902163018644807300e40018869001a002c27887fb00d20cbc41b407f892e0c3c5778b1080730c9c0ec807f017e14940bc84830d060b7c024800d0006002c51f82b110d21b7437387b710ca0cbc41b830d13d61d543ae89cb13f21c1440380851b7204145e6897104e221544938337022200e2042c483061a076403f80bf0092003428e8cc910aa211c57b8ae910ba1c84430407f82ee0f441e3808500fe000c005833100e234820bbc33110d20034001800b064e20cc24186dd0dce1edc432817707a6143c2a1832f08f2211c41b883b034216d44e482010ef920ee3478625159105de3738865001a000c00586dd0f6e120c04283c5081e05dc2a4819508f20cbc1f888371736217410589c90b562e646f54039909600e409d8dad0279202626a8dc8810f02fc043808500fe010c02280dd019e291441684a514bd1f1e0218045094628ea2d4c049008a106c20e85a910a91df6023804304a916a634884768af318942d4439f873e249a2b2c25d04aa15e41154483907621a4006800300161b743db834d18b50e7e021804508f2120c0ac81df10b109c64fc8b0d10aa352c36e886c834326bc1cf88c91c2626740d088e710c21b7437389b1135a09c4034898709d213bc68a86210c0a22044048d4c84e31b744d8886104e2273c4454271873e232437389ad0dba26c4709899d04e2077c430841514022e142878d150c1a37741b0439f8342239c4d7877d073e15944c380dd1152384c4ce827110c21b7437389b1135a170c3208aa88efb06843be88e68acb26bc1cf80bf1c26267413881df094a341c36e86e7136226b455e8bfd1a2a188456b89930aca24721cfc1a111ce0e7c3bec9a50416384c4ce88610f8e264c48e898708fe26bc36e86e7136226b43be89c9125a240a48ec9a504e2384c4ce84a50342239c10581df135e1b7437389b1135a2af43be8bfd180234543108a7b1206272424389589117384c4ce8271104b077c1b0439f873e264c3e3c7c7130e26bc709899d04e2077c0d088e70dba01a466489b08f8f09c4709899d0946077c4d786dd0dce26c44d6869112862d7a1cfc39f130e26bc2b2c82504e2384c4ce84a503be1b7437389b1135a2ff46008d150c061884323439f92b209e40d088e7104a0e7c18689030f8e06844d783330dce15944d6439f8342239c1388e13133a1f1c48e82ab08fa10740ef80b710c2374c16784cf0eaa1d744e58adb1416201c52e869f073e16ec61d89ad0a02150c4d78aaf1b011f1e1388e13133a077c3e3482599e6170c4d645659c26267413881df10c2170c1b08d5f14ed0e16151839a85e7138c5bb4271935e0684473888b1c26267413881d91152033c0dd82f3070a218437386dd135a26c449686f50ac909c60d088e704e2247415582f3070a222c709899d10c226bc37386dd135a26c449686f506c2240c4c983351b36244c454876309e20cc44e58825119237f44d2427184e21f1e4d786dd16a626c2138c1a111ce222c43083271152033c1c28e13133a06ec4d786e70dba26b44d8892d04e21596481899309162e7a179cd03130e32f41798225042e1f1c100888b0342239c06b8e13133a21842e189af00d21b744d889310bce180c3048d150a1e10cc2b2817102d6247445484e3141924c649889cf13810bce65e8d030b8626bc12b825f045a012c6c0888b092e068447380d7070a384c4ce80b710c224b448182a91b421d5c5198755132604244fc8dab05e5340e4d68cf38dce26ba65ec88b0342239c1c289a5156a256255ece13133a2af46934c8f817e235a1c2c88b03420c444734021870a007c01082d28293355c0a48a7299170aac1664c6b8d22273c6ae4b8b862216e46358df296db0aac1058df2963f00c40a84aa1969a1a4c3bc8d571a062aea53bc9e904be08945b687c694a7170c199860b1726364410f83df13ea105a50fc05b191d27a611d8de0937f10a4250845490bf0aac18e483d883a26fa3bec5b912b1141e15e8a52818b0584062439d8efa141a179c6910a26370c36b419b821e2044385880515b627e409d82f3033626f216bc10f037a04ea138c3470d662a820d0c9af1c3626bc43081a11116384c4ce81df04e2264c2518d810a260e72138ce13133a06844458323123a26bc19688c9065e22a416b89b1107a12944c384e312b2121c0ef86a706c2217c2d585c304e1217e4308640907b2184197832d0342222c709899d03be0d846cf89ce85af1b744d74271997626920d0c9af0dd226bc6c0899d10be2694191891d135e1a9c19788a910c2322c1388987092e0b5c50f832f115226bc191891d0d4e267442f89a5191609c44c3849705ae1afc70b8903061e14b441e86d9066a06844b389931a4e2b5a41ec32f115226bc191891d0d4e267442f89a5191609c44c3849705ae14b427186bf1c2e240c18786830562) (ReplayFast.packedGroup 6 0x2ce642189bf1371065e37389a082fb268446282a90ec6272c16780bf059a080c1048201140e266c3b48705140a1dbc4b4893710ae1a9c18b831904fa09ac05386bd0dfa133c259817d0f320c241ea84df033a065c4c180e109f2170c5ac8d1d14c211e409f8b378096097a58bc195012e097a588c5a11152159414e883f020a2bfe2e283e30c252bde2718cba95af2b0c5674ad1889e0b72567c2bb057a1fda525ca4b0d3d2b3614e86d287ff11e41ff8acb972e260a564c56507a5016602c8a9f049615921b5c98706d6022a563c1db0f612af64d88360955f168c32349479b76251a4bfc6690cee26c40ed834912fd2aa64d88158954301146374a9785662a564e6845e860b090c2ac883700860c140258bac9523117c4aa4a7b902229de50989ea94e316ac2d685c494bf16d44aa494b8222125c3aa89cb13f22b6c403894b05e22d44498858f0b41293e18680b7066a235c1768109045a0d3c4c389b100ba056412e825508f216ac1008adc948b232402e89929487264c1b049cf869a273a51dc5b912a928e608f82fe9467044450c4a2981f226fa511c331119528362fb89b294032b6c4fd8c9493db10a42cf867893bb20040848ba282932d944d94003800605224e8c00318d5273e0018aa08083000c0204673800619ca4e1c0031b51216600188589383000c65349b18006355a090c003024109260018248935f000c652466580061992094c003025126b60018c82934b000c565461f8006187a4cec003182505c60018170858b000c162436d80060db21b9c00306e50f3600183cc879f000c1e7437180060dc21e1c003078520be001882e9327000c54a49878006273a4bfc00314e125ce001897e92e3000c5214579800615e2045c003011525be37489b2904b22343748825133d256606e84e308fe2cda15fc48715cd02d605a82be9287358c09181e2927302dc34188e905722412498c4970d3d24b611e83d2924f033c60c491d8d322bf409184a31445240e314834f0db1162e58c86bc870b162c1c241a197520682262c58b0989239e5c181a080fb01f40d042d185a20682464ce0f034122a66fb81a091172e040d048818b1633fa436cde5034121a65ca81a08ce719cc0d04865959a0682430cccd034121762c58da290b32f040d0485595a20682425cbd10341211e66e81a0907f28a40d0425b84b6068241dc58b17f520de69d81a0906735440d0482d9ab6068223ac47503411f4658b81a08f8f35140d0477d9a720682390cd4903411a6e4b781a08d2f2b3c0d04695982a0682347cc690341199659c81a08c8320fc0d0463193ba0682317ca91034118ae5a181a08c4f1f440d046258e42068230fca97034117165cc81a08b8324e40d045bf958e0682122c2450341090612081a08b3b16740d0423d847a0682123c247034116f631381a08b37166c0d045a98c5e06822d2c62b0341168e30f81a08ac315840d04243848606822d0c68f0341167e34a81a08af3162c32045658b8206822afc5bf0341156634b81a08533162c14c44838b1618c2125c58b04950f4e2d181a0879316840d0439f8b4a06821cdc59f03410a7631281a0820b157c0d040878ab20682024c58b0735011e2c585c4808b162c14e40439386068201cc5bd034100362c5869a801725cc21e400389060034001800b0d0621a436e86e90dce1edc42c88650cca021c2678043008a0f4c27783e107da1fec5a38039160221543e38513079216a457f4045810e199443486e710ca1ba442c800d0006002c36e87b709061a0c357862115ae215402280470c9214bc67c87eb108e0cd41a38667090e28fc2f2869f05621a9c13088050eda0c5a023c00d0006002c43486dd0f6e1abc37388650c0a21b44194045808e15940d04043808e06840058087099e199443486e910b2003400186dd0f6e13a425e87fb13da00e42b28b00807321a437488590006002c00680390f8a010c02280bf01a220b40ef8150808f21a43738865001a000c00586dd0f6e01240238d22810f010c023800b001a000c33281050f4615e42418683073e1a7c4088a13149e199443486e910b2000c005800d00721f1424182a9010e0b3a1cfc8690dce2194005800d00060e7c36e87b70b5615945cc88608ccb120c186877d106d04162bc88690dce2194006800300161b743db8049008e348c082457990d21ba442c800d0006002c36e87b70792077c4238cc9110104160d08565020a21a437388650906011c0218d110b86096441b820118ed15962da8846820b21a43738865001a000c00586dd0f6e120c341885d020a17ec34f89d110950e7e43486e710ca1ba442c800d0006002c36e87b709061a0c2f3856510660e7c35886af07a6103c304885d020a20ec2bc81a1109614745328837100e1df434f45798cca19b443486e710ca0034001800b0dba1edc02480470af120ee43486e910b211e451c83c88acb179c43486e710ca1ba442c800d0006002c36e87b7008e010c302860d0c160f4c42e883b0342293c43486e910b2000c005800d00721f14241830d010e27ac3ad89ef10950e7e1cf80470086003400185649103121c42a43c990d21ba442c800d0006002c36e87b709060b7c02484790792249a1cfc04700860954100877d001a179c43486e710ca1ba442c800300161b743db80470086088c42e810504ba))) (q (q (ReplayFast.packedGroup 6 0x268435d832f114a13d416e866b0ce22b3c15c86dd1346322402c89ac89eb268401088e307fe260c27188c5034e221c24b82010446266c2fd84ed103a15d41bd895487ff008447183ff065e22921ffc3ff134223142fd899b0bce350401088e30b861e4432743ff934200844718d41034e221c1ff82bb09ea08642ae885512aa16d42e18d1116b216144f4822d1a3223fc18786dd180e268c5eb898e90ab008447188431a8113d627a835a9087085411e87098aca095a27ac99b07fe079400388c51342008447184371a82069c443893710ae13d410a86bb0646246435387090cfe16b42a68843045a08ec47f830f05621a7c402880713f213f45328a0505e22a4c35e810b0222083426c8d82908715342d6867f034e221c4628969126e09544aa805f0296008c0468b4d06c223fc19a830f05621a7c4ff8b148e13158411e88a88d770aec10a82dc8ccb11b436c8045053913d60d3884287ff268401088e30dba268c32783ff100e2814532899b1b5e270427a84ed0cca133c2d6854d188a11621ffc99b13421b744d181a7110e0ffc47f8683061e2a421ffc02111c636bc6a082b90d260d341ff830106b22704677824f169a2bcc64e809f1c321932327cd410042238c11185c307fe19d456b43ff9b5e0b720d3c9a109f2008447181a701ea03943fb83ff133615745d080f90877170c49f43ff934223142fd802111c6069c07c898301e2229427180bf12aa2e5c1bd8443155a13b20d3c8c513420ffc4cd85fb034d0ffe01088e304460b74567805b04be26842e184f8834f008447189a1087613b426781a708f20ffc0ad81d1114a138c4c189c108a9069e01088e3087613b4267835b1476159c0d388ff0d0626844b488570dce1aec1918919065e0ac445284e309ca260c4e08459137e11541ba898f0c9e19943e787d714ca25543b689fb0f1a201c15f8a8907260b8411983a9156e0c640af870888770084471835b1476069c47f8683134223144b4893710ae208440e873b0fa621544a5877f130e1534549832313aa13fc1b0856f0402081448c808b114a06ec1ba82b10d4e0a3c5908745130610ec27189f2933f0ac470043ff87fe016c567494b83b6367242ac81d0fa6205c4fd85670042238c1ad86650a9a2a4c1008955141e260c25082dd131e2b3c5ce87a780b61802332c9a10dce267c2b2829d0b8a0f8c30985d90bae19923bfc9a10dce267c2b2829d16be192c4c3835f013a056a327c4cf13421b9c4cf832f114a138c4c189c1094211641cb895506ea16e42b7854b0a9a0682276c4ed134113d650289a11382115426784ed8d7a1a9c1918918876b353c1cb435b940e26821aac05d04bd069e01088e3034e046c15c835519de0b721aac9a1034e050c36e8b4d1345069e4d0802111c60ae45518a0682fb0ae45398ba31362264c5928150809b0ae442a40219342281c01088ff009a02d64d089cf09f1013642189a109f2221c4d088c5009a266c2fd820b17162552026c9a1140e170c01088ff05962d344f4835b19aa32fc04589a504e638441998355016a1fda010c0b7118a05f419a8d41061a2bfc2e18b850f4e193c4c18021172a268c026898f034e272c4038a5e834f1a44443830d055223741678201017e033c5ac8d31114a1b5c28c84f4809b23140be8d4115fe2e143d38021110e044419a864f1306170c18682a9016e25a449b8857134613b434f83b50eaa1d744fc8adb0e0a0bc414982310b1e11942338423084a069c28487c10f861bdc38e80d3009a04f21dac887061a0aa446e82cf040202fc0678b59076a2ce2276c887100a2bbc4aa43b5914a13b427a4021866a193c4c185c30ace0c3431b82a9134202dc49b88570266252c4c78955057e16d41c988051022203c4e48adb13f6284c3c682010412080c1678d2d102a1bc459e87ef0e221dfc6b58375004216141da854b0dba164c4f3c2970c39252e2e1830d0552268405b84290942255402285b50d3e272452988110402284c5ac86dd059e268c05f869108ae2d8468c464f8b86268436e89a30c9e252c44389d50ef2022c4818cf11701252e18682a91556272c40389e68c9f2684154830d0dba268c05b86b10c9e263c4ac88a509fe221c4a58aaa8f4f1e9c565464f8d22193a3d3c4791a822bfc2e1817d066a210c4dc8a531086268436e89a316a61e9c4ea87791702022a529c429158a170c1658453137e1f6c079836d042e2d1c5294b9996be268a5c2c17d066a35045c28afe972b1b744d04b859342281c2e18b5e97072f5c68c4b5f853a2d0c23a86b116bd2bfe462817d1a820cd44d0899b0a3a159436e89a3053a11d457f4b3181ba138c59a488b8aba0dca0bec30d134223140be8b3104021b9c4cf89a10b4e222c28e899b045a170c12b4b31918a02dc154817d05de169c44588dd1396201c5988a5f94be1a7a5c0c62d0c522d7e1f18d1c8a3b17ec28e4b3196622d4e4d089b90d22281a598c47902122e5c4dc8045145a260a445c9a10dce08b44d0899f1116281e36e89a291170aa44d081971152266c2a585fb0416281c3ad89ef147615c20cbc039010e222a0bec17d12320aa4462876313960b341008a0713360b3c0cb899f0b862d1c44380cf064e229227acd1d1a3213d45984b4784ae097c02e897306c232fc15089b0967302dc4aa8b3915cd2d0e2d0829d0da9) (ReplayFast.packedGroup 6 0x25544be486d8dea0fdc1fa8479093e12944b2887f129a0e5c340898f12da04dc26287d1900a2b6c23383e5022213e64be886d11ed1316340897908be1b7418787d112f904de2dc868107ee0fd41f984c509f21e1440287e3075a117c3cd8136931f1e5446d83f507e6263c2da84c50f0a0eb42e18223166d263e4bc862513071b744be495586ea2552393c1df01f21c9a4b4c6e712e9255622b845301fe03b427784e907321eb415d82d08fa31f4447b409f8a86027c2a049378d22144c3f54929900a0afa262c68907ee0fd426249198a2636f247fc5130da506b62a08549035a078404585bd0c950c162b2830491e71a2c58a401986160062471c2cb1b3523162448aee91530c2c5cf481986162062136c68904d9229601f8ca0910f17cc6e74857878a36c23a3c0b70e8d10063448400857f1a2415f48558b5e289a424c30b1b8d1fde1858d088a8f0c2c6d045258b862e4a253c525094d13ee29284fa8957149425544178a4a105a290c5250a41147e292851e8043151c01045458a8a00822a1c543004115062a080208a93152401041dd83ba00820f0c1e1004107260e48020839b073401041cf839e0082286c50d004113ae275802089d313a4010453b8a7600820efc1df004114d629a8020893f127c01044a389460082299c533004114f629e80208a7314e4010453f8a7e0082208c4110041105620a80208a6f14dc01045318a620082297c52f0041145628a80208a2f145c01045118a220082287c50f0041144e2898020881f103c01044ef89de0082279c4f3004113c6278802083a7074c01041d783ae0082296c52d00411296252802083b3076401047ad8026004400483988f2b18b427b8021019625d42b283e512fa0a744eb8987053a18c468786d88f171e2c1d4477f87f20fd41f9854d0b5e0dec61c44f98a9a16bc13044c595b627ec230865d04c1032e27c84c507ca25f43bf85550cba197c494807710920fdc1fa83f3016e01144a685b504da25943488bf912c22ba42498811101e2b74509878d059e2aac06583ad003a35f2136c26d138a0afa3bfc3e512fa0c44186887f11ee273c4ba86eb0ecf2d7401044c5898a1bd64ba862d8dce25e2262c4c506220c3443f88f7139e0ffa262c0b7098a20144fd82610b6a2532262c4c509f3008427bc6e912f113b61b086470c5226c2262c0b7129a2ba415f896112ca1bd41ffc97d07cb1b744bc435b893a2b9a136c487080109861fa83f90b2507e6423890881d30cec3b540b580ba290a010c9a1140e03a405a8020813326c411f879514e5010e52280428043026401088ff061a07e2074c0210132221c18881f88133268427c835b07fe246401084f71336026410082130436087447187f7016e322c4e5880701d228ec34f8479172e26e44c186911c1a039c022877e81d30ffc48c80990042086c47184f713360984452888707ca255204cc0e9013213dc4cd83ff12320984452802112aa09b444381f907cb02dc54b426d83b60174145825f0c860282074c35b00420264302860d1a3a1ac427b899b07fe246413088a5130e2d0c19685ad11c609b44ea828512aa022c48186290a3203a4152426d804218143068d1d0d62261c5a1854d0b5a19fc2f389a10d4e221c159875b13b2272c4f7881d100e15bc35e8a570d3e0dd4267898308f223cc5948c8913a10266010835b04da261c19688e301321a444c7869311fe0984452836103760f9444388f31bc50f964c3836113aa26c448186290a3e19241e2841684db0d6c04c8691131e1a4c47f85a10cf613dc4cd8a7112aa26e415f8393144e20144ed822d1b4e221a04cc021013207e619688e2813307e4276895509ee266c2b2854d0cfe00841ad8a7107fe246413088a5152e221c4e7877900ba23fc19a8255045a0a642d3828d0ece02643cb89e10c9107e627689550aca19fc27b899b06b60ffc48c8261114a00844c3832d11c62a5c44389d5011618a4316864903f20f9420b41f986b6261c2768565008a255433f84f713360ffc48c8261114a0084146832d03f2238c54b888713aa0d8412a808b00b6053c136890319121fdc338866f1c1a1312276c4f713360d6c1ff891904c2229401085c51846191c326867f0c4213b44c3808b13aa221c4aa845f065a2044471864f94260aca27bc35b07fe008410f860b0b861eb46c88c230c8e337c1ef86211a3a0dac276c099013a0a340fc825886d71ac41b543ff864a0082130c3310041069e3b689f905620bb418b822d04c20a92074c22d144e263a02cc1f90519008601084ed1a82268436e8b1113450086327891909da016405f81a7110e008447183ff1306125c6a089a110aa23fc36e82b11346210c2b280e90b8a179c2ba876309ed215627682429077156466b464f80420c8c47144f7934235042768565034e221c116824311fe1a0c18782ed0dba0cd45cc44ed8042238c1ff89830c9e13b440e87d309ee20ec4aa44f793420ffc4c1802111c60cbc45284e3034e221c24b8059017e193c276881d0f52110c1ba832312321a9c657898f09ee0b6c6a085c31a8616145ac8589004a19b430481031a3a02bc28c8a068c9f0084471805905b6350446289a10bce17ec4cd85c30b02337c33686dd0c8e27d44d18629135915d650289e509eb138c2c544ed93420cbc45284e309d9016601088e31a82)) (q (ReplayFast.packedGroup 6 0x350a3f5c4cf0a8904961a5812505fd17862c08647054217823f1c1d302b51e562878794876b1704111807d117a1f944c68625053a0ed21aac35501151dd62e2829d07c6192c3098415130e11d22e0c98b0eea34fc19685650dba26342d0829d0b8a0f8c30987eb0b820e5c37485128eeb254469f877513021f8c4c58a670946077c1b08969004210544b549698a2625a23f1c88314ce262c3f188fb061e19fc4c2845f100e2994408870b100a27e424e8775130201142a6832d118217ec67186dd0402263419186910a26245415886a709fa106c23b810905e20bbc116833504aa28841b049d1811a1dfa4e2c54307c200823f1c775130234fc4b082b9169a262c374851303c2240c0944775930a16b42a6867f065a2304427848707261dd415c87e5131a1a4c551834d0212302c1168b9d182e1f743f187df14ca1e6c6b784650a02108c21286d70db2262c35986150bf624544fe856f040a32c43b547758eea25864c687e58dba262a3bac8fb0726121c3ba822d0fca0afc4028807118a29944b08882937308341bf85729307044c2324961930a0cb4460898b0bf6338c4b082011b4e25aa3f2c22d11f611744c285ad1a7e0cb4460830f05c6220c4c585fb065e1ba40ef8361130e0d4420a805d158e09546f6820100ea2a4c1f887cf130619223bac9850726121c2d6854d065a23044278855173a0c3c3f287dd11061dd4532898b064617ec374891519c6077c35382b10e3608341b08cc5066a2de42fc4601866a0d7c0ac815b02120b6c30082f4935b05840b1879093430e5c1cd498f8a2611b24c1c615185d25f60ec85130a8925e62b88a930a961e624bac1cf03c2022a4b6c20b11b925ae4c389698dba26324b2c415004125861b0898b0dd2077a4a6c4150a7e290a4a3c1d909d6151248cc60d0c0a1ffa488c48707260afc42a880f045a1e34618825491e718fc4d048db8d22144c36b48bd8c0618243ff43f98ab20fe243fc0f902a9188e04586230c8d21b601c8549010a1f42424c0f9006a056c6a98b20908f2d6469747d189de13a45e947ad82c203040c247998572156433c40858b4602123cac5a115991d5e27784e9174d1ce637b85908a4f02dc15582cf0eaa27e45e68527161a21243ab8337011e1ce23c9c41d08fa10fa03bc077128d17e603b85f8803301dc00c45ff80ee17fa3c8c07713c51dfe03b88f28a9f01dc2a7439580ee0e523b5c07719011cf603b8b26867b01dc19e433980ee0ce239cc0770e791c9e03b8a30877f01dc1df427780ee09da38ec07717791bbe03b86ee8e3301dc39c46ff80ee1e6237dc0770dfd1bd603b871c8ce701dc38c462d80ee1e4a2c8c0770df513e603b8b1a85d701dc17544f781ae2a0c49844cb89261a7a264c40f0a91130e423824315da0e5a1fcc243107d0fd61878b0087e72284555886e85cf197c1738b9c87cb130c4b543b98992132c33c43b795b627e43418497083a044427e84650b220bc20f7c4e313ca15d422185e703dd0ec634f876b102104de1118987069e0d34708825704be092c04d809d05761aec2ae87910b0a24fc1f48451089e112c32a85490cf21b3425b80cb8dd625ba03dc223148d01e60e7808a80ef25341dc807700f60ec41db8079026e25841f2867f09261dfc5ec85b50196236c1fc83f507e618b44ba8d11045a350c2cc804b07ff361c3f143f783be0d821f2c97912d204dc4b083e5092625321f2c3ff07e60f944b6894d0b7204dc4b0837b07ea0ea43c28adb07ee167c27c84f7081e0a7433943f7826e25841fb89650d023702339c5131a9e1fac3d644f98aca25e436e897d053a192a1f2c79511b604dc043855f044624fc2c083e50c5a25f44ba829d0c4a0ed461644c58abe088c1ccc24304ad0b461118d84826f13dc09b426188520b440438b82826f04dc3ca88da826f0e644b681370b72253209bc4c512f204dc2898982826f18b44ba84c50dea0e644b683f707ea25941308479094a11ac43f894d026e1f4409b89790d3e1b7418784f884c325943168975098a1bd44bc839912da25341cb848704c21b744be832d064622f448885fb0d4e1c9c40b86bd099e19cc0d0472787ee0fd456d886d08ce1c9c43f48f783be0552436c48b07ee0fd456d846707ca0424088897d179623da1ccc97912d20e644a646f587720edc1d8807b00f201dc33e8681123225f21ccc4c50dea170c1cc46f588f2127c235898f12c90e663ca88db04460fe41fa83f3133a03fc07c80ed04ae21fc1cc822d03fa08f424e85850cfe16d42cc8375186e0ea2262c6f510da2554262879511b626b43d6842b09d2150c22a814b1a8526b626286f512f219ec4c149a384462d6233dc6030c422d12262c96d098a21b41dc83b7076201ec03c807707ca25f44a68261008a36f42148c3c84c316b42a6867f04c21f8c3cd878d07ee0fd41f9848708ce0eb409b8109009621fc0ef8158898b1bd4436895507720edc1d8807b00f201dc262867b0cfa1a044be8dbd0fd60a746a787ac898b25344b6886d0dea25541dc83b7076201ec03c8077098a36f42cf89a3134b10a460149a38dea21b44aa897909d21eb43f5898292ab103c2778540898b21b437a85b912f2255426286dd10fe25f40ef829d0042268636c899b882a261a4aac4870f2a236c1fb83f507e620144078adb0f1a11841f283a90836) (ReplayFast.packedGroup 6 0x22a07bc45d01320bdc46b83610476264c17d805d1746056407b84a685ef0bdc55d834d0ef103de07b80e70c3f1b943db42f79076095404c82f706c10be64c580f70fd1010e12188d70086017412988370c3d010e17c884b069a010c416c1490c671b8c4ea42f99222076c040867705860b0417c8123105a05441a6803118fa0f3448e42f985820b0c33a891103b6020c02182430ab21c844bc834d05f218cc0a88031079d25e63bc89118ab2187c4c98675105a047c091808b11ce2442169c201017e00c416987cc9223010c1b081df0dd61b944da48d784aa20ee04c80b48fe30c3446b47d5893e10a4348898e839b07740e6808a8f8b10b41b847518a1e150a2c6c5b512b513d611685ab0c2a16342cf84f48e6b168c4b147318952150a1e2c3c5081e15140db85228e1f1b7444746ef83be129407c89c102b61aec705805b0f8918e6212811308c517862b2824104ad155e043858085cb19841728462867b1bbc38741ed841617ec5c541e9848620ea047c2e90526033c4f5875d0e0a0b5c09e8819011e0cf20cec6dd16ca18e42f086e90bbe03342af804306c20674320833312e6105402e80a10c9a0fc403a41c5881e0e2a0cec0cd11da24241548361066a02dc2af856702f20c9c19889231722233c35381c504ae080410b82cd0fe225ac3aa89f90eda169c4008317021206741328baf03da09ac0aa874b0ea2155c252873509fa36244c641c58d4e033447682a9016e2524435822d047a09042d387b701161d8c05181c513961dbc25284a319160c5c4c68999041207a4135841d0dfa155c3a14639819a23b4188830d1122010c48445e18dba0334476855f0bc2287c53645e18dba021c2af8ac3131a1ba45b285df019a23b464f8a1f06c208b41218891066a315c48445df8abe07840e7808b0b7a09041e98869072d17762868bd28a9f0af469444f5810e0f22262c0b7165505de06780b709c605da25bc0cd11d90e961c98d2d01c1055e00280ed1995033619789b7064622bc49186e90d4e033415c86e7136a0cb4467863912be0e944cc869902ae04a40f089f7082a0d844d5864d0c9216e42b2838515ee17742ef8c1b131904a634c899316e604a20abc0cd0572055c25b84150c86335409444b78c7203340ab84b70b86268c2628cd50092192a25bc0cd0d32257c46782b9135616e457b898d0852127c7058419191a03fc3db86f904760d7c2a484ef1c0a184a1d2c9230dce26d437488cf074a1a9c31c895f019a055c448845d0d0232bc4c684b70402088c1108c8d05b626ac2168ca30b72253427a8df510262f4c1c685d908b21f544bc44f58c9a19242b28615072630ac67144b7819a0ae40ab8bef01fe03b43db8a2f0476199c12a81ff00be020c20a82750bb62cca066c9b7065a233c5b280cd074b179c2fd89ab044634442e185e0819b055c27a898d074a2d9443d86bb121222441878af50dd2033434f85ab096e13bc2748bd313462c2c4d544b79382055c448845912be117c4d582230712321c16e40cd95ea24240ab8891061e13d44c6832312460e945b2887b0dd2270435382b1065e22bc43588051022201c4fc870b14ca281435e84cf09b2139422c845506ea127c4cc895f0222244c1788335045a0d8468881bb135604ec2dc80cd0182153c2b743a596ca13d44c68af51212055c448863901da03fc3db82db017e0cb44678843096e113c1d289ab0b8628d21d2c30f0bf616b42a686e90d3e127c408880712be26643858a65122204441d2813c896f13d44c680ed01fe1edc4218af51212055c448830f0c720b6c05f832312461a9c158832d119e12dc4d585ad0e621a7c4cc8805102204444fc870b1c420bba25bc8431a22170c6a1823916b2017c02484b68e6317ec2d6854d0d3e201c5328a050ade1af41ba8c348c73055c43d44f582ae224424b89090c72055c44889ab065e22bc06882230e62279450289d50b8634444db85e10bce13d2398c9d50e5e1d8c111815711220c8c49182b1065e22bc06885c31a2226dc11685e11a86138c35385e700962c3c329830f0282319417646398e6218e44038157112224241878af508be257a4ebc6a50d7918e64f28157112227cc06889d68b930e4c2a6837b100a201c4078adb13f629943c68d9716a22a242c98a0f156e0ea40d282950b9218e464c415782ae257a3f1c0f10fc527ce19788ae93af110c27189b68dff17f42f789f28aa3124c2dc837b0ade31cc2bb8be10cba154400e80c9087a1bf426b84e10dfd055e0ab898d0926275c4d585b9136e0c8c1968923065e233c3538af7115d27fe2b282430c55061e13f8205135a061a4fec9e514ca10f4221841f0842036c3b289f3840a1e424f4c9e514ca2fda4f1c56f01b603242a749e185760b720abc15701f227044eb89b713b700d437484a482af03e46c282dd05761edc02d825f136e055c2b28b6482af275c07c82dd1382361415d87b700b62fbc02286e9094a11540ab815b0a62334a4ebc22313ae263407c899d1a5612924ebc9d7086e0b441118a1f0f6e157449f49d78b8627564da86e7136d05f6072811b02f925ae07780e30f6d25a62da82bf072630a204dc98b0136346a2e0c6e313110ed62af8a1e813717041da87e5131a026c45ec5c3026e0d8204dc5c113161f944c6809b0b861ba40e7808b120614dc558409b8136))))) (q (q (q (ReplayFast.packedGroup 6 0x17b446385e91196179c29088b3143a29fa1edc4df07b5170637388ca8a4314842e0861f119a196e37481f48c3f233436e86e70dd2233c46586931a0201e22e0c5c11199178e15c86e90b2d170615c86dd0dd2233c2cbc35900f114861a6851f867a233a281c5650c9512ce11f807886a71a4c1a6835300f112c646584a78dce23321e2c4ef081e11ec33786b307ca22d430483e9078a231a23dc90312ea15121f2c6c70c910f1605b845908a602fc2528a0910e22a5445d43b9893e30ca19fc593067e165a1c2c6f10b26165c3a5833f852a08d219ec6dd119909263378429085a19a415c89af05ba03e45178248863708645f843158dd2233217fc2b111690bee0ec84f1186626941ef854885ef129447b417f8d4e15c43e787d90fa61db43a9881d063a0a0c0bf86bc85a70b4c18c84b30972303a169c7710eda1d1440b84b10d79093624f8a2c80f3093403c8360849b07841b0421d8a760d820fbc5c3082a192c32685d5070907d61b081d9066507762b185e30cf1055e4098156831f0ee4266417d8ac21f1c6b44147853a1c82029c05309ae0cf2091c1dd00ba02840ad8713031e152208fc6dd11d5046e38c8c6281ef058c0af8726816b0c5432d831a813301740ee815880b3039c5204047878e0fa4036805880872e7454485550dd900b602d8c9a8007000c07b81470169000e04c8043043a170400181230d322b8c5768045106e20ec17f8a850cee11dc01884a3069a0f342904003843a170404c80031076046c0168047023e00c428f411f808e00b4001883b023608742e08099023e089428f411f8006056c0e88047023e00b441d811b0212010c04c820105ee273c30f822102f9011e04c8043023e00b4001804682fb05f4372899882fb05f43728d7282fb23644af889d0a06309c23d4047842e080437489a912ba330c4cb402d800608742e0825d0132010c0ef802d042e011c4e7877307ee148c25e8993082a1522016c0990006077c0ad80311076046c021811f04021f2c01687bb19861e72016c11f08fe0264018811b021210dc021867f04461f345b4879d064e0e4c51f8b5105561ee450982d28007087412e80430132000c016817d023620dc17f80e3068207d4023821f066507d6001802d0586046c551821d05fe047c21b84a70499000e001821d0b82047c21b8099000e07d410981f705f6273c25383f7129a09344c982fd0f620f1403a81930a8a0f9429142fb8132085c17bc21d04ba011c021402d8006087412e811f086e010c04c82f71486089401684a7082a011a17bc7e90dba1b9c3db89cf0029087611f89b105ee0872016c02d1015087641b821d06820d344c9823f1362056411d82fb067e25ac36e87e0867f026416d833285f708fc4d88099050e1ec417d86e9129a2d9217dc9b70dca1b8c4a689b2843b08fc55e411f843a29a44d881f305f6047c3fd82c3023605645518361131a1b8c4c486e50946093208fc21d14d2047c04c42fb83e629a404c833f023f00c441b811f05f517061a58a38867f0cfc2528a69136229e448880431542147e1e686e50a3e1eda19fca69136220ec63382fb8116097417d8778843b02641278043043a0cfc2e08225006200b402389cf131a1b940ef83f702b6264c4a687b08b83026402187fb042e011c4e78960867f0b0c08d8aed14e60bfc55189b1131a0564372824d0b81087646b8043008a02641278c6f122208743ac833f079a1edc1a682ff023e147e349834d139e2a2c1b0851f03bd0cfe021804518de24443f685ab0cfe026416f81e50426085c10a80470c6e273c46789ab11da1ddc491833f0f9e37644db47778132085c127834119ae29bc1b086690006050c651433f855615341c9876d13f62a242c98295046a1d343bb87ef0c3a1aac135831710be067c19f47ed8132010c3e58999042e273c0234759843a1afc4888043008a31bc37281df094a25e463380f30eb20f3429187730dc600523b9c1df07ee25944c9475983be02640218213042e011c1fb8993082a1c4e3ac8548843b010c46b8099044208940188047106e273c4bc821d0dca23b210ec043008a12640848099044a011c4e7803118de1b944cc821d12fe000c01a421d8086273c04c8225135615341c9821d119e252431b802d002e16ac33f813306c20cd44c98341011a202c49184030556263c4ea87130d5609ac2f783171bae27bc3b94713872618b438c87130fda014c1d68785140230bc14a861c93ab0de42fe8bb0931f1ab42118cb692f3077c252815a91af02644a8891112f21e7411288d692f3026410b88d69223046c073883691af010c02389cf1346257a41dca73155120de53989b102a10bde17d8360849b264c04c8a73136203dc0a88031129a1ec4143818d122103de04c824d00ba264c17f409981ee026441b883b02b20bdc46b89991a56128a46bc6e5013220dc41d815901ee128c319c6dd132d03de04c88371076054405f88d7045a0bdc021825f0c6603dc4bc895f136a110459149798c6625e44c7895a92f303dc41d80990086235c41b8151017e08b44bc844113471b744ae498f8086235c1168837013220ec0a880f7017e110431989790dba26ca4bcc83b04be170c48ec6dd1351244603a83c587de0f1207bc83b01320bdc41b815901ee12944b0463385ee18dc319483791ae08fc08f82fb0ef2) (q (ReplayFast.packedGroup 6 0x146c0958c7f11860444466881903761ba43a840af8856148445981a110e20c3c0a18683010e157402287a3188202bc461850102220e4c5e3835a83371484459830f0d0622dc41885a10d2216d446181110726301c1188233054e2014408880f03362b6c385878d08ca04f455b8425009e1ce20cbc389034221c4530819704c2168415383bf10090a9e29088b3061e1a0c1ad42618a4222cc0d0887114c2127c46186b10856143c2668397061e1a0c15387a302e202ec45a8b550562098404389f9100a0d6a153c52111660684438830f0d0615745aa82a703f609844fc880506b61a52130c5211166244c19a86d6832f1ac4215838906ea148445981a110e20c3c0a186830956146434884cd153a0e44022826101761e8c0fd8197119616ec204878b1bf1068625888cd0dd220c429088b30d0615e446188cd0636231c2c582a9028616e4186869f1022284c16686dd119e081c4f5801d017e203c3c68397026622dc2528a9b08b60dd406181a111260e4c0638d0b1ad5162e45888cd0dd203e42e0431b919a162c45880f90dd212943ed831b133917062528c5c8b1723342bc88c3072e162c2e08625060d170629088b3061a15e446182bf100a2b6c2bc88c302861ba425281df08aa150c20d85010801162e29088b3061a02fc4f589cb0dba201c46782bf0c4915e621484a10af22b144df8c330fb602fc07c83870f4622c42e088cb119a1b742c58655119d170629088b3061a050c34185bb0aa9162e37486dd06d6233c20a898711b515e60a188c70b7215e21b5c6e90dba0dac2a045798a4222cc34189bf017e03e4458830d0aab29ec34f4143919a0c1c03d88c1090e230c24e8871093211e4289869113be011428981430b5216940e68543078b13bc149c4e9117d050e21486910a2611c46a786d30d5e22fc27788030286150a03dc49300f5093614e85650db218c4289839683d7080429088b3061a1a0c10381e703d6231c2d385950b860cd430a8b591a621b5207dc01d13f205e429088b3061a01ec46088b7106213c407d88bb008a0a4c19a85a71002079c08480a5049a03841d2c8c511850a4e00e89fb017e23041df83a5126a079c0f588db05250e9656d80bf118214844598683116e20c41df893511b6230c46283a4877f1484459849f094a230c462887081f702fc460829d01f60cd45a186d90cda24d423581a081f7080429088b3061a169c116870881871484459830d00f6230434186e91176030c402869f0b7216d4463823713361a5a061c07b11821ba445d80bf0a4222cc18689f913f603ec06182370462155402284c502120934149cb9d11850936348824c846f1ba429088b3061a2d0c23a86b1078a22fa07dc4f10a4222cc1868335130e200420a810912fa0bdc461811110e1030e4fc807b11821ba445d80bf0a4222cc45b88310af221c406980c30de21d2c07d88c308521a44289849f0cc903ee4fc830d0552044458688c5098a0a4c11b407b80f603ec45880dd1126035c43880bf0dba233c1df880513f215e629088b3061a13fc2b4c33513ba261a1dfc521116603ec458830d0dba233c03d80dd1126035c43886830dd21a7c37385ab119613fc4c38579082a1a5c3ba436b8a26233a07dc36b118e0b2c03d852111661ba436e86e711960c8c45a82b10d4e03ec0688871077e233c463807b017e1484459868310620fdc50d8987117635d42718415129632a425185e71186193420e8565198a172415f436b859601ec05f822305ba1aec50d82bd0f460344438805b0dce350c465407b8dd21704183852111661a0c2b488c3083a01ec0dd897503be240c4388501061e307203dc5691186107403d852111660dac1868361068e286c62788b486d715a429088b30d0622ec1cb836b0d3e2ba42d586250ee915a649b85130a4222cc48189750ad20c3c1b08871130e128c20a81228ad322ec29088b30d060dac34f8ae90b560a746a783e3117d0dae03d8521116620444038a1313ca28144f5858b1162138c07d407b8dce01ec2f688c711960dac43885e70b8615a418384ed8af213b22b4c8cb00f617b446385c306d621c42f385c5033901ee36e807a877f16e445d407b8dd222dc467856900f620241ed862d077e159c2b488b7106222ec6ba85cb19b216e438088b108422a3a2e5c5671aea110c271832f112515a6465836b10e2179c29088b3061a22c419181df06c222d44c382b10d4e10544fb864d0246231c6ba856509461fe4461407b93ca201c3d78a130f4a232c1b588710a4222cc341869f0d7227ac0ef88b1064622d4158807b09fa106c20e88c309461a4428980211336199203dc5ab0bce152c2b488c700f616021b5c5e70a4222cc341830f06d617d440489e5100e24c436e86e70d8d0dae2f385c70bd2172c1ba86dd119e1ba4465852111660c3c341836b13ca201c30f893086d7296c22188c3099e0daa2fac6dd119e17042fa88b70bce18dc1df852111661a0c1878a710d3e201c4f28567117635d455a844309c6286a2fac52111660c3c2f386830bea0f6c4f2880712621b74363c8cf0c3f22ec2d588cb0a4222cc187868306b617122e5c5ed118e17a446585e70b9622c403d87bc8b9717a446585cb0d46171c29088b30d060aa4034861f0eaa13f420e86dd0dd2230c467836b8d22144c23d8903082a103c1b588be8c3f) (ReplayFast.packedGroup 6 0x135605b84d48a43269c001888d057223a41888ab512b5096e4c489050006223448f815d1156148415c893904b623a42c684d48a4326cc48286e90a3f052426fc34d0b2d135618882b3139a24c21cfc67510b1066e24f8a5882bb26cc5b2819b111a05e4431815d1312125c19788e9016e0c4406b83271446247c13c82ab178a26cc3aa89cb0dd201a44fc880709aa1a7c48285ab0a4e26544be81f5066a261c176822d18e105760ae8327123d05764d9839f0336223418986a7144609e419788e9016e0c4415586e909e20d644ca848b09aa241408884df066a261c3fb87f10ec627e405f89cb0ede201464583190d3e08040ae85ab162d137e18989b3144609e4197865a89ab0d340fa439f93661ba40ec4359893e0cc62898542833725bc1fb819b01e223a4001890505520c3405f82cf13661d544fc8a4f16c5066e4d9826f0dd20cbc4748279000624141988479094626544ad839716ca0c9c1ac839f0336269a1cfc95b00062414154830d07ee261c02e8ba304aa097c084822d0b562f7c2af435985520c343418201059a2b743aa85ab1a6a16d44fc80870b420e7c11682ed066a07d2198c359134e0cc447482d104460b7415d89b3002a1ba402d87e2866307440aa8003120a0aa41868109026605e44a0886306620c9c4d9801d123e14843b189cb0ede281428f80a7859a080c10482cf0d4e0c5c18c826b04fa029c35e80e1102a135426f862c8a43000c482830d1002147e19a86e907ed0d664b78359000624140cdc95b0ace34d4198801d16d6124c2438989033626521acc32f11d109be198801c82c30ae41ac40ab856e0584060842501561ee423242398ac608e413781fe839702240e5812088af0db422b42f785ee21ca238c429093e1a4428984708a3721bc08888a282b30564056815a89970cb400e44c38136237a25ac4ef1a490f964ba8c89120614dc1f244b3880a2752230ccb508c112c615884fc894f14342a1444f8b76132a211ccd30251104e249875f15d110261a6840909662cba204c62900f11006209801c878b182c00e43bf918a24a21dec4e9160d0eb633f8b0884cf186413385d28757170c6bf43a58946077c2148848872313ac18343898ede209c362436b8c56168c2cf839707a50cf6009800900220dba192c5a1053a0e7c04389a6863715841b9421f843e007218ac64b07c6105c6388083013a0c260f9824a860f2ed44b142ff8aa617aa17dc2b106762aca17bc49d11b10b9626182430d350a5e192801c85270c44186886f0006225a11bc2b318bd08460678c20812b203c3c688110e1601441d68095027d07ae56d842309fa12d420041b5893e277a0d0c5ef0bfa1c620cfc5b91371065e14b8d8a82a717f42f789e50b720dec5ed89fc828f107c26b843c82870dec24984430f5e1eac39d89ef16de283c10682050bfa09fc4d6818881d31aa407440fb800623d2061cb8919a221ca057c2ab077a09ac355885f062e067c184407b88b2116c21484aa803b007446088cd00f622ea00ec315096222ec29088b3119a0074207841501860f1445f81a110e21b7405788cf100a261c35882fa8187007420a88bb119a030c0d08871060e22ec29088b3126e1abc4c388c3072e2d0c0cb81468187007420a88cd0a5e1b74467898719f10076466814301860074010897512060c1a061c8cd078a11ec183401d9176007445880fb10e2127c1cb88c3119a051c40289f90dba233c35783bf0185050e29088b3003a22c407d8871061e22ec0a9849f08d6230c0888143100a23340a3c52111660c3c34186dd057e117c4678625118d02be29088b3061e1a0c057845f118d050e461850102861484459868313f22b6c4de8467066a0b941c982f1045a233436e88cf0b422d0c336814682a71484459801d116203ec438830f11761a0c0a988c708be20144fc81b50a9213bc27488cd117e1b7446782930d5e230c46280c381862d0a0dac521116603ec438830f0d06231c45d845f100a078429888cd0dba0dac46788c3130e231412641539176054c2a480af12ea180c5f24153919a13bc27486dd117e33ec46740fb9176148407c81a1094a077c17b84ef09d2008445f81b501f6115c424899d0c0615ec32640fb885a10a409840c38a4222cc1878335068e0bfc586401d867a233c00e84a711960a7446686e9046e261c20a8502803b2334373852111660c3434188bb028616d434f8811142627ac466833d119e232c00e81a10186344c438401d867a233c465852111660aa418688bb028616d456e86830d3e204450989eb003a02fc407878d100a2b6c4668315077e03ec27784e9112622fc06780c70b8e24dc31088711186077c1c981530d5e0dd462881ea82a70ea41d58403009600846f3815283d71484459868302860c342da869f100e299440289fb13f222dc41881eb0da62cf4280874904da084432e85f88527144c49b89550526150217dc8db074a2d0a153c429093e1152130c5cf0b99037e5a586f101be364c53f41af8b5a310c53e419b893e0bea057c51f015e148445981a110e20c3c34188cd0dd21b9c1dc88cb11860e5c312835b032f23144024101810e16142c380390c2102be0578d18816310ac24f850d105e06bc44d40af8a3e10ac1c483750a4222cc0d0887102861ac40cb80bf089e066c057867901621e8c15d88b10202))) (q (q (ReplayFast.packedGroup 6 0x17c54341718b86148c68c85450c06105431140b18ab202c42a0851f1356257c18880b70b86191c2b6864d13961054403897306b6021c2df862f0b462b0c13986b51a3205c416283208163147c4d588510266182430187d117a61564058857b868215e62e18cd500f102c60998909016222a44cc456d90a20c4405b89eb05aa2424100856d0e0a203c1ad81e88adb05040258cf68ab3033c29245418a3e26ac4af831104de22bc067854114120a5c4914541862202dc4e5880706b60cb228fc95f10a20c4405b856708be204450985410a3e09bc457451f819e147a2a0c1ed136d149619388ae8a4315644ff451f93560c4411b8c21052d137e1548733177d135606b84e308861bcc2a344b58df617fa1facad10b090ed606b830b0a4d0c260b5819484bb0c2412e438f88a200cc1c743ab8d060c3c6d9427987d20fb4229401d87560072016c02d003907d613c81f4824709e4091410184f20402023c04700390ec648c801c86d309e46fa43679b2200721acc60700390cce292801c8663183c00e432d8c820072194c7810039089e113801c84e709e4139432586520072178c635003901d613c807485cb09e4308428b85160072142c28500390b6613c861280e709e4039407184f201c213ac27904e90a36146801c80db01b400e422b84f208aa144c27906650a1e302801c84b7183400e421b85120072109c213003905f6143801c82bb086c00e407f8d2223fa00ac9b3002a1b744da8347104a005403f8311064623a203fc9b3002a1ba45b286dd0d660c8c1a388db11d226541a9848b02ba22ac06780150626218c48289eb11c60444047875513f2131200ac96f002a24144ad807f0a3d05262ac82e480ff000c446807f123e057445586710cee0ae449c88e906220acc4e5880708be0d6c3be89a6822b0d3403c4015923e0454474807f13660cb400e82f1134e005407c888d061e1b744da82db05b2343407680ff0bee1a9c341895b04b6117c4038a050d7a133c1ac8995072e0efc18d823d0b42239c0be4015822a23a403f89b3065a007417885f7134e1a0c4e0801505ba08044ad8d3513b62234187845f100e29945088ae4802b01fc08a88e90d760af400a8325111a0c3c33889b3065a007417885f7134e247c35382b10d06256c0a4845f100a201c4fc8a050d7a133c1538995118a244c347833500f10c9602d897885e30454474807f1366088c17886bb027a0b74252849f0cea0af4446895b132a00541878ac30abe0efc5b142f1822a23a4111891f00fe26cc35386831a1a03e416c855d111a256c187849d04b60d8419a83b10b5616d411e825684b725d40a58a8083372704424413d8446267208ac07f022a02fc0ae88ab019e22340ef84a512960d844c38148822b247c1588115111a052418682cf0eaa27e452783f6822b247c158830d02ba22ac167875d0e0a1d544fc868300fe218c5e68115136a096c0cd899512260444454833505e204f40df8325066e1bea192c22d132a272c403869f136a1d5456d8783064a140423383a30b1e0d9a192c5ab0db2256c1cb85b50b720c920cdc4290a26066c08487f110320cd40dd88db096a0d6208ac91f05620c340ae88ab059e1d544fc868305be01fc354833b07fa28644718109132a045412dc49d12b50456214849f059e272c403875510461a7c69a84f50d8a1404417407f9366096c08a88e9061a247c0ae88ab056226244ac86e900d226540a4851300fe22340ef82f58946150a03fc11511d2262448f825b05620c340ae88ab01ba0b3c4ec881d0d4e138c35e85e70eba282c03f849709aa110c2d583750ada18bc4d3411580fe262448f815d11560454446849701a20bd4111807d0abe021c2c285e706ea26cc35384e317ce1af217ac25b022a223418789890d06269c4ad815d1156034424b845f06f6201c4f2844309c626ca08ac07f123e26cc35389b313120cb400e81150446157c04383b5127d04564ad849302ba22ac4d38d3515ed01fe0a4891f04b60ac416f898902ba22ac03f867112de26cc353811511d20af415d8d8f002a0bd446d89950166148217ac987069e07be1258a9e822b057408a88aa826f0a8c241407f92de01fa08ac30d1aee272c4038ae912b501fe2c6807e81670c3c60f83b70f4901fe4d9891f04b60ac44c4815d115601fc47484d5061a01a44ac888d132a077c251833080ff26240ae88ab1366138c48f86a704b60ac4196801d00fe02cc08a89950a4203441fa41159312057445584e3123e096c34188db07ee01e41b08d25111a0a3c0dd83d5092e03441878931100a204440389f90e161cec4f28575179a062c25d85f100c21c72059c32d003a26240ae88ab130e04544ca86910a26256c2498af7134e088c16e8a9f04aa017408180ad0166220208ac15d1156138c341841d022a269c506854d181d045611182dd04aa02fc02e8b01061e223203fc32d003a26240ae88ab09c6247c35386bf04b60ac434182df1282218c1168369134e088c16e80bf12b6124c03f8335130e0d3c09b808d049609445b881ef0ec61f7417a8601094626546ca8393173a04543d285990aa61db46ed8c9880ff137c4ca807f0a430fdc44644df8a261b64150807886d3138c2a685fb0d7a205c40e89fb09fa1ea43e9855115260814106836884b72624482825b0a4205244d986e909bd) (ReplayFast.packedGroup 6 0x248c04282890f6e1454353821306ba0c642f0816302be02a42a681170e8e1cac213419989e202120bbc909000600be448802f105905c640382be82d7123c06e84d0822b0764042cabf115a021436e88ae812f15941f14085953204543c7880513f2025c4508409112e1a0c0428335068e0d3c4c3889912ea0ac4177810902d611c428d416b894a3562042c409112e1a0c08a878f100a2b6c1fb886f010a140428988a30a36122c2338af10499021604288a7022a1e3c40289fb012e228436c8615053a0eb40b58af1114502160b888ad0dce22ac36e88af0dd2045404b88a10b862e6c04284ed113a10540b5886f130e228c2bc83bf112d05c60b888ad0dce22ac36e88af0dd2025c4508609113e13a428788f308f505c645686e711561b7433d88ae82c30aec674411595320a4c44a809711422b0445786ef10de0c3c44b8161022905ae02287d4815b02b42324135895e09dc1eb8d36812f22b43738097115615944568ac1115e0a741f1864b026a261c374841482cf03d46b04135968611d4358889e815b069408d4097915a1b7445688af0dd2025c50d88ad0dce22ac04b8895026a21bc0b5878f100a059c44b832311321a9c15883b7015a228c4538691126e22f41af817082cf025c44a8167115905c61b0807907ca240c304850f113d05ae04b8895115a0c3c44b8167869a178a09ac8ad0dce22ac04b88950646077c44c87670d4e225c15881350d3a22f445383f7130e1054091889d0946228c09cc41d198904d604b8895064622643b38897056222b435381df0f1e02b445e88a6815b201c5028a65100a19fc2d6854d0bf615bc27e84390d79025e456809711321ba436e88af068e0fdc21b82930f1e204450983f306a6137a04bc2930f1e2044509880513f222b421b82ab14120fcc37480bf03be1b744578b4d112e15a41fb408580721712017cd2b136e0334476802f13560c4405b813312be21ec0f6845f04de0a5c40888af0c9e248a017c133005e24242bc899303ee0522017c30f0d0604cc017898d10f6257c0fc8097129221ac06685c311da0c8405688af04de02141ad85b5100a20444e489f915b6284c3858201041227ac1578b5b102a02fc09c813517a61f041538801095a26640cc83930a12119a042c9b7019a23b4017898d015a22bc13785c315b20c3c16f81f9012e06ec4a4886b0266059c0468083010210542a48545010a127c235852313320c9c09784c70222248c13a816b0f6e085c11e870d0cd61a520b5c6a70552028c0758a410cd61a5411684c50ec6272c3b789eb01a6205439f833917c6070a0b3c5c315b20c8402f807102ee1edc3e2804101d605ac24f8459032a059c0b84177842e08f412c416b81d60c22056c0cd11da170c190830f0d060b7c099802f131a21ec4af81f9012e06ec4358179019e27ac3aa875d139627e4382880706b6021c1968ac300ea02b43018bd302ee05ac2be83b91332044447184c5011e0c4c1444177861e04cc017898d10f607e404b81bb082a1524050849f00962cec4cc416b80be09641168241047a13142d3808b0f6e042419a85111bfd02b62e1808715860cb419080cd0b7e191c32687b70f8a168c2de84150022022c0b6851111360a22017c9b7012e25244358497005e06f40df80d109c6257c06688ed06220bcc0bb8d7b0e5e16ac2da830512120aa42a384d516621d743ad89d906ea0df41bb86590cba107c505881d06661af42f385f10b121e4438e820104c608bc38f402f92be04cc06688ed016e0c4406b80ad1396201c1ad802e815b27ac50489090af6248a017c4370072021c0178321168100be01c8437010e089c45780cd11da035c18881f9012e06ec43581330c12180c5e9802f04020b543aa89f9042e08943db843302d600cc20a863f00e20fe40ca8909064e02b449185271332167c0dc8272806715242a2850d095100be304860317a600e421b8087044e07e404b81bb026624fc0808033005e06542638169128e1cc420a859f04e702c404541f9896e0c4405b89b7026601a44c684f10fa2257c43d860303f2272c403869f06b616ac55741f9915e033c18882d504022d6a04bc4b71a56025c4c6831103f226ac55a895e83f3025c4c680d703f2248c4af856d12be07e44918097131a035c4288311016e1d744e587051416201c56f869f074e110c4db84e30a4907e61888851012e263406b8bc50eba1c1409d8109016e272c403869f14161d544fc82ab165a170c190895f15d20e9c2ef81f915d6110c4db859f0836133c27188af016206e40458415010a17742a241b98b3e170c19085150a8a11dc139822d0b3a090c32389090c06169c5e9833502d206e2139c0870b8621a431f8b40816316f4120883e812f214418880b712be147c4d585410162248c15585c30642025c167875d13961c14403813b06b604242ef81f9093e10a42cf886d105e105428a850d01162f4c120862a83f326641cb88a903f1025e4af85c306420c4405b8133017e033c45784f103b22b64153899904e6065403880830102105404b85450c9a192c2808c5918f2180c22c80490afa1df412c8909045a0444262876913f21c143cd8805027e119c1d1869e8643103c5ab42738b862b64139816902ce1edc2ae8217108d09ce27882a70b862b640ec8de908b205c4263816b128e1edc20a82170116)) (q (ReplayFast.packedGroup 6 0xd7c20a802b04ea011422484bd0a5a148c34c82c1024e10c4239444980060494211835f13261054010834100560bf41f6804505822fcc25484e9033211340088bef032a0a1a160c2c104761122015c80b03260a2c0158bef0329112636e87e885832a7c12b85c30dba223c3f48311058223ac2658e0505b1108e464821d06c201e40f081cf0a6208fc5358255008a017c00284230259049609282fd869a0d8410dc0790a6214942b4412584360fb409282d90292170c2d3810c824b000c1f683d10e1e0c440928b87065e047a092c0030c061c3c18885d70baa17641e886dd11d60c8c15c824905b62b5433c81250a72382a092c199089204940ba8035017a0bf410e4449849e192a1b7c4f109da32aa123c4d1005d015e0ef834d13260d2c20a8021097a148c4a1881f03222e1c22484a503be0d344c9834b0682105402b81750042148c68b8afd15c6206c022824706dd16a604387988b4f264c1a484150092192a2d2c4d1069a15da2d0c2d90995167636e888f120e24844cb80d104e630946ca45998dba258a2cbc6dd120d164627f866d09e213b42c6c33d073505b647a88d111f6240424a8874823300440b681188ac3158436d44dd8bfa137403283790e49162e2b2864c8afb10a424f83f9105d15ee2718c7488ab1294054819908a915e6054819908b513ee2448b3a86ab18542b441c98402095c1208354826f00bc09b8576813f150c04f81c90115075e0eb84eb0a890a26143864882f305e427d419582f20a22081c1790205041e0bc810680eb05e403a407382f201ca037c17900dd05d60bc817482e705e40b94085832a02120e4c1c90109075e0eb808489e713cc04244eb89d602120e3c1c70109064e0c9808481df03bc04240fd81fa02120c6c18d010906460c8808483ab075404241d183a20212193c32701090cbe197808481c7038c04240eb81d60212078c0f1010901ae035808482d305a4042435d8d7e0d72006c6bf0019012635f80488a471afc291402f8da600ba2bbc6d7005d15b636a802e8ad31b6401745178a2e00ba2acc5a5005d0d5e1ab802e86a30d44017434f869e00ba28cc519005d154e2d4802e868f0d1c017434d869a00ba2a0c6cf005d149e365802e8a4b18a4017451f8c4200ba14ec29d005d146e366802e8a271b44017450f8d9200ba27fc5a1005d13c6358802e89db1abc01744d58d2200ba268c693005d0eee359802e872b19741ca40af877602ba169c6a505a505fe2fd817e81d31a1c07441eb8d1207aa263c2df11c512ee2498dd08757122c1d541b98d1206e2086c0030af102ae08680aa893b1a244b44481893a2e2a00cc481003112de0018dec83f707ec65644b583f6372a20cc9c108310c2e1858db68873136c21c43b98d560ee2133c55304cd12be2e18a1e86b719fc1ad42f381ba0bca216c42d1c1512561888ab4891f1a3431c40d5892a035223dc00319a900761e2801c88eb03fc6df429185222eba03fc49d00fd11c6334852f0a663012235c13117fe2dea0c5c50f005d036606c80c70f2106160c2818b00c626b221cc0d10382062a01fc3c710ad00f601e803f098a20e2219c299051902460488cc686570cac04244278212323a204c0b70d4e0aac5dc43f98a2600ba1f9c67116390ade2c887270dee09ac15b8bb687cb10ac25284e908a90f5e1bd847d0ff10efe2de829f07a50ee62f78740876f264c20a864c874f0ff445c8d768733339c4d9439181f212944ce41c3838602121a9c515011501fe4d1802f093a126c23c83530a26139c3ea804500fe0e4427484ef19b50e4604f8543130e25d42d486d880ff1abc2d2807e86a704cc42643098dce23aa17ac50d05e90a4e4f588fa84ef034406788de84eb15941cc427386763752138c91b132228cc480426f84d61daa0c0c41d06f6124c2bb87d90fae1d4c5058a5d1b3210f406d80c903020a0c134c26904d61e42131c5650c8906a60d48c09054e04ba0a9c49313ca29940a9425990c224b42cf8396849b083437f422f839a128c0904227942e08da0fcc0dd061a27ac4e68ae883ef09c434f41ed8eda0bea0ecc0d1097503de18b831904ca03da0e9c5ad0cfe31520e1c1790721009e33a802716e906f605b8bc283730e4c500419d8f2211dc1188b7e82ef1a9c3b8881d062e0c6435e826502c6057c25a415382a615420acc795005d03ce0e98084819b01740ac8cea815303cc0424041810a1f1402040a784de0212017c02f136e2d9469581df019a23b44db8d2b026605dc18682a9129221ac4af80a908f21294251898d13322564042832709fe248c19a826f022e26ac0ce8ae9100a2044403876d1426281405341178b722daa054cd2b02ee0334476830d06c20cd405489ab0b86045c3aa89f91002169c084822d0132055412b8973043e085c4b58288822f03344768177061a0aa416f82cd13d6080405f825702aa252c14f81b312e60d72054c361066a257c06688ed136e05dc18682a905be02dc4a4886b015225b416689eb04de0a5c100820f040e02fc042892302aa35dc06386a7021206cc37e880106ba1d8c4fc85e10ede20142a682bf06321d0c0b184268153257c2dc8335019a23b44db8d2b026605dc18682a905be02dc3aa89cb13f21db440388010b4e1a7c084822d0926121c04c897b02aa26344cc8973017e03cc0738429105e) (ReplayFast.packedGroup 6 0x28411a80d908f201fc2438493110626040ef83f9004218fc20a85030ad1036600685e7099e0a5434f8811100e284c5328a0506ca0bf41bd83790986213c18d85710416081c1d884ad097a130427585a511f61af44f586a301b10c6e2f384cf12190bf65028a650bce133c486856e852b194432980b709860dec53a423592ba26a44c585b909260dec4f488070d3e19443298a7483cf1a0420e8a490d3d02b61fc84d5005d0286274800d07da179c26780a1050e0ca4655833d0012004c0088cdb04f60d8c3e585b90d02121c34f8805100e2b6c5328a050d7a1a8432b86590d461a942b780ad053a11ca050c00d07da179c26782d90bb2175405089a912ae11cc022827b13220afc4038a050d7a1964353826d18be14041a3856881430fb416c85d50bb2171c00685e7099e079c11a8473008a19fc648827b052a238419180a1122e086435389d2852b082c381423583320fb416c85c70bb217540f384730d0211741f682d9001a133c648823504320284145c1df043a0d8211ac54d0b8e179c402880715b629945028ae50ade0d9435e820b0cb21a9c3528c5f015a0c8c46c40ad8d02121c1c98379015a09b20f3c00d0bce18dc433894512ba11cc022854d0cfe09ec4cb848710aa0afc1c9849d03a6079c40282950c3a083456d87ef0e9a1bdc11a8425130509ee1fc84d50369094e26784e909d6262c06e841284a3180c1f689630dba15a4298836084730ac41d541038472028626583ed065e02845c3822b0c06040a050c3d106d202840c942398dba003401a82cb0472130c27481990d0a0fb42f38637111e219c4a28399135225744b1832900fe32442a681d308be008c2e38205100a204440383230eda1cec53289210ade1aa41bc89ad04a2165c19d8bce84a308042678bef084602fc19a818904f602d211cc0070472170c1118d43146e049211cc035192210dc0ae80350d0a00342f3869f0dba201c12889a8806b159401a4229911e26a44ae869f01a2201c4f284ba82bb139c249887c806b00d400383ed065e2e1c1e884cb01420b640ae825f020200a40924035800e00d415e80ed0aca106429c864a806b073401a866b10860f3c07f8c60806b07342eb85d90c06001c114856507920e5c24f84290ac20f3c07f8d55006a097a114c1cd0aca219210cc84d0d3d07361f684e9002600240088373000e16642b282c0820713a425280f90012004c008837108ad003e0e68238800f17541f684cb05b20bf400385d507da132c16c825305160c6c275800f020608a402481010052350a003c5d507da132c16c825305160c6c275800f0206001c10c400f801e0c8c1f685d504a60a2c18d84eb097e130404d84cb05b2133c10c8341010e16a45f4859f0b390d0602482fd8542344210cc5d507da132c16c82fd0a4a0a741258d108207040c1e6821913c10c6e5c3832e851717541f684cb05b218f427480090022222c111884684a70fb42ea84cb05b2175431e80a102b909461e0895c847311e42498021097a336a015c0a104ad00361f6802b001a18f42ea82390142095c15085a104be095c0ae803118a61614014893e847300342ea863d0056030c1fb805908920a7202cc2a30092097402e8502801b00ac02c80c307da00341fb8307047213ac36e821c84730d045d3421d868e140c0ca841505162b1a02cc3ed001a028402c84cb05b2064e2e1815d8722287c168888b127d028611182d902b90166006805900560fb4050853d0c96170c2d040a186c2132c16c85c304463444092829f000e092a018c4e90eae0c3c606400d80b200ac1f683d10bb20a1c2eb80310326030c1978075170e08e429d8539043a127c22684450c961aec1e782bd05ba19e4129800d0142140a11cc02b0326030c01885db0bae0a1c1f68199085a01d41e782bb042a04940ff82390c86094403c8975014200840db808a83270fb41e88603050e0c6c321822b0325096607c89c1006a311a115c1df065e08ac2528b86832700ac1f683f703be09642528b8703261ec4224850386a20d3c045425983be008409181b704b10c6e0158603050e0f441f683f703be192c20a853912e608ac0ca819102aa06cc12cc08b08920d3a115c32f170e066e07c819a82b735c45c380f0806301642ec83d100560fb40ad8531022a077c5c380c301fe088416e866b006200ba0adc00700560d840ad824b0456016c002825503662c7a115c0070056092c0618221153e022c018835082b700ac044834f053e0014018c6dd111e0c3c4834005800a016c12a803102b60544251813080b30c6c14383d100b2159401583ed0a0614f420a853904b20d844b9858d079e16f4061822b032a17840718b67011516f6197842d170d163664f8241011606cc0f180c3065e08845c3825f01fe27046aa44738aca13fc017852f0c950c6e2b283ed08e616440ac82c10012004418d447380b20fb416c802b0996112636e830686830c345834307920e0c3447540598aca0fb41e2860300b2088c11282170bbe0d84325841512e606542758199060e004458380690ff501661f68603078a159412b823d0482097c043864b0a5e14f420a853906c2022c0d981b106820e6c33581010052049449f805906d90d0619e8397097e20ba160c59102b213fc2c641258c96097c20a805e8057049400183ed05fa108c4c9834b0682)))) (q (q (q (ReplayFast.packedGroup 6 0x1c0434f8a4b100e10844f2824d097507fe15e8a8c83d31b9c00a41e7880a13720f1c791135a1ab418c41cb87f215da0e2c08709fe155c172855909da0e6c056839683870a742b641a5869a0d820b8c003111e0c441598927129e248209cc3231241046e2dd895c820f0aac154892103d2241a06cc4511981015e0ef800d00060d8402b8b9b0b86105429c8647143e140c4b982a306ba06cc0aa819101b207142c483330446065206cc45112e215fa02bc0571396041a02bc9a903be0d8419a8003120e25743b187dd0272015c06c849313160e9421488eb060e2004084882f0a5e145408d40d980ae26a43ee8139100e1e1c3b1895d0b72000c483868303be0d8434f830709960c8c1d280d91242262c08d82b106f6100c0accc4d0c01015e4d487dd0272201c4ae85b90006241c341899700ae121c06c869f09960c1a09cc00d12ba14e425186490b16265c30a83930759041e4d4895d099e27940838479094a128c4c5883d132d041e4d48003120e077c1b0810700ae0d140d980d91242055426582b1017e23ac18382ce820f26a40ef8361027206dc0d980d90396078c4178d65099610a42188106827326a400189070d06077c1b0800d023614bc20a808b0a0625cc151829f05362484323800505621aa42b2854d008a1d0c2378cd30836047423687e90cce324c0ff81c3042a0654109411b87ee077c00680210c920fe4151808b06ba048c14b405783be0d84095840f0236015c483412b801a008432484bd0a46144a08dc00d03be0d8420a808b0546191c2d5850312e6248435482b105360a7c20782df12ba265c2438397099e170c5648005071a046c6b284cb00de23ac14682011391046e4d4895d090e1a044a28867022e23ac12c832f131604e408040d983be0d84001890712ba159c0db8351068a06cc010892102aa078c20782b10d5202fc0c8838f032a08ac12c80e5097e0f344c5882f10860f5c4cb40a1928a219c26780d91316028414e85a30cfa070c4ae81018b72124c0a98a4c814303644c58567128a219c26780a10cfa257411a85b909260dec34f880713ca299421e8443083e10841268764814303644c5800d099e25742dc849306f6079c4cb80ad0cde13c427680a107c2098a06cc4ef09d2258c2d1800d1065007e323800d803e029431b839913520ca4003800d0bce133c4ae82350b72066408188eb041637342408479111e0fdc0ca8973082a048a052c6dd000d007e00386dd003e13ac2748007001a179c2678637046a040c06c80a5007103661e2800707da040c1fb8a1f006b065403a8973082a2b1a00fc4eb09d212fc26083d1000e00341f685e7099e18dc3f2815d0dba040c11a888f11d60f1405280d1010e2ddc39783050b2e0aa46bb8b350eba107450589970886167c1ba8679020208941628194801f25d41a7821a800f0fb401a8603000e003c616801300220dcc1b880a11a3e007c0b840a180220cf41fc84d508da11dc251856903660d34095401f806a180c1f6800f19b603644b1400f814210dc0038035001a179c26784ad097a130427581590ad200bc12380ad0cfe199c00f811b001e23d44a9841d034a208440e8a130f5228ac6bb843d0d3e23641ba85ab1625069635e86a7068e243a08dcae9100e281435e86a7068e317a00fc67f10ce25144ae8907132e2ba424985b5160210740f38393100a007c064826d06ee2b6c4fd84f916a212740d282e704c2046a050c0350c6e02841cc84e9131502861f680350c06094c00380a1185a1ffc19e801300220dcc13d8d1f01b205c601c82c081b3001c01a800d0bce133c15f8807140a1af412886a7068e2faa050c3ed006a180c1298007078a003426784bd098213a427581590ad2091c05684c3125e213c19a83470a06260448a8bbf011a0afc5158176800f00d4301800d07da18dc31e863f000e149414e8045014a02840b880d904a725442748cda82e30ef426140d98b6a180c00683ed0bce133c06c8c2d0ffe004c0088373108e09ec1008d1f137605c206cc67f001a12f426084e909d616944ba88fb004211e434f8811142627ac1458c7a814b25741cc825311d5028614e8525000e185401a82fd0c0600341f685e7014201a458340a195d2201c5028493086e133c27582f30aea1af405f82770cae21cc24e822f11c100d600683ed0bce133c0508235006a255c4c28493014a1754003829d1956239457484eb05e6201a052c3ed006a0dbc050898512ae0294249893b001a133c05689910d022c0420e81e70d3e007c40289f915b627ec2398d97072614042328569048e069419a890105ce0bac0468502814b0fb42d58c91014900d61f680350b56324414e80a58b2211ca01ac4cf0bce0034050823501b2254417e80a107da0c941e88b87050e171c00680d9001e0a5418d80ad12a61a0434f8807140a2014267895103ce2c042f38235014a074c01a40a595b60e0400f80ad12a6107442289250ad60814195850108c602944eb87908657091c47a899f0656243a192c00d0142036400783ed052a0c6c05689530d021a7c4028951099e10742f3823505b2336c25e84eb02b2091c2bd854d11ea23644cf8325121d0c6e05080d912a2133c2f3800d046a001c17ec06911b1003e1f6829512a211fc0ae8953015a175431f8525001d0a5627884ed19b5036626785e7001a) (ReplayFast.packedGroup 6 0x317c158899f17920bba036c06d02c505f627484ef059101b60f0805d0f6201b40be82c904aa12fc3b0824a82ff01ac28181e1068e02cc05386e7002a0acc20a80a5004215140eb851f08f2133c279819900121ffc4f8801300221a9c65d879c825f128c1178191013d01ae28181e1011a0d441a7834d068e0cd4059850107f2062c2a085130a4e2e34035817503120654373801504a60acc20a86490a9a048c23c8193025e12a4283817f035211a411c88f519ea0e4c01180ab03de0b740fe84470cf107f647888390166153442e856303fa07945d38255167a1bc41ea804b0f3e1d2c20683ff067d07be15d81ef17b906a62a688fd1266214c48b8953061e0ac4011828b0efd05fe2a685fb011a21e4415887510ee221443e86a705620e4c6c682d30e36118420d842503520aec33c856303fa303412a83d5009605fc10687910de209ac3d08317081a1e243b8417f82fe09bc5d941a984962a7c3f341938f6212dc1f88074831b07840c6418980d6140c289818b07f20d3419a84cb03121b9c00a8415055610041448d1f098e2c1a0c4c4cb031207a20c6c4a50199062628184150c921004144821d181901ae281834d07f20d44059832f014e01ac6688189033201fc2fd850303c21b9c00a82530326082c0e941898266058e0f086e7002a1054254812280d7140c0538351065e149c289854107f207841a680b30dce005412984150c92048c003806b094a064c28e887480d7029c25487b100d6063416c8ba30bae11aa033c49f09de06a2027c33706161d544fc80b7179a1d6c4f7875d0e0e1c1456d80cf09f60af4028804f0ce61bd438a87c30a120ecc26c8163167e019c0c4428b8d4e1d8c512876f02ee0c5c272828a8583260465c8952857b1a34088848909f6123c231846700a20e8c1d0865d06722a3c2b942b38b5616b406a42ab882a062c289840105122e9a145c26b01ed0a1e27784c884e3077c252887f01020e9409841a987f215f40d4854282570eec095426d816e035c39683b484c711f41bd841d13ca29945a481471b32278a128c4930c7506961fc84d5077602b40d285768017138c57b86590015086e227880713ca29942a84215816e16e42498ba4801717ec1bd800b197507e6276851f015906961518357011502ce128891d016602e60d2834d000613440e78975047e29cc18083f3058616941fc812c8167240410a82530166239418680b9043627ac4e5880712ae01140fc82bf04c6261210dc0b90166239405f80cf01ba22244c28a3d094a0d844a5850281df124c17940b9923a094405c8115034902e648e89010166239418689010172094405988e511120aa405380b71276216c10d82150c6e255c03f8327123603bc34f89c9100a204410482030eda284c1578815015e094c3f7804504c2098e13d899084c304441d5839313ce30ba129c56501a903be2d580ee842b08544d4421b8166239444482a9135202dc4c28aab1396201c49886e70b56269c077cc9101a902e605c825103a202a425281990af2152449a854307be062c65580ef134e105428f84710a0615b2077c6371296339205cc985120202e412880b311ca029c05f89eb1396201c07780e30f76086c4d3895715d20c9c0fa8565047a2854281421b8dce26a205cc1d1130a02cc47289a9014e1ba4034832712ae1b9c4d381f506a2140c1a78415174608bc2a287b1132204c45ff8501031601ac20e80b904da086a128c6e91351091e1188716846b138403283771776101c3d483dc84570d1c2b6401981ae0062095c3470aed006600c8bec816726a40598214824704ac2a440b38dba02cc44486e907ee0cbc0ef84cb0a060d4420a87b10246128c25b807507e20fbc32482258a261512052c545014a192210dc4ff06de32ac08286788167085437480b30aca1b7406ac29d0c960f8c20a80f08167086c374832f0646132c48d82b1061e1a0c16f895700fe3244022835b100a27e456d80b3130a03544c882710222244c1c9833508ce30bc0cec50106a9035636e827a81670c3c4ab835b100e28144f2880513f2011403f891b05621a0c353893b10b6247427180d10166035406281d90d7a0f6c21f89910be2106c26a83f90339086e48086dd0dd20d342688c0b047e25d40d242158dce269a0eac1d5011503d646c8569031603d41dd84ed160e103c32481f504b503d62b483f911c2121c70385010ada03d427f839307ee070e4688873018604446f74193866a140c1a3834d082a234c46885450a920ac41fc8513094a238432588730b560eaa0adc6e3002904060ef805d0a060d8207ac34d09a215b2078c4ff053a140c2c881c281d303e44c580f101ca03d44a2886715aa086c07489b302b6136c4ae8101042903a610d8003120e039456a80f50fd2079407c898b01e202fc4a2886702361bac074899708fe1074580869f14960f6426b8805100e28ac56d89e512ba2d241be89a90646222c490893f0abe0bfc1c98e030f2103a60ad80e90029056e10d819281d303e44c5895d0926128c10d81df0006241c0728ad501ea1fa40ff80bf02361a7c408880713ca08944d483231116248449f80e90abe13541fc80450a8600845b083e102b508962f984ba84371a0c0018906842b26a4445843a8327039456a80f9131603c405f894510ce064c4ae89a9092604041bd85b909ae)) (q (ReplayFast.packedGroup 6 0x153401185ef0bfa126c33f830f0d3e204439d81c1030e16b42a68023093619fc187869f101e1f24408873b0e1620140d7824700c501ce24d867f0b5a0c3c34f880f0f92201c53288110e761c2c40289f9101a1ba44a28867038215340e9856f040a08341ba895d03ce018c2678073095610a422c80bf02760504085805101b501ce22d8c33017e12144cb406393f207043d680930dee1854051808d0816140c0644061861e19fc24d85ad0d3e20144fc8bcd101e1f2440389e510221cec38584db01a210e4039844300c6074c102806081f70bfc3ef861681b71bdc05140c995f215a2051c2b106721dfa049c5af13f61db4158868b0a9a0ee42ca859303c60e84174813e8123004400480b314c619fc2d686e9111e0c446fc8811142637f44908211064d01ce0e084db199e0c7c0688a5503b205041c181a100a9018640389e510221cec402876d1456070426d843901a20e040ec81851632018413382b680cb21f418588f48023002406580030cfe02cc2d68091008a15340048637065e0c8c4e384990dd2219c4a2890712420194158809b01f21aec0648997072612cc38d80110bde00dc3e78805033e1a7c39e8cc50d5a1e44051811315aa1fa43d38c16806f17bc1c9854d13f607ac5ce83ad034208cc699401181f2270405985ad0dd2241c2a680110f9e2a4c2b7820106ea361422c87e900b600dc12a83ef0496020c0394011928a219c24c867f0b5a15344fd8093173a074c116820104aa361400840c9801213542508a290796146412c83e702f1024600480b314c6024424c8003022e3412048c95d0a3a03ea032c2b1093219fc2d6854d09b60dec0a980910fba1e1c03285fd0bde050c06480db049a1e441348b6f046207c43ec40cd8006076c06641478a9a333c1bd87af0f561cec4f78b6f0ade09fc21c409393f62a2456d876d0a9a0e4c25982b103d60b8c170846508ce19642128529062e2ec41bf82688123107c0a386ad0cc501961bd84db0a9a283c53a87cf0fb21f5c3e98659083e10843b687531416123406d806504d20c7418b809302f6057c0cb82050502024415b406580ca10141ee4093850605ec18e40558e221efc02a850b012614aa0a8c1b303560542033caa704b900860b484cc8023016c3f4400f8006077c06685390a5a0262004c0b9016600244a28867120e1a0c007816302da0fdc447830f002223ac1918921056205f44cb84d507f215dc2b486a109e213b44b1807f07aa019c4c5836112ea154c29280210a9a005434f85f3043620140e989fb09fa0814106839482fb0c3c341848b022205f42b48361037625d42a985250542008400a869f0be620440e9870b0402351c09f417d891614041b08021037614c429a869f100a204456d870b1572118c09d898b08363122008c30f00fe00420b6c11506c1058e00780b30012241c34184cb014e0a5c1b0830711d6077c447806d846e01ae4e58807009f117c4ae400f816600244838683066a0d1c281892105620084007804f099601ac26a83f900da223c187807f0d3e201440389f913ca0bbc084810b0afa262c0ec80a5911e262c068894510ce02cc4ae8229049a31b2036c4cb03c2241c341894510ce02cc02e84a30b0618042a1827112ba1d8c2678153131501ae28184cb001e0d440108907068e248415881e1066a1a0c4cb83ab111e0174066818d12ba0e5c4c5806b013210440368415002901b64cb894510ce17cc128806d0ab2258c2568181040209542cd825e813307845638545096e0fbc03a406d89fe00bc33686710e420e6c676823d049e36143f4406b932e262c20e847909960d44010850303c2219c280818b0a82144c2938533158e064c25b864903fe00542f9826304a21ecc23181091746039421a839f0cf1013e0598009001e140c010834f068e0cd44838683060e23ac018803b111e01fc113403b894608bc21380988063241c4cb84c7111e06344ae8cb31315003e281802103c20d3c1a38907065e35944758b6b001e11e406683f9025d00465b58887002100862db8010802713540e5401185660052007c921111e002e5b6895c801302e401080b30dce005412982b3006201e41fb83610a4a06ec08a800f0ad20fe429a8537109a19242f3800903ea0044027830f11ea002c04d80130cd200ea027c0b3110a21d443b887d05621a9c0058cc50136106c009c2791809004642685690a0202cc2a6867f0432201440389e514ca15bc1ba80110026307c04d8b2908a600ee337856c8027201c532856f06ea201447e8917133e1a9c20d84530581004643b86a700d50026324856907f221340c585010062094c33f82b309960a2412d80c318be002468f8b07181a004c5d3801119b60d8c01d804f047101ae4fd8adb110a21d443e81a707262a24174846680630acc1298323052e01e41fb80830a4a030c0d28569109a17ec0e9820b0cfe14041fc88e103860e4c46c402181660d1c1a6850303c201ac0bf806d0bf61b9c00a825305661054052867f0a9a00842a286150a3e11e42678c5f0d4e1af440b881d13f61f4c515859515261a7c116820104aa01740ca80310136002c43e830f11e900c6277803080db01ac28181e106a20d3c1a68347066a02cc0f4825305661054052867f0a9a00842a2850f0a36147c23c8045099605f403684a3018605b434f880513f2) (ReplayFast.packedGroup 6 0xe1c00240a98afe0012052c581000902862c380048123157400240778ab6001203ac3c5000901ce2e1800480db088c002406b93ea0012031c1490009018627f829d00c2065202dc005010e157c561845500aa19a43e28397047a1a5202ac0050b3e128405481d102aa048408e82410d35013e27884ed160d00de005803711d50136278818b09d210ac0c74031800a021c0184039800a00e45ac4037800a021c2af8ac3044616140ff8257070e0b741fa823d089603644e140318b0a0e1c0e2400b8dce002a011c32711a5002e00280150abe1b7437480d480130cb4002c04f0016029c0048023000a1f92011c00b099600c4011888f016623ac24a895c8047008c00584ca8047002433e86dd11d6000c06e8907061a257401184930aa9008e02a80b2800b008c002402b81d603f43f4400580121b7400a800b005612940ef800300ae029c143854306c215240db841501160a7c14d800500de0e3422d80e70fd2084c12b8643051900ae447800b099623ac18880090cfa02cc14b806d014d002e00580238dc60022005c031002a013c005802b0136008c2b28843006e241c15c84750492212c29082750fd20edc0e682db02ad00de005804f0012008c42180b30056026c4ae85b90646248402d830f05620cec05083ab132e127c21489c28047013c004800b0056026c4ae805b00fe0c8c19789210266251443380b30a9a16b40228023006e241c23a8249009a265c1c98063039e25d40f0823f14e611ec02f8109025a2eac12a842d040214ec29f83fb192e204c1ba864914fa18546ef4063801611d4027832f00120d844c9834b0692105409180630a46151408184ef089a0edc03a85d117dd018e00483d106d20124324404d849211d415c849f0d3206d4094842d0a1a078456a87e9050e08ec0ee8962806f1aa433e830f05620cec34f83ab100a27e43b68037143236ec18c84b90216360a015c04f00160c8c197892100b604cc21b80630aca01ac48382b91096090c290804d04ea0d7c1db802b15aa00342648127095101ae059895d06f616e406884970266002433e830f12621c04114880504fa07b2031c04f0012002c197805b01a2125c19189210d522514433867d016615342d68063120e0ae44ae802300d604a44c9899700f20e4c1eb8441051e02ac15a88a480d702cc1bd85ad0a9a023404181e1082a01e419a80730ade01ac2f785010fd6050a039c00901661f3c3eb876d141601dc3308cd880d702cc2d6854d00121aa433e856f14fa179c2fe85ef040a09f432489ad0c2a0e2405a4063816616b42a68497086e002435481330cfa0c3c1588931100a031427e841f0149016e027800b111e077c02d809b094a066a02dc04f0016223c004832312421aa40ef867d0166015c001832f07ee018c2b2884300d60e5c1df835d036e06cc0d88545081e36940a8805b03fe1fa408c80bd0cd22192035c4a305ea150c0b3851503fe1fa40ba80e508622c12031c95d092616e419189210006241c158854d00c6265c20e8cc503ed018e02b804512ba0dec24985b906462484001890705620fdc0ef84a305ea1524264854302ce100c20a89630a2a07fc04580630f9e1f5c4fc878d02b1018e14f829b05460dec5078a7d0bce08046498b7d028a0b7201bc6a9096100c636e80088017002408f80090dba00c4005888f062202cc004867d00d60842018c0090dba00dc027800b0166000c483819507ee0cd44b98343007600c2005c0090dba23ac00486dd00c602cc447832700162482031c0150166013c079800300ae241c4ae811708f2121c24984c9132e26944c5404f8dca0022008c4d509e214642bb400980121ba400840198a4a191a008c01109960062021c34d0df1006647580190622024200cc07311d6004400c80431022284c14b82368087006405988eb016e013a00cc011003201cc0598009111e018c44780431a7a0a742b283e303920204078404391d6223c103820f0402000c48382a9016e251443385ad0dd6257400a8ae1100a20444fc89fb142627ac05f80c70de21ca4064822d0086068a064c25500ba140c1b089b1029e149415282850c92105c1ef896708b5018e47580b3002200240018907052e248464589cb100e018c2d68ae112b9006600480b300e623ac4c580c9111e002424880b30032241c26880db0f5e2bec4ae40db94261c2c0b84019928a219c00c80558b72257200cc4910622136c1548bf50032070406e80b70d3e294427b8811100e203c1bd820714261c2c4f287c901be050416b816b00a9032647584db01ba000c183821512b9030619a89d10a0501ce05380118012032c039801109fe210c14e85650c8e0f8c32582d901e2164404e8865020a097c1cb82210a9e0f3a039c00900e6298a049c1c703a901ce0088009016601cc18886e9012300dc447407384161ba4031c95d020e16e424c8adc80c30eec115403780060c1a008c0b30122004400480cb065e359c3748061120e00dc09c40618b5a1ba4268834d0df225740a3809b08ea1fa42168aa5095500de197867f0b5a359c24d86e9128a219c0e086370a9a0c3c158869f100a2044403870b0e762994030809b00e617f42f7895d006e008c4cb842900c6133c269809314fa081413f824d135a03040c1409390ce0dd422c80bf01da03fc09d87e9021607943b540638b5a))) (q (q (ReplayFast.packedGroup 6 0x45401f80370dba223c4c58041008f043400485a701920eda020c00912ba0c4457488111426137c55540398206041c1ba8403075e012c06a4037893e10a40cc89770a8601042868091017a04b2018c009072619fc56d89fb08ca0b8c5ce40298dd600a400180290dca0054004803f00620c5429289b08063002401f8361062a147c02c402980121b94420802909a200c453189c70dd2223c188835b01b62042018c0290dca0d3401f836108f6024a014c009108219fc061802914c6271c2da869f1022284c374888f1b6e241a014c0090186210433f8a63138e137c2da869f1022284c00a80290dd22aac44740298012030c53188410cfe00a44e385b50d3e20144fc803d0dd2241c004898b111e2514420867f0b6a1a7c407878d1022284c40289f9064e24844e489eb055e08041048203017e1bdc0a880a3127a0144663837500f500a60188437005100c64b78a6700ea00fc0a1810700d6050420b4029802a00fc0a1810301aa095c014829700be011c1c5402b8542012200fc54b0bce029200cc009062219fc2d889311022284c2a3400d8032022a005c4f102890026031802b0016002400f8123010e01b406283e904a6055c26540098016056c03680870246031400480fd0052042a005c00d006e002c00481bd005600c44c58907060e03744f589cb100e094c00a844f12b900360048037001606f401581230dba262c483830701ba2574249816313d61d543ae89cb0dc62b6c3828807002a1a7c09c8035111e027c4cb859f0162015400680eb0066143421784150c7e022c0908039045a1adc1d3892080ab048c0a48009010e03fa01cc4cd02de065201ac14907ee049c01a4037823e23ac018c02b04a607a2005c02b0062002c27f8009037a0c9c1298015006e029c1848bbf0dce262c483830712ba113c402881113f2284c16780bf045e0e5c08c822d05da0cd40fa4037805600c41298015064e00240de80c306121b9c4c5888f12ba248422789cd178900c6015832700621b740ad80a7022a048c02b83610292049c01b8397077e0d7404081b7036201c42a1808501c605340f987e8806f167c058835d036e04ba018c327001206f401580c3023e2efc36e898b111e241c490815d01ae0cec354854704da1c8c3aa875d1396265c08789f90eda208c505880707fa0c5c4988291027e1d3c1ce86c480571b94015812309fe021c37486eb13660a744d0400b89fe154c005402b824613fc37486eb13660a741f186470b2200ac0aa401f80da01f2005c2410239002601c801f006e0b2c004800b032a016a00fc009003e01541dd84ff010e048c06c80310166156405e87c50cf20b1416380f307860b940544055877613fc14e85650063021c1cd80d910c200c41cb40398012007c02a8037059600e469e40558012007c01b82cb03d200e627f800b010e0a742b2839b072e018402a4009803e00e404b80091a79025e00f86e900710136204890a806336d44f6401f8016000c00f86dd1289002e031800b128a007c005888f120e00dc154804d12ba00e412989b3023600c41008df08073050c01c404d8016007c37584ff010e26cc14e8565012e1644323802f0736055428c8396807f01cc00a40318246094c0184039814e13fc043812301b200e4278842b009a13a40c582c50aee13341a880bb02e500ae28c802e803f00dc21b801f0dba1b94015803f01ce02f417c403f8056080448382a905960c1c05b82cd0eaa27e437189b30aca0f940ef84a5120e021c01f896312560daa015c16103be129404384370aca045c096800d07ca06b43ed82f50a86105431f802b05f102ce091808700fa03142ea80b305c900e6062810501e500ae2888397011609141e9401f8dba058401b86dd120e0aa44478b89010e159401f8039040200ac37282cd12ba1d543ae807f1be22b6c382809f0272265c2cf849f0162034c2748735003d034e2b281ad0a8610541a9402b97121b9444781990402241c15482cd0eaa02f44fc802b02d20a9c4cb40398aca00dc36e8907111e058c5c480b7010e045c096895d00fe00e437280cf001a27ac3aa875d139604e456d8705100e1a7c04f8167132d027e06780b70222131c27d86c10746119a01cc907010e159409686e5007210dc49e84ad111e18dc01b82a910ce02dc04f899702d21d8c51289cb0ede20a44f582af059a034c10188f90dee1fd439b832712421aa419d82fb063202bc13281650c361414362416984e60c9c62f409f8b3e127c28680b1013d059e24f84a682c700240ad41618dc626ca002cc530009057e445800482b30e440024157838a001201fc03f0009009e013800482ab0e640024153973600120a8cb5b0009053e5018004816302c40024149864200120a3c3f5000904360868004828b0584002413d827a00120a1c21f0009007600e800482830cc4002413f89ea001209dc4af000904e62ef8004825b211c002412985a20012093ca1f0009048e2af8004824321a4002411d907e001203ec07d0009021e043800482331a5400241178c4e0012089cdfb0009042e6a18004820f0d9c002410586b20012081c333000903fe5a0800481fb24fc00240f39a320012078cd11000903ae673800481cb337c00240df87d6001206ccac30009035617880048193180c00240c58b0a001205ec217000902d630480048167) (ReplayFast.packedGroup 6 0x114011800b000201b419781df02b2003408084cb0252004431b83f706a2140c1a7813104aa2e8c14c824b000a02fc074800f0906146c1e881fa801f0024000810100da0fdc12a832f008a077c0ac800d09960d44281800f011a04a41918173066a248400885b10cfe25744cb839301f6026c20e8493128a219c099801d0cd2150404c84cd080610444b185e50bce08d400f87850f4a312c1d487930036014a00fc2b10eda00c432b80f6803b12d401740178052002a00ac00b0dd60042005c027120e002401180270016257400a85b10c6e223c187801f0cfe0004022894500da0c8c49082b1003a09ec1fc84d50d3e20144fc802b005a004c09b80c100ee0f1c2ea801707160282016c0090046135400080450ce219bc27682dd08ee120c0448c3e8057002401184d507f2000402280ad0ad219c4337835105ba30fc23b401d8012000419189210b620c3c33f899707260444603822d04720cd40158615003a24a2015c00100da15a428084670f7209541b0870b14410056003801480171bac0048027004600044ae80150b6a223c187806d007e03c41168315180e14944cb80050496135405280c50d7603ac05a877b0015009e3738023002a1ba4003c00100da00fc085800700f20d84041814b00be009c16e400786be001a011c6e300220084483802100121a14000801512ba223c2da832301e201fc1878921045a2c0c1fe402180460082014c6e70021008e36f801080431b7c3708001002a01b401f815101e2042c00c8125004a009c0a7401980560022008c001025201b400a803f0276057c06280fd06da03e409e82bb028d00361fc84d50946150c4e28b61170d00060008003005200b4000801100320c1c00483f70a060d1c5df834f066a040400685b1120e002433f803b019a11e456e869f0402387200ec00912ba33844cb401991d600460148001005a1b9c006c1df007e00540038360800300b401480b9001200040618029001a223c016801f0cfe257447585b5019e1a7c4088a77120d000600480c300520034447802d003e011419388eb10ce25144ae8907124216d41ad8805102227e45098001014e006470482af13160824101827b0dee265c051839302220252000c0090052003444780c312ba0d6c4088a13100a1db42da88eb005a0c9c5df8921120e25144338115003e01144d980a7007e010400381491c120abc00882090406265c05780010fe60982006c6e7002a00b4014801d0186003200ec34d021900360048015005200b401f8149001a008c00f867f008a00842da869f1022201c509801d01de00cc13d8c7b052500ce004867f0b6a1a7c40289f9007a204450989fb006621d447888fd055e033c1c982cf05aa197c1568209070900ce004867f0b6a1a7c40380ef101e1e344088a1313920c2c4f582010412080c43c8883110a02fc06383930de205443888c0d1ad613a4569401184f607e400887fe803b002400f867f0b6a1a7c01f8015022a001c00e401f80120114426827b0091007600484df1022284c16682030412080440289f9007a203c3c68807140a0054193804d13f62b6c3b685b5007e052433f8033109a007447e887511de30441c982af178a02bc37881350e961af400f833e803b002401f81491022284c1668201006621341018209059e0c9c402804d15b61db408a85b50cfe00741c98d2d102a1fbc23480af04c2038421b80691b2e1404398401d806611a44428bc5130206640a88d1f031613c400e40338012011413d801303f200443368d6d0189008600480c3005200b40a4804510fa211447a829500fe0084032875513f200d44a9827b002607e44a8850319b601a40f08415006500d608884c7098a0654189808e8043002403f81490cfe0454193890f006e1a7c01080078a0610540a9864b000e0892010c00900fe0a54422867f0026254c08883b512a20664010875511ba080401a402180120a54009895313f22b6c262858f08ca119c20d85010ad2151428f8525082a336c010808a806f0024193890f022a0aa40a48295124a201440889f9142623745e28201041225440608199006b054466d818b003b15a42bb85450c7e0392006c015005200b403a803f020e00740a184150a06003428b85770cda0292011c009002a00a4016867f11b20bdc43985b5007e052402780b9018623441ad88051022203c515870b0f1a00e4011803511c20e4c08887fd038630bc19a819c806b002446c883511aa011413d83f909aa004c46f827702560cd4271804b11a60ac40bb4023801202e446888d90b6a008c01a88e10726044411c8c2f066a185407a4035809e0fe400981f90a062c1c20a81d6805b00a401b80470dc60024016867f002a047c36e895d0b6a121c01f8003006a0fdc183890709be0cd415f8add100a08044fc8b8f04ad00b63718015001201d401f8107014e000c0a1802d0292105412b806f0865011e3718037002a0024014845d109a19fc01f804701861b74475888f12ba241c08885b507260afc154880507562b6c36140378dc600da025c1bf17a9012603f815d110500de0148037009218ca01ac03f0069012600a86dd0012077c1b0803f0006019c02e81490946015c17a854302aa258c28a8622806f18cc00a811f006e0024014803f008e030c36e895d111e241c0678a7b06b500de0148015023e)) (q (ReplayFast.packedGroup 3 0x1c007830306020c8c4ae8109045a004c4338b4f1366265c49085b3072612240dc80ab0f4a005404d80d1083a2d4452e8d9517761ed41be84d709f21e5c5ce401580160014268801100020054089804301da1fa2005c00b02b5005600284750001004600280030021004e00483f9002615a427682a10905004601081e9000f001c006c6e5000a0d3400680ca801f0cbc000400d80020014085811302960d82005c001000a01b40a880f100e6042c0898019004a192c04e805e800f18dc0034005800a005c48340058002002c0368023002a077c00b80050cda13b4278896301be0d842818411158d00160048015002e) (ReplayFast.packedGroup 0 0x1400180090022003400080050572223c005834d09a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446896 : (runProg 6 (evenMask 217) (s2446896,get4 s2446896 0) p2446896).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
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
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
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
  intro h58 h60 h64 h84 h88 h92 h94 h96 h100 h122 h126
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2446896 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3841,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z864,(R u101 (R u71 Z2000 71) 101),Z2776⟩,⟨⟨(R u71 Z320 71),Z3950,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1100 u30 30),Z2227,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z487,Z4044,Z487,Z487⟩,(R Z1389 u92 92),Z2382,Z3331⟩,⟨⟨Z670,Z4132,Z670,Z670⟩,Z1729,(R Z2589 u122 122),Z3644⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3879,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z904 84),(R u57 Z2074 57),Z2834⟩,⟨⟨(R Z386 u88 88),Z3971,(R Z386 u88 88),(R Z386 u88 88)⟩,(R u71 Z1174 71),Z2253,Z3105⟩,⟨⟨Z526,(R Z4063 u126 126),Z526,Z526⟩,Z1499,Z2432,Z3390⟩,⟨⟨(R u7 Z720 7),(R Z4151 u126 126),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1822,Z2642,Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3913,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u84 Z950 84),(R Z2141 u58 58),Z2891⟩,⟨⟨Z441,Z4008,Z441,Z441⟩,(R u121 Z1276 121),(R u101 Z2310 101),(R u64 Z3221 64)⟩,⟨⟨Z572,Z4095,Z572,Z572⟩,(R u96 Z1580 96),(R Z2482 u128 128),Z3477⟩,⟨Z771,(R u101 Z1889 101),(R u84 Z2680 84),Z3753⟩⟩,⟨⟨⟨Z261,Z3930,Z261,Z261⟩,Z1023,Z2191,(R u57 Z2928 57)⟩,⟨⟨Z462,Z4026,Z462,Z462⟩,Z1346,Z2347,(R u64 Z3267 64)⟩,⟨⟨Z605,Z4114,Z605,Z605⟩,(R (R u96 (R (R Z1657 u88 88) u92 92) 96) u128 128),(R u121 Z2529 121),Z3572⟩,⟨(R u96 Z804 96),(R u101 Z1933 101),(R u101 Z2742 101),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3860,(R u65 Z23 65),(R u65 Z23 65)⟩,Z881,Z2028,Z2791⟩,⟨⟨(R u71 Z330 71),Z3954,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u94 Z1120 94),Z2232,(R u57 Z3013 57)⟩,⟨⟨Z493,Z4049,Z493,Z493⟩,Z1393,Z2406,Z3338⟩,⟨⟨(R Z677 u30 30),Z4136,(R Z677 u30 30),(R Z677 u30 30)⟩,Z1758,(R Z2593 u122 122),Z3654⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3883,(R u65 Z65 65),(R u65 Z65 65)⟩,Z910,(R u121 Z2093 121),Z2841⟩,⟨⟨(R u1 Z398 1),Z3975,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u57 Z1239 57),(R (R Z2273 u100 100) u124 124),(R u57 Z3118 57)⟩,⟨⟨Z538,Z4081,Z538,Z538⟩,(R u94 Z1531 94),(R u64 Z2443 64),Z3424⟩,⟨⟨(R u71 Z736 71),(R Z4156 u126 126),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1839,Z2646,Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3917,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z961,Z2150,(R (R Z2909 u88 88) u128 128)⟩,⟨⟨Z447,Z4012,Z447,Z447⟩,Z1282,(R u101 Z2320 101),Z3252⟩,⟨⟨Z579,Z4101,Z579,Z579⟩,(R u96 Z1584 96),(R Z2487 u128 128),Z3488⟩,⟨Z788,(R u101 Z1895 101),(R u37 Z2703 37),Z3762⟩⟩,⟨⟨⟨Z287,(R Z3936 u126 126),Z287,Z287⟩,Z1028,Z2196,(R u121 Z2937 121)⟩,⟨⟨Z472,Z4030,Z472,Z472⟩,Z1358,Z2356,(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨Z629,Z4118,Z629,Z629⟩,(R u37 (R u1 Z1677 1) 37),Z2542,Z3578⟩,⟨(R u1 Z817 1),(R u101 Z1937 101),Z2755,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3864,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z887 u20 20),Z2052,(R Z2803 u126 126)⟩,⟨⟨(R u7 Z340 7),Z3959,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1141 7),Z2236,(R u121 Z3037 121)⟩,⟨⟨Z503,Z4054,Z503,Z503⟩,(R u60 Z1410 60),Z2412,Z3352⟩,⟨⟨(R u94 Z697 94),Z4141,(R u94 Z697 94),(R u94 Z697 94)⟩,Z1765,Z2610,Z3663⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3901,(R u65 Z69 65),(R u65 Z69 65)⟩,Z932,(R u121 Z2106 121),Z2855⟩,⟨⟨(R u65 Z421 65),Z3999,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u57 Z1248 57),(R u37 Z2281 37),(R u121 Z3143 121)⟩,⟨⟨Z545,Z4086,Z545,Z545⟩,(R u96 (R u94 Z1540 94) 96),Z2465,Z3437⟩,⟨⟨(R u71 Z745 71),Z4161,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u37 Z1873 37),(R u60 Z2652 60),Z3716⟩⟩,⟨⟨⟨Z159,Z3922,Z159,Z159⟩,(R u84 Z1006 84),Z2161,(R u57 Z2920 57)⟩,⟨⟨Z453,Z4017,Z453,Z453⟩,(R Z1312 u58 58),Z2330,Z3257⟩,⟨⟨(R Z593 u92 92),(R Z4105 u100 100),(R Z593 u92 92),(R Z593 u92 92)⟩,(R u96 Z1589 96),(R u57 Z2497 57),Z3506⟩,⟨(R u96 Z796 96),(R u101 Z1901 101),(R u37 Z2719 37),Z3776⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3941,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1070 u69 69),Z2219,(R u121 Z2941 121)⟩,⟨⟨Z478,Z4036,Z478,Z478⟩,Z1365,Z2368,Z3319⟩,⟨⟨Z644,Z4122,Z644,Z644⟩,(R u101 (R u65 Z1703 65) 101),(R Z2563 u58 58),Z3593⟩,⟨Z833,(R u101 Z1941 101),Z2762,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3874,(R u1 Z38 1),(R u1 Z38 1)⟩,Z899,(R Z2060 u100 100),Z2819⟩,⟨⟨(R u71 Z364 71),Z3964,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1167 71),(R u60 Z2240 60),(R u121 Z3041 121)⟩,⟨⟨Z520,Z4058,Z520,Z520⟩,(R Z1470 u30 30),Z2420,Z3384⟩,⟨⟨(R u7 Z713 7),Z4146,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1813 u100 100),Z2619,Z3670⟩⟩,⟨⟨⟨Z88,Z3905,Z88,Z88⟩,(R u84 Z944 84),Z2122,Z2862⟩,⟨⟨(R u65 Z428 65),Z4004,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u121 Z1265 121),(R u37 Z2294 37),(R u64 Z3160 64)⟩,⟨⟨Z557,Z4090,Z557,Z557⟩,Z1565,Z2472,Z3456⟩,⟨Z754,(R u37 Z1880 37),(R u60 Z2661 60),Z3724⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3926,(R u84 Z179 84),(R u84 Z179 84)⟩,(R (R u84 Z1019 84) u88 88),(R Z2168 u122 122),(R u57 Z2924 57)⟩,⟨⟨Z457,(R Z4022 u100 100),Z457,Z457⟩,(R u94 Z1320 94),Z2339,(R Z3261 u128 128)⟩,⟨⟨(R Z597 u92 92),(R Z4109 u100 100),(R Z597 u92 92),(R Z597 u92 92)⟩,Z1597,(R u121 Z2516 121),Z3566⟩,⟨(R u96 Z800 96),(R u37 Z1910 37),(R u101 Z2734 101),Z3783⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3946,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1076,Z2223,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z482,Z4040,Z482,Z482⟩,Z1379,(R Z2378 u126 126),Z3324⟩,⟨⟨Z652,(R Z4128 u126 126),Z652,Z652⟩,Z1724,Z2580,Z3610⟩,⟨(R u65 Z849 65),(R u37 (R u7 Z1974 7) 37),Z2770,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,Z869,Z2011,Z2780⟩,⟨⟨(R u71 Z321 71),Z3951,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1101 u30 30),(R u60 Z2229 60),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z488,Z4045,Z488,Z488⟩,(R Z1390 u92 92),Z2388,Z3333⟩,⟨⟨(R Z673 u30 30),Z4133,(R Z673 u30 30),(R Z673 u30 30)⟩,Z1732,Z2590,Z3651⟩⟩,⟨⟨⟨Z61,Z3880,Z61,Z61⟩,(R u84 Z905 84),(R u57 Z2076 57),Z2836⟩,⟨⟨Z387,Z3972,Z387,Z387⟩,(R u71 Z1175 71),Z2256,(R u57 Z3110 57)⟩,⟨⟨Z529,Z4064,Z529,Z529⟩,(R u96 (R u94 Z1527 94) 96),Z2434,Z3401⟩,⟨⟨(R u7 Z722 7),Z4152,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1828,Z2643,Z3706⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3914,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z952 84),(R Z2143 u58 58),Z2897⟩,⟨⟨Z443,Z4009,Z443,Z443⟩,(R u121 Z1277 121),(R u101 Z2313 101),Z3231⟩,⟨⟨Z573,Z4096,Z573,Z573⟩,(R u96 Z1581 96),(R Z2484 u128 128),Z3479⟩,⟨(R Z782 u32 32),(R u101 Z1890 101),(R u84 Z2686 84),Z3754⟩⟩,⟨⟨⟨Z264,Z3931,Z264,Z264⟩,Z1024,Z2193,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z467,Z4027,Z467,Z467⟩,Z1349,Z2348,(R u64 (R u60 Z3269 60) 64)⟩,⟨⟨Z609,Z4115,Z609,Z609⟩,Z1659,(R u121 Z2532 121),Z3574⟩,⟨Z806,(R u101 Z1934 101),(R u101 Z2746 101),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R u65 Z25 65),(R u65 Z25 65)⟩,Z882,Z2029,Z2792⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3955,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u94 Z1122 94),(R u60 Z2233 60),(R u57 Z3014 57)⟩,⟨⟨Z496,Z4051,Z496,Z496⟩,Z1397,Z2408,Z3339⟩,⟨⟨(R Z678 u30 30),(R Z4138 u126 126),(R Z678 u30 30),(R Z678 u30 30)⟩,(R Z1760 u100 100),Z2594,Z3656⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3895,(R u65 Z66 65),(R u65 Z66 65)⟩,Z915,(R u121 Z2096 121),Z2843⟩,⟨⟨Z410,Z3976,Z410,Z410⟩,(R u57 Z1242 57),(R (R Z2274 u100 100) u124 124),(R u57 Z3123 57)⟩,⟨⟨Z540,Z4083,Z540,Z540⟩,(R u94 Z1532 94),Z2457,Z3430⟩,⟨⟨(R u71 Z739 71),Z4157,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1842,Z2647,Z3712⟩⟩,⟨⟨⟨Z141,Z3919,Z141,Z141⟩,Z969,Z2152,(R (R Z2910 u88 88) u128 128)⟩,⟨⟨Z450,Z4013,Z450,Z450⟩,Z1288,(R u101 Z2322 101),Z3253⟩,⟨⟨Z583,Z4102,Z583,Z583⟩,(R u96 Z1585 96),Z2488,Z3500⟩,⟨(R u96 Z790 96),(R u101 Z1896 101),(R u37 Z2706 37),Z3763⟩⟩,⟨⟨⟨Z288,Z3937,Z288,Z288⟩,Z1032,Z2201,(R u121 Z2938 121)⟩,⟨⟨Z473,(R Z4032 u126 126),Z473,Z473⟩,Z1362,Z2359,(R u64 (R u60 Z3281 60) 64)⟩,⟨⟨Z632,Z4119,Z632,Z632⟩,(R u37 (R u1 Z1678 1) 37),Z2551,Z3579⟩,⟨(R u1 Z821 1),(R u101 Z1938 101),Z2757,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3866,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z891 84),Z2053,(R Z2804 u126 126)⟩,⟨⟨(R u7 Z341 7),Z3961,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1146 7),(R u60 Z2237 60),(R u121 Z3038 121)⟩,⟨⟨Z509,Z4055,Z509,Z509⟩,Z1447,Z2414,Z3353⟩,⟨⟨(R u94 Z698 94),Z4142,(R u94 Z698 94),(R u94 Z698 94)⟩,Z1773,Z2615,Z3665⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3902,(R u65 Z70 65),(R u65 Z70 65)⟩,Z935,(R u121 Z2109 121),Z2856⟩,⟨⟨(R u65 Z422 65),Z4000,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u57 Z1251 57),(R u37 Z2285 37),(R u121 Z3144 121)⟩,⟨⟨Z546,Z4087,Z546,Z546⟩,(R (R u94 Z1551 94) u126 126),Z2466,Z3439⟩,⟨⟨(R u71 Z748 71),(R Z4163 u126 126),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u37 Z1875 37),Z2653,Z3718⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3923,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u84 Z1012 84),(R Z2164 u122 122),(R u57 Z2921 57)⟩,⟨⟨Z454,Z4018,Z454,Z454⟩,(R (R Z1313 u30 30) u58 58),Z2333,(R Z3258 u128 128)⟩,⟨⟨Z594,(R Z4106 u100 100),Z594,Z594⟩,Z1590,(R u57 Z2499 57),Z3534⟩,⟨Z797,(R u101 (R Z1904 u69 69) 101),Z2722,Z3778⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3942,(R Z297 u69 69),(R Z297 u69 69)⟩,(R Z1072 u69 69),Z2220,(R u121 Z2942 121)⟩,⟨⟨Z479,Z4037,Z479,Z479⟩,Z1366,Z2370,Z3320⟩,⟨⟨(R Z646 u69 69),Z4123,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u101 (R u65 Z1704 65) 101),(R Z2565 u58 58),Z3594⟩,⟨(R u65 Z840 65),(R u37 (R u7 Z1962 7) 37),Z2766,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z901 84),Z2064,Z2829⟩,⟨⟨(R u71 Z365 71),Z3967,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1169 71),(R u60 Z2242 60),(R Z3050 u124 124)⟩,⟨⟨Z522,Z4059,Z522,Z522⟩,(R Z1471 u30 30),Z2424,Z3385⟩,⟨⟨(R u7 Z714 7),Z4147,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1814 u100 100),Z2627,Z3674⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3906,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z945 84),Z2126,(R u64 Z2867 64)⟩,⟨⟨(R u65 Z430 65),(R Z4005 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u121 Z1270 121),Z2299,(R u64 Z3161 64)⟩,⟨⟨Z569,Z4091,Z569,Z569⟩,Z1566,Z2474,Z3458⟩,⟨Z758,(R u37 Z1883 37),(R u60 Z2664 60),Z3733⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3927,(R u84 Z181 84),(R u84 Z181 84)⟩,(R (R u84 Z1020 84) u92 92),(R Z2169 u122 122),(R u57 Z2925 57)⟩,⟨⟨Z458,Z4023,Z458,Z458⟩,(R u94 Z1331 94),Z2342,(R Z3262 u128 128)⟩,⟨⟨(R Z598 u92 92),(R Z4110 u100 100),(R Z598 u92 92),(R Z598 u92 92)⟩,Z1598,(R u121 Z2519 121),Z3568⟩,⟨(R u96 Z801 96),(R u37 Z1911 37),(R u101 Z2736 101),Z3784⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3947,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1082,Z2224,Z2999⟩,⟨⟨Z483,Z4041,Z483,Z483⟩,Z1384,(R Z2379 u126 126),Z3325⟩,⟨⟨Z657,(R Z4129 u126 126),Z657,Z657⟩,Z1726,Z2583,Z3613⟩,⟨(R u65 Z851 65),(R u101 (R u71 Z1988 71) 101),Z2771,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3858,(R u65 Z21 65),(R u65 Z21 65)⟩,Z871,Z2022,Z2783⟩,⟨⟨(R u71 Z327 71),Z3952,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u94 Z1111 94),Z2230,(R u57 Z3010 57)⟩,⟨⟨Z490,Z4046,Z490,Z490⟩,(R Z1391 u92 92),Z2401,Z3335⟩,⟨⟨(R Z675 u30 30),Z4134,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1737,(R Z2591 u122 122),Z3652⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3881,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z906 84),(R u57 Z2080 57),Z2837⟩,⟨⟨(R u1 Z389 1),Z3973,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1177 u88 88),Z2262,(R u57 Z3111 57)⟩,⟨⟨Z531,(R Z4079 u100 100),Z531,Z531⟩,(R u96 (R u94 Z1528 94) 96),Z2435,Z3410⟩,⟨⟨(R u7 Z723 7),Z4153,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1831,Z2644,Z3707⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3915 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z956,Z2144,(R Z2906 u128 128)⟩,⟨⟨Z444,Z4010,Z444,Z444⟩,(R u121 Z1279 121),(R u101 Z2316 101),Z3237⟩,⟨⟨Z574,(R Z4099 u126 126),Z574,Z574⟩,(R u96 Z1582 96),(R Z2485 u128 128),Z3483⟩,⟨Z785,(R u101 Z1891 101),(R (R Z2694 u100 100) u124 124),Z3755⟩⟩,⟨⟨⟨Z267,Z3932,Z267,Z267⟩,Z1025,Z2194,(R u121 Z2935 121)⟩,⟨⟨Z469,Z4028,Z469,Z469⟩,Z1353,Z2349,(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨(R Z621 u5 5),Z4116,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u37 (R u1 Z1666 1) 37),Z2537,Z3575⟩,⟨Z811,(R u101 Z1935 101),Z2748,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3862,(R u65 Z26 65),(R u65 Z26 65)⟩,Z883,Z2035,Z2795⟩,⟨⟨Z334,Z3956,Z334,Z334⟩,(R Z1125 u88 88),Z2234,(R u57 Z3015 57)⟩,⟨⟨Z497,Z4052,Z497,Z497⟩,(R u60 Z1398 60),Z2409,Z3341⟩,⟨⟨(R u94 Z695 94),Z4139,(R u94 Z695 94),(R u94 Z695 94)⟩,(R Z1761 u100 100),Z2601,Z3658⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3896,(R u65 Z67 65),(R u65 Z67 65)⟩,Z917,(R u121 Z2100 121),Z2847⟩,⟨⟨(R u65 Z415 65),(R Z3978 u126 126),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u57 Z1244 57),Z2276,(R u57 Z3124 57)⟩,⟨⟨Z541,Z4084,Z541,Z541⟩,(R u96 (R u94 Z1537 94) 96),Z2462,Z3432⟩,⟨⟨(R u71 Z740 71),Z4158,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1843,(R u60 Z2649 60),Z3713⟩⟩,⟨⟨⟨Z152,Z3920,Z152,Z152⟩,(R u84 Z999 84),Z2156,(R (R Z2911 u88 88) u128 128)⟩,⟨⟨Z451,(R Z4015 u126 126),Z451,Z451⟩,(R (R Z1310 u30 30) u58 58),Z2325,Z3255⟩,⟨⟨Z587,(R Z4103 u100 100),Z587,Z587⟩,(R u96 Z1586 96),(R u57 Z2490 57),Z3501⟩,⟨Z791,(R u101 Z1898 101),(R u37 Z2712 37),Z3774⟩⟩,⟨⟨⟨Z289,Z3938,Z289,Z289⟩,Z1050,Z2217,(R u121 Z2939 121)⟩,⟨⟨Z476,Z4033,Z476,Z476⟩,Z1363,Z2362,Z3317⟩,⟨⟨Z638,Z4120,Z638,Z638⟩,(R u101 (R u65 Z1692 65) 101),Z2553,Z3589⟩,⟨(R u1 Z823 1),(R u101 Z1939 101),Z2758,Z3820⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3868,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z892 84),Z2057,Z2806⟩,⟨⟨(R u7 Z343 7),Z3962,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1148 7),Z2238,(R u121 Z3039 121)⟩,⟨⟨Z512,Z4056,Z512,Z512⟩,(R Z1468 u30 30),Z2415,Z3373⟩,⟨⟨Z700,Z4143,Z700,Z700⟩,Z1787,Z2616,Z3666⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3903,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z938 u20 20),Z2112,Z2858⟩,⟨⟨(R u65 Z424 65),Z4001,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 Z1253 57),(R u37 Z2290 37),(R u121 Z3149 121)⟩,⟨⟨Z547,Z4088,Z547,Z547⟩,Z1553,Z2468,Z3443⟩,⟨⟨(R u71 Z749 71),Z4164,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u37 Z1876 37),(R u60 Z2655 60),Z3721⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3924,(R Z164 u20 20),(R Z164 u20 20)⟩,(R (R (R u84 Z1017 84) u88 88) u92 92),(R Z2166 u122 122),(R u57 Z2922 57)⟩,⟨⟨Z455,Z4020,Z455,Z455⟩,(R (R Z1314 u30 30) u58 58),Z2335,(R Z3259 u128 128)⟩,⟨⟨(R Z595 u92 92),(R Z4107 u100 100),(R Z595 u92 92),(R Z595 u92 92)⟩,Z1592,(R u57 Z2503 57),Z3563⟩,⟨(R u96 Z798 96),Z1905,(R u101 Z2729 101),Z3780⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3943,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1073 u69 69),Z2221,(R u121 Z2943 121)⟩,⟨⟨Z480,(R Z4038 u100 100),Z480,Z480⟩,Z1367,Z2373,Z3321⟩,⟨⟨(R Z649 u69 69),Z4124,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1712,(R Z2566 u58 58),Z3596⟩,⟨(R u65 Z845 65),(R u37 (R u7 Z1971 7) 37),Z2767,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3876,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z902 84),(R u57 Z2067 57),Z2830⟩,⟨⟨(R u71 Z367 71),(R Z3968 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1171 71),(R u60 Z2243 60),(R u64 (R u60 Z3071 60) 64)⟩,⟨⟨Z523,Z4060,Z523,Z523⟩,(R Z1472 u30 30),Z2427,Z3386⟩,⟨⟨(R u7 Z716 7),Z4148,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1820,Z2639,Z3675⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3907,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z947 84),(R Z2138 u58 58),Z2886⟩,⟨⟨Z436,Z4006,Z436,Z436⟩,(R u121 Z1271 121),(R u101 Z2304 101),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z570,Z4092,Z570,Z570⟩,(R Z1577 u32 32),Z2476,Z3469⟩,⟨Z759,(R u37 Z1885 37),Z2674,Z3746⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3928,(R u84 Z184 84),(R u84 Z184 84)⟩,(R (R (R u84 Z1021 84) u88 88) u92 92),Z2170,(R u57 Z2926 57)⟩,⟨⟨Z459,Z4024,Z459,Z459⟩,(R (R Z1338 u92 92) u122 122),Z2344,(R u64 (R u60 Z3265 60) 64)⟩,⟨⟨Z599,(R (R Z4112 u100 100) u126 126),Z599,Z599⟩,Z1605,(R u121 Z2523 121),Z3569⟩,⟨Z802,Z1931,(R u101 Z2738 101),Z3786⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3948 u100 100),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1083,Z2225,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z484,Z4042,Z484,Z484⟩,Z1386,(R Z2380 u126 126),Z3327⟩,⟨⟨Z659,Z4130,Z659,Z659⟩,Z1727,Z2586,Z3620⟩,⟨(R u65 Z853 65),(R u101 (R u71 Z1997 71) 101),Z2772,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3859,(R u65 Z22 65),(R u65 Z22 65)⟩,Z873,Z2023,Z2786⟩,⟨⟨(R u71 Z328 71),Z3953,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u94 Z1119 94),(R u60 Z2231 60),(R u57 Z3012 57)⟩,⟨⟨Z491,(R Z4048 u126 126),Z491,Z491⟩,(R Z1392 u92 92),Z2404,Z3337⟩,⟨⟨(R Z676 u30 30),Z4135,(R Z676 u30 30),(R Z676 u30 30)⟩,Z1755,(R Z2592 u122 122),Z3653⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3882,(R u65 Z64 65),(R u65 Z64 65)⟩,Z909,Z2086,Z2839⟩,⟨⟨(R u1 Z392 1),Z3974,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1235,(R (R Z2270 u100 100) u124 124),(R u57 Z3112 57)⟩,⟨⟨Z535,(R Z4080 u100 100),Z535,Z535⟩,(R u96 (R u94 Z1529 94) 96),Z2439,Z3412⟩,⟨⟨(R u7 Z725 7),Z4154,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1834,Z2645,Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3916 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z958,Z2147,(R (R Z2907 u88 88) u128 128)⟩,⟨⟨Z446,Z4011,Z446,Z446⟩,(R u121 Z1280 121),(R u101 Z2317 101),Z3251⟩,⟨⟨Z577,(R Z4100 u126 126),Z577,Z577⟩,(R u96 Z1583 96),(R Z2486 u128 128),Z3486⟩,⟨(R u96 Z787 96),(R u101 Z1892 101),Z2700,Z3756⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z3935 u126 126),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1027,Z2195,(R u121 Z2936 121)⟩,⟨⟨Z470,Z4029,Z470,Z470⟩,Z1355,Z2351,(R u64 (R u60 Z3275 60) 64)⟩,⟨⟨Z626,Z4117,Z626,Z626⟩,(R u37 (R u1 Z1672 1) 37),Z2541,Z3577⟩,⟨(R u1 Z814 1),(R u101 Z1936 101),Z2753,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3863,(R u65 Z31 65),(R u65 Z31 65)⟩,Z884,Z2051,Z2798⟩,⟨⟨(R u7 Z339 7),(R Z3958 u126 126),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1129,(R u60 Z2235 60),(R u121 Z3036 121)⟩,⟨⟨Z499,(R Z4053 u100 100),Z499,Z499⟩,(R u60 Z1404 60),Z2411,Z3351⟩,⟨⟨Z696,Z4140,Z696,Z696⟩,Z1763,Z2604,Z3661⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3898,(R u65 Z68 65),(R u65 Z68 65)⟩,Z928,(R u121 Z2102 121),Z2850⟩,⟨⟨(R u65 Z418 65),Z3979,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u57 Z1245 57),(R u37 Z2278 37),(R u121 Z3142 121)⟩,⟨⟨Z544,Z4085,Z544,Z544⟩,(R u96 (R u94 Z1538 94) 96),Z2463,Z3433⟩,⟨⟨(R u71 Z742 71),(R Z4160 u126 126),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1844,Z2650,Z3715⟩⟩,⟨⟨⟨Z156,Z3921,Z156,Z156⟩,(R u84 Z1000 84),Z2158,(R u57 Z2919 57)⟩,⟨⟨Z452,Z4016,Z452,Z452⟩,(R (R Z1311 u30 30) u58 58),Z2329,Z3256⟩,⟨⟨Z590,(R Z4104 u100 100),Z590,Z590⟩,(R u96 Z1588 96),(R u57 Z2493 57),Z3505⟩,⟨(R u96 Z794 96),(R u101 Z1899 101),(R u37 Z2714 37),Z3775⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3939,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1062,Z2218,(R u121 Z2940 121)⟩,⟨⟨Z477,Z4034,Z477,Z477⟩,Z1364,Z2366,Z3318⟩,⟨⟨Z641,Z4121,Z641,Z641⟩,(R u101 (R u65 Z1698 65) 101),(R Z2562 u58 58),Z3591⟩,⟨(R u1 Z830 1),(R u101 Z1940 101),Z2760,Z3821⟩⟩⟩,⟨⟨⟨⟨Z35,Z3873,Z35,Z35⟩,(R u84 Z894 84),(R Z2059 u100 100),Z2807⟩,⟨⟨(R u71 Z361 71),Z3963,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1149 7),(R u60 Z2239 60),(R u121 Z3040 121)⟩,⟨⟨Z515,Z4057,Z515,Z515⟩,(R Z1469 u30 30),Z2418,Z3382⟩,⟨⟨(R u7 Z707 7),(R Z4145 u126 126),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1788,Z2618,Z3668⟩⟩,⟨⟨⟨Z87,Z3904,Z87,Z87⟩,(R Z940 u20 20),Z2117,Z2859⟩,⟨⟨(R u65 Z427 65),Z4003,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u57 Z1254 57),(R u37 Z2291 37),(R u121 Z3150 121)⟩,⟨⟨Z554,Z4089,Z554,Z554⟩,Z1564,Z2470,Z3445⟩,⟨⟨(R u71 Z751 71),(R Z4167 u126 126),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u37 Z1879 37),(R u60 Z2658 60),Z3722⟩⟩,⟨⟨⟨Z178,Z3925,Z178,Z178⟩,(R (R (R u84 Z1018 84) u88 88) u92 92),(R Z2167 u122 122),(R u57 Z2923 57)⟩,⟨⟨Z456,Z4021,Z456,Z456⟩,(R u94 Z1319 94),Z2336,(R Z3260 u128 128)⟩,⟨⟨(R Z596 u92 92),(R Z4108 u100 100),(R Z596 u92 92),(R Z596 u92 92)⟩,Z1595,Z2511,Z3564⟩,⟨Z799,(R u37 Z1907 37),(R u101 Z2732 101),Z3782⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3944,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1075 u69 69),Z2222,(R u121 Z2944 121)⟩,⟨⟨Z481,Z4039,Z481,Z481⟩,Z1378,(R Z2376 u126 126),Z3322⟩,⟨⟨(R Z651 u69 69),Z4125,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1723,(R Z2567 u58 58),Z3609⟩,⟨(R u65 Z847 65),(R u37 (R u7 Z1973 7) 37),Z2768,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3877,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z903 84),(R u57 Z2070 57),Z2833⟩,⟨⟨(R u71 Z369 71),Z3970,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1172 71),Z2250,(R u60 (R Z3076 u58 58) 60)⟩,⟨⟨Z525,Z4061,Z525,Z525⟩,(R u94 Z1475 94),Z2430,Z3388⟩,⟨⟨(R u7 Z719 7),Z4149,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1821,Z2641,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3908,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z948 84),(R Z2140 u58 58),Z2888⟩,⟨⟨Z440,Z4007,Z440,Z440⟩,(R u121 Z1274 121),(R u101 Z2307 101),Z3211⟩,⟨⟨Z571,Z4094,Z571,Z571⟩,(R Z1578 u32 32),Z2479,Z3471⟩,⟨Z769,(R u37 (R Z1888 u5 5) 37),(R u84 Z2677 84),Z3752⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3929,(R Z189 u100 100),(R Z189 u100 100)⟩,(R (R (R u84 Z1022 84) u88 88) u92 92),Z2185,(R u57 Z2927 57)⟩,⟨⟨Z460,Z4025,Z460,Z460⟩,Z1341,Z2346,(R u64 Z3266 64)⟩,⟨⟨Z602,(R Z4113 u100 100),Z602,Z602⟩,(R u96 (R u94 Z1635 94) 96),(R u121 Z2525 121),Z3570⟩,⟨(R u96 Z803 96),(R u101 Z1932 101),(R u101 Z2740 101),Z3787⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3949,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1095,(R u60 Z2226 60),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z486,Z4043,Z486,Z486⟩,(R Z1388 u92 92),(R Z2381 u126 126),Z3328⟩,⟨⟨Z661,Z4131,Z661,Z661⟩,Z1728,(R Z2588 u122 122),Z3632⟩,⟨Z859,(R u101 (R u71 Z1999 71) 101),Z2773,Z3840⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446896 ok2446896)
