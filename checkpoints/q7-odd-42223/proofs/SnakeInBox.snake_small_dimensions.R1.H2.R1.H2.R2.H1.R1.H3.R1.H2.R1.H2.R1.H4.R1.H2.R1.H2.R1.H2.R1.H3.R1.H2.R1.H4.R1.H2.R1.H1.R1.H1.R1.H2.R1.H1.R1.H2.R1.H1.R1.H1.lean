import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2446302 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 116559507521576) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 92919941079177) (lf 136904298930389) (lf 2056315)) (node (node (lf 1433745) (lf 131955623329876) (lf 1433745) (lf 1433745)) (lf 1466515) (lf 140202833862815) (lf 3490067)) (node (lf 7895918115861830975622) (lf 6778691653) (lf 61029808136231) (lf 3375445)) (node (lf 53328528744465) (lf 53331750395921) (lf 62129856929839) (lf 3375485))) (node (node (node (lf 78582687194285503361908741) (lf 131953610063926) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 15704899755) (lf 104576584825608357357961242) (lf 1711438235333132380)) (node (node (lf 14027071633) (lf 16644866148) (lf 14027071633) (lf 14027071633)) (lf 11437260579666835849238) (lf 123710025212113) (lf 3522847)) (node (lf 119307280490633) (lf 5436399685) (lf 136905372803303) (lf 3244383)) (node (lf 8338730055520019054755) (lf 6107619411) (lf 140203773452463) (lf 10200743943))) (node (node (node (lf 1122439) (lf 14228676692) (lf 1122439) (lf 1122439)) (lf 11879702695) (lf 761947) (lf 140204511707326)) (node (lf 1677893637) (lf 1564735) (lf 7181475939) (lf 3359031)) (node (lf 6241345549) (lf 1794243) (lf 109412288176133265261609002) (lf 3359079)) (node (lf 1026913085091496068) (lf 121510599237843) (lf 132507192107217) (lf 15033171975))) (node (node (node (lf 92919001391241) (lf 14362992726) (lf 92919001391241) (lf 92919001391241)) (lf 11879702697) (lf 123160135106764) (lf 3449251)) (node (lf 47830836387863) (lf 1144019320927797406) (lf 1603336999258325028) (lf 3547567)) (node (lf 86441664369572614550798358) (lf 15906611405) (lf 7584194661) (lf 3408241)) (node (lf 127005875314855) (lf 1540278906820018198) (lf 811091) (lf 10201194520)))) (node (node (node (node (lf 1597573) (lf 126455112319016) (lf 1597573) (lf 1597573)) (lf 128104447402121) (lf 1117015867454570708) (lf 1007675)) (node (node (lf 927837191354318982) (lf 125358687682646) (lf 927837191354318982) (lf 927837191354318982)) (lf 1466517) (lf 8265145767599913156766) (lf 3326231)) (node (lf 13745439023113) (lf 55530505150469) (lf 1612349146650951718) (lf 3490133)) (node (lf 10805780625) (lf 62128917192721) (lf 69826438324327) (lf 3473789))) (node (node (node (lf 10000375941) (lf 1597498) (lf 10000375941) (lf 10000375941)) (lf 1351139265060618276) (lf 14832853147) (lf 70927023726687)) (node (node (lf 1543675923) (lf 16644964464) (lf 1543675923) (lf 1543675923)) (lf 855784546461073558) (lf 123710025113761) (lf 3309863)) (node (lf 972861642219094152) (lf 180325276237832) (lf 132506789388457) (lf 3440993)) (node (lf 6778298403) (lf 14430150867) (lf 1974385) (lf 12214919222))) (node (node (node (lf 1122313) (lf 15033983072) (lf 1122313) (lf 1122313)) (lf 12819226791) (lf 6510321741) (lf 8658083953)) (node (lf 10268876947) (lf 69823216705583) (lf 106993846205060452603936802) (lf 3506487)) (node (lf 1279072873855795220) (lf 1679437) (lf 15906726059) (lf 3506535)) (node (lf 30239724216359) (lf 117112149942421) (lf 132507057856721) (lf 15435874311))) (node (node (node (lf 1155085) (lf 15302516836) (lf 1155085) (lf 1155085)) (lf 16174686377) (lf 69825498701911) (lf 3547567)) (node (lf 84023517438318590189256710) (lf 565315) (lf 128108474425541) (lf 3424585)) (node (lf 14966579355) (lf 663631) (lf 893029) (lf 3506545)) (node (lf 127005875364007) (lf 122610110881943) (lf 2056419) (lf 123155503644696)))) (node (node (node (node (lf 1597587) (lf 12214288438) (lf 1597587) (lf 1597587)) (lf 1044928033423917192) (lf 1117015867454554264) (lf 8255266875)) (node (node (lf 3288473609) (lf 139652339056726) (lf 3288473609) (lf 3288473609)) (lf 34638441930791) (lf 53332690051153) (lf 3473689)) (node (lf 10330428900450345598984) (lf 125907840311429) (lf 1071984270166999238) (lf 3424599)) (node (lf 1008894837821472912) (lf 132505178579089) (lf 110621361574202983892762670) (lf 3383707))) (node (node (node (lf 13221666949) (lf 14362001466) (lf 13221666949) (lf 13221666949)) (lf 7449485359) (lf 14698569883) (lf 14093889002893577404510)) (node (lf 10134659219) (lf 104465886920854) (lf 123709622460577) (lf 3457321)) (node (lf 3959676955) (lf 876623) (lf 1080992019110461608) (lf 3539297)) (node (lf 6778298373) (lf 14430134419) (lf 70926083956785) (lf 1597575))) (node (node (node (lf 22541666230281) (lf 16107044931) (lf 22541666230281) (lf 22541666230281)) (lf 1450033) (lf 761941) (lf 1729453183866896480)) (node (lf 117108257235077) (lf 11732696719070832476190) (lf 15772475619) (lf 3309881)) (node (lf 2214846487) (lf 5167947789) (lf 16846250155) (lf 3457387)) (node (lf 56628540203047) (lf 990910679573217476) (lf 1085498367919587536) (lf 2031623))) (node (node (node (lf 13691363460) (lf 16107823216) (lf 13691363460) (lf 13691363460)) (lf 1466419) (lf 52232909938719) (lf 3162383)) (node (lf 118207768879251) (lf 1614019) (lf 128108474179749) (lf 3195211)) (node (lf 8191210140627843104918) (lf 1712335) (lf 132507057823949) (lf 3424627)) (node (lf 1384489) (lf 999917878962077846) (lf 1859763) (lf 16644243480)))) (node (node (node (node (lf 4630585349) (lf 117659958689846) (lf 4630585349) (lf 4630585349)) (lf 3959808043) (lf 6241869851) (lf 139654822969562)) (node (node (lf 10805715081) (lf 16644833376) (lf 10805715081) (lf 10805715081)) (lf 34638307581975) (lf 12987084341976450695200) (lf 3391773)) (node (lf 88520954929289) (lf 1630279) (lf 1071983720075411622) (lf 3359067)) (node (lf 87650737709102135901454371) (lf 1728595) (lf 140203907735783) (lf 3506559))) (node (node (node (lf 73735) (lf 16107044922) (lf 73735) (lf 73735)) (lf 7449468967) (lf 6510321755) (lf 140204578824415)) (node (lf 1220629) (lf 34638576050203) (lf 1013431976446263456) (lf 3440941)) (node (lf 14631026843) (lf 1794253) (lf 7449960547) (lf 3424613)) (node (lf 11342749829) (lf 1531274456545771540) (lf 111225898279995991998988336) (lf 14227767303))) (node (node (node (lf 79790579942186610048679940) (lf 17047249022) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3288670225) (lf 1008927827197329612) (lf 3260675)) (node (lf 1237015) (lf 17114325167) (lf 59930162520101) (lf 3506491)) (node (lf 6375596059) (lf 15906513101) (lf 7315742821) (lf 3260783)) (node (lf 100616656707747) (lf 990910679573102740) (lf 1085497268139327664) (lf 100065759117336))) (node (node (node (lf 647215) (lf 117661971955796) (lf 647215) (lf 647215)) (lf 3959840803) (lf 140202833862875) (lf 3326223)) (node (lf 100615985488019) (lf 1613893) (lf 1044961022799544484) (lf 3457357)) (node (lf 53328528793625) (lf 1712209) (lf 131957302001868) (lf 3252619)) (node (lf 10920724715757726105608) (lf 119311441764505) (lf 2040040) (lf 11274838056))))) (node (node (node (node (node (lf 1106053) (lf 117659019165736) (lf 1106053) (lf 1106053)) (lf 128104447402149) (lf 123709622493337) (lf 1040507)) (node (node (lf 1302663) (lf 16644735060) (lf 1302663) (lf 1302663)) (lf 12282388643) (lf 140202699612375) (lf 3522835)) (node (lf 7896026205551489900678) (lf 5704818693) (lf 1612349146651181126) (lf 3391829)) (node (lf 10805829785) (lf 7584096337) (lf 69826572574823) (lf 3391869))) (node (node (node (lf 10000343173) (lf 16644489270) (lf 10000343173) (lf 10000343173)) (lf 15704875170) (lf 14967087323) (lf 208915397443676)) (node (node (lf 14027202705) (lf 139653278580836) (lf 14027202705) (lf 14027202705)) (lf 11437260579116744491030) (lf 123710025212065) (lf 3359011)) (node (lf 119307817394313) (lf 4765294601) (lf 132506789404841) (lf 3318163)) (node (lf 1351717) (lf 5839151123) (lf 8855513644349823500462) (lf 10201653272))) (node (node (node (lf 1237127) (lf 14362001475) (lf 1237127) (lf 1237127)) (lf 16040468655) (lf 6510321749) (lf 140204511576254)) (node (lf 5704458261) (lf 34638576148527) (lf 6778806307) (lf 3408183)) (node (lf 6241394709) (lf 1925315) (lf 16040960235) (lf 3408231)) (node (lf 1368103) (lf 119311307530437) (lf 132507192107185) (lf 15033491552))) (node (node (node (lf 684626317392527492) (lf 15033172047) (lf 684626317392527492) (lf 684626317392527492)) (lf 132503030849705) (lf 1826911) (lf 3482023)) (node (lf 47832447000599) (lf 1564849) (lf 13134568224772871192612) (lf 3227973)) (node (lf 10805829783) (lf 14832738445) (lf 7584194637) (lf 3441009)) (node (lf 100617059360931) (lf 1540282755446259734) (lf 811059) (lf 13892780056)))) (node (node (node (node (lf 1204359) (lf 131952670539816) (lf 1204359) (lf 1204359)) (lf 128104984289445) (lf 1008925627905638552) (lf 8523833451)) (node (node (lf 1187857) (lf 126458199326806) (lf 1187857) (lf 1187857)) (lf 1351829) (lf 9371954918371161129118) (lf 3375385)) (node (lf 10330320810210796666888) (lf 55531042021381) (lf 131407277777095) (lf 3539285)) (node (lf 123705863905425) (lf 101553901350691461298487312) (lf 61030076833839) (lf 3506557))) (node (node (node (lf 11074117765) (lf 647226) (lf 11074117765) (lf 11074117765)) (lf 1351139264657915916) (lf 14967070931) (lf 70927023726655)) (node (node (lf 5570207763) (lf 139654083887216) (lf 5570207763) (lf 5570207763)) (lf 104465887019174) (lf 123709890961617) (lf 3375401)) (node (lf 972865490711134344) (lf 180325276221448) (lf 136904835899561) (lf 3473761)) (node (lf 2751766533) (lf 14698586323) (lf 62129856946257) (lf 475143))) (node (node (node (lf 22541666164741) (lf 15301640259) (lf 22541666164741) (lf 22541666164741)) (lf 16040452263) (lf 794717) (lf 8658083937)) (node (lf 117108257235091) (lf 69823216705567) (lf 15504023779) (lf 3522871)) (node (lf 1279072873855795212) (lf 5436448837) (lf 16040943843) (lf 3539303)) (node (lf 56628003282983) (lf 121510599237781) (lf 132507057856689) (lf 15436144742))) (node (node (node (lf 139277) (lf 15435874383) (lf 139277) (lf 139277)) (lf 132503030800529) (lf 53332690001951) (lf 3178761)) (node (lf 84023517546408279781031942) (lf 581699) (lf 128108474425509) (lf 3457353)) (node (lf 12819095703) (lf 647239) (lf 7315693645) (lf 3539313)) (node (lf 6715398561535624495238) (lf 999917878962176198) (lf 2056403) (lf 125354526933016)))) (node (node (node (node (lf 1597603) (lf 13087719478) (lf 1597603) (lf 1597603)) (lf 1044931881915957384) (lf 1794139) (lf 8255135803)) (node (node (lf 5435957257) (lf 125359358771296) (lf 5435957257) (lf 5435957257)) (lf 34638441930775) (lf 70925010329693) (lf 3490073)) (node (lf 10330428900450345582600) (lf 125908377182341) (lf 1071984270166999206) (lf 3473751)) (node (lf 1335331) (lf 132506252353681) (lf 132507192090855) (lf 3408255))) (node (node (node (lf 13221798021) (lf 15033172026) (lf 13221798021) (lf 13221798021)) (lf 3154468903) (lf 16846119067) (lf 14093889002893577404478)) (node (lf 12013723795) (lf 31339772715033) (lf 1013431976714764496) (lf 3506473)) (node (lf 3959644179) (lf 12175328519692063703106) (lf 1117020816129425576) (lf 3342691)) (node (lf 11342749859) (lf 14698569875) (lf 13577380161132323242064) (lf 1695751))) (node (node (node (lf 1677860873) (lf 16107724912) (lf 1677860873) (lf 1677860873)) (lf 3288719401) (lf 761933) (lf 3195139)) (node (lf 14295441557) (lf 12819292335) (lf 15504007331) (lf 3359035)) (node (lf 4228128799) (lf 100344827939109294114897932) (lf 1941613) (lf 3539307)) (node (lf 88858040197222780681601030) (lf 990910679573217428) (lf 1085498367919587504) (lf 2031751))) (node (node (node (lf 647185) (lf 2031695) (lf 647185) (lf 647185)) (lf 3959873587) (lf 69825364418591) (lf 3211535)) (node (lf 100615985504407) (lf 1630403) (lf 130307497435301) (lf 3244363)) (node (lf 1318945) (lf 1695943) (lf 131957302051044) (lf 3473779)) (node (lf 22542605918217) (lf 999917328870719638) (lf 1728691) (lf 139648178307096)))) (node (node (node (node (lf 4630618117) (lf 123157516910646) (lf 4630618117) (lf 4630618117)) (lf 3959775267) (lf 8255168603) (lf 1711438235333132380)) (node (node (lf 11879456905) (lf 139653010145376) (lf 11879456905) (lf 11879456905)) (lf 11437260579666835947558) (lf 12987084341976450596896) (lf 3522845)) (node (lf 119307817394327) (lf 6912925767) (lf 132506789404901) (lf 3391835)) (node (lf 11208532131) (lf 5839167571) (lf 132507192058031) (lf 3539327))) (node (node (node (lf 188423) (lf 2031674) (lf 188423) (lf 188423)) (lf 7449600047) (lf 6510321755) (lf 140204578693311)) (node (lf 1677893651) (lf 11585104751532957909034) (lf 1013430876934635680) (lf 3457325)) (node (lf 2214813717) (lf 1925325) (lf 8255299691) (lf 3457381)) (node (lf 15369314469) (lf 1531270608053633044) (lf 13577380161132323012656) (lf 14228185172))) (node (node (node (lf 84122371432581) (lf 14227767375) (lf 84122371432581) (lf 84122371432581)) (lf 7583703081) (lf 123160135155924) (lf 3293443)) (node (lf 30238247673875) (lf 17114325151) (lf 59930162274341) (lf 3522875)) (node (lf 4228112407) (lf 14832738501) (lf 7315742821) (lf 3285391)) (node (lf 127004935774371) (lf 1761367) (lf 1007715) (lf 10201022488))) (node (node (node (lf 9961593105864873607174) (lf 123159530176596) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3959840787) (lf 123710025195679) (lf 3490065)) (node (lf 118209782145171) (lf 5704884293) (lf 1062975421309026468) (lf 3490125)) (node (lf 2214797329) (lf 6510223437) (lf 1957999) (lf 3449251)) (node (lf 10920724719606218145800) (lf 136904298930391) (lf 2040024) (lf 13087604776))))) (node (node (node (node (node (lf 1204357) (lf 123156577386536) (lf 1204357) (lf 1204357)) (lf 97318121824393) (lf 136903762026649) (lf 1007723)) (node (node (lf 1433735) (lf 139652204838996) (lf 1433735) (lf 1433735)) (lf 12282388627) (lf 140202699612319) (lf 3211543)) (node (lf 7896026205551422750854) (lf 6778560517) (lf 1612349146651181094) (lf 3424597)) (node (lf 123705863954585) (lf 6510223377) (lf 62129856897071) (lf 3416479))) (node (node (node (lf 11074084997) (lf 139650191573046) (lf 11074084997) (lf 11074084997)) (lf 3288686629) (lf 14832853203) (lf 208915800096860)) (node (node (lf 7674638256168252833928) (lf 131956831289446) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 105015642841239) (lf 123710025179345) (lf 3391779)) (node (lf 720660063086346376) (lf 180325276237892) (lf 136904835915945) (lf 3375457)) (node (lf 2751766563) (lf 6107586579) (lf 9372026984762365821102) (lf 11274616839))) (node (node (node (lf 1368199) (lf 14362894422) (lf 1368199) (lf 1368199)) (lf 12819226795) (lf 6510321749) (lf 140203706269886)) (node (lf 46730922074117) (lf 34638576148511) (lf 7181492323) (lf 3424567)) (node (lf 6241394701) (lf 1925339) (lf 15906726115) (lf 3424615)) (node (lf 30239321546787) (lf 119311307530389) (lf 132507192074449) (lf 15301640199))) (node (node (node (lf 756683911430455428) (lf 15034081376) (lf 756683911430455428) (lf 756683911430455428)) (lf 16174686383) (lf 53332690034775) (lf 3514795)) (node (lf 47832446984211) (lf 1564833) (lf 1603340847750348836) (lf 3375433)) (node (lf 12819112095) (lf 15906480269) (lf 925805) (lf 3457393)) (node (lf 127005338427555) (lf 119311441748119) (lf 679987) (lf 116558433779736)))) (node (node (node (node (lf 1335431) (lf 16644374568) (lf 1335431) (lf 1335431)) (lf 792726454291169416) (lf 1117012018962530456) (lf 8523833435)) (node (node (lf 5435957261) (lf 131955757547606) (lf 5435957261) (lf 5435957261)) (lf 11946721428) (lf 9371950412022486253726) (lf 3408153)) (node (lf 10330428900450345598996) (lf 97926681115943859833552900) (lf 131407277777063) (lf 3359063)) (node (lf 15100813465) (lf 132506252353741) (lf 69826438291503) (lf 3539325))) (node (node (node (lf 13221601413) (lf 1695802) (lf 13221601413) (lf 13221601413)) (lf 1351139265060569100) (lf 16846151899) (lf 70927023595583)) (node (node (lf 5570256915) (lf 17047683198) (lf 5570256915) (lf 5570256915)) (lf 104465887019158) (lf 123709890961569) (lf 3408169)) (node (lf 972865490711117960) (lf 647245) (lf 136905372803241) (lf 3490145)) (node (lf 6778331173) (lf 14295916691) (lf 70926084202577) (lf 1105978))) (node (node (node (lf 1677795333) (lf 15302418532) (lf 1677795333) (lf 1677795333)) (lf 16040583343) (lf 6241820749) (lf 70927023743073)) (node (lf 14295408787) (lf 69823216672815) (lf 15772459235) (lf 3227961)) (node (lf 1279072873855746060) (lf 6241787981) (lf 16846282987) (lf 3359083)) (node (lf 56628540153895) (lf 119311307415701) (lf 132507057660081) (lf 16107044871))) (node (node (node (lf 106501) (lf 15436734566) (lf 106501) (lf 106501)) (lf 16174686353) (lf 69825498701855) (lf 3227913)) (node (lf 87421443301523) (lf 680003) (lf 125909316706469) (lf 3490121)) (node (lf 14966579351) (lf 778319) (lf 893005) (lf 3359091)) (node (lf 8486285992611741450374) (lf 999917878962176150) (lf 2056371) (lf 126454038577176)))) (node (node (node (node (lf 873787397950718084) (lf 13893025846) (lf 873787397950718084) (lf 873787397950718084)) (lf 1044931881915941000) (lf 6376104027) (lf 17114816747)) (node (node (lf 5436088337) (lf 126458870415456) (lf 5436088337) (lf 5436088337)) (lf 31339772698647) (lf 70925010329681) (lf 3522841)) (node (lf 88520954929301) (lf 954875284410613892) (lf 1044962122311188646) (lf 3490135)) (node (lf 2886000675) (lf 1008921229322190992) (lf 140203907735787) (lf 3441023))) (node (node (node (lf 7231862348606289805445) (lf 15301640250) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7449468971) (lf 1810525) (lf 14093889002893577273406)) (node (lf 14161207443) (lf 171527639580696) (lf 1013431976714764448) (lf 3522857)) (node (lf 6107389979) (lf 1695949) (lf 1117024664621465768) (lf 3375461)) (node (lf 125905424130211) (lf 1744981) (lf 13577380161132323242032) (lf 1105999))) (node (node (node (lf 2751602697) (lf 2031683) (lf 2751602697) (lf 2751602697)) (lf 7583703087) (lf 123709890978005) (lf 3227907)) (node (lf 14295408773) (lf 12819292319) (lf 15772442787) (lf 3391803)) (node (lf 6375612447) (lf 14027432133) (lf 7584194667) (lf 3211631)) (node (lf 88859811084653856798556166) (lf 972894631594852500) (lf 1085498367919390896) (lf 17046757502))) (node (node (node (lf 385055) (lf 2031823) (lf 385055) (lf 385055)) (lf 3691405347) (lf 105785658228184424664121374) (lf 3244303)) (node (lf 118208171548823) (lf 1728707) (lf 1062977070778040516) (lf 3342667)) (node (lf 2214846489) (lf 1827023) (lf 131957302051020) (lf 3506547)) (node (lf 10920724719606218145828) (lf 123709622509781) (lf 137454121795762) (lf 100066832859176)))) (node (node (node (node (lf 2483200005) (lf 125356540198966) (lf 2483200005) (lf 2483200005)) (lf 7181131819) (lf 6376087579) (lf 208915800211564)) (node (node (lf 14026940553) (lf 126459138850916) (lf 14026940553) (lf 14026940553)) (lf 11437260579666835947542) (lf 12987084341976316379168) (lf 3440927)) (node (lf 119307280507017) (lf 963883583311200390) (lf 136904835916005) (lf 3490139)) (node (lf 12013854883) (lf 6107603027) (lf 140203907735727) (lf 3211649))) (node (node (node (lf 319495) (lf 17046683706) (lf 319495) (lf 319495)) (lf 91277957943850287122169894) (lf 6241869909) (lf 140203773386943)) (node (lf 46730922074131) (lf 11585104751532957909018) (lf 1859683) (lf 3522861)) (node (lf 2214813709) (lf 1794255) (lf 7449960491) (lf 3506533)) (node (lf 125905424130181) (lf 12544200348022960848916) (lf 13577380161132188794928) (lf 14362001415))) (node (node (node (lf 92918464454789) (lf 14228774996) (lf 92918464454789) (lf 92918464454789)) (lf 7583703057) (lf 123160135155916) (lf 3326211)) (node (lf 47830433718291) (lf 140200551833775) (lf 1603340847750594628) (lf 3277119)) (node (lf 6375596055) (lf 15906480325) (lf 893035) (lf 3342703)) (node (lf 100617059377319) (lf 1540282755446358086) (lf 1007699) (lf 10201096216))) (node (node (node (lf 1187975) (lf 125358553464916) (lf 1187975) (lf 1187975)) (lf 1499315) (lf 140202833862871) (lf 3358995)) (node (lf 118209782210711) (lf 6778626117) (lf 1062977070777794724) (lf 3178833)) (node (lf 6509830169) (lf 7583965261) (lf 62129856929895) (lf 3187075)) (node (lf 10920724719606218129416) (lf 123709622509721) (lf 16712007896) (lf 11274936360))))) (node (node (node (node (node (lf 1335429) (lf 125355600674856) (lf 1335429) (lf 1335429)) (lf 128104984289447) (lf 136904298930329) (lf 1007707)) (node (node (lf 1433759) (lf 123159664394326) (lf 1433759) (lf 1433759)) (lf 1466533) (lf 140202699579551) (lf 3277079)) (node (lf 1253401) (lf 55531042086981) (lf 1612345298024710182) (lf 3473749)) (node (lf 15100813471) (lf 7583965201) (lf 69826572574767) (lf 3441021))) (node (node (node (lf 13221568645) (lf 548922) (lf 13221568645) (lf 13221568645)) (lf 7315267621) (lf 16846135515) (lf 2089087)) (node (node (lf 1204243) (lf 16644882534) (lf 1204243) (lf 1204243)) (lf 105015642742935) (lf 123710025179297) (lf 3227943)) (node (lf 972865490711134356) (lf 180324605132808) (lf 136905372803301) (lf 3408225)) (node (lf 55528088969251) (lf 102157552558725185994768402) (lf 9372022478413690945710) (lf 11275395112))) (node (node (node (lf 1630343) (lf 15033172035) (lf 1630343) (lf 1630343)) (lf 16040452267) (lf 6510321741) (lf 1148555359906676926)) (node (lf 5704425477) (lf 69823216705591) (lf 6913024035) (lf 3473719)) (node (lf 6241296397) (lf 1053962173398220994) (lf 16846266603) (lf 3457383)) (node (lf 56627600613411) (lf 121510330785941) (lf 132507192074417) (lf 15301927012))) (node (node (node (lf 756688309476966532) (lf 15301640271) (lf 756688309476966532) (lf 756688309476966532)) (lf 11879653521) (lf 69825498701915) (lf 3522821)) (node (lf 47832447049751) (lf 12752126112) (lf 130307766132963) (lf 3408201)) (node (lf 14966595743) (lf 1695823) (lf 7315693645) (lf 3482023)) (node (lf 127005875298467) (lf 122610110881991) (lf 1666398938913718322) (lf 117657945423896)))) (node (node (node (node (lf 1335443) (lf 139649252048936) (lf 1335443) (lf 1335443)) (lf 1044931881915957412) (lf 1117015867454570648) (lf 8523833403)) (node (node (lf 2214731785) (lf 16644751446) (lf 2214731785) (lf 2214731785)) (lf 1499191) (lf 1843297) (lf 3424537)) (node (lf 10330428896601853558792) (lf 125908377247941) (lf 128108608413863) (lf 3408215)) (node (lf 15100813457) (lf 123709085556881) (lf 110620845065368920025317422) (lf 3359103))) (node (node (node (lf 11074183301) (lf 14227767354) (lf 11074183301) (lf 11074183301)) (lf 3288719399) (lf 14967070875) (lf 69826438225983)) (node (lf 82814444134824463330082835) (lf 100617260679318) (lf 123709890896033) (lf 3424553)) (node (lf 1269787) (lf 745551) (lf 1117024664621465828) (lf 3514795)) (node (lf 55528088969221) (lf 14698602707) (lf 70926084202545) (lf 1105987))) (node (node (node (lf 2751537157) (lf 15435874371) (lf 2751537157) (lf 2751537157)) (lf 8781505959783715651750) (lf 6241820749) (lf 8657969249)) (node (lf 10268876933) (lf 69823216672799) (lf 15369789603) (lf 3277113)) (node (lf 1302559) (lf 6241755205) (lf 16040943787) (lf 3441003)) (node (lf 56628540137507) (lf 121510330671253) (lf 132506789224625) (lf 16107233392))) (node (node (node (lf 630797) (lf 16107044943) (lf 630797) (lf 630797)) (lf 1080961229026295952) (lf 69825364451415) (lf 3293449)) (node (lf 100615582834835) (lf 811075) (lf 130307766132901) (lf 3539273)) (node (lf 14966841503) (lf 909391) (lf 132507057873125) (lf 3391859)) (node (lf 8486322024707295297670) (lf 972895731106496662) (lf 1859795) (lf 131951596797976)))) (node (node (node (node (lf 1089541) (lf 116560447045686) (lf 1089541) (lf 1089541)) (lf 1400875) (lf 6241869907) (lf 17114816731)) (node (node (lf 82209907429036952849055752) (lf 131956428636256) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 30239992635415) (lf 12987084341976450695248) (lf 3375389)) (node (lf 119307280507029) (lf 1026932878448541828) (lf 1071984270166769830) (lf 3539287)) (node (lf 6644129827) (lf 1080978823360118928) (lf 132507192090799) (lf 3473791))) (node (node (node (lf 1105927) (lf 15435874362) (lf 1105927) (lf 1105927)) (lf 4228243495) (lf 53332555817045) (lf 14093889002892771967038)) (node (lf 7748434236364146507923) (lf 171527639466008) (lf 1013431976714698912) (lf 3391789)) (node (lf 120407194820755) (lf 1679555) (lf 1925227) (lf 3391845)) (node (lf 15369281699) (lf 1531274456545771588) (lf 13577312605488510795824) (lf 1695879))) (node (node (node (lf 2751668233) (lf 2031811) (lf 2751668233) (lf 2751668233)) (lf 62125695688745) (lf 123709890928845) (lf 3252619)) (node (lf 954846693886673028) (lf 17114325175) (lf 1876069) (lf 3440955)) (node (lf 2080595991) (lf 14832771277) (lf 7584194667) (lf 3244399)) (node (lf 96218610196643) (lf 990909030104334484) (lf 1085498367650955440) (lf 92369177608216))) (node (node (node (lf 647199) (lf 17047347326) (lf 647199) (lf 647199)) (lf 3691405331) (lf 123710025195735) (lf 3260687)) (node (lf 118209782161559) (lf 1859779) (lf 1062977070778040484) (lf 3440973)) (node (lf 6509830175) (lf 1958095) (lf 130307833233612) (lf 3539315)) (node (lf 10920688686960707141640) (lf 136903762043093) (lf 16712007896) (lf 11274764328)))) (node (node (node (node (lf 4630683653) (lf 126456051843126) (lf 4630683653) (lf 4630683653)) (lf 129204361715875) (lf 6107586587) (lf 208915800211548)) (node (node (lf 11879587985) (lf 131956697071716) (lf 11879587985) (lf 11879587985)) (lf 11437233557518980268054) (lf 123710025212121) (lf 3473695)) (node (lf 88520954912905) (lf 1035941177349128326) (lf 128108608659625) (lf 3211615)) (node (lf 15235080355) (lf 5704933395) (lf 140203773485287) (lf 3244417))) (node (node (node (lf 581639) (lf 14227767363) (lf 581639) (lf 581639)) (lf 11879702699) (lf 6241869909) (lf 140204511707358)) (node (lf 5704425491) (lf 11585104749883086422042) (lf 6913040483) (lf 3522863)) (node (lf 1812111373) (lf 1925327) (lf 7181459499) (lf 3539301)) (node (lf 15369281669) (lf 1531274456545656852) (lf 132507192107241) (lf 14362402902))) (node (node (node (lf 92919001325701) (lf 14362001487) (lf 92919001325701) (lf 92919001325701)) (lf 62125695639569) (lf 121510666338508) (lf 3350935)) (node (lf 30238650343447) (lf 140200551833759) (lf 1603340847750594596) (lf 3350935)) (node (lf 6375858207) (lf 13758931085) (lf 7584194661) (lf 3375473)) (node (lf 127005338443943) (lf 1540282755446358038) (lf 1007667) (lf 13087473688))) (node (node (node (lf 1302673) (lf 126458065109076) (lf 1302673) (lf 1302673)) (lf 1466531) (lf 123710025162911) (lf 3391763)) (node (lf 6715326495144419672198) (lf 5167947781) (lf 1892455) (lf 3277139)) (node (lf 6509830161) (lf 62128917192781) (lf 69826572574827) (lf 3219847)) (node (lf 97318121824421) (lf 136903762043033) (lf 16712007896) (lf 13892911144))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10ee21d84650931 0xdfc457c4490939 0x22ce07183e09163 0x20bc45ac301076d) (w 0x78410948b7906a 0x1b0414e48b98a46 0x8540cd81ee9177 0xd1422f48bd8426)) (q (w 0x1de437948bf8aee 0x230600083330caa 0x1cea461c7850e05 0x195c32a48c58ece) (w 0x1dfc33946578002 0x231e000807b0ca6 0x52403681330262 0x14b42fc48c9829a))) (q (q (w 0x1400781c09197 0x85404e85d8919b 0x1b02467c52904d6 0x1e443a048d18f22) (w 0x17ea46ac73511a7 0x1e143c148d7880a 0x1996332870891b3 0x9a404480611179)) (q (w 0x112c24c470985b6 0x1ec32f8678917b 0x19e621a861a8cbf 0x1c2246dc76d0bcd) (w 0x114430f470985ae 0x237e3c8878091bb 0x1db62f3861f0eda 0xfaa470c7850d19)))) (q (q (q (w 0x1dec38848e38752 0x1b12473c79511cb 0x23a63ca86c58ef6 0xab2475c4690931) (w 0x1e443c748ed84fa 0x1b2e33486ca8f1f 0x1d7a3a2c77b0e89 0x23643b048ef8f1e)) (q (w 0x23ce1d483ee91e3 0x1e0c47ac7850e4d 0x1cb247bc4990f07 0x14742fc472d8e5e) (w 0x17bc1e184f891f3 0xabc0b581008787 0x1dfc37848fb8556 0x23f603d83330ce6))) (q (q (w 0x1b0636087910d15 0x1d7a47fc2c70c69 0xfdc2fd49018f22 0x241646886aa9207) (w 0x1c92483c5f109f1 0x14ac2ff49098f1e 0x243628e85f69217 0x84a487c2690bad)) (q (w 0x1eb400a491184d2 0x1dec39c48299052 0x8b427186b90e73 0x244e1d680b68d73) (w 0x24563dd885d0111 0x1c0a420c8410029 0x33448948f591ea 0x1ade3c286b6922f))))) (q (q (q (q (w 0xeea48cc445077d 0x1984394491b8736 0x24761d583d28cc3 0x1d8439bc7850e6d) (w 0x247e2de84e50ec3 0x1aea490c2610111 0x1a6a35dc7890ece 0x594044469b8cd2)) (q (w 0x2496397878a9247 0x249e0ec82830551 0x774494c2d30561 0x1cec3b387069257) (w 0x24be16b8640925b 0x24c60c684070255 0x832499c4bf09c1 0xa0c157493583ae))) (q (q (w 0x1d9c3c4493783b2 0x8b435d861c9273 0x24ee304861e8d77 0x187249ec8d50a0d) (w 0xab249fc6030ad2 0x1e1434c494185be 0x250e26584f48d33 0x1d024a2c1dd0111)) (q (w 0x110c24e47419202 0x66c10a49018c9e 0x252613489478426 0x252e16c82db0111) (w 0x18d44a6c78f0f01 0x25462348634929f 0xcca4a9c1bb0519 0x133c27b49558de2)))) (q (q (q (w 0x25662c185b292af 0xa724adc2690429 0x1dec382495d858e 0x18d24afc7870e0b) (w 0x183c15d49618bbe 0xc9c049832492c7 0x259e301861c92cb 0x194a4b4c3890b79)) (q (w 0x12fc26f496b8efe 0x27c121808892db 0x9b41328088813f 0x25c62f4864092df) (w 0x2224b9c0d107a9 0x237c369497584c6 0x25de079808891bf 0x25e62c984d10a21))) (q (q (w 0x25ee0de831309f1 0x8424bec30f07a1 0x1b724bfc52b037a 0xb9a36ec6770eb6) (w 0x1c324c0c18904ce 0x149c2fc470d8f22 0x26160e681f89307 0xc524c3c1cd03e9)) (q (w 0x253c30e43c98792 0x253e3048649058e 0xaba4c4c1cd0535 0xe0c194498b81ee) (w 0xd740138314931b 0x6f410884f709f2 0x176c26f498f92f6 0x1cbc34949918c46)))))) (q (q (q (q (q (w 0x26560ec82aa9327 0x176208cc1190419 0x147c27b499784d2 0x266e20385fa9333) (w 0x5f44cec0570225 0x26861ff85fa933f 0xefa4d1c0f70559 0xc0448d49a58602)) (q (w 0x26a622289a4934f 0xfba4d5c30109c9 0x12fc26e49ad81ee 0x26c639b86ac935f) (w 0x1a42381c8e10e05 0xcca470c6b10ece 0x3ec15746f38de6 0x267e061899e9367))) (q (q (w 0x13ea4dac51b09ed 0x1dec35749b786be 0x26e60f082aa8d5f 0x2da11fc23f0441) (w 0x26f614589bb81e2 0x140a331c6630d61 0x26fe18d86b1897e 0x1a52339c67300f5)) (q (w 0x1dec34746698cd2 0x1a4e49286928d1f 0x186c34ac9390e75 0x24960be849c8e77) (w 0x1a5426e49398706 0x270e18d85069383 0x228a4e2c52b09f1 0x38c14e49c78abe)))) (q (q (q (w 0x272e0ec88fa9393 0x18744e6c8f10b79 0x14ac4e388aa939f 0xfec2fd49c78a5a) (w 0x274e4af83b893a3 0xc044d749d58c46 0x275e0e182ae935f 0x276606f80db118d)) (q (w 0x1de432a80bb0001 0x276e03d86750cab 0xee24eec5dd0771 0x131c46049df8886) (w 0x15f446049e1898a 0x141c28181cf13c7 0x13724f2c30313c2 0xe6c18083bb125a))) (q (q (w 0x27a634a84de93cf 0x27ae2ef85e30c46 0xf524f6c7290939 0x14624f7c28d0be6) (w 0x80414649f18bde 0x92449142a98552 0xca2491c2af055a 0x26c426f49f3870a)) (q (w 0xcca4c3c4bf130e 0x112c30f46f58dea 0x18a4fbc60913eb 0x47e04c8023023e) (w 0xfbc1f883af0915 0x1986330871093f3 0xf74388c70d0dc9 0x166428849fb864a))))) (q (q (q (q (w 0x19b63bc866c93fb 0xf824ffc0db021d 0x38c0874a0181b2 0x1b8e3bc86e29407) (w 0x2816301864b0c69 0x281e1d0846507b9 0xb9a504c7ad0111 0xce422d4a0b84d2)) (q (w 0x132c288445b88c2 0x15a42b2889e88c3 0x283e1cd83e0941b 0x292508c2670111) (w 0xb7c0444a1380c2 0x7842d14a1585ba 0xddc2f6854d0556 0x248250bc6450c86))) (q (q (w 0xb4c044492184ce 0x108c1f54a1985aa 0x15ec3194a1b884a 0x287e06c8124943b) (w 0xab415580f31289 0x288601384f8928b 0xaea511c39b0771 0x180c31a4a25843a)) (q (w 0x20f42348830944f 0x25c44fe4a299066 0x1d6c33b49718b32 0xb4436e807a8cef) (w 0x1b7612b825f05a3 0x28ae19a833d08bd 0x12e2516c6030c3d 0x22ea517c37506e2)))) (q (q (q (w 0x190245dc2c10f22 0xc841ee4a318b3e 0x16642e94a33892e 0x11cc23788fc946b) (w 0x6760ce85f488e7 0x28de1ab83610ba9 0x187a504c82d1411 0x17b41554a3993a6)) (q (w 0x28f62f686429477 0x1d5251fc0fd0559 0xccc2c786f10efe 0x3b41d980b68667) (w 0x197436f87328de3 0x236a264c0010992 0x3ec15647338f22 0x290626781a091b7))) (q (q (w 0x1b6a369c7910da5 0xc0419346db8dc2 0x291602e820c9487 0x20c2329c6530001) (w 0x77c1274a4781c6 0x44b586849493 0x19de33b807a92d7 0x292e1cd80e307bd)) (q (w 0x1412526c2d705cd 0x29462c18a4f897e 0x19a08fc041023d 0xbcc18f40678082) (w 0x169e1bb85a6863f 0x122218ec2f30639 0xdd4246448986ea 0x16961bb85a4891b))))))) (q (q (q (q (q (q (w 0x122a18bc2f1062d 0x1140f7448b86ea 0x7ae02281ea83df 0x7b22d1c3770b45) (w 0x10c08141ed808a 0x3fe02180fe8207 0x402082c0430209 0xdc41ca41018086)) (q (w 0xe5e1b88396872b 0x192031c04100c5 0xbc418a40658082 0x27e1bb809e862b) (w 0x3aa074c03b01d1 0xda41c540eb8076 0xe601c80588717 0x11d202cc2e90619))) (q (q (w 0xdbc2c8430d86da 0x163e1b7858e88eb 0x7521d3c2ed074d 0xf40e941d5807a) (w 0x1646139895c83a7 0x27821e4c2f10791 0xdbc199495d85de 0x263e004898e8667)) (q (w 0x27924ecc03b13b1 0x197400049e185f6 0x196632c80008cbb 0x82000c65b0001) (w 0x19d403d40218cce 0x1ee338807a8cb7 0x2ba04bc67b012d 0x1a0405746678cfe)))) (q (q (q (w 0x19d633e80ae8ce3 0x582057c683015d 0x1a740b0467b8d3e 0x58635081608cfb) (w 0x66233fc6a50331 0x1afc11e41998d46 0x1a0637d8352847b 0xd4a341c6f906a5)) (q (w 0x1bfc1d343538dee 0x1a7638d8420874f 0x108234fc71d0841 0x1d442a044218e32) (w 0x1a8e3a985408d43 0x1502352c74d0a81 0x1dbc2f345418e9e 0x1bde3b885e68d7f))) (q (q (w 0x179a37cc7770bcd 0x1dcc2f346fb8eea 0x19d63c886748bcf 0x10820ccc7910331) (w 0x1e4435244218f22 0x1bae3b386ea8d4b 0x1d9237fc7670e8d 0x1d9c34147198ece)) (q (w 0x1a863b386a08d07 0x1c52376c72f0dd9 0x1cbc04b47158e5e 0x19c63978670812f) (w 0x1a7a340c72f0d01 0x1e1436a469f8e5e 0x199e3c286668dab 0x1a7233fc7850cfd))))) (q (q (q (q (w 0x1e1435f469d8f0a 0x1ba63bd86e88d7f 0x1af237bc77b0ded 0x1b8435a46bd8dc2) (w 0x8637080208d6b 0x582057c6e1015d 0x1b8411e41618dc2 0x1ee3be807a847b)) (q (w 0x2552329c77f0ca5 0x1de435346e18efe 0x1b363bc86cc8d4f 0x196238dc75b0eb1) (w 0x1c8c33746598eb6 0x639180008cdf 0x1972344c6df0d11 0xbdc00a465d8dbe))) (q (q (w 0xbc6178801485ef 0x5219bc3370029 0xd0c00a42f585ea 0xbce17980148687) (w 0x521a0c3410029 0x216400a46df8ff6 0x1c8e42680148e3b 0x52397c8450029)) (q (w 0x215c00a47479026 0x1d3e3ef80148e9b 0x523a8c8490029 0x441a3401590a6) (w 0x2600483468023 0xd1a009c013068d 0xdcc18f43478f62 0xc761b9831c863f)))) (q (q (q (w 0xd1a179c04705e5 0xc41e443478f6e 0x1b7e3d386de8793 0x1c8a38ec7d50e39) (w 0x1efc39747238f8e 0x1d4e3dd88408e5f 0x1d323a3c7a90e8d 0x1e8c3a7474d8fa6)) (q (w 0x1d463e187508e9f 0x1c2200ac7cf0029 0xbc41eb470985b2 0x1d6e2f983d68eb3) (w 0x2923b2c5eb07a9 0xd741eb476780ba 0x32c4dd476f86c2 0x1dce26685f48ee3))) (q (q (w 0x231a3bac5eb07a5 0xa6a3bbc7fd0ff2 0x7f23bcc2730392 0xe1404b477b835a) (w 0x1fc137409780d6 0x13dc1ae83148efb 0x1474265877f89f2 0x7140d281f88f0b)) (q (w 0x1ec612d85bc8f23 0x1ede1c1868f13d9 0x16423ddc303077d 0x27623e1c10f0d82) (w 0x86446347df838a 0x4c008874c8ff7 0x1de616187789027 0x1f7a420c0570f85)))))) (q (q (q (q (q (w 0x87419947df8392 0x21263ef829a908b 0x213600980111051 0x9cc15988490b21) (w 0x1edc4cf4849858e 0x17e23dbc17d088a 0xdfc47e48538a42 0x215e375869086ff)) (q (w 0xee242cc6b50ddd 0x1ac1164955873e 0x12c0fc49bb84b2 0x86c263819893cb) (w 0x27641d2867493db 0x86c10e86f50cae 0x8a4037806d0572 0x197c32d8273045a))) (q (q (w 0xfca15cc2c50586 0x15c0fe43a593e2 0x119c23688fc8ceb 0x204e004881293e3) (w 0x141a426c0091099 0x1ba43b14a53897e 0x295e2c1863294ab 0x29663b4872d0939)) (q (w 0x296e1c2837b13e1 0x247a52ec2430b45 0x247e12d85610706 0x297e31888e707b9) (w 0x35a530c60f14ad 0x29960078a63800e 0x7b2533c60f12a1 0x1cb43b44a698492)))) (q (q (q (w 0x296652c85ba8ed3 0xabc124819b03d9 0x29b6058810094d7 0x29be15582af02d6) (w 0x43a538c5430b45 0xa3415780b901b2 0x7f40fd81a30386 0x6b426f4a7384fa)) (q (w 0x2996532828c94eb 0x29de35a866914e5 0xc0c23780dd12b9 0xf741f0850306fa) (w 0x1c5c3a58329064e 0x160c18d839b0dde 0x1a3446189a494f3 0x29f639f84e094f7))) (q (q (w 0x138453fc7370dcd 0x2a0e1808a81864e 0x30c2228a7b133d 0x2a1628c886c94f7) (w 0x18d2543c133057d 0x10dc1dc4a898596 0x160c3184a8b873a 0x2a3e0b68100951b)) (q (w 0x5f4222838314b1 0x4c00886de94b3 0x15ec2894a918012 0x2a463ff8a909527) (w 0xefc03482f90069 0x161c3194035829a 0x183c2368a8880d3 0xdbc1b686309513))))) (q (q (q (q (w 0x25ae4b580ea952b 0xe7421b84670841 0xe7420a83b8886f 0xe7409a843f0842) (w 0xee41a783ba887f 0x2a5e334899e869f 0x7ea54cc34f0dc1 0x136c0fa4a9b80ae)) (q (w 0x95c2dd85bd0472 0x7d426d85b4953b 0x2a7e12b82370476 0x2a8617a82f70be9) (w 0xd2e1a6834b077d 0x195c33985810de5 0x5fc24e4aa38ca6 0x2a9e0d384de954b))) (q (q (w 0xb3616782cd0ce5 0x44a554c2c10c81 0x275a555c05102f6 0x9640fe4aad81b2) (w 0x2ac617c84fa955f 0xab2559c4630c69 0x2ade13e8ab585ae 0x9f455cc2d70555)) (q (w 0x2af605e88c09577 0x16d255fc2c50539 0x133c27d45818b02 0xa6c3ef829c9583) (w 0x2b0e2be85028fbf 0x219c42587c511f9 0x2a9e2618aa6958b 0x2b1e1b4836f0b65)))) (q (q (q (w 0x2b2617682e9076d 0x125a3a3c2810e8d 0x1872565c36906da 0x15fc3194acd8aca) (w 0x2b461ce83b6959f 0x144a569c2c70c65 0x23f256ac4d303ce 0x1a637082cd00d2)) (q (w 0x2b5e37984c30cad 0x141a2c0c2570b01 0x37c55f4ad98bc2 0x130426e40df84e6) (w 0x5460a8810e957f 0x1afa46ec60911b9 0x163a56dc27b073e 0x165c2ea4add8eaa))) (q (q (w 0x2b7e2608a748b2f 0x2b863c38705076d 0x2b8e3c38705077d 0x17d221bc135086d) (w 0x2b9e1d98ae58502 0x2ba616282c30cb5 0xedc1dd843d1579 0xbac1be81af0bc2)) (q (w 0x2afc26e8ac7007e 0xc9c1958aa709ca 0x1ba438287390e32 0xc0430e87870f12) (w 0x1e1a175c0570abe 0xe0c30d832b0dd2 0x23a44e44abd8886 0x2b1e163827314ce)))))))) (q (q (q (q (q (q (q (w 0x157c02b83011579 0xe0c0be8900957b 0x4c40ba814895d7 0x2bbe29c873295db) (w 0x2bc6140827f0e99 0x2374575c78315d5 0x2bd6375870695e7 0x222a57bc27d0519)) (q (w 0x1b2257cc89513a2 0x96c4e74afb8e2a 0x17841db4afd8aca 0x1c0c0874aff89ba) (w 0x92c0f547038776 0x2c0e28a85111603 0x2762582c56914e9 0xa7c0fd81ab04b2))) (q (q (w 0x15c0e689850f22 0x114457188dc960f 0xbec47e4b098186 0x2b1a545c3bf1516) (w 0x23c42d94b0b8566 0x11a43184b0d8c3a 0x190c30a85a2961f 0x1e2430e4b118c8a)) (q (w 0x2c142b48b13918a 0x16d647885b4962b 0x2aa414d4b1792ce 0xacc0e685050af6) (w 0x18c447785b29553 0x137453f832a8c63 0x157c55e83010bb6 0x2c1a477c38300ae)))) (q (q (q (w 0x9dc3294abd8566 0x15844c3427584ea 0x231a4c3c1ad04b6 0x196a583c0e101ba) (w 0xbc2238c6f308e2 0x11c258cc283050a 0xf841f183a30cae 0xe841d188c088e3)) (q (w 0x2c7613e82ae9637 0x25da56fc55b15bd 0x286415582ad03d2 0x12c060811292ef) (w 0xf4c01883168097 0x2c7e37f86c68227 0x23b2590c16301fd 0x9f457b8a6b94d6))) (q (q (w 0x140c0e389e29647 0x96c52c49e38a0e 0x13fc2984a598b06 0x278e4ae89e2964b) (w 0xc92593c27d0555 0x234c37585030b56 0x279c48d87010e0e 0x16ae18084bf0636)) (q (w 0x21c16d816d1621 0x9ae13589749623 0x25d64e48afb1495 0x1902594c92d09c9) (w 0x238a595c2490496 0x234414d4b2d87ee 0x11444e988dc965f 0x1bdc3c349d38186))))) (q (q (q (q (w 0x2cce30488109663 0x16e631088f10b71 0xf4a310c31305e1 0x118c1f64b358be6) (w 0x132c28a4b3781b2 0xa0413f86209673 0x1caa310c28d13de 0x23840884b3b8dd6)) (q (w 0x17e2470c05703fa 0x1c543a44b3d8a56 0x272e13f89ca967f 0x17ea5a0c3a90be9) (w 0x3544144b438802 0xed445b4b45819a 0x101c3ed4b478736 0x118c1bc81090966))) (q (q (w 0xf841ee8325064e 0x1cd439e870d0dda 0x12fc18089e709ba 0xeda084c31b0736) (w 0x2d2e26e8b49925a 0xe6c0848301086a 0x230c3874109897e 0xe6c1dc83dd169b)) (q (w 0xa7c360810e969f 0x2566326895896a3 0x1e541ee85dd161d 0x140c3a487450e2a) (w 0xc9c0f98506961f 0x1cdc37586ff09c2 0x140a0f9c70f0e26 0x160c4ac87418e82)))) (q (q (q (w 0x2d56231863e96a7 0x140a5abc5250bf1 0x12fc0f94b598636 0x2d6e019831483e7) (w 0x17642e882430b4d 0x149c27a835516bb 0x2d86469850296bf 0x138a5b1c735097e)) (q (w 0x29ec41a4b658bc2 0x17e446585270fee 0xdfe1c4837e96cf 0x140a5b4c0270251) (w 0x9441064b6b8bc2 0x2dbe0d1804916db 0x23f25b8c2fd09b9 0xea41e84b738c1a))) (q (q (w 0x140c46986e496eb 0xe6c1ee4b77864a 0x2dee180882e96f3 0x275a5b9c60b16e5) (w 0x23d41db49d784e2 0x2d6e5ad84f491eb 0x5b45bec0b101fd 0x126a5bfc3ef07d6)) (q (w 0x2cfc1f14b818706 0x7c4f187f69707 0xedc29580a905f6 0x283c50388b713be) (w 0x1b9c38688d31186 0x1eac413882b0dca 0x20bc221839b0636 0x28f651e82ac93c7)))))) (q (q (q (q (q (w 0x27ba5c2c2f909b9 0x239c1f14b8781a6 0x2e2639b8b0491cf 0x28a432588e7144d) (w 0xaac16082d7107a 0xc6c24783db04fa 0x239e0e688110386 0x260c41a88d716f5)) (q (w 0x2dee2af8834944f 0x1ac24dfc583137d 0x19841ee46b18b06 0x186c3c184968cc3) (w 0x2e3618d83289717 0x273a5c7c43507a1 0x149428b4b918abe 0x2e560be88bc9727))) (q (q (w 0x2d4a4acc38312b1 0x20dc25f83830636 0x8425a9c55f0a4a 0x187a5cbc023005e) (w 0x23dc30f4b998f06 0x161c2bf88fc91ef 0x1554302861c9737 0x2e7632489668aab)) (q (w 0x20ca5cfc3e90559 0xefc418844307f6 0x176c30d4ba19236 0x1c14462878709ba) (w 0x110c32788b70e0e 0xc042af84d7076a 0x27364e68624916f 0x28f60b181671479)))) (q (q (q (w 0x14340f6852d0b45 0x12240808645001e 0x185430b82ad0556 0x185c2444ba38bda) (w 0x5b44a04ba58c8a 0x2e9e49786450bda 0x2ea616b896f0b8e 0x1eb45a280cd1395)) (q (w 0x2bdc1018ab8968b 0x20cc5a9883d168a 0x235c48184011062 0x20d42fc85fb04fa) (w 0x30c5d04b45967a 0x1cf433283010bf6 0x157c5a2882f135e 0x2d5c41b8b3d106a))) (q (q (w 0x2eae2218b4696a7 0xffc20388311066 0x1cf43328b530fb6 0x157c5a2882f135e) (w 0x2d5c59e8837106a 0x96c4e64b458bf6 0x110c5a287f716a7 0x235c41783830c9e)) (q (w 0x15942fd84071066 0x288c4e88830975b 0x1e1c1c187051066 0x15942288625139a) (w 0xe0c22589cc975f 0x20bc20088331763 0x2ebe2b285fb175e 0xb5c4768b1114d9))))) (q (q (q (q (w 0x1924419883d13a2 0x2e412d8baf0c9e 0x2d143fb8bad15ee 0x17d2588c8f91072) (w 0x30c05a89d50c02 0x20bc476839b08a2 0x274420082d71062 0x193c3248833107a)) (q (w 0x2eb43ed85fb04fa 0xe0c4e64bb38aca 0x10041eb8833086a 0x30c591882f016a) (w 0x17ec5d98baf0172 0x96c2b28bad0fb6 0x13ac4148b450fee 0x2c440db81bf09e2))) (q (q (w 0x2d641c85f911f2 0x30c17585db13cd 0x27442008831105e 0x1f6c5a287f70bf6) (w 0xaaa175c565175a 0x20f416b892f0a1a 0x2bf2275c6010c06 0xbac4198b118706)) (q (w 0x2752175cb450fee 0x2ebe1cd80c308a2 0x27442008831105e 0x13ac175864f1066) (w 0x9f405a88350a62 0x1f6c5a285fb0bf2 0x2d641c8565175a 0x70c47380d9055d)))) (q (q (q (w 0x141c5c4874285d7 0x12fc13e831b05d6 0x1c1c4628b0485d7 0x20bc0618443134a) (w 0x17ec175883107ee 0x20dc25f88cb0fee 0x260c41a85f90a42 0x2bd45d042eb816a)) (q (w 0xc6c18080c3064e 0x27442008831105e 0x17ec02b82eb1066 0x260c41a88cb0fee) (w 0x17e405a8521106e 0x36455b8a2885d7 0xc6c0f98a0f07ba 0x289c41788310736))) (q (q (w 0x1f6c46b83ff080e 0x1fdc41a883705d6 0x2d446589830a42 0x1c1a05ac5f90bf6) (w 0x2d1c28382eb8dfe 0xc92275c4d7097e 0x260c41c838313c2 0x1bac1f08a0701ca)) (q (w 0x1c04383870d11a6 0x20443d588271056 0xe6c419831b016a 0x11ac23288fc91cf) (w 0x19863308496934b 0x26342c28055134a 0x278618d864f0706 0x13144f089831071))))))) (q (q (q (q (q (q (w 0x1bac37f85070a12 0x7343d588271056 0x20cc18d80b51022 0x1240b9812493c3) (w 0x278c1c1898d1202 0x3642fc89831072 0x2784389872b07c2 0x277c05c83b705f6)) (q (w 0x110c275883511ce 0x2d440881cd0636 0x20cc202882f0736 0x27ea275c5fb080e) (w 0x149c2ff472b8602 0x1c0cd877e91cf 0x243428a8b03080a 0x20e24c6c51d0996))) (q (q (w 0x20bc1cd88b710a6 0x20d420384051066 0x278e29085fe93c3 0x20dc4c689e10bf5) (w 0x1eb41ed831d09d6 0x20c2275c1f1016a 0x13ae3ed84eb1342 0x20c44198bab105d)) (q (w 0x17ec1ff8407080a 0x7ba3d6c5f90a56 0x20e24c6c4cb099e 0x2786296852b16f6) (w 0x26ba513c52d0bfd 0x1eb441b8835125a 0x1594292852b105e 0x232c41c85f911ae)))) (q (q (q (w 0x18942f089c08f5b 0x137453f8324925b 0x13ac3d687f69383 0x236430e44eb8fb6) (w 0x11f41fd83f08f5b 0x29fe13a829e9453 0x29562de8a550655 0x194a57ac43d11f9)) (q (w 0x13725a2c0bd018a 0xc6c5074b478e6e 0x69c4604b7b81c6 0x108c24541a78ab2) (w 0x23cc5bf816d07a6 0x15661d483f7165a 0x126631a89090931 0x7aa484c5e507c1))) (q (q (w 0x27f428b84d30492 0x190a4b8c59912e2 0x17ac1d880ff02d6 0x2e2623e83eb07e2) (w 0x141a5d0c52112e1 0x1b2c37f829f0bc6 0x141a5d5c7170e26 0x178414f8b1f963e)) (q (w 0xc6c5d583e10bca 0x193c3db4bab81c6 0xfdc1fd882f1066 0x7345d588310bf6) (w 0x2d440884eb0566 0x20441598b66975b 0x20cc41784eb016a 0x2eac41883f707f6))))) (q (q (q (q (w 0x204427582b3039a 0x17ec5d68839016a 0x2eb60be811096cf 0x193c5d687ad0d19) (w 0x148441c80570aca 0x20dc27582b30bf2 0x2d440885df16ce 0x204427580e31066)) (q (w 0x30c38147ad816a 0x15c4178bb38602 0x23e42fd88350802 0x13ac15980e30f5a) (w 0x20442f28b67106e 0x22dc41c47ad816a 0x240c41a8521105e 0x274441988f90bf2))) (q (q (w 0x20dc2f287ad1062 0x193c47747ad96ce 0x147441c8835116f 0x2d9c41b84eb0a42) (w 0x17ec1fb882f0bf2 0x23be41889d11066 0x231e0e481c5118d 0x4442de87190d21)) (q (w 0xb425dac18104be 0x2e0454f862f08d6 0x1ca44e4832b0b66 0x234433186eb0e32) (w 0x44434586910d1e 0x38c02b8383176a 0x11a436e4a9f8566 0x234438689c907be)))) (q (q (q (w 0x2eb25dbc0e30566 0x194c1d18bb70d16 0x16f41828a9d0ce6 0x231438c832b154e) (w 0x2ed441386630dd6 0xacc07180570706 0x157c3278a9f02f2 0x148441c851d106a)) (q (w 0x23bc2fc8b67106e 0x1eac05a88110f5a 0x1b8254ec4eb1056 0x186c2bf8439088e) (w 0xb4430184690c62 0x272414f81c90ce6 0x5e454e86c70f12 0x193c1c18bb5153e))) (q (q (w 0xacc3d588271056 0x2d440880e30f5a 0x157c27588ef00ae 0x148441c851d106a) (w 0x10e65b388370bf2 0x714318c0c113b5 0x276e14f810f0392 0x2a7615986c70d22)) (q (w 0x2a7e1808b43105d 0x2a743758bad8656 0x1eb43d588271056 0x15c05a881101c6) (w 0x147441a84eb11de 0x20cc5b388370bf2 0x2a7c52a4a9d8872 0x20d42af84eb00ae)))))) (q (q (q (q (q (w 0x17e429088390a3a 0x10e44198b67106e 0x4440a989c894ab 0x38c33486cb153f) (w 0x2ed43778bac976b 0xacc52a825f153a 0x15c05a88110f5a 0x147441a84eb11de)) (q (w 0x20dc2fc85211072 0x295621c883316ce 0x181420086790965 0xf8c238882f08c6) (w 0x20ac18283210602 0x204407187ab104e 0x20cc27588ef016a 0xe1c1be83790872))) (q (q (w 0x2a9c3c6871714aa 0x148441c855f0e7e 0x20dc2fc851d106a 0x6b4272467996ce) (w 0x20d42af80750cf2 0x17e429088390a3a 0x1d639f8b67106e 0x1a454ec71f0619)) (q (w 0x186c1ef84150dc2 0x137455f85db0bc2 0x160458d4abf8abe 0xc14190867907c2) (w 0x1e6c5538075157e 0x1c5c39f876b0f1a 0x38c3d588271056 0x13ac47780b51022)))) (q (q (q (w 0x10e428e88350abe 0x20e452a838706fa 0x2d9c41b85f90a42 0x1b2c5da89da80eb) (w 0x29541c380750cd2 0xacc3d588271056 0x2d440880e30f5a 0x17e402b85211072)) (q (w 0x13ac4778b67106e 0x272436e877a80eb 0x1b2c35a8bb50b03 0x1eb415987ab1056) (w 0x147441a80b51022 0x192427588ef00ae 0x17e4290883900ea 0x16da33ccb67106e))) (q (q (w 0x1914168857b012a 0xa7c16086dd0392 0x72607182b31392 0x2d440882b30ef5) (w 0x17e402b851d106a 0xb462758b67106e 0xb4412f82570c61 0x118c0e486c70cc6)) (q (w 0x44458285e107be 0x1eac413882b021e 0x204407187ad0566 0x13ac4778057016a) (w 0x1c5c03a8649107a 0x19e439f8aa70ed6 0x20d429088390abe 0x2d9c41b85f90a3a))))) (q (q (q (q (w 0x234433185808393 0x20ac0e4868b0d22 0x2d440882b30f56 0x147441a88ef0f5a) (w 0x1d432484eb00ae 0x20dc2fc85211072 0x264c54f41c996ce 0x38c35586b311a2)) (q (w 0xb442d88bac84af 0x19e437781c904ae 0x15c21c883300ea 0x148428e8839106a) (w 0x20dc3d688ef0bf2 0x2d440882b316ce 0xc6c1f1407589d6 0x7262288a22816b))) (q (q (w 0x14944f089af106d 0x95e41a80750fee 0x95a168c02500c5 0x193c41942578a56) (w 0x232c4e888390873 0x10e22c0c0750fee 0x232c2fd88390802 0x1fda21cc0750fee)) (q (w 0x2c5a12bc07504ae 0x18c632485650b06 0x17f233cc4011065 0x112c33c46dd87ee) (w 0x236412b8625105e 0x17e44f085fb0e6e 0x20ba33cc0750fee 0x112c22888330802)))) (q (q (q (w 0x24e441946ef8bf6 0x1ce412b882f0802 0x19e439386250f0e 0x278446588390bf6) (w 0x13ac03a87f70bf2 0x160441842578dde 0x193c41788330212 0x20dc41a82570872)) (q (w 0x2d5c41c852b13c2 0x1d43fb88cb0bf2 0x4262ce864080eb 0x1cdc12bc4bf1609) (w 0x13ae0ee8b268873 0x26240e685e30a09 0x19e656c83dc8b03 0x1bbe05c8049143d))) (q (q (w 0x24604880930b79 0x144a049c0ed0249 0x83a076c59309a2 0x8bc282472784d2) (w 0x1a9c32d422f8462 0x4b40b181288f57 0x168416c86408f5b 0x20464f4893e8fef)) (q (w 0x209e07b83f911e5 0x224415c0f30561 0x20c613382611432 0x832419c4c115ad) (w 0x178426e48ef8386 0x277430d49398776 0x26de1b289b693b7 0x91612282490341))))))))) (q (q (q (q (q (q (q (q (w 0x2c3c2ed85e114bd 0x125a4f0c31b08d2 0xbcc28a48f591ea 0x27a626581bd036a) (w 0x27d24d9c2851365 0x112c47b49f58c06 0x83c04d8210943f 0x226c324889694ab)) (q (w 0x2a7e14182f294bf 0x2afe09380230255 0xaba56bc0650255 0x1462587c28303ce) (w 0xef25b3c4d10b26 0xab25d6c2ed05d2 0x157c4b34bb781f2 0x9cc16382a29773))) (q (q (w 0x2ef646c893e9777 0x23da5dfc19105cd 0x1a4c0854bc182fa 0xddc1ba863e8d27) (w 0x28645db80889787 0x23a44a84bb7850a 0x23a607182c71776 0x4225e2c55f12d9)) (q (w 0x5f450f410985b2 0x2f262b489d4978f 0x2f2e1cd80c308a2 0x2f1439c8787127d) (w 0xf4406682f0979b 0xb1c5304bcf87a6 0x30c2288a3897a3 0x2f562af8b1697a7)))) (q (q (q (w 0x1762533c2c714cd 0x6f410a4bd786ba 0x2f6e30489d497b3 0x265256ccad907c1) (w 0x152c2fa49958506 0x83c01282128a97 0x157c5898bc497bb 0x141c59f83e09627)) (q (w 0xaaa5efc5db0bba 0x18925f0c1dd05ba 0x5f4225849d0f06 0x10c02282ae8f07) (w 0xf4c1ad831697c7 0x1a543124be587aa 0xbe421a84dd17cf 0xbd25f4c3d507a6))) (q (q (w 0xa325f5c1b30372 0x2fb61d68beb0be6 0x15540ae858515e9 0xf841ee8503076e) (w 0x19943c3837d070e 0x1ce44e0870d11a6 0xe6c18d87350e7a 0x1f943f38301135e)) (q (w 0x1e843f0840113a2 0x15562af84bf0fba 0x2bd62218be7135d 0x2f142de81c316dd) (w 0x1ce438c85070652 0x1e1c3c488d30dd2 0x2dbe2af84bf0f02 0x18745f3c60900e9))))) (q (q (q (q (w 0x240c3f3831b16de 0x1fa41c18af50fca 0x2d5c3f685fb0aaa 0x1fbc59e87eb0abe) (w 0x16b428145559196 0xc6c39a89c111a6 0x1f943f38301135e 0x193c3f4840113a2)) (q (w 0x232c3f7855f0aaa 0x2d5c3f684bf0bf6 0x12222aacb3d0fd6 0x2dbe320863f02de) (w 0x18fa3a0c7410b65 0x27f42cc831d07ce 0x1c1439c8afe87cf 0x1e0a4fec6230f0e))) (q (q (w 0x23b257fc3830c9e 0x168c1a2848907d2 0x285c5ab85fb125e 0x2fbe16b82e7147a) (w 0x2fbc2f68b9f1745 0x17ec2fc82e7147a 0xac251ec2d7142e 0x99c103808902da)) (q (w 0xb5c2fc8a17147a 0x21c1308bbe947b 0xdd451e4b9f8102 0x28f616b8b9f142e) (w 0x129c2408a111499 0x284616b8a1706ea 0x24ac5f082850201 0x17ec4e88a11010e)))) (q (q (q (w 0x1141584a11947a 0xb5c5088a3d8086 0x38c5c185029423 0x30c2d54b9f8636) (w 0x2d562bd8b548b57 0x1cf258fcb1f0545 0x5b45364ba38e2a 0x193c5794a17942e)) (q (w 0xfdc449887d15e7 0x2ebc43e4bbf87f6 0x222457f88930802 0x159403a8609177e) (w 0x157c57f4bbf967a 0x2b0e5618b1a97df 0xbf448188870636 0x1ce44d784dd10f6))) (q (q (w 0x6a40d888d30e66 0x187458987810f0e 0x1f0443188470abe 0xbf458d4bf1897e) (w 0x13740e7857d0362 0x1ce42838503178a 0x1e043c388d30e66 0x9cc30484bf0abe)) (q (w 0x2b0c37b4bf38636 0x8742a04ac38e8a 0x1c5437d45418afa 0x1d0a5fac3e10df7) (w 0x86c0d485070cfe 0x19fe13984bf039e 0x1b44e085b10d71 0x2c6a2d8c3050362)))))) (q (q (q (q (q (w 0x19fc2d88ac30a82 0x2fcc311845317ea 0x12fc2af80e30636 0x27f22d8c2730c12) (w 0x1ae643d830108a2 0x2fc42d8888707ee 0x211c2af860904e6 0x225403a87c110c6)) (q (w 0x2d5c2fd8bef1036 0x24e2561c5fb177e 0x1ce438283010186 0x1ee442d8bf297e3) (w 0x205c43c887f107e 0x2fc62af878717e2 0x20fc3dc885b0b61 0x114440b887910fe))) (q (q (w 0x157c5f8861d0c46 0x10044e880750c12 0x15545088bbf1586 0x16c62fd8b570b52) (w 0x2b0e2ed85dd1695 0xc043878569168d 0x208444084bf16f6 0x227c20088a5111a)) (q (w 0x17ec5ab89d11422 0x16c42aa8b3d1196 0x188c249861c968f 0x1ce4386878707c6) (w 0xa4428344938e6a 0x1e0436988d30576 0x2c6c10e844b0c46 0x124c26e82fd060a)))) (q (q (q (w 0xc6c0718bf50cfe 0x12fc43787cd10a2 0x9cc3048b57114a 0x2cf444f85691042) (w 0x27f2249c8cb00ea 0x220422189fd8602 0x15a4249888d07ee 0x225c44f80750c12)) (q (w 0x2cf446585fb1422 0x124e5a385b10aaa 0x83a2aac8c31351 0xc418a42d185a2) (w 0xabc0b582aa9423 0x2dec5d184e0968f 0x23025a5c4bf0602 0x141a5bdc2fd060a))) (q (q (w 0x241c1464bbf852a 0x270a483c023004e 0xe1424d49c3897e 0xec407d83f297e3) (w 0x2fde10e86a497e7 0x1e4a4e5c00f1395 0x76c2894bbd977a 0x25345304bf989a6)) (q (w 0x26a606189a8929b 0x2782530c5430ae9 0xfaa5fdc5830c9a 0x18c1084bfd8be6) (w 0x28fc0444bff94aa 0x11c18e4c019432 0x23ee5f188fa863b 0x2912601c51f1671))))) (q (q (q (q (w 0x7846014a4584ce 0x3016142874c9807 0x1c344698b6b07c1 0x223a603c31b16d7) (w 0xe5a604c8830752 0x2640324c0b86aa 0xa32606c1270252 0x4140954c0f8382)) (q (w 0x2eaa608c07f00c2 0x2bfa609c2b3039a 0x305e4558c158aca 0xc9260cc6950c45) (w 0x193c3124c1b8706 0x307e4698a52983b 0x2c6a3d6c7ad0209 0xf842be832506fa))) (q (q (w 0x1cf43868c070dda 0x442610c31b0e6a 0x604194885790ae 0x6e41464c23870a) (w 0x9040f74c25819e 0x25fe02f897f042a 0x36402480b90251 0x19941f083270776)) (q (w 0x1cd439e870d0dda 0xe6c25f830109c2 0xbac1dd4c278636 0xc6c180850705d7) (w 0x4aa1ddc4bf0736 0x108c2464c298162 0x272436586f89857 0x20ee03a883a8df3)))) (q (q (q (w 0x204a18fc047063d 0x20b4426481390ea 0x1dc61d88770909b 0x29824dac4cb1369) (w 0x9e44f64a618b86 0x10de309843693db 0x27a24e5c00d1395 0x19245e649e98a3e)) (q (w 0x248e5f18922979b 0x25a3bbc7a50eed 0xbb458d409782fe 0x2ede0058bb69637) (w 0x2f52474c60f11d1 0xdb44f84bd58c92 0x10fe309843e93e3 0x11ca58bc649162d))) (q (q (w 0xec583447386da 0x231e01e88c6960f 0xdfa4d2c36d1349 0xdbc5cd437f86d2) (w 0x296e1b68a5a9737 0x1f7a5bdc2e916f5 0xdbc55147df8566 0x2a2e5d68a8a9547)) (q (w 0x15e2034ca9500d1 0x28ca2b9c5730676 0x1c141db878b0e5a 0x1c341cd84690f0e) (w 0x192c301861f0f02 0x14c61145798886 0x247e0d6891e952b 0x4925afc57116bd))))))) (q (q (q (q (q (q (w 0x17bc27a4bad80c2 0x2a4e0e18a929847 0x5b45f2800501fd 0x2dfe1d488e316fe) (w 0x1b0608886c10541 0x134c49787f703d5 0x1fde28b85110bd2 0x2a841a183410c31)) (q (w 0x11441cd8a38985b 0x19dc34380ea985f 0x30c62b784f681d7 0x30ce27d835b0629) (w 0x276e46188d913b5 0x44261ac56913f9 0x1d1a0c0c18100a2 0x6b435d474784fe))) (q (q (w 0xd642e946bb8ad2 0xc4c3ad4c378bae 0x247e180891e8eb7 0xa6a4aac0bd12a9) (w 0xffc18e4c39858e 0x30f62af84e49877 0x254261fc64b14bd 0x157c4544c418c06)) (q (w 0x193c52f4c439142 0x1c9a61fcc3f1156 0x1182622c5290376 0x1882230c37306ee) (w 0xb5c3224c4781a6 0xcd4304884c9893 0x26ba19ec33d067e 0x24f44d7473b8e76)))) (q (q (q (w 0x15da426c4bf0636 0xcd619f833509ae 0x21c419a898310d1 0xcfe0c68a2e866b) (w 0x312219ac33510e9 0xfca49ec37506ee 0x24f443b4a2f81b2 0x30e61398c389897)) (q (w 0xddc0e181cd1509 0xa82542c5e906e6 0x149c2e84c4d839a 0xcd4438837106ee) (w 0x192c43b4c4f90ea 0x1ffc49e833d162a 0x148443684bf0a5a 0xddc1b883350ba2))) (q (q (w 0x313c434887510e2 0xc6c4d0886098a3 0x314440a81cd0a0e 0x12fc582873511a6) (w 0x313c434852110da 0xcd42e8852d0ffe 0x21c443a837706e2 0xcf43258b1498a3)) (q (w 0x205449e8877097e 0x1ffc62788691826 0x1744290886d0a5a 0xdc419a837710ea) (w 0xcf662887e310e2 0x314e39e86651351 0x2cb442e830109c2 0x31443f1833d10c2))))) (q (q (q (q (w 0x21b425f837306ea 0x313c43481ad0a42 0xcd42e8852d0ffe 0x21c443a837706e2) (w 0x2d0c541885c867b 0x21a40d684bf00ae 0xc6c29687ff189e 0xcf443289d110c2)) (q (w 0xcd42e8852110da 0x21c443a837706e2 0xcfe203833e866b 0xcf443283350fc6) (w 0x1474230433590ea 0xc0422288f4867b 0x193446b885d0736 0xcf4434838308d2))) (q (q (w 0x118619a8bfb10da 0x5f42de87691701 0xe0c3f1825b0ac2 0xcf44348461066a) (w 0xcd43268bfb10da 0x21b2230cc4b08d2 0xcd4326833d14b2 0x21c648f88688ed3)) (q (w 0x24f443b864d0ed2 0x2cb41ff885d0fc6 0xdd42fd846110c2 0x21c2230c33506e6) (w 0x19345fd886d067a 0x257c30d4769866a 0x21c6180855f076e 0x2f0c300864f15f9)))) (q (q (q (w 0x2684430876910ee 0x21723b4c3350706 0x1f8c3b4c76911ae 0x118623088150566) (w 0x23d6230833f10c9 0x42c06c82e511d9 0x2d0c42e80c3123f 0xdd451584b692bf)) (q (w 0x5cc4af437186e2 0x21b453c866906e2 0x218419a87b306ce 0xd9e5a1885d13a2) (w 0x246c3858669123d 0x2d0c42e83010186 0xcf4434837102e6 0x2d0c1b3c05706ce))) (q (q (w 0x23d43f182b3102a 0x118443289d110c2 0x1f8c15988151896 0xd9c430437191ea) (w 0x24f443b89d11686 0x96c53b873086cf 0x2cb443084691702 0xdd402b87b710ba)) (q (w 0x2194326837106e6 0x24f443b833506ce 0xd9e1b3886502fa 0xcfe19f876910c9) (w 0x1b021b3c3670fc6 0x2172230c0e302fa 0x2184360cb2d0f6e 0xb04542864f08c2)))))) (q (q (q (q (q (w 0xddc43b86451786 0x20541b8837306ea 0x1f8c02b833506ce 0xdd43604377867e) (w 0xcfc3f1837106e6 0xdce19a83770c9a 0x21841bacb0b1075 0x21941bb864d06e6)) (q (w 0x1f8c1b38815066a 0xdde5a18373867e 0xcf446189a710d1 0x304c087886d0d1a) (w 0x38c1b880c300ae 0xddc42e8367102a 0x1f8c1b989d110c2 0xeb417a433d867e))) (q (q (w 0xcf619e8874867f 0xd9e2b184530c49 0xfc21b8c6091599 0xc6c1ee437387fe) (w 0x1186031820c86ef 0x2d5c19ec33d0ffd 0x193c2af8af48d83 0x2cf4432885d10d2)) (q (w 0x21dc2d8899b11ae 0x1b04436833d066a 0xb0459388148b63 0x293c52b82c70386) (w 0x1e04469878f105a 0x1924301855f12ce 0x1b0443685b10b06 0x2cf44344335866a)))) (q (q (q (w 0xcd643a833d066a 0xfca19ec3f9188d 0xe2455245b181fe 0x1b0618d8c1a8713) (w 0x1c2e4d787610b65 0x1cc6453852d1149 0x22723b0c42d0be9 0x201a3b4c8091216)) (q (w 0x84a3d9c5250a3a 0x2ffa051c09d0146 0x1f8e26589e9131e 0xf4a3ffc8c509b9) (w 0x1f8a40ac3d10062 0x110c43847e38a3e 0x22619a8088905b 0x25ba384c3350e11))) (q (q (w 0xcd44fc485d866a 0x219619a892290c3 0x252a434c3351289 0xcd450a486d866a) (w 0x21de19a8a1890eb 0x42009c3350025 0xcd40044011866a 0x9ae19a826a8013)) (q (w 0x2ea247ac33512ed 0xcd4600491b866a 0x248e19a8bb6923f 0x2482418c3351061) (w 0x15440d04335866a 0xea45bf83ee9243 0x25160cd81ea927b 0x3640e182c10561))))) (q (q (q (q (w 0x257e0ad81109297 0xa0c4b7cb2b03d9 0x190c1f482ad0562 0xa0c602497785ae) (w 0x27e60f388fa93d3 0xbc250ac4cf0be9 0xc3c1a380110026 0xa1454f4a198626)) (q (w 0x293e1d885f49457 0x28aa52cca1909f1 0x17c40f0851517ba 0x29e618e851894ef) (w 0x78415582850fc5 0x27a446d874c8fc7 0x2a165708a2c9507 0x187254fc525063d))) (q (q (w 0x16c09645b58b6a 0x15ec2318644954b 0x1dcc50c4acd8582 0x2f8c43a88688ee7) (w 0x2dfe13588b890eb 0x1c8a59cc51d1671 0x2e0600480110026 0x4b407a80610111)) (q (w 0x6d43a64ba9824e 0x120c31f4bb7837a 0x15bc4094bc38c2e 0x9c5f24c018ae2) (w 0xb9a60dc3d5180b 0x60c0444c479236 0x79c1554c4b8312 0x28c2627c9e90e9a)))) (q (q (q (w 0x7844184a318c2a 0x250607989409063 0x2174628c4870c89 0xc4c4b94c5585ce) (w 0x209c55f8a2a92e7 0xe262bc0f707f2 0x27e262cc32712ca 0x6e45f249f9801e)) (q (w 0x6e43a64c5b851a 0x15e44004c5d8366 0x33c3a64c5f9006 0x940324c618192) (w 0xfc50787bc98c7 0x11a45bc4c658076 0x2fc60bf8bf098cf 0x31a6447840510f1))) (q (q (w 0x13820f9c30103e5 0x2d2625f83011692 0x27c2534ca691639 0x2acc1f949f18b12) (w 0x1d62559c3990bba 0x33c146475985ea 0x31b605c828c98d7 0x31be0d981b90e5d)) (q (w 0x31c60d981b90ea1 0x179a639cbfb1101 0xbac4df45e78dfe 0xf82175c39b0602) (w 0x26b24dfc3a30152 0x2192515c5f31456 0x3dc09481270132 0x21945878c6090cb)))))))) (q (q (q (q (q (q (q (w 0xf7a587c27d01ee 0x85c0d0415b82b6 0x270c18d8b8298eb 0x31de02081289707) (w 0x31e6296826b0425 0x31ee06480ef0251 0x6cc5f582f107a9 0x4a41468c250086)) (q (w 0xcfc5f24beb81a6 0x34c14681b30376 0x2faa19fc05f0082 0xcfe13e833f18f6) (w 0x2fae5f2803307a9 0x1b7a499c3011265 0x1382612c1bf036e 0x66c3c2430b8616))) (q (q (w 0x132c5818515000e 0x1c1c2ed87fe8f0b 0x31ee0d184e08fff 0x1454288819b1601) (w 0x1e1628e87849603 0x270a63ec02d062d 0x6fc3a64c7f839a 0x6bc1854c81836e)) (q (w 0x320e0e68c388617 0x18ca642c31d0f09 0x197a5b9cb9b16e6 0x163c199875d0702) (w 0x2cdc31a437f86fe 0x19e618d86788703 0x1e643cb87150dfe 0xdbc1b686368f33)))) (q (q (q (w 0x2cde10e8a5a8c6f 0x1ce43828b65076d 0x44c5ba4b658f0e 0xa340dd8c5a8227) (w 0x25fe295897e98b7 0xa322f3c4bf0bcd 0x2efa643c2810192 0x12fc35f8bf50e86)) (q (w 0x1c4bf4bbf8636 0x32262f8828c92ff 0x183630684670c69 0x1f7a11bc2370a09) (w 0x2d9430d4c8b84ea 0x3ec1f64b658602 0xec0754c8d8762 0x323e139883a81d7))) (q (q (w 0x18ca4abc1b712ad 0x23443c78c391526 0x30960dd8c249527 0x1422648cc5d1019) (w 0x2cfe18d8a0f167e 0x2f52649c583162d 0xe6c1bb4bd58b06 0x6dc0df8014992b)) (q (w 0x32660e181f6992f 0x12fc52989d70e65 0x18409649d791a6 0x2e5e5cb8bfe9937) (w 0x29f24cac9951505 0x1b40d8804d0042 0x6560ca81d494fb 0x75634786af14e5))))) (q (q (q (q (w 0xf7a347cc131039 0xcec5af4a7388e6 0x327635381d296bf 0xc6c3868a0113ad) (w 0xe6c4d3870113af 0x1cd463d8af6993f 0x12fc64f89d70172 0x263a63dc39b0602)) (q (w 0x6ec5ff8b971912 0xd5c22f4b978a56 0x1d1e13e87469943 0x2eb21afc35f18f9) (w 0x192c6204bad8312 0x27e614189f89883 0x15024fac64b13e9 0xbbc41945418c22))) (q (q (w 0xdfe1b7837e9067 0x2dca53ec30514f9 0x155c2a046378c6e 0x155e0de897e8a83) (w 0xa724bfc0c114f9 0x23440ac815712c2 0x4c55041578f1e 0x159c26e4a7d8012)) (q (w 0xfc01e850696e7 0x33c0df828c807b 0x31f602f8be4807f 0x17d2068c0d11549) (w 0xbc2274c3d109d2 0x78c1584aa58066 0x30c62668c309947 0xf72408c5691021)))) (q (q (q (w 0x2702652c4150742 0xd3617e8567069a 0xca249ec3f71279 0x2f3a24dc49b1676) (w 0x24244e44b3b902a 0x183c1c085909213 0x24221c0c78f11a2 0x242607188d10e1a)) (q (w 0x22525e7c4c50a05 0x329e443881b1826 0x32a606a80cd0ea1 0x13e2655c57109e9) (w 0xf3406a80cd05ee 0x14ac2fe81bb15ee 0x1ec37e838a995b 0x1bf61af83d68717))) (q (q (w 0xe7621e839d1471 0x1bd62b6855d0de9 0x32be06a80cd0e99 0xaf2656c9cb1959) (w 0x183c098846d12c2 0x17bc2698b3a9963 0x8742c486a09967 0x7440e789d88d43)) (q (w 0x268a65ac29b053a 0xc3a74cb784fa 0x10f45684cb98016 0x2b465ad84f6887b) (w 0x20cc27081a709b9 0x86c4b141a7887a 0x232c401443d84f2 0x1fe265dc88f16b7)))))) (q (q (q (q (q (w 0x23f23fcc8551196 0x217a421c8430f7a 0x2e2265ec36b16f2 0x217c4214b8987f6) (w 0x269c5a68c949087 0x2d361b68cbc934f 0x71e0d281c713d9 0x29f265ec1ad03e9)) (q (w 0x168a53ec3470022 0x2a62123c54f048e 0x65c186871f168a 0x65e20e81590a7e) (w 0x65a29fc4cf1561 0x1c5415d82bd18ca 0xdb417786d51186 0x25d437c86c30d92))) (q (q (w 0xf6c0718273053a 0xc9a0cbc6090736 0x1cfc272454f90ae 0x121624286428df3) (w 0x160646888d30b01 0x2bda38fc39907e5 0x3c003819b01ae 0x23b415782dd03da)) (q (w 0x30c0e442dd84fa 0x44242bc8c30393 0x15ec5cf49758d1a 0x86c5bd4a9988c6) (w 0x188c0568417043a 0x1afc15d82bd09ba 0x1b0c36a873711b2 0x182413984bf053a)))) (q (q (q (w 0x2a6432140ad8ad2 0xfdc4434a998c82 0xd842ba4ab190f6 0x278c18f893c968b) (w 0x32aa473c3f711ce 0x1342a74b9f9432 0xa1446d454f860a 0x3196304883a91b7)) (q (w 0x176260fcc1f0dc9 0x10541ef4cab8ae2 0xdf41c38636882b 0x54e0a9895e8c6f) (w 0x2e924afc8f912dd 0x7b44af80870496 0x14a410a495f91f2 0x1a54272496f8376))) (q (q (w 0x32fe0b18100974b 0x33060df81b705e9 0x4a263bc04318ed 0x96c65e41298f5a) (w 0xce41a285768f5b 0x8641298228997b 0x1af44dd88c91987 0x1824311878d0d36)) (q (w 0x5f42258cc58ad2 0x33261fb8b74998f 0x19cc15c806d1915 0x1de406f89bb045a) (w 0x1aac35688d10d6e 0xaec11a86328573 0xffc48542358592 0x242e13e89528593))))) (q (q (q (q (w 0x2d924a9c57d179d 0x56431a4b658ad2 0x31d20acc2cb057a 0x1b2c14d82bb0386) (w 0xf8a31ac2730db6 0x15943124bcf88d2 0xc44530821498eb 0x298601381288623)) (q (w 0x1dfa598cb310c45 0x1a5412b4c8b899e 0x2dac56683e29997 0x2426071870d1212) (w 0x188c35f856d12b9 0x3143dd4acd91b2 0xf8c472867c818b 0x29aa33ec46b0262))) (q (q (w 0xc6c54047bb84fa 0x3336304873294d7 0x333e06c839907dd 0x1e2c0618665077d) (w 0x2b4a332c4510c36 0xb1c1c04ad38c1e 0x15412f81fa8703 0x16140e5850883f7)) (q (w 0xe6450082ae84bf 0xd442724a018be6 0x2c821a8c56b045a 0x190208ac1150162) (w 0x316a2a5c6150a96 0x27d2590c281019a 0x23544b64c5b91b2 0x232c44048d59386)))) (q (q (q (w 0x2c6c5bd8b7299a3 0x334258dc3a30742 0x235c4404b7391ae 0xf540028a6099a3) (w 0x15a460c4a6197ca 0x310260ccb0517cb 0x1fda5dec64b177a 0x311a3fbc5210b32)) (q (w 0xb5c4768a3d0236 0x10e43a14a3d8bf6 0x21fc51e881718fe 0x17e41ff852110f2) (w 0x2afc56b4a3d8bf6 0x310421c879295af 0x266c1ff887b10f2 0x2214429887f0bf6))) (q (q (w 0x21f221cc801147a 0x334446b84391306 0x4cc3fd443996e6 0x183c15e89630262) (w 0x28f65f282568ff7 0xc4c0df8c8909f5 0x112c3278c7496e7 0x311e16b8cb697cb)) (q (w 0x29de2918a771371 0x32260d281ab1181 0x69a4ccc4cb1331 0x230c26c84db15b6) (w 0x264226cc6090e6e 0x137226dc73711b2 0x15c400449918abe 0x237c30e4adb8ade))))))) (q (q (q (q (q (q (w 0x4d421048df857a 0x2ec2728b7b08ca 0x1e043c38cc50e72 0x188c2f084c30982) (w 0x222c2b481ad1832 0x22944c18903113a 0x1824435884f0f92 0x331660a817d0896)) (q (w 0x20dc66288d70fd9 0x101419f4cc59012 0x1da45f78730867f 0xcfc3f681f10bfa) (w 0x2fbc46588a48bfb 0x17f41fb8cad113a 0x1f2c662833f0fda 0x260c61a889c867f))) (q (q (w 0x1cc63278b108bfb 0x202422285fd114a 0xb2e1658cb0995b 0x1da2656c6091959) (w 0x22723b4c1f1186a 0x222c1cd8871167a 0x1da457987ed07fe 0x32b446588a50c9e)) (q (w 0x21fc41b8609088a 0x1594452433f867e 0x182422885fd13aa 0x222c061839b106e) (w 0x225420383fb0fda 0x21fa3b4c5fb067e 0x22543b48cad9686 0x29a4156433f867e)))) (q (q (q (w 0x1da613e800f01de 0x229a534c1ad198d 0x2c4146433f867e 0x331622289249963) (w 0x130c0e2821b0331 0x71605d88c68333 0x532261c5310bf1 0x260c453453182f6)) (q (w 0x232c4044cc7913a 0x29ec6634cd18566 0x331e465880919a2 0x29a40c0804b0389) (w 0x664334829f01be 0x188c3c0878d11a2 0x18241398569035a 0x22720ccc44b02fa))) (q (q (w 0x222c07181991306 0x1f24663887f1206 0x2024668886b109e 0x32b20ccc81f1196) (w 0x22742b481c5975e 0x66444a8af91306 0x229c41b8609067e 0xcfe4d0888a8333)) (q (w 0x17ec20285fd10fd 0x20dc304844b114e 0x30d22fec1990fda 0x266c45347c988a2) (w 0x22540cc87ed103f 0x2bcc43f41998bfa 0x2be419f89030fda 0x229441b888b114e))))) (q (q (q (q (w 0x3054452433f8332 0x71444a45fd8332 0x159419f88a70bfa 0x20dc3048199114a) (w 0x2cf440441c58fda 0x30d41c1889d15fa 0x193c45388d710fe 0x20dc30488950896)) (q (w 0x207c0e28199114a 0x21c0c84199838a 0x183c47f41c58102 0x17f62b287b0867f) (w 0x2f623d8c281122d 0xbc09247ed80be 0xe76303839c9013 0x24aa40fc3ff1359))) (q (q (w 0x24ea08dcc4b0236 0x23c19448378886 0x213e12685a6811f 0x202c4468c131041) (w 0x1d1c5f1486b8fde 0x2dda3a3c7a90006 0x16ca3d4c9fb16aa 0x9cc504487f8abe)) (q (w 0x22565638a089117 0x191244ec0571309 0x10c1d248a58af6 0x4421d2c047008a) (w 0x14a42ec48a78286 0x10c51448ff84d2 0x2e8248bc7d3008e 0x1d1c14780471196)))) (q (q (q (w 0x14b4109493b8fa6 0x66460987a704d2 0x342038cb91276 0x1f4c3a380450082) (w 0x1e9a49dc9170f7e 0x24c465c8c13144e 0x1d1c020800d0086 0x24ec4f181990fa6)) (q (w 0x245e3e989170f7e 0x14b402280411221 0x304c3df49118fa6 0x11c0068cb9127a) (w 0x24ee3e98747051e 0x1d1c4cdc2b314f5 0x27ee4c187c693c7 0x1efc473875313c6))) (q (q (w 0x2e840cc8cb91826 0x1d1c02387d3051e 0x245c3a889110f4e 0x245e00680030016) (w 0x2d2406384d90e85 0xe6c1dd8c7f109a 0xffc22887bf1052 0x1d4c4c187c70bf6)) (q (w 0x6640e6891711ae 0x2c48887a71742 0x1ed401b800d0006 0x1d1c14780470f5e) (w 0x2d7a26cc3490fa6 0x1bfc3e38507097a 0xc6c633871303e6 0x31dc3a883ff0f7e)))))) (q (q (q (q (q (w 0xc02080431262 0x13fc00587d3001a 0x24443d38747039a 0x30c65c49178faa) (w 0x245e05c800d122e 0x183c245871f0e65 0x20a44e8873504e6 0xeec0d687bf09c2)) (q (w 0x149c3e384bf0602 0x20c023804316ba 0x1e9c3a381cd0672 0x13fc48b833b1222) (w 0x2c00680030faa 0x1e8a270c4d90fa6 0xeec4f187bf06e6 0x7343e980470086))) (q (q (w 0x27ec48887a70e8e 0x13841c687510916 0xc19c8083122e 0x1f4c26c800b001a) (w 0x136442987ca89b3 0x214c3e944d98fa6 0x1014069812889c3 0x240c3df8c130f46)) (q (w 0x136448a84e10332 0x10400589110f4e 0xa3c042808300fa 0x1eb2094c7d30e8e) (w 0x734528874b0d6a 0xdcc3df44d98e8e 0x24c43a8848b17f6 0x3400180430016)))) (q (q (q (w 0x1f4c04180470082 0x216444e44e18faa 0x13dc17c81a30656 0xe0c1f985ef1846) (w 0x2c1fd87510916 0x11c00680030086 0x1efc02b82b30106 0x17dc3e987471826)) (q (w 0x32e415984d90f8e 0x3428b819909c2 0x1f4c3a38047008a 0xcec2d287d50672) (w 0x136609487cf010a 0x11c02189d110c1 0x1d1c60987bf0106 0x19343db45178fa6))) (q (q (w 0xfdc1fd87530ea2 0xacc60987bf0a2e 0x1d1c00680030016 0x1e8a28bc7d50fa6) (w 0x2e2a28bc51709c2 0x1934301855f0896 0x10c02089310ea2 0x34001800b0fa6)) (q (w 0xe0c1d287bf08d2 0x2c49887510916 0x10400680030086 0x17de3e987d50106) (w 0xe943df8b0b1411 0x2c3a8848b0c9a 0x214041807d0006 0x1f2c2fb8cb90faa))))) (q (q (q (q (w 0x303a1d2c747001a 0xc041cd87030172 0x2d0c3df875301c6 0xc00583a513a2) (w 0x11428c85f103e2 0x15c3a382b3008e 0x14743e385f71972 0x1f4c28b87cb001a)) (q (w 0xce404285a509b2 0xe9609487cf0676 0x267a26cc5fb0fa5 0x1d1c15986c91326) (w 0x110c2b28b8a8a2f 0x1804231864f0bef 0x262416086410c8a 0x168c41482730a2e))) (q (q (w 0x1d4c3c283830332 0x2c5c483f70ea2 0x214023800d0006 0x4a43e7833b051e) (w 0x41c3e983a503e2 0x145e26c87470566 0x321428e830f1285 0x145c3df8c130f96)) (q (w 0x7c43e98747051e 0x1aac45d82e68a2f 0x96c47081fd02e6 0x21403e826f035a) (w 0x15c3e782b303e2 0x222c0fec74701c6 0x1d1c042808300fa 0x1efc28b87c70252)))) (q (q (q (w 0x1d4445b87528e07 0x1f1c3818b89127a 0x34001800b0a2e 0x1f3c3a3828f008e) (w 0x41c3e983a50252 0x2dbc30087308a2f 0x23e42fd85a307fe 0x1f3c19d8339010a)) (q (w 0x10c02089310ea2 0x34001800b0fa6 0x1804327882c8e07 0x1824438471f8736) (w 0x20a41cd864f0886 0x235c3a981290f9e 0x34001800b0ea2 0x10c02089310f7e))) (q (q (w 0x13641ff874b8fa6 0x145c3d187030f8e 0xe9609487d3074a 0x14ac0cc85ab0f8d) (w 0x24c42ff8cb90a4a 0x1d4c3e980410086 0x145e006800b0006 0x6c40d48c21135d)) (q (w 0x1f1c5a583010ac2 0xdc5ab8b3d0332 0x38c3e987af0f6a 0x101c65c80378e8e) (w 0xc00587530a2e 0x1f4a28bc7d3001a 0x1f3c3df85171686 0x27441d287a70252)))))))))) (q (q (q (w 0x314c3a845178fa6 0x1f1c48187530a2e 0x1f4c1d287a7167a 0x16ae00680030016) (w 0x6642d58561135d 0x2c00189030ea6 0x1e9c59e87c7001a 0x4a43e787d3074a)) (q (w 0x1eb65ab87d28b57 0x16ac3d183ff09b1 0xe943d387d30f5a 0x1d2c59e87c68b57) (w 0x16ac1d287a70fa6 0x1ebe5c987ca8e97 0x1eba3dac5a509c2 0x1143ea85a517f6))) (q (q (w 0x1f3c3e98085008e 0x68c5b685bc8f5f 0x242439a875f178a 0x6643a380450082) (w 0x2cf43e3855f0f5a 0xc6c32780418fa6 0x1ebc24987ad0332 0xcec1c1874b1972)) (w 0x2c3a881290f9e 0x1e9c3e9800d0006 0x145c2d587bf074a 0xe962fc87d28253))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048942596),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,1080952980809744496),(16,130868728892618215167950853),(26,56497950431275429831856089910334455828),(27,6235607544991769600025),(28,9740061028098951421956),(30,196819494387719),(31,125906028011653),(32,42372570427149710983746857299360546841),(37,10330428905398617710597),(44,11953940565911115702276),(49,83572548509828),(50,92368641532036),(51,92369178402948),(52,34894779011851728546941248778129192442921580888070),(58,2039866),(61,14351918195407746891782),(68,95668115996806),(71,1477224662940524561),(72,13577380161132188278793),(73,5903674260050381267080),(75,1932097569677254664),(79,1076457628526428294),(81,1044950023857815697),(86,2089338276640398844975673428328454),(87,130869245464505973024653331),(90,1540287703718486038),(98,1531274456545304581),(104,7969952794534355280005),(111,11437247068867953680409),(116,10256777031044749778962),(117,212949262803023434589264822288),(118,1085496718383702182),(127,819742003801809042),(128,963857191877664914),(129,963870386419859607),(130,963870386419851410),(132,140204511731887),(137,68916889258322026468884684),(138,100066363891861),(140,53198971810228306418278551),(141,8006711179641292529798),(143,10805747849),(148,15839371399),(168,84626873556996129510555656),(169,10330460438842279403528),(171,1022577162761704023889407107099),(172,945881095413808785509635735583),(173,12617996332616565383199),(176,130869688240410236721250326),(192,84628386293598462681464849),(202,10847144907794861588519),(203,2555821320844926068796465716060185),(204,1884262),(206,1126024165750792355),(211,3969995446140691040246159557540570184915402756),(226,123157047681176),(227,1860043274912604195),(228,186922815889433),(233,10846928735012546469922),(234,127246194274998668497199112),(245,819750800968704162),(246,1035923583082487970),(247,1035927981531652258),(249,12654930360857413599273),(253,10920981429183024775185),(254,72540530252689046537314329),(279,1612345298024538159),(282,945881095413808785509635735599),(283,13208364209366475726895),(286,130870278536229392593797158),(287,15704924331),(290,8338788606713825362083),(291,131957436235947),(299,195719982784553),(303,13208377720163478659113),(309,1085464828318040198),(314,14499438109751106387972),(340,57430728741759515966472329),(348,27130328489374671879904401316956669894124971917318),(356,1121522215726424217),(357,115464000905005953584685087),(358,118479416146543790589607942),(360,70124191552762044587573385),(366,77077507457570253873283222),(373,38387564200851427451117588),(376,887298196832829572),(377,109412279795844),(378,950348591616016516),(379,1022406185653944452),(389,13134536697925339521029),(390,12913288357932669026334),(392,4848082748977517535309992681341061),(394,116561924366468),(395,125358017388676),(398,1753287),(399,1884359),(409,277332120402588647808542720046),(410,97318121750662),(411,923326993851793540),(414,8449577176787854762118),(415,14093889002891697938487),(416,986377388634980484),(417,1058434982672908420),(419,128657491853447),(421,1531270607986597908),(422,454917444675936326),(423,1531270608053706772),(424,13135432915899916877860),(425,126941195970631135958433804),(431,15302434957),(435,208915800137805),(440,208915800137787),(441,9187478466035421749398),(442,38690312137559852118777881),(443,1540287703718486098),(447,18445188629502782599727253331441336326),(448,8377170021392622182696822606594103),(452,12987084350772745043985),(453,2271867584580155762065474714730502),(458,123159329734800),(459,131955422757008),(462,70374851780628),(466,1900679),(467,14757800630218742456338),(477,3800484190580992426004),(481,8560320693827207323812),(484,116012168552597),(499,631424986791645460172287713414),(522,12617991831216296968214),(528,124826092304153396034289690),(539,15237582615369187237947),(540,1121480427371659326),(541,12987084341976249327648),(542,1414200106143932451),(543,15238541878790879404052),(557,15034196180),(560,53198971810228305814225028),(568,31240779555874797202712214339394358102521114836996),(569,2576128491667288936085706539925510),(570,13503584176538450182190),(578,1148555358631346335),(580,1008928926708973726),(581,1144037465621479582),(582,1144036915530088606),(585,1148554805519777849),(588,316951037953272569682679283744),(589,38689205319400783379431432),(609,1121528264047493288),(612,2150187987981889525463080228667396),(620,1769607),(621,1878060425020145700),(624,9371927858284919136359),(628,619040448021282386037536604338),(629,104465886994601),(664,10478164978777981067276),(671,1062975417148006469),(672,15495773987504701325371),(677,1148547111690158258),(679,30527959741658878995251205),(682,1878056576460955668),(683,75264118804708954087825541),(684,628948803854353926367921750168),(697,16108069092),(700,69825498636373),(704,124825649622811528627937321),(711,13503521126143666995246),(712,11437553315291949621270),(715,8892393622246639665327),(721,1080995317913796782),(722,1144046262788374702),(723,1144045712696983726),(728,549710364954037452123745222802),(730,4722915984153974243376),(732,316949526464015212561176330288),(755,13245311740709624758322),(763,38690127742182209236934736),(766,1657395039200477225),(774,14093889002891899527230),(784,8449581680387482091654),(792,69826572509232),(794,71949049537185222856821988149388836919),(795,519972726879272352142463111992895160434694),(809,14499438098204019703812),(810,119988322720105807885680644),(811,14647012050793696116740),(812,14794586003383372529668),(813,14610172612439680614406),(814,15089733908562725355524),(815,15089787958356128956422),(816,316941969976585269989035606086),(817,3481897),(818,4722915981403517124633),(819,126033542186047456325828627),(820,3547417),(822,3252489),(823,3318025),(824,129660319644891343849947155),(825,14462598659850004201478),(826,10920724719606218129433),(827,14794640053176776130566),(828,13209409044479757443110),(829,128149605146277321078161430),(830,240186664340763817448954912790),(831,3800484181233398898723),(832,129661279064764051601522700),(833,128452353245149422426816524),(836,3350807),(839,68915486796802436274397209),(841,14056563113100126093320),(842,3121509),(844,3416349),(845,3547421),(846,126035018123768025208995866),(847,129661795582611912733114394),(848,1052287421288837999716224221243),(849,130568490019389275818967082),(850,124826092376219787239112746),(851,3252519),(855,3449129),(856,13208440776058035019846),(858,3547433),(859,3416365),(860,8265096175220339548256),(861,4722915977552743178252),(862,3547437),(863,1878068121400131634),(864,12101573075742717829188),(866,3449143),(869,3547447),(870,3252537),(873,3383611),(874,3416379),(877,3547451),(878,136904768676053),(879,756693807639068712),(880,14499618272979467206722),(881,3252549),(884,3449161),(885,3481929),(886,3514697),(887,720660054562480137),(888,66195256380948201331654803),(889,14610298737421724516418),(890,1837528577391312962),(891,1896082519909613618),(892,1945614419430506532),(893,1544801748974714930),(894,8412706206641659478157),(895,3481959),(897,77077876469025015350747177),(898,3449173),(900,631422266376500904736559669382),(901,316946806270231605255846142032),(902,3383639),(904,2810185),(906,3514711),(908,3481969),(909,3285359),(910,1144003375592931454),(911,9260774487291935252565),(913,1026909785281298532),(915,1085495064887869604),(917,30528845325015146386030662),(918,3514721),(919,963859390498111574),(920,67077793390633),(921,1860053722890649650),(923,3416421),(924,3449189),(925,38690127719667510104784981),(928,316946806270231605255644774470),(930,3449191),(931,1105974),(934,136350314676356),(935,729666712316706840),(936,1008895386771816544),(937,954852191243370580),(940,66498779121444518171295876),(941,8449599694786998206597),(944,1017936126030790834),(946,1130522268021588116),(947,62870636635070970534658181),(948,1035928530884698259),(950,4722915975906428862514),(951,1067470223769706644),(952,7933059316282608001171),(953,75566313316601913243377842),(954,1130524467246309524),(955,415961757322706005379592093700),(956,11437247068867953811497),(957,10920927385987966115848),(958,1080961229026295967),(959,8560320698774942154884),(961,576520132441538585),(962,75264155698213596127740072),(967,3383679),(968,10920724723454508818440),(972,1724935288440676390),(980,5172633450084274457017399888101444),(981,10883930309550351187974),(982,15503532167),(984,117108324352147),(985,1121524415822856232),(986,2832533601332428890881081796453620675458949233),(989,1035928530884796566),(993,314454603700608953585051533320),(996,8188108885),(1007,51509167028041400470556865141441429508),(1009,8523427190834367635608),(1014,8560320671284265689221),(1019,9408961006405741494440),(1020,16173785128),(1021,427415755929323171560023963161679183790084),(1023,1535795100147032132),(1028,6088146204387238281349),(1032,576530578070585380),(1033,136355147104460),(1034,990910679573217413),(1039,9187446938089251332249),(1043,968391031162069145),(1045,855784545655709849),(1048,8523220018103743357062),(1049,250093812170447533423001124868),(1051,1711438233655222331),(1053,58),(1056,314454603700608962381345898516),(1057,529870376669163829950157144080),(1058,2271904729128637598319290947584043),(1060,51510160895823749418672850371321397252),(1062,3984960646214058680358),(1063,1144045712696983743),(1065,16712081639),(1067,229254013558809),(1068,2695465),(1070,132503030710406),(1074,7969961814379671527572),(1076,57430728741759516167766150),(1077,72543445203088799530090599),(1078,140200551514246),(1080,38690127742184408125972562),(1082,9408663734191557648528),(1083,105015642554502),(1087,13577380161132323184720),(1098,28913913885604718825911866249934463001),(1102,89464310932993561550159897),(1106,140202632265839),(1107,84628238719637076710694920),(1111,12987084341975511048224),(1112,12987084350772744921120),(1113,12617964804669589348377),(1114,1531279404817883218),(1116,8892371075659052949640),(1118,1585337444088922144),(1119,1067478470845169868),(1120,2150158270771006118228631549427716),(1121,3416405),(1122,3481957),(1123,1582191373794258791636246970105860),(1124,386576056526328996030301003998396661497862),(1125,16712081577),(1126,125355601207443),(1127,8892393618945487437969),(1128,3383607),(1129,3383655),(1130,3984960646214058295332),(1131,16711852185),(1132,3416445),(1133,118210252169363),(1134,208915799908411),(1135,38690127719644967297499162),(1136,16926732546703262642020374),(1137,999917878962200774),(1138,3449175),(1139,9187564034429348659352),(1140,316951037030890310756991287321),(1141,106390195064580722184085536),(1142,12752183446),(1143,792726454156722215),(1144,3121521),(1145,972895731307823254),(1146,8523220018652425355398),(1147,4722915975356807348256),(1148,16711999717),(1149,7896030720147173081234),(1150,2150158270771006118235229424582662),(1151,1085497267938001065),(1152,12987016787981436059680),(1153,16711868629),(1154,2548009),(1155,1044961018638311557),(1156,1022615545271145670514978512921),(1157,125906363687060),(1158,136904701681880),(1159,1085498367650955433),(1160,16174620807),(1161,7859114700806403817619),(1162,954858789118541908),(1164,1531277205324726292),(1165,9408924973207454621830),(1166,990912329042010260),(1167,7932924208295128989830),(1168,75868766168444007664091299),(1169,100616992088208),(1170,12987084341976316379161),(1171,855784545857069206),(1172,100617059352726),(1173,100617059377302),(1174,4722852927160913125444),(1175,140204511707319),(1177,1603338098971418660),(1178,6494042136800291741832),(1179,100616656674966),(1180,107606942218116409841975316),(1181,8412674647904129703977),(1183,208915800252517),(1184,1148518522240098457),(1185,1062977070912282820),(1186,819750800968704165),(1187,1044931881915932808),(1188,1085495064887845000),(1189,100609542119447),(1190,115154907256795580531720251),(1191,4685981960860055593015),(1192,115457138711704185225273406),(1193,1612350796187099206),(1194,1531274456545304595),(1195,129757943210147),(1196,13577375657532561612897),(1197,1085495064887853192),(1198,255045572327589054522597621764),(1199,5172631012290008355640776110432418),(1200,14093889002891697963059),(1201,11585127269531094761514),(1202,180324605132817),(1203,208915800252524),(1204,111225898279994891748900881),(1205,1744450650320982405170890815881220),(1206,1603340847884836900),(1207,1085493416090214536),(1208,77077913376038258323407016),(1209,8449581680390569140357),(1210,15347943288499343638536),(1211,77078245408416690400059560),(1212,1085496718383702214),(1213,8560320698775009304709),(1214,8449599696438547857613),(1215,55531914076165),(1216,104464947290257),(1217,16712081637),(1218,89464310932993561550159880),(1219,4169428086949073575977),(1220,93695551328666912121307177),(1221,968374537145335961),(1222,1031449121452834983),(1223,8560320698772056490117),(1224,1603343596529664068),(1225,3514649),(1226,9150553438945709203588),(1227,1085497268139327657),(1228,1062976521021759652),(1229,3726679198786119868441),(1230,10330428905398617710612),(1231,10330613577174206455833),(1232,16711868569),(1233,968378385771675801),(1234,2150175607069896720337866078683142),(1235,3800484194429417725972),(1236,1531279405153427481),(1237,1603340847750488100),(1238,7969961829224420925593),(1239,1603340847884836949),(1240,2924841),(1241,118209782268051),(1242,1085497268072390820),(1243,1031448573240443021),(1244,1040435979809603753),(1245,1351139264590807057),(1246,64987511238528729869394067),(1247,1540278906014310419),(1248,3984951637365066612804),(1249,1612345298226176038),(1250,9187509997279993208996),(1251,9372067513856114540653),(1252,93694961032856553415655449),(1253,963870936913961112),(1254,4722875449007340650544),(1255,4722915984153839796272),(1257,576507487051014169),(1258,4501491993328126410772),(1259,124828342933037226151043154),(1260,1582191373794443236556237485244420),(1261,15385161077605872082964),(1262,1531291499445788692),(1263,1531277205324840980),(1264,4722938500502373802071),(1266,89462576871487292257280005),(1267,3984951637365536497684),(1268,136351724232836),(1269,486444291267649572),(1270,15237474508083852247075),(1271,972894630655066260),(1272,21103746035596512866902670477015252998),(1273,1477234008789229576),(1274,25502408801),(1275,208915800006715),(1276,1040449173949014168),(1278,549498534945849429),(1279,84626873656072022442270728),(1280,12618523306555163205702),(1281,84628017358724685071810568),(1282,1720444883154223166),(1283,1540284404982276166),(1285,132503903215776),(1286,16107995245),(1287,1540278907021344790),(1288,116561924366485),(1289,62870636635070971071570060),(1290,1126025815018324131),(1291,42374010673844837392577100161161027733),(1292,1053968221517553861),(1293,995415928669397190),(1294,14094388903002306986046),(1295,576527829023047712),(1296,8560320698771720708229),(1297,1531274456680013844),(1298,11585104776272170934322),(1299,136905372663977),(1301,7969961814379738636420),(1302,208915800252508),(1303,999917328870719511),(1304,140203505017022),(1305,7140254970161464508744845044105285),(1306,9408924974860010840240),(1307,1085498366912733360),(1308,4722915972607424217108),(1309,138001461469350),(1310,549495786166779945),(1311,968378385771675807),(1312,8449410519962276364451),(1313,1477236208819552264),(1314,761199607497760901),(1315,963802209785683991),(1316,71939609518613187676946601),(1317,12617996332616766644249),(1318,140200014905504),(1319,1126024166086426771),(1320,13208440776058035019814),(1321,1612345298226036774),(1322,1044928033423917201),(1323,115457138711704186299146302),(1324,70730720768154582065520804),(1325,314468810091802614296410963974),(1326,1080995317913796785),(1327,1144046261780881504),(1328,564565947804558441058688770196),(1329,954852741401976978),(1330,954860988544606360),(1331,115457138711690440658608183),(1332,16783471033654712688885118260884963334),(1333,31133566538780187379925000),(1334,963857191877664917),(1335,7896030720147173081237),(1336,1080995318115123374),(1337,465527381592427747897075036471949531414534),(1338,1603340847750594601),(1339,8892371079507813466281),(1340,1071983720075542694),(1342,1126028564334477490),(1343,7971754517008805719078215767605252),(1344,3726683694140282404872),(1345,9150553438945709146244),(1346,4722938490605561069636),(1347,11585104749883086422035),(1348,14093889002891899265055),(1349,462801633251041998659497548712663824072710),(1350,115457138711704186299146334),(1351,1004420374849577106),(1352,1053962173263708200),(1353,562185022451064310233414171834197842788407),(1354,3578983633061572427793),(1355,15975317263729329250329),(1356,631424984909496527175129948185),(1357,10920724719606218145817),(1358,14462814860124271362078),(1359,136904835653801),(1360,9224173766658688598148),(1361,153826074712310752356334116195437035700228),(1362,887299847174111366),(1363,1603340847750127651),(1364,59489240989777099030017306304992059417),(1365,10330428905398147907601),(1366,100617259638807),(1367,10920724715757591732232),(1368,9187487474327342465108),(1369,945851177082421079851427061822),(1370,140200014921878),(1371,17114259606),(1372,140200014921894),(1373,17114259622),(1374,51513588684947395550956777070414602265),(1375,972865490711134341),(1376,1062975419295498403),(1377,4538385486423817625668),(1378,564532698138107373520033136656),(1380,186923151433795),(1381,1585337444088905807),(1382,567611260840377074371177750556511704236036),(1383,115457138711704186299179070),(1384,8707908163813708038348),(1385,14093889002892771680311),(1386,1071984270166646947),(1387,7969750132551123648656),(1388,108211478892374323542409238),(1389,1085497817693896837),(1390,14462751817976563679278),(1391,195720251220009),(1392,1715922041267961924),(1393,1715922041267847188),(1394,137454121795731),(1395,137454121869459),(1396,119686534117683002794442758),(1397,1715933586945384473),(1398,10478164997470417002516),(1399,15237560105068705497138),(1400,16644464772),(1402,4722852928261028847701),(1403,12282265748),(1405,2810167),(1406,576527830096674857),(1407,62129655521305),(1408,70126220951332925597876389),(1409,70126220951332925597876386),(1410,195719848542249),(1411,1764762774112797123438590556241924),(1412,576507486111490073),(1414,4722915984153974243408),(1415,9150625510835545890969),(1416,576527830096814121),(1417,4722915984153504423972),(1418,576527829291515945),(1419,572019282465882160),(1420,887309743919513732),(1421,59152795997940253249619037013284012036),(1422,12282282134),(1423,255045269358192318780159606806),(1424,972894631594631315),(1425,1035928530884673684),(1426,1080992018975752295),(1427,12752183462),(1428,1535786853339791396),(1429,140204511191207),(1430,1121518367436087494),(1431,15237289858851003580454),(1432,4501491996627131056178),(1433,12214820918),(1434,990910679572963476),(1435,2576106208746360393272029276889094),(1436,1121523316177813670),(1437,8117540287063797284998),(1438,16711983273),(1439,4058747614812180889622),(1440,1126024166086713522),(1442,131957302051037),(1443,100617260679327),(1444,3800484193329771855908),(1446,188030850342991),(1447,3468402264857574424596),(1448,138665908974827849842021269512),(1449,4722875449007340650537),(1451,16711999657),(1452,1612349146651181143),(1453,1121528812728401960),(1456,1860047126156558406),(1457,1607845547023835206),(1458,4722915977555696328740),(1459,1085496718316322982),(1460,7969880733091825352837),(1461,15237506057473788264470),(1463,9408965508355631825110),(1464,1603340847750594637),(1465,1062975420436217989),(1466,990910679707459780),(1467,4058747620859159560260),(1468,1540282755446382662),(1469,262473817026211139639362863110),(1470,819742003801809045),(1471,72846303851795112734556294),(1472,1053967671761666148),(1473,3800484194429417340950),(1474,1603389776487817314),(1475,972894630655066265),(1477,38690127719664211100139600),(1478,1477237308465479688),(1479,972894631594852445),(1480,4722915984153370034224),(1482,1585337444088922137),(1483,1121522212639391896),(1484,194072393236572),(1485,2576145827663652890332513010057222),(1486,208915733028972),(1487,596757829656321447083443396813),(1488,77078208564475834322567336),(1489,2924887),(1490,1715930838434611236),(1491,1148548759615365279),(1492,534855083154316699033710788742),(1493,3800421123141765742617),(1494,761192459732680849),(1495,549498534006267929),(1496,576522881958944816),(1497,30528513261087874732965896),(1498,1072082370223998997972037869576),(1499,1117018613012013202),(1500,1711438235668717669),(1501,11437553315291882373142),(1502,572012684523528254),(1503,302088503152122024917348048946),(1504,4722915975356807348249),(1505,140203706245335),(1506,1603343596663906340),(1507,576527829023047705),(1508,4501460468130734817300),(1509,549494685715570713),(1510,572019281996062756),(1511,12618144956902162350102),(1512,115457138711699237825372215),(1513,576527828217643033),(1514,572019281996062768),(1515,8892375593004522053808),(1517,3984911097821728825364),(1518,1044931881915957381),(1519,4538362960727622598678),(1520,1148518522240229545),(1522,25502294113),(1523,2039931),(1524,534854480019477871838830043234),(1525,8412688192243150135444),(1526,959382730449256582),(1527,62129185759257),(1528,1585337444088922129),(1529,999917328065290387),(1530,36875853451942889156657174),(1531,124826092376219787239112763),(1532,1071984270166532259),(1533,572019281996030039),(1534,999917878962077875),(1535,8560050449808729768068),(1536,1117025214645706970),(1537,1040457421293019305),(1538,68916741670855888057041033),(1539,1860047126156468246),(1540,136353602519124),(1541,131955422699664),(1542,7969750128702631608452),(1544,534854781218009700555769921681),(1545,463918594066292761),(1546,7584096281),(1547,1144046255203950617),(1548,549494686453825577),(1549,8412688192243149996169),(1550,1711429988056309852),(1551,1481740909032292390),(1554,125905155538984),(1555,65287639426802823352459300),(1556,7969714099905545527432),(1557,1144036915731415198),(1558,9371747719248365011076),(1559,576527828351885332),(1560,1085496718383685796),(1561,71335072983983906331328644),(1562,67076988043349),(1563,1085498367650930864),(1564,11437553315291949621286),(1565,136903761911961),(1566,1603343596529418276),(1567,139654084690049),(1568,1720444883154165822),(1569,136355549839469),(1570,132506520461478),(1571,140202162446489),(1572,140203706269879),(1573,95668317397126),(1574,93695551328666912121233430),(1575,9150625496539746943108),(1576,1148548761293144223),(1578,77077913403051059457556614),(1579,7933059319033064849561),(1580,99141657404559870964989956),(1581,27985436769),(1582,136350784594066),(1583,7896161319036190990376),(1584,136350314733717),(1585,92370050875529),(1586,123),(1588,977398777151930452),(1589,97867541979269),(1590,11946721301),(1591,963863240063991894),(1592,1008899236337696864),(1593,72543371168378787367411796),(1594,208915800137820),(1596,75264524362853801224372358),(1597,6752057826763862630485),(1598,564565947767651419570452988041),(1599,13208332683068834242601),(1600,136354811125906),(1601,93696436957031684236566569),(1602,75264155698214696578891944),(1603,11007107219),(1604,2150158270771006118232481115291654),(1605,8560320691075139526788),(1606,999917878961954963),(1607,450611),(1608,136350516002856),(1609,572019282331623472),(1610,1540287703718486101),(1611,1080989815724458096),(1612,10921224619164856254472),(1613,7969754636150751002769),(1614,14646958014196714102818),(1615,55312857716849562668933140),(1616,121510666338513),(1617,855784546259722390),(1618,1540282205959020614),(1619,69521499733056581682929689),(1620,1008923425392205920),(1621,8892375604549595537584),(1623,136353737359509),(1624,97867541962899),(1625,8523418200130002264198),(1626,421967250374600801396880600083942627999748),(1627,118210252169369),(1628,89070643503128),(1629,132505513148456),(1630,15906668763),(1631,963858841145106578),(1632,1031440324218732678),(1633,11068532865424234455076),(1634,12987084341975846617113),(1636,1121517267924459716),(1637,209463878131753),(1638,1860040527677186098),(1639,972895730300248087)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2446302,get4 s2446302 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2446302 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x168c3df871f16dd 0x2cf43d683ff0f8e 0xcec19c808509b2 0x34001800b0ea2) (w 0x1ed43e989110f9e 0xce40428047008a 0x1f4c48887cf0676 0x138627081988a2f)) (q (w 0x24542d5c40509b1 0x214041807d0a2e 0x34c1ec45178fa6 0xd843e984050e97) (w 0xeda3afc12906ba 0x110c18081ad1652 0x4a42a985710f8e 0x21c43ff83b68f5b))) (q (q (w 0x1ebe180864f0886 0x1eb43e781290aa6 0x1e1427047b58736 0x1f3c3da87c70e06) (w 0xffc3df839b0f5a 0x1e9c3af875309b2 0xa3c02387a30a2e 0x1d4419c87d30e8e)) (q (w 0x138600680030016 0x7c460987850f95 0x1f4c3a3828f008e 0x73435a8a9a8a2f) (w 0x96c2fe81990ed6 0x2e5c3d387850566 0xa3c02380450c9e 0x138408387d30e8e)))) (q (q (q (w 0x2c3a88383076a 0x15ca381c00d0006 0x1c0e09487030b52 0x15c43d3899b0f8d) (w 0x1d1c38187cf1222 0xc00587510252 0x2252381c4e1001a 0x1f2c5d087d50c96)) (q (w 0x15c43d3893b0566 0x1d4414780471222 0x41c00680030016 0xd7466487bf09c2) (w 0x1c0c48a812906c2 0x1f4c03e80850106 0x11459c475f8e8e 0xe92022c7d3008e))) (q (q (w 0x66460987a70a56 0x1163e98747008a 0x1e9c38e84930081 0x2c6098bfb0636) (w 0x1f4c3a3800d0006 0x1063278383020e 0x33243df80450ae5 0x2454094836106ba)) (q (w 0x1f404280830e06 0x4a63af84e10fa6 0x11602281fd0f8d 0x15c28b8bb30f8d) (w 0xe6c3a380e30566 0x10043a983fb0f7e 0x101c65c800b0006 0x7f600681290fa6))))) (q (q (q (q (w 0x1efc0fe80370f4d 0x10041fd8cb90ea6 0x2c3e784d9080e 0x4a43e9800d0006) (w 0x1e9c0fe84d88253 0x662094c1291222 0x13fc29a41fd91f2 0x1486290819889c3)) (q (w 0x66228dc51b0331 0x13fc18f45359172 0x14be27f852e863f 0x6622b9c4ff0b4d) (w 0x13440cc44cb8996 0x16662cc819889a3 0x662288c5110331 0x144c0cc45158a2a))) (q (q (w 0x146628c81988a27 0x168a0f7c4ff03dd 0x13fc0f645a389fe 0x14ce27f853283db) (w 0x662292c5250331 0x148c0cc451f8a3e 0x169e27f87088a47 0x66228ec51d0331)) (q (w 0x7840cc450b8a16 0x134e269819883c3 0x6622c9c5930331 0x16840cc459f8b3e) (w 0x143628681988b43 0x6622cdc59b0331 0x76c0cc41e783ce 0x143e287819883b7)))) (q (q (q (w 0x6620efc1df0331 0x7940cc41e983d2 0x1c0e486819883cb 0x662384ca490331) (w 0x28d40cc475f95aa 0x1e9e27f8b228f47 0x6623d6c8f50331 0x2e840cc47b59606)) (q (w 0x1efe5ab81988f6f 0x6623e3c9b50331 0x25c40cc40ed81da 0xf9e1f381988f97) (w 0x6623eacb670331 0x29e40cc47b38f66 0x20a662781988fff 0x25da416c9430331))) (q (q (w 0x28c40cc486189fe 0x222e5bf819890e3 0x6623f1c7e30331 0x20c40cc489593f2) (w 0x22de58781989063 0x6623c2c7850331 0x2c040cc48b9990a 0x155e27f85569177)) (q (w 0x66247acc030331 0x2fe40cc48f99372 0x245e4bc8198921b 0x662498ccb30331) (w 0x13fc653493b9526 0xb7627f82dc927b 0x6624a1c4ff14e1 0x29dc0cc47f78fee)))))) (q (q (q (q (q (w 0x25de4cc819892e3 0x6623ddc4ff0f75 0x13fc123419990a6 0x1da627f8768848f) (w 0x2972261c4ff0985 0x13fc427485389fe 0x1f3e48887ce89ff 0x24541fd872f006e)) (q (w 0x1f404280830802 0xc26c84070e9e 0xde3e9800d0016 0x15c1598bb30e45) (w 0xe6c01b86df0a2e 0x1cbc48a874f01c6 0x13641fd8401080e 0x1f400680030016))) (q (q (w 0x1f4c3a380850106 0x1c8c4c187d2806f 0x145e001800d0016 0x30d428b87310029) (w 0x2c3a8883b0c12 0x111401b800d0006 0xc00580370ea2 0x2140418915001a)) (q (w 0x2c00186df00fa 0xfdc4794517801a 0x10e3e980470086 0x1d3c41d82730089) (w 0x1f4c3a385a911ae 0x2c36f80430e5e 0x11628b8003001a 0x1edc60988d70e9d)))) (q (q (q (w 0xa3c3e980470e3a 0x10c39786df0e8e 0xc02280150a2e 0x1f4a022c00b001a) (w 0xdd43a745ab8b56 0x1d1c022864b0b56 0x1cbc36f80370ea2 0x3400185170086)) (q (w 0x14941d240458016 0x1c721bac0450fa6 0xc0438f839b0f52 0x1cbc48a8bfb0636) (w 0x1f426c83ff080a 0x1c8c25f80850106 0xe941c183750a56 0x1d4402287cf0fa6))) (q (q (w 0x34001800b006e 0x1c8c2b087ce89b3 0x2c00180450a56 0x145e3e983a5001a) (w 0x270439a8501165d 0x19041608517135e 0xd1c41d861504e6 0x1d1c094857b1786)) (q (w 0x1f3c1c18375097e 0x136420584930ea2 0x20c48a8301006e 0x14ac391807d010a) (w 0x2c02287d3074a 0x1c2a094c00d0006 0x14ac39183750c9e 0x24543a887cf0706))))) (q (q (q (q (w 0xdc03e80850106 0x4a402287d3074a 0x34001800b0e3a 0x14ac39187cf0ac2) (w 0x340058003008a 0x1cba094c7d3074a 0xdd409480430082 0x1d3c01b87510f9e)) (q (w 0x2c001804509b2 0x15843854041801a 0x2fec3978559122a 0x10431385830c9a) (w 0x214041807d008e 0x1c8c1ba8747051e 0x1f3c1d283830a56 0xc26c80370ea2))) (q (q (w 0x1143e9800d0016 0x1eba001c7d30bf6 0x193c180855f125a 0x17944ea400b8886) (w 0x2774311400d8bbe 0x167416c8644806f 0xee01d896a8083 0x10e265851d09f1)) (q (w 0x11651580f7157d 0x222023c24103d5 0xc2d3407d8006 0x216001885c8107) (w 0x21a2044c003013d 0xc436409f8006 0xd1e00188768253 0xbd219bc003066d)))) (q (q (q (w 0xc1a142f58006 0xd0600183408687 0xbc217bc00305ed 0xc55042f18006) (w 0xe96001862086eb 0x1eb2135c00304d5 0xc58c44d98006 0x145e001891a8a03)) (q (w 0xf9a2acc003123d 0xc61643e78006 0xcd600183348b4f 0x315219ec0030679) (w 0xc44545ab8006 0x1b7e0018ba88c43 0x20c2385c0031895 0xc3ac471f8006))) (q (q (w 0x1cc60018c788e47 0x2cea3a3c00317d9 0xc498474f8006 0x1ea60018aa48eb3) (w 0x46a3d6c0031981 0x10e43f740038006 0x2cb4446411b9152 0x2b623d7c46308d2)) (q (w 0x49a3dbc70d11a6 0x2a7c47947cf81a6 0x23da3e9c3f70dba 0x2adc4558c3f0f5e) (w 0x20e444b86090896 0x20e602989f29063 0x20c2427c69d0e1d 0x225c071882102fa))))))) (q (q (q (q (q (q (w 0x100444687ef063a 0x3642fd87d3080a 0x20c61a382e68fa7 0x21764b88061068d) (w 0x17d2434c31d0a29 0x27a436c4d30506 0x10f43fd409f868e 0x4a4242807c90ef)) (q (w 0x222e2cc863e890b 0x18c201fc27d007d 0x201444b863184b6 0x23de44d852b0a4e) (w 0x244644b8c931135 0x32fc080877d05cd 0x2c9c4af81e3001e 0x96c48882d711da))) (q (q (w 0x20144c188970aca 0xfdc0838805127a 0xa32488cb3d0bf6 0x1eb41e14915879a) (w 0x24440fe43c3875a 0x1ed63df87b49223 0x1ab415c814309b5 0x96c0d6877b11c2)) (q (w 0x15c3e0884710c6 0x2014071855f0566 0x1ed42908525112e 0x9f413f881b00ea) (w 0x2ac448888930be2 0x50e1fb831d076a 0xacc0e188fb1035 0x15c083877b03ee)))) (q (q (q (w 0x864583810a8573 0x8b45538147028a 0x136c4c989bb0452 0x1ab435986b70e6e) (w 0x5c12d80750572 0x157c4238863000a 0xa340d18057112e 0x224c654828d0382)) (q (w 0x16da0a2c8051222 0x15ec0d684e50642 0xa7c1f081c30a32 0x1d8c53a85e30bc2) (w 0x1abc468870d0e6e 0x96c3bd86ab0d5a 0x225440d80e30566 0x157c02b814509a6))) (q (q (w 0x14842928897100a 0x2ac44888893020e 0x50c1fb831d076a 0x1eaa0a1c5fb0bf2) (w 0x2b4c54681d302be 0x234c3c78a5114ae 0x97412a87810352 0x2f545ce8b1300ea)) (q (w 0x157c30187c110c6 0xf5a0a2c5830c92 0xbe43868a0114de 0x2a0439a84350386) (w 0x6b412b8a3d11aa 0x12fc03a86090ad2 0x24f402b827d0636 0x244444983f7020e))))) (q (q (q (q (w 0xed42fd8ab10286 0x2ba4029810e828f 0x124c48480ad0d16 0x41c3e088631136) (w 0x225a15cc0e30636 0x195c15c81451196 0x38c1398bf50746 0x32a40c989cb1036)) (q (w 0x41c3e088470172 0xed4558831b07ee 0x12fc4bf80750c12 0x17ec0a388050286) (w 0x226a0c9c9111126 0x232c2498897028a 0x1a2c0884145900a 0x226c029817b1212))) (q (q (w 0x195c05682c715d2 0x9cc33f8bf50746 0x1f04423886301c6 0x12fc4bf86090636) (w 0x297c0e18ab8815b 0x68c44b8b1311aa 0x206c13e8af71196 0x15a40c98145015a)) (q (w 0x51c40280750c12 0x224c0a185fb1562 0x2b608383b51222 0x214c2d181c505cd) (w 0xfa41f286450a96 0x51630487c88287 0x64e43d814780ea 0x14ac3bf41c5815a)))) (q (q (q (w 0x71459e88928573 0x1de455e43e5900a 0x320a2a5c2b304e6 0x50c16e47ab8566) (w 0x9f4649889b05ae 0x221c2fd854b1036 0x234435a87050392 0x188c3c0878d0f0e)) (q (w 0x218c2d4856504b6 0xf940f88107108e 0x21ec22880750c12 0x260c44b40ad815a) (w 0x7f40e28893015a 0x1eea056c1c51126 0x1594311414381de 0x23644c1889708a2))) (q (q (w 0xc6c5078bdf0e1e 0x1fa446b887b039a 0x3c444381c5815a 0x50c40d880501b2) (w 0x2b43f481bb03fa 0xf96228862285bb 0x118c2bd82e50c89 0x1c344698c950a12)) (q (w 0xf9418d81cd0f02 0x18742d68b8c8f6b 0x234c46c86ed0a12 0x7dc35586ad0d66) (w 0x2f9c3da81250092 0x23dc44b856504b6 0x21ec0e681a30a4e 0x221c18d880511ae)))))) (q (q (q (q (q (w 0x6ec0df8c0d07fe 0x17e405687e90516 0x1fa40a1881b05ba 0x1d440dd81fd015a) (w 0x235c0c94143837e 0x1fa40a181939126 0x101435c4143815a 0x2b43f480750c12)) (q (w 0x144216ec5fb0abe 0x271418e89770622 0xb242ab852b00be 0x1c0c61d87848593) (w 0x190417281248623 0x17b40e288f701b2 0xc442fc83ff110e 0x224c164880511ae))) (q (q (w 0x33c57b881b05ba 0x321c3a88c6b0be2 0x7160a180ad0fd2 0x14243a188d907c9) (w 0x714443857b0636 0x15940e6860907fe 0x17c416488050622 0xb7444988d710f6)) (q (w 0x2bdc40d8c6b00ea 0x1fa46438751019e 0x9ba0e2c143015a 0x4a417386410486) (w 0x17ec0e2805b0246 0x159412d8c931136 0x235c16488050622 0x17c42d482dd1126)))) (q (q (q (w 0x31ac0678af70bda 0x1fa40a18c870ea2 0x179c63f4123815a 0x224c402887b0736) (w 0x260c46588d7110e 0x48c44b81991342 0x9c440d80750c12 0x1d440678c6b15ee)) (q (w 0x2b43f48143190e 0x1cdc18581a68247 0x1d0c2b389bf1186 0x7cc42683bb0602) (w 0x73418d84bf18fe 0x149c0db8c8a8287 0x218c1da81431126 0x225c00387c1108e))) (q (q (w 0x2b43f489a1110e 0x224c6328c7a8287 0x21ec0a1881b1306 0x225c4d0888711ae) (w 0x130a0a1c0ad0fd2 0x48c0a185a903e2 0x26845118886838b 0x159431187870e0a)) (q (w 0x2e40a180750c12 0x7140db828d08a2 0x2b43f4812304fe 0x50c46b887a8287) (w 0x221a0a1c0ad0fd2 0x157c25f89e71342 0x21ec05687e91126 0x71426782b8838b))))) (q (q (q (q (w 0xa3406980b9000e 0x3c0a1880518e2 0x2b43f4812304fe 0x17fc0908948838b) (w 0xa340e288970a5a 0x1fa40a1880518e2 0x48c13f800f015a 0x48c0fe81928247)) (q (w 0xf52056c0ad0fd2 0x3cc56b41238f52 0x64e26782f68287 0x4920e2c31b17bd) (w 0x2eb438583470552 0x22d2121c27d1256 0x15a431187870e0a 0x2512154c4510736))) (q (q (w 0x17c47742b98482 0x6260c48c9a8593 0x226216ec2731999 0x29541a340ad815a) (w 0x1662188c1e111f2 0xf961f58645063e 0x155e13f81b30519 0x6cc0ed85230e4d)) (q (w 0x18760f682aa8bcf 0x23644618451006d 0x26cc16981ec8d73 0x1d46069828c8e4f) (w 0x2642242c6170909 0xef618083bd0bc2 0x140c37982391939 0x1e1625f895314a6)))) (q (q (q (w 0x24aa29ac85d0a69 0x46638581dd0232 0x24ea31ac2c70c69 0xdec45747b5858e) (w 0xdac1b785028f77 0x1c3446983dd0bc2 0xda402b83290dca 0x2dda3e0c36d06d6)) (q (w 0xdac1b484bf0602 0x12fc3a047e986de 0x21bc433855f0c9e 0xdac1b4852d0a56) (w 0x1fa4433452b86de 0x2016327886e8e83 0xe6c22189830cc2 0x1fa442f80ad10ce))) (q (q (w 0xdac1b483ff080e 0xe6c395466186da 0x100620080ac8e57 0x2b21fdc3fb0159) (w 0x100c0564407880e 0x127e24f80ac8807 0x2b222bc4570159 0x11f4056438d871a)) (q (w 0x11e623c80ac88fb 0x2b223dc47b0159 0x11fc05644818902 0x128625080ac88ff) (w 0x2b2251c4a30159 0xe4c05644a98952 0xe3e1c780ac8727 0x2b2258c4b10159)))))))) (q (q (q (q (q (q (q (w 0x12bc05644ab8956 0x129625280ac895f 0x2b21fec3fd0159 0x129c05643f587ea) (w 0x6360c680ac894f 0x2b2256c4ad0159 0x11dc056445588aa 0x61e0c380ac88ef)) (q (w 0x2b20c2c1850159 0x62c056418f831e 0x12ee25d80ac8317 0x2b2259c4b30159) (w 0x12dc05644b5896a 0x2b625c80ac896f 0x122222dc48f08b5 0x123c2454489891e))) (q (q (w 0xe5624783948917 0x103a205c48f0815 0x123c22c440f891e 0x1176247845c88b3) (w 0x10420c8c48f0321 0x123c2044411891e 0x123e3248bb88813 0x2e7a25cc52b0a49)) (q (w 0x183c0ac45258672 0x8d6307823482b3 0x19f2295c60911bd 0x166c2eb467d82ee) (w 0x63c40dc07d010a 0x211e25984bb02ce 0xdb41b583690e55 0x1ff459e8ac486db)))) (q (q (q (w 0x21761fd85fa8e57 0x12ca431c90310e5 0x17ea43dc4b50142 0x224e43988878802) (w 0x49a089c3a90225 0x2fac57b4897831a 0x2266069840514c2 0x21fa44dc8d710e5)) (q (w 0x1ba443788670ec6 0x1f0419485210a3a 0xda425c87fd00ae 0x217c439836f06d6) (w 0x226c3f0889310c6 0x217a1b7c8730bf2 0x1ff448181990f82 0x21bc46b88cb0fc2))) (q (q (w 0x224c439836f0c9e 0x1f8433085fa86df 0x12e61b7885b0f82 0x216c0fe836d10cd) (w 0x12e4395466186de 0x1dc03986610fd2 0xcc4197832d00f2 0x1d02330c36f10b6)) (q (w 0xdbc42d87bf167a 0x260c40283fa8e57 0x198442f47418bf6 0xdb442d46618e82) (w 0x1fa4290436d86de 0x210c1fd864f10de 0x17e4330886706da 0x1e403b80730bf6))))) (q (q (q (q (w 0x216c198832f065a 0x7f4562466186de 0xdb442e88428e83 0xcb403c807700e6) (w 0x210a1b6c331065e 0x1cc2fd84b907f6 0xcbc196807900ee 0x1cc1b687410662)) (q (w 0xcbc196807900ee 0x1ce39587fd0662 0xca44d080570fc1 0x1ca438686e9169a) (w 0x1cc2218acb0e4a 0xdac1b4872b0ffa 0x1ce330836f10b6 0xc4203bc1bb190d))) (q (q (w 0x1e613e851f0376 0x13aa039c07310e5 0x16ea188c559068e 0x14fa194c58504aa) (w 0x230c35c83bf0aa6 0x10cc2fa432d88a2 0x10ac3b0432f8862 0x178c14b85068663)) (q (w 0xdae043877c86d3 0x30e414f8a470fb5 0xdbe04282e686db 0x10ae15680ef1051) (w 0x96c218c6ad0ce9 0x7844d9831c8973 0xe3425d44eb91ea 0x66e0cd81ec8a7f)))) (q (q (q (w 0x27622ddc0731191 0x1cc4ae466180e6 0x1cae03988488e53 0x1bca32dc0730cb5) (w 0x1cc03d46f380e6 0x19ce039867280f7 0x197a33bc0730ced 0x1cc370465f80e6)) (q (w 0x1d0603988fc8dc3 0x1f7a166c0730599 0x1cc574476180e6 0x1f060398abc8efb) (w 0x2a2a3edc073160d 0x1cc23847df80e6 0x1f8603988c688e3 0x20ca3f4c07316f5))) (q (q (w 0x1cc07547fd80e6 0x20160398cb481d7 0x23021c5c0730715 0x1cc37a482980e6) (w 0x69e03981a68deb 0x1fea419c0731911 0x1cc53447fb80e6 0x21260398acc9087)) (q (w 0x21da42dc0731635 0x1cc2a5485f80e6 0x1ce03987848a97 0x1bca3c2c4070bf5) (w 0x9f42fa46e38dc6 0x219e42b870e90c7 0x21be2b28aff110d 0x112c60c86091079)))))) (q (q (q (q (q (w 0x6644518401097e 0x232c40789830bf6 0x522437c86f1156 0x2962439c1330176) (w 0x61c40d48779862 0x219c525481b831e 0x33c02d812490cf 0x4b460289ee80b7)) (q (w 0x28f243fc0d317d6 0xea443f48938c12 0x50e03f81429137 0x22be0e18abb102d) (w 0x217443c89c318fe 0x148412b873511a6 0x149c43e852d1002 0x152c40b48b58bf2))) (q (q (w 0x2ad43f288d10d6a 0xfa41ff87350e7e 0x20bc2fd848904ae 0x10408485ed0c2e) (w 0x148445a883f010e 0x149c43e852d1002 0x23062258a3c8a97 0x21842fd48c78c02)) (q (w 0x2004293887d118e 0x218645a85210a5a 0x234c5548273105d 0xacc4c286ab11a2) (w 0x6b425f8861102e 0x149c43e88c700ae 0x22d4290852d1002 0x218420585fa90c3)))) (q (q (q (w 0x2352430c8b50fca 0x205c43c81cd0ad2 0xb9c2e385170b56 0x218438584390582) (w 0x6b429085a90a96 0x149c43e852d1002 0x192c474454b8bf2 0x2274482829a8b57)) (q (w 0xa6e0e682730566 0x4c407081750cf5 0x18a421c87410fca 0x140c0e5862b0b12) (w 0x21e44dd831b1386 0x114c42e88d30d7a 0x1cd439f88c50882 0x2c142b48c190c96))) (q (q (w 0x20bc30781ad162a 0x149c400887d097e 0x20fc0cc85f90a5a 0x152c44285a90f72) (w 0xe4c25888308397 0xac414181ec8963 0x19ee04083948a97 0x6ac12982590cc1)) (q (w 0x15c44e8a9b0f22 0xe4c0564661839a 0x2b41d78ca090c3 0x220a45ac3eb096a) (w 0x263c3bf48c78396 0x232626581bb0a3e 0x23560c3818f00f9 0x20a246fc31d0a21))))) (q (q (q (q (w 0xb9a470c133026a 0x1f6c23848e9866a 0x1052238c08d0642 0x1d5432b86e101ba) (w 0x11c42db84750eae 0x2a9c10c83050bc2 0xd442728b0515be 0x136c3b18229045a)) (q (w 0x1abc38686b70e6e 0x6b42b086ab0d5a 0x7dc15988ae882b 0x15c59284150cea) (w 0x1ee441f81f1035a 0x1056313888110fa 0x1b8402980df0ce5 0xd346528b8d00e6))) (q (q (w 0x188c2d685850436 0x1e1c2a085030452 0x1c3446986bd0dda 0x1cfc39e873911a2) (w 0x15844b68b130e6a 0xcd2039c31b097e 0x14c106865b029e 0x150442d40538092)) (q (w 0x37c5da86c50e7e 0x2e3206fc273097e 0xc341c380b50e22 0x1c8402980df0cb6) (w 0x2fd41d083a30cae 0x2eac07181d10386 0x12fc3dc883f04e6 0x285c57b40538636)))) (q (q (q (w 0x9f45f08ab505ae 0x6c40d48053102e 0x124c03980538346 0x20fc20a88010f7e) (w 0x189c440887d0f72 0x101c3f285f917ce 0x220c42e88790bf6 0x189c029888080e7)) (q (w 0x124c43c87e517ce 0x21743df85fb080e 0x1cd42d78b6080a7 0xc6c029896d1626) (w 0x96c40087bf097e 0x158442e887900e6 0x220c5f3887d1102 0x216c4d2837680a7))) (q (q (w 0x2fbc3f24073897e 0xbf403988791342 0x15f40d881a909ba 0x1ce43df8bc5097e) (w 0x8c412e88010e1a 0x273c57e87810f0e 0x193c1c18371161a 0x15843dc883f00a6)) (q (w 0x220c5f3887d1102 0x18bc2104053905e 0x2e6c3fd88e10882 0x1784046801b02b2) (w 0xd442728b170bc6 0x2c5435d8adf154e 0x15840d6825b15fa 0x1e3c36986030c92))))))) (q (q (q (q (q (q (w 0x13741908b0c8037 0x1efc25f85830d62 0x1af439c801b1002 0x1e043c6878711a6) (w 0x1924301882f06e2 0x1ee441f8053110a 0x220c43e88810ac2 0xd5c05640538396)) (q (w 0x22c4024073896a 0x2d613e8940811b 0x37e0c3847f0159 0x21c20a7c3610aed) (w 0x175c2bb83930252 0xc363d18599186e 0x24a029c0531105 0x11e4445409380ca))) (q (q (w 0xb5407c82b0869b 0x13d41aa85d086a3 0x29342538644882b 0x11c616b82410496) (w 0x7b457b8cb114c5 0x2ad459384710336 0x2bfc649888505ae 0x17ec13e87e50aca)) (q (w 0x2cf4400825b0a3a 0x14c2fc88c71102 0x2bdc08b8ab48b07 0x1d4c5fd81b7110a) (w 0x26843b4840710f2 0x17ec28e8583007e 0x14c13e8b3d0bf2 0x45e44188c71102)))) (q (q (q (w 0x193c5f288f10bf9 0x220c203851d8706 0x14a2c1c8830bf6 0x17f22d6c883167a) (w 0x1d8c2d7c64f0706 0x2a6c43c86af10ba 0x7f40e6825b1826 0x231c44080531106)) (q (w 0x205c2d688010566 0x160c3f24053822e 0x22042d6880100a6 0x1bbc5114053918e) (w 0x1ba43828a0f171a 0xc6c3c087870e1a 0x3240778242822f 0x160e59e88ac8487))) (q (q (w 0xfc108826303dd 0x6ec003805f0fda 0x22b448188988423 0x98e2c180d30e8e) (w 0x2b0a2d6c27f0519 0xc0422887c90ad2 0x57411c838a8ba3 0x148c0f080ec82bb)) (q (w 0x228c0a2883c8717 0x98e13188850b06 0x9f40f08b470c41 0x98c43787f28b07) (w 0x98c60a87f28c43 0x22ac46588ac8ceb 0x2d8c4b646758cea 0x1754291857b0636))))) (q (q (q (q (w 0x271c5d746af8bb2 0x17e431080531122 0x182433a88ad10ba 0x98e41e82630fe6) (w 0x14066831707ad 0x19d626585128c43 0x1d820d7c1af13c9 0xa0452746b18d86)) (q (w 0x1aee1c683148d6f 0x2942ec836500e1 0x95c4d8889c8ddf 0xcda388c2b3035a) (w 0xb9a390c0cd01aa 0x132c27b4753831a 0x986130870a8eaf 0x12323b0c81b096d))) (q (q (w 0xce41c684b702de 0x1e8e1d682f48ec7 0x6160c5818500f9 0x83408c80611061) (w 0x1f6e13e84d88f73 0xd0c17b85a50ffd 0x20be32488ac900b 0x6e44c582d71009)) (q (w 0x9f447c82430366 0x14d40f087db0102 0x1843ed45358e3e 0x78438f8535041a) (w 0x140601885008a6b 0x22344488a511111 0x28e43c98ab28e3f 0x21d416b89808fb7)))) (q (q (q (w 0x2fec456480584fa 0x46241ec535100a 0x2fec38e411984c2 0x221400588a284c3) (w 0x20f446b8b3d17f6 0x20c238ec8050a6a 0x1d340778269175a 0x20f638e81191152)) (q (w 0x3cc153898100f9 0x20f402f8125107f 0x4640ee81d901a6 0xb8c415483d91ae) (w 0x20fa3dcc7b9066a 0x1ee241fc7b903ba 0x18404f483d907a 0x9f459e84090256))) (q (q (w 0x23b204fc83f0232 0xeec44f486f907e 0x1024296843910e3 0x2eb409582150172) (w 0xb041a382e300c2 0x14d441e809f10de 0x20fc3dc81c30232 0x20c204fc71d07b6)) (q (w 0x1ee408c8061040a 0x1c764388880840b 0x27c20381d918c1 0x1ee441f81250256) (w 0x1d8a04fc2050232 0x31821b1c07106c6 0x49413482150a5a 0x1ee40ec883f040a)))))) (q (q (q (q (q (w 0xffc63048318232 0x4943dc81d9107b 0x20fc08c82050256 0x22242aa874290df) (w 0x31a42038b3d0e3e 0x27c418886f111e 0x81409581250172 0x4643dc81c3107e)) (q (w 0x1cba04fc535100a 0x46604f802f0486 0x4645fd81bb0e39 0x98c29a809f0172) (w 0x82c2fc4119926e 0x31cc4424205949a 0x2c740e181188487 0x27c495870b040a))) (q (q (w 0x24ac38581251196 0x1841a382b08233 0x101a102c09f0402 0x46610284050232) (w 0x81409280d30811 0x155608c892b0e16 0xbc25883631425 0x24ac3858205024a)) (q (w 0xd8e1a38267013e 0x22a417581bb1141 0x22b405c853506c6 0x49401789e9156a) (w 0x27c495870b040a 0x223c2aa84031106 0x249c63042eb8232 0x814092811905d6)))) (q (q (q (w 0x814095892b0e16 0x317208cc92b0e16 0xbae04f811901de 0xd8e4518bfb113d) (w 0x27a175c5fb05d5 0x155608c80ef18de 0xcd439882a705cd 0x283c5d18932854f)) (q (w 0x15541b182430636 0x101406c809f0346 0x14d419a8a4d080e 0xbac001811d054e) (w 0x1cba121c11901e6 0x6f40da801504c2 0x101c52682a70486 0xcd4077809f0a6a))) (q (q (w 0xbac08e800301e6 0x4640778c910232 0x492001c09f03e2 0x24dc385812b107a) (w 0xc07b892b040a 0x634201812c8007 0x184c1d08bf4802b 0xbf42b589c0813f)) (q (w 0x47616a882a8233 0x2920dac3930975 0x176c15e41bd8726 0x4c43a042058bc6) (w 0x1b8454e4243826a 0xa9e2bd8b3e84c3 0x2032175c57b0b69 0xd843b143638006))))) (q (q (q (q (w 0x98c2ec8bbd0aee 0xd1c16b80990146 0x23e416085830716 0x9ac10781bb1142) (w 0x784291827d168e 0x83c64889b3111e 0x78413e8b4704d6 0x9ae40688a90a46)) (q (w 0x1c141c5c787091d 0x14d618085611272 0x30c29a87390715 0x9f447c82d7115a) (w 0x1fc4441880d04d6 0x2edc52a438b86c6 0x1f8c28f84eb068e 0x28743ff44eb83c2))) (q (q (w 0x20443c084bd0f1e 0x32444d9882f173a 0xb0416b88ad0c1e 0x9ac2b0883b03c2) (w 0x20341b184eb1142 0x20340f08b270346 0x21b42a8822084d7 0x169c1d484d30342)) (q (w 0xb4c06a80cd14de 0x9f447c8af705ae 0x13ac450838b04d6 0x786406836303c2) (w 0x7fc135ccaf15ed 0x9f45a3438b83b2 0x14d63048bae89d7 0xe2c44185651076)))) (q (q (q (w 0x9f451f888f09d6 0xcd416a83630fe2 0xe2e40682691152 0x13ae0be869313e9) (w 0x154626a89210be9 0xd741e884eb07e9 0x13fc2ea857706c2 0x302457b80b90aa2)) (q (w 0x228429787c91106 0xf6c456860304fa 0x15441d480d68aab 0x15545208221051a) (w 0x18c16980d9013a 0x1fc459382af1396 0x1241078abb04fa 0xd8c003800f041a))) (q (q (w 0xabe406838b03c2 0xddc62084630159 0x274386878f081a 0x1f416087010132) (w 0x24ac158839b0392 0x26cc1a880b1111e 0x22b43f8802301ae 0xa3413588831576)) (q (w 0x7841b1820d055e 0xabe13e880d0716 0x20ec228860f1791 0xd8c3f8839b0186) (w 0x6ec4508abb115a 0xabc64889b3111e 0xd743574555901a 0xf4c1eb86210962))))))))) (q (q (q (q (q (q (q (q (w 0x22841d684350896 0x1e1c39c896c8b07 0x2f3445485830c46 0x32bc41d860f0ad2) (w 0x26cc44785551106 0x6ec64881b31142 0x2aec45682af0346 0xabe406838b03c2)) (q (w 0x175c2ec854309fd 0xdc227fc5290726 0x12b41734555929a 0x169e1fa88f28b07) (w 0x12222edc8d505cd 0x24bc32286938c2e 0x68c57b46af85ae 0x242c450471f9626))) (q (q (w 0x29b441d86090e3e 0x193c13e8ab506c6 0xe2c15781dd0bb6 0x1c7e0f0880d05ae) (w 0x1a6c061817d0069 0xd63c387050f1a 0x193c57588371075 0x1cbe13588831152)) (q (w 0x22a438f88db1922 0x176c0ec83630fe2 0xb5c1c582af03ba 0xf92398c07f101a) (w 0x236c648826b0822 0x7742ed81d906c6 0x17ac1c5880d055e 0xf9616b87310c86)))) (q (q (q (w 0x234c1f289c3111d 0x22842b486230f02 0x264300896f0896 0x70c3988a4d0c86) (w 0xe2c15781dd0bb6 0xf960f0880d05ae 0x2ad403e816305cd 0xe2c15781dd04fa)) (q (w 0x2282398c80d05ae 0x293404c896f1706 0x70c447871f1152 0x3641c582af03c2) (w 0x1fc13e880d156a 0x26639883e508c6 0x1cbc0a2896f1141 0x9ac44185db1076))) (q (q (w 0x2654648805d05ae 0xb5c398809911b6 0x7741c583630fe2 0x26640682af03b2) (w 0xd2c11a89f10a09 0x2e5466285e50bc2 0x17401a80b91472 0x183c04587d110aa)) (q (w 0x1e043c788d30da6 0x1e2c39687870e0a 0xd63258443145a 0x2814231831f17e5) (w 0xd43a689950582 0x110c51687810f1e 0x9f4188826b1106 0xc2432b40358c96))))) (q (q (q (q (w 0x16342c4865b0e82 0x281431984e308ce 0x1e3c4f687391512 0x15a416087810f0e) (w 0x29c46d893f097e 0x68c0dd8c911142 0x1f4442a864b006a 0x7640e183630fe2)) (q (w 0xc4404581e1055e 0x20ec307827d101a 0x1fc201ac099115a 0x11a4301864b178e) (w 0x22b41b18035111e 0x233c1a340358132 0x19242a982e71152 0x2f2c5e98baf1142))) (q (q (w 0x180c13588830736 0x1f24450405d915a 0x192417388a909fe 0x1a82053c8ad0c06) (w 0x8d432f87410dea 0xe742f285e105f6 0x1a6c5768bd31612 0x1e343c486d30f1e)) (q (w 0x114405388dd0f02 0x220c3e888550186 0x22c456860304d6 0x235402e888f0622) (w 0xd8c3f8883b04fa 0x2640ec838b03c2 0x203415781dd006a 0xd1c1c986ee80bb)))) (q (q (q (w 0x22845e682e71152 0x80410181bb0372 0xd446a805d0346 0xabc0ee8099115a) (w 0xd640681e10716 0x87435186db12c5 0x105c311405d8b12 0x1b5c36986f70f02)) (q (w 0x106420f8b308133 0x217a04cc099057a 0x1b403580a784e6 0x516324855480d7) (w 0xafc11581410c45 0x1ce436986bd0f0e 0x182426f87350e7e 0x76620188968283))) (q (q (w 0x1e1c35e87390035 0x6e24787810f1a 0x13141bd804f1051 0x3941928327098e) (w 0x1edc3758a070a0e 0x1c04383870d11a6 0xc6c0e6839b076e 0x141c072872883c3)) (q (w 0x1c3446987b7140e 0x9ae12582aa8403 0x19142f686150b46 0x17e2157c2d70c86) (w 0x22e2188ca4d0a2e 0xf6c60987030802 0x8e40e9434b83e2 0x2dd211cc5030a0e)))))) (q (q (q (q (q (w 0x2142ea436387ea 0x12da1c5c6390902 0x48a1f2c04111aa 0x2eb2091c3a911b6) (w 0x5bc244440181b2 0x146c2ba44178c82 0x106626584f909f6 0x2bba20fc6a70cb5)) (q (w 0xfd41e9448f8a76 0x178442d44e38752 0x10bc0b4848889ff 0xeb41d4810482d3) (w 0x14ee2258924885f 0x16f220bc4170c7d 0x183c3da4555870e 0x1a8601a88228c67))) (q (q (w 0x25a2351c1df0419 0x79c3ff46a784ba 0x183c31a46ef89a6 0xaf421e88e08c6b) (w 0xfd41c047038c1e 0x316433786a88703 0x8ec11b42398472 0x156c2b586e0846f)) (q (w 0x19be1fa88e28477 0xf8c1d080e10e81 0x196a070c31b06ee 0x8e2354c65701ce) (w 0xdda11cc6eb0dfe 0x1c341d087330836 0xba437180588837 0x74e20f81d280b3)))) (q (q (q (w 0x180c22181ad16c9 0x5b456b42e98c96 0x3142371c07f0306 0xb9a37fc0850b8e) (w 0x59e16d864502ce 0x1a4e32286930c81 0x5b42a5c54b1569 0x40238fc2d7010e)) (q (w 0x2cac49482ab0166 0x1c7c24483450b46 0x18e616b82af0c72 0x29fa397cb99092d) (w 0xb3616782cd0fc2 0x258a398cc1f1485 0x23a3b1c273058e 0x11ac0ad408f812a))) (q (q (w 0x56e2628540812b 0x7ba2a0c56516a5 0x20404e87b5928e 0x175c61b83950146) (w 0x304461481888147 0xe5626982f68313 0xbca3dccc8f1391 0x1f8600980090022)) (q (w 0x28623f1c1bf15e1 0x3b6600882d01da 0x201630185690c45 0x192c0be8469143d) (w 0xb1c5de48118c06 0x20be0e588809057 0x226a0bfc17f0cbd 0x16ca418c3fd031a))))) (q (q (q (q (w 0x1052118c5bd0462 0x9742aa44158ae2 0x16f613987328aab 0x46237dc6fb07b9) (w 0x12a41c5411986f6 0x10646a81090082 0x176a1c5c70b05cd 0x20f604382db06d6)) (q (w 0x2c609580b10259 0x3032095c8e1057d 0x182c567483f96d2 0x21b617883d48c17) (w 0x11d2437c52f041d 0x1d043aa8091171a 0x1b7a048c5b30dc2 0x6820c1c0870306))) (q (q (w 0x87e26a81d7043e 0x13564d08a231119 0xe5a3aac2af1155 0x2b41abc4b506ae) (w 0x46c408888690e3 0x20bc481888d058e 0x1df433e865a8237 0x2bc38b88b290eb)) (q (w 0x195c09980bb0746 0x7440e7854f10ea 0xc6c5d5817d152a 0x1efc249889f0fde) (w 0x22ac59e888711ae 0x21443e682730236 0x20bc481888d0fa6 0x2bc38b83e08237)))) (q (q (q (w 0x9ec09980bb0746 0x2f3c2318754815f 0xb04620454f87c6 0x1d5655d8b271156) (w 0x43405c8af70406 0x1c5c47286690f2a 0x17e4443817d0a9e 0xc6c00187ef0fa6)) (q (w 0x436481888d0f7e 0x23940e187950ea9 0x227c2a787af1706 0x1efc59e88870636) (w 0x22ac446831d0fa6 0x2084001810d0926 0x20ec417811b1206 0x231450689ae821b))) (q (q (w 0x4343df89a90e0e 0x574192411b89ae 0x159c1f0850312ca 0x279c38688d30dd6) (w 0xc6c18087010e0e 0xe6c511871d134e 0x114408d885d111a 0xed43e684d7097e)) (q (w 0x46e08687bf0186 0x46e08d8b3d113d 0x20ec1f083691999 0xedc380870d11a6) (w 0xe6c18d84bf0602 0x268459e888d113e 0x1fbc00188210f7e 0x22a4086811b08a2))))))) (q (q (q (q (q (q (w 0x46e12685a2821b 0xdfc3ae817f0939 0x564569853d0b1e 0x10dc3968763046a) (w 0x1e043c586d30f1e 0x188a0aec44504e6 0xff425a417f95c6 0xda60dd83a48407)) (q (w 0x24d21bfc74710fd 0x27fa249c8d5023e 0x54c32d449d817a 0x313412c82530cae) (w 0x198454d87910356 0x54e0e68057113a 0x227a028c051155d 0x18a4284453d986a))) (q (q (w 0xc6c38688d3192a 0x163e3c288a88a9f 0x22ac2c888570d85 0xacc42e888d01c6) (w 0x1fbc41d810d1016 0x163e45488810b1e 0xc6c2a78aad07c1 0x1c04506870d03fa)) (q (w 0x20ec0e489d3175e 0x17ec13e84070fde 0x22341cd858f1042 0x2204455860310ba) (w 0x7b40fe458f9152 0x2ebc0808a0d001e 0x2aec55a8471107a 0x1fbc1fd888d17ce)))) (q (q (q (w 0x4343c2827d0bf6 0x163e454858f1102 0x15c1a58bb3113d 0x1fbc1cd80e30566) (w 0x17ec42e8407111a 0x163c410810d1016 0x1aba1a5c8a91102 0x1c7c1f4888d054e)) (q (w 0x30d444f81fd055e 0x2aec55a81c301b2 0x2f9c221810d04fa 0x1c5450342a78bf6) (w 0x163e3a187491092 0x2384232884f140d 0x163c28384c70e52 0x188c05f858f8aba))) (q (q (w 0x804380878109aa 0xc6c0f0830305f6 0x1f34446840b0736 0x734440844310a2) (w 0x102e139810d1016 0x1a445a886630cc1 0x267c061805709ab 0x102c1ff87ef0566)) (q (w 0x2f9c428883b04e6 0x20840fe81cd0bf6 0x202c440834b054e 0x2f9c29e88a9021a) (w 0x22041a584431152 0x434174880a854f 0xe14075440b913e 0x192c02b853b09d6))))) (q (q (q (q (w 0x14f440f87ee8a7b 0x8d41458043063e 0xe642f2839f02b2 0x2e448c8a3905f2) (w 0xa3c301810d1016 0x1c143c0878f0da6 0x28b43c5872d0f0e 0x15e444684430c96)) (q (w 0x3ec3d381fc8087 0x22340218af7192e 0x22a4086883b0af2 0xdcc3f740438816) (w 0xc7c15187ab01b2 0x21443e6815d039a 0xb1c139810d1016 0x1e3c19f846311a2))) (q (q (w 0x15e4446415d8f02 0x20ec32589f702ba 0xa9c45580431042 0x10e45488810696) (w 0xf420aec8cd190d 0x1f0a1b9c35d06c2 0x69a205c2b301c6 0x26fc4618737009e)) (q (w 0x1d0c39881f30ace 0x31fc18d884d0776 0x2e3a1ddc301039a 0x182435f86230732) (w 0x2294281456784e6 0x1afc37d874308c6 0x270c14b87d88d23 0x234c4eb8733141e)))) (q (q (q (w 0x12fc1db87010e1a 0xa5e18d839b0602 0x12fc2af8b850acd 0xee22afc8d90e6e) (w 0x1b422b3c39f017e 0x14a461840018002 0x1b46086880a8d7f 0x1aba055c0ab074d)) (q (w 0x21ac15786390e3e 0x2e9c35742af821a 0x2a3c321463985ae 0xac415585ed050a) (w 0xb5c2fc86390a1a 0x5f426d89748d5f 0x1b4450681ad0896 0x15c44f88d70fde))) (q (q (w 0x2084159888d01c6 0x7f436887ef0d5e 0x240c45588d7055e 0x22ac153864f0c96) (w 0x1872153c64b0c9e 0x152a157c00f050a 0x32fc188454b85ae 0x1fdc2ce82af0a96)) (q (w 0x152e16b831d0c72 0xfa662483e90bf5 0x1a4a30ec31d0fed 0x1d4c043859d1342) (w 0x14b4041438b8716 0x163c31140838332 0x80438087810ace 0xe6c100c2fb0606)))))) (q (q (q (q (q (w 0x182444481e10636 0x9cc3c289a10886 0xb5c403881d039a 0x72c1c5883b0106) (w 0x1f1442588d70332 0x195c0bc865a8107 0x217447388c7017a 0x1e44088801d04a6)) (q (w 0x2a6c3308889021e 0x212c60980570536 0x734094808b0f8a 0x1b244c986c70cc6) (w 0xb043f582b31312 0xb5c40e883b04e6 0x13441f385fa817b 0x30dc5e18b810c2a))) (q (q (w 0x2f42cc85210c3a 0x201a0bcc08303e2 0x29920bcc1791196 0xfa42ce81ed0336) (w 0x2aec13e81991206 0x152c23885da8717 0x17ec4768abb0716 0x30c26a899e8717)) (q (w 0x222447388c707f6 0xacc0e682731756 0x20ec02b838b103a 0x232c40385fb0332) (w 0x212c04187eb02f2 0x2f9c2218c348107 0xe2e0a381ca82f3 0x2d221f3c7b50425)))) (q (q (q (w 0x325420383250922 0xc0418d8c270736 0x1cf437687350e1a 0x195c3be43259266) (w 0x11c617884f887d3 0x72a248cbe71181 0x235c3c284d582f2 0x18764c180830b1f)) (q (w 0x112c5b587810c45 0xc6c0718be70ad2 0x124465d87f50fae 0x1abe0cc88cb0a96) (w 0x1abc1c5c8870715 0xfea38ec9830106 0x1c741fdc90309aa 0x15ec2e380830c3a))) (q (q (w 0x1c762fc85fb1306 0x105c26ac90309a9 0x21404185d50726 0x1c7432082db0252) (w 0xfec2fd471f9306 0x17e438f85cb0106 0x105c1c543fb9306 0x16fc2e5808307f6)) (q (w 0xfee2fc89830e3e 0xf9431d84a705cd 0xf5c06a806687cb 0xc9220bc82f0872) (w 0x5e420b471f835a 0x17ac46585a9014a 0xb041ae83650106 0x28dc1f286930252))))) (q (q (q (q (w 0x17244c186150aee 0x16fc2e581670bf6 0x59c34982e50bf2 0x18542bb8a3707ca) (w 0x172c2e485bf1306 0x13542fd83fb0bf2 0x15dc0418a3707ca 0x260c2df85cb0b92)) (q (w 0xfec30a85f90bf6 0x20a4470869c82cf 0x131c26280bf0e1e 0x1a441818b4f16f2) (w 0x191413981e108c6 0xc6c1cd8129103a 0x9b428b85c70692 0x20c4038b811112))) (q (q (w 0x5e4221884b0f8a 0x232c46b89a10396 0x20ec2fc81991306 0x4a61fd86150c02) (w 0xd96444868f0fd5 0x20e443a43e58922 0x20a432b86e90b16 0x188c04f80af0f0e)) (q (w 0x38c1a4844b12fe 0x1abc18d867f04e6 0x1f5c54884bf0ad2 0x1fe465d87a50fea) (w 0x232c2a583e5100e 0x185430081991306 0x27e094883b07f6 0x20c40380bd0dfd)))) (q (q (q (w 0x27c48181cb02f2 0x6644c188cb0252 0x1f241b2409f8bf2 0x2f40a38806817b) (w 0x217402081cb0622 0x59c04f8407110e 0x260c46583fb0c02 0x20a020c5fb0332)) (q (w 0x121413689830716 0x27e02086170212 0x1b411d80210df1 0x30418281b1009a) (w 0x2c7c0e887770ce6 0x2a6405782c10cfa 0x1fd433f827301c6 0x1f5c18d809f0a96))) (q (q (w 0x232c3fc8cbb0f4a 0x12fc04584131076 0x424242826d0106 0x6644c180410c2e) (w 0x20c24881988043 0x424242826d1306 0x187401080410c2e 0x1c7431f8bc308f2)) (q (w 0x185c084848504da 0x14b440340218082 0x1c3407040418a4e 0x1c7c2bc88a2809b) (w 0xba444440838042 0x14c01080831122 0x20e2fd88d707fe 0x235c4d08c5f101d)))))))) (q (q (q (q (q (q (w 0x8e204fc0210006 0x1bec00e871304f2 0xc6c1928c95134e 0x2064180839b08d2) (w 0x289c20283ff105e 0x20743fa860f097e 0x20c41d809f104a 0x66408380210b52)) (q (w 0x173c37180ac803b 0x2b5a041c18d010a 0x123204fc07f02d6 0x2b425d84231342) (w 0x1d4c04f80210726 0x63451385ff0106 0x206205ec01d080e 0x20743fa885d0e3e))) (q (q (w 0xb0421c80bd068e 0x17fc29080830ea6 0x16a400e8407144e 0x1403280b0803b) (w 0x15e44d088888163 0x163c45182c70872 0x1e1400e80210b52 0x2a5a00ec9831076)) (q (w 0x2f600e87eb0566 0x3062070c24905cd 0x203c41d844b0c12 0x228c0cc88cb097e) (w 0x2242084c0211306 0x15c42e81ad14d6 0x14b4290880f097e 0x221c41783010bf2)))) (q (q (q (w 0x1fcc4c188a30212 0x862d4801d0042 0x84084c6030f91 0x153c5568b6a8253) (w 0x7245a787010c52 0xc6c5e984510186 0xd94444827d0736 0x1484094880710ba)) (q (w 0x180c00e85270a5a 0x84a094c5f90042 0x221c0e5416785a2 0x13439241298252) (w 0x13e2026c37b070a 0x260c1b24179922a 0x1e345164213803a 0x20bc40e8443017a))) (q (q (w 0x16a410989031306 0x2f601081290c96 0x2f4020c0410bf1 0x2e54026849a817b) (w 0x16342c4831b02fa 0x4a4325846913c2 0x260c42587c50042 0x2f02026c04100ae)) (q (w 0x110c010864b0c06 0x1344448903105e 0x84e09485a91306 0x2f4c29e85e50469) (w 0x1e3c36986030186 0x25543c5872d0f02 0x192c41b87870e0a 0x84c41d846d0886))))) (q (q (q (q (w 0x1344448903105e 0x2f414789830082 0x66409480210b52 0x110c2b4873a8083) (w 0x84094864b0c06 0x2d6a026c1990082 0x84094864b11d6 0x5f402681cb1206)) (q (w 0x1e2c39c872d04ae 0x192c301861b0f0e 0x15a40cc80210252 0x106094844b0082) (w 0x1cd4226830b034d 0x275c14b80a90e02 0x7cc3ec8a0f193e 0x1e8418084bf0776))) (q (q (w 0x13618d839b0fba 0x66402689830fd5 0x1f5c3f380210c06 0x136020801d1196) (w 0x7402688870fc9 0x180c58a404d8082 0x6644c187eb097e 0x8432588cb0fae)) (q (w 0x74020804d0043 0x10400e8020809b 0x1bd200ec04d10ba 0xe3465540218cbe) (w 0x13605283468083 0x12dc042847f0819 0x15a426d40a98976 0x12740a940bd835a)))) (q (q (q (w 0x176a094c0570566 0x17c09641538582 0xeb43d64199819e 0x28520d3caf707aa) (w 0xfd464641cb84fe 0x1fcc29a889083e7 0xa9c3c2885d00ea 0x84e00e88ab0aca)) (q (w 0x203c00e851d1155 0x305a11cc78504c6 0x274a11dc8ad003a 0x22141cd80750426) (w 0x8ec42e88871122 0x8e43f94213915a 0xe92109c8ad0426 0xe0c2a042398806))) (q (q (w 0x98e25785d68477 0x9e63c4871912b1 0x2b214bc8d700a5 0x10a168c4bb1856) (w 0x10a185c3b5003a 0xc2c14b4311876a 0x62603081888617 0xe0c23486030bed)) (q (w 0x20ea192c64d1112 0xc4414b401b8036 0xc462218b64852f 0xb421a6c34d0425) (w 0x309414642d18b32 0x1ecc08b880286cb 0x1f5c2fd85f907fe 0xe0c48081730f06)))))) (q (q (q (q (q (w 0x18943c5872d0016 0xa9c36885650886 0x1f5a1c2c80d003a 0x1e1c38281c90f0a) (w 0x200c22886090c46 0x15941c2885d1076 0xe16406801d0da2 0x86409a81310041)) (q (w 0x1e1c15d82bd0c46 0x1d4a010c6090dae 0xc6c3db438b810a 0x221c57f87d68777) (w 0x200400e86d111ae 0x743688565070a 0x743684385901a 0x28821fdc80d07cb))) (q (q (w 0x1c0a1ffc5f1004a 0x8641214405843a 0x137a121c2bb057a 0x165a206c4c10ab6) (w 0x1b7a20bc8d5095e 0x1c820c2c18507fa 0x81c11f828d0342 0x138c08142078416)) (q (w 0x68208ac163022a 0x874414416383b6 0x14cc2cd420b8436 0x8fe00e85d90baa) (w 0x80a21cc59b0ba5 0x2cc07f420388ee 0x25f2059c16b054a 0x7243f542a588ae)))) (q (q (q (w 0xbe405c8918889b 0x1f9a236c4f9051a 0xcbc05b80ef01f6 0x3c460643b38766) (w 0x8e60698238890b 0x208c15987510fe1 0x144c0f288d48923 0xfd42e0874f096a)) (q (w 0x63c0de41e58ec2 0x4ee09d81108937 0x7ca24ec4cb11bd 0x21415c831d08fe) (w 0x3b42c985d30a22 0x1d5c265801d1432 0x3e445d41f3905a 0x13164f484d881f3))) (q (q (w 0x1d3226ac4cb10c5 0x137e5788c811482 0x1fec32e86f51375 0x4d421e80c7017e) (w 0x176228bc603057a 0x14861a382e30726 0x2012293c55b17ed 0x9cc37b452d886a)) (q (w 0x100c22a83d28a6b 0x9b4049453d8756 0x182461a4093810a 0x119434f454b8886) (w 0x2a1a1d0c3a1026a 0x1d0432b821d04f6 0x14c442f455b8cb6 0x16e2298c27300d6))))) (q (q (w 0x227c506864f0706 0x1c2c1738251010a 0x112c31c857b0496 0x2aec62380b50c12) (w 0xbec04840b585ae 0x14e41db823108d6 0x1cb41d08497161a 0x1ccc37487050e32)) (q (w 0x1e243c583830736 0x21f444487810f0e 0x268444f8a0d18ea 0x228400e82a711ae) (w 0x207413987c51096 0x84c2258609016a 0xe8623e8212816b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11547959046410491445252),(1,12282306713),(4,128657491853445),(5,62129185759317),(6,486439342995562516),(8,128657491853459),(9,128657491853475),(10,959350843202666592),(13,4685981957009885700102),(14,2040049),(16,1039897440728820040731788967942),(26,16644497448),(27,14021056779272367808532),(28,9740061028098951421956),(29,212945636025510547506212257796),(30,196819494387719),(31,125906363555973),(32,8892375604549393973344),(33,16107864176),(34,7969961814379738693785),(35,819752450236145826),(37,10330428905398617710597),(38,62871190100452373704048776),(40,10920724715757591797777),(41,1736788),(44,32040223973972566092587012),(45,720660063086321797),(46,2576168109678292973379779710902322),(49,83572548509828),(50,92368641532036),(51,92369178402948),(52,34894779011851728546941248778129192442921580888070),(53,777464730501241050458788831238),(57,999917878290677856),(58,2039866),(59,125905424031891),(60,125906363687014),(61,1751925545827958790),(62,11678236816),(65,72846377787394593993728096),(66,16174686366),(68,131403519107230),(70,51510526041093617223694470906944626692),(71,180324604846097),(72,2256078886586973401436265629234272912939769252764360884230),(73,596740600101897908671720087684),(74,12618009843415447494687),(75,1932097569677254664),(76,36876222436368906514292786),(79,7969853719741069516953),(81,596759038581929365039051759713),(83,6368991072266166685358398306828292),(84,5030634335303292253569317166317664),(85,14757800630218742456341),(86,999917878492004448),(87,3210048753236648837139),(88,7969750132551123624080),(89,105015374184599),(90,8412404417630487453755),(94,229254953140265),(98,1531274456545304581),(104,7969952794534355280005),(111,972895730971959392),(112,96768768663712),(116,10256777031044749778962),(117,25993897577256564964868112),(118,614091105826501092134704431206),(124,4706078636792971450354287084986470),(127,819742003801809042),(128,963857191877664914),(129,963870386419859607),(130,963870386419851410),(132,8523653205),(134,16107511920),(137,8412706208291262996684),(138,66498779211523657947078752),(139,943358672613411962540236906576),(140,454917444944371782),(141,1080995317913477223),(142,100616455315609),(143,10805747849),(145,534855084593257325020419735700),(148,51513589123185725945379802962353922054),(149,427414925729758034899561697377315956244484),(157,84626873529971233010130952),(160,32644723813283079477608484),(161,7969817690944050552985),(162,572019281995743291),(163,16710934613),(167,130307833233629),(168,84626873556996129510555656),(169,96768700973119),(171,1022577162761704023889407107099),(172,115464000905005951034474527),(173,1891573973084069947),(174,125355601109139),(176,130869688240410236721250326),(177,68310876614821645363994726),(179,8560081976655523020944),(180,122609909063777),(188,70126147164367078200590500),(191,4501491993328126296084),(192,84628386293598462681464849),(193,7969961806681815064724),(194,7932883670949271076960),(195,10805829728),(196,65289890285401574774874257),(197,88520954880096),(198,10805780576),(199,10805715040),(200,725166411626971233),(201,125909316288644),(202,10847144907794861588519),(203,2555821320844926068796465716060185),(204,972870438983245957),(205,783718705347731559),(206,1126024165750792355),(211,8449581680389629862036),(215,89464237146009569929142277),(218,8892321554204019794016),(222,72844274606351017906864224),(226,553999384854183958),(227,1860043274912604195),(228,186922815889433),(229,137454323122339),(233,133711428365661822900557185030),(234,127246194274998668497199112),(236,959350843336982624),(237,92919941062758),(239,96218610196582),(240,17115778067269610577007001143332904966),(242,328071584797238450959872951483785429172320),(243,100616522457190),(244,100617059360870),(245,819750800968704162),(246,783718705347706983),(247,819750800901554279),(249,40047780596160449740776399542531440736),(253,10920981429183024775185),(254,16711983206),(256,747934906554279674405287488319758926636795549309714350086),(257,8117553798958835507296),(258,1414184712981143578),(259,579426366653438221551452692649),(261,222852179097177081184545456132),(264,72846340952448842677133415),(265,2080894),(271,8670771451595771379875),(279,1612345298024538159),(280,13577380161132188794927),(282,115464000905005951034474543),(283,1612345298024652847),(284,1031441423663308896),(285,576522881220706345),(286,130870278536229392593797158),(287,72846488521919274746765480),(289,52174673550995853869588918259100549126),(290,8338788606713825362083),(291,131957435752551),(299,195719982784553),(303,13208377720163478659113),(304,311992929976338370547667189790),(305,72846562326917114919919712),(309,1076464776828567727),(314,14499438109751106387972),(316,14056991003449009954913),(331,136905305038960),(333,31132127517084458569465881),(338,8449581680390569566304),(339,136905304842337),(340,67076988002389),(343,7010587002410225524839),(348,819752450236145829),(356,6494015112453010006055),(357,115464000905005953584685087),(358,3456788380182051319373970375968583368340193284),(360,4888652515108721386432906490855520),(366,1860040527677186103),(372,572012684523511849),(373,8818120195063262576688),(376,108312768168068),(377,109412279795844),(378,116009349562500),(379,124805442584708),(389,16711360624),(390,77077913376036607578914912),(392,4722915977556031873060),(394,116561924366468),(395,125358017388676),(398,1753287),(399,1630311),(402,68916667496516692441047125),(404,13577380161131853250607),(406,15385615971959326810132),(407,124259512238235),(408,124259781009586),(409,277332120402588647808542720046),(410,11879653534),(411,112710814679172),(414,1031442526463361177),(415,14093889002891697938487),(416,120407396073604),(417,129203489095812),(419,12819292304),(421,131955623329888),(422,9224457524769951891552),(423,1531270608053706772),(424,100616455315603),(425,126941195970631135958433804),(427,72543740504138906739015776),(431,15302434957),(433,990910129817288800),(434,1031422181136023592),(435,208915800137805),(436,1031443076219216020),(437,131953274978463),(438,767587507496667339448700518438),(439,132503903142046),(440,208915800137787),(441,1067471873238515917),(442,1125997774250328196),(443,1540287703718486098),(447,68916741670833345585684628),(448,68625756527886997111840446087537557559),(450,1376296),(452,12987084350772745043985),(453,1085471974405382240),(454,132505178579040),(455,114912723607648),(457,132505178087520),(458,124804368728166),(459,131955422757008),(462,70374851780628),(464,122609975935072),(466,1031443076219175060),(467,14757800630218742456338),(473,559615093197925838286813315096),(477,1860043276791627798),(478,107606942240634408448729108),(481,1044961022195704019),(484,116012168552597),(498,16711024680),(499,70124412945220525681082471),(500,1338795032119645340191328261160964),(506,119311441764448),(509,11275206696),(510,119311441272928),(511,1044961019644944517),(512,761192459598438423),(513,119311307055200),(514,52174774888764447308681716591642066948),(515,136903761535072),(516,1117012018962530401),(517,314463066292026729227826135048),(518,195720251220004),(519,1117012018962038881),(520,1117012018827821153),(522,8892402627798036660429),(523,72846488553451618963824736),(524,8634107662974078713958),(525,15237474529527886176306),(527,1328587180855132166),(528,124826092304153396034289690),(533,74960411403111617073807462),(535,959382731321753751),(536,15347943297296510517273),(539,15237582615369187237947),(540,8892393620595224731750),(541,12987084341976249327648),(542,1414200106143932451),(543,15238541878790879404052),(550,12544812874407130882133),(554,121510733455456),(555,121510330736736),(556,995415378645057633),(557,14832795745),(558,121510666272865),(560,53198971810228305814225028),(566,841869352861222932565839323221),(568,70126147164337937719640196),(569,2576128491667288936085706539925510),(570,13503584176538450182190),(571,122610245099616),(572,140202699612256),(573,122610244640864),(575,122609976205408),(576,140202699120736),(578,65289927115830530512412804),(580,1004422578033639521),(581,1144036915529629793),(582,1144036915530088606),(583,1860047676180676658),(584,74961259948835408823394345),(585,53198971801220557407690848),(588,316951037953272569682679283744),(589,8892123356786410455136),(590,1071984270032683110),(591,122610379333728),(592,122610379268192),(593,122610378874976),(594,122610110832736),(595,122610110439520),(596,122609573568608),(597,121510599204960),(598,121510598811744),(599,121510061940832),(600,8892308039558390743136),(601,999920078052524128),(602,999920078052130912),(603,999920077515260000),(604,15348200006873317146649),(605,990910679237263456),(609,1121528263912783975),(610,9150409303414050685030),(612,2150187987981889525463080228667396),(613,15369789542),(616,15772442726),(617,15235047526),(618,1126025815018365030),(620,824256598612508774),(621,1878060425020145700),(623,9150616478344235073668),(624,1117024664620957799),(625,990910129816895584),(628,619040448021282386037536604338),(629,4685909857631452954632),(639,881445348232044705090231123972),(640,108314177724565),(645,131407277514854),(646,131407277252710),(647,128106460668006),(648,1071984269831225446),(649,1071984269830963302),(650,1044959371652808806),(651,3501625356112831560705939405483909736994873350),(652,1071980969417031782),(653,132506789388390),(654,7584096297),(655,128108473950310),(656,8892393620596231430240),(657,132506788896870),(658,72846414752968926645887181),(659,124826092376219237080645691),(661,4722852905718221520922),(662,208922041376869),(663,1117024664621449319),(664,3501603578041490597511503311224510935558307844),(665,1117020815994716263),(666,15532708003099554832439),(669,1585337444088807449),(670,986405426651365472),(671,8892321554207039815776),(672,576522880885063721),(677,55531847458875),(679,124826350707195262716780582),(680,8670915568432913350819),(682,1657395039200706577),(683,11342733460),(684,968374537145401488),(685,3501383068919721830327377531497374607946596356),(687,1032507282617088278031092899895),(691,186923151433747),(697,1144045712696524903),(700,69825498636373),(704,124825649622811528627937321),(705,995414827412619360),(712,11437553315291949621270),(713,132507192090726),(716,140203907735654),(717,132507191599206),(719,140203773485158),(720,140203772993638),(721,1080995317913337959),(722,1144046262788374702),(723,968391031161798752),(725,38386973832960382815485977),(726,11007189140),(727,202317723607081),(728,549710364954037452123745222802),(730,4722915984153974243376),(733,47189459995473967980527260616219557894),(734,15237560097920202006583),(744,827477),(749,104465417224288),(755,132502493880422),(766,1657395039200477225),(773,14093889002892973400126),(774,14093889002891899527230),(784,8412706206641659936915),(792,69826572509225),(793,8377209638795400048260417719828535),(794,8782842961082180524517151427985463),(795,519972726879272352142463111992895160434694),(809,14499438098204019703812),(810,119988322720105807885680644),(811,14647012050793696116740),(812,14794586003383372529668),(813,1783450743219552262),(816,732891635532022648989645217815),(817,3481897),(818,4722915981403517124633),(819,126033542186047456325828627),(820,3547417),(822,3252489),(823,999917329072046176),(824,129660319644891343849947155),(825,1765436344710070278),(826,1071984270032289894),(827,1805968741356404742),(828,13209409044479757443110),(829,114912656744545),(830,29319661174409645684678678),(831,3800484181233398898723),(832,129661279064764051601522700),(833,128452353245149422426816524),(836,3350807),(842,3121509),(844,3416349),(845,3547421),(848,16643440680),(849,6494042136800291520614),(850,124826092376219787239112746),(851,13577380161132188934161),(852,14456693229382109350876470473903882244),(856,8437645821944660137635726512750596),(858,3547433),(859,137454121836691),(860,229255422844948),(861,8892285521561193054304),(862,3547437),(863,1085496718181867684),(864,12101573075742717829188),(866,3449143),(869,3547447),(870,3252537),(872,16107044904),(873,3383611),(874,3416379),(877,3547451),(878,136904768676053),(880,1769972933713297474),(884,3449161),(885,3481929),(886,3514697),(887,1071974371340607590),(888,66195256380948201331654803),(889,1783483732595408962),(890,224307687669826),(891,1896082519909613618),(893,36875853483470836132790322),(894,8412706206641659478157),(897,52174774963043872127941037995356897284),(898,3449173),(900,71938096822548198619160678),(901,11678261401),(902,3383639),(904,463926290647687193),(906,3514711),(908,3481969),(909,3285359),(912,117111747002517),(913,8117526748223207784580),(915,64986810284773576847548519),(916,31133492715769044853112836),(917,6287861433851449305176072557559812),(918,3514721),(919,4722915975356807348304),(921,1860053722890649650),(923,3416421),(924,3449189),(928,262470491963644309505084358662),(930,3449191),(931,117112149713044),(933,990910679573102745),(934,136350314676356),(935,990910679573217442),(937,104465417052256),(939,1062977070777532518),(940,1022438076189417574),(941,8449599694786998206597),(943,1071984266945257574),(944,72846340920951686522781792),(945,1414200105942573098),(946,1130522268021588116),(947,62870636635070970534658181),(948,824251101054394471),(950,4722915975906428862514),(951,1067470223769706644),(952,7933059316282608001171),(953,75566313316601913243377842),(954,1130524467246309524),(956,11437247068867953811497),(957,10920927385987966115848),(958,14610105065593773359110),(959,8560320698774942154884),(962,16711360608),(967,3383679),(968,10920724723454508818440),(972,1724935288440676390),(977,117112149655684),(980,108312969625746),(981,93696436957031684169343001),(982,125908242702482),(984,117108324352147),(988,11437373172956122243097),(989,1585337444088782880),(991,16711491686),(992,6288279868767549849566289473118233),(995,1085497267937640550),(996,8188108885),(997,77077913376020115307692134),(999,972894628239057046),(1002,1085496716101468262),(1005,566265585575116845042268244757826425569300),(1007,56494339996465087726845322879498846214),(1008,128657491853511),(1009,136354811240613),(1012,32040260867452464355491846),(1014,8560320671284265689221),(1022,30529029805961730265759748),(1023,1071980970490773606),(1026,208915732930652),(1028,6088146204387238281349),(1032,69825498636313),(1033,136355147104460),(1034,990910679573217413),(1037,8892375593001568485472),(1043,968391031162069145),(1044,262470491963644302907209203716),(1045,4685927911616743432247),(1047,136903425654868),(1048,1026938926835900512),(1049,262470491963644306756775067654),(1053,58),(1055,7969880741338363904148),(1056,314454603700608962381345898516),(1057,2048763550285893000700360017477638),(1058,2271904729128637598319290947584043),(1059,72846340911942288244785248),(1065,1080995317913362535),(1068,2695465),(1069,7220800292717316070510133401141252),(1070,16711868512),(1072,8892330561403274535008),(1073,137454121795767),(1074,7969961814379671527572),(1075,423386199433338905),(1076,1044959372726550630),(1077,72543445203088799530090599),(1078,65289853518010367826083972),(1079,614090803447233518166294691943),(1080,8855437073255855423584),(1081,10478164997470484111379),(1083,72846340952480183121256612),(1085,999920078052008032),(1087,8412688192243150094489),(1091,16711852128),(1097,463926293130862633),(1098,963870936511217766),(1102,89464310932993561550159897),(1107,84628238719637076710694920),(1112,12987084350772744921120),(1114,67103352950442243128557664),(1115,9150557956289231790182),(1117,70126036357782601903415398),(1118,1585337444088922144),(1119,1067478470845169868),(1121,3416405),(1124,1031440874243145830),(1126,125355601207443),(1128,3383607),(1129,3383655),(1130,11678261344),(1131,16711852185),(1132,3416445),(1133,118210252169363),(1134,208915799908411),(1135,1071984269831356518),(1136,262466260354309245034119086084),(1138,3449175),(1140,104464947347614),(1141,106390195064580722184085536),(1149,7896030720147173081234),(1151,1085497267938001065),(1152,12987016787981436059680),(1153,16711868629),(1155,1044961018638311557),(1158,1071984266005733478),(1159,1085498367650955433),(1161,7859114700806403817619),(1163,1085496718383431782),(1164,1531277205324726292),(1166,990912329042010260),(1169,100616992088208),(1173,100617059377302),(1183,208915800252517),(1185,1080995318114664551),(1186,819750800968704165),(1189,100609542119447),(1191,4685981960860055593015),(1192,115457138711704185225273406),(1193,1612350796187099206),(1194,1531274456545304595),(1195,129757943210147),(1197,1085495064887853192),(1200,14093889002891697963059),(1201,11585127269531094761514),(1203,208915800252524),(1206,1603340847884836900),(1207,1085493416090214536),(1209,8449581680390569140357),(1210,15347943288499343638536),(1211,1062975417483559014),(1213,8560320698775009304709),(1215,55531914076165),(1216,104464947290257),(1219,4169428086949073575977),(1220,93695551328666912121307177),(1221,968374537145335961),(1222,1031449121452834983),(1225,3514649),(1227,1085497268139327657),(1230,10330428905398617710612),(1232,16711868569),(1233,968378385771675801),(1234,2150175607069896720337866078683142),(1237,1603340847750488100),(1238,7969961829224420925593),(1239,1603340847884836949),(1241,118209782268051),(1243,1031448573240443021),(1245,1351139264590807057),(1246,64987511238528729869394067),(1248,3984951637365066612804),(1249,1612345298226176038),(1252,93694961032856553415655449),(1254,4722875449007340650544),(1255,4722915984153839796272),(1258,4501491993328126410772),(1261,15385161077605872082964),(1263,1531277205324840980),(1264,4722938500502373802071),(1268,136351724232836),(1269,486444291267649572),(1274,25502408801),(1278,549498534945849429),(1280,12618523306555163205702),(1281,84628017358724685071810568),(1283,1540284404982276166),(1285,132503903215776),(1286,16107995245),(1287,1540278907021344790),(1288,116561924366485),(1292,1053968221517553861),(1293,995415928669397190),(1297,1531274456680013844),(1298,11585104776272170934322),(1302,208915800252508),(1303,999917328870719511),(1305,7140254970161464508744845044105285),(1307,1085498366912733360),(1308,4722915972607424217108),(1309,138001461469350),(1310,549495786166779945),(1311,968378385771675807),(1314,761199607497760901),(1320,13208440776058035019814),(1323,115457138711704186299146302),(1325,314468810091802614296410963974),(1329,954852741401976978),(1331,115457138711690440658608183),(1334,963857191877664917),(1337,465527381592427747897075036471949531414534),(1338,1603340847750594601),(1342,1126028564334477490),(1345,9150553438945709146244),(1346,4722938490605561069636),(1350,115457138711704186299146334),(1357,10920724719606218145817),(1361,153826074712310752356334116195437035700228),(1363,1603340847750127651),(1365,10330428905398147907601),(1375,972865490711134341),(1376,1062975419295498403),(1380,186923151433795),(1384,8707908163813708038348),(1385,14093889002892771680311),(1387,7969750132551123648656),(1389,1085497817693896837),(1390,14462751817976563679278),(1391,195720251220009),(1392,1715922041267961924),(1394,137454121795731),(1395,137454121869459),(1398,10478164997470417002516),(1400,16644464772),(1402,4722852928261028847701),(1403,12282265748),(1405,2810167),(1406,576527830096674857),(1407,62129655521305),(1410,195719848542249),(1412,576507486111490073),(1414,4722915984153974243408),(1416,576527830096814121),(1417,4722915984153504423972),(1418,576527829291515945),(1419,572019282465882160),(1423,255045269358192318780159606806),(1424,972894631594631315),(1427,12752183462),(1430,1121518367436087494),(1433,12214820918),(1434,990910679572963476),(1435,2576106208746360393272029276889094),(1438,16711983273),(1440,1126024166086713522),(1442,131957302051037),(1447,3468402264857574424596),(1448,138665908974827849842021269512),(1452,1612349146651181143),(1461,15237506057473788264470),(1464,1603340847750594637),(1465,1062975420436217989),(1466,990910679707459780),(1468,1540282755446382662),(1470,819742003801809045),(1475,972894630655066265),(1477,38690127719664211100139600),(1478,1477237308465479688),(1480,4722915984153370034224),(1485,2576145827663652890332513010057222),(1486,208915733028972),(1490,1715930838434611236),(1493,3800421123141765742617),(1495,549498534006267929),(1496,576522881958944816),(1501,11437553315291882373142),(1503,302088503152122024917348048946),(1509,549494685715570713),(1512,115457138711699237825372215),(1513,576527828217643033),(1514,572019281996062768),(1515,8892375593004522053808),(1517,3984911097821728825364),(1518,1044931881915957381),(1522,25502294113),(1524,534854480019477871838830043234),(1525,8412688192243150135444),(1527,62129185759257),(1528,1585337444088922129),(1533,572019281996030039),(1534,999917878962077875),(1535,8560050449808729768068),(1536,1117025214645706970),(1539,1860047126156468246),(1540,136353602519124),(1541,131955422699664),(1545,463918594066292761),(1546,7584096281),(1548,549494686453825577),(1549,8412688192243149996169),(1550,1711429988056309852),(1559,576527828351885332),(1561,71335072983983906331328644),(1563,1085498367650930864),(1566,1603343596529418276),(1569,136355549839469),(1570,132506520461478),(1579,7933059319033064849561),(1581,27985436769),(1582,136350784594066),(1584,136350314733717),(1585,92370050875529),(1586,123),(1588,977398777151930452),(1590,11946721301),(1594,208915800137820),(1598,564565947767651419570452988041),(1600,136354811125906),(1603,11007107219),(1608,136350516002856),(1610,1540287703718486101),(1612,10921224619164856254472),(1617,855784546259722390),(1623,136353737359509),(1627,118210252169369),(1630,15906668763),(1631,963858841145106578),(1633,11068532865424234455076),(1637,209463878131753),(1639,972895730300248087)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2446302 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ac2235c33b0a49 0x101223ec9eb09b6 0x1b5c402876308a6 0x101613982c70f0e) (w 0x1744b681b110b5 0x1f4425f81cf0a6a 0x15a413982c70c1e 0x1ce40e18c451142)) (q (w 0xa340138af0839f 0xe345eb4525842a 0xc7407c80b68a6b 0x115403e84e3026e) (w 0x17640f9859b0726 0x320426584f30ba6 0x14d418b8af1051a 0x127423b81e481f3))) (q (q (w 0x255c60088470b82 0x3e465783cd079e 0x3e629a83170996 0x1b9446885911075) (w 0x15c15982130656 0xc743f880e30f96 0x1d3c2718403111e 0xde457b8823101a)) (q (w 0x84c34a880483cb 0x154c0d6830d09ca 0x115440985930ba6 0x204a0f9c8a1086a) (w 0x166c2c9807d08f6 0x206c2eb84b7014a 0xb418981f303ca 0x1c06a80270066)))) (q (q (q (w 0x203417c853501f2 0x215400e8850805b 0x1fc400e87ee8067 0x3f423f83ec81f3) (w 0x79623c821281fb 0x7ce3e8801d0f99 0x1ffa186c4030e95 0x1c843b743138996)) (q (w 0x7fe0ff82b8862f 0x652153c01d054d 0x7460041958466 0xae606a8b728467) (w 0x2c820abc2cf02ad 0x43443542cf875a 0x11e6159889c8657 0x84223dc3ad0c41))) (q (q (w 0x59404f42118a52 0x5963088526813f 0x1322057c0dd015d 0x171416842ef85de) (w 0xece14283b285a3 0x50202ec61100b9 0x181c04c41418ad2 0x11fe30a82128133)) (q (w 0x84a24ec6170425 0x166410944c98c7a 0x14e62ca82128a4f 0x84a2c5c59d0425) (w 0xb5c109458d8c76 0x163e2d0821285af 0x84a243c4870425 0xb7c10944838906))))) (q (q (q (q (w 0xb6616c821285bf 0x84a16dc2db0425 0x120410945918b3e 0x164e32282128903) (w 0x84a2cac6410425 0x18fc10945978c86 0x84e32382128b33 0x1692246c6270919)) (q (w 0x189c2b9459d8c4e 0x122e313848a8ae7 0xb822cfc6270c31 0x8c404842e18c4e) (w 0x166408d85968123 0x51616381448237 0x24636082fb0121 0x166428c83a10639))) (q (q (w 0x26722d0c4d10b22 0x164a0a8c05702a2 0x5b424545a58af6 0xdcc08943ef87de) (w 0x10d405e43738752 0x3074340878a8b73 0x46a223c563088e 0x115448e456383ca)) (q (w 0x17de18d83268b8b 0xea41fa83a107d9 0x17fe29189968bf3 0x2b4c10e865315b9) (w 0x1e3c11a8763087a 0xf52308c2c70da6 0x30241fc80f7107e 0x1a0a30ac3b5111e)))) (q (q (q (w 0x15ac224806f05fa 0x15412c80968ad7 0x676269819c812f 0x1bc212cc2650871) (w 0xa3209bc011026e 0x10e613f819d078e 0x108c4a281eb08be 0x149c2ca859905b2)) (q (w 0x127423f88128c2f 0x185e00e86170c33 0x136c24886ad03e9 0x152c2b481ad1106) (w 0x10d4450883b101a 0x9fc2c9848104a2 0x2140ff804705b6 0x7428d8617146e))) (q (q (w 0xc720fac5270386 0x134c2c98511090e 0x149c042804705b6 0x11fc3f0851083ff) (w 0x1162248c5e9093a 0x12844a281eb0872 0x16542cc82d90846 0x7fc51b85d70922)) (q (w 0x117a0fac52703ea 0x9fc288831d1682 0x12bc17341ff89a6 0x7fc0f5824908ba) (w 0x19ec0f541ff8bae 0x10942eb8455033a 0x16ac07c445983fe 0x116a2d5c83b111e)))))) (q (q (q (q (q (w 0xfb446f445988b2 0xb840f5816b09a6 0x12bc25582e70492 0x7fc211842508b2) (w 0x2eba0ffc5d703ea 0x116644780f90c06 0x154c22dc01d0b52 0x186e16b85948c2f)) (q (w 0xbf42e581530485 0xc7448b89eb09ca 0x1ce447d89bb03d2 0x1e1c1d686d30d7a) (w 0x218c5a087810f1a 0x20ec3048a3d0c46 0x6b4159882304fa 0x1f44450880d01f2))) (q (q (w 0x154c21a85a910aa 0x151c2b78537003a 0xd84409845f0a8a 0xb5c2cb461d803a) (w 0xe4c2b985d68c43 0x189e1a382d305c6 0xb9a31cc01d0fe1 0x7b4042824b04c6)) (q (w 0x139c3138b27147e 0x32f40e585f50996 0x208c13e862108b6 0x18e440688830566) (w 0x108c213842508aa 0x154c00e861d068a 0x100c214845e84c7 0x1312273c0ad02e2)))) (q (q (q (w 0x2afc30188a1147a 0x108c24f84810466 0x9b42e680f309ce 0xd8421a87530716) (w 0x22da273c18d003a 0x8cc24688a1147a 0xb5421a8423093e 0x7427382d70c06)) (q (w 0x2fc00082b48c3b 0x1c141db801f087a 0x27543c087870da6 0x220c447839b0c46) (w 0x1874056840307fa 0xd1c30183931076 0x208c27382c105ae 0x21540838553086a))) (q (q (w 0x60c6801d0fa2 0x106416381a30a2d 0xbe417d8729069a 0x288c16e83b7018e) (w 0xff42b3888f0736 0xd1413987d110aa 0x7e369801d0826 0x9245dd81cd0ce9)) (q (w 0x27c06c807d05b2 0x17341c982e715ae 0x7c05685c90b82 0x1e1c46886bd0e0a) (w 0x220c31187810f1a 0x10d42138455197a 0x63440683610aa6 0x7e00e883b0c12))))) (q (q (q (q (w 0x306c173809f085d 0x2b43e7812d0b9a 0x8cc22f840301a6 0xa3c0c68361003e) (w 0xad64188104803f 0x117c3e7815d02da 0x7c211849f0466 0xd840c68001051e)) (q (w 0x600e880d04c6 0xfc0e587690681 0x109c2128cbd069a 0x6340b8838a84c7) (w 0x2b40908af682e3 0x189c1c980a509de 0x4860c6834705c6 0x4841c580f302e1))) (q (q (w 0x98c01f807109aa 0xd142138429197a 0xbca090c36108be 0x262c3b8831f03ce) (w 0x2b42468c57135a 0xb541c980d10272 0x100c0c682d7068e 0x114432845f078e)) (q (w 0xe4c0568423091a 0x63416b834705aa 0x5c60dd857681a3 0x128c131c58b0b25) (w 0xbce16b82e70bb6 0x40f8801d0069 0x8541c98062869b 0x9a4000442f8bae)))) (q (q (q (w 0xc7421283ec89cf 0x1f40b585110fc2 0x12bc1c984ab05ce 0x77c26585d70942) (w 0x15bc2738523041e 0x40dd83610002 0x243a0a7c14f09cf 0x1d1c60d44ef8a46)) (q (w 0x6e422f821501aa 0xd0c167845e8a2f 0x1734255890d0a2e 0x4291836109de) (w 0x53e0a7834509ce 0x2f7425780e103dd 0xd3400082690bae 0x412070c007029e))) (q (q (w 0xbc096812507fa 0xbe002805f041a 0xc6c20281cf163d 0x223c41d84bf01c6) (w 0x1f4407c88231142 0x73e1fa827110aa 0x3543a38c1b051a 0xbc0dc845f041a)) (q (w 0x16a404382d90492 0xd340008361003a 0xb0400b856f068a 0xa340e782da89cf) (w 0x3543a3807d1836 0x6e422f820d148a 0x41b0801d0b52 0xb0400b856f068a))))))) (q (q (q (q (q (q (w 0x73e003834d03de 0xbc106816b1011 0x139c0f781cf00be 0x1c1a6800105ce) (w 0x38c1dd8780805f 0x208c450888f100a 0x166400e85a901f2 0x6e460d820d0386)) (q (w 0x117c1f880d50e8e 0x128c256818d01fe 0xd8421a802f030e 0x15bc1a2834d0002) (w 0x3842e580050a8e 0xdfa017c14f063e 0x6e622f80e181a6 0x73e16d82d900f9))) (q (q (w 0x6340dc840308bd 0x41a2856f06ff 0x5bc03e44ad86c2 0x176c46a80a5015a) (w 0x68410f85c90412 0xd0c13f81b3085e 0x15141b082cf00e2 0x12b4134802f0a92)) (q (w 0x2b941a1416f8002 0x5bc1e583c10aae 0x151c2a2802f08be 0xbe0008361068a) (w 0x7ba0b7c4551025 0x31142178249000e 0xb9c2bb85290376 0x14a42bb41b384d2)))) (q (q (q (w 0x9a40d984af0bae 0x53c1a6800106c2 0x64c3bf41b3805e 0x13e411c83148413) (w 0x15dc10880770326 0x5c40d9814f0b96 0x53e1b08001005e 0x8e43f680770411)) (q (w 0x15dc10fc5290413 0xbc0b881b3029e 0x73a017c3610002 0x9342b983e700c2) (w 0x13e4013877e80c3 0x83c00e816f131a 0x83c1258577042a 0x16fc2a185c302e2))) (q (q (w 0xd84000834d005e 0x15cc313826a8003 0x16fc13e84d505e6 0x109421385770b86) (w 0x741b085431026 0xb1c0628530805f 0x1e0436987d110aa 0x1e1c382878d0d36)) (q (w 0x7430480c30c46 0xc7c517414f8aa6 0x149c2ed82c1053a 0x2ebc447814f0b16) (w 0x1e0446882730b86 0x7441d86090c46 0x5c4104414f8aa6 0x10d40a787f1003e))))) (q (q (q (q (w 0x15dc2e185bf0002 0x115402984250846 0x208c1b085431026 0x16b2017c01d005e) (w 0x53e06b8341036e 0xde46188d9006d 0x4c00882f510d9 0x115420180d30012)) (q (w 0x15dc28d85108367 0x1f84009801105ee 0x115401783610012 0x13602685da8013) (w 0x7a42e585c911aa 0x5418e88fb122e 0xa341ba80250056 0x2d041e383ad0dde))) (q (q (w 0x151c017827d10c6 0x25d2107c0090a8a 0x228407185b900ae 0x16a407c880d1812) (w 0x2b40b983b5003a 0x21c24680010782 0x2f4450424d88aa 0x9c41b686c3101a)) (q (w 0x74411824d0bea 0x3fc2d38001086a 0x70c04382490ea6 0x7ac4a28438849b) (w 0x172429181f5049a 0x15bc48b87d50b96 0x83c00485450a8e 0x11f4356805083eb)))) (q (q (q (w 0x203445085b9035a 0x93c160885501f2 0x306c1af80a500fa 0xd0c00b80d507aa) (w 0x3fc1f6827f0946 0xea45a080df1046 0x143c18e83f51062 0x16a42e585c90a46)) (q (w 0x42a98435003a 0x15142a3856f005e 0x7d410780090a92 0x256c02381fe849b) (w 0xd0c06a8c1b17d6 0xc741fa83a9033a 0xd840fa824d0a26 0x15142a3856f005e))) (q (q (w 0x17d20cec20f0012 0x6741408545075a 0x10ba004c0090a8e 0x82410a8419004e) (w 0x117c1a281710aee 0x24017836104d2 0x185c05983ec833b 0x9c018812d051a)) (q (w 0x2ce26584190efe 0x2cc0fac2870be9 0xd1421384250996 0xb9c22f8cbd039e) (w 0x128425783930956 0x2402983610b9a 0x53c2138ae68167 0x53e1b084cb08be)))))) (q (q (q (q (q (w 0xd04143828b026d 0x6fc0db814f08be 0x2cc2eb80850012 0x4de1b0802f0ade) (w 0x1c57b80470a25 0x4dc20c877f0062 0x241b0856f0996 0xbc05985d7033a)) (q (w 0x11e0048361117e 0x146c0048361117d 0x30c4204009808e 0x16a407c880d1076) (w 0x180c4fe4047803a 0x154c21a801d1142 0x25bc483842e8167 0x4de13485290376))) (q (q (w 0x208c075822f03a9 0x4a408781511556 0x1ab42f0839f0f0e 0x2ebc36187430d1a) (w 0x30c01b89d50c46 0x3e4406860300ae 0x2cc09b88550fa2 0x154c21a801d0b52)) (q (w 0x2ce004802f0002 0x180c1198a3d1141 0x36c3f440eb803a 0xa7421e809909ba) (w 0x9cc46886d30e72 0x20ec3c08787058e 0x12fc29b88230c46 0x3e44508813006a)))) (q (q (q (w 0x3ac30187d10466 0x16a4059805308aa 0xd842a98435003a 0x87a04cc0090002) (w 0x2ce1a28cbd02e2 0x117c1bf856f0365 0x2ce1b082690166 0xe14004843501d5)) (q (w 0x208a06dc0990166 0x109422a8121003e 0x26405980db0846 0x98c46a401f803a) (w 0x25fc04640998946 0x3e413982c1039e 0x2cc41188d105ce 0x203401a878104d2))) (q (q (w 0x16a425f8a3d0c46 0x21540008553086a 0x600e86090012 0x109c017801f0b31) (w 0x39c13040098846 0x41728098805f 0x2411988a11076 0x19ba000c01f003a)) (q (w 0xe842cc40098742 0x2661638242811b 0xb1c05383090485 0x14344c582d0814f) (w 0x3442908a370a66 0x740a180850716 0x1322059c18d0002 0x2b42ea8423091a))))) (q (q (q (q (w 0x15cc28d40db8002 0xb5c29085d50676 0x924042839301a2 0x50c56b80b31346) (w 0xc07b80451316 0x2842022c18d0002 0x4e405b40b3879e 0xb5c17340b78766)) (q (w 0x3ae293859481a3 0x1654173858f04dd 0xcbc09c410f81d6 0x4a613682e68243) (w 0x4de288808d0639 0x1d5c2ba859108fe 0xe842cb41438996 0x1df432a85ba829f))) (q (q (w 0x184c15e41518586 0x15aa0b8c82911c2 0x1244075419d86f6 0x227a0eac527039e) (w 0x82600e81ff95fe 0x21743c2844d1111 0x268419280b4841f 0x1c1410782090fd6)) (q (w 0x21f422886230f0e 0x182400e8a0d113e 0x28340ff40b5906a 0x235c3f58887003a) (w 0x75205ac8a1016a 0x149c2eb8c370726 0x12dc00085d483ff 0x164c240838a8413)))) (q (q (q (w 0x87e26484b6841f 0x318a06dc0db0975 0x794310409b8136 0xdf43828352845f) (w 0x113c03782fb069e 0x9361c784b68493 0x7fe134852303fd 0xa1431083a10201)) (q (w 0x77449582ab1476 0xb5c001818711aa 0x93e23f85a083bb 0x16620d9c4570365) (w 0xb7c51f42618b22 0x62e0c5886084c7 0x14a135cae10c45 0x26aa0a3c0b5028e))) (q (q (w 0x182431187870e72 0x2d40d685691076 0x2034441827188a2 0x45425a4147828e) (w 0x51a08ac3a10bf2 0x229c5014281910e 0xfd408a428581c6 0x188c21a8285111e)) (q (w 0x1cfc39c86690f0e 0x23214ec28f020e 0x1154409847f0b22 0xb3e1fa811508ae) (w 0x36407185f9111d 0x139417c830c85a3 0x15a40d687370b72 0x4141d0818a85bf)))))))) (q (q (q (q (q (q (q (w 0xb9c45482db039e 0x4160c6825104b6 0x100c23f81b30ee9 0x73c08741b381a6) (w 0x1f3c03f82b4821f 0x43a15ac18d0806 0x7dc0d982b5039a 0x12416f86ad020a)) (q (w 0x1f3c069815d025a 0x2d440681ad051e 0x1263f88403031a 0x34c57b809b0259) (w 0x12441182d705ce 0x51c3f8818d0806 0x264c14240498502 0xacc35686b3017a))) (q (q (w 0x319414e410580ae 0x149c28c84bd160a 0x1dec0e1825b1152 0xc7402b810503f2) (w 0xacc05a8569035a 0x41c14782cf111e 0x57616087b8821f 0x19420fcc4571025)) (q (w 0x177c13a8b150f3a 0x234435a829f035e 0x95c0e687350e7e 0xb4408784bf130e) (w 0x1f4442a880d0566 0xfd4091410f816a 0x120429385928247 0x2334091810106d6)))) (q (q (q (w 0x32bc46a8af705ce 0xab459381e703d2 0x7da091c27d05ae 0x6be35a825b00ae) (w 0x8ac13d806d0cad 0x1e74370821d0282 0x1af40d786510f3e 0x1cfc2208453038e)) (q (w 0x95c51e8b150e6a 0x70c3048123097e 0x208c16b8b271076 0x15a40248107021e) (w 0x203442a87d1035a 0x12605a81470502 0x43e23f85910b29 0x4740f682830559))) (q (q (w 0x774474411d81e6 0x1144135412385ae 0x223c0a0c39b0602 0x62420184071106) (w 0x51e0c780b50ad2 0x1fc444385d10fc9 0x20ec30480b5028e 0xe842408123039e)) (q (w 0x17ec3f841238092 0x48c474818d094e 0x21e2091c4810092 0xe8444788870ba2) (w 0x14c3048bca828f 0x90a0d7c83b110e 0x188c13ac21d08a6 0x1b0c36a88d90576))))) (q (q (q (q (w 0x1f44350815d04e6 0x7c40a381af10aa 0x22c16081230092 0x2d42b48609039e) (w 0x1f2402941479076 0xa0644781af910e 0xa0e4438bcb00a5 0xa7652283950ffd)) (q (w 0x1d1c1e984350041 0x76c1518caf0d8a 0x2154045829d0386 0x7c435082730fa2) (w 0x1c3c1f1429d98ba 0x1a8414e855f0636 0x1bf43b3429d83e2 0xad6657874d0e8e))) (q (q (w 0x17d4269819f10dd 0xad413f8557078a 0x16a414e84a5093e 0x31740c78463016a) (w 0x5d40988160833f 0x194c38b81d10ce6 0xe8c33f83e3163e 0x12fc5df831b12fe)) (q (w 0x118c0cf810d03fe 0x1f4442a808b0742 0x7c4350827301c6 0x120419a8bcb1106) (w 0x220c3d88609016a 0xa0414181391796 0x163441d8609028e 0x2d416081cf0992)))) (q (q (q (w 0xe84081804903ca 0x51e09181070902 0x120447484a70bf5 0x163c0ef87fe82c3) (w 0x47c60d41758eb2 0x70c37d820d0732 0x5d425f8bab0636 0x317446a84a3094e)) (q (w 0x41c08187b105ce 0x4e40f886a104e6 0x223c5e5888303ca 0x120419a883b0c12) (w 0x51c0b084630742 0x58605a80490246 0x1d3c40a81d708c1 0x1a840838bbf0732))) (q (q (w 0x1ec40ba8c5d03e2 0x18241398baf1106 0x223c2b4883b0272 0x128c25385fb0d42) (w 0x58417388d5031e 0x2d40f88103028e 0x120419a81e50742 0x48e09181070092)) (q (w 0xcd409181dd01a1 0x6ba091c0490902 0x220a0a3c83b0c12 0x1c1439c83bd01a6) (w 0x310c21a86230f0e 0x62c43d80b9021a 0x182416c83fd030a 0x48c0a381cf1076)))))) (q (q (q (q (q (w 0x220a0b0c0b50092 0x223c0c484030552 0x51c01a87f102c2 0x63c02481f1016a) (w 0x58641d8609039e 0x8741218307077d 0x1c143c086d30576 0x30c22880210c46)) (q (w 0x5d62b482730c12 0x220c004831f059d 0x1a843e8885502ea 0x20ec0f88147006a) (w 0xaea0bac1070116 0x1b1436a802104ea 0x8320c2c6090d86 0x4c420f418998ba))) (q (q (w 0xaec15e8219032a 0x27423d81888317 0x2dc20c4c4b7071e 0x1b4c121824f097e) (w 0x5bc39c87810a6e 0x10d422b80210c46 0x61415181c30312 0x38c2b48bcb1106)) (q (w 0x9cc0b08175111e 0xcd4045818f0c12 0xb0416d81cf1076 0x51c35087d110aa) (w 0x1240f880b50246 0xff41ab80de82c3 0x63417382691302 0x506304814081bf)))) (q (q (q (w 0x1cc25a85c50371 0x504441840301a6 0x15a406f888f1076 0x51c3f8818d11d2) (w 0x58402480b50246 0x1144180817e81bf 0x115c08a41418186 0x504441411587ea)) (q (w 0x11fc4098569022a 0xd42cb8601093a 0x7c405a8123028e 0x37c08381610092) (w 0x1e04603810e822b 0x10d422a86231026 0x164c2bd8397096e 0x5d60ed8cae82df))) (q (q (w 0x17ac10383d70a2a 0x302c2cb85e90bda 0xcec22b8853096e 0xb9c134826702de) (w 0x5be2c9883b0c12 0x92c2c5852f02cd 0x23540c780890b1e 0x164c18e816f030e)) (q (w 0x1a8444780e3020e 0x220c05a856903e2 0x223c41d86091796 0x51c0b080df022a) (w 0x12602480b50246 0x2082044c39301b5 0xafa06dc823003a 0x82a06fc22b027e))))) (q (q (q (q (w 0x125415d89c1060a 0xf841f185dd0746 0x9cc20d82950522 0x1b4c25f831b0232) (w 0x45646989c30e1a 0x4662ca82c102e1 0x1c2c094811d00f9 0x4762c5807d85ae)) (q (w 0x48e41d844b1125 0x205a094c49d0911 0x4fe35088d70016 0x58663e8beb0429) (w 0x270a0b3c26505cd 0x155c447874d0592 0x2e1c06983f9190e 0x13740d1805305f2))) (q (q (w 0x234c39c896d135e 0x182431187810f0e 0x112c41d82690ad2 0x12fc2d4801d07f6) (w 0x6743e8812a82df 0x8942be82ed0da6 0x1e2446b81a90362 0x273c586876d0f02)) (q (w 0x2f9422580531626 0x9cc327800b0c12 0xe0c2b084bf1076 0x5bc3688003027e) (w 0x48c1c280b50092 0x22a2095c0b50092 0x18240a0413f8986 0x4d41d341418ad2)))) (q (q (q (w 0x103c05c83db0292 0x5261cc83d107ae 0x5c419182990221 0x12fc0b285050a06) (w 0x5be46986d304e6 0x108c1d3815d0b25 0x15ec51b88130826 0xbe432c814902de)) (q (w 0x25b40ce84dd0352 0x19a43c481f312fe 0x1a6c43987870e72 0x504441817d0f1a) (w 0x188c3c082dd11a2 0x12fc22585690c12 0x3e4350838504d2 0x1242d480330256))) (q (q (w 0x4620aec01d016a 0x25fc4b6819d0352 0x7cc0ae85370a72 0x1ce4369878904e6) (w 0x1e3434d88730f0e 0x1824311878102fa 0x1a8425f844b0ad2 0x16a4019812b01f2)) (q (w 0x46600e80b50092 0x46608c847f02b9 0x5c20aec2c30e81 0x12fc0b285050522) (w 0x59646986d304e6 0xde41d381150a75 0x15dc40985d50826 0x19643c5872d05ba))))))) (q (q (q (q (q (q (w 0x25b40d481650af6 0x1e240ce87870e72 0x1a6c43984bf12fe 0x188c3c0817d0f1a) (w 0x7422585690c12 0x2d42d4803303e6 0x4541a2845c822b 0x5240b2857b146e)) (q (w 0x13740d482f90cb2 0xcc4bf896d033a 0x1e1c39c878903e6 0x1a6c439878105ba) (w 0x15a430486230f1a 0x220c08c844b02fa 0xe1435082690282 0x12fc09585a901f2))) (q (q (w 0x20ec00e80b50092 0x45602480b50246 0x15f44d289030fcd 0x16cc118849700a6) (w 0xe0c005819d0d4e 0x1e243c587190e5a 0x1e841538be50896 0x4662b087f10fba)) (q (w 0x48e0ad874512a5 0x4663688bef0231 0x7c409f8ccb17c9 0x12409581150232) (w 0x268c2444115816a 0x324208cc5ed093a 0x1fc10a84890d6e 0x75404e859909a2)))) (q (q (q (w 0x175c65e84910aee 0x148c13485d3186e 0x454024801d0a4e 0x2c05a412b870a) (w 0x1004150400b8092 0x9cc16081cf0316 0x88c384870a827f 0x15ec09f810f05ce)) (q (w 0xe0c58686a704a2 0x220c06985571762 0x234436987190016 0x2f9430487810f12) (w 0x1efc3e886a11076 0x15841c281150092 0x2e05a812b0da2 0x9543be8a2508e9))) (q (q (w 0x2ec41c186a7161a 0x1e043c486d30e32 0x20ec5f2860904e6 0x15843df87d10d42) (w 0x1b3c38d86cd016a 0x1b44327800b056e 0x12408a83850256 0x2bfc3f8400b820e)) (q (w 0x2c1c285610f7e 0x12405a812b0da2 0x1a8c385400b822a 0x31f40c1812d066a) (w 0x156a095c3f917d6 0xfe4210888f012a 0x164c10c876508c6 0x238416082bf01d6))))) (q (q (q (q (w 0x34c0ce83050486 0x178417c854b1106 0x2b7c5538a7509ca 0x1b4c35e87391376) (w 0x1e043c687870f12 0x27ac304870f0c46 0x149c225883b017a 0x6b408a8049003a)) (q (w 0x25605a85690016 0x254075c2971151 0x1ff204ac1f30066 0x52c0af806f0842) (w 0x86432d8131057a 0x178406080df0cae 0x26ec5538a751086 0x1a6c35e873910e6))) (q (q (w 0x1e043c687870da6 0x112c0be862313d6 0x6b4024883b0c12 0x3e40f980330016) (w 0x1be05a8569012a 0x1584024864f1761 0x2c037825b016a 0x186c08c85928017)) (q (w 0x12603e811d010e 0x1be24e84830b2d 0xf7a04ac82f1105 0x2bd405a40df8c5a) (w 0x2fa208ac00b0c96 0x20ec415888f07f2 0x45444180d30e8e 0x2d42b4801d097e)))) (q (q (q (w 0x20ea08ac00b0c96 0x159c0d885e50c22 0xcc188830104d6 0x1e1c382856903e6) (w 0x180c30f8781022a 0xfec32580b50896 0x299c41d41198016 0x1d1c0b0812b18d2)) (q (w 0x148c63081191106 0xfec13481150bce 0x187c3c0878f003a 0x2c325844b0c06) (w 0x2c05380b4822b 0x13944f5840d1076 0xcc08a81ad1376 0x1e04369856903e6))) (q (q (w 0x1e1c39c878d0d7a 0x2d422586030c3e 0x2d2053c00b0c96 0x28ca08ac00b05d2) (w 0x220c069861508d2 0x2c5427285e1022a 0x1a8406d81f1035a 0x1c3439c872d014e)) (q (w 0x187c3c087870f16 0x15a4301864b0896 0x3ac00580b5003a 0x20ec1398610814f) (w 0x2d2075c1f30066 0xb72084c00b0212 0x3ac32c84bf0156 0x1ac21e814d0182)))))) (q (q (q (q (q (w 0x20ec16388730c1a 0x7cc01986a10212 0x2044225817d003a 0x1e3c36980a701f2) (w 0x24fc3c6869b0f02 0x2ae05a800b0c96 0x3043298cc30ce5 0x2a9c16588731086)) (q (w 0x1e3c369844b02fa 0x1e1c39c869b0f02 0x1af42b481ad1376 0x2c325893f0f1a) (w 0x2ac08ac83b016a 0x29c07c81f30066 0x2ac08a86d08157 0xcc0f980a701f2))) (q (q (w 0x119c11a8844814f 0xcfc139876315a6 0x45630785bc8157 0x9aa08cc1b515ad) (w 0x3c43a6411d8736 0x31841fe81270332 0x3c408e888e81e3 0x1e1c39c89af0bce)) (q (w 0x15a41808451100a 0x6340058603016a 0x382093c0a7003a 0x7409388830806) (w 0xe12070c0a7031a 0x222093c0e104e2 0x943a9806502d6 0x21fc2f9828d0136)))) (q (q (q (w 0x34c3e7812d1062 0x38409388830806 0x29c00e87f1031a 0xd8c3c0852c8113) (w 0x13fc381888f0da6 0x13740d482f905fa 0x17439c86f712da 0x20ec13982c7080a)) (q (w 0x15a405381f10d42 0x220c0f980330c06 0x25fc005801d0212 0x17605a84bf0112) (w 0x44c07e80850a69 0x3861fa83a906c6 0x2d6405785890fd1 0x384447831b0bee))) (q (q (w 0x234c376883b038e 0x1cd439e84350882 0x15c12b8a3d01b6 0x1741c285330e22) (w 0x2c30180b5097e 0x220c0f980a70112 0x149202ec01d0212 0x3863a383d517d6)) (q (w 0x14d4292847b0f51 0x74657874707ae 0x7c25585fe824f 0x179c65780e1024e) (w 0x7400582690a46 0x2354042823e81c3 0x44c29f838d030e 0x2c9a089c3f506e6))))) (q (q (q (q (w 0x1c0c06d82c103ce 0xf54657883b0e56 0x139417c82fd060a 0x1b4c35e87391376) (w 0x13043c0878d0f0e 0x306431189eb0d86 0xea408984350b72 0x2c301856907ea)) (q (w 0x6b40f980330112 0x1740708385016a 0x29c00e81091106 0x19a414284da8227) (w 0xa12093c7170e1e 0x2c1460c873f0cd2 0x188a095c2b300ae 0x4fe22982fd174a))) (q (q (w 0x1784260825314e5 0x4ac3bd8051024e 0x15c159810501c6 0x2c30181ad027e) (w 0x54a028c0b50ad2 0x1b4c0fb870304a2 0x188c05e87810d5a 0x180c0d6813f00ae)) (q (w 0x5c41d85690016 0x23ec0f481c30382 0x22546578af7119a 0x14406d827d020e) (w 0xcc0f98113111e 0x2c142f18adf0112 0x220c02e80e1070a 0x2d4053801d0212)))) (q (q (q (w 0x1c0c06f893e817b 0x199c36c878b0e1e 0x1ff405d80dd0ce2 0x178c47080bd0882) (w 0x4fc5828adf154e 0x15a40058603035a 0x70400b883b016a 0x41c44a8caf15ee)) (q (w 0x44c447805101b6 0x220c02e80e1070a 0x7cc053801d0212 0x13205dc0890066) (w 0x1ad40fb82510962 0xf5c1cc80bb0e7e 0x15c05a81ad07b2 0x70401580250f52))) (q (q (w 0x23ec0f488d50386 0x22546578af7119a 0x14406d827d020e 0x3841c28113111e) (w 0x7cc00e81091106 0x29c02e80890066 0x188c34a80bc804b 0x2d42b48025086a)) (q (w 0x22a2012c00b0c06 0x94053834b110e 0x15843c08b9c804b 0xae05a80250016) (w 0x1fa45c882251879 0x8d409981350c6e 0xaec21e860b02b2 0x1b4c3c787390a56))))))))) (q (q (q (q (q (q (q (q (w 0x1e043c382c704e6 0x158435089671076 0x180c05a87d110aa 0x6c012800b0c92) (w 0x9405a88550fa2 0x9740e9401b8016 0x2c4c5ea81450352 0x2a3411b815f1076)) (q (w 0x1e3c01e8a5114ae 0x1efc25f802b11a6 0x2d41c286030c92 0xae00d800b004a) (w 0x2c32486031621 0x6c0a3802b004a 0xfbc1f5400b816a 0x2dd2012ca1b0037))) (q (q (w 0x762015cb350a02 0x1aa201ec0cb01de 0x9dc166404d81ca 0xaf2028c29f0542) (w 0x1b2436a89930276 0x38c20589c90d86 0xb1c13982b300ae 0x15ec231820880bb)) (q (w 0x15640f18b268113 0x1f62053c27d068e 0x2d640b882311ae 0x2a027c04f064d) (w 0x5d45ff40bb89ae 0x25ec0dd8af1051a 0x41c265880d0a3e 0x120c43b40bd8016)))) (q (q (q (w 0x16640408945063a 0x75424885130a22 0x132c28d846b0a4e 0x157441440cb8016) (w 0x21cc3c887bb0c4a 0x9640f540dd8096 0x2c28d80ed0466 0x173442340df9152)) (q (w 0x11541d583cd005a 0x146c43b87c709f2 0x32bc0db84cb1152 0x1e0406e402d8016) (w 0x1a2c34b86ab0e4a 0x15c225817d0566 0x146c60a88a881bb 0x126423380dd0c66))) (q (q (w 0x180c15987d10996 0x192c225817d058e 0x21da06ec8230016 0x22a406f851b036e) (w 0x1e0206fc00b0996 0x37c3248c750702 0x208c27185c5086a 0x118c25940df87ea)) (q (w 0x31d419f8379086a 0x1dac3c6879b0bfa 0xa2401686350c92 0xfd406f8caf0516) (w 0x37402e8c09111e 0x132c1da86031076 0x2c41182b303e2 0x127c1308b4480bb))))) (q (q (q (q (w 0x186422b83d681bb 0x22ec1d685f509e2 0x88206fcc810fc6 0xc5c27d40e18b1e) (w 0x17d424e86191432 0x37415c40e58016 0x17b4578875b074a 0x132c06f828d0016)) (q (w 0xb3c18e81f10196 0x137a06ec00b020e 0x70c127831301c2 0x2e406a80cd16a2) (w 0xb44167805701ba 0x22a441d8273182a 0x208c159805d0196 0x2c08380bd03e2))) (q (q (w 0x14445a0831c80bb 0x146c293846b0922 0x11c205ec00b0996 0x25ec0dd80770aae) (w 0x2c06984cb0a3e 0x15b417f868281bb 0x4cc1998a5b01d6 0xcfc30685af043a)) (q (w 0x1d8c15e8ad3046a 0x1b4c3c7871900d6 0x192c30187810f12 0x20ec16382730fa2) (w 0x1e3c055406b8896 0xfe424240ab8da6 0x1e6c36d824281bf 0x223c234895117e2)))) (q (q (q (w 0x3204055872501be 0x15b42ae87c70572 0x2f9431288a90aa6 0x9cc163844b00d6) (w 0x1f44411880d1076 0x37406986030c96 0x2ae005805d0fe2 0x20403f82e105cd)) (q (w 0x540df80650136 0x3740558239031a 0x2c02e87f101a6 0x26e28e88a8802b) (w 0x1e8c0fa40ab901a 0x8e40d981bf036e 0x1fc406e80cb0156 0x2c02e84cb002a))) (q (q (w 0x17624e822e802b 0x3ec3d882d50241 0x2bdc0df8c811506 0x2ae005827d195e) (w 0x6842a8859b0441 0x2ac0db81e70ebe 0x132c1da8c09111e 0x32e005851b04fa)) (q (w 0xcc449183930ec1 0x3204409859b08aa 0xc7457b89170a22 0x32c1ed8811005a) (w 0x16a413e80790fe2 0x2c28d84cb08d6 0x32e0dd800a805b 0x2a06ec5290015)))))) (q (q (q (q (q (w 0x133c00540e1899a 0x3b6276800a81d7 0x2a082c4fd0015 0x13dc005410989f6) (w 0x48627a800a8227 0x2a093c4f10015 0xc3c005412b89e6 0x4fe2b8800a8277)) (q (w 0x2a0a0c1b70015 0x13e40054147837e 0x52e59e800a8293 0x2a0a6c9b70015) (w 0xcf400541539866 0x57e622800a82b7 0x2a0b0ca190015 0x1dfc005416592e6))) (q (q (w 0x5be4ab800a82d7 0x2a0bacc810015 0x2b44005417f89d2 0x61e560800a8307) (w 0x2a0c4c7730015 0x1eb4005418b92de 0x67615c800a832b 0x2a0cfcadb0015)) (q (w 0x7f400541a98f8e 0x6be28d800a835b 0x2a0d8c4cb0015 0x147c00541b592ee) (w 0x1e603c800a836f 0x2a01fc03f0015 0xcb400541b98fda 0x6fe1e1800a8377)))) (q (q (q (w 0x2a0e0c8c90015 0x21dc005407780ee 0x756108800a83a7 0x1620ebc4150015) (w 0x106400540598176 0x776119800a83b3 0x2a0f5c3690015 0x69c00541cb8396)) (q (w 0x5e60bc800a834f 0xbba020c0410015 0xd9400540bb8176 0x7f635f800a83eb) (w 0x2a0ffc8ff0015 0x11b400542098626 0x84626f800a841b 0x2a10ac3ff0015))) (q (q (w 0x11ac0054223854a 0x8be11c800a8457 0x2a0a1c1430015 0x64c005423189aa) (w 0x2e4c6800a8327 0x154405380810441 0x2ac0a081e70342 0x2ae13e81b10752)) (q (w 0x14440f4854d0b39 0x822110c1b10a2a 0x1e342a686b51932 0x115422b8c750022) (w 0x88409383d7086a 0x8c457f831d00ae 0x68c0a381750f46 0x2ac44a8caf15ee))))) (q (q (q (q (w 0x22a42b2825b0c92 0x1e41c2802d0fe2 0x1e607787b0805b 0x2ae01f84330682) (w 0x167c09c80790685 0x5043d182310156 0xfc26c8af700fe 0x5413e802d01a6)) (q (w 0x5840fc83d6805b 0x51c02e87a3021e 0x32bc2b28af715fe 0x9f405e87f11152) (w 0x1e616b8b2703ce 0xcdc391845d0365 0xfc07783750682 0xab40f3807901a6))) (q (q (w 0x9f401682d7164e 0x26cc4344015802a 0x6b400a402d8362 0x1e606e810c802b) (w 0x560d688550029 0x6d2055c9e90855 0x3d409240bd8196 0x6e402f8409066a)) (q (w 0x1c2c1788199019e 0x32c0ef81db0292 0x540d881c100ee 0x1e1c382891880bf) (w 0x18243f886230186 0x20ec02f855305f2 0x6dc06580bd0292 0x5444184430362)))) (q (q (q (w 0x192c0358a2c80bf 0x220c221882310aa 0x1ae02f880d002a 0x60c2cc848303b9) (w 0x14440eb831d0922 0x540d88527035e 0x3be327823a81bb 0x1ac06e81999152)) (q (w 0x220c221805f101a 0x8ec454405f802a 0x544418443035e 0x6c4293813680d7) (w 0x149c0eb8490826f 0x13a09bc1370362 0x6bc09b404f8606 0x5ac013818a826f))) (q (q (w 0x6dc0a4801504d2 0x50a0dac0cb0362 0x32c0a4835d026e 0x6e605e81b70362) (w 0x4b41a280b303b1 0x2b425a809d08be 0xe841fe887100e6 0x58a04ec137002a)) (q (w 0x2ce06581b104fe 0x23e027808f0e55 0x30c298801702d5 0x1e04369878d0d36) (w 0x180c05e85530c46 0x32c00a888308a2 0x20ec16381b70362 0x58e3e888551046))))))) (q (q (q (q (q (q (w 0x1fc40c680f111bd 0x150c2a480b302c6 0x5240da835d0aea 0x6c40db80cb017a) (w 0x235405440b380be 0x9641c6804106b6 0x6bc0ee81830242 0x17c00a81b11152)) (q (w 0x267418c808e8153 0x1a3437380d907e6 0x11c23b83af0d86 0x154c061845b0d72) (w 0x6c445481af0306 0x208c159885500be 0x1fc441d80b3101a 0x11e19c80151106))) (q (q (w 0x55c2bf878f00d1 0x2c5c3c0837d070e 0x96c1b88afd0a56 0x180c42a87d10aca) (w 0x192441d82c704e6 0xacc209804700d3 0x2cc40688230fe2 0x253c20e852a808f)) (q (w 0xb1c139856500d2 0x11c05486491076 0x203441187f10566 0x31c05d40478166) (w 0x159c51182dd043a 0x1c141cd843d0ec6 0x1e043c3888f0da6 0x154c00086230406)))) (q (q (q (w 0x6c445481af0306 0x17c0c686030fa2 0x1144411883b058e 0xce400a8883008e) (w 0x161c3c7863680d3 0x27343c08131011f 0x96c1b8852b162e 0x104c03486490aca)) (q (w 0x2cc40688550fa2 0x208c41d82c704e6 0x1a600a888308a2 0x5d40208c610125) (w 0x6a40c1816f028e 0x6c445481af03ba 0x2a602f818d002a 0x1e040988135011d))) (q (q (w 0xdc42958b17139a 0x2a4324856504b6 0x9cc163845100d2 0x2cc40680471076) (w 0x5444188550fa2 0xe3c40940479046 0x165c25b8591039e 0x1a6023805f0b32)) (q (w 0xebc1f9850b0285 0x20ec07f8197111e 0x165c0ba82c105b6 0x12740f28ae70b32) (w 0x5444181b10672 0x208c3f882b3026e 0x17c02381b9101a 0x73c2c78592811f))))) (q (q (q (q (w 0x223a054c18f11aa 0x2ce23183a110ce 0x42401b81a30971 0x18641ac83550aca) (w 0x22a40d88069096e 0x30c22882b3026e 0x17c41180470166 0x10c201bc0151106)) (q (w 0x4240d1825b0d72 0x117c1b0835b0aca 0x23c05980a9006e 0x6c43f882b30186) (w 0x22a441180151106 0x11c0dc880d026e 0xbe408e403780be 0x5d404e8109111e))) (q (q (w 0xd1424e8ae70aea 0x15940c681b10672 0x17c02381371152 0x182400a888308a2) (w 0x1692047c0371076 0xde41c785b7039e 0x22a403484b70c32 0x1a6023805f026e)) (q (w 0x2ec0e181a503ed 0x16dc2bd848f0a32 0x159c06383210646 0x288c13582dd16f2) (w 0xe84447831d0736 0x96c3e881b108c6 0x1e04386882304e6 0x1e1c382878d0d6a)))) (q (q (q (w 0x114431187890e32 0x18242b280151106 0x17c02381371152 0x87405d82dc813b) (w 0x8a41cd806d0436 0x68c2b3888f045a 0xd6c039810907fa 0x274034845f06c2)) (q (w 0x1af43828719011e 0x1e043c687870f12 0x96c22886090c46 0xdc0c6883b0aca) (w 0x1f440d881b9101a 0x11c09b88a91046 0xde00a888300be 0x42a023c3310ec1))) (q (q (w 0x5f402b80c50076 0x318405b403b8186 0xb2c21e803b0fe2 0x3ec16082d51076) (w 0x51c0ba8a830762 0x1c142b3820d0282 0x223c369878f0cd2 0x1ac3c0878d0f0e)) (q (w 0x6c432589f50af2 0x110c01a8855051e 0xdc13e80151106 0xec06e809a8077) (w 0x52201dc037006a 0x6c457b816b0062 0x1c202fc037002a 0xe4c13680a50082)))))) (q (q (q (q (q (w 0xb40f488d51246 0x17c0a3817500ce 0xec01a81f1035e 0x1b4c0ac402d806e) (w 0xbec3c983871736 0x2bf42da839d0f02 0x2e7433289db001a 0x22a42b2825b0c92)) (q (w 0x1f443f880c3005a 0x220c228803510aa 0x180c41d8037002a 0x402381dc805b) (w 0x6c40d783930a42 0xfc055827d098a 0xff44474041806e 0x25842318473015a))) (q (q (w 0x15fc369878f0486 0x1e041bc837d0b0e 0x19245ce8afd0b6a 0x104454856504b6) (w 0x634055808b0582 0x180c016803f098a 0xec01a88550fa2 0x1a92016c83b006e)) (q (w 0x17840d288331546 0x255421f81f70416 0x15c57680c513aa 0x1a6c3c0825b0186) (w 0x1e1c382878d0d6a 0x182422885650c46 0x1fc401f80aa8083 0x344137808b0082)))) (q (q (q (w 0x7a440988d50692 0x2c9c08788a90386 0xb416b813700ba 0x220c42a87d11076) (w 0xdc01a81f1002a 0x29f200ac1ad0076 0xb62f485f101c2 0x2344334818100a1)) (q (w 0xacc0e687810f1a 0x59c03e4037802a 0xee00a82d70006 0x44a023cbd10029) (w 0x6ac4dd40518aa6 0x1a2432986770dea 0x4cc07486850d0e 0x2eec16582bd046a))) (q (q (w 0x1e3c0e384370d7a 0x1e043c688d10da6 0x112c3258a2d058e 0x5413981cd0c12) (w 0x1a6125857280bf 0x18c435081451075 0x15945ed406b802a 0x2a0a036c4511076)) (q (w 0x2d62039c0150e4e 0x1c3446983770bc2 0x14e4030407d802a 0x1e413482e70146) (w 0x162c3854061802a 0x1e413480610146 0xc0244061802a 0x412024c01505ae))))) (q (q (q (q (w 0x1daa047c1dd02c2 0x161419481d1047a 0x1ec3be82550432 0x5dc01c866b0cda) (w 0x16422488b10712 0x2e343608a070032 0x48c1c186ed0e2a 0x19f200cc0150636)) (q (w 0x46201cc2c501ce 0x6341fe80f7008a 0x175c000821e808b 0x9a40e7839303fe) (w 0x1ee09f85d48003 0x14e42f481610211 0x26e16b85930c42 0x1e408680011415))) (q (q (w 0x1fc170409d831a 0xff445a40a58102 0xbc50740a98742 0x2d3c38786050c0e) (w 0x114435c824913aa 0x541cd831b0aca 0x10b4015817e805f 0xfdc36e801b004a)) (q (w 0x254200dcb2d0752 0x1e3c33c83e31296 0xc6c234870d11a6 0x4a42c94025802a) (w 0x7ec42c8b8c8057 0x15600a8055070e 0x1d8c11a8b370a75 0x1b1436a872d0f2a)))) (q (q (q (w 0x126413986c30d92 0x192c301844b058e 0x6fc1f940ab82fa 0x2eec06c83f10822) (w 0xb1c24c84630156 0x57c0e1883b0b56 0x192c301831f00f2 0x21543e8817d0896)) (q (w 0xe1406d80f9002a 0x9e2055c3e50da2 0x2ac056cc750aca 0x2ae00a864b0896) (w 0x34c0f5827f02f1 0x64c0a4816b05e2 0x32c368807903aa 0x2ce00a838500ee))) (q (q (w 0x192c055844b015a 0x89454d40ab802a 0xa6c36a86630ec6 0x1eac16386c30d8e) (w 0x5415981cd1076 0x2de62d86ac815b 0x6ac11380370c49 0x2dc23c8a9b0cc2)) (q (w 0x36c07c81cd0566 0x2ac325803303e6 0x112c11d80150896 0x299a01bc0ab0c96) (w 0x540e684690f32 0x59406f8174816f 0x34c60483f902b6 0x220a05dc88f076a)))))))) (q (q (q (q (w 0x20ec05b80bb00be 0xc2c08381f10c96 0xdc01981f301b6 0x2ac225823b0156) (w 0x1a400a40378c96 0x8c10a81f480bf 0x62c02f842f000a 0x1e40fe815f04d2)) (q (w 0xdc36883850196 0x8742aa8098800b 0x1c643b183670aca 0x1e4c3cb86db11b2) (w 0x215413980470f36 0x52c41d88230fa2 0x180c0028649070a 0x1e1403580b2800b))) (q (q (w 0xcaa002c037000a 0x11e00a801d10ba 0x1406d80ad01f1 0x9c0ee810880bf) (w 0xff45fe812d08ee 0x2bc42f8818d063e 0x9e00a8785051a 0x2a14034c54f0e01)) (q (w 0x1ae00a839b076e 0x1e0405f87290229 0x67c31189d50826 0xbe417d81090aa6) (w 0x5c228860300d6 0x9c44780150736 0x20ec14685f115e2 0x27c17040278f0a)))) (q (q (q (w 0xa240418753048a 0x321c0c9816b18c2 0x73404a8027019e 0x7c40f980db1152) (w 0xdc11780050f0a 0x288a035c01500be 0xff44478c2f00d2 0x114401380b900d6)) (q (w 0x7cc301822f012a 0xdc02f87851152 0x5400280db039a 0x283c57d8bba804f) (w 0x25444780d90636 0x19420183fd024a 0x24c3a980a50162 0x9c0a3828b02ea))) (w 0x36c45481cd1076 0xdc02f8785031a 0x18c400a800503e2 0x2c015000a)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,72846340781312057306759264),(1,12282306713),(2,1491071),(4,968391031161602144),(5,124806784991399),(6,486439342995562516),(8,128657491853459),(9,128657491853475),(10,102),(12,4783988983927383430246499463408294992009166854),(13,75263565330337945795682401),(14,2040049),(15,1085497817156280416),(16,1039897440728820040731788967942),(18,124828342960072019464167511),(21,75868876794871850925539425),(22,15235498188),(23,311995045596486664602253713428),(25,917571),(26,16644497448),(28,3579060201954101092383),(29,1085468126248902782),(30,959367336212717664),(31,12282175621),(32,18777069633465082521054222583716773894),(33,16107864176),(34,8892299018064478019680),(35,1121496372974846048),(36,1085468125778919521),(37,10330428905398617710597),(38,1764733060227308270370662765346820),(39,1477227411719659525),(40,127558516768877),(41,1736788),(42,4169356004615017250833),(44,3911115113777477492740),(45,720660063086321797),(46,120408805195872),(48,72844496007816696174608481),(49,83572548509828),(51,92369178402948),(54,62128111894548),(55,120410953203838),(57,74961333740309805597352068),(58,2039866),(59,11342651539),(60,15637749872),(61,1085498366040318128),(62,227056533880919),(66,16174686366),(68,72845455270037573746819167),(70,1126030763155767392),(71,8892384613398788874404),(72,18481798238920486104565888034950859789473567604755738193543174),(73,596740600101897908671720087684),(74,14227996756),(75,235851754053649),(77,596758433750246826178763849854),(78,761192458121773152),(81,596759038581929365039051759713),(83,118209782243472),(84,64987585115574268408610912),(87,391851654447833107),(89,10268573736),(90,100061195714584),(93,1117009816851783766),(101,1384613),(104,100617126412414),(109,12214730806),(112,1925347),(114,5030617005956167890163309038813310),(117,1859747),(118,15235326117),(119,62128917282857),(124,10201464856),(126,7969961829223414095968),(128,963857191877664914),(129,963870386419859607),(132,129757540286628),(137,129757943185572),(139,943358672613411962540236906576),(141,9224453029423104376935),(143,10805747849),(145,508965588677738555),(147,15637979301),(149,15906414757),(157,14295867589),(159,16175177933),(160,1351843),(163,1351813),(164,127558517031076),(165,2039977),(166,124258572599437),(167,1126018117094326368),(168,3166831053069784294576761143482018683238268932),(169,8707881137816957386884),(173,118211795517593),(174,17614096549201299538270537871381364742),(175,16174620838),(176,128657491927237),(180,122609909063777),(181,1044959372592316548),(184,427412266665269416948554249820251579531268),(186,16644350098),(188,8560307183028324941988),(194,93996417724510763839782918),(195,129755526758563),(196,9224353938685625409714),(197,132502963691656),(198,10805780576),(200,725166411626971233),(201,15234908292),(202,14161322130),(204,1117024655493529641),(205,783718705347731559),(206,15839436933),(207,132507057733765),(211,972894630655221908),(217,1130520614727041120),(221,1878091215506415636),(222,72844274606351017906864224),(226,553999384854183958),(227,1860043274912604195),(228,186922815889433),(229,16778936483),(231,12818972798),(233,8892375602900999250084),(238,16175177946),(240,17115778067269610577007001143332904966),(242,122610244370528),(245,118761551372436),(246,783718705347706983),(247,819750800901554279),(249,917511),(250,97866468180008),(254,132506923114660),(256,747934906554279674405287488319758926636795549309714350086),(258,1414184712981143578),(259,579426366653438221551452692649),(261,222852179097177081184545456132),(263,8892402604703191384160),(264,1116986177217511556),(265,1126030763626053758),(266,127555362431109),(273,972894631594926176),(277,1085495068713459917),(279,117108995465312),(285,576522881220706345),(289,52174673550995853869588918259100549126),(291,131957435752551),(294,8191345273355742879840),(303,13208377720163478659113),(305,968374537145278590),(309,4501491993328126410820),(339,16711164001),(343,7010587002410225524839),(363,12819292286),(364,12819226750),(365,12819095678),(373,8818120195063262576688),(377,8892326039662778892384),(399,1630311),(404,13577380161131853250607),(408,124259781009586),(410,11879653534),(419,12819292304),(421,131955623329888),(424,100616455315603),(437,131953274978463),(439,132503903142046),(450,1376296),(453,1085471974405382240),(457,132505178087520),(462,70374851780628),(464,122609975935072),(477,1860043276791627798),(484,116012168552597),(500,1338795032119645340191328261160964),(506,119311441764448),(509,11275206696),(513,119311307055200),(519,1117012018962038881),(520,1117012018827821153),(523,72846488553451618963824736),(528,124826092304153396034289690),(541,12987084341976249327648),(547,4169401053807846653964),(554,121510733455456),(555,121510330736736),(556,74961296707187526385631317),(575,16846250110),(576,122606217838688),(577,122610245099646),(579,122609976205438),(580,1004422578033639521),(581,1004422574275289185),(585,53198971801220557407690848),(589,8892123356786410455136),(590,16846119038),(593,122610378874976),(595,122610110439520),(596,122609573568608),(600,8892308039558390743136),(602,999920078052130912),(603,999920077515260000),(612,131406606360702),(624,1117024664620957799),(629,4685909857631452954632),(661,4722852905718221520922),(668,132507192090750),(670,986405426651365472),(672,576522880885063721),(689,75566719217032421788409952),(700,69825498636373),(704,124825649622811528627937321),(705,995414827412619360),(709,132507191599230),(710,138003676127358),(713,130856783429758),(714,137454926938238),(715,137453853196414),(716,137454927200382),(721,1080995317913337959),(728,549710364954037452123745222802),(749,104465417224288),(763,1477237308465381384),(780,138005353955454),(781,137454926880894),(792,69826572509225),(811,14647012050793696116740),(816,732891635532022648989645217815),(817,3481897),(820,3547417),(844,3416349),(848,16643440680),(850,124826092376219787239112746),(851,13577380161132188934161),(859,137454121836691),(860,229255422844948),(861,8892285521561193054304),(869,3547447),(872,16107044904),(873,3383611),(877,3547451),(884,3449161),(885,3481929),(889,1783483732595408962),(897,52174774963043872127941037995356897284),(898,3449173),(901,11678261401),(902,3383639),(906,3514711),(908,3481969),(918,3514721),(919,4722915975356807348304),(921,1860053722890649650),(930,3449191),(934,136350314676356),(937,104465417052256),(948,824251101054394471),(956,11437247068867953811497),(962,16711360608),(977,117112149655684),(980,108312969625746),(984,117108324352147),(989,1585337444088782880),(992,6288279868767549849566289473118233),(1005,566265585575116845042268244757826425569300),(1007,56494339996465087726845322879498846214),(1033,136355147104460),(1043,968391031162069145),(1044,262470491963644302907209203716),(1053,58),(1070,16711868512),(1091,16711852128),(1118,1585337444088922144),(1129,3383655),(1130,11678261344),(1131,16711852185),(1133,118210252169363),(1134,208915799908411),(1136,262466260354309245034119086084),(1138,3449175),(1141,106390195064580722184085536),(1152,12987016787981436059680),(1153,16711868629),(1161,7859114700806403817619),(1185,1080995318114664551),(1201,11585127269531094761514),(1220,93695551328666912121307177),(1221,968374537145335961),(1225,3514649),(1246,64987511238528729869394067),(1258,4501491993328126410772),(1263,1531277205324840980),(1264,4722938500502373802071),(1280,12618523306555163205702),(1283,1540284404982276166),(1308,4722915972607424217108),(1311,968378385771675807),(1314,761199607497760901),(1329,954852741401976978),(1334,963857191877664917),(1357,10920724719606218145817),(1380,186923151433795),(1395,137454121869459),(1400,16644464772),(1403,12282265748),(1412,576507486111490073),(1427,12752183462),(1433,12214820918),(1447,3468402264857574424596),(1448,138665908974827849842021269512),(1461,15237506057473788264470),(1470,819742003801809045),(1477,38690127719664211100139600),(1495,549498534006267929),(1513,576527828217643033),(1522,25502294113),(1533,572019281996030039),(1545,463918594066292761),(1546,7584096281),(1584,136350314733717),(1590,11946721301),(1610,1540287703718486101),(1617,855784546259722390),(1623,136353737359509),(1627,118210252169369),(1631,963858841145106578),(1639,972895730300248087)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2446302 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xa32000c2e50001 0x20408f8063042a 0x62c00085db05ce 0x6065807904d2) (w 0x198c4c986610221 0x5402b86c70d92 0xa345be83f2804f 0x164c2f685eb05b6)) (q (w 0x141d0831f011a 0x21c5be4037802a 0x11fc14683f30b46 0x1418f85ed0bd6) (w 0x6241ea405f802a 0x5040a387a3050e 0x34c11784030a7a 0x17a42cb40638366))) (q (q (w 0x170c2e384810226 0x1963a9820f0716 0x23c24e83ab0395 0x162c0f780cb03fa) (w 0x57c00282690146 0x1c0b54069802a 0x162c0f7800b00d2 0x1e40af82690146)) (q (w 0x52c3f88c150da2 0x5400283850196 0x25c02581508017 0x1acc0e386991326) (w 0x26243e086ab0d5a 0x9c41d82730ef2 0xacc0f980330896 0x5407c817d0016)))) (q (q (q (w 0x2e005844b01de 0x1c042bd82c10b01 0x17ac1dc8599029e 0x2d4406c83f30732) (w 0x30c228883b04e6 0x223c00483a100a6 0x73415980571826 0xc7c2d4800107f6)) (q (w 0x543f880050016 0xe6435b85b0804f 0x46c03682db01c2 0x14c02f80c3029e) (w 0xc7c00483a1006e 0xce00a80cb000a 0x92c0f580d50421 0xb9c3d888d5094e))) (q (q (w 0x91c19a81030272 0x165c2ca81e50902 0xb9a01bc015000a 0x5840a482070926) (w 0x186424e828d01ca 0x17a42f685eb08fe 0xde00280cb006e 0x12e00a83450ac5)) (q (w 0x2bc40c483c90519 0x38419d819d0212 0x142cc811b1286 0x2914108405f802a) (w 0xa8c15d81c3042e 0xf8c38b86cb0db6 0x4e43d8805f08c6 0x9cc06580050096))))) (q (q (q (q (w 0x12e00a831b1076 0x18642c684570499 0xb6417281030096 0xdc16082db039e) (w 0x223c07180050016 0x61415140378fe2 0xdc441404b84e6 0x1824019888f175e)) (q (w 0x1fc4005883b0aca 0x2752019c0271152 0xe641d8819500a2 0x2d4406c83f30bde) (w 0x114441d82730c12 0x241d080530186 0xacc02b8c13111e 0xcc1c284e1039a))) (q (q (w 0x2c18f87f1004e 0x2a6a013c015000a 0xacc06186b90d5a 0x132019c015039a) (w 0x5c412f829300aa 0x1b4c46981c70776 0x188c135878105f6 0x20ec13986090246)) (q (w 0xbc1cd80c7017e 0x1f743d087e70636 0x73402984510066 0xe14443856504b6) (w 0x9c023814b10ba 0x2e00a80050016 0x20640298b33175d 0x159460a885d110e)))) (q (q (q (w 0x2c41180db0fb2 0x2e42f681f48017 0x55423187df0426 0x56c44189011716) (w 0x32c2b283830fa2 0xdba013c38500ee 0x162c1f9870b01ea 0xc7c2cb85930bd6)) (q (w 0xce00a80050016 0xd5408489bd02e9 0x17a42f685eb0c32 0x1c2c2c585950baa) (w 0x121c042813905ce 0x2c03781dd0066 0x31b44ef4033800a 0xde1cc83b1032a))) (q (q (w 0x17542fa83910059 0x120c264858d03ba 0x16c578803707e6 0x84151870501b2) (w 0xb8c172808b030a 0x14c01982c1039e 0x18405980bb039a 0x21543e8831f0b52)) (q (w 0x2c41d82730896 0xb600a800507b6 0x90c09e82fb088d 0x9c16089010a56) (w 0x56c2bd857d00a6 0x32c2d983290d4e 0x1b4c38287190e5a 0x1e1c3c4878b070a)))))) (q (q (q (q (q (w 0x193c5f285410f02 0xb445483830aca 0x112c42a87d1000a 0x2c41d860904e6) (w 0x171c1734027802a 0x18642c5822b0e16 0x142cb85930bd2 0x15740ae402d8016)) (q (w 0x188c50380210ada 0x1d143c08715012e 0x112c284807d0e92 0xc6c01c860904e6) (w 0x244a019c015039a 0xa34244817502da 0x15ec2ca85ed093a 0xb423181690066))) (q (q (w 0x223c41d88550fa2 0x142d480b3004e 0xf5a016c00b01a6 0x12742148ae701da) (w 0x5d43d189130272 0x16c578828d0282 0xb94045804b01b2 0xb416082db039e)) (q (w 0x20ec42a87d101a6 0x16a405981cd000a 0x782016c0150016 0x9cc225839b0402) (w 0x540e6831b0c12 0xde04982e68067 0x2cc019802d0129 0x20ec42a87d10b52)))) (q (q (q (w 0xb6013888f0016 0x1c6439680910031 0x1e2c09184650dd2 0x150439787870f12) (w 0xe0c2b2864f17ca 0xc6c01c802d1152 0x20ec3048027111e 0x143e888550896)) (q (w 0x6600a800b020e 0x10c02984430475 0x235c0a58385054e 0x660058019003a) (w 0x1502013c02b0b29 0xe142228383054e 0x208c06d80b50296 0x6600581070032))) (q (q (w 0x51c0ba828b006d 0x2743c2818d00ca 0x2c00280190b52 0x325404485088057) (w 0xe4c01088e50e8a 0xb040e782e30116 0x1144447831b0056 0x18c0e680530152)) (q (w 0x63418f85a90166 0x9cc42a87d1000a 0x643c288231076 0x2a2010c0150016) (w 0x14031402b8012 0xfa2016c0190016 0x1ccc1c38243098e 0x31c05f82fb0da6))))) (q (q (q (q (w 0xbc1358781022e 0x14c228839b0c46 0x223c18d8123005a 0x8445485650056) (w 0x215441d82730c12 0x1e140c688230fa2 0xc7c002800b0032 0x5340384005802a)) (q (w 0x28e466784ea8017 0x23ac01287248033 0x122a015c88f0043 0x13ac06c83f30662) (w 0x32bc07580a700fe 0x15c13e831f0172 0xea4002828f0d42 0x1cc0ba402d802a))) (q (q (w 0x1a840f88141028e 0x62017c005051e 0x2e401680530822 0x15c18f802f15ee) (w 0x192c301828f0d42 0x5400287f10896 0x180c325844b0056 0x6600287f102fa)) (q (w 0xae00a86310085 0x3e4446817d0041 0xc7c00d82a70c06 0xe1400e802b0896) (w 0x5400c80050296 0x52c1c2844b0476 0x1f6a00cc019054e 0x14c0f680b90376)))) (q (q (q (w 0x209c16082d315ee 0x32dc07b898b005e 0x9f43018003063e 0x175200dc015000a) (w 0x5cc2a981750126 0x34c45e862515ee 0x254392878106f2 0x9439788a90af6)) (q (w 0x11a45fd89e10af2 0xc01f801b111e 0x112c002864b0c06 0x10a00dc0150032) (w 0x6c00e88d70476 0xc1c2864b0896 0x35a00cc019000a 0x1c00981870276))) (q (q (w 0x2042ea81ed0a72 0x77417381910142 0x236c0378af7010a 0xb5c593802f04c6) (w 0x22a414786a103e2 0x1413e87f1182a 0x252003c0150032 0x72405c82f9034e)) (q (w 0x1b94380810b0bee 0x103c44783bb0d16 0x30540be8057000e 0x70c14786a10fe2) (w 0xb5c15680d9164e 0x54002801904fa 0x3042ae8058800f 0x17dc3dd843b0c4a))))))) (q (q (q (q (q (q (w 0x1b9439287810216 0x240c44683bb0d16 0x10c0be8057076a 0x36459381c30fde) (w 0x7413e82d7055a 0x112c153814b070a 0x540028019000e 0xe14153844b0476)) (q (w 0xe12003c0070296 0x6402480030332 0x4e00280070896 0x18242b2825b05d5) (w 0x1d41538043004e 0x3cc65b801311ae 0x1241c2827d055a 0x1416b80070006))) (q (q (w 0x1c424d40078032 0x88c0538067010a 0xfd465780d501fa 0x1a840f880070752) (w 0x140178af7051e 0x16242ae86a48027 0x1e0410581c71052 0x17841cf830305f6)) (q (w 0x2f4c58488dd073a 0x1ca00cc0150c06 0x1a840f880d7001e 0x140178af7051e) (w 0x9ec2108828801f 0x18ac31487030bca 0x42447084bd0a0a 0x180c2a9856d0aba)))) (q (q (q (w 0x6e00a88d30da6 0x162431582fb0e05 0x17843828505077e 0x3431189d50f0e) (w 0x2bdc05c86030036 0x234c3698451000a 0xb940de400d802a 0x1c002834705c6)) (q (w 0x1a2c0e3800c8037 0x36417381730216 0xaac15680850386 0xa4018801b147e) (w 0x6400780170046 0x2bdc05c80131106 0x21543e8827d005e 0xa3c35087f100ae))) (q (q (w 0x3600a80051076 0x12dc0bc85cf0961 0x1c002827d096a 0x7c1e78108801f) (w 0x78c57b88d5001e 0x1ec410881750e9a 0x8144b1812f042e 0x17841ee84630c5e)) (q (w 0x142406c84bd0bc6 0x1c3446983bb0a0e 0x1c002883b0da6 0x6a007c0150636) (w 0xf5c22b858300e2 0x5040fb87a304a2 0x1457b81a70346 0x32fc6514013800e))))) (q (q (q (q (w 0x1c400d85db05ce 0x61c0a4813f0b96 0xa2c65780cd01d6 0x1b942fb82f90026) (w 0x1fc402b800f0d56 0x7c4033888f000e 0x54002828f0d42 0x49c09585d8801f)) (q (w 0x1c1e983d70962 0xb9a009c00515ee 0x1c4409801b082e 0x4c00f845708aa) (w 0x2bdc0ba8351010a 0xac200bc007000a 0x6600282e7197e 0xf8431785e512c5))) (q (q (w 0xac406c8b6b07c6 0x68410b800b0036 0x5c1458caf01d6 0x9f4369870d1402) (w 0x7e00a80051076 0x2bdc00b83ad02e9 0x172c00c4017800a 0x61c00581490036)) (q (w 0xa2c65780cd01d6 0x1b942fb82f9002e 0x19c00781c3003e 0x1a843f8805703e2) (w 0x223c18d8005051e 0x35457b400b802a 0x2e002800b028e 0x71c375804f0cad)))) (q (q (q (w 0x1c04383846f0de6 0x7245a7856d0aba 0x220c22c80c308a2 0x223c18d80af0016) (w 0x1fc42d4883b001a 0xa3c35088550fa2 0x22a2005c015000a 0x1414786a10c62)) (q (w 0xe12005c00b002a 0x221c0a5834b0c62 0x54003800b003a 0x99417980128017) (w 0x2bdc0a0819b0f46 0x9f416b82ab000e 0x672006c015000a 0x172c04d400f833e))) (q (q (w 0x32fc24081d301a2 0xa2c0668a6d0326 0xc7c004800f001a 0x9f416b82ad00ba) (w 0x16a40038001000a 0x162c2ed400d802a 0xe841318593010a 0x1c00282d704fa)) (q (w 0x12a403d8010801f 0x34430d859308fe 0x21c132858b0202 0xb5c156800700ba) (w 0x3e007800504fa 0x7b41578a6315ed 0x4006800f0336 0xb5c13e82ab0b52)))))) (q (q (q (q (w 0x600a8007000a 0x164c25184a707a5 0x1e8c120824b01a2 0x2bdc0a081470336) (w 0x9f416b82ab000e 0x342006c015000a 0x3345368cbf06d6 0x9f416b82ad001a)) (q (w 0xc7c0048001000a 0xd2004c015000e 0x2c002800903e2 0x11fc12585a28013) (w 0x541d0814f0b26 0x223c0e28bae801b 0xd2c02985650fe2 0x70c15680d90012))) (q (q (w 0x9f41558001001a 0x1c005800505ae 0xbec0204009802a 0x30c08583bf02f6) (w 0xeec3f387bd00ae 0x1e1c33487051592 0x114431187810f1a 0xd2c02986090aca)) (q (w 0x52c4438075070a 0x70c000800d0012 0xb5c15682ab01b2 0x1c002827d0016) (w 0x5043d44001802a 0x8bc201803d034e 0x26003800501a6 0x1e1457b876902e9)))) (q (q (q (w 0x5400380050006 0x54c35d84b68017 0x64c2a98463030e 0x318414589d5169e) (w 0xe6c00580b90192 0x14c228888f0636 0xc0c6803f008a 0x2400280070f0a)) (q (w 0x2e00a86030002 0xe1400586310695 0x1c00080090006 0x5aa005c015000a) (w 0x90427081930336 0x34401d82ab0ed2 0x634004800b05ae 0x43c2803f0006))) (w 0x54003800504fa 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h14 h22 h36 h44 h52 h58 h59 h60 h62 h92 h93 h94 h100 h122 h123 h126 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u30 := (R u94 Z1500 94)
  have u96 := (R (R u94 (R (R (R Z1550 u78 78) u86 86) u93 93) 94) u126 126)
  have u90 := (R (R u94 (R (R (R Z1551 u78 78) u86 86) u93 93) 94) u126 126)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u26 := (R u90 Z1288 90)
  have good : Claims4 f s2446302 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3990,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z999,Z2261,Z3105⟩,⟨⟨(R u71 Z321 71),Z4136,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u121 (R u90 Z1271 90) 121),Z2418,Z3408⟩,⟨Z541,(R u36 Z1726 36),Z2613,Z3707⟩,⟨Z776,Z2026,Z2810,Z3873⟩⟩,⟨⟨⟨Z61,Z4046,Z61,Z61⟩,(R (R (R Z1073 u69 69) u86 86) u93 93),Z2299,(R u62 (R Z3182 u30 30) 62)⟩,⟨⟨(R u71 Z369 71),(R Z4155 u60 60),(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1366 u59 59),Z2463,Z3467⟩,⟨Z587,(R u36 Z1819 36),Z2678,Z3753⟩,⟨Z859,(R u57 Z2076 57),Z2850,Z3895⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4086,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1161 71),(R u62 (R u14 Z2339 14) 62),(R (R Z3259 u123 123) u128 128)⟩,⟨(R u14 Z451 14),Z1553,(R u57 Z2493 57),Z3572⟩,⟨(R u14 Z661 14),(R u101 Z1898 101),Z2722,Z3784⟩,⟨(R Z913 u86 86),Z2144,Z2888,Z3925⟩⟩,⟨⟨⟨Z184,Z4117,Z184,Z184⟩,(R u96 Z1213 96),(R (R Z2381 u78 78) u126 126),Z3333⟩,⟨Z500,(R Z1605 u93 93),(R (R Z2565 u52 52) u58 58),Z3620⟩,⟨Z728,(R u101 Z1939 101),(R u22 Z2766 22),Z3827⟩,⟨Z952,(R (R Z2194 u44 44) u59 59),(R u57 Z2926 57),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3994,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1006,(R Z2270 u100 100),(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4141,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u94 (R u90 Z1320 90) 94),Z2430,Z3430⟩,⟨Z548,Z1731,(R (R Z2619 u52 52) u59 59),Z3713⟩,⟨(R u96 Z801 96),Z2031,Z2817,Z3877⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4052 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R u22 Z1098 22) u30 30),(R u101 Z2311 101),Z3219⟩,⟨⟨(R u1 Z389 1),(R Z4162 u60 60),(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1388 u92 92),Z2470,Z3505⟩,⟨(R Z596 u92 92),(R (R (R u36 Z1843 36) u44 44) u52 52),Z2686,Z3760⟩,⟨(R u22 Z871 22),(R u121 Z2093 121),Z2859,Z3906⟩⟩,⟨⟨⟨Z141,Z4090,Z141,Z141⟩,(R u71 Z1172 71),(R u14 Z2344 14),(R u62 Z3266 62)⟩,⟨(R u90 Z469 90),Z1568,Z2511,Z3578⟩,⟨(R (R u14 Z675 14) u30 30),Z1905,(R u101 Z2736 101),Z3791⟩,⟨Z922,Z2152,Z2897,Z3929⟩⟩,⟨⟨⟨Z247,Z4121,Z247,Z247⟩,(R u96 Z1226 96),Z2388,Z3339⟩,⟨Z515,(R u37 (R u1 Z1666 1) 37),Z2570,Z3654⟩,⟨(R u71 Z746 71),(R u37 (R u7 Z1962 7) 37),(R u62 (R u22 Z2771 22) 62),Z3831⟩,⟨Z961,Z2203,(R u121 Z2939 121),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4034 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1020 u92 92),(R Z2275 u100 100),(R u57 Z3123 57)⟩,⟨⟨(R u7 Z340 7),Z4146,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1346,Z2437,Z3436⟩,⟨(R Z571 u44 44),Z1757,(R Z2641 u123 123),Z3719⟩,⟨(R Z806 u78 78),Z2053,Z2832,Z3881⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4057 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u7 Z1139 7),(R u101 Z2320 101),(R Z3232 u59 59)⟩,⟨(R u65 Z415 65),(R (R Z1392 u92 92) u123 123),Z2479,Z3512⟩,⟨(R u14 Z602 14),(R u37 Z1880 37),(R Z2696 u100 100),Z3764⟩,⟨(R u22 Z883 22),(R u121 Z2106 121),Z2879,Z3914⟩⟩,⟨⟨⟨Z158,Z4095,Z158,Z158⟩,Z1182,(R u62 (R u14 Z2348 14) 62),(R (R Z3289 u32 32) u60 60)⟩,⟨Z481,(R Z1577 u32 32),(R u121 Z2525 121),Z3586⟩,⟨(R u7 Z710 7),(R u37 Z1912 37),(R u101 Z2746 101),Z3806⟩,⟨Z935,(R Z2164 u122 122),(R Z2906 u128 128),(R Z3933 u60 60)⟩⟩,⟨⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),Z4125,(R (R (R Z298 u69 69) u78 78) u86 86),(R (R (R Z298 u69 69) u78 78) u86 86)⟩,Z1235,Z2395,Z3382⟩,⟨Z523,(R u101 (R u65 Z1692 65) 101),Z2583,Z3663⟩,⟨Z754,(R u101 (R u71 Z1988 71) 101),Z2791,Z3837⟩,⟨Z970,(R Z2221 u123 123),(R u121 Z2943 121),(R Z3957 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4042,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u22 Z1025 22),(R u37 Z2285 37),(R (R Z3155 u93 93) u126 126)⟩,⟨⟨(R u71 Z365 71),(R Z4150 u60 60),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1358,(R Z2458 u44 44),Z3452⟩,⟨Z577,Z1765,(R Z2646 u123 123),Z3733⟩,⟨Z833,Z2064,Z2837,Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4061 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1148 7),(R u62 Z2332 62),Z3251⟩,⟨Z440,Z1461,(R Z2486 u128 128),Z3530⟩,⟨(R (R (R Z649 u69 69) u78 78) u93 93),(R u101 Z1891 101),(R u37 Z2712 37),Z3778⟩,⟨(R u90 Z904 90),(R (R Z2140 u44 44) u58 58),Z2883,Z3921⟩⟩,⟨⟨⟨Z162,Z4102,Z162,Z162⟩,(R u22 Z1194 22),(R Z2376 u126 126),Z3323⟩,⟨Z493,(R u96 Z1588 96),Z2548,Z3595⟩,⟨(R u7 Z720 7),(R u101 Z1934 101),(R u62 Z2758 62),Z3822⟩,⟨Z945,(R Z2169 u122 122),(R Z2911 u128 128),Z3943⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4132,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u57 Z1253 57),Z2411,Z3390⟩,⟨Z531,Z1712,(R Z2591 u122 122),Z3675⟩,⟨Z765,Z2011,(R (R Z2805 u86 86) u126 126),Z3854⟩,⟨(R Z994 u52 52),Z2253,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3991,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1000,Z2262,(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨(R u71 Z327 71),(R Z4137 u60 60),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u121 Z1276 121),Z2420,Z3410⟩,⟨Z544,(R u36 Z1727 36),(R (R Z2615 u52 52) u59 59),Z3708⟩,⟨(R u96 Z790 96),(R u36 Z2028 36),Z2811,Z3874⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4047 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R (R Z1074 u69 69) u86 86) u93 93),(R u101 Z2304 101),(R u62 (R (R Z3183 u30 30) u58 58) 62)⟩,⟨⟨(R u71 Z370 71),Z4157,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1367 u59 59),Z2465,Z3477⟩,⟨Z590,(R u36 Z1822 36),Z2680,Z3756⟩,⟨Z864,(R u57 Z2080 57),Z2855,Z3896⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4087,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1165 71),(R u62 Z2341 62),(R (R Z3260 u123 123) u128 128)⟩,⟨(R u14 Z453 14),Z1564,(R u57 Z2497 57),Z3574⟩,⟨(R u14 Z665 14),(R u101 Z1899 101),(R u101 Z2729 101),Z3786⟩,⟨Z917,Z2145,Z2889,Z3926⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4118,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1215,Z2382,Z3335⟩,⟨Z503,(R u96 (R u94 Z1634 94) 96),(R Z2566 u58 58),Z3635⟩,⟨(R u71 Z736 71),(R u101 Z1940 101),(R u62 Z2767 62),Z3828⟩,⟨Z954,(R (R Z2195 u44 44) u59 59),(R u57 Z2927 57),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3995,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1009,(R Z2271 u100 100),(R u57 Z3116 57)⟩,⟨⟨Z334,Z4142,Z334,Z334⟩,(R u94 (R u90 Z1331 90) 94),Z2432,Z3432⟩,⟨(R Z568 u44 44),Z1732,Z2626,Z3715⟩,⟨Z802,Z2035,Z2819,Z3878⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4054 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R u22 Z1101 22) u30 30),(R u101 Z2313 101),Z3220⟩,⟨⟨(R u1 Z396 1),Z4164,(R u1 Z396 1),(R u1 Z396 1)⟩,(R (R Z1389 u92 92) u123 123),Z2472,Z3508⟩,⟨(R Z597 u92 92),(R (R (R u36 Z1844 36) u44 44) u52 52),Z2688,Z3761⟩,⟨(R u22 Z876 22),(R u121 Z2096 121),Z2862,(R Z3907 u93 93)⟩⟩,⟨⟨⟨Z155,Z4091,Z155,Z155⟩,(R u71 Z1174 71),(R u62 (R u14 Z2345 14) 62),(R u62 Z3267 62)⟩,⟨Z470,Z1569,(R u121 Z2516 121),Z3579⟩,⟨(R (R u14 Z676 14) u30 30),(R u37 Z1906 37),(R u101 Z2738 101),Z3792⟩,⟨Z924,Z2156,Z2898,Z3930⟩⟩,⟨⟨⟨(R u22 (R u14 Z261 14) 22),Z4122,(R u22 (R u14 Z261 14) 22),(R u22 (R u14 Z261 14) 22)⟩,Z1227,Z2389,Z3351⟩,⟨Z519,(R u37 (R u1 Z1672 1) 37),Z2571,Z3656⟩,⟨(R u71 Z748 71),(R u37 (R u7 Z1971 7) 37),(R u22 Z2772 22),Z3832⟩,⟨Z964,(R Z2217 u123 123),(R u121 Z2940 121),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4037,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1021 u92 92),Z2276,(R u57 Z3124 57)⟩,⟨⟨(R u7 Z341 7),Z4147,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1347,Z2438,Z3437⟩,⟨(R Z572 u44 44),Z1758,(R Z2642 u123 123),Z3721⟩,⟨Z811,Z2057,Z2833,Z3882⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4058 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u7 Z1141 7),(R u101 Z2322 101),(R Z3233 u59 59)⟩,⟨(R u65 Z427 65),Z1402,(R Z2482 u128 128),Z3514⟩,⟨(R u14 Z605 14),(R u37 (R Z1888 u5 5) 37),(R Z2697 u100 100),Z3774⟩,⟨(R u90 Z892 90),(R u121 Z2109 121),(R Z2880 u52 52),Z3918⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4096,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u22 Z1183 22),(R u62 (R u14 Z2349 14) 62),Z3319⟩,⟨(R u90 Z482 90),(R u96 Z1584 96),(R u121 Z2529 121),Z3589⟩,⟨(R u7 Z713 7),Z1931,Z2753,Z3809⟩,⟨Z938,(R Z2166 u122 122),(R Z2907 u128 128),(R Z3934 u60 60)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4126 u60 60),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u57 Z1248 57),Z2401,Z3384⟩,⟨Z525,(R u101 (R u65 Z1698 65) 101),Z2586,Z3665⟩,⟨Z758,(R u101 (R u71 Z1997 71) 101),(R (R Z2801 u86 86) u126 126),Z3839⟩,⟨Z973,(R Z2222 u123 123),(R u121 Z2944 121),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4043,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u22 Z1028 22),(R u37 Z2290 37),(R u62 (R Z3179 u58 58) 62)⟩,⟨⟨(R u71 Z366 71),Z4152,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1363 u59 59),(R Z2460 u44 44),Z3458⟩,⟨Z579,(R u36 Z1773 36),Z2674,Z3735⟩,⟨(R u65 Z840 65),(R u57 Z2067 57),Z2839,Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4062 u60 60) u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1149 7),(R u14 Z2333 14),Z3253⟩,⟨(R u14 Z441 14),(R Z1469 u30 30),(R Z2487 u128 128),Z3531⟩,⟨(R u14 Z653 14),(R u101 Z1892 101),(R u37 Z2714 37),Z3780⟩,⟨(R u90 Z905 90),(R (R Z2141 u44 44) u58 58),(R Z2884 u52 52),Z3922⟩⟩,⟨⟨⟨Z178,Z4114,Z178,Z178⟩,(R u22 Z1195 22),(R (R Z2378 u78 78) u126 126),Z3325⟩,⟨Z496,(R u96 Z1589 96),Z2560,Z3596⟩,⟨(R u7 Z722 7),(R u101 Z1936 101),(R u22 Z2760 22),Z3823⟩,⟨Z947,Z2170,(R u57 Z2923 57),(R Z3944 u93 93)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4133,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u57 Z1254 57),Z2412,Z3397⟩,⟨Z535,(R u36 Z1723 36),(R Z2592 u122 122),Z3677⟩,⟨(R u14 Z769 14),(R u36 Z2022 36),Z2806,Z3861⟩,⟨(R Z995 u52 52),Z2255,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3992,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1002,Z2265,(R u62 (R u57 Z3110 57) 62)⟩,⟨⟨(R u71 Z328 71),Z4139,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u121 Z1277 121),Z2424,Z3424⟩,⟨Z545,(R u36 Z1728 36),(R (R Z2616 u52 52) u59 59),Z3710⟩,⟨Z791,(R u36 Z2029 36),Z2813,Z3875⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4049,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u22 Z1077 22),(R u101 Z2307 101),(R u62 (R (R Z3184 u30 30) u58 58) 62)⟩,⟨⟨Z386,Z4158,Z386,Z386⟩,Z1379,Z2466,Z3479⟩,⟨(R Z593 u92 92),(R (R (R u36 Z1839 36) u44 44) u52 52),Z2682,Z3758⟩,⟨(R u22 Z865 22),(R u57 Z2083 57),Z2856,Z3899⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4088,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1169 71),(R u14 Z2342 14),(R (R Z3262 u123 123) u128 128)⟩,⟨Z455,Z1565,(R u57 Z2499 57),Z3575⟩,⟨(R u14 Z667 14),(R u101 Z1901 101),(R u101 Z2732 101),Z3787⟩,⟨Z919,Z2147,Z2891,Z3927⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4119,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u96 Z1217 96),Z2383,Z3337⟩,⟨Z509,(R u96 (R u94 Z1635 94) 96),(R (R Z2567 u52 52) u58 58),Z3652⟩,⟨(R u71 Z739 71),(R u101 Z1941 101),(R u62 (R u22 Z2768 22) 62),Z3829⟩,⟨Z956,Z2200,(R u57 Z2928 57),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3996 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1017 u92 92),(R Z2273 u100 100),(R u57 Z3117 57)⟩,⟨⟨(R u7 Z338 7),Z4143,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R (R u90 Z1338 90) u92 92) u122 122),Z2434,Z3433⟩,⟨(R Z569 u44 44),Z1737,Z2627,Z3716⟩,⟨(R u96 Z803 96),Z2051,Z2824,Z3879⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4055 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R u22 Z1102 22) u30 30),(R u101 Z2316 101),Z3221⟩,⟨⟨(R u1 Z405 1),(R Z4166 u60 60),(R u1 Z405 1),(R u1 Z405 1)⟩,(R (R Z1390 u92 92) u123 123),Z2474,Z3509⟩,⟨(R Z598 u92 92),(R u37 Z1873 37),Z2691,Z3762⟩,⟨(R u22 Z877 22),(R u121 Z2100 121),Z2867,(R Z3908 u93 93)⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4092,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u71 Z1175 71),(R u62 Z2346 62),Z3272⟩,⟨(R u90 Z476 90),Z1571,(R u121 Z2519 121),Z3583⟩,⟨(R (R u14 Z678 14) u30 30),(R u37 Z1907 37),(R u101 Z2740 101),Z3801⟩,⟨Z926,Z2158,Z2901,Z3931⟩⟩,⟨⟨⟨(R u22 (R u14 Z264 14) 22),Z4123,(R u22 (R u14 Z264 14) 22),(R u22 (R u14 Z264 14) 22)⟩,(R u96 Z1228 96),Z2392,Z3353⟩,⟨Z520,(R u37 (R u1 Z1677 1) 37),Z2577,Z3658⟩,⟨(R u71 Z749 71),(R u37 (R u7 Z1973 7) 37),(R u62 (R u22 Z2773 22) 62),Z3833⟩,⟨Z966,(R Z2219 u123 123),(R u121 Z2941 121),Z3955⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4040,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1022 u92 92),(R u37 Z2278 37),(R u121 Z3142 121)⟩,⟨⟨(R u7 Z343 7),Z4148,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1349,Z2443,Z3439⟩,⟨Z573,(R Z1760 u100 100),(R Z2644 u123 123),Z3722⟩,⟨(R u1 Z823 1),(R Z2059 u100 100),Z2834,Z3883⟩⟩,⟨⟨⟨Z87,(R Z4059 u93 93),Z87,Z87⟩,(R u7 Z1145 7),Z2329,(R Z3234 u59 59)⟩,⟨(R u65 Z428 65),(R (R (R Z1417 u26 26) u32 32) u60 60),(R Z2484 u128 128),Z3515⟩,⟨(R u14 Z609 14),(R u101 Z1889 101),(R Z2698 u100 100),Z3775⟩,⟨Z894,Z2117,(R Z2881 u52 52),Z3919⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4097 u60 60),(R u36 Z160 36),(R u36 Z160 36)⟩,(R u22 Z1186 22),Z2356,Z3321⟩,⟨(R u90 Z486 90),(R u96 Z1585 96),(R u121 Z2532 121),Z3591⟩,⟨(R u7 Z714 7),(R u101 Z1932 101),(R u62 Z2755 62),Z3820⟩,⟨Z940,(R Z2167 u122 122),(R Z2909 u128 128),Z3938⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4127 u60 60),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u57 Z1250 57),Z2406,Z3385⟩,⟨Z526,(R u101 (R u65 Z1703 65) 101),(R Z2588 u122 122),Z3670⟩,⟨(R u14 Z759 14),(R u101 (R u71 Z1999 71) 101),(R (R Z2803 u86 86) u126 126),Z3840⟩,⟨(R Z992 u52 52),Z2250,(R (R (R u121 Z2945 121) u122 122) u123 123),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4044,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u22 Z1032 22),(R u37 Z2291 37),(R u62 (R (R Z3180 u30 30) u58 58) 62)⟩,⟨⟨(R u71 Z367 71),Z4153,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1364 u59 59),(R Z2461 u44 44),Z3463⟩,⟨Z581,(R Z1813 u100 100),Z2675,Z3739⟩,⟨(R u65 Z851 65),(R u57 Z2070 57),Z2841,Z3888⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4064 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1151,(R u62 Z2335 62),Z3257⟩,⟨Z444,(R Z1470 u30 30),Z2488,Z3534⟩,⟨(R u14 Z654 14),(R u101 Z1895 101),(R u37 Z2716 37),Z3782⟩,⟨Z906,(R Z2142 u58 58),(R Z2885 u52 52),Z3923⟩⟩,⟨⟨⟨Z179,Z4115,Z179,Z179⟩,(R u22 Z1198 22),(R (R Z2379 u78 78) u126 126),Z3327⟩,⟨Z497,Z1597,(R (R Z2562 u52 52) u58 58),Z3610⟩,⟨(R u7 Z723 7),(R u101 Z1937 101),(R u62 (R u22 Z2762 22) 62),Z3825⟩,⟨Z948,(R (R Z2191 u44 44) u59 59),(R u57 Z2924 57),Z3946⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4134,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u121 (R u90 Z1265 90) 121),Z2414,Z3401⟩,⟨Z538,(R u36 Z1724 36),(R Z2593 u122 122),Z3689⟩,⟨(R u14 Z771 14),(R u36 Z2023 36),Z2807,Z3866⟩,⟨(R Z996 u52 52),Z2256,(R (R (R Z3102 u92 92) u122 122) u123 123),Z3988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3993,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1003,Z2268,(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨(R u71 Z330 71),Z4140,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u94 (R u90 Z1319 90) 94),Z2427,Z3427⟩,⟨Z546,Z1729,(R (R Z2618 u52 52) u59 59),Z3712⟩,⟨(R u96 Z794 96),(R u36 Z2030 36),Z2815,Z3876⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4051 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u22 Z1089 22),(R u101 Z2310 101),Z3211⟩,⟨⟨Z387,(R Z4159 u60 60),Z387,Z387⟩,Z1384,Z2468,Z3501⟩,⟨(R Z595 u92 92),(R (R (R u36 Z1842 36) u44 44) u52 52),Z2684,Z3759⟩,⟨Z868,Z2086,Z2858,Z3900⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4089,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1171 71),(R u62 Z2343 62),(R Z3263 u123 123)⟩,⟨(R u14 Z458 14),Z1566,(R u57 Z2503 57),Z3577⟩,⟨(R u14 Z670 14),(R u101 (R Z1904 u69 69) 101),(R u101 Z2734 101),Z3789⟩,⟨Z921,Z2150,Z2892,Z3928⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4120,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u96 Z1225 96),Z2385,Z3338⟩,⟨Z512,(R (R u96 (R Z1657 u92 92) 96) u128 128),Z2568,Z3653⟩,⟨(R u71 Z740 71),Z1958,(R u62 Z2770 62),Z3830⟩,⟨Z958,Z2201,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3998,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1018 u92 92),(R Z2274 u100 100),(R u57 Z3118 57)⟩,⟨⟨(R u7 Z339 7),(R Z4144 u60 60),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1341,Z2435,Z3434⟩,⟨(R Z570 u44 44),Z1755,Z2630,Z3718⟩,⟨(R u96 Z804 96),Z2052,Z2829,Z3880⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4056 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u7 Z1135 7),(R u101 Z2317 101),Z3231⟩,⟨Z410,(R (R Z1391 u92 92) u123 123),Z2476,Z3510⟩,⟨Z599,(R u37 Z1879 37),(R Z2694 u100 100),Z3763⟩,⟨Z880,(R u121 Z2102 121),Z2868,Z3913⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4093,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1177,(R u14 Z2347 14),(R u62 Z3278 62)⟩,⟨(R u90 Z480 90),Z1572,(R u121 Z2523 121),Z3585⟩,⟨Z705,(R u37 Z1910 37),(R u101 Z2742 101),Z3805⟩,⟨Z932,Z2161,Z2904,Z3932⟩⟩,⟨⟨⟨(R u22 (R u14 Z267 14) 22),Z4124,(R u22 (R u14 Z267 14) 22),(R u22 (R u14 Z267 14) 22)⟩,(R Z1231 u86 86),Z2394,Z3357⟩,⟨Z522,(R u37 (R u1 Z1678 1) 37),Z2580,Z3660⟩,⟨(R u71 Z751 71),(R u37 (R u7 Z1974 7) 37),Z2780,Z3835⟩,⟨Z969,(R Z2220 u123 123),(R u121 Z2942 121),Z3956⟩⟩⟩,⟨⟨⟨⟨Z35,Z4041,Z35,Z35⟩,Z1023,(R u37 Z2281 37),(R u121 Z3143 121)⟩,⟨⟨Z360,Z4149,Z360,Z360⟩,Z1355,(R Z2456 u44 44),Z3451⟩,⟨Z576,(R Z1761 u100 100),(R Z2645 u123 123),Z3724⟩,⟨(R u1 Z830 1),(R Z2060 u100 100),Z2836,Z3884⟩⟩,⟨⟨⟨Z88,(R Z4060 u93 93),Z88,Z88⟩,(R u7 Z1146 7),Z2330,(R Z3236 u59 59)⟩,⟨Z436,(R (R (R Z1420 u26 26) u32 32) u60 60),(R Z2485 u128 128),Z3528⟩,⟨Z638,(R u101 Z1890 101),Z2700,Z3776⟩,⟨(R u90 Z899 90),(R (R Z2138 u44 44) u58 58),(R Z2882 u52 52),Z3920⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4098 u60 60),(R u36 Z161 36),(R u36 Z161 36)⟩,Z1189,Z2366,Z3322⟩,⟨(R Z488 u78 78),(R u96 Z1586 96),Z2541,Z3593⟩,⟨(R u7 Z716 7),(R u101 Z1933 101),(R u22 Z2757 22),Z3821⟩,⟨Z944,(R Z2168 u122 122),(R Z2910 u128 128),Z3940⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4131,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u57 Z1251 57),Z2409,Z3386⟩,⟨Z529,(R u101 (R u65 Z1704 65) 101),(R Z2589 u122 122),Z3674⟩,⟨(R u14 Z762 14),(R u101 (R u71 Z2000 71) 101),(R (R Z2804 u86 86) u126 126),Z3841⟩,⟨(R Z993 u52 52),Z2252,(R (R (R Z3099 u122 122) u123 123) u128 128),(R Z3983 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4045,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1062,(R u37 Z2294 37),(R u62 (R (R Z3181 u30 30) u58 58) 62)⟩,⟨⟨(R u71 Z368 71),Z4154,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1365 u59 59),Z2462,Z3464⟩,⟨Z583,(R Z1814 u100 100),Z2677,Z3752⟩,⟨(R u65 Z853 65),(R u57 Z2074 57),Z2843,Z3889⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4085,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1158 71),(R u14 Z2336 14),(R (R Z3258 u123 123) u128 128)⟩,⟨(R u14 Z447 14),(R Z1472 u30 30),(R u57 Z2490 57),Z3543⟩,⟨(R u14 Z657 14),(R u101 Z1896 101),(R u37 Z2719 37),Z3783⟩,⟨(R u90 Z910 90),(R (R Z2143 u44 44) u58 58),Z2886,Z3924⟩⟩,⟨⟨⟨Z181,Z4116,Z181,Z181⟩,Z1201,(R (R Z2380 u78 78) u126 126),Z3328⟩,⟨Z499,Z1598,(R (R Z2563 u52 52) u58 58),Z3613⟩,⟨(R u7 Z725 7),(R u101 Z1938 101),(R u62 Z2764 62),Z3826⟩,⟨Z950,(R (R Z2193 u44 44) u59 59),(R u57 Z2925 57),Z3947⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4135,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u121 (R u90 Z1270 90) 121),Z2415,Z3403⟩,⟨Z540,(R u36 Z1725 36),Z2594,Z3703⟩,⟨(R u14 Z773 14),Z2025,Z2808,Z3868⟩,⟨Z997,Z2259,(R (R (R Z3104 u92 92) u122 122) u128 128),Z3989⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
