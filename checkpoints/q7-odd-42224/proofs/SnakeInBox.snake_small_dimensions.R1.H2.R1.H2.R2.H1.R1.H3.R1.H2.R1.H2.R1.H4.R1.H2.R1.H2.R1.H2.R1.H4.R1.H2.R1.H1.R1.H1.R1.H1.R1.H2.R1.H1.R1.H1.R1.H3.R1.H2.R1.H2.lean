import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2215107 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 10773132750418740527108) (lf 14027440332) (lf 3195179)) (node (lf 1695919) (lf 1450033) (lf 761933) (lf 3424613)) (node (lf 47832447000599) (lf 35737953542169) (lf 7449927727) (lf 1106022)) (node (lf 1302559) (lf 1441187618644951072) (lf 25502367836) (lf 12482797626))) (node (node (lf 4630683653) (lf 819750800901554310) (lf 1531274456545771540) (lf 3227961)) (node (lf 5570207763) (lf 3691421747) (lf 6376054815) (lf 3506545)) (node (lf 7896026205551489900678) (lf 1564735) (lf 1007699) (lf 139648178307096)) (node (lf 14966579355) (lf 1613893) (lf 9445881518900173848766) (lf 1597519))) (node (node (lf 1122439) (lf 1053937981860438178) (lf 12618104419007622332438) (lf 3408201)) (node (lf 29138736029701) (lf 1482805) (lf 876643) (lf 3359103)) (node (lf 88520954929289) (lf 96114251527134608856825886) (lf 1126035161941164210) (lf 102266124582956)) (node (lf 4362346521) (lf 22012264456) (lf 3547567) (lf 17046683727))) (node (node (lf 95118293082253) (lf 4228259887) (lf 6241869851) (lf 3424599)) (node (lf 99516339658901) (lf 93696104730989123407855638) (lf 13208400238163494748198) (lf 12214919222)) (node (lf 981886983952629915) (lf 140200551866527) (lf 2105561) (lf 13893009460)) (node (lf 6644097059) (lf 15906513101) (lf 3375385) (lf 6644097059)))) (node (node (node (lf 1597573) (lf 12148121765) (lf 5704933395) (lf 3375413)) (node (lf 2214731785) (lf 4362477613) (lf 6241820701) (lf 3359079)) (node (lf 84023517438318590189256710) (lf 11585104751532957909018) (lf 140203773485231) (lf 94568200896536)) (node (lf 6375612447) (lf 140750441922720) (lf 14093884496544902529118) (lf 116560715481146))) (node (node (lf 11074084997) (lf 1368201) (lf 121510330785989) (lf 3522875)) (node (lf 10134659219) (lf 3959873587) (lf 140202699612375) (lf 3424627)) (node (lf 13745439023113) (lf 69823350956091) (lf 679987) (lf 102265050841116)) (node (lf 1318945) (lf 565253) (lf 3162371) (lf 14362001475))) (node (node (lf 1122313) (lf 97318390292645) (lf 9076798002144061571270) (lf 3539273)) (node (lf 46732801187861) (lf 11363446580124630417428) (lf 15772442787) (lf 3473791)) (node (lf 972861642219094152) (lf 106115691405487) (lf 8523800631) (lf 11543371820)) (node (lf 106113677910169) (lf 1794253) (lf 3195149) (lf 139652204838996))) (node (node (lf 918820095555379332) (lf 4228243495) (lf 14832853203) (lf 3211615)) (node (lf 117110136316053) (lf 105015642841255) (lf 15906726059) (lf 12886007872)) (node (lf 51129505521685) (lf 9371810785588751483038) (lf 1007723) (lf 139650057355316)) (node (lf 11476983971) (lf 15906611405) (lf 3490073) (lf 11476983971)))) (node (node (node (lf 1597587) (lf 1368103) (lf 14698586323) (lf 3506485)) (node (lf 10805715085) (lf 11879702701) (lf 121510666338508) (lf 3506535)) (node (lf 100615985504407) (lf 102816351084699) (lf 24696963120) (lf 105563317338136)) (node (lf 6375596055) (lf 565315) (lf 14093884494345342271550) (lf 12885450816))) (node (node (lf 13221666949) (lf 96768164659336) (lf 972894631594852500) (lf 3408193)) (node (lf 7748434236364146507923) (lf 12550840499) (lf 6376103969) (lf 3219847)) (node (lf 31337759301641) (lf 69823350956079) (lf 2023635) (lf 10469629980)) (node (lf 4362346527) (lf 116561454579844) (lf 3260675) (lf 17046683715))) (node (node (lf 9731907717) (lf 792728653582860428) (lf 9076798002144061472918) (lf 3342667)) (node (lf 83418980840616371454885892) (lf 12148162708) (lf 23891558436) (lf 10201653272)) (node (lf 32437673631771) (lf 106115691372703) (lf 2089207) (lf 11543560236)) (node (lf 106113677861009) (lf 1794243) (lf 3260687) (lf 106113677861009))) (node (node (lf 1187975) (lf 12819243183) (lf 1810525) (lf 3408225)) (node (lf 117110136283269) (lf 1107989974220161190) (lf 9224444023324234498218) (lf 1695751)) (node (lf 88521223397517) (lf 35738356228145) (lf 8523833403) (lf 13087719478)) (node (lf 1351717) (lf 1695823) (lf 3277083) (lf 1351717)))) (node (node (node (lf 872488965) (lf 10846928735012479320070) (lf 14698569875) (lf 3424567)) (node (lf 7674638256168252833928) (lf 11879686289) (lf 1826911) (lf 3408241)) (node (lf 118209782145171) (lf 1126004372998078618) (lf 974947) (lf 13892780056)) (node (lf 12819112095) (lf 1614019) (lf 9445881521099734106334) (lf 117660629778496))) (node (node (lf 73735) (lf 102816082665643) (lf 52232641470535) (lf 3522881)) (node (lf 29139004465171) (lf 12282388643) (lf 193520355475488) (lf 3441021)) (node (lf 10330428900450345598996) (lf 69823216705583) (lf 2056371) (lf 10469818396)) (node (lf 2214830097) (lf 113263053914246) (lf 3350935) (lf 14362001487))) (node (node (lf 42334217805837) (lf 1062944631225090188) (lf 14564384921) (lf 3473749)) (node (lf 99516339626131) (lf 1499191) (lf 56631493189671) (lf 11543830572)) (node (lf 102814874558611) (lf 105015911309487) (lf 17114783927) (lf 105565196386356)) (node (lf 1335331) (lf 5167947789) (lf 3195157) (lf 1335331))) (node (node (lf 1302663) (lf 16040452267) (lf 6241869853) (lf 3514795)) (node (lf 30238247673875) (lf 9076653868811560468630) (lf 1957999) (lf 14228185172)) (node (lf 990879889489084564) (lf 11806208975238511067168) (lf 16846250171) (lf 117659958689846)) (node (lf 29140078338053) (lf 1712335) (lf 3309861) (lf 29140078338053))))) (node (node (node (node (lf 1106053) (lf 11611185315) (lf 1728595) (lf 3309867)) (node (lf 927837191354318982) (lf 35737416622125) (lf 6241755165) (lf 3457381)) (node (lf 30238650327059) (lf 1405158271937331224) (lf 8523735087) (lf 17046683655)) (node (lf 2214846491) (lf 141300197744817) (lf 25502367836) (lf 13087752250))) (node (node (lf 4630814725) (lf 1368229) (lf 1531270608053633044) (lf 3359035)) (node (lf 1812127763) (lf 3959857203) (lf 8523603999) (lf 3539313)) (node (lf 7896026205551422750854) (lf 35738356244535) (lf 1007667) (lf 94568469331996)) (node (lf 12819095703) (lf 5704884293) (lf 9408965512754617893054) (lf 1695939))) (node (node (lf 1237127) (lf 1053944578930204834) (lf 12618104422856248573974) (lf 3424585)) (node (lf 46730922074117) (lf 31339638464533) (lf 7181492323) (lf 3383707)) (node (lf 88520954912905) (lf 96114251527134608588390430) (lf 2023543) (lf 105564659515436)) (node (lf 4362346513) (lf 12175328519692063703106) (lf 3383707) (lf 17047347326))) (node (node (lf 112711552868493) (lf 7449485359) (lf 6376087579) (lf 3473751)) (node (lf 117108525703317) (lf 93696104703966975552176150) (lf 7449960547) (lf 12482723847)) (node (lf 981886983952621714) (lf 140200551833775) (lf 17181884632) (lf 116560312827956)) (node (lf 6644129827) (lf 14832738501) (lf 3408153) (lf 6644129827)))) (node (node (node (lf 1204359) (lf 11611185285) (lf 6107619411) (lf 3391797)) (node (lf 3288473609) (lf 3288702993) (lf 6241755165) (lf 3408231)) (node (lf 84023517546408279781031942) (lf 11585104749883086422042) (lf 139654017663182) (lf 98966247473176)) (node (lf 2080595991) (lf 1153027620231053472) (lf 14093884496544902529086) (lf 117660227125306))) (node (node (lf 13221568645) (lf 1450149) (lf 121510599237781) (lf 3277119)) (node (lf 10403094675) (lf 3691405347) (lf 140202699579551) (lf 3252619)) (node (lf 31337759301653) (lf 35738356211759) (lf 13651140118577370775602) (lf 105563585773596)) (node (lf 35736342749213) (lf 117111747289221) (lf 3195139) (lf 14362894422))) (node (node (lf 1677795333) (lf 97318390292621) (lf 8191327264458147414166) (lf 3195211)) (node (lf 46732801122309) (lf 1387137825643986964) (lf 128658095751330) (lf 3506559)) (node (lf 972865490711134344) (lf 106115691405471) (lf 7986798679) (lf 13892943916)) (node (lf 88521223381137) (lf 1925325) (lf 3162383) (lf 14362132566))) (node (node (lf 253969) (lf 7449468967) (lf 14832853147) (lf 3318163)) (node (lf 99516339626117) (lf 100617327796375) (lf 16040943843) (lf 1597447)) (node (lf 10478164982626875818004) (lf 9371810785588483047582) (lf 1007707) (lf 102266795671606)) (node (lf 12013854883) (lf 14832738445) (lf 3522841) (lf 12013854883)))) (node (node (node (lf 1597603) (lf 30239724199971) (lf 14295916691) (lf 3522869)) (node (lf 10805715081) (lf 106114751783085) (lf 121510666338460) (lf 3285391)) (node (lf 118208171548823) (lf 138001260044443) (lf 24696963120) (lf 10201096216)) (node (lf 6375858207) (lf 581699) (lf 141304358985951) (lf 13087801408))) (node (node (lf 13221798021) (lf 1400875) (lf 990909030104334484) (lf 3440961)) (node (lf 1220629) (lf 12148170915) (lf 23623090268) (lf 3375485)) (node (lf 31338296188949) (lf 69823350956063) (lf 2023603) (lf 13892812828)) (node (lf 35736342732825) (lf 1630279) (lf 3285391) (lf 17047249022))) (node (node (lf 10268778629) (lf 1062946280693907620) (lf 9076798001593970114710) (lf 3457357)) (node (lf 86321931657363) (lf 99517749035156) (lf 195719646969892) (lf 10469212167)) (node (lf 50031738724379) (lf 140200686117047) (lf 2023639) (lf 139649520484396)) (node (lf 725166411895472272) (lf 1925315) (lf 3293455) (lf 725166411895472272))) (node (node (lf 1302673) (lf 16040468655) (lf 6241869909) (lf 3440993)) (node (lf 6641530511650192507012) (lf 1107989974220161174) (lf 15906717900) (lf 1105999)) (node (lf 121506840682651) (lf 35738356228129) (lf 17114816747) (lf 12214460470)) (node (lf 29140078338083) (lf 647239) (lf 3490077) (lf 29140078338083)))) (node (node (node (lf 1409359877) (lf 10847144907794593103878) (lf 1744981) (lf 3473719)) (node (lf 1204243) (lf 106114751766673) (lf 6376087639) (lf 3441009)) (node (lf 118209782210711) (lf 1126004372998013082) (lf 974931) (lf 116558433779736)) (node (lf 14966595743) (lf 1630403) (lf 9445881521099734106302) (lf 12885737536))) (node (node (lf 188423) (lf 102815948431523) (lf 65427317907479) (lf 3547567)) (node (lf 46732801122323) (lf 12282388627) (lf 23623090208) (lf 3473789)) (node (lf 10330428900450345598984) (lf 69823216705567) (lf 1859795) (lf 139648446742556)) (node (lf 4362346525) (lf 22012280900) (lf 3416479) (lf 14362992726))) (node (node (lf 9887797121270329483268) (lf 1062946280693858444) (lf 14564368537) (lf 3490133)) (node (lf 117108525670547) (lf 34638441930791) (lf 61029808136231) (lf 12080021511)) (node (lf 120409073885339) (lf 105015911309471) (lf 16577650871) (lf 12080144436)) (node (lf 2617548835) (lf 1495245658989821964) (lf 3277077) (lf 2617548835))) (node (node (lf 1433735) (lf 12819226791) (lf 6241820749) (lf 3539297)) (node (lf 47830433718291) (lf 35737953558581) (lf 7449960551) (lf 14362001415)) (node (lf 990879889489084556) (lf 1441187619047669808) (lf 16846119099) (lf 12214648886)) (node (lf 3557138469) (lf 1695943) (lf 3326245) (lf 3557138469))))) (node (node (node (node (lf 1204357) (lf 12148056227) (lf 5839167571) (lf 3178801)) (node (lf 1187857) (lf 4362477615) (lf 761885) (lf 3506533)) (node (lf 47832446984211) (lf 1531963) (lf 69826438324327) (lf 17046757502)) (node (lf 2214846487) (lf 106115624206496) (lf 3113052) (lf 12482895930))) (node (node (lf 9463472261) (lf 11879637129) (lf 12544200348022960848916) (lf 3391803)) (node (lf 5570224147) (lf 3557187619) (lf 69825364418591) (lf 3359091)) (node (lf 1253401) (lf 35738356244527) (lf 811091) (lf 98966515908636)) (node (lf 14966579351) (lf 630853) (lf 17249067201) (lf 14227767363))) (node (node (lf 1368199) (lf 1053944579064422562) (lf 119311441748119) (lf 3457353)) (node (lf 46732801155093) (lf 1387139475112869924) (lf 6913024035) (lf 3408255)) (node (lf 720660063086346376) (lf 96114251522628260181950494) (lf 8523800679) (lf 11543273516)) (node (lf 88521357631641) (lf 1695949) (lf 3178761) (lf 117661971955796))) (node (node (lf 95118293049477) (lf 3154468903) (lf 6107586587) (lf 3490135)) (node (lf 99516071190661) (lf 93696104730989123407757334) (lf 8255299691) (lf 12483354682)) (node (lf 1286173) (lf 140200551833759) (lf 2056315) (lf 117659824472116)) (node (lf 11208532131) (lf 15906480325) (lf 3424537) (lf 11208532131)))) (node (node (node (lf 1335431) (lf 12148056197) (lf 5839151123) (lf 3424565)) (node (lf 3288604689) (lf 4362477585) (lf 121510733455517) (lf 3424615)) (node (lf 100615582834835) (lf 105015911276699) (lf 131407344681134) (lf 100065759117336)) (node (lf 4228112411) (lf 140750441808032) (lf 14093884496544902398014) (lf 12483084346))) (node (node (lf 13221601413) (lf 1351817) (lf 990910679573217476) (lf 3350935)) (node (lf 12013707411) (lf 3691405331) (lf 1004422578034032798) (lf 3449251)) (node (lf 18143619768329) (lf 35738356211743) (lf 2056439) (lf 10469531676)) (node (lf 35736342749209) (lf 116561924366530) (lf 3227907) (lf 835651))) (node (node (lf 1677860873) (lf 130303739125925) (lf 9076798002144061571222) (lf 3244363)) (node (lf 83417800140907063963435012) (lf 1387139475112755220) (lf 6644342821) (lf 3539327)) (node (lf 972865490711117960) (lf 140200686117051) (lf 7986798647) (lf 116559775957036)) (node (lf 106113677893785) (lf 1794255) (lf 3211535) (lf 139652339056726))) (node (node (lf 385055) (lf 7449600047) (lf 14967070931) (lf 3342687)) (node (lf 117108525670533) (lf 105015642742935) (lf 16846282987) (lf 1105987)) (node (lf 10478164982626875768844) (lf 9371806279240076607646) (lf 1007675) (lf 105565330604086)) (node (lf 15235080355) (lf 15906480269) (lf 3195163) (lf 15235080355)))) (node (node (node (lf 873787397950718084) (lf 56628540137507) (lf 14698602707) (lf 3359031)) (node (lf 11879587985) (lf 12953460911) (lf 121510666272924) (lf 3309935)) (node (lf 118209782161559) (lf 855786745484361882) (lf 3014704) (lf 13087473688)) (node (lf 10805829787) (lf 680003) (lf 141304358985919) (lf 13893107776))) (node (node (lf 7231862348606289805445) (lf 58827831877675) (lf 990910679573102740) (lf 3473729)) (node (lf 29138736029715) (lf 12148170899) (lf 193520355475488) (lf 3391869)) (node (lf 31337759285257) (lf 34638576148511) (lf 2056419) (lf 116558702215196)) (node (lf 2214830105) (lf 6912925767) (lf 3293443) (lf 14227767375))) (node (node (lf 10268844169) (lf 8707655931444491223180) (lf 14564384981) (lf 3391829)) (node (lf 99516071190675) (lf 99517749035156) (lf 195719646969892) (lf 10470088732)) (node (lf 10404368998033204142098) (lf 140200686117039) (lf 2023607) (lf 100067638165556)) (node (lf 864779649745649808) (lf 1925339) (lf 3326223) (lf 864779649745649808))) (node (node (lf 1433745) (lf 11745452199) (lf 761947) (lf 3473761)) (node (lf 7822122132367603810436) (lf 1107986125593821334) (lf 15906717868) (lf 1695879)) (node (lf 720662262378037388) (lf 35738356162593) (lf 17114816731) (lf 13893025846)) (node (lf 3020202019) (lf 778319) (lf 3522845) (lf 3020202019)))) (node (node (node (lf 2483101701) (lf 12282290339) (lf 46734814781461) (lf 3506487)) (node (lf 1543675923) (lf 12953460881) (lf 8523604059) (lf 3457393)) (node (lf 6715326495144419672198) (lf 1126002723126591642) (lf 974899) (lf 117657945423896)) (node (lf 10671579287) (lf 1728707) (lf 9445881521099733975230) (lf 139650862661696))) (node (node (lf 319495) (lf 129205167038635) (lf 12618104422856248672326) (lf 3342663)) (node (lf 29139004497941) (lf 12550824099) (lf 23623073824) (lf 3506557)) (node (lf 10330428900450345582600) (lf 69823216672815) (lf 1859763) (lf 98967589650476)) (node (lf 35736342700049) (lf 180324605132808) (lf 3449251) (lf 835663))) (node (node (lf 86321394720901) (lf 3288719403) (lf 119311374647448) (lf 3359063)) (node (lf 117110136283283) (lf 93694038668630720082395158) (lf 13208400242012121219142) (lf 12080701492)) (node (lf 120409073868947) (lf 140200551866551) (lf 2105591) (lf 13087703092)) (node (lf 2885984291) (lf 14027432133) (lf 3211543) (lf 2885984291))) (node (node (lf 1433759) (lf 16040583343) (lf 761941) (lf 3375461)) (node (lf 30238650343447) (lf 31339772813337) (lf 8523735147) (lf 14362402902)) (node (lf 990878240020267148) (lf 1441187619047669792) (lf 25502367836) (lf 139650191573046)) (node (lf 3020201989) (lf 1827023) (lf 3227943) (lf 3020201989))))) (node (node (node (node (lf 1335429) (lf 99517413499043) (lf 6107603027) (lf 3211569)) (node (lf 1140957193) (lf 35737416605713) (lf 6241820749) (lf 3539301)) (node (lf 47832447049751) (lf 11585104751532957909034) (lf 110621361574202983892762670) (lf 85772107743256)) (node (lf 4228128799) (lf 140750441922736) (lf 2089087) (lf 13893058618))) (node (node (lf 10000343173) (lf 1450151) (lf 1531274456545656852) (lf 3440955)) (node (lf 5570256915) (lf 3557187603) (lf 105785658223678075989245982) (lf 3391859)) (node (lf 18143619768341) (lf 35738356244511) (lf 811059) (lf 100066027552796)) (node (lf 14966841503) (lf 696389) (lf 17249059008) (lf 14228676692))) (node (node (lf 1630343) (lf 1417261) (lf 122610110881943) (lf 3490121)) (node (lf 29139004465157) (lf 1387139475112869908) (lf 7181459491) (lf 3441023)) (node (lf 972865490711134356) (lf 106115691405495) (lf 8523800663) (lf 13087637548)) (node (lf 106113677910173) (lf 1679555) (lf 3227913) (lf 14227914836))) (node (node (lf 112711552966797) (lf 7449468971) (lf 14967087323) (lf 3539287)) (node (lf 117108257235077) (lf 93696104730988573316399126) (lf 7449960491) (lf 12885426183)) (node (lf 51129237069845) (lf 7084410014100092207262) (lf 1040507) (lf 12080431156)) (node (lf 11476967587) (lf 13758931085) (lf 3473689) (lf 11476967587)))) (node (node (node (lf 1335443) (lf 99517413499013) (lf 14430150867) (lf 3473717)) (node (lf 9731940489) (lf 11215908654132681342992) (lf 121510330736797) (lf 3457383)) (node (lf 118207768879251) (lf 105015911211163) (lf 3014766) (lf 102264782405656)) (node (lf 6375596059) (lf 1597507) (lf 14093884496544365527102) (lf 139650460008506))) (node (node (lf 11074183301) (lf 1450121) (lf 990910679573217428) (lf 3375425)) (node (lf 10403111059) (lf 12282405043) (lf 1144036915530023070) (lf 3187075)) (node (lf 31338296188951) (lf 69823350956087) (lf 2023651) (lf 13087506460)) (node (lf 2214846489) (lf 112163408068740) (lf 3252619) (lf 1597542))) (node (node (lf 9739988966106397196292) (lf 130303739076749) (lf 9076770979996205891734) (lf 3260747)) (node (lf 83418980732527781374738436) (lf 12148162724) (lf 23891558468) (lf 10200743943)) (node (lf 1269787) (lf 106115691372719) (lf 7986667575) (lf 117659287601196)) (node (lf 106113677893777) (lf 1925327) (lf 3244303) (lf 17046683750))) (node (node (lf 9961593105864873607174) (lf 11879702695) (lf 14967070875) (lf 3375457)) (node (lf 117110136348821) (lf 855784546461073558) (lf 16040943787) (lf 1597575)) (node (lf 88521223397525) (lf 1581121) (lf 8523833451) (lf 12214362166)) (node (lf 8338730055520019054755) (lf 8707854109071898083468) (lf 3244315) (lf 8338730055520019054755)))) (node (node (node (lf 1089541) (lf 56628540203047) (lf 14430134419) (lf 3408183)) (node (lf 14027071633) (lf 12953460909) (lf 121510263619740) (lf 3375473)) (node (lf 100615985488019) (lf 1126004372998078634) (lf 1007735) (lf 10201194520)) (node (lf 10805829783) (lf 811075) (lf 141304358756543) (lf 116561118134336))) (node (node (lf 1105927) (lf 10994736874783114616866) (lf 1761367) (lf 3506497)) (node (lf 46730922074131) (lf 12550856883) (lf 193520355475488) (lf 3416479)) (node (lf 31338296188937) (lf 69823216705591) (lf 2056403) (lf 117658213859356)) (node (lf 35736342732817) (lf 98531217821735768159698950) (lf 3326211) (lf 14228774996))) (node (node (lf 684626317392527492) (lf 1062946280693907596) (lf 119311441764505) (lf 3424597)) (node (lf 117108257235091) (lf 12148048020) (lf 23891312676) (lf 11543085063)) (node (lf 102815008792731) (lf 140200686117023) (lf 17114783959) (lf 102266661453876)) (node (lf 864779649745617040) (lf 1053962173398220994) (lf 3178773) (lf 864779649745617040))) (node (node (lf 1695889) (lf 12819226795) (lf 6241869909) (lf 3490145)) (node (lf 1237015) (lf 1107989974220062870) (lf 15906472108) (lf 14227767303)) (node (lf 8117288054694580748428) (lf 35737953509409) (lf 17114816699) (lf 116560447045686)) (node (lf 3557072931) (lf 909391) (lf 3178789) (lf 3557072931)))) (node (node (node (lf 2483200005) (lf 12282355879) (lf 1531274456545771588) (lf 3522871)) (node (lf 1812111379) (lf 1466419) (lf 8523604055) (lf 3482023)) (node (lf 7895918115861830975622) (lf 9224227823600260169882) (lf 1007715) (lf 10201382936)) (node (lf 12819095707) (lf 1859779) (lf 9445881521099197104318) (lf 1695811))) (node (node (lf 581639) (lf 129205167055019) (lf 12618104422856248672278) (lf 3375433)) (node (lf 46731190542357) (lf 12550824083) (lf 843875) (lf 3539325)) (node (lf 84122774184073) (lf 69823216672799) (lf 1728691) (lf 100067101294636)) (node (lf 2214797329) (lf 22012280840) (lf 3514795) (lf 1695846))) (node (node (lf 95117487743109) (lf 3288719399) (lf 6241869907) (lf 3408215)) (node (lf 86321931657349) (lf 93696104730989123407855654) (lf 13208400242012121219110) (lf 12214255623)) (node (lf 981871590655615122) (lf 140200551866543) (lf 2023641) (lf 12080242740)) (node (lf 6644080675) (lf 14832771277) (lf 3277079) (lf 6644080675))) (node (node (lf 1695903) (lf 8781505959783715651750) (lf 6241820701) (lf 3391845)) (node (lf 47830836387863) (lf 35737953558553) (lf 8523735143) (lf 835591)) (node (lf 990879889489035404) (lf 1441187619047604256) (lf 3113082) (lf 105565599039546)) (node (lf 3557072901) (lf 1958095) (lf 3326247) (lf 3557072901))))))
set_option maxRecDepth 524288 in
private def p2215107 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21e42ce821f0a720bc24b6c20b046125ae08a844a91731e1c45c4969856e15e411e831688a314cc18b436d80ea01cc1b6444b889614c422848cd8ace16022e8c4e904a10d061a088cd00dd0c6e34985d0862b0c6c29c831492cf1e3c24f878a92cb01840ba4963821e11324b0c4050841226e17982f10222226a4afc21f05e118362b3860c92bb0734249446988d2119c224434f86a20d3c0414871853a21c243cc55909db167c2ce83ff09da14322d0c36306ca020a2cfc5a10a5a167a32dc65b10f216124adc58112b3148420f449787aa1242249c4970792124a4abc51d0a3624f245cc6e50105183630688b90b01255607b84990899254e277824092a3080c11d8250929f08ec0f7494d8816126c21e494b8ace16324a4c061039605fa2e3c6ab0b8d251e1da8945877610f432e863e8cc312dc2dec5bd0cc1250e2278451082a12ba35ac77d0a9a1f3a2ddc5bb0d69250604980270286015a49fc7fd0d6524f6163893b903a108249cc56d0ca312142c043c38ca20f0a49bc5c3121d24d615882d4926704f4498c60b058d21d617a82f304f621d2459c92311661602497c57911a524b6169853f086124ae29682f09253148c2938583124f17ac2684423880a0e9c211892590fe133a491c47d084124862908420923f0a84162491d81fa03e43fa491b85420b2248cc301059923ee1d388fa922f14a421049158afe244e41b851492230874423490f8202153c170490d876a1382485c29b0526020a302c28f0c0a01ba484c57f120f17ac2674885836a12f2341c57d0bd7221434145e990f217a22f2c6ad0bc917062e085ea920b0c043ce45cd8b9a01ba481c3b5120312fc26e48ff81de0b4247ec63906fd210642084bc8c9b19341e1482190c223ba32ac8210ca923ee25f84ce91f3045422748f7874e135a47ac1c1027123ce06488f188fe23be1d3842691db11642b148eb81ee0bca474c11505e5239e062842282830504118464f843a0bc22d9c3c30b66193a472c06704b5238e13a81e904891fde33c85e886f304e41bc87f70bc9238608a82f491bf15b4191857f10060dea46ec03b007a0b8a46dc4d10a3e15fa46cc317062a15ec0ce815e91af0704421857e91ab0314166465d8d861972469c2b7068e0c62468c1d1053a0e2a467c2b1059d0d160378345119b1744349862a8baf066c2d4c0950105033e00080cf0b521abc2eb48cb865e0dea40fc81f0c4523261a9859a918f02541398082918b13fc24f858e91870a8c16248c1897e134245fc6b10b5522f614685149177203c2bf48b98d5a1ae22c8c405087d163e2c885170b1d22de2b88306916b1474291858c8fe31fc416248b38d72195e356865691570a5c45548b18a4616021adc5f30106055c1ad83188be708e42f948af89fe143a437c86f0a29192e32583c28be70d6418b45bf8b7e17ca456c35f06c2020a455c203046122a611d831c86970d241a548a7893e163244bc19506320c740cc8896914b0a4404148a386ba0bca2ddc5bb07d9228636086b2913f0d541ab808290a311f425e468990a21a2244ec34705e5226e10f80829133116c0718148912f09dc041489590be0e02449c207059d22462ac836505e50c7e2bb831e911f159c2bf488d882610c2445c489111315b42c0488785e614b418c48858d3e1aea441c21d05720bd2440c3530ab2166a1f6c671097901a6128825307da01a21a5c34b010521fe341869f0cb121f610f887390e60d3c43dc53305ed21e633c86bc90ef09c443ac199010521ce1a782ee8beb17042fa4871852a020a437c6990cff1adc33f486d840a0b3a435c34d063121a6208842e8b7b16f433948678aae1132432c5dd0bdb1ac42f64863856a03541684861897a20ee41d8654900f201c33f485f8fc618c2300c6b10c011e9e3d3801490bb1be43db808290b7104c05846818d5a1a023c1c7830dca005242cc5550ac5215e360866e90ab06840af48538aa611542b148518d861a5a427c3370b19185630a86c30bc1213627d884b80de0f0c2e686b10c9521261ea8494908f0bc417a81a3023d211629982d28b8718542e1862f06f9210e4018380908318dc33bc6790ced20fe25b883d8d6a20ee35b86709073103c227483790021a6241ac58910671b0434b4831856a0374168468d8d5a1a3230fc5c10c3d20be0dd84b68d831b0c360482d855e0bca415c19d015e047230cc6ad0c3120a621f88278d8e1ab4330482588221502309c5c10c25208e20784488c17182c410c6b70bc51a9629585810d4a207e36186b2903b2034308481b81ae104c21748198912160240bc5c308062056352852a8c7b018412d45d58c7a16e603785b90ba9204e0fd82c4902307a4110480f8fce1ae2406c5bf0cb5202e15182c6900b0704402480990060df2403c6b70c6120161be8581100718c4400c6b70d691ffe22d85628ffb1b0c34447fb8c5e1fe636186148fef1ab431947f5800201bc2d586b10b9916be00085ad8b5e16b23f9c4d10fe3183c3f7c69f0d051fb615082c68c73170431c47eb8d6e19523f4c001078616b4355864c8fcf16f430647e58ada15fa3f1c6b70c1518162e586af0c091f8610482ce8fbf0c3c12b47dd8f121f6e1d3841e87a70f4c00a47d98a9e040422047d7842e140426f47d5820e1284196843f0a520b823e9c48309791f4617d82ff0e15) (ReplayFast.packedGroup 6 0xbc07a489d855e0bc20c6c2b7113905ae0b5816d031a016c2e485cc945b0d4c4b7461b8c8a186a515c031075d28a6205840d0fd1289e15c82bb0731210e15582ad0b55198633086ae9067210c2c245898b1220cc2874a25911e20dc28849e5855e26a4168820713c9288e15782d11352081c5004a218fde1aec2bf4a1f8a8e127c2c444738afe20dc28743a3884e11cc1d1884a943b133c292841e880f101c23b8a0b9416160250dc4990879286639189950cd5282639c80eb1411285e39380eb0d590b5606c82d4941b11f4506857c942b0abc16944e389c62052509c47d0afa0f0432186b894230d4c2d28388900b11f44024a0f90021602506c6b90cae109a505c6b90cae107a504c73901b21a72503c29b0c7928161c4838d0536227a501c185032212da0c1c32703060df2500c0eb01b21a9a0c1c183061127fe26084ce866b0aa407e833493fb084417849fb8da61cb442546018c0217324f1c2cf05ae0ad415989e293f30ad400a49f7866e162a4fac5ed02a906f60de838093e70ad435649f1872a0e4420f49ef91ba1b7a4f6c3f70a1d27ae32e8440866b0cd417049e983820df24f3c33f067a17324f2c0d913c703ac3c141b9837212f24f0c1bb06f9277e06c80eb0029277615782d093b719dc25d439f873a0e7c2a049d987ea12ea4ebc1ad064e0df245fc0c51015042e45f810a93ab0fdc1fa858893a70e541cb8814867715c4251833a867315c419c85030b15274607589cf841e0b5a4e6c3291355272e27f85450b1111ce203847308410cee19d858c939320cc28849c7871a0e241a8890a938b0c844d545d5801217524e1c5510aaa1df244ac8951015270642f837c936726cc22749bf86620ccc2da49bd8cfe19024ddc5710652229a4cdc761133526e6054811e936f1dd4009800900221ab24dac43f0cba17824d9c11b095e11224d8c6770d4126be06c86aa935b15c445349ab8ae226924d4c2af059d09ce139850c88f711cc23d83c2934f19dc25e48a78a8e229a4d2c54509fe162a4d1c6430d35268625f84e0933f190c36349938012264a24ec49d0946212a4cec4090841266e009801100121aa24ccc0c5058d265e2e985e6932b0ad406c82d08c070004301823690cb028c0aa88650211264e00980110f05175600980110d250e4e1f985d5072526461448514931f154c3e549878a920b7a4c1c06104a1225e29b842e8cdb16e4336486b856e08ec101821d03de14bc17a82f102220d640418055053208c2408c29707091ece01984f304b517be11d85ef00251ebe1508715058e1f8c30b431f856e0d7418f47ab857e0af41e847a7854a0a9c2d747a38aee0c5a3d0c05101311e4e2bb886a85270a4c14d875c8ee30afc42d475d8696020c245c157062911e62c2857f08f2122c2b4864c82bb11ac2bd815d0e8f0af418e472f8a6e10c2219c53f08651c5615082e08ddf0a8416f415d8af60f440ae82bf063905760ae83d08dd71edc11d823d0012004435346d9873210ca35bc23904760edc04146b180f2225a357c54f130d005636880148d5b1b8435646ab8dd21aaa354c6dd0d511a9e37c87a68d3f1bf4353469d8e021a7a349c6d50d391a3e38286928cd71b6434743d78dea0f5a316c6f30cd500de01b862c8737011c1cd438f8dda0e3a33cc04510210ee61fd83b8876f1bd433c439387e60e4c1db43d78dde0f5a009c01307ad002600483d6802300441eb40158e2a0052356c77100291aae3c980148d531d7400a46a78f56005234fc7af00291a7639780148d271ecc00a468f8e8e005233cc7a3002919ae3d080148c5b1bac00a43d187a200521cdc39b00290e3e1c78014873b0e7400a43c7878e00521ccc39900290e7e1cf80148b6f18b42db45ff8c5a17fa2fdc62d0bf501be335806e800319ac00045b18d2616c2310c6ab0c4117f635585fc8c971ac432545ab8d6216aa2ecc6b10bb1172635885c88b971abc2e5452b8d5a14aa321c6ad0c85173e35b85ce8c4b1adc31246658cf21992323c6790c8d0f6e34f83da8ca71a7c34e46458d3e1a3a2e9c69f0c8914ae354852a8b9f1a9c29543db8ca60f6a037c5d300dd172e2e5806e8b6b173c03740018b6a00022d8c5b1000116de2db8000928f152c4a3491d807624721adc2b706b51f562a787d4912f01fc44b4887856e221a3ebc54d0fad17ce15b85f2843300f410c421b807a086a283c3f70a0d129e1fa84a6809f00e402743b7807e0eda085c03b0215042601d8108918f0d744c1482d8aaa20b2449c3ff118d175e1fe85d688030acc44940578082015a1fcc3f90801047e021811e8247010c091411d80860472090c0430241204613a88108a1b0ffc2864221808a0882257c3fd095d0eb61cc83ac875f0e641d743b187320ec2285c3ff0a15132e1cf84ca895b0ff425643b987360ee24a9c27912a5250602089409057010c415498d89fe262e25f84de931324842c04987880a040421f49858bbe0c6e18d806e917f000445f85dc930715642bb85a28b5716ac000498180a208c2361c055115518ee24c85a28c5318ec31446238d86188a43bc09510ed25fe08c82f2902b1b0c40a497d84760c5a2f7c579062d16b60aa80010b5a17ba4bdc30f04a125e624c844892ef156c08d82f292eb14e42ce4917922e0b1a4b9c3e907d6095a4b8c043008a1c142ac82f892df)) (q (ReplayFast.packedGroup 6 0x184c33b859d093212ec21f812f024e0b1a464ca8b0f1e0d4c4644a8b89d21e241bf8853153a1e2a464c4e90f120dfc42985550dca259c1c3889311922a162cf85750959279625683d50a1925d6265882492cf065c0cd89749227073c0e3834f15091f76489858489d313a41d387dd08b21c3c06286590a4228323eec78b080a19661d3841b08fa1f7432c86570fde1ae454584ce92770ed41dd4917818a24ec35f86b90c26195c48b493b818a22c42c089990a4224ea439c47d084d20d622382f289d315542b1837f89d22abc4b3847510e61c3c41a86e30f021e141bf86310c6618d440086430ca62ac44f28a9509422ad4425878d009a299255ac78d0a02144a54ac37f0c6e19dc439870f038212ea4f2c37f0c6e19dc3188801155e11d4439870f0382259c41a86e30f021e141468ab3094212ea1bfcaaf090a1ca4439870f03820dfc41a82d90dc61e141c08289051a1d0454a89e50f1a1d5c2a583b514252abe2c288730e1e07041bf86bf0d7a18e433b8381051a2aba4b3c835086e21cc38784810b0a1af433b84b3097a259c0e085a50efd2ace142884b156315a42bf4a9586fa2a541c04aaf86fe20d4439870f05b21b8c3c281c106fa0e0425b8a95850a2a52555c50309fa212a536c405109b11f4459483f907e160233ac4a1093619d425e848114da14542878285109929b62a586970d461ff431c84dd14da0df233ac54b0cde19ec33a87fd0c72194c26e837d117a29b62808a94942712ec536866f0ce61974321844302520efa1bfc37f09d31dfc2d2878f0ace20d43c684ff143e1b2432988ae848b082c032825b04a213a4122437f90e61c3c2aa83010eae0abc1bf8a1305e90dfe439870f06021d5c1bf8a13844626a21bfc8730e1e20d421b82af0aaa1b9442382f101520c8450a81f104121d041bf878c900f1acc36089a486ff12fc14481c109a2201c1bf4835906a2abc3c44135874e283409a8a12906b1e2c555877f0b4a1e3c2b385550dca11543c683b909fe151441188af093220d2533ca670ce12abe3c58aab0efe11f42d2878f0ace160435c8681155b23ec3c64aab90e61c3c2aa856103822aa63c686e5077212fc55287891046103c24c84bb0ce219fc40084cf154f16141d0847108592a9647d88510cee1a12551c8a1111d2a7e481893f927e223a439c56110e529ae1da850114d529961da83be90e715544398a650dca169c1dc8a89822a23e4225853f0b2e0bca532c115151121ce439878c928f15f441ec83d096521ce3c588730aca147c29085670ad215ac1da89470f1229941d383ba952316f421e4947876a1e3c2a585550f0e1b9437187810f0a2a442388481090a0f0c39480e3086a0e844a38a7f0932128427c85010b4616e404285a095232a442c248738a9621cc1da877f15462a943c48aa10b021ae435e86430cee0eec25e83a103762a7c2184aa588fa10145524aa3876a152c2018aa508fa2a8c3c44aa58b022a4635986b90d7a1974321867708820efc25e80f700922a42551c471090a1ca407184350742100c29f854b0aaa1e1c3728873076a0eec2d3863f0cba110407b889905e6051c04985a0954311c4242842f153f038c39449018a8a13fc4804a9d911e1acc3fe878d1207151c27f8902953712644114a99885e11c42c04a978bd6161254ac49f09420d12548c1a9029521ce2d288730f1e151427f80f7022a1e2c4b383b5143e209c221492d83e20e8449680b301ba03a407880ef0e1e1e0c39481d903661e043c2848515212a4e447832f10112a4601188330b0a0a3414286bf123a170409c45f79066161414682850d7e080431c85f71486172a547c2ff05f61c3c3ab845b151b03a44964a5d88fa1612439ca890f16152c3c386e5076a29740d481c903a20734041872910e6121410884bd0cde19c43fe880109c22a2e28f858094bb2a243c583b50a961554545845b0ac21e2423e8a65077e01240a280b314ba12644b3835312eb25d41794a658f1211f42028a650c812a2e1da885902961694024878f09fe159c1df899f143d2a2622c85550f0e1b9442c85a507722a02543ca4f08852a1648583869507113c22481a50152047242fc85f13d129be30e86190cca1b1c5374a818896113c4a1853f034e25da414c2f105ea0c8407b88290b1d20ee41d841e94ff0eec26e87fd0c7d29f6207842c893b127c24e8393074a0eea53dc6c50d961b2433f86470ca6134c1e0851314f307c40248281046129de29284dc94eb039c218802b029129ce080890f0a5210fa538c52509a929be21f8521114d2106420837c94db12ec337867b0cba184c21e8529058d24c605e8931027123f647e867a94d71a242894a698932166242fc85f058d299e3f584208d131a2426e4a658fd61f72531c521143d298640e88ee94bf073c14e838c94bb1014210843d14b71fac32f4a59899e21fc20f46558366108432a813894af101420d87dc94ab03740788782936311fc0dd89b094a70acc4884a51836a04e2527c6650d21293629f841305a6292e10682050f0526c625e89b10a2929262e98674948f15b43b54a458a561ae2521c32d148306c41be4a3f85120dfc51ec5150ca618d251dc7f905bd28de2a98455104509d613a8a3692fb0af44be4a39857e056418c4a3783d2090251ac2a1065e0b82519c209119d28c610489a8945f) (q (ReplayFast.packedGroup 6 0x1a5a02dc01b0efe169432c84e906fe1dac37187810f0a0a84263878910a61e2c3c6804d0096186c10b82150a2a016c5638ab70d2d131e1bf876b054213a44cc860f0fde2ab21a0c01b0efe131c3c684bf06fe1dac2a682810cb2012427481010c360ed4108823103e2134433e865d13920d02263c5d70f150d063fc8659011613a41bf876b0dc61e1455b890f04c20d0202dc37f0ed60a8427486e30f021e1435986bf156e184c33a401b93461964274837f0ed61b8c3c281c100360a84155875705121d0410489e30e521214494804b0bed006e3c287810dc60dfc3b589a30cb2022c27481c101a2006c263832b065a26d42e686bf0d7a172430985f50cee0b1c3ab82890e8208244f18729090a05b402587d300b5131e27481c106fe1dac1be890f0c621e2c5658aa90f11034630b87f9100218bc4da837c8037196427481c11346022c1bf876b0dc61e1454c86b30d7e1af431c86130cee290c1be832b0b7217342da85fd097a176427486590252006c059837f0ed61b8c3c0878508e211f4242847509021e241e1856915861e2c2a782e3098e103406885ab03b60b12263c54f0cba20543ec84d9098e086a561c40f08aa10ba54cc4e90cb204a4059808b06fe1dac37187810f0a29743c489b5121e0b843c58517081e115454c49b5865a2b0a483c1c107011966483877f0cb2268e1bf876b0dc61e043c286a2920f19642eb878b0f1a0ed41df89a30a29175e274812506fe1b94564890689db0a7414a85510b4a227c1c485d709d9196632c89b48bd717ac4474acb90021fac23e8988949702cc16b82d1056a292a4dac7890dca0dfc2748125136a1dfc56484e90f160dfc3b581010a9e1e341da8a650c7e1924320865d0b822004221813b09621612564c8530b4a0ee449649b589d207044da878b1553115455449b589d207044da837f0ed61b8c3c08785020204ec2f185e5100218cc1be832b051a2b1e2bf8585156215ac240884a958307dc16249b5958226d43c584550f120dfc3b584e901fa06bc09d85e50ce62142560c4e9035e26d43c58aa98aa62aa24dac37f0ed62b04294854f09d203f40d784a1136a04ea560c37f0ed613a407e8ab70bc206bc09d4ab786fe1dac2a784e901fa1fe432e890f03261e3454ec3b508852a4632e8442951f069408e461b8a9a04041da8a8f088214a429282e30c361382547c54d0cce198c30f864505c6149c2704a4d838211f425b49c98a52110242bc58d10ae12da496c40f08aa154c51b883915060694217888d88ce12ba05bc0b7018616aa41bc9a509fe2722274c70f09d21e3425f837f0ed620dc3c58a9d076a1e3c55f83a1074e1e2422d8a8b0efe0bec547875701d22234525483788b21b941dc86590f1228dc54884990b0a1f7441b86bd0f1e19dc54584b906ee1dfa274c70f06fe1dac37286e30f021e145268ab70aa213a43ab892d0b4a1dfc52186590f12116c3c683b90d461534560878b152220e451b858501ee126435986bd0ff219dc38a837509712b06142828d0b6a171c25f83b5157e0e941d4804f077e18fc320865d100225345594abf899e26f64de83ba947b15ac4a68a3d0b0124b62a887ff120f1e2432cc3a708fa19642c28525120d13a655b8551125a1dfc54585a50f1213a43c6887f11f524b6496837f0ed61b8c3c0878514862afc5608381158b0a34561c57f0b0a15ac2408ab295830dfc3b586e30f021e141ba86a2925b2adc2a886b90cae1a04274837f0ed615843c684bf11f6133c268892d0f112afe1bd837d051206ec3a087290412278a55bc78f1543223c35d865315412936387863110022afc55b8a4d0ead2a86457878c89d313a42b14a4d8b0a11f43c4845b01d229345504abf86fe1dac2a6878c956f0dfc3b582a10c6220043f1862f0ff21c3c55b82e3058a0b1c04e8a5d003e1b8c3c0878503ee16bc23c80ce957b07340718146956f18c455b8abc89d3116422d878b09d21e2255ec7e306fe1dac15082c7016619fc3c684bf099e23ec1d0878908b61ffc2988430956f18c455b877f0b4a1e3c55cc801111d2ade1bf876b054218c440087e30dc61e043c282c5058e007c0ed8ab706560cb455c8abb88ea15ac2c04ab98c62200455886350ca6161424088bd10952ade31888010c5e1fe41bf876b0dc61e043c282e1013a16dc558857f0ad60f0c55ac4810b091a8e28a87dd122a1a8c23a84810ad218e454a4aaf864206a41c248378ace15f441b88ae952b0dec1c08a430656070c4254a9188fa1e242078aa0951715442d287fe94af06940914a558aa228fe2d28562947b200432f4a13952212ca439c4a10936212a406c87f10e513a623e8a5686ff13a43ab878d06fe1e2447d86810d721a14406867d0cba0e9c2aa82af10e602cc50a822314960bd42bf80f70232145c290878b076a11021bfc37f09d21d5c2aa82af1232214c387878b153a1e3c5098a15044608241788741064228f41a9877e947b070451f4a138dca295406e8a52923315543ff48c992320b1406087a68ceb17342da85ab0f4e02d416344e991921dfc274878906fe155416c86e30f021e1442987ff0f161c3c18081c1147a0a343c684bf0a960ed433a8a12947b070451e838091932324274878906fe214c3c585550ffe1c3c545878f06a60e2c1408515122a1a5c35186a10a46145c2b285210cba) (ReplayFast.packedGroup 6 0x2c3e44f84ed070d2c361c6838706aa1722543c79905fe1de2331c77705fe1e5a2e9c4990cc619742e9866f14ca04dc25d4a69805608c243cc551055e2b3c4168879034a26e217bc4f914d1074e2a683b502022a1c26e411f8aa20d4c08f8043008a0bda08fc3530aa2158c08f887907fa074c2e48b0d0715047e1a9807d10fa2b3c29c82bb0b3a111c08f4b0b8576047a0e9c35303a621e41fe8b0a83a701d403e829503a52c2e1a9887916162c3614e8227010606941774b0b86a60e1a584c583143b1ae432b868114392c1e0fd82ca960b011c1dc4b038a2e15fa02ec05d02e91a26344850e95db166c2cc81a70959293e53185510e3e12fc566871b10a61c742a583b514f215fc2b285210ada006c576859d0b36126427c843d149e1372576c35d069a1c343888b030fa129e625f86b30d721aec3fe86430d02194c27083bf118214541088a7894c71694531871115da2c0e57a871b06821c1c07789f89603126425c4aff88262bf429f82d295fb0814106839c868312140dd834095db298c2d2871115da2bd438d495b8fd620044ad4af588fa1f742c283770d7a19dc4284aed94c6169438887d10e1a2bd436885510ac20ee457c84850e0e036c0768015057208743278aed108d2be63ee858506ee16ea57acaf915e91dc60ac877095eb154457a84130ac22bca57dc1f109d52be62a8800515e92bde247848d00112bd636885610e3e12fc54b853f081e1c74423854b076a084455f84e107421a2c21a880115d311c42c24a638b4a15442b08ae913c61d7425f8aeb159a2814531800515ea03b454b853f081e2adc423854b076a084427089a30d2204c43238a64952f10c421783a108e22a5c2674af595ea2bbe263872494c72ba42d2875d159a281457583b913c615842a88a630576104c57980a901b60bcc1ae8af500361d642b68aee95eb0c04263872a95e710c421783e3075d298e2d28ae915d60ee43ae89e30aa2298c15c821d0c9e211c2cb8a37159a2812575c00b000600345314ae995d22baa578c043008a0bd2574cae913512bbe0e089ed8afe1ae434084bf099e0e941c888fb0d76194c4f686bd0cee22f423984c7097613ec28087350da612644398a370e6d2ba615785a50aa207c4111820905e20d7400d856d15d12bb62cb882295d715842d28551135e2bac374879b077212fc16b886d059e02cc29f82b515061aac3cc80f108461e5a575c2ff098e1c9c16ac2d505ae21b450b42d5856a0b52263c1b5098d26be10481f115d626bc3cd4aeb85fe27043bd886f118126be0f888c10d021ae427585850ada121400d89af0e552ba62758add12292b9e1448914959f087c1b182f0959b2b3447d49a38a9612fc270868b0d222004332857f0a421102275ca21118111162bb835d056e231c17882f3043e111428684eb0a81244615c89108c9f0ae432740af815e268a502cacf0ec51d763b383010f35090615b834705e60bc410f821d140a0a5c14e80830eba06744978240906f151427f88370a220c8434b82f10ffa08444c5465b88fa0b0c32d4a67837611fc53348378ace20da4fcc2d705a2081410689f895cb15b400d412b8a8e04aa571c205041a1a3a436c2b310d9296e07581328257127c095465b8cb61082097c727132a04bc15986ad142e04ce10682d6825f1c9c4ca82cf05a2081450b412b880a04ac099812f14b6248a570c373107d25862428706825711f425b866f0ce219743f5859102562582462c79905121d3a414c4050a96127c46284ff042220a256fc79705121d3256ec79b05121d422f5c5eb118128162e48384918b13fc2a3898b140a1a3407b86c705e60c844624adb94c20b2a52dca5b0b212b663b482fd0ef92b5e4e182fd0ed12b56217842d01ba0e624e0c2ff13812b4e3ce82ff0ef92b463bb82fd0ec526be4f18205041a0ac44d74acf86021e5a4d7c9af05a12b3623e8a9693cf15244f385cd09461632533ca67096d2b1e3e8870c9553159c554498d8a8a2632482c9050ed12ade3cc83010ec9045e15d8116955b1de417e8764955315f4525c54514952a863b082fd0ee9045e1a7811695331d84180879493c7278c4f5876c93c70c044f14a638d520c043554117822e020a0e9c1d30715292e27f86b30ffa262a502c49f09fe262c348868d0cca1b1c531843e927f13fc49f898a93d71d6417e8710822f045c17949e38fa21d524e0c2890e7d10961ca8391084909760e18375060e077412e87f49347067408f4929828e009c0a5487b85720e6a41dc0c9017a1c6a406c485107d19462b386508fb30c041be45d58e6617522d4c83b09650bbe43d82ee832b06542d447d384ee09ec0f7478586421c523c0c29d052a0d3c041811105ed1d0608a855b08ae20e2372c5230afd1b8e24d84b28cb305340cb814889bf098c12f84de8bef07dc0ff87a70b5602e416345d783ee16ba2e4c1cf038e020a2dcc08b0a2913a60e6838c89b30d4c2ac8389070e259c449437f890a161200dc37f0ed613a400d82ff0efe2a843c785a50f0e1b942768387071a227c0d48a5f0e52131e24283418b761612094c5a5052e281410482cf05ae0e1c159894106aa0884118405b825204b44e082c680372a843c7801b0efe0d0402d87570f1a131c3c48a4b155a0e9c40644c786fe1dac2a685a509d2214c3c58101076a245428a852113d6)))) (q (q (ReplayFast.packedGroup 6 0x1f062ad8a588f0b03bc500465581c2277a2e3c787132516fe0bf817900ca0564347455d8f86002454c452f8912195200bc551002e1f242a984b58f9a1f3c228c3b5028712fc1d38abe803b039410682d2802f154400e8143002e2b5c39082c988b60b2200bc55f002d0db60df83bf010f265c09d40178aa2050c3b4801d002e154c3e687cf138615542a182c90e4204041b680b301da1cec22887f90cba1c5408087c10e061ec41da861b042e08542218441032610342d585cd009a021c4cb83be88a31da41508609058d0db62988431074215443e785530f9a12fc26783b513790b2600285530aaa14c4073805314ea048e32c81228287050c00e80f11089050e00e820d0aa214c400e8033005e10c422d872103e2082c1648752811308f418e401d803a154425a872101120db40f8814308a21d4c1f782c888a3154c2aa85510a5a14c429982030d1e056451c80b103460482164c5510f9e270c2aa8ad90ed20a84162860f0fde21fa0a1c36d03e202244e185510aa61f3400e84b50e4204042aa8543016603bc06d876915b21a3c15082c903ce18240a187f90f090db60448551003a12d439087cf0aa61f344e185550a6614bc2df80ef01b61da456c868f0542186c10881ef04761142044c9c30aa2154c3e6801d096a1c8408087cf0aaa150c3c782a90b7e02cc07780db0ed22b6434780890c361e74108855d06da22ac228c75303f611421b6c22f1282015c1b6838a8b7f14c42af8af2896b14c422d80e315e511463b480b30596183c3f788c0828714b4228408986461eba00ec9c30aa202243b482a10e76154c3e68555003a1c840808ad9036a24c200ec01d0b8d021e56c8a50803b270c2a880890ed20a842a987cd0f9e150c0598087003a0bec56b879d0e42035c34783b505961824308860f0ffa191c3f789a1077e21fc108804911561d4a043c55101121da404381fb0ea5021e2a88089003a2b5c390845b13861da417d879d03e2021c2a887cf0aa61f341da85430a6212fc270868b0d2220043238aa70775021e14b82110462050c2ae838c803b02cc4e1855101121da4150873b0aa61f343e787c10e061ec42aa85430a620b1c30486110c1e1ff43fb85bf0c8e19dc3f784bf155a2944390845b01ae10b423883b50fae29941dd84dd003a0e9427d816d096a021c4394a5182022942556c5510f9e02cc4e180890ed20a8416386110c8e154c3e683a11275170e2e186ee8b8f14c4269c45b15e502264368aac803b06a409280490112052c09181810b6a171c02783a9003a134a556c55110621a3a54cc7c3002600443474a87953e1d9248bc47d122d0fbe4ca886d14b61a3a014c05f000a00cc0148249049a0c6404c83ef02e6057a53bc3b514c719743fe8a770881276e1a382b705e1260610589808cc7156c05744fd81da036c354449d8ace15f44a386b90d761af425186430ca619dc28784bd09fa140c0df849c8c0f0ee402186f5008e01e44a1428f94f61f1a09aca7b051e198c2c38701077204d43e3428f94c60c0453d87ad0dfe1ef43e58547093e0a3c3a88567128e223c2c4848108ea245435e828b0cee2aac0d784ba851f1f2c24f85470f7a1eb41238567128e1624240847509fa140c3258607122a223c14786bd037e276a53dc4ff0ace11ca423caf1108d29e61a789770105298e33189af0dba161c1dc81350ec528ae3fe89c18d2e22ba1acc2b7043e0d6417849af8eca2a7c3b349ab81da1aa2481c53f089121fe0fd88c0877315542078455077228dc4d986d58792119c364cac3145610b2331c1250ba61b5454f8aad0d920bf437086628d931b5454f8aad024a174c36e8663959204d45684645870e0e2414a85c8826b159c09a422b8ba621fc322822b0035191610688ce845708ac4d783b9088a2b4c2e989ab0eda273436586c90cee19144818a87025e24b40da866308fe12f24d5c44515a615c411584bf09fe15144d783b9066e269436486451206262c5438211125a198c1d38a7a914322844d5487f8ba6270443f88f190da1aaa43fc5d3056a0b441678995106202cc0f88a630cc623c443f88f693830bfc54c89c114f221b43564a99880227cc3f04a7985fe04bc4d888310cc5298e39382ff0e552446007891094b3105c08c8452949f070c25e49ed82b205f24f1c5bd0885243625f890c93730e941d487e8935f1ba437082ff0da120d63ca871905fe1dd2399c2f503460bc237cca990e31174e4f18ac70e21111608f855114c6158c52785d308aa1ccc2228733003615b409a87970df21f1c50281c1077227b448a8a2315bd1116222835d056e20d2399c66308fa04d41d3851f0a4229622e9c11f149e26e42e989e3135e21b441882d701de03c455045d3823e298c52787330eba2adc2a583b514f2174a50dc57706ba166a2e9c4bf0a960ed434484f90aa215fc2b285210b32174c50d4aa1898e1a4a4dcca630aa211742b1487995f62852399c2af0aa226a4168822310f20bd41b289b884571e6c17f877a823f298c527811f04551b563b382fd0ef508ae263822b15421ccc436899514b60eda115c4c704561c9c39c86d505fa13b45878725071a0e1c03a809310da0d34110801b046215b457d422b94be2c3c370870105fa1b74115834d003615b409a84eb0df207c407782d684570e241c381a904562a9416b80ef0df1) (ReplayFast.packedGroup 6 0x20d40748af50f6d02060008ae70e9500063df83b70eea05a45198787064615b4154857f0d66188c18383090d721a0412382c10f3e1bc425f88c10a9a133c40a802303ba029c00085f9040101fe2e387870ada01fc1db808106de0d9c1fe83ff0afe1acc36083cd0b461f0c4e687be879b05a42e387870ada14e41e645c7953205a21e6c5d505a50ede0b483cd079e0ff41e283ff055e0edc2e388c70f861554519874b05121ada37cc05704611b8e09f82308bab2bec3df43b7956615fc35c86810d661b040b485d50f7e12fc4e684cf0f862c441db83a70f6d0ede1fd83fd146e03a406e80f113260eda2eac7bf156621e40b4c1690f7d10f61da843c82d31d840b487870ada15fc35986230baa0a8c35f863903061aec329861309d607dc0ff879f0de20fc445e86e30e32241c14286748dc71d840b487870ada15fc35d8653117a12fc35c8681099e0e842ea86bf0c26202c05986b30c460a8c31c81830d7a19dc3cf86f107f60fc41fe8683074a1edc28a8473146e116c14284fb0f7610d442584710dc517563b081690f0e0a8c2b6836f079a0f1417d86f90eea2b4c3dd854b097e15fc35986b9102a1a042018405099e1edc1d0845b152e10b4071849482d31d840b487c30baa0c841978775056e1f0c3df854509fe223c35987fd0aaa27f44c547af900215fa2eac76102d2175235bc8370f7d17563e1844b8ace223c35986c1134a1efa0c2c459089505a61fd83fd07fe231c3ba82fb16261adc564837d02d2150c2a787bb082e114c0e0810f0e3105a61ff83fd118e1dd417d8b1315920df4587879f0de20fc40b487ed0f5e1f9c0c286b9158905a61ff83fd118e1dd417d8b130d6e2b241be8b0f050a0a340b485850d661afc3fc861313961cca0b4c0b303520f341e783c508e205a42ea815902f12b263ba858715ed1ade1ff83fd118e1dd45898b0f05121d2c14082fb0d6d272e00f82fb0f3e1bc41f8837d0e2a1bbc04e81850feb076c3fa46b787fe0ff44638775078a0f3c2a889cb09e62b2410586b696271dd417d862f0c621fe43f188010e661fb4589854d0f7d2c4e17d8b111396007c558879f0de20fc438a86ef013a076c2d7857f0ad62ad43264b118b0e005a587c2fb0b0e0dec57bc017139527ae0ed82e28cc70f3c1e683c50b8e0ff41ff89eb069a168a166c2f10cc60bba063c0c705992b5e07089dc95a70fec1fe845912d5237e209839c9153237c00d82b1079a0f3c1e288a90f86272c1bd863110021614242847d0baa23fc3db4ad181ca0b5a505c3a714152b3e07082d693970ff41e283ff139523a608682f48deb156c47446b78dea0f3403f8077079e0f141bd837d050206ec129825b0baa019435b4ac1958216ba539c20b14e52b2637a807f00ee0edc35b820304a52b1e10482d6945f26a451789dc955f127c4538aaf096d2aae1fe83ff15552ade33f88fa8d0711f434188fa95670f341e783fd078a0ffc2b685670b8e231c3e14aab86a6167a549c09d05c5261e17d82a1065e261a4e5c321064627ac2d148c58aa623b2454caab119521de0e08a928fdf2a7c3dd451189fe2a1c3f785110fe32a7c3a747ef86de2a7c46247d390fe07ec3f84747851221bc43f45118a221a6433f887e8e670a8417d82c48d8f1ccc1ac808284b311f4419424f8e8e003411d824f0d8e254443b82030fa609640ab89ca8d8f08ec12786c706291d1e0068007115208ec12780130e8e1b1e0ab87d285cb1b1c4d242dd85ca147416e460f8c1e1f9c3f786b911b5182e3058138955b1ae4293868109a128962aa89da93970fa40bd497d8a4e146416f43b38ffa1b0448089cb076625e24aac7f90d8228a4470c9550b1917be2aa88e0849f003400388a900ce093c2f748a589fe28923e9c00d12a20a64452427184e225f42b287d312292aae55c86308fa709c40068007115217bc033828112a10dae553879884e300341278aab10ee09c41b5819f0532020a264c567114d0dae11d800d000e22a40bd8747091e004a13ec2a1121d093e11d800d000e22a415e806700c2004c1a588ad09921d1c2bc819f06b60dac3e9827d049e13c2555c23b001a001c45482bd040625444c18067002613243a387d3033e020a553c79d153e1e6a24bc3cb092d22c63f1880111620b1a54cc2b105a121261e58848818f031c3d348a982b615ec3d588a88f470d343d14a7586920c52539c06504b527ce15989f28e8f15e43a349b7891e12344db4a6b84720942531c57b12c7056c18c4277882e258a0f7c73305e207bc13b836894b30c84191859d0aee006a529c42f15ee2bca30ac13b0c2a0b9251ac40f10462a0c0d28af3000a0472514c549146928060ad817c93f701540a2452f817e14ba3d9c3ab0f650db6026836c932700344c9486b801a21aa498c559126127ae2bb85730aea171a4efc47d107b159c27bc581093e20f227ac4f5079613da212c28d15650e8e21283a290bf0c0442f405b8262016a3d9c02d0f6526e61c889b893870fdc555487387ea21ca4dec54f14e526ce2a58a6a932f152c53141178016045a122c0070489264e0078a5293030e5451449678e6227ea4a0c55b136517be15e85ee90eb2bc443a4911801a2442498c36512cd101e2b5840691f30a644c048ab8ab22b3a115c125045521162ad88f8872700fc1c946b180e61ac23e8c7d113d5)) (q (ReplayFast.packedGroup 6 0x20a4abc5d70b692526195828506f51ad60e5808286b715dc1ad44d18d6a150c268895709a22524429809512e717ac38d494989a2150c4a48957960a24924a4c4d1012a146428e84450ac22c0c2f586bf0e36184c20782c701662a5a4a1c0830b4225da268c0951216150c26887ff10d717ac43544d18ac21342403caf10b42198a268c84d012a242c28c85170a862c0c35c8681099e13441d081f1074e245443582811286038c1a08806928710c429f841315e222ac4a182f1046201542d04943843a08a41ce8659029a00d40488082924b1164544856292270c8427c84990b3d242e38e854b0e3d09760d8825c915b072c0a6489d895a168a35ac89d076f0edc35a48a9960a211244ec54310f22274451c459113f04545828774913b025444d435b92920d6a43cc8790a8a151c3e5489b8e4222062a2871e90f702941624241848201144ed42338466094241bc35d056e0be23fbc21f01051efe0bc817d032e02440eb4787857621ea363c0110026002434e43ff891e0ffa26cc2b7114510ee30782c487f715dc15b85408773010c023844e85b71364440426f8f8a153c3bb4095824a025422283b8812b10ec2a183fb0ac61b1c42982db0f0e025413788348f0f09bc3cb42db85b609bc3e446c787f610ec16d8517109a21e440e8353122a11cc14084f90d8e0e2a223c0430f0d09be062847d12ad02561a98a11070e0254223853915e20bc41378794888f0d4c440859d09b2111c3c3c04505dd1d863c387608d8f24c428dca85110110ee21d81c10602145c44d443b8a860fec0e083010ac6145c28e8455113a245458186ff0f5a1ef43e5828d050a1af421d851b0cee030416284bb03ee128433a43b985b61f3c2a683b90ef910ee28e82c70c221fdc33b8139087612ea1fdc2db07f61b1c2e385a50d691b1e18083fb122e20d416d83fb0d6a150c18081250ac21efa1fdc3fb0b4a20dc36385a50a2e150c582884d08aa103c51b88390932165c08c864f0d56251c23883ce906f04941fd8445106e145c0e0889b922e1ed43d286f711361f1a41bc561038204941fd8445106d22762a581c10a2e1bec3dc87a9113713ac48a8b0303fe07dc14682850d7e1af431c86130cee1f6433a8193097520de28c851d16061afc35c86bd0c261a0433b82c7099e12f405983a1106d146e0e086110fce19dc31986b9097a12ec483808115621204142887287f70b6c1dcc51b0a2e0ee41fd87c887731c141dc88798f9a152c3e74875815e0c62438c289120d21ae3e3854b0f8920d63bb854d0f8d207640e8834909b1e642a5879a906f11c421a48078e6e152c39c47ef81661fba3dfc8070f7d20762a6881c906b1dec2a787ca900f15342a78806903b152c3bc4807960a1f2c3f9c40f146a113a3f7c47115851f0e54784488f7f14743df87e7058a07c416380b5017a03040e085170ee61dbc36f8727102607dc46b8b030e7e16ac140828d050a1acc35f85cd0c4618e40c1837d00360c842bb824f14721ab4032825104b608f427989b707fd1efe28b86b90afd1b1e28d851707f61e5a000c0010d8d093e000824e8f77000452947b7800221c23cfc001161909c60008270832b00040ca478180021e02322c0010c8909060008240822f000408b4795800229e2094c00102511e1e000891289db0004276477580022a022e4c0010b911d8600089c6801300040044011800200423a5c00112151c66000886a8527000414940138002004a1a7c001069d168600085a08de3000445646b78002227a331c0011135183600088748c0f00044a1435b80020d6a1a5c0010695020e00080828bf31fcc16245eb8a36145c2eac47d1415171e3b6854d0f3511460ba817f08d6058a225c06704a225cc017817e87ff03b41d5843487fb031418088f487f7031442643cf885a00c421743b78a9215143bd42db8a8a0b6c2a387cb08aa1f1c160851b0a3a15841db8135079d0b6e2a283fb0f8e146c28c83a7124a0b6a1fdc5450a921dec2a185870a8a151c30387ca87e3183416243cf903a26621e6c7cb15861f1a1e2c2b705e90ede3e588530f8e0b6e1d388e682d3127c537411f8a1e2adc34c40a583ee19d2040c1c3051a0e0203fc1cd102101de1068ad0804b101450540018f7e00043ca811f0ec229ec3e185a515561dd42a68169064201fc2b682a3079e0f14279808100ee13ac2bf80a503e21acc35c874b0ff2188c340829705be0c1c47d821104661edc11882551516009402b411f85b6005c2aa87bf0eea0edc08f88cf0f0d0b6e16d87bf076f07c400087950bd601fc1b3c56d09d50b6e16d82ce846b13fc23940a58552153425f856d0de20fc42bf84eb0d661ae40fa87f90c46205434082e106120c1c26780a508ca08d44dc42db8f7e00043ca88cf0f0e0ff41ff8539055e1dd408f87c30b4a166208fc56d111e0cdc40340818f7e047c27f85450ace02042f5888f03e21acc46787fd0d821e1c4c589a5066e084419087750aaa227208fc7bf0002047c3ca40818f7e00043ca8081023f1f0c08f85a5151623143db84510f75020622580010f2a0c840b487c301020b6c3ba87bf026a1c6456987ee82d30ff41ff85a50b3d02063df83fb07fa2a7c3dd8a370f6e11f4554407f8f86005c3314001876e1dd40408567002e00043a5828902d222a41db836f0102159c0b4801700fe) (q (ReplayFast.packedGroup 6 0x9dc087877f066e222435986b90cae1a0420f88ef0a4a0ffc16184d4821f043c12786aa84ef014c06f820b096a06a4552879a84cf1d0c0fd888f0bba1ae2084c45900db277c3cc406b88fa01ac0dd85bb0ca101ae03585d900d6111c20b810900da10243af843708fa159c2d8832f024a09dc00d83a705522334010895b080e1acc35c88350ce21b1431186570946162c45b830904ce139c1f8440981c22b1a1f8c6db149e0e8c4f3809f13e909de519810f049e1aa402980df041612d40d48aa50ecd01b608485b1065e01b2084c72510da01dc431869280db01b42a9847d024a233435986b90d82252c24c8277021221b403b80e105a20e6c306410988fa195c4f886db074e23bc20f85dd0812007c0fa851080db1cf443680771431008623e88cd0d7a19dc23d86b90cae27c419785670d661b042c583f50d7e18e43fc85911196293c131806d0b9a14a442189230042107a035c447082e16c4197812505420bec2b3847d0212277c46682130aa60fc435986b90d7a1fe4360890307fe15bc32b86770b2228a41fa892303be032c03545b1888e177c2d887548bbf21b403b88630d5916c622385b1088e11f446686b30d721af433b8657113e1afc30986c10ee61dbc36f83a711de293c20f80cb080614a42ef8499129620d456089be8bbf154c58284488bbb1a0432b8a71083d105e22c81250b621764084c47d065e0a8417d89df082e084c3dc87a9119a1acc35f86bd0ff21b0431c86130cee28a44c38a4f14861fb406581088bb3277c3b2886d00ee218c34f45b193be1de22d4caab0e6d163e029814880db0b7c03682e087ff100c29083fe8adf0a8440b88de88f7128c4c54213817620a2084c06b0212084c4c2442190da218c35389fd15a10c6e436886300ee1aaa066c28911fa12f2036c3f500da108429088dd0b16177c135831a80db0fd404e81090bba177c2ec831b019a09ac01085a880d716dc2d885ab0bbe0424036806b1406279c2b7847a87eb0fdc1fa858e90df07ec144886f11ed25561488a6a91c3203c3f64411893e12ca1ffc7f90d82238438a410583b6041451a427184e214fc29b841108260e7418b83ff047a0022481c56713a5057e18b815f0639237e19789548bb706ec24285da91bb10142048108913f02ec4ce415f833e057a430c0e5139d105e20b86fa81130afc0ac8089002120d62b38ae10ace252c50786c49053102449e460d8a66240a087c0d3021d18062b386008bd703243f645db901223322d4c9590b15164601d803d05b9150e01683ae882f00ec0b488dc821f0afc08784168a2316c42ed80cc896b01940bf8175006a11ac2a14417882e20d2223c6cb0001050e57980330861000600087c90286227c25a4001828600040f78b0514de2b5c2aa82af088e127c4148a9f0f8e101423f83a70b51111e3e58a670f8907be15783c503de00721e2c053008203a4169820511be2bca00ec0e902920b4c00e8043040a2bf41cc843083ab07540a541ef81aa04340a4400182862a9c0008143113e26ba000c6cb0286000444f81ef045b1cdc3e28229837621820f7c49f153e1f1c2f587388003050c288804900a601542c8805500a615541e280e3088e2bcc114822d021a14ec29f839d000207ba2c8c143113e15541e2860d01ee0444041835900360ca42c887cb0f8a0e9c4e6899f078118362aa888312da051c30682bb14a61a724b6c0d3144d144628886cb8b4e2462288c1430aaa0f1444f8ab7022203dc55985110106072c0a68a81158914462aa821f06b2006c19485110b23127c4dd85910d961f1c3328a9c8a231f2c2888a8f052225b434f4ac582221f2c4b9821d151e144255bcab30aaa052444180df144f25cc54f869c888f038c0a481471396014c306853f144e10c21e2c043008a01e403d8447078a0da2559c10d01a605222fcc5230a3e17e2414c73510521ce2553cb05154e29bc3cc4aab953e1ce2537c555022a1dd244fc55b113d1e1e29f87871089050e53787cf08b21f341da845b02861f22547c20304620a44542c29901052a0654f89df0f8d29be22d845914de1f1c53cc9df0f9529be54f8459136e299e27f811e90c311fc43088f294a72a7c34f4a41843e08c251ac01f019d2846102820d0d5527f6102820d0d4d276e05982d2838b014c06f89cb028a071404146d9873a1b624e5c0550396051235ac1c50d691fde22387f705dd271e22d8734936f116c3e249ad8942110a4b2c03b007e110a406c00b02b225940414601893e13060dd880c846f188c40a8309061613041928601046d26661998a40818f031c162499380ca1a9a493c0e3124d262e0d884b68b23127c4d688270b2125ce06980df0d3d249e06980df0d4d17ae20285ea92170b4c1068af291471234247899a91370374078839e90f32c143a0486b89f211ca41ac159016117ae0648a668b8f249c2bf454387c61242268c1d10392020a04ac4d10b8e20d404a85eb1516150c22c886a8a87150c2b14835812a242c42989728bd7150c44d88ed10f1171e26880950a86169444d887911460eda015c14d086200ac579451d8aea12a42cc44d189a2171c04a898b103a116428c85170a3a2c0c35f86b90d7a184c3408677160a17ac41a8915099e103c54b8a37074202cc24c842d058e11c41bb84b893171c342a6871e92ef051c0a6811300aa) (ReplayFast.packedGroup 6 0x1fac4008921103100661cb803b091202fc29786bf0d7217042fa8657027a05b4213808b00320f640b5452f891216121cbc3970a4214ba366ca3310da286452d87228c2b129c25d4487890e1612197c56b065d1836127869c8c0316bc3d381f3058917de00580030029177616f82e1042e085448e41698202127c0b443fd8ea2093c044869c82d305a448783fd137916f62de84ba8b870adc47f458d92f605d2261c4c309b9162e2a988388a0704043fc865d0bed12961b7822a87eb08444c643338bba10ba010c0ed02fd000601085c3066600042b380951546163424c8331960a28da000c001060218040fb81ff06610e462098af28667170c30680010c2a07fc0fb83330ace0c0404a868d111e1acc35f86b90d82184c321868107ea162c2c683910a06129433a803f00720efa199c1f703fe0004198c3310666159c180809514f6223c35986bf0d721b04309868113aa0e4434686ff0ce91a3614689148c2b000418086008c1b29ec3e54601911e2ab421d45f79392243a2f4c3cf15a9177e25d8a49077d177621683cf01b60e622edcb050bb1170e2e18a7b06de000411588770ef5170e01085db0b0e170a2edc02114f6176c3b38739055e23fa2edc6010f95170e58285c28bb311542a987f28b8711542078a370daa25022d8c21109450a3e10480cd85ae0b3c1598784804300842a280cd0f8d0086010828e87cf0f9c1d783e504a90dae27f84dc806700cc1cc4001800216c42e1836f0b0e0dac03545c3812a0dbc2c3806a8b7f2c1454143b781b603b400a40b18162123c2468088800316c4000858706de0edc03545bb80a62bca000c5b1019a0dbc2dd85870f8e151400045bb88b607ba2d8ca7b0e3d135e07880dd002911fe01f803d09c10336066847f012a008223fc02106d715143b3432982b21a72066c0cd0b0e0edc01040cd89ae00842a28329019a05941b589dc819b070439c8a3108fe03343a8456f8012004c1cf454794721a7226bc0210b0e0edc010856f0b0e151c2a287cb022a116458284d68adf22040104029879200a228ec2fb0a390b0e2ac8806811b0b0c046402980e600a20d5c54f0355150e23a8a3c8a3b02542e1451186022322282c54b14ed136612785be89af156c3ba44c18ab62a220e2c003038912d60068a8e8947152c48643fb8ab20fea23dc1d113f511de04a8714888f0254377441f8aae147220cc559106d105e2ac84d887cf0f9c2a14409855e27ca203c05504610e8e05d82a7854e0b1a0dbc28d036e0e021bdc84305c10ca6157855506420ca4178801b0446233a084c6390c260dec1be828d050a04221bbc3a303e20dda1e2c20f12690e5e0d980bf078a20621c8c391072e133a1ffc24f02fe05e403281590d510fc62bd8a38811302242bc8010878b17a409c43a385a602cc03642e58d1a0b921cac05502990dde1d38a2109ad0cbe23b8580840b0834349410b84120814106866a816305643df89ed0162019c29b8419011100862b3847d0042160435e8677097a0ddc48a40238b761602010c47d0ace161c1b7841b00460f14035802106420ca4197801b0562042c386855505e20fc42c087070d7a06ec4d3410b82160704428410b88fa0e52010c47d0ace161c1b7841b00460f1403583ff0d9e1c5c4ef85810e3a1acc35f86b90d7a1b0431c86570cee00844a5858b149e0dec4cc870d0932098c1578b050e3e1f04282810b13b60e8a1ffc56710090ff641388b487e327744d481e50ca90f1623e806b0e16070425e83958ace283c338436b90da2822160c86d05ae0b441068209056a19aa13bc03b007200f430a410b840a083400a40c58af6056c3d583188047008c03587110f2e159c062806d874e2832011c02300d61c6c1608a0500da0cbc3bb832900360adc2aa832105e2084449f87c680db27a431786c10ace01b2011c06b0216006c19480228217042c190832f04ee0a96180891684ef01ac386847d056e1554178871f04222aa2085c06b0047008c2b3847d119a0dac359406d934a1f1a011c1c1018a0c043ec885f0c5e18c431985230a520a8415282a70d821f8c3f585e5114e163447388d504ee01b447a84a30046042a1b5c6c1134a1c7a165c5230595084e153821284ef0e541c887a511ce1c4a036c03b0dee0ff4367406b80d6005c13b806b0f9211f452e86b90cae01b43e684050fb50b26318809d90021612046c01f0e2a0274046401d88b6007206ac0d501ca1a3a0d5ca43020e1284548862e811b0bec1bd837d0dde023412f87f4821306ac0634105856a0354169406b80d60424082836a821301ac08480e908b609dc2998531121509de2d387fe821301ac08289af00d6042419782fb0bb6041422d85a70b521ffc07182678a620b24579410980d6041422d84470b4e1ffc2988779093e159c260872701c610bc238883c820b169c429401d81d2007429f814305ad007607483c5003a104c48540c78b9a16d42fb80c680d701ac08284210ec504160358797088e1ddc19787a50dee049415082fb0bb604243e284c90d9a184c30f87ed058a0b7c0828a288213111c035877708b20424087c6b3111d04262a9879705f6159c2b784bf0f8d008619785db004101b622c85530b4e158a035c06b00da0c6c3ac406d80d601b408486510d72195c479410980d61cac223876d0212154c23e83a704ce))))) (q (q (q (ReplayFast.packedGroup 6 0xc540ba823d033614342d1419780ca082c14c863d1306014411e83e509e50476123801905821d8a07ec0190eee06cc07c81bd0382006409280b30eee170c41d87350542030404a87a50f6a03f408e832106be0d84253885d0c5e02143fc85dd0f8d047612785770b0e005c51c86a700ca04742b082cc823b20ac08e819702e90b36127857714721a9c105806512aa0b3421b885d0956055c433853f063110de032820b0b9d03f600c81250166170c41d8735016a030421b87a50dee161c00b85ed094e146428e86310c6e03f43f188010cee1ccc0ed85ab0cd215fc2b586148bdb093c2bb832114b228e425484ab0d4e082c032895510ba173e14c863d00a2260c1f286ea8b8700643b18a33037b16dc00d41b3836606f20ecc577056e0d7443a8416836703e400c81b30f4a1bdc3da81c103b214b419381e883b3006c20b80f70272178c3f188010dca0b1a0dec0f9003206cc3bb87ed0fce1ae431987a50dee1ed40e081d90fb106ce00c87631466006c2db877714461cd40d98485037916de191856d0afe0704404434580ea0a64122430b850a0a341a241df8546025435986bf0c4618e43098381058a0a342e686750bda077c0ee88150616102c0aa45918c161fb216ac0bd090a22c416a41e990160a0c44a87e7090211d40f4452d8ada0e5a26ac46508c610fa043c3a90096021a143c633050d12de1918939100627821cfc8b10ce10a96157889b12150a0e444880f101503e607c84c705050a1e35c81d88507109c391421986fa18bc31887f910022c0c25b40f9884e006407c874d05061cf404a87490e8a1b5c16c8751097e0a1c3a783b50a861a2455f850109f60ea41d283c30c9a17fc3d3843b03ee1fa410c80fb13450a1e3a884bf160a156422a840f10a628dc2278a970b2e0464076864f0cd50a0e2e182af01de0b4c00d81f10ada13ac3a841f3851221c446b86310a4615ac3f18801058e030414140f981f21cfc0f982870ea90a0e558857f0b0a148c2408282850f1cfc43882890c62235c3f1852310250a0e32682c7016a18020f9c0190a5a0a2452388d681f3070400c85f301f21d3439e828306fa1464318810103e61d3a141c0f90be61cf43a487450dae07f605286310fc620043f68733156215fc2c280c1016a07e60fb856b09021fa2052c32d065602040ec86bf0c261fb439980c1014907ce3f188010fda1fbc2c241d9920e02044da40f98be60704152837d0c5e18c43fc87e3100207cc07c81d9073e1d9207cc6310fc603e40ecc2a1102503e622a8587002e103c1dc863110022ac431787f90b2219fc3af875b0b0a2c0c2bf8471090211d426a851f14fa0ccc1e180f9074207640fe85b683e707041be862f0ff2164431887e300321ed43d2876308ee247c0fc80fd03e60a1c14185ce854b161c00b81c106420c8c00d857710e218d431b82890ca619dc15245f3803217cc0e0837d0c622004296863b8fca006a2f9c3230baf14b400d41f98382241c31887e31002247c3f68ab103e607e405a857f0ad61fa424088328b9f247c0fc86748adf07ec27541d389f2074a297c3810c621f8c409452d8562265406688ff13f902fe05f87ec8a330df43fd847689df07fc2eb444d81d60364347442382fa02440bc43ef849e1b7451c831714c60c643548239047a266c0ab806501060a6453983e107ca1e840b78050859b1054254844c80a301441058034803300041b782cd003224142528a3107de1d4c39d8289136101b6211851f00d9135631786310ff2200425bc6e505c10836106837c859b0b3400c44a783821f62244c2a105461daa237c54f0a051146026804b0bb9109e4388635077b194c4c84087810e0ef21ecc35d05e1006600c81c108fa21021cfc6e5121d0e5e404857e85ff121c197842485ab19c425b42798976013413c42a58a2612ec27c863a84f319b425341e189de09e428641d787ae00442b7408b83ae114200cc0010116006415287688117022c2b281e0859b0494222408b854a0494222847d0382022c0dec56d0045022e00d847d0382022c2ac8321059a12642d181bd10650b3623e8a4d013a19c2130c31f015e105a12cc07511562c2c3fb420d916218c20f4c6b90849079619787e8837b006419082890e7a17cc4b4850c811700640de832d06560dbc09285d303c20a943af86db0eb6070423e84bd0cf619c431c8801090e022a0f0c1c108fa008a0dec2a50ea9022e2b58569011502de05b884303c2173a05fc1010c15006600c85650a720dda045c84b084a06f200cc08b00360c8c1908019055e000400b82f1105a006c2b680bf13ba26a405980a9005e0794536869e817f20b420d8125023228bc4168119000205941578971002e193c1cf80bf041a285200cc325064615b42528773038211f42c086bf0c720e04144873f00321c9c10482d48117022c0e089d90ce2200452e416d88de215205fc0eb142e25c41cf408b83820c8400081250116091c12c82ff094a05b405f8489104105b6158897102da0c6418b8a99059a02ac0f4827507a600bc4d4416d8a5a15dc2bc857b02da1c143be873b0aba036432780eb078d096612c82890115078628c81e105c507f60fe84d482db15dc4ee877c81170004092808b146611143a9408b8d9a05b4318808b04c20e020b6c0bf1595022e3668019891202fc00c83810c62) (ReplayFast.packedGroup 6 0x19c1fe86f101890cbe5588487065e2a52192c79b063f00040fc87ce862b0aac3e3430b8ae2213a16fc2b10f450a9e3e5898f11d901de03b84c7054d0b762b685670f1a0d343e740778e3e218c43680770d390b562ab859a859b03c416b42a78e72265452d82a685970e341c483510f6d0aae23e83a7143a1612153c86d0d390a9615c821d080e0b0a147c10d0576272c16142878612207c2bf402180ca008213cc0170b4a167213bc0fd02f509be2ba85730d8d09962bd85790d8d097e38c877a841b000400b41fd800200e43e741f98e3e049e2228038803f025415087ed003e049c4f541e989de144205ac0b5054d07961d181e483bf025420a8449095201aa0ecc38d070e07441a5402b81c607340154013881a102c4dc84ce80230ad406e890a80130f5c009800900220e641ce842c837b006401c87c910a61f3200fc01f0ce906ce21d85f90a4e171a0d6c4590bde14fc42241978ae227da0c8c115082d05a6190837a827701340df813a8187040432e846f132e244c22140b788fa15242b3849f080a05a408086610d5e0cfc19e81bf0cce197c2e6861f0fd6248c06180b682471fac4008988824315dc18b81e10b3504761278708823715641ec411989f6130a07ec5c9047229d204ec09d0eb207c4059879b01f313ac30782ca814b115453e409d81ba2842045c21d0969016e091814880a30ef435d403b832211da01cc09d00b6014400d81c10072030405a80bd0a5a15b40e080fd012a0a8c07c8325064e022c01d80a481fb27643d78670807700ec01f803d13461bfa07cc9d30d6615fa052c1c10ada06b2045c6fb0f721ea43e584eb0d1a255a01cc1c10ada0a8c04a889510160a0c49986090c221f9c24084750072274c33b86330d7227644eb842480a3027402d80fd00a2161c00b8853160a28dc2cb864f0932115441c8119081e006c07c836f024a15b404581c1107e11c424283cf0d25022e2c3801710a62c1451b85970c9e115420783b9066611c414180b301162bca02dc0fd00a2161c00b80f9024a15dc15b835d06b2105c327805b015e0c7c11e850d118e06944ba84ac80b7161c00b835d0c9e103c1fd89690995014604e811b00a2006c24485b70ede1b7c3b98a470ef2070408e852d017a030405a8325064e06b2028c09d00a20c1408d85870382016c05e80c1016a1cb436987310e6e1c9c15081010a32029431887e310020b14558857f03f21612058c53f0a76253a02dc05b0dbe1dcc3938779090a0b54106883309420c2a028c5770236027407e80f906de049412781210162065c001820b00ca25540d98051001208f412882990de2122c0414051841601944aa80030756123c028843302fe1ac4041419783821ab434f838f0c5a00dc0cb40b1857e02c20d9c48d1401065e08081fd0a31065600b856282cf019401a87b3047a0942090c0ed0241016e0e082a10b221fb4499803b02021f9c02d87b90f520a1a090c1c10166036c34f80bf0d5904760e08095058e18243f387f90c6627bc3ec89d706461dbc3b981e8823704942ed80fc813b03f42c3801701f20064092809d02362444090801b023a15b40e0819502ce2bba0cac321072d059e2b684fd0b0e005c0e0857f0d7a11cc33b84f9097a12ec23884990b46167c2b08896827b14e42d1411d823a0a3c07880dd1541048609281d88237161c00b8455081e214c1dc8b05146e20e424c85930b2e046432782a50d520f3c1a084710e4a251c08d8ae4813b03f407c809d0242006c0ca81970032082414780b305a60a7c0e0856d03660c8c1be862f0c6e1fe43118677121e0c2439b81670979048604e80b301fa03e40928a33032a2bbc36e8577049e046c1b086f102420a64030813d04a2082c3b886a8827b08f418788a30845027607e858701f2006404e813d064203e40928a3306be0d843aa86db0ebe1b7404180850bb61d94080854f03820de409c85e10bce1fe432e85030ca6243c3ea82dd0556097c2da85fd0436136c287409d81fa161c07c8019013a04f600d8195032e0a3c09e4153890a12f209ec1c10ada20740d98323055209dc1be862f0c6618dc3fc86230bca19dc487833505be0c24183813d13b21cdc132815304f106ce2638726832f1d543b283230552070449b4195824a176a04ec0fd01f215dc5198755032e1d9408d872514a2121404e85e282371b741278a39023606cc1f786d907fe082c032895502fa0c440ca8250832f28cc22a840f0aee065c561843107c606cc24a84a9066106ce36e824f1472228c1e9823d0416019418a825112aa055c542419788aa04942078587002e16fa08dc24f147226aa07ec1b301fa0064059812501f204743b1883b0182161c00b8125003203e408e87630e6a065c08d801a835b077c2bf411b854615b40e0852d064a0c9c0d6408b80ca161c00b81bd068a022c03e811b048a089c17741bd857625fa0d6c0190f4a1bdc3da857f11ae1afc146861310f5065e2bb82b706ba0d640ec824f15e2298c4a18a39086e1a9a08ec209142903f60d980b300321e9437b80f9024a1ddc07e87c504de040408e883b018202d41508735032e006c2b6832304fa185c30e87e30c4a19943998307061207740de81ad09aa16b20dec3230a59065e0e0824f0aee00643e2811d0202161c00b8519064228e4353820b00ca25540cb885d02ae)) (q (ReplayFast.packedGroup 6 0x7e06280770ece0084238801f0e7202f40da88b107d9007e03b8767122e1f1c42987cb004211c43d686ff091e123400f87510b0a1afc08b86130f9e005c137816f15da148c435401f80ee1d9c0108471012a1ef43d687010dfe1d843bd82a102022ba435986bf0d7a1fe430985c10cee09f417182c5027612f4259819304d2007a010c0210f1a15b42bf80bf0f3601dc3b3806900da1c7c0478917079a043c3d687010dfe131c48a87390502045c3cf87ce817f01b418f402180da1c7c04780c500d201b438f80770ece023c48b83cd00421ce424280bd036a02fa010c06900da023c087871f00ee1d9c48b87c70042067e3a880770ece06760fd81b280431c0401081c7039e1d2c1a583868247093c3808332821f01b438f80770ece043c2d287cf00d2023c48b83cd0ace1eb437f857f022f159c35986c1143e1af433b849f082212ec2408475037e06bc4e1410f80da0c92062c1fd0f35023603e825880db01dc3b380c50f36043c3bd82fb000201b43e3806908b610d41d0881b15860f3404a87bd0f5a1bfc02d8049078218fc32486410c861fe432e86390c26200434d87d50102252439987ed156201bc04686950a0e26d4289410f80da1f1c034845b018a1e6c21780770ece0254035853f06820b0c09c88ad0e71031603687c700d2116c2178531080614fc1e680770ece025454587cf018a043c064c49f0cba1b0421f84c901ee0c8417940c580d201b43e3845b15161f3c21a83a110362b0c02d804907822ae4320406d81921dec2aa8069018a11f4380806d0f9610144ef87cf0b4a0d4c468866314160adc2b6878c8193031423e80770ece1c0408b87390192048c338819d0ea202ac2b6856710a21e343e781a90b4a02920cec47d00ee1d9c15081170e7203245308b06822f03140e680770ece01a4150847d0e0205e40a781170642067c16e87b70b0213a435986bf0d7a18a42d286c10cee0c243e78aaf0f1a1f2c1a4845912ed045e06281cd00d21c041c2811709da051c3e7845914f105be03b88130ecd031603b8767012a1ef43d686ff0f3601ac0b7819d0ef611f410981f30e7207e4065825f0fce186439981e5059201a403b8767012a1ef43d686ff0102290c4a4808d070216d419181a90c0203143c641e580ee1d9c37f87ad0f7a097c3f387330c32032c23e809503ca1afc35e86390cee290c046837509790796146825f0fce1ccc30c8ab1090e26d40f281db088d097e31986b914860bfc19741f994c21fb20f9c0c914c217aa0cec0770ece1e6c23e816f033a1ce4064839f02a506760ce8add00ee1d9c3cd816f08fa084c04a806b00d21ef43d687010dfe29741ad86b30d7e1af43c686230c2619dc151856d0506230c42880cb04b906763cd847d033a05bc03488330352053422c87cb080a297435c86570fb5067603b8767012a04e4035418d88fa222209cc05502720aec161416f95ea1e6a062c0c502fd054e0dd815282731564380805300aa1a742d0864e822f05e41c2819d0f6d01b6380855b022a11ec441887d09a2045c0a280530d3901a603487c700da1c7c047812180ee245c3b340af82de03f2052c38d07120a6c1a5406d814a0a9c03487c7016601b2052c0690f8e029403b876708fa02cc05585230a422b6c32d893c815711f40918671096612645828a6d11661f2c4c7840308b21122054c0d301be1832052c0690f8e1ef43d686ff0e3e00643cd85a50f9e11f424e4069814a1f2c2078455131e01dc3b380690f1a0a8c05980a90f3602ac04782c70fce1ae405785a510b216fa057c7cf0ae215fa055c0690f1a02a43cd80e315161ce43e789390d661b043e58455131e01dc3b3809510f22c143bd882309320c2a054c7cb08aa263c05980770ece00043e781f901c61ce405482fb0ffe1dec58284c0815301dc3b3880b0fce18cc4f0887906461dea052c0690f1a02cc03b87670ada15fc35f86bd0c2619dc405808f01c61ce4242834108221e6c54587ce811f1c7c03b80a480d3023c38f807700d2029609a84450f9d01a6055877b00ee1d9c0348751011e1c7c3de87ad0dfe07cc3cd8555031a02a45128347056e048434e80ed006223640528275015e24ba090c555068e193a055c0770ece01a43a8808f0e3e02cc3de87ad0dfe0bf43f681f301561f9c3cd87390d7203b406d888f0afe1a743e7801705ba0af42d28120815723841bf408f81ce035c34e80e300d202cc03b8767011e1dec15e8095043a046c512806a811f01dc3b382a10ea201dc3b3873906fe1afc3098b0680d301dc3b3809506521ce409c80ab0d3a03cc11d825f08b61c643bd82fb05421e6c5458297040625443e780690122023c32886c31022052c3598211064203dc3fc82e684bf0ca439c8077027202ac07984850d3a02cc03b87670b0a1afc30987ed04bd04e619487390166039c018871f036a01dc3b38701090a02943e58335017e04d417e87cf0ef616942bb82da817f01dc3b388b1017e178c3bd8139068e0adc2aa88ea866b01dc19a40ab80ee035c38f80ab066b1e6c3ae81fc81570ca439c80d70e3e02a405582bf01661e4c3e78077026a1d9c32886bf0c261fb43bd8347110d0ca607680db0c190086127817900420ca2199c06100ca019c1a5869d04ca28e212bc5c901fa08e40b882568663103c22b842e818b1d44380806500c2) (q (ReplayFast.packedGroup 6 0x1de001834e80e3000c2d0406d80061bc2023c0030d6d011600186628087000c449404180060d2a015c003010500963c381151251008600183df07d201940ab81730e96112c12d87df04720c4c18880290105003609280010d1e111400080390d1d002e3e1844e8007002c001800d004a005403686ab004202a43478017147d0086006800b0006009400f802105b201ec03c8071008e00ac2c384ff153e1a7c496811f10b900ae006800b0006009400a806d0d56007c01580ab008a1a7a015c00d0006002c347802b00e201ec03c885d023e007a015c00d0006002c038807b00f221741d3802508ba11142b0801500da1aac00f84bf0042153401584f9083e01dc1eb801b0ae60aa416a832111f62afc33e84db1475009600680030016007c25f80210a9a01ec03c80710082116422d85610abe1a7c42e8a9f076a0e9c03f8405004a1a3a020c00d0006002c00f807b00f201c40208043029606a4054868f14aa023c552885c81530034001800b003e01e402380430b0e2a7c054869e8157011c02184550b1502a62a98606808b0494006800300162a7c1da868f088a1694022402b801a000c005802b0d5601b4368801f011e2b34353408f80f201c4020804308b622640ea406d801a000c00580010d1e008416c806b894a00e2015c0a90dfa003403685f700561694222801f076a011600f80210a9e011402080c30cfa1a5c03588c0805700ac382406d8792023c0368700811f023c054c0a901561b4422c8a54815702a42d2800d0016000c42986a7003e23ec010800d0006002c05485a500f60f2c28680770f060aa400f854d0aa6214c35383a7024a111437686f30cfa1a143fc864707821144190859b0aca1a0a054c00d0006002c1e48079008e1c142578a37003e299c353408f879201e425686fd001a000c0058a8b0d4e161c03f8279069a1e0c202847d0ada282a03fc4050aca175203bc34d0aee0b52036c70500f2011c02184af153e061437e40218dc21554010402b953e1c02012c94505ee29fa010c02b004a1bf437486e10086011417783530e0a0c84010856d114e1ebc362402b801a000c00580010d1e00ac2fb836f004a1b840228847055e2bac01c402b804215b401586bb0ca6007c022804109d601ae0f8823105021452015c07b00f201c4020800d0006010c0058939031a1a4c44c885c804b1b840238045001a000c005802b0d4e0094355801900d500963708047008a0094035c1ad0da1009601286e1008a010c03582ef06a604d4382406b801a002c001802b0d4e008401286dd012a1b840238045008622fc30486c105ea0bbc29f832106a6114c3828499129500ae023804308aa20e2012c6e10006102457840218dc201ec03c8071008a00340018043001622e415b84190e0a008417c834700021aaa010c5550dc1007e00f808f062a2c14015801f00ee1d9c012877b05f61e6c545845b00421f2c4c78069946e20e4089888c8057007c03b8767004a1dec17d879b15161f3c2b3802108e213da012c02508b61f1c0108471005619c41d3895a805701dc3b3802b012a01ac3cd8021004a116c24981650f8e11643e58405003e11c43d686ff10a212cc1b981b1093601a41ae878d054622242b686b301561a9431180cb01760c1c18481e30b5901a6012802108e212cc24c802b00ee1d9c04a806b0aaa15844b7402b8042009422d849708b21f2c238895d005619c4259841109321f3c1a985a5071609cc2cf402b8042009422d84930aaa11c4400888904821e32012c2d9024a007c3de87ad062a01a41b7802500560c0c33887390c42200423c4069803e00842388af90f3500ae03b8767012a155418a88790f96158c2d2807f00561f3c337853f08060322012cb05004211c4545874100da1f3a00fc02108e201a43c6856d003e1c7c054845b08b21f1c01287ca815301dc3b3802108e201a43c688890d721afc30982a311861a0414180b30ada007c38f80bf099a2c243e382670042007c38f80770ece11c4034878d050602cc44486bf0c26230c15186b90d76194c28784f90d7a19dc321856d015210a42dd814d035212f2054c01f0e3e01dc3b3802108e202543978431081e1f2c20880bd0f9e012405440bf816601dc3b3802108e2025435284cf080610741d084310f8d02f625983bf078210e426686a480d301a40cf407f88b600842468a8b00fe2af40d284ae80ff00842388a8b0f9e2c1451b806d88221f2a034c06d00ee1d9c04a801f0e3e01a403585770f36008423887bd0f5a1c0437f813900a601543bd86f10b0a1f7435f807f051a0a1431c86130e72290c063407f849e151a036c06900ee1d9c04a801f0e3e01ac2bb879b004211c42c286bf0d761af431c86130ca619dc040820d00da07fc3ee850f050a13e403f82c7016602a625e84b3035212640a685610b3101fe2bb80770ece1ef43d686ff05421e9c3bd85b506ba0644463818108ce2272036c07703661d9a034c0770ece007c38f806900da07c40d9406d852e0084380825b00da094c1f584950472099423584d111a6204433c8407069501a600f871f00420fa4034806d109213ca036c297039a01fc05481230b1901a601083e90e020934105820309e6057434e80891091007e06281210f8e007c01084710b4a1f3c46686bd0cee00842388b050966104424c8a370f95) (ReplayFast.packedGroup 6 0xc3cc8a150e8e1d92022c025018a001415d810d049a034c4488063079205841d880d710b500b601280c50ab21d3c01682bb049a0904161829900c6088c0224063800a0eba022c3cb07ca018c125402d8e9e00940628077006602a4016823111f2095c03881d4805b1d3c0628077004a00b40188083008a1cdc09d81c5029a0a6404c83dd08b60eb2022c0c502ca01cc2bb835d056e0c5c18c816d008901ce00f802507421e2c02fc4bf0ada2422012c0c500061e6400f802505860abc15d82b90eca01dc34f87470e9e082c041802b038a044439b82290f8a26dc0444025803e000c3cc80250e9e017c340869b1321017e43f88fb0eca1f144db81ee804b015403980030f32022c07e820b00be00d4072802512e608b43b240fd818a156400187990d3e090411180d30e6e03f411481050ec903f634f87c5136e00941c840d3818a25cc14740c580061e6400087cc81131a7c012858e80ef014c02a80770d3d020e1488a40808b0784022407785720b0a022c5590b46231c2b988e28007000c1118a250036000c0f88367003d0026041808f00f21254004402581ae039c34f4003804a000c0448140804b16942b080450422087410f8077004a048406280d3003e03f40fa873b090a161435987fd094503f62b080450422087410f8077004a0484062826501a7007c4b985a50e6e1f342428aa8818b04540f280c480ef04840e881c9028d01160ec823100aa01dc01285550089032e1bf8734804b0094065823102820bac174838b0ac2052a065c533044e032a012c533004a0894065402582820aec15c8053004a0964347402585760ae4029801f153e1a7c22c80248177104c03f40af8aee034c51c806d06be0d840e5880c8127093c04940ab8e1e1c1c08e83b681130a54090407b880220c4349820f0599019e097875480830a144d9402f93221a6433f819e8043093c01083cb07aa08f4044868f00ca082c03d40218042083402080af005e15742bd815b02ba018403280bb03c500be127806702f605640ab868f005e112c013825b04720f8404c802a8083008412784d901fa05c40ac80ab04161a3a010c02107d205fc2ae40218042281c020829704a5008601080fd05e61f24238824f03e205bc020834700c21df40ba80b3089a00bc3b4868f01a61c8456c8a61123500860ad80210ab905be124816f07090086127815900421a3a179c48f091a1572129c24f11ca096c1298065047a1a3c1f8855c818b156c03b895f018907e615587c9106221b457182cd0d1d07d606f80d30d1d01ae03587c903cf159c11a801e80d70bcc3cb855100d6079c3c4406b80d61d3417987970aa207e437b87a50fca11cc48a86b30d72098c140828b0cba1a0400f88c1097e13ec0fa84cf074a0bd43e288c50e36131c087873485eb12fc009887304ed0bce00087c9024e108438d41a186ae045a0bcc3410e69030e51880c280d701ac3cb840102f21a9c10789a90eee068406187c8834328cc3c4856d111e0cdc35986c1134a007a0bcc2b50fc1054e43088630d4d01ae0bc8a330f1215b42bf86bd0cee068403582090e362b3c0a941a19446054e0a9873482ff0f241ea84f282f300043e4409784ae0d842d181a10631024e493817880530c4c11c86eb061e00ac04b8093005200d41f2825a82f3093c0bc817f02b2264a177c3311036016a137c6770971012e1da86470cca299422084430096103425085af01e502de13780b6802709bc00942e784de1fa2084c26f0211031e13780c6846f09bc11b42e384de181212ec26f04b90b7e137842485bb09bc35142db84de19d2068c26f01a10b5613789b4859709bc4c0416b84de05aa164c26f10950b1613785b2854f09bc325429b84de0f0a149c26f0b9901be137806e850f09bc2e5427d84de1932079c26f0b6903660b280f28033006406c80eb11e10066070801901d60364436801484df09bc28b83f708e509ee233846d085904ae20786c8816f04ac05b42798ada0a1a137c26f003d079e2d281e684ef152c21e408d86c6023213ac54506d5049e092812684e7161c13c41978a92065a138c549061509be1fb83f304d312fc3444267890212f2132ca9f003d097e07883c480f701ec12840ab838e02f40558a6a8493092403d42598b4a0d4c1c5422184f6088212bc299052200aa0a0c121043e050443e424d821a105a125c8e304a9090615d88e883a307441ca4213870e0744023420d80f602ac125815702b907f6029814c83cf233c1a682df0aee079a0fcc5650ada006c467834d05be079e1c3859b03ce09244a941f3806629a20f2c0550295078e020831883b30e0c08b81d582220bba0e2c1c50393044401541ad897e007a0cfc87f003d00e618080388323005c3ff418d809a0efa0c2c55308aa2c1441c41398aaa0902052c0a502720724055415f801e08ec127815e82e7091c27a400380060b2a057c003015d029600180a482df000c12b415d800609da07ec00301f904ee00186b48067000c01941398006076209ac0030bd104a600182708247000c57f41218006134208fc0031135045e00187b6821f000c3cf40cb80061e02064c0030c89031600187948187000c09440bf800613b205ec0030b9102ee00187aa8157000c3a540a980060e62047c00307a1020e00183d280ff000c1ce407b80060a4a03cc003078d)))) (q (q (ReplayFast.packedGroup 6 0x2a2083c1f703fe180a01dc193007503f6200808281931454131850e817f15dc1a6827280130024041408f8aa6005c000879880470234383856d0376008a046c31b0e2100261238401011a20c4085883108360b5c0668008811b1004249899513a2023203cc079011e1252004c0f108560022046c079011e1242034c4a1030e12ea023c4810af900b6016806908aa011c4294069806226bc3b4403180d21c2c155876308b600c2039c5a510b21762034c07314aa01a203ec577069a166a039c01f00fa0a0425f82ab0ec611543b283b50a96023430e869109ba137c27c876500d21694092875b0db611140398755020202fc0d4838b06420d3417082a90ead02fe080836d010e02f424c84a10b3e05a414940bd93c612ea039c5a504b224c4039408d8eca01a42d281250aa21d6c36d844501221d540468a2d04b224c44f2807281230ed4323818d0a96186c0808215042e012a038c54b076a046426f807080fb145403485a5003e12fc3ad86db0d2e1a6c32e87fd0c860aac3b188530eca29941da854b094601341dd811909ba09ac1d2807190e6052a034c1270eb1018e55882c8808f00c4385804700fa1d62023c36f024e169a018c04700c600c43ac40638006011e03180470eaa1d6c03485a50eb2024424c801f097e153403887570ada017c154832308e624542bf84eb07520e9403b84fb05121acc14d86230bf60c1c0ee820080e3007c25f82ab0ec601c433886990a2a26441408083017a1c94071812909a616ec0a18166817b1214417407185561d8c33f8801099e0e842c28471090a01c421a409180c601a42d287590aa20aac3b180470eaa007c58284bf0a9a28dc3b283b50d120d0455f84f90e4a0e842d180e30e5d018e0ca88c5135d011e19080470eb2018c03ec5a500d31da42b382ab0ec601a400f407181c61c92034c8af150e019e34b8553081e0eca031c563118a007c00b8765097e159c1da82e504e9011e00080170ed21d543ad86db0ac6165c1558763003e2c1425f854d146e1d941da83410a862afc39283a1074a038c2188435080611c450984a101f9009e4a481070c5d004e2b6857f0d76194c457856d004e13ac25f857f0d6605743b48095054607dc40a80170e0615fc35c8681097e133c1d387c9160a100c1d084c70e4211cc22d84fb085a004c03487cc804f12fc2b68165004e025415187e506ce1acc35c86bb03ee1ff440a86810ca611fc26783a1074e22bc3e48b0508e613ec00987cd030a28dc22a81a504f612ba013c0630122020c14b836703e2009c2b6876913821da42a284ff0ffa1b04480898d00ce0ce450f833b025e084400186f8804f05740238005000e009c00f40678ed2065c0334027817e0324013806301060a5c032820b0ba229ca031c56d046a15b40384027817e03242b683050a16009c041824300c601c62b7876880c7018c452807106420a04108838504fe02f2013c29700ca082c539824504a205fc279807d11c60fa40b18231004e05f2064c1e70d1d02fe2d280bf021d011e0ae80470b4a04340fc404794be032400f8321008e018c0fc415d812205340acc86d02b10536155873481231c943f286b90d0202440cf80828123024414b810d0e7616942228213029904363f286bb0ca60432048c7e50d76194c35f86130d66188c2b682a3033a230c04181f101221cec086c10d0a1d024614b85a5029a0e1c1908047060e02441194159906208141668692829b0e240d0838c82970ed413b8443081603fc16441418362070c149413d85161452097c085039e0a741c989c50709048600381f2823b1214442411b8a4a004a084c4e509c5041e3fe87f90fae085c195897c818f184c31c8109036e252419680c6809f143c13183bf0b72013c2e28287020e26b208ac4cf13fe12fc28341118ad215ac13e4105855a2a4a044c01f07ea0bc2041c089020a020c2d281e70ea5043627f801e8107020c3a1808905561d34429801f0fe21d4c05f810f098e1c8a041c08301110416041874281131c2400f810d0ea6022408285610e860aac3a681110a2e14842b4811b05561d3425f8a97081e1d3c1da8abf07420e9408a411b8e86038c1a08722822b1d1436b8431086a103c238874f0fba0ed4020828d10e6284a088c2ab0e9a12fc3a286d70afe13ac23989150d1a1afc35c86bd03e2140427d82810c7217d43408677099e0e841d483a5151a1cf40888431086a103c238874f10e612ca088c6d70166035c07180e70cd61c8c15281bb090a1cfc0b582fb06f9043600f8b0509fe15143f8855308b20aac2b3874d15361622082c5a5011103f62c287dd0d660a343fe828502320b22069c3b50082031634484fb10e502262a887ff05561d32041c001024e1d4a03bc0770612118423286a480ef189c311852b0d66117c2c1407386a6146a038ca4b111d018e45087e4808b1564038813d058500c601686db0eb6009400f845b0002152c3b484bf076a010455f83410d120e841d2872509f6038c21a843108e214fc2018a1305860214439402d85561d8a012c02508b20094018802d008a00942ad8199160a211420a8925095d01160168025022a052c49480550f0e17bc10f802b034e00c6582896a805b009422c86f50a7e22a2012c0c5004a00b415c821d02361e2c00f83a100bd00b60128045015200c4019801f005a) (ReplayFast.packedGroup 6 0xc8c0d9877703fe07dc00f8037004900a600080030aa20c84041826d0f4a1bdc2d18499010e11d42408485001600a402780888053120423a826d0642000400187a50dee00a4044c01b0ada0c9c34682c909f6007a043c5850fba1af41ba826e805311c4242800b12c602bc0ba8319124e1a9c18b809302ae05c40144083850224543ee85650ada121400d800b009e020a03fc001000601f438d84f90083143c23986990a3e15b433f88010036236c26780cb015e05d40f883a10d4e249c029804080fb0004093800280f702542b682a313a501e6522857e80e714e4495405d891a002a027c2bf057a013c29f82ab01521a9c493845b0861013e039804f0ac2037c039801300ba0afc15b85390a6616740298145118a295a02ec06d061a0172039c13b00f2073403980df0a7e01f4155807b0f2d01f615b82b1005a01cc0d4886f01be14fc03e82fb00f61dda03ec289053e14ba03dc45b0f7501ce09d823f00e614e429e84f102e601e6032816102fd01ce09d8509002501a6077800a809f037c0fe403b953e023a009c1e700071c0c0fc8769012a000c00b801305fa1c8415587c9003e116c58281ad004e1f34207844f146e044c25783c908d204aa013c3b5157e0e841d480230b0a1f7435986b90d7619743218653009d008e2388485086a0086071800a8027007c00182ab0f92004c22d872108aa1f3408081f90ed202543d88703076a024430d836d0c3a1a4435e8611042a085c08c85430fda02d406082db05ce15fc01d84810a42284a009c0210e42004c0e0836f000607e43b487b10e06169c0de801f02020ed4048861b0356009c043836d0c22085416d401380421c840fc87690f3a007c263819d0026008a010c2ab0f92005c0fc876900060a8404a87b10e061ffc00f84bf0b4e1f4c0d980130f1e008400584850b0a1acc35f86b90c261a043f684cf016602e41d28a9709de100c088881480cf031c35f404180ca00d200eca4301e5000e02080030f3a07e43b4877d012a1ec438180670b4e246400f88530e421f3448281c1016a00741da81e90d1619c42a1811904ce09f2033c0670e42000c365877c80cf000c3ce81f90fce1ae455d86330c2219dc3d88703120a07042d389e9120e099c0de806905bd010615587c88007007c3be80030e4207e42638013001604e43c74037876a12fc3f2856d00be1acc1d287fd102a046416540338a52148445d82c68063076c173400b803e002c39580010e7605340198159006100ce005872b0002005c0a6873b024e1c1c22d84bf0e8e0104019805f099e1ca434085770d721a6c55d858515622ad428a88bd0a1e03244b38471050213e40c0881b006e019c00380e700a60484085886902920bbc176889c80cf05ec0b486928083002c39580010e76049c383814302c21a4c05d80d709a500ce1d283a10e8e025425f8033006e16143ee86bf0d7a0a343098677008210b454b80b301ae039c03c82a50e4e0bec3f640418e5a1b4c207873701a612ca01bc0950e5a1b4c238847514fa10d4216873701ce02ec1da8041054a1a2439384fb05f60a9c16e81ab051a0a4a019c281030a089c11787dd122a1964238856d01ae039c216872901621a4a005c15d0e520aac39a80330e4e000c2aa801f068e0adc005873b14560222005cb050aaa1694005807d03c20982019c2ab0e6a057439480330e76005c2d280bf1516007c429807d09321c1c25f81d30e6d00ce15587350ace00cc38389c7003e16a403388ae80670b641558735024a09942ed873680471e3c010873a803b1f8c05a87e3100207a400cc57f156a044200ac0250ef100362b6839704f227d40a0400b88aa01ca004c00900160aac035400b8012002c155817d0eed002e0cb800b05820024006808d025e005438d8019033e1c1a00ac00b001a023400482c101c20aac0bc400d801a002c16080b30012169407e8655002a054c06a88630ae20e6c03f8693111629b4359869f0d82154c22c897904e1005607e8009002a1c6c39082b50ace0dda006c00b0582002407282ab0e35002e15580090582003400580eb098e1cd2006c2b502dd002e09282d90582002407a80fd0f0a0e3c01b839b00fe00642d2868f016e1a7c2a985610015002616080dd01e2003447880c3021e043420d801b0046002416780cd1062007416b807b0a7e03c426b81b5026a1a3c20484550ae212142a4833710ae127c34f402385660b3a006c00103f2008c15982b5003a003409482cc8047002401180e908b6066440d80330869008e000801711fe047c0d0819300360dbc09389610045064e2bb85410a6e064c0af80ba834315d4412411f858214d4000801701fa047a006c00d0029067e22284b6833303a41694197821a006a097c00103f100ce0978032812f0f941f4842c8107025c04140218042020a049c093010500a60148082815f02bc04140c38186020a03dc07b0105054e0a98082814b0294041419384be020a0afc15f0105061e1238ade830b095c041408b8116020a0bfc955010502c6058808282fb28c4041417b87ce020a0bac24f010505be3f0808282db2544041416b92d2020a030c06101050196032808282d308ec0414167852e020a0b1c2550105058610580828287080c041412f840e020a094c20f0105043e1048082821b28cc041410b88ae103c53e881b079e)) (q (ReplayFast.packedGroup 6 0x1c42012c2ab00960032007c0310556003400786ab017600ec57980d7006d003e01980110eb2001c3b682a1160a12fc04a803105560034373800f009a013c2bf84eb00f21ae435d81f103f6100c340865315e6133c28a80d907420a0403b8027085a005c3cc81df1072026409f809707d60094118404f800e00cc026876d160a12fc0088759012a00c4155800d0dce15942b38017090a131c2c287dd0e221ae414080270d021e64460840f107207c42a08af3027e07b4118404d80221d643b682a1097e025401882ab001a1b9c02680790aca15b43bf802910fe067434087d10d72009c01085850f3211c4198404d88062bcc0598021009900a60b4802900fe0c7201dc0310556003435580bb010e2bca019c53f097e00c4155800d152e02b4019856d0efe0af401d86aa806700443ac84bf0a7e0aac0068031152e02cc07c81f7015a027429980070eda0a8458280950dce15fc03c891508e61ae4019828109f61a043e8811b01ce1e64355883903d61b8a026c5d30065012e0738036800f00c4155800d0aaa12fc0088759012a1e443738007152e100c2078799076a2a7c55f86890a860e841d283a909f213ec21a827d08e21e9c3528a130ada1264001877e800f0aac0068b0500221d6405980f903f6012c00380d7006e021a003c031055600342aa85630022001c355404b8556003401dc0e7012600de2638710800f155400388830c9e068c0c2808b027e03644888057146e01d4030804f02da01ca008c031003e0aac0068011097e00dc29f82b30d5603c454b403780620aac006808d006e131c0344031803e0aac00684550f320ed401880a3007500c601882ab001a116c38884550f3204c40268a64807700ec155800d08aa1e6422d8711109a0ed4023809105b22a7c01a8791009618fc32186230cba1ff428286730882110c4a6811909f204742948521081a126416280030be218ac3bf815506860c22025c03b0556003422a879908b61c4442683b50f221b9c0c680710cca012c22184c50189011e07f809a807700ec01882ab001a11543cc83b508b61c440c68a65026e01c433b826680630aac00684550f32213422d87110f221b9c02380a900610136321869b009a13e4287404d8556003422d871108aa21343cc83b50c7e1ff408c865d129a190440080a901fe024454f80350f221b9c01d82c9009a06fc2ef849900061f943bf403b8c82200455a400380820124001403181f60ed425f8abf0d120e941d484fb007618fc320865d0ffa19fc4a684e10062230201dc3b5031a2994439812d0b7a00ea054c2ab001a11543cc83b5109a140413440478556003422a8799076a011c051c501132e1a5c064409b835e128405e40478556003422d871108aa1e641da836d109a1e4437380710c8e199449d84410886148404d868b0ffa200434b804710e613ec287409b8556003422a8799076a21343c886e702320e9443940718dce0aac00684550f320ed4426845b0e221e4403840918556003422a8799076a213422d87110f221b9c3b6822b0202186c048836d042e01c634886bd0d421a1408c84bf0a2a133c55d83a500e221cc164865d035e19bc25d4027824a009a04cc1650929002e0e3800a80c30184005409381da002a047c1cf001502260e6800a810f036c0054083891e002a03fc15b001501f60ab800a80ef161c2d340738b0e0da2001c5a3000501b62ce800280cf166c00140658b3e000a031c3570005017e1aa800280ab0d34001404f8b2e000a024c35d000501162d28002808315dc001403b92ca052a01cc1fb020d00de091890a806b00ec00b401188260042014c2bd02bd004e5458012801b00343cb401d92920072000c0010072000a012c67902c500361b7800d030e00943b189910d322454400856d0bae032a012c01f0e8e003603f800d001200b404a80010006154403e871b0dee020c0148a1b003e009400d805f0ada0a8c1d484eb03ee00da014c009005a00a403e871b0f4a1bdc3bb82a105f606cc16e81f103fe07dc14280350082006c2b687e504f20e5c35f81410c2616ac04f87ec80830024016877705f6000400185510aee05d4027859a806b0bec3d286f700a900360148009005a0004001855100fa1c6c3d286f70082020c01a8597008a1ddc17d804903660b740f881ff03ee0a14027800d003605d402ac00b00ce032a006c2fb054215b413c84b7072e118c0c784b1001a027c141404f8002000c3d286f7009e014c02a86a700da026c00d85ab0ada05041cb404f844208c2022c35d008a0d9400d805501160a8c13c8341029e002c49381cb00c202640bb83df07f100d638d8009005a013c00080030aa2020c2d1849900921ddc012864f0682007c00584bf076a249c55f828f07421a9c029806502c200d2024c009005a1e9437b82fb05ba0a1414680490c2e034440081b115762ad40314049801200b417d81b303ee07fc0f882a10e36025437b8477088e03dc10882310ac2007c02484db00e6006c2ef81a90376051c0058175124d01ce25f856d04f212dc01b807703162192027c00100061e9437b85650aee16542bf891500361acc35f82a304f21fe431187fd0c26013c3bb82fb08ee1ccc1cb80a303fe0972027c01f004a16c40394029801200b404a807d0e36000400186f700fe010401485650aee245400d83710546) (q (ReplayFast.packedGroup 5 0x60028485000600041b7802d000e1b3c2c286bb0d7a194c33b81b9096603243ee84bd03120b8a003c2ab000600040038001054601142b680010006059c24285850d7a19dc35d86530d66188c00986f7122a032428784f900160e2c03281a91601002e1b78321004a0c24042815105c5001e00d80450149001600380008007007c00280030002011400384c70e261b3c1bf84850d761af432986770556004409e850f019212cc03584fb10e6214c38e4007808a001c14e8117004a002c1c44007870e0e340478024800b00040168045002e21fc34086b90c76010402a803100da0e241c3819b0085000e0008003008a0aac0c8806a800700b443f86810d720dfc0008045011221fc340869b0d7214543f28281003601541c54001800e0004001805106fd00060028007001a003c03489f900020b42007c005001a01a4091813309a500160038003005e00b2001c007004e001c004802d001a001400785d3002a006c1a08002802b1b3c3898095054615b43f28473122a1acc14283710c4609e418384e7003e12fc2758079014e00e2001c3050156000a007c34105f6007c25f845b00422a5c2078015097e0ed455f83a100462be2002c007068200240168007001a106c00287130d9e00d400d80ab0006003c38640038082005c01982b7006e075c00180831585003e0d981f7012a0a8416e8285051a006401d86b30d7e1aec3fc86390c26194c521801d058e143c149806f0bfa13bc08286950142086c08a8109097e0e9403c856b054d0016003800d001200b40d981f703fe106c04a800500361f9435987fd00f600ac01f803d1342007a002c0210052005c22d800510f2003c0014019851a0a1455d8ab500322ac416a82a705be13bc0a08103043100ee34386810c721ae45218abb156a0b7a002c01f08b612fc0028a97081e02ec029805a801b0aac0064037809201fc18c4035836607fc0fb802b812a0a8c2b687e50d661afc31186390c26060c04082c7019e028404f823680530104014400380820adc0248003005612b2019c04902d500a615e802880630154033402b80fa0c62000c0010012000415784a5084d009e0048001800200b2002c00507210096031805f005500462418059074a0f6a003c007003d003e02e88688007012400181e1062d001e00382ab001a003c0128b050021009601a87fe802300c42ec8799153e0652007c0110eb2001c3b682a1097e025401882ab001a1e44373800f004a024c54b8403081e01e43cc85690ad60ed40138689157e1c442e98501074a011c080836d0591009600887590eda12fc04a8031055600343738025152e103c3cc84c7004e) (ReplayFast.packedGroup 0 0xf8a7b0006002400084c70009))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2215107 : (runProg 6 (evenMask 217) (s2215107,get4 s2215107 0) p2215107).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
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
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h30 h36 h44 h48 h50 h56 h58 h62 h64 h84 h92 h94 h116 h122 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u112 := (R u48 Z2435 48)
  have u114 := (R u50 Z2541 50)
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u116 (R u84 Z2682 84) 116) 124)
  have u120 := (R u124 (R u116 (R u84 Z2691 84) 116) 124)
  have u54 := (R u62 (R u56 (R u50 Z2764 50) 56) 62)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2215107 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z885 u20 20),(R (R (R Z2058 u100 100) u112 112) u120 120),Z3519⟩,⟨(R u71 Z332 71),Z1182,(R u62 (R u48 Z2343 48) 62),Z3778⟩,⟨Z503,Z1406,(R u56 Z2813 56),(R Z3930 u115 115)⟩,⟨Z705,(R (R Z1632 u30 30) u64 64),(R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64),Z4051⟩⟩,⟨⟨(R u1 Z44 1),(R Z969 u115 115),(R (R Z2140 u44 44) u58 58),Z3583⟩,⟨(R u1 Z396 1),(R u57 Z1239 57),(R u48 Z2389 48),Z3831⟩,⟨Z544,Z1553,(R u57 Z2924 57),Z3959⟩,⟨(R u71 Z746 71),Z1712,Z3262,Z4083⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1072 u69 69),(R Z2194 u44 44),Z3653⟩,⟨Z454,Z1288,(R u57 (R u50 Z2493 50) 57),Z3880⟩,⟨Z577,Z1577,(R (R u121 Z2945 121) u122 122),Z4001⟩,⟨(R u48 Z777 48),(R (R (R (R u36 Z1844 36) u40 40) u44 44) u52 52),Z3339,Z4130⟩⟩,⟨⟨Z287,(R u7 Z1137 7),(R u37 Z2285 37),Z3719⟩,⟨Z478,Z1364,(R Z2618 u52 52),Z3906⟩,⟨(R Z649 u69 69),Z1595,(R u124 (R u116 Z3095 116) 124),Z4024⟩,⟨(R u1 Z827 1),(R u101 Z1934 101),Z3432,(R u1 Z827 1)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u84 Z901 84),(R u57 Z2074 57),Z3563⟩,⟨(R u7 Z339 7),(R u56 Z1197 56),(R u62 Z2348 62),Z3784⟩,⟨Z515,(R Z1470 u30 30),Z2847,Z3941⟩,⟨(R u7 Z714 7),(R (R Z1655 u92 92) u94 94),(R Z3232 u64 64),Z4056⟩⟩,⟨⟨(R u65 Z64 65),(R u116 (R u84 Z1006 84) 116),Z2148,Z3596⟩,⟨(R u65 Z415 65),(R u57 Z1248 57),Z2420,Z3837⟩,⟨Z548,Z1557,(R u57 Z2928 57),Z3964⟩,⟨Z758,(R u50 (R u36 Z1728 36) 50),Z3317,Z4087⟩⟩,⟨⟨Z141,Z1103,Z2217,Z3660⟩,⟨Z459,(R Z1312 u58 58),(R u121 Z2532 121),Z3884⟩,⟨(R Z596 u92 92),Z1581,(R u57 Z3012 57),Z4006⟩,⟨Z790,(R u101 Z1891 101),Z3373,Z4139⟩⟩,⟨⟨(R Z295 u69 69),(R u7 Z1146 7),(R u101 Z2307 101),Z3752⟩,⟨Z482,Z1378,(R u101 Z2736 101),Z3910⟩,⟨Z665,Z1603,(R u62 (R u57 Z3110 57) 62),Z4033⟩,⟨(R u65 Z849 65),(R u101 Z1939 101),Z3437,(R u65 Z849 65)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z917,(R u121 Z2096 121),Z3569⟩,⟨(R u71 Z362 71),(R u84 Z1209 84),(R (R Z2376 u112 112) u126 126),Z3791⟩,⟨Z525,Z1490,(R (R u56 (R (R Z2881 u52 52) u54 54) 56) u64 64),Z3945⟩,⟨(R u7 Z723 7),(R u37 (R u1 Z1666 1) 37),(R Z3236 u64 64),Z4065⟩⟩,⟨⟨(R u65 Z70 65),(R (R u84 Z1017 84) u92 92),(R Z2167 u122 122),Z3615⟩,⟨Z436,(R u121 Z1268 121),(R u48 Z2439 48),Z3868⟩,⟨Z554,Z1562,(R u121 Z2937 121),Z3969⟩,⟨(R u48 Z768 48),(R (R Z1762 u100 100) u114 114),Z3323,Z4101⟩⟩,⟨⟨(R u84 Z179 84),(R Z1123 u94 94),Z2221,Z3670⟩,⟨Z465,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R (R u50 Z2563 50) u52 52) u54 54) u58 58),Z3896⟩,⟨Z602,Z1585,(R u124 (R u121 Z3026 121) 124),(R Z4012 u115 115)⟩,⟨Z801,(R u101 Z1898 101),Z3386,Z801⟩⟩,⟨⟨(R u71 Z319 71),(R u71 Z1163 71),Z2329,Z3759⟩,⟨Z486,(R Z1389 u92 92),Z2748,Z3918⟩,⟨Z680,Z1611,(R u57 Z3118 57),Z4037⟩,⟨Z864,Z1958,Z3446,Z864⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z938 u20 20),(R u121 Z2109 121),Z3575⟩,⟨Z386,(R u84 Z1220 84),Z2382,Z3827⟩,⟨Z535,(R Z1496 u94 94),(R u57 Z2920 57),Z3950⟩,⟨(R u71 Z739 71),(R u101 (R u65 Z1692 65) 101),Z3258,Z4071⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1051,Z2181,Z3619⟩,⟨Z446,(R u121 Z1276 121),(R (R u48 (R Z2459 u40 40) 48) u64 64),Z3876⟩,⟨(R Z569 u44 44),Z1568,(R u121 Z2941 121),(R Z3975 u115 115)⟩,⟨(R u48 Z773 48),(R (R Z1814 u100 100) u115 115),Z3328,Z4116⟩⟩,⟨⟨Z267,(R Z1127 u94 94),(R u124 Z2259 124),Z3712⟩,⟨Z472,Z1341,Z2610,Z3902⟩,⟨Z631,Z1590,(R u121 Z3038 121),Z4019⟩,⟨Z811,(R u37 Z1912 37),Z3413,Z811⟩⟩,⟨⟨(R u71 Z327 71),(R u71 Z1171 71),(R u62 Z2339 62),Z3763⟩,⟨Z496,Z1393,Z2806,Z3922⟩,⟨(R Z701 u94 94),(R Z1627 u30 30),(R u121 Z3149 121),Z4042⟩,⟨Z881,(R u101 (R u71 Z1988 71) 101),Z3495,Z881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u84 Z891 84),Z2064,Z3524⟩,⟨(R u71 (R Z333 u69 69) 71),Z1184,(R u48 Z2344 48),Z3780⟩,⟨Z505,(R (R Z1419 u20 20) u60 60),(R u56 Z2815 56),Z3937⟩,⟨(R u7 Z707 7),Z1641,(R u62 (R (R (R Z3183 u30 30) u54 54) u58 58) 62),Z4052⟩⟩,⟨⟨(R u1 Z45 1),(R u116 (R u84 Z1000 84) 116),(R (R Z2141 u44 44) u58 58),Z3589⟩,⟨(R u1 Z398 1),(R u57 Z1242 57),(R u48 Z2392 48),Z3832⟩,⟨Z545,Z1554,(R u57 Z2925 57),Z3961⟩,⟨(R u71 Z748 71),(R u36 Z1723 36),Z3263,Z4084⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1074 u69 69),(R Z2195 u44 44),Z3654⟩,⟨Z455,Z1302,(R u57 Z2499 57),Z3881⟩,⟨Z583,Z1578,Z2999,Z4002⟩,⟨(R u48 Z778 48),(R u37 (R Z1888 u5 5) 37),Z3341,Z4131⟩⟩,⟨⟨Z289,(R u7 Z1139 7),(R u37 Z2291 37),Z3721⟩,⟨Z479,Z1365,(R u37 Z2712 37),Z3907⟩,⟨(R Z651 u69 69),Z1597,(R u124 (R (R Z3101 u92 92) u122 122) 124),Z4025⟩,⟨(R u1 Z830 1),(R u101 Z1936 101),Z3433,(R u1 Z830 1)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u84 Z902 84),(R u57 Z2076 57),Z3564⟩,⟨(R u7 Z340 7),(R u56 Z1198 56),(R u62 Z2349 62),Z3786⟩,⟨Z519,(R Z1472 u30 30),(R (R Z2853 u115 115) u120 120),Z3942⟩,⟨(R u7 Z716 7),(R Z1657 u92 92),(R Z3233 u64 64),Z4057⟩⟩,⟨⟨(R u65 Z65 65),(R u116 (R u84 Z1009 84) 116),Z2156,Z3610⟩,⟨(R u65 Z418 65),(R u57 Z1250 57),Z2427,Z3854⟩,⟨Z549,Z1558,(R (R u57 Z2929 57) u58 58),Z3965⟩,⟨Z761,Z1756,Z3319,Z4088⟩⟩,⟨⟨(R u36 Z156 36),Z1105,Z2218,Z3663⟩,⟨Z460,(R (R Z1313 u30 30) u58 58),(R (R Z2537 u114 114) u115 115),Z3885⟩,⟨(R Z597 u92 92),Z1582,(R u57 Z3013 57),Z4007⟩,⟨Z795,(R u101 Z1892 101),Z3382,(R Z4142 u115 115)⟩⟩,⟨⟨(R u7 Z304 7),(R u7 Z1148 7),(R u101 Z2311 101),Z3756⟩,⟨Z483,Z1381,(R u101 Z2738 101),Z3912⟩,⟨(R Z675 u30 30),Z1604,(R u62 (R u57 Z3111 57) 62),Z4034⟩,⟨(R u65 Z851 65),(R u101 Z1940 101),Z3439,(R u65 Z851 65)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z928,(R u121 Z2100 121),Z3570⟩,⟨(R u71 Z365 71),Z1210,(R (R Z2378 u112 112) u126 126),Z3823⟩,⟨Z526,Z1493,(R (R u56 (R (R Z2884 u40 40) u52 52) 56) u64 64),Z3946⟩,⟨(R u7 Z725 7),(R u37 (R u1 Z1672 1) 37),Z3240,Z4066⟩⟩,⟨⟨(R u65 Z71 65),Z1023,(R Z2168 u122 122),Z3616⟩,⟨Z440,(R u121 Z1270 121),(R (R u48 (R (R Z2456 u40 40) u44 44) 48) u64 64),Z3873⟩,⟨Z558,Z1563,(R u121 Z2938 121),Z3970⟩,⟨Z770,Z1765,Z3324,Z4102⟩⟩,⟨⟨(R u84 Z181 84),(R Z1124 u94 94),Z2222,Z3675⟩,⟨Z467,(R (R Z1338 u92 92) u122 122),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3897⟩,⟨Z609,Z1586,(R u124 (R u121 Z3028 121) 124),Z4016⟩,⟨(R Z806 u112 112),(R u101 Z1899 101),Z3388,(R Z806 u112 112)⟩⟩,⟨⟨(R u71 Z320 71),(R u71 Z1165 71),(R u48 Z2330 48),Z3760⟩,⟨Z487,(R Z1390 u92 92),(R (R (R Z2800 u114 114) u120 120) u126 126),Z3919⟩,⟨Z682,Z1612,(R u121 Z3142 121),Z4039⟩,⟨Z869,(R u37 (R u7 Z1971 7) 37),Z3456,Z869⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z940 u20 20),Z2117,Z3577⟩,⟨Z387,Z1222,(R u48 Z2383 48),Z3828⟩,⟨Z538,(R Z1497 u94 94),(R u57 Z2921 57),Z3951⟩,⟨(R u71 Z740 71),(R u101 (R u65 Z1698 65) 101),Z3259,(R Z4074 u115 115)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1054,Z2189,Z3620⟩,⟨Z450,(R u121 Z1277 121),(R (R u48 (R (R Z2460 u40 40) u44 44) 48) u64 64),Z3877⟩,⟨(R Z571 u44 44),Z1569,(R u121 Z2942 121),Z3979⟩,⟨(R u48 Z774 48),(R (R (R (R u36 Z1839 36) u40 40) u44 44) u52 52),Z3331,Z4117⟩⟩,⟨⟨(R Z270 u5 5),(R Z1128 u94 94),(R u124 Z2265 124),Z3713⟩,⟨Z473,Z1346,Z2613,Z3903⟩,⟨Z635,Z1591,(R u121 Z3041 121),Z4020⟩,⟨(R u1 Z814 1),(R (R Z1931 u40 40) u54 54),Z3417,(R u1 Z814 1)⟩⟩,⟨⟨(R u71 Z328 71),(R u71 Z1172 71),(R u48 Z2340 48),Z3764⟩,⟨Z497,Z1395,(R u56 Z2807 56),Z3923⟩,⟨(R Z702 u94 94),(R (R Z1628 u30 30) u64 64),(R u121 Z3150 121),(R Z4045 u115 115)⟩,⟨(R u50 Z882 50),(R u101 (R u71 Z1997 71) 101),Z3496,(R u50 Z882 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u84 Z892 84),(R u57 Z2067 57),Z3545⟩,⟨Z334,(R u56 Z1191 56),(R u62 (R u48 Z2345 48) 62),Z3782⟩,⟨Z509,Z1447,Z2817,Z3938⟩,⟨(R u7 Z710 7),(R (R Z1653 u92 92) u94 94),(R (R u62 (R (R (R Z3184 u30 30) u54 54) u58 58) 62) u64 64),Z4054⟩⟩,⟨⟨(R u65 Z62 65),(R u84 Z1002 84),(R Z2142 u58 58),Z3591⟩,⟨(R u1 Z402 1),(R u57 Z1244 57),Z2401,Z3833⟩,⟨Z546,Z1555,(R u57 Z2926 57),Z3962⟩,⟨(R u71 Z749 71),(R u50 (R u36 Z1724 36) 50),(R u124 Z3297 124),Z4085⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1075 u69 69),Z2200,Z3656⟩,⟨Z456,(R (R Z1310 u30 30) u58 58),(R u57 Z2503 57),Z3882⟩,⟨(R Z593 u92 92),Z1579,(R u57 Z3010 57),Z4003⟩,⟨Z785,(R u101 Z1889 101),Z3351,Z4132⟩⟩,⟨⟨Z290,(R u7 Z1141 7),(R u37 Z2294 37),Z3722⟩,⟨Z480,Z1366,(R u37 Z2714 37),Z3908⟩,⟨Z652,Z1598,Z3105,Z4026⟩,⟨(R u65 Z840 65),(R u101 Z1937 101),Z3434,(R u65 Z840 65)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u84 Z904 84),(R u57 Z2080 57),Z3566⟩,⟨(R u7 Z342 7),(R u56 Z1202 56),Z2362,Z3787⟩,⟨Z522,Z1485,(R (R Z2855 u115 115) u120 120),Z3943⟩,⟨(R u7 Z719 7),(R (R Z1658 u92 92) u94 94),(R Z3234 u64 64),(R Z4060 u115 115)⟩⟩,⟨⟨(R u65 Z68 65),(R u116 (R u84 Z1012 84) 116),(R Z2164 u122 122),Z3613⟩,⟨(R u65 Z421 65),(R u57 Z1251 57),(R Z2430 u112 112),Z3861⟩,⟨Z551,Z1559,(R u121 Z2935 121),Z3966⟩,⟨Z764,(R (R Z1759 u100 100) u114 114),Z3321,(R Z4093 u115 115)⟩⟩,⟨⟨(R u36 Z159 36),Z1109,Z2219,Z3665⟩,⟨Z461,(R (R Z1314 u30 30) u58 58),(R u50 Z2551 50),Z3886⟩,⟨(R Z598 u92 92),Z1583,(R u57 Z3014 57),Z4008⟩,⟨Z796,(R u101 Z1895 101),Z3384,Z4146⟩⟩,⟨⟨(R u7 Z314 7),(R u7 Z1149 7),(R u101 Z2313 101),Z3757⟩,⟨Z484,Z1384,(R u101 Z2740 101),Z3913⟩,⟨(R Z678 u30 30),Z1605,(R u62 (R u57 Z3112 57) 62),Z4035⟩,⟨(R u65 Z853 65),(R u101 Z1941 101),Z3443,(R u65 Z853 65)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z932,(R u121 Z2102 121),Z3572⟩,⟨(R u71 Z368 71),(R u84 Z1213 84),(R (R Z2379 u112 112) u126 126),Z3824⟩,⟨Z529,(R Z1494 u94 94),(R (R u56 (R (R (R Z2885 u40 40) u52 52) u54 54) 56) u64 64),Z3947⟩,⟨(R u71 Z733 71),(R u37 (R u1 Z1677 1) 37),Z3241,Z4069⟩⟩,⟨⟨Z87,Z1032,(R Z2169 u122 122),Z3617⟩,⟨Z443,(R u121 Z1271 121),(R u48 (R (R Z2457 u40 40) u44 44) 48),Z3874⟩,⟨Z560,Z1565,(R u121 Z2939 121),Z3971⟩,⟨(R u48 Z771 48),(R u36 Z1773 36),Z3325,Z4114⟩⟩,⟨⟨(R u84 Z184 84),Z1125,(R u124 Z2252 124),Z3708⟩,⟨Z469,(R (R Z1339 u94 94) u122 122),(R (R (R u50 Z2566 50) u54 54) u58 58),Z3898⟩,⟨(R Z621 u5 5),Z1588,(R u124 (R u121 Z3029 121) 124),Z4017⟩,⟨(R Z808 u112 112),(R u101 Z1901 101),Z3390,(R Z808 u112 112)⟩⟩,⟨⟨(R u71 Z321 71),(R u71 Z1167 71),(R u62 (R u48 Z2332 48) 62),Z3761⟩,⟨Z488,(R Z1391 u92 92),(R (R (R Z2801 u114 114) u120 120) u126 126),Z3920⟩,⟨(R Z699 u94 94),Z1614,(R u121 Z3143 121),Z4040⟩,⟨(R u50 Z871 50),(R u37 (R u7 Z1973 7) 37),Z3458,(R u50 Z871 50)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u84 Z945 84),Z2126,Z3578⟩,⟨(R u1 Z389 1),(R u84 Z1225 84),(R u48 Z2385 48),Z3829⟩,⟨Z540,(R Z1498 u94 94),(R u57 Z2922 57),Z3952⟩,⟨(R u71 Z742 71),(R u101 (R u65 Z1703 65) 101),Z3260,Z4078⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1058,(R Z2191 u44 44),Z3651⟩,⟨Z452,(R u121 Z1279 121),(R (R u48 (R (R Z2461 u40 40) u44 44) 48) u64 64),Z3878⟩,⟨(R Z572 u44 44),Z1571,(R u121 Z2943 121),Z3999⟩,⟨Z775,(R (R (R u36 Z1842 36) u44 44) u52 52),Z3333,(R Z4122 u115 115)⟩⟩,⟨⟨Z284,(R u7 Z1132 7),(R (R Z2271 u100 100) u112 112),Z3716⟩,⟨Z476,Z1362,(R Z2615 u52 52),Z3904⟩,⟨Z644,Z1592,(R u124 (R u116 Z3083 116) 124),Z4021⟩,⟨(R u1 Z817 1),(R u101 Z1932 101),Z3424,(R u1 Z817 1)⟩⟩,⟨⟨(R u71 Z330 71),(R u71 Z1175 71),(R u62 (R u48 Z2341 48) 62),Z3775⟩,⟨Z499,Z1397,(R u56 Z2808 56),Z3924⟩,⟨(R Z703 u94 94),(R (R Z1629 u30 30) u64 64),(R (R u62 (R (R Z3179 u54 54) u58 58) 62) u64 64),Z4049⟩,⟨(R u50 Z883 50),(R u101 (R u71 Z1999 71) 101),Z3501,(R u50 Z883 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z895,(R u57 Z2070 57),Z3546⟩,⟨(R u7 Z335 7),Z1196,(R u62 Z2346 62),Z3783⟩,⟨Z512,(R Z1469 u30 30),Z2832,Z3939⟩,⟨(R u7 Z713 7),(R (R Z1654 u92 92) u94 94),Z3211,Z4055⟩⟩,⟨⟨(R u65 Z63 65),(R u116 (R u84 Z1003 84) 116),(R (R Z2143 u44 44) u58 58),Z3593⟩,⟨(R u1 Z405 1),(R u57 Z1245 57),Z2408,Z3835⟩,⟨Z547,Z1556,(R u57 Z2927 57),Z3963⟩,⟨(R u71 Z751 71),(R u50 (R u36 Z1726 36) 50),(R (R (R Z3314 u112 112) u120 120) u126 126),Z4086⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1076,Z2203,Z3658⟩,⟨Z457,(R (R Z1311 u30 30) u58 58),(R u57 Z2506 57),Z3883⟩,⟨(R Z595 u92 92),Z1580,(R u57 Z3011 57),Z4004⟩,⟨Z787,(R u101 Z1890 101),Z3353,(R Z4135 u115 115)⟩⟩,⟨⟨Z293,(R u7 Z1145 7),(R u101 Z2304 101),Z3724⟩,⟨Z481,Z1367,(R u37 Z2716 37),Z3909⟩,⟨Z659,Z1600,(R u62 (R u57 Z3106 57) 62),(R Z4029 u115 115)⟩,⟨(R u65 Z843 65),(R u101 Z1938 101),Z3436,(R u65 Z843 65)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z907,(R u121 Z2093 121),Z3568⟩,⟨(R u71 Z361 71),(R Z1203 u20 20),Z2373,Z3789⟩,⟨Z523,Z1487,(R (R u56 (R (R (R Z2880 u40 40) u52 52) u54 54) 56) u64 64),Z3944⟩,⟨(R u7 Z720 7),Z1659,(R Z3235 u64 64),Z4064⟩⟩,⟨⟨(R u65 Z69 65),(R u116 (R u84 Z1015 84) 116),(R Z2166 u122 122),Z3614⟩,⟨(R u65 Z424 65),(R u121 Z1265 121),(R Z2432 u112 112),Z3866⟩,⟨Z552,Z1560,(R u121 Z2936 121),Z3967⟩,⟨(R u48 Z765 48),(R (R Z1761 u100 100) u114 114),Z3322,(R Z4094 u115 115)⟩⟩,⟨⟨(R Z162 u20 20),Z1121,Z2220,Z3666⟩,⟨Z462,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R (R u50 Z2562 50) u52 52) u54 54) u58 58),Z3895⟩,⟨Z599,Z1584,(R u57 Z3015 57),Z4009⟩,⟨Z798,(R u101 Z1896 101),Z3385,(R Z4161 u115 115)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u71 Z1161 71),(R u101 Z2317 101),Z3758⟩,⟨Z485,(R Z1388 u92 92),(R u101 Z2742 101),Z3914⟩,⟨Z679,Z1606,(R u57 Z3116 57),Z4036⟩,⟨Z859,Z1957,Z3445,Z859⟩⟩⟩,⟨⟨⟨Z35,Z935,(R u121 Z2106 121),Z3574⟩,⟨(R u71 Z369 71),(R u84 Z1219 84),(R (R Z2381 u112 112) u126 126),Z3826⟩,⟨Z531,(R Z1495 u94 94),(R u57 Z2919 57),Z3949⟩,⟨(R u71 Z736 71),(R u37 (R u1 Z1678 1) 37),Z3247,Z4070⟩⟩,⟨⟨Z88,(R Z1046 u5 5),Z2170,Z3618⟩,⟨Z444,(R u121 Z1274 121),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3875⟩,⟨Z563,Z1566,(R u121 Z2940 121),Z3972⟩,⟨Z772,Z1791,Z3327,Z4115⟩⟩,⟨⟨(R Z189 u100 100),(R Z1126 u94 94),Z2253,Z3710⟩,⟨Z470,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R (R u50 Z2567 50) u52 52) u54 54) u58 58),Z3901⟩,⟨Z628,Z1589,(R u121 Z3037 121),Z4018⟩,⟨(R Z809 u112 112),(R u101 (R Z1904 u69 69) 101),Z3412,(R Z809 u112 112)⟩⟩,⟨⟨(R u71 Z322 71),(R u71 Z1169 71),(R u62 Z2335 62),Z3762⟩,⟨Z493,(R Z1392 u92 92),(R (R (R Z2805 u114 114) u120 120) u126 126),Z3921⟩,⟨Z700,Z1623,(R u121 Z3144 121),Z4041⟩,⟨(R u50 Z873 50),(R u37 (R u7 Z1974 7) 37),Z3488,(R u50 Z873 50)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u84 Z948 84),(R (R Z2138 u44 44) u58 58),Z3579⟩,⟨(R u1 Z392 1),Z1235,(R u48 Z2388 48),Z3830⟩,⟨Z541,Z1499,(R u57 Z2923 57),(R Z3955 u115 115)⟩,⟨(R u71 Z745 71),(R u101 (R u65 Z1704 65) 101),Z3261,Z4082⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1064,(R Z2193 u44 44),Z3652⟩,⟨Z453,(R u121 Z1280 121),(R u57 (R u50 Z2490 50) 57),Z3879⟩,⟨Z574,Z1572,(R u121 Z2944 121),Z4000⟩,⟨(R u48 Z776 48),(R (R (R (R u36 Z1843 36) u40 40) u44 44) u52 52),Z3337,(R Z4123 u115 115)⟩⟩,⟨⟨Z285,(R u7 Z1135 7),(R u37 Z2281 37),Z3718⟩,⟨Z477,Z1363,(R Z2616 u52 52),Z3905⟩,⟨(R Z647 u69 69),Z1594,(R u124 (R u116 Z3086 116) 124),Z4023⟩,⟨(R u1 Z821 1),(R u101 Z1933 101),Z3427,(R u1 Z821 1)⟩⟩,⟨⟨(R u71 Z331 71),Z1177,(R u48 Z2342 48),Z3776⟩,⟨Z500,Z1400,(R u56 Z2811 56),(R Z3929 u115 115)⟩,⟨(R Z704 u94 94),(R (R Z1630 u30 30) u64 64),(R (R u62 (R (R (R Z3180 u30 30) u54 54) u58 58) 62) u64 64),Z4050⟩,⟨(R u50 Z884 50),(R u101 (R u71 Z2000 71) 101),Z3506,(R u50 Z884 50)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2215107 ok2215107)
