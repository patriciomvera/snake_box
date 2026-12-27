import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2368967 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 15436513332) (lf 286725) (lf 286725)) (lf 12416508041) (lf 1794243) (lf 1007667)) (node (node (lf 10805715085) (lf 15034024032) (lf 10805715085) (lf 10805715085)) (lf 106114751783085) (lf 47834326425623) (lf 572022031244836926)) (node (lf 7969714099905612644488) (lf 855786745484361882) (lf 139103322218653) (lf 3277117)) (node (lf 87046201075363972919820304) (lf 9371810785588751483038) (lf 1062975421309026468) (lf 17046757502))) (node (node (node (lf 319495) (lf 139650191573046) (lf 319495) (lf 319495)) (lf 129205167038635) (lf 15906611405) (lf 2023543)) (node (node (lf 46731190542357) (lf 16913129596) (lf 46731190542357) (lf 46731190542357)) (lf 12148170915) (lf 119311441764505) (lf 141304358772929)) (node (lf 1286173) (lf 4362510365) (lf 69825364451415) (lf 3342667)) (node (lf 8265006124671624773776) (lf 1153027620231053472) (lf 15906726059) (lf 15436283928))) (node (node (node (lf 9887797121270329483268) (lf 13423345728) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 130303739125901) (lf 6510223377) (lf 8389615707)) (node (node (lf 1237015) (lf 138553498501216) (lf 1237015) (lf 1237015)) (lf 1499191) (lf 14832853203) (lf 3178761)) (node (lf 990879889489035404) (lf 35738356211743) (lf 9371950412022486253726) (lf 10469212167)) (node (lf 1351717) (lf 125908377215173) (lf 130307497500845) (lf 15302098972))) (node (node (node (lf 1433735) (lf 14228676692) (lf 1433735) (lf 1433735)) (lf 16040468655) (lf 981902380739748034) (lf 8389501021)) (node (lf 963870386419851398) (lf 12416639157) (lf 53332555702301) (lf 3277079)) (node (lf 14966841503) (lf 140200686117051) (lf 9445746397716005191840) (lf 1695751)) (node (lf 30239724199971) (lf 972891882211819716) (lf 1076488969238724782) (lf 15302230060)))) (node (node (node (node (lf 1597603) (lf 105565330604086) (lf 1597603) (lf 1597603)) (lf 96768164659336) (lf 1679437) (lf 549504032302579762)) (node (node (lf 11879456905) (lf 17047289982) (lf 11879456905) (lf 11879456905)) (lf 106114751766673) (lf 531476438915268630) (lf 141304358887615)) (node (lf 7969822190145161560200) (lf 1126002723126591642) (lf 139103053652125) (lf 3178821)) (node (lf 106113677910169) (lf 4362592305) (lf 1071983720075411622) (lf 100065759117336))) (node (node (node (lf 1368199) (lf 13423296570) (lf 1368199) (lf 1368199)) (lf 837765199746654370) (lf 1695823) (lf 8523800663)) (node (node (lf 46732801122309) (lf 123159530176596) (lf 46732801122309) (lf 46732801122309)) (lf 837769598330101922) (lf 123709622493385) (lf 1157564759124213952)) (node (lf 3394345040695296950284) (lf 8389140509) (lf 105785658223678075989245982) (lf 3211615)) (node (lf 6644080675) (lf 565315) (lf 9224444023324234498218) (lf 98966515908636))) (node (node (node (lf 112160656195725) (lf 117660629778496) (lf 112160656195725) (lf 112160656195725)) (lf 1062946280693907596) (lf 1008921229322191048) (lf 8523833403)) (node (node (lf 47832446984211) (lf 17047519358) (lf 47832446984211) (lf 47832446984211)) (lf 531458844581576726) (lf 14698569883) (lf 3195149)) (node (lf 6375612447) (lf 34638576148527) (lf 53332622934096) (lf 12080021511)) (node (lf 1315075282931302404) (lf 1026937276696404162) (lf 1067481769849749676) (lf 98967589650476))) (node (node (node (lf 927837191354318982) (lf 15033983072) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819226791) (lf 50583239802900) (lf 141304224653533)) (node (lf 13745371906056) (lf 12416639129) (lf 68725718556701) (lf 3178785)) (node (lf 35736342749209) (lf 140200686117039) (lf 1859683) (lf 14228185172)) (node (lf 15503515811) (lf 972891882211819656) (lf 7449976913) (lf 100067638165556)))) (node (node (node (node (lf 2483101701) (lf 12214460470) (lf 2483101701) (lf 2483101701)) (lf 1400875) (lf 7315628109) (lf 2023603)) (node (node (lf 1543675923) (lf 14362992726) (lf 1543675923) (lf 1543675923)) (lf 3959857203) (lf 9076798002144061571270) (lf 9445881521099734106334)) (node (lf 10404369013426501148690) (lf 8389140539) (lf 9298154428528259072156) (lf 3211591)) (node (lf 123705863938201) (lf 141300197744817) (lf 1925227) (lf 13087473688))) (node (node (node (lf 1188959098322862084) (lf 117660227125306) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 1417261) (lf 909391) (lf 17114783959)) (node (node (lf 117108525703317) (lf 139652204838996) (lf 117108525703317) (lf 117108525703317)) (lf 29140413874196) (lf 1008925627905638600) (lf 3195139)) (node (lf 86322065875085) (lf 8388976669) (lf 140202833862871) (lf 3318163)) (node (lf 11476967587) (lf 1614019) (lf 8389501005) (lf 10469531676))) (node (node (node (lf 647199) (lf 138551351017536) (lf 647199) (lf 647199)) (lf 3288719399) (lf 5839167571) (lf 16980598971)) (node (lf 84023517546408279781031942) (lf 135802505322663) (lf 53332555817045) (lf 3260687)) (node (lf 10805829783) (lf 69823216705567) (lf 123710025212113) (lf 12482723847)) (node (lf 99517413499043) (lf 127008023060679) (lf 8523735147) (lf 11543273516))) (node (node (node (lf 5435957261) (lf 1884355) (lf 5435957261) (lf 5435957261)) (lf 1450033) (lf 121510599237781) (lf 139105000063196)) (node (lf 119307280507029) (lf 12953526425) (lf 123709890977949) (lf 3211559)) (node (lf 53328528777241) (lf 140200551866551) (lf 15772475619) (lf 15033491552)) (node (lf 127005875298467) (lf 876623) (lf 7315529777) (lf 13087703092)))) (node (node (node (node (lf 4630814725) (lf 123157516910646) (lf 4630814725) (lf 4630814725)) (lf 96218878664867) (lf 14027432077) (lf 1859795)) (node (node (lf 29138736029715) (lf 1867983) (lf 29138736029715) (lf 29138736029715)) (lf 3691405347) (lf 9076798002144061472918) (lf 9445881518900173848766)) (node (lf 120409073901723) (lf 3959791645) (lf 69825498701915) (lf 3162443)) (node (lf 106113677861009) (lf 141300197630113) (lf 4501501009324950700074) (lf 116558433779736))) (node (node (node (lf 13490135177) (lf 138550948364346) (lf 13490135177) (lf 13490135177)) (lf 3984712917445207425036) (lf 1958095) (lf 16577650871)) (node (node (lf 116558702772373) (lf 138552827412566) (lf 116558702772373) (lf 116558702772373)) (lf 101167217918100) (lf 6376104027) (lf 3285391)) (node (lf 720662262378037388) (lf 1564735) (lf 140202699612319) (lf 3187075)) (node (lf 15235080355) (lf 1613893) (lf 130307900350637) (lf 13892812828))) (node (node (node (lf 1302673) (lf 1695811) (lf 1302673) (lf 1302673)) (lf 7449468967) (lf 5839151123) (lf 16846250171)) (node (lf 118209782210711) (lf 9076626847213796245654) (lf 53332555767885) (lf 3227925)) (node (lf 12819095707) (lf 96114251522628260181950494) (lf 141302345474257) (lf 1597447)) (node (lf 15369347237) (lf 110514274869385) (lf 140203773485287) (lf 13892943916))) (node (node (node (lf 3288604689) (lf 1638479) (lf 3288604689) (lf 3288604689)) (lf 4362477613) (lf 990909030104334484) (lf 572024230805094494)) (node (lf 119307280490633) (lf 8254873627) (lf 139103322218709) (lf 3309867)) (node (lf 53328528744465) (lf 140200551833759) (lf 130307497435301) (lf 1884295)) (node (lf 12416508069) (lf 1794253) (lf 974947) (lf 116560312827956))))) (node (node (node (node (node (lf 286739) (lf 138550545711156) (lf 286739) (lf 286739)) (lf 12416491657) (lf 1925315) (lf 811091)) (node (node (lf 11879456909) (lf 1867976) (lf 11879456909) (lf 11879456909)) (lf 12953460911) (lf 531476438915366982) (lf 141304358953183)) (node (lf 7969822190145161576596) (lf 1126004372998078634) (lf 139103053717709) (lf 3326269)) (node (lf 88521357631641) (lf 9371810785588483047582) (lf 129757741613220) (lf 85772107743256))) (node (node (node (lf 581639) (lf 105565599039546) (lf 581639) (lf 581639)) (lf 102816082649251) (lf 14832738445) (lf 1040503)) (node (node (lf 46730922074117) (lf 17046683727) (lf 46730922074117) (lf 46730922074117)) (lf 12550856883) (lf 123709622509769) (lf 141304224555201)) (node (lf 2214830101) (lf 8389140533) (lf 69825364418591) (lf 3178845)) (node (lf 8265006124671624741008) (lf 9445602264933327044768) (lf 16040943843) (lf 138548666662936))) (node (node (node (lf 95118293082253) (lf 12885549120) (lf 95118293082253) (lf 95118293082253)) (lf 130303739076749) (lf 123709085556937) (lf 8389615675)) (node (node (lf 30238247673875) (lf 139653010145376) (lf 30238247673875) (lf 30238247673875)) (lf 34638307680279) (lf 16846135515) (lf 3211529)) (node (lf 2214846491) (lf 69823350956087) (lf 1843297) (lf 10470088732)) (node (lf 29140078338083) (lf 125908377247941) (lf 139104127393965) (lf 15436316700))) (node (node (node (lf 1433759) (lf 14362001475) (lf 1433759) (lf 1433759)) (lf 11745452199) (lf 1744981) (lf 68727664902236)) (node (lf 1253401) (lf 101717107974297) (lf 68725987057693) (lf 3326231)) (node (lf 8191210140627843104918) (lf 106115691372719) (lf 9445746397716005126304) (lf 1105999)) (node (lf 1324083581831888902) (lf 7969930299079227113608) (lf 1144045712696787118) (lf 15436447788)))) (node (node (node (node (lf 13020446854) (lf 12214362166) (lf 13020446854) (lf 13020446854)) (lf 101166211170440) (lf 5436448837) (lf 2056439)) (node (node (lf 14026940553) (lf 14227767375) (lf 14026940553) (lf 14026940553)) (lf 12953460881) (lf 119311441748167) (lf 141304358756543)) (node (lf 1269787) (lf 4362559541) (lf 9298167940976811344076) (lf 3195205)) (node (lf 123708011454623) (lf 4362592289) (lf 1108012517094375590) (lf 102264782405656))) (node (node (node (lf 1630343) (lf 12482895930) (lf 1630343) (lf 1630343)) (lf 1053937981860438178) (lf 663631) (lf 8523800631)) (node (node (lf 83417800140907063963435012) (lf 15302557780) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1482805) (lf 123709622493337) (lf 141304291655872)) (node (lf 88521223397525) (lf 3557138461) (lf 123710025195735) (lf 3244383)) (node (lf 2886000675) (lf 581699) (lf 1941613) (lf 100066027552796))) (node (node (node (lf 112161729937549) (lf 123158187999296) (lf 112161729937549) (lf 112161729937549)) (lf 1062944631225090188) (lf 941365585509941392) (lf 17114833147)) (node (node (lf 47832447049751) (lf 16913318012) (lf 47832447049751) (lf 47832447049751)) (lf 531454995955236886) (lf 16846119067) (lf 3162383)) (node (lf 4228112407) (lf 34638576148511) (lf 53332622934048) (lf 12080701492)) (node (lf 11611185315) (lf 1026937276964839618) (lf 1135037413930401964) (lf 100067101294636))) (node (node (node (lf 1187857) (lf 1867843) (lf 1187857) (lf 1187857)) (lf 16040452263) (lf 46734747664404) (lf 1153060609606910172)) (node (lf 17593863946248) (lf 12953526453) (lf 105181121531399715726917660) (lf 3244321)) (node (lf 53330676293663) (lf 140200686117023) (lf 15504023779) (lf 14362001415)) (node (lf 12282355879) (lf 972891882211803272) (lf 909393) (lf 102266661453876)))) (node (node (node (node (lf 4630585349) (lf 13893025846) (lf 4630585349) (lf 4630585349)) (lf 58826892337187) (lf 14027432133) (lf 2056419)) (node (node (lf 1812127763) (lf 15033172047) (lf 1812127763) (lf 1812127763)) (lf 3557187619) (lf 8191327264458147414166) (lf 9445881521099734106302)) (node (lf 102815008792731) (lf 3959857197) (lf 9298167940976408625308) (lf 3227975)) (node (lf 106113677893777) (lf 141300197744801) (lf 7449976939) (lf 13423018008))) (node (node (node (lf 10268844169) (lf 123157785346106) (lf 10268844169) (lf 10268844169)) (lf 3020251173) (lf 1712335) (lf 17114783927)) (node (node (lf 117110136316053) (lf 123159664394326) (lf 117110136316053) (lf 117110136316053)) (lf 101716973740197) (lf 977398781112287384) (lf 3227907)) (node (lf 121506572230805) (lf 11658630516849915559964) (lf 140202833862815) (lf 3342687)) (node (lf 12013838499) (lf 1630403) (lf 8389500973) (lf 13087506460))) (node (node (node (lf 647215) (lf 139650862661696) (lf 647215) (lf 647215)) (lf 7449485359) (lf 6107603027) (lf 17114816747)) (node (lf 100615985504407) (lf 7010591510958326464662) (lf 68725987057755) (lf 3293455)) (node (lf 12819112095) (lf 69823216672815) (lf 141302345490641) (lf 12483354682)) (node (lf 125905692565667) (lf 7896134315035445444742) (lf 7449960495) (lf 13087637548))) (node (node (node (lf 2214731785) (lf 16912449603) (lf 2214731785) (lf 2214731785)) (lf 35737416622125) (lf 990910679573217476) (lf 140754468831452)) (node (lf 119307280507017) (lf 864792845495992472) (lf 139103053766869) (lf 3227943)) (node (lf 53328528777233) (lf 140200551866543) (lf 15504007331) (lf 1867783)) (node (lf 127005875364007) (lf 12175328519692063703106) (lf 663601) (lf 13423247412)))) (node (node (node (node (lf 1105927) (lf 15302311990) (lf 1105927) (lf 1105927)) (lf 102816082665643) (lf 14832738501) (lf 1859763)) (node (node (lf 46730922074131) (lf 1884239) (lf 46730922074131) (lf 46730922074131)) (lf 3691405331) (lf 9076798001593970114710) (lf 9408965512754617893054)) (node (lf 102265185861787) (lf 8389091373) (lf 69825498701911) (lf 3195211)) (node (lf 123708011454617) (lf 869299194036617376) (lf 16040960235) (lf 117657945423896))) (node (node (node (lf 900803498022609030) (lf 139650460008506) (lf 900803498022609030) (lf 900803498022609030)) (lf 97318390292621) (lf 1712209) (lf 1144050110474928310)) (node (node (lf 954862087519273109) (lf 139652339056726) (lf 954862087519273109) (lf 954862087519273109)) (lf 828761849185206420) (lf 6376087579) (lf 3293443)) (node (lf 990879889489084564) (lf 35738356244535) (lf 140202699579551) (lf 3219847)) (node (lf 12013887651) (lf 1459208065340948484) (lf 139104127639725) (lf 116558702215196))) (node (node (node (lf 1433745) (lf 1597519) (lf 1433745) (lf 1433745)) (lf 7449600047) (lf 14430150867) (lf 16846119099)) (node (lf 819742003801809030) (lf 9076653869361651826838) (lf 68725987057749) (lf 3277077)) (node (lf 14966579355) (lf 106115691405495) (lf 141302345474209) (lf 1105987)) (node (lf 15369412773) (lf 114912455614601) (lf 131407411994799) (lf 116559775957036))) (node (node (node (lf 5436088337) (lf 1695944) (lf 5436088337) (lf 5436088337)) (lf 4362477585) (lf 990910679573102740) (lf 572024230805094462)) (node (lf 119309428007061) (lf 4501284809600976371738) (lf 123709890928797) (lf 3178801)) (node (lf 53330676293657) (lf 7084410014100092207262) (lf 129757741859012) (lf 16912449543)) (node (lf 11208532105) (lf 1925325) (lf 974931) (lf 117659824472116))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139650057355316) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 828759099600830600) (lf 1925339) (lf 811059)) (node (node (lf 14026940557) (lf 1884360) (lf 14026940557) (lf 14026940557)) (lf 12953460909) (lf 531476438915366934) (lf 141304358953151)) (node (lf 7969822186296669536392) (lf 1126004372998078618) (lf 121510330736797) (lf 3277119)) (node (lf 106113677910173) (lf 9371806279240076607646) (lf 1108016365720846534) (lf 94568200896536))) (node (node (node (lf 1122439) (lf 12482797626) (lf 1122439) (lf 1122439)) (lf 129205167055019) (lf 15906480269) (lf 974935)) (node (node (lf 46732801155093) (lf 17047347326) (lf 46732801155093) (lf 46732801155093)) (lf 12282388643) (lf 123709622509721) (lf 141304291885280)) (node (lf 6241394717) (lf 4362444829) (lf 105784551419033653416149022) (lf 3277149)) (node (lf 1335331) (lf 1153027619828400288) (lf 16040943787) (lf 139648178307096))) (node (node (node (lf 112710479126669) (lf 13893107776) (lf 112710479126669) (lf 112710479126669)) (lf 792728653582860428) (lf 123709085556881) (lf 8523833451)) (node (node (lf 30238650343447) (lf 1884388) (lf 30238650343447) (lf 30238650343447)) (lf 279253416822489110) (lf 14832853147) (lf 3227913)) (node (lf 2214846487) (lf 69823350956079) (lf 53332690051105) (lf 11543085063)) (node (lf 29140078338053) (lf 954875284611965122) (lf 1135037413930598604) (lf 138548935098396))) (node (node (node (lf 1695903) (lf 14362894422) (lf 1695903) (lf 1695903)) (lf 12819226795) (lf 51132995624981) (lf 141304224768221)) (node (lf 18143619768341) (lf 12953526455) (lf 68725718556749) (lf 3195163)) (node (lf 1318945) (lf 106115691372703) (lf 9445746397715736690848) (lf 1695879)) (node (lf 11745419427) (lf 936859236700815496) (lf 1144045712428351662) (lf 138550008840236)))) (node (node (node (node (lf 872488965) (lf 13087719478) (lf 872488965) (lf 872488965)) (lf 101166882275464) (lf 6241787981) (lf 2023651)) (node (node (lf 11879587985) (lf 14228774996) (lf 11879587985) (lf 11879587985)) (lf 1466419) (lf 122609976631495) (lf 140204578824415)) (node (lf 10404368998033204142098) (lf 4362559533) (lf 8265136760400524181660) (lf 3227973)) (node (lf 88521223381137) (lf 35738289045536) (lf 1108016365720617126) (lf 105563317338136))) (node (node (node (lf 1122313) (lf 13893058618) (lf 1122313) (lf 1122313)) (lf 1053944579064430763) (lf 647239) (lf 7986667575)) (node (node (lf 83418980840616371454885892) (lf 15436775508) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 3557187621) (lf 119311307448473) (lf 141304157438144)) (node (lf 88521223397517) (lf 8389042221) (lf 140202833862875) (lf 3277151)) (node (lf 6644097059) (lf 680003) (lf 8389501035) (lf 102265050841116))) (node (node (node (lf 112161730035853) (lf 15302393920) (lf 112161730035853) (lf 112161730035853)) (lf 1062946280693858444) (lf 1008921229322190992) (lf 16980599019)) (node (node (lf 84022336846697872777953286) (lf 17047535742) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 531458844581478422) (lf 9224371956933029675162) (lf 3211535)) (node (lf 6375596055) (lf 69823216705591) (lf 53332622835744) (lf 12214255623)) (node (lf 12148056227) (lf 1630279) (lf 1135037413527748780) (lf 102266124582956))) (node (node (node (lf 1140957193) (lf 1867971) (lf 1140957193) (lf 1140957193)) (lf 16040583343) (lf 50583239688212) (lf 140754468946156)) (node (lf 17593863929864) (lf 106115288703129) (lf 123709890978005) (lf 3227941)) (node (lf 18143888220177) (lf 105015911309487) (lf 15772459235) (lf 14362402902)) (node (lf 15503581351) (lf 647245) (lf 909361) (lf 105565196386356)))) (node (node (node (node (lf 2483200005) (lf 116560447045686) (lf 2483200005) (lf 2483200005)) (lf 58827831861283) (lf 14832771277) (lf 2056403)) (node (node (lf 3025491222364862709779) (lf 15034081376) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3557187603) (lf 9076798002144061571222) (lf 9445881521099733975230)) (node (lf 120407194837147) (lf 3959857181) (lf 1826911) (lf 3293511)) (node (lf 123705863938193) (lf 141300197695665) (lf 7449960547) (lf 10201194520))) (node (node (node (lf 110511187435657) (lf 15302344762) (lf 110511187435657) (lf 110511187435657)) (lf 3288703013) (lf 1695943) (lf 16577781975)) (node (node (lf 117110136348821) (lf 15302574166) (lf 117110136348821) (lf 117110136348821)) (lf 101716973740181) (lf 1008925627771322520) (lf 3252619)) (node (lf 121506572230797) (lf 11658900736126495326236) (lf 140202699612375) (lf 3285391)) (node (lf 11476983971) (lf 1728707) (lf 68726792233005) (lf 13423050780))) (node (node (node (lf 9961593105864873607174) (lf 1638467) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3154468903) (lf 5704933395) (lf 17114816731)) (node (lf 118208171548823) (lf 9076653869361651925158) (lf 53332555816989) (lf 3326223)) (node (lf 14966595743) (lf 69823216672799) (lf 123709890961617) (lf 12885426183)) (node (lf 125906229436579) (lf 8486430125394151096454) (lf 8523735087) (lf 13423181868))) (node (node (node (lf 3288473609) (lf 16913031292) (lf 3288473609) (lf 3288473609)) (lf 4362477615) (lf 990910679573217428) (lf 2089087)) (node (lf 88520954912905) (lf 1531963) (lf 121510733455517) (lf 3309863)) (node (lf 53330676293661) (lf 140200551866527) (lf 15772442787) (lf 1867911)) (node (lf 8486322024707295297670) (lf 1695949) (lf 60480387940400) (lf 12080242740)))) (node (node (node (node (lf 73735) (lf 15436529718) (lf 73735) (lf 73735)) (lf 102815948431523) (lf 15906480325) (lf 1728691)) (node (node (lf 46732801122323) (lf 1884367) (lf 46732801122323) (lf 46732801122323)) (lf 12282405043) (lf 123709622509781) (lf 141304359002337)) (node (lf 119857371906203) (lf 8389091357) (lf 53332690001951) (lf 3244363)) (node (lf 123708011454609) (lf 1153027620231119024) (lf 15906726115) (lf 123155503644696))) (node (node (node (lf 1155085) (lf 12885450816) (lf 1155085) (lf 1155085)) (lf 130304007577771) (lf 6510223437) (lf 2056315)) (node (node (lf 116560313385109) (lf 15302656096) (lf 116560313385109) (lf 116560313385109)) (lf 99517749035156) (lf 6107586587) (lf 3326211)) (node (lf 990879889489084556) (lf 69823350956091) (lf 8265145767599913156766) (lf 10200743943)) (node (lf 15235113123) (lf 117111747322053) (lf 139104127590605) (lf 117658213859356))) (node (node (node (lf 1695889) (lf 1695939) (lf 1695889) (lf 1695889)) (lf 11879702699) (lf 14698586323) (lf 2072701)) (node (lf 963857191877664902) (lf 9076653868811560468630) (lf 53332555767837) (lf 3211543)) (node (lf 12819095703) (lf 106115691405487) (lf 141302345441441) (lf 1597575)) (node (lf 125906229502117) (lf 119310502125705) (lf 140203773485231) (lf 117659287601196))) (node (node (node (lf 5436219409) (lf 14228717652) (lf 5436219409) (lf 5436219409)) (lf 11215908654132681342992) (lf 1761367) (lf 572024230804963390)) (node (lf 119309428072601) (lf 105015911211163) (lf 139103322218701) (lf 3195197)) (node (lf 53330676293649) (lf 9371810785588751548590) (lf 129757741858980) (lf 16912539772)) (node (lf 12416589991) (lf 1794255) (lf 974899) (lf 123157382692916))))) (node (node (node (node (node (lf 1335431) (lf 102266795671606) (lf 1335431) (lf 1335431)) (lf 101166882275492) (lf 1053962173398220994) (lf 679987)) (node (node (lf 10805715081) (lf 16913072252) (lf 10805715081) (lf 10805715081)) (lf 11879686289) (lf 531472590289027094) (lf 141304358887647)) (node (lf 7969822190145161576584) (lf 1126004372998013082) (lf 139103053717661) (lf 3350935)) (node (lf 123705863954589) (lf 1581121) (lf 1108016365720846502) (lf 98966247473176))) (node (node (node (lf 1237127) (lf 13087752250) (lf 1237127) (lf 1237127)) (lf 129205167022243) (lf 8707854109071898083468) (lf 974903)) (node (node (lf 46732801187861) (lf 117661971955796) (lf 46732801187861) (lf 46732801187861)) (lf 12550824099) (lf 119311441666201) (lf 141304291885248)) (node (lf 6241361941) (lf 8389140525) (lf 105785658228184424664121374) (lf 3162463)) (node (lf 2617548835) (lf 1597507) (lf 15772442795) (lf 94568469331996))) (node (node (node (lf 112711552966797) (lf 116561118134336) (lf 112711552966797) (lf 112711552966797)) (lf 1062946280693907620) (lf 123709085524113) (lf 8523833435)) (node (node (lf 47832447000599) (lf 16913301628) (lf 47832447000599) (lf 47832447000599)) (lf 531458844581576742) (lf 14967070875) (lf 3178765)) (node (lf 4228128799) (lf 69823350956063) (lf 53332689952801) (lf 11543830572)) (node (lf 10773132750418740527108) (lf 1026932878649893058) (lf 1135037413930598572) (lf 139648446742556))) (node (node (node (lf 1695919) (lf 15033172035) (lf 1695919) (lf 1695919)) (lf 16040452267) (lf 50583239802948) (lf 139105067180253)) (node (lf 17593863946260) (lf 106115288719513) (lf 51132995575837) (lf 3326235)) (node (lf 18144022470681) (lf 140200686117047) (lf 9445746396616225063072) (lf 14227767303)) (node (lf 12282290339) (lf 972888033719779464) (lf 909421) (lf 139649520484396)))) (node (node (node (node (lf 1409359877) (lf 13423263798) (lf 1409359877) (lf 1409359877)) (lf 101166882259080) (lf 6241755205) (lf 2023635)) (node (node (lf 7674638256168252833928) (lf 14362001487) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3691421747) (lf 118211661586583) (lf 140203773386943)) (node (lf 10404369013426501156891) (lf 4362559517) (lf 9298167940976811344028) (lf 3342661)) (node (lf 106113677893785) (lf 141300197744825) (lf 9076870067985174806694) (lf 10201096216))) (node (node (node (lf 13745036271621) (lf 116560715481146) (lf 13745036271621) (lf 13745036271621)) (lf 1053944579064422562) (lf 778319) (lf 17114783975)) (node (node (lf 99516339658901) (lf 138552693194836) (lf 99516339658901) (lf 99516339658901)) (lf 3557072917) (lf 123709622395033) (lf 3187075)) (node (lf 121506840682651) (lf 8389042205) (lf 123710025195679) (lf 3293535)) (node (lf 11208532131) (lf 811075) (lf 68726792478765) (lf 105563585773596))) (node (node (node (lf 647185) (lf 15436611648) (lf 647185) (lf 647185)) (lf 1433647) (lf 1728595) (lf 16980599003)) (node (node (lf 84023517438318590189256710) (lf 139654889193596) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 105015777091735) (lf 1810525) (lf 3244303)) (node (lf 6375858207) (lf 69823216705583) (lf 53332488618016) (lf 12214919222)) (node (lf 15369281699) (lf 1468216364241534982) (lf 1957999) (lf 105564659515436))) (node (node (node (lf 2214731789) (lf 1884227) (lf 2214731789) (lf 2214731789)) (lf 8781505959783715651750) (lf 119311307530437) (lf 140754468946140)) (node (lf 101715094462613) (lf 12416622745) (lf 139103322218715) (lf 3309861)) (node (lf 35736342732825) (lf 105015911309471) (lf 15369789603) (lf 15033171975)) (node (lf 15503646887) (lf 745551) (lf 7449747505) (lf 12080144436)))) (node (node (node (node (lf 4630683653) (lf 117659958689846) (lf 4630683653) (lf 4630683653)) (lf 10994520702001000833058) (lf 15906513101) (lf 2056371)) (node (node (lf 1220629) (lf 1867855) (lf 1220629) (lf 1220629)) (lf 3959873587) (lf 9076770979996205891734) (lf 9445881521099197104318)) (node (lf 120409073885339) (lf 8389091381) (lf 53332690034775) (lf 3342663)) (node (lf 123708011454621) (lf 141300197695649) (lf 7449960491) (lf 13892780056))) (node (node (node (lf 13490069641) (lf 15436562490) (lf 13490069641) (lf 13490069641)) (lf 7315234853) (lf 1827023) (lf 16577781943)) (node (node (lf 98966516727957) (lf 15436791894) (lf 98966516727957) (lf 98966516727957)) (lf 101167217918116) (lf 1794139) (lf 3260675)) (node (lf 121506572181645) (lf 11658900732827557789724) (lf 122610245099679) (lf 3252619)) (node (lf 12013854883) (lf 1859779) (lf 139104127639781) (lf 10469629980))) (node (node (node (lf 1187975) (lf 1638595) (lf 1187975) (lf 1187975)) (lf 4228243495) (lf 6107619411) (lf 17114816699)) (node (lf 118209782161559) (lf 9076653869361651925142) (lf 68725718605909) (lf 3195157)) (node (lf 10671579287) (lf 96114251527134608856825886) (lf 141302345474265) (lf 12886007872)) (node (lf 12148121765) (lf 119310502125765) (lf 69826438324271) (lf 11543371820))) (node (node (node (lf 5435957257) (lf 17047249022) (lf 5435957257) (lf 5435957257)) (lf 35737416605713) (lf 972894631594852500) (lf 69827243663423)) (node (lf 101715094446217) (lf 4228341787) (lf 139103053766813) (lf 3326247)) (node (lf 35736342700049) (lf 140200551833775) (lf 8634112179769926238370) (lf 1884167)) (node (lf 11879637157) (lf 1679555) (lf 1007735) (lf 13893009460)))) (node (node (node (node (lf 188423) (lf 138550679928886) (lf 188423) (lf 188423)) (lf 129204227498147) (lf 13758931085) (lf 1126035161941164210)) (node (node (lf 29139004497941) (lf 16912449615) (lf 29139004497941) (lf 29139004497941)) (lf 12550840499) (lf 119311441764553) (lf 141304359002305)) (node (lf 119859250970779) (lf 4362510381) (lf 69825498701855) (lf 3260747)) (node (lf 8264866511433774596240) (lf 1153027620231119008) (lf 16846266603) (lf 15302066200))) (node (node (node (lf 9887797112474236461060) (lf 13087801408) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 95119232770189) (lf 53331750395921) (lf 8523849851)) (node (node (lf 116560313417877) (lf 15436873824) (lf 116560313417877) (lf 116560313417877)) (lf 101167217803412) (lf 14967087323) (lf 3350935)) (node (lf 990878240020267148) (lf 35738356211759) (lf 9371954918371161129118) (lf 10201653272)) (node (lf 8338730055520019054755) (lf 125907840344261) (lf 139104127590573) (lf 123155772080156))) (node (node (node (lf 1302663) (lf 14227767363) (lf 1302663) (lf 1302663)) (lf 12819243183) (lf 14698602707) (lf 8389615709)) (node (lf 963870386017198214) (lf 106115288719541) (lf 68725987057741) (lf 3227927)) (node (lf 14966579351) (lf 106115691405471) (lf 8302034753247350751392) (lf 1638535)) (node (lf 1368103) (lf 119311039013061) (lf 140203773452463) (lf 123156845821996))) (node (node (node (lf 9731940489) (lf 14362935382) (lf 9731940489) (lf 9731940489)) (lf 11879702701) (lf 52232641470487) (lf 572024230268092478)) (node (lf 6789122479188201341064) (lf 138001528610987) (lf 123709890863261) (lf 3244349)) (node (lf 87045020344130017658339344) (lf 9371810785588751548574) (lf 125909249589412) (lf 17046683655)) (node (lf 11879637129) (lf 1925327) (lf 1007699) (lf 15302295604))))))
set_option maxRecDepth 524288 in
private def p2368967 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc12555c5ff08cd2aa601c820a954f11442434aa587ee10042854aa38ad61612289c28b0749143e28983f90a1d2a860608494953f1d4c0344a9d8182145424a4a9b88a228c254cc5a504552a5e021800b152b072c549c21d04892a4610e81be951f072c0054a8d806e0832545c4570a2e120a544c63f0cf92a1e021818d02811c3639b870c8d8b1cdc3624a858c5e15cc30f495785ca255a541c4970932117c29f4a81850a0e7207ac08701ea00ea53fc423009129f617582be94f70c8c42947218e420fca53cc29f057929de14782ca94eb141c23a4a7388b6127c23a4a7189e613324acc2d905ae09a44ac4a6f8cb22872536c6190b1d29ae15d861d08ed29a605280ec94cf03b4158802d03820812532ca2312ad298e01c89a30015298630882b687cf00e41f34a5f89b611a252ec3d1141616142b8840694b717fc2344a59818a030c35a4a578562181c2344a558a2a126a529c6590cb6101a48dc1e712352946063862d05911bee144828100d109f613e86fb00a9293e0b8854e8d9b1b3402a4a4d81660ae2525c0b5057129262de8a2e948f07bc16a4a4583b60bac15b4a4383ba0af2520c62710411c7638e83f2947f108c1264a3d8a8a039a51dc17b01cd28e61dc846c946f063c0a04a358c2615f2519c047028128c6052846a945f0efc2bd4a2d884a05024d4c64b10ee22944d48a2d0b7a2322516c64b1192192c43b88a5135228b41df8888945b184c2bd4443895e110a515c5bd0af928a60f382d48e3f0f0c2c046b987e61ae438f4a27808e0932512c263036a08ba511c0c101cd2886110824a940715ac50149dd8ad6277250fc01f00420b2a507c4f3141d2876151835b0609286e21085a1080d2866262811c8747066414582f10745285e14f82b6942b01541ac8a138da21cd43824a1183a6002a507c45d08f12836325856b0bb216dc2c386930b5215f40f481ed06c207641144a0b8a56282622f8490940f034c0344a0588ba11ca501c1cf0af928062b6857a93ff023413080688e330eec38c87390e111abe357871907e527f606b83d1092d27ee18284c70d3527e62cd85e304da099c18149f787a225e430c858a8d0301d4039838c82b7056c263853e8cff114424245f78d0217dc33f49f58bfa180433e49f3831e064442549f1850a27124f7c62b069a0b224b9c19b12e527b625789b893d7276c03489e982260dbc18249db8436276a4e3c21b138d279e141839b04d208324b8c2eb12e127961e0857a93c718e416b49158d3e24524f0c3d10935277e10e83008e371c6c1f949dd87a218d42c549db86da0c0a4ecc30d1071275e46083270fbd2756089816293a7201c18987ca93a30dcc1ba8068939f194432b86a4939b1a744e5c5310c621a524e4c2a50015271e0898068938b072c10249c38d5619ba4e0c21d061126fe19c8343136e0c124dec0b10a0e26ee22d84749373064408049b78ca2195c46749b587060c124bbc2a302260dbc4bb495f86ba257a4d9c51b0cf92646182830902a626424d8c27f00d126be1b882d6935b07ac1b682d29357186423a44438886159a4d4c64d0c9e101a475c7bf0f8a1f1c3d3869d11d5269e18f830b0f9926961b4836b00d1268e10681af041d268626d854e933f0d6c16b499d83d601a24cdc3230f45266618f83230fc9265e2578191020d26561828993854e002a4c8c26500d1263e0e7820a931b15ac2bd498b83a20af24c4c1dd0b7e15f24c3c1d1056d26161e089838ad615fa4c0c41d083619aa4bfc1ef041525f6266840692f7192c335497987a218d424b48eb8c9623aa4bbc2d712eb182c18249738d460e924b8c28503ae083a4b7c1e9109d25b61e0857e92d7072c13f81e5041125a60f382a505b1259e14782b092cb0d9c319869292c7002c4b0c3b107660f9a4afc35f00d1255e0f5895706c6257630882da92b7097c4acc15300d1255e1b182d292ab0a0c0f5820c92a70a0c0344951839a0ada4a7c3610609253615082b69297117423a494987d20f9c20983ca928f066c08049458ade002a4a1c45108d525063188494927f0f442c546e58e761b9249ec28503ae0bac102493b8b7e19b249cc4dd08d924de0ec8208926b0bc4142820492670bbc17887ec92630f041f3486190c2002a497c9110fe524b63b4888d00d124ae4138753001524a634e884a924f12bc0cd8106924b0bbc0ed820a924718c4348492182b6047248fc34d0cf9247602a83f30d9a1cec38d491b85aa0b640ae80dc88df1864237857e923313ec23a48eb8cda19bc2dd88ea922f141c33749158c9619b2489c45b092d24460ed8882921f13740ba854a921b194430f490b8ad6161a484c15701b5241e28d854a920b145433c49038a0e19c2480c29d03de0b542c5858d0ae209b42f148ff82b2133247ec4ff09e2101a47dc45b09211b0602a80310d961ce436048f982260c1247bc0b505791b56021824c8d7f015435f86d491eb06d40fa48f3877211aa478c24d049206c411748ef85d60e7235ac00500aa1ac439d86cc8d67001435a86b291db117c24d48eb89e6140c20348e980b2016c1bd48e7800a0fcc35987370e391bee36587390df5239617e824891c7194c32a840691c306540c3806891bf065c1d048dd836208ac46dc4030015236631688d7818e121a46ac0cb0a3a0d04469c4850c0e0b22468c3c108e5) (ReplayFast.packedGroup 6 0x265256ac87b10ae23f43af8ac30b72220a290c5230a422472561c8fd0442196456182488acb040c19685650fa92b3e0ef820c8acb040c18b85651051126624c80548acb1304142856495731db428a849293bf18c434d45658206130432e846315be277c25a8565004e00ac02f87710e7e029452f844f08a21db42498497097e18c429f45658cba118c2878aed154a159454b8ae493bf1304081875f13bd298e51383c50b05277e32e84630a1e282c552856513be2b84021850b08421ba6005821d0491159632e846315be2bdc4af44c1820621020bfc05502fe126636587390dd1105631a890a87e728441264103865a133c26084150206159424c87d10fae1f4c3ec8785014a254c47e859114ae11a423685ff08a600641f986628acb189c2b2832f032e1eaa24cc4cf0932254e1978783014a295c234846d038217fc1dc86630b56238e2c187c08933133c23182ab093220343a788130f1223f40528317100e295c4a988e289330a1424c495385120a040cb806912be044c183823b017a04e224cc4cf09321d743b2873f11fa029418b875314ae238e11084690382091c2ff8ae891bf016c02c83848aab2ba41244499832e133c231865d0aaa1264471895311be1a8418b878b1076029431f8a5708da198c0e083b915dd254e19c828f05920c5c060878b014a29442348831089e25e441b48e3851e128c2ab83a106720c5c3c58a511061155621984350f2e0294234846d08a20ee444884a307c112662788197093215544af88df0ab22ae447e82210cb2264c1814499888e12622aac19709e215542ab83a112be126601b8ad48207040c24c4511865e1e9a24cc65d08c6282c24c85108e33176434944998fb21d1c25784cf05060a2c178803900d2249c4a980d50ab21f7424c83ea8a231d1c3e98510820719742318a0b020615963138add148220343a7881311c5040e142810289330ee456441038cba118c50581031425124e249860f093114461788a6287b718d41e8849882070aac32e8463006a0c5c197810307b62b62081c32f01c6040c5768ace87b70fd41fe851082070c5c155865d08c600d419c84af14162bb438c89a512be2b5c403883b0a2a0a3c16382c90c7e19ec0ef80c10b9e27b40818837071e20d42b5856507b6162238cc339086e10cc4098565051e0b241c780c1020500d62578a0b088e00d40478ad5008612fc2b2838f017e042220ac32d0982133c57384150fa21f5c3e58785014a259c234846d0bfe114c00c86630b5a0fce2d8871907e5105626784150bf6189c3c48af1814a11a220ac2850829265603481131329105657c841515e2009401489370ee9105632e84630a1e064c1448043006e2bb409c808f098a10542854af98cba118c56f84cf06722bdc57d895f06c2006c3b1875b0ee21d3c39f8781051e0b1c16480a515f12bee19c83170ea61e2c4038833104a1d4441589a5014a0a3c16382c910762be652b846d0c7e19ec00c81a70cc617a42ea89a102f2296257bc65d08c6143c02d81930512010c5768139098a142c1fd842111ca23c2573c65d08c62b7c552850f065a13045058af70e8e1f2c3ef8627051e0c5c3e68ae715f20a2c14182f1007201a41cf81130d4a273c183830515f6184415380ff1532057c34d4af9865a1f7c313828f062e1f34573865d08c62be257dc13313292b9e19c8ae7058e1f740ef87e313ba1f8257bc4c1050a130432e846315ee2be65058a1385e20e6a1abc35714260152368c7350da1113620a844c95ef0a1457b8af9004a2bdc32e84630a1e282c56f8af9004e1dc43a7862715da0404253876d062e1d4c1b087810a362b5a57cc65d08c6282c56f89a50d4a2aba57bc65d08c62a9402b8289006a002c57ac2f113452bce0e08a5695e31974231850f099e0c5c5768ae50f16201c052896708d211b40e085ff0772198c577c5ab0b0620d2572c50f15be2b94097818500d2086c183c3070c2e0c02576c4cf012e04dc52b8469038217fc575c24d15d316ac3314a418c462902573c33906c21f9c28d8a8893bf2a942878ae50266002c4c989de95cb2a945708ae50842142a572cadf154a143c570850b084604e4571c9c704912b864c984c3898613141824adf87ea0ff42854add8c4a189c40b4adb906620ec28d883095b31d0c4af87ac95af0ce4544878112be20ea56ac08f0846010c2884ad3814a1e0a1e5c3b107952b461b083a0959f009c012874313da1cfa471c4a311c52b3603986c0959703041654ac988a2119a563c659080d2b161dc8582958704d44c98308958317fc33144c19012133c260878d014a259c234846d038217fc1dc884d0cc62ace2d585828983213c01c832d0f9e1d5c422883f099e118c32e84c11092114423383b9109a15460ec8982898315442604a5d88a211a24cec2d705aa034c4ce4a0b831e066c28744c1894e18d41e88ac10a16130425f84908bb7188c4664551895e18d41e88a0b15820fa452e84070aa2111c2ed8ab309312b0620d841507c1241631a83d10ad6161424c85cf12092afe01c810892a70e7c1d2815d12a52af60e0820a95630d941b1806891c71a8431885310aca105422388e315612aee313881c95730ec41d983e0956f0a2c4a94ab586ee0de40344ab381aa01a2558c9a50d291a66019808e8d2f1a643058696955f0bc41d24aad8546)) (q (ReplayFast.packedGroup 6 0x20fc1bf8845006a1d5c1808995027a044c2aac28713610dfe572830104be040c3ab884506de294a180cae514160cbc3d7897d02061d5c422883f0546155426d884b11c2086c1bf83008aab15543c6832f0f5e282c3ab8845107e2ba40e08a630de613041224a678c7e198a505cae512fa054c2aa878d065e1ebc0818757108a0dc41b6885300d2238431f80811096136c57481c115d525f62aa81030eae211441f803508c60aac19787af12fa2b941518adf138e143c023823f080e045c18049c794c61bcc287497d8aaa040c3ab8845006a118c1558ae506da0dbc03486e98086143a2aacae50dd2040c1f982a30eae211441f89f3031a060c26d89eb00d218f432d86590436101c02385548dd30fcc0818757108a20fc01a865d12fa212c4e38adf0dd21bcc09e8113022e2b1c2038657082e1a9c57c49c782061d5c422883f006a0db41b78a0b00d125f60818757108a20fc01a84db12fa1ba437989c7027925f61b6836f00d2010c54388fd012e2bca081c10307e50bfe0ec858282072024155810305e62b943c68757108a20fc01a846305fe25f44ca8a67107e21143ab8995014a259c0e08a9f0496086c470884b09b62ab623683b90b06213254fc845107e08f418389c7822e271a533c2ab0a1d271e354884c92fb1e340528757108a20fc01a84630556259c0e08a630b561bcc122850f04362384425872b89b62b0452f46f3808e2ab2287c0bd02810bfe3ab8845107e00d417f825f0a1d0bfe19c878d05fe0594052828f0c4e0b1c0ef8a6685ff1e3419c80a5051e189c3ab8845108620fc3aa803514a20b1c1648967018a070447e804700862744429863f0cf62a2428a82ff09b6110a17fc66308d216ac227824705fa0bfc110897c888709640d384d70a4a1cac39b86f303c5040e404810315ca20fc4228757138e2654221808d030626c24cac04704762a7a221c8450eae271c41f80350cba04f456381170cae196442986a7080e110c42584db1329110e221884095f3159c2b184a50a81271e4e38ae495c703040ef82ca938f1d5c422883f138e06340c1806904360c1c1bfc12d06fe0912563c00b13262a4e10e83028dd3298c3748a93008e08fc54f4a9395c604f2374c0430dd1271e3ab8845107e00d45498a8f138e011c53189c7155b090454fc993060e0c0c08b8ac6938f04f44e382449527010c543809712ce002c0e08a92952f19641814a638982091a081c103006a2b9412f8757108a20fc287c50f14a70a1c03446a98b8216e4203450f82a6056409e80470476264c529830882072b9440481030eae211432e850f032206344e886a88a1f143c4044a0b808623f41bfca1110990df61bf806306f91446223855e8a1f040c3ab8845006a197428789d10d4d143e0218a8711fa025c0e08966820700d408185110a86143c57245118a220ce43138757108a212c18b8823141605940c6854f13a2214c31f867b0bd2198a505c3390c4e0a3c42582c703be144418b88230eae211441f803508c62a3c47e804313a2214c31f8a890a36198c42485ab109e21344ee8a6291fb04f417e82448a2300d426d83171046040c287c9f310960ce43138757108a20fc287851502c22a244298373152e01a2287c5610ac612bc07d8a870282011c225410386720a3c3138757107e0b1c54781df040d00d61968103006a1f3c28887d90e8e1f4c28783170f9a0a8c50588fd0cb20c0c113800a94172a7c505850f062e1f343ec874705160a0c4e7806902262ab2532c3fb0455282e28787d90e8e282c3c280a505ca0e6c0b28193030a29940344a0b8a1e118c32e8a0b05ce0e6a54fc50f0fb22be418b82e505160a0c1cf8185153d2be628789c985ca0e72287c35b062e1f3201ac103006a2724142850e95ef18e406c82d695db185c34a455b804e00a43c0863305b9143e576865d08c6143c172855a95df185c16a455b8736156c1ce4aed86b62b824e4c03507e70cbc3d7403582060fcc4e4828500692a7e50d80690546009c01482d2943720b454f4035832e2b9c18b835b09e2133c4168753104e2ac402180350f16029452b81c1049a286c122403586b620b43a98ab108c6197415580351051272608183f3108a20fc47e8aed1392097c1438757108a040c034836f15c92bb618b882315bf0a8c561c659154b088418149c987e6211441f88fd139216e442649c98eae211441f8ac315c90fce1f9828507e6040c32e89c9154a0c5c3a94aa58052009c151835b05ba182c3198aad0d4a04bc1d049c987e619742318adf154a040c57682e507360e740c981850d4a01a431981eb13920b52576c65d08c62b7c57b8ab095d3029452b4ae785ca0e6a1f9c3f315cb0c5c41143f38cba118c081875715ca214c311863f1096210c41e875515be2a9426786630b6216b41f98ae7132b18fc331884d0b561d5c13f828703b228d44ca4ae78c7e0ce41b6836f151219ec034851f0a321754035891c87e7133c32e846302061d5c57288530c7e198c42685ab05462b7c5528ae70986142c21183f295cf16ac1b6836f00d2010c1f94ae585462a9432b83710606130610e800a82070cb408184c10fa92b6632c859b0b422b643494ae1865e0c5c3d64ad98c220c0a56ac11d0609159618b8828898313042b28103065e0c5c43d875f10ae20a43da88fd0cb22b54140828912be) (ReplayFast.packedGroup 6 0x2a5c00449db8cb613324e3c493092a18d41ea49b1854e10024d6c1170cb628724cec41f08f1265e210841d08f125d6151837112b7195c181494f8cae253a140c281051223aa480c61112e923ae4af806902260c1a43bc2a7061121d630a847690e3187423c486d851e0b22434c28f058d16262c4860d0b1921961d8847890c3086c10e872f00d1217631b890090b71ee4475483f8c5a209a005c771001520363be883e8f231cfc3c847f18e9e20323e9c7570fe11ece3a587d28ed31da443047598eda1eca3a1c7790eb11cee3a1873a8e731dd439c47378f021cda39ac7470e691cc63af873090af193c4ad44078eca101a393c7630e4d1c1e00d8706876700ac1d943a78eb60e9a3aec26d132d1b4601486d087a710d41e943d5886a0f52397c7650e5d0f3e21683ab079d101e3ae840680130024203400b90d2002a41fc87500151e463c8800a901b203400547f1907e002a3e9c7f100151ece432800a8eb321c4005473b8f66002a39cc86d00151cde43b800a8e6b1f4c005473190ae002a397c85d00151c9e42d800a8e0f1d6400544018802002a1d9c3b300150e9e1d3800a876b0ed400543f787ee002a1d8c3b100150ede1db800a8d7b1c1c35e47038e0e1c0a37bc7070ded1b9e38386e68dc71c1c37140558e620152002c73100091c6e398872e8e2b1cc438a46b78e6a1ada376c7370dd91b7e39b86de8db31cdc36c47138e6e1c4a385c73b0e35100e39d84028dfb1cec38546d78e761bf2369c73b0dad1b2639d86c88d971ce436546cf8e721c9a02ac6d300a91b2e36580548d771b3c02a40058d76001235bc6b700091af635e8004932f1a242cd85e292030b84480499585d226724c9c01f14b1262e3178a0c930f0a8c4f548eb8f6623aa46ac62d11a925f621c89f892c3196c4fd4945876e25124a4c96112911b0600e86c087e70bc41f9496b8c6a27da4adc45d14e125662dd8a2092ab0a8c4ed4953854626b2492c2a11315242614b89ee91fb0b944aa48f580722492066c01f0199078e01081e287770ea41dd4529885e14a2292c42f0a49149e21785268063007401843cf80460f3a068c01f01a1033e00f80ce889b10cc226436386e20d8a471c43913fd1ba61508986878b0ec41e2403b804a00ea225c43308951126219844881bb009c06e40e1804e038206dc02701b51b4613188f48bc310e42f041f5805207d229fc4370a7d11861da8460878f0ec41e343c987620f222f1c4390bc5179621c85e48aef0edc2bb4541886e150229ec4370a790f4e1d983d287ab0ecc1ea40df804e037a2e2c267153103d601280f4898304cc50c415b886e056a07cc0271211023607c808d15c1110e0ec8834885300e4444437f8d4214c42b0408d81f2023419787b8811b023421480f909821b44046832f0f561ba419780f90f8e1b443c180a512ce07041bf8a6708da16ac1dc88e286ff0a3c1bf863f014a259c19787b70f621d0426d87bf08860d4c3e187b50f8223f43de84a30b8923f6063894301ce03a400c8acc91e318d41e88584904f114406384848dd30cbc56886a10f7e136c4a946d1811a1b44173835b07351b4607c86d101190f9e1e883e68da3130419787ab051e0bc41cd833912be0b1c358c033159d17164ee8ae31209143e36880548983189c19787aa81f303e426088f086c718cc32b869a81f30d8c07c808d006a118c1558ae70dd22ac2260c363011a10a61ad8ae686c70d8c4098627051e03e43cb808d006a029442c8429062e20b44b3850f112a10dc21985630d4222941bf81c110ba110c19c84c110ba264c3cb8813086a10dc18383031212184c30a860b0016126c0df889103be031c165450f8382217452f85ff020616ac531436386c6256c1b1831701f200d423182ab0f1602944b381c10a1e011c02185c48d5315ac2be426f83da09ba2e2c463104e20a441b88350b8a101c3548247043e002a2e2c78b0b8a02f409d45c5904e0454005806912d607a401689dd01d2031c4184443814a18fc1478a1f058e0b2433d8a8914a2069c061825903c6110c378846d0e760064201c6b100090d8e07c808d006a118c15583630806203447e44038556118c01a808d01f20d8c32e8959076e0ec41fb84030f2202f405281410276259c0218113038201a410d82470afe17124adc317100d256615588fd951e271a1b1c6e912bd03e6046803501f20d8c478c31710590d8e219843706c615962af84af10f50d8e32e82f1074a0e6c1b086a481f3023401a865d01f20b9c1cd835b06c60d945588043027a047c1fc8405080223c400585c5142209140da83f3806627c207cc08d01f2284a1bfc35505920534544410389b6198a07cc08d006a040c1bf89a505e20e9447e89590cba0fcc023895b00d205840ac815d027603e44cb856492b70bc4132824703b2279c01c888292b319741f9804704862564034816102b204ec10780f9807203e4225855e92b309a410343f3827a0fcc0ac8385023e09941fc84050802091450885c491fb197435248e58a861a921f9c13d04920564132838486ff040c02c8043027a047c200800b00662bd2081c65d12be010c47e813d02062392180c4db14ad040e34c8a9503b2105c00584030b8902361f9837f0602040c3ab884515ca1bcc04682a313d626c4305815112b207f416e46f3811a256a1bfc3f315ca))) (q (q (ReplayFast.packedGroup 6 0x309c2ff848488872f9441a43358886208c1428231045e20e43a8882b040e082417282f1005a201c3c5828f0ea60b2c16480eb01d2095c19c8165028e027c1d083350d461c0441981790a1d1d4e142820705e21e2c1728807018e2e74418422f986e20d441b8829104630cc3e681d9130a20bc142856b0d5215fc2dc83b9153607b40f4822f048a30c4411882d0ea62b840468043187306140344a9b83b226144178285126e081c4ee803905d620c43c58a9b0fd530de41a88370ad620a41938bcf0f9a07742be8bb117260b8417788070f1624ac61b81e9047a06fa61bc1d7125607a41508209057a00b404b80e901da0304063817b106220cc251896a986b04ec09c8423009530ce1968c318fd60bac0ed8b94955f063c5574c2f8a122b32576c3670c660e7c1ce8aed11c530b603b80730a9930ae2e885f4985309c41064c278c5612142448bad0c0e0f342e782cb03be162441b4c2597be2e52611c05b0075308606380eb028e294206dc5310922124c30a80db02ba1a5260fc4db0a9530765db86cc9837181c2434c19816a246260bc09b0146100a60ac62b0b16077c4344c138c1e11da576c15102aa2bb2608c5d50ba22472607c451181b029452f4c0b81220332576caed05ad28d651a86709813125c248815f01b5301e2f78af30c8a19ea0b0c493092e2a0c30e816115ed30160eb82b698070b5419c85f698030f142bd4bff8d961b1c01f4bf78c8a2fda5fec45109052fee1a2827507192fe622d847297ef191c48e4bf5815e0ae25f9c02d04e208125f8c5710c3d2fbe279847497db191c33c4af388822bca5f5c0c714a2181c2424be987761af43874be78c9e13cc3374acf959e1f32289c1930a252f965f2866f0ce6193c5ed4be5905a13dc2848bdb159a2f8e326866c97a72f8c56785bb17a52f8e33686730c9a2f4e41684f317a52f860b880e697bf07344954bdd83a6236a5edc82d0b6e16f45664bd98ad6162a5ebc0c10a2a271a5eac61d08e92f4e2818acc97a3076c53e4bcf86462f3618887ea97630c445d84bc984c62f225e5c80d15270a9c5494bc9836a08aa5e3c64910712f1614783430591267e0eb8a168d930a8c4cf404180821b243664bc38e261c7254ec0e7153a152a5e0c6110c36161243ac8750836282a5dfc6010cf5281e1738ab105aa0b5c0f98a06977b0a7417182d89777089c0df4bb9854a0ec25dbc2990536100a5d9c3c1176615fa5dac53111f52ece30c847697630c8c19387eb0f9a2ebe5ca81d112552eb6314851b0cf12eae15c82bf0542077439a4ba9888205e44d04b638d422d8a5d3c34d16212e9604b846a9747012c0a04ba191020f444594b9f88aa11aa5cec83513ba20a20a2c145029a152a1a5c297018a0d2a5cdc0a30d652e663a087b112392da62988b6896af1c2c5ab8b2f12392e5e06280e6972b0adc5c9c2a112552e460ee82b696cb2d941cd4b8f86220c5c3f64b8d869a19ea5c5c34d05f52e262298466970f15d42d44b858bae19ea5c1c5150b4a1a6a5c0c5d10cf52dfe27285b10cc50b7e16f829d056e2df60ee8b7b83aa1cd25bcc42b085e15225bbc3ad0752119a5baca1f0e992dce2d58661147216025b8cb21167e24725b7c7d70e8a1f4448e4b6d912e21ac3b9891c96d726a43374b69894615825b3c45f0c3d278631a89e096cb1b545584b638a62158a1a5c34b05912d86450800910192d7e28a867c958322345604b5d8c4a19fa5adc64d0c9e2bfa5acc6270fd12d5e1aa83530d992b463cb864d0c9e2b425aac4b908d22d4e20784ea8ba7100c35986cd0ba61c725a8c3af052e202a5a7c4d10a95007600f801d01d52d3614e82df05712d2e34f86a3118524a6494885296931034205846c968f0ed41db861e968b10ac217854c8e4b10f426c8548881f11a4207846a89d71ae439284ea8e4712e4365850f0e461cb42928451128611a420784ea8de3100c3784b43824a11a25a0c4b90a492cfe1d683a908d52cf6402869f0fd92cee3f38b3991922cde2df8670966b05a40a680e68973114c25c846886a319240a683509667051c0a4867c893312640c04b31886210bc33c43af875a0ebc304434f8c920d3c597c5d50cf52cb62e7858696570cf433e4b2986720e6a593c54d0bde17da592c45309a211a21a8c3510cf92c8e32685b70ce12bf64228afc9643007c00e80e8963f0d141a386ba963b16f42db8afe9637192419e8b0895ff1fdc57f4b1985aa0b640ae80dc962f05ec0b787be962b204c00487f09627028426e8468962319245844b0f853a0ada586c5850b1609ac2f14b0b89a213643904b098c5226ca583c6bb0e260f3a582c15902c21332536ca6d09352c0e22a80c301292c0622a846895ff00243d94afd80121f4a25dc67d0976043257dc6d70d992b3e4168ace95f30a844064af58ff21ba43b44af3887a2472575c0090e692b9e30c849095a300243c84acf8cde19cc326864f0b862b36004892a958f002439d4ac180121da254fc5150a952a663968524951f294441f83390a2a1a52538ca590f4e0c343d64a638afe15f420e83c494b30c3c19287cc944318ac1634a138c5e17642c24a1182ae0382506c0430489282e30a847481ef082407b820693ff219c449876f0d6927ee35f873293f317642b885a893ef0e9c39386b493e3159c345855e93df0a1450949eb843a) (ReplayFast.packedGroup 6 0xc241838657070633ce170899e99e322740f7881294430a3c1a18a2099df0f041f04ced8cea0e0a674c3fd07fe0fd419183290fee23dc4ae4c4b8c5e312a536c63514d9335628484f7001131f635181970a02158a61ac69f0d2d2a561758950938331cc63e80688bfb090c0038069022630d22aac14b01cd090e2fe8007043a090c4e08a950de6072c2aa824b022633a24e0c21d0486335418348778c020b1a2fec00713820024121821d19aa21da166c0af057d0b1616685fd058933ae2b981f10c6e162a674c4210279235e22888d699cf196432b85e299cb09842f14ce396ee02742014ccf8396001c4e0821d0486333c1258cd1118d27ae19188088487001c4e08047048627aa66dc1e91521097e10e80071382097c4f58307008e33560898555800e155454a425f8486001c66a8cdb02b2097c54a4cd5800e1bcc66a4ce18ca2245a66fc4fb0abd333e0e98ccf04951c7e0e985c10e3d337631f8b0899af335c1c64cdb843a001c4e0813d10ee14140044ccf8b72333a66cc28f14a1335e0bd899b0f0d090e10e800713820a9c02380430012257c4e8857510ee19640ac8987070609a413682430b51335610e800713820a9c0e58a95141a011c004857510ee09a40ac806899a7001c4e086510a0e19c4668c5c30b760022667c5c1001133361de850508e5332e33684210cdd332609d813f0102012a663c34d1441331614f82b8998716fc32786709383045c32d89b11381330630c857c954b0a7c5524cbf81362c0265ec651164619c42de8b1498bf32b462f495b86c2256a1aec35d060d2dae2808b6a9977113c2344cb98ade073c10081be996f089c43b4cb58096045409e4cb3822e04f2658c4db08d932be0ea82bc995b0a843f8425b8cfa096c33c48778cb221da655c65b1953045c1824a978b422a5a653cc7305aa06fc1328380994b0b9c16b4a91854e15cc0e58a90978b18ac5e24b2d83be2cb2651c11713b5301e2158c0696af18ac5ab4b55967e2d524fec63913f92c0e04d8b02977715d45dd4ca18cae194c32a8acc993f00a401585888b9b10d421c85888b8f171c1fd85cc96af2cc45ab4c478856311a391c42f0e452d562178b548ba710c42e94b5f8bf62d7a63ac62918e930462188c1095e710ac57948d38c5a234a5f5c62d17d51486217852093ef1c1c4fb48fd85ca23f2537c2e514dd31e61728c7897331edc5cc49eb854e27aa4fec4a713f9246e003891a98670c6c6194b0385362c0a4c5c69f131531963198c6497770a9c5dd4a2f8ad628ba64ec0b50ed12d2e057879092532d2c49449f98ca627e2509c57114252bae3ec8aea959b20b45664c318cb230c25c9c29f1725326e20f804887ab00ac1ea4c998c16184446e8302992f0c8c18f8b3b119d05460a880e0992b08841844c938b7619b2648c0c717c1323e02c803301c2041a646c8a500121cda623c5f1188d322e209844a991316ec3394c8786ba0c240d8822a990b01ec03c85f4990718342be4c8183de18dc5ec4c4985163122627c35b05460b5249fc639188923f631b81ef07a224fc2c5828b050623f249fc1ef127e186c30681ef189d31e663c851315612bde2db866c91e715a430188f30afd23f630d8af687a700ac1e9403b80b600ec47e4af795622bdc0344c7f811200ec1054c7d854607ac1b682d498f714243394c79873a0e7c1418ada98ef15cc0f4858698eb146c58485ff090531ce16c815d05a931c63d1878706461e32637c63f0cf131b6230861e98d707341da4c6988ee11d420d83c698cf009c01482d898cb07ac1bb82d492370a9448d4a29854a28a2631c1ef05b13146628880306261f92628c31706361f22627cc4f05aa083401b8ab094df0a8c1ad82d705aa07ac0f38c51050a0a2c03488eb02ae29bc1154c61839a1cda4a8c2a112a12b1e3288ac698bf0adc62ec1cd0fe1316e267866e98b3173c2c44c57909209e43ee4c55908e09e43ed4c53909a09e43f04c5195b60e6a627c02500520832626c5a10455312e21c84370d21312601b820e988f2bcc2f78598988b055c06e4c43816212b423d4c418a5a195434a4c3f854a07c416c4c3d89d22972529c2a50765022610380890415097e12f8a5298770cbc1908850987315ac0e783b30b152b1e14f830492bb1ee456342d392ba0b4a61bc623068619f22c6c63507a216325b9c4db16e62f925afc44f0bfe2d7c2664c318ca2196c5b0426984ca09a40df4c2f8b7e24525b3c6550c622d9a4a6c1d5129923b620087590766009c31888ec984f002420382a9168d2f9652d86629747135428c854a973b185423c42db85e20a2c1418ab100d2034c16d4b958c5e2e524b9c2f1050a25ca503c637140d2e562ef83690d2525fe174897e82a304240a8810495b7064c61c422f845e189431388371062201c54dc1ef173908be11788348ea30f345fe4335905a13dc61741fb83f60f92117c335045e20e441b87510fd6269c3a9c5bf03b21aa23a8c8370ad620a40ed857f130a0ee44178b93057a025c495894303d227744184335906e0cd40f4892a866b208c19a87eb08872f7c1758b94866b208c1178839066a1f3419587ad0ea6110c351869f106620ec5ce8829106a20c456d856b130a1aa42bf8751105e16f433483b9040e082c4a180890732025c5d14753906a073c495475185ca0bc4403878b018e)) (q (ReplayFast.packedGroup 6 0x2b5a44cc05d1329225602e8a82912301744c8488d80ba261a43dc05d12bd217602e885c80d30174034486180ba2382422c8cb0646213a416c9eb103d204e27b85bb19191fde32b82a715091f663f387b9865a233a3cbc1390282131408f47619332214419687ce8e5f30ec3e283230f5d173653d88ce8ad3130c2038b468acb30e4103455d814a28ea23fcc3918fd10e62b58b23161910de15387f0886b127c468443389e2103622f8ca287ff2c8c5e443fd903e205428387aa87eb1f6c59b88aa83ff152c206854c83f722bc3e2850509ea2d820e3c50709e6140c4ae40678182019615182d880bb33c4033806503f621140ff87f700ba0ff440983f5105a0dec18687d9038e2284416829706761cbc37482ef0f2e29441ff8891114a26a42b243ff86760a5c16381df0592030421a84390c92227433e8a6d1122294423f87970c120bbc2b48c050c22163a1fac3fd038e22841fa8c310ce219bc2ae843305de1e5c0e388a1053e0fd4618884510260ffc3ec85c904f2076c15e8097086e229434e889502f60e340738339018e15944484437838e0fd4618806700ca0ffc33a838310c20c0a219c29f07fe0fd44cf843287fb071c45083ff07ea0b8414e8c0507fa20b4618867108670adc0ed85c887fb2114170829d180a10ca02ec1ff0fee07ec422805d105a0ff4219c30d0fb10ff60fd81ff0fee01744168845086a10e41fe861b051a184414e881306760b1c0ef876087fb07fc3fb81d703f6017441685cd111a133c4228c05057a0b8404b881314ba0cec14b8891059210cc163405d8b9a223426781c7114221140338065086e0fd421c8c31053e0ff43ec899f03ae01741708a790cd2025c2608a5d060a2244491838287fb09e43dc405d838e22841fa8c310cda0a7c1fe806700ca267c0eb805d05c229e428684c10d3a26d23dcc1c711420a7c1fa8c31046233f419c838d064a1ee4280889502f61e5c3b2c2ef17e917360e388a10a0e1ee442285cd061e20b22e6c1c71142141c3dc88450b9a0c943ec45cd80ca075c53c872f0982087467a41ff8b9a07fa2b2c4370872277a0ffcce9038e0fd444681ff105a30c40fd8845114211443b2856508cd1d960fd8845063e1d943ec48598a021aaa3b2c3b9038e228444c81d90b7e160a2b2c4cf063e1f642aecb37113107fe0fd830b108907ee0e388a103f62294325869f189622720fdc1ff00ce019433a81fb1a220e120fdc1ff03f6224468c87f706720d6c409886d10d210ce06081df0ac907ee68981c7114210dc219855d18fa1ee4351867503fe10d4033806507ea10e416083851862227444c887b178207ec3378a45111a133c3fb86ef88a2029c234455d83fe0ce444a8b11105a22741ad88131a321fdc68a886883ff07fc30888590aba1e5c37788910eca1fdc68b88130c76031c1478d1505951bbe37781fe9547288c249455d83fe345c2ae4859838e228421b84391869157640981ff10b220b4687855c90b3182c30883ff06060c1442c88619792340242cc3fd00ca27bc0c7811c8ec3163c44e45e98d7a1c5a2b2ca6d113907fe0ff8d0087c3063c4f741ff87c2204c0ef81ff0aba20b20ffc3e10aca07fc3684565838e0fd4618843500ce10e4181861b054e16140fa455d838e228414b8d0d058d0f86172889d086a10e40f782d50c36163a0e3c89d038e229431781ff913210d421c8aa2838f2184422865d086610dc33a85e90d4a07fc0cd81c70fee33bc44680350ac907fe44c8861108a2164677888d0bd219d432e86a507c21574641889108a221ec3cb8861108a10d42198761014a0c5c518882d07720f9401680e90182031c409835b05a607fc1cd43e1913221ec21a843307c20ee4677888d19062244228879710c2211451889430fee025c5e84d1985d6254439748598fee0bac42c4cef9132346443d8435086633ba68cc6750cba17a435284a910f52686142808c8bd317a43fb81c79132218442282eb038e346242cc94d0e5d1d9652288988bd318fc68d832f0f721d843118861108a1d9419687d9050a02341ce8165032e0ce444a867b020617a44d047618c7e218442288590eca1d8417882e50f2e204c052832f065a1ee43ec8b7f050a02340b2819701ce2254062810317522c942d68b569a3717344464ce99122320e44c8d190ddf18d444e45cd8dde22720fdc5cd086a10cc0fd46ef886a10cc44c85cd10f607ee1e081fb1309071e0ed865d07fe0fd43088c831722172a002c0050dde071a430cce9113101760eb829f0eca019402e82bd10c233d4098824a99d30e1c3b2806700ca017421984371a321834308860b06220c8c1938329105a1fdc3ec87b9133e07740ed8ce905c2025c446886116e633d41818895026604ac1c186850ac5346621a84391546227268bc637113934560ef85cc9a27204c688c89d03de1732687c1df1a01321e643830494db10d421b843914d9343621b843906720d3461a88a49a170bb4526493f85aa24fc1694d0985ce063c1cd4d078b5608e25a1c51b0cfd048e0918b4299ff02bc67f4d0583aa0ed2681c29f149533c66788d018b9a227267fc29d05c60ae267ec29f00ce01941ff8303060a08ac26081b1057907760ee8a7899f72b9c2c74cf982fa1afa67bc1d714f9331e14b8cc6969b02d45a640db8c62036a678c62719e133d614f806700ca) (ReplayFast.packedGroup 6 0x1a24fcc0090e71271611089f8933716fc2c0498f83ce263a47dc53d0d3523860ef83cd18b1204e190831f086b19bc665866d0f8e204c3f340dd93361e32045c621086a022c3138cd50d420374680881d0a620d9c17286950d2e185c32989c481bb022c21a8cd50d42189c071862101ba14c447088fb101d0376350862101ba2b724e2cc650bc123ee2518cd281bb07bc1b382e511c20b4c29980dc86ff12740cb84fb06fd23860f7836705ca2bbc34a468d8c961a74348448f9216220a1bbc4a307a22b9c2c542cf8bb215c42c7408b81162aec311808b0bb6340421a862105822c44427884506161a7441b83711395022e04582cf0c4e20b2167c6230116290421a869d0c4e20241908b6b0f55022e21a862301c61884160848f0b9a2c445ca80d906e20a8c2ad808a81b30aac694408b8e5e1d840458ce90a620aac34d85df10c203645c78323011a29bc41140d98ec221441858d1a8117127422d8adb0a62127447d845b0d1a07bc4e380d9181a1a6c1bb88e1059e21841438cdf0766022c4e24c0d8bbe01a4430828719be022c1d981cb04112e5631288490646320a247c2c1086a188c07186210cba123c588869d1906272c1b88b6b12cb345c190830b0f59123e429831f06161f9c41d8cdb0e6d10d63108cd50c4e123c21a881d06ce0b945148742886b123c313862519aa10d4459881903de0d9c17282d3004e23f444045fb8d3e192c3374435891e189c312843519aa17ec3108965102a2e54606881e972b10d4313862119aa18942478965102a1a7c3258b9506c2274c49d881a972b192c34f8b950c4e1d3c56e85fb0c421a5429d8a0700d20e840c98b130f55259607181ef06ce0b9462782d305aa009c30b89650d3e34bc47e8d109a5f22e418b88309a5b22bc18b882e891f189c312848f117e22cc40c81ef117a27744404d2b8b8608aa247c62719aa188c3108b11091e349e4278d2186460c8418f830b0f861f8c41b89b50e852c4615586130c2a192c32b8b111a4d123e3138cd50556123c4168d2106e234a66928d2790a22e3c4114d2586460c2c41c4d2386461f4a690c43519d202942fd8d2114be2142690c3230616266468dcbcb107133a64238323115d123e313848f1a35216e185892a891f10d466a885b06e2347c071865d1906123c66a81ef0c420f444ee858d0b161a3c30c8ce90935347e4238d1d861620ba42dc62710b6346e404831f06161f2c4038cdb0fe1346659b881a99df13dc2848b1490b73354071865d190610d442d8cef091d345e41183150f5d123e0718cd50cba320c420830b110607bc66a86210ad62f641178d0f091e2bb2677c1ef0c4227741e8858b0c360b74674cce91099320e3128cef1091216e423831f06161f6c4178cdb0ed110d642d8cd5086a189c40e8d17119618846418995062e20da4cac2e5132a00a46274d1785ca0d9c34f864b18762a043e18d1586561f8a689c5b70b01340631288b690b7340421a8cd501c6344c313862110b6203a689c0e30c4207bc34682e51a2311fc4414d0d8c3607bc529858a90b71a3442d4d01886a3354310862515ba07bc1b382e505aa185c30e8cf1116910d666a86210c4a189c21a884f109220243468840886b0c8c21a468d83de116c24f83d10b1a2b6c248858b0d1a186c2b98b4687af11d41eb8478886b10d4310884f0c4e2024312884908b63354428864b109a33c62b58a230c3d33be3128cee93d7140c667485b88b6127c1e88c08886b340422d862719aa188c3108321063e0c2c67889eb086a230442d87df1066192c2838371054619c41828adf0b86045c66749eb91961f0c3f188370c96141c4f5837115da2cdc56f8576886b335468084350c4e116c31186211a1a220a678c45b08c6207c40387ab07fa1f2c32586710b8616ec6788b149a1f0dc415182dc9a1b0c2c19084630ad62c44325861f14461d3c40383fd136232f2511c1ef14a62f6221ac17b0642116c24f843507a2288c509809708ea07ee23181c703f510d6185831f0642116c3138621119620743e187e3106e10d41b889eb15be15dc5764a2388b6127c51189789a03189466a80e319df188456e88b7117207bc325830b10620dc41518cef060933f60f5806899eb31f42bf4cf18a6a328a677cc4505b933563118cd5119133a6060855c999b116c24f8ccc99ab188c31288bb0bb629040f789dd1111334e1e880da99a300243ac4ccf8012002a641c8cb065e1f0a63ec3c318f3101c00483b0989700243a14c3b8d3e245a61ac56f0c3d309e1e185c10b0526be15189ae978313e43374aed8cae2bb25b2c0090e612c46191830b105a20e44db8aed8546187a54ec3c308f110d60bd849f08b618841e0843508ee133c04b8a9c95b7009c015849692cb2bb44b24ad7804e00a41694ab79352245a55ac8a90a021eea558c8c30a021f1a541c4f7158129ee04b80e694df0a1c4464a6d88b610d202ec05d19a9270602e89c08bfb01742fe424380ba090a47ec05d11f9281e02e8ab693d7017466949df80ba33424e8c05d16c926d602e8cce84bf017412f42db80ba0b6a4d2c05d184d265602e8a6e9323017463c416180ba05824c3c05d15b5257e02e8a068df7017437d428180ba0a02475c05d11d5002602e80089247017455846f380ba1bca470c05d1569229602e89d0914301744d2489d80ba)))) (q (q (q (ReplayFast.packedGroup 6 0xba4019816101a6002c0348b1b1451058661f800a819b22fc033c2e9019a0e04427816100cd0e061c080cd0bb605841748d4d1a2203043644d1185d230fc3d98c03864620325e9c0391109176e1c0884510010e061c0884f108200e4595884c8703176c1c08d648d93146c24285ff0d912cae0f78637187225fa1c0c0cd05d218dc1c081611a76146c5e98c0305462cac3f54c0383de18dc1748c7305aa33bc01987b300d22c6e2b98d108bb703346b282e90c6e0e040b082e90bb61fec28d87ff03de18dc511890b0b9e300a2edc1ef0c6e0ba42ed851b0d922c6c2ff8485018225a4032892a8bb728242ed831f0fb9058631b82e901ae05844b483b29ad300e44984d67804a04126b2c2e9110a00e44c7c8c5131e1d0a53ac0b114e9358e3e083210ffd0e06013802900be018456b80650701358662c86510cde332c33684f70b6e2c7418f8aea9abf113c241416181ae05826aec4c908c134d61878d349ab722e419487bc9ab3141c50586709aaf01f42a64d55838e1eea5a7c519169d0b461858834819b033416888cc9a030c3c18587a887ab073400542d185a2033445f42d1819a213c16880cd07aa030406b80f11a01354e0e681db0e71340644284ad05d222dc68082bf1aa307343b443e9839a1d621eac2d1019a0f546a884ad116e146c17483e905d2254439d890f0ed10fa614e8bf487ab0a7417480cd0c72129c4b48c6705ae0f541f48515076a126a1f4c3390cfa18fc32488cb07d220da168c0cd109e0b440668d51095a22b26a8c0cd110921961da886485a30b4406688010646232a6a6c7fb064622e26a5c7a914df0c8c3e24977830629ba168c2d10182352c25380cd1a0222da168c0cd1a9e35346a58039019a354419c833d106e0ba4169897719fa063416880fe9aa335343058d4b094e0334437889b116e1b8c69cc4cf13850b46305861105a20c140998d389a9b03346a68d5099fb2b5c67e82d29aa30ba416c81e70e85352e0668d4a9a9f200419087c29a97118c25880d707aa0ba46a58d4d854a0a8c42d4d4b8c72319c16b82d903ce0ed4200885b09360dbc29f4b2b8c922caa5dec2b901661da43dd86e9064a1f6a1f4c2e3053a0ae415b80f1177a06bc1f44d4989ee333a6a3c25b0a9615245998d4580f605fa6a1c38b0a9535061d583ad10c6146c2414d3f8a12323269ec01f0046122269dc7fb06421ef269cc60b138534de16e81b5060534d64b287ea9a671aac49d4d31864a1ea268dc3210f4d03ce27b813a819b18dc066829d05c6319c0f782d51a36161c13685e301e634a60e688da81e718dc0f78bbd01e625fa68dc573076d345e1db8d1184da161a680c51b16b92d0e45c8b43115d339639d830f12550fa6171829d18ce0fa2548c8c703aa2032377c4dd0ddd019e424851b03de18dc36485ff0c9212140338822819b0334425885305d226cc4248a91104619243644a91819a0ba40f786370546319c4e08089187221324d9c4a71081033606687fd03de0c2c18f88330fbe2a4400540cd819a2f4c4028d010fd6192419e8ce513661fea680c2e903de18dc03280f319df33bc4bf4cdf83de0c9418787c90fd62a443d94bd383de0c8418f89650f4e2a4439d40cd819a201466f8ce517a533be0f7863718721ffa672c4a70fe5337e25687f297a71fec17481ef0c6e1fe428d8b5d1636030403287ea8d93146c0f78637161219e419c85cf05aa186c2c340cd83de0c2c18f80cd10761f9c5488736819b0c2c66f831f019a1b246728a4118b21aac5e94ce5863e1b242568ca5194d1b260f78d1f0fb62a443b440cd85d207bc31b82c101c6118c2588039019a083413f82870d9200ac5298c7300d1337e17481ef0c6e035c0328c3f12551c5638a86f499ab146c5fe4b07885a2c1a605c3ab18ea218a5e1c01f00462a9c3b546e38a362c2463a8ac90a92191432383cf08162f0a066c31f0fba1f443eb851b08a22d7424183cf0e221c5c38986e31816152c0ff84d10e1619145d68b090b2a0d1c30482950199302e228816b0716302c5848b25081e191438e4cd38f7a2c6c3d64ca78646221a652c6ab19c1320e0588768987f18dc61f4c659332200c19387c898b3269c3f5830d0f91216e42d87b297e316dc355866c962305ac2a54a41979e036440149fd8ca219b2364c58b0b1215c467245db854618dc12183e98ca22d1a1f3c45d19450e8e17081ef053a15cc0e68ca685cf19345f8408b87ce3404313881d01161e8406b85db0c420fa41b382e70d92329456b88370c2e255c1d1869f062e232a1f4c3e70c42340404587a10c4e20742ed80d705d226bc41b830b109d0f9e31383e703de0fa43108c5901ae0ba44fe43e99482189404586210f360ba40f783e906ce343416a43e98c4a290442483e906e22826185883087d3022c3128c650f350f9e3108a4115ba022c3c483e7101d0e8e1d18b110d290f9e25383d100720f9c50983e908262c5429a8a0893fb0b6430e89fd1446220a632c62505d21884514875898b3022c0f786250f361e7c4ee8792989f140c5ca4c0d927619b433785b70f9633bc19587aa972b00243c84b8f899e152a520c62301161e9431288bb1482035c31082e903de0b6415287368e33194c38c4b118a7601a216dc1ef05b60832577c199031201a2364c0d70d912b9e25089bc95770efc2bf4a6f831a) (ReplayFast.packedGroup 6 0xe8e69d8ca5106102ae2b7896c8123019c00b84630616024432888068123197419083fd1385005e0488017108e22bc19487bb06460c9c3fc8d170fb5005e0488067002e21441d18d24802f02ac6a580ab002e10a46ad8d4d11720bbc05782bf064e075c3ee401788fa02ac1a180e31a2226cc4708bf105de075c15f80971afa297c59f84db0c0e005a470c8e10e5d26ce071899918ca26cc6be84db055e0c9c1468bf50f4d35f63e280af1acb2a4415f40ab9012207c05583290f5502ae055881e9ac30c9c3e543a3865e0e8a6a5cd61064213740718329055e200c30382ef03ae352c2344d6186520c943f24d4b812e0afa692c3a3131f263c3d74d1785de301a67cc8b9064e1f72603c1d705992fc640187a9179e2c6e12187b296230c9c39a49b385de31924b5c2ab1a962664470cd250486300a055c0ab06461fa40578c5d057d02ae17783230fd10246048884719ca19743fc830b105e0c843dd89b31b05024604880ab074505ae2b588f0815702446be80ab02d60d34411833911c225ac3e74ac5958a21324b5c65115261f4a470cbf1109921de2b685b70af905ae470816a8da7069c0f1416b90da0304434816b10910fa66c3884c82d7077c427896b108102466be809100ce0aac1a180e302d60b2415780c109ba10a417789510e761b4c1f442af868634442148b77002d05ae1468765163502466be80ab055e10a43fd809102d613743d48d170ffd05ae0b587fe802f0d0c03e8381058e005c0ba8ba305a30e34168854e82d70e043f787490686345c0b587a90a3205d41c682530a9e19ec1688876802f0b1c00b82c8812302441a187ef02d6145467c880094131aac6b043818a3e2c42129c38d0a9e094c60342d184a2301a157cd7d0cba0abc18f842914121f746c28d3a855f11f46be80e307020abc168407d82fa0e3403e854e870335f41c08d651442077c4ee831f0fc5359618f87e087030c7c3ea40ab870202ac3fc8ce585de25443b440ab870202ac1d1c9330fda03c64a887d2815702ac6be838101e210a43fd82ef133e0fa43748ce481e302ac0338d6505de075c15f80f10745359625383810fe5345e2df81d9146a14245ad8d32815735f41c080ab08521fec3ee83e9064a1ef21f4c2ef015e0fa415f4429868610a2055cd7d0702129c048c0670156024417789510e760c9439a43a387460ada58dc2ef051a181c4a882b9012e11a426e873a815702ac06087f30da70e8c3b240ab86860b2414687650fe5024669887c8802f338c00b84690bfe359433d86e104b2143a00bcce30122033c36e86e10da6143c0558259002e345a1c0c65d16360e04423830b105e0c843dd89b3936a1da21c0cb1b1afa19741c089b310921bbc3d788e1069a208c4da87d2973f02745cf4ac58b7e361c3d780a7158a24e26c3c5bf03b228d427b850915fa19346994381870235f41a18b1b08520aac32e8d3b141236164da87588703129c58d832106160e02168c2ab0cba358c16889b50e71338e218842f0bed0e0632e87b5105226d439842af94422f141a185bf03b2338c0d38d11055e28d42678b01028a11b4067801907021b72671ca21178a0d0c688828f056202a404e8a35099e2de45bb814502d6033c28c86dd0dc2338c0f0850f02fa0e34603854e96372c6c4238d83863e1f6a58dcd7d01c6360c18f89b31092146c33f80cb0dde1d5442188e1069a0d4c4118c691635238628d88e1109d2fc6189832b10461ebc32889c309ee14245f88afc9b0735f43e783431b0610a43ee4d83894e1f526c0c1cb0fe135f60338d7d1aff35fc3f44d7d80ce202432e83211afa1eac3e5830b100e26d43f84d7f85de317a6bec31f101135ee0e787f09af302c43974d779aee1f4a5ebcbd70cf935de3d7832b12ca1f3c32882a713860874279815884bf097c1da43af90e618fc1d74159860605641844d7595d62c8c3f04d738ae62436153890c9ae3146c1a18c370c02191432382c711aa17dc2a6825915e535be3f283110f9935b66088bf70cf535ae2fb867d0c8e30426b2c45108aa033a580c09d160105660ac811c9aaf0a7c5fa48e190d2335447085f698d3133c26d8c68931f03644c787609a8b0164025416b868634442fb843102d533ee0be8277071905ae1a1867d13ea17dc31e85ff0c8a191c16389c304b2133c2a4854b08ce102c0b5872095430a3430e8aa105912f1e1a18a89178e30da67cc3d107b6030431a82c50592077c30089f50cf614542e78cfa93d713cc4f549898ad626220b5c16b19f1345e555867a9a23007c01082c498e71ba439d4c6990a230fe32889c29637152c6a28548931f090c3e945e98bd20f3a4bfc40b08cd03ce08b80f28dc70a7c48646c98b7e27f203cc0791aad176e2e781df0b1110a623e8c0b19aa2c2421683cf0c8a191c371871109b21c2a1d1c2a10c3a18446568b930766192424d8515186d0e065bb8403176e1154164809108d105861a1833d100d019e033842900ce058459588c882c3019c46640cd853a0ba42ed816080cf019c14e82e9019a009401983810c6e07bc44c8c73138201a41d18d168bb700e401280b3057607340ed83b518d10e0603388c5053a0ba40ed82b6819b019c066885d12fe07341d941618166041415d8027039a31ac1d88476819b0ba44c7406780ce03340b08b2b117905860f786370ee2)) (q (ReplayFast.packedGroup 6 0x18e416e403f82f62d1426c84dd099e0d141a3833d067200fc076843f04ed1b1e1708c24887f00345ff403f868e0d1436586c7099e0cf419c80a3007e09de11782138ca20a7c18186710422341a068ccfb02d617bc0bd801d068e0cf41a18b77197e2d145a7854b0a9e146c36f843f04ee01dc03880ed01d6034436e870b182e084c11c85ab11c208ba36fc17b168a0d1c1a28cbf0a96146c1a18b1f0dbe034451d80a30d8203aa67dc5ef067a33ec26786ab159f19bc3288ace99f705ac0bd801d10be17ba4bfc29d05c2301242fc17b168a2ab22f7c5ef02d605ec00e843d169e338c26e84d90f62147a21ec17b169e338c5bb854f087a147a2f7c16b000605ec00e838d169e17bc26784d904f2338c28f87d110be21aa2f7c17b071a048432e827902f6153c1c68ce30e0617bc33d470396ee17fc4bf86490c8a191c19b87030e4131a600187fd02d605ec5a787f50fde1d24376851f067a1fac3288ad19a722ab61a3834302f62fec2a5854f197e146c2208b1f0dbe034407580e7001e1b0228fc38d04f6147a206c4f708190b464a88b4a82d7000c00b879d0f0e1cf43c786ab155a05ac26784d909a219bc339863d15a20b442e18cfb0f092ab619c8343067a1e243c582a30ca22b1c336866f1996131454b8b9482d72ab423485ff08a219ec3cd85cf0f421e7c0b58792955b025c3cf878703b60fa63c382bf057a0b8414682af0f11000e00180170f1a212c42383e918d2214405281c109b618fc08185ab155931a600b884b0f1a21440528300958b16c460843e98006350c4238ac51046259418983e90f9d2b164258c69002e1e3442580a5038211b46a78d4d0f5e0cac56287ce9a9b19446a689c29a87000c4238d631096005c3c680a505620a446a14d638006005c4238ae90f19356e2de86709a9f0ee40e0896f1099353628484f715f9350e63488229a67194433742d18cf60b4433e4ce9985a03aa66bc3290f7d2c9e3378ccb164d32ce1218771194f236c6674bf38b7608841234be989ee32ca593c4c30a1928262e885988ddb136421e854e8a3f2fec1c68d6d0a3e2c9a168c51f18210a4e28484f7172907262b6857c835314242e1867081bb19744da879080070b4467482d10556005c06e83230e5e1d8406c80a5118221cc3bd889f02f628ec0768293055a00440018343058e335c3408a08800705ec05280ed064621cc3bd889f0526004415681c114761df418f881f17d20d1c1a28bf309b2231c001806b111a329c3098abb1861000e1a28347163e2fdc36f86ed0392000c0d480d108a218225f9c0110a9e01dc3604be98646207c0e082ab19ae09c44638be9186217045134be9918e0a8c3be888d0daa25f446586c38c6e07bc4854293814a05ec0768ae90562136414943ad88061b0c018425384a619ea168c2d107592d262ff864516a928e60768bf307190eb618583ad1065288635e8732875b0c7c3ef86511a6622f2168c01705560c8418f82d10f061e9c1d684cf10be358a504c1a704a2264a1d6c2ab0f76157406080a502f62bc42a58a5d089e145469d87b513c2353a168c2d106160eb4117485f83b20a562df8a348527181c14982951462004c5f443ad899e30fa168c30b002e0ea46a18d1310be0d0c51082d102f61e7c1d6878a85a30e04168485f861608bc328831f10be1f6c69988aa90bf0e04580885f02f629a42ae80a515d2153c0088a5d08da2d2406886dd0dfa0eea42fc0170f3e0eb63288d330759160e51c8582875b0aac50443a9875a0ea442f8a310f1d350e00f87670aba1cf2689c6470a32350c33e4017802e344c2e68d4c9a27005c6898d4d900a352e1778d4792a21cda692c3c1130a341423b4cd399a62a9a689c01710a60c843e3865d10a60c7c18587e7107626d439b4cd38e220f3a596cb2d0cf532960e581e90411302e0e7800a802f005c6058c758ffa30a617780669817005c5fac84b143f0c8418f830b0f7e1f7c41989b38486002a4b7c56d1a2524c6614838c80cf2544005401780ce005c078c2ef01e1005e03380170fda24c4428863f0eaa210c0718d7912de26cc28d832f1a8e133c23d8a1f108126ce4b7884908b621046bc8c0a92df12b4420493180ce25bc424851b002e2fd44d988411262113c605ca1f08ed24c601c8483079a24c44264bef88ba2fba5fac0b11aed2ef612c8bf69367005c25689b292df019c5de87d3108200e45f8896f04152fc60e7884c977b019c00b84a108b62ef4077884112f2213a5dec067002e128422d84771366287e1e0884c809316ec1108959048e0a1c02449b39082019e00b8067136602cc1778d65198a2ec24d9c0671366200c19487a9179e26f658d8c649367019c19184298e5e1d841d1c0d90123090c4064067802e024403383a301660bbc15f82b903ae187414f8a7514e10e8e1d187a91a6a0c9432887c9138613cc28189b315fd019e2148121002e118c04884a1095a019c407887f061e26f41778b93177926f60ba87490fde35c2214c0170122128421487a901660bbc6628cd28853005c04883a38d56141c05889170ce6185c30a864f0c9a265c3b28afe812310a4048801706420c7c50f89bd0745287e3d389650ca2270c0e389b38b76238635589fc8853024400b84a107470aac18583a30a360d0c1478a1f181628846b888d518ea17dc0be8259160d) (ReplayFast.packedGroup 6 0x28c5a787ef0e92200429087fb091e077c0f787e9058a0b1c14c8992891f18d42c6848e969f0c441178327000a2c7c587863f15122dfc33d85d10baa2d0c5988b49012e29e25a4cb3509722dc25a1c177068d2c7e19e8327163e05843f58b2d8f9a0b845d74b1f864e0ca41a18339163e1fa440087ff0fe60a8c0f786371902277416e83cd0ff603045534b1f8e7a0a7c1708cf3007e1f8a587c329161e0c9c58f8387062229046b78d170f592c7e19380030652267c3a587a90f921fcc12184af0072258a4cfc2ef1aae267c3d34b0f961e0c443c54b0f86521e0c3c3829f0f421e7c3c9856b03b61aa415e857f16960efc0f48cdb1776172a2f7c6450c8e17ba56ac67b0cfa175439145ef8bfe17ba519c4ff14652b462e085b915fd0fa60b483e8887f10fc0f14aad8b7a2baa470c65110be2382550c65110be19bc3368ccb0f8213bc19289f90b761f82523ca711452291c33789530cd9291e326864f12b928a627e85c30ce51e3e42f8d310f1d277e2778b9492a716ec277895c91c319b43378ccb0b6e13bc4ae832515d51e3e3e482f50ca227f45678ccb0b761e3a42fc5011a651e3e2778afe8e7b1eac3e582430fe11c6e3e1860d0fc51c0e17e81388a3f147c30f46df9a221d3236ecc3119522d82306c2430e85175e32886e302b2147e2648308897b076c50b44558c1a16a21eec7c1180e1f821c4c4050cb22b52088c78b0f46194418181b10f21019e4a8873a807f18dc5234015897a1154088400583ae073439a400381220014001830d1065000e04883870cea005c3ce8005002a118c00187fd00ce230401f81c107120484433876f11260a7c50b82bd05c2025c40c86dd02d205dc4708c370bae19ea1c4c3250f7d019e1938004802b024433a838708c6000c3fe834300ce2062002c0910cea0e1c23180030ffa005c3ce88670ede1f7c0eb851f0e06230401f897f0dbe20641c488330c920a5c4848cc7069619ec33e8a510182030c0ef81a704b222cc00283dd002a05dc391470381221c0c18888328e0702443ef89b319ad147e19e8343106633cc40c43e982ee1b32157c133196d094e5968cc682eb26d400540918cea0e1c2318003002e024438d81750f0e1d243f787f504a605ec157425382ea19d41c3846300061c6c401833d0fd6005c3c386511a721fd43a48aac843f090418341758e0619d41c384630006024438d885f02ea0fa40bd801d03820af430b821f0142338c28f8d3904a51c0e42f817502f6007404b821f99c62cfc10f451f82f608d41c643e982f60074439889f055f0e345a78235043e0284157825384a61c0c2a7421f82f62d3c10f82af89b2147a10fca5b04a505d638d8091038219d41c384630006005c3d1817507d20af42678617138505d61c38675002e217c38d87a302ea1e0c3ca878f0e7a118c001809705a22c941708789043e133c26c8c3f0f16192433e85450a3d087e2348607055d05d61c38675002e1cf404881c108c6000c0ba84dd04a60fa404b8a5a826f04dc27b805d13be087c125485f8122217c51483870cea024438d885f0686254c0bd801d14c21944170881115a12986170881e92a70e1c00b82e10f11217e0e08a17161e058238dc3870cea005c231800310be1c6c3c3485f89b618fc4a9817b003a094c4a9885f02f600741a184db05c220445564a2985c205824a9c65d0cea0e1c00b843d0f0a0ca418887830f160a7c1218b4b14861e7a42fc0910382285c5d840918cea0e1c231809087030adc0e8880c8123005c001803f15420e0419c8343067a024411883270efa207c41c829d05c2217c5a180c105ae254c64c8a6090bf0b8431c8a291019024619e8343163e05ec00e809109b618fc5988aac81230cf43f2885f1072137404887c4963f1e8c3c287890f160ca40eb82e10f060afc562c243169510f619387a287030e040bd801d087a18fc26d82538cfa14645bb8252887b05ec00e8873113e10f426c84d10a3d0e063c7873d0f4618fc26d81030cf601f468983811589217e0bd801d10bd2a863c388030e371d243f787f502f618fc26d8d13155a094e1c08252887f1c6c37a416b8a12356a01fc03f02d631a421f86df064a1f7a36fc30f106619440b780a101ce03b43b788931386133c2348a5b14ba181c229897f10320d0c0628c37058e1a0433d852504b227ea21fc03f02d61dbc433889318d2197421f806710320d0c36e817702d21b7c4ffc8e10cf619f42ebc72304b2175c163860716a9238630085ff16920b1c2078bbd0bed1b7e051809b01ca0b241628601053219ec12c89fe8dbb20641a186c784f20e32033c2e100cd17be5a98a5a887f00fc0b580170ede31a432e87df087e20641a183891066192414b834b1212331c33d867d14a203040ef82591166075c1ee817701ca1c8a1eec5150ede0e3413883dd057a025c07686810e450f76308861d1542126c25a83dd041110fe01f8c6912fe1f7a1c4c7bf0ee2194412189c3035213dc653434784f60e3213bc0ed002611b2068c5a7179100fe2f7816b02f631a400b801d19f603441c4803e84270a7417082b8807f1374267833d067205ec01f8277012e03b40368213068b1b1c0b04277867a0d0c19c817b045e01ac1188651053e084c1818671057a00f4038806d152e06c42a680eb179208ac28d80c100c6068c0a087ab0f7a))) (q (q (ReplayFast.packedGroup 6 0x58427388068aef0a7c4f185770dba025c66282bd05c2076c43586df053e278c2bb86dd012e0af40ed81d701ba028c311838718e6314c1c64c73812e338c0728c73165f0b245db8601165e0fa2639ccc505c20a7c62e82bc8dbb03745908b3f01ba188c5a18ce30006150c088865d0db915de4f1857702220a7c311800306720d0c60287ab0a0232ac631ccbd10353016170803e93c715dc088829f0c4603740b780a1161e007459f80c1180a338c1c684e704f2278c170863718c50f6e25183da980b0d0c08880dd161e030419c82d30aee0c944f1c7cb0b1b1d4c40d457782220a7c31180dd00061974071846313c615dc6718bbf05c22074688886f0b1a025c15e8bdf839a1d0a5dfc9510e8515de328829f0cea0ce41a18ac70aee18ec3d580f90a022efc338463b85c218e44a88ad7168d15de328829f06062b1c6228d5d05a61eac31d850119561b8c65e85a7037a15da169c651053e0c0c17082d312a22b5c46d49e38c4603740b780a1003a2cfc4f1834319c6139a4f1c0dd02de30145ef80dd161e030414f8339103a0b844f14bdf81ba05bc5ef8c05871a09e440e897f0fc52f7e0888651053e0ce418180dd0c462c3c06080a100060c945df8671099e13f42778a5d19a208843ee4bbf8ca20a7c1818a97103a0b4e4bf82e117920b4a51ac1d714f10e8e3158bbf14a10b66295840c847b00245a341118c460b6206ec62301ba044416c836f146a08f45d78b4f06160e8a5d7c0af05de2d4e00282be847b0b6406e811106de08f451ac231061a31643c580af05de25965ef82be86df0e1c3c189650a41037606e800305b2194451a81910a022ebc1b786510fc61f843ea89df02d600e45f48b530e692ebe28081910ca208c418f876510021ffc3f986c302d600e40798be9177a2d4e0e781e90096020c1044765853e1d9258fc58f0e8528d606e82d9022228d43d38ad58f861d4c3e04a35863e1ea44b2c2ef00cd0376088878305b2259406e878492cb0b6408887830006140433a8651063e1e1c14f867112fa1e843cf87930ad6076c478857f057a1e6c1dc8097128514864b287a886df090c5cb411182220c3c192836f17fd0e8e29087cc86df1e2c3e682ef17263012088c321022108f63d0879f0ea61e12088c111064a28d416c411185b21e1c14f83250f0a19440908111000619d41c3836f03ae09fc02483a30ce2170c11e8b9506120c0c08c8382946b2d3c4dac2ef15a9269e4a8873486df0b6432880030f0e1e140eb8bf307462cdc3cf411182220b641b789a70616148641b875310690dbe0888521146a0b6458f836d96923162088c00305b2148451a8111063e26d43f087d50fc600e4595411185b2148451a82f502220dbc1b68b530e9601a40198cef10012d4e1748cff00cd2c7e67f8b5314e128d62908b1f02420c3c5388bff05c62eba290c5210f160c2c1868a348a430b640018675163e14821a3c17d068d0b6e31b82da93830a8c4e04c69853e2e425ffc38717fd30ee3258c3a8bdf18fc2f745d7853e175a16dc2e505b5238636488e080930fec0244c67854a34da61fc63719e1270663389c0984b090c39b43dd85de0f72603c62919a92c1e3088d0c94ef022c53b402380462c1a4f4c2a313d12ffe0908d3497f719441824a238c22288a576c63315d92f1e27b8cc28e3f15bc38f486d811621b2434c08b10d12ef605787b294830e1c52049eb89f227aa5d8c6331a1d26be31989ae8e3318bc38c42cf8c5e0b3a166c2ed059910de1518436878f107c1e34b77853a32b2168c2d1198926d6328865d16ee14044da8b97966e1ce25bbc6510546266427e84ef12ba2dc6110815896a733fc1718c72963f0c841928a35163e337c4004b4f8f922d263ff875310012cc60198204963f0b8c56ac005142d28d63c3897f0f09148615186510f061e84290879f0a0207bc31b897d187228d254dc287144d27fe28084fd09de1e9c56f895c93bf35d40b587e093331f0459b87a68d872c7433844bd90622a6c41b411185460444174803f10020ba425e848f92a21ce2088c2a30f0e0b8408843a389fa277a088c65d0222285a16cc0030a86123c3bd8873113e0e8c16c80a50d862d0c19086dd8bde19f459a8ad48d870c2c41c877d00060ce41a1881f05460c843e28377018226641c58adf14d21b7401680470d86182c4aa888d10c20a1c222808e8d870b740f788ca86ef02941c580e685b3123c1d1889f10e61dec40186c316860b6440f84e70b1a028c1bb80c714a2234c3008bb70a4619ec2ea86cc86ef1dec439889f10061b0c273858d01462d0c001854306ee0314072838d17f609e436689930a1e1b5c5db872d066e0b1c17a8649035a2f1c30484530a490dde46588b90c6a0b140ef837690bb2edc16444e79686000c2a1816f01422c3c5fd80c7018a143c3968b410cfa35ac2738a5a8b1b2d0c001854313fe05a45cb42d9891e1b0c33a829d05c2232c0f7863705b203041bb8aa7079a21721bbc8cb000622e41bb85f70b9e163444343779172232c28a8377110d2c3e0b780a101cd1b0e19c833d068620e440f8a61053e1b0a1d1c48f070e2c3c401899907461cba587c48f0f460bbc4658d7d064a0c3c41c87e519b62032361c03f1195123e191848e8a431e84361879e891f18fc5878b1f16622a2433d8b7f0b9e17442ea8b431692) (ReplayFast.packedGroup 6 0x1dc4fd4cd5917218c466a869a9a6f1454298890f118134d613b88b9100618c41c583391a7221ce13b8873113e1df419c881f06760cfc41c829f06060c145488113057a025c40680e701da069411181bd00d2187c035844f1a6a264a201cd37080534e614e863a9a6f03b469ac01308d534c62cd85c315fd344e58e87fe9a23332c336859b19fd2cbe34a8b2f0cdd343e14f8ac7060632ac6ae85a504ce1b8c0de822b1a1b06a467f4d078b4a099c2f04cff880e08f216bca6105ad31b60dc8c6c99f7025c54882bc99e31a745b5445388a611a266fc7cb0b1b163440e4cd7853a000c62ec9a90c751be63e286c589fe2302206cbcf0fd1085e29a840c8063015437c86bb0d8a03b43018217000200c2623cc4505a51306655811318ba0af42608c628c07143c3968b2501da2cfc294854d0d82004c23585ff0c06311a65ec29f11721a74665866d0cde0c0c2d08cbc99ab17841edc3db110d33163b7817b003932f62778cd098f3192c32b8838980b195c5204bfd88fa2f0a2aac2a30aed051e0a38554979f20043ff87f318f232025dbc62f100109de13b8b6f86460ca43d48bcf0cba26f24b0cc170bf32edc2fc860890c7223c431442b853a30141708bbe84ef0c441178277067210aa490c8930d5b05ec5a2442b8006228c32b83f107de0fb40298051009e10c421586ad16de2a4c39346ad84f216cc2fa46418c4a2ff2243c4c7124109de0018329064e32f419383390006190413b8329090e18bc3e14487890e0ce42a1838b0cba0e1c60f85150d5909de19c82771526121c26d854307160a7c1c38c1f0a2a25843188a331987075c15e4a33812e29743ac49618cba1ab6356869484ef0a7c19c83050606121c19380e304ee1f2c4b081b51985258614f86330606150c32e83870b8a1ab43494277853e0ce418281130216121c193838b067e0d044b087350fa21d1426d8007034a01a403586cd182e2c0c13b840292c30a7c181832704461cd2243c3270652000c65e83270672000c24386418fce2a4c39b44878672121c14f8303060a0c9c194800301c61904549821b0fe2335423e8c4519bd190614f83050c8211f46228cd68c830a7c1818cc50609121e194848706720c9c3d38a930e7517f61ed87b4890f0ce424385fd1526002c14f8339060a121c09585fd14860c0c10d877510c117f632e829f060a044c18189d7032a2c44003822300d1121e19c8341067e0e2c4b085fd1526002c14f833906060e2c19f834112c217f410d82210c5a031c228847d060a044c655810b00062d745818bc3090e039c1d580970146190403580691466101a320c50f0d761b3439686b3176e149c2fc86410c1117f6063829f060a042c18183270e8a1f4458180e7012e028c58881a5044617f4359806b0d75258614f8305022632ac07182c101f20c0c193865d12c22a4c00587590a620ecc2498cef89461cc24b0c9d70fba18c4298869b04ce16942e28aeb000e13fc03484450abe128c3ea43638c660d8c4b0892099bf0b844d74cd78f9618cc633873499ab0a7c65e8303060a3314549800b197a0a7c549830304421fc43ac829f0a620d8c60285e0998b0a7c3ef87dd0f9618c4298869b194e330e170893e997f298c441486390c61dac48e4cbd8cae1f9c656cc250f8d32a632b8cab0d260c0c23085c5037a187a653c5a5179117e62fc81ad05951c8e6718b3f0c4617bc391867c83cb07940df426984d20e0a506c6591419325632c8c94993307045744c71854632aa4eccd6f064e2762562c41f07892596113830283570e1c3d18c7103560ca419383110f061e14562878a8ecb0bbc4a8873b0eca02bc4b24c7990020f443fd4b8989ae2e22639c00311552b5e1718ad719fe2b1c4a8840105a6034c08e4c538ca2316c2a54c1b8a362faa5ebc473171f0ef463c4b518c3215cc36e4b2f8a2a2e3a049c0990126039a52ccd73076528362d0830893ff0a5c52845b5853e23da2d7c5b50b5e1c82381c0430e0628324f1c65b18f91b7e06386de84a718ac1294945848632740ee48258c922f5c48446df9836294236ec3b108e5176e1e3814089cf0afc15b82a119390e8e06383a30bb60b1225dc94512d90d163288670867b194459b41ab86220c9c3c581dd0f09000e06e81ab0006029419086dc800706ac001816101ba1fac3248623100219ec18785cf0dba0cf407289090fd218dc0f7890b0ffd0cf60b080030356188c3f5864909ce19ea0d5c003067a08ba001c161022203740d58623000612ec36e8097014a1ea42808b4f0ca209e41c6816501e60d1225dc62301ba000c0d581110ca20ce41a184bb014a0c7c1c580e701821b7c3e587ab0a02346236fc651054627fc2bb87e3166e23122bbc63703de0b7225dc1610222188c00181ab0f521404328833906861fa41518cab068b1b0c3ff41ab864205840888325169d05862bb8161068a1b7404b82130dbe188c06e8577022205841a286dd012e084c25d80a3168619744f1827504f206ac52c44bb904a19245a841ab8146026c04b862319c60aac00282bd051a0b1c1648993018a06ac36686e50dae0cdc32484bb05f5296613c821314b1278e04b834504260e3407289e3061a242452cc7cb124a1fc24f1cce3104a2cbc4034345867a0d12273c5ed071905862bb862301ba05bc050830f003a2cfc4158a5912fe)) (q (ReplayFast.packedGroup 6 0xd0441d8ac7053e130c08584c10f8e1434050832502521024076806d001a0102260c29f0981155633888c30aaa13bc27e830f064a323441d8aa50fcd156e2a186aa8aab2ac433844c18266318415e44bd805e000c45d84bd0c7209dc46789a906721304402831f061619bc665866d0fce20ec54985bb054615a221ac30d061e10d2260c02f000609dc4678339135212f469c88ba897b000c0178821067620ec13b88cf13520ce423184c1097a204c40244bd853e2b1c5938117199612f433644c1805e000c410833b107609dc467885f0f8e0ce44d484c106422012260c29f0cde332c33684ef097b2a5c64642d3930216f44c6402f871600ba068c96f118900be06880a5005e000c169833906420c2c07380c1018e12f4117847d135215541bb87c2897b03440528a5d099e0c7c00182d3135234643e5440d885a10bc320437792ea2ec40f582a30c6627a4655842b194e1a6c349869d0a7900be1c580d1055600bc18f830b1a761f74418836d84861d62017c00305a626a406880a506da0c8418f830b003a0ddc534822f0672039c060802f0f5615543e1402f8c62085c21b833901ce03041818305022600bc127838104421034215c30304420c1408989af1762156c0fc81fd00d21b542e1823c881b2c543a785c300d2360454d43818f9615543f1402f86720c145a28147142a00bc1c0437786da0344185831f06420ce400182d31352273431880a504ee118c071833f068224841bb80c112ce29a4008840d045e085c215861d0d821104616854f0a2a133c24a849b13be2cdc25a83d1118910ae1a0833f06720e044df440d8d8211042a784cf13310e061818cab02261b040358441185a153c28a84cf0d36277c1338b370eea01a21b6c33900060b4c4d489cd143e034216bc1a9042e32ca169c0d10556301413b82d301a2029419c83870716036407380c10aaa232a169c277103e0cec41c80d106720e1c5e5876081a30b5c169836d1a021ea43f580d105461fa40638b0e81a30b4c1b687a9064a1f2468087eb05ae114423e800301a226a419c80e306060c14110821b188a2c3c58980c70ffa1fa434e86330aaa1784349436d85a603441b682d307020b5c3088625051a186c22882a30fd2031c46c82cb079a077c2c5880087030b4c068836d00060ce406889a9070232ac16b847d060a044c29e82d30ffa0e2c231847d000626a41828d5d19560c0c5db876b0d36187c33885a504ce06f4698822a870303440018cf085a70b4c14f829d09820b4c14e829f0c220e02169c0d105ae10ac16982f5097a25fc53842d386720e2c2068451162611f407187ad158e31141698a2d0f55103620682f5061e1efc34e8a46881b000c4d48a850f7e0c9458780c708192a1634e866f0cda332c26784ef14ba02843d68ad912b910ae215862f0c660e2c16b881d145b031c07380971aa60af2439c1cd0e7110ae06882d700060ce44d48cf108fa118c439842b070303441c0830d0676337a1c0c381100d21ce563811310e50e0600180d119e20e041174873995621ca206c7df12fe2062201c4410a9d0b5e16b840306761032201c2d708061fac4fdc2a70f65100e16b8403081923ee1868b4e8ed7133c284854b17062bfa201c2d70672034400189a90ff627343fe87490fea0e2c19f834108061ea405084dd1a69100e16b833901a2000c4d4833b0fd632ac3fd83030c6220043f987ff07a22d2458e856b140617142c242d788060b5c14f829d098312f411742d788060b5c3b587bd064a13023b5c2d70672000c62e80d085af100c16b84bd861e0cec3d542d7845e0ce4068800304ee0b5c201838b158e042c25e876b111e22cc40b87bd067e0d0405084dd01da04a459288fb121d12f60688403097923ee294806d13f512f631884630672000c4d4830301c623ec25e81d701720af225ec7d50fc612f43f048fb84620c943e187b50f8212f61e889dd0ad6329c2c2440381a2100c186833b097a0a7466f44bd8672337c25e84c192fe1f7225ec00318ba337a201c403097a100c14e863300060ce413b80d105ae26a42318cab13d21304439cd0f11f5130620180d10672335a246ca2d0ce1100e20186310c5e22da201c22f00060ce413b80d105ae0e0419c8ac7053e13021c0c0d10672000c4d4829f158e044c0858cab06060e2c19f8341198a248458184030d3614f414f830319560e0414f830319562b1c089810b16061234201c5a504ce178467f81a90b8a001c0d281b1150a01a415e844f00d6025c3668b3f0805123614f830319561a6c28a854b099e19c454b8cff02d606a45e4848d0ee306f41158061076d1236371848d0b1e23121c0c29f0ee22d1c1138cff02d622f216bc9a90d3a27345b58cbd0f7a0c3c41840d184ee200c69b8cd504ee200c13b833901a21f141878b0f10720304063829f103e18cc16b40d184ee11f41c5833908c6038c43982c1053a03441c089d881a30a743198303060a2f2c6228d5d05ba0344576487384ee207c43980c70c2233ec0734cd584ee200c66a8d378c2e195c63c89d906760e0653083809a6b350c0764cd584ee22e469a87c5061e20e419c8803053e18ec13b88b91a6a1f1419287e5061e20e419c8803053e0c0c10d8221060a028444f877b0716000c071881f01f20cfc1a080ed1a6e335446084dd1a872c94487854f0a52) (q (ReplayFast.packedGroup 6 0x1cbc03a87c5103e2c3c06080c7079622e203ac329064e1ea43d38cf306520c9c3d387a9001a01d458b87bf071a0854042407586520c9c3d387a9042a0ca43d5820302ee05a431387b70e821ec40068075058a0b2407486010c0a181c14d829916fe11a423584d70cc2004c473885d0ba60fa412a859880eb0ca406080c70f7a14c403a420386521ea419387a70406085604b81dd0f81080e194800d071a03b407386810182031406387bd0a6209d410a80130f6a080c23542158f6e1b0203ac5fd0f85010603a8a41008225fc4ec404180ea00341b6881f0c4e20e414b82c714a222e40ef804080ab1bb43138297058e09441a580550dea29445928603123a08541d640418082232a1e5c53107950eae313834b00aa1bd414b83aa87970f6c46543ad8c4e0eae0f182c686db0c441174203889e128c4a0407580ea0c8c1c38761040623040bd836d014a0aac006838701c620b417983a790d2259c0ef81c11471080e03a8323070e1d84101836d86e22f2a101c07506460e1c3b080a508c620b41b6877d06ea0dcc15580e312ce070405e820286db01d41c3876106462f2a139c4ff09e2101a101c06910c20a1c381408589b6153c2f88be480eb26f414f808500ea090c101863103ae0af4005880d09b628ca101c075053e090c0eb82bd168e002c1d9880d012e009c0bd84db08d228cc60f81bd889e295203ac00d13ae05ec03a86210c6218cc00e8cf904e6031c2048921147603ac1d588d5058a0b241c680a30d02094460e4075853e01d41d34133827e020409d407593ae05ec36f829f001a000c04b8203034a254417082730c4e3314490838d147603b4592827100ea03140168133089e181c30f82c7037a094418183090d7e2294098812b0e66023c21d854d018e14a2139cd61103d04ce4eb817b001a24841c68a3b01da297c59f846b00261f941398992810b0a7c042862f0c1a0db427f84f1074e04cc1018cb700110db6090863310260a7c1b683a7857a2a44193800486db18c467c80c70dbe188414f800d08c6038c04b8bfd104e080c28a81a506da1a1448083030216044c1118409160601a41d580e9128601ac1d6436d8c620db41b988a510c215521b6c62f06061a5c11382230bc1080e588880c810b0a7c23184b906da1b7c04284ff09e2155c2ac8cff074e0af415c81db04060f2c1f58882874f0a7c0998cb7168d0db62a1829f024200340018231048625fc0eb8a790e7a1c1c1d3880d168e025c313843306da28cc063882714a2250c26b80e9166a149a219c02704860ecc213c5310793124c0fec4a30ebd021623184b90dbe10cc14f8b47039a02142028c6d1775021636f829f168e073425c8463086633e423088a506e62184071868b0d12021422381fd19fe172c08b8ca3061218646608bc90b0e231c19387e283fb118c0228141027a025c6ae8943168e187c1dc856f0b8e109a042c29f096607f42af8085027a0f2408b823c88c30a7c1818cab08c2187c2d3877088670a7c2988433088a218426088a511f201a2222c3730606099c34d44338a6210cc14f848b06e61a24452886103fa33fc1e4c29f078a2d1c0e682270aea16a42bf85c683fb0a7c2228045027a0bf45a381cd12a20f242b78cb9037e07f4047448b8a6210cc18183050d36099c65381130b4a1714430806919fe178422280450fee157c2458bd90793171c1e4842689730a7c25c84ff09e233fc2d181d714f204cc64a45a38972168c278829f09fe33fc26786df19f2297404b8d290579168e278829f09fe33fc29886910b46169430f830902660af40eb86df18d512e62a18121001a000c071877f0ed608c4121897f03ae0db453c873d074e2b7404b8707018e209c52880e9166a250c25c852785360a640098a210a4d1dae14f812108c6038c65486df06e60dc443088a50ed612cc22385630a2a33e441f88138e7a0c9c40f476b914a0dcc430829f0ac227c4296868f088a021467f813d0ed60bf45c388da8eff272c1b8877f04860ecc67780da8eff272c1b985310d2210cc14f84630dbe2184452856316d2111467f85a30c3e31ac65f476b8b3a28346ae861e8dbf001c588877c8d1b117c29a84948ad309d436045558ac6158422384b2875b004c1d64511814230f2136c26d12f51306251851084db18c44e685310982054c346826d06f5130e1478291100d13064e6853116d223a42b184170895102631686de84ef054c1bd4041910e2774463402f94c22a4415b400d8082000c13b802f119e26a400680a1064a12f43f3838b8b7e2322006c02f000601041c58277119e26a419c87c7001a2014052831f061612f407387e7107616ec2e180c7191a31c4410400d805e000c3e382d9000609dc01788cf135210243388501001912f633884cf14b90b6614e82e118c20ada020c02f00061304402838704ee233c25e80410cd222ec4d4830b10760c8418f87c70fce270c2dd85c305b23232260c00304ee00bc46784bd008219a44d484c10f8e0c9459d44c1800609dc01788cf008222ec4d483391a721026017800304ee233c4d4833910420cec41d829f19562a5c646816b1191010625e802f000609dc46789a9070e010440283210ce221643e3404180060ce40178277119e26a42aa8543097a0e1c355400d805e000c267838b04ee233c451877f0672118c410833b067e) (ReplayFast.packedGroup 6 0x33fa0bac5b9039101560ec896e8093073c10340418c9618cc151837102d62c8c655823c8063076c2da402f893a2ed2006c003005e0e1c01888050b9a0c8418f87e7061620ec4d487c70f020034446828700820e2c36a404183b22322006c02f000600c440283870b9a26a4190800d02f60102006c031070e038c1798003005e208440280a5001a0e9a020cab1192d00c6001802f006220ec18888cf135210d41c386ab000600bc018883b0622233c4d4830d0fce0c3c3e38501167100c6017800305ea01043e383250fce01244bf8003005e230c0b7800d071a0c94050803110410126017800300821f1c19287e7001a0ca4467816f03ae01241c6827102ea3234277833d11910106001802f05b2000c0178c25005e000c00687e70082230c0bd86c6808300bc00187e70082233c4db800d070e140413c838d02ca0a7c39b8c61119205ac591856f001232ac5f48d4504d10106001802f064e30943f3402f870e010402a802f17fe1482017c04100aa000c01789a902ee2c5c53881f5061e2b520faca710462003441987ad01420e34596825482ef29c434e8a29148e19bc336830f09de16ec566405580820154017822f061623ea02ac055008205dc072c97f010b0b844d340558082000c01789a9070e0154042817b03ea080c07240858082015462c8003005e26a41c381f5040602141858b48810b00341c6827516863164042880684071a74280826c83eb00340fa830b0fd227fc3fd41f58fd6201c41884c314a10396419830b0ff901560208003005e26a40068cf100aa05ec4198819061a189c14b87df03520b240eb80e503ea133c27b846d199e0ee44b788bc83eb2cdc45e4055800600bc6788041001a0e345a1827503ea080c02a861b051a184430e82a116ee189c52882c9058e03040ef83b30eb2126c3478b1e8407007441988191126080a0fac00d005e01040018cf1071a09d400e8b4302ee0aac090865d042a2d1402a828d03ea12dc13d8b77168a189c1a58a510a1e1cb429485f30a9909ee40383370c4e0b240628afa83eb0034020802f000633c410a8055135207d43088b2f05421874146861b03522ddc3138a51058e077c13d83b311b60b3c3bc427b858e077c16480c119a20ecc24d8687163d01560fa8b45001a0e3400e8b430006330c04b8b3f04aa01542c6425582ee00c44034215800600bc0208cf1001a20cc40c88930ede0a5c31382c7071a2d0c12882038756069400541f5801a05dc1c387cb0f9a189c14b8a51058e0e3462b81df0fc61f844ee87d482ef0c341174041800600bc4d480410c660a8c1b8830502ee07d412a8b1683eb05dc0bd81f500820a8c00183710c6600bc4d480e31956080c4e687fd063e1f7c56f8d0c82ef07d4001802f135201041518371060a18cc10a817712aa2b7c12a827b06421efc2ae80c10aee17841b1427b969205da12ac69d090e1a5210ac1f500820dc41518633000600bc4d48cab042a255421580c1163602940734215808207d40718003005e26a4101847d042a0dc44e682c10fbe1f242ae80c10701085618f8bce84070a8c1b88305188a0dda0fac0e3005e000c4d4804106e206e615183050c76311a03ac97f0f4d0106017804100ea05bc58b869d11c21f0203ac04105ea00bc006807502d206e41c681f501420c843f480310ff907d6006838d04ea2d0c0bb80850f5506e603a8041000600bc4d4869d02ee28a43c7866f0cda0c844a9417782d2346c3e44169864a0c7c3d44075801a0e3401782f5008201d40b48a35012e0034363827102ee1634018c27b04ea000c662892101ce0314063803082ef038c01782f5008201d40b48a35012e0a7c00189a908c61efc40c81d717e62c3c07680c1018e00b4459863102ea333c29a8b6708be1a34222849b096a0f4410481b903e905d62e18a3f068905a600686c700061d143ef87a70fae1f2c0508347071a09d45878c91018a00c203ac02f0d3a23845504041800600bc4d4800d008205ec03a816910321ff418f8cd90fbe0b5c4594169800633c40174075935219746788175053e01d404b83d5057901d614f807507f2101427b8117195619bc1a283090d0a1a2400585c9036a242c45f407582d2133c52e88b30c6201d20b4c8bd02d62c8c6674075853e133c2848469199e113c17388be80830e1c071804105e600bc006838d168609e413a80750b1a00bc0018cf1010b0074006846301c624845a480a510da29a443489670752031406181a700221ad203ac00d00ea1f2405283a680eb1f2c18f87e88083000c0178cf10556048417a865d001a01041188243066e1c0451a80970e4e1fc40ba870716860e3451d8275018a143a020c003005e33c4155812105ea1974006838d001a09e413a827b0fbe1d143e887d7066e1f2c37f87010c4e143c06282c914760a6c14c8b9a805f010430986170c7a195c32a86531482276403a883916c20214160802e810b0c3c3e280470ef6227c006881f0c4e0a5c0eb880d034a0b1c0ef81bf04220bec085808502ca05ec362813c810b00345a1838d04ea0eaa03ac0410cae0db2020c04100ea01f441c830f0f8901f619483110f5901d61c380410e5e01d43e283250fca01f44bf880280fb01041c3872f00ea207c3e280a102de227c0068085118213741c68b0f01da24e403e80c5002615a2042c3870082)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x142418a87c2807b012426782b3100212e410c824f115a2ba423681c1077200f43e184f70a120344625403d8092133c0ab829509720acc400824f115a2ba410c81c10cd20cac0b887e308aa042c094803d097511560ab8049052a12e415988010432093c456877702e221bc18a88370cca19a425e889b143a102c40e424f82ae012414a84b90566200434f88cd0cca086433484cf10de1ddc283850309e61f0c625832b062a05c45d185910fc620dc073854f0a96241c11088850182051428a88b715e6116c24f824f092a179422a44b98566149c4004157856620040ab852700920a5426782b3100212e44568ae90382155c28484230f860cac3f184bb850a093225cc5030aad0a561598801109e0a54422415780920acc40084210972312c0ab884f108a003427988ac82af012421084b918960acc400838702ae232c19780350f8613d445641578092108425c8c4b0566200427b81568973012426784bb0a5212e225dc2b31002213c422831f0b761f8a1ffc35b05460c0a19bc5ad11cd08661598801013e029410c4295801a0c8410cc8ad0a0e1f0a0abc7c306560c543f188370d922312024c049118904b6686812b8b76240a084c18f05e200e4253810880930124465812b0b9a1f0a095c04911960acc4008317106e183419687e2817707644cd404981760124456812b164619c42de8c4b0982283a095c615153a15a2069cb23178e2cdc63e8b9c809304ac3e182b310021de402487a1001a029442780d3106e055c46584db17ca0cb42d587e3050a04b44d0415781a620dc09587c301762c8c19e865102d6178462540d38566200402487a1014a04ac3e180d3103a259c0e0800d109e0c4c2f887e311960a1459185bf178e289c62540d380921e84006884f0566200409587c301a620dc18985f10fc6086446540d38ef226441728543132a0a8c1ad89cf0c66240418186a5127e08641ff40498566200469382b3100202ec09587c30ef2063c1788bd301fe0124060881d10da0ce409d839b02ae281a024c18f0ef203fc0698a07009104ae15988011a2a07641598801065e0a5446540bb8566200425d83371a4e231444281d9050a04ac05d820f80720bc4107412b866e23140ec84bb115a0acc4008d27070e1de414a88cb134217c409588368be30acc18b8800866f221446284bb056620043f1833711960cac3e184c301790cde159832d100104ae095833685130e941cf828910f5176e15988010cde34cc3398569106e170c18987e28ba714542e344bb8ef21d0c46281cf097622122e6c2b3065e20022acc87b00d209260898bfa83cf0bc423940498e86079c024412d930e0cdc10d812d0491155e2b4866c8aab116c25084748973232c2db88c4856715542e988cb0ca21734427829f0ab20acc27985030a0e312c3e1832516e21f8a159c5590aaa174c46585cd109e1de41a285db0f86155c25c82b318d6265a159c5550ba6232c2ac85db0f860acc2e6884f0aae17a46258b23118917a61fc85e1822e33222edc5d3119615542e6884f064a1f8c19e88c48ab3173442785591159174e2e6884f065217344278555064e1c6a2aac5cd109e20dc18785548ab300342ac87a08aab17343e18bdf09710ace3e185cd09722efc15985548b9b0bac5df45c78c92247a2d3c05b00c6067a2d2c29f12b514a62d5866314ce190c41b852915b223322aac0b50aa9168e27e84ef0ad22bdc6254149818a039c0a3814911a5059e062816701cd16661b086570d42272a2b4c64f0c9a312a294c6430c7e20dc1b088cc8817137431380a101da039c49c8b2514b6152c2b48077018a004c20583bb0e121b3c36586af0a520d4c5c2458d853e29122bac6310d2515a626e8a4e8abb1a8c5e0455985de2efa2aac5550579155e05a80af115a00343d044b989720adc1508742897312e417787a08973213c00688ad09721d0a2aac1d10e85149e465832d065e0c5c3f187c30c1a20da27fc3370279130e27f8d270986184c3278a491895130e26180390ef20bc40c7816b189613dc3a181cf1346312465a8a0689ff1de42db856d140215f40e783b089872f1c0d48c4a89830f04442421983b20a1417287790b7e2744123898704321d0a25cc2a1039a23da259c505077a310a245c65b15f903be07d80ef092d0a4604582910c921822239c3a5073a066443d414b8d3e34ca067c2cb058e052c06744618eae1d2c191877c888b12ec6b481cf076510d60ef88688867022c31287fa835f06bc2c3442b880e00241d883b508e50fae3078cfe87d30d3441243db8c922e321e5cc0f10910eb6039849887570d3443643a78cb2278a1c5c2430f090e0631a845b0c3e0a8436e4377930a23440e783b486db146c244436383561e7a1aec0030f310d6605a8140868f13cc6274337930e086c1ae42fb8c5e161a179c4a9032e176a173c0a119210b665f887d285af0fe420285c882a312745fc414f88a22d7424180c90bd1032e24284830196008a00ec17b0a96053c5a2801d0a1e1c1439686bb0db21c4c194800d0a520c8c1888359018e039c075800f015a11641e788d8820b0544082427b804e359a13ac9d910a21f3c18d882284e326140ea83b2842702d4109426d816612ac084426988b6127460c403180621f8212ac297042b0cec5284203801a22bc19387da83eb031c45c417788ba) (ReplayFast.packedGroup 6 0x1cec23a84c50a0a101c2c88af281df015c030805f013624b4003802b005203bc3be812d0e76068c28284f50bc9068e23a819f8c3a052e17582b8825b018402f805702420c7450d8b9306c20c1408e8a19129503be33a85db0ee9026e00380910f22149c06380990c4e002c173800d14ba20fc228873b0eae146c28e85170e6e03bc04d877d122a142427b8127880e16dc3ba409b814a003404d80a30a4e1d8c00d812705920b2c12b8ba9025a0d5a077c0070a4e20fc28d873705ce2974052800d0eae145c04d80a302021df40778127015a2a3a093c5270eb61d8c00d860105320a5c33186b30d7a16bc37f833281df00343ab852714ba001c41f851b0e6e04043be85170a3a1454173873b0136028c22880c70eb61d8c00d8ba901de294430082990cc62dfc19b40ef801a1d5c0038737014a1d2c080877d0a4e189c19c80ef0d36049c096c0a30a4e1d6c3b1801b0692190c4b086cc824f018402f8057000e286c5c9895b05720af42e2839706fd03be0038737015b18bc01e40998a4e001c04887910016133c096876d01de025c0d180ad0132183c23a819e815b001c005876d0a4e031c030805f00ae1d6c00d8a5117d6306c66c829905360a5c2a28737143603ac00786b70db6052c09380ac8297133c003800b001a136c3ab814b0ef9068e2678527000e282c3b484db107e1df428d89a88133001c00580910f22149c096876d01de025c26780991296067e3b4800d09b620fc3ab877d0a3619bc34f873681330ce4003800b01221e44293812d0eda03bc04b80c7099e017c02b853d0132067c0d18569028219c421284070b76012a2b4c05f000e1cec08e809f158e1d2a0d1c0070016149c04887910c4e133c096876d018e03bc04b805f0a7a02640cf83390ad21df20cfc3390a4e017c003892b023e0cec48487570e6e1a5434f877d063a04ec39d40998a4e189c00380910f2204b402f853d0672002c3b680ef012e031c26782c100c2015c3ad8763003605940d1819f01d6003c2f8892b023e0a5c48482cb0e6e1a5434f877d027e136c26f84d30c8624b418d847b08ea1cd420f861d089e09ec4d286090e9616440d6809911cd17c602f853d06721db426780070016149c2b4877d02961e0428d836d06aa0d4c61680228ad3133c030805f00ae00ac014800709b624b44d584750c3a113c18184850a361cdc34d858b1a0d04b626780070016180c3b4800d09b61d5c3be812d02ae2b6a12dc05f00ae018429386270b8e286c3058b5f06722402077c4cf0a4e189c030805f00ae001c0638c91029203bc07480e70e7624b40398545090a234c227860708b20b2c12b8475193a1d2c4b38011034e27da096c05f0056009c3078615112a040634f866e81df20fc0638a3c8123001c0058025004e04b43b48637020e024426784db0efa0bc431987d2812304b42b48025004e18dc08080bf0242025c0838527000e1da4071800b0c4e00ac3b1801b0be229742348a5b0eda113c24980ef0a2a18c42a4878100f60244599825b02fd18de003812d0ed2002c0158025004e059431b854b0a9e145421d84930eda2b241dc83e30ebd18de29385690e96001c09687690016189c26784dd09b61cec3be818f0fa6005c3258775166e18d618f87468c67001c2b4874b10b6183618f86050e6915a6096802b005200942b482ed0416076c4a488828be300ac0138a5d1572152a2b4c2ab000e04b43b4800b0056009401387d30ad2040404b8bbd0e76243c26e851514ba124c3b64569800e0aac02f805703422ef42f8412d8be604b213dca430ee904b6301876d000e002c2938627004a009c3a5812d0f02005c28d827b0e7602c40c7810084f7017c02b80610a4e189c2e38a1b004a009c197877d0ad2025c13d810102ca0e5c62945698242149c00389670656070439a856909e6181619e87748ad318141a285bb0ad1181602b850314fe2564203412d8e96001c096873b06420c54197832b0c0a1d5c3be8c790e6a140c279869f0c1904b63a58025000e009c0588101031e1f4c230831f14ea2fbc32587350c3a183c096460d9926101a302c321062a0cbc19587570efa1a7c56746038056009c0ab89128bfb25e401e45f3816617c6177827a8bcb101c2f0c2cf0079176e4d480070e6e1a7c48a866f199616dc27984068b9b173c64f87788b47141c48b86731912193c2b4c5c3080d155e2c787788a532cdc3ba45278e9e00ac3ba84c3990200f2260c49f0ebd12f600384bb80061da225cc63700791156351885e884701840038903060632ac54b8d2b080d0dfe11f81408567129c3af41578c6a00f2024c6270056009c528876d093a0dfc24987810a2a2a2201ec4b9007a22fc0ab8048852b0bc4239839f051621ea127c2a712c9055e1598d211001042e32b86930d2a042c2e28487060d042e15384870609034650383a08093213c35188c5007a22fc2d185da807b0acc40085270092133c1598801021600f42848503084610843e188ad0656029c3f18a57038212ea01ec10b007a1e8402480d1099e0acc400877902ae0cac18a87e3106e093c62584c509e6287445680a714ae0704178828508e619a4123821b0da22bbc10289ef006621ea127c28517e6072c3a1421986c22b620abc7c3007a1e8446282b31002130c442410b8566349c40040d1856620043288569106e)) (q (ReplayFast.packedGroup 6 0x189c015802702b7171c093c515079103ee00780130eda00ac01383c901b6003c003873b032e004c3b6875f01f60bac1cf40fb894600ac01280270aa60f8c1dc877908d6113c4bc40db801e004c3b680fb01b62e4c23181210172052a07dc025004e12940cd82ed020d036e009876d001e149c313802b004e0c743be80fb0b8e145406d84a50925036e2938627001e004c18e877d0d461db40fe80da81f71db400387370a62056a06dc527058200ac01380db0926174c3c04013800e004c3e9800d01ba03ec3be8007001e1cdc4d4869d0cda19bc66584ef024d03ee003801301f61f4a097c419089503ee007875f001a001c07d812d86521cea07dc73f004a001c0138b4b13d9004e00382ab01f61cec14d87910026025c5e887748027149c22880c7001e0e1c2a1814908d6103c07380e900e6004c0c086eb0e1a0eea07dc0fb0e7e003c0cd8025004e0bb407f809708a2149c160806100be11a461e84cf0efa04b435186751a660e141cf40fb88a2003c2938007018e028428884690efa133c351812d1a660076484892a801f001c1288769001603ec00e800f025e1d2c37782b2825f149c31381a104a203ec09081bd0c2218745c9831d0efa068c097876c8347001c293802b004e126c28a85c70e6e04b448a853508421432097c0fb000e002c18e877d034204bc1dc8251001e149c31380570056009423e81a3096204b422683e4837b001c00582510ed203ec26e801d001e06f404b8a5d056506f60d0801d05da0ae20d0c00704a21da400580fb09ba048400e85270c4e017c02b8025004e1f4c00b81a106421d2c4878515013211a404b82ef01fd02660158027089e114404c876c825f001c1288769001603ec26e801d0a4e189c0158027025e1f4c00b8ac90eda18c423381bd121d04be00382510ed2002c07d84dd003a00ac012802715921db449c8467012e029c227874b05da0ae407f861102ca04ba14cc1db0ee903f649e8389045503ee003801d001e002c030805f00ae1cec07d877d01fa0a6c18b8a1b05320ce41b0878119ba0aca14cc0fd003a001c39d829b01f61df419683e10e69087e14c8734825f2a7c24d40fd800e1f4c07d877d003a03f43a580070e76345c36f40fd800e348a07dc0070e76007407d80fd177a001c3e98527003a189c00b831f058a1cd207ec0fb000e1f4c39d801d01fa1d1c18f830d0eca1d2a07ec00f003a0b9c07e8165000e1f4c01480251262007417385270c4e001c3e980170c96018402f805706720cec50d81a9025e101c27b81170ce2087c09f412f8b7608841a2812f060d0b9e00e8025004e03fc00387d305de1d2c31a801d0a4e189c00b82c58c9614a4015802909ee14242f240fb800e1cec00e80fb05350ace159876c8537063c0128007004e1d2c5de82ed01fd0a660148025126903ee293800f003a00a40128299012e03ec55e89668533001c39d801d031e0094013827b85e203fa12dc25b028204ec0238117080d096e27a8505080d094600e800f095a1d7a0d1c51b0b8d067e3be805f00ae01843028a1a82b71db40158007004e1cdc4d486310d3e23b424d86910c3a3442096c0070e6e26a408040ef93c200f204cc6310935007600e876d001e026425a80290eea026e4ee803c813300743b684c1001d02561e7871503c50076003800b0a4e189c00e879080ef24f439a401d803a01dc39b409182f233a203bc02b00521de43178bd90ee9007629380c70a3612142ff85cd175900462c3803c801f001c00580910f2200440078617003a1cdc4d486570efa24ac18b831b0e9609ec39a401d80561854013860b092e1db400e852700c2017c02b851b174e20fc50d892d0cb621d4203401d8a4e001c32986590f022e9c49540118132001c04887910016017c0158027012e004400e876d092614542a5817100ee1cec3188c9d0f02056c29f8469097e096a03bc0970a4e0b040158007004e244c6048cbb0ed1007604b8527000e324452e8c9d0e75004604b80990a4e189c00380910f22002c3b1801b0e9602f41478967003a19d403b876d018e052466c82cb01d2039c12b81a700e600440bd835713ee0bdc22c809480ef18c404d401d8132001c048879100161e0409686030ed9003e04c800701221e44005805f0056009c007876d092614542a5816502e21cec03b874b013618c400e409b8056001c0138913092e1da42278af080ef001c00580910f2202640158027092614542a581710e7605ec3ab816500be0074318819f092d00760ad853f097e04ea007c0990a4e189c00380910f22002c030805f00ae1d6c3b1801b018e026c49680ef02f6235448380e701d6152c2a7800f0a2e01dc0d1874b003a0b1442e838d04a21b3200ec52700c2017c02b833906760cfc50d8b93003a1df45f784230ad1068e29380c702f6039c075800f11aa1d8c66c833f0d8103be01e8757000e002c0488791013203bc3a5812d0e6e11f402b806100be026c496852719b20ce4317802b00520b3c0d1853d080e1a5434f877d065e1cec2828775078611ea0d1c00717de11743be832f0e7613d423a412d8a4e189c66c80c7051e0b2c12b836d06aa241c0bc802281df015c030805f013624b400380910f22149c06380990c4e002c3ad801b01de1e0428d8ba718360d541a989070a92121450d8b93067205c42278457060a) (ReplayFast.packedGroup 6 0xf214dc71900790a6661f803c84f7154401e427399d600f2137c2db007909b62b2803c84d310e401e425b88fe00f212ac8fd0079094666d803c847f2f6401e421f987200f20fecc15007907ce478803c83e32c3401e41ef931a00f20f6c95f007907a65d0803c837b28bc01e41a38d5200f20d0ca130079067e137803c8303241401e4151940600f2098c985007904b64c5803c825707cc01e407783da00f2030c1e90079017e0f8803c80af0f4401e40498bbe00f2023c5d9007900ae2b9803c805307bc01e40258b1200f200ec5850079006e2b8803c802715ac01e400f853e253a003c00f0026007400d8025005209cc1c3874b000e18342304029804a006c1c3801d00261d2c003865900521e04230831f097a04ac39a4029805600a42f040278d3a217a012c01b00261d2c00383210e75006e00e80130e96003c003875700361cec197832b0efa1cd435186c90ee9006e29380130e960a3c007801d0eae015c030805f004a24b422a877d000e009c3c88049032e0cb439a833900360a141cd401b8a4e004c3a5828f001e00743ab805700c2017c012892d08aa1df400380270f2201240cb832d0e6a0ce403b86a10f020d4c1aa84fb0242150c1ca8047093a1db4063801b012e096c32c8221060621c417981d90b72091a00dc7630036039c1d680e8808f003c00e875700ae018402f8025125a11543be85270026065c003874b065a1cd4013828f0f22012419c80770d4213ec0968967038206040cf82210bc6011c09e824d022e101c20b841d0abe05442a04047805600a409880471202101c655861b0aad067e1228131060d060627d819704b6282c48c82210c3a0c0a03bc2850741009e25580b100ed0096009874b001e009401a85010ef9009609085270c4e004c0078543004a025c3b1875b03021e042f7802708c602f43ab8197033e0ce433e85150ac212bc3af419f8026003c012802708c602f43ab8197025d06060138013004a118c05e800f0eae065c00e8361025f0bc41cf40278a4e004c3a58025012e259c0e08463017a1d5c00780070d461df4196821e804b003c3ab8197003a149c009874b000e009405289670382009c351812f0ef9056e26b8452804f149c009874b004a02944b381c1001e1d5c0cb801d05ea001c013812f806a0cb409d81410e6a045c0238407044204bc1428246825f16e43ba40278eae065c02b877d0a0219cc0a08425033e012a012c00f0eae065c0128027025d04b60038097025a1cec0ad8791032e13ec09d81170282149c02b847b141626ec20f876d080e012c66c822106720c0c30e891882b712ac03b412d812e018402f8057004a009c053809f125a1cfc2558946803b004c3a58007125604b43ab801d062a1cea096c0070026216a00ec01d000e24ac009874b001e0c5c09686a30ef904be13d873e825b065c003892b00be0c5c18987970efa1cd402385011912101c07dc64f0cdd02662c5803c803b0074003892b00261d2c00780bd06160c5c3ab83130efa25cc39a401d800e24ac009874b001e007439d830b062e1d5c189877d0e6a1a8c2d14077804a009c4dc401d80260c543a5401380ae018402f8013125a003c00e873f095617ca00ec00f00ae018402f8013125a007429380990eda031c12a8a1b172601dc3be8007025a015c030805f125a0a6447b4077870e149c160806100be001c27c86511a661a741c1842307120c0c39d822b02de29ec661401d81321db402b806100be004c496800f0a4e0094003875702b61e4406380770efa1a8c27c855d1a6600744d4407781321db42938007004a003c02b806100be004c496875702b61e4406380fb0a2a01dc27d8197193a04ec09782f5052e242408f8a510e6e195419c80ad0d421a52097c05700c2017c009892d00ee1d5c50d80fd85d6340a03bc757000e1cec0128029066201da07dc0990eda149c0038025001e015c030805f002624b40ad8791018e189c24288d30672113c07d86a1005600a407e8c1909f6065c64e8359095211e40568779078e31041678c7c81fb03ec09780fc82b7066c176826c825f00a40128007063601da07ec00f0d42018402f805714362e4c32b83610b4a253c24386950d2e18bc68340fb80ae018402f8013125a003c29386270052009400387810b8e18fc50d8b93113a19e42e780fb025e0c0c07e806100ae001c27d81970b6a0d6411f8a65009504be02b806100be24b400386150996196408e840709f6065c64e899d06b103ee015802912020c1430980db8b1e00f204cc05700c2017c009892d001e149c313802b004e09a422d849d15b6124c30586310a2a121c3c080990eae15743be85c7143622744804099801e015c030805f002624b424e845b15b618c43c082690056009c24984870a2a149c1608387186e0e0c31f86490efa2b1c50d4013801e00ac013846300261db404c800d0e7e12942498531097a1e0204cc5270c4e003c009876d0eae026404b80db01f6049e14f814a81f7149c0158007004e056c49540db8eda00ac0038027084e1cda04cc757000e036c39d800f032e004c3b6805f00ae00ac01380fb0e6e14c42cc8493013223b42518469023e133c09e812f16c503ee3ab800701b61cec293800f0026189c030805f00ae060450d80fb08aa0ce43be8a89001e1db40158027024d060600785270eda))) (q (q (ReplayFast.packedGroup 6 0x3143fe81db06ce212c3ce800d1152004c4b688808747127c2fe4367818a0d463fe8a95001502e609080b8818b031414d88bc85a713cc2f4429b80262204605896c83d316dc0f741b793d62f5a0d3c3d1074505262568444824b194448140c5818a2fd2091c23d060903160db8387018a22a44608123024a0a6c1b088330a8222f2092c819051e029404588c312ce04940a4863d0ca220cc1a5834d034d052605289670382316c23683b9117a24ec4b781e90fbe0cac3df41258ede224c0638a5d0292294407380e906a604941d6429b814a192c14d88b318b6297214dc64b01c618c42ba86950a76118414d83a10bba169c0f488bc85370e8422a87bf06561f7c61788bc824706dc45480e3070e0314091836705362722091c12311850a6e22b87bf050a0cac3ef41b7818a23043ce835108c20e1c0db864b06d602b414d88bd0d2a14e4169435185e22abc1a887be836f06dc4614351862a11cc41941e982d6352433740c59182287c49488a9086a031440c812390960b943ce808b014a0d4407380e9024601cc599843f03d220ca21fc08b0ede224c18a834f09310d46172808b014a1dbc0608957072a20cc18a834f06260d443df87df08aa0a141cd833907a201ac391439585ca07a61ad82a3007d031621a879d011622a405288c1143e24a41478967072a00b40748a69018a031c09181a706a60294045812312ce1dbc44981e90cf22d04396850f190a08dc21f41e98b9e22cc0ab88bd002607a400e443f91821f7c19d88bc834f19ec33e82c70baa2d040d3843e8247219c44985ff024617ba1cac435143e0e5421a879d051e022c45481df0596031c4608a1f109622cc0ab80a512ce070434f81e9117a154e0d1866904d10e56454879d014a259c0e0884b041207041ca820a886b230450f8929036f022c21a86110566206445e81b7059e173c1ed8552836f06dc005455390660a9c005455187360c142a7c11308c110d642582f1110222f401c833b04de1f7c40c8313065620cc3df89f313ce13fc145839b041a0ce421a42d385a6333a2a0c313062a1f7c3df85bf127631ec5e3864d199d14f6063890885130a24239818908450796153822303c914a614586988a4f087412181588a2f146c60d8511818e0d4c1aa809189120244011450592ce031c04b8485089e11e214ac45b02ae187a003c00705290a26003828889ff001c2ac41e7800e079a260c00709fd00f6003803c897b001c6824381800e0e0225dc00712ed0fa600383e8888b001c2224473800e11ca258c0071341010600380408927001c4124383800e0e0a23fc0070db9097e003825e866f001c19b447b800e2192238c00715dd09be003826e84ab001c12a4461800e281a22cc00718d5115e003899088ab001c4c34453800e2ee2226c00717b907b600381ec8873001c5a34427800e26c2211c0070df50ec600383b08803001c2004417800e258a20ac00711b50ed600383b48503001c14043f7800e0fda203c00711d50f8e00389c6811b001c04643d1800e248a1e4c0070de50f1e00388a4876f001c45043a3800e22621cbc00711c50ad60038890847b001c43d4069800e01a210ac00711b90406030802481a3127c248409f813e2f82017c00708c6236c39d81fb1906219200bc007004e1e441c383f70802236c33a8623002e0e8c25d4027805e009c406402f805e0c44013880d0e6e034400388db07ee10046508b93015a08f2013c02f070e0e5c01382150e6d009e003800d0ed21cdc07183b5076e040443282f50dc62bb404b8027193a18c43f8800b0e7632443ac4215800e00343b483b5076e0fdc20088db13d6071c1878325159a2e4c39a86e315da18c43f88cc30eb2025c648402f870e00bc1cb82b5099e085215ac007001a1da41fb840111b6219464e873b061e0c945668735067a1ce210ac007001a1da446d83b313d6071c0bd854b120e0c3c19285150eb22e4c39a8cc3012e11c4551402f901a00bc068c3230f6500be003880d005e1d640068769076a0ec4194873b016a11dc24f8730805f001c006876906461ecc194873b016a219426784fb001605ec4834027800e1e4401380970e6e0ed41db83f70802236c5668ca1005e1cec0b78b4715da18c43f88759016f031c073402f8f2200343b48007016a1ecc46d83f708022b34601869d19c1009e003873707ee100446d80d10fa600bc5668b930f6602dc0138c02805f1e443e9800d0ed20bd401780b510b500be1d986110f2200343b4802f0eb20a3405b821516ed034639b82b5000e1a8430b861107ee100446d8acd17260d8405b8695032e14cc06842b58c2e1cdc15a83c70e76157418e880c878f02d461d87b3062e203215ac0070e6e1a8405e80b9056a065c1d2839f051622821d1c543095627ac2154101800e24ac32583a302021f4c006876910ca3274187873a8747192c08083978fa6216c3d987d30642001c3e9800d0ed20fdc32e8c3111b607ec18f8377972e1cd201ec377007906be0d7803c87030e0401e42fb85f600f2138c27100790b4e169803c8713296401e4385882a00f2129c25300790e0e5a8803c86ff0e8c01e43598aee00f21a4cc77007900fe01f803c86771d4c01e43379a4a00f217bc98300790bce652803c85cf2cac01e42db931200f2167c90b00790b16511803c8573271401e42b3960e) (ReplayFast.packedGroup 6 0x2b0209bc387105e347c18887f9115e12c464e8af503a204dc1708231070e0df432583f4896324943b444998026076c47a8a62886f0994034442d8c6214c434a440b806e08221dfc4b9077d0ff612187688267196c08b8132872313bc27e8272871f117427688d08703029c49c4337853a0a3625c861e823b04740ac8063189908163f4832b0462025c3f489d3063e202440d803b0cba118c3d583fd122e1fc4591816b0ade2c541468117086e07941848305024611540da8391071e2fa403f820482c3055c22d8160851b0704118831f10120ac44e9832b051a321c08b87aa855f317c3f4426987060e02109c7f915820a7c0de81db057906f61578c9c834f01cc216403b834e00ec134864d0c9e26a413981bd1081069e4d483370426069c0ed80030ff1069e4d482130ca20c2c0d3400f801e102a243c00f09d5115e00788e68863003c5fb417f801e05fa13ec00f04f910be0078b0a86af003c1ab442d801e126220fc00f0d71106e007870a8827003c390440d801e143a1f8c00f0e390fbe007899287db003c36041a7800620ba01dc03b034d0efe01482ce834f09a4327864d0c2600241d8857a80770fbc13482130c2600ec2bd83bf10f900ee01d82690c2615ec1df87f2807709a44d4833703b2084c328863d0c16184c1f88097014a029c2bd841f08360efc20983ed0496274c0d3803b0f0611540a043ed812e0fb451b878a87e309a430983f10c0e11ac1dc857a87e30cdc0e082b0825b122409643ef83b60cda134c64b0c9e193430585bd0cce00241d98268834f14a43058617034d0fb641780a70f590cde3098a2b0c9e1934309800905730ec42bf427395fa002400b42138c9a193c63e86130af615fc0ed8b1d0c9e193432885bd17b616fc1898aea81a30e7c1d283650845014e26484cb0c3d0146265811e809f1e1400687ce801f003c44b402b89461242007c8790056223c007840d111500ae04d80610e4d003e015889f07e20fbc1f6805300a2013c13986210116188c31286270fea228c431881108b6084c5cc887900ae0344243832910860c74007882a84e7225c015889f085e10c41398c6f114509ce19b87f510f204c40e083c1002600ac44f8273085e10b422b84cf09c629b43db888f18861e542828483062e204422782b888af2de4139433790f209fe0ed813084e700ac44f83f107de0fb40298051009e21e42038b6d007a04c427d81d917320cc43eb4271802627920b0c05701a104b627e8672805721e4015812d0fe900ae01584b1108602b425c88a304fe2042015c4b11086115c0b0888b0ace0cdc22b8161111612c442180b5002e00ac1388896805700ac13980991022077c0da8cc70bae20aa0b0c4b102c2210a2b4c02b00c20d9a22bc45705421c9a22bc8a30ad2222c22b864b0c3e004c44b445787e20fbc1f6805300a2013c206886300ae117c0d084570aae225a2b4c4b11086159c2b480b3066f0cdc44b45698962210c2b383f107de0fb40298051009e1e542b484f9007a2db22b4c4b10d5a210a2b3c4ad080e1ab43ca4565836e158e27c866e896304b43fa8a950e4d102e0b8840a829f18b40a744938c56124a065c62d01950b4e1c384b081a7034c16941b995ae06e2069c50701a50db6314836c8a53066429443db8c560f6a2afc62b0b8d06de20381b687cf13d41f3454389f22ad225ac543096914362a1850c8a17150c28544498a86112229fc5430a7d002e2af800a8ac3158c005455d8ac2002a2acc567001506760ce800a830f061c005418b8316002a295c52b001513c6278800a89df13bc00544ed89da002a0cdc19b0015127624e800a894b129400544a38946002a257c4af0015111e223800a8a6714cc005452f8a5e002a296c52d001514c6298800a89fb13f400544fb89f6002a0c8c191001506560ca800a8a03140400544ab8956002a27cc4f90015153e34e800a89531a840054197832e002a244c6a30015101e254800a8757018c02c8406825b21e444b8557025a2c8c22b864f0756222c09883c108ba07045078299012e259c40843ab891221e444b8557025a2c8c22b864f002610bc2168641111e055c02b866f0d3e07c2096c879112e155c24484cf0a9e222c2ae8457025a16dc45181a303822ba43ca83ab0ab1157626784ef0ab32de400545578b7a06f22a7c131039e1c9a244c843112e0cec18f87d688af002439343ab8d4621e401c82f10336115c4088927000e03041d5882a836f1854326864f036d0d9e0ab805701310d46063848885732bb4415427f8686338a12fc5bb0571094e121825f08fd092e1a68252818b0a1c13f8068801722f406283510f7e092c425800b065e1ff2005c00b05d60d9c5c84541850a23ba237c15700ae30221a8c351106626cc00543518496212c1a8831701890a6e0ec81a2826704cc15a813a8497092c50f87fc8497092c614879c849722f4006829b1151088611085b904950f5615081cd05d60aea005c3d5001510d62e780da87ab220421a87fd07aa10d43fe82a108de1e7445e856f12da22a40068a45109513060308aa888df10d43fe87df018a197419889d70f7e212c1ea82cc88af00e41374445838204c221fc39b0a9e04ea21ac0c5065a1f7a1d6c3c1176611bc23c42818026187a11dc281084608ec08984c086cf0a8400540c586ce031463a4367917a)) (q (ReplayFast.packedGroup 6 0x19bc267854314ba025c093407b802e1e0c1a1806788120f341bf401780f61ea403e80670f5e0bbc4a8801681bb1ea454a873a819312bc55f407d8f8a01ec3d480670f5e01f419387a705de0a7c52681b080cf01ec3d482ed00cd01ee038807b0f8a1cbc570819b05e20cb43d3828513de0ce411e86b110d101ee15580710cea01ec3dd8543095603243d7831f0f4e148428787c08193066c244855d000e14542af87ac80f7197407187410f6201c4313845101ba1ebc0cd8489000e1eb42af890907b6331c148834f019217440d68b5503c602a437840718c4e0b0428d807106860d541a9809100460a3c1d78b7500de038c0a5832f00f6137c269812f02ca05fc2a6412f804602440a5832f00e20d0c4c7807100de0244097414b82960244038834310a201bc071802305820a3c3138b75075e0d4c1aa851b02ca063c2a581ff0a9a1f1426a817f8a36110416884311759052e048807106862144037812f867219d4472812e80f701ec0bf854a8197008c1478627012201c41a9851b029622bc06584510a3619041d784d909a205c60b883cf175a1c44322841a82e319dc199414b804601c41a6832f090a1eec41783fd065a1f6a07ec3cd1abe0f5a037c02300de0cbc3138071069a0cb40b880798f161e0c1c5879080df189c048807102e21e8a011c51b00de20fc03884110686052c0488641004621443e287a315220b32037c14b08220244038834d068619d407e806f042201e4063802306d9084610887ad0f760a7c5264211842220bc5c98a4a8423340c47281bc80f31e643c58d030f0501be03883430822189c0b8841e8047189c28d8c6f00e20b0c23e8d410c7e052c1a9834d0686008c03d806f00f2137c269821109020cce3048595079e08e638983f084230b2c1e787110e2e1b5c20d86f70b2e164c19986d3047105c628d851081fb214441c87c501fa22ba0a5c411012201c41a6834309fe05c42718851107222bc14f814b012e02cc64887a282e3104427f8627012201c41a683430a36152c0b8821118de214441c87a3115e0a7c685421180e20d5428d86271a7a0d4c03d854b02e211f46a083430422008e1a98355004513fe28d807106a6137406544118fe6024440184850ff210443ff44e1850611c2242c07106a60d5428d84db0887190403d8022882304c40e787b282e70404200414f895a234208ec0090239032e03d845101950246038834d045e01c41a68091068605cc0e084110c4e146c69e847d1a82053c22187ec829f146c038834302e6189c23e8d4101220d340e08411090a138469e84ff0ffe070444180391552083c0ef8077050a29dc23887e10182041c0e281c3095a053c45544ff80e20d0c0b98627069a02440e084110a3611f46a084850cea138432880130afe068c2de83b90b5616dc27f8575026231f41e98427080225f4080457590fa2b04554854980c2100227fc62708fa350403883530a36114432087251592032c1e784d100f211043888c2b083513863138d3d05e224cc221c1c11082213419d81310f9e110c42344858c4e34f40e087870f261e7c19d81310f0a1e64221c1c50386053a208c411142e107e17782eb0f191046221882282e701c41a983550a3611f43138d4102e62eb42ff86470c8a120c011807b079e1c4420d81ff082232120b9c6270a3601c469e847d1a8202441a98355068605cc011821195160b420b9c071069a08bc28d80710b9e17ac2a6817300de01ac2a484cf0bce17b419c8651083e08442428302883f1944038834d067219d411c8999159e156c20f84858c36184415383b30039107e3288303195613fc10d89de80f701ec2a542d18ba2304457981ff0a9213840bf409180e20d4c1aa851b0c4e031c04842c38c0e0b0c24242c78eca1e0c168878a80e3146c3138b090bee27d42ff85cf058e120c0ef83cd004901be03780710a9901ee03d854880f3146c03c41a781ce069c074414d8c7e2a2433d82c90ba2053420f8a988ae7139426b862b069a29441a58a8907b62d042e8841f0e5915c632e8317065e1f64656883a8ad713dc69f456786b62874684893e8a1f1b2419e855b09f1132e26588b1119209fc444450583b621da275cc91001d132e6a587a5001a132c42944e788c20a2c089812289970bac6a344c989f219aa258c329064e0c443dd87db128a20ba21bc82f037a0c2c3fc4195832a01a2109c03b15ed06f645581db04260adc45581bd03b6068c009857f083a1f6c1758847064e22bc01d85b7158210dc19287ba886f13dc337437d929a1da215ac1db05de2aa4030876884cb13f4335424786c2062a0cec36b076e11840ce83a483af3544273418b85d60e741cf818b08c1054e12682470102054a0dec1bd03ad054e0a9843683af22ac0eb81a2837b06f445785bf115506f645581bd105e084c1888a45108d084e1508768837b09443b441b198d231ca09bc18b033a01a203fc1171956196c03f8137056a2fa209bc07f026e1f6c193831f115e1fe40d8813906fa06f409e41b18612016c1e48087042608ac5e481b10411084e10988ae80ff04dc3ed830d105e0c9c4578651063e1fe414f807f04270fec2028a0d0ce2084c455407f826e1f6c186882f064e22bc328831f0ff20a7c184826504562f2402e81b1068a1094025808300fe082209bc3fd026d0df65f4813d0a12) (q (ReplayFast.packedGroup 6 0x141c2ab81f708f221c430c860f0c2a03a448181850726109409f811f12fa0c0c5e4801083ef02d421983f70ffe30ec18988350ca21e7c46488b50a2e206c25c8a1d06b63114633417d999a013c283891719c22adc14886730c261854305863d132e02d41fb817d03af0c4c41a417d8ff610445d687e90b9e017c00840258b360092065c0cb042222aa065c8ab108e1a7c458848910fa00ec0eb85cf02fa032c453815700ae026c0fc855283af004c0f983bf043105f600981d70ff200ec34f88b10912032c45381f302ae015c04d825504d6154c0ef81f7102a115459488688197032c5d688150c9205f44174219914e032c40a421180760a440b582131505075e17581d682fb0b94108835b05461542011c7e900461fea0a3c03b1206141c0b580b5028615e447b82a108f5050e2838b23141e11e400483b4825f141c01d829101be15bc22e85070ab60c4c4118ca30d06243206fc16b16462bf2067c6490495002e00587d4810b19641274031812e043a005c00b0fb61f8406f81308017002c0be87dd010a1f2c0188071019d00c606780310f9e1f9c34f8143135204bc3e4866f1996051c01887cf0f4e143418a84c5097e1f341b089010d29050e09787c902fa1f7401887cf010a1f2c02780710fce1a7c3258915187619bc66587a709e60c5457582190f99043e0028a7c8127115c2098b030dce0be40498143021d0606309801b0cda332c2e4400783ce1384003417d8ad21cd2005c00b0fc9052e05084ea828f052c3f040cf8fc200c43e78489019e00ec336412f80621f3c54a873481f3116c237404f89121592018c04f0fca002c3ed80f90f9a0e1c19487a70ec200c2054c407071d013e05487e10b6e04bc0a380850f9603e43e680030fce0e1c02789b50f920c843d384f7022e34cc0a7817d0d121a14167417d884e32aa0a7c1df179221a40a6c339060d033e09784ef052102a60a380030fce03e43e686510152153c33640a981f21f343288671028e02143e5814f06421e9c00187e701f21f343288745099e13dc284814d15d6006c02380cf0c4e0a3c0be800d10d20cfc20686e10151033e0ef82fa815302b43138b01051e21a4067833908861454054417d828a0d04164414f828e0e1c02780f90f9a26d43e4414d82fa100a0a3c7db0fc2051c3e487d516f602ac39a4147864203e43e686510cba02143e587a70a0e277c08b845d0faa053c5368785084e1f744df8cd881f303e418887e481f30c3c3d380f90616141c3e480b50fc21f540ed83ac81f30c3c3d387db070e013c1858baf0f9100f6203803c80eb140403a40df839e1cd2018c0310f9102a6023869a813b15bc153861e80e703e41f1400b810a1f2c06f87c90c4e01cc05387a7014a1e1404e80a9051e025c3e88745028e1f9c001863f0f9e00d45bf818f0276050418b87cd022e0534359818108ca136c26b860907e216542c8867915d6145420c800b095e1f520c0c07301be1f2404e874501521f440a686bd0e1e051c3f3863f16fe198c2d6845707762e220a6c1a50e69051e06f87c900e6029c3d380a50f0a025c18b87cd0cba1d84632818f06c20bc401a843e81bf01cc06f804f05de025c5d587e081bf01cc04b83d50e6901ce161872b04ea01cc06f831d0301037e13a807301be1f9c16180850f961f443d3814d0f0a051c0c0c7cd053e29143f0414d84ea01cc00282cc828f0a5c2b98a6681bf0bac254824703161f341db831d0a261e9a039c2750cba02143e48c51065e1f343d3819705aa01cc3f384a90cae0d841d0842d08c2037c29989d480e70b543c282c3010a1f2c3e48be50cbe13940ad832f04ea0e1c3e88745029a051c1a981a700e603043ee80850f96189c3ea87e1094606020a6c28f0c4e33640a642d58f9202143e58967038209d419787a7032e0a3c17880850f96189c3ea8aa915c6041a13ac65d0f9e0ca402787cf04ea267c63242d18a2a002a161c0850f961f842d582b30f92259c33081c10b050ace00281a2852300ec337426f80760a02077c0c101dd08461ff82a3073211541318566810b08443ea808501af00a406b4211810a12e401487e105ca0b1416a41ff8912158a0f6c69f1995021604287e083c712745fc408583da013c3ed80850f9e078c30a845d06421e9c3b0812f1205078e0f6804f0fb6078c14c86130c160e9c014821f0afd07b60f187e101130ba425c80291382087c04441e3810a0aac62c87ce8363116c307829d05c2116415d80b3123610e20d6c4f9080e0ed423f4085810a1f220bfc3b91565052e01d866d0cde13dc097c5b71559049e2798a0481af0b941b283d108c22a3203ac54f0cdd0196093806505d218e406b896900661f4a032c2e90c72035c4b4806506160c3c18687b3175e01d2032c2e90c72035c4b4892b05d218e406b802900c9049e45a812710fd041e01c84af020d00ce1378033056607b2093c03905cd03a667f85090919039e23189a9007631ca03dc1df0b9e0e1200bc071002e1e0c063807b0f522f1443683550e820d4c0d3809700e61eec53b81df0f821ed41e084070262304c10f4073818e114451880a512ce03a4073801900e60fb203dc07b0f8a005c3c180c712121eb409383270f4e09440134127802e1e0c06389090f5e1eb403ec29f148a1f0203dc0170f06031c48487ad00e2194403d87af0912) (ReplayFast.packedGroup 6 0x1ebc0be8007028612243e380910f7a1f040e281cf0e7507160098157034616dc0f880570f6905f607a87af00fa1ea41478783014a0ac43e081c101ea1ec43a0833b11e60bdc0e281c3046e08cc1dc8b9f08da11ac35e84cf0bfe34cc34f84890f8e282421740f58f5a0dbc3d780f5075a1eac25c82e500661f040be8176875b1f1c125c0170f7a055c32487c10026092a07ac7c1075a0c4c3d482eb01e90dbe006836e858f0bbc16344118f460034457440d8f26003443e44098012009a1f4c53f093508c64048815001a1e22102c2051155009e0138790840b081442641d98c9a0fa20acc21d02b107460e883b0821708c4085400b83b2002a12ac255001504fe118813e88072b4400542d784620b5a027c231009d06061188180829f08c40a740d381a6002a08fc11f00150ffe51a800a87fb143c005415382a6002a101c23104050886110800a84bf097c005423b8476002a144c28900150fee293800a87e708c462a40c5818a002a068c0d100150fc62a0800a84f709ec00542ff85fe002a1f7cac300150fb6374800a85e70bcc005425184a2002a1f4cc9300150b6e16d800a817702ec00543e187c2002a02ac055001505d60ba800a87cf08c4653433d867a002a1f1c6c900150cee19d800a835306a400543d797e6002a1eac23118b10f461188760877b309c00542438486002a0eec1dd00150ebe38f800a875b30bc00543a784622f221ccc44d00150e4e4f7800a871f108c005408d811a002a1c5c2310b890e161f9800a86fb2a1c005436d92b2002a1b2c93700150d7649e800a8087010c00542418482002a026c23100990d6e11885ca86ab16ec005434f8b72002a1a3c2310b91087610e800a850b0a14005404b8462012a115c231045508b6118822c842b08c410a43418b82002a19fc5c300150936126800a866716fc00541cb8396002a0e8c1d100150a1e143800a826713dc09943018ca20c0a17dc28b04790be6038800e812712942ae4019814a17fc322846b081e006404942ed81820354436846116510ba619682d385a6002a0d2c1a500150b5625082d48437086c00542d587622fe20a1c69f02850916122800a859b00e42b4841685930ec423b42c58c8a2e02161ca1101c20164091425384a6002a152c2ed06fa25341d882a484a713ec12942b9837a1fe2152c2ed016629ac25e847685370a84657418b8952062a149ccc70cf6077c21a428d83561e32042c0850f3e1e4c3c6819d85ca05f2042c79f051a1e2c0d587a506e206743c18041052602143c8419d833a0c843c3428d833a0c2c3c34283843e04c20cec1ab0f4a25fc005819d061a1e2a0cec64b06e206e20c5c19d031509d61e8839c80f309d42a784890f4a01e43c6417d81ae05f213ac79f0522084c13a428183b62aea13ac4ef09fa2e52123c5ab0b662df42c041ab835601e613a82470f460c44194807884eb10f4123c24700761e7a123c35d04b209d41ae84f90f3e0e1c2db85bd04e6091c3c9427586ba101c3c941ed966e002a0d5c1ab0f3d02ae22d83b507a6087c05541ab83da06aa131c29b001507b633a83870ab60d741488213068d04762ad82908217245432883610d3e07b40858ad91a66184448084f30239096e429831f1009096627c867083b30764107425584861ce2127c0c7182e334a123c45d11a1074e0e9800a845300241d94205801a1e7a0fbc8bb1192026c44441af8f36003445341a5807624ea0cac1d90015061e1fb84010a1505fe0bf84fd0df105fe5b0850112b905f6162803e82e30c9c3f640e98a362eb407485f70c0217fc0b8848282ef00a412d4147801a1e1a09ccbbd027104be1b9830281eb04bc07a85fb122a108454a84150b9104be54a81db148a186c15c40f58d3e04bc67b8a8112e203d401b83b682870bc4097847106d20a0c1ce413f8b8a08a41318010825f0e7c1d2836b08c1047e3378c93038d037e22d80de81fb0c5441a40e98a322fb206fc49d07d1034e01d8501166d032e20283fb1646084c286892880d7136c18081c117ca05fc658405f830e0652027c0cb0a0e002c027884118762224441803b028e2c8c0b587f300be050c63e80d3062620a202fc855012e02c43c98731034a00241898829054e26b408b83e71956203c09185150672259c035886910da17dc0e2825907dd013e065850701d2013c48b82910ce619342e4404f8196017c027884d036e013c28380a901bd017e065800b027e017c3f6884d025e1f4a02fc13f01d2032c283800b023e05dc02f817d12061724283817d1206166c2ce81af0c1e141c53984331876232440d88b50a3603f401480da835f05f423c881b08a60a320bec6150c9a193c5c7847880bf002c0bb820500be1944326864f16b60c4c566405f920617242ce859b0b42105415284b900be06bc0df41778782050c2838b231876081401d84b9002607c452981770501047e065813f01d2141c160817d078229b40a1811f012e11144b3417d819605f445a82c1093e2b9c07c417d987601c4464413f8196141c05a814714e604fc61d817d119201c445a406f80de1e6a0becb4d103504fe0658147109903a6065800b01d204fc0fb81b702f907de2ad864b02fb05ac426413f8a0e338448b8673104618544cb80b506261fb208fc7fb167a10443f440e9801605f40278c3b077a12cc66683fb07f2))))) (q (q (q (ReplayFast.packedGroup 6 0x34c41788af039219441c388ab07ea06540de8391050e015464d822083d3034c41788af0392194428083f480ff034c417807f115d072645781c9070e19d40f441c9802e31cc1c38675115e034c41783250ab60f8a0dcc8af01a620bc3288339068606e440a41bd8cea0f8c19e819507ae156c1c8414383b606f41c886690391034e186830f002e0e1c17a8143115e22ac33a80d2852714c4005425d895a0b3212ac8c7065a0c5c197883504aa005a12dc83506260a12122c2850489094e22e84ab09da11d2125c21d061107562b781d512d908ee45c8071103d08de27b8016846713d400b422b86ba0a145128244832313242de85b70321084630786190c920a4a039c52b00e61332095c12b002108261a6849283ef104442841f1918e00f444340938a56024a0f3c8a7018e20520e3c52f11fd06be03081be82030d24080815707a5064627c84ab085505fe2068840828710dc42340bb835e2122048c32d0fd9018e12e822a806b18741538063038e1da405d800b006a000c3e94035854e02ec005806302860a7c3d9861d038e1da40c8832d070e00d4048414387ee10542008121101a05fc0f382728177018c1538617017601d440640bb854e0a7c3d983b1065a09ec39c409184760232031c29f054e1ecc15187f107ee105420080630122002c038875901761f4c1398c0281770a7c15387b30766100415187f10c3a18440c783e105e20bb41af83e88123018c153829f0f66186c048880d06461f4c1b083e081230ec405d873880c70a9c14f87b3065a2034031800b02860c7c3e94063853e0a9c3d982a30fe20fdc20a83b308021874308867504e602440c782f10eb20bb424d853f00c608ac1d541e98ab6084463941e7891234ca0e3c4fb095611fa0e2c341158105c60b88802833f022c5ac41998c7e040a0cbc8090006205205ac0b5002d043614b85250e521b9420d810d0b2e2e2a0bec5b3020505760c88016829f0cfc4fc414194220c1c0ae80e0825b0364129872e821302c400b406b86aa1022005c8c900d6002c3d284cb100a04240068571119e24a414881a506562ac2084c8c9021222c40098889032a25b2084c4cb02122012035c4cb100a2324444806b116204c40ca8109809e1ee2035c00b0f4a2224464801302fa132c402828f014a0ac403581c1119e15fc19d85570772068c189832b128616dc41d801703ee323408b814e81970cfc096404f863e013a005c00b032e233a005c8c90016032c08483330996201418f892905210426065803b0ce103ce25382cc8197002c26588050a022ac427c84ef09fa323419080ca8017065c46784cb100a002c45880f302120e1c027410990a6156c18683251076338400b40f39192065c19d88ce8017065c46788c90076132c402846302820ee41c0801701e6042c0d4828500160f12079c4cb100a065c46788c902820ee41c0801708c600ec18f885301e605ac59184cf08da2b2404b88bb02120f120a0c4cb100a23240cb88cf0332005c0cf8141063e214a0a0c197119e23240cf81e901e7065c46788c9007605ac0c782f102fa0b042b58c8d038a025c09d814101e60454230839b11be012a0e2c197119e232401d816b191a0bc4265880502fa259c18981c11076045c213814f0246139c598419f807607b402a856a8333065c46788c902fa132c40280a712ce0cac0e083330345013e195804f002d065e2658571100905f6265880502fa15c4467417d91922084265880502fa005c18a883b072a0c84429417d89962084444819d04b6042a055c4c3005212e4055829882d313ec00b410b834a034e2ad80d2811305bc00b407b832e005e3e0807b0f76067c0b487c50076071c33885bd12ba117404482910d3e1f1c00b87ad04960a643d5401782d21f1403d87bb033e071c0cc808902161f1c1ca87ab002e05f43de419f8f6a05a43e285b700f609c43dd419982d20cec3e241698f6a05a403d87bb0e76074c098416981120c6c196816883170a8461a417d94da1ed20b4c7a90b1a1eb2066c4ad01990566318861e81131ebc04481690f8202243d487af06161eb4397807b0f760ff419e825f1aa903d61ff82510166009a06ec45b0745022603d87bb0f8209fc3da407d850a002a03dc7c1011201f408887af02b21eb406e80f50f520b7c3d5801707b6331c03d87bc82b3022403e811102f901f606e87c7015a01f43d686570f8203d43d4829f00261cec10e851f02b101f603e87af01120c443e2407d81ea1ea403e87ad03320bac0c5419981121f1432180dd01ea1ea408185ab05661f020bec7af00fb03d403e87a881bb02243e283270f5e037407ac0890f8a03d43e381110f5e05f40cc878303360ba20ccc17d01121f1407a87c702221ebc05283170f5a0e543d58967065a0ba40e0828502ca04dc0768077005a08220bec0890f8a03d43e387c102221ebc1968ae111ca0a140f38ad300d503d604487c501ea1e0c052817d09b632c45f2832d07721f042d582fe82fb03d43c180890f8a0c5c3d68657001a1ebc1b080ad09521a5421685150f7a20fc1ca87aa81eb05f43d780890f8a0ba418b832d033211c43d68285076e012407a417d811229ba07ac21b033d022607a817d0f5602241ca87ae81131f040be87ab01ea0034044878282fb03d417a817d001a1e0c16387a90f820c7c19d417d81ea) (ReplayFast.packedGroup 6 0x200c0178851033a207c03880c7015a08fc1e68aa7050622ba072c01306ce22e40a4803905ce23d440f805d00e2214405682f1043e2aa2066c061101900fe01f802f0ffd01ae0f6866e807f220c463806b18e600fc40d8071116a127c12e80f8816f0a840e6403f85c20a7401f833918e603340d5806b02f61b1c072406b98e6101c27c81b7070602dc0358336816f31cc20381b709f209a445a82b3103604140d5816f016e025c0d64105880e0bbc0598039020906b627c840703590ace27c8407016a06b60d68bd5039b073415e40558356003402a42b1852604b40054299851a0034533885082ef06440bb8068852f102457e428780260cda13cc49f01f1097e1d3838b00210586309861b1a21057e06e815f02c102f608b8123032602f409d425385e2063c1d241fb83f619ca127c19502621fca125c043002d03be28a80ee849312ac084816908e909160848554848713b44a5421d854e01fc32c848a80ff087403f81170611072624b815f82be072209ec1fb0279089630f8d5d0609023e01b84470086023a0e3c215099a071c67680508447111c047422180d20314205413d846e2bf2090c3cd00ae235c42440bf824202fa026c1210099046e090811a802f04f400b413b8276005a10bc501002d085627880168307060c00b4185830a005a021c043002d064e0c98016831b063400b418f831e005a101c507002d02be057801683f7142400b4117822e005a08ac115002d044e089801683db19d42ad41e98cea23920e4c6750a7d071633a85e280171a4400541bd8d2a002a0dcc693001506d6299800a836312a40054047808e002a0d4c5390015069e1b9800a83430dd4005419186d6002a0bbc369001505ae1bc800a82b314d400541538a76002a024c0490015050e1b0800a82730dc400541358d3e002a056c0ad001504ce32a800a825f194c005412d8c62002a092c65700150476316824e82172c840d340df8c56037a07dc3d10259039e02d817681b700ec0c840d38c7e19ea058c03b18190226002824480ff0a9c1fd40758792054a010c4ef004101ae30a81b080cb000c02a405f80aa211a02dc065098611f41e9405980be005a028c52d001500be155831f0642005c03f802f008a0144328812500b206a4035405180a20e1c03f8321002e0c7c185810b1069014603f831f05560c8400b802f06160c8c63c805106660d5419f8409106a0166121840080a3240c022c055001a017403c402f80fe0c8400b830b063e0aac017804300a201141aa836d024a0e64639825f001501161908017005e063418f804300fe0aac185805117d219441c380d300fe0aac18f830b0642005c01780510ca20c8c02c81fb0162011202cc2ab0642005c03f805900ba140202cc2ab063e0c2c190801700fe00bc028865100b501460c6804300b2022419a837d027a02c4028805d03da31cc03a800a805f01fc190801706160c7c1558387005e022419a80db0016042c6398acf0162156c25582531ab20cfc56640db80fe0c2c1908017005e0aac18f8089066a0c8c63c81ed1069022632683551206015402e8501000619cc01ac54f001500be03f8321002e0c7c1c38035005e0fbc1aa83c7024a002c0858c72805f0c8400b803500fe194418f8387005e045c08980690112034e00581a904e500be1908017006a01fc18f824306460e1c5fd83c70016042c0178c7280ff0c844b54021891203ea00fc01f004229dc3a64045806a0112020cb6f00820c7c190801700fe290202ec0410642005c5b7830b00ba20e418f807f8486203202ec04106160c7c02e404581120df4022405d80aa04bc0738321002e016c28484f7045e097c19d89f880b707b441a824306ed01060208b6f169e200a020c041061a1faa020c7ff0082016c192801680b72dbc19d8802808301545b7880301ce00343c3838700821ffc0b5805b09762fa457f805d07320db202ec16b09762fa457f856d0d86133c58e866d006a156c06983b90b0201fc02e8689028501fe10a830080b7039c0b5800d0f0e00d402d807f078e04ba03fc3011956089457f405d85fa089c09c404580d20f1c124404180aa00343c3803516de200c073805d00820164089804517f631cc1e3800a80bb01540068787006a039c02d804518e6002c1e3830104461eca022c16b009601fa020c055001a1e1c01a8b6f1006039c0348043008a1ffc0208309022e04d436140418f662dbc4018055001a1e1c01a83870ade089c02e8009036a04741488041042e32ac09986890d0a067c3fd8339012e09e452e838d0a8a1d4406d4143803616a2097c0030015034e56484670ff6113c0ac407f84861eca02ac0d311560154005812f0ff201fc0d08013015a0a7c30f8143076a014c12541a180aa002c45580d310fa04bc3fc82b900fe068410182b50f31068600980ad053e187c16d85570342357456383090d12004428283a680ff04bc3fc88ab105e01fc457830d05b50686056805703421da4560845f031501fe03f88aa8287050c0e987688287068c0ba81c4825f34743b4831f04a1034e02a800b0cae22ac01d88af062220ba044c21b025d01fe19184b10ff101561c380550cba19d435383230571015602a807f063e1fe203fc8af01a620bc45583870392050c59183450b7a09cc67281ab03720a7c02a83f3071a01fc044405583d2)) (q (ReplayFast.packedGroup 6 0x39a013c027016e032c01e8081801e02cc00982ef03b615fc0a282ba807b0a343c68081001e004c0ed803d028a15fa040c28d0101032e05b8027021e003c0ed81310195059e00780b308c60a9414d84a10eb1043e00780b317a1032e00781db05d631fc0308790816f009c3c3800f02921fca05ac00f0026047c1384027804e000201ec00f0026076c01e857f02620f4c1e180cb052902060078b7d015a09ec1de8175052e04cc22e818b076100f600780ad0026076c0d1857f003a0f0c023835a804f00f40878081004e0cc405a4027801e076c05b8027057902060078b7d0262004c040815f86522102087c171049e003a040c00f016a0a6c040864308f60ec426782470cc5020600780b503ba0a6c495403d807a020400787f307820cc413d40818662043a01ec167007a0202050c1430141020600780ad0026020418d817b0fd604940a189fb060a187c1818117076a089c0e78cf48103003c040824e807b057c0bd81690fe600f4007415f80e205ec3fd815f0fe50206175808082f7003c05a8bd082bf003c0af823314d905be05a87b282cf0abc17587e882cb1fec0b0c0f30fe503e6337823701f1043619c823d1512111c16840c38c4614f41a589090abe0f6c061810c821f001408782eb016a285c4a8831d1255037e40480df104505760e4849082ab01a410d830681bf14f406f8848825b099c0e240ef80ae0d342af8909042203ba044c233098e04ea043c12d026605640de4081816a2d4a03ac005050a0bac1f883a5028605dc03a8081010e02242d0822a803702b400d8047002100ce0c7880300660e4c40f833902ee21a40ef83851019054e1428252820b0614082414f824a050c0b381bd073e0e740aa839681eb063c1788135073e03d4129414585420ec2097ca0f10e20fac23c4129815a117c0ac80570935048e060835881fb051428e867e81c706340c18068816f02dc3e940c588c206d40de40a18362028407180c481f3332c4d240e5850a0312050c1b1014103861788c8e818b01ec1d040a7815a04bc05340af81c2041a021c005015d00960ae80e5004a03140348043088e1a62057c0af05de0afa06ec07f0fa5035e04582ad0cbe1822065c133025e102201fc12500fd003e01f87ff001e0952053c047037100860de83a1036a0e3a007c03f0ffe003c017884c801f00fc3ff80cb0656032c01f800f091204d43ff886b0ee6008418a8835013e03041ca881b00e20be445a88ab01ba220a010c00f026a12243cf8033103601c445a80cb00420a143cf803f0ffe029c26e8a570382083c44140cb807e1ffc07c881b01960e540eb40cb81f2206c065828505ca220c06b839b02ca064c0c2806919fa07ac06080eb005a0832065c0f90196206a07cc00f091204d44418071116a15a439c40ed8b3a166c0f9407f854e01fa068c1170496005c11e8241060d008609488aa801f00fc3ff800f10360e54172883501fa0c4c068400f81da053c091879f001e0084435877305f203e20a7c03f0ffe22ac0278be706aa053a07cc00f004201c445a80ed01f2220c0c0811f80ae055c04c801d00ee166c0e240f981da0d5419f89f90c9e03e2007c1230f3e008401f80ed0ffe21ac3b9811f06560c541aa833f106a27e41ca8be7103622ac0ad800e823f26a401f87ff023e054c40d839505ca075c068411f807e1ffc455804f023d054e0b7803f0ffe0c4c41a814302461e7c05289a9004203b42d582d702b622d4096896702ce06f411a85cf0b3605840a988830bea0d1c230843b083a0e7402b836704020f920b7c9a901f1056e05280c702b628f441f4123800e20d401f87ff062a048a010c021007e1ffc189832b106a05b610b8d3282cf050c0dc415b814a2972094c25d1105048e01f87ff000e096c12940ed97c603b44fc81fb13fa20d401f83150ffd03b6327866c819700cc3cf40218042076406589f8807f00fc42682eb091d028609280ad0379005618e801480db048c0898068802b18fc27480a114ce16b42d8816702b611a45ab841302da1b9c076801500da04a2068c0d1030a064c1c78274820b064c03440f5851605da01fc03f064a0e1c07a816f10e60af207ac2a10e7100fe1c38005007e05bc1ee82bd004e1e7a01fc329007d039609281a101c9009609281a7004900fe1c3803f040a1ce417783ec807f00fc07a830f106900fe463803f13520e1c0b781050ce2080c1ee820482df02bc05a8204820b231c19f835513f20e1c1ee879f040a009c50781d1057903e6336866f19960d5411b89f881cb044c18240e3836a1182013c0e501c60a8401340e5805e03e45a780e481f30f5401789fa81cb00bc40189fb17990336424802f0ff5025600980ad03460d6c023812f003a0ac41e9402584360c0a000c025019a0002012c887118e009406688f4804b221c46380e5100610a401c82e7103e0bc40cd8107018200940ef8a76804b2aa40e7880c8003231c009888706ce22e407287a3004a200c0178851033a207c00088af078207c413d832b02d10006063862500261144052840f1286235c1e683cf01321c4405686fd06fe0eec1a98a7700020252012c01304fe076c140857f034607dc175820704160a141ec802506b5039644388c7002603341b388b901ca1e8c07c81db0afe25b40fb819d05d6207c105807107b202b404c40f98c4a) (ReplayFast.packedGroup 6 0x21e1e2822680e71fa40ab8013019d01be03784cf00e616ac533800080e7087c049806f07f201cc007801303b101ce0078569030d01be20283f902be0d6c0af85ab001e01bc22f80a9013212d432d807280df16ac0378023010e027c055823a813f045c0688193030a08f40aa409982be16ac007845f013e02a425a807380e60264055c63f020634b2054c013023d027e22f81570026109c30f4099903e082441c409380460cb411d408990060c6c3f54087865e027c0fa881e81032b1412640738fd208243f5406b802607cc04d826b002607140f9400f816a003a017c03b00e5003e0358081001d007601d8671035a05bc67f400f805e003c055808707a602b401d801303ba00740308047076a083c04981d303d605bc04489a4812700bc056808701560f4c2a481dc810f00bc056800f007601ac250845b010e02cc0c582c8810f01ac0078013005e02b404380ab094200ec14a81310112024c28189a5031a011c2d4801302a204fa049c10117f102261538730810f116c25084f302b202dc122809910ad00be017800f010e02a406d83d300260224049815c811301ac2558405048610040b980610302022206dc06b001e12ac27c803b0026055c22d8295048a0b541538259012614ac2668099892a035408d409382de06341394087801e00bc01d81ed19962f9c1058272805f003c035802f026a021c255819b01be036a043c02f010e003c09a80ad026200ec0358013021e052400380f507a6332c04c804d003a11241358529008e05dc03489a5035206f2043c02f00d6003c23e8167026a02b4098803b0292001c07a8ccb089201342948177010e029c4d2402f801e01ac01784f9095602a4244819b01b61564049812701c2322a017c02f001e01ac0a4815f02de0634096806b021e00ec00984a102ae0a544d282a917de0604084412d901e01c443f410986920184044c1c504c203da017c00f007607fc017813100d6052400383d302be05bc0c68669089202240268529047a0424631807119a10426007803b084e05cc0968302811300ec084818f025e02240e9415f802605760a883b102d100be0ab845b016e00ba098c22b001d00be03584a102ae0e240ae400f8002003c196802e80ef01dc0f840fb82f606845b0402f805e000205bc45d013a1002017c00f016e03ec18b802f104503ee10d82510761037e02884ed0ab900860d881250286008205bc06b00260bc40ca828503aa152410340b580d6016c055c14900d501ce0b7818d19fd01ae0358073007602aa039c00f00d600bc039832d007a2142039c00f005e01ac05b803d1081014e0df80530482005a035c06b00e608ac06f80ad016a00ec6a981a303b606340e9845d004d02d605687f30262354c098820d1a26117410781b313f60aa203fc135034901ce03f800080d702d403580a901f6244405a806b0152203c05a806b01f602a403980790152076c06583d310fe21041a1837e81f703ec054c4f9041a02a420381fb031a10aa039c4f90076078c0398101835a074a07dc03b0fe600bc0ff884080e7117424e807280d702d4115806b01f6118c027892e81f709e407d406f80de1e2207dcd5303ae118c038804f0ff501ae05a8131045601ac3f980df88c6013a035c1db002605140c681d309e600ec03580cb952a0ec203fc65d001e08fc00780cb065a0cbc18b8013043607541d8813300fe08ba065c001016a003c06580df095603ea06fc0cb001e20b405a800f01960cb40ca813102be01c4007801303aa08cc1228323109102d600780cb005e202442880b5065a0a340178851032a00bc09880df065e1f4c0e7821c816b003c01782ab00e2033405a88408197000406581010292203a080c0cb001e0404123832d03960ed41978248848f0cb409882f1050a081c03087308203003c0658101047f0cb40ca4101801e0cb4007832f00e2004c08081d5830605d40e94101831e042411980890aaa34ba065c0cb0001022622e81170112276a065c0cb065a003a04ec65b0139032e0ca80b7050a086c0ba83b102020bcc61181c4816f032c10d402783160ec2007c027016e003c073c4b905c2039a007c20d0262075400283b5001e0fdc2cf835a801f0a1c0074095812a003a06dc0db001d016e02d800e83ab075400740ab8156003a0a4c149001d062e0c5800e832b0654007419d833a003a03ec07d001d08d6199800e84570cec00741a5834a003a113c2ff001d087e131800e843709ec00740e781ce003a109c403001d0846148800e813b0274007420f84de003a106c271001d082e109800e807700ec0074205877e003a054c0a9001d080e173800e8403126400741fb8aae003a0f8c2cf001d07be261800e8027004c00741eb83de003a0a8c151001d068e0d1800e83bb08fc00741318262003a04dc09b001d076e17b800e82eb05d400741d99802003a0ebcd7b001d074e63e800e816302c400741d184da003a0e7c3af001d0736479800e83932dcc00741b9843e003a0dbcc33001d06b6591800e8357291400741a786ca003a0d0c34f001d06362db800e830715fc0074181839e003a0bdc341001d05be2de800e82d315ec00741458afa003a065c3c1001d02de40180cb0fda0c9c3f68329016e1fca065c03d004d02de00783c104e204c420181d308ba08cc0b78478807b003c25c819d05ca))) (q (q (ReplayFast.packedGroup 6 0x8419487ec804300140358137015a0cc4010831d0fd5005600488030662003c03287ed0ff21fcc3a487ef0fd201f400a8786805705dc0534011828e1fb2006c0651081002600487f3110e0cb40078013032a32fa004c0050012004400680d9001a00ac1e88039095e00fc20b402b801a0f44007803f004a003411881f700560d8c3c6402b832a017c05280cd039a259c52e845101ad0096056829300ae0ed4015400d801e017c3f68171100600343c383110fd627ec0124011800a00240358059000202840db81b1050a039404781768013003c004801100ca2144572800f00ca214404882510fa50046007805f02221fb2004c00f000a01ec03180090022013c40a82e9103d004601687e8801300140048011103e0cb43f4406385e212bc01c841703021302027c04f05d20002027c00f002620bc3cc834d19b2229c0ab805703f900b63f58803070e067c016808900f900b631f87490fde003c3fc8787004e005e07787fa802300140048069002e16ac00280090022200c05487fb033e01ec31f87490fde0e1c53384cf004e1e1c17884af007202bc083810d13ce044c4fd82c30f6624046738348804f1144063883f00ce2a9c2918353079e042c38880a30bf2047200bc0050012000419681510f6500460078073115d002603d8387001e087c142817b034200040048213011a2b02004c215013d0016008801700120014056802d1aa6076c1dc800f00be137401d8467089e009a016c011002e002400280ad0556003c0168d7f046100b600780131aa6060c1dc822b00be189c016800d061a1d943c5829f0dc60af42278ba4805b03c4420802d0f19004600b80091aa600440098d530306003c00cc20100c20ec2008c00f00be004c00881f6802f003c004800500ba1fb400c801700970cac1154017801e0174420806b001e01743f6819f015a07ec404800f00be00b43c680f31092005c56483b905b2076a00bc0e30456133c0d68afd0096005c019c3131045005e01d8117084e10e400b813b0302018404180f6805b003c02f812103ba01843e940198012003c02e87ed00be004c428832d032a00460c18145077216ac26d8aab0205002601180050022006400487e8803300140088019001301fc19581350076332c056820b0cde03e411b814f045200240ee83b103f2076a00cc0050022003c3fc87490fde04d401d8ccb003213740a58787001e1fe4009816515920ee40b481db1a26060420040198076082c337823715fd0046007800500d6004440a881f0fd20cb40164011800a004400c803300d2067c5e1806b070e004c40187ef0fe61fec26d831b036e0cc45648a5d01fa04940a183b9012e16cc081860102d2013c3c382f1031e00e41cd80ff0516050403685a10376018a027cba914a2031c08e835703c20b2a019c06b009e00b445c86ef0066056c3d1406b815a012403b404f90061fec26d8ac90772086a00cc019009e1fcc034c32d0001013e2b48001065a1eca00cc19f0032013c03785ab00d20cbc00040698002136c1698be5031e02943c9404f802607cc0248001005b0cbc08282d28033200c3f9809b03be087c2d58213020604a43008aca8023003c457800f0ff20a3c0cf800500320cb4007887d050a003c4538767070e02b4009807d0f3229440f382cb03be095c0d381dd002200b41e683d90b9e30840758351044e05e42a385ab04fa17d200cc32d051e003c10f817b03422b0443e809b15c604a2002c019000a003c02f8081032e01c4001884901522102002c00f0032001402e87ed04560cac16c803b034607b40c6813d0cdd006600c8023952a007e6a983b103b50066002804f02be05bc0c68019003e202c58a84b70046205c054880e8047188c28d8c070e4a03a41e785d10471007e0388235031a05bc00f832b0046334411b887f031e0bc401c89e7009631240c087588097012c0348115002d008e195801302ae033c07982f116ca20a411b80b308c202aa00fc16100450066002815f046a06340b7800f007600643f48b15065608dc189801f100d0066002815f046a06340b7800f007601c400c802319a20cac11b83131062007e21380bc803300140af80a9046a06340b78623009e1fcc00f832b001e0ea40098157019e1e4c5b28829014a12dc22f8237022e259c04e89db0386006412f8515029a19f2027c00f0ff2013c1154031909203cc4204005801e0014018806510a100c6020800f00be18fc01881028083003c02f804110a21fb431f832d020616ac10f40318b560202002c06b000a00c2040cd53034500c657c81aa800b18fc0358081020616cc009800500620722040c00f00d60aac0f482b880d701ac0498081000216ac00780130c7e040c08f887c8103021c079806b0132021c035808110060cac0c782f103d211cc17d839e810f003c0358081115e1e8c40f8803014a259c0e081a28103003c31f817d00e70cb43fc406b80d6003c10f85ab02f6068407d8199158101be0078195050a0204113406b87f21014035835b00d616ac037800f03d201cc10c8199047501ce04380a900e6221c1978152810f0bc4144406b810e01ac0494099816a01ca035c40500d6026405ac32d110d02ce32d845f160a062406a85370232058a055c54903a1026600787f91006136c2d98a66810f01bc1fc807d001e021a039c0730fd5) (ReplayFast.packedGroup 5 0x36001800100170a7425c802901ce0b8404d8b1880070004001800980b600e41014003801e00140bf800f000a017c00881f700060004004800f000e022c02f84b9005207bc00c83cd01762a9c19680c1032a294c16e816b04410026002800f00be00440fb800100ba1e34014809b0795001e25c8013009204aa002c03d0001000e0078055000a000c428832f0fd9000e0028003110e0cbc3f94005801e015400288511082000400780550fda017c311831710460a8c014820503de026c2e783cd019a034c553833902450016002807b00061fcc44382e900290016000803d0081000e0ce8001800a0004003822b1aa602040ed818d000602b401a806b001208b41d88d5300260a840d74009853e34cc277802e8007001400080070046003c0cb805f0006004c07880790012208c067853d02ae02ea004cd53001e004c14f8cbf057a02e40064007800a00040038009006a005c056803b00d6008400f837b11d209dc0da800b008e269427785610aba112c1ef84010302076a010c03502da08ac195822b064a1fb200bc03b02de0992004c0050002001c004807f006a02b401d800f002601ac6658137002e007c0c8817708c200840ec818d134a13bc3374021809a00dc111401f806a02b401d81bd014e01444d240198ad2009200bc0350076050c06283a0800f003c00280010456001c02f80030fda003c02f80031082003c02f8003065600cc006c01303f600ec10b81ad1a6619c41398117084e1004182818103ca1d740e3860f0691001e002800100121224115800d0336001c178801700120c644144017801e02fc064400d800a0004115800d00120cac3f9400d80f21224115819f001a02c43f4400d80120cac00687eb0a7a005a006c48913fa34cc2778d128013122401d82170cdd00060008009001e004c6a981830032003c0028009001a008402f80810026354c0c1841d0772007c2748ac90176009c14b80ed02fd009e00780ad0266117c0c5802502fd007e01080810026354c0c1841d015a009c1ad80470692007a013c06b00b202040098d53030610740568175052e085420080811aa6004c150806100a5008604080131aa6060c20e81b105d601d404a8c4900560d6a006c0010012003400780651aa6004c0c183b9010216ac01084e91592032c01882988043032c02f400d8012354c0098183000a003c0658197001e017c31f80811aa6004c0c1841d0b560034021817502220a3414b8299107a12dc27280c31046196c06e400d801e0034007805f0c7e188c19380f1107a1d5414687d3004e15a442440098012000200ac00f10f9002600a832f0011005600a88030012)) (q (ReplayFast.packedGroup 2 0x4e4112830103e60f9c04d40118116003c02f80a5107a000c01d865d000212e40098011042e0c4c41182a3041e007422784b708be2bc42078225090e0ce41624011801e017c001800109720c4c41182a3041e113c0f68af1099e0842006c03b046a19c40d184cf1931000e0008003053a00341718d53056d) (q (ReplayFast.packedGroup 1 0x1fb4025800100060214007817f001e017c00180010972004c0068011000e005401481ef0036294c116820f076a06e40df4015807612e400780130546) (ReplayFast.packedGroup 0 0x180010012002a001c0010012003c0028003008a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2368967 : (runProg 6 (evenMask 217) (s2368967,get4 s2368967 0) p2368967).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h52 h56 h58 h60 h64 h66 h73 h84 h94 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u51 := (R u60 (R u56 (R u52 Z2652 52) 56) 60)
  have u50 := (R u60 (R u56 (R u52 Z2658 52) 56) 60)
  have u36 := (R u60 (R u56 (R u52 Z2664 52) 56) 60)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2368967 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4029 u51 51),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u84 Z1004 84),(R u101 Z1898 101),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z362 71),(R Z4107 u36 36),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1210,Z2185,(R (R Z3236 u64 64) u191 191)⟩,⟨Z594,(R Z1494 u94 94),Z2371,Z3602⟩,⟨Z782,Z1603,(R Z2592 u122 122),Z3938⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4049,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1058,(R u101 Z1939 101),Z2999⟩,⟨⟨Z453,Z4129,Z453,Z453⟩,(R u121 Z1270 121),Z2253,Z3300⟩,⟨Z652,(R u30 Z1512 30),Z2394,Z3670⟩,⟨Z808,(R Z1656 u94 94),(R u101 Z2736 101),(R Z3955 u51 51)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4067 u36 36),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1112,(R u56 Z2031 56),(R u57 Z3111 57)⟩,⟨⟨Z493,Z4151,Z493,Z493⟩,Z1341,(R u101 Z2307 101),Z3351⟩,⟨(R Z704 u94 94),Z1559,Z2434,Z3897⟩,⟨Z864,Z1752,Z2798,(R Z3974 u50 50)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4086,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1165 71),(R Z2112 u73 73),(R u30 Z3178 30)⟩,⟨(R Z545 u73 73),(R u84 Z1422 84),Z2344,Z3427⟩,⟨(R u71 Z751 71),Z1583,Z2484,Z3918⟩,⟨Z928,(R Z1865 u116 116),(R Z2855 u120 120),(R Z4011 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4035,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R u84 Z1019 84) u116 116),Z1905,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R u71 Z366 71),(R Z4113 u36 36),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1222,(R (R Z2195 u44 44) u171 171),Z3246⟩,⟨Z598,(R Z1498 u94 94),Z2375,Z3632⟩,⟨Z790,(R u30 Z1608 30),(R Z2643 u116 116),Z3943⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4053 u36 36),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1070 u69 69),Z1958,(R u57 Z3011 57)⟩,⟨⟨Z460,Z4133,Z460,Z460⟩,(R Z1282 u73 73),Z2260,(R Z3313 u124 124)⟩,⟨(R Z674 u142 142),(R u30 Z1516 30),Z2408,Z3752⟩,⟨(R u1 Z821 1),(R u37 (R u1 Z1666 1) 37),Z2748,Z3962⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4071,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R Z1126 u94 94),(R Z2058 u120 120),(R u57 Z3118 57)⟩,⟨⟨Z509,(R Z4157 u50 50),Z509,Z509⟩,(R (R Z1364 u28 28) u155 155),(R u101 Z2320 101),Z3373⟩,⟨(R u7 Z714 7),Z1564,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3903⟩,⟨(R (R Z887 u20 20) u50 50),(R Z1762 u66 66),(R Z2802 u120 120),Z3999⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4090,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1172 71),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3198⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u84 Z1428 84),Z2348,Z3469⟩,⟨Z764,Z1588,Z2488,Z3922⟩,⟨(R u84 Z947 84),(R Z1869 u116 116),(R u56 Z2862 56),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4039,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1023,(R u37 Z1913 37),(R u121 Z2938 121)⟩,⟨⟨(R u1 Z389 1),Z4117,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 Z1242 57),Z2217,Z3258⟩,⟨(R Z625 u5 5),(R u30 Z1504 30),Z2380,Z3644⟩,⟨Z797,Z1641,Z2700,Z3947⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4057,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,Z1076,(R u37 (R u7 Z1974 7) 37),(R u121 Z3037 121)⟩,⟨⟨Z479,Z4139,Z479,Z479⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2270 u124 124),Z3319⟩,⟨Z683,(R u30 Z1520 30),Z2414,Z3756⟩,⟨(R u65 Z843 65),(R u101 (R u65 Z1692 65) 101),(R u56 Z2767 56),Z3966⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4077,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1135 7),(R u57 Z2067 57),(R u121 Z3138 121)⟩,⟨Z519,Z1385,Z2330,Z3386⟩,⟨(R u71 Z736 71),Z1569,Z2463,Z3907⟩,⟨Z895,Z1799,(R u56 Z2808 56),Z4003⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z4094 u51 51),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1182,Z2156,(R (R Z3209 u94 94) u122 122)⟩,⟨Z576,(R u84 Z1437 84),Z2359,Z3500⟩,⟨Z771,Z1592,(R u121 Z2525 121),Z3926⟩,⟨Z958,(R u37 Z1880 37),(R u56 Z2875 56),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4043,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1050,(R u101 Z1935 101),(R u121 Z2942 121)⟩,⟨⟨Z443,(R Z4121 u50 50),Z443,Z443⟩,(R u57 Z1250 57),Z2221,Z3262⟩,⟨Z641,(R u30 Z1508 30),Z2385,Z3661⟩,⟨Z801,Z1652,(R Z2722 u181 181),Z3951⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4063,(R u84 Z187 84),(R u84 Z187 84)⟩,(R Z1099 u150 150),(R u101 (R u71 Z2000 71) 101),(R u121 Z3041 121)⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4145,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,(R (R Z1337 u94 94) u122 122),(R u37 Z2278 37),Z3324⟩,⟨(R Z699 u94 94),Z1553,Z2424,Z3866⟩,⟨(R u65 Z853 65),Z1712,Z2786,Z3970⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4082,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1148 7),(R u57 Z2080 57),(R u121 Z3149 121)⟩,⟨Z538,Z1391,Z2340,Z3415⟩,⟨(R u71 Z745 71),Z1579,Z2475,Z3912⟩,⟨(R u84 Z903 84),Z1848,Z2843,Z4007⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z4103 u36 36),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u56 Z1197 56),(R Z2168 u122 122),(R (R Z3232 u64 64) u191 191)⟩,⟨Z587,(R u30 Z1457 30),Z2367,Z3524⟩,⟨Z776,Z1598,Z2586,(R Z3930 u51 51)⟩,⟨(R u84 Z998 84),(R u101 Z1891 101),(R u57 Z2920 57),Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4032,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u84 Z1010 84),(R u101 Z1899 101),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z363 71),(R (R Z4108 u36 36) u50 50),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u84 Z1213 84),(R (R Z2191 u44 44) u171 171),Z3243⟩,⟨Z595,(R Z1495 u94 94),Z2372,Z3604⟩,⟨Z785,Z1604,(R (R Z2593 u116 116) u122 122),Z3939⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4050,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1060,(R u101 Z1940 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z455,Z4130,Z455,Z455⟩,(R u121 Z1274 121),Z2254,Z3306⟩,⟨(R u30 Z664 30),(R u30 Z1513 30),Z2401,Z3742⟩,⟨Z809,Z1657,(R u101 Z2738 101),Z3958⟩⟩,⟨⟨⟨Z287,Z4068,Z287,Z287⟩,Z1121,Z2048,(R u57 Z3112 57)⟩,⟨⟨Z496,Z4152,Z496,Z496⟩,Z1353,(R u101 Z2310 101),Z3352⟩,⟨(R u7 Z707 7),Z1560,Z2435,Z3898⟩,⟨Z869,Z1755,Z2799,(R Z3975 u51 51)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4087,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1167 71),Z2117,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z546,Z1423,Z2345,Z3430⟩,⟨Z754,Z1584,Z2485,Z3919⟩,⟨(R (R Z940 u20 20) u51 51),Z1866,(R Z2856 u120 120),(R Z4012 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),Z4036,(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73)⟩,(R (R u84 Z1020 84) u116 116),(R u37 Z1906 37),(R u121 Z2935 121)⟩,⟨⟨(R u71 Z367 71),Z4114,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u84 Z1225 84),Z2198,Z3247⟩,⟨Z599,(R u30 Z1501 30),Z2376,Z3633⟩,⟨Z794,(R u30 Z1609 30),(R Z2644 u116 116),Z3944⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4054,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1072 u69 69),(R u37 (R u7 Z1962 7) 37),(R u57 Z3012 57)⟩,⟨⟨Z461,(R Z4134 u50 50),Z461,Z461⟩,Z1288,Z2262,(R (R Z3315 u120 120) u124 124)⟩,⟨Z679,(R u30 Z1517 30),Z2409,Z3753⟩,⟨(R u1 Z823 1),(R u37 (R u1 Z1672 1) 37),Z2753,Z3963⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4072,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R Z1127 u94 94),(R Z2060 u120 120),(R u121 Z3132 121)⟩,⟨⟨Z512,(R Z4160 u51 51),Z512,Z512⟩,(R (R Z1365 u28 28) u155 155),(R u101 Z2322 101),Z3382⟩,⟨(R u7 Z722 7),Z1565,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3904⟩,⟨(R u84 Z891 84),(R Z1763 u66 66),(R Z2803 u120 120),Z4000⟩⟩,⟨⟨⟨Z334,(R Z4091 u50 50),Z334,Z334⟩,(R u71 Z1174 71),(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z3205 u122 122)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u84 Z1431 84),Z2353,Z3471⟩,⟨Z768,Z1589,(R u121 Z2516 121),Z3923⟩,⟨(R u84 Z948 84),(R Z1870 u116 116),(R u56 (R u52 Z2865 52) 56),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4040,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1030,(R u101 Z1932 101),(R u121 Z2939 121)⟩,⟨⟨(R u1 Z398 1),Z4118,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u57 Z1244 57),Z2218,Z3259⟩,⟨Z628,(R u30 Z1505 30),Z2381,Z3645⟩,⟨Z798,Z1642,(R u37 Z2703 37),(R Z3948 u36 36)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4058,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u30 Z1081 30),(R u101 (R u71 Z1988 71) 101),(R u121 Z3038 121)⟩,⟨⟨Z482,Z4140,Z482,Z482⟩,Z1316,(R Z2273 u124 124),Z3321⟩,⟨Z685,(R u30 Z1521 30),Z2418,Z3757⟩,⟨(R u65 Z845 65),(R u101 (R u65 Z1698 65) 101),(R u56 Z2768 56),Z3967⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4078,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1139 7),(R u57 Z2070 57),(R u121 Z3142 121)⟩,⟨Z525,Z1388,Z2332,Z3388⟩,⟨(R u71 Z739 71),Z1571,Z2469,Z3908⟩,⟨Z897,Z1813,(R u56 Z2810 56),Z4004⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4099,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1184,(R Z2164 u122 122),(R (R Z3210 u94 94) u122 122)⟩,⟨Z581,(R Z1443 u124 124),Z2361,Z3501⟩,⟨Z773,Z1594,(R u121 Z2529 121),(R Z3927 u50 50)⟩,⟨Z961,(R u37 (R Z1888 u5 5) 37),(R u56 (R u52 Z2878 52) 56),(R Z4022 u36 36)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4044 u50 50),Z88,Z88⟩,Z1051,(R u101 Z1936 101),(R u121 Z2943 121)⟩,⟨⟨Z444,(R Z4122 u51 51),Z444,Z444⟩,(R u57 Z1251 57),Z2222,Z3263⟩,⟨(R (R Z646 u69 69) u73 73),(R u30 Z1509 30),Z2388,Z3663⟩,⟨Z803,(R Z1653 u94 94),(R u101 Z2729 101),Z3952⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4064,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1105,Z2011,(R Z3050 u124 124)⟩,⟨⟨(R Z489 u73 73),Z4146,(R Z489 u73 73),(R Z489 u73 73)⟩,(R Z1338 u122 122),(R u37 Z2291 37),Z3325⟩,⟨(R Z701 u94 94),Z1554,Z2427,Z3868⟩,⟨(R u65 Z854 65),(R (R Z1735 u36 36) u50 50),Z2788,Z3971⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4083,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1149 7),(R u121 Z2093 121),(R u121 Z3150 121)⟩,⟨(R Z540 u73 73),Z1392,Z2341,Z3417⟩,⟨(R u71 Z746 71),Z1580,Z2477,Z3913⟩,⟨(R u84 Z905 84),Z1851,Z2845,Z4008⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z4104 u36 36),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u56 Z1202 56),(R Z2169 u122 122),(R (R Z3233 u64 64) u191 191)⟩,⟨Z588,(R Z1473 u157 157),Z2368,Z3545⟩,⟨Z777,Z1600,(R (R Z2588 u116 116) u122 122),Z3935⟩,⟨(R u84 Z999 84),(R u101 Z1892 101),(R u57 Z2921 57),Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4033,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u84 Z1017 84),(R u101 Z1901 101),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z364 71),(R (R Z4109 u36 36) u51 51),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u84 Z1219 84),(R (R Z2193 u44 44) u171 171),Z3244⟩,⟨Z596,(R Z1496 u94 94),Z2373,Z3610⟩,⟨Z787,Z1605,(R Z2641 u116 116),Z3941⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4051,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1064,(R u101 Z1941 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z456,Z4131,Z456,Z456⟩,(R u121 Z1276 121),Z2256,(R (R Z3311 u120 120) u124 124)⟩,⟨(R u30 Z668 30),(R u30 Z1514 30),Z2404,Z3746⟩,⟨Z811,(R Z1658 u94 94),(R u101 Z2742 101),Z3959⟩⟩,⟨⟨⟨Z288,Z4069,Z288,Z288⟩,(R Z1123 u94 94),Z2052,(R u57 Z3116 57)⟩,⟨⟨Z499,(R (R Z4153 u50 50) u51 51),Z499,Z499⟩,(R (R Z1362 u28 28) u155 155),(R u101 Z2311 101),Z3353⟩,⟨(R u7 Z710 7),Z1562,Z2439,Z3901⟩,⟨Z881,(R Z1760 u66 66),(R Z2800 u120 120),Z3978⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4088,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1169 71),Z2124,Z3187⟩,⟨Z547,(R u84 Z1425 84),Z2346,Z3443⟩,⟨Z758,Z1585,Z2486,Z3920⟩,⟨(R u84 Z944 84),(R Z1867 u116 116),(R Z2857 u120 120),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4037,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R u84 Z1021 84) u116 116),(R u37 Z1907 37),(R u121 Z2936 121)⟩,⟨⟨(R u71 Z368 71),Z4115,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1235,Z2207,Z3251⟩,⟨(R Z621 u5 5),(R u30 Z1502 30),Z2377,Z3635⟩,⟨Z795,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2645 u116 116),Z3945⟩⟩,⟨⟨⟨Z141,Z4055,Z141,Z141⟩,(R Z1073 u69 69),(R u37 (R u7 Z1971 7) 37),(R u57 Z3015 57)⟩,⟨⟨Z465,(R Z4135 u51 51),Z465,Z465⟩,(R u30 Z1293 30),Z2264,(R (R Z3316 u120 120) u124 124)⟩,⟨Z680,(R u30 Z1518 30),Z2411,Z3754⟩,⟨(R u1 Z827 1),(R u37 (R u1 Z1677 1) 37),(R u56 Z2755 56),Z3964⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z4073 u50 50),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R Z1128 u94 94),(R Z2061 u120 120),(R u121 Z3136 121)⟩,⟨⟨Z514,(R Z4161 u51 51),Z514,Z514⟩,(R (R Z1366 u28 28) u155 155),Z2325,Z3384⟩,⟨(R u7 Z723 7),Z1566,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3905⟩,⟨(R u84 Z892 84),Z1765,(R Z2805 u120 120),Z4001⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z4092 u50 50),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u71 Z1175 71),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z3206 u94 94) u122 122)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1432,Z2356,Z3491⟩,⟨Z769,Z1590,(R u121 Z2519 121),Z3924⟩,⟨(R u84 Z950 84),(R u37 Z1873 37),(R u56 (R u52 Z2866 52) 56),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4041,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1041,(R u101 Z1933 101),(R u121 Z2940 121)⟩,⟨⟨(R Z410 u137 137),Z4119,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u57 Z1245 57),Z2219,Z3260⟩,⟨Z629,(R u30 Z1506 30),Z2382,Z3649⟩,⟨Z799,Z1650,(R u37 Z2712 37),Z3949⟩⟩,⟨⟨⟨Z185,(R Z4059 u50 50),Z185,Z185⟩,(R u30 Z1087 30),(R u101 (R u71 Z1997 71) 101),(R u121 Z3039 121)⟩,⟨⟨Z485,(R Z4141 u50 50),Z485,Z485⟩,Z1317,(R Z2275 u124 124),Z3322⟩,⟨Z687,(R u30 Z1524 30),Z2420,Z3823⟩,⟨(R u65 Z849 65),(R u101 (R u65 Z1703 65) 101),Z2773,(R Z3968 u36 36)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4079 u36 36),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1141 7),(R u57 Z2074 57),(R u121 Z3143 121)⟩,⟨Z526,Z1389,Z2333,Z3390⟩,⟨(R u71 Z740 71),Z1572,Z2472,Z3909⟩,⟨Z899,Z1814,(R u56 Z2815 56),(R Z4005 u36 36)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4100,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u56 Z1191 56),(R Z2166 u122 122),Z3211⟩,⟨Z583,Z1447,Z2362,Z3505⟩,⟨Z774,Z1595,(R u121 Z2532 121),(R Z3928 u50 50)⟩,⟨Z969,(R u101 Z1889 101),(R (R (R u56 Z2883 56) u64 64) u184 184),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4045 u51 51),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1054,(R u101 Z1937 101),(R u121 Z2944 121)⟩,⟨⟨Z450,(R Z4123 u51 51),Z450,Z450⟩,(R u121 Z1265 121),Z2250,Z3293⟩,⟨(R (R Z647 u69 69) u73 73),(R u30 Z1510 30),Z2389,Z3665⟩,⟨Z804,(R Z1654 u94 94),(R u101 Z2732 101),Z3953⟩⟩,⟨⟨⟨Z247,Z4065,Z247,Z247⟩,Z1106,(R u56 Z2025 56),Z3105⟩,⟨⟨(R (R Z490 u66 66) u73 73),(R Z4147 u50 50),(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,(R (R Z1339 u94 94) u122 122),(R u37 Z2294 37),Z3327⟩,⟨(R Z702 u94 94),Z1557,Z2430,Z3895⟩,⟨(R u65 Z856 65),Z1749,Z2796,Z3972⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4084,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1158 71),(R u121 Z2096 121),Z3158⟩,⟨(R Z541 u73 73),Z1393,Z2342,Z3424⟩,⟨(R u71 Z748 71),Z1581,Z2480,Z3914⟩,⟨Z908,Z1853,Z2847,Z4009⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z4105 u36 36),(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1203 u20 20),Z2170,(R (R Z3234 u64 64) u191 191)⟩,⟨Z591,Z1487,Z2369,Z3599⟩,⟨Z778,Z1601,(R (R Z2589 u116 116) u122 122),Z3936⟩,⟨(R u84 Z1001 84),(R u101 Z1895 101),(R u57 Z2922 57),Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4034,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R u84 Z1018 84) u116 116),(R u101 (R Z1904 u69 69) 101),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z365 71),(R Z4112 u36 36),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u84 Z1220 84),(R (R Z2194 u44 44) u171 171),Z3245⟩,⟨Z597,(R Z1497 u94 94),Z2374,Z3613⟩,⟨Z788,Z1606,(R Z2642 u116 116),Z3942⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4052,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1067,Z1957,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z459,Z4132,Z459,Z459⟩,(R u121 Z1279 121),Z2258,(R (R Z3312 u120 120) u124 124)⟩,⟨(R u30 Z671 30),(R u30 Z1515 30),Z2406,Z3750⟩,⟨(R u1 Z814 1),Z1659,(R u101 Z2745 101),Z3961⟩⟩,⟨⟨⟨Z293,Z4070,Z293,Z293⟩,(R Z1124 u94 94),Z2055,(R u57 Z3117 57)⟩,⟨⟨Z503,(R Z4156 u50 50),Z503,Z503⟩,(R (R Z1363 u28 28) u155 155),(R u101 Z2317 101),Z3372⟩,⟨(R u7 Z713 7),Z1563,Z2444,Z3902⟩,⟨(R Z885 u20 20),(R Z1761 u66 66),(R Z2801 u120 120),Z3979⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4089,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1171 71),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3192⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1426,Z2347,Z3449⟩,⟨Z759,Z1586,Z2487,Z3921⟩,⟨(R u84 Z945 84),(R Z1868 u116 116),(R u56 (R u52 Z2860 52) 56),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4038 u36 36),(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R u84 Z1022 84) u116 116),(R u37 Z1910 37),(R u121 Z2937 121)⟩,⟨⟨Z386,Z4116,Z386,Z386⟩,(R u57 Z1239 57),Z2211,Z3257⟩,⟨(R Z623 u5 5),(R u30 Z1503 30),Z2378,Z3641⟩,⟨Z796,Z1639,Z2646,Z3946⟩⟩,⟨⟨⟨Z152,Z4056,Z152,Z152⟩,(R Z1075 u69 69),(R u37 (R u7 Z1973 7) 37),(R u121 Z3036 121)⟩,⟨⟨Z478,Z4138,Z478,Z478⟩,(R u30 Z1305 30),Z2267,Z3318⟩,⟨Z682,(R u30 Z1519 30),Z2412,Z3755⟩,⟨(R u65 Z840 65),(R u37 (R u1 Z1678 1) 37),Z2762,Z3965⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4074 u51 51),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1129,Z2064,(R u121 Z3137 121)⟩,⟨⟨Z515,Z4167,Z515,Z515⟩,Z1373,Z2329,Z3385⟩,⟨(R u7 Z725 7),Z1568,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3906⟩,⟨(R u84 Z894 84),(R (R Z1788 u36 36) u51 51),Z2806,Z4002⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z4093 u51 51),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1177,Z2145,(R (R Z3207 u94 94) u122 122)⟩,⟨Z575,(R u84 Z1434 84),Z2358,Z3495⟩,⟨Z770,Z1591,(R u121 Z2523 121),Z3925⟩,⟨(R u84 Z952 84),(R u37 Z1879 37),(R u56 Z2869 56),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4042,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1044 u5 5),(R u101 Z1934 101),(R u121 Z2941 121)⟩,⟨⟨Z440,(R Z4120 u50 50),Z440,Z440⟩,(R u57 Z1248 57),Z2220,Z3261⟩,⟨Z635,(R u30 Z1507 30),Z2383,Z3651⟩,⟨Z800,Z1651,(R u37 Z2716 37),Z3950⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4060 u51 51),(R u84 Z186 84),(R u84 Z186 84)⟩,(R u30 Z1094 30),(R u101 (R u71 Z1999 71) 101),(R u121 Z3040 121)⟩,⟨⟨(R (R Z487 u66 66) u73 73),(R Z4142 u51 51),(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,(R (R Z1336 u94 94) u122 122),Z2276,Z3323⟩,⟨Z696,(R u30 Z1525 30),Z2421,Z3854⟩,⟨(R u65 Z851 65),(R u101 (R u65 Z1704 65) 101),Z2784,Z3969⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4080 u36 36),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1146 7),(R u57 Z2076 57),(R u121 Z3144 121)⟩,⟨Z529,Z1390,Z2335,Z3413⟩,⟨(R u71 Z742 71),Z1577,Z2473,Z3910⟩,⟨(R u84 Z901 84),Z1846,Z2821,Z4006⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4102,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1196,(R Z2167 u122 122),Z3226⟩,⟨Z586,(R u30 Z1450 30),Z2365,Z3506⟩,⟨Z775,Z1597,Z2537,(R Z3929 u51 51)⟩,⟨(R u84 Z997 84),(R u101 Z1890 101),(R u57 Z2919 57),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4048,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1056,(R u101 Z1938 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z452,Z4128,Z452,Z452⟩,(R u121 Z1268 121),Z2251,Z3294⟩,⟨(R (R Z651 u69 69) u73 73),(R u30 Z1511 30),Z2392,Z3666⟩,⟨Z806,(R Z1655 u94 94),(R u101 Z2734 101),(R Z3954 u50 50)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4066,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1108,Z2026,(R u57 Z3106 57)⟩,⟨⟨(R (R Z491 u66 66) u73 73),(R Z4148 u51 51),(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,(R (R Z1340 u94 94) u122 122),(R u101 Z2304 101),Z3328⟩,⟨(R Z703 u94 94),Z1558,Z2432,Z3896⟩,⟨Z859,Z1750,Z2797,Z3973⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4085,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1163 71),(R u121 Z2102 121),(R u30 Z3168 30)⟩,⟨(R Z543 u73 73),Z1421,Z2343,Z3425⟩,⟨(R u71 Z749 71),Z1582,Z2483,(R Z3916 u36 36)⟩,⟨Z917,Z1855,Z2850,Z4010⟩⟩,⟨⟨⟨(R u71 Z361 71),(R Z4106 u36 36),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u84 Z1209 84),Z2183,(R (R Z3235 u64 64) u191 191)⟩,⟨Z593,Z1488,Z2370,Z3601⟩,⟨Z779,Z1602,(R (R Z2591 u116 116) u122 122),Z3937⟩,⟨(R u84 Z1002 84),(R u101 Z1896 101),(R u57 Z2924 57),(R Z4028 u50 50)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2368967 ok2368967)
