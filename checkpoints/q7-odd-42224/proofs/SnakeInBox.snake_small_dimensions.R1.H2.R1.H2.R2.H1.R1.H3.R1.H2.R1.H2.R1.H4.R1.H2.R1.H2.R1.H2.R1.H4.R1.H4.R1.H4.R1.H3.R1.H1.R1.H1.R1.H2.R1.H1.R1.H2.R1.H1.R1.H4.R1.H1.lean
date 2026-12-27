import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2262228 : Store4 := (node (node (node (node (node (lf 286725) (lf 1433647) (lf 140202833862815) (lf 3539307)) (node (lf 1812127763) (lf 11585104751532957909034) (lf 62129722712109) (lf 139651399532616)) (node (lf 120409073885339) (lf 1153027620231151792) (lf 141304358904033) (lf 120409073885339)) (node (lf 123708011454617) (lf 712787) (lf 3506487) (lf 123708011454617))) (node (node (lf 13221798021) (lf 16040583343) (lf 9445746397716005191840) (lf 3219847)) (node (lf 237589) (lf 69823350956091) (lf 1144046262788374702) (lf 237589)) (node (lf 2214846491) (lf 127008023060679) (lf 3350935) (lf 2214846491)) (node (lf 11611185315) (lf 1540278906820018198) (lf 3227975) (lf 11611185315))) (node (node (lf 1155085) (lf 11879686289) (lf 13208364209916567371846) (lf 123155772080156)) (node (lf 118207768879251) (lf 106115691405487) (lf 9445818464106941382832) (lf 118207768879251)) (node (lf 14966841503) (lf 8560262142083443753096) (lf 3326223) (lf 14966841503)) (node (lf 11208532105) (lf 15101272265) (lf 3473749) (lf 11208532105))) (node (node (lf 2214731785) (lf 20669939732) (lf 15638257865) (lf 131953610063926)) (node (lf 84122774184073) (lf 9371810785588751548574) (lf 2089087) (lf 84122774184073)) (node (lf 53330676293649) (lf 8707854109071898083468) (lf 3309863) (lf 53330676293649)) (node (lf 102815948431523) (lf 6241755165) (lf 3440993) (lf 102815948431523)))) (node (node (node (lf 1335443) (lf 4228243499) (lf 1843297) (lf 3375473)) (node (lf 84672462880915) (lf 855787295844155546) (lf 1957999) (lf 1753174)) (node (lf 10478164982626875818004) (lf 1613893) (lf 17248952513) (lf 10478164982626875818004)) (node (lf 2885984291) (lf 6241804357) (lf 3440955) (lf 2885984291))) (node (node (lf 40133852274697) (lf 62125695688749) (lf 876643) (lf 3383707)) (node (lf 83572884127876) (lf 69823350956079) (lf 62129856913489) (lf 83572884127876)) (node (lf 4228112411) (lf 1646665) (lf 3547567) (lf 4228112411)) (node (lf 30239724199971) (lf 122060287959238) (lf 3457353) (lf 30239724199971))) (node (node (lf 95118293082253) (lf 16174817457) (lf 130857454854342) (lf 139648446742556)) (node (lf 100615985488019) (lf 106115691372703) (lf 1007667) (lf 100615985488019)) (node (lf 35736342749209) (lf 1925325) (lf 3375385) (lf 35736342749209)) (node (lf 127555161342116) (lf 1008925627905540248) (lf 3408215) (lf 127555161342116))) (node (node (lf 5436088337) (lf 1499191) (lf 1974505) (lf 109964048269376)) (node (lf 119307817394313) (lf 35738356162593) (lf 1720444884026638398) (lf 119307817394313)) (node (lf 106113677910173) (lf 62128917192777) (lf 3375405) (lf 106113677910173)) (node (lf 11068532859376786292772) (lf 123160135155916) (lf 3391845) (lf 11068532859376786292772)))) (node (node (node (lf 2483134469) (lf 11879702695) (lf 1585320401457348688) (lf 3482023)) (node (lf 1946329107) (lf 106115557187741) (lf 62129856897071) (lf 1835104)) (node (lf 121506840682651) (lf 565253) (lf 3187075) (lf 121506840682651)) (node (lf 11476983971) (lf 186923151409172) (lf 3350935) (lf 11476983971))) (node (node (lf 9731907717) (lf 62125695672337) (lf 7315431461) (lf 3539327)) (node (lf 30238650343447) (lf 69823216705591) (lf 62129454063665) (lf 30238650343447)) (node (lf 10805829783) (lf 12101532530700077023300) (lf 3227913) (lf 10805829783)) (node (lf 1324114368627269666) (lf 999917878962077846) (lf 3195211) (lf 1324114368627269666))) (node (node (lf 112711552966797) (lf 483379) (lf 1908841) (lf 123156845821996)) (node (lf 963857191877664914) (lf 105015911309487) (lf 1666398938913718322) (lf 963857191877664914)) (node (lf 35736342732825) (lf 6241755205) (lf 3490073) (lf 35736342732825)) (node (lf 127555161325704) (lf 6376087579) (lf 3539287) (lf 127555161325704))) (node (node (lf 11879456905) (lf 1396146124410372118) (lf 7449960547) (lf 131954281152576)) (node (lf 972865490711134344) (lf 1441187619047604256) (lf 141304358756543) (lf 972865490711134344)) (node (lf 88521223381137) (lf 12396716465226405969936) (lf 3391797) (lf 88521223381137)) (node (lf 103915460059301) (lf 69825498701915) (lf 3539301) (lf 103915460059301)))) (node (node (node (lf 11074084997) (lf 12819226795) (lf 123710025179297) (lf 3539315)) (node (lf 1677893637) (lf 105565801250972) (lf 140203907735783) (lf 1966192)) (node (lf 8117414157133615939732) (lf 56630687899719) (lf 3260675) (lf 8117414157133615939732)) (node (lf 303139) (lf 1761367) (lf 3506497) (lf 303139))) (node (node (lf 110511187435657) (lf 12953460911) (lf 1603340847549022244) (lf 139648178307096)) (node (lf 10256632915856673923090) (lf 69823216672799) (lf 13577312604388730732592) (lf 10256632915856673923090)) (node (lf 12819095707) (lf 8560262142083443769540) (lf 3211535) (lf 12819095707)) (node (lf 12282355879) (lf 123709622509721) (lf 3178833) (lf 12282355879))) (node (node (lf 1302673) (lf 3691405331) (lf 7584161865) (lf 139649520484396)) (node (lf 10330320810210796666888) (lf 140200551866527) (lf 8523833451) (lf 10330320810210796666888)) (node (lf 53330676293661) (lf 14832738501) (lf 3326235) (lf 53330676293661)) (node (lf 10994520702001000833058) (lf 1810525) (lf 3318163) (lf 10994520702001000833058))) (node (node (lf 14027202705) (lf 12752183446) (lf 16040960235) (lf 123158724870216)) (node (lf 10404368998033204142098) (lf 141300197744801) (lf 140203706269886) (lf 10404368998033204142098)) (node (lf 123705863938193) (lf 132506252353681) (lf 3522869) (lf 123705863938193)) (node (lf 8707709976289488486564) (lf 12913288357382577635358) (lf 3457383) (lf 8707709976289488486564))))) (node (node (node (node (lf 286739) (lf 3288719403) (lf 140202699579551) (lf 3211631)) (node (lf 10134659219) (lf 11585104751532957909018) (lf 7584194637) (lf 123159664394326)) (node (lf 981871590655615122) (lf 1153027620231151776) (lf 141304358904001) (lf 981871590655615122)) (node (lf 123708011454609) (lf 745555) (lf 3522871) (lf 123708011454609))) (node (node (lf 7231862348606289805445) (lf 8781505959783715651750) (lf 9445746397715736690848) (lf 3277179)) (node (lf 172037) (lf 35738356211759) (lf 1144045712696983726) (lf 172037)) (node (lf 2214846487) (lf 14362935495) (lf 3416479) (lf 2214846487)) (node (lf 11611185285) (lf 122610110881991) (lf 3342663) (lf 11611185285))) (node (node (lf 9887797112474236461060) (lf 16174686381) (lf 13208364209916567371814) (lf 126454307012636)) (node (lf 100615985504407) (lf 106115691405471) (lf 9445818463007429755056) (lf 100615985504407)) (node (lf 1318945) (lf 876621) (lf 3211543) (lf 1318945)) (node (lf 11879637129) (lf 123709622395033) (lf 3490133) (lf 11879637129))) (node (node (lf 3288473609) (lf 169328146415636) (lf 1908967) (lf 1490998)) (node (lf 119307280507029) (lf 9371810785588751483038) (lf 1720444884832075870) (lf 119307280507029)) (node (lf 87046200935750735069642768) (lf 1712209) (lf 3326247) (lf 87046200935750735069642768)) (node (lf 129205167038635) (lf 12839366271999406604316) (lf 3490145) (lf 129205167038635)))) (node (node (node (lf 10872832132) (lf 4228243495) (lf 53332690051153) (lf 3408241)) (node (lf 1220629) (lf 103366643761306) (lf 62129856929895) (lf 139652339056726)) (node (lf 10478164980977407000588) (lf 598085) (lf 17248821441) (lf 10478164980977407000588)) (node (lf 2886000675) (lf 6241804309) (lf 3522875) (lf 2886000675))) (node (node (lf 1188963496839159812) (lf 62126769446959) (lf 811043) (lf 3408255)) (node (lf 85771907383428) (lf 69823350956063) (lf 62129856913457) (lf 85771907383428)) (node (lf 4228112407) (lf 44535120453701) (lf 3383707) (lf 4228112407)) (node (lf 56628540137507) (lf 999917878962077846) (lf 3490121) (lf 56628540137507))) (node (node (lf 112710479126669) (lf 16174686353) (lf 130857454854310) (lf 105564659515436)) (node (lf 118209782145171) (lf 140200686117047) (lf 811091) (lf 118209782145171)) (node (lf 53328528793625) (lf 1925339) (lf 3408153) (lf 53328528793625)) (node (lf 1044931881714614408) (lf 6376104027) (lf 3424599) (lf 1044931881714614408))) (node (node (lf 9731940489) (lf 34638307581975) (lf 16175145161) (lf 117660629778496)) (node (lf 720660063086346376) (lf 1441187619047604256) (lf 14093884496544365527102) (lf 720660063086346376)) (node (lf 106113677910169) (lf 62127843385361) (lf 3440941) (lf 106113677910169)) (node (lf 11068532859376786292748) (lf 121510666272924) (lf 3424613) (lf 11068532859376786292748)))) (node (node (node (lf 4630618117) (lf 12819243183) (lf 1585320401457348640) (lf 3539313)) (node (lf 172051) (lf 103916399599773) (lf 69826572574767) (lf 139653010145376)) (node (lf 103914654638229) (lf 13691846853) (lf 3195139) (lf 103914654638229)) (node (lf 93469629776035) (lf 186922480205844) (lf 3375425) (lf 93469629776035))) (node (node (lf 110510650499205) (lf 62126769446929) (lf 1603340847951921220) (lf 117657945423896)) (node (lf 47832447000599) (lf 69823216705583) (lf 13577312605488510992464) (lf 47832447000599)) (node (lf 12819112095) (lf 12101532526851584983048) (lf 3178765) (lf 12819112095)) (node (lf 11745419427) (lf 122060220711062) (lf 3244363) (lf 11745419427))) (node (node (lf 253969) (lf 417827) (lf 7584161895) (lf 126455380754476)) (node (lf 963870386419851410) (lf 105015911309471) (lf 1908953) (lf 963870386419851410)) (node (lf 53328528777241) (lf 14027432133) (lf 3522841) (lf 53328528777241)) (node (lf 1400875) (lf 14967087323) (lf 3178845) (lf 1400875))) (node (node (lf 14026940553) (lf 105015642742935) (lf 8255299691) (lf 1572928)) (node (lf 972865490711117960) (lf 175926222913568) (lf 140754603065566) (lf 972865490711117960)) (node (lf 106113677893785) (lf 132506252353737) (lf 3424565) (lf 106113677893785)) (node (lf 130303739125925) (lf 69825498701911) (lf 3359079) (lf 130303739125925)))) (node (node (node (lf 10000375941) (lf 16040452267) (lf 141302345490641) (lf 3252619)) (node (lf 1677893637) (lf 1564735) (lf 132507192058031) (lf 139654083887216)) (node (lf 8117414157133615939724) (lf 179226167279687) (lf 3285391) (lf 8117414157133615939724)) (node (lf 3020201989) (lf 52232641372183) (lf 3522881) (lf 3020201989))) (node (node (lf 13490069641) (lf 16174686383) (lf 1603340847951675428) (lf 105563585773596)) (node (lf 10256777031044749778962) (lf 96111964126363120197550110) (lf 141303419363505) (lf 10256777031044749778962)) (node (lf 14966579355) (lf 8560226109437932765320) (lf 3244303) (lf 14966579355)) (node (lf 15503581351) (lf 14564384969) (lf 3375445) (lf 15503581351))) (node (node (lf 1433745) (lf 3959840803) (lf 16175145191) (lf 102266795671606)) (node (lf 1261025489527685140) (lf 140200551833775) (lf 8523833435) (lf 1261025489527685140)) (node (lf 35736342700049) (lf 15906480325) (lf 3490077) (lf 35736342700049)) (node (lf 10994736874783114616866) (lf 6510321755) (lf 3342687) (lf 10994736874783114616866))) (node (node (lf 7674638256168252833928) (lf 12282282134) (lf 16040943787) (lf 126457259802696)) (node (lf 87421711769747) (lf 141300197728433) (lf 17249067249) (lf 87421711769747)) (node (lf 123708011454621) (lf 1008921229187940496) (lf 3359031) (lf 123708011454621)) (node (lf 8707655931444491223180) (lf 140202833862875) (lf 3506535) (lf 8707655931444491223180))))) (node (node (node (node (lf 141839281831940) (lf 3288719399) (lf 1008928926708973726) (lf 3285391)) (node (lf 10403094675) (lf 104466222637226) (lf 7584194605) (lf 126458199326806)) (node (lf 981886983952629915) (lf 1153027620231053472) (lf 141304358772929) (lf 981886983952629915)) (node (lf 1335331) (lf 679955) (lf 3359035) (lf 1335331))) (node (node (lf 1122313) (lf 1450033) (lf 9445746396616225063072) (lf 3416479)) (node (lf 86321931657363) (lf 35738356211743) (lf 1974385) (lf 86321931657363)) (node (lf 4228128799) (lf 15436677319) (lf 3449251) (lf 4228128799)) (node (lf 94569074278532) (lf 122610110881943) (lf 3375433) (lf 94569074278532))) (node (node (lf 9887797121270329483268) (lf 106114751766673) (lf 13208337187768711561254) (lf 131951865233436)) (node (lf 118208171548823) (lf 140200686117051) (lf 1007715) (lf 118208171548823)) (node (lf 18144022470681) (lf 181426532859980) (lf 3227927) (lf 18144022470681)) (node (lf 15637733513) (lf 15101272217) (lf 3539285) (lf 15637733513))) (node (node (lf 5435957257) (lf 169328146415636) (lf 15638257865) (lf 123157785346106)) (node (lf 88520954929289) (lf 9371806279240076607646) (lf 1720444884832075838) (lf 88520954929289)) (node (lf 87046201075363972919820304) (lf 62128917192781) (lf 3195179) (lf 87046201075363972919820304)) (node (lf 1417261) (lf 123709890977949) (lf 3514795) (lf 1417261)))) (node (node (node (lf 2483101701) (lf 7449468967) (lf 53332690051105) (lf 3441009)) (node (lf 1677893651) (lf 104466155389082) (lf 69826572574827) (lf 126458870415456)) (node (lf 10478164982626875768844) (lf 4899512325) (lf 141303419248833) (lf 10478164982626875768844)) (node (lf 6644129827) (lf 6241689621) (lf 3244351) (lf 6644129827))) (node (node (lf 1188989885118226436) (lf 35737416605713) (lf 7047241797) (lf 3441023)) (node (lf 1237015) (lf 34638576148527) (lf 62129856716849) (lf 1237015)) (node (lf 6375596055) (lf 44535120453641) (lf 3178761) (lf 6375596055)) (node (lf 56628540203047) (lf 122060287959190) (lf 3539273) (lf 56628540203047))) (node (node (lf 112711552868493) (lf 132504104607889) (lf 127558852591782) (lf 109962706092076)) (node (lf 118209782210711) (lf 140200686117039) (lf 811059) (lf 118209782210711)) (node (lf 53330676293663) (lf 15705260236) (lf 3424537) (lf 53330676293663)) (node (lf 127554490237064) (lf 6241869907) (lf 3473751) (lf 127554490237064))) (node (node (lf 10805715085) (lf 1396149973036711974) (lf 1908937) (lf 123158187999296)) (node (lf 972865490711134356) (lf 175926223028272) (lf 141304358887647) (lf 972865490711134356)) (node (lf 123705863954585) (lf 62128917192721) (lf 3457325) (lf 123705863954585)) (node (lf 11068532859376786243596) (lf 1826911) (lf 3457381) (lf 11068532859376786243596)))) (node (node (node (lf 4630814725) (lf 16040468655) (lf 1585320401457250336) (lf 3359091)) (node (lf 1946361877) (lf 106115557073053) (lf 13503521126143666995246) (lf 1884262)) (node (lf 6936696433977169445004) (lf 13691822212) (lf 3227907) (lf 6936696433977169445004)) (node (lf 1351717) (lf 1531274456344330260) (lf 3408193) (lf 1351717))) (node (node (lf 10268778629) (lf 11879702701) (lf 1603340847951921188) (lf 123155503644696)) (node (lf 47832446984211) (lf 69823216705567) (lf 13577312605488510992432) (lf 47832446984211)) (node (lf 14966595743) (lf 12101532530700077006856) (lf 3195149) (lf 14966595743)) (node (lf 12282290339) (lf 123709622509769) (lf 3260747) (lf 12282290339))) (node (node (lf 385055) (lf 417811) (lf 7047274569) (lf 131952938975276)) (node (lf 1253401) (lf 140200551866551) (lf 17248887001) (lf 1253401)) (node (lf 35736342732817) (lf 14832771277) (lf 3195163) (lf 35736342732817)) (node (lf 32438613270563) (lf 14832853147) (lf 3277149) (lf 32438613270563))) (node (node (lf 11879587985) (lf 104465886920854) (lf 7449960491) (lf 139650862661696)) (node (lf 32437539397651) (lf 106115691421873) (lf 140754603065534) (lf 32437539397651)) (node (lf 123705863938201) (lf 123709085524113) (lf 3473717) (lf 123705863938201)) (node (lf 130303739125901) (lf 53332690001951) (lf 3408231) (lf 130303739125901)))) (node (node (node (lf 11074183301) (lf 12819226791) (lf 123709622460577) (lf 3449251)) (node (lf 204821) (lf 35738356244535) (lf 140203907735727) (lf 2080894)) (node (lf 8117414157133615890572) (lf 179227241021511) (lf 3293443) (lf 8117414157133615890572)) (node (lf 368677) (lf 1540282755446358086) (lf 3547567) (lf 368677))) (node (node (lf 13490135177) (lf 132504104607919) (lf 1892455) (lf 109961632350236)) (node (lf 10256777044239291965458) (lf 96114251522628260181950494) (lf 141303419117745) (lf 10256777044239291965458)) (node (lf 12819095703) (lf 8560262138234951729288) (lf 3260687) (lf 12819095703)) (node (lf 15503646887) (lf 119311441666201) (lf 3391829) (lf 15503646887))) (node (node (lf 1433759) (lf 3959840787) (lf 132506789404873) (lf 109963377180726)) (node (lf 1261021641035644936) (lf 140200551833759) (lf 8523833403) (lf 1261021641035644936)) (node (lf 53328528744465) (lf 15906611405) (lf 3522845) (lf 53328528744465)) (node (lf 10994736881380318601250) (lf 6510321741) (lf 3375457) (lf 10994736881380318601250))) (node (node (lf 1204243) (lf 104465886920854) (lf 1941613) (lf 131954818023496)) (node (lf 102815008792731) (lf 141300197630113) (lf 17249067233) (lf 102815008792731)) (node (lf 106113677861009) (lf 1080978823225868432) (lf 3408183) (lf 106113677861009)) (node (lf 8707709976289488486540) (lf 140202833862871) (lf 3539303) (lf 8707709976289488486540))))) (node (node (node (node (lf 1204357) (lf 4228259887) (lf 1144037465621479582) (lf 3342703)) (node (lf 10403111059) (lf 104466222637210) (lf 62129722466349) (lf 131955757547606)) (node (lf 1286173) (lf 1153027620096835744) (lf 17248952545) (lf 1286173)) (node (lf 2617548835) (lf 6107619411) (lf 3391803) (lf 2617548835))) (node (node (lf 40133852209157) (lf 35737416622125) (lf 843875) (lf 3359103)) (node (lf 86321931657349) (lf 69823350956087) (lf 62129856946257) (lf 86321931657349)) (node (lf 2080595991) (lf 15436792007) (lf 3514795) (lf 2080595991)) (node (lf 1368103) (lf 119311441649815) (lf 3408201) (lf 1368103))) (node (node (lf 95117487743109) (lf 12953460881) (lf 13208364209916567142438) (lf 1277980)) (node (lf 118209782161559) (lf 106115691372719) (lf 1007699) (lf 118209782161559)) (node (lf 35736342749213) (lf 1794253) (lf 3277079) (lf 35736342749213)) (node (lf 96768164659336) (lf 14564270233) (lf 3359063) (lf 96768164659336))) (node (node (lf 3288604689) (lf 20669825044) (lf 16175145161) (lf 1523770)) (node (lf 119307280507017) (lf 1581121) (lf 1720444884831944766) (lf 119307280507017)) (node (lf 88521357631641) (lf 53331750395921) (lf 3309867) (lf 88521357631641)) (node (lf 11068262641749675245580) (lf 123709890863261) (lf 3375461) (lf 11068262641749675245580)))) (node (node (node (lf 4630585349) (lf 7449600047) (lf 53332555735073) (lf 3457393)) (node (lf 1677893651) (lf 106115557187757) (lf 69826572574823) (lf 131956428636256)) (node (lf 88521223397525) (lf 630853) (lf 1157564758318907584) (lf 88521223397525)) (node (lf 11208532131) (lf 186923151409220) (lf 3277119) (lf 11208532131))) (node (node (lf 84122371432581) (lf 62126769446957) (lf 7046996005) (lf 3473791)) (node (lf 30238247673875) (lf 34638576148511) (lf 62129722499121) (lf 30238247673875)) (node (lf 6375858207) (lf 57729796874249) (lf 3211529) (lf 6375858207)) (node (lf 1324087980348203042) (lf 118761685827734) (lf 3162443) (lf 1324087980348203042))) (node (node (lf 95118293049477) (lf 450611) (lf 1071984270166769830) (lf 117659287601196)) (node (lf 819742003801809042) (lf 140200686117023) (lf 679987) (lf 819742003801809042)) (node (lf 18143888220177) (lf 6241787981) (lf 3473689) (lf 18143888220177)) (node (lf 127555161342088) (lf 8255168603) (lf 3490135) (lf 127555161342088))) (node (node (lf 10805715081) (lf 1396149973036711958) (lf 7315742763) (lf 126456722931776)) (node (lf 972861642219094152) (lf 175926223028256) (lf 141304358887615) (lf 972861642219094152)) (node (lf 123708011454623) (lf 12396644407632368042000) (lf 3375413) (lf 123708011454623)) (node (lf 97318390292645) (lf 53332690034775) (lf 3506533) (lf 97318390292645)))) (node (node (node (lf 10000343173) (lf 11745452199) (lf 1585320401323032608) (lf 3391859)) (node (lf 1946361877) (lf 105565801365676) (lf 140203907735787) (lf 139653412798566)) (node (lf 8117288054694580748428) (lf 1630279) (lf 3252619) (lf 8117288054694580748428)) (node (lf 3020202019) (lf 186923151294484) (lf 3440961) (lf 3020202019))) (node (node (lf 10268844169) (lf 106114751783085) (lf 1603338648525766692) (lf 1245208)) (node (lf 47832447049751) (lf 69823216672815) (lf 13577312605488510795824) (lf 47832447049751)) (node (lf 10671579287) (lf 119310502125705) (lf 3162383) (lf 10671579287)) (node (lf 15503515811) (lf 15101272279) (lf 3342667) (lf 15503515811))) (node (node (lf 148437157003280) (lf 3959873587) (lf 62129454243913) (lf 1409068)) (node (lf 10330320810210796666888) (lf 140200551866543) (lf 17181769944) (lf 10330320810210796666888)) (node (lf 53328528777233) (lf 15906513101) (lf 3244315) (lf 53328528777233)) (node (lf 58826892337187) (lf 14967070875) (lf 3277151) (lf 58826892337187))) (node (node (lf 14027071633) (lf 12752183462) (lf 109412288176133265261609002) (lf 117661166649416)) (node (lf 50031738724379) (lf 141300197744817) (lf 140754602934462) (lf 50031738724379)) (node (lf 106113677893777) (lf 132505178546321) (lf 3506485) (lf 106113677893777)) (node (lf 6936768500368374268044) (lf 69825498701855) (lf 3424615) (lf 6936768500368374268044)))) (node (node (node (lf 13221666949) (lf 16040452263) (lf 9445746397716005191888) (lf 3187075)) (node (lf 1946329093) (lf 35738356244511) (lf 1080995317913796782) (lf 1946329093)) (node (lf 1302559) (lf 179227241136199) (lf 3326211) (lf 1302559)) (node (lf 303109) (lf 1540282755446358038) (lf 3211591) (lf 303109))) (node (node (lf 900803498022609028) (lf 12953460909) (lf 61029808136231) (lf 117658213859356)) (node (lf 100615582834835) (lf 106115691405495) (lf 9445818464107210014896) (lf 100615582834835)) (node (lf 14966579351) (lf 8560262142083443769480) (lf 3293455) (lf 14966579351)) (node (lf 1035927981531652258) (lf 14564384921) (lf 3424597) (lf 1035927981531652258))) (node (node (lf 11678236816) (lf 20669939748) (lf 16175145191) (lf 117659958689846)) (node (lf 1261025489527668744) (lf 9371810785588751548590) (lf 13946306040904549089338) (lf 1261025489527668744)) (node (lf 53330676293657) (lf 14832738445) (lf 3178785) (lf 53330676293657)) (node (lf 102816082665643) (lf 6510321693) (lf 3408225) (lf 102816082665643))) (node (node (lf 1543675923) (lf 1531963) (lf 7584194667) (lf 1638472)) (node (lf 102814874558611) (lf 869299194305052832) (lf 17249067201) (lf 102814874558611)) (node (lf 123705863905425) (lf 1080987069898653840) (lf 3424567) (lf 123705863905425)) (node (lf 8707709976289488437388) (lf 123710025162911) (lf 3359083) (lf 8707709976289488437388))))))
set_option maxRecDepth 524288 in
private def p2262228 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x18442fc45a98c2216a223bc62908ed137e31184de89a31864268453f8c2e134223bc5ff08ed14ee300847680af14fc02b45378a6e015a28ec53b00ad001628e80048a331464002473d85261cf23b0c0590ec11f0e23587c28f3b0eec38b473784ae1cda24dc45f0935085e283879c8323085c0c847f18596140c182479f891e1d0a3a6c38101660e7a2cec3210f3d163e2a3853d8a7a015a2a1c0050e9a150a15dc58f0575144e289800484471224111458b8b3a162a2c2c6290b091c2e03a870a8c2b032c13c460381fe0a1a2d8c6290c29155e0ef82848a2b078414242e18482017a16fc0f9000a14542ab405d85c2017416f4345868a12542d886210c051fbe01a80f0819b033413c47938f2609821afc35d06be07f23f6c1a3038d156e149855a8fd700dc07547e9834e073a2afc55f00ad0cae208832b0739157e29b861f0abd1f9e0f1828487630c841d8458f8b1e015a29ec6050a791f96024811488bb117424c84c08fc703041d647e187020e423efc01d01550f4e1e983a88fbb00f407847db86b20d5419c42c785920b1c02f47d987fa0ea23ebc2470e0d1f5616d82dd00bd1f4e06380f087d70d241f547d187020e823e7c2770372017c06182788f9b06f413e47cb815a0eb23e4c0ad07da0eb23e3c1a103c207da3e2c1a1036e07840c9449b8376126c22547c384961f0601d81ce8f7f0944132473d8ab61cf40b8811c8f7b06f422584ef04ed1eee01e81ce8f7302b41d045318c3614c21a0c3c708da00f41a047b7893211223dac45706320cc41ce85c70b491ece1db83ac8f6302841c087af84c21b441c847ad8a1e135a2dbc5b70689035e36980d68f57027406f86d304c11ea612782708f4b1e940dc827a8f4f06e413b47a580be04cc13c47a387020c2c1c985ed08651e861e3846d0f3f00f419e479d88ce0f0426b479b864211223ccc24f04bd1e5e05880af0d691e0e18587828f2b098c3c9c4cf07211e46059826e8f0f0c64222461d836a1bb211bc245046e017a2bdc153082d154e2f087868a9b18742a645298a52154a29cc53900ad14ae2bd852b0b260bba3c7c3190f1b109c220478b8d6209923c4c1bd04ed16662cc84168f0f0da420b4785819609ea2d9c5b306891bde37b87728f07109c2194781818e0eba206c40d01b51dfe185845908751df60af80da8ef702843ba477988da1a0237cc6f9086d1dde18586fc8eeb0f7c3b9c30b072d1dc614d82768edf036c3b6c0ad04f11dae0ca82628ed302741c94767818e09e23b2c0e5038d16d60da82768a370d1428d85b480a301440ff45518bca154235bc6b70a991b360b686cc8ec7031c13d476180b6091417283048ebf027413345c78c52171a3aec2bf050d1d6e0be824706091d6602b82bd0b1f14f4302858e8eaf04d403a805e8eab0a9c17646278c4e18a42b7423b8476017a3a9c1b70899093623584c2847b093411e805e8ea30ddc02f45af80ea085402f45118a2216bc1a2474f891e0fcc274474d8c42144a3a5c36d097106be0c381ae8e930e041cf4747866601941984745813a098426783928e87109c221474189ba0a0239fc4c909cd1cf6024855a8e771ac412f4739843e08540e745bf8c3a16fa396c23f0e591cde158826e8ab7156c02f80fd05a60a1a2adc1df0ab51cd610e81ce8e67123c259473181fe02222dec5b10689156e16882848a4f149c2ad45238a4616f41c9472f87fa13da396c1a1038d0b0e16082c28e570fcc273472985aa09e2393c46d0e3907b60f381ed08de0772392c2cd059e017a0c7c1cf031e0742391c2bf04f11c8636883928e3f08ec0e7471d878e135a38dc6d104c91c6612181d08dd3099c2b8c6e90ae11c5e19083ae8dd3148c37446bd8d7a111238ac1b504f51c4e2bc82628e23093c131470f859613d2386c6b1086d0b0e161805e8bdb17b430885c08e1306e4384470b842604cc02f4709858e09d22aec5290ab915b6308856c8e0f08e402f47058c1617a631285e88e0707440e7818f03491c062f485230c1612e237fc33f067a0d4c18a46fd87020e4a37dc321089915562a186210aa91be626583928def105c375c6eb0b791bd637a823f048619c237ac64b04921952379c6a50b29159631085648bd718742f546f18562139a377c057068a14e431085b08ddb09dc13d813d01a116662cc85e38bca178a375c6250bbd1ba62ca82f28db31b6431345f78c3a17da2c1c5290b051b9e2f386e58c52189a371c3f308251b86316857f8c3a15fa36fc1bd08991b761cf86db8c5a172e30e85ca8db318a42c946d781fe0a2a2bcc5290af11b5606e86d38ae218942a546d18b8615da367c19503a11b360bf805e8ae70b2c2b946158c2a1342296c057005a14dc30f852c8d9703f414345418b46148602b85210a811b260ce825e832306440df4573859e092402f80370ae51b1e04e82608d8b0efc33b46c382be0bba2e1c5270b851b0612882608d7f11a426146bd8bce17ce31485f28d7718a42bd46b980e6130a35bc61d0b2d1ad600280570a26188429c4517800a145628b85148d6710d4358c5750d5f18442f646ad84a2097a355c24f04c1166e294859a8d5318942de46a7800a0d1428a861b0b650fae1a583ea8ae7073c0e8818f037d149629285728a3f0014290851e8d4b18942b846a3893a13d2350c1ad0922110a34fc22f05d9) (q (ReplayFast.packedGroup 6 0x6401d800b01960c8a06bc0ad05320e9c25085070976073c01286470142035c06c863681af18d4336815101ad0e9e1a5847b0516021c081433784f60e9c19b86ed039a073c003800904820692451c27f037a09dc231844b044209ec09e805f09de142c17b81cf0076191c3488251014209942bb85c311431dec33f40d982a6025406c854d0b2e054c1778672866f0cdc191485b90ee1042401c31907e6216c26284cb1005064e10c821d0325227e1c9889d899610ca44dc431011e0e0c1c94899834e071a41fc429107d225e1238239058e017c13ec0c304f9225606180f0912703cc09880ee91230c2c1c9445f88be1eda048c199033e1814289809104c11d460cc851682d305dc0b4805e88bb1174447875080cb018c03284b8911f1264279814109e9223601d833a9117057c1794757848e08e427f872506061d5c27b46d58166093c04e86d50d8d22260568887862e0eba3fac44d0892069c24487f50b2122160508264903310cc40c83308c3f187c08c4883834e06540e448818bf217023d5c3ed0f55035e06b8266811b14e428e85130c0a0234130487f88c61b7a43ec4f7074a09e243dc46909ad20ee244883a90cf124c24686ee802f005c00e81cc889f118c22744ef89de0884171484390860cd242ec85d0bbd02e603f80b88f1b114c247878c8f3f114c3cf478f891e1e3a430c8610d8511063fe84c5088116062c0857f0b9e18b443346eb8dd6104a36ec27704f60a6c05686dd09d114ce29b8533008521e61b4841490ef1bac1c7486f89b221ba43ac381073921ce19884410be61692417c47f105d21c624787fd09d213643fb486f89b61bba436c0ad075521ae26d84e28d6f0db435b486981661e44267839e90cf0e7c263872a90cb093c04e840d0d8d218e0ac80a105e62186379826090bf121425a485d8d520e4242dc4410bf617dc2e7862d073a210626385588def0da404b815307be1bda383c85910820b1c0b48707060121660bb8247060d215e1ef885587020e441ce88538d521722428c5cf0aed213e35286c6909b027430748498bda0e3a407c39f101e036a423c15301b520ae2e785fa8f57212427947a3854a053417747458da2098237ec15f0f55188e17786f31069026604c86e905e6003431143cd833e098a11dc6030a2a002a094c791108e1d32067c0a10e8901f6125823a804f114404b882b08d21a6423684630cfe1a5419284270616043434483b70252129c34e86fd07da0ffc1d780ad0f4619cc01386a90bd20e4c1cb86f908660f340cc819f011d009e05680d50bea152c3158443034e213433180cf0d4206ac03e80db01ba01840a280270d69213613b829b057e13ac3ecc4dd0ccd1e8e04b815101b604242a54745854e183a37ec3b7075116a612782a704dd129e1db87d88253123c3ec869c821b0c2c21383190f461bf42dd85c10be616a422084a70661042635286a90e890116084810d0252011429a8538909710dc358875e8f9315442f180db0f92104a415c0970d22054c1ef846908da1a64415867e90931224220455987e6138a212c43309960e3a1b9c50706e60f0421240f985060204140828308de03e42ac85b6908f173c2c04845813a0e42421c5a90b811b86158825710121b843c84841858e0c0a14fc3850725048e091812d0825048614f812105dd097612e83850a7d04860908282855f095c05882ae907f16cc2158516907b0ac42724127824e0a0a1b7c5b906dd122e245844082b7056c28e42af855e09ba419c8231066120c2de45d3859609e2047c48308fe10c42db851f070a023c1c943e38ba60f8a41dc1a7088520de15c82b70a71055e0ab84168bab20dc1c883510ba920e61b283dd08210d461c883510725175628d85d507c520de1c183cb072120d604e86c0817b150c05e41658abe059215ac4dd07ee0ad2159c4dd0566124c2724833904610ec18785bc903b027440e483188fa1e8a417c4830b6520b6150880690570da437b4829891e138a413c1370235209604280a8904711fc214843490430e0c1ed8390856b0ad4273481f874e09ea40ec6c105421bcc177481b8b42181418d8263088217e42ba48198bd2169a40bc5c10d5e10da40ac4dd05421caa409c27704f604f4408c08301a1203e2e38548901b1c1425a480b812e0f7c1c8480989ba1caa403c4dd0ff92016224844d043e1282401c4e30db60e72400c30b086d1ffe1ed83dd0b6d1b6626e82a105da1b643fec48f09c90c7628e85a10639103605983810ade15dc2e385510b8610323fdc427088910363a6840d07211fe6230844a8fef0fc41fb86ee8feb1b8427247f3890a1dfa3cec5a90a9d1ade1b286ee83b70fb418b83aa800b00142b381da8aab03e42aa80ba8c530eec33f46258f221d3414d83ed09ed15062a0831e8c471adc06f4621815a1e7230fc137010e034a0fbc293009207da30dc1a704e202b407646198482185e11a805e8c2308fc17f460f849e176413086a50af907d60fa81f30045181612982550a2d180616a82848bcb00c403d45d9849e09ba2c8c24f04d915ce16685728ac716442b145598b22156202bc5d900ad00162ec80048a33181428c45458c3615122d0c61b0b4116f631085bc8a27188428945358c4214d229bc61f0a6d14fe312853e8b0f18942c345cf8bca173a2d5c5e50b5517fe308860e8bf3) (ReplayFast.packedGroup 6 0x17342fc861d84f6069c30e46778142215a093c1270cee205a2a9c3df0aa61dea40bc3bf120d19de13d81b91222017c07dc0fb0111049e38a83bf11e2049c00580350cee1a1447e86428cef03ac09382790e1619dc26981d08cef0f1c0ca8877078e0efc33b863f08aa0c2c3bd8427102d049e38a8127006a002a36ec6dd0d0d244e488816700bd244601b817101d5049e09380ea8fdf059c3f74849884e0c2c42484368f271a9435487928fcb03fc3f2805e91832304344490f89d224361f98688918f0f7c463487587e621d204fc09f04bd242e0a682ec90ef0fcc1c086470cfe05641ef830b10ee104a404c3f31012242636d87488aa716fc2a949078d12191c47ec3f311f91a8e05686a2920b0294481c0a7001523f61c088fc9203166c176412782e21e9207cc12701f10cee00c8021067523fe01280ea8e8f0304398402b86661d1c0154403880613da47ec0a108ed23ee32b82950c8d100e201805e91f305f41638278912f06f444b81ce91ef0d641f448f5806e03c2479c17d02d6017a478c88110fd23be06080ee91db0c2c40c48eb877e135a474c0ed01e6031401b805e91cf0a8c11582ec8fdf05c402f41898faa1f3a0a6c14d031100e601c805e8fbb00d43f780ef0e1600740e347638ec61e040dc83250d9a1f72472c1bd0ec5238e1a4831506811f0e231846d06491bce0de846310fe1eb424d8323114e1f0c02f44ed8a0e116c26b41db815a076a24ec49d00bd00ce19086f3075213b4019850e91c314ac2f688b4908f211c46fc50b09fe1a4a445c69d09fa1a42279c22f1115044627981110fa91ace359825e91bb02743be48db8da222d22b8c22f0ae21b1a46cc07300f2073a46bc46709ad235634883b70d11234e43d8698869f104c1a7841491a30a84177458187e61602467c52b0e0a12ca466c5e91159232e0b088c984660bca0abc36d02ad231e1c080a107212316059884c807f00fc0e348c386320e72460c3f30e91027e04f82668b6f147c24185b68f6f068c3db46bd884e0c6435e852a80ff01fc13848bf849e0a9c13648bd8b0e15f2380c45906d21c0236ec48f0dba1944454c22f10191b7624786dd101a22a432746dd85ce08bc36e88a99006193239dc24f115a067439d480d890a22b4229880c90b30a4442c82c3115122ee45388af00bd22e61e083b70645226e3bf84590bd618341b484b28de711843cd46d38256036a33ac6f30d55150e35485e9113d0dbe36980da85c31aec05685a8842b085425040b98126150c05c428b8a220dba0fbc2930a2a07dc109828b02720b82145c1e105260a2a338c24f0f2107de0f08293034207dc14581930272017a336c66d0ce219a433a88030cdd22061df83c70645211e33a84fd0cd9027e04f8604903f02741e6889b04c512fe2608357097d1ec628487b08f6f013c0ff47958d521e523d8c249060d1e3e080828683fb01240fe455f903e135a0b1c55f02c51e0e1ef87b0876b0f140f9411180b60442019c3b500651dce22c87728c6b114c3db423b852608ea086c4570219183e229878e8a5711543c145038a0618d2245c383070a147c2d185b70636122a257c7910b061342222c42707020c641858445083f22041c943a186320e042138455061610dc2f385ef0b8e16ac2e183a106660e4c0568025011603ba1f5c89301a5078e0f1828a86eb0a7430743618166211a186c36908ae0cc2101c52b0b2107ce234850709ad07c602c803701a603c20f7c30d033e10da0bcc4af0405044624f832506ea108c20f817907d5040e0238007004200640f881ef03e60a1c03d83610222040a45bc247043d22d604e889091670afc13b46fb837a119437d45f78bee18b4403489b8332226a399c485115a1c1439948b1858e033402f48af83720b4413b48ad833a121425648ab80620742454c301060608e40b4480388ae123c4014775812e1dd23fdc1b70895187622a87fa8013002430e43b381960eca400c455084e20023c3c455084e1e1a453c27b027a09da40fc87f037a207c19148a58d521dd2451c2d509e9210e1838301059a05a23b9c30b06d2210c3b945cf8b9e17ba3c5c485033a1e2c25647b7812e04321d1c7b709320c8c1d184f290bb072400c81ce908309040188837834607423dec3c109fa135a1b1c1970a2d03461848363004a0cea043c08701a113be0de844b04ee09ec09e84ee8ebb0afc148827904ee06e43de824700be04dc3ae447782b20f7c23b4805856220223efc35b06291b76335822f0c9d0e9e1c083f3074e123c0d386dc8f7b0a440b482fe874f123c19c83a70bee02b4316827905361d3a376c6730a121a62351c5c70e9118d616686a2897720dc29c83f709cd12b62138453086911de42e841285d30b1c174805e8837017c3928305026a13da1fdc47909450e9e1f9848f067217ec2fb85cf0c5a21041cf4339884e114c22142e9819209e214cc46d007a074210fc03b03a1080e35b84ad08ed06260b082e90502062410186b481a304dc06840d987f613da019c3210f360ea42268805043e0ffc20d834900be0cfc19c80330629035e23181bd0dbe112c13d8277044204f402f8071032a035c05f80c7006e0c8c0e783c70e161f7c0794071839201c40e640d788c606f436f82770896088413d813d00be0cdc26b87bd0536228c33382bf01ae09043e281c9039e))) (q (ReplayFast.packedGroup 6 0xca403a83990172198a029c051044e0a9c06a814d00ba014c48383230cce0a4c096405d877e089c1cc82a7029a093c03a80d50cfe191c18581b10526199c02e80810f5a15bc2c985bb04861e64355829f11a2048c0ca808b02860c340e488bd0c350146028867281730a9c0a686470d1219fc393803d08da143c09382a70cae147c0ce86bb0f3222fc29281a70b2e073c11282ec80a3089c153814d00ea088c11382a701aa191c02880530d12199c24880ad0172195c28f86bb0b8e1b9445f8875121e069c18b8489087e113c34a40b983ee241407780ed006a244c00581df0dad014632380750446089c1cc80510e4e00f428780b9024f19340d181a1120a23bc00540b988da00f439382a701aa195c0d8851f06121aec1a088bf097a1fa2028c3990c8e093c06a867f061606c40288667010215bc2c985bb0f320a7c13087a311a2048c0cc808b0286058428988e9040214e2028c12703ee24140058035009e068c05c8893004605c402f8313046a0d6c02841b1854e195c28f819d0d761e640d885a8844f01d433142238446056433182a70425088e3238663054e22041e383bf01aa1a2433f8053092204b433380ad03ee2414113822301d619344898699046a200c0e8828188c61a52111c905006a088a113c1f70346088e398800a825b195c34482a7025a147a0a6c159042501761278399054e035402e866709ba0532029c2a7049e014a0e2c4630f590536040856f0b261b0446882ed0116050c11280f301da071405688e90bb215f42bf85870c5a0a0427281d30445014e0298491102a02d4318859b0af2162c36080a30619014e26e82a7049e02042b785930bba1b0435688d10f460bb4051809302c205342c485870afe18ac2d48053117d04b61538491016e0fcc1c086bb0b8e1b9445f88750e5613a40d384d909b61224106843f089e0d1433d819d06160d9c096885a836315dc29285c30b2e048c1134187830e06c2040c4dd049e0a9c35d85850dca16a414182b509ce02041e885548a3f15bc2c986ab0f46024c30343cd81460c44390829e861b1374468890b0d5908b60518311053e1b441cb422785da1e8c11682270b1e02ea0d4c0930619014e02980bb0352163a14fc0a30799048e049829e80a7147c28c85130a8e02ec02a8053024612ec26c87fe8c0f15bc2c986ab0f320bb40518197045a089c35a4563891e203224ac19d06cf121411787010fe50d1635b8495068a181c1b385208aa715f43e585d8892316042ec43d58c4216a218ac381070a02ea0f1c0ff03c60d32186c3850f5d090618b886c8427028433a82ee835f1bfc010833c825b0f741a24127814a1d1a071c0a10d5502e6027811d022a008c1ea88f680eb049c07185530d2e09a403a8025007a1a0419280b90f021a2a03ac0e3024e154c03a8327035e1a043bc87a10f5a1bfc0968021053106be09380e30aa601d434583810d261a5c213826908aa0c641d0830b032a067432c864d0f5a1a6c18683690b4a169c40c88730be61aa423f84910f0e0e3c3ff8563035d04b603e824b01861e9444a412781c609a42a981270cde04b4012803d064a19a43c080b90cd504b62a98075064e0c542a980750cd619bc3218669074206540ce864d0c95049e071855304d2084c346863b0d06049c012803d0cf202e618c845501aa0e0418583a1066606640cf85a50b4e171c35487d1073a0e4c09680b8824f038c2a982130aa618ec1938127062a19e2093c5530c761a0c34683a1032a0674328864d0f5a049c12085fd0116166c33280a10c81193623487188c771e0403a803d0649154e3e686f2862b1c9c23687a10f5a1bfc19f8021097a0a62109c0e3062a00f419287810426241a291c01f0dfd0cee0ac8552862b038c109890700eb031c3c080f10f860c943d283ad00b201d403b840703a20d041a380210629084e109803701c619b419d80ad0186017c457866705422024344433b8e2a24143d280ec8427038c33683270c76084c236833b0f59084e071866d0c76030c05686530d0a017c0b880f304260fcc04589050e9206d42da85230ba2172c359829b0c9a15e4316819d102d1a160dc88af0cce0a8435988090d0a1b7429182350fda002a359c4690d65084e0618685120a06d42da8523042611a436e463b8c7603ba332c89301e6050c0b888d100be22bc33248178e7e09923e6c1bd018e1e143e687150fba002a19dc33b0dfd19b633b80a50cd91d3e24788a88d6701f40e7465588d61952336c0c70cee1c544814653817e0294077464d8c9a194a322c4c9098a1aca321c3250cda1e04335463d8c861914401863c8cab0ddc19f464f8b8a1dea326c64f0c9a200c32a468f82560e7a33bc0c701de03b403787a481c7038c34e430d88d21a6c185830c8c77029c05287150015148e0d08619038d0cee061803d00fa073c0e8827306760ddc3e740e381c61a4220fc3810616107c30742418702049c2fa830b0a45049e234860f0d1d038e1e383bf11e2049c0718715048219bc335866907e6241418c86770c7509061df8905120d049e4788695024e09041f980ad078e1d242e685f90e9e09dc0d387870cfd1d3e06180ad07e61d242e5862d01ce0a6c139874f09a6073c03e869884830efc344421384e6073c109807d00be090436e4127878e0efc47881270cde19ac334831910ea) (q (ReplayFast.packedGroup 6 0x7cc348400f80ae159c29e85d70a3a14c406f8821001e0fe40ec8879000200b2007c53d0bae208406f83f9082a21e4296800f0726131c265817884ab13ec12a404d809a18643db83570bc90956234821790fa135a097c12f042d090627e8117044d049609286d284471ddc42982ba822f11b43de404b8a0213dc200872f08d2135c20c804304f2012c0438811022d02361e0808c843f02b43944217824a04ac4074215813a0524059836e80fb01f435f41eb813a1d3442886aa8087140427b84f508021272008c1eb03d2004402141fd87da1d220f9c4fd0e5d075641f8436839b096c0ea8740838b028c0cd826682c702cc1f9816282eb0e0446d883482c716043c881fd10d1056e12b879082ab0c3c24181cc828f0e042454103868e040a066c161019904b622a884881271194049410380b2040a094c457119d049e14987e481f7115435e40cf88a61cca04fc255024d024e1de859c811b00ec32a408182fa1faa033c09304aa098200bc23302aa0bca00ac015002e0ed4204863703e60e0404e808d0d2a019c33182a7049e02040598791025212bc067857d08520902046c01503e60e041da86370812109c0468663054e093c04084ae811b0ed431b809d03e6085c33f83810eee16ec18c85c70f720bc2033c4690a0e085c2af4017802e1a6201cc627106900ce1c586aa802f005420484e105ce005c01c8695013a118c0338663054e05d426284c709b2136c137867f07820204344803309ad020612782a7025a04a2033c46305ce035c0de8277114e112c14d822100be1284171807108f211ec0ca82670a4a165c34f82ed0cae089414981c48073005c00a848f013a019c01c8663054e093c10f809f09d204a4318862f0d12160c2fc85d911121e3201cc017002a102401c8147011a18c40ad8080811b027424787fd09d2132426384d90d8e15dc2e185d48103114c318862f042a15e42fc867f0ebe1e7c236888280cf10241e088d5083e19fa01cc29b05520aac13b81a70f3e17f42cd85790119005e00a840909c20b9c01c86370d2a0f1423180170cc6019c1538463078a1aec37285d9117e02b40d3844b089a122427483ed0f660c8c01e80f10e721b32033c2a70ade164c35587990eaa239c03382ef011606541128233028603cc0e48163006e06ec08f805e80730054204843d091e114c31b8081078a1d3c333865701f6191c0a3829b054e198c186827904ee0c9c34480ad034e00e4111426f849e02741858459116a0f342dd85c50b821aec2bc86af04de098c21980af033216da0bac24f08c600540ba867f051618c42c1879107aa1a22145c24f013a005420484e509ce1224246879b0d120e040598791019e15f4120c6a90ba905d6127809d06520c2c22c821509ca139c24483ed048205d4145857d0aa61e44344428b8d4a1aa440f4241889222e419185430aa5027e26d84d9098e093c2138453091e10f404e801508120fb409688d50d120a84194809f0ade164c2dd85e70c12098c1208067090610c428883e30729090621984b509660c3c119828a813f1aec04f824104dd0a8633f8325116a0eac17085ba825b093c04e80b30f22033c2be86a90259087e12784530ffa18c431782150b0617e433f826f0f221e341e080ad110e1a2210ac30b013a18c431585790d5217a445a889f099e207a0bac8b90891052612786c6811b1d7c363819f033218140468149119103ee0fb890502ea0a4c079803501f6002a0a3c0a10172171431887fd0992131c26c84db04c214942cb82ed05de08cc11581470dde0c3c1f083948173166c2bc82ed05de08cc11580b883e7102446a81f282b7089448041498292056a07dc0ff01f604620f1c78f069903ee1f283e703c5020612882a10101032606480fa842311ac03e821f00bd073644e839480f308bc42f4017837a0f141da88e510fe035c231832302ea1c7401e87f901e613bc0e78215002e22ec03c88e280730f14236803d0f4206bc37f8299039a007c1088038861b0f14063876285e317cc30e403987861b3407680f3018600e215dc3811185090e22a8444844719fc18c87d11056111a00ac4e105ce00520fec6db0e7d07160fe855a819b08cc1b6859905e1005600a867281971bbc15d82231041005634881c5061a057c34c881d0cce005414d82a70cc611a445785b504f202b446e85490a9615342e386a50b2e23043af82f3019a032c0ca822500be22ac0054235870a16c20e2c051038a199c1508234838b1a44121829b054e0c3425280510cc6071413c82770d2a02b40d3848f11ba0ce42fc854e861b014431b424380a208d631b80150d2107160de846310fe071419b88ba844f118c2af42238b8a15e4388401582be027417788610b2616542cb84c9099e093c12982550dca1a94354854d0e56139c3b4875f0efa0fdc00a80bc83970c3c1cb41b188c606f40e441a98d4a1e520a6c255035104b626384d90ba90146028869c824f024c3a2812282431c343cc411388c61d4a028c0510d21019e17682ef11ce019c05cc14700a5027e24785f30dca1102048c1a1036e072a040c4dd105a1b6431882330456166c2bc858b05de098409080a102c501d631e863e80bb198432f88030cb9014e29c851d0122027a028c67300a2014c02e803d078e01d43318689054e124448380ad01de044c078405d878e) (ReplayFast.packedGroup 6 0xa9a07bc46d076a135a07ac0f501ee1a9a036c1ff03f201b4099821887230c841e9416f82de060c02f42ad86f20f9c1ba42198432017a122c28f048a0c040c182c2842b0f5c1fe416582961bba030c25104c215bc35d82af081a1e4410a86d5055a01840b2405d84a20284132856f0aee17cc37285c3118e0e4434384cb091e110c13587fd034e1dc402e43ff836e0f02104c4850411053e1de814e82571424095405180b601421f4c40907d10f2620483c886f710241bd437f88120dfa1fec409080d0fee204840487f3108c34843eb88421a420bfc17f0d21060e0c1869082db05b4348416f82de1a420c0c1810d210ee61dc869087cf1074348437986f21a421f2c3ff0d210f8e200869087c30ff434843d58a1a1a421e2c3c50d210f4628586908787141434843b7876e1a420bdc17b0d210f061908308876b0f04348432f85c613ec197888109ad0ec627f871c8757216433343a38fae0c120b5c28f02d50e7e47981b90eca1c2211dc28f047506260c4864c866f08f419b439d85961d6c3e74395884e0cba1c6c4d711020c220a7c32104d9037606f80dd029e1e5a1c5c2c3050d0dde1b08037058d0dd6163830486e70bdc13e87d686e3030c02f4237919a17d20bec3190fa2173c295416b848a05f40b5823686df11ac1bb888c85c310f417042a7887a0a9a0bcc43d02f10d9e3fd8694836306c434a409181221a52089c1130d2901d621e807486c31e2434a409381261a521adc8970d290d5e1d88694844f089c34a434f8df61a521a6c7c50d290d1e2778694868b0e8c34a40d781ae1a521a0c7f50d290cde22e86948667223c34a432f88be1a52196c49b0d290c9e36f8694864b1c5c34a41bb83761a520dbc1b70d290c861908694837b06f434a431d887a15ca189c4610d29064621e8190861b10f424f41bf887a06fa184c44d0d290bc6224869485df126434a42ed887a0c9a175c43d06490b8e22d869485c3088425142df807a031c47c82aa857f11b426b4189806e062208cc11905fe04dc3eb42bd90ce044425a42ab877a1f4a122c307060609141614043852a0b0c11d804285531c9420142a786ee016c23584c107f6086a03dc2650aee170c3bd4019803201ea0a2c4dd0de102c6058814501b505460a887f284e30f7c2bd4253860e0c0c16487d6841716fc129418789fe13da092c3c7007a224a02bc0b3013a093c2dd85c50d76171c2bc85290ce209c43e8826301ba036c092820b001a01842968057063215840c3426d81820eba0bec307060205f4161412b88ce1c7205dc27104da04ac05d42a1915a087e358821e8517109c126426f891209ae26e883c84b7031c3944255832a067437a81d084a71784371424d8e1a0992120c377098108ee1608556843f094436441d582b20bca0bac09706c1057e00a800f0c7105462f68776823f0e7c1ce80b70639044627184e9040e21ba069c0d30101043e1f580ee81b30b5415f80998d3a0054339405182fe23cc028407180e2185c0e4408d833a1e62026c19f0ea1012e1ee83db071a0752021c6cb00bd003e007804c805b1694199400f805a003c11d804302221a442cb815f0a9a012c08f4043805a1a240218699001e08ec04e80988087003c016823b013a1a241c080430d22057c08782d5023d010e3448043043e0c9c34a80d905aa199c0ba808d0cfd03661c084fb013a043c06c84f709ea050c0a883ed092e191c111834d07ce0dcc33f423b8cc62314344421f88be22e4276402d801e00b408885950b2e1a942a68149106a198c333804b80961a42088c6c30d2100b610f800f047609041fe84090732235401684a709fa044211dc3fd0cc6213405687b2843f1294007821f09f6234c04e869109a60eec0af867f07460c2c34a8109084e11542ca854b05d6037c112802503a20654425421f894a14041db88d284370ddc12640438faa010a104c19d0efd072e1ee81ca83eb02b41ba412f849e094432d411f801e188c333411788720c4416f40bd813a09443d7400f801e013600a869c8097087c46e4031848619f2007c09d00620a6c0078663002a01340a8815f0c8e1a4444580d909ea012c34c80998482045c34a810d0cfd012e06a8497069a0f9c025404d813a00c414d8381025e003c331810f0d32013405e811f041e081c10486e901320bcc2ca859b0d4a1aa403386c710420d4426484cd04a61a9c047853a823f00543ac82bd119608cc2c685950132181442740bd8536003c331809d002a00c41c0888b0179043e27d80bd89ee0fb402ac76d101d00c614d802d02be1a240078663013a095434c804d0cce0154018821b0c8e152c1ef879280ab027402a820701320bcc2ca85970d4a153403386c701b6094c05e404d813a0a6c41a85770aa21dba018c15f0cc60a6c00a827f0436152c2a686a50d52165c36382f309e6232c26782250cae1d643b4829304761f9c2ad811f061200c43db8285050e078c0fa810f0099086e331809d05361dba007c015001e018e0a4856f0b8e1aec127886511161892007c1490a4a165c2bb85e30b8615442b785f3049e0a94151829d002a027414d802d02be237441086fd05e609ac03185370a4216e42ed83f9082a0d3c10d86990ae2003a10dc4fb09ea1224252849906e21a54196832f088d07ce1b6841683b30a74331417988f6086c24f402d8d12)))) (q (q (ReplayFast.packedGroup 6 0xfcc004866307021164185885b07b20f7c32380630d5217a43bb808b010e02cc0b9861f00d502ce04e8636810f0a541e0406b82e624440758025006a0cd400585a50dca201433382c30522180a031c3df0c8e17242d3874906560cd40568173120a23fa02ac67f00aa0fcc1cc83230012198c284824910f60cb4178824f079212244798307060a0a6c031862b09d61374333824310b2195c323819d018d018e18583810012198c12786a90eee1dec1c781f30246028c32383dd107e21643ec853e80ab0a0423488030d3100e61f980390cfe0024331839901aa1d341e485cd10f6135c2fc86990c1e0a0201cc0090cc61c9c31b80b300720fcc3a485d10a52160c0ba87370756191a01cc7270c6e002433180630d39007e1cc82ed05ce14241e884ff0dda1a74401867f08da00e41e3803d003e0cfc1a9837e80730024331863704e61b843334009807200c431b8009004e191a01cc00901ae191c018863705ce025401c86ed0d32135c1248427070201ac34e805507e60ed4156867f098611544184055806218dc00480d70c8e025417380390dda1a64124838100d6088c33f813301ee0b1c0a9805480d70b2c3f881870ba6050c1f680ad101d00e60048647006218dc04a80d70072109c229810d0cfe03dc15e88c7074e199c2dd869d0be6092a01cc3d109fe054c34e801b87e60f7c37588c6801300c431b82e70eba199c004801b0e0e096401c83d0803700243ae8667020e00c431b88fb0036092434c809d00b9006e08388fb00121d7433380310c6e0b9c00d806b07a213fc01cc6ed0d3a123c26e83f30072138a035c3050f4e05a200dc25105961a7426e819d084e0e0404e871309a100260188399050206f400d829500d606c442e800880d70bd41b0401b837a1d7433380310c6e0e64383806b05ee0bf4123823904ea0ba400d83d9070202f2035c70700620a040de82771026073c13d82f9058e021c0358114857b09443c1427384e6058c3314273874e0f9a0b1c09d07e60e040b180b30e9a093c02b840d0572203c2e685cb04c60e4c1a8881f104205742ff862d085e0af20dfc5790a521c4413980de80b7130425f837b11b2016c039816f831e06fa03bc3c302de01dc27b42d787ea1a3a12bc25705621d02164c3190b8e17cc3d582ba81870c3409f80c2855713ec171850306660cdc1a2407787c61f5a00fc33f0dfe0cf403b801e851f0b5c142427d8a12235a139c0250d9d096627f87571085094e213830b061e051a121c28f0ccd08d62e383870b620f3c46142118422105a10ac3f110d508461e5841483e70f6c1c741c1871e0e141c186a682c308c43a5413b856203e439b411987ae04ec1fd405382c207ca00bc5790b3602e400b88e7054a014a03fc25900fd02a612c823480370bfc01881190fae02a400d8826820b06f41898104836b069c3a181bc835f0c4c1ff41a587be025c3b9417f80ae22d20b7c3c302de0c1209cc4c1098611e4170411f837a0c4c1b0810585920b1c3eb87c081cf15dc2ba85c30d5e227a004c0090349031e46380a10e35030e1a583fa803f007c07940bf8742090c0ca889880f31214256870500f102261b780210421014634483bf0d12031c38a8051001602243b387dd037a0bac3c04089806a0aac044801d0ece1c2c14c40518d12031c30a80bf007a0ef402883ad09e21c9a05fc6890f0a06f417583bf0f0102260638715017e002c3c286150cee06e40de83bd05d6022205fc0c7006a0efc07740898cee0ee406380bf01120ecc09c83d7042a1ca40824075806a20da02ec2510f1500c6018805d0cfd00c6018835b007a0b7c23683c705da06ba02ec05d018e1c2403a88f304e5017602e835b015a00c40ca868906321f442e788008103200c344405d8e1223cc03a80f100ea01741e240758062070401b82c704e9017638488f306b603ac045805d049211a40e781a704861a2202ec5d304f6069c04587230cce1c541ad805d04861a2a02ec35b0652241403a83df0116137402e831907e6215203ac0750c9101761ef8031065206541ad86870d16115c02e403186b60dcc08f817f034e06d4061808101e203ac045803101ce094c13e89050c7e0f141bb88a50be909f6061811f010209ce1df80f084a70f1c36240e78102092423481d08063047c061808101e200c41e2408182fe047c073803703860dd2018c0e70e4e0e74061817f034e039c08f825306b609cc16382f5006e02040e8808b08d200c2139c279018705fc0dc80e7018505fe073811f04a605fc3eb82f504f9030e06182730eb6017a1cec37306b60e9c34e411f823e0e7a1b9c39d01cf13fc34e83d101ce0dcc0dc88f308061a241ad82e7074e1bb2201c0c711ea0f521b9c373038e00dc16387ce81cf039c16382f7006e100a073c2790186039c3eb840389aa07421bbc6870f3e1a2a1adc37705020d6a0a8c0a102a10f06104865682ff071c1cf803706e905b60bf816d00bd0d5e1e083570803069c05687a886571d3431b411f847223ca034c06907020e3c195811e80d3104c034841087630c4c1d843fd878a135a1f3c1bd116509161e8824487ab0b1c3d388b0855b0f5415640518556031c02887a487a706ec38f40c98d5217a421240bf817e029448880c900bd0d4e19f835306790a9e1db83a88497228c41d88b284330b0c14241338496) (q (ReplayFast.packedGroup 6 0x4743234021884e1154476401f899610b41c9401d8616099412685770996170c448400580121a6434e8005003e00d40ce84850502007433f836906161164104889b0bde12242d58331062e0bc200ec0150ce600c433183c70e4e00f400e82f705f60bf43eb80f1026e02b406282870d12199c1f989091009007601e83c70502079414c8007003a0084049810e806b0674242848f0226203444d81a7044a19fc23687ba803f1a7400a8673000a010c2138453091e01c400f846d0f8619fc0408369061604a4136847d08fe120c0488025006a0cd400585a50b4e061437286a90bd2085409180ab83de1a9a048c20d006202440d181c7034e064419c81f90bea23ec354877a81230834018800b0342087c0c881b303f223cc47481df015501c61e383bf0101007e00a8673041a01d4018866309ae007c3448071039e021c0d3823b0cce0ac40864071807a0bac1d7826d01ca0384062800b11d206840d980708087005433980310cc60834140807501ee19fc02a83690616116434483bf0122009401b83350b4a169c37286a90ef6191c09980430016199c13783668123083403a809101aa073a07bc20d050201d41e3803d0f76024406ac1bb01aa002a002c69d002a19cc09583d102d6199c12884dd078a135c2288181001200c410680f70502198c1118307060a01ac33f8427091e05d447d830b07da050405084eb00be0934318862b0402067c0cc858b0bd2097412b852b08de0012095c69d078a005433983d109ae0a0434e80150ce60f141e88181033a123c45685e70be217cc37285790f1a0c5c095867f074200c434486630752093c1f683e50fae0c1414d826509d6022c26e88e90582199a095c3c50d3a005433983d1057d042635488c70d1103b61e880f681bb00dc04181f08103020433f40b180121a62032c0b100da0374032852c81d3057403280de81cf07dc32340d78f46147206ac8f3010502f61038758813305b407980ed006e0dc2044c17b0c8d01de31b868902b6199a036c0d7096a0814103859080c306bc0a7800a80b7013428e4039841a0912016c09d00c1002601c806d0cfe00b4339850910f600e402d83b7001201be31b868902fe198a004c039076e00b433980090d1101b601682970ce500e60378077005a19cc2848469049200e4344827d0cfe027403680890cc6089c1ea80990be217bc2bc85c304c2133c45a4099894a14ac400847d0d720952044c30b021215f404e824f029215bc2bb85750b0a170c35788b50eea20840e584c70996191c47d8859033a199c09d843880db01bc01686730a1211a403b80390d12027413e867f04921ec41808143011201b4113832d0cc605a40df864f0c8d022604e85f10bde06fc2e186630eea1c1c323406d8a56200423e8195033a01b2037c05b0c6d00b6016815f00b711a40378269005a129403b80150ce61424095887b04920f1402d80bd01320154044409991e609240438139006e0dec1a482e1097d016e284887b078a0924095846900de09a404c830501d20f4c39c805a8133142443d83c5049204ac234806f04d20874110805b071901de016869c80df00b404c80310cc500b6037832f01aa01dc1cc8323072a039c331867f061613ec22a8319024206540ce827b004a0b2401640e780ee035433f806f065e11540398195033a062206ac4a500de13ec044c689077e234a037c06f00fa19ca03bc06f0ce601dc1e3807d801e18da03bc4fb11ad01be124806f0cfe01dc177850309f609f420d82ed011101de27d84f5059e1c9411e807706f211a4260407789f613d439282cf047a01dc387846900b6094a03bc467048101be037807680e720042f785ab0bce171c185831907420e0415d83c50662102c096406f89f6092443d846904a6140c15483bf042e115402c830b0c6e0274043807300de01f4182847d058a039c09786c6810f05bc0e74077865213ec124887b08d2094c281841b08aa0c2c03b8087063a086a043c05908aa0ca427d83c90c660de4043847d00f901de27d85030492106c02c887b01aa02741e4807706f20b1403e866708fa039c41a417f870205fa13ec3bb04f9094e27d82e30556135a10dc4fb0a0602f210bc2cb042d022602c821b06de02243ef413982720c12105c20b0fc1070618882528097208c21d86f9086e120c025842b0381026e188809b0df10a5e1da827c80d701ac32b407580ea195a121c2430cad0916122865680db01b432b416b82d6195a14ac6190cad06260c486568123024432b4293869a195a021c0430cad08ee11d865680e301c432b427b8c9a195a093c1270cad09ce39e865683ef07dc32b42598a2a195a081c1030cad092e4208656848f184432b423f86be195a11cc7c70cad08de3f3865684471d8432b421f8e5a195a107c55b0cad07960f287028093012432b4047808e195a027c04f0cad07860f08656841b08fc32b41fb83f6195a0fcc1f90cad07fe0ff86568347068c32b41a18342195a0efc2950cad06c61498656830f079414b4175878a0fe41f5835506f904ce0b980a5077e03040764113846e1e7a086c5f70f3d041e0ef865681af08341078590810703c404180f2817b23cc1824087884e021a059c21f0411021e29582c90bcd01ae14d82b104860c02031c3bb06420c4c19284010611015633f80550d320da41cc83230226) (ReplayFast.packedGroup 6 0x1c9a000c0010ce5000e39a80868003000c0158001016208bc0ce815901421ba2006c4c705ad0006058802b000600040ce8673001e18dc00681870cc6014406a827906c202b445680670bce12242e381fd016900360158003000219cc0078637092a003433386630026017404581150cfd0036007863700561294331802f01aa00341b040018ce602342b786bb0001003605b80fa800719cc0078673016218dc0158003049e0034228845908a619fc00880e30f0615bc34486bb00c5000e339802b016218dc331805107320e0400180a1118e0af408484770b8a16541fa80b9119602f40ea40038c6e01441cc8673016200ac001801305da005c33f803d08da0f1c3d085230275005e1c0830b06d20c64034809f0f6a00840268042802701441cc8281064e0d1c3938322801b18dc058824f001a05641ef801706760284071878310c6084c2e285f10cfe15dc3448225045608cc0aa846d0a4e0a6403a8045032a0184188828a801b18dc058800d002619fc23680108027109c127830b06d2027c090819f0332013428c85470032004c2cd80228033093c295802100b604a42f3843f0d7602ea006c24f01620a04008867f0616003404f80130b3615e40274013861617142f88033105e013400e80a30095004601e83c700220a540928139012a022c07881f50ccd004601e826900ea063c0e780190016069c02380830286080a006c24f06160da404f800d044a12e4309860b0af21aa42f480c9053e00cc21983dd107d0036185809f06d209a403a8019008e00441ed83dd002616b42f883350efe10cc006883e8027166c029802280230da418580c9019a16542be85a70bbe004c2ec833108221684008401981ce024c00580a50202006404840538af2160c3558799032a013403f81c8809f232c3cc804d002500fe0ff81f90092013c0c8803e8007036404982370005010e1f7882e806b07041cb402d8232209401a402b8056237c17380b101da010c33f8689005a057c01882270c6a18da016c05f05ce010c34480ed0cfe02c446f866300de054417380430d1203b446f808902d20e8c33380590226014c016863680df03b433f820d060a0604037405f85ce010c076867f01ae040c0378183078a0372015c673001e18dc015807d00be01444458727044e0674034867e80bf02c40ce888b0e4e0ff4140873b0cbe01a432e402b8ce600ac44583b700be135a03ec88b07fa017e3e181408057222c03e802b00a20f14393822701ee026404580e5052a017c01b80bf0cfd039608980e48123024c048402b80120ff42288699001e1a243318381049e0f1439384d70cfe0a04185831900d2109c02d809f079a066423f84830a261a9c29782350b4a00aa0a8c19d02a101fe0d3807e81ef06e407b40918122025402f415f91be022406b815e82d3022446f80e1025a0c0a099c0e1025a0a1208ac3c7007a04ea080c1330272017c049809081ff0c841c887db07d100660248035022a040407f83e9047e00640f0800a82cf0a6c4038104823b038408e40fd871603f402f410f826e017a07bc0f704ed0256087809482bf0c143eb81130245056e06b811c827703cc44981330275011e0ec86668033011c1ae8355003207fa0a7c8fb0092013c1618259001603fc1c5414d84a2093c33383e70cc5015e1c080571089040e083810300bd052601b8082824f035c091407b833a028403d411b825e0c1a08cc049023503ee06a80b502f20a1205bc119050d02d606a812680b701a418c817d01f6008405a80b7035a0dac02d4043876e010c42384d70f860ea20a3c279074a048a0a0c043054d04ee3e780f700bd03960728122812b024c07e828680cb02540324115822a191a08dc11b0c8d04e60b3864680930124323404f809e191a053c0a70c8d04de0bb8646826705c4323412f82e6191a096c2910c8d029605286468203040432340fd81fa191a07fc0ff0c8d04ae27082e4824f13e434e412389ee1a7208ec4f50d39044e1f1869c821f0b6434e4107859e1a72081c2cd0d3903de16d869c81cb0b7434e40e1858a1a7206bc2cb0d39035616a869c80f313fc34e40738996051a034c45500e500b6007802c80cf114c03c4053801205d2019c38303e500161d88004805f096c00240239196004e47380d680230e6c18f40038c8e00540fb890501aa002c027869d041e09cc30082d5005e078c1aa810306b2008a000c0010b2a1a9404640018012093c001829d05460a9400086a500661a64465851c8007002434f86988003002434c822f05e60a8c12782a51196147401985750ada15dc2e1856f0c16218c29085390a6a004433380150002000c0cd814d0a2d000e12782a3054a232c28e80330aea15b42bb85c3045e218c17985210a7214d4008856503da000c0518013072d000e29c856503da019c299834303b9000615182a50a3a1514127822f10c60a6c34e85df0b9217d400780010006065c03381d30316075c0c6828d0f5202ec18a83990b62046402984f900d2122419c406783d2079c243853280670714033836304bd004612783dd0ffe103c24084b708ea11cc23880110ad215ac2d88525006503560d8860305a20b4c3f7812680a70f3c26f853d0a360f7402940c580b20a5402381a303fd0246048869c812706c43234091820e0a3a038c09504cd010e1f0869c806b))) (q (q (ReplayFast.packedGroup 6 0x2740028269049e00fc0ca802a8013001447d80090cc6003c33380d9115e1c8c1238131021d003e33f809d0002123c229842709ba0944007862b0c5e006429f85f9061e0e24229822d03520664039400f8002137400288fb0ab2059c3448247026e0f52004c67f08da001404e8001091e0834134824f001e06540cf8199039222dc00481910432199a00ec195003900ae22c801c8047037c3ce833480330274318862b002715e435485e9103e227a005c2150ddd001e1ef809702a6114c127800f045a06641ef800710160e5c410808f038217f42f985290b061824032400788a6109c2dd85c50b8216fc2f985290bfe17843508006801300042478453084e137413580090c5618bc1ee853f0bf201ca004c001091e114c21384dd04d618ac31786a90a7e17e401a40038026000400a867300620014106800306520c2c058802105020da403a866300aa1a241df800901420f7c3bd87730b7e00942f08019082e002c0a1808280130efc002820d050201d4018800111f604bc17f8009062e0cc42d286e50046199c14982c30292002a011c26b028a12241f683670fc6002a00cc1b7043d004e001832905d611542138001002a19cc01880b106d2123c094848308fe198c04083bf04da004c1ef877b0b7616fc2f985e10d42055c3fb8410802700042478369025211f4002820d11f604bc17f829b0026199c1618049018a08e40054013884e0c2c22a8001091e0da4094847f09061374086826b035618ac35485e904ba00cc0554009877e09b4002800100ea002c0d080e703260ebc09e812a800719fc00c867f078e00f400080150ce600141068009014211b414c80750dfe065417680b108da00f400080150ce600c4002820d00ea000c3dd818f034e0644005879f018217f40778579010a1efc3338243051100263398031000a083447d812f048e19fc01e846d000500160588001002a19cc0028021033a1214009800907a219fc3318031044e18dc470809d099e0072009c19d000a000400a86730162093c004867f0412179c2f885f30af2008c14088850025008e1e8801109ae18dc0bf88d48027000400a867301120f440ce800501620bac30788d50d120ea41f683e50fae0e8c183829b025a1f640094009804602c40008369019e005433980050042067424280550616082444d85ef0bd6124c24685ab0b86178c3068331006605840044023800a19fa010c4590cfd004e05884850002123c25686e709d5002618f85410b3e0fdc41c85bc800b000400a867301da002400080150ce6008400280130c6e198c1ef809702a60d3c10586888027000400a8673004200240ce824f014209942bb80a10b86231c1ef8005002618dc34481530f91008600080b108a6123c1948485033a22b406785630bce0db41b282290be61b943c6821500420c6c3228558803f000424784dd0d7617cc37287370f1a076c275400d82a60f7c04b85490b76177406f839701a209c2004c001002a19cc076802300020024015809d0652067400a8673001a007a015c09d033a000405884850e2215bc2bb85750d761b942a885c30d5e17fc410843501d201b441984c5097500260008015004602c4229819d0ce60274004801f803e24340a686630d12098c0de81050ade1a8c13a401f869e198a004c023013a000400a80b108a611440ce84850e2215bc2bb8575081a1aec37285c30bc61abc2ff81cb003e2084004827f00560fb434483bb06ad00ae015802f09520db427184e909b20adc15c80ca805f208425b8415092612340ae8164805708c425884ab082a052c08840238c6e0ca400080150ce60014006c19d000202c424280cf091e12b42b1836d06ca179c11485c70be61b943c6821510e2008418d83f30ab2003408840218b3e168c2de852109b20fdc414401980020054002867280230f441fe40098b0a1aec127819d0002199c26e82b10e6e0a0c07c80a9039a0abc08b400781b602bc3cb851701d20db4108882e8003001c000802b002200640158007000218dc013800900f2083426b802101ae056c093836101ee09e40a380c2804318dc01380b107be0284331824f00ae1a241dd867f0ef606942e280250af21dac0e8401980f202c40b5866704a20f7c050820d00621c9c33f84590ef61dcc00e85c50b8200940ca819f0332157435781d1038e0a040c8852b08fa120c23f81fb01ea0104085401791f6083408d40118002001c106807911f60042007c453084e1c442bb8575081a170c35781cb1042208c04d881b0b65001e003800f000200ac03c828109ae004e0ce814d0026031c1dd8688802701ec33f4007801e000403c80b10026199c003825100f20a0426b8485033a18dc04e82650ade15d435d86af002e1dfc09183610cfe0fb4331806303d61a2200bc29b01ae198c059862900ed001e0008079001e0a04097838d11d606dc003830502460e8c0e1813f01d6029c052800a800f0004018810702061f5c01b81e5000e029c069401186020c1c09b8102801f06740078001002202c445685f10af201c431b401381c204b408e812306060c0409a85ae8023002434c80790542199c09981790239003e007802b016222b42f785c31142003c000802b0062198c127812f08a6109c45685ef0b5612140ce867f06d20c2c02d83350d1200941df80f301160932007c00100f2) (ReplayFast.packedGroup 3 0x84185836900160cd4012801d03a1002e04e85ad0026169a004c0b10002001400180150ce6001c31b82810016058c00486890cce0c841dd80ff0476018c35d800d11f603f40a78137049600b2005c11f0cc5002600084dd0502058c158868906420d02003c005000202c400a8673041a000c229848f0c6e0274004815307be006c37b80270d1219fc00383bb0cc61f241ea85fb007606d40e74009800a18dc04e8001091e114c339820d11f60024194830b06d204a4040848308fe003c33180230016199c06c88af048e04dc458400b8002094400c82b50566002a011c02902ba008a007c3690002123c094847d0652)) (q (ReplayFast.packedGroup 2 0x199c0588031041a03b414080170cc601ac33f80a101c6107c2b7801f0d11001e00080150ce6001400388fb01120f441068306800f000400a8673000a00e43338001002a19cc31b88350aee170c04b83d1004e03b426b867f0eee2352001c003000200543398005041a02c400382810c6e053404e80090cfe) (ReplayFast.packedGroup 0 0x3000200543398005000e00441e283d102d6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2262228 : (runProg 6 (evenMask 217) (s2262228,get4 s2262228 0) p2262228).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h42 h44 h58 h59 h60 h62 h64 h84 h92 h122 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3935 u62 62) u126 126)
  have u67 := (R (R Z3936 u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u39 := (R (R Z4128 u62 62) u126 126)
  have u103 := (R (R Z4129 u62 62) u126 126)
  have u50 := (R (R (R Z4156 u62 62) u114 114) u126 126)
  have good : Claims4 f s2262228 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1129,Z2418,Z3809⟩,⟨(R u1 Z398 1),(R Z1469 u30 30),Z2757,Z4113⟩,⟨Z635,(R Z1654 u92 92),Z3298,Z635⟩,⟨Z803,(R u57 (R u42 Z2067 42) 57),Z3578,Z803⟩⟩,⟨⟨(R u65 Z71 65),(R u71 Z1175 71),Z2484,Z3868⟩,⟨(R u42 (R u26 Z459 26) 42),Z1557,(R Z2856 u103 103),(R u42 (R u26 Z459 26) 42)⟩,⟨(R u7 Z707 7),Z1799,Z3328,(R u7 Z707 7)⟩,⟨(R u84 Z891 84),(R (R Z2194 u44 44) u59 59),Z3645,(R u84 Z891 84)⟩⟩,⟨⟨Z247,(R u84 Z1220 84),(R Z2615 u59 59),Z3973⟩,⟨Z523,Z1581,Z2910,Z523⟩,⟨(R u71 Z751 71),Z1870,Z3390,(R u71 Z751 71)⟩,⟨(R u84 Z999 84),(R u124 Z2266 124),Z3712,(R u84 Z999 84)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R u124 Z2681 124),Z4046⟩,⟨Z574,Z1602,Z3211,Z574⟩,⟨Z778,Z1957,Z3505,Z778⟩,⟨Z1054,(R u42 Z2347 42),Z3760,Z1054⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u7 Z1143 7),Z2435,Z3826⟩,⟨(R (R Z436 u89 89) u105 105),(R Z1497 u125 125),Z2806,(R (R Z4145 u62 62) u126 126)⟩,⟨(R Z675 u30 30),Z1712,(R u124 Z3308 124),(R Z675 u30 30)⟩,⟨(R u1 Z817 1),(R u42 Z2122 42),Z3593,(R u1 Z817 1)⟩⟩,⟨⟨Z159,Z1186,(R u57 (R u50 Z2493 50) 57),Z3881⟩,⟨(R (R Z490 u90 90) u106 106),Z1562,Z2865,(R (R Z490 u90 90) u106 106)⟩,⟨(R u7 Z719 7),Z1818,Z3339,(R u7 Z719 7)⟩,⟨Z928,(R (R Z2217 u105 105) u123 123),Z3656,Z928⟩⟩,⟨⟨Z287,(R u84 Z1226 84),(R (R Z2641 u113 113) u123 123),Z3979⟩,⟨Z531,Z1585,(R u57 Z2925 57),Z531⟩,⟨Z764,(R u101 Z1892 101),Z3432,Z764⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z2271 u106 106),Z3718,(R (R u84 Z1018 84) u92 92)⟩⟩,⟨⟨(R u7 Z343 7),Z1341,(R u124 (R u84 Z2691 84) 124),Z4067⟩,⟨Z590,Z1614,(R (R Z3236 u59 59) u64 64),Z590⟩,⟨Z787,Z2028,Z3527,Z787⟩,⟨(R Z1098 u30 30),(R (R Z2376 u106 106) u126 126),Z3776,(R Z1098 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u71 Z1161 71),(R (R Z2456 u44 44) u64 64),Z3830⟩,⟨(R u26 Z446 26),Z1529,Z2813,(R (R Z4151 u62 62) u126 126)⟩,⟨Z682,(R u50 (R u42 Z1732 42) 50),Z3318,Z682⟩,⟨(R u65 Z849 65),(R (R (R u42 Z2140 42) u44 44) u58 58),Z3613,(R u65 Z849 65)⟩⟩,⟨⟨(R u84 Z179 84),Z1198,(R u50 Z2560 50),Z3886⟩,⟨Z499,Z1566,Z2878,Z499⟩,⟨(R u71 Z736 71),(R Z1839 u44 44),Z3353,(R u71 Z736 71)⟩,⟨(R (R Z940 u3 3) u20 20),(R Z2221 u123 123),Z3663,(R (R Z940 u3 3) u20 20)⟩⟩,⟨⟨Z293,(R u57 (R u26 Z1242 26) 57),Z2647,Z4010⟩,⟨(R Z541 u67 67),Z1590,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z541 u67 67)⟩,⟨Z770,(R u37 Z1910 37),Z3437,Z770⟩,⟨(R (R u84 Z1022 84) u92 92),(R u37 Z2291 37),Z3724,(R (R u84 Z1022 84) u92 92)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z1365 u28 28) u59 59),(R u37 Z2712 37),Z4075⟩,⟨(R Z597 u92 92),(R (R Z1631 u28 28) u64 64),Z3247,(R Z597 u92 92)⟩,⟨Z795,(R Z2034 u39 39),Z3564,Z795⟩,⟨Z1107,Z2385,Z3783,Z1107⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u71 Z1169 71),Z2468,Z3841⟩,⟨(R u26 Z454 26),(R (R Z1552 u90 90) u126 126),Z2837,(R (R Z4163 u62 62) u126 126)⟩,⟨Z701,Z1773,Z3323,Z701⟩,⟨(R u50 (R u26 Z873 26) 50),Z2170,Z3618,(R u50 (R u26 Z873 26) 50)⟩⟩,⟨⟨Z185,(R u84 Z1213 84),(R (R u50 Z2566 50) u58 58),Z3959⟩,⟨(R Z514 u3 3),Z1572,(R Z2885 u64 64),(R Z514 u3 3)⟩,⟨(R u71 Z745 71),Z1865,Z3384,(R u71 Z745 71)⟩,⟨(R u84 Z948 84),Z2256,Z3689,(R u84 Z948 84)⟩⟩,⟨⟨(R u71 Z320 71),(R u57 Z1251 57),(R u50 Z2659 50),Z4016⟩,⟨(R Z568 u44 44),Z1595,(R u57 Z3116 57),(R Z568 u44 44)⟩,⟨Z774,(R u101 Z1936 101),Z3449,Z774⟩,⟨(R Z1044 u5 5),Z2329,Z3756,(R Z1044 u5 5)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z1390 u89 89) u92 92) u123 123),(R u101 Z2729 101),Z4107⟩,⟨(R Z621 u5 5),Z1642,(R (R Z3263 u123 123) u125 125),(R Z621 u5 5)⟩,⟨Z799,Z2057,Z3570,Z799⟩,⟨Z1124,(R Z2408 u39 39),Z3789,Z1124⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u7 Z1132 7),Z2427,Z3820⟩,⟨(R u65 Z415 65),(R Z1470 u30 30),(R u50 Z2765 50),Z4140⟩,⟨(R Z647 u69 69),(R Z1655 u92 92),Z3299,(R Z647 u69 69)⟩,⟨Z804,(R u57 (R u42 Z2070 42) 57),Z3579,Z804⟩⟩,⟨⟨Z87,Z1177,Z2486,Z3870⟩,⟨(R u42 (R u26 Z460 26) 42),Z1558,(R Z2858 u103 103),(R u42 (R u26 Z460 26) 42)⟩,⟨(R u7 Z710 7),(R (R (R Z1813 u67 67) u97 97) u103 103),Z3331,(R u7 Z710 7)⟩,⟨(R u84 Z902 84),Z2201,Z3651,(R u84 Z902 84)⟩⟩,⟨⟨(R Z269 u5 5),(R u84 Z1221 84),(R Z2616 u59 59),Z3975⟩,⟨Z525,Z1582,Z2911,Z525⟩,⟨Z758,(R u37 Z1876 37),Z3424,Z758⟩,⟨(R u84 Z1002 84),Z2267,Z3713,(R u84 Z1002 84)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R u26 Z1312 26) u28 28) u58 58),(R u124 (R u84 Z2682 84) 124),(R (R Z4048 u62 62) u126 126)⟩,⟨Z576,Z1603,(R (R Z3232 u59 59) u64 64),Z576⟩,⟨Z780,Z2011,Z3506,Z780⟩,⟨Z1058,(R Z2353 u62 62),Z3762,Z1058⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u7 Z1146 7),Z2437,Z3827⟩,⟨Z440,(R (R Z1498 u89 89) u125 125),Z2807,Z4146⟩,⟨(R Z677 u30 30),(R u50 (R u42 Z1726 42) 50),(R u124 Z3309 124),(R Z677 u30 30)⟩,⟨(R u1 Z823 1),(R u42 Z2124 42),Z3596,(R u1 Z823 1)⟩⟩,⟨⟨(R (R Z162 u3 3) u20 20),Z1191,(R u57 (R u50 Z2497 50) 57),Z3882⟩,⟨(R (R Z491 u90 90) u106 106),Z1563,Z2866,(R (R Z491 u90 90) u106 106)⟩,⟨(R u7 Z722 7),Z1819,Z3341,(R u7 Z722 7)⟩,⟨Z932,(R Z2218 u105 105),Z3658,Z932⟩⟩,⟨⟨Z288,(R u84 Z1227 84),(R (R Z2642 u113 113) u123 123),Z4002⟩,⟨Z535,Z1586,(R u57 Z2926 57),Z535⟩,⟨Z765,(R u101 Z1901 101),Z3433,Z765⟩,⟨(R u84 Z1019 84),(R u37 Z2278 37),Z3719,(R u84 Z1019 84)⟩⟩,⟨⟨(R u71 Z361 71),Z1358,(R u84 Z2692 84),Z4071⟩,⟨(R Z593 u92 92),(R (R Z1627 u28 28) u30 30),(R Z3237 u59 59),(R Z593 u92 92)⟩,⟨Z790,Z2030,Z3530,Z790⟩,⟨(R Z1100 u30 30),(R (R Z2380 u106 106) u126 126),Z3778,(R Z1100 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u71 Z1163 71),(R (R Z2458 u44 44) u64 64),Z3832⟩,⟨(R u42 (R u26 Z450 26) 42),Z1534,Z2815,Z4152⟩,⟨Z690,(R (R (R Z1759 u97 97) u106 106) u114 114),Z3319,Z690⟩,⟨(R (R Z859 u89 89) u113 113),(R (R (R u42 Z2141 42) u44 44) u58 58),Z3614,(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨Z180,Z1202,(R (R u50 Z2562 50) u58 58),Z3952⟩,⟨Z503,Z1568,(R Z2880 u64 64),Z503⟩,⟨(R u71 Z739 71),(R Z1842 u44 44),Z3372,(R u71 Z739 71)⟩,⟨(R u84 Z944 84),(R (R Z2222 u105 105) u123 123),Z3665,(R u84 Z944 84)⟩⟩,⟨⟨(R u7 Z304 7),(R u57 (R u26 Z1244 26) 57),(R u50 Z2648 50),Z4012⟩,⟨(R Z545 u67 67),Z1591,(R u124 (R u122 Z3092 122) 124),(R Z545 u67 67)⟩,⟨Z771,(R u101 Z1932 101),Z3439,Z771⟩,⟨Z1023,(R u101 Z2304 101),Z3742,Z1023⟩⟩,⟨⟨(R u71 Z367 71),Z1384,(R u37 Z2714 37),(R (R Z4077 u62 62) u126 126)⟩,⟨(R Z598 u92 92),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z3258 u123 123) u125 125),(R Z598 u92 92)⟩,⟨Z796,Z2054,Z3566,Z796⟩,⟨Z1109,Z2388,Z3784,Z1109⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u71 Z1171 71),Z2469,Z3854⟩,⟨(R u42 Z455 42),Z1553,Z2839,Z4164⟩,⟨Z702,(R (R (R Z1787 u3 3) u33 33) u39 39),Z3324,Z702⟩,⟨(R u26 Z881 26),Z2188,Z3619,(R u26 Z881 26)⟩⟩,⟨⟨(R u84 Z186 84),(R u84 Z1215 84),(R (R u50 Z2567 50) u58 58),Z3965⟩,⟨(R Z515 u3 3),Z1574,Z2894,(R Z515 u3 3)⟩,⟨(R u71 Z746 71),Z1867,Z3385,(R u71 Z746 71)⟩,⟨(R u84 Z950 84),(R u124 Z2257 124),Z3707,(R u84 Z950 84)⟩⟩,⟨⟨(R u71 Z321 71),(R u57 Z1253 57),(R u124 Z2678 124),Z4034⟩,⟨(R (R Z569 u28 28) u44 44),Z1597,(R u57 Z3117 57),(R (R Z569 u28 28) u44 44)⟩,⟨Z775,(R u101 Z1937 101),Z3456,Z775⟩,⟨(R Z1046 u5 5),(R u42 Z2330 42),Z3757,(R Z1046 u5 5)⟩⟩,⟨⟨Z386,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u101 Z2742 101),Z4109⟩,⟨Z626,Z1647,(R u124 Z3295 124),Z626⟩,⟨Z800,(R Z2059 u103 103),Z3572,Z800⟩,⟨Z1125,Z2411,Z3791,Z1125⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u7 Z1135 7),(R Z2430 u103 103),Z3823⟩,⟨(R u65 Z418 65),(R (R Z1495 u89 89) u125 125),(R u50 Z2766 50),Z4142⟩,⟨(R Z649 u69 69),(R Z1657 u92 92),Z3300,(R Z649 u69 69)⟩,⟨Z811,(R u57 (R u42 Z2074 42) 57),Z3589,Z811⟩⟩,⟨⟨Z141,Z1182,Z2487,Z3875⟩,⟨Z467,Z1559,Z2859,Z467⟩,⟨(R u7 Z713 7),(R (R (R Z1814 u67 67) u97 97) u103 103),Z3333,(R u7 Z713 7)⟩,⟨(R (R Z915 u90 90) u114 114),Z2203,Z3652,(R (R Z915 u90 90) u114 114)⟩⟩,⟨⟨(R Z270 u5 5),Z1222,(R Z2618 u59 59),Z3976⟩,⟨Z526,Z1583,(R u57 Z2923 57),Z526⟩,⟨Z759,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3425,Z759⟩,⟨(R u84 Z1006 84),(R u124 Z2268 124),Z3715,(R u84 Z1006 84)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R u26 Z1313 26) u30 30) u58 58),(R u84 Z2683 84),Z4058⟩,⟨Z577,Z1605,(R (R Z3233 u59 59) u64 64),Z577⟩,⟨Z782,Z2025,Z3519,Z782⟩,⟨Z1076,Z2359,Z3763,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u7 Z1148 7),Z2439,Z3828⟩,⟨(R u26 Z443 26),(R (R Z1499 u89 89) u125 125),Z2808,Z4148⟩,⟨(R Z678 u30 30),(R u50 Z1728 50),Z3310,(R Z678 u30 30)⟩,⟨(R u1 Z830 1),(R u42 Z2135 42),Z3609,(R u1 Z830 1)⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),Z1196,(R u50 Z2544 50),Z3883⟩,⟨Z493,Z1564,Z2869,Z493⟩,⟨(R u7 Z723 7),Z1825,Z3351,(R u7 Z723 7)⟩,⟨Z935,(R (R Z2219 u105 105) u123 123),Z3660,Z935⟩⟩,⟨⟨Z289,Z1228,(R (R Z2644 u113 113) u123 123),Z4005⟩,⟨Z538,Z1588,(R u57 Z2927 57),Z538⟩,⟨Z768,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3434,Z768⟩,⟨(R (R u84 Z1020 84) u92 92),(R u37 Z2281 37),Z3721,(R (R u84 Z1020 84) u92 92)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z1363 u28 28) u59 59),(R u124 (R u84 Z2693 84) 124),Z4072⟩,⟨(R Z595 u92 92),(R (R (R Z1628 u28 28) u30 30) u64 64),Z3245,(R Z595 u92 92)⟩,⟨Z791,Z2031,Z3531,Z791⟩,⟨(R Z1102 u30 30),Z2382,Z3780,(R Z1102 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u71 Z1165 71),(R (R Z2460 u44 44) u64 64),Z3833⟩,⟨(R u26 Z452 26),Z1540,(R Z2829 u39 39),(R (R Z4160 u62 62) u126 126)⟩,⟨Z699,(R (R (R Z1763 u97 97) u106 106) u114 114),Z3321,Z699⟩,⟨Z864,(R (R u42 Z2142 42) u58 58),Z3615,Z864⟩⟩,⟨⟨(R u84 Z181 84),(R u84 Z1209 84),(R (R u50 Z2563 50) u58 58),Z3953⟩,⟨Z509,Z1569,(R Z2881 u64 64),Z509⟩,⟨(R u71 Z740 71),(R Z1844 u44 44),Z3373,(R u71 Z740 71)⟩,⟨(R u84 Z945 84),Z2254,Z3666,(R u84 Z945 84)⟩⟩,⟨⟨(R u7 Z314 7),(R u57 (R u26 Z1245 26) 57),(R u50 Z2650 50),Z4013⟩,⟨Z546,Z1592,(R u124 Z3095 124),Z546⟩,⟨Z772,(R u101 Z1933 101),Z3443,Z772⟩,⟨Z1028,(R u101 Z2311 101),Z3746,Z1028⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z1388 u89 89) u92 92),(R u37 Z2716 37),Z4078⟩,⟨Z605,Z1634,(R (R Z3259 u123 123) u125 125),Z605⟩,⟨Z797,Z2055,Z3568,Z797⟩,⟨Z1112,Z2389,Z3786,Z1112⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u71 Z1172 71),Z2479,Z3861⟩,⟨(R u42 (R u26 Z456 26) 42),Z1554,Z2841,(R (R Z4167 u62 62) u126 126)⟩,⟨Z704,(R (R (R Z1788 u3 3) u33 33) u39 39),Z3325,Z704⟩,⟨(R u50 (R u26 Z882 26) 50),(R (R Z2191 u44 44) u59 59),Z3620,(R u50 (R u26 Z882 26) 50)⟩⟩,⟨⟨(R u84 Z187 84),Z1217,Z2594,Z3968⟩,⟨(R Z519 u3 3),Z1579,Z2905,(R Z519 u3 3)⟩,⟨(R u71 Z748 71),Z1868,Z3386,(R u71 Z748 71)⟩,⟨(R u84 Z952 84),Z2258,Z3708,(R u84 Z952 84)⟩⟩,⟨⟨(R u71 Z330 71),(R u57 Z1254 57),Z2679,Z4038⟩,⟨(R (R Z570 u28 28) u44 44),Z1598,(R u57 Z3118 57),(R (R Z570 u28 28) u44 44)⟩,⟨Z776,(R u101 Z1939 101),Z3458,Z776⟩,⟨(R Z1049 u5 5),(R u42 Z2340 42),Z3758,(R Z1049 u5 5)⟩⟩,⟨⟨Z387,(R (R Z1392 u92 92) u123 123),Z2753,Z4110⟩,⟨Z628,Z1652,(R u124 Z3296 124),Z628⟩,⟨Z801,(R Z2060 u103 103),Z3574,Z801⟩,⟨Z1126,Z2414,Z3792,Z1126⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u7 Z1137 7),(R Z2432 u103 103),Z3825⟩,⟨(R u65 Z424 65),(R (R Z1496 u89 89) u125 125),Z2769,Z4143⟩,⟨Z652,(R Z1658 u92 92),(R u124 Z3307 124),Z652⟩,⟨(R u1 Z814 1),(R u57 Z2076 57),Z3591,(R u1 Z814 1)⟩⟩,⟨⟨Z156,Z1184,(R u57 (R u50 Z2490 50) 57),Z3880⟩,⟨Z477,Z1560,Z2862,Z477⟩,⟨(R u7 Z716 7),(R (R (R Z1817 u67 67) u97 97) u103 103),Z3337,(R u7 Z716 7)⟩,⟨Z917,Z2205,Z3653,Z917⟩⟩,⟨⟨Z285,(R u84 Z1225 84),(R Z2619 u59 59),(R (R Z3978 u62 62) u126 126)⟩,⟨Z529,Z1584,(R u57 Z2924 57),Z529⟩,⟨Z761,(R u101 Z1891 101),Z3427,Z761⟩,⟨(R (R u84 Z1017 84) u92 92),(R u124 Z2269 124),Z3716,(R (R u84 Z1017 84) u92 92)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R u124 Z2690 124),(R (R Z4063 u62 62) u126 126)⟩,⟨Z581,Z1606,(R (R Z3234 u59 59) u64 64),Z581⟩,⟨Z785,Z2026,Z3524,Z785⟩,⟨(R Z1097 u30 30),Z2370,Z3775,(R Z1097 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u7 Z1149 7),Z2450,Z3829⟩,⟨(R u42 Z444 42),Z1528,Z2811,Z4149⟩,⟨Z679,(R u50 (R u42 Z1729 42) 50),(R Z3314 u126 126),Z679⟩,⟨(R u65 Z840 65),(R (R (R u42 Z2138 42) u44 44) u58 58),Z3610,(R u65 Z840 65)⟩⟩,⟨⟨Z178,Z1197,(R u50 Z2557 50),Z3884⟩,⟨Z496,Z1565,Z2875,Z496⟩,⟨(R u7 Z725 7),Z1837,Z3352,(R u7 Z725 7)⟩,⟨(R (R Z938 u3 3) u20 20),(R (R Z2220 u105 105) u123 123),Z3661,(R (R Z938 u3 3) u20 20)⟩⟩,⟨⟨Z290,(R u57 (R u26 Z1239 26) 57),(R Z2645 u123 123),Z4009⟩,⟨(R Z540 u67 67),Z1589,(R u57 Z2928 57),(R Z540 u67 67)⟩,⟨Z769,(R u37 Z1907 37),Z3436,Z769⟩,⟨(R (R u84 Z1021 84) u92 92),(R u37 Z2290 37),Z3722,(R (R u84 Z1021 84) u92 92)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z1364 u28 28) u59 59),(R u37 Z2710 37),Z4074⟩,⟨(R Z596 u92 92),(R (R (R Z1629 u28 28) u30 30) u64 64),Z3246,(R Z596 u92 92)⟩,⟨Z794,(R Z2033 u39 39),Z3563,Z794⟩,⟨Z1103,Z2383,Z3782,Z1103⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u71 Z1167 71),(R (R Z2461 u44 44) u64 64),Z3835⟩,⟨(R u42 Z453 42),(R (R Z1548 u90 90) u126 126),Z2834,Z4161⟩,⟨Z700,Z1765,Z3322,Z700⟩,⟨(R u26 Z869 26),(R (R (R u42 Z2143 42) u44 44) u58 58),Z3616,(R u26 Z869 26)⟩⟩,⟨⟨(R u84 Z184 84),Z1210,(R (R u50 Z2565 50) u58 58),(R (R Z3958 u62 62) u126 126)⟩,⟨Z512,Z1571,(R Z2883 u64 64),Z512⟩,⟨(R u71 Z742 71),Z1853,Z3382,(R u71 Z742 71)⟩,⟨(R u84 Z947 84),(R u124 Z2255 124),Z3670,(R u84 Z947 84)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u57 Z1248 57),Z2653,(R (R Z4015 u62 62) u126 126)⟩,⟨(R Z567 u28 28),Z1594,(R u124 (R (R Z3103 u92 92) u123 123) 124),(R Z567 u28 28)⟩,⟨Z773,(R u101 Z1934 101),Z3445,Z773⟩,⟨Z1030,(R u101 Z2317 101),Z3754,Z1030⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z1389 u89 89) u92 92) u123 123),Z2722,Z4106⟩,⟨Z609,Z1641,(R (R Z3260 u123 123) u125 125),Z609⟩,⟨Z798,Z2056,Z3569,Z798⟩,⟨Z1123,Z2392,Z3787,Z1123⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u71 Z1174 71),Z2482,Z3866⟩,⟨(R u26 Z457 26),Z1556,(R Z2855 u103 103),(R u26 Z457 26)⟩,⟨Z705,(R (R (R Z1791 u3 3) u33 33) u39 39),Z3327,Z705⟩,⟨(R u50 (R u26 Z884 26) 50),(R (R Z2193 u44 44) u59 59),Z3644,(R u50 (R u26 Z884 26) 50)⟩⟩,⟨⟨(R Z189 u67 67),(R u84 Z1219 84),Z2613,Z3972⟩,⟨Z522,Z1580,Z2907,Z522⟩,⟨(R u71 Z749 71),Z1869,Z3388,(R u71 Z749 71)⟩,⟨(R Z969 u67 67),(R u124 Z2259 124),Z3710,(R Z969 u67 67)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R u84 Z2680 84),Z4042⟩,⟨(R (R Z572 u28 28) u44 44),Z1601,(R Z3129 u62 62),(R (R Z572 u28 28) u44 44)⟩,⟨Z777,(R u101 Z1940 101),Z3469,Z777⟩,⟨Z1051,(R u42 Z2342 42),Z3759,Z1051⟩⟩,⟨⟨(R u1 Z389 1),Z1447,(R u50 Z2754 50),(R (R Z4112 u62 62) u126 126)⟩,⟨Z631,(R Z1653 u92 92),(R u124 Z3297 124),Z631⟩,⟨Z802,(R Z2061 u103 103),Z3575,Z802⟩,⟨Z1128,Z2415,Z3801,Z1128⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2262228 ok2262228)
