import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2475657 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13422878792) (lf 57349) (lf 57349)) (lf 95119098552453) (lf 8486466157489704943750) (lf 57731273498665)) (node (node (lf 112710479126669) (lf 123156577386536) (lf 112710479126669) (lf 112710479126669)) (lf 102816082649251) (lf 1827023) (lf 16040960209)) (node (node (lf 117108525670533) (lf 14227767363) (lf 117108525670533) (lf 117108525670533)) (lf 11879653521) (lf 6510288969) (lf 17181958382)) (node (lf 121506572230797) (lf 34638576148511) (lf 105785658223678075989245982) (lf 3277119))) (node (node (node (lf 1409359877) (lf 17046683655) (lf 1409359877) (lf 1409359877)) (lf 30239724199971) (lf 128106595147913) (lf 15638241449)) (node (node (lf 1302663) (lf 125355869110316) (lf 1302663) (lf 1302663)) (lf 95119232770189) (lf 8265082710607389065360) (lf 1153052362329948336)) (node (node (lf 118208171548823) (lf 116561655005256) (lf 118208171548823) (lf 118208171548823)) (lf 491540) (lf 977398781112287384) (lf 3195139)) (node (lf 3468267126628559306774) (lf 292768064666468384) (lf 1843297) (lf 3244369))) (node (node (node (lf 188423) (lf 125354526933016) (lf 188423) (lf 188423)) (lf 8486285992611741450374) (lf 1679555) (lf 59930565189677)) (node (node (lf 10805715085) (lf 16912924726) (lf 10805715085) (lf 10805715085)) (lf 7449468967) (lf 14832836821) (lf 1876181)) (node (node (lf 101715094462613) (lf 15436734566) (lf 101715094462613) (lf 101715094462613)) (lf 106115288719529) (lf 53332555767885) (lf 3244303)) (node (lf 10625612834976808763408) (lf 811075) (lf 9445746396616225063072) (lf 3178861))) (node (node (node (lf 79791760605864921497911300) (lf 15033663584) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 128105521160357) (lf 14027432133) (lf 9298226494919463764140)) (node (node (lf 84672462880915) (lf 13087801408) (lf 84672462880915) (lf 84672462880915)) (lf 11215841098488869093392) (lf 1777753) (lf 8255135803)) (node (node (lf 1269787) (lf 125359358771296) (lf 1269787) (lf 1269787)) (lf 12550750362) (lf 121510330736797) (lf 3211559)) (node (lf 123708011454617) (lf 117111478853765) (lf 61029808365639) (lf 1277959)))) (node (node (node (node (lf 9518817198302440767492) (lf 14227767303) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 774711505958748292) (lf 40136939708425) (lf 7047258185)) (node (node (lf 918828891648401540) (lf 139649252048936) (lf 918828891648401540) (lf 918828891648401540)) (lf 1053937981860438178) (lf 53331750395921) (lf 17248936145)) (node (node (lf 47830433718291) (lf 15033172035) (lf 47830433718291) (lf 47830433718291)) (lf 483379) (lf 123709622509781) (lf 17249067261)) (node (lf 990878240020267148) (lf 69823216672815) (lf 140202833862871) (lf 3211591))) (node (node (node (lf 10000343173) (lf 94568200896536) (lf 10000343173) (lf 10000343173)) (lf 88859811084653856798556166) (lf 7969930299079227113608) (lf 7449976939)) (node (node (lf 1695919) (lf 102266795671606) (lf 1695919) (lf 1695919)) (lf 1062946280693907620) (lf 6107619411) (lf 974947)) (node (node (lf 6715326495144419672198) (lf 126457259802696) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 279253416822489110) (lf 6241869907) (lf 3285391)) (node (lf 10671579287) (lf 141300197695665) (lf 53332555735073) (lf 3293523))) (node (node (node (lf 1237127) (lf 11275567144) (lf 1237127) (lf 1237127)) (lf 57177826205734) (lf 1925327) (lf 16980484331)) (node (node (lf 14027071633) (lf 13087752250) (lf 14027071633) (lf 14027071633)) (lf 11745452199) (lf 52232641372183) (lf 974935)) (node (node (lf 119307817394327) (lf 17047347326) (lf 119307817394327) (lf 119307817394327)) (lf 105565532897448) (lf 139103322218715) (lf 3178773)) (node (lf 123705863954589) (lf 55530505183301) (lf 7181492323) (lf 3162479))) (node (node (node (lf 110511187370117) (lf 17046929534) (lf 110511187370117) (lf 110511187370117)) (lf 8560118005452542083208) (lf 13758931085) (lf 13503516619794991923246)) (node (node (lf 5704425491) (lf 116561118134336) (lf 5704425491) (lf 5704425491)) (lf 11879702701) (lf 48934106603545) (lf 2089087)) (node (node (lf 102815008792731) (lf 126459138850916) (lf 102815008792731) (lf 102815008792731)) (lf 4362575917) (lf 8265136760400524181660) (lf 3195179)) (node (lf 1335331) (lf 8412670172896167502018) (lf 4353900032388126785574) (lf 11543085063)))) (node (node (node (node (lf 1597573) (lf 15033171975) (lf 1597573) (lf 1597573)) (lf 1026915284316102788) (lf 3837319128084159971396) (lf 13282128667113555558440)) (node (node (lf 385055) (lf 11543273516) (lf 385055) (lf 385055)) (lf 59927477723179) (lf 14027432137) (lf 15906709713)) (node (node (lf 47832446984211) (lf 15435874371) (lf 47832446984211) (lf 47832446984211)) (lf 3691405347) (lf 123709622509721) (lf 17249067201)) (node (lf 4228128799) (lf 96114251522628260181950494) (lf 122610245099679) (lf 3162443))) (node (node (node (lf 11074117765) (lf 10201096216) (lf 11074117765) (lf 11074117765)) (lf 127004935774371) (lf 8560262142083443753096) (lf 8255299691)) (node (node (lf 5435957261) (lf 109963377180726) (lf 5435957261) (lf 5435957261)) (lf 1062946280693858444) (lf 51132995624981) (lf 1007699)) (node (node (lf 18143619768341) (lf 14228774996) (lf 18143619768341) (lf 18143619768341)) (lf 531458844581478422) (lf 6376087579) (lf 3178761)) (node (lf 1318945) (lf 140750441873568) (lf 436899747296051232) (lf 3244381))) (node (node (node (lf 22541666164741) (lf 12886179904) (lf 22541666164741) (lf 22541666164741)) (lf 92919941079177) (lf 1053962173398220994) (lf 16980484325)) (node (node (lf 1543675923) (lf 116560715481146) (lf 1543675923) (lf 1543675923)) (lf 1450033) (lf 4353854988144777674774) (lf 8523800631)) (node (node (lf 119309428072601) (lf 126458065109076) (lf 119309428072601) (lf 119309428072601)) (lf 1531963) (lf 139103053766813) (lf 3277079)) (node (lf 88521223381137) (lf 55531042086981) (lf 486445941139456068) (lf 3309935))) (node (node (node (lf 110512261177481) (lf 105564391079976) (lf 110512261177481) (lf 110512261177481)) (lf 32438613270563) (lf 8707854109071898083468) (lf 17114718439)) (node (node (lf 5704425477) (lf 126456722931776) (lf 5704425477) (lf 5704425477)) (lf 106114751766697) (lf 5973401673) (lf 69826438225983)) (node (node (lf 120409073885339) (lf 139653412798566) (lf 120409073885339) (lf 120409073885339)) (lf 35738356244511) (lf 53332690034719) (lf 3244337)) (node (lf 441380254091886627) (lf 1630279) (lf 130857454854310) (lf 12482723847)))) (node (node (node (node (lf 1597587) (lf 15435874311) (lf 1597587) (lf 1597587)) (lf 56627600613411) (lf 3837319128084159954952) (lf 15638257865)) (node (node (lf 1187975) (lf 13892943916) (lf 1187975) (lf 1187975)) (lf 486415151055323148) (lf 15101206729) (lf 17248886961)) (node (node (lf 84023517546408279781031942) (lf 17046683715) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 4094058517) (lf 119311307448473) (lf 141304224555201)) (node (lf 6375596059) (lf 35738356162593) (lf 8265145767599913156766) (lf 3293515))) (node (node (node (lf 13221798021) (lf 13892780056) (lf 13221798021) (lf 13221798021)) (lf 100617059360931) (lf 876623) (lf 15906726059)) (node (node (lf 3288604689) (lf 117659958689846) (lf 3288604689) (lf 3288604689)) (lf 7449485359) (lf 414379549934633028) (lf 679987)) (node (node (lf 396334361072549908) (lf 15034081376) (lf 396334361072549908) (lf 396334361072549908)) (lf 12349530262) (lf 14967070875) (lf 3178765)) (node (lf 35736342700049) (lf 1597507) (lf 9445746397716005191888) (lf 3277151))) (node (node (node (lf 40134926016521) (lf 1278031) (lf 40134926016521) (lf 40134926016521)) (lf 128104447402121) (lf 6241755205) (lf 16980484269)) (node (node (lf 3422740499) (lf 126456320278586) (lf 3422740499) (lf 3422740499)) (lf 35737416605737) (lf 122060287959190) (lf 8523833451)) (node (node (lf 7969822190145161576596) (lf 125358687682646) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 4501284809600976371738) (lf 139103322218701) (lf 3178785)) (node (lf 123705863938193) (lf 117111747322053) (lf 59380608049220) (lf 3219847))) (node (node (node (lf 1207006482650996740) (lf 11274936360) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 129204361732267) (lf 778319) (lf 140203773485231)) (node (node (lf 117108525670547) (lf 13423370312) (lf 117108525670547) (lf 117108525670547)) (lf 12953460909) (lf 53332287332377) (lf 572024230268092478)) (node (lf 981886983952621714) (lf 69823350956087) (lf 69825364451415) (lf 3244349)) (node (lf 93469629776035) (lf 98531217821735768159698950) (lf 130857387475110) (lf 1597447))))) (node (node (node (node (node (lf 155653) (lf 1695751) (lf 155653) (lf 155653)) (lf 125905692598437) (lf 1646665) (lf 7047274569)) (node (node (lf 95118293049477) (lf 125355600674856) (lf 95118293049477) (lf 95118293049477)) (lf 129205167055019) (lf 1958095) (lf 16040960177)) (node (node (lf 954846693886673028) (lf 14228676692) (lf 954846693886673028) (lf 954846693886673028)) (lf 12953460881) (lf 53332287234073) (lf 17181958366)) (node (lf 720662262378037388) (lf 69823216705591) (lf 123710025195735) (lf 3326271))) (node (node (node (lf 4630585349) (lf 17046757502) (lf 4630585349) (lf 4630585349)) (lf 56628540137507) (lf 128107668906181) (lf 128108474212521)) (node (node (lf 1433735) (lf 126455380754476) (lf 1433735) (lf 1433735)) (lf 130303739125925) (lf 5839167571) (lf 1153052362061512880)) (node (node (lf 118209782161559) (lf 117661166649416) (lf 118209782161559) (lf 118209782161559)) (lf 1499191) (lf 1008925627771322520) (lf 3227907)) (node (lf 10805829787) (lf 35738289045536) (lf 53332690051153) (lf 3342673))) (node (node (node (lf 319495) (lf 126454038577176) (lf 319495) (lf 319495)) (lf 8486322024707295297670) (lf 1794253) (lf 59930162339885)) (node (node (lf 14026940557) (lf 139650191573046) (lf 14026940557) (lf 14026940557)) (lf 7449600047) (lf 990910679573102740) (lf 16913301716)) (node (node (lf 119307280507029) (lf 2064463) (lf 119307280507029) (lf 119307280507029)) (lf 106115288719513) (lf 1567305453124927564) (lf 3260687)) (node (lf 10625756950164884619280) (lf 1614019) (lf 6913040483) (lf 3195245))) (node (node (node (lf 84122371432581) (lf 15302099044) (lf 84122371432581) (lf 84122371432581)) (lf 6789194545579406164104) (lf 14832771277) (lf 1957999)) (node (node (lf 1220629) (lf 109964048269376) (lf 1220629) (lf 1220629)) (lf 11215908654132681342992) (lf 53332287348821) (lf 13946306040904549089338)) (node (node (lf 50031738740763) (lf 126458870415456) (lf 50031738740763) (lf 50031738740763)) (lf 4362575931) (lf 139103053717661) (lf 3227943)) (node (lf 123708011454609) (lf 125907571875973) (lf 61029808136231) (lf 1278087)))) (node (node (node (node (lf 1106053) (lf 14228185172) (lf 1106053) (lf 1106053)) (lf 1026915284316102818) (lf 44535120453641) (lf 7047258153)) (node (node (lf 918828892453707908) (lf 100067101294636) (lf 918828892453707908) (lf 918828892453707908)) (lf 1053944579064422562) (lf 53331750363153) (lf 17248936113)) (node (node (lf 30238650343447) (lf 15033983072) (lf 30238650343447) (lf 30238650343447)) (lf 417827) (lf 119311441764553) (lf 141304359002337)) (node (lf 990879889489035404) (lf 69823216672799) (lf 123710025162911) (lf 3227975))) (node (node (node (lf 11074084997) (lf 100065759117336) (lf 11074084997) (lf 11074084997)) (lf 88859811120685952352403462) (lf 8560226109437932765320) (lf 8255283307)) (node (node (lf 927837191354318982) (lf 105565330604086) (lf 927837191354318982) (lf 927837191354318982)) (lf 8707655931444491223180) (lf 5839151123) (lf 974931)) (node (node (lf 7895918115861830975622) (lf 16913072200) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 531458844581576742) (lf 8255152219) (lf 3293443)) (node (lf 14966579355) (lf 141300197695649) (lf 436900847076180048) (lf 3342675))) (node (node (node (lf 1368199) (lf 11544002604) (lf 1368199) (lf 1368199)) (lf 57177356419080) (lf 1794243) (lf 15906726061)) (node (node (lf 14027202705) (lf 109963645616186) (lf 14027202705) (lf 14027202705)) (lf 16040452267) (lf 4353854988144777773126) (lf 974903)) (node (node (lf 119307280507017) (lf 117661971955796) (lf 119307280507017) (lf 119307280507017)) (lf 105565532897432) (lf 123709890977949) (lf 3227925)) (node (lf 106113677910169) (lf 55531042054213) (lf 6913024035) (lf 3211631))) (node (node (node (lf 110512261111941) (lf 94569274638376) (lf 110512261111941) (lf 110512261111941)) (lf 8560118009301034123400) (lf 15906611405) (lf 13503584176538449985582)) (node (node (lf 1677893637) (lf 117660629778496) (lf 1677893637) (lf 1677893637)) (lf 106114751783081) (lf 53332287348809) (lf 69827243663455)) (node (node (lf 120407194837147) (lf 16913301604) (lf 120407194837147) (lf 120407194837147)) (lf 1423172670715281452) (lf 1826911) (lf 3244331)) (node (lf 2886000675) (lf 7822338331541218279556) (lf 4353927054535982366758) (lf 11543830572)))) (node (node (node (node (lf 1204359) (lf 15033491552) (lf 1204359) (lf 1204359)) (lf 1368103) (lf 3246987285079943315464) (lf 15638257893)) (node (node (lf 647199) (lf 13087637548) (lf 647199) (lf 647199)) (lf 59927477755949) (lf 15101206733) (lf 15906709681)) (node (node (lf 47832447049751) (lf 15436636262) (lf 47832447049751) (lf 47832447049751)) (lf 3691405331) (lf 119311441666201) (lf 141304358772929)) (node (lf 6375612447) (lf 1581121) (lf 140202699612319) (lf 3195211))) (node (node (node (lf 13221601413) (lf 13087473688) (lf 13221601413) (lf 13221601413)) (lf 100617059377319) (lf 647245) (lf 7449960491)) (node (node (lf 2214731785) (lf 12214460470) (lf 2214731785) (lf 2214731785)) (lf 1433647) (lf 46734814781461) (lf 1007667)) (node (node (lf 13745439023113) (lf 14362001487) (lf 13745439023113) (lf 13745439023113)) (lf 101717107859607) (lf 4501428942933745877018) (lf 3211529)) (node (lf 35736342749209) (lf 140750441808032) (lf 123710025212113) (lf 3277149))) (node (node (node (lf 40134925950981) (lf 1278019) (lf 40134925950981) (lf 40134925950981)) (lf 128104447402149) (lf 5436448837) (lf 15906676941)) (node (node (lf 3422724115) (lf 117660227125306) (lf 3422724115) (lf 3422724115)) (lf 26941189365801) (lf 122610110881991) (lf 7986798679)) (node (node (lf 119309428007049) (lf 16913170516) (lf 119309428007049) (lf 119309428007049)) (lf 34638710399019) (lf 123709890928845) (lf 3326231)) (node (lf 106113677893785) (lf 55531042021381) (lf 59380608049250) (lf 3342703))) (node (node (node (lf 110512261243017) (lf 11274838056) (lf 110512261243017) (lf 110512261243017)) (lf 10994736874783114616866) (lf 1695823) (lf 16040911023)) (node (node (lf 10182981044251920580612) (lf 16913006656) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 97318390276241) (lf 5973401625) (lf 572024230805094494)) (node (node (lf 120409073901723) (lf 17047715966) (lf 120409073901723) (lf 120409073901723)) (lf 69823350956091) (lf 69825498701911) (lf 3260721)) (node (lf 11208532131) (lf 56630687899719) (lf 1071984270166769830) (lf 12483354682)))) (node (node (node (node (lf 1597603) (lf 15436144742) (lf 1597603) (lf 1597603)) (lf 30239724216359) (lf 128106595147973) (lf 15638257833)) (node (node (lf 1302673) (lf 116559775957036) (lf 1302673) (lf 1302673)) (lf 486421748326440972) (lf 123709085524113) (lf 1153052362330144976)) (node (node (lf 100615582834835) (lf 17047249022) (lf 100615582834835) (lf 100615582834835)) (lf 491570) (lf 123709622395033) (lf 17248821441)) (node (lf 4228112407) (lf 35738221944865) (lf 9371954918371161129118) (lf 3342667))) (node (node (node (lf 7231862348606289805445) (lf 116558433779736) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005875298467) (lf 876635) (lf 16040943787)) (node (node (lf 5436088337) (lf 123157516910646) (lf 5436088337) (lf 5436088337)) (lf 3154468903) (lf 414379549934632980) (lf 549504032302579762)) (node (node (lf 396330512580509704) (lf 15301640271) (lf 396330512580509704) (lf 396330512580509704)) (lf 101167352037526) (lf 122060556427418) (lf 3244301)) (node (lf 53328528744465) (lf 565315) (lf 9445746397716005191840) (lf 3318163))) (node (node (node (lf 40134926082057) (lf 1695900) (lf 40134926082057) (lf 40134926082057)) (lf 101716705222821) (lf 7315497029) (lf 15906480301)) (node (node (lf 10134659219) (lf 16912957498) (lf 10134659219) (lf 10134659219)) (lf 26941055115281) (lf 118761685827734) (lf 8523833435)) (node (node (lf 7969822186296669536392) (lf 126458199326806) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1532074) (lf 123709890863261) (lf 3211553)) (node (lf 123708011454621) (lf 125907840344261) (lf 15638241445) (lf 3277179))) (node (node (node (lf 86321394720901) (lf 13892911144) (lf 86321394720901) (lf 86321394720901)) (lf 102815948431523) (lf 909391) (lf 140203773452463)) (node (node (lf 86321931657349) (lf 1695811) (lf 86321931657349) (lf 86321931657349)) (lf 11879686289) (lf 5973385289) (lf 572022031244836926)) (node (lf 88521223397517) (lf 69823350956079) (lf 69825364418591) (lf 3277117)) (node (lf 95119098552483) (lf 127008023060679) (lf 1908841) (lf 1105987))))) (node (node (node (node (node (lf 286725) (lf 1105999) (lf 286725) (lf 286725)) (lf 125905424130181) (lf 44535120453701) (lf 7047274537)) (node (node (lf 112710479093893) (lf 126455112319016) (lf 112710479093893) (lf 112710479093893)) (lf 129205167022243) (lf 1712209) (lf 17248936169)) (node (node (lf 1237015) (lf 14362001475) (lf 1237015) (lf 1237015)) (lf 7084346957107568115856) (lf 6510288921) (lf 140754603065566)) (node (lf 990879889489084564) (lf 69823216705583) (lf 140202833862875) (lf 3350935))) (node (node (node (lf 1409392645) (lf 10470227992) (lf 1409392645) (lf 1409392645)) (lf 56628540203047) (lf 128107668971721) (lf 15638012073)) (node (node (lf 1433759) (lf 16912842796) (lf 1433759) (lf 1433759)) (lf 130304007577741) (lf 6107603027) (lf 1153051262549885104)) (node (node (lf 118209782145171) (lf 123158724870216) (lf 118209782145171) (lf 118209782145171)) (lf 34638307680279) (lf 1794139) (lf 3252619)) (node (lf 10805829783) (lf 35738154827808) (lf 53332690051105) (lf 3227987))) (node (node (node (lf 581639) (lf 16912678936) (lf 581639) (lf 581639)) (lf 1384489) (lf 1925325) (lf 1639370194860736556)) (node (node (lf 10805715081) (lf 105565599039546) (lf 10805715081) (lf 10805715081)) (lf 11879702695) (lf 1761367) (lf 1040503)) (node (node (lf 88520954929289) (lf 2064591) (lf 88520954929289) (lf 88520954929289)) (lf 101717107875993) (lf 1567303803656110156) (lf 3293455)) (node (lf 88521357631641) (lf 1630403) (lf 7181475939) (lf 3244397))) (node (node (node (lf 92918464454789) (lf 15436316774) (lf 92918464454789) (lf 92918464454789)) (lf 8560118009301034123428) (lf 14832738501) (lf 69826438324327)) (node (node (lf 1677893651) (lf 12885549120) (lf 1677893651) (lf 1677893651)) (lf 97318524526761) (lf 48934106603593) (lf 16980484317)) (node (node (lf 1270046982769172498) (lf 16913268832) (lf 1270046982769172498) (lf 1270046982769172498)) (lf 35738222026797) (lf 139103053652125) (lf 3260711)) (node (lf 8265006124671624773776) (lf 117111747289221) (lf 4353927054535982596166) (lf 11274616839)))) (node (node (node (node (lf 1204357) (lf 14362001415) (lf 1204357) (lf 1204357)) (lf 1026913085091496068) (lf 57729796874309) (lf 57731139051561)) (node (node (lf 253969) (lf 102266124582956) (lf 253969) (lf 253969)) (lf 1417261) (lf 12396576851988690042896) (lf 16040730801)) (node (node (lf 47830836387863) (lf 15301640259) (lf 47830836387863) (lf 47830836387863)) (lf 417811) (lf 119311441764505) (lf 141304359002305)) (node (lf 2214846491) (lf 96111964126363120197550110) (lf 140202833862815) (lf 3260743))) (node (node (node (lf 13221568645) (lf 102264782405656) (lf 13221568645) (lf 13221568645)) (lf 96218610196643) (lf 8560262138234951729288) (lf 7315742763)) (node (node (lf 1187857) (lf 12214362166) (lf 1187857) (lf 1187857)) (lf 1062946280693907596) (lf 102157552558725185994768402) (lf 974899)) (node (node (lf 7896026205551422750854) (lf 139651399532616) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 531458844581576726) (lf 6376087635) (lf 3326211)) (node (lf 14966579351) (lf 106115221553312) (lf 436900847076180000) (lf 3178845))) (node (node (node (lf 1630343) (lf 12215091254) (lf 1630343) (lf 1630343)) (lf 468400752277372936) (lf 1925315) (lf 130307900350637)) (node (node (lf 7674638256168252833928) (lf 12482895930) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040452263) (lf 4353854988144777773078) (lf 8523800679)) (node (node (lf 119309428007063) (lf 123159530176596) (lf 119309428007063) (lf 119309428007063)) (lf 101717040758936) (lf 139103053766869) (lf 3211543)) (node (lf 123705863954585) (lf 46734143692805) (lf 1876069) (lf 3244399))) (node (node (node (lf 92919001391241) (lf 100066832859176) (lf 92919001391241) (lf 92919001391241)) (lf 8560118009301034107016) (lf 14832738445) (lf 16040943847)) (node (node (lf 46730922074117) (lf 123158187999296) (lf 46730922074117) (lf 46730922074117)) (lf 11879702697) (lf 6510288983) (lf 69827243663423)) (node (node (lf 102814874558611) (lf 139653278580836) (lf 102814874558611) (lf 102814874558611)) (lf 35738356244535) (lf 53332690034775) (lf 3309867)) (node (lf 3422871587) (lf 8412634141899923931268) (lf 131407143297191) (lf 12214255623)))) (node (node (node (node (lf 1335431) (lf 15301640199) (lf 1335431) (lf 1335431)) (lf 25841275035683) (lf 3837319124235667931144) (lf 128108608659657)) (node (node (lf 647215) (lf 109962706092076) (lf 647215) (lf 647215)) (lf 270242368941539340) (lf 123709085556881) (lf 15906513073)) (node (node (lf 84022336846697872777953286) (lf 2064451) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3959840803) (lf 123709622493385) (lf 17249050849)) (node (lf 2080595991) (lf 35738356260913) (lf 140202699579551) (lf 3244363))) (node (node (node (lf 11074183301) (lf 109961363914776) (lf 11074183301) (lf 11074183301)) (lf 127005338443943) (lf 876621) (lf 4501501009324950700074)) (node (node (lf 3288473609) (lf 13893025846) (lf 3288473609) (lf 3288473609)) (lf 3288719399) (lf 48933972254741) (lf 811091)) (node (node (lf 18143619768329) (lf 14362992726) (lf 18143619768329) (lf 18143619768329)) (lf 101167352037526) (lf 14967087323) (lf 3227913)) (node (lf 53328528793625) (lf 1153027619828400288) (lf 123710025179297) (lf 3342685))) (node (node (node (lf 22541666230281) (lf 1597596) (lf 22541666230281) (lf 22541666230281)) (lf 101716168335497) (lf 6241787981) (lf 15906676909)) (node (node (lf 5570207763) (lf 123157785346106) (lf 5570207763) (lf 5570207763)) (lf 35737416622125) (lf 122060287959238) (lf 7986798647)) (node (node (lf 6789122479188201341064) (lf 139652204838996) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 67624059232299) (lf 139103322218709) (lf 3195163)) (node (lf 123705863938201) (lf 97926090784102505085681668) (lf 57181383442500) (lf 3252619))) (node (node (node (lf 6198790635083801870468) (lf 13087604776) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 10994736881380318601250) (lf 663631) (lf 17114718383)) (node (node (lf 86321931657363) (lf 139650862661696) (lf 86321931657363) (lf 86321931657363)) (lf 11879686313) (lf 53332287332425) (lf 572024230805094462)) (node (lf 120409073868947) (lf 35738356211759) (lf 53332690001951) (lf 3309873)) (node (lf 11476967587) (lf 98530627489893313900199942) (lf 127558852591782) (lf 12885426183)))) (node (node (node (node (lf 873787397950718084) (lf 2064391) (lf 873787397950718084) (lf 873787397950718084)) (lf 56628003282983) (lf 119311039013063) (lf 128108608430249)) (node (node (lf 1433745) (lf 117659287601196) (lf 1433745) (lf 1433745)) (lf 97318390292645) (lf 14027399313) (lf 1153052362330144944)) (node (node (lf 118207768879251) (lf 13422420040) (lf 118207768879251) (lf 118207768879251)) (lf 4026941460) (lf 1008925627905638600) (lf 3162371)) (node (lf 6375596055) (lf 35738289143856) (lf 9371954918370892693662) (lf 3178833))) (node (node (node (lf 1105927) (lf 117657945423896) (lf 1105927) (lf 1105927)) (lf 127005875364007) (lf 12175328519692063703106) (lf 130857723322538)) (node (node (lf 5436219409) (lf 125356540198966) (lf 5436219409) (lf 5436219409)) (lf 4228243499) (lf 396363501956268052) (lf 2072805)) (node (node (lf 396334361072549896) (lf 15302516836) (lf 396334361072549896) (lf 396334361072549896)) (lf 101167352037526) (lf 1810525) (lf 3162383)) (node (lf 53330676293657) (lf 581699) (lf 9445746397716005126304) (lf 3342687))) (node (node (node (lf 79790579942186610048679940) (lf 14228357204) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 97318121808009) (lf 7315628109) (lf 130307497500845)) (node (node (lf 10403094675) (lf 139650460008506) (lf 10403094675) (lf 10403094675)) (lf 35737416605713) (lf 999917878962077846) (lf 8523833403)) (node (node (lf 7969822190145161576584) (lf 16913186902) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1532058) (lf 139103322218653) (lf 3244321)) (node (lf 106113677861009) (lf 112713432342661) (lf 1062977070777794724) (lf 10200743943))) (node (node (node (lf 95117487743109) (lf 116559507521576) (lf 95117487743109) (lf 95117487743109)) (lf 129204227498147) (lf 1712335) (lf 9372022478413690945710)) (node (node (lf 117108525703317) (lf 1597519) (lf 117108525703317) (lf 117108525703317)) (lf 106114751733905) (lf 48933972287513) (lf 4686022498755334094910)) (node (lf 121506840682651) (lf 69823350956063) (lf 105784551419033653416149022) (lf 3309885)) (node (lf 125905424130211) (lf 7896134315035445444742) (lf 7047274597) (lf 1597575))))) (node (node (node (node (node (lf 286739) (lf 1695879) (lf 286739) (lf 286739)) (lf 125905692565637) (lf 57729259987013) (lf 57731273269289)) (node (node (lf 112711552966797) (lf 16912810024) (lf 112711552966797) (lf 112711552966797)) (lf 837765199746654370) (lf 53331750395977) (lf 16040927441)) (node (node (lf 30238247673875) (lf 14362894422) (lf 30238247673875) (lf 30238247673875)) (lf 450611) (lf 5973286937) (lf 17114710238)) (node (lf 990879889489084556) (lf 69823216705567) (lf 123710025195679) (lf 3178821))) (node (node (node (lf 4630683653) (lf 92369177608216) (lf 4630683653) (lf 4630683653)) (lf 88858040197222780681601030) (lf 8560262142083443769540) (lf 1925227)) (node (node (lf 1695903) (lf 139649520484396) (lf 1695903) (lf 1695903)) (lf 792728653582860428) (lf 5704933395) (lf 1007735)) (node (node (lf 118209782210711) (lf 125357748158536) (lf 118209782210711) (lf 118209782210711)) (lf 34638307581975) (lf 6376104027) (lf 3260675)) (node (lf 14966595743) (lf 106115288670369) (lf 53332689952801) (lf 3277139))) (node (node (node (lf 1122439) (lf 139648178307096) (lf 1122439) (lf 1122439)) (lf 26391030841352) (lf 1794255) (lf 15906726117)) (node (node (lf 11879587985) (lf 12482797626) (lf 11879587985) (lf 11879587985)) (lf 16040468655) (lf 47834326425623) (lf 974951)) (node (node (lf 101715631349911) (lf 17046683727) (lf 101715631349911) (lf 101715631349911)) (lf 106115288604825) (lf 123709890978005) (lf 3326223)) (node (lf 106113677910173) (lf 1613893) (lf 6778806307) (lf 3309933))) (node (node (node (lf 92919001325701) (lf 2064540) (lf 92919001325701) (lf 92919001325701)) (lf 8560081976655523119240) (lf 15906480325) (lf 69826438291503)) (node (node (lf 46730922074131) (lf 13893107776) (lf 46730922074131) (lf 46730922074131)) (lf 106114751783085) (lf 5973401685) (lf 140754468831452)) (node (node (lf 1270064574955216914) (lf 139653010145376) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 4094124077) (lf 9298167940976811344076) (lf 3309863)) (node (lf 8265006124671624741008) (lf 125907840311429) (lf 4353927054535982596134) (lf 11275395112)))) (node (node (node (node (lf 1335429) (lf 14362402902) (lf 1335429) (lf 1335429)) (lf 1026915284114751620) (lf 44535120437257) (lf 7047028777)) (node (node (lf 647185) (lf 105564659515436) (lf 647185) (lf 647185)) (lf 33538393350187) (lf 123709085556937) (lf 17248919785)) (node (node (lf 47832447000599) (lf 15302418532) (lf 47832447000599) (lf 47832447000599)) (lf 3959873587) (lf 123709622509769) (lf 17249067233)) (node (lf 2214846487) (lf 96114251527134608856825886) (lf 140202699612375) (lf 3342663))) (node (node (node (lf 10000375941) (lf 105563317338136) (lf 10000375941) (lf 10000375941)) (lf 100616656707747) (lf 8560262142083443769480) (lf 7449960547)) (node (node (lf 2214731789) (lf 13087719478) (lf 2214731789) (lf 2214731789)) (lf 1062944631225090188) (lf 1744981) (lf 1007715)) (node (node (lf 1253401) (lf 14227767375) (lf 1253401) (lf 1253401)) (lf 531454995955236886) (lf 8255168603) (lf 3350935)) (node (lf 999887088878043286) (lf 140750441873584) (lf 436900846807679008) (lf 3195229))) (node (node (node (lf 1122313) (lf 12483526714) (lf 1122313) (lf 1122313)) (lf 57177826205704) (lf 1925339) (lf 139104127639725)) (node (node (lf 1204243) (lf 13893058618) (lf 1204243) (lf 1204243)) (lf 1071953480082866342) (lf 4353827965996922093590) (lf 8523800663)) (node (node (lf 119309428007061) (lf 125358553464916) (lf 119309428007061) (lf 119309428007061)) (lf 105565532782744) (lf 121510733455517) (lf 3227927)) (node (lf 123708011454623) (lf 55530236715013) (lf 59930162520133) (lf 3285391))) (node (node (node (lf 110511187435657) (lf 102265856147496) (lf 110511187435657) (lf 110511187435657)) (lf 1400875) (lf 15906480269) (lf 17114718443)) (node (node (lf 5704458261) (lf 125357211287616) (lf 5704458261) (lf 5704458261)) (lf 12953460911) (lf 53332287348761) (lf 69827243532351)) (node (node (lf 120407060603027) (lf 16913317990) (lf 120407060603027) (lf 120407060603027)) (lf 35738356244527) (lf 69825498701915) (lf 3178801)) (node (lf 3422904355) (lf 8412670172895966150788) (lf 130857454854342) (lf 12214919222)))) (node (node (node (node (lf 1335443) (lf 15301927012) (lf 1335443) (lf 1335443)) (lf 30239321546787) (lf 3837319128084159971336) (lf 128108608659625)) (node (node (lf 9961593105864873607174) (lf 11543371820) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 486421748326441002) (lf 14027432081) (lf 17248886993)) (node (node (lf 84023517438318590189256710) (lf 2064579) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3959840787) (lf 123709622493337) (lf 17249050817)) (node (lf 4228112411) (lf 35738356260897) (lf 9371954918371161194702) (lf 3260747))) (node (node (node (lf 13221666949) (lf 10201194520) (lf 13221666949) (lf 13221666949)) (lf 127005875314855) (lf 745551) (lf 16040960235)) (node (node (lf 5435957257) (lf 116560447045686) (lf 5435957257) (lf 5435957257)) (lf 4228259887) (lf 51132995510293) (lf 811059)) (node (node (lf 18143619751945) (lf 15033172047) (lf 18143619751945) (lf 18143619751945)) (lf 12349530278) (lf 14832853147) (lf 3326217)) (node (lf 53330676293663) (lf 1153027619828400288) (lf 141302345441489) (lf 3211615))) (node (node (node (lf 40133852274697) (lf 13423050824) (lf 40133852274697) (lf 40133852274697)) (lf 128105521160359) (lf 7315529805) (lf 16980484301)) (node (node (lf 1812127763) (lf 125356808634426) (lf 1812127763) (lf 1812127763)) (lf 35737416622121) (lf 999917878962077846) (lf 7986667575)) (node (node (lf 7969714099905612644488) (lf 123159664394326) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4501284810151336230938) (lf 123709890928797) (lf 3244315)) (node (lf 106113677893777) (lf 97926681079912863791333380) (lf 59380406698052) (lf 3187075))) (node (node (node (lf 1155085) (lf 109962437656616) (lf 1155085) (lf 1155085)) (lf 102816082665643) (lf 647239) (lf 140203773485287)) (node (node (lf 117108257235091) (lf 13422362691) (lf 117108257235091) (lf 117108257235091)) (lf 106114751766673) (lf 6510288981) (lf 572024230804963390)) (node (lf 981871590655615122) (lf 35738356211743) (lf 69825498701855) (lf 3326257)) (node (lf 11476983971) (lf 98531217785703672605851654) (lf 1071984270166769830) (lf 12886007872)))) (node (node (node (node (lf 1089541) (lf 2064519) (lf 1089541) (lf 1089541)) (lf 56628540153895) (lf 128107668906183) (lf 15638241481)) (node (node (lf 1695889) (lf 123156845821996) (lf 1695889) (lf 1695889)) (lf 97318390292621) (lf 15101206673) (lf 1071986469257216176)) (node (node (lf 100615985504407) (lf 13893173320) (lf 100615985504407) (lf 100615985504407)) (lf 409620) (lf 1008925627905638552) (lf 3187075)) (node (lf 6375858207) (lf 35738289143840) (lf 9371950412022486253726) (lf 3211601))) (node (node (node (lf 73735) (lf 123155503644696) (lf 73735) (lf 73735)) (lf 6715398561535624495238) (lf 1695949) (lf 1941613)) (node (node (lf 9731940489) (lf 126456051843126) (lf 9731940489) (lf 9731940489)) (lf 4228243495) (lf 414379549934518292) (lf 2072789)) (node (node (lf 396334361072533512) (lf 15435874383) (lf 396334361072533512) (lf 396334361072533512)) (lf 12282282134) (lf 53332555817045) (lf 3211535)) (node (lf 53330676293649) (lf 680003) (lf 9445746397715736690848) (lf 3228009))) (node (node (node (lf 79791760533807327459983364) (lf 14362574934) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 128104984289445) (lf 7315496973) (lf 139104127393965)) (node (node (lf 10403111059) (lf 12885450816) (lf 10403111059) (lf 10403111059)) (lf 35737416572945) (lf 122060220711062) (lf 8255266875)) (node (node (lf 7969822190145161560200) (lf 139652339056726) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12550750362) (lf 139103053717709) (lf 3277089)) (node (lf 123705863905425) (lf 125908377215173) (lf 1892455) (lf 10201653272))) (node (node (node (lf 95118293082253) (lf 117659019165736) (lf 95118293082253) (lf 95118293082253)) (lf 129205167038635) (lf 1695943) (lf 16040960233)) (node (node (lf 117108257235077) (lf 1695939) (lf 117108257235077) (lf 117108257235077)) (lf 12953460905) (lf 5973385241) (lf 140754603065566)) (node (lf 86322065875085) (lf 34638576148527) (lf 105785658228184424664121374) (lf 3326269)) (node (lf 125905692565667) (lf 8486430125394151096454) (lf 57731273498697) (lf 13422362631))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25d64a584ed1299 0x25de4ab84f11249 0x25dc27685011245 0x133435c832c92ef) (w 0x44c2ba837712f3 0x15442b2845092f7 0x179c35b832a92fb 0x113400e497f843e)) (q (w 0x23441e584b8889b 0x9aa4c0c8cb11ae 0x1c024c1c61b046e 0x72405549858cea) (w 0x1f5c3b7498783b2 0x1dbe04b82e10e7a 0x1cb24c4c347076d 0x215a396c0090e5e))) (q (q (w 0x1e524c5c8cb02e2 0x2421e87230faa 0x215a4c7c3d1131b 0x414196497d92fa) (w 0x264e183831c9323 0x1c8a4cac3090635 0x1cfa391c0090e4a 0x2404b87210fb2)) (q (w 0x265e2e185d28e4b 0x174c31f897d0dcd 0x17f42e1891f11f2 0x26464c884de92fb) (w 0x19c4494866f12f9 0x25f635e89270dfe 0xc6a4ccc07f0561 0xe7a4cdc30906c6)))) (q (q (q (w 0x7d4145499d837a 0xc724cfc2b1055a 0x1b544bf49a18612 0x268e10f832a92ff) (w 0x90a4d2c2f90765 0x1fc06649a783ee 0x25f64be892a9353 0x1cbe04b872f0e8d)) (q (w 0x188449347478f1e 0x179c35b832e9357 0x5a41ae49ad8daa 0x26c63028928935f) (w 0x179a4d9c1df0155 0x15ac37949b5843e 0x26e62b985ac936f 0x1e4a4ddc3790739))) (q (q (w 0x25c21e873f0fb2 0x26fe1c186f6937b 0x1d924e0c1ab02ed 0xbfc35147658f9e) (w 0x26ae4d588769387 0x23b24e2c2ff0d39 0x1fcc00e49c78e16 0x24c405548c99192)) (q (w 0x126421749c99016 0x240e481801c9397 0x27361a382f104c5 0x56a3b4c7d90ed1) (w 0x99a4e7c51901ee 0x223a4e8c2030c46 0x1d524e9c2f505fe 0x17d23aac74d0fb2))))) (q (q (q (q (w 0x128c25e49d587f6 0x11841f749d789ce 0x83a4ecc42f085a 0x276e136826b03e6) (w 0x9aa4eec2eb0155 0xcd24efc2eb0466 0x8cc19a49e1845e 0x2796183831e93c7)) (q (w 0x279e1e183c50859 0x17f42ea49e9803a 0x8b413349eb8b86 0x27b64f588ee845b) (w 0x1e324f7c3fb09b5 0x27c63a8878d8f9e 0x1a924f9c6710e01 0x9a24fac2f50cb2))) (q (q (w 0x80c13649f783fa 0xda445249f985ea 0x27f611980aa93f7 0x27fe13581f304d9) (w 0x2232500c70d0761 0x1702501c36906c6 0x754502c4990a36 0x18b413a4a078aba)) (q (w 0xd6a14dc2950536 0x68c1ae42818502 0x28262b986f68c5b 0x23d2505c1d502ad) (w 0x16243814a0d8706 0xeb2508c70b141f 0xd9c4454a1385fe 0xbfc1db4a159152)))) (q (q (q (w 0x28660b481ae942f 0x10f250dc61d11e1 0x5b40704a1d8f26 0x28861fd84de943f) (w 0x2aa511c27706b5 0x220a512ca23135e 0x146c5054a2793d6 0x28a617282629417)) (q (w 0x28ae36883830659 0x28b60e981d511d9 0x2892517c7151299 0x1acc37b4a3180fe) (w 0x1a9c37c4a338d5a 0x1ae425e46f98df6 0x3bc27e831d0df7 0x105405b8410946b))) (q (q (w 0x28e625184cc946f 0x28ee0d585390b35 0x28f6314862f0ba1 0x28fe05a80b30745) (w 0x1c92520c7d90e41 0xcac08882250446 0x48c4f74a43865a 0x1c7c3c8843c948b)) (q (w 0x31c16380aa8e3f 0xc0c17780aa858f 0x291e11b85f08f23 0x292603483e10859) (w 0x2aa525c2370be9 0x160c26a4a4d85da 0x294633685ee949f 0x19bc529c6490d35)))))) (q (q (q (q (q (w 0x1c743eb874894ab 0x2aa3a4c00901e6 0x1f3c3c04a57818e 0x25c1c887818e86) (w 0x77417e89888723 0x296e29b817694b3 0x82e105800f0421 0x92a108c0ef0641)) (q (w 0x26ea52ec21f0c0e 0x87c12449bb86d2 0x10c1974a5f8c02 0x1b544d14a618082) (w 0xfec30a85f49347 0x2996091833a94c7 0xaba4d9c1cd1365 0xd9c4ca4a6784fe))) (q (q (w 0x29ae35785d294d3 0x4ea536c1050271 0x259a537c05b0a0e 0x87c2f44a718e2a) (w 0x86c1bf832a94e7 0x29de04382b094eb 0x1ca621e87290f2d 0xcda1b2c3650739)) (q (w 0x18943524797845e 0x29ee0a2826294f3 0x62a53ec2ff0d49 0x29fe0e986e708de) (w 0x12f2540c0ef063d 0x21c0c54a8381de 0x2a1e1a28338950b 0x1b1c4b84a898246)))) (q (q (q (w 0x13f402d813e9517 0x2a3e0918338951b 0x2a4627a83cb097d 0x2a4e2ea86b50979) (w 0x13e454ac1bd0271 0x2a661098248952f 0x12e254dc12309b5 0x1e5421e4a9d8946)) (q (w 0x2a7e36588c28f2b 0x2a86187836d1345 0x12ea551c2d9049d 0x8dc19b4aa58946) (w 0x2aa632f8a76954f 0xe92555c087055d 0x170c2f24aad85b2 0x1cfe39f8096955f))) (q (q (w 0x2ac617b82e70155 0xcb2559c3f30bd1 0x12ea55ac10f0dae 0x2ae618f8ab78d72) (w 0x2aee08581070e49 0x17ba55ec6b10975 0x172c4c64abf87f6 0x3bc09f4ac18b92)) (q (w 0x2b1624584169587 0xc72563c307065d 0xcfa564c30906c6 0x1e6c21e4acb8426) (w 0x2b3617883ae8f37 0x17ba567c34113c5 0xfc42654ad18ce2 0x1cd63ea873495a7))))) (q (q (q (q (w 0x17ba56ac1070275 0xf1c25c4ad78c2a 0x2b6e039826a95b3 0xcaa56ec0ef0381) (w 0x1c740044adf856a 0x7440c5471d8fae 0x2b8e5128a3115c3 0x132a570c07f15c1)) (q (w 0x17c2572c4a90ada 0x7e211ac2350ce6 0x9ec1534ae784f6 0x18ec1444ae983f6) (w 0x2bb62b584d895d7 0x2adc18e4aef820a 0x2bc63f980aa956f 0x1bfa579c341142d))) (q (q (w 0x1ab418e4af58ce2 0x2be6227856695ef 0x1a8a57dc4a3099d 0x285a57ec48308fa) (w 0xbf44ee4a17868e 0x2bfe183831a93bb 0x109a4d8c9b110ed 0x2212580c3c3078a)) (q (w 0x26c64d8860f0c06 0xd741d981690f21 0x2c161e384269607 0x26da583c1050679) (w 0x118c21349b78cc6 0x4142664b0988ca 0x2a2e3628a8a9617 0x1142586c53509a9)))) (q (q (q (w 0x1a8c352846b0c6e 0x2c461198336961f 0xec2589c12302b1 0x47c4fe4b158686) (w 0x17724fec339066e 0x177258bc46508d6 0x12cc2ea4b198406 0x8041574b1b8d6a)) (q (w 0x9fc1ad4b1d8106 0x128c27384b8963f 0x137c082832e9643 0x2c961fd84d49647) (w 0x1a82593c04f085d 0xeca594c66f0c96 0x19c43514b2b8362 0xf0c1f74b2d8c32))) (q (q (w 0x2c065808b0e87df 0xcaa587c07f0305 0x12744d44b2f860e 0x23742b988d29353) (w 0x1b2c45c4b3191aa 0x14dc1ae4b338d92 0x13dc2738956966b 0x2ce618389a2966f)) (q (w 0x20fa59dc46b0acd 0x2a7a59ec4f709fe 0x198c2fb4a9f8d8a 0x2cfe26485e88bef) (w 0x25a3a1c7cf0e85 0xe3e1c787818f02 0x4145a0c04f02ad 0x2d1608281589687))))))) (q (q (q (q (q (q (w 0x1c0226ec3fb09b9 0x198c34e4b478cee 0x2d2e32a8b189693 0x1d625a6c6630be1) (w 0x7043acc73d0fae 0x85c0f84b4f812e 0x13ec27b892496a3 0x203c2b584d696a7)) (q (w 0x16ac20284ca96ab 0x1d663ac809696af 0x12e25acc6550bb9 0x3bc55c4b5b9636) (w 0x2d7e077813896bb 0x2d86231846b0d41 0x1c025b1c17d0765 0x233c5784b658cde))) (q (q (w 0x124025833495e3 0x135a5b4c0ab16cf 0x12c19f4b6b8246 0x2d725b7c04916db) (w 0x11b41564b5d89fe 0x49c19c4b7188d6 0x1dcc3e7875e96e7 0x1e4c3ec87ca8ebf)) (q (w 0x26a23b9c43d0cd2 0x9ec1ad479380de 0xbec17480aa9353 0x2dde0b6835c96eb) (w 0x174c5bcc6b7063d 0x2df635b85d296f7 0x17625bfc0ef0639 0x15ac3834b818796)))) (q (q (q (w 0x2e1633185e69707 0x92a5c3c27d0551 0x1c6c1d94b89843e 0x1c8639080089717) (w 0xcba5c6c42b123d 0x1e041c64b8f821e 0x2e4638d8a048f03 0x29060048a410e99)) (q (w 0x1d0c04b4b93822e 0x13325cac7510e87 0x179a5cbc4a3021e 0x1c441da4b998b86) (w 0x28ee2408a3a9737 0xffa575c2cb15d5 0x120c33e43ff878a 0xff61e283fc8cfb))) (q (q (w 0x165a200c3c50801 0x12042ce45978902 0x166624085988b3b 0xfb22cfc4810b3d) (w 0xf0c1f443ed8786 0x166e240859a87d3 0x90a4bacb3712e9 0x12c11f42438096)) (q (w 0x9060258240847f 0x4a24d3c2c9134d 0x12409641298092 0x4ae024812a825b) (w 0x1d2250c47d0941 0xf0c1f54075808e 0xb1e24182c687d7 0x45a11ac61b0469))))) (q (q (q (q (w 0x10408c41178082 0xfd602283f48233 0xfe21fbc04507ed 0xfc02e43f9808a) (w 0x17e01f805e80bb 0xf52030c03f00c1 0x11e42bf43d58776 0x15f623c857c8aff)) (q (w 0x19a22c0c4790b01 0xeec1eb466988f6 0x123623a848c87af 0x12b2335c47b0cd5) (w 0x10c11444ad877e 0x45602081148453 0x8aa113c043044d 0xd044ef422b8086))) (q (q (w 0x27e631089f893bf 0x265a515c30f1455 0x1c2452a4b378bfa 0x299e3278a6694ab) (w 0x2e42524c5191491 0x185c58c4b9183c2 0x29fe2b28a7e9633 0x2e5a561c4ff1585)) (q (w 0x18044cb44e989d2 0x27664f389d8932f 0x2b024f3c4e71549 0x11ec3b94aa58782) (w 0x25ee36b897a8ee7 0x2c0255dc0411575 0xd144fe4ac195fa 0x2c062758b5693fb)))) (q (q (q (w 0x22521c6d31485 0x1cac00447278e4e 0x1cae3a080968013 0x25a39ec73d012d) (w 0x1e6421e40978e8a 0x1d063d384ac887b 0x12b23a2c7ab0959 0x1ea425647998f4a)) (q (w 0x1b8e3ed86e2895b 0x1cf23d2c7d70f91 0x1f643d7473d8fae 0x1ea63ec87c28f4f) (w 0x2872390c7d90e41 0x1f543c547ab8fb2 0x1d2e3ea874a8f17 0x1d8a3a7c7d50e9d))) (q (q (w 0x1f543df47638faa 0x1e663ea87988f5f 0x22393c7cf0e4d 0x1eec04b40098f76) (w 0x10f63dd843c812f 0x1cda256c7bb0959 0x1e143a947378f0a 0x1dde3c287768ea7)) (q (w 0x1e0a3bfc7850efd 0xf0c00e47838f0a 0x1106220801c8787 0x721dcc3b90039) (w 0x112c00e43c5878a 0x1e163fc801c8897 0x723ddc8fd0039 0x23e400e47bf91fe)))))) (q (q (q (q (q (w 0x1f26449801c8f87 0x723e7c8750039 0x243c00e47d59236 0x1f6642a801c8faf) (w 0x723edc9130039 0x238400e47f9920e 0x21d6457801c90ab 0x72419c8330039)) (q (w 0x242c00e4893922e 0x6600c8450803b 0x1142008c01108a1 0x1ff4228401b8036) (w 0xfd61de83f488a3 0xfe21fbc3bd07ed 0x11dc1fa43f9877a 0xfde23b83f687eb))) (q (q (w 0x1efa1fcc47707f1 0x11fc1ff47bf900e 0xff623f83fc87ff 0x269a200c47f0801) (w 0x1fec1dc47fd8096 0xf1602683c48773 0x1eea3c2c03d0f09 0x201c22847bb900a)) (q (w 0x1f0e40087c288a3 0x1f3a3e4c7eb0f91 0x208c3ea47cf8fce 0x1f5e40b87d68fab) (w 0x1f6a3ecc7e30fb1 0x203c3fc47db9036 0x1fe640589028fc7 0x21d2405c7f710a9)))) (q (q (q (w 0x1f7c41948558fde 0x21d640f88929067 0x13a200ec8130039 0x4410644e98dae) (w 0xa9c32586550036 0x1efc0554893855a 0x1fe2457c27704f6 0x9fc00888e18032)) (q (w 0x112a47cc93104f6 0xc1c19648fd82ea 0x240e2e386ba91ff 0x1e6c39487410e5a) (w 0x1aea483c56f0ae6 0x194066490b8b8a 0x23f647e835c921f 0x1b14545823b0fa9))) (q (q (w 0x5ce0b9835c9227 0x245e185830d0e45 0x33248dc17106b9 0x20d24d3c06f093a) (w 0x14ea50ec5050a02 0x24d20bac1750b06 0x14144b34b5789da 0x140449c4b97908e)) (q (w 0x2d5c49c4b9d923e 0x2e7e58f801896af 0xeb25c5c2f91715 0xce25d0c2f1068e) (w 0xeb45588ba3823e 0x8bc0fc4ba58686 0x2da20fcc27b03f6 0x5625b4c2f305ca))))) (q (q (q (q (w 0xcbc082815704aa 0x21cc3924ba78426 0x182c4404ba990f2 0x1b441954bab92c2) (w 0x2ebe10b8aba975b 0x2ec6274856b0e05 0x23825d7c21b175d 0x643ec48e18036)) (q (w 0x644644bb38036 0x2ebc1954bb58036 0xe0c368830f1456 0xd9616c8364976f) (w 0x59e0b38755022d 0x6c3e4475581ae 0x1db41394bb98032 0x1f443344bbb8012))) (q (q (w 0x444054bbd812e 0x12ea5dfc01b0032 0x643eb4bc1894e 0x2ee60088bb89787) (w 0x7c25e2c8990cae 0x2aea138c2710b96 0x2f1e09f813900aa 0x2f2602a81bb027d)) (q (w 0x2f2e2b785771379 0x1b9a5e6c0770315 0x19643734bcf8c7e 0x2ed60088bb497a3) (w 0x18345e9c3cb1525 0x2f5e2e185e897ab 0x2f6636a821f0c02 0x1cac5edc78b07ed)))) (q (q (q (w 0x28263678a0897bb 0x2f7e29f85410f35 0xf2c2ea4be18e5a 0x3a4078898c97c7) (w 0x2f9e36e8a0897cb 0x2fa6093859b09a9 0x6c008801910a9 0x41409d4beb916a)) (q (w 0x1b741b98a0897db 0x123438f879c97df 0xdec1be872a97e3 0x2fd62bb811897e7) (w 0x2fde1f886630bdd 0x4ea5f4cbe909b5 0x2eca5fcc041007e 0x239c5df4bb38022))) (q (q (w 0x84c082833e977f 0x238600888e097f7 0x2ff612482130be1 0x1bda3d1c7530f45) (w 0x14fc25d4387870e 0x1e8c2464bff894a 0x300634187008f47 0x3740b580110205)) (q (w 0xa94558818b030e 0x6c00c87ce81bb 0xdcc37b42a58022 0x30160778ac89807) (w 0x1aea152c87b0549 0xe1a603c5c71636 0x301a604c6dd0aee 0xf0435d4c07862a)))))))) (q (q (q (q (q (q (q (w 0x11e43794c0b877e 0x64c37b4c0d88f6 0x6741c34c0f8322 0x15bc29943878dba) (w 0xc7a608c4a50a7e 0x30560778c138612 0x12ea60bc5730231 0x4e260cc4a50a4e)) (q (w 0x25b260dc1b3033a 0x1c2447a4c1d8d7a 0xdbc1ce4c1f8e2e 0xb44124436f85ae) (w 0xefc1dd84bc9843 0x309625286ba9847 0x150a613c7210ec1 0x128c4eb84bb08b2))) (q (q (w 0x1d0c3d687b90afa 0x150a2becc190e7a 0x12f2614c7290f66 0x16ba615c4bb08b2) (w 0x4fa616c47508f2 0x1c245384c2f80a2 0x271e4e388f494e3 0x30c6386871912cd)) (q (w 0x4f2619c5710b59 0x16b261ac041007e 0xc3c4564c378a7e 0x16c1254c399816) (w 0xd961b983649877 0x30a261ec709108d 0xd8c1ab4c299856 0x38c0c281610612)))) (q (q (q (w 0x1b741b988251592 0x1c5c4174c3d987a 0x237261ecc15187a 0x6e409f4c3f8e12) (w 0x1c8c5f94c4180aa 0x311656582489887 0x245c5198c1b0e55 0x31041d182d7063e)) (q (w 0xc7a60dc13f00a2 0x306c5f98c47922e 0x23540de813f00a2 0x30fc0778c410e2a) (w 0x13fc46688c70fe2 0xe2439f4c1b905a 0x1c5c4624c3f8716 0x2dfa60dcc3d1836))) (q (q (w 0xb441d94c3d8612 0x312e32888a09893 0x2f0a626c6c91471 0x24f432b801b0022) (w 0x313e32b8bbe9787 0x2f0a628c2db049d 0x3bc5bd4bc38ca2 0x18fc35e88d718a7)) (q (w 0x194446b860b0dce 0x195c3734c558dce 0x306c60a8c5498af 0x209406e83b298ab) (w 0x20a4417865f0c9e 0x20e43ef8a691336 0x1af442040dd8dce 0x315406e882c98b3))))) (q (q (q (q (w 0x24c447040dd9836 0xdcc1b1899c91c3 0x2554517871711d2 0x226a60dc8d10e12) (w 0x306c373865914d2 0x37606e88d11076 0x6c008801910e9 0x2b2c1264c1b928a)) (q (w 0x316e041887498ab 0x93262ec71111e5 0x30544224c5f8582 0x318e4a98c6191b6) (w 0x14412740dd81ba 0xa5422f807898cb 0x1caa634c29718cf 0x301446d4c6b8372))) (q (q (w 0xcac5d7832c98db 0x31c610b824898df 0x30f2639cc1511b5 0x2f444358c7586ce) (w 0x301438b887098ef 0x209c4438c77110e 0x31de06e886f10fa 0x1fb263cc5c70ba5)) (q (w 0x6541ac4c7b94c2 0xeec25c4c7d8336 0x4cc1254c7f877e 0x11d423c85aa9903) (w 0x321628389209907 0x321e16f81b90749 0xd623bac77505c5 0xe0c37a43598706)))) (q (q (q (w 0x46608c813c9913 0x2a4a1acc30f06b1 0x8ec2f84c8b87a6 0xe72647c619191b) (w 0x932648c2d706f6 0x162457a4c93864e 0x1e542e38722992b 0x32661098336992f)) (q (w 0x19bc37f4c9b8492 0x327e35a85e8993b 0x3286537818f1519 0xd5a53ac30f14e9) (w 0xae4124418d831a 0x129c35d4ca38582 0xc544814317862e 0x1da43e586689207))) (q (q (w 0xdc40c6839e994b 0x63c0ce85ac831b 0x329e2e285d286e3 0x2b42654c4a70979) (w 0x38c4eb4cab87f6 0x32be044818a995b 0x32c648b8bf30739 0xdfe1c0837f0e55)) (q (w 0x1aea5f3c38317cd 0x4944f74cb38c5e 0x174435a84b8996b 0x32e6166823e996f) (w 0x1b3c2658bf70de5 0x1b3c2b986f297ef 0x32f633185e49977 0x32fe1bc86d10ded)))))) (q (q (q (q (q (w 0x1c02660c21f0499 0x162426a46798cf2 0x29ce36a8a729987 0x181c53986b71345) (w 0xc44189872094e7 0x4340848724998b 0x4363208ca68213 0x10c2653c6b30de9)) (q (w 0x1d1c1fa4cc78932 0x1d1e2f385e5043a 0xfd4664c78b0f29 0x2de65bc85d49997) (w 0xcb2666c3c70851 0x2932667c30706f2 0x7dc1444a4d8602 0x334e4d4887499a3))) (q (q (w 0xb246684cd596ee 0x335e248847099a3 0xe7a66cc751022d 0x33761bb8cdb836e) (w 0x29ca65eccbd0dfd 0x1bc42d74a7387e6 0x2de60778b7899bf 0xe8a670c0ef13c9)) (q (w 0x15cc2d54ce3837a 0x339e1f985e499cb 0x2f9629f854117c9 0x1332674c3f109a1) (w 0x13bc55a8ceb8d72 0x1b6c3794ced821e 0x33c635a85e499df 0x3332679c10509ad)))) (q (q (q (w 0x26f2666c5d5009e 0x36408a4cf58db6 0x33e6519832a99ef 0x8dc45486d106f2) (w 0x128c2654cfb8426 0x33d636c8cf499fb 0x1e639e873900f1 0x4a239cc56b0b5d)) (q (w 0x136c26a81ad01b6 0x340611d833e99ff 0x1d22318c6310d75 0xfdc5724d03804e) (w 0x341e06881149a0b 0x17aa684c91717e5 0xdf44de4d0b8426 0xf2c5bc4d0d86f6))) (q (q (w 0x34460d283389a1f 0xc72689cb7d0635 0x1cac390891701ca 0x3ac48b4d158e7e) (w 0x32f268bc3210636 0x6fc1d24cbd8ad6 0x26f268dc2df1a33 0xe9466e8375037e)) (q (w 0x1b445974d1d873a 0x33141974d1f86f2 0x324e649813c9a43 0x17a408283f109b5) (w 0x6b40944d23865e 0x86c10b87249a4b 0x15fe3db857e8e4b 0x28d23dbc2f50d39))))) (q (q (q (q (w 0xfcc2654a358796 0x34a664f84ca9a4f 0x34ae05b80b30b5d 0x34b62c4870f0dfd) (w 0xb1a697c61315a1 0x34461d883af1a22 0x2622698c5651769 0x1af446b498983a6)) (q (w 0x2afa69ac6091a67 0x22269bca631972 0x34e60c2818308da 0x2aa69dc50b09a9) (w 0x71c1d94d3d838e 0x127411a80aa9a7f 0xeca6a0c8cf0fe6 0x19cc5788d4383ae))) (q (q (w 0xbfc69f8d410d46 0x1c5c2fd8d351196 0x34d646288db109e 0x34ca69fc60b1a65) (w 0x21bc69a88d90bfa 0x236a699c8db1a7e 0xde44544d358d7a 0x17d433182370dea)) (q (w 0x128c46983fb157e 0xbd453b4d3f8d62 0x233c2a88d309a83 0x234c56985f49a63) (w 0x34fc2b5859119f6 0x1c240b588dd0a76 0x1fc3738bb50156 0x1fcc4cf8d31010e)))) (q (q (q (w 0x164617a8659119e 0x2cc43f9c3f119f9 0x17bc38a870911a6 0x1644336869d157e) (w 0x280c427865905ea 0x21bc35f823511a2 0x17f430588cb11b2 0x34cc69a88d70c12)) (q (w 0x21ba2c8c5fb11b6 0x17c446582370c1e 0x237433885fb157e 0x1b1446c88d31152) (w 0x164436386c90d96 0x2b4e33685f08b23 0x34f267dc66d157d 0x1adc2ea4d3383ae))) (q (q (w 0x1c544fa4d358636 0x34f635b831a93eb 0xcda69fc70913e5 0x351e11b8d45868a) (w 0x352615c82b50bcd 0x56a6a5c7630e55 0x260a6a6c15f034a 0x47c0ae4d4f868a)) (q (w 0xfec6614d51868a 0x354e33d87009987 0x355638e878707a9 0x18fc6abc53d0dcd) (w 0x48c28684da9ab3 0xcf608f833c9ab7 0x1aea64bc5c5192d 0x1e543a08d5d8db2))))))) (q (q (q (q (q (q (w 0x35861b5831a9abf 0x12f625e86b50ba1 0x358e18680e5063d 0x359623f848109bd) (w 0x270a0d1c1a314ad 0x1abc3794a578e2e 0xfcc36785730bca 0x216e42d8bb29acf)) (q (w 0x2ece00680170419 0x343a6b4c363073d 0x138c43f4d6b8c1a 0xfba6b6c87d1102) (w 0xa40ae402d805a 0x8ec19d402982b2 0x35c633685f89adf 0x35ce07e85190985))) (q (q (w 0x9b26bac1a90255 0x1cc1364d7780e2 0x35ee31b867c9af3 0x35f624184810dfd) (w 0x30fc39f85770ded 0x12142d54d7f8da2 0x119e23383ee9b03 0x9b26c1c79d0919)) (q (w 0x361e0358d85840a 0x1b341bd86670de9 0x2afc4db84d49b13 0x37c6ba49b787f6) (w 0x362e1b388a49aeb 0xcea6c6c07f030d 0x327c2674d8f846e 0x3646100826c993f)))) (q (q (q (w 0x132a6c9c2f300ca 0x36562b98a090d62 0x2aca6cbc48b0831 0x622559c5ff0b86) (w 0x6fc2d84d9982da 0x49426f4d9b8916 0x2f5e2ff8bd69b3b 0xebc1d882eb1a65)) (q (w 0x36862b286e69b3f 0xff25b9cb730155 0x14f454843fd809a 0x15cc2b78cca9b47) (w 0x8dc30e89d49997 0x137c20f84d893ab 0x33c667884ce883f 0x23f600b800d11f9))) (q (q (w 0x334238817d02ed 0xac14e82a306ba 0x5de03e800d0072 0xa762e185ff0ba5) (w 0x252400d80190fa9 0x36961e785d48547 0x1d226d3c3f31259 0x9fc1b04da98042)) (q (w 0x170c2ff8be286c3 0x4140d881588bff 0x36b61b488a69b57 0x167a6d7c17d06b9) (w 0x7dc1204db18a6a 0x331e28d8cc69b67 0xa8e4a480110545 0x614041816d0fa9))))) (q (q (q (q (w 0x7fc5c34db58316 0xffe02683fe970f 0x2ed2200c04d0801 0x22645dc4bb5919e) (w 0x36de38b8bd09773 0x271a625c6591895 0x186467d49c79862 0x244e4898a9e9863)) (q (w 0x31325e2c6591789 0x1b6c6084c4d89ce 0x33ee3118d869823 0x9c25c3c64d170d) (w 0x185469b4271862a 0x34de32d8d408c2b 0x2ea2522c5131489 0xeec6aa4ba98fca))) (q (q (w 0x35561a08d9e9a83 0x33c2665c4791995 0x11e45e54cf18da6 0x361e36786f29797) (w 0x33b2084c0410211 0x10c3924ced8dae 0x25e636b89788e4b 0x15f26cac6cf1b29)) (q (w 0x11e4483457d88f2 0x11fc24185f2920f 0x23f600988fc9b3f 0x241a665c3bd1995) (w 0x5c429d49079816 0x192c336863c9817 0x5c40c44db984fe 0x196c3258c1a9b77)))) (q (q (q (w 0x2d361098b4c9b7b 0x333a6dfc39514bd 0x87c1974ccf8da2 0x93a6e0c3070daa) (w 0x7ec5734dc38c1a 0x371651989a295cf 0xce23acc7590385 0x1cdc3c74dc78686)) (q (w 0x132c69583f700be 0x191c60d47378ae6 0x16c09e4dc98ca6 0x37363248bea9b97) (w 0x19246e7c91b17d5 0x36bc5814dd18cae 0x1fbc45a8dd10dce 0x34cc4d24daf8e2e))) (q (q (w 0xbe404182ad04f2 0x36842a88beb142a 0x1c5c3f788b50dce 0x196450a4dd19b5e) (w 0x23046d7cdaf1ba2 0x18e631c835a9ba3 0x26526e9c277054d 0x2d744154dd5942a)) (q (w 0x28cc0cb81649baf 0xf443cd856f1822 0x245c25c872d0eae 0xc6c35c83090616) (w 0x230c55b80f101d2 0x22cc3f688ad16ca 0x2fac31387170a7a 0x1af445e85510aca)))))) (q (q (q (q (q (w 0x22ec2b188b709ee 0x21520b2c8c10aba 0x2fac5bb835b050a 0x5946d785510aca) (w 0x269450a41979182 0x230438b8165032e 0x5940e98dd682cb 0x14f44608563116e)) (q (w 0x65e141835a82cb 0x4f2141c0970fa1 0x1bca3abc1bb00aa 0xac250ac6f70586) (w 0x26544544daf8106 0x376632486e69baf 0x375a6edc7171181 0x5940c281691ba2))) (q (q (w 0x1e446ed83b29ba3 0x1fbc45a80891ba2 0x36826e8c1650316 0x374423788c10e2e) (w 0x2c0a237c1650316 0x2c0e3f788b50e2e 0x23026e8c171030d 0x304c4544b039606)) (q (w 0x11be23780e31606 0xeca581c60b16f5 0x1c5c2378dd78606 0xf2c27d84bc88df) (w 0x11bc46044bd8c12 0x37566ea88a888df 0x11bc6eecdb71181 0x195c460446f82ca)))) (q (q (q (w 0x18e60b8863917d6 0x71c3c88ddb075d 0x376e23787ef116a 0x376c1d586e71181) (w 0xd740b2863908de 0x37540b28ddc8757 0x332c2f241658756 0x11be3b0822a8757)) (q (w 0x12ea31cc0ed1915 0x111457c4ccb81de 0x2c00a87c295f3 0x2eb61c18bac9bab) (w 0x6140c480c10111 0x1ad437884ca9bb7 0x13c44d185e90bd6 0x181c10f83f30dae))) (q (q (w 0x377e02c8ac49bbb 0x224a6f0c65d0035 0x6a449c2ad0cb6 0x372a6f1c65f0c9e) (w 0xc1c55a4dcb821e 0xabc3268de09bcb 0x279445f42af83fe 0x37862b084708c9b)) (q (w 0x379e156863f0ba5 0x341a573c23115cd 0x290607880e91482 0x37a663f80e90e41) (w 0xcaa577caef0ded 0x253a6f5c6b70d52 0xcda6f6c87d0c16 0x37be11d8d010282))))) (q (q (q (q (w 0xca26f8c75d0385 0x245a194c3310d5a 0x2102198c32101e2 0x34e26f9c94f01de) (w 0x5400780ab02d2 0x1b645e54df59352 0x76c2ae85bc9bef 0x154400d4df98e32)) (q (w 0xc3c5d64dfb8aca 0x37f62fc8940975b 0x37fe1898107065d 0x380631082ff15f9) (w 0x2cda14bc2d9052d 0x186c6cf4e038c7e 0x17e2702ce031282 0x2502703c47f0906))) (q (q (w 0x18fc7038e09966e 0x37e66fc885a9c0f 0x19645e18cd11c0d 0x381e2238449128a) (w 0x2502705c7091af9 0x38145e14e0d9c06 0x1cfa702c4470892 0x383e3d582d505ba)) (q (w 0x26ea702ce051289 0x8dc57e88b505a2 0x26ee59b89410c36 0x26ec57ece0b1291) (w 0x112421f85cd0cc2 0x3722330c8990c7e 0x1124330893d1786 0x3832330ce05088e)))) (q (q (q (w 0x3804351893d0c36 0x120c33088e705fe 0x1c5c4a2466188fa 0xc3c1ad8bb49377) (w 0x10fc45a83790656 0x252447384470892 0x380411b8e089c03 0x1c244a486c50426)) (q (w 0x111c22489451786 0x19844dd8e070c7e 0x36f2330c87b1c0a 0x38062238dbd8cb2) (w 0x19444a246618cc2 0x367e54c8d9e9c0b 0x226416c8b371282 0x239c49e860b0c7e))) (q (q (w 0x198470284471b7a 0x24f43058d9e9c0f 0x120c35182d11c12 0x367e49e863f08fa) (w 0x367a706c21f1759 0x19847028e071376 0x24d46e588389b3f 0x142428b84e10362)) (q (w 0x11f424085b90b7a 0xc9c204824a9b97 0x15cc50484cd0996 0x372e2aa8dca9c0f) (w 0x381c1098b231269 0x1adc35786b50bf2 0x174c2ec891f173a 0x24e459b89410c32))))))))) (q (q (q (q (q (q (q (q (w 0x17ec23f84810906 0x372c4984b238d96 0x38226e5c93d1702 0x2c8c6e5891f0c32) (w 0x17ec45a8e0b1292 0x356c49a4b23927a 0x10245e588390996 0x92c16982db00b6)) (q (w 0xf242fc82130492 0x4342e985d90d6a 0x11fc2418939173a 0x2e0449888fb1006) (w 0x18646fc891f0d8a 0x35f44a489971282 0x10fc4a28bc51646 0x111c224847d0902))) (q (q (w 0x1a3c2fd86610c7e 0x370a347c93d1b3e 0x1b1457e4b2380b6 0x92410985f895fb) (w 0x120c16c8b371282 0x24f42fd863f08fe 0x1a3c4738e011132 0x19867028d9f0cc2)) (q (w 0x1a3e16883431935 0x11f433084830d42 0x25125cec5fb1376 0x26ec3504d9f8d7e) (w 0x372e6ab8b5c9377 0x239c33089450e2e 0x2e7441c8d9f1262 0x35d419f4b9d91ce)))) (q (q (q (w 0x11fc24089909b3f 0xb442fd82489323 0x380626385e89bf3 0x38160828d651269) (w 0x37e4109821f1bf9 0x120c4a287170d42 0x239c330847f08fa 0x36ba5cecb9d116a)) (q (w 0xbfc4dd4daf8402 0x120c4738b9d10f6 0xca24ddc66108fa 0x6fc3974b9d843e) (w 0x37f648b831a9bf3 0x2bfa703c053049d 0x245c3954e0986d2 0x6fc0db82bf00a6))) (q (q (w 0x2ab41ce8249049e 0x21ec48f831b05b2 0x200c23986210c3e 0x38461b485fb11f6) (w 0x2fcc68cc2dd1a31 0x1e542b786f71c27 0x1c1c0138949122e 0x2df42ea86430c82)) (q (w 0xc6c19086b30d6e 0x120c1b48e11127a 0x23ec40184730902 0x1caa708c9390bf6) (w 0x226270ac05f0e6a 0x26ec4a28afd1c22 0x385e04188ae9c23 0x14f40918b5d1071))))) (q (q (q (q (w 0x1afc37389311aca 0xac270cc6610d32 0x216c70c82a91c2e 0x1124240843f1b3a) (w 0x11fc22380a7013e 0x1efa70bc661100e 0x9ec158808316ee 0x10fc42d86610552)) (q (w 0x341a70cc4470892 0x1e8e1e583d10f46 0x313466581bf036e 0x16ac59089e70946) (w 0x14f449e89310b5a 0x1a6437386bd0d7e 0x24d45ab85731c32 0x2ed419186611c2e))) (q (q (w 0x24e470589491336 0x385e2248447087e 0x24c455c87a31641 0x13342ed86bf127a) (w 0x1bda2edc5ab15fa 0x1ae4358831b072e 0x16b40df81b70bb6 0x24d42b98b5715fa)) (q (w 0x12dc2ea45db9272 0x282451986af063e 0x102c2d747a38ae6 0x62c125891f0362) (w 0x90401a887b0c32 0xa84457821304ae 0x2ddc4d4833f0672 0x216c265810506b6)))) (q (q (q (w 0x1afc49884a3189a 0x27c224843f0a7a 0x201c22380a9014e 0x25242b98afd0bf6) (w 0x6f42ed42a19c16 0x2d5c2b982a10b5a 0x266c5da8323126a 0x10fc49c8e0b1292)) (q (w 0xa8670b8449088e 0x138441c80ef1529 0x2fa408281231262 0x11fc2238d650d7e) (w 0x251470582a11272 0x250430c851c8543 0xd244d1899102b6 0xac4100802b10f6))) (q (q (w 0x26a43df808301f6 0x266c0828bb516ee 0x1c244a48379199e 0xc1c1c986610d32) (w 0x216c70882a1116a 0x11244dd894515fa 0x1c922edc43f088e 0x3a41d183710166)) (q (w 0x333c68f824f01e2 0x35f44a489e506f2 0xb4417a853d10f6 0x120c2ed86a10dce) (w 0x198447d847308fa 0xa8445a85fb128a 0x24c427b89bb1c22 0x176e4a286bf1272)))))) (q (q (q (q (q (w 0x2bf447f8ab51c09 0x1c123dfc839060e 0x120c1bc89490e12 0x176c3df44818902) (w 0x384415088b50902 0x1b9a150c9bb128a 0x10fc42d84818aba 0x198438a84470892)) (q (w 0xe72150c9450542 0xd143cb45db86e6 0x112418282890f7f 0xa2645a80a9013e) (w 0x27c457801f1bf9 0x23ec4038803014e 0xd6c144835b16ee 0x216c1ce837917e6))) (q (q (w 0x112421f83a5037e 0xb444018473088e 0x239c38a869f1272 0x1a6c38489490e2e) (w 0x27e241847d0cc2 0x29e47383691131 0x179a144c21d0499 0x13c5c6443f8d5e)) (q (w 0x27ac12783c70796 0x24f449889410c16 0x21ec35e86bf0bde 0x11fc04f80a705ea) (w 0x1a7c34d871705a2 0x27e330847d0906 0x17bc1a78241066d 0x26a423f80a90906)))) (q (q (q (w 0x1a6c38b869f05ea 0x29c241847d0cc2 0xe941d18379116a 0xb4404f8839037a) (w 0x1c5449c894911ce 0x1a7c34d87170e12 0xa84330847d0906 0x233c1b185da813f)) (q (w 0x252447382d1013e 0x1a7c34d87170e12 0xa84330847d0906 0x29e08d833a813f) (w 0x134204fc09f1289 0x7dc11f40a9820a 0x111e2e381f08543 0x28e2224cd4b0455))) (q (q (w 0x74c1d644738ae6 0x1d4c5ef447d8686 0x120e041818888ff 0x2c1a2edc72d0f1d) (w 0x1dfc1b546618426 0x201e1e58a829007 0x216a41cc3731ad1 0x157e2b1854d0abe)) (q (w 0x219c2b0854f1835 0x158c404487b92a6 0x16b422a85ae9133 0x25bc6dc88a488ab) (w 0x312c32a88a4915f 0x113c2a6887a916b 0x186424c84268a9b 0x239e0628074919f))))) (q (q (q (q (w 0x23ee4b48d6b1251 0x248c4a58d6b12b1 0x24c63568a80923f 0x27c4ee81270669) (w 0x24e60778a96926b 0x177249ec3c70985 0xf9e32e820707ce 0x13624a0c9fb11e5)) (q (w 0x14dc0bc49459476 0x261a4a4c1830316 0x27c0554987813e 0x264604f8a248157) (w 0x28c24d9c09f1365 0x27c3c849bb813e 0x289604f8ae28f23 0x27f2518c09f16e9))) (q (q (w 0x27c5d249fd813e 0x6e04f801a952b 0x2ac2571c09f16d1 0x27c5cf4ab1813e) (w 0x6604f801895fb 0x2932008c09f0021 0x27c6994a4d813e 0x2d5e04f8d54960f)) (q (w 0x68a5b4c09f16e5 0x27c15741a3813e 0x224e04f8892855f 0x27725b9c09f1bc5) (w 0x27c6fa49dd813e 0x27e04f8dfa96eb 0x2e362d885270b01 0x16025cfcd2509a9)))) (q (q (q (w 0x8640f845818f7a 0x2e962cc87028f7b 0x201a5f4c6bd12a5 0x19c42f844fd89fa) (w 0x34ce0cd813c9a4b 0x352e4b3855d10d1 0x35564a6855d10b9 0x22244b68d6b12a9)) (q (w 0x2bde0778af69acb 0x24b2688cd110e01 0x13426d4d659aca 0x1afc4b94d698092) (w 0x25526bec6c51ad7 0x136c0828d7d16be 0x1b244af8a8b07f6 0x259c0de812f172e))) (q (q (w 0x25525afc6c511ea 0x24b402d8ac31ad6 0x23d44b381bd16be 0x24c44aa4b5f8d8a) (w 0x1b14364895f0a16 0x2e5c6b58522972f 0x2d7e362812f16be 0x30c446783d90545)) (q (w 0x143c527850f07f6 0x1b244af8a8b07f6 0x182c5bc4b978d8a 0x233c35e83c712da) (w 0x257c2878a8b07f6 0x25544b986c50d92 0x25ca467c6c5172e 0x35f46b28b978d7a))))))) (q (q (q (q (q (q (w 0x1b144448b5f119e 0x195c248869a919f 0x313e3248c4e96bf 0x130a6b2c36310dd) (w 0x1f0a6f1c3e10202 0xf842614df58036 0x32ae30c8caa9bf7 0x18645684e0592ba)) (q (w 0x233c3648e049c17 0x4f2702c6c712de 0x24ac02d8339020a 0xc6a708c6cb1182) (w 0x38147084e178d5a 0x4bc1a78505037a 0x1afc47986bf12ca 0x34ba702c6bf110e))) (q (q (w 0x2542708c94b07f6 0x233c69f86c71262 0x24c44a94e199c0a 0x1a6a702ce051c32) (w 0x252a70cc6710c32 0x38444a84e1b8d82 0x34bc4ad4e118d82 0x19c44a84e1d87fa)) (q (w 0x1af457a896e9c3f 0x1c3c7088e1d0b12 0x1b1c69f895a95eb 0x1afc70f4e118d92) (w 0x384470fc5890dfe 0x14546614e118d8e 0x38444a9896f12ba 0x330e38786c90d8e)))) (q (q (q (w 0x247a551caa31139 0x1b1c70f86c90d7e 0x34b63388d2c9c23 0x330c708896f12ba) (w 0x3814467870f15ea 0x1f8a57ac6c90d8e 0x161432b80190022 0x323452986ff1c32)) (q (w 0x256c30c86710932 0x1b24363895d1666 0x15744324c8d8e1e 0x126433885b91987) (w 0x233c2c486c70dfe 0x25ba708ce050a1e 0x1b1c6468e111956 0x32364678e050e1e))) (q (q (w 0x25ba48fce1d123d 0x12bc48f86bd1a5a 0x23ea708c6c70d92 0x162470886ff0ce2) (w 0x233c3878c8d123e 0x2bd425786c90d8e 0x1afc49548fb9c0a 0x1b1c6968884923f)) (q (w 0x233c36488fb10fe 0x35f44aa48cf9c0a 0x443ed48fb8d8a 0x27ca57ac0190036) (w 0x1afc4b78c8d8e22 0x381647d86c7119e 0x384600c801b0785 0x233c7028c8d12a1))))) (q (q (q (q (w 0x249a467c8fb0d8e 0x233a47dc60f0c16 0x1af443348cf9262 0x4400d801c9263) (w 0x1b145cb4e058032 0x6400d87e29c3b 0x275454f4e1f8022 0x2a2c46786c912be)) (q (w 0x13f44964e218d8a 0x25b46be89551c42 0x13f636286ab1c3a 0x6240d280c103cd) (w 0x367c1ae46ab830a 0x21ea6bec36311a6 0x23022afc4af0abe 0x1afc4b74d9f8d7e))) (q (q (w 0x256c11b8d7c9c43 0x35f636486c71666 0x388e11b861b1a49 0x1b2c3638d9f1c42) (w 0x1b2469f895c9b3f 0x233c6cf84fc9c4b 0x389e35f88f29b3f 0x19c4467861b148d)) (q (w 0x8dc1a08336948f 0x38ae0b2884c9c53 0x38b636386c912b5 0x1c44717c2ff075d) (w 0x23aa718c8bf0682 0x2faa6bec6c91afa 0x13f2719c5510aca 0xd8c4684e359a7e)))) (q (q (q (w 0xd8c4644e3791d2 0x6f4536833e9c73 0x230447980ef0a0a 0x29b66cf89530d96) (w 0x29b271dc36311b5 0x233c71a88c1046e 0x2aa40084a6d8d96 0x26440b8820105e6)) (q (w 0x2ddc5b7835d0fb6 0x228c46c89a9163e 0x25bc1b4836310ca 0x233c53688f1117e) (w 0x254271ec6cb0d8e 0x367c71e8a6d15ee 0x388c45d4a6d8d8e 0x13f44678a6d12c6))) (q (q (w 0x38aa536c6cb0d8e 0x1b2c4678a6d1c52 0x4c00587da95ef 0x34463868d109b3f) (w 0x1b2c5368af71c61 0x29b646784fd0d8e 0x2bde4288363109d 0x5c406684951835)) (q (w 0xd74041806505e6 0xd8c46d8cd51322 0x261c4a0886711e6 0x162438386770cf6) (w 0x38ec479406590ce 0x35f45b78064892b 0x1b140978e3512e6 0x2faa032ca6d119e)))))) (q (q (q (q (q (w 0x1574240865f1816 0x213444588a90cee 0x16241b483630dfe 0x1c2c3658d7d1156) (w 0x2a7c53688cf025e 0x1b2c460498780ca 0x25ba032c065130e 0x38b453686c71422)) (q (w 0x2552032c0651516 0x19435686bf16fe 0x325471249878d8a 0x261e53689870e16) (w 0x261c508c6c512e5 0x186c33885f2930f 0x261e5238986992b 0x2cca523c4ff1909))) (q (q (w 0x261c54f8a6d1a5a 0x2dfe5bf8950930f 0x29342dc85471581 0x49c38786250932) (w 0x13546b484d907fe 0x38b42c488cf0a12 0x1b2c45f8a6d1516 0x1b1c5bf89870d8e)) (q (w 0x1963568065130e 0x283a093ce291665 0x13f446781270e26 0x38b2093c06514da) (w 0x13f43898127141e 0x1752032ca6d00ca 0x17da093c3cb0c1a 0x49a27ec21307e2)))) (q (q (q (w 0x2b2c12341278d52 0x1aa61a28d8e8bef 0x2aa467c1d102bd 0x1bc467498780de) (w 0x3ec031815e941f 0x2a2e1ff8a9a94db 0x27f24fbc22f13ed 0x32c34e4ac196ce)) (q (w 0x1e4a565c69b0197 0x2b023c9c2fb03a2 0x29344c14ac1868a 0x6400d87d69667) (w 0x7440554b7f8022 0x48403680aa990b 0x20ca696c15902be 0x186c3db4d698032))) (q (q (w 0x35f609080aa8f6f 0x388e0ee81cb0155 0x1a92712c4650acd 0x16540554e298606) (w 0x2cb624e8b2c8b2b 0xc6a718c12712d9 0x1e4c4c84e3586d2 0x24b471fc8a71c7b)) (q (w 0x266c093836911ba 0x1afc4aa88690636 0x208c03288470d5a 0x23d44b986c512da) (w 0x1aa444441278d8a 0x257c54f8123024e 0x1b1403288470d92 0x1af471841279c3a))))) (q (q (q (q (w 0x144c4aa892d1422 0x3d443446a98a1a 0x48c1a1833b1226 0x211c364895f153e) (w 0xa40ac86c500ca 0x257c09381230686 0x1b1403288470d92 0x1b244af86a9153e)) (q (w 0xa63628065108e 0xd0c0148d8f1111 0x257c54f8123024e 0x1b1403288470d92) (w 0x388c11e83348053 0x48c01481270686 0x211c41186c912be 0xa654f86c500ca))) (q (q (w 0x1940148d3f1089 0x1aa635e895c824f 0x18c489c1d102ad 0x10c2244a1181f6) (w 0x2a7e29e8ad88893 0x4256cc6bd11e5 0x34fc0144d8f8aca 0x38c629e85ac9c3b)) (q (w 0x2b82489c0fb1225 0x53c5124e418aca 0x11940bb803a9c87 0x3ec0088ae108c6) (w 0x5a40b880630106 0x2c7c1ae8cd51322 0x2504433881f06b6 0x385c0938e1d092a)))) (q (q (q (w 0x35a2014c029191a 0x3442093c0110036 0x34461a18c8d96ce 0x1c0a6b4c1231b8d) (w 0x266c46945958b2a 0xcfc13b82409c2f 0x23641ad88a31352 0x1ab418d899b06d2)) (q (w 0x22fc03288430246 0xa44788e2d0d96 0x210c0918a870d8e 0x1b1c36588bf00ca) (w 0x48c6e380291c5a 0x1b2c45f80651086 0xa60148e2d0d8e 0x19601580390855))) (q (q (w 0x1ab6092894501c1 0x4940708a3b1b39 0x371e0a883389b3b 0xcfa70ec09f0309) (w 0x15941f44e2d847a 0x1ec722c18b0076 0x26bc0554e4780c6 0x391a725ce2d1c93)) (q (w 0x46c50f4e4783a2 0xc2c0788c429c9b 0x3ec3fc4c4381a6 0x3ec3f14e4f81ea) (w 0x5dc4c84e5181ea 0x2cec44984630562 0x60c0b481710ace 0x393443a80830316)))))))) (q (q (q (q (q (q (q (w 0x3ec43a4e539352 0xb447294e5581ea 0x1bca729c9a91caa 0x17d272bca150ee6) (w 0x147272cc2370c36 0x16b272dc4af151e 0x2d6c5484e5d836e 0x171c5f24a918796)) (q (w 0x17545488bd50b8a 0x2f8c46b4be58796 0xc6c35b83091196 0x26544374e5f91f6) (w 0x398632c82ac932b 0xec1038a9112d5 0x14f429b856708ca 0x392c0418ae10306))) (q (q (w 0x24ac40f88750c1e 0x3082731c4af1282 0x398c4434e658426 0x3934270851d0246) (w 0x32c418d4e63895e 0x159c23180cd05a2 0x1ec0c581830a6e 0x21d4725801f015a)) (q (w 0x245440e8943103e 0x393428e81231cc6 0x14740918d01095e 0x38e44d04cb1895e) (w 0x36e40084e639192 0x62c10585510aca 0x2c725807b1c8e 0x2f92733c6bd095e)))) (q (q (q (w 0xee43c287bb0c16 0x399c3eb87c30f9e 0x48c1dcc6bd16ee 0x137a733c1231a02) (w 0x2d9c1e2844b0b36 0x53c07a80fb1ade 0x371c27089af1cce 0x399e257851d0246)) (q (w 0x23344658be511ad 0xd8c47d88c70fe2 0x3c41904d659aca 0x39ae4cd886e9cd3) (w 0x1384736cd651cbe 0x32c2733ce670d7a 0x48c6e38e5b02a6 0x32c673384af0a3a))) (q (q (w 0x396e0a78d6f1ca9 0x32c4737c99b11b5 0x14740918e671cb6 0x2e5c4b64cb1895e) (w 0x24b43078be5172f 0x24644a388891cb7 0x32c62708cb11042 0xc6c1ce81bf1a11)) (q (w 0x233444682d9155a 0x266c684c8c70fe2 0x2372733ce6b1cd2 0x39ce4538e7194d2) (w 0x15442b28db911c1 0x39d64e4889b15c2 0x39d273bc6491789 0x5347168e798d7e))))) (q (q (q (q (w 0x39e20a6c9af029e 0x393a73cce2d135e 0x35bc73c8e7b81fa 0x39e635f851c9adf) (w 0x5360a68d6f0246 0x940c5889900f1 0xa5c14a807708be 0x38c606835b04de)) (q (w 0x1acc0d881b7037e 0xb6418d83a50642 0x21f2012c3691922 0x940a648998d7e) (w 0x23420a6ccb11132 0x39f635f8d6f9336 0x21fa0a6c14d1962 0x21bc2868e7f97de))) (q (q (w 0x1afc4aa4e8190fa 0x536658814d1d07 0x3a1644e8bef1119 0x232c684860f1c0d) (w 0x14347428a6905b2 0x2222684ce731ade 0x21ea684cd091d02 0x5246e34e07915e)) (q (w 0x21d40418e070316 0xda407e8e4d1352 0x381e2ef895313f6 0x2892739c0830ff1) (w 0x3ca740c0fd103e 0x1db43a580970002 0x62c03b829b0ed6 0x6c40db81bf181a)))) (q (q (q (w 0xc84359830b061a 0x229416c831b074a 0x254c07e84c11d02 0xd440978e071922) (w 0x534658888712e6 0xe5c7188e808003 0x2fbc46d407793f6 0x35bc28680f392ba)) (q (w 0x1d2e4cd88dc8983 0x32c40a680010982 0x53635e88628003 0x1f8442c860f17ca) (w 0x138442b884910a6 0x1dae35f885c8983 0xb5c1d144c18982 0x13023b6c72b17e6))) (q (q (w 0x266c42744c18002 0x426088669963 0x30ac36c87948003 0xe5c6838a0917fe) (w 0x1aea260c4a3036e 0x2824317837d19ee 0x14fc3d586d91976 0x1304703c5ad08aa)) (q (w 0x1e243c7878b0ea6 0x31342658e8787ee 0x225c2b98e898946 0x3a2e1b4889d1122) (w 0x1b6c1fb84531991 0x365459085ab0db2 0x2562746c5731412 0x3a463058e8f8d7a)))))) (q (q (q (q (q (w 0x85439e4e93849e 0x17c39987311bd2 0x2ae4749824901e2 0x3a34748840309c2) (w 0xe6c27084030bbe 0x8561cb81bf036e 0xfdc2658e911945 0x1b6467a87ab0f12)) (q (w 0x169437b86f90d62 0x177c10a85410a7e 0x6fc0db84e10806 0x2bec4064215872e) (w 0x2412748c041008a 0x24ca749c3bd1b2a 0x3a4c10a84771b2a 0x8562708e91072e))) (q (q (w 0x2644009800b0fc5 0x3a5e4d487931d2b 0xcfc19c804b1c85 0x31342d681050a7a) (w 0x144c2708e970ae6 0x144c74582151c87 0xc8c27085df0806 0x2cc47444215825e)) (q (w 0x85446988c7119a 0x100c2ef8323025e 0x8561b184e10a26 0x3a2651187931391) (w 0x854468889b135e 0x8561b483630a32 0x1e2c3a984c11c85 0x313426583f70f1e)))) (q (q (q (w 0x21fc43585730946 0x21e4439887d10de 0x177c191812f042a 0x138428c85130806) (w 0x237210ac36906c6 0xda410a88231c7e 0xc6a10ac00106c6 0xcc6499872b0662)) (q (w 0xcc25eec47717b9 0x15cc67e4331920a 0x390e5ee83311c7f 0x3a4420181b7037e) (w 0xdf47214e999922 0x3a641d2839f05be 0x144c74884030bbe 0xc72721c4e11922))) (q (q (w 0x3a6e683811501b2 0x3a6a66dc37d19b5 0x38fc62683f713e2 0x390c43f89f18ae6) (w 0x100c2ef8323025e 0x390e2708cdb0a26 0x26bc0128e891135 0x1464721887d1ade)) (q (w 0x1cc402f82469c87 0xe44078871d057e 0xe74190830b061a 0x3a2653482d90636) (w 0x3a763a588231c79 0x6fc7448e9f914e 0x100c191812f036e 0x25544a389191042))))) (q (q (q (q (w 0x3a8e4c8874a9d43 0xe9416c88a70f26 0x390c41188891d42 0x8560008519042a) (w 0x1d4c0c584c11c61 0x1e3c3c580831b8e 0x31341fb8875020a 0x39542b98e3f1c9a)) (q (w 0x26a448a894312ba 0x25cc24a895313f6 0x177c2708323025e 0x254c4f8895c9c63) (w 0x854718897319b6 0x100c2ef8323025e 0x138400085190a26 0x171431485d2842b))) (q (q (w 0x1b644318cbb0c16 0x115429f87ab0d7a 0x1e2c3a984c10b5a 0x31341fb87890f1e) (w 0x216442f85731c7e 0x2174434884910a6 0x27c442f44c190ce 0x21a442e89f199b6)) (q (w 0xc8c09782150982 0x144c20185df09c2 0x1eaa000c0010a32 0x8562d684550a7e) (w 0x38c6009800b0039 0x5c40a78e411c09 0x390e1ae8b1f0672 0x12bc28e81231c96)))) (q (q (q (w 0x227c4d48e3112ca 0x21841b188d506d2 0x227c4d48e311c7a 0xd8c1b4886111aa) (w 0x3936519831a9c63 0x93a750c37d0326 0x3a843ac82df00b2 0x2642752c60f1922)) (q (w 0x371c72988131c86 0x2ab441c889f11aa 0x144c4928ea5074a 0x204449b812f0246) (w 0x390e25788131102 0xd6c44f826f0529 0xdcc46a88131322 0x2b416f80af073a))) (q (q (w 0x24dc0978ea10eb2 0x2bea729cc911022 0x2fcc5ee874f1d36 0xe941cf82df06fa) (w 0x14744ab84031ca6 0x177c191812f1c86 0x32442578811126e 0x38c443084e11102)) (q (w 0x1afc4b24e3192ce 0xe7405c87589c87 0x3a8616f8bf29ca7 0x47188e431299) (w 0x38c656c88ee8003 0x237c3fa88e517ca 0x238c2708ea58c1e 0x36418f4ea791da))))))) (q (q (q (q (q (q (w 0x1e3c3a98d07022a 0x38fc62683f7031e 0x100c28988eb0ae6 0x177c191812f1d4e) (w 0x36647688f509c2 0x2f94753c6bd11dd 0x21c475288e29d53 0x3a9600084e111da)) (q (w 0x66c1c683170229 0x32ec5048a150c5e 0x8543a987830db2 0x31341fb87890f1e) (w 0x144c47585731c7e 0x4bc06c8ea50806 0x237c47285df0646 0x23b447a887109c2))) (q (q (w 0x10ec33440d98002 0xc5e3da87d30a8a 0x3641c6ce2711d1 0x183c75440018002) (w 0x1e0e35c831a81b3 0x23dac0d10e91 0x15cc4ae40019a8e 0x254a755c6f91d4b)) (q (w 0x3132239c95d08e6 0x217442f8ead8ae6 0x3ac616482409d5f 0xe72759c33f06b6) (w 0x232275ac36905b2 0x2941204eb79336 0x34224a4c949067e 0x34262898a031cce)))) (q (q (q (w 0x252468480831d6d 0x6124a4c151029e 0x28ec2cd8e678aa2 0x5444a489af09be) (w 0x428983ff1b3a 0x2f944314949829e 0x1f8442c885d10ae 0x28c41584eb790a6)) (q (w 0x3ade35e8eb69d73 0x13844d8850d1292 0xd6a4a4c0010a26 0x18f275dc33f03ee) (w 0x1ac44c04ebd8d16 0x198c37c86f306e6 0x14f4372827d0c7a 0x15ac51d81851c3a))) (q (q (w 0x3aec68486bd09be 0x428983ff0a1a 0x25240a8814f09c2 0x9f475d8cb084fb) (w 0x3acc735427d9292 0x39b24a4c27d0002 0x21f44a48ebb0d7a 0x1384289850d04fa)) (q (w 0x1d3c5f9427d8672 0x31342d68d07037e 0x320c1be857313ce 0x117c60680789293) (w 0xa540df86b301e2 0x2ab418d82970642 0x226a22fc36905b2 0x47594025804a))))) (q (q (q (q (w 0x5b458780aa9303 0x3ad444e4b0f8026 0x261e02389869a13 0x11542d782df17e1) (w 0xb241ad4bf18746 0x6fc3a14e1d866a 0x336c37c839f0cce 0x3b0616e83a49d7f)) (q (w 0x1d443a78e131d7d 0x3afe1b48cdb1d36 0x1d0c61587511a0d 0x199c7454ec399ea) (w 0x6dc0df8ec31922 0x11dc37c8c4d17e2 0x15cc25186d90db6 0x3a4c6848a091b2a))) (q (q (w 0x2602762c0251d22 0x3afc62649819d76 0x2cc446987f111a2 0x3b1e1b288d9119a) (w 0x3b260db81bf1d85 0x1b6c3338c4d17e2 0x1fc446886b10db2 0x282437c88d9119a)) (q (w 0x3a4c70b857317de 0x454313847e9d97 0x2324067816f0032 0x62c0c28083010e) (w 0x2334097814f02a2 0xaa223fc53d118e 0x2dcc5da86e71d7a 0x7dc0438af102d6)))) (q (q (q (w 0x2b840c2823903e6 0xce40a7847f0316 0x252429e8dc7067e 0x234c3f888d1189a) (w 0x3b2c1b9837d1662 0xc8c0978ec71d0a 0x1474201800109c2 0x1fc673f886e88ff)) (q (w 0x11fe13e898108fe 0x2fc416b83f30ee5 0x232623b83a308aa 0x11fa14bc369052d) (w 0x3afc425447f8d7e 0x38fc626847710ca 0x217442f85731d22 0x199c76488c89303))) (q (q (w 0x282437c86d90db6 0x11dc1de84a30ae6 0x2dce4d48eb295e3 0x138419189811962) (w 0x10402284d09303 0x39fe1f98856976b 0x260475ec4af0ed5 0x11fc13e8001025e)) (q (w 0x11fe75d8eb284fb 0x25544968be51839 0x2464410850d0a26 0x44b88605128e) (w 0x2606270827d1112 0x6dc0df821d0721 0x29a475a8aad0492 0x3ace302836905b2)))))) (q (q (q (q (q (w 0xc8c41089471d3e 0x3b262b282a29d3f 0x25c435f8e9f0a39 0x9f44c088890002) (w 0x235213ec27d10d2 0x22044b3836508fe 0xdcc05c839c9303 0x20e41b7818d0eb2)) (q (w 0x63636e830906c6 0xdbe5b98981113d 0x93c4c0c0b30eb1 0x3ad45568c9106fa) (w 0x147274fc36905b2 0xdbc46a47938f26 0x204449b812f031a 0x413e89671102))) (q (q (w 0xdbe756889c84fb 0xdec1ad826f08be 0x117e0128ec506fa 0x117a742cec71d09) (w 0x100c74280251d22 0xc8c09786bf0a3a 0x2342742c4e10002 0xdcc4698b31189a)) (q (w 0x14742018e3d1d96 0x42708323025e 0x1240828e850d7e 0x2262742c27d0246) (w 0x3a1443f8573189a 0x3a1613e8123020a 0x1e4a6c7c5511b1d 0x26a46da87938ac6)))) (q (q (q (w 0x3acc453874b1322 0x20844a3888912e2 0x12400083231d0a 0x9f40a481430246) (w 0x41475e8eae8e97 0x21a413e81230e96 0x1e4c570474b8e96 0x3a7c46a889f1322)) (q (w 0x204449b812f031a 0x218444089630c0a 0x48c0a1874b12ce 0x9f6000827d0092) (w 0x238a3a5c1c50305 0x143428988e91d52 0x1fd446f88e509c2 0x7023c9c8ed10e2))) (q (q (w 0x341c05d874f0eba 0x279c2d685ab06e2 0xf4c25b8c468383 0x23bc08689eb0f2a) (w 0x1fd446f88e50d7a 0x23b429f85410c0a 0x32ec2f086ba8ebb 0x2dcc46286dd0612)) (q (w 0x4140e0875d111e 0xc8c2518c4d1c7e 0x23d42b9887111e2 0x1afc47441c191da) (w 0x1e4c47581c11b6b 0x44788605025e 0x9f613e887109c2 0x31123c9c7510229))))) (q (q (q (q (w 0x48c4528c4585b2 0x2cec7588aaa9d0b 0x2be40b88011067e 0x20c103818b0306) (w 0x371c72a8d9d10ea 0xffc28681231352 0x144c4958be512d6 0x39bc27089151286)) (q (w 0x428989b11d0a 0x254c13e881d04fa 0x2892555c27d0a1a 0x25244d4853d1caa) (w 0x38fc75f8af1114a 0x3cc40f84730ae6 0x4bc4b7895d1286 0x138474884af0646))) (q (q (w 0x15cc2654af992e6 0x2cee1de83bf120a 0x1e0c4de839708a9 0x377c332866706fa) (w 0x359c6ca8ae50996 0x2574495857307e6 0x34ac1274d9d9676 0x14646ce896e9b8f)) (q (w 0x13840008af912a6 0x24cc6b3891c9b3b 0x26c46ce847b127e 0x2aac57c89530a32) (w 0x2ed257cc00104fa 0x138457c880d0ae6 0x2aae13e89731556 0x221a57cc74f1d35)))) (q (q (q (w 0x16b2555c27d1556 0x2aac4334d67872e 0xb7c3ac4aab84fa 0x25926cec39d073e) (w 0x2d3a555c27d1556 0x16ac6078e858176 0x23ca754ca150b5a 0x36ca13ec27d1556)) (q (w 0x195475c4aab8592 0x3abe2a88e049b67 0x300e46c86dd1805 0x14724f1c9e30155) (w 0x3ac613e84af1512 0x3ace35786eb0bcd 0x1bd46c486651795 0x278e5b389e29d73))) (q (q (w 0x1f8a75eca8704f9 0x269c4ff826d0062 0x3b160398625149a 0x2c440554ec7989a) (w 0x3b1e1a28ec71d97 0xd145888ec50155 0x256a762cec70ae6 0x5247624ec79d5a)) (q (w 0x46c08f8513020a 0x9f47588ebd0092 0x32160e28c849d63 0x3b3603681d102a9) (w 0x1fe44fe8031134d 0x1894526826d13fe 0x5240a58e790a32 0x124091811b023e)))))))))) (q (q (q (q (q (w 0x3ac413e83451d7a 0x3b3e1f9892a9cf3 0x1342768c51912a5 0x3a944b7895d1d9e) (w 0x3b4475e81050246 0x3ac400084e11cf2 0x3a963328cba9cf3 0x554758c1c50155)) (q (w 0x3af603380fb1d9a 0x3b3e19a82131a51 0x72768cbef11a1 0x1d841134ed381ea) (w 0x342c19a4ed58e42 0x3b347584d0b8de2 0x3b5e1a289e09d63 0x1472769c0fb1da5))) (q (q (w 0x10946c94e439c86 0x1fc179801d019a 0xda444f81f91322 0x3522212c813068a) (w 0x33ec3ac89610b86 0xe7c1ce82d10172 0x33ea6a4c811126e 0xc3476a4cfb949a)) (q (w 0x170c35d85e70616 0x1bc43778cfb12c2 0x91400f8d4906f6 0x352640988111212) (w 0xe7405c82d50eb1 0x29341314ed9873e 0x3b763cb801c9db7 0xd14191812f1a92)))) (q (q (q (w 0x33ec00e4d4991da 0x17ec2fe896113ee 0x10946a44edf9026 0x10961a28edf11da) (w 0xd8c41c8d891ca5 0x109446a86dd06e6 0x23b44088937025e 0x128c626857b10c2)) (q (w 0x255c7218519129a 0x46c08f81490296 0x9f454381050246 0x109673c800112c6) (w 0x278a721c23304c5 0xd147668155038a 0x19424e89fc93c7 0x1cc1a28a4d04da))) (q (q (w 0x27f64118625023e 0xd144fe87970fa9 0x27f603989e30236 0x98c17282f30155) (w 0x27843ea41fb83f6 0x27f40a180fb01ea 0xd14257851d10d2 0x413e8a890802)) (q (w 0x36b418d4143884a 0x208c76d49fd8402 0xda40fd88a69b5b 0x36b44fe831b0faa) (w 0x1ae435a85e90426 0x46c08f814b099e 0x180c4118345020a 0x255428c892d07e6))))) (w 0x50c54384e112e2 0x413e8a8912be 0xc42511ea 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,76775054664260659010805878),(4,14942159955973048942596),(8,128657491853445),(12,128657491853459),(13,128657491853475),(14,1008895386771816544),(18,344400983659114520006968018047753463013417),(20,119),(22,1026937276964839561),(46,9740061028098951421956),(47,9740205143287027277828),(48,9740205152083120300036),(50,8560226109437932511365),(58,756688309946753156),(59,343040020344893099856387338835270069379133),(60,193141617416327572405648146436),(75,14942214005766452543494),(79,1139539363417579677),(83,828762947891437715),(84,5571448186699267104838),(85,95668115996806),(101,9445804952208547651729),(108,344397658763500197699562739827091408494598),(110,8117522257818525302825),(121,9298122885732976304193),(132,1764762774112797123438590556241924),(134,58830852235309),(138,10256632915856673923090),(139,10256777031044749778962),(140,5638727773255976118991888419274760),(147,1053962173263577112),(148,819742003801809042),(149,963857191877664914),(150,963870386419851410),(166,16979820644),(178,106115087179830),(179,27204003916432668312657938),(185,14698373279),(186,8302025745498272915603),(187,36225682133948456856493475803564220549),(198,314465787076142182837384314886),(203,15772115119),(209,797232802361991302),(224,23204159849992697796132045753215850748590827241496),(252,842273747243442339),(253,455614226734465457947457683590),(261,125355869667493),(264,5704744985),(266,7971249446843354487133664939884576),(275,10846928735012546469922),(276,10847144907794660253730),(277,10847144912193109418018),(278,70124191579785292424700040),(282,15503581353),(287,819750800968704162),(288,1035923583082487970),(289,1035927981531652258),(312,463903200232390691),(320,12550791331),(321,13540261456164526620678),(324,3837386664484639416328),(331,486424496904159273),(333,737830399441419373901708017676),(334,59380540940361),(336,819750801170038951),(337,1144042962843959422),(338,1053962173263708200),(343,8449590665596907053196),(355,1076457628526428294),(395,123314529237294834260738094),(404,34088551759894),(408,529864331855481205983128190982),(414,828762947891486873),(428,4686022466316049661978),(432,129205167038618),(434,571992890763747369),(439,64683877601354501627150358),(440,436899747295649815),(447,119686534117683002794442758),(451,572022027821768727),(454,12885590080),(455,2555776748051376657561661292544006),(456,2555776747748960717202868393869318),(469,172883050740102098074403659647592524513352),(476,1551058360348785760635547728683424461306417243410846646357),(481,887298196832829572),(482,109412279795844),(490,11953868503918762827780),(491,11953940561512800755716),(499,1044961021390069893),(500,1026937276964864197),(501,954875284611965060),(502,1026932878649892996),(503,1026937276964839556),(506,179226167279687),(507,179227241021511),(508,179227241136199),(510,14362935495),(511,15436677319),(512,15436792007),(527,1049460773398061206),(542,14942340130748496445506),(543,4538430527368699109414),(544,923326993851793540),(547,454891052973998115),(548,252563344060155608334577418256),(549,986377388634980484),(550,1058434982672908420),(552,128657491853447),(554,436900846807654432),(559,104088910948433428543701232213465224581568404537377710252339937286),(563,1067478470241067140),(567,14462706750640181534754),(569,623986465153172550493227646998),(574,869295345208893593),(575,1035930730914709654),(576,1153060608667295901),(577,8117346601489736564869),(582,1513254010118275088),(586,138551351525437),(592,1008921229187940496),(598,14942268070955837972498),(606,486444290798067732),(608,190084914880116250250240197768136410091269253618909208),(622,8523395679932774949014),(628,423386199433338905),(638,1044962114592628775),(678,121510733455444),(687,15705284821),(702,1947346557157528768147616300138502),(703,14462814860124271362078),(704,15053110669932885622814),(712,837727260957450298),(714,9445881501853448011910),(715,1144037465621479638),(716,1008928926708973726),(717,1144037465621479582),(718,1144037465621446814),(719,1144036915530088606),(749,12064467880474358890500),(763,824241198402445320),(767,56631627522121),(778,69823915659915026832359586),(790,12550676639),(792,4353931559784541732914),(796,3837377679278167236613),(806,126456051843092),(816,101167350997015),(820,1648378493627318318),(821,1648386740300103726),(828,140754603040943),(830,1144045712696983726),(839,7121267468500743290921),(852,15369683030),(853,554663635604186041877978603668),(854,76775054659769703767113875),(881,14757962780147769360442),(892,69826371108926),(893,396363501016604692),(910,14351864145614343290884),(911,14352044320389790793794),(912,14499438098204019703812),(913,14647012050793696116740),(914,1582191373794258791636246970105860),(915,14794586003383372529668),(916,14794766178158820032578),(917,14610172612439680614406),(918,15089733908562725355524),(919,15089787958356128956422),(922,3252489),(923,172883050577820533488189513070848226959364),(924,1004356049123803168),(926,14351918195407746891782),(927,14462598659850004201478),(928,14757800630218742456338),(929,14794640053176776130566),(930,15052948535398095282194),(931,1315893708236805254329856215789287278739849222),(932,207993875130454222513822023684),(933,5866771765253798789260),(935,3252503),(937,3350807),(938,3320801259330159706135),(939,3579064689608527888401),(940,237708063293524588112805756934),(942,5132004284893712257284692821516329),(943,2498849),(945,3252519),(946,3285287),(948,3219755),(949,16979820628),(950,8032148663392491718352965956927494),(951,193133457167108237248782532614),(953,33551602663466231138893870),(954,14905257468874591666192),(955,3350833),(959,3350845),(960,1582186424452580546205703156662278),(961,679996),(962,89070240825351),(965,3252551),(966,3285319),(968,106114751643782),(969,14757638469841804517394),(970,14610298737421724516418),(971,101167352062115),(972,14647120165776485146642),(973,15053020595190753755202),(977,314468205776475773369234137150),(978,3187055),(979,3219805),(980,3219821),(981,14499618272979467206722),(983,3252585),(986,207993875130454223613534978052),(987,9445804952208480247977),(989,89070240825423),(990,3800470659438259544099),(991,100616656674969),(993,900808995714924616),(996,774708206148550700),(999,756693807639068712),(1002,1144003375592931454),(1003,1026909785281298532),(1004,89070912028804),(1005,1035916984536039526),(1009,963859390498111574),(1016,64684394294852643696681000),(1017,7342335617775384059989),(1020,954852191243370580),(1022,126456052408487),(1025,1842007436060737580),(1027,3726638666391285735449),(1029,864780198695960640),(1049,729666712316706840),(1052,69823350923296),(1066,819744202422255670),(1069,128657491853468),(1082,138549337931908),(1085,138554170384468),(1097,8043573144790947397772),(1100,139099495890984),(1111,1135036311263821868),(1114,130307496640556),(1124,10140349680523839737973929577654507862107072307232),(1127,65288783368158364619120776),(1136,1053962173800874068),(1139,756693258285949060),(1148,65894279507321682803384404),(1149,125357748199465),(1150,14698373267),(1151,64875347238934),(1153,4501537034272000925731),(1155,11602029752402043787644045980056605914803732529156),(1157,4501537037571811065906),(1159,62870636635070970534658181),(1161,65287787225962336325009541),(1163,1787965339372404740),(1165,14698373277),(1167,14295826504),(1176,1876124),(1178,532372554352735999239348600966),(1180,436895897461399574),(1182,990910679572709445),(1184,138551351410749),(1186,9371954914522668687510),(1188,172879561151485218824493981046802707841030),(1210,123159665344601),(1211,123159665246297),(1212,3468384250457521315862),(1213,3579064714899979952159),(1214,1153061707239194696),(1215,4058752127206357917737),(1216,237708063293524588112805699590),(1217,8523224525002375504008),(1218,17181958319),(1219,905319193217540233),(1220,9445602257235738861721),(1221,986398279959380026),(1222,2150158270771006118228631549427716),(1223,144296506903552030783294527340900364894212),(1224,842268248611356806),(1225,4026982420),(1226,102265856163880),(1227,59380540940329),(1228,8707655931444088512657),(1229,532539),(1230,436884902144081945),(1231,71335257271255916770336908),(1232,4027015188),(1233,463904850171019305),(1234,140750441783456),(1235,7416383839136856023180),(1236,12550774947),(1237,1049448671051579432),(1238,4058752127205888016406),(1239,12550660253),(1240,126457260343401),(1241,1013405584475758726),(1242,35667370430758769427669033),(1243,574474001664461016659886293110),(1244,4685909894469522219040),(1245,842268248611332230),(1246,2150158270771006118235229424582662),(1247,4686022498754260066359),(1248,1004422574141300882),(1249,9445804950007913652393),(1250,9445804952208547520681),(1251,1157564200911634496),(1252,954858789118541908),(1253,8560302678878136615048),(1254,58337054131054968682258568),(1255,64382716314343088936083592),(1256,69218419556783805007446152),(1257,97318120980524),(1258,1040449724912951465),(1259,47834460618772),(1260,574473094970082794893887996036),(1261,574473093789329028645026594948),(1262,869292046204256390),(1263,8560158545546373832840),(1264,828762948092846230),(1265,55314591954015462775488648),(1266,450580),(1267,50583374045204),(1268,574469467638996418572978274436),(1269,6913040452),(1270,1026926275069509696),(1271,1040450275608436886),(1272,19549324030309362497399857911721233014806804873240),(1273,17181958375),(1274,9335097460119601258665),(1275,70126146975197199200444552),(1276,1031425481348817032),(1277,138550008356925),(1279,8560118009301034098824),(1280,1148557006153908384),(1281,102266124640317),(1282,9445746396615218036889),(1283,9445872500153563455641),(1284,572024229395619902),(1285,68009493651589786521206920),(1286,9371810715761507786807),(1287,65289410679056260041703569),(1288,7969700589106730508421),(1289,106115221495968),(1290,572024230804963375),(1291,1153027618821636249),(1292,8191196629828961018006),(1293,8597088067438211022912),(1294,109961364119641),(1295,842259452048605331),(1296,1040453574143320214),(1297,12550791341),(1298,66497819940297229447889030),(1299,1026913080929976360),(1300,55617044841914395788607624),(1301,69822948237334),(1302,725165861937872960),(1303,1157564206682996820),(1304,97318390186118),(1305,69825297104947),(1306,454910296508039193),(1307,3837319124235667931153),(1308,4353854988144777797654),(1309,139653010940059),(1310,499958389490360388),(1311,35738288791561),(1312,1724168240717330734747493656076294),(1313,140210792108072183817423701499176711929860),(1314,1040449724912951449),(1315,116561655046169),(1316,8560248627436069265541),(1317,1044962120432017577),(1318,97318121750662),(1319,1013430327178879174),(1320,129208187412678),(1321,9445872507302671352016),(1322,1148557008972873936),(1323,9335124485565656342697),(1324,1153027618821578897),(1325,995382389537726610),(1326,463910897484898312),(1327,463926290647744553),(1328,64874877435911),(1329,1040457422434017446),(1330,968375087236694169),(1331,9335110950025413558412),(1332,483373),(1333,67627213717605),(1334,65288783381671362860032133),(1335,328785314464317460),(1336,141304223744096),(1337,3800421132488084480041),(1338,531457195314110505),(1339,8707786537483153735837),(1340,9445795929614049476777),(1341,455615133428830169469295992983),(1342,9445795942808658911401),(1343,77380587431181601234690196),(1344,5704663065),(1345,396363501956268057),(1346,8117490725474308169876),(1347,100616656593046),(1348,118209782292633),(1349,8486475169636829028505),(1350,3136275277845557878804),(1351,118209849516185),(1352,31435797989182995167879241),(1353,3837377679278167588884),(1354,7121267466302190198918),(1355,3579051192003785310228),(1356,91816200634409),(1357,972895730301067417),(1358,414379550068875332),(1359,995403825450491986),(1360,463906499706937385),(1361,64683877497765661541474312),(1362,255045572327589054522597621764),(1363,127005942538409),(1364,9334975835989278490781),(1365,126455314186407),(1366,292766964148150304),(1367,4353927054535982620742),(1368,869292046472691846),(1369,4353895527688249614374),(1370,391847256133091353),(1371,414379549934452756),(1372,50583441154068),(1373,1582191373794443236556237485244420),(1374,553993337607725076),(1375,1071984270166909129),(1376,100616656593040),(1377,46731391868936),(1378,31435650374687562276151304),(1379,64874877337622),(1380,4362559508),(1381,1153052362330144913),(1382,1153027619828375721),(1383,869295345141883030),(1384,140203303690438),(1385,129208187412646),(1386,3246874668697624141832),(1387,1071983720276762822),(1388,15369502784),(1389,70125113957525223174881433),(1390,87045795246994351309627408),(1391,4353710854812276760623),(1392,8117346601489669456017),(1393,6789226075175314071710),(1394,4353868500592994476102),(1395,1040434329870999715),(1396,6899875012220888047756),(1397,131403183644834),(1398,118761685434463),(1399,65289926931165901346029591),(1400,95042091964300885019782366271679062774464026324951046),(1401,1153027619761234080),(1402,1053968771273293926),(1403,105565599793213),(1404,14646985040191853625367),(1405,4353827965997123420182),(1406,981896881503576211),(1407,491575),(1408,292183169190877664491053064261),(1409,59380406231060),(1410,8560262142083443769413),(1411,869290396399935622),(1412,8560284664479895593158),(1413,5571448186699267104850),(1414,995415928669397190),(1415,463042169349179571497212215443),(1416,101167352111273),(1417,65289927187904618030112916),(1418,1153027619761160345),(1419,1044961022464073892),(1420,8707903660212067082409),(1421,468429892288667669),(1422,8707642418996274503813),(1423,15772115117),(1424,50583374045252),(1425,454903697760395289),(1426,1040453574210543817),(1427,8560262142083443769353),(1428,9445881512850846253229),(1429,140750441807905),(1430,9445881510651353235601),(1431,64875347238950),(1432,9371954913421210411066),(1433,69822255308815611099938950),(1434,14832853179),(1435,7248601189),(1436,56629010030633),(1437,7895778485578060464195),(1438,123155503587413),(1439,292185285143130409415026720791),(1440,7969714099905612644361),(1441,7969714099905477402633),(1442,7969822190145161560087),(1443,140754603040999),(1444,1153051262549622895),(1445,1044961020786090153),(1446,127558851878951),(1447,193137990638882247014325813254),(1448,3615809563917187096611),(1449,123158724812885),(1450,7969885235041178214486),(1451,9445602261084029558918),(1452,1044961020786090148),(1453,31435797966662797806305301),(1454,6174711833),(1455,9445872507302469804233),(1456,1153052361323290800),(1457,9445728367371623833755),(1458,17181958379),(1459,12349530247),(1460,7932928714643535429766),(1461,8191327264457341984921),(1462,12282151047),(1463,1499271),(1464,995408229403304106),(1465,8486344547653637177494),(1466,56523702268096275570393232),(1467,12550643859),(1468,468429892288544793),(1469,59380608049172),(1470,59380608049203),(1471,1053967671761666148),(1472,486445941139349577),(1473,17114710111),(1474,8818075149170713051174),(1475,1058471818326024355),(1476,468430989786685448),(1477,123708011552928),(1478,7099155351487940967603626408411166),(1479,4353823444802960932889),(1480,1013430875927879833),(1481,1744450644276205706123557501714436),(1482,10293634499191645536262),(1483,17046683748),(1484,4353927054535982620710),(1485,1148524020201029792),(1486,463904850170945558),(1487,65289927250954462520598674),(1488,869289847181017241),(1489,101167351980185),(1490,9445881506804203700382),(1491,4381418948600595886251992049705010),(1492,415961757322706005379592093700),(1493,1026943871617933408),(1494,69822948237350),(1495,1582191373794258791633498526580740),(1496,9445881431478730416153),(1497,125355601207443),(1498,531476438982516743),(1499,2576059158259343650326785458044932),(1500,1053962173263740972),(1501,2150098839976533167854894152990724),(1502,274854729019061305799199555590),(1503,1053962173263904832),(1504,414379549934125075),(1505,1139541013557887076),(1506,1139541013557887020),(1507,119792354467904463218360025467838519214084),(1508,3579064689608527872017),(1509,2576128492272046993798200480104454),(1510,990879889489035277),(1511,140754468700269),(1512,140754468700333),(1513,3837377679278167629844),(1514,3726638666390681493524),(1515,4353895527687310065702),(1516,463926291654434857),(1517,218259903807559),(1518,30830265051100522454581254),(1519,123314344747336099095494722),(1520,17614238568164229386743440200291106820),(1521,468429893161099337),(1522,17282012708760842292155419066460610566),(1523,572010484828954679),(1524,15369666644),(1525,1053962173263822902),(1526,680091923922452488),(1527,572010484829003835),(1528,1182071540700742935863330639093768475816304672),(1529,119688341966159519812812806),(1530,688333048816540436867087261714),(1531,574473998380521677947751030866),(1532,48380189507591),(1533,12281241623),(1534,8781695141199869247529),(1535,436899197540278292),(1536,140754603057329),(1537,69520097388658628206772289),(1538,46733606739993),(1539,302093036734689096263195189269),(1540,572022030372134943),(1541,999920078253678749),(1542,69827176611919),(1543,572024230804463647),(1544,572010485097603098),(1545,483348),(1546,5704736793),(1547,688333048816540419273290604562),(1548,427891998285537300),(1549,138554170360012),(1550,139654956302436),(1551,141304223744064),(1552,97313758715942),(1553,48384216424468),(1554,4501537032623337676850),(1555,10883876259756947587076),(1556,17614218285756137261368010798925365268),(1557,396363501956341780),(1558,53332220174368),(1559,3246811622151467204613),(1560,129208120172745),(1561,3579082731499056005151),(1562,48380659310599),(1563,3579091738698311180320),(1564,819722210310119483),(1565,468414496172720153),(1566,46733271195673),(1567,118479416146543790589607942),(1568,3246919713490326421521),(1569,21103218631040445677237421261677789190),(1570,6752183928100768555049),(1571,1787965337292029956),(1572,140750441676849),(1573,139104126533676),(1574,51682885672982),(1575,1139541012483932224),(1576,468399103009759240),(1577,486445941139349529),(1578,6752183928099627671560),(1579,140754468700365),(1580,139098422280216),(1581,9297938224956128247949),(1582,141304358993984),(1583,4095645585116200509448),(1584,138550948593749),(1585,138552693702808),(1586,468400752277266437),(1587,663568806499373812360031633412),(1588,81000243739666523795619844),(1589,980472087565787576298069237766),(1590,1135009366383534105),(1591,19607695129203419520865495694713159684),(1592,468404601037856803),(1593,138550948044825),(1594,46733203972121),(1595,8117522257819062239384),(1596,59380608049187),(1597,100063477383175),(1598,4501271293853754974231),(1599,50583441154115),(1600,3837107435808707764245),(1601,53332488683599),(1602,783714856385847430),(1603,292766963879583761),(1604,4686022498755333808183),(1605,3837377679278167195653),(1606,1148557006153908407),(1607,1071983718397567139),(1608,571992890830872617),(1609,2109588495269298967992738181750792),(1610,1148544911861424294),(1611,2048768509300306193827614299308036),(1612,12349530151),(1613,828762943729827881),(1614,140754603040990),(1615,292185285143085369019565654038),(1616,3136275277845490769940),(1617,61029875048489),(1618,1346637318593495086),(1619,572022031244574771),(1620,396363501016350739),(1621,140203236450505),(1622,81919455436868),(1623,544755278848768290661585780868),(1624,12483526721),(1625,4501537039771236974642),(1626,8523368657784315240595),(1627,32644834507276465109377092),(1628,1076460377775333538),(1629,572024230268117079),(1630,633902373489015165746366111814),(1631,572024229194113079),(1632,3837386668332997222408),(1633,1139537164663234662),(1634,14499438109751106387972),(1635,8560302670631463493768),(1636,12064648055249806393410),(1637,414379549934632985),(1638,534852968530387127012348936201),(1639,69823350890518),(1640,128654404575399),(1641,1135009922045591684),(1642,1135009922045681796),(1643,8707854107422362206348),(1644,14757782585029880373266),(1645,572010483352567839),(1646,436884902009823263),(1647,38387490386846387553165344),(1648,5704704025),(1649,436884902143983641),(1650,4685909894469522219088),(1651,35667370430758769427931209),(1652,7342335617775384059926),(1653,4353854988144777519126),(1654,3579091736497542848537),(1655,572022031244836955),(1656,33249297426088779860983830),(1657,999917878962077719),(1658,2576170576490284032236265043787782),(1659,10256632927401948676119),(1660,4686004471159463534630),(1661,69218419592810402264694917),(1662,4353854988144777797702),(1663,7969961822626277163157),(1664,127005875265686),(1665,207994783005455591848856928262),(1666,807172572689319261029171650632),(1667,10256632915856673923093),(1668,7895981129966958395433),(1669,30575955955430932866762024067392913471),(1670,21103644591356310488466182758950109190),(1671,468429892288585753),(1672,1148557006153900185),(1673,59380608049212),(1674,12961311746503479386745019325762027524),(1675,1787965339976540166),(1676,436884902009741329),(1677,436884902009708561),(1678,144295842289536806560234485352461299482630),(1679,69823350890534),(1680,973056536625205464232729034756),(1681,4381532824272802590414346522083366),(1682,140203303690406),(1683,35667112131297494145056841),(1684,292185285143112391168226803750),(1685,436900846807162889),(1686,4381532844222661455497714086346886),(1687,140203236565190),(1688,9335106465118356217914),(1689,3246910701343672049672),(1690,57181383196732),(1691,923333042709495965),(1692,51989713908682455394680964),(1693,999917329072070854),(1694,811068),(1695,17114833127),(1696,207996898847158477818741964804),(1697,1153027619291373713),(1698,100616656699545),(1699,127005875314841),(1700,92158349966671567824633533127054210962375609416334584890943569950),(1701,1144053408405110880),(1702,7969822189595405746312),(1703,8523220017553987543176),(1704,65288746528717261757423752),(1705,140754603008175),(1706,1139532215987470420),(1707,140754468831325),(1708,140754467790941),(1709,968391031162069145),(1710,4686004478308705255474),(1711,36541956653704932515147708198584287634233619791890),(1712,1423172670513889324),(1713,204819),(1714,4624884621869544163756504047427645),(1715,29319919527920163474628669),(1716,118210453495961),(1717,17047396478),(1718,8265105231901643972648),(1719,116560715481153),(1720,129208120033446),(1721,8117526769666905841817),(1722,117658147291287),(1723,70125113957525223174865041),(1724,70125113957525223174865049),(1725,1144045712898310318),(1726,7932883662153043804294),(1727,7951019038277249810684646955024390),(1728,941305654743367768),(1729,1747441190741540880),(1730,70126146975193350909526149),(1731,572024230268092503),(1732,572024229798092847),(1733,138550008324155),(1734,8117346603139205382289),(1735,1139539363417530501),(1736,70124486732196270763475077),(1737,8560118007651766509701),(1738,4685909892270431715390),(1739,31435650374687562141933576),(1740,8117409651884117090444),(1741,3579082729848782200849),(1742,15952318138319020976258692068065607686),(1743,126454709936230),(1744,1153060608667132061),(1745,8153915797474005032980),(1746,468429893161000965),(1747,9371846778646071795783),(1748,207993875130454222513822048262),(1749,7969822186296534376471),(1751,8707655931444424056965),(1752,1144036915731415198),(1753,8449387998665067561094),(1754,139101106503744),(1755,139102986444973),(1756,129208119943341),(1757,8117553783565471350924),(1758,15906586797),(1759,31133566390148205067558953),(1760,56628540153878),(1761,454903697760395272),(1762,4685936917165052977193),(1763,31435650401717404901384209),(1764,138554371776730),(1765,1153060608666148889),(1766,9335119974269179052086),(1767,8633995063636606033974),(1768,8117553783565672751244),(1769,6899875013320668119180),(1770,109960961777736),(1771,140750441676945),(1772,140754468823260),(1773,66498447125092136012382340),(1774,38387195193896963911598121),(1775,31435650374687562276347921),(1776,71334482607099957166186636),(1777,8117540287063193264261),(1778,47832917008409),(1779,53199119402182096639008866),(1780,973048679419169814176044466180),(1781,54429986775078),(1782,1026937274548166740),(1783,1040432130176524437),(1784,14610253670086147768336),(1785,1026937273474383893),(1786,70730204146716229030150216),(1787,2576170582233382696727547050328070),(1788,1012664271464551554390421651462),(1789,8117540287063193190533),(1790,1787965339976384516),(1791,531454995149824019),(1792,292185285143130405016711774231),(1793,15905644645),(1794,1053965472738410592),(1795,161684783809664035323938947995463500309727292320747581157499142167),(1796,4362526765),(1797,140203236335814),(1798,572013781484757033),(1799,17614096554156082120668578286408024070),(1800,8634058123378244501636),(1801,8032148669135369084971806485749766),(1802,1582206226354241226135316910358532),(1803,117660227125313),(1804,9445881513402145833161),(1805,125908443381844),(1806,842274297670394006),(1807,1053962173935091798),(1808,15436783718),(1809,869290396399902854),(1810,9298167940976811344069),(1811,14295760960),(1812,9445795942808658911377),(1813,12953501750),(1814,127005875363990),(1815,140750441873577),(1816,12885721152),(1817,9335106465118087782454),(1818,4362485805),(1819,954868686601748541),(1820,6862918458832794951741),(1821,138550947881021),(1822,7416433385879851180166),(1823,38387748641263419956830278),(1824,76472122034904573683073169),(1825,55617340003333672759754888),(1826,344403642622235656689043412658842315587717),(1827,42041460281034626060660731711426011269),(1828,842268798367170694),(1829,69822365989273455750676614),(1830,69825297104956),(1831,7822149156714415562836),(1832,7895936133009253769302),(1834,1134996177076560021),(1835,2576168112700570624422408457125954),(1836,127006882062505),(1837,42207045660082018896831953472814653446),(1838,3579091739248066830367),(1839,8412616119797315764265),(1840,1139507474359206028),(1841,6862918458832794951700),(1842,97317987090473),(1843,9335038877586894831764),(1844,5704744965),(1845,102265856204840),(1846,564561111068059590302307622977),(1847,16912957505),(1848,139650460008493),(1849,64079451742694310860136532),(1850,344404141082701892613715093762369957560364),(1851,139104127500332),(1853,729669461565677652),(1854,139100703850561),(1855,900805694293991495),(1856,76170444162483606787432601),(1857,139654956302420),(1858,200569862779104514964201865222),(1859,428037700848167077011159934929510667129329433148188058539654723600407),(1860,94292158724766604512726076220157303173837903599108102),(1861,19549502436270950742384990197467414201698919825432),(1862,172880392020404536237792513048343057285182),(1863,139102583029846),(1864,963835197349601287),(1865,7895778474032584220734),(1866,64684431210878034733301846),(1867,64684947782768540697960534),(1868,2386453344369669120656804500168742196654448673),(1869,10256659950648980340759),(1870,76774205915855641300156481),(1871,2576123540209031158523796356530182),(1872,980486897386778786308777385990),(1873,76773172826122771426689089),(1874,4686022492707550404695),(1875,139101106634816),(1876,172883715516336981418125915645114228867078),(1877,9298122853296242434110),(1878,572010484829167638),(1879,76473192175779617627676768),(1880,3732394221288635107801040443048070),(1881,38387933203288546393972774),(1882,35738289020969),(1883,626461740326242242652021653545),(1884,1416263397509954253663455898288411655410941958),(1885,102816619454614),(1886,455614528965879823710009999493),(1887,172880558173908958089307422139775419867142),(1888,292766964148076561),(1889,95043918740990111035729778863724153886535669910732806),(1890,19549825873308054631714692463753093192125218725910),(1891,69521130406317959513022486),(1892,76776124651994073097543806),(1893,6789226070776260722822),(1895,30575955955428212267154548539983061062),(1896,64079931200381251041787969),(1897,8264871014483444801632),(1898,1338772745269375909803418336673796),(1899,824251651481346198),(1900,1947304460244021115265403127529478),(1902,67706635124490009238863968)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475657,get4 s2475657 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475657 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x235a0a1c3691559 0x312c41c82ad04ee 0x82c1468a3112d6 0x22820a5c0310c3e) (w 0x20c30f88830286 0x106c026814b0076 0x1b6c612414b89b6 0x1f143e089170e3e)) (q (w 0x10c1dd83d10c8a 0x17a44f58c2d0cca 0x9f62e18b370bca 0xda4556847f1329) (w 0x52c20dc5df04fa 0xfc40d885fb003e 0x52e26d804d0156 0xcfa212c3d313d5))) (q (q (w 0x26561e282398472 0x136c02680ab0296 0x48c0ab81c503a2 0x42ef8a8b0d5a) (w 0x266c125886e8297 0x52c2108a9a93fb 0x52e00085df1516 0x27f4437860111ad)) (q (w 0xfc454d44219336 0x121457685ae93fb 0x2ac4ca80390862 0x7140e884db009a) (w 0x1ab409181570362 0x261a556c5df1516 0x44cac4db132a 0xcfa612c0690246)))) (q (q (q (w 0x2a6c6d6c3c503e6 0x1ab40918aad00d2 0x2ab600085df1516 0xac2729c083054d) (w 0x5ec1ae4e798cb2 0x2282766c3e30076 0x9f6302814304fa 0x9f444185fd0835)) (q (w 0x6c47668e53003e 0x22340418e7884fb 0x9f443788db0286 0x20e419f82c50592) (w 0x136c02680ab0362 0x9f411c89e884fb 0x74426d804d0156 0x1ab40918157038a))) (q (q (w 0x2ab400085df1516 0x1ab409189948473 0x177c545823900d2 0xb64123427d8002) (w 0xcfc75d82408837 0x1af42104995814a 0x17f42f444219cde 0x84c2104a8b8b86)) (q (w 0x48c0278995067e 0x27f411c827d0bbe 0xcfa0a5c0010296 0x36b42ef800f0482) (w 0x30940ab81e5013a 0x426d83ff0d5a 0xffa11cc5df0246 0x48c00084db184a))))) (q (q (q (q (w 0x39e442542418bbe 0x7940a180c70182 0x212412081570362 0x48c00086ad10ce) (w 0x52c65889950472 0x30da0a5c1230bbe 0x1f0432241e58ade 0x9061e882398e3e)) (q (w 0x13c19f82130495 0x9f643f800102ae 0x227446989a91d29 0x6c40e881431072) (w 0x21fc42f827d0843 0x2c7c35e820a84fb 0xc40c585650022 0x5c41ad81f50fc6))) (q (q (w 0x3a5c22f420b86ba 0x2034191812f0806 0x3a3a22fc85f1c2e 0x41422f892317ca) (w 0x2414302895d04fa 0x52c43f8933101a 0x2dcc44a414b895e 0xfcc5f785df1196)) (q (w 0xe5457c8bf284fb 0x315222fc37d05be 0x8643904995809e 0x3a468382490e9a) (w 0x10a41e389d701e2 0x55c0d885af090a 0xdf413e845f132a 0x10040008af10c0a)))) (q (q (q (w 0x3afc2628b3b0bbe 0x11dc2b98c4d176a 0x9f609783231c7e 0x177c13e847f10dd) (w 0x93a13ec14b17de 0x3a944de49958c0a 0x14fc4ca8d2b1d86 0xdec4a4845f0a82)) (q (w 0x2cec2518af106fa 0x15cc6268bb5098a 0x9f222fce3f08ee 0x52c2b984a31616) (w 0x177c23f414b89ee 0x19144cb8ea684fb 0x150429f871f0f82 0x23943798ea90cca))) (q (q (w 0x2bb427b87f511be 0x409781c111d6 0x23cc27b88710bbe 0x9f446286dd14d2) (w 0x3ab447541c18296 0x52c0e081050246 0x26a44fd83208297 0x9f20e0c0e31caa)) (q (w 0xc823e0c14b0282 0x308415449499406 0x7cc0fb89490cb2 0x21bc302833f0426) (w 0x25260718ac911b6 0x32c407d80f51cc6 0x52c0a080e30f82 0x2ae43ae89408283)))))) (q (q (q (q (q (w 0x202c4d4888f0642 0x214407180fb01ea 0x23123aec87109ee 0x38c0a0875d1826) (w 0x18c3fc41418296 0x7440ab814b961e 0x944d48a231392 0x1d764d780010d7e)) (q (w 0x17dc3e0c1b11681 0x93a2fbc2d90286 0x1f0616c81430f82 0x3a024cac605114a) (w 0x27f658f895310f6 0x1d744cac001132a 0x5043b5475d8282 0x1d763ae88670eba))) (q (q (w 0x9447c8e411321 0x1afc4ba4aad8d7e 0xd6c0b88aac95db 0x27f44fd4aad86ba) (w 0xc3401f8da895f3 0xc6c12783210616 0x27f44524b0b85b2 0x18140978b3b1616)) (q (w 0x2d06276895c93fb 0x27f65568af913fa 0x27f4556c76b10cd 0x5043ae80490246) (w 0x226c1b48b0a8ebb 0x3f44808e4f1352 0x18143b589fd825e 0x1d744fe88670ed7)))) (q (q (q (w 0x16ba3aec1410c0a 0x1afc4434af9817a 0x5043ae8b0b90fa 0x1d740a08e7c8ebb) (w 0x35023aec75d1cde 0x304e1858b7388b6 0x5063ae81411b69 0x23ca610c12308fd)) (q (w 0x1f8a0a0c75d0282 0x1d764c889a900c6 0x12408d804f1546 0x217c210815902be) (w 0xc8c097860508be 0x261a210c4f7151e 0x41443b815b1c3a 0x15cc71f8c4d07e6))) (q (q (w 0x1084424887f135e 0x2aa210ca8f09ee 0x56c0ac8e1d018a 0x40a08420818b) (w 0x7440a5815e8843 0x26bc51189a91392 0x108443e885d004a 0x385a0a5c0010282)) (q (w 0x2a3c210c7f108be 0x35bc191812f09ee 0xce20a5c1410296 0x15cc51c8aa3820a) (w 0x25d44a98a8f12ba 0x52e0a0814b151e 0xc82612ced11295 0x26a444e8c3786d2))))) (q (q (q (q (w 0x4bc22f885f1ca2 0x26a44354c5581c6 0x15cc51c87cf1d7e 0x212443f80fb01ea) (w 0x3a440978c5510f2 0x2a3c4ba814b0646 0x27f442e4c558282 0x52c62a887d0c0a)) (q (w 0x3d44a483c493fb 0x136c0918cb101f6 0x10824a4c0010246 0x25d46128323025e) (w 0x52e4fe814b1292 0x1dc50444218d7e 0x41426686b10f06 0x25742b984af132a))) (q (q (w 0x219c5478b41151e 0x5040a58421110e 0xf7c30f84269293 0x52c257876a87bf) (w 0x252407e88491292 0x252407e88670296 0x2a3c079414b8296 0x52e0a581410842)) (q (w 0x23ac210caa31899 0x23ac2b98db5151e 0x23cc0a58141151e 0xb6c6e341418296) (w 0x159458f8e048297 0x204c4c88ae10aa2 0x3a7c44f89650ed7 0x204449b812f10c2)))) (q (q (q (w 0x6324a4c8810c0a 0x235409789371022 0x227a4a4c8811292 0x218474f8ed31352) (w 0x18144088937025e 0x50447689491102 0x25240c688d49293 0x24dc408888111da)) (q (w 0x60a0a0c12f0282 0x7440ab80bf128a 0x136c716804d0156 0x11fe4d7812308fe) (w 0x2c725875d1225 0x7447254913801a 0x244c3f18013161e 0x244e51189a9135e))) (q (q (w 0x3a5c35e820b1c8d 0x46c0a389910fc6 0x51e4d489130092 0xdf41bd81bf0661) (w 0x227468483690286 0x20344a581470417 0x51e23f895b0d7e 0x2ac198c1690e95)) (q (w 0x26a443a80831422 0x1d2e716881f114a 0x1d2a489c1c50315 0x48c3568c210bee) (w 0x233a4a4c95d0002 0x82c54789910eba 0x252c5b380c50236 0x26bc547880d0d7e))))))) (q (q (q (q (q (q (w 0x5040008949028e 0x215c3078eb6828f 0x2914105c85d09ee 0x217c43386bf0ebb) (w 0x51e0a0814710ca 0x50c3e08e991361 0x1f6a3e0c00106d2 0x26440e88a11161e)) (q (w 0x228c4d48a231b3e 0x254476381050f82 0x22823e0c9af0002 0x3a2c3078be50d7a) (w 0x131459d8573176a 0x233e2768e3f08ee 0x3a6c3a88d1b0e85 0x17dc4678cdb1922))) (q (q (w 0x38fc51c8477020a 0x4191812f004a 0x13b435f8573176a 0x55c03783b8919f) (w 0x26a4276899103a2 0x2d9c06243b996da 0x26bc1dc8e74818b 0x39d21dcca23051a)) (q (w 0x288c1dc8105189a 0x26bc2b98001051a 0x131427686bf0f82 0xee60a088cf0282) (w 0x17dc18d810519d5 0x13b42b989fb114a 0xa3450f874a8bef 0x282403b89528e97)))) (q (q (q (w 0x313426686b10f06 0x15cc2fb874b020a 0x41dc896f09da 0x130203bc1470282) (w 0x27c21dcc20b0806 0x217410583b90806 0x131427683230d7e 0x4bc0a3807710ce)) (q (w 0x1af46b240778282 0xd8c46c89ef028f 0x13064cd88d88773 0x13044f786bd1cbd) (w 0x409181410772 0x1dc6b784f700ee 0xee603b8e6f0d7e 0x128c0a384031d0d))) (q (q (w 0x2cc44698a391c7e 0x25d459d8363119a 0x1d4474d41479ade 0x2cc446987431472) (w 0x346c4cd8e91119a 0xc8c0a38cdb1922 0x4bc35f89751ade 0x1dc1dc81478282)) (q (w 0x1de03b83b901e6 0x21bc000847f1091 0x2c821dcc0771336 0x175223fc4a31602) (w 0x3a407885f7992e 0x220c1e5860913ae 0x11fc2a0853f0d7a 0x15cc3f2887310f2))))) (q (q (q (q (w 0x1d4c0d88e068e97 0x261c3c4878f02ae 0x38b43a5887707ee 0x128c51c8105135e) (w 0x4bc43e88491c7e 0x50444280010646 0x1fc42b9887310f2 0x1dc1dc887f09da)) (q (w 0x1de03b88870d7e 0xf121dcceb51145 0x3ec07a84db1d76 0x1d2e09180770002) (w 0x5043a5875d10c9 0x398c68084c08e97 0x1d2c65880fb01ea 0x48c03b80e30282))) (q (q (w 0x41475d474b8d7e 0x1d764a88ec70fb6 0x93a3c1cdef1ca1 0x1e8c1908737072a) (w 0x12ec3058be51916 0x1e8e71f84770946 0x4bc3d18def0fad 0x1af407a80fb01c6)) (q (w 0x1e0c4ba8b3b1d22 0x1d7607d80f50eba 0x1d7401289a91c9d 0x2cec3d1814c804b) (w 0x25d442f8573176a 0x504097802510ba 0x1afc3a5807701c6 0x943a58146804b)))) (q (q (q (w 0x51e0e08866804b 0x9603b80251cde 0x3ec07a8def0f9d 0x50444280771092) (w 0x14f455c4025804a 0x36606c88e280ef 0x1fd446f88e5148a 0x11fa0e0c4f710e2)) (q (w 0x2fc471818b0a7a 0x3134082815700de 0x37bc40540bf83a2 0x392c50880bf01ea) (w 0x23ac2b98c4d020a 0x50447880010382 0x9442880250fee 0x62205fc02511e6))) (q (q (w 0x34044058083128a 0x23940978ea90a7a 0x48c46286dd0fea 0x202a0e0c0010d5a) (w 0x70407d80f51a02 0x409184d90ad6 0x9320e0c8e909ee 0x18bc72b46ad9a56)) (q (w 0x3aa435d85410a7e 0x23ac2b984a31976 0x237c472812f0382 0xc2436e88f10fea) (w 0x13dc4628a69111e 0x23a405f885111d2 0x133205fc0250282 0x389c05f41418336)))))) (q (q (q (q (q (w 0x1af45d54025804a 0x220440889371d3e 0x3b4c3b540bf91da 0x235405f889f1352) (w 0x24dc0978861031a 0x9447688811022 0x10ba012c02512ca 0x2a476740bf893a)) (q (w 0x2d6403383ea8153 0x80c31089f91a6e 0x180c1f980a88383 0x46c07a815a8e97) (w 0x3ec6a68cfa8ebb 0x1d7431189f713d2 0x3b123b5c34500e6 0x46c19c4783820a))) (q (q (w 0x1f064f5895a8f47 0x2ac0e8878302b9 0x252c70b8b11135e 0x1e0e1a280730eba) (w 0x21723f8ca8b10c9 0x21e642f85730842 0x2fa467c9ff13d1 0xfcc49040bf8c4a)) (q (w 0x56a4a2cc4d09a2 0x29244674949808e 0x233e0398625149a 0x1e0c49183cb0f81) (w 0x25644a5834516ce 0x31407a87d68f07 0x4144d789e11d7a 0x266c46b8a391622)))) (q (q (q (w 0x2d9c35e86bf129e 0x25123e0c573068a 0x25161a286bf1546 0x4144d78cad0189) (w 0x300c4948ec70796 0x1afc1a2894512a2 0x2722062c7c10ae6 0x47c6268b11017e)) (q (w 0x3140398339020a 0x15cc20086bf068a 0x454489750f06 0x2fe35e86bf004a) (w 0xcec1f882130fe1 0x218c43c81231536 0x941a28001017e 0x946a386bd0d7e))) (q (q (w 0x3166a38024817f 0x27840ad80fb1015 0x36d23c1c3450eba 0x1cc3c18105189a) (w 0x15cc276874b11c6 0x2a244758851068a 0x1e0e012800111e2 0x1e0a3e0c11f1665)) (q (w 0x941a280bf154e 0x273c07f83c4817f 0x1fc654480248f07 0xd144f08e5502b5) (w 0x21e4082847290f3 0x25bc3a5892b00e6 0x11ce4ae8573068a 0xd140af81d11d95))))) (q (q (q (q (w 0x21e6543811f01fa 0x47c43c806d1d95 0x45b38473150e 0x2fc3f88025068a) (w 0x353402488ce88e7 0x3f4039875d02b6 0x4239897512ee 0x1fc42008025068a)) (q (w 0x2fe06280bf10ce 0x3160ad8ed71da5 0x28e4492810500e6 0x312239c3450e96) (w 0x70444f40c5868a 0x37c23f8c8ed06d2 0xe7c74d80bb0e9e 0x105c1e589610fe2))) (q (q (w 0x342c062804f082a 0x180c1f984cf020a 0xd14191812f124a 0x2534239857b0946) (w 0x401280bf11da 0x26447698a0e882b 0xda446a889f1352 0x35223f8c81306c6)) (q (w 0x31408f83450eba 0x258243cc5fd00e6 0x10543f888790ed6 0x253425184730af6) (w 0x258c4768813068a 0x9454480bf12ae 0x2a2457686bf0002 0x259405f8861004a)))) (q (q (q (w 0x46c76e4415817e 0x8dc1a280670676 0xd143e080c488e7 0x105423988611026) (w 0x960128001017e 0x2fe4538e9d10d1 0x251c48c88211cb5 0x6dc74440c589ee)) (q (w 0x2fc1b481431a36 0xc8c09780c50806 0x22244a389191042 0x2fe01288f512ce) (w 0xe92062c8231d45 0x18941b4826b05a2 0x8cc49680c5114e 0x74426780ab07e6))) (q (q (w 0x57c6a681050362 0x3161a2882313c6 0x23740fc8c37114d 0x38c07d8ac90faa) (w 0x13dc1a2875d018a 0x2a244af84a312e2 0x2fc47a896710d2 0x1d0a062c0250002)) (q (w 0x5643a88eb10566 0x122c25d80e31a0e 0x105c2ba81050b46 0x180c1f984cb15f6) (w 0x3140278073125a 0x25c4544895f0946 0x20840008323025e 0x2fc1a28823128e)))))))) (q (q (q (q (q (q (q (w 0x944b384f710d2 0x2d12000c0bf1a8e 0x17fc4b640bf81c6 0x940008954818b) (w 0xc2c1868d028003 0x1d220fcc31b0642 0x369420ac30b061a 0x11ce69e831b0642)) (q (w 0x60128d6b0001 0x1d443a182df0491 0x199c2bb8025822e 0xc4c519804108f6) (w 0x87c4d18b9d12fe 0xde41b988a88b47 0xde44d885a28ebb 0x168a3b5c8b110ee))) (q (q (w 0x21fc3e0c60506f2 0x4bc3b585131172 0x133457888b68ed7 0x365451986b11346) (w 0x1fc62b98bb51412 0x38fc43cc5e30df1 0xde465f86b30656 0x233e2b9886d10fa)) (q (w 0x251635d86ed0bcd 0xe8c65182df0e7d 0x15042d286f50f56 0x175454886af0b8a) (w 0x25de2bb856f0796 0x265645083cb1129 0x25dc2ea86af197d 0x225c4488895132a)))) (q (q (q (w 0x25de47d88a10fd2 0x129c19680d10975 0x273e63f8721198a 0x60c01d85371c49) (w 0x322a29bc0830316 0x1cac39a805f0042 0x93c0db81bf0436 0x278e30583a30492)) (q (w 0x2ef24f8c3d30ba9 0x1b6463d89f988f6 0x27f665f8a330df2 0x1eaa545c0831c89) (w 0x1b6c74687890a82 0x282423b83f70db2 0x2a6e2628e931c7e 0xcac19681110e49))) (q (q (w 0x6fc3a98e069593 0xfdc5ee87890f1e 0x8a23a9ca391c7e 0x1e5437a82c10ec6) (w 0x1abc2e285c71bd6 0x2a442ea845d0a7e 0x19a2576c3cb0bb2 0x1be436c832b0436)) (q (w 0x2bc62b98a091466 0x9257cc0b915f1 0x25fc189819d0cce 0x87c4d18dc5173a) (w 0x37ac59f402586f2 0x87c3028dc5173a 0x17bc0f98cb88627 0x5c47334b318bea))))) (q (q (q (q (w 0x2d9e22e85d8967f 0x22f25b6c3d11642 0x23045f28bbd8d7a 0x22dc45889b11807) (w 0x30963f688ad1166 0x273c3a78003022d 0x366c1b8873f0e56 0x24a45f28968939f)) (q (w 0x168c40c8911127e 0x1af42d1896e9033 0x1474262812f1032 0x26c400084e1184a) (w 0x20642d189509033 0x14742628c251362 0x168e2708001025e 0x206645c845f117d))) (q (q (w 0x2a6a3b5c76b12b5 0x1fc44a849118fe2 0x100c289876b1222 0x1384000812f0b46) (w 0x1dae5de88c08b47 0x22cc458860f1805 0x83249fc7ed115a 0x21c53b84710072)) (q (w 0x17e42698c0b16fe 0x1b9c34c86970d0a 0x138449d89cf0a7a 0x19644d486bd098a) (w 0x303464b44d39b72 0x150429f86af0782 0x2a442ea80e901e2 0x37da53bc3cb13ca)))) (q (q (q (w 0xfc437c86f51bbe 0x134c2f885f50cc6 0x243449d89cf0a82 0x1af426284e114ee) (w 0x85c10d821311fe 0x1b645f844d3965e 0x1c940f28d7f0aee 0x3c416f839b0e42)) (q (w 0x300e4f289e301d2 0x134c47b891d124e 0x31ec4bb821b042e 0x2bfc75a8b2f1cda) (w 0x134e35e84e1060e 0x81c04189131b65 0x273c50f853d10ea 0x86c10b81471352))) (q (q (w 0x207c24a89fb020a 0x23fc5978c7b1286 0x4bc183892b15fe 0x134c36184c509c2) (w 0x168c49f851d025e 0x24aa269c00109c2 0x23ec30789138d7a 0x287c3fc44d389a6)) (q (w 0x27940688749003e 0x2cbc7278105042e 0x35bc44d89a911fe 0x22dc40489011d6a) (w 0x134e000812f09a6 0x85c35e8c0312b1 0x257457f8b2f0436 0x22e4499880d120a)))))) (q (q (q (q (q (w 0x177c000812f1536 0x176c1fb49778806 0x144c27089768bb7 0x30960df89fc9807) (w 0x2cbc4bd8bf10436 0x15cc65f86d90db6 0x22dc480892f1296 0x134c20185131806)) (q (w 0x138400085a30bbe 0x1fd406c88e889a7 0x23cc06cc8df11ca 0x1f3457845a389c2) (w 0x23ac71f83f70f16 0x2ce42d184030a26 0x426988ab11d2 0x47450f44d389c2))) (q (q (w 0xde449f88b695e3 0x128c22f87529807 0x100c28988b90ae6 0xdf4270812f1806) (w 0x22cc45687ed06f6 0x134c0008379116e 0x16b474285aa88bf 0x12dc4f587368ea7)) (q (w 0x182c4f2824b01e2 0xc9c3a98e310946 0x144c4758573189a 0x239409785a30806) (w 0xe2c27088e90fea 0x134c00088ab0712 0x3824435445f88be 0x168e29e8a9089a7)))) (q (q (q (w 0x2ac16882771125 0x6c40e281710746 0x168c570818b0312 0x2bc43e7800b0106) (w 0x168e4d4860910e2 0x168c07d80f50f9d 0x1af444184d31352 0x21c4270851d10ee)) (q (w 0x1cde000886d10fa 0x144c43f88cf1535 0xde443e84e10806 0x1cdc7354c5590da) (w 0x21c462a886d06f2 0x2bb239bc00108be 0x18241e58c5593d6 0x117c39b8886995b))) (q (q (w 0xc840df8c4288bf 0x1cde1b481430636 0x2f862e385c517c1 0x2d6c22e8527192d) (w 0x175407486af197e 0x25841e58b8113ca 0x2bc400e801f0d7a 0x235444f89a91da6)) (q (w 0x183c1bc818d1d6a 0x25344848937124a 0x23b400088bb1022 0x138428e818d825e) (w 0xb7c51f824e9887 0x2eac4f280f11592 0x144c4ab81130d7a 0x24dc18388ff1886))))) (q (q (q (q (w 0x22044a683791212 0x117c47680011176 0xfb222fc45f12ca 0x1afc22f43ed8066) (w 0x32c6286895c9887 0x86c4fe81bf1191 0x25ec26586f91973 0x1b6c74983131a3e)) (q (w 0x15cc65f86b10db2 0x32c428684e106f2 0x32e41954cb19182 0x28cc37c86d90db6) (w 0x25ec5048d9519d7 0x310c658888699f7 0x23ca22fc45f0002 0x259222fc45f1886))) (q (q (w 0x213222fc45f1886 0x144c1054c438002 0x244442e4cb190be 0x32c4262851d0806) (w 0xde400084e1025e 0x31fc4804c439886 0x10402183289963 0x310e22f8c429a07)) (q (w 0x32fc36c86db17e1 0x310c4334bf186f2 0x6dc6fc4c4388be 0x117c62188489a0f) (w 0x117c430845f10a2 0x15cc5398cfa9887 0x214c42f885706f2 0x29ce270884d1092)))) (q (q (q (w 0x3a4c26588c90df1 0x32fc35886d90db6 0x29ca464c57306f2 0x1464286845f0002) (w 0x218422f88511886 0x13dc49f445f88be 0x2bc249fc86d116e 0xb447304a7381ea)) (q (w 0x2ac0d882770746 0x20c6a68a0f02be 0x29cc42a806901f6 0x22a444589a9127e) (w 0x117c1a4899b1d6a 0x310e000886d0fde 0x90659b824113d5 0x310e0008c431171))) (q (q (w 0x283c67dca230155 0x215403480fb1a9a 0x300c39b888b1352 0x22b43f6845f0692) (w 0x21b427b87ef1166 0x1cde000875d116e 0x2134621875d14e6 0x446080011172)) (q (w 0x20644bb893e9173 0x445b84f710da 0x2ddc39b4819825e 0x13145f788a91032) (w 0x1cde000884d1172 0xe6c392857717e1 0x278c07480f105be 0x249c57f8b2f13ca))))))) (q (q (q (q (q (q (w 0xde468188f7123a 0x26a400f87f89033 0x85c44d80d10e92 0x2cbc75a8a7313ca) (w 0x4bc4808d6f199e 0x120a45cc3791a06 0x28ec29e848381f6 0x26a426c89cf0fae)) (q (w 0x24ec082821b042e 0x333c5978eb51142 0x340c262812f14ee 0x20647368a7306f2) (w 0x22e422f812f11f6 0x56a49fc7370d7a 0x4143ed89cf80d2 0x333c53989a901c6))) (q (q (w 0xde426083b90c9a 0x1bd433185f88773 0xca419682130d66 0xca408289ee8653) (w 0x24fc1dcc3b907f6 0xde422f812f0f82 0x1cdc26280010692 0x193427b88b88c9b)) (q (w 0x3ec3e7464d8e6e 0x13dc26989a90b46 0x273a2d1c88314e6 0x134c4d487cf01f6) (w 0x41435e85a310ee 0x266c4378ccf14e6 0xde422f864d10fa 0x134e39b80010692)))) (q (q (q (w 0x20c10381c51b65 0x29cc0a3887502b2 0x229424a81051352 0x3ad457f8ccf103e) (w 0x25aa2d1c34906f2 0xde468184f714ee 0xee427b88fb1032 0x1f041bc845f0002)) (q (w 0x168c45c812f098a 0x1cdc000834908be 0xee6269888709a6 0x256a269c5410ee5) (w 0x100c4bb89110f82 0x25d41bc8001025e 0x25ec61288c88b47 0x29dc10d89590ae6))) (q (q (w 0xde46818b39165e 0x168c35e88fb1032 0xee44ba8001025e 0x1fc467545a38e6e) (w 0x15cc4bd8d951412 0x19361bc8e931296 0x15cc6268dab1191 0x168c079895d028e)) (q (w 0x117c09789750c9a 0xee439b80010692 0x6c416f83a281e7 0x41408981591592) (w 0x51e1838379199e 0x11fc37c82c109a5 0x32fc36c86db165e 0x35b42b988cf1536))))) (q (q (q (q (w 0x3cc439887d10fe 0x1cdc1bc80010772 0x1374082832881e7 0x2bbc515432987f6) (w 0xe421643b98dba 0xfc42f4447f93b2 0x87c5ce810509ae 0xeaa269c5c30c02)) (q (w 0xe8a1d5c6d90dd6 0x199412081bf05ba 0xf441d586f51d72 0x17f42b789eb0796) (w 0x244442f42418b86 0x414105840313de 0x4bc59c8ccf10ca 0x217427b83790002))) (q (q (w 0x117c39b80f31092 0x1dba079c0f310ce 0x329c195420b817a 0x3621d5c2b50572) (w 0x371447888eb13de 0x23cc519832d020a 0x1d4a06cc8e909ee 0x444089872d17be)) (q (w 0x27c410d821701b2 0x1abc36c832b065a 0x237c47286f71466 0x182c47484f70fea) (w 0xca453b88e281b3 0x15cc47584d311e2 0x23bc30580d90ad6 0x22ac3fa812f15b2)))) (q (q (q (w 0x366474800109ee 0x17da194c0f315b1 0x279407480f1096e 0x23942a0853f09a7) (w 0x168e30587f511be 0x12e435d83d1192d 0x279407480f11636 0x87c5cc45f7860e)) (q (w 0x1cde59288f08c9b 0x1d4c2b786ef0bed 0xca4477860b0b46 0x4bc06c838b0712) (w 0x1fd446f88e508be 0x443884f71156 0x33ca06cc0f311d2 0x18142f589ad07e2))) (q (q (w 0xd8400c40f3843e 0x13f437c432982da 0x1ed227ecb2f1c7e 0x192447045a3842e) (w 0x1ed627a8be48ddf 0x2f023e7c12109ad 0x129c08b47f181d2 0x138c27e48198946)) (q (w 0x22e61f185dc89fb 0x1d22464c6bf01b1 0x21d40688217003e 0x29cc4d48ccf1a3e) (w 0x229457f89e5092a 0x12bc0978915103a 0x230443383791d6a 0x406c88c9110e)))))) (q (q (q (q (q (w 0xde418987c0919f 0x132c65c8eaa8f83 0x1b6436d81131a3e 0x13b465f88ff0d62) (w 0x1f0448a895d0ae6 0x221c09788c106f2 0x1f0600088cf1192 0x1dcc3e984890e5d)) (q (w 0xb042f184898cd2 0x25ec26586f90b5e 0x1ac436c86db0656 0x15cc1bc8cbf0d66) (w 0x389c06c48c989da 0x2bbc47f40d98f82 0x181c1f98d288f83 0x2d4c0c644eb89d6))) (q (q (w 0x18141898024831b 0x27bc0c6402586f2 0x333c0a3810512ae 0x279407180f110c2) (w 0x944b1845f0692 0x22ec44088ed129a 0x24dc48488110002 0x3644b280d9025e)) (q (w 0x36606c89650d7e 0x37f20a3c6491c09 0x1bda0c6cab701e2 0x6342a085a519ea) (w 0xe7c16a82dd0e56 0x6361b48cdb073a 0x3c43908d190e7d 0xc6c190830b061a)))) (q (q (q (w 0xda466d818d06f6 0x22ac45988ad0fda 0xb946e9431389ee 0x5240a88eb108bf) (w 0x71422f80aa8293 0x299c719818b15c2 0x215410080fb0106 0x266c45489a916ee)) (q (w 0x364189884d1116 0x22dc00088ab0fde 0x182462a43138002 0x225435e88a1132a) (w 0x21e454d445f8a26 0x227420185731c7e 0x347c22f84e10a3a 0x223c448889706f2))) (q (q (w 0x138418980d9048a 0x190c29f8c9688bf 0x175454880f101d2 0x18241e589e51702) (w 0x144c47186bd11de 0x13843fa88df11ca 0x13f42f188f090f3 0x13f62b98b2f0df2)) (q (w 0x1be427e85e31435 0x3322467c573165e 0x27ac2eb83f70c82 0x150429f84b7192e) (w 0x3c446783890ea6 0x44456c88ef063e 0x15cc71f8a390226 0x21e428e88eb0806))))) (q (q (q (q (w 0x382447288df0fea 0x138406c812f08be 0x226a22fc313060e 0x117c47488799c12) (w 0x28fc562445f8626 0x88411183f90e56 0x1d443a787210f1a 0x2f7a488c1170e9a)) (q (w 0xe8c36c82e10eee 0x15dc0db8371197e 0x340c4888091011a 0x1754486491186f2) (w 0x244648883bb0782 0x24fe033820104cd 0xbd44d48b770fae 0x17ec304859110c6))) (q (q (w 0xa34122812f1222 0x28a475849118426 0x19c1008a8b02a2 0x26a45bb8dd50f86) (w 0x1be24adc8571196 0x256a4bbc47b08f2 0x38c07880e91222 0x138457f899b063e)) (q (w 0x41428984c5060e 0x25dc68f8213199e 0x117c06c86bd06f2 0xb9455449118626) (w 0x256e0a88eb107d2 0x9a470f8151167d 0xec533842307ba 0x2ddc3f182010106)))) (q (q (q (w 0x1cc42f8e171352 0x25ec0df8a4282a3 0x3c40a888c91536 0x100c1838a6101c6) (w 0xde44bb84e11d26 0x3942211cd1f0426 0x217c70b81511352 0x117c21189e482a3)) (q (w 0x364488851d0626 0x2a445f085d48847 0x1af447786090796 0x239418f80f101d2) (w 0x2f7a488c7f511be 0x2341b88d7f0db2 0x1c843a881170122 0x32a2048c72d0e4e))) (q (q (w 0x244447149cf81d2 0x286e27083070a26 0x299c0b883dd177d 0x3ec04184830076) (w 0x26a45bb880b0402 0xe243a988c50a7a 0x214446781130706 0x1cc2b98e3f1472)) (q (w 0x1fd450d851d11d6 0x364097842311ca 0x108e22f84e10626 0xec005895b1515) (w 0x256e10080670106 0x232447081b1167d 0x256c289815107ba 0x20c35e803b14ce))))))))) (q (q (q (q (q (q (q (q (w 0x393c3fc80670402 0x84c42e89a916ee 0x23446678d1f020a 0x2024480892f1336) (w 0x36422f842311d2 0x178c19541518626 0x2a6c71f86f91466 0xc7a211c3790ae6)) (q (w 0x3c44f2445f81e2 0xe8c05e85b092b7 0x8843a18a1b837e 0xdc408b80910ea2) (w 0x333c6818c7f0fe2 0xde427b89771a3e 0x28fe1ae888c9453 0x341c1d18af905c1))) (q (q (w 0x1dde4bb8bdf0eee 0x120c4d48b770789 0x14f43bb8853118e 0xb0451f895b1452) (w 0x1b642b58a3b0df2 0x136426d8e090dba 0x91409784c50f82 0xde4681815101b2)) (q (w 0x13dc66781051a3e 0xb044fe47778626 0x1be40df83f313fb 0x2324211897b1c7e) (w 0x13dc4bb8d030ae6 0xb445544a3f86f2 0x6c40b883a30022 0x14f40ab8a670312)))) (q (q (q (w 0x28a403382010106 0x2ddc4ad8e510fc6 0x385c44e885f1352 0x1ddc749818d147e) (w 0x333c68f8977020a 0x409784f71a06 0xc4c1bc815101b2 0x45c1108b948eef)) (q (w 0x2e5408b495b8122 0xe7466e82dd05aa 0x82e15a820a9453 0x59a521c5771cb9) (w 0x302437b80d70a62 0xc1c1bc8ccf06ae 0x33e206bc3630dba 0x59e1bc8573147e))) (q (q (w 0x82e1d1820b0b61 0x244447889ef11c5 0xd5e18384f70446 0x117c04880e913c9) (w 0xc1c3fa88df11ca 0x4bc475835709ee 0x24647f8105165e 0x23c430b8aed11dd)) (q (w 0x13f42f188e30bf6 0x15cc71f86f9119e 0x3641228b2f0122 0x24627b88df11ca) (w 0xd5e27b86091521 0x23c427ec5fd155d 0x14c626b84dd07e2 0x8a230bc2230e6d))))) (q (q (q (q (w 0x1e3c3b083f509fa 0x238c30b872d0e42 0x1fd446f845f06ae 0x13dc3f888eb060e) (w 0x238c08285308c2f 0x1bc430b8357065e 0x1fd447287530ad6 0xe241c584f7060e)) (q (w 0x8d46be453191d6 0x182405688e313de 0x23c435d85d519ea 0x14fc25889eb192e) (w 0x14c407484b70a82 0x1af4477845f13ca 0x239406c8245025e 0xc1c3fb87f511be))) (q (q (w 0x23ac04883890716 0xec69b83e88963 0x154429d43e98106 0x544258453182e2) (w 0x2f6a258c7770626 0x27ac2ea87950c12 0x279435d84b70db2 0x2b64477845f192e)) (q (w 0x4443a985410a7e 0x15cc2518a391c7e 0x2441c583890962 0x237c4728151025e) (w 0x13dc18983070fea 0xb446e940918eee 0x6c40e283a30156 0x20c50881570963)))) (q (q (q (w 0x393c00580670402 0xc7230bc9a90ff2 0x226c1b48a2901a2 0x41442e8a730c2e) (w 0xc1c4cd88d1199e 0xde44978809025e 0x178c4fe47379296 0x347c6ca86f90ea7)) (q (w 0x23fc4648113037e 0x24bc48088090002 0x23a439b857306f2 0x36418981510122) (w 0xde430b88788e6f 0x120a30bca7311d2 0x23fa241c1710aa2 0x54406c8617020a))) (q (q (w 0x25d4474831306f2 0x23420a8c0910e6e 0x4bc42e815101ae 0x1cdc27688e90626) (w 0x80429b40918122 0x5465398cd281af 0x20744a1818d1149 0x542189c379122a)) (q (w 0x219c1898e6f01ae 0x100c211895c81af 0x35a211c4e10a3a 0x3ec04182010292) (w 0x39bc0a8800b00ce 0x138443383130846 0x14da06bc8f31182 0x20c1008a110962)))))) (q (q (q (q (q (w 0x544082806701f6 0x219c7378ccf103e 0x526460831306f2 0xde4749816712b9) (w 0x35c27b88c10292 0x24406c800111e6 0x344a048c09112a6 0x9fc15640d78c12)) (q (w 0x54635f80908293 0x365437c81bf0ea5 0x347c4bb88c912f6 0xde41838a611d26) (w 0x69c2cd43138ae6 0xc4e189895c8847 0x12c628684e11182 0x28ec211854d0311))) (q (q (w 0x333c082815709b2 0x2bc443a80670106 0x250424a80fd1352 0x230457f84af10ce) (w 0x40a884b101b2 0x2d0418940918122 0x54400080911182 0xc4e39687448123)) (q (w 0x246048815111e5 0xad405c818f0eb1 0xfa20a8c39d073e 0x7403382010d7a) (w 0x23545bb89a91da6 0xda41b18861113e 0x4bc47f8d1f02a2 0xde4408893701b2)))) (q (q (q (w 0x404888bb11da 0x5c42a8818882a3 0x299c01d83dd1c0a 0x3b4c00e82010106) (w 0xad60398b771352 0x36415a8e09113d 0x24447680011176 0x366048815110c2)) (q (w 0x23540a8c36315fd 0x23b400088bb01b2 0x1d6206cc6bf0122 0xe7c05c82b9181e) (w 0x24406c8964856b 0x183c3da8c1c8123 0x2084289892d01b3 0x259c4aa89471232))) (q (q (w 0x36fc57f43e98122 0x230c59c86bd12da 0xb7c4f1442391ea 0x13dc4bd83071592) (w 0x85c2ed8afa8963 0x12c41ca8249064e 0x25b430589e501d2 0x2ddc3ea801f0d7a)) (q (w 0x4bc1b188dd1352 0x229c4a389191042 0x13dc21183071c6a 0x12c647a88691186) (w 0x257c28e840315fe 0x4461895507d2 0x33ea1f4c09112ce 0x24b450789ef0242))))) (q (q (q (q (w 0x1af44b6860b0f6a 0x26a453987d501f6 0x2464410836311ba 0x38d44538823128e) (w 0x14de4b38869060e 0x14dc4af80d90961 0x108c4b883e915fe 0x251c48c882112aa)) (q (w 0x222447a89671186 0x1afc00083490122 0x120c69b82a281b3 0x1f54100808314ce) (w 0x229c46e89a916ee 0x2bfc47a836906c6 0x24400088c310d2 0x164392400181b2))) (q (q (w 0x244000897281b3 0x33747078d1c8003 0x21045ae894e8123 0x358c074883a87d3) (w 0x17642e98027192e 0x326a211c60b16f6 0x18a437a84b1872a 0xda421182390db2)) (q (w 0x4122834f0473 0x6f42d845378c16 0xf4422986179076 0x115c25c86168e5b) (w 0x1cb42ea85d90d6a 0x1af41f4860b0a6e 0x2cf441d43e98002 0x359c37b45378a0a)))) (q (q (q (w 0x1f7230bc6db0ade 0x1cb602088091272 0x1cb46418cb107d1 0xfa600085370c2e) (w 0x253c30bcaa31271 0x1cb411c47379082 0x11645b342398c16 0x430582390e8b)) (q (w 0x240454188308473 0x1bda1dfc3bf0776 0x8e43a9c6db0ade 0x1cdc30584b112ee) (w 0xefc122834f0d7a 0x28ca11cc0010a6e 0x245c3b68bf30aee 0x8e611c83e88963))) (q (q (w 0xfa64158b5d116d 0x1c9407580f11075 0x333c50d89e501a2 0xefc1f483791a3e) (w 0x1cde29b8a431906 0x15402884b1063d 0x22cc0de8ac301de 0x12c6396882b116e)) (q (w 0x6f45618051178d 0x134a3b6c8411be6 0x150429f876d0c16 0x2eba269c3bf0e5a) (w 0x338c4f282df01d6 0xefc35e84d31076 0x25dc10b821b0a6e 0x12c41bc8d1f199e))))))) (q (q (q (q (q (q (w 0x14dc1df82390e6e 0x18a43ca42398002 0x2d7441444b18dea 0x193c13f8b1c89a7) (w 0x154419481271066 0x210a39bc9a90aca 0x15cc120883d13aa 0x62c04188328483)) (q (w 0x17f42f2476d961e 0x1c8c42183f50b8e 0x2fcc37889d50f16 0x2b42b98241107a) (w 0x1db40d881e70b5a 0xd5c07180f1106a 0x26a43f88c831572 0x26bc42088270e6e))) (q (q (w 0x2d7451180010d7a 0x9061b4800109a6 0x238447c864f0559 0x2662269c5650aa2) (w 0x23843fc865f02ee 0x26a458f8b7706b6 0x1cde4d78a231392 0x1cda3b6c6591331)) (q (w 0xbcc03f84d31816 0x16b44e484850ad6 0x226c0de8a230b62 0x26bc120883b10fa) (w 0x8e41b483bf0e5a 0x41f480010a6e 0x20b45ae88d08483 0x90600083630482)))) (q (q (q (w 0xc1c641845f12b5 0x290c641820a87d3 0x1fc40b383e88417 0x286c10581bd1076) (w 0xc8c1bc8d1f199e 0xefc3968a430482 0x8e41b480010a6e 0x49c1008d3682cf)) (q (w 0xd745bb81711066 0x20a441389a9163e 0x9061b480010417 0x1840468c171a55) (w 0xf4c39087330e9a 0xc2c18688071506 0x2b0c18f83e98d72 0x134e0de80ef1272))) (q (q (w 0x10242d78e3f17e9 0x1d343c383d7081e 0x2a0c01187210e3a 0xf5e35c830b061a) (w 0x24e407784d3063e 0x150412081bd1586 0x80403582688483 0x325c2ea88330bf6)) (q (w 0x3a425b8835143e 0x15044f28cad01c6 0x117c41389770a7e 0x20a442089a9060e) (w 0x4191834b0d7a 0x41468f821306f2 0xda41208ce1199e 0x9064f284d280d7))))) (q (q (q (q (w 0x20b407786bd11ae 0x1ae1b1800100d6 0x1fe447c82011551 0xd745bb835b02e2) (w 0x26bc4e482f31352 0x21f471b889b1446 0xefc396816700d6 0x8e41b480010a6e)) (q (w 0x1af4120886280d7 0x1ac412885d01de 0x14dc1df872d0472 0x37f4395406b8002) (w 0x59e66d8d1b1922 0x59c1058e130319 0xc2c18680f10e46 0x266c416831b0642))) (q (q (w 0x8444128001106e 0x305c09e41678002 0x1c8405a8af90e9a 0xc2c18680eb17e6) (w 0x6f418d83211a2e 0x6f44ce83a506f2 0x336c0b3883b125e 0x14dc39683bf00d6)) (q (w 0x2d7441f406b8002 0x149c37b41678002 0x245c3d88bf30a86 0x30ac54180ad07a6) (w 0xc7c35986b91322 0x204c4088909126e 0x218460288d501de 0x227c0b386bd12c2)))) (q (q (q (w 0x441f8b3d06d2 0x20fc4a680ef0642 0x182035c00100d6 0xc3440387210e66) (w 0x12c20b3c6b90616 0x154028891717e6 0x1acc1eb83e90846 0x27945ae831f0a82)) (q (w 0x2ffc0de813f152e 0x20744a1853701de 0x44228965122a 0x1ae035895300d6) (w 0x4fe2b28551024d 0x37420c6c3d1097d 0x9fc154420b8aa2 0x20c22642398c9e))) (q (q (w 0x204c702832914ce 0xbec4cc42419352 0x1e6435d42699322 0x34ac09e434b922e) (w 0xfa61e9891687af 0xdac35e877911de 0x12c618487f511be 0x134e2b28551177d)) (q (w 0x1e522a1c77906d5 0x27c439184b10c82 0x182c35b830b1526 0x84418f8d630846) (w 0x150429f8ad911de 0x1fd446f88e516ba 0x23a441784f901de 0x108e000806b11da)))))) (q (q (q (q (q (w 0x18d424886630d3d 0x18943138641177e 0x313c48b88e30f2a 0x5c452683d30796) (w 0xd744d788ef04de 0x23142588ad906b6 0x1adc35c83091506 0x2144108831f0d66)) (q (w 0x23945ae85410a7e 0x3bc3fb87f511be 0x4476882f09f2 0x1ac474842310e2) (w 0x12c632f8bbe8847 0x23ca27cc2bf0bcd 0x315a035c06b0846 0x2c1425c44238aca))) (q (q (w 0x1cde16c8dc28e5b 0x267a3bbcc291579 0x2dc42368b610596 0x16c307824e8f33) (w 0x21e632a86a4900f 0xfaa076c0ed185d 0x12bc03548b38066 0x382464c6e90726)) (q (w 0x1bd2355c16d0d56 0x331a467cbad169a 0x17aa488c0730c4a 0x1d2c30183f30de2) (w 0xfcc3788cf09273 0x349a4adc74b0c06 0x1792272c4a309ca 0x248a4bdc3bd0782)))) (q (q (q (w 0x272a4cfc3ff16d6 0x275620089cb8c4a 0x12e2375c6eb0bc9 0x15ec67b49e387a2) (w 0xc8c05486bb15f6 0x1bac054457b8946 0x1d9411340a98d5e 0x2f5c6c4830b0ea2)) (q (w 0x128c19186bb0af6 0x26ca2bdc5c307e6 0x57a375c15d0466 0x48c200476580da) (w 0x146c03989cb02b6 0x29346bb80aa9367 0x8cc13249fd8c4a 0x283e3128a4d13fa))) (q (q (w 0x32441cf81931b39 0x152c2ad83289423 0x287e48d8c1a9437 0x286e0b68a1b0309) (w 0x1d62514c1b318d5 0x21c1944a3b8326 0x18c0664a3f9b32 0x2a2e2a4885a94ef)) (q (w 0x1b9a54bc65f17d5 0x37d254dc5590cbe 0x2602557c0190022 0x2fec09e4981807e) (w 0x287c2ad8a84957b 0x2b26590895c950b 0x26a458f8e551509 0x211474f81d5114a))))) (q (q (q (q (w 0x219c4a1881d0b42 0x2fcc0768c46950b 0x13fc1088c41072e 0x250c48a8a8501de) (w 0x1ac43bb40ed903a 0x24e23bbc6d90db6 0xcb2330c95b0cc2 0xc3418e4939998a)) (q (w 0x216a576c0e912b7 0x15642a4884b163e 0x1b41314aef8aba 0xa8616482a095e3) (w 0x37221f6c46907d9 0x12bc2a64b058ca2 0x22d62e688b48a9b 0x2cba29bc5a10a6d))) (q (q (w 0xa447f4b0f8052 0x2ace3698ab291ff 0x139258ec04517b9 0xa456344e58da6) (w 0x7ee00a81fa958f 0x1932367c6cf1c7d 0x1a9c75946018c02 0x1a9e0058ebc8c9b)) (q (w 0x325a1d4c3a91269 0x1b4c27543c18782 0x856616821489d7 0x1ed2244c47b0911) (w 0x26c0bb460d8c1a 0x1ed601487c082ef 0x1b3a0b3c03f02cd 0x1b5430046cf89c6)))) (q (q (q (w 0x1f063048b808c03 0x37a249ac4f51521 0x1b540794a9181e2 0x5de221817681e7) (w 0x28ea2fbc0290bed 0x28ee1cf839d0172 0x2c4e07185111625 0x6640ca8a330659)) (q (w 0x303c359832c8333 0x1b7461c4b25831e 0x48c4224b2f918e 0x10c2f44b3d92ba) (w 0x26041274b41808a 0x180c2fe8926969b 0x15842a7832896c3 0x24f2355c6ab16cf))) (q (q (w 0x195c6e6493d81c6 0x36602980d89703 0xfcc01480a90af5 0x15ee32c84808153) (w 0x1c8413a830d1ab9 0x7ac11587610ed2 0x1e4a115c0290576 0x47c50c42758e4e)) (q (w 0x1a41f18cc68577 0x2a9c4ea47618c3e 0x146c1a280731512 0xdf45a683a48f27) (w 0xe41e1437b86f6 0x286607f8dfa93ab 0x27d25a6c1cd1aa1 0xfb426149f58c4a)))))))) (q (q (q (q (q (w 0x2e6632d86a4972b 0x1aa5cec1010315 0x1b444674baf8052 0x2f0610c824a919f) (w 0x23825e3c6530bb9 0x360c2d74bdb8cae 0xca43ed4bdd88aa 0x33b25f0c8a31352)) (q (w 0x13bc4dc4be58ae6 0x16bc22a848c89df 0x8941118aba9373 0x21da55dc32b065a) (w 0x182c30489291a8e 0xf2c69a4bf18bfa 0x22c25fdc92b17eb 0x21145fd860917e2))) (q (q (w 0x30825fdc37912a6 0x286c62d4c039512 0x7544d48e550316 0x27ec4228c0590ce) (w 0x2fee4b58bfb1c76 0x1e4c443860b01d9 0x23041b988db1813 0x1e4c6f64c0b86f2)) (q (w 0x7e60fc8d34982f 0x202448088b7182e 0x2fec42283791816 0x38ec60289fa97f7) (w 0x2fee4b5884517f6 0xe4c00088c91075 0x2572602c6c50dd2 0xf2c4438b211512)))) (q (q (q (w 0x14f45f8892b01da 0x30244228c0517f6 0xdcc46d8845180a 0x254c1bc88c112d6) (w 0x49c2ae8dd897f7 0x1c54240891b0cae 0xdcc602882d104a 0x120442b4c0997f6)) (q (w 0x34d42e983cb0c7e 0x246c4254c0b9a7a 0x37643738659178a 0x302a610caef182f) (w 0x2fc65f88c050e2a 0xda45778715182d 0x3a825f8cc0517e2 0x21243f0837b122e))) (q (q (w 0x2df4606863f0902 0x34d407886b30776 0x1b142d083210636 0x281e38a8a0686f7) (w 0x182c1bd83691841 0x1c543c98a071092 0x30145fd8c0917e2 0x12046ec8bc286f7)) (q (w 0x218c38a855d1236 0xdee6028bfb06f6 0x280c465860917e9 0x213c2ae8bd1140e) (w 0x30241bd88d70e2a 0xdee5fd8373180a 0x12046ec86571b9d 0x1d7438a884d0aba))))) (q (q (q (q (w 0x2fec1bc8c0506f6 0x37645ed848086f7 0x355442e891b145e 0xdcc5fd837b11a2) (w 0x20ca1bdcc050b42 0x306a3aec0130016 0x156c6de8a310292 0x60c0c5817102d2)) (q (w 0x395450d88750106 0x219c45281d51352 0x70a0a4ceb5103e 0x2a20e1c2e10ebe) (w 0x2574495896f09ce 0xd145448793154e 0x351c4b740a9910e 0x52444380a90bfa))) (q (q (w 0x2a6422837b180a 0x236c36e82b50de9 0x12544bb839d103a 0x30142d083930152) (w 0x2a64b586c506f6 0x303a15ac6250d45 0x3b641cf831b0d66 0x2f44414836905c3)) (q (w 0x20dc38a88250aba 0xdec60285a10fba 0x1a723afc0a90d8a 0x39dc3504837970a) (w 0x15242b586f90cc6 0xb440d88a050b7e 0x146c38a839d073e 0x355c25c48cb8932)))) (q (q (q (w 0x1f045ea863f1636 0x281630584fb0796 0x182c38a88cb1815 0x15ec44a4b859d6a) (w 0x1b9a5edc71510ae 0x2bdc425865915de 0x28145c28bdb140e 0x2bbe38a83931d6a)) (q (w 0x8e437384811515 0x2d6c25f42399536 0x18fc373853d1517 0x13ec5adc3cb0f82) (w 0x26ca5c2c7150c12 0x2ea43ff83451a8e 0xc2c5198c0f1476 0xc6c07180f10d66))) (w 0x25dc2d082d50642 0xe741cf80b915da 0x9b38d8a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1144037463540572278),(4,14942159955973048942596),(8,128657491853445),(12,128657491853459),(13,128657491853475),(14,1008895386771816544),(18,2576158204645751333502592145883142),(20,119),(22,1026937276964839561),(46,9740061028098951421956),(47,9740205143287027277828),(48,9740205152083120300036),(50,8560226109437932511365),(53,9371954912322101698678),(58,756688309946753156),(59,121501941145620),(60,193141617416327572405648146436),(72,144295842289536806560234485352461299458054),(75,14942214005766452543494),(79,1139539363417579677),(83,828762947891437715),(84,623990696393793408221468696600),(85,95668115996806),(95,7969822190145160536085),(98,9371972879435638153289),(101,9445804952208547651729),(107,59380406493244),(108,1582208708279871308746537518120969),(110,8117522257818525302825),(118,5111724349659867376358142926905385),(121,67103352950386161659338793),(132,1764762774112797123438590556241924),(134,58830852235309),(138,10256632915856673923090),(139,10256777031044749778962),(140,5638727773255976118991888419274760),(147,1053962173263577112),(148,819742003801809042),(149,963857191877664914),(150,963870386419851410),(159,9335106465116410019864),(160,35666780062882019517390879),(161,35737148137504),(163,9335119977568653639776),(164,76170628512812054625108009),(165,31435650401717404700057617),(166,16979820644),(168,4362559543),(178,106115087179830),(179,16783288509299440078694212856824537092),(185,14698373279),(186,8302025745498272915603),(187,515045020690834944425465094277),(198,3726656682439264018452),(203,15772115119),(204,4686004453566807531547),(209,797232802361991302),(224,567040618440670128184413626521),(225,1947232653978680747174727237435408),(242,4685909893919766388768),(252,31435797930621904481353734),(253,55616971036922052972101768),(261,9335038892430503157900),(264,5704744985),(266,973052910991620420792683610144),(275,10846928735012546469922),(276,10847144907794660253730),(277,172880392040662180390496417199224594153476),(278,70124191579785292424700040),(282,15503581353),(284,633901773380081941566868267172),(287,819750800968704162),(288,5132004292755456750469421982785632),(289,1035927981531652258),(308,8707705471039989588102),(312,463903200232390691),(314,1338772741642229448518014897012740),(318,842273746907742311),(320,12550791331),(321,13540261456164526620678),(324,3837386664484639416328),(331,486424496904159273),(333,737830399441419373901708017676),(334,59380540940361),(336,100067035119783),(337,1144042962843959422),(338,1053962173263708200),(343,8449590665596907053196),(346,9445804936813304217769),(349,67102282895142189979115673),(355,1076457628526428294),(368,21103887995126834374089446654648451078),(393,1825629815405912092242252031639556),(395,123314529237294834260738094),(404,8043699253277296402579),(408,6899798442230055862412),(414,828762947891486873),(421,540388671790952996629501863867461339758596),(427,454916894853079113),(428,4686022466316049661978),(432,129205167038618),(434,571992890763747369),(439,64683877601354501627150358),(440,436899747295649815),(445,8412670130555909038104),(447,119686534117683002794442758),(451,572022027821768727),(454,12885590080),(455,2555776748051376657561661292544006),(456,2555776747748960717202868393869318),(468,636366167076757216118107848838),(469,4686004453566807679023),(476,65289926931163698564653111),(479,116558433812547),(480,250093812170447533423001124868),(481,887298196832829572),(482,109412279795844),(490,11953868503918762827780),(491,29319919509874975954878481),(495,8449581680390435315910),(499,1044961021390069893),(500,119989614221898740826267654),(501,954875284611965060),(502,125357748953229),(503,1026937276964839556),(506,179226167279687),(507,179227241021511),(508,179227241136199),(510,14362935495),(511,15436677319),(512,15436792007),(522,25389877411821718874406916),(525,292758717542481928),(527,1049460773398061206),(528,828762943059058773),(529,140754468577437),(530,56631627522053),(542,14942340130748496445506),(543,4538430527368699109414),(544,923326993851793540),(547,454891052973998115),(548,252563344060155608334577418256),(549,986377388634980484),(550,1058434982672908420),(552,128657491853447),(554,436900846807654432),(559,5704663045),(563,1067478470241067140),(567,14462706750640181534754),(569,257522056647686170009592332294),(574,869295345208893593),(575,574473094970082794893888233608),(576,1153060608667295901),(577,76472638606797828695203973),(580,18445188629502782599727253331441336326),(582,1513254010118275088),(586,138551351525437),(592,1008921229187940496),(598,14942268070955837972498),(600,76473302901278406086074432),(606,486444290798067732),(608,126456320278593),(617,9335106465118758871104),(622,8523395679932774949014),(626,463922444504834121),(628,423386199433338905),(629,31133418946813199529615398),(631,4685909894469454659609),(636,35667370430758769427734575),(638,531485236082286662),(664,1139532766213791901),(667,116558433886297),(673,1783460640904921132),(678,14832853205),(687,15705284821),(701,1153060607928672413),(702,1947346557157528768147616300138502),(703,14462814860124271362078),(704,15053110669932885622814),(712,837727260957450298),(714,9445881501853448011910),(715,1144037465621479638),(716,1008928926708973726),(717,1144037465621479582),(718,1144037465621446814),(719,1144036915530088606),(721,13958232730961254925734971625667870724),(749,252561531298705554139634515972),(763,166075077070114352216599731842723371999238),(767,56631627522121),(768,495452590638030889),(774,250093207523070283725272326150),(778,69823915659915026832359586),(779,6789226031188942528537),(790,12550676639),(792,4353931559784541732914),(796,3837377679278167236613),(806,4686026994657910317094),(816,3732416491514034475471925037047871),(820,1648378493627318318),(821,1648386740300103726),(828,140754603040943),(830,1144045712696983726),(839,7121267468500743290921),(851,55617007930405251917725829),(852,15369683030),(853,4543787171710048949956116472823955),(854,257520848090868980952139612177),(871,572010484829167686),(881,14757962780147769360442),(885,37388918837542396735250138798589280390),(887,9335119974269716103252),(892,69826371108926),(893,396363501016604692),(910,14351864145614343290884),(911,14352044320389790793794),(912,14499438098204019703812),(913,14647012050793696116740),(914,1582191373794258791636246970105860),(915,14794586003383372529668),(916,14794766178158820032578),(917,14610172612439680614406),(918,4706053881015717925476176705003602),(919,15089787958356128956422),(922,3252489),(923,3726571101399275610120),(924,1004356049123803168),(926,14351918195407746891782),(927,14462598659850004201478),(928,14757800630218742456338),(929,14794640053176776130566),(930,57181383401549),(931,1315893708236805254329856215789287278739849222),(932,207993875130454222513822023684),(933,455617247167162834287646662729),(935,3252503),(937,572022030372397118),(938,3320801259330159706135),(939,3579064689608527888401),(940,237708063293524588112805756934),(942,89070643503128),(943,564564737734765928646009430040),(944,1031448023216103557),(945,3252519),(946,65288783422205408773832849),(948,3219755),(949,12214632502),(950,9334845229950213267601),(951,193133457167108237248782532614),(953,33551602663466231138893870),(954,14905257468874591666192),(955,314473947989610965325421494292),(959,3350845),(960,1582186424452580546205703156662278),(961,4320650957624447180485462869581960),(962,89070240825351),(965,3252551),(966,3285319),(968,106114751643782),(969,1013420429359259801),(970,14610298737421724516418),(971,101167352062115),(972,633896635371543598595803840685),(973,15053020595190753755202),(977,101167351931027),(978,3187055),(979,3219805),(980,3219821),(981,14499618272979467206722),(983,3252585),(986,7969961783589587107895),(987,9445804952208480247977),(989,89070240825423),(990,3800470659438259544099),(991,100616656674969),(992,59380406591561),(993,900808995714924616),(996,774708206148550700),(999,8191327264457341788313),(1002,1144003375592931454),(1003,1026909785281298532),(1004,89070912028804),(1005,1035916984536039526),(1009,963859390498111574),(1016,50583441154067),(1017,7342335617775384059989),(1020,954852191243370580),(1022,126456052408487),(1025,1842007436060737580),(1027,40135395975193),(1029,864780198695960640),(1036,10256772556582583205911),(1049,729666712316706840),(1051,5192881236357561651064624158359590),(1052,69823350923296),(1066,819744202422255670),(1069,128657491853468),(1082,138549337931908),(1084,9445777926760881848493),(1085,138554170384468),(1097,8043573144790947397772),(1100,139099495890984),(1111,1135036311263821868),(1113,954875284611965069),(1114,15906676780),(1116,8707908163812029923461),(1124,1008876143438897217),(1125,5132006763495718749696921298239532),(1127,70126220505434772992385079),(1136,1053962173800874068),(1139,756693258285949060),(1148,65894279507321682803384404),(1149,125357748199465),(1150,14698373267),(1151,4161200150),(1153,4501537034272000925731),(1155,11602029752402043787644045980056605914803732529156),(1157,4501537037571811065906),(1159,62870636635070970534658181),(1160,1013420430231675033),(1161,15369568328),(1163,1787965339372404740),(1165,14698373277),(1167,14295826504),(1176,1876124),(1178,3837377684226439815241),(1180,973056536625236998775969464324),(1182,990910679572062229),(1183,70124191570778093304094853),(1184,138551351410749),(1186,2576158204948905274243567503949862),(1188,7969822186296669536391),(1197,4026695699),(1210,123159665344601),(1211,8523472958),(1212,3468384250457521315862),(1213,531485236149411907),(1214,1153061707239194696),(1215,4058752127206357917737),(1216,29017097570010325697363977),(1217,8523224525002375504008),(1218,17181958319),(1219,905319193217540233),(1220,9445602257235738861721),(1221,986398279959380026),(1222,2150158270771006118228631549427716),(1223,144296506903552030783294527340900364894212),(1224,842268248611356806),(1225,4026982420),(1226,8412616112100734443564),(1227,59380540940329),(1228,8707655931444088512657),(1229,532539),(1230,436884902144081945),(1231,569519521424157798756376035400),(1232,4027015188),(1233,463904850171019305),(1234,140750441783456),(1235,7416383839136856023180),(1236,12550774947),(1237,1049448671051579432),(1238,4058752127205888016406),(1239,12550660253),(1240,126457260343401),(1241,2509082946951342726255773068938427858032066584),(1242,35667370430758769427669033),(1243,574474001664461016659886293110),(1244,101553347939365898644881424),(1245,842268248611332230),(1246,2150158270771006118235229424582662),(1247,4686022498754260066359),(1248,1004422574141300882),(1249,9445804950007913652393),(1250,9445804952208547520681),(1251,1157564200911634496),(1252,954858789118541908),(1253,8302007721203017785480),(1254,58337054131054968682258568),(1255,48384216432659),(1256,69218419556783805007446152),(1257,97318120980524),(1258,887299847174111366),(1259,47834460618772),(1260,574473094970082794893887996036),(1261,574473093789329028645026594948),(1262,869292046204256390),(1263,8560158545546373832840),(1264,828762948092846230),(1265,3726656682439264059469),(1266,450580),(1267,50583374045204),(1268,574469467638996418572978274436),(1269,6913040452),(1270,1026926275069509696),(1271,1040450275608436886),(1272,468429893161099269),(1273,17181958375),(1274,9335065925575891067049),(1275,70126146975197199200444552),(1276,33551602663442038795665414),(1277,138550008356925),(1278,60755311621173496046141574),(1279,8560118009301034098824),(1280,1148557006153908384),(1281,102266124640317),(1282,9445872431976057217065),(1283,1139534414273028249),(1284,572024229395619902),(1285,68009493651589786521206920),(1286,9371810715761507786807),(1287,60755311661705892692476038),(1288,21103441779639673958769359265053474822),(1289,106115221495968),(1290,572024230804963375),(1291,1153027618821636249),(1292,8117540287063193231493),(1293,68008977214817165452148883),(1294,109961364119641),(1295,1135035762649555101),(1296,1040453574143320214),(1297,12550791341),(1298,66497819940297229447889030),(1299,1026913080929976360),(1300,119686534126683053747281926),(1301,69822948237334),(1302,725165861937872960),(1303,1157564206682996820),(1304,97318390186118),(1305,69825297104947),(1306,454910296508039193),(1307,3837319124235667931153),(1308,4353854988144777797654),(1309,1947346554134476421422183438548998),(1310,499958389490360388),(1311,66498963701488990584733843),(1312,1724168240717330734747493656076294),(1313,4685909894469522038815),(1314,1040449724912951449),(1315,116561655046169),(1316,8560248627436069265541),(1317,1044962120432017577),(1318,97318121750662),(1319,1013430327178879174),(1320,129208187412678),(1321,9445872507302671352016),(1322,1148557008972873936),(1323,9335124485565656342697),(1324,1153027618821578897),(1325,995382389537726610),(1326,463910897484898312),(1327,463926290647744553),(1328,64874877435911),(1329,1040457422434017446),(1330,968375087236694169),(1331,9335110950025413558412),(1332,483373),(1333,67627213717605),(1334,65288783381671362860032133),(1335,328785314464317460),(1336,141304223744096),(1337,968376734759198867),(1338,531457195314110505),(1339,62870636594534725597626501),(1340,9445795929614049476777),(1341,455615133428830169469295992983),(1342,9445795942808658911401),(1343,77380587431181601234690196),(1344,5704663065),(1345,396363501956268057),(1346,623989788776839279339251245080),(1347,100616656593046),(1348,118209782292633),(1349,3837377681477392310340),(1350,3136275277845557878804),(1351,118209849516185),(1352,118780356374410377707036678),(1353,3837377679278167588884),(1354,7121267466302190198918),(1355,76473302901278405414985782),(1356,91816200634409),(1357,1153060607928934573),(1358,414379550068875332),(1359,995403825450491986),(1360,463906499706937385),(1361,12349530135),(1362,255045572327589054522597621764),(1363,127005942538409),(1364,9334975835989278490781),(1365,126455314186407),(1366,1278036),(1367,1053962173263970376),(1368,869292046472691846),(1369,463926292795432998),(1370,391847256133091353),(1371,414379549934452756),(1372,50583441154068),(1373,19608202219155280939571775580621897732),(1374,6751904669187528925192),(1375,1071984270166909129),(1376,100616656593040),(1377,46731391868936),(1378,31435650374687562276151304),(1379,3691298838),(1380,1135024760016248900),(1381,1153052362330144913),(1382,1153027619828375721),(1383,869295345141883030),(1384,140203303690438),(1385,129208187412646),(1386,3246874668697624141832),(1387,1071983720276762822),(1388,15369502784),(1389,70125113957525223174881433),(1390,87045795246994351309627408),(1391,4353710854812276760623),(1392,8117346601489669456017),(1393,6789226075175314071710),(1394,4353868500592994476102),(1395,1040434329870999715),(1396,6899875012220888047756),(1397,131403183644834),(1398,5704744979),(1399,5132006748987649566546943311069225),(1400,55617081717386495296479377),(1401,1153027619761234080),(1402,1053968771273293926),(1403,105565599793213),(1404,436900846807425041),(1405,4353827965997123420182),(1406,981896881503576211),(1407,491575),(1408,292183169190877664491053064261),(1409,59380406231060),(1410,15906676954),(1411,869290396399935622),(1412,8560284664479895593158),(1413,11274977320),(1414,995415928669397190),(1415,4161200166),(1416,101167352111273),(1417,68010010282037533673201685),(1418,1153027619761160345),(1419,1044961022464073892),(1420,8707903660212067082409),(1421,468429892288667669),(1422,3763460089245669244944),(1423,15772115117),(1424,50583374045252),(1425,454903697760395289),(1426,4686004453566807547935),(1427,8560262142083443769353),(1428,9445881512850846253229),(1429,140750441807905),(1430,9445881510651353235601),(1431,837769594772832323),(1432,8560329690579020873893),(1433,69822255308815611099938950),(1434,14832853179),(1435,7248601189),(1436,56629010030633),(1437,7895778485578060464195),(1438,1135007721545449496),(1439,9335038892430503157908),(1440,531481937547378695),(1441,7969714099905477402633),(1442,7969822190145161560087),(1443,140754603040999),(1444,1153051262549622895),(1445,1044961020786090153),(1446,68010047171014384816431240),(1447,193137990638882247014325813254),(1448,3615809563917187096611),(1449,123158724812885),(1450,7969885235041178214486),(1451,9445602261084029558918),(1452,1044961020786090148),(1453,77380586976267456704323657),(1454,6174711833),(1455,9445872507302469804233),(1456,125357748199527),(1457,9445728367371623833755),(1458,17181958379),(1459,8154420250116200046739),(1460,7932928714643535429766),(1461,8191327264457341984921),(1462,468429892422901837),(1463,1499271),(1464,995408229403304106),(1465,269896318663066720822047588356),(1466,56523702268096275570393232),(1467,12550643859),(1468,468429892288544793),(1469,59380608049172),(1470,59380608049203),(1471,1053967671761666148),(1472,1139541012483850294),(1473,17114710111),(1474,1139534407561551945),(1475,1058471818326024355),(1476,468430989786685448),(1477,123708011552928),(1478,7099155351487940967603626408411166),(1479,4353823444802960932889),(1480,1013430875927879833),(1481,1744450644276205706123557501714436),(1482,68916889258320926084333709),(1483,17046683748),(1484,9445777915215808430253),(1485,1148524020201029792),(1486,8117526747124300087429),(1487,65289927250954462520598674),(1488,869289847181017241),(1489,101167351980185),(1490,9445881506804203700382),(1491,4381418948600595886251992049705010),(1493,1026943871617933408),(1494,69822948237350),(1495,1144037464883069055),(1496,9445881431478730416153),(1497,125355601207443),(1498,531476438982516743),(1499,2576059158259343650326785458044932),(1500,1053962173263740972),(1501,2150098839976533167854894152990724),(1502,139100435546166),(1503,1053962173263904832),(1504,468430988847112200),(1505,1139541013557887076),(1506,1139541013557887020),(1507,1044961021390258340),(1508,3579064689608527872017),(1509,2576128492272046993798200480104454),(1510,990879889489035277),(1511,140754468700269),(1512,140754468700333),(1513,3837377679278167629844),(1514,3726638666390681493524),(1515,4353895527687310065702),(1516,463926291654434857),(1517,1139534414205222956),(1518,117269383594356077916061712),(1519,123314344747336099095494722),(1520,569518312055557765267955957804),(1521,468429893161099337),(1522,4685909891718998056985),(1523,572010484828954679),(1524,15369666644),(1525,1053962173263822902),(1526,680091923922452488),(1527,572010484829003835),(1529,119688341966159519812812806),(1530,468429892288585788),(1531,574473998380521677947751030866),(1532,48380189507591),(1534,8781695141199869247529),(1535,436899197540278292),(1536,140754603057329),(1537,1035946124346056857),(1538,1008922873286893592),(1539,302093036734689096263195189269),(1543,572024230804463647),(1544,572010485097603098),(1545,269896318663066730167896424452),(1546,5704736793),(1547,1153060607593242668),(1548,427891998285537300),(1549,138554170360012),(1550,139654956302436),(1551,141304223744064),(1553,48384216424468),(1555,10883876259756947587076),(1557,396363501956341780),(1558,53332220174368),(1560,129208120172745),(1561,3579082731499056005151),(1562,48380659310599),(1563,4362444820),(1565,468414496172720153),(1566,46733271195673),(1567,118479416146543790589607942),(1568,3246919713490326421521),(1570,6752183928100768555049),(1572,140750441676849),(1573,139104126533676),(1574,51682885672982),(1575,1139541012483932224),(1576,468399103009759240),(1577,486445941139349529),(1579,140754468700365),(1580,139098422280216),(1582,141304358993984),(1583,4095645585116200509448),(1584,138550948593749),(1585,138552693702808),(1586,468400752277266437),(1587,663568806499373812360031633412),(1588,81000243739666523795619844),(1590,1135009366383534105),(1591,19607695129203419520865495694713159684),(1592,468404601037856803),(1593,138550948044825),(1594,46733203972121),(1595,8117522257819062239384),(1596,59380608049187),(1597,100063477383175),(1598,4501271293853754974231),(1599,50583441154115),(1600,3837107435808707764245),(1601,53332488683599),(1602,783714856385847430),(1603,292766963879583761),(1604,4686022498755333808183),(1605,3837377679278167195653),(1606,1148557006153908407),(1607,1071983718397567139),(1608,571992890830872617),(1609,2109588495269298967992738181750792),(1610,1148544911861424294),(1612,12349530151),(1614,140754603040990),(1615,292185285143085369019565654038),(1616,3136275277845490769940),(1617,61029875048489),(1618,1346637318593495086),(1621,140203236450505),(1623,544755278848768290661585780868),(1625,4501537039771236974642),(1626,8523368657784315240595),(1627,32644834507276465109377092),(1629,572024230268117079),(1630,633902373489015165746366111814),(1632,3837386668332997222408),(1633,1139537164663234662),(1634,14499438109751106387972),(1637,414379549934632985),(1638,534852968530387127012348936201),(1639,69823350890518),(1640,128654404575399),(1642,1135009922045681796),(1643,8707854107422362206348),(1644,14757782585029880373266),(1647,38387490386846387553165344),(1648,5704704025),(1649,436884902143983641),(1650,4685909894469522219088),(1651,35667370430758769427931209),(1652,7342335617775384059926),(1655,572022031244836955),(1658,2576170576490284032236265043787782),(1662,4353854988144777797702),(1663,7969961822626277163157),(1664,127005875265686),(1665,4161200135),(1666,807172572689319261029171650632),(1667,123616244075262640916799494),(1670,21103644591356310488466182758950109190),(1671,468429892288585753),(1672,1148557006153900185),(1673,59380608049212),(1674,12961311746503479386745019325762027524),(1675,1787965339976540166),(1677,436884902009708561),(1679,69823350890534),(1680,973056536625205464232729034756),(1681,4381532824272802590414346522083366),(1682,140203303690406),(1683,35667112131297494145056841),(1685,436900846807162889),(1686,4381532844222661455497714086346886),(1687,140203236565190),(1688,9335106465118356217914),(1689,3246910701343672049672),(1690,57181383196732),(1691,923333042709495965),(1692,51989713908682455394680964),(1693,999917329072070854),(1695,17114833127),(1696,207996898847158477818741964804),(1697,1153027619291373713),(1698,100616656699545),(1701,1144053408405110880),(1702,7969822189595405746312),(1703,8523220017553987543176),(1704,65288746528717261757423752),(1705,140754603008175),(1706,1139532215987470420),(1707,140754468831325),(1708,140754467790941),(1709,968391031162069145),(1711,36541956653704932515147708198584287634233619791890),(1712,1423172670513889324),(1713,204819),(1716,118210453495961),(1719,116560715481153),(1720,129208120033446),(1721,8117526769666905841817),(1722,117658147291287),(1724,70125113957525223174865049),(1725,1144045712898310318),(1728,941305654743367768),(1730,70126146975193350909526149),(1731,572024230268092503),(1733,138550008324155),(1734,8117346603139205382289),(1735,1139539363417530501),(1736,70124486732196270763475077),(1737,8560118007651766509701),(1738,4685909892270431715390),(1739,31435650374687562141933576),(1741,3579082729848782200849),(1744,1153060608667132061),(1745,8153915797474005032980),(1746,468429893161000965),(1747,9371846778646071795783),(1751,8707655931444424056965),(1752,1144036915731415198),(1754,139101106503744),(1755,139102986444973),(1756,129208119943341),(1757,8117553783565471350924),(1758,15906586797),(1760,56628540153878),(1761,454903697760395272),(1763,31435650401717404901384209),(1765,1153060608666148889),(1771,140750441676945),(1772,140754468823260),(1773,66498447125092136012382340),(1774,38387195193896963911598121),(1775,31435650374687562276347921),(1776,71334482607099957166186636),(1777,8117540287063193264261),(1778,47832917008409),(1779,53199119402182096639008866),(1781,54429986775078),(1782,1026937274548166740),(1785,1026937273474383893),(1791,531454995149824019),(1792,292185285143130405016711774231),(1793,15905644645),(1794,1053965472738410592),(1796,4362526765),(1797,140203236335814),(1798,572013781484757033),(1800,8634058123378244501636),(1802,1582206226354241226135316910358532),(1804,9445881513402145833161),(1805,125908443381844),(1807,1053962173935091798),(1808,15436783718),(1809,869290396399902854),(1812,9445795942808658911377),(1813,12953501750),(1815,140750441873577),(1818,4362485805),(1819,954868686601748541),(1820,6862918458832794951741),(1821,138550947881021),(1822,7416433385879851180166),(1825,55617340003333672759754888),(1828,842268798367170694),(1830,69825297104956),(1832,7895936133009253769302),(1834,1134996177076560021),(1835,2576168112700570624422408457125954),(1836,127006882062505),(1842,97317987090473),(1844,5704744965),(1847,16912957505),(1848,139650460008493),(1849,64079451742694310860136532),(1851,139104127500332),(1853,729669461565677652),(1855,900805694293991495),(1857,139654956302420),(1863,139102583029846),(1875,139101106634816),(1878,572010484829167638),(1879,76473192175779617627676768),(1882,35738289020969),(1888,292766964148076561),(1892,76776124651994073097543806),(1898,1338772745269375909803418336673796),(1900,1947304460244021115265403127529478)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475657 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x232e4d988cb17b5 0x281c42489f51095 0x232c1b48bdb0932 0xdec6028aef170a) (w 0x2282465c75f0152 0x218c2ae8bd11d6a 0x2c4c4ac49b38e2a 0x63c6078c4d0eee)) (q (w 0xda476c839f0326 0x2f4449388a109f6 0x218c0ea855d140e 0x1c544d98883068a) (w 0x232c40a890d1276 0x30142d080a90ebe 0x20a2054c6c506f6 0x20942ae8bd11c12))) (q (q (w 0x301441588450e2a 0x9636280248327 0x22c20a4c1491cdd 0x213438a8a07140a) (w 0x86c59289808ebf 0xb6412483a3049e 0x232e4bb860b0d8a 0x1aec3e885c50cd1)) (q (w 0x85c0748b1b0012 0x347c4f2845f1946 0x1d7c6818025060e 0x25dc60281930292) (w 0x15ea4d9c6c50c16 0x214c44889f58e2a 0x1dcc1e885d4940b 0x1b6436d832b0436)))) (q (q (q (w 0x944d986b30d5e 0x232c50289771a06 0x64c0a485a10ebe 0x963628c050c16) (w 0x27942ea80e9131d 0x1b6c19589f1042e 0x1bd435986af0db2 0x340c4658a05004a)) (q (w 0x182c4bb81490ebe 0x64c3628c050b42 0x281c5c288b0804b 0x64c602884d1182) (w 0xae40e141498152 0x70e05c86f5181e 0x26a40828e551415 0x219c0398e3b11fe))) (q (q (w 0x24fc43a475f914a 0x26a41098e551436 0x25bc30d8e3b1a3e 0xbd43af892b0bfe) (w 0x219c0ea8369114a 0x64c6028aff110e 0x5241bd80a9004a 0xe7c5928ed88ebf)) (q (w 0x232e68189770d8a 0xdec602893f8b42 0x15ec424498f8292 0x1d622bdc71510d6) (w 0x70c59286b315be 0x25dc1ce839f0172 0x16844c786c51a06 0xdec0548025180a))))) (q (q (q (q (w 0xfbc48841498292 0x8e45c2820117b6 0x213c32c82f51536 0x15ec38a83631096) (w 0xdec0c9802506d2 0x524602875f0152 0x64e48d8bc4804b 0x2f446ec86e7111a)) (q (w 0x1c541b180250aba 0x30143af814906d2 0x232a0a4c96b004b 0x15745e888a106d2) (w 0x30142d081490e2a 0x218c05488bd06f6 0x2a64a98025804a 0x39ec0c58a1b1ce5))) (q (q (w 0x1b1417041499352 0x24bc1bd8c050b42 0x2f420e1c0251012 0x16840e1889b145e) (w 0x217460280a90aba 0x52444d41c3804a 0x15740e183691c6e 0x20ec42e81d50152)) (q (w 0x966028393004a 0x92054c3db178d 0x70e42281498d7a 0x198211cc28506b5) (w 0x2574495896f09ce 0xd145448793154e 0x30141bc86c51182 0x46c37542858386)))) (q (q (q (w 0x13452689e904d6 0x1cc4e58b4d13ee 0xd14310851b0ec2 0x3134547895c85c3) (w 0x16843ac8a3b031e 0xb541cf881d1286 0x30141a2839d05ba 0x24fa0c7c2850386)) (q (w 0x63c4608c05050a 0x23041098d1e831f 0xbd403982e113a2 0xd140e08866850b) (w 0x22941428aff1182 0x70c0128c05031e 0x7064d487da831f 0x8aa142c9a91115))) (q (q (w 0x1adc35c860501e2 0x2a1412382950642 0x26043ac80af0636 0xe7446d837906fa) (w 0x16841d283651922 0x207448a8943180a 0x8ae0c7888705b2 0x17ec1f38a1b0881)) (q (w 0x26a45428a1f1caa 0x941b988db163e 0x70c43381d5103e 0x284472642e1980a) (w 0x250c60285a105c2 0x22940c78887103a 0x22ca0c7c1490456 0xac45ac822b88d2)))))) (q (q (q (q (q (w 0x188432a820305ea 0x3632170c88713f6 0x14f40b6899103b2 0x13fc1038ab910ea) (w 0xdee07789a9103e 0xca44ae853d02e9 0xf6c4eb84bf10ea 0x187c5ac83c707c6)) (q (w 0x317c2be41759352 0x6cc1cd86f50dee 0x183c02d8a8d01da 0x1ddc1bd81751256) (w 0x207443380ef1882 0x23242d08943122a 0x27ec71d86c509fe 0x5d443340ed8d7a))) (q (q (w 0xb84443820301de 0x1af471d89fb01da 0x1b1427f88c9095e 0x3b425786c281db) (w 0x1de03b86e681db 0x1c540bac6591b95 0x12046ec819285c3 0x1c54170884b0aba)) (q (w 0x1b1446480ed06d2 0x2bdc4fa8a0281db 0x23241c980ed1c76 0x1c406640ed8d8a) (w 0x3b607682108327 0xb865f98a291d81 0x13a21bdc3c10ba9 0x18ec668437d8ad6)))) (q (q (q (w 0x241440689bc8af7 0x198629c89c08afb 0x64a361c6c919f9 0x24cc2be4193949a) (w 0x1bae48d80108afb 0x2e620bbc1771331 0x63217dc49705f6 0x156c4b2418d8a82)) (q (w 0x1a1c380475990ce 0x1c24381475f8e12 0x1dde62687618ad6 0x5da3c9cce11181) (w 0x246c6de8a31092e 0x5a41ad82770156 0x2f146ab417786ba 0x15ac2c7866f0b5a))) (q (q (w 0x1f6e38487030e02 0xce419f8257069d 0x22ce3848bd084af 0x1a6a465c65f0545) (w 0x10aa329c6530c3e 0x18cc0f8491180e2 0x2f0a49fcaa50bce 0x127453c49778c92)) (q (w 0x263e4c280aa9303 0x3060c480c10309 0x246c66a81770021 0x207c1c98941163e) (w 0x12dc1bd49b38422 0x31b24e0c5410a7e 0x222a4d9c8671366 0x272e1088ce106d2))))) (q (q (q (q (w 0x272c0bac70902e9 0x19bc31e49cb9366 0xda442549d184fe 0x2816670884c93ef) (w 0x1c042b2866f1771 0x282e48d8709182e 0x8444d9836902ea 0x37c12b82fa9423)) (q (w 0x6ac33080ab15fa 0xd7438487030a72 0x4bc50889f71446 0x272c1088b6f0726) (w 0x5d450140df9366 0x37e10889b301be 0x232a0bac9f512cd 0x1f541008daf14ce))) (q (q (w 0x7640c3820b02da 0x1fc4d489671a96 0x2a0a105c2f310d2 0x25b435c81670046) (w 0x3bc48c8203063e 0x2b4561876d1112 0x208c4c884ff05e6 0xd8c46e888910d2)) (q (w 0x37c4b98369114e 0x82c0de80ed0422 0x25cc41188891322 0x23741b488a710d2) (w 0x3b406f821106c6 0xda40ba88a68047 0x37c108897310d2 0x3384461861701da)))) (q (q (q (w 0x4bc0118245069e 0x8e07680df0726 0x134206fc2371929 0x36ea076c1050ad6) (w 0x43c4ae41678a9e 0x82e011895282eb 0x95e23d82830cd5 0x17a2141c1911a65)) (q (w 0xbee36483f30c06 0x2d3a2a7c19d11fd 0x18841364617872e 0x232e02489488edb) (w 0x24d24a4c61b15a1 0x2a4c07480f11382 0x13d61e584f50c12 0x7ea43cc62110f1))) (q (q (w 0x3e435541fb845e 0x132c0898b1c8d57 0x4442ed4935899a 0x139c2518c4d0996) (w 0x4441fb84ce8bb7 0x15e43ca898d0f16 0x15e627384a30bb6 0x70e0e186bf1089)) (q (w 0xd724d9cbaf11e9 0x272e4c787030356 0x12c24fbc6ed0d75 0x1b7464444b18c9e) (w 0x12c6258888e9423 0xf861f083d91c21 0xcbc195819b022d 0x1c8402984169437))))))) (q (q (q (q (q (q (w 0x377c4de873f090e 0x47608e84da882f 0xa418486dd0d75 0x287e07189e4890f) (w 0x11a6019846907dd 0x245cc6231171 0xa426a8a4f0b1e 0x27843c1815a8b1f)) (q (w 0x14341a281231ab6 0x139c361415b80e6 0x256e072895a8f07 0xcbc1618111082d) (w 0x1adc2e585c91bd6 0xbec57285eb0aea 0x1b2410f83f309d6 0xf646b944178c1e))) (q (q (w 0x19b434e43d98ac2 0x2f412744eb8c32 0x2f60dd80550b62 0x21922b0c293100d) (w 0x20c5ce46c993ea 0x28be0b88be093c3 0x9ce10b8ca504e5 0xd141178af11581)) (q (w 0xbbe17783ae9477 0x1662527c19f0999 0x1b744df4a678356 0xae01580cc937f) (w 0x54e2158153084d 0x299a541ce2112a1 0xd74381891b1806 0x2194260896f0e12)))) (q (q (q (w 0x130657f88bf0b42 0x130442180231505 0x388403544c192e2 0x168401484c10dd2) (w 0x274457a406b8726 0x25c445985510aca 0x196435f89511192 0xda443288d91146)) (q (w 0x1ac014896f06c6 0xa41a5406b8b42 0x13060338d848697 0x27463888a591581) (w 0x18943518d7b1301 0x25ba04ec49d013a 0xd1c1d74a678e2e 0x39241818d42950b))) (q (q (w 0x1ac47888651036 0x2bd4211896e9537 0x2a6c0cb88651236 0xec41778b068847) (w 0x210c0e989a485df 0xd9c451831f01de 0x23c435f89510636 0x108c46c830900d6)) (q (w 0x23c4533886512de 0x1c34380406b80d6 0x3d407d81c08847 0x1cc1a3826c8383) (w 0x2a6e0368ac094cf 0x228a561c70d0e05 0x206c17746c98d92 0x219403589630e36))))) (q (q (q (q (w 0x38844a8802311e2 0x35645bd4adf9086 0x2bc63058aef9572 0x2bd60358cc312c5) (w 0x1b9c442863f1605 0x25a44f288bf0682 0x23c438c80ef15be 0x1ac4b188430046)) (q (w 0x210e4b786bd15ea 0x2a0a442c2ff0765 0x1b244b148439086 0x1b2646c8a6900d6) (w 0x281c4b487c11251 0x210c03589630ca2 0x1ac4b184810c7e 0x63c4b8870b10ca))) (q (q (w 0xda44a88843025e 0x120635f806b12c6 0x6140438083145d 0x7542ae81c10316) (w 0x228c421806b12c6 0x706364848110ca 0x25ba240c66106b9 0x1f044b441c18382)) (q (w 0x25bc37386bd0c7e 0x19845c889288cc3 0x1c6457a86bf12a2 0x258c42181c111e2) (w 0xa2a035c96f00d6 0x4c3ec41c18036 0x522145c0150016 0x1b263fc86618046)))) (q (q (q (w 0x210e00a800b0026 0x1fba0c7c023031d 0x19bc22847ef96de 0x228e35f881e90cb) (w 0x55a45fc6bd102d 0x1fdc0f088d9943e 0x135c2c488231086 0x13fc40788130fbe)) (q (w 0x1afc3fc84e709ee 0x5400580490026 0x13843f7804d008e 0x2d542d64813903e) (w 0x204c026804913ce 0x210e50f87ee9047 0x264c1b488b30f91 0x1fbc00a80130016))) (q (q (w 0x17ec4ec880091e3 0xf440b837b09ea 0x3a40268047100a 0x4c00587f901e2) (w 0x23c425b86bd002a 0x207c0e9880b0002 0x14f42a0853f0fb2 0x228c3fc801d0d96)) (q (w 0x1fbc00a80130016 0xda4318809086f7 0x1ac3f58aa50bca 0x205c3108d2f1696) (w 0x20041e5840d080a 0x15b41e384530852 0x41a484a31642 0x135c0e9880f1016)))))) (q (q (q (q (q (w 0x3c42b584850fb2 0x1fc441185ad0b62 0x6c442188cb06f6 0x1fec402803d0092) (w 0x1b2c191804d008e 0x228c3fc8307003a 0x1fbc00a80130016 0x210c0ab40919026)) (q (w 0x24602380490122 0x1fba1bdc60b117d 0x228c4e4440d93ca 0x28404c80ef0c63) (w 0x10363ae840d0146 0xc7a048c0150122 0x6ec1eb475d81d6 0x1c0c344870687af))) (q (q (w 0x208e02d8b888d13 0x26fa206c0150819 0x1b8c2fb48cb8ae6 0xf42b9856d0e52) (w 0x17de3f787fb100a 0x2d3c39282d30491 0x31342d6814b0226 0x4345b689c10bee)) (q (w 0x3c407486bd102e 0x1f9c1bd8a6913ca 0xf40248155068e 0x7402387fb100a) (w 0x74c1c987f9025e 0x4c00a87d9081a 0x1fbc40988a30016 0x52e3f78a1f0fd6)))) (q (q (q (w 0x17de02580471399 0x92412580b500bd 0xf439a8723042e 0x92a371c7ef0ff6) (w 0x206a39ac249016a 0x1fbc026821f1c16 0x2c3c39a837e809b 0xdac46587d5009a)) (q (w 0x279407486e30ef2 0x17dc3f3837b15fe 0x74402803d08be 0xe4c3fc840d025e) (w 0x100c0058013002a 0x228c04884c50a3a 0xa343f786cb060e 0x1af4106404d8296))) (q (q (w 0x27940718155068e 0x1fbc0238049009a 0x4c00a87d903a6 0x552026c40d0016) (w 0x74c0238049143e 0x22fa0a5c40d0fde 0x52c1a387e70c1a 0x1fec402803d003a)) (q (w 0x4c00588a30ff2 0x2442898801002a 0x1f64026880f081a 0xf60058013002a) (w 0x1363f783230691 0x1a9434e846310c9 0x1f2445986590e12 0xc6c71c8369167e))))) (q (q (q (q (w 0x13412d8261060e 0x2c009880b0002 0x5543f786cb002a 0x13620680470092) (w 0x1144133875f1651 0x34dc17a87090aa2 0x402580471166 0x103402687ef0d96)) (q (w 0x12c71a87ea8097 0x2c009880b060e 0x5541a487ef002a 0xc8c20680470092) (w 0x15445d240478fde 0xa3445987090fb6 0x7440980010142 0x1b2c00a800b0026))) (q (q (w 0x103402381b10fde 0x11c70487ea808f 0x2c009880b0fb2 0x210c3f7803d002a) (w 0x27d43e4403d903e 0x1fdc0ed8b8a808f 0x29fc6574049807a 0x12440f87190aba)) (q (w 0x76c04c800b0fbe 0x1fbc670803d0fee 0xd32024c7ef143e 0x12e1d983b105e2) (w 0x28404c80490c61 0x2c00987d90146 0xda40234049802a 0x540058013103e)))) (q (q (q (w 0x12401e828b15fe 0x191c34d400b8fde 0x56309806a8027 0xffa01ec98300d5) (w 0x177c33e40478bbe 0x1362ef84008093 0x1aa048c67100d5 0x17d403540998bde)) (q (w 0x28e2f8806a8143 0x1aa0a5c5f300d5 0x177c121425b8bf2 0x9862ef87fc8487) (w 0x1aa145c61900d5 0x186c035437b8c3a 0x8de11b806a87ff 0x1aa200c66d00d5))) (q (q (w 0x19ec035440d8cee 0x17be339806a88a3 0x1aa1fdc3fb00d5 0x8c4035423b8476) (w 0x17b62f6806a8463 0x1aa11ec23d00d5 0x298c03545f193de 0x17d6568806a8be7)) (q (w 0x1aa2fbcad700d5 0x2c6403545f99496 0x18662ef89b08c27 0x1aa11ac23500d5) (w 0x323c035461b97fa 0x18c665a806a8c3b 0x1aa336cbf700d5 0x27cc03546719a7e)))))))) (q (q (q (q (q (q (q (w 0x19de569806a8ce7 0x1aa33dcc3100d5 0x340403546158c2a 0x1b8e55f806a8cfb) (w 0x1aa3afcd5300d5 0x291403547db9ae2 0x1f9e4db806a8fbf 0x1aa3f5cae700d5)) (q (w 0x36e403547ef9442 0x137626e806a8fef 0x1aa3fdc5df1555 0x386403547fd9956) (w 0x20165a3806a9003 0x1aa407cb3300d5 0x2cb403547b78f6e 0x205e598806a9027))) (q (q (w 0x267a40dce5900d5 0x2a9c035481f8bbe 0x2196528806a9087 0x1aa451cd4f00d5) (w 0x37c03548bf919e 0x232e692806a81bf 0x1aa467c94900d5 0x177c04e406b89d6)) (q (w 0x13ae35f87f8813b 0x24422efcb9f09b5 0x13aa478c625093a 0x1b22275c8750046) (w 0x303c2d646c98d7e 0x38ac45549118aee 0xa1614288a89253 0x8fa1f2c3e51bc1)))) (q (q (q (w 0x2c0554949858a 0x254600589908157 0x1e424b1c00b1375 0x2c16347918016) (w 0x25a60058a30858f 0x11024b7c00b1529 0x2c22644418016 0x25c600589e8889b)) (q (w 0xf0a225c00b0895 0x2c55843c38016 0x26460058a4c9307 0x2d5a4cfc00b160d) (w 0x2c5b449b18016 0x68e00581a2936f 0xea24ddc00b13b9 0x2c40743a98016))) (q (q (w 0x27260058d2c901f 0x28924e6c00b1c45 0x2c71e49d98016 0x9a6005826893bb) (w 0x27f24f4c00b141d 0x2c0c949ef8016 0x263e005898e8327 0x27520bbc00b02ed)) (q (w 0x2c64249d58016 0xf8600583e093e7 0x16524e5c00b1395 0x2c72445958016) (w 0x2e00582ee93eb 0x92c15b80b51c29 0xcbc59c819b14be 0xbbe10f83070052))))) (q (q (q (q (w 0xb140d280c70155 0x2b12063c3af0762 0x3c41e049fd80ae 0x43c5154a07939e) (w 0x287e08f80aa941f 0xd144214a218d4e 0x25944648a70944b 0x26ea517c94d0052)) (q (w 0x29161a38a31867a 0x2594517871711d9 0x20141688a5e945f 0x2d4c5ad4a4b8766) (w 0xbbc0354925924a 0xd0c4fa88bb0606 0x204449b83b1032e 0x20fc1c98a2d0806))) (q (q (w 0x368437385511c0a 0x170c17c806a945b 0x23545348487113e 0x38140788b1b145a) (w 0x1b9c29e85511572 0x14944c64a2d9b42 0x9c1e885c501d2 0x17642e98b7b1c0a)) (q (w 0x18fc324865718f2 0x242449b8861145a 0x1b9a484c9251022 0x27ac31f867b1d5e) (w 0x38c25a8a7f0bb2 0x25841228bab124a 0x27946b488ba896b 0x28b425a8860945b)))) (q (q (q (w 0x259c4a6890912ea 0x20fc35e8bab12c2 0xd0c5cd44b5848a 0xc1c22f82ee9213) (w 0x25d468888ba92eb 0x2eac49284030ce2 0x91425a86bd12c2 0x25344b28811126e)) (q (w 0x218225ac83f145e 0x12d444082ff1312 0xeca25aca2f107e 0x2fb2094c129034a) (w 0x8dc01e833b009e 0x195c48d8146834b 0x14f418486e711aa 0x3bc55c8861063e))) (q (q (w 0x28bc4b2894d09fe 0x2d947024147896a 0xcee37385510aca 0xa447688c912ce) (w 0x227c1b48d12896b 0x2eac25a863f0cb2 0x9144a688ed12c2 0x28bc0a388610d7a)) (q (w 0x196444f44b592ca 0x246c702481194d2 0x24964b2864f0cbe 0x38140b880c11395) (w 0x235432b86e51bb2 0x259c4b28a2f1022 0xa40a388ed1192 0x3064a6886101c6)))))) (q (q (q (q (q (w 0xcea00ec2010039 0x259451788610182 0x51c47688c912ce 0x902060c94d0052) (w 0x15442b28a73003a 0x2a2445d401d9352 0x8c41f831d060e 0x227a120c94d11da)) (q (w 0xda443088d5003a 0x279c4ab824106c6 0x8c41f86e70a7a 0x227a00ec94d11da) (w 0xda443088d5124a 0x30400e88ed06c6 0x28bc0a384b51102 0x17f4338424192ca))) (q (q (w 0x19444b08d130677 0x253401488c912ce 0x30400e82410c7e 0x51c47684b51102) (w 0x259435f8965145e 0x56c0238d5a803b 0x8a40838c268183 0x5720a3cbad1456)) (q (w 0x100434e415b939a 0xffc38b82ff0c92 0x12d6200863c8483 0xd741d882eb0345) (w 0x17c2175c341075e 0xffc0a548118a16 0x218604886fe907f 0x1e4208ec3fb0239)))) (q (q (q (w 0x2b6a0e5c3af0396 0xd044214881868e 0x203c03983fc913f 0x1d9206fc34501be) (w 0x18946bc476583ba 0x90e16682429177 0x204a464c3450f45 0x2b3a409c9811c06)) (q (w 0x23564e6823314f6 0x23b617982e50155 0x2f62492c343075d 0x27ac49bca5d0812) (w 0x1dc451482e2929b 0x196c1f242e38172 0x40e1884687cb 0x30d468b47718052))) (q (q (w 0x255e0de850506d2 0x2eba4b0c6f10b59 0x1dc40118e830d7e 0x20e458f88da92cb) (w 0x25cc452801d037a 0xf924b3c9650ee2 0x278431681e70192 0x59c4b3855f1836)) (q (w 0x1aac27580830202 0x8c4a988a51352 0x6f44b9883911b6 0x7401480010ee2) (w 0x255c170400192ca 0x26741d282b702cf 0x25cc48a800106d2 0x6f46168c3512ca))))) (q (q (q (q (w 0x600e87710a0a 0xadc6168c3502cd 0x6f428283a5133a 0x79e35f886682cf) (w 0x44348001175e 0x23cc35f89b28003 0xe0c45f40018002 0x11dc23d85e485c3)) (q (w 0x11ee35e894287cb 0x2202355c4f11a4d 0x17f41f2477185fe 0xf96014847b1276) (w 0xf942e1847b1275 0x24bc35f894287cb 0x1c5c595447b89f6 0x24ba41cc943185a))) (q (q (w 0x10441e588818d7e 0x11d435e893b0c12 0x11d623d894308ee 0x9223dc3fb0141) (w 0xbfc54248bf8d7e 0x1eea49dc717125f 0x1eee00d80190022 0x24abc4f71905)) (q (w 0x294a000c7090e2a 0x145400e49658802 0x1c6638c801c8a2b 0x720edc1db0039) (w 0x1c2c00e47138e26 0x1c5638a801c8e17 0x722aac5550039 0x1c6c00e45178a2e)))) (q (q (q (w 0x15762ae801c8e37 0x720ecc1d90039 0x155c00e41d583aa 0x1c3e387801c8aaf) (w 0x72247c48f0039 0x156c00e45598ab2 0x154e2a9801c8ab7 0x72249c4930039)) (q (w 0x161400e45898b12 0x161e2c3801c8b0b 0x722c6c58d0039 0x16cc00e458b8b16) (w 0x126624c801c8b67 0x7224dc49b0039 0x127c00e45b78b6e 0x146e28d801c893f))) (q (q (w 0x72287c50f0039 0x142400e45118a22 0x16d62da801c8a13 0x720f0c1e10039) (w 0x152400e45478a8e 0x152e2a5801c8a93 0x722c1c5830039 0x73400e41cf839e)) (q (w 0x7260e4801c839b 0x720f1c1e30039 0x170400e41df83be 0x16e62dc801c8b83) (w 0x722ddc5bb0039 0x16fc00e45bd8b7a 0x165e2d08596803b 0x16622cec5a10b39))))))) (q (q (q (q (q (q (w 0x16842cd45998b42 0x12862d084a08b37 0x15a22b3c5a10acd 0x168428f45698b42) (w 0x148e2d085228a3f 0x228ec5a10a39 0x15546aa40018e2e 0x16fe28c8a188b43)) (q (w 0x194a4b3c6211695 0x1b444df46538922 0x26763688a1092eb 0x1d9208ec5130239) (w 0x18943b84765868e 0x64e04d81928ee3 0x72a281c50313f9 0xd1c42141cb8686))) (q (q (w 0x23561a388d49367 0x3b520ccc6d10331 0x181c41149bf8086 0x1aae36986aa8c0f) (w 0x2c92306c4750c19 0x11d427a48238322 0x6460c8861689eb 0x1d2a30bc6d71269)) (q (w 0x1b441dc474b8d9a 0x24d636a8aba8773 0x24fa2edc6d70bb5 0x25943dd4007800e) (w 0x255c2ac84990a92 0x1eee14588810a7a 0x24fe28d81e10b81 0x138428786c31265)))) (q (q (q (w 0x1a8a499c47908ee 0x2ac3c886a38bde 0x17040d381e312af 0x126449989e18b72) (w 0x26bc46649338516 0x20e442c879114d2 0x36dc44b893309ee 0x1eee38b88810f76)) (q (w 0x11de23c84770f05 0x10bc21684610021 0x11e6257866088c3 0x251a330c58916d5) (w 0x10dc23b857d0ffa 0x23c04a80930866 0x8c0a488810872 0x1eec4728881095e))) (q (q (w 0x23c23a891c811f 0x24e24c86a4811f 0x1b9a047c3e5011d 0xfec69d40958ab2) (w 0x23e04789428293 0xfec33d83e1084d 0xf8624c85150b06 0xf961fd850f084d)) (q (w 0x10ce4148023111d 0x2c52214c49b0851 0x368442e41cb8396 0x6c00886c8886f) (w 0x25221ccbbf0032 0x5c10440958e32 0x124c2e04475801a 0x2f9c10b8b9288ef))))) (q (q (q (q (w 0xe422becbad1456 0x23c5db4391811e 0x1cae047872a8d93 0x1cf23c1c08f0f29) (w 0x23c04b473d811e 0x1cfe047873e812f 0x1cba3a1c08f0e85 0x23c3cd472f811e)) (q (w 0x1e6e04787aa8f2b 0x1c7a394c08f0e51 0x23c21e471f811e 0x1eae04789bc887b) (w 0x2fca3ddc08f187d 0x23c63747fd811e 0xdfe047837e9073 0x4223a3c08f0e8d))) (q (q (w 0x23c1c74109811e 0x1e60478078871f 0x1c9242cc08f1a29 0x23c5ef4725811e) (w 0x225e0478d5e9103 0x1e02466c08f169d 0x23c6834781811e 0xf0604783c091cb)) (q (w 0x1dba48ec08f19e9 0x23c06c476f811e 0x24ce0478d0c81b3 0x263249ac08f1269) (w 0x23c4e04943811e 0x1e0478006928f 0x15e20c8c08f0321 0x23c2244579811e)))) (q (q (q (w 0x105e04784168893 0x281a177c08f05dd 0x23c171498d811e 0xb8e3278a96811f) (w 0x4a327c1e31bad 0x1e343dc40138802 0x26f63058c1c8f1b 0x18fc32885d312d9)) (q (w 0x13fc54080770d6e 0x1da4dec9bd01de 0x307c4de49c181de 0xf824dece830046) (w 0xf861fd8d3b0516 0x1c6c0f181cf12ad 0x10bc584802c92af 0xfec4ab83e50b82))) (q (q (w 0xf9624c828b0a1e 0x166a4fec49912ad 0x2fa46f64a078a72 0x156421c4a11848a) (w 0x1f343344a198a92 0x1c603882669453 0x24a516c5890e05 0x76c1d940938c4a)) (q (w 0x293624f801c945f 0x10ba528c63f132d 0x65c4fa4a538932 0x1eb252ecdd90ad2) (w 0x1bba38fc5450e3e 0x78c05546ef8cae 0x25a435041e3839e 0x298e1fd8b0c8f5b)))))) (q (q (q (q (q (w 0x29e239cc4850e71 0x16343814a7985ea 0x2a0e1fe809894f7 0x1d2e27885730e95) (w 0x27254acccd049d 0x2a643ed409d8602 0x23843778436952f 0x2a962c28860886f)) (q (w 0x339a0ecc1d90155 0xda469a4aa78c06 0x2ac601383209557 0x2aee1ff82370ced) (w 0x6741608a3d04ad 0x2bec55985e5146e 0xfcc2e183cb09ca 0x28f64d789ba946f))) (q (q (w 0x26da55fc235133d 0x338442349b79622 0x2c440554ac59186 0x27655d8345013a) (w 0x346c305805f049d 0x1ccc04e888905b2 0x230c4968721135e 0xd5c73488dd0616)) (q (w 0xda4534831b1c12 0x8c42389191042 0x237204ec4f70fe2 0x3b22399c99b163e) (w 0x246c15149198aa2 0x39c448c86e70cae 0xa8e48c8bd1114e 0x24660ea851b0b81)))) (q (q (q (w 0x37641514abb8932 0x211c49288c295a3 0x198c4de86011187 0x25b453c86a11112) (w 0x192417c806b0d7a 0xbbc46149258546 0x1ac2fe8821137a 0xa8c32486bd12da)) (q (w 0x2a0442348c3925a 0x117c46188891312 0x12744a888dd0612 0x2b442b18955124a) (w 0x2972492c92d05f2 0x29a446188dd0606 0x113c222807701e2 0x25546ec855d09ee))) (q (q (w 0x192449288a70d7e 0x262456248c38546 0x230c44489b105fe 0x229a444c6bf12aa) (w 0x25544b6809d0e66 0x14f42b1855d0d7a 0x222447a82a315a2 0x1afc3e08954813b)) (q (w 0x27431f865112da 0x1af427a896c8547 0x1afc37389550aba 0x276151809d1042) (w 0x272151c2d91531 0x2d0c197409d8002 0xac2399c3070496 0x250a17bc2f700fa))))) (q (q (q (q (w 0xc445a8482187a2 0x1c82444c7230782 0x24e41958107042e 0x3ac4f248c3998a) (w 0x249624983ea91bb 0xeba49cc71b1389 0x25461a082ff0e36 0x2bcc0e789bb075d)) (q (w 0x33024e2c3410e32 0x15cc57c4a9985be 0x1c6c0f083b4958b 0x15cc56286ac876b) (w 0x106422c87728d5b 0xfdc3c58a288ee7 0x1be435886d90996 0x2b462b984ed1412))) (q (q (w 0x16ba569c0bb0b55 0x1dca057c0af0162 0x52c2fd8ad11a56 0x16ac109866307e2) (w 0x1ac426585e30912 0x44c519832b0582 0x2cec37c86d912f2 0x282436d8d03098a)) (q (w 0x2c62b986cb09da 0x36402e80050451 0x1cc43b384590832 0x1cf404b8617123a) (w 0x12242fd85ab0162 0xb041f885e30296 0x198c19584cb0426 0x44435886db0db2)))) (q (q (q (w 0x282437c8a330226 0x1b2c6818b3b12f2 0x2f942b984ed098a 0x1cc4ff8242800b) (w 0x24ec474405d8d3a 0xde444c86bf1076 0x178465d40b1800a 0x24ec62c42298d5e)) (q (w 0x90c35e88828487 0x8a44a285fd1d4e 0x31343678325064e 0x141bc85730d96) (w 0x2512058c0b10946 0x8a426542439c02 0xcba114c5730d6a 0xc9426642438486))) (q (q (w 0x8a412183258d72 0x2c43b9c21f0c0a 0x142b984ed0d96 0x1ac42f18cba8163) (w 0xc9426684d1065e 0x13b436580b1021e 0x220a058c0050ae6 0x18a42e9801507fe)) (q (w 0x1f4435a85fb0cd2 0xe2c5da83d7012e 0x32ec331814b0712 0x84c05884cd0d62) (w 0xfc40028325065e 0x43c36584ed09a2 0x237439248998ae6 0xf5c19784ab1132))))))))) (q (q (q (q (q (q (q (q (w 0x43c59d8325099a 0x15cc27684c50d96 0x16b21ebc0050716 0x1e9c44cc8cd0a8a) (w 0x3641278ac50f76 0xe2c1bc857309da 0x371a4a2c0050712 0x25e62b984ed158a)) (q (w 0x2c7433484351289 0x1ac425584a91976 0xc9c62684cd09a2 0x131459d83d70162) (w 0x2ed44bc80970fa2 0xe2c27685730d96 0x16ba254c0050712 0x15cc5da840b119a))) (q (q (w 0x7c43198668928b 0x132c35886b51976 0x2cec0298721128a 0x2ed404b87d1098a) (w 0x10d444c49458ae6 0x2b943588cbb0cd2 0x2c7430b889999fa 0xcbc1258111128a)) (q (w 0x25c3d387d10952 0xe2c1bc89790f76 0x2ed41eb80b10712 0x13b42b98005064a) (w 0x15142d541118d96 0x251631486688953 0x22824bcc8cd08a9 0x282630588ef1b6e)))) (q (q (q (w 0x84c1938ce90295 0x2c433182470297 0x2b1408885fb000a 0x1b2c27685731a56) (w 0x1334193824695a3 0x34ac5688cbb0d62 0x13b40028573158a 0x1f4444c42478d96)) (q (w 0x25c58e86170f4e 0x44430782470f76 0x15cc27686cb176a 0x141c4838b06f2) (w 0x3582088c3d70162 0x1dfc3978ac50532 0xc5a123c4ed062e 0xe241c580af0e5e))) (q (q (w 0x18a421a8383048e 0x1aec25186330162 0x2ed437683250c5e 0xe2436584ed0ae6) (w 0x2be00283790716 0x16b42d580bb1199 0xe2c1bc80af0177 0x15cc5da83d70712)) (q (w 0x2be00286cb09da 0x3412123cad30b59 0x1f343c584890916 0x175a14cc7d30e5e) (w 0x12a435a845d08b2 0xfdc67e84cb15ca 0x12a221ac2470c22 0x33f4572841308b2))))) (q (q (q (q (w 0x19b2209c2471a56 0xa6421a8413098e 0x1e2c3d787a70e5e 0x19a43e687cb0fa6) (w 0x2ed42628b3b0bf6 0xcbc05784ed0ae6 0xe2c33186ed0296 0x17ec08880b10712)) (q (w 0x13b42b98005064a 0x25e448e40af8d96 0xa6635f894e8297 0x2102209c5410d7a) (w 0x1af40508883174e 0x12bc4eb851d01c6 0x104c39487b30952 0x182420385af0362))) (q (q (w 0x131436584030916 0x13b412383f10bf6 0x11742eb8412880f 0xfdc3c4879b08b2) (w 0x132c0a58247080e 0x1abc35886db0db2 0x2ed419280af1976 0x13b426286cb1676)) (q (w 0xe241c583790ae6 0x4441eb80b1000a 0xecc55f8824815f 0x20bc413871705fe) (w 0x61401781868297 0x12e45808616805f 0x52a192c2470946 0x2c41eb81111276)))) (q (q (q (w 0xc92203c00506f2 0x23a407880e9128e 0x2ed475389e50d7e 0xe2420384ed0d96) (w 0x141bc80b1015e 0x297415240af8ae6 0x1afc1d98b3f0606 0x38c4248a7f03a6)) (q (w 0x21c4437871713ca 0xf5c088814b015e 0x2c4002838306f2 0x13b43658772815f) (w 0x16aa058c0050ae6 0x1b0c5908111880a 0x1e2c3c1414b89da 0x101e31783d787ee))) (q (q (w 0x32ec33185e304b5 0x134410986b107e2 0x21140878ac7099a 0x1b2c27680af0ae6) (w 0x10d61a38a128827 0x1bb435d8229080d 0x101e21a88868453 0x219c0e980b18162)) (q (w 0x2bc002837911e6 0x1b643cd44598826 0x8a41fb8cbb0f12 0x1b646598cba8453) (w 0x221c30786ac88bb 0x8a43d58489886a 0x1b0c48a85410a7e 0x13b4251845d0ae6)))))) (q (q (q (q (q (w 0xc9c0e98459064a 0x23cc4a98c4d10ce 0xe241c583790ae6 0x13b463d80af000a) (w 0x104c19183070d96 0x10ec3348cba8453 0x1f4422a8545123a 0x1eec04b88cd0f4e)) (q (w 0xde41c583890176 0x335404444598ae6 0x12221ecc3d90b7e 0x198c12d448989da) (w 0xc9c26686b11976 0xff449584890426 0x131422c80ad07b2 0x236c47984af122a))) (q (q (w 0x14f40c58383015e 0xc1c63d812f0176 0xe2c1c486cb0646 0x13b42b9800506f2) (w 0x8a6114841301fa 0xde447980b10825 0x219a058c0af000a 0x2c605780b10452)) (q (w 0x23cc20981d310cd 0x2c4057800506f2 0x2be24c869a800b 0x195434d84991505) (w 0x356459040b1802a 0x32ca114c3cb0f82 0x1f344a243d98db2 0x1b2c2bc87230f82)))) (q (q (q (w 0x171c4fb832a88b3 0x1d144f14489842e 0x3a41ec848908b2 0x217427384a308be) (w 0x182c4f28ca303ce 0x214c365893110c6 0x21720f3c3070fc2 0x146c24c84e707be)) (q (w 0x170c42b84cb10c6 0x90c6ee86b50bc2 0x181410f89a30de2 0x131436581e7009a) (w 0x15e20f3c307000a 0x180411483d118e2 0x189c35e88630c16 0x15642a48b2110b6))) (q (q (w 0x214c00286cb0a7a 0x180430d42298fc2 0x218c34186930c16 0x90e16886bd0dce) (w 0xb444f280f10452 0x21440f087190766 0x2ab40f3800506f2 0xf442bc422990ce)) (q (w 0x189c35e88630796 0x279c25c885b01e2 0x1b2c29e85590a92 0x139c3f08853000a) (w 0x90c1d943d98946 0x2142121c00103c2 0xf6412186bd004a 0x12bc0f3812f000a))))) (q (q (q (q (w 0x85c59c8867155a 0x22fa0f3c229161e 0x90e42882298d7a 0x412181e1142d) (w 0x79c424812f000a 0x1c6c44241e790ce 0xf6640187948487 0x79c4128ce11559)) (q (w 0x116624c85c083cf 0x126429044898a2a 0x306a254c5bd0b76 0x15742ad854b0802) (w 0x8c6118847a898f 0x132e16e82d50e55 0x2aa28ac1df0155 0x10420e6c1df039a))) (q (q (w 0x250a208c45b08ae 0x1d2c3ea455b8a4a 0x356c07b87e30f86 0x23541d64579808e) (w 0x5622dfc345148a 0x27341a28765143e 0x180c3638c9e82b3 0xeb2278c4f107e6)) (q (w 0x2a1c2ebc11f1376 0x178611989cd068a 0x146c0ae45bf8b7e 0x3fc3f1461180e6) (w 0x94419a461781ee 0x552128c5bf068a 0x186e1a28acf139a 0x215a0adcacf02b5)))) (q (q (q (w 0x18be49587171362 0x3de08d80f70c35 0x19560e5871712e5 0xed44d983450e95) (w 0x1ab62df825f068a 0x257438b89b110bd 0x11c6ad862f0d5a 0x274432a46ad9366)) (q (w 0x1ac64e887d48cab 0xed232ac6ad0ca9 0x252c4e889550e96 0x97c4d9834514ca) (w 0x18bc32a85bf04a6 0x56e1a2815a84bf 0x27fa12fc62504bd 0x29246a889711376))) (q (q (w 0x277c4e683450a32 0x26cc060804d01ee 0x1f8c10984f08a33 0x26ec4ff826b0f86) (w 0xd140ad8d51020a 0x26cc06089df139a 0x15e2317c51901ee 0x13c4082861b13a2)) (q (w 0x3043f187c3068a 0x9ac10980f71366 0x14643178517068a 0x28c44ff40f785fe) (w 0x7ce2df834503e6 0x3dc01a85d70c35 0x277c4e685bf068a 0x23c428e40f783e6))))))) (q (q (q (q (q (q (w 0x1344878a590b6e 0x47c09189bb0156 0xd4018861b02b2 0x27342df89b30072) (w 0x56612f80f713be 0x46c30d80f510b9 0x7cc07b81590ff2 0x14744a840f784be)) (q (w 0x178407b84af0ee2 0xcf44dd83b482b3 0x3120f9c5e1068a 0x31642f88570e96) (w 0x248a12fc2cf1399 0x369a278c95917a6 0x38c2788afb1d5a 0x72c342825f02be))) (q (q (w 0x17ec4d986c713a2 0xd1419e89bb04d6 0x5640ad81050bc2 0x7d407b81f309ee) (w 0x9ac31285bf03fa 0x17841a2833d1376 0x1dc44e880c484bf 0x3dc0f985e11366)) (q (w 0x5641a2815f03a6 0x31410287d8818b 0xd142df815f03a6 0x97c0ac815b0236) (w 0x1f8c75686b0818b 0x7cc12f80c5006a 0x5640ad81050236 0x178453280f70b7e)))) (q (q (q (w 0x5141d64035868a 0xd412e834504a2 0x63c49040358b7e 0x3de3538856818b) (w 0x13044c882ed023e 0x249c3df88c90f86 0xd142fd86030bfa 0x5660338d90828b)) (q (w 0x18fc4958001106d 0x81449385c3166e 0x27fc13587c30426 0x1b1c036830104da) (w 0x56e1a281451582 0x7ce0ad82531a89 0x4626856b12f9 0x350455542519256))) (q (q (w 0x9441b48d130c86 0x2a3c19c8923020a 0xd1471a830b061a 0xd447187ff028a) (w 0x14540af4251803e 0x13b449080ff1a9a 0x248207fc4e109ce 0x207c060858909ee)) (q (w 0xd1427080ff1246 0x48c07b40c180ce 0xd1407b40ff868a 0x4145c18a3881ef) (w 0x248207bc23301ee 0x179c33180f7123e 0x3fc49182130b86 0x8cc36381450182))))) (q (q (q (q (w 0x94444a82f504c6 0x2f42060c34500ce 0x225449585630002 0x3fe1b480f790ae) (w 0x2aac59b80d31825 0x3fc07b8c370636 0x3044968025095e 0x1ffc0a2812f003e)) (q (w 0x9140ad89ab0c42 0x3060f9803511c6 0x1f0c51d83011581 0x390a060c1f30182) (w 0x232406040d385ca 0x3de28886608183 0x173401286bf12b9 0xd4475895f025e))) (q (q (w 0x3fc354895881ff 0x56e18084c081ff 0x19c1a283010ed9 0xd1451041f3840a) (w 0x7ce0f98ac084a3 0x7cc12ec8c90fc5 0x8da0f9c3450f2e 0x2b0419b88f1009a)) (q (w 0x26c06f425f868a 0x105206fc0ff1582 0x4bc61b831b0bfe 0xd44758905101a) (w 0x3fe0f989591246 0xd144ed4263803e 0x2b0404d899100da 0x37c0f9889d04c6)))) (q (q (q (w 0x7ec6c9825c81bf 0x2b0404d806d01be 0x94206fc34504be 0x1f8c42f803b00f6) (w 0x17fc4a586171192 0x8cc117825904a6 0xffc3128d451246 0xee0f9895901be)) (q (w 0xd14069899904a1 0x174431f885f05ea 0xf445d81450b86 0x7cc4ac834505ea) (w 0x227454d803b078e 0x1e8c01d89d50786 0xd144f4403d868a 0x26c01d88c913aa))) (q (q (w 0x8dc01e80ff1582 0xec46483c3003e 0xd143cb8345066e 0x27642358e1e8077) (w 0x217c1588e511236 0x2c7c571807d0402 0x23243f18ac1113a 0x234c19c811f0f7e)) (q (w 0xd4475803b06c6 0x23ac01d8369068a 0x294a01dca89006a 0x15fa01ec0730a36) (w 0x34e6158c190f36 0xa2c06fc3fd04b5 0x16f207fc8cb0122 0x1920f9c5850a92)))))) (q (q (q (q (q (w 0x189401e4065893a 0x2ac03289da807b 0x196312899113de 0x136a0fdc5870b79) (w 0x15cc33642338a12 0x166a128c4a309c6 0xfec2f884d5035a 0x20a46b4889c84a7)) (q (w 0x2444466425989ce 0x1b6c0f28a15048e 0x1af445241e58ade 0x1dfc2438d6084bb) (w 0x1e0c3ca83c1122e 0x182c58d84b907a2 0x3c40f2825d1142 0x344443588a71572))) (q (q (w 0x1fc45ae8829006a 0x15745dc84f70c4e 0x1fa442585510aca 0x229429e80291122) (w 0x212a12fc89b0726 0xdec11842638aba 0x9b6145847a8463 0x1afc45242e58476)) (q (w 0x289464c8ab28603 0xd8e435803b068a 0x2b04588809b00c9 0x225403985cd068a) (w 0xec262804d06c6 0x2ac45b9406590d6 0x34d4689830b061a 0x19442143638636)))) (q (q (q (w 0x21aa032c86b068a 0x188445044159a8a 0x1f22278c86b00ca 0x13c43d18ac102b6) (w 0x1944508415045e 0xc6a032c86b068a 0x256c4df815b8616 0x17a41608226845f)) (q (w 0xc0444d44158bca 0x196032843309e3 0x250228ac6bf1135 0x34cc1cf45198d7e) (w 0x245c16b808f10b2 0x141c02d88070616 0x321c1b1831b1562 0x8c44d85191a6a))) (q (q (w 0x223c30588910fd2 0x14640fc408f80ca 0x182c44887e91136 0x250438586728a3b) (w 0x13d40128d35114e 0x147425789950bfe 0x182c2e687e90806 0x14760478065111e)) (q (w 0x25022bcc09f15d5 0x15e41ad457f9416 0x189c00087010dce 0x245c3e28645114a) (w 0xc6c1e983d10c7e 0x229c2bf8d351a26 0x1fa425780251096 0x266c44685cd1122))))) (q (q (q (q (w 0x23c032888f0c16 0x226c28c8362811f 0x182c3f4851d011e 0x974450406580ca) (w 0x1c445b2406580ca 0x14663c883b2811f 0x1c6c0ed85570911 0x94e28582528a3b)) (q (w 0x74c2bcc0010761 0xb144cf457f80ca 0x19400083af0762 0x27141d4836e8b6f) (w 0x6c463b83ad0762 0x16dc19a81050272 0x97c2bf882901de 0x229c1a884f1095e))) (q (q (w 0x4e603288a5191a 0xd6c4cf82c9066d 0xdbc3c883ac86df 0x19409c888d135e) (w 0x73e0e787908273 0x229209cc1391095 0x13fc12c436f8e2e 0xec212cc4f100ca)) (q (w 0x73c1d743a983c2 0x4e20e7c71b0762 0x183c61d413984b2 0x18fc37388a484b3) (w 0x974450860b16f6 0x20a4077834110d6 0x194257825f0686 0x19438b84f10272)))) (q (q (q (w 0x1eec41c4065914a 0x1b2c30289b48273 0x97e1be84a884bb 0xb3a010c0210495) (w 0x24438342cf8bde 0x77418180cc89e3 0x15fe2b586aa83bb 0x229a2dbc1b51865)) (q (w 0x144c44e80051402 0x222c1a3807302ba 0x222a2dfc1d300ca 0x261a2ebc06513ca) (w 0x29cc0b487c90502 0x1944458383111a 0x6ac50345e180d2 0x178459c84dd0bd3))) (q (q (w 0x1444e85130dd2 0x175a26ec0651116 0x137469c85e181c6 0x2254034806f03a6) (w 0x1444e851311b2 0x74c032888b112a 0x12ec068811689bb 0x20642d485a7064a)) (q (w 0x7cc34086fe864b 0x7543738e770b0a 0x8c01241f38aba 0x1940a8888a8977) (w 0x6642bb81a082a3 0x246c73b45a78216 0x16a64258151111a 0x17f431282ef10d5)))))))) (q (q (q (q (q (q (q (w 0x12745dc880114aa 0x1b9c4e585510aca 0x1fa4425845f0b52 0x1c244508151111a) (w 0x8c35e8025114e 0x222c1838515095e 0x7ca0a8c40300ca 0x54444a884b09ea)) (q (w 0x228401288a70e12 0x8c25787e90d7a 0x5461c985150866 0xcb20f9c39b15fd) (w 0x10ce1b8839b86ee 0x220228aca9113c9 0x54445245a98e5e 0x4e6390813882a3))) (q (q (w 0x1c5c2aa89fd0911 0x274c312869c8c2f 0x14e40d585988c37 0x146c0f0815e8b33) (w 0x6d41c585a68c5f 0x1956150835a8b4f 0xdbe0a8836f111d 0x198603288ff1115)) (q (w 0x74c1b781210a31 0x229a090c151111e 0x62c2ae84dd1496 0x2ee403780690112) (w 0x21ac2f08a7f02ae 0x222c35e88a10806 0x54444781d300ca 0xd1c2df861080df)))) (q (q (q (w 0x223c0e9812100de 0x226a037c36f02a2 0x194445830119c2 0x1be03788290243) (w 0x226c0abc0ef0bad 0x17c44d1886a89bb 0x19444583070b7e 0xc0426e88291576)) (q (w 0xdbc0a8888f0aa2 0x41433044dd80de 0x300445344dd89ba 0x22340e983830766) (w 0x1374090891b1052 0x222c03785510dce 0xdbc0a8888f00ca 0xeca037c8a51096))) (q (q (w 0x48651e8197133e 0x226c28981571051 0x176a037c06f0a16 0x1c34402436f8ada) (w 0x21ac4e9898889bb 0x15445dc84dd05de 0x117c20187e90aca 0x1c341838bb11052)) (q (w 0x1af4450833b1096 0x222c037889d114e 0x223c35f889b00ca 0x2cdc338433b82a2) (w 0x228419d86e70c7e 0x223c453870d0d7a 0x24fc414433b82a2 0x1afc44d849902ae))))) (q (q (q (q (w 0x140a8888f0e32 0x2274032888b0676 0xcec002826300de 0x1bc44e80651116) (w 0x3bc25e4065914a 0x14f41ab855c80df 0x22843e0863f0dce 0xc0444d88950d7a)) (q (w 0x1c5c03288a51096 0x1964528151111e 0x28ba0a8cda30dcd 0xd9c4d041578e32) (w 0xc0636e82e084c7 0x1bba19dc36715fd 0x1b9c53488d11236 0x159409088e089bb))) (q (q (w 0x2342090c4dd0aa2 0x23a438b812114d2 0x23a438b800a8243 0xc0c4fa44dd8d7e) (w 0x2cfc47081970766 0x38c41d81d314fe 0x1c84191846e8607 0x358c12c834d05a6)) (q (w 0xf3c181812f100e 0x24045bd85d918f2 0x29a4468860f1012 0x267c6eb430390fa) (w 0x2384237c19714ba 0x3684373855d0aa2 0x29a446883030c7e 0xd743c88b628607)))) (q (q (q (w 0xc0c52886e7135e 0x21f44a78a6911a2 0x48426e86bd0e2e 0x1b9a090c6bf11d2) (w 0x1e4437783b302fa 0x1c5c4d7835d1236 0x23a40328a6911a2 0x211c209883c82fb)) (q (w 0x5f635f817c8607 0x37e11d861d01bd 0x2492065c0cb0941 0x7240ec423b8932) (w 0x1f2c2b8879a8393 0xb045e5866b04ae 0x170c5a08bd70bca 0x104e16184f883b3))) (q (q (w 0x12e425384a51285 0x137635f883a894f 0x175227cc53f0971 0x24ca2b6c5c30c12) (w 0x15141d085bf9b36 0x1f2c3d988e50cd6 0xe863cd87290f2a 0x36522ebc293166d)) (q (w 0x2394335854512c2 0x1ca43ca87cb0f66 0x190459b45e18f36 0x2acc16085e10c23) (w 0xf241f985e515ca 0x2d042b683bb0796 0x1b1c30485010b86 0x151452187aa8bc3)))))) (q (q (q (q (q (w 0x1f2c3d982dd0cd6 0x18443cd87290742 0xf241e585c31682 0x1824280856d0776) (w 0x6fc39f43a18d8e 0x101420a461d836e 0xdde0cf83770b5e 0x19ac1d185450b7d)) (q (w 0x1ca43e5861d0f66 0xe842eb86110f36 0xf241e585c31682 0x1824280856d0776) (w 0x149c2d743a18d8e 0x19866cd848b0b7f 0x19b63e687fd0cd5 0x101435d81ed17ad))) (q (q (w 0x16b42d7852b0a52 0x14042e1857106ee 0x10521bbc6c70c12 0x101435d8bd703da) (w 0xde42d685af0a52 0xddc12b86f10dda 0x170c5a0866d0ec6 0x1b1c30486610876)) (q (w 0x175c1cf43778a02 0xdde2b683770746 0x1aec5eb85290221 0xa6c14a81ef03d6) (w 0xe5c1cc83730b86 0x1da42b786db0dee 0x6fc30e825700f2 0xe8421d8377036e)))) (q (q (q (w 0xf241e785c31682 0x1b1c30485010ada 0x1bdc1cb829a8223 0x1e43b483650db6) (w 0x6dc30e82570f56 0x16420781d90b5e 0x9246e185e30432 0x2d04088810d05b2)) (q (w 0x170c30486c70a02 0x15b41e783c90776 0x4462b78cee80f3 0x766297852b0b55) (w 0x7ae0f68cc5044d 0x7be29685290b55 0x16ac0db88e50b01 0x1e6c36c85450b62))) (q (q (w 0xa720ecc7a703b2 0x1aec0f7879b0c82 0x1cdc2f383cf03d6 0x179420281d90812) (w 0xf2c1e485e100f2 0x170c5a0856d0776 0x7ae28086c70c12 0x7bc25680d5186d)) (q (w 0x89e2df85b081ab 0x1aec0f6830d0e41 0x7640f5876701aa 0xf241e583bb1682) (w 0x10142f385e1079e 0x15b42e180790bca 0x35636386090a02 0x15143d986110e51))))) (q (q (q (q (w 0x35430e85b1044e 0x2d0403c85e5080a 0x170c30486c70a02 0x15b41e483cb0776) (w 0x104c1b4839c80f3 0x182403c82d50b86 0x18246d240798d8e 0x1904321879a81ab)) (q (w 0x12bc0c78a3683b3 0x25aa0f5c5c31682 0x1c5c17541ed8d7e 0xa6e04e886884af) (w 0x2bac14382c90145 0x23ac00288f4853b 0x138c25c42eb9156 0xdce4b4889286cb))) (q (q (w 0x13921bbc2f900c9 0xe8636983f3197a 0xe2c3dd87251a41 0x2d6403243a38da2) (w 0x2854123873e879f 0x10260e6801c880b 0x10fa0a0c5750281 0x157442d44158d8e)) (q (w 0x15643ac443f9836 0x159a21fc43f095b 0x192271c4410896 0x1b5469144e58406) (w 0x20f4011894a8a57 0x24ac2f9895c8a5b 0x4400c83c48a5f 0x7fc032456d8036)))) (q (q (q (w 0x16f42c3879083ff 0x15c638d89570d4a 0x24fa2c0c5ef0155 0x11ec4ac45bf8932) (w 0xfec4ac45e191f6 0x14ba2f1c60b11f6 0x17ec2f0452f8d7a 0x87c109852f0c16)) (q (w 0xd2405f452f8c1e 0x219c0ea8ccf13ca 0x1438d851b11e6 0x914000884512e6) (w 0x17ec465852f0646 0x246205fc21f0426 0x250443380b1098e 0x254c24c88f3031e))) (q (q (w 0x7429a843e8163 0x131405889570b7e 0x1b0424c80130a36 0x1af44228973000a) (w 0x17ec465852f017e 0x97a058c21f0426 0x2fe4a9812f098a 0x219c12fc54b087d)) (q (w 0x8c4798957017e 0x1b0424c89530026 0x14bc35e8973000a 0x87c10985fb1196) (w 0x8c47940bf8162 0x1438d86c11422 0x2c405f800112e6 0x14bc2fd82131196))))))) (q (q (q (q (w 0x2c63078913043e 0x232a05fc7110ce5 0x131e2fd821f0426 0x9140f684bb1bd9) (w 0x182c05884c712da 0x21041be8dec8bc3 0x12642df84890b7a 0x2dfa1bec0050e36)) (q (w 0x17ce2ac89650a92 0x1c6c4ab837d12d6 0x1424c85e111de 0x2c447d84c712da) (w 0x9142fd860b0a5e 0x18ec1ad40b1843e 0x66441181a086fb 0x6662bb838b06e2))) (q (q (w 0x686311820314cd 0x1022101cbd100c9 0x1b1c27e43718932 0xb6445a86a48813) (w 0x195c21c44c785a2 0xa2c37144fd8c92 0x1c3c2c488608a5f 0x18462ac81268bc3)) (q (w 0x20ea330c3f30811 0x170c30186bf17c6 0x2092336c8450ce6 0x152430846a78392) (w 0x1e41b483628c23 0x157441246a98bfa 0x161462b81268d5b 0x16f2358c7150d5a)))) (q (q (w 0x1bfc33a86870d4e 0x376438a86ad0d62 0x1b9a343c7150d5a 0x2cdc43046a78e2a) (w 0x195c32481270b0a 0x1af442086a70c7e 0x16cc64e46b18e2a 0x1a1c358861114aa)) (w 0x5b38e2a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2105597),(2,69825498636343),(3,160631057720752219636014487183603919798276),(4,14942159955973048942596),(5,140750441873565),(8,128657491853445),(9,9445791439210440949862),(10,15638241382),(12,128657491853459),(13,128657491853475),(14,9445732883617782431840),(16,468396903785209861),(17,5704785945),(18,1026937271796375576),(20,119),(21,62870636617056572025176197),(22,1026937276964839561),(23,990879889489084549),(26,106115154387097),(29,100616656592982),(30,905332388095271008),(35,13423403111),(36,1144045712696524903),(37,9445602260534542205080),(38,14362927207),(46,348488360658933377165029631386907336450151),(47,9740205143287027277828),(48,9740205152083120300036),(50,1409068),(53,9445795944457456451686),(55,486444290798067737),(56,70125113921492577663877265),(58,756688309946753156),(59,9445872506193293516820),(60,3800484196077745479725),(71,17114685633),(72,17114718310),(73,9445795925764081000544),(74,1139540461855711328),(75,1823983139865886726),(76,130857454583910),(78,139654956556414),(79,1139539363417579677),(80,127556637737062),(81,130857454321766),(83,828762947891437715),(84,1044961021390299300),(85,11678236816),(87,9445804952208547586144),(88,57728051781671),(93,1967626492090138448963675242037254),(94,31435650392710205176750097),(95,17114341478),(96,7379521881134630494280),(98,7822320277002144718908),(99,1153027619828326551),(101,633897239908289924001361887329),(105,20937491106743614853318567857196613652),(106,55531914469381),(107,59380406493244),(108,180759195041015678651917811721),(110,8117522257818525302825),(111,1071974371340607590),(118,8227927965295285297222),(121,67103352950386161659338793),(123,9408807860375689306208),(127,140202095198310),(132,215421515808933400127878594564),(134,58830852235309),(136,572022031244861531),(138,10256632915856673923090),(139,10256777031044749778962),(140,5638727773255976118991888419274760),(142,968384431072108646),(144,9334759612622918123565),(147,1053962173263577112),(148,77378373718300618474578066),(149,963857191877664914),(150,963870386419851410),(156,1416257944351127874002426289137878434924511236),(159,9335106465116410019864),(160,35666890743346461774700575),(161,35737148137504),(162,7379521881134630510695),(163,172880391391568124506847047286924408569860),(164,999917329072070758),(165,3579091739247999885385),(166,16979820644),(168,633901773379523445728943349780),(169,70125372288515545213903001),(171,1139516820409262176),(172,70124486732196270763614341),(173,491555),(178,106115087179830),(179,38386973738388089511190553),(185,14698373279),(186,1135024757532729367),(187,923340739559268485),(190,1139505274261504064),(198,3726679200437400870932),(199,954832945695694908),(200,19042832368891128478564358),(201,7674750851107746095244),(203,15772115119),(204,38387748641265619046948895),(208,69218419633346648208646297),(209,97318457319579),(210,455617249307282388811407106068),(224,8634058123377506631851),(225,83571407069208),(228,95668317429856),(229,140750441865369),(230,95668317397088),(231,12953518176),(234,88521223381088),(236,14499631789826468495405),(237,106113677893728),(238,7674714813513627435144),(239,88520954880096),(240,106113677860960),(241,106114550341728),(242,21103887997606946652376657574936903686),(243,85770430505015),(245,19608222563472465615807667543755726908),(246,15302565988),(247,436899197540261968),(249,35737819291681),(252,31435797930621904481353734),(253,77379370009131377726054496),(255,125905155678252),(257,140754468700204),(261,138552692711449),(264,5704744985),(266,973052910991620420792683610144),(275,436899197540237344),(276,139096744271896),(277,116561655931021),(278,70124191579785292424700040),(279,163426221065419963260645613572),(280,968384432145981542),(281,968391031161798752),(282,11745435750),(283,100616656707686),(284,15772115107),(285,954878033189175392),(286,100617059360870),(287,819750800968704162),(288,1139539911294394470),(289,106114214789216),(291,436900847076179985),(296,70122383560138450501558357),(297,76774833294336121321078881),(299,1139516821147672745),(300,40134926188569),(301,130855172620390),(302,495452590436704297),(303,128657692794976),(304,100067035111527),(305,3959791636),(308,1062952328007811229),(310,118210990227558),(312,463903200232390691),(313,2251609940123301666887350513639463),(314,1338772741642229448518014897012740),(318,842273746907742311),(320,12550791331),(321,396351403905458184),(322,819744746271850540),(324,3837386664484639416328),(325,15638012006),(331,486424496904159273),(332,139103522553940),(333,17047724158),(334,8560127014301399793766),(336,100067035119783),(337,752158316737962025),(338,1053962173263708200),(343,8449590665596907053196),(346,9445804936813304217769),(349,67102282895142189979115673),(355,131403519107230),(359,792729753094504550),(368,8559861274430962884663),(369,9335119974267702583350),(370,968384433085505638),(373,9371909865330040381504),(375,2109625644955900036563665294508036),(379,8707732492637753712773),(381,463924643527991334),(384,1044904939383906359),(385,9371909843334103228440),(393,1825629815405912092242252031639556),(395,123314529237294834260738094),(402,25394906831442475888808679184642010394784627359767),(404,8043699253277296402579),(408,6899798442230055862412),(413,3959873581),(414,828762947891486873),(421,65965413987461547400737329299561955332),(427,454916894853079113),(428,4686022466316049661978),(432,129205167038618),(433,3837377677078271852550),(434,3579082729299831832644),(439,138851324439106486389483758465098040000516),(440,77379443782593026330927200),(441,8043559632342663544972),(443,12953460780),(445,128106594902118),(446,16040943803),(447,14610105065593773359110),(451,572022027821768727),(454,12885590080),(455,311980235037580650697946431494),(456,311979932621640291905047756806),(461,4353724365611158724630),(464,633902372972501825333353947209),(465,21102833228116449685305636521641033732),(468,1153027619828211808),(469,4686004453566807679023),(474,869295894964674656),(476,7969961783585560551479),(479,116558433812547),(480,30529029805961730265759748),(481,108312768168068),(482,109412279795844),(487,1044961020786016300),(490,11953868503918762827780),(491,32040297760944462615863362),(492,262470491963644319402769727532),(495,8449581680390435315910),(496,968391031362732128),(498,633894216818887559941291032672),(499,1044961021390069893),(500,119989614221898740826267654),(501,954875284611965060),(502,125357748953229),(503,1026937276964839556),(506,179226167279687),(507,179227241021511),(508,179227241136199),(509,118210990497894),(510,14362935495),(511,15637749862),(512,16040943718),(514,65134747961573578010833545138756894726),(515,1135013219708117032),(516,60480052568134),(518,140203773485158),(520,4021858630813608386630),(521,4353900032388126728239),(522,554003234286264358),(523,2089328376143321511229624991162374),(525,292758717542481928),(527,1049460773398061206),(528,828762943059058773),(529,140204713033921),(530,56631627522053),(532,65289410742128094764662880),(537,292183169117072661701265342495),(538,106114214789273),(539,9445872505102507081812),(540,9335106463470297022591),(542,1824016129241743426),(543,128657693294688),(544,112710814679172),(547,454891052973998115),(548,30829600855720030204313616),(549,120407396073604),(550,129203489095812),(552,140203772993638),(554,436900846807654432),(556,9445723876418057928800),(558,38387748686304364032835634),(559,5704663045),(560,579426064126848921316006887557),(563,1067478470241067140),(564,125358554259597),(567,42540427896644744549175138768412450913),(569,257522056647686170009592332294),(570,94569275629715),(571,9445723876418326364256),(572,139096744435777),(573,1044953324540182630),(574,869295345208893593),(575,574473094970082794893888233608),(576,122608097132690),(577,76472638606797828695203973),(579,69825565704251),(580,9445723874768790487136),(582,1513254010118275088),(583,114912724066400),(585,14027432032),(586,138551351525437),(588,14027399264),(589,114912455172192),(591,14026940512),(592,941364485729419361),(595,17614137143736810661759566212719755268),(596,633892403614634591978979000416),(598,14832738400),(600,9335119974268372779052),(602,129758144053350),(605,1026937271796539457),(606,486444290798067732),(608,70126146975193350909665413),(611,77379812776025136652754985),(613,14610114067294798987270),(617,9335106465118758871104),(622,139098422149144),(625,76170481051454408871673953),(626,125905424130092),(628,423386199433338905),(629,729663412841750553),(631,4685909894469454659609),(632,17114579046),(634,454916894383218694),(636,3579078226249960276036),(638,1139541012483932287),(641,3837359656632313913361),(644,119311441764448),(647,119311441666144),(648,119311441272928),(650,118780356374410379116429318),(651,119311307055200),(652,140750441676958),(653,119310501748832),(654,959377234501804128),(655,977398781111894113),(657,977397680794959969),(661,534855080571475257047529177126),(662,963886878691082305),(663,130856313757798),(664,1139532766213791901),(667,116558433886297),(673,1783460640904921132),(675,121510733455456),(676,139103053766752),(677,121510732996704),(678,14832853205),(679,52230963519519),(681,121510330736736),(682,139103053717600),(683,121510330343520),(684,139103053652064),(685,542249776545418703551110103044),(686,139103053258848),(687,15705284821),(688,4021719004379605180441),(691,9298154428528259072097),(692,8154442781860312612961),(694,128657491853511),(696,584377824357790933357278576736),(700,139101174431904),(701,131403183644839),(702,172879560624070758934241969925280336232452),(703,1004359347591594057),(704,131402243899494),(705,122610245099616),(706,140202699612256),(707,122610244640864),(708,140202699579488),(709,122609976205408),(710,140202699120736),(711,8080646800015084748953),(712,837727260957450298),(714,1153061706769219728),(715,1144036915530088545),(716,122609909063777),(717,1144036915529629793),(718,1144036915261194337),(719,1144036915530088606),(720,139103052759124),(721,13958232730961254925734971625667870724),(723,572010482681241625),(724,2150175606465359978507264189399046),(729,1148557003401723928),(730,122610110439520),(731,3579082731499055996953),(732,9445732885817342951520),(733,9445732885817342558304),(734,9445732885816805687392),(735,9445723868171183792224),(736,9445723876418527690848),(747,463926291050405933),(749,16949563708187679802494784191038799876),(751,7969961822626277163154),(752,140202161782880),(753,8412611571668608532521),(756,139652943274081),(758,131404995551334),(759,16040452198),(760,972895730502123622),(761,5192923326320816279305572678664288),(762,140203303420006),(763,1071982618886062182),(764,1044943977483411558),(767,56631627522121),(768,495452590638030889),(771,463910897484898329),(774,30528955996465791244771334),(777,8707894634869326946406),(778,69218936178212807294337126),(779,76473118339252731033469024),(780,109962437927015),(781,77380034168475377247715372),(782,14462684238689358585862),(790,12550676639),(791,60755643707594021924831328),(792,7969961824275611672678),(796,3837377679278167236613),(806,4686026994657910317094),(807,140750441554016),(809,1153052361860161737),(810,102816552386727),(816,495452590638293065),(820,1648378493627318318),(821,1648386740300103726),(822,9445881467213932208152),(824,17114832998),(825,17181958246),(827,129208186880102),(828,140754603040943),(829,129207046316134),(830,100616253915238),(836,17114579153),(839,7121267468500743290921),(849,9445777915213862264934),(851,139104060407904),(852,31133566534274938283859974),(853,463922444504809545),(854,1139532211960938520),(865,423386749323616326),(868,314456719431473752424658894852),(871,572010484829167686),(881,1071984269093052518),(885,1053954475541373061),(887,1139541012484096084),(892,69826371108926),(893,396363501016604692),(901,141304359002208),(903,17249067104),(905,141304358510688),(906,17249050720),(909,17248559200),(910,14351864145614343290884),(911,3911128627875431415874),(912,14499438098204019703812),(913,14647012050793696116740),(914,163424709428498568361369796612),(915,14794586003383372529668),(917,1783450743219552262),(918,4706053881015717925476176705003602),(919,1841997538375368710),(921,4381396661448205501247892283007014),(922,57177356419089),(924,1004417622379003936),(926,1751925545827958790),(927,1765436344710070278),(928,14757800630218742456338),(929,1805968741356404742),(930,57181383401549),(931,160631556181250641397687499302824799502342),(932,207993875130454222513822023684),(935,3252503),(937,572022030372397118),(938,3320801259330159706135),(939,3579064689608527888401),(942,3355648005),(943,140754602549350),(944,17114832991),(949,12214632502),(951,14811038588914364519153670),(952,905329639316308121),(954,14905257468874591666192),(955,1148556999039557654),(960,158475367750253137817556353030),(961,1783483732595408962),(962,89070240825351),(966,2875719),(968,12953460894),(969,138550679609369),(970,1837526928123854914),(972,633896635371543598595803840685),(973,1769972933713297474),(978,3187055),(980,3219821),(981,262470491963644309505084358662),(982,9445804952206936744094),(986,7969961783589587107895),(987,9445804952204587901030),(989,14462819345579271913478),(990,3800470659438259544099),(991,100616656674969),(992,59380406591561),(993,900808995714924616),(999,8191327264457341788313),(1003,1026909785281298532),(1005,129205905178726),(1007,968384433085423718),(1011,574469468155680882576013049958),(1013,842268249416818790),(1015,999917328266346598),(1016,50583441154067),(1017,7342335617775384059989),(1019,129205167038566),(1020,954852191243370580),(1021,94019519832167),(1022,14610393299268996825094),(1025,1842007436060737580),(1027,40135395975193),(1029,864780198695960640),(1031,6789226070776260657254),(1032,968391031363125350),(1033,77380661200134152519819365),(1035,8560181062994285076582),(1037,108863933456486),(1040,17614319690375003425671461013129576452),(1049,729666712316706840),(1055,1071965574308085862),(1066,819744202422255670),(1068,1338787600549625932900488028667908),(1069,128657491853468),(1072,140754602934374),(1074,129208187142246),(1082,138549337931908),(1084,9445764404414980137129),(1085,138554170384468),(1092,540385181999502115706661357786036221034500),(1099,4460688068079215394915491723459994948917936146),(1103,106115154387046),(1105,6752301057431114416230),(1111,1135036311263821868),(1113,140204712886445),(1114,15906676780),(1116,8707894637617837539461),(1121,7971279148033941493983188487290884),(1124,100616656593043),(1126,19344510362924130062434310),(1127,140201021481062),(1134,3691192325),(1136,1053962173800874068),(1139,756693258285949060),(1142,97318390276254),(1144,905332389907341457),(1148,65894279507321682803384404),(1149,125357748199465),(1150,14698373267),(1151,4161200150),(1153,4501537034272000925731),(1155,11602029752402043787644045980056605914803732529156),(1156,9408708772937080242329),(1157,4501537037571811065906),(1160,38387896309796549945917471),(1161,15369568328),(1163,1787965339372404740),(1165,14698373277),(1166,314473947251642101741538902022),(1172,12214337590),(1175,140750441750681),(1178,255035597656455968619560566788),(1179,3800484182883337429033),(1180,8781713156154108223584),(1181,139101174309017),(1182,990910679572062229),(1184,138551351410749),(1185,262470491963644302907209203716),(1187,2109620691987591973776025626656772),(1188,819752450236145826),(1190,463926291855761449),(1192,106115154387040),(1195,8560226105037402456160),(1197,4026736659),(1201,102815948316813),(1202,9445872505653202387046),(1203,125907236135081),(1204,11879686302),(1207,869295345007591577),(1208,70125667436400930001584260),(1210,69825297080375),(1211,139104127500388),(1213,531485236149411907),(1215,4058752127206357917737),(1216,9445795925764081000593),(1217,106114751766686),(1218,17181958319),(1219,905319193217540233),(1221,986398279959380026),(1222,2048768509300675169246986050379782),(1223,140754602410128),(1224,11879653534),(1225,4026982420),(1227,59380540940329),(1229,532539),(1230,69826370822199),(1231,106114550341789),(1233,463904850171019305),(1234,140750441783456),(1235,7416383839136856023180),(1236,12550774947),(1238,4058752127205888016406),(1240,1153027619761234077),(1243,968375087236718736),(1244,101553347939365898644881424),(1246,1144053402029072409),(1248,9445872506193293516825),(1249,9445804950007913652393),(1251,1157564200911634496),(1252,534855083523274103454310801556),(1253,140754602647696),(1254,106114550341785),(1255,48384216432659),(1257,97318120980524),(1259,47834460618772),(1262,905326341049786521),(1264,633895425929192633554361434208),(1266,450580),(1269,6913040452),(1270,1026926275069509696),(1272,468429893161099269),(1273,95668317429913),(1274,102816015425680),(1276,33551602663442038795665414),(1277,138550008356925),(1279,8560118009301034098824),(1281,102266124640317),(1282,100066027806745),(1284,76472970796772553532997673),(1286,9371810715761507786807),(1287,572004985391734809),(1288,116555279663145),(1290,572024230804963375),(1292,9335106465118758625376),(1293,688330328327437770552456183826),(1294,109961364119641),(1297,12550791341),(1298,100616656592998),(1299,1026913080929976360),(1300,1783486482448433198),(1301,69822948237334),(1302,140754602877024),(1303,1153027619291373664),(1305,69825297104947),(1306,454910296508039193),(1307,20937734515468317633197828346332389382),(1311,66498963701488990584733843),(1312,1724168240717330734747493656076294),(1315,116561655046169),(1318,9445732883614561083488),(1319,35666558697446785321000982),(1323,9335124485565656342697),(1325,995382389537726610),(1326,5192923327227141668600480403685473),(1327,463926290647744553),(1328,64874877435911),(1329,8154447287659701805158),(1332,483373),(1333,67627213717605),(1334,65288783381671362860032133),(1335,328785314464317460),(1336,141304223744096),(1338,531457195314110505),(1339,62870636594534725597626501),(1340,9445795929614049452201),(1341,140754602418272),(1342,9445795942808658911401),(1344,5704663065),(1346,1153027619291472025),(1349,3837377681477392310340),(1350,3136275277845557878804),(1352,118780356374410377707036678),(1353,3837377679278167588884),(1354,4381515518200931344485162485678121),(1355,8670861484551158759465),(1356,31435871632023757810442248),(1357,100616656593033),(1358,414379550068875332),(1359,995403825450491986),(1360,463906499706937385),(1361,12349530135),(1362,1153061707037065312),(1363,4353927053985891147849),(1364,9334975835989278490781),(1365,468429891147669549),(1366,1278036),(1367,1053962173263970376),(1369,463926292795432998),(1370,391847256133091353),(1371,414379549934452756),(1372,50583441154068),(1373,9445723868168767873120),(1374,6751904669187528925192),(1377,140204712902849),(1379,3691298838),(1380,1135024760016248900),(1381,1153052362330144913),(1382,1153027619828375721),(1386,3246874668697624141832),(1388,15369502784),(1390,87045795246994351309627408),(1392,8117346601489669456017),(1394,4353868500592994476102),(1396,6899875012220888047756),(1398,5704744979),(1399,77380586976267456704323604),(1400,77380586962749510794944532),(1401,1153027619761234080),(1403,105565599793213),(1404,436900846807425041),(1405,4353827965997123420182),(1407,491575),(1410,15906676954),(1412,8560284664479895593158),(1413,11274977320),(1414,995415928669397190),(1415,4161200166),(1416,101167352111273),(1418,1153027619761160345),(1419,1044961022464073892),(1421,468429892288667669),(1423,15772115117),(1424,50583374045252),(1425,454903697760395289),(1427,8560262142083443769353),(1431,837769594772832323),(1434,14832853179),(1435,7248601189),(1436,56629010030633),(1438,1135007721545449496),(1440,531481937547378695),(1442,7969822190145161560087),(1444,1153051262549622895),(1454,6174711833),(1455,9445872507302469804233),(1456,125357748199527),(1458,17181958379),(1459,8154420250116200046739),(1461,8191327264457341984921),(1464,995408229403304106),(1466,56523702268096275570393232),(1467,12550643859),(1468,468429892288544793),(1469,59380608049172),(1470,59380608049203),(1471,1053967671761666148),(1472,1139541012483850294),(1475,1058471818326024355),(1478,7099155351487940967603626408411166),(1479,4353823444802960932889),(1482,68916889258320926084333709),(1483,17046683748),(1488,869289847181017241),(1489,101167351980185),(1494,69822948237350),(1497,125355601207443),(1498,531476438982516743),(1501,2150098839976533167854894152990724),(1502,139100435546166),(1503,1053962173263904832),(1504,468430988847112200),(1505,1139541013557887076),(1508,3579064689608527872017),(1509,2576128492272046993798200480104454),(1510,990879889489035277),(1511,140754468700269),(1514,3726638666390681493524),(1516,463926291654434857),(1518,117269383594356077916061712),(1524,15369666644),(1525,1053962173263822902),(1527,572010484829003835),(1530,468429892288585788),(1532,48380189507591),(1535,436899197540278292),(1539,302093036734689096263195189269),(1544,572010485097603098),(1546,5704736793),(1549,138554170360012),(1551,141304223744064),(1553,48384216424468),(1557,396363501956341780),(1562,48380659310599),(1563,4362444820),(1565,468414496172720153),(1566,46733271195673),(1570,6752183928100768555049),(1572,140750441676849),(1573,139104126533676),(1574,51682885672982),(1575,1139541012483932224),(1576,468399103009759240),(1577,486445941139349529),(1579,140754468700365),(1580,139098422280216),(1582,141304358993984),(1584,138550948593749),(1585,138552693702808),(1586,468400752277266437),(1587,663568806499373812360031633412),(1588,81000243739666523795619844),(1592,468404601037856803),(1593,138550948044825),(1594,46733203972121),(1595,8117522257819062239384),(1596,59380608049187),(1597,100063477383175),(1598,4501271293853754974231),(1599,50583441154115),(1600,3837107435808707764245),(1605,3837377679278167195653),(1609,2109588495269298967992738181750792),(1615,292185285143085369019565654038),(1616,3136275277845490769940),(1617,61029875048489),(1627,32644834507276465109377092),(1629,572024230268117079),(1637,414379549934632985),(1640,128654404575399),(1643,8707854107422362206348),(1644,14757782585029880373266),(1647,38387490386846387553165344),(1648,5704704025),(1649,436884902143983641),(1650,4685909894469522219088),(1663,7969961822626277163157),(1665,4161200135),(1671,468429892288585753),(1672,1148557006153900185),(1673,59380608049212),(1677,436884902009708561),(1679,69823350890534),(1688,9335106465118356217914),(1696,207996898847158477818741964804),(1701,1144053408405110880),(1707,140754468831325),(1713,204819),(1716,118210453495961),(1719,116560715481153),(1722,117658147291287),(1728,941305654743367768),(1731,572024230268092503),(1733,138550008324155),(1735,1139539363417530501),(1739,31435650374687562141933576),(1744,1153060608667132061),(1746,468429893161000965),(1752,1144036915731415198),(1754,139101106503744),(1755,139102986444973),(1758,15906586797),(1760,56628540153878),(1765,1153060608666148889),(1771,140750441676945),(1772,140754468823260),(1773,66498447125092136012382340),(1774,38387195193896963911598121),(1775,31435650374687562276347921),(1777,8117540287063193264261),(1778,47832917008409),(1779,53199119402182096639008866),(1782,1026937274548166740),(1785,1026937273474383893),(1791,531454995149824019),(1796,4362526765),(1798,572013781484757033),(1805,125908443381844),(1807,1053962173935091798),(1812,9445795942808658911377),(1815,140750441873577),(1821,138550947881021),(1834,1134996177076560021),(1835,2576168112700570624422408457125954),(1842,97317987090473),(1844,5704744965),(1847,16912957505),(1851,139104127500332),(1855,900805694293991495),(1863,139102583029846),(1875,139101106634816),(1878,572010484829167638),(1882,35738289020969)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2475657 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x161c3c881571049 0x20d414589570b7a 0x3764093863f0f82 0x70c41786bd1082) (w 0x1afc41d85b3108e 0x1c5435686e70cae 0x1af4420863f166e 0x55e38a86ad0dce)) (q (w 0x55c24c87c11069 0x18fc42086bf1076 0x1c5435686e70d7a 0x1264145895682af) (w 0x184618786ba8b67 0xd3c4c88813131d 0x84c19f8337035a 0x17f42e188350bce))) (q (q (w 0x19cc1c980290cda 0x211c38086630e06 0x4fc412466d8386 0x1c243368c588ce7) (w 0x2092336c1c3108e 0x19b441787171362 0x1544237882c8d0f 0x2094243813f0aca)) (q (w 0x1c5c41d8ab91636 0x209c0ab85370c16 0x18fc373813f8a7a 0x11be2e18717166e) (w 0x2cdc31f86730dcd 0x1c5c2378847011e 0x79441084b888df 0x2c6c2e385c50ce7)))) (q (q (q (w 0x14f409f80e901e2 0x1c5c41886e700ee 0xa4413860b0a6e 0x1f7441d8671108e) (w 0x4fe0ab882f08de 0xf442e280e90ab5 0x31e45bd812707a6 0x192432b85d90ba6)) (q (w 0x1f74418813f0c7e 0x1a1c413860b1076 0x1afc33686bd1082 0x156e0788c8a827f) (w 0x36da336c1c3105d 0x197c38b82f90f32 0x107452b882685f3 0x107c3f784df1c1a))) (q (q (w 0x28ac37a81050cc6 0x1b7437483030da2 0x148c09f882b0706 0x1ed44ba856b02ae) (w 0x1b740ab86e90606 0x1afc09f882b0706 0x21143008c588607 0x18040e788ee883b)) (q (w 0x1cbc0108bc8839f 0x107e3c4878f0e42 0xadc20f860707e9 0x43c08585cb0492) (w 0x25ec12e85eb0082 0x1b2c6ff897f135a 0x181e282821f0c0a 0x914191834d039d))))) (q (q (q (q (w 0x253a0e7c41d0c0e 0x25640e780230466 0x17ac082810f07e2 0x181436589ad0c02) (w 0x73e20e8607043e 0x28bc43346078d7a 0x23cc38d824905a2 0x107430389530046)) (q (w 0x73c3608605043e 0x25e04b87748c0f 0x87c302810f1359 0x1af426d895c8d0f) (w 0xfd420186c10a46 0xfc412482b7083e 0x104082810b0b96 0x25ec12e85eb12fe))) (q (q (w 0x18143658dff135a 0x181c28281cf043e 0x25a085c41d0d0e 0x1041248735056e) (w 0x25fc10f89ad0336 0x29a41c741cf8c0a 0x73c4d6819b0082 0x87c12482b70e6a)) (q (w 0x27920e7c60512fe 0x73c0028a1b01a2 0x1cd415b87430ea2 0x1b2c085812f0492) (w 0x87c4d6819b0082 0x97435b860512fe 0xe3e5c685ae839f 0x1641c7878d07e9)))) (q (q (q (w 0x92205bca99016e 0xe5412641f383e6 0xfd4068840b1326 0x1d443c7838f1436) (w 0x2dc3a1872f0f72 0x87c30286cb03e6 0xdd41bc819b0082 0x1b2c2f5810b025e)) (q (w 0x97435b821f135a 0x2de302897f039e 0xb7c1cc873d17b9 0x2dc20b84c90492) (w 0x1040cd81cf06ea 0x26b44bd85eb12fe 0x2de10f86050d96 0x25fa068ce1b12b1))) (q (q (w 0x13dc06841cf8c0a 0x136c05b84ed0c02 0x17ac1f889ad020a 0x13843658605043e) (w 0x8417740b7816e 0x3463008e8e8043 0x218a0f9c55d10c5 0x249c38a81f31576)) (q (w 0x181436585eb07e6 0x7ce05b810b043e 0x7ca16fc3f30bd5 0x34606886010d7a) (w 0x1c3c0e7837912e5 0x14f439641cf816e 0x146c24c85bf0c3e 0x139c25182df1256)))))) (q (q (q (q (q (w 0x73c26341f38e36 0x7cc02788f3049a 0xf7c30f8953085e 0x146c24c860112d6) (w 0x3444ae82df1256 0x42c10f86050d96 0x1a92068c04d016e 0x57a0e7c4990c3e)) (q (w 0x2e5a06dc15d01b6 0x1abc2b585890de6 0x1b2c300825d01e6 0x42c05b80d10a22) (w 0x3ce1b68a0c81a3 0x217a085c9830765 0x23ca0aec825021e 0x1c040f9c9c70e26))) (q (q (w 0x42c032425d81e6 0x1c14534858d0217 0x268c12e81e103e6 0x2a8410f8bad061e) (w 0x25ca12ec0d10cc6 0x2eb412e829b8536 0x1afc63b425d843e 0x21a46a581db05bf)) (q (w 0x157416f436d92e6 0x5d442242df83b6 0x1c142c4815d05be 0x23aa0aec36d03e6) (w 0x3cc08781f3145a 0x91412e815d105e 0x2a841a880d10cc6 0x1b2c10f832f175a)))) (q (q (q (w 0x324a079c30f1346 0x31720aec05515f2 0x87c5d68aa1183e 0x1e7461d848c82eb) (w 0x16bc22a815d0e7a 0x92a0aec21f0702 0x1c142b5815d026a 0x344331850502ea)) (q (w 0xc8c63d832f14ea 0x87c079830f1346 0x93209ac6cb0c0a 0x2ce46680b30172) (w 0x4d441784231089 0x4d655080d10cc6 0x2eb409a89bd108d 0x2eb409a8973043e))) (q (q (w 0x2744b94135843e 0x2eb4434821f175a 0xcec032409d843e 0x4bc05d853d1166) (w 0x31ec4d18381026a 0x1b2c53a830f0646 0x2740798aa111e6 0x15ac60f870482bb)) (q (w 0x2eb4068866302ba 0x27455088f3043e 0x57427b8db482bb 0x3ce0798aa111e6) (w 0x57606886630845 0x29a403287111349 0x3cc0ae886703a6 0x146204ec135013a))))) (q (q (q (q (w 0x21c2079c71b0b16 0x19209ac8ab0076 0x844f2415d854e 0xc1c0148a61043e) (w 0x5d60cf854e8043 0x7ce16082c3161d 0x2b52126c27700c9 0x15462840e781ce)) (q (w 0x9764c3842a80ab 0x19213bc2f500c9 0x81c03242a785e6 0x8061008064840f) (w 0x192160c65900c9 0x192c03242c38cb6 0xac6158806485bf 0x83a154c2a900c9))) (q (q (w 0x197c032420f851a 0xbd632e806485e7 0x192043c08700c9 0xaac03242ad855a) (w 0xa1e14682868557 0x222182c28d0609 0xa341044089851a 0xbc617880648413)) (q (w 0x19213dc27b00c9 0x9fc03240838106 0x22e146808a84ff 0x192173c2e700c9) (w 0xa7c03242e985d2 0x9e613c8064853f 0x19203ec07d00c9 0x288c032407f80fe)))) (q (q (q (w 0xcbe4b18064861f 0x19219dcae100c9 0x25a4032436d963e 0xe06574806486eb) (w 0x1921c7c96f00c9 0x36dc032439596e2 0xf7e4c180648733 0x1921facba100c9)) (q (w 0x2694032440b91f2 0x10761468cd0882f 0x19220fcacd00c9 0x26a403242af855e) (w 0x131e6f380648847 0x192264cb8700c9 0xf9c032454f9b7a 0x162e146894087cf))) (q (q (w 0x1922f5c9dd00c9 0xa344fd43298652 0x181e1468a028c03 0x192241c48300c9) (w 0xa342bd426984d2 0xd861b080648af7 0x192325c8b300c9 0x2d9c032465992ce)) (q (w 0x5de0bb80648cb7 0x376a32ec87900c9 0x2aa4032465f851a 0x12e02580648d0f) (w 0x192356c7b700c9 0x1fac03246b18fee 0x184e30980648dab 0x19223ac28d08e9))))))) (q (q (q (q (q (q (w 0x28fc03246ed91da 0xbde17b80648def 0x19237fca7900c9 0xb8c03247198f5a) (w 0x1ca61468d8a85c7 0xa720bec28d02f9 0x564032428d851a 0xa761b9806482b3)) (q (w 0x1920d0c1a100c9 0x246c37b406585f2 0x44275883285f3 0x1b3c47543738032) (w 0x20aa275c3f107f6 0x1bde45588b70046 0x1f921b9c01b06e5 0x1f743f687f5006a))) (q (q (w 0x1cde0878ac68e5b 0x21b2105c20b1089 0x159a39ec2230432 0x44c1cd4497892e) (w 0xe4c18389288227 0x135402382348737 0x151c2c185bb03c6 0xab22a3c71b0a12)) (q (w 0x100449c474b8106 0x16f42c185208eb3 0xd040d247638b82 0x2f6440a41a585fe) (w 0x2be404b4045808a 0x1d962698850812f 0xec44e682e7075d 0x10f43e342e78686)))) (q (q (q (w 0x9c4003843d8c8a 0x8642528a9308b6 0x240c6038c79062a 0x11ba003c5c313e2) (w 0x213453482e7182a 0x1c5c43184af1c1a 0x216a138c245109e 0x2b0c1cc80650a6a)) (q (w 0x21a44278a69011e 0x29a420f408f84e2 0x21244278717068e 0x9c460a882484e3) (w 0x2132047c84f011e 0xb440d48a5f04fa 0xdf40cb86a10156 0x15a442d84990c9e))) (q (q (w 0x1b9c59a835d1092 0x6a638b8b370c7e 0x209401081cb1099 0x156427b8ab901de) (w 0x18fc373853d0352 0x21242ff8857166e 0x1c5c43185fd095e 0xe6c54041a9811e)) (q (w 0x6a44978257104a 0x23e35e8717011e 0x16fa0d4cc4d10bd 0x23c433437d8e36) (w 0x172452080d2811f 0xe8457d819d0b96 0x215c73f81450d56 0x1c2c36388530fc2))))) (q (q (q (q (w 0x128c273886710d2 0x8c412884d0076 0x13401e808f10a2 0x8c412803b098a) (w 0x2144257818f109a 0x26140e640d3811e 0x216c24785c088df 0x19e43818585087e)) (q (w 0x1702247c8670e16 0x261c24d8429153e 0x128c237848f0156 0x28b442f804d09ce) (w 0x29ec01188250a36 0x12bc0c788690e16 0x10a6047885110ce 0x1adc2e58a410639))) (q (q (w 0xe8457d819d063b 0x217c2518e7f0d56 0x215c02384fb01ee 0x34c42486050852) (w 0x1b1c42987e10e16 0x21344338023104a 0x2144257818f10d2 0x15d418e40d3811e)) (q (w 0x39fc35583a115f6 0x1b1c42987e10946 0x12bc0c788690046 0x34c27b808f10a2) (w 0x53207bc8570c06 0x219c42987e10c1a 0xc7401d8848863b 0x2144011882501ee)))) (q (q (q (w 0x215c069884d011e 0xa2207bc8670002 0x67c4dc428985ae 0xa2430e873f073e) (w 0x1c843d0873100be 0x346c0ad87230e3a 0x17e27b80230c0a 0xe7c15b81410e7d)) (q (w 0x2aa0a0c7e1074a 0xf1c0aa811f11e2 0x169455b8b2101c6 0x187408a82b3189a) (w 0x1d340a081b1036e 0x128c03983450d8e 0x212401d84c5009a 0x39a407b840300be))) (q (q (w 0x214c57680d309ee 0x8c412884d0fc2 0x1dda0a0c08f10a2 0x1d440a0808d022a) (w 0xec0ad87270e42 0x3dc201805f1092 0x1f8457680d31cd2 0x219c011882510a6)) (q (w 0x12bc0c78869109a 0x34e57f808f10a2 0xde443487090e01 0x198c047885110ce) (w 0x3de4248b3901a2 0xd7404d811b14b5 0xb044e5827d0dce 0x8a41b488690002)))))) (q (q (q (q (q (w 0x209407b884d15ee 0x23c42888670046 0x17fc42b40f781a6 0xb0413b89cb1302) (w 0x3dc06983690002 0x8a443486bd10c6 0x219c04788510046 0x23e04780d315ee)) (q (w 0x2eec3938c7d19b1 0x79c5158c070b8a 0x214c3f086dd090e 0x3a4540845f14d2) (w 0x182c184831f1636 0x21a2069c02914ea 0x45604780f78ce2 0x301c10b8355088d))) (q (q (w 0x1b8441085d48283 0x16540d442298d5e 0xdfc38180ad0ad6 0x23c3af87e1065a) (w 0xa2636f890a8353 0x45406983871481 0xc7c54088530fc2 0x21a2069c0290612)) (q (w 0x50436e884d1a22 0x213208ac60b180e 0x6a63868d110352 0x28ac426800105cd) (w 0x1c8c06981a910d2 0xc7c41280e9022a 0x214c3f08a810636 0xc2422f8a690052)))) (q (q (q (w 0x3bc0d28a0481a7 0x2124138882509fe 0x1af4431808f01a6 0x266c42840d3909e) (w 0x2092069c84f01a6 0x214449d83071502 0x12ec07b41159092 0x45404784af0b9a)) (q (w 0xdbc4a14115829a 0x23c0f380f68353 0x9c6047867083cf 0x1b6c2e986431285) (w 0x5d433486fd0d5e 0x1d441b58117021a 0x1c8c39387790f9a 0x2c3c47f82170436))) (q (q (w 0x1d4405a874282eb 0xc9c08b824b0492 0x144c24084d4816b 0x36442b83fb023a) (w 0x1de41b582db049e 0x2b1c1d182170e46 0x5d41c4838b016a 0x117c07780e9104a)) (q (w 0x1f841838aff13ca 0x182c365835110a6 0x79c42f80d3022a 0x173413888690976) (w 0x2d604784af029a 0x34e047847901ed 0x13fc0778af110c5 0x1c5c0e588250d7a))))) (q (q (q (q (w 0x34c428889f1092 0x219c04780b5109a 0x8c408e8970811f 0x68205ac37b00e6) (w 0x23c55640d385e2 0x1c6c0f18416811f 0x3de0ed808e81b3 0x45623e8ba30f21)) (q (w 0x23a0a6c1d5011d 0x5f404741758aae 0x68628980b482fb 0x8b207ec0fd011d) (w 0xda40be41d583fa 0x27946408ac682fb 0x36c400e41e7842e 0xd0c19b41fd8b82))) (q (q (w 0x924638821302ca 0x182c0ad8c790526 0x251c58d8672845b 0xe6c4f2845f01d2) (w 0x12bc25d802902ca 0xd0c08a41658b9a 0x1c6c27b822d02ca 0x43440e891511e6)) (q (w 0x12bc25d812f0c16 0x101a08ac0010b9a 0xa6c08a81d30002 0xa6c25784bb11e6) (w 0x230208ac0010b9a 0x4540474165806a 0x12bc25d88f2822b 0x2854514422d8b9a)))) (q (q (q (w 0x149c39186f30463 0x263435785c7094e 0x1754320864301e2 0x273c2ff85d91526) (w 0x12ec3fa88df0052 0xf2c30485cd095e 0x18245e785d884e3 0x157455d88e30796)) (q (w 0x173425784bb045a 0x2a8c75642b3811e 0x22ac4388135068a 0xb5e2e684af0976) (w 0x84c10c828b0ced 0x250c0ad82930492 0x14f426980e903ca 0x18fc32186e700ee))) (q (q (w 0x182c2e989f1021a 0x12ec3fa88df0052 0xc7604785cd095e 0xfec05a858f08c1) (w 0x144c03986250cf6 0x250c1118446816b 0xf44320829103ca 0x17f44f58b37128e)) (q (w 0x117c18d80e9016a 0xc8c18389e505d6 0x4bc18e887105ae 0x8b43fa88df0052) (w 0x454159827111c6 0x173414d84af0976 0x28c3318d8685af 0x23ac1758573046e)))))))) (q (q (q (q (q (q (q (w 0xa2c357829b016a 0xf441e042eb8b86 0x251c0f284b9063b 0x182c22f831f01d2) (w 0x1adc35a82eb10e2 0xacc13888e305ae 0x1fd408a8029025e 0x173414d84af0976)) (q (w 0x238c2ae8aba84e3 0x23c13884f709f6 0x173425784bb045a 0xa6a08ac29b022a) (w 0x1e441da422d954a 0xace1f98c9e84e3 0x2dd216bc65b05f1 0x93414e42818502))) (q (q (w 0x1bb4100815c85d7 0x1be214ec29d02bb 0x285433386af0826 0x221a17ccc7b0176) (w 0x1bc459c4355849e 0x2de0cc80b705f2 0x97a096c5130259 0x1c3c0478abb16ca)) (q (w 0xbe6257818f0536 0x1574047436f86d2 0xdec38a8dd886f7 0xe1e6b788e886ff) (w 0x1c0a1d0c1c9011d 0xa8c15243a38e2a 0x17d407f88cf0bf6 0x6c0088019078a)))) (q (q (q (w 0x21842f08585189e 0xb0432b837f0e2a 0xa8e2c2870281ff 0x19441bf871516fe) (w 0x3fc31f8b370cae 0xa941e2803c81ff 0x6c008801906e6 0x10fc38a82a286e7)) (q (w 0x3fc151c6a706fe 0x21c4011887c81ff 0x2f0c2fe80be880f 0x104e540817c817f) (w 0x5f2214cd1316fa 0x2abc5c08aff0f82 0x55c0f085bf1212 0x1e445e180bf0852))) (q (q (w 0xdec1d1858d0b0a 0xa8c31f86570582 0x2fe38a837f01fe 0x1264145851b084d) (w 0x18fc3e08b37155e 0x641e183c51786 0x1afc377801b0022 0x18fc21440ff8cae)) (q (w 0x2bfa151cbc30582 0xa8c0ab43a38826 0x10fc37340ff81fe 0x23a07fc0ff0e2a) (w 0xbfc04944139b42 0x12641458964887f 0xdfc07f44618e2a 0x10fc35e892681ff))))) (q (q (q (q (w 0x1c5430185fd12ee 0x1824557437f81fe 0x1af42498b7f08df 0x17ec38a843f0d4a) (w 0xdfc12082ff01fe 0x123e67081568903 0x1f0c40d803d1702 0x4400c83c50c12)) (q (w 0x195c5e186ef0036 0x3fc1bf82410902 0x195c2378bc286ff 0x17ec12086170dce) (w 0x1c541bf855501fe 0x25dc21f892686ff 0x1af41bf86030bfa 0x220a1bfc0ff0e2a))) (q (q (w 0x25221fc5fd0c0a 0x21dc23082a50cae 0xdfc07f860b0c12 0x2544bb86e6812b) (w 0x126447d40958e2a 0x17ec38a85f31106 0xa94230887688df 0x1564237860b0c12)) (q (w 0x1af41bf80ff012a 0x25435e843e812b 0x253a04ac0ff06fe 0x55a07fc8ef0976) (w 0x1b9a1bfc1151b96 0x157410144618b42 0xdfc237c08f0e2a 0x3fc23080bf0e2a)))) (q (q (q (w 0xa6c38a86490d7e 0x286462b437f817e 0x25438a837f0872 0x1b9a04ac0bf0536) (w 0x1af404a437f86f6 0xdfe38a837e812b 0x10e6012811511d1 0x84c11b87370ded)) (q (w 0x17f430580a310e2 0x120609788eb0852 0x3fc24083690749 0x101c4cb80a28937) (w 0x14ec0d182ed058a 0x6c4168849b0b06 0x1a4c34182c10c7e 0x1af435f80ff0dce))) (q (q (w 0x2542a480bf0536 0x10e40ab41a38e2a 0x1afc16080ff0346 0x2542a486bd0dce) (w 0x68e05f829b0e2a 0x9447481150405 0x2542a486bd01fe 0x55c05f829b0e2a)) (q (w 0x37b421442c58d7e 0x12044c884bb05db 0x17042de850f0b0e 0x1a0c34a86930ec6) (w 0x4bc0d186e70c7e 0x1af435f80ff058a 0xa6c38a80950a92 0x238a0d1c46f017e)))))) (q (q (q (q (q (w 0x142407f80d7018a 0x28d447140c58536 0x31431f84610976 0x316287829b01fe) (w 0x8f437386910145 0x72424c80470bde 0x1c542dd85b909aa 0x28e04a85490b06)) (q (w 0x1b9c471863f00dd 0x31407f83870c0e 0x5c405185090a1e 0x1c5435e808f0406) (w 0x160c29d80bf0536 0x1362051c0950a92 0x28c0ab81230a22 0x238a051c0950b06))) (q (q (w 0x1be07f84bb00de 0x1bc49086090851 0x17f435140c581fe 0x724214823d8bf6) (w 0x68c062849903fa 0x1af407f82c50146 0x161c05f829b0e2a 0x12642dc808f012a)) (q (w 0x1af41bf863f018a 0xa6c38a80950a92 0x152410182c5017e 0x31635f8715012a) (w 0x126411e83a10951 0x10a40d180c50a42 0x55c051837f0c7e 0x1afc07f88e9022a)))) (q (q (q (w 0x1c5404a85490d7a 0x197a0e4c0bf0536 0x83c04580170206 0x2ac0c980710062) (w 0x7242c385390b6a 0x17f43058871046e 0x18fc21485fb047a 0x55c290837f0932)) (q (w 0x3140d18443022a 0x2542a486bd01fe 0x23a405f829b0e2a 0x1c623780a30d7e) (w 0x35bc045c91b011d 0xa6c35f80710976 0x1c604a86bd017e 0x23c29685830a61))) (q (q (w 0x4bc45b83791bca 0x28e01284bb1ade 0x28c455848f11d1 0x2fc14d80950d7a) (w 0x45423740c580e2 0x3fc05188e9018a 0x25435e80bf0536 0x222038c6bf00e2)) (q (w 0x14e40478187005e 0x110c2e085bb093e 0x152403881e10732 0x7ea017c715012a) (w 0x1b9c1db87910d2a 0x1c404a85490e2a 0x6140b585188113 0xbc0478089029e))))) (q (q (q (q (w 0x1c542a4807103c2 0x1a541d9402f812a 0x1b9c01786bf0ec6 0x2542a4807103b6) (w 0x161c28c402f8e2a 0x76c01784990b7a 0x25438a854900e2 0x226176894e805f)) (q (w 0x18f2017c02f011d 0x13a4460409584f2 0x28e4a9895d108a 0x12a05fc20b11e5) (w 0x23a062c24d03c6 0xe0c1dc41158a3a 0x5ae1a089b6829f 0x23a0c9c6bf148d))) (q (q (w 0x64c49541a38202 0x7260e9808e8327 0x24aa0edc60b0ed5 0x284401188450fbe) (w 0x78636086050c1e 0x1f5c5318de3011d 0xb941f0863104a6 0x78407f89270a16)) (q (w 0x1814305860f0726 0x1afc07f41e18536 0xe4c0f086bd0536 0x182c74781e18c16) (w 0x347a0f0c1e112ba 0xa6c0f081db0162 0x786017896a83b7 0x183c0f1c02f1255)))) (q (q (q (w 0x7f612f808e83f7 0x23c2f586bd0c01 0x83e0c780230386 0x164471d8bef005d) (w 0x8f41078912847b 0x183c508818f09ce 0x76e14d81db0d82 0x3fa107c08719ad)) (q (w 0xe4c30581db03da 0x1b641eb40ff8536 0x128c12886cf1856 0x5846f68df31822) (w 0x17ec1ae81cb0d7e 0x2d220b0c717121a 0x29a465d83770582 0x13b40b088d70dba))) (q (q (w 0x181430785fb048a 0x23a0b0c60b0e2e 0x1945bf81db8aa2 0x23bc46b8a691412) (w 0xccc06340658c16 0x17a423d84df018f 0x178c33d806506ba 0xa6c2fd816112b2)) (q (w 0x23bc38b860f124e 0x196302860b01fe 0x144c1a6800b011d 0x178c563810509b6) (w 0x22f4058800512b2 0xa6c122871700ca 0x23bc30789270c0a 0x182c4b5860b01fe))))))) (q (q (q (q (q (q (w 0x19632a847a8017 0x2e305800b03c1 0x11f2058c54b011d 0xf6c107416186ee) (w 0x2c143588c1b03c3 0x5fc140844083db 0xd740bd8081010a 0xf6c054847108ea)) (q (w 0x5fe5828c1b0922 0x25742fb83f10d9d 0x7b40bf867b0802 0x18142fd82450116) (w 0x1af4495808f02ff 0x3820f6c60f0a7a 0x2574071816f024a 0x94418f844b1182))) (q (q (w 0xf3c0ff820705c2 0x372070c3090dba 0x1f9c2f78513133e 0x395a06ec6c50dc6) (w 0x25742b984a308ba 0x236c36e830901ba 0x7b435e89150d8a 0x14fc35e808f1256)) (q (w 0x183c2fd853d0a82 0x5fc49541258c0a 0x36020b7c08f0c1e 0x10044ae869f0ae6) (w 0xf1c564417f8cf6 0x5fc60d80e101ba 0x29a41bb88b503c2 0x23c0b788db0dba)))) (q (q (q (w 0x49427b86050bf6 0x230206ec60f1256 0x584070c95d000a 0x2d742718845023a) (w 0x4761e781ff040e 0x3bc53185131089 0x2c8425f856712ba 0x58627b83c707b6)) (q (w 0x1e4434f89a70b01 0x2c14248846d0662 0x38c04581d30ace 0x2d7455c88db108a) (w 0x3740b0811d14d2 0x13dc302860f1256 0x1af42fd8125011e 0x2c5f4829b0016))) (q (q (w 0x476017895281bb 0x7ec24c801303f9 0x49638d86050bf6 0x2a466b80850411) (w 0x306c582867d07b6 0x167c0d684170146 0x29a446d40a38ad6 0x15c445a891b02c3)) (q (w 0x16f4287808f0146 0x12642df85c10026 0xbc38d82450b66 0x37401781251256) (w 0x17ec30786050016 0x37601788f28147 0x2c07f80a315b1 0x18f2005c00b0d82))))) (q (q (q (q (w 0x127471440a38542 0x2ac31683b281ff 0xddc16080ff061e 0x1c6c1f241258e2e) (w 0x5fe0c5808e82df 0x54e340867f02a5 0x23a065c0cb0d35 0x24ba090c0ef0242)) (q (w 0xa6a0e9c29b0e22 0x121459341e18b12 0x15ac08285af027a 0xa2c0a483fb0be2) (w 0x1c3c14d413d8a16 0x7ee000895283db 0x83e1c98351070d 0x8f61bc8337116d))) (q (q (w 0x8f2129cd410ba9 0x2c1248ce30426 0x1d2c3fc400b8dd2 0x15442b283290816) (w 0x2c16882030582 0x40de81430846 0xe4c1a7808f005e 0x91410788d112a6)) (q (w 0x2e5f48025025e 0x80e22984570bb1 0xba11ec27f0c79 0x254c480836902ce) (w 0x16c213ccbe9004a 0x6f428286e70a7a 0x254c13c802f0582 0x7ee0fd8be9004a)))) (q (q (q (w 0x11c20b3c36902cd 0xbcc2b286870072 0x102c3fc832f0dda 0xd741ad8b7702d2) (w 0x59c211848510fa 0x7ec35e80251236 0x23c4a989010016 0x254c017820f11a2)) (q (w 0x960ca87548017 0xe613b83ff02b1 0x2c14d867112a5 0x59e5bb808e82b3) (w 0x192c3fc836d1b1d 0x23444a98b770846 0x23c005829b1336 0x2024354811c8017))) (q (q (w 0x2e0ac894f0016 0xa6a08ec60f0491 0x2fa400540918122 0x566384829a8017) (w 0x29da0cac2610555 0x2ac1ba8171092e 0x27cc04183310306 0x1f410082b083f7)) (q (w 0x21d2100c09b0dda 0x11e414d420f8982 0x9e629e864a84c3 0xa06005876104c1) (w 0x554536812d1161 0x18c43683490c1a 0x27cc19882e30402 0x3ec041848313ea)))))) (q (q (q (q (q (w 0x2ef45bb8855061e 0x22a437b87ed050a 0x27d2031c08f115a 0x972096c30f0676) (w 0x102449583c707e2 0x1e62fe80791556 0x1ec3df88c910e9 0x24ac02f89a7110e)) (q (w 0x20740118845011e 0x2324107405f922a 0x47203dc3450f7e 0xb640cf8391057e) (w 0x17c03d88871d6a 0x2ac056807912d6 0x1a1434589f30576 0x1a2427886630cea))) (q (q (w 0x23c19187070e06 0x207401188450ad6 0xa6c1b48aed1cd2 0x2bfc460405f91b6) (w 0xda40c7805f00f3 0x62a02fc99b0016 0x21d44f9808303f6 0x108c72a8b77061e)) (q (w 0x2114047805f00f7 0x266c46d800b0046 0x1ec047405f8502 0x1ee0058023108a) (w 0x108401d40ad9cde 0x319c14b411d868a 0x6dc39d872b057a 0x50c16c8d1b122e)))) (q (q (q (w 0x474443831b1d6a 0xda47348e091182 0x211440e8915015a 0x2b602f800b0046) (w 0x6fc30e82bd18d1 0x1cec26583a5073a 0xc6c18589170e42 0x2bb4734811d86d2)) (q (w 0x2f3414a418b86d2 0x346c1c881b1057a 0x3ad40a182d914d2 0x38c29e803b10e6) (w 0xef46118c7f0d86 0x1ba404784f70316 0x8c130813f0646 0x106c3f2418b86d2))) (q (q (w 0xfc0218bb50076 0x251c61b41fb8052 0x313401d8883087e 0xe7c0cd86bd0ce2) (w 0x62c0db81430b5a 0xda47348aed03f6 0x8c130813f09ee 0x192c13041438016)) (q (w 0x7ee0008b648317 0xc7c54983e90f05 0x50c0c5420197fe 0x2a6c0aa418b8016) (w 0xd1401d8c4d020a 0x27c1068268841f 0x7ec35e8d8f1a62 0x6c4071820f1cee))))) (q (q (q (q (w 0x14f42a885ad1572 0x4fc0a1899b0316 0x17c04784f70046 0x27e00580ad04c2) (w 0x123435e84f51179 0x2340db84550b5e 0x1fb4390811d0f3e 0xc6c57f830b115a)) (q (w 0x13dc1b48e6915da 0x2c13c8260811b 0x1cac3a783248287 0x176a0c5c2210446) (w 0x187408b82250296 0x23fc0c585150e9a 0x16ac2198397161e 0x8c0a185ad048e))) (q (q (w 0x3c4183802909ee 0x20c208bc00b01d2 0x31fc463853d025a 0x279463d80e3022e) (w 0x234031830715fe 0x13dc01183931336 0x2b402f8029011e 0x1fb202fc09f0016)) (q (w 0x1060208043158e 0x18e0bb836d0dd5 0x23608080f910e9 0x23416b806310e9) (w 0x125410580638846 0x2361b4808f0726 0x5a443a80830539 0x113c13f83610652)))) (q (q (q (w 0x23c1b48423088a 0x2aa04fc393092a 0x306c0b4808705d6 0x395448d833b06ba) (w 0x1ec12f40878846 0x23c1b480870abe 0x27c0468393092a 0x5c42318c1a80f7)) (q (w 0x7441538183019a 0x395403f806d0676 0x9340ae406d8846 0x5a443a80ab0106) (w 0x1b41ae842302da 0x1254046809f00f6 0x1b604783690726 0x1ee35f805f005d))) (q (q (w 0x1afc005406d80da 0x2364b580878046 0x8c005806311b5 0x18e4cd8087011e) (w 0x16bc304840f1555 0xa0c0cf873100c2 0xb6416e811d0e3a 0x30d44ad839f074a)) (q (w 0xc2c61b80eb037a 0x18c04685050636 0x1afc48a406180da 0x186011800b00c2) (w 0xb542658109149d 0x1c3c381408785ba 0x1ff4266829b0ad6 0x21c1d281b90262))))))))) (q (q (q (q (q (q (q (q (w 0x245c18586b90052 0x207448a806d0636 0x3ac1c9806100e2 0x132a043c063186e) (w 0x21c1ce839f0366 0x2454036831b122e 0xe4c0308071103a 0x21e0318c3701d6)) (q (w 0x27ac30483e11255 0x142426183c70baa 0x2c2ab808712ba 0x184038808f0046) (w 0x1adc61b80e30726 0x1b4031808d0636 0x30dc49e89ea810f 0x13cc495895d07c2))) (q (q (w 0x1c404384e10a0e 0x18c04680610aae 0x8c0058393011e 0x8c360800a80c3) (w 0x161414d406180c2 0x1c607c808e80c7 0x23a2043c563011d 0x63c005408d8016)) (q (w 0x33625d800a813f 0x22e207cc5070325 0x192425a4101840a 0x45e1a1833c8213) (w 0x2bfa054c61f0151 0x9dc32e411d80da 0x4e00a8012825b 0xea2098c1450c31)))) (q (q (q (w 0x129427c41438686 0x52e28d8370828b 0x5ba089c6d70225 0x1b4c553415d87c2) (w 0x5de36982b282df 0x1bca0c5c3890755 0x1b4c51b418f8d8a 0x67e68188c28327)) (q (w 0x1d1a0d9c6d303d5 0x297401741b99682 0x6663688198837b 0x5020f5c9110809) (w 0x1c3414d4141862a 0x816388829a83f7 0xa6a105c66f0535 0x114414d420d8cea))) (q (q (w 0x8962c9829a841f 0xa6a12ec40d0535 0x163414d425f8e26 0x9a6382829a84c3) (w 0xa6a13cc7010535 0x1c1c14d42818e06 0x1263748048850b 0x165a14ac6e90b39)) (q (w 0x1ba42cd42978dd2 0x5b60b6808e8537 0x23a0bdc17b011d 0x604047416982d2) (w 0x5c60b8808e8303 0x23a14ec565011d 0x2040474085810a 0x3d607a808e8103))))) (q (q (q (q (w 0x23a0e8c1d1011d 0x3ec04741d783ae 0x20e041808e81f7 0x23a03fc07f011d) (w 0x71404741c7838e 0x6160c2808e838b 0x23a0c4c189011d 0x60c0474187830e)) (q (w 0x198c3308090811f 0xa9e10682788307 0x6ba159c9910569 0x3d440541af82d2) (w 0x117c17742b581f6 0xaee3fa88ab060e 0x1a603480fb02bd 0xc6c078830b1285))) (q (q (w 0x128c1b242bd8642 0x6b60d6829a857f 0x1664140429b89b6 0x3f40ba84c2858b) (w 0x182c5e78d1285ab 0xb5e00086bd11de 0x1ac1648acb0609 0x42435886770802)) (q (w 0x23140ed829d177e 0x238c184863f0516 0x182c27a831b1a26 0xbc00082450fea) (w 0x23216bcea705ae 0x23cc16b82dd8d7e 0xb861f6817e85af 0xa7e0c3829f06bd)))) (q (q (q (w 0x2ba171c2110719 0x4143f740af8516 0x1bec18f42e58ad6 0xbb6289804c85d7) (w 0x1c5c177c6570825 0x443c284f4860b 0xbc182801b0032 0x25dc2098b7e860b)) (q (w 0x10dc38b86bd060a 0xbbc55743058e2e 0x29f2182c717060a 0x355c1ab431587fe) (w 0x1c5c01783050c92 0x235c6eb81bc864b 0x72449481990afa 0x3c46f980ef0396))) (q (q (w 0x1fc440a8c7f0726 0x90444185011aae 0x1c5c3248445005e 0xc14324832500ee) (w 0x1c5c35e802f0a02 0xc2411e88d0864b 0xca6190831f02fa 0xe4c0be812108e5)) (q (w 0x5e2197c8091202 0x26c04782b11766 0x1a8425080c30192 0x38c197823d06ee) (w 0x1af4192894f0652 0x100406585fb0482 0xc14324802f088a 0x22243c1409b8e2e)))))) (q (q (q (q (q (w 0x12e40e583d11252 0x156c0748b1b03ca 0x355c5ae8077106a 0x248443b802909ee) (w 0x26c49387ff11ee 0x424065826f0bf6 0x189c12084010c92 0xbc1c98305088a)) (q (w 0x61204dc7170d7a 0xe640e48a691316 0x38c07781db106a 0x22c2061c9210136) (w 0x30c717834113ca 0x23ec57740c98e2e 0x13dc06180c910ee 0x1af401789271242))) (q (q (w 0x22c46b40c38e2e 0xb0431f826316f6 0x5e63e0832e8193 0x5c40e481db0309) (w 0x29a40bc88d71be6 0x18fc16080c901c6 0x5e60ed86e68193 0x1af447d87170192)) (q (w 0x5e2064c0c30136 0x90604d823d8e2e 0x22c6f9826311ad 0x1f0444182ff150a) (w 0x5f406b43058e2e 0x18fc1608305129e 0x26c06180c90482 0x52204dc6bf0d7a)))) (q (q (q (w 0x1d2061c811035a 0x147c213842d093a 0x145f581cb1036 0xa2c01787171c3e) (w 0xeca064c6bf0136 0x2ac21581c70d1a 0x182c15180ff00ea 0x72c40d8127054a)) (q (w 0x35e2f7828b0e2e 0x4a426f81a70765 0x23c417f81a10156 0x11ec2f780d7047e) (w 0x11043eb80c90a5e 0xa2c22683c50786 0x32604d87170d7a 0x19ec06bc2ef0021))) (q (q (w 0x109a093c09b0e2e 0x25242f681cb0a3e 0xf7418a86a50d36 0x1c5c4b280110cae) (w 0xdda0d6c28b005e 0x6f434e82c9050e 0x4420086490212 0x1c5c0d6849d0922)) (q (w 0x19dc06b40118516 0xa2c06481270022 0x4635f809b0e2e 0x1004064c2ef0035) (w 0x26c14580990e2e 0x4245af801a81af 0x49e14581f70bda 0x35c09386770191))))) (q (q (q (q (w 0x32604d87170516 0x1c5c33b82ef0031 0x324008809b0516 0x6f4146837681af) (w 0x192408480ff00d6 0x35c2f68b5f0ada 0x1afc04d828b0e2e 0x8fc050406b8192)) (q (w 0x119421580750396 0x3fc37383150bde 0x64248865716be 0x44006806b10ca) (w 0x26c14587170192 0x10ba035c1db0023 0x2aa016c427005a 0x35e0d380c983ae))) (q (q (w 0x147c06383b309be 0x1b9c3418681005a 0x1afc01781cb00d6 0x4422187170d7a) (w 0xa2c04c85ef0142 0x239c215406b8136 0x31e3418681076e 0x147c34681290fdd)) (q (w 0x1d429a842d0856 0xfbc06380ff0dce 0x8fc1a68017001e 0x1c5c35e828b005e) (w 0x4200bc5ef0886 0x14e40c44075847a 0xdc006812909be 0xbfc215846708d2)))) (q (q (q (w 0x284372806b002e 0x1d4340802d0a3e 0x1af400884430132 0xbc04d828b0e2e) (w 0x9541d7400d8d7e 0x1c5c00b82ff001a 0x26405080110d7e 0x36035809b0516)) (q (w 0x1c5c1db868302f1 0x17bc00689cd0022 0x5e04d828b0132 0x3c1f7815302f1) (w 0x3400b8347047e 0x28404c85ef00d6 0x26c38b86bd0516 0x3600884430d7e))) (q (q (w 0x1c5c3c881c70761 0x234a007c717075e 0x5e04486cf18ea 0x23f420e812b067d) (w 0x4fc00b835b02e6 0x1af401781cb0682 0x4422786bf0e2e 0x26c00683fb07e2)) (q (w 0x1d4160863f001e 0x1b940b8853a801f 0xfec14a80750022 0x5cc017809b001a) (w 0xc0446940118022 0xbc1c98929000a 0x26c00683fb0516 0x9e2006c011001e))))))) (q (q (q (q (q (q (w 0x1c5c006800f8122 0x24410282788023 0xde2b68098802f 0x11ac01780b11835) (w 0x7b4116803680d7 0x126438d89c2806f 0x34446040758c4a 0x191c0354089910e)) (q (w 0x291c27d883480d7 0x2864cb896a8137 0x9a2063c02f110d 0xf2c65b40ff83c2) (w 0x25ac4a9860909f6 0x14f431f81751256 0x306a035c06b005e 0x2302084c02f08d6))) (q (q (w 0x7b413c412794be 0x4a431b81088253 0x8c00541098162 0xb5c438400b8386) (w 0x182c31f8c528253 0x18dc0358075110e 0x2c144b5846b1836 0xbc0ba89530162)) (q (w 0xb43f9895c8257 0x12644cb828b02ba 0x54e017895312d6 0x139c4ae8b3702b9) (w 0x146c00e856b02a6 0x3dc4a9812b108a 0x1c6c03a888702ea 0x25ac08486c50c7e)))) (q (q (q (w 0x2c460d8637160a 0x1ac24c802f08d6 0x23cc0ba80cc80d7 0x4240588b0500d6) (w 0x45c138406b805e 0x3fc4ae40758686 0x24ac27d83cb153a 0x1ac29e81ed015e)) (q (w 0x2c6017817512a6 0x182427d83cb1515 0x23cc38d80af1256 0x1ac29e80b1019a) (w 0xbc0ba89530b9a 0x2c420081fc8163 0xb6584802c8163 0x18ec534835b11b5))) (q (q (w 0xd7446d4117805e 0x743c88a690356 0xbc38d80f70d42 0x126416c8a948257) (w 0x45e08b812a82a7 0x170c2fe815311e6 0xbc31288870932 0x7b40f0801c8257)) (q (w 0x23cc05f80cd029a 0x4ac026811702a7 0x12bc24c85cd005e 0x45c01781528257) (w 0x1ac095802d009a 0x7f424c80b10b9a 0x128c665402d895e 0x146c287884512ba))))) (q (q (q (q (w 0xbc29e802d09c2 0x45e0ba8952805b 0x45a095c02f005a 0xbc058892b0bfe) (w 0x1afc06641178256 0x54e17082d48257 0x44c0c58e090edd 0x2e445188c1060e)) (q (w 0x1b141cf839d05a2 0x2574039806d103a 0x2114304892b016a 0x221c2fe839300c2) (w 0x289446040b98c16 0x221c05c83790227 0x184422860b0bfa 0x57635b8da48173))) (q (q (w 0x12bc030806d03f1 0x25ac40e89150172 0x8ba05cc0cd0256 0x170c559816f0cce) (w 0xbf40eb83ac8257 0x25741a0816b02e7 0xc8c01a88450256 0x91405c88f3122a)) (q (w 0x4ae4b585c31b4a 0x365c0b5c3c9112d 0x41411980290ea6 0xa449a832d00ae) (w 0x170c6d28403008e 0x5fa0c4c4c5060e 0x142407b818b972a 0x89c0b541ab82ea)))) (q (q (q (w 0x6ac0dd848b1b2e 0x13140c487bb00ae 0xc1c2e184030052 0x4ac03c405781c6) (w 0xc1c44f88c08257 0x2e4479812b0636 0x5ae0b688748257 0x20c211816710e9)) (q (w 0xc1c0b2884482cf 0x4ac18d83630422 0x25ac05c88f3103a 0x144c0e4815e8257) (w 0x1cc317800512ba 0x23044f280e3068e 0x72421a415f806a 0x20c07d817e82cb))) (q (q (w 0x81c17a82f68107 0x118c01582b081f7 0xff2015c07d08d6 0x96a03ec09901fe) (w 0x24aa051c25d0146 0x257440883f91bbe 0xc9c10f819f0f12 0x6260878105122a)) (q (w 0xec0cfc11d1181 0x3b414241ad910e 0x264a076c345066a 0x133c2558da50e92) (w 0x2304193822300da 0x84c204866301da 0x6b40c98ab307e6 0x221c48a881d025e)))))) (q (q (q (q (q (w 0x170c28085cd0172 0x2112076c5fd0d8e 0x3b6076819380c2 0x6b628882610f9d) (w 0x33920ddc20b04f1 0x1c6c0e541bd89da 0x47e08f81ae8387 0xb720d7c16906b9)) (q (w 0x32c1ff88710c1a 0x23cc01786490002 0x1fd446f88ef11c6 0x2e4065c401088a) (w 0x355c0de41f78cf6 0x44b28485044f 0xa2c479802f0c92 0x2e40fb80cb11d6))) (q (q (w 0x7de03f80aa8197 0x8be187862d0191 0xec40e383df075d 0x8f63658b8e8467) (w 0x8fe1ae81690155 0x250a032c28b00c9 0x3dc28c4241842e 0x344048425582d2)) (q (w 0x3dc1d942718cc6 0xec2143c71b050b 0x37cc03b428d8392 0x1de4a7884109fe) (w 0xd41a3805d0ee1 0x17ec21f8b6105fe 0x198c05b827880bb 0xe6c497888301a2)))) (q (q (q (w 0x4402e81cb117a 0x1dc09783930052 0xbc4a784f71aae 0x894085405d8d7e) (w 0x42e625805c80ef 0xd9c46b808b12ed 0x22f202ec05d0216 0x42e02e8aff0396)) (q (w 0x42c42082110531 0x17a02ec71700ba 0x1ec477410b8d7e 0x54a02ec96b00ba) (w 0x1ee0ba851701fa 0xeb20a9c169053d 0x138a14ac2f10682 0x159c1ca802b04f6))) (q (q (w 0x5fc047817102da 0xc3c055402b80fe 0x2daa03fc1d1038a 0x122403d41c583c2) (w 0xa6612a835c83a3 0xcdc082821302ed 0x5cc11f41778672 0x9840a541739622)) (q (w 0xa7e17483750297 0x5fa151c3430769 0x7de0d7830f03ee 0x1742164c30f047d) (w 0xf2c30484bd131a 0x82c38c42d589f6 0x18c256806b06e6 0x126400e85c104c2))))) (q (q (q (q (w 0x74200ec51b03da 0x7460ba814d03da 0x16ec3e0851b11c5 0x18fc258808d00c6) (w 0x29c41bd86e70d7e 0x2fd2170c14d11e6 0xbe449542e98c16 0xbc0e8895305d2)) (q (w 0xb8602e82e100da 0x31a051c3fb0145 0x2a5c60d42e185c2 0x11dc0f0806307fa) (w 0xbbe0f6802f0b76 0xff4124821304b5 0x2c404882ef0a22 0xbc305892b0bfe))) (q (q (w 0x126401685c08163 0xb60f680b10a36 0x984058c2a70155 0x145c2e085bb093e) (w 0xb64016808d02ea 0x17401781ed11e6 0xb606382e1029a 0x1afc31f8c530119)) (q (w 0x23cc538837b0dce 0x174305802d105e 0x55e0ab884484b7 0x96e016825b00c2) (w 0x96c4388061104d 0x146c22c402d805a 0xb6627f8af084b7 0x9a2052c0a50295)))) (q (q (q (w 0x18c2dc414b841a 0x9e2170c1090a9e 0x18cc33542ef8cc6 0xbde11b883e85eb) (w 0xaca17cc14d00f5 0xace24c8091014a 0x6cc356822d0a9d 0x720d9c4e70306)) (q (w 0x18240d9401d829a 0x914036801d1256 0x12641708092803b 0x2572049c2770a36) (w 0x8c0ab808d003a 0x293200ec1ed011a 0x11c0d641b383be 0x6cc10680910156))) (q (q (w 0x14440f0809301fe 0xb406e801d03da 0x234011815700ba 0x7b4159401d81ba) (w 0x3fe3008afe8127 0xff417b41ad9182 0x6ce20185ff0306 0xf4052804d101d)) (q (w 0x7b40d9892b00e6 0xb40d6834512ba 0x6b20d9c05d01ba 0xb40d984c50076) (w 0x55c00e808d01ba 0x7606e808d0046 0x72016c2231285 0x18442281d1005e)))))))) (q (q (q (q (q (q (w 0x9e200ec02f01ba 0x1ca457f41ad84ba 0xddc14241b391b6 0x77e00e825f03a3) (w 0x20431f83c719ad 0x2844f58c1b1256 0x5c10581830156 0x98412f8279054e)) (q (w 0x7844ae811700c6 0x7402e81df110e 0x20600e825f0502 0x20417f825f0509) (w 0x83c13c401d803a 0x76017801c8103 0x74050c0ad11e5 0x77e02f801c8307))) (q (q (w 0x174036860b03f1 0x60c48a881d095e 0x23ca0fcc88711e6 0x7e60fc820b80c2) (w 0x83e02d8abd04b1 0x286c475821304d9 0x14542e2874d0352 0xa446f8c790ba6)) (q (w 0xc1c27a82bb11c6 0x251c58d84b907a2 0x1fd445589e501d2 0x8b630584f70ab6) (w 0x9bc0d48217088d 0x28c12e863d11d6 0x22ac47188df0fea 0x1fe03f81f68147)))) (q (q (q (w 0x1fc46281410451 0x1aec31580a30eca 0xa446f863f0b9e 0xf44071830715fe) (w 0x3a44a38b1b0972 0x156c3fa88ab13ca 0x14ba0a0c60b09ee 0x6a60d488eb04e2)) (q (w 0x20bc15d81410459 0x50630587f509ea 0x58c2d6824715b9 0xfec26b856b0a66) (w 0x2b9447581230a26 0x1d6c3be83f706d6 0x2a444a180090f12 0x12cc35785c501d2))) (q (q (w 0x174c5bd83d1096e 0x344c59b8c790bb2 0x13d4471802911be 0x182c27b855b0fea) (w 0xad43b2807e8013 0x10f203fc42306da 0xf442e786bb0dc2 0x2c6c4a384b90512)) (q (w 0x1fd4184831f01d2 0x13dc2ad802911be 0x2641780090c16 0x504004807f1189) (w 0x7402e82dd105e 0x31e40d4400983f2 0x43447188df0fea 0x1d94373407f8c16))))) (q (q (q (q (w 0x18fc0518c1f0283 0x251c25c83d100fe 0xc1c4f280e91636 0x1fd427a88ab0576) (w 0x182c27b810d0ab6 0x28e60f800e80ff 0x9f460f81230589 0x231403f835d0146)) (q (w 0x2416e882f14d2 0x77c0fc801d00ba 0x260fc82dd095e 0xb7203fc10b0039) (w 0x28e60f82c11b96 0x28c091c02305b9 0xb62051c00903f2 0x6a660f816381de))) (q (q (w 0x6a40efc17d05c5 0x17400480a30246 0x17c438400983f2 0x240fc801d0d7e) (w 0x28e05a88ea8013 0x8dc01c80a710e9 0x13141a2809101be 0x6dc3b740a78076)) (q (w 0xe7c1ce82b9037e 0x170c40e80ed02de 0x1b405385fd06c6 0x12bc08e88c10076) (w 0x17440e88450306 0x23cc0048245003a 0xcaa030c8f300c2 0xc1c11181f106a6)))) (q (q (q (w 0x6ec3b240a78b86 0xb0460f80df8dce 0x150416a40ed80c2 0x13dc1e58145196e) (w 0x18408580ec8247 0x28c4714061803a 0x1aa407f81128147 0x18405684af103a)) (q (w 0x23cc02e801d0012 0x1fc004c8f30326 0x2cdc31f80de80c3 0x240ac800f02b2) (w 0x372a004c05d00c2 0x10aa007cb370c7e 0x7c2030c43105da 0x74c004407f8446))) (q (q (w 0x5e40dd82a4815b 0x2cdc31f80210826 0x24a402e82050bfa 0x100c06fc0090726) (w 0xa4c093888681db 0x3b41cd8b370636 0x81458a800900ba 0x2405681c9025e)) (q (w 0x3b60fd83b0815b 0xe6c27a817d0635 0x74c0e588770fca 0x174056801d03f6) (w 0x17fc0be40ff8012 0xe6c06f831b0217 0x7ec097805d0396 0x3fe07f8009048a)))))) (q (q (q (q (w 0x72a089c1d3110d 0x27ac49b88c1040a 0x17407f81131256 0xa02056c0ad0012) (w 0x81415383b301ae 0xebc0d382c681af 0x3fe13c82810762 0x44e41382ff01ad)) (q (w 0xc845a0812106c5 0x44c007812182fa 0x1b1c2fe85c30726 0x2402e80ad03f6) (w 0x37c0858afe8227 0x2b41c9813f1252 0x2b6004805d048a 0x17f42e181630241))) (q (q (w 0x17405680df8d8e 0x44c00481fb0726 0x42e0d78790815b 0x44e53488db01ae) (w 0x3b2056c009015a 0x24bc44340ed838e 0x2b400b80088243 0x49e0e380c8815b)) (q (w 0x1de03b82250191 0x7240fd80ad082d 0xbc406b40c98012 0x5660ed88e0828b) (w 0x21f40c1c00f104d 0x7ec056805d028a 0x2400880c90012 0x2b40e48416828b)))) (q (q (q (w 0x4fc010882a8327 0x7ec30581630bfe 0x23820d3c05d0012 0x18fc20981790376) (w 0x240fd81a7166e 0x5e6064805d028a 0x7ec1d780ed07bd 0x1de0fd807681db)) (q (w 0x58c47082f30825 0x6b40408077027e 0x5e4076834d0502 0x7ec0a282450192) (w 0x1de056800900ba 0x5a040c2f11509 0x182c27a88c10042 0x4bc040888705ce))) (q (q (w 0x75c05840c9903a 0x2112025c04b038e 0x230418389531502 0xbc41d783410163) (w 0x245c2a140ed910e 0x2a041e981458612 0x3b43058b790422 0x20741c980c9108a)) (q (w 0x1dc1028953122a 0x2b4004801d00ba 0x3260c9800880ef 0x3b658785a311fd) (w 0x32600482050191 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2105597),(2,69825498636343),(3,1360506087669607978072003437171516112829177862),(4,15302393982),(5,116558434132033),(6,139101173964902),(7,9445872433076642684953),(8,16980123750),(9,1153050712592744550),(10,15638241382),(11,12953043046),(12,128657491853459),(13,128657491853475),(14,15301853280),(16,31435871794162691184336920),(17,5704785945),(18,405371247275474967),(20,119),(21,5111692163220653989626438203744300),(22,17614360255191490535188174702609743876),(23,2072672),(26,106115154387097),(27,71939720388244204157714528),(28,6789163011583706447916),(29,100616656592982),(30,905332388095271008),(32,1490951),(34,1026877343580626951),(35,13423403111),(36,1076488965479981159),(37,9445602260533132640300),(38,14362927207),(42,468399103009824785),(43,90473503403997785175773602871666121946710898828865010849795971201030254903302),(46,1867876),(47,14227873857),(48,70125372288514442816192615),(49,122610244370528),(50,7933005278036761051238),(52,7969898764533436194949),(53,15906611296),(54,532541),(55,564564738362135371138772672537),(56,14295408787),(58,869295344537772128),(59,15302557822),(60,16912924732),(61,8412674674294086901856),(62,77380034150460426097049696),(63,3800470662187575492643),(64,1153027618821578796),(65,990879889220476972),(66,13758472325),(67,16980353237),(68,1135007172930682983),(69,1794235),(70,14228652116),(71,87971266199692),(72,16040050790),(73,7416352310089361440864),(74,1071986469458272300),(75,1967626490880327118079514537869318),(76,130857454583910),(77,954873082366599253),(78,56628808704041),(79,116556755902524),(80,138552693751905),(81,58034675030105938066997312),(82,9445638276685834993760),(83,35667112162807846250405923),(84,125907840344228),(85,11678236816),(86,15301853229),(87,9445804952206466400352),(88,138552693670040),(89,2109529069008961982502910709399558),(90,7933005280784667582566),(91,16625997382589686629092938503602780513077391859736),(92,15301861441),(93,1967626492090138448963675242037254),(94,31435650392710205176750097),(95,138552693751960),(96,7379521881134630494280),(97,65894390228326215200850017),(98,633883637684813139324030418988),(99,11275075624),(100,15302074494),(101,1058471269643575398),(102,125358553686081),(104,60480052191273),(105,8449514115398290841644),(106,55531914469381),(107,12953452670),(108,106114549809196),(109,7969822190145161552008),(110,12885688384),(111,633901768472689503977576144921),(112,1135024766056390753),(115,3247009793179455217672),(118,1703885833532305516343496322105348),(121,1004420927356928096),(122,10268876947),(123,12953329760),(124,13422501913),(125,8449532129795189547052),(126,14295441557),(127,140750441873534),(128,1062975419631083653),(132,130306959982688),(133,12953542833),(134,58830852235309),(136,572022031244861531),(137,138551418142765),(138,117111478820960),(139,121502813650989),(140,5638727773255976118991888419274760),(142,532535),(143,8191196642473411862681),(144,1153060056025210920),(145,32644834507279213687021574),(146,9335097446924455206956),(147,12953436321),(148,864783494277496892),(149,9298185926781910712380),(150,1153047412648255532),(152,900820541056557159),(154,7084238822330750910504),(156,1416257944351127874002426289137878434924511236),(158,532378599608658535335627849753),(159,139100503080984),(160,9445872506203092287552),(161,1153027619761102944),(162,19949637481630433974206468),(163,172880391391568124506847047286924408569860),(164,999917329072070758),(165,140752387956862),(166,10805780576),(167,972895725535322167),(168,633901773379523445728943349780),(169,8117409662880038772780),(171,10201333784),(172,9335106465120101433428),(173,491555),(174,468429891483099141),(175,9298064342788930216063),(176,16912957485),(177,9445872431976056954905),(178,12953395353),(179,138551015612460),(180,12550660251),(181,1135009921307467908),(182,12550627475),(183,495452590436966473),(184,14698373275),(185,869297544769233065),(186,14832803936),(187,55617339679034911734030409),(189,10805797005),(190,139093858557997),(191,120957017686156),(192,14832328845),(193,633901770870995938585048948776),(194,120957017735316),(195,120957017735308),(196,23021025977955923591312393955707145230251427241988),(197,68916889258320926084432020),(198,3726679200437400870932),(199,69827176546398),(200,19042832368891128478564358),(202,584362711161498060632718368812),(203,15772115119),(204,4685909894469521956895),(207,16912924737),(208,7933005268139209949286),(209,14295408773),(210,58337423065901253399879700),(213,68916704777362242811363424),(215,1532063),(217,138550947799085),(220,19608344260406572436241149817239355408),(222,572010485164728400),(224,8634058123377506631851),(225,106115154255968),(226,65289927250955012343316576),(227,12953329823),(228,12953329817),(229,140750441865369),(230,95668317397088),(231,9445795941158921568352),(232,140750441152556),(234,70126146939164004134969480),(235,12953329809),(236,14499631789826468495405),(237,16980353243),(238,7674714813513627435144),(239,9334917238609271955481),(240,122609975935072),(241,13422559304),(242,21103887997606946652376657574936903686),(243,468404600568045593),(245,7951019038278024659525579240570886),(246,17248010336),(247,436899197540261968),(249,7449534511),(254,15705284704),(255,125905155678252),(256,17614380564842122723481809077036810246),(257,57181383303245),(258,17248559230),(259,125905155432492),(260,756695457980252205),(261,16913006617),(262,16040452222),(263,6751904687879830634521),(264,5704744985),(266,973052910991620420792683610144),(275,77380587570756901772386384),(277,116561655931021),(279,106115422756908),(280,980486899010330981967573336158),(281,140750441873452),(282,11745435750),(284,15772115107),(285,954878033189175392),(286,391843407506751513),(287,12550783120),(288,17614096549201299243041559101837459460),(289,106114214789216),(294,102816082649132),(296,70122383560138450501558357),(297,17282012711235513112838128618849746948),(298,1153027620029554784),(299,1139516821147672745),(300,40134926188569),(301,9445723868168969199712),(304,122606217838688),(305,3959791636),(308,140753462083710),(310,118210990227558),(312,131400095686697),(313,2251609940123301666887350513639463),(314,1338772741642229448518014897012740),(315,11879653420),(317,102815814148140),(319,129205167022124),(321,396351403905458184),(322,140750441807968),(323,12953452640),(325,15638012006),(326,140750441873561),(330,869295344739156012),(331,1004422578033385569),(332,140750441898080),(333,67405658196827444154982497),(334,16980353229),(335,77378668843675153561550892),(336,100067035119783),(337,869295345208860768),(338,1053962173263708200),(340,1062946280492531756),(341,8707655929794820931628),(342,1062946280492335148),(343,8449590663947169660972),(344,1062946280089681964),(350,262470492295730749825259552774),(351,436899747228983364),(352,16980484140),(353,15906480172),(356,12550537260),(359,792729753094504550),(363,864747207843610665),(366,16980115540),(367,15906725932),(370,968384427649130519),(371,1153027619761102892),(372,454910296508039209),(373,48384216432660),(375,17180901487),(376,106114751733804),(378,1648386740299612203),(380,1026937826451857504),(381,463924643527991334),(384,1044904939383906359),(385,9334921779596522643480),(391,12550791212),(393,1825629815405912092242252031639556),(395,123314529237294834260738094),(398,250093812170479054772102021124),(421,65965413987461547400737329299561955332),(426,1134999472053813256),(428,4686022466316049661978),(433,3837377677078271852550),(438,15772114988),(439,7416280221156490354733),(443,12953460780),(446,990902431893364832),(448,6899875010021461950508),(455,869295344135118892),(460,139102986444844),(461,12953501747),(465,1139440945650311193),(479,116558433812547),(480,30529029805961730265759748),(481,108312768168068),(482,109412279795844),(487,1044961020786016300),(490,11953868503918762827780),(492,262470491963644319402769727532),(495,106114751643692),(499,1044961021389742124),(501,954875284611965060),(506,869287647553724460),(508,179227241136199),(509,118210990497894),(510,14362935495),(511,15637749862),(512,16040943718),(516,60480052568134),(520,4021858630813608386630),(522,554003234286264358),(523,140750441676844),(527,1153027619828342828),(529,12550692908),(530,56631627522053),(538,106114214789273),(542,4021867639112307589164),(547,454891052973998115),(548,30829600855720030204313616),(575,574473094970082794893888233608),(579,69825565704251),(580,9445723874768790487136),(585,14027432032),(588,14027399264),(591,14026940512),(611,53199008586589874149933100),(612,1058471818325942316),(622,139098422149144),(626,125905424130092),(629,497712046936370435849636716608),(631,4685909894469454659609),(634,454916894383218694),(638,1139541012483932287),(641,3837359656632313913361),(644,119311441764448),(648,119311441272928),(653,119310501748832),(657,977397680794959969),(661,534855080571475257047529177126),(667,116558433886297),(675,66196621683229327168446560),(678,14832853205),(679,15906586668),(681,121510330736736),(685,468429892490010629),(687,15705284821),(688,4021719004379605180441),(691,9298154428528259072097),(700,139101174431904),(701,131403116503085),(703,1004359347591594057),(709,138551350501421),(723,572010482681241625),(724,2150175606465359978507264189399046),(731,3579082731499055996953),(732,9445732885817342951520),(733,9445732885817342558304),(747,463926291050405933),(751,7969961822626277163154),(759,16040452198),(764,1044943977483411558),(767,56631627522121),(768,138542827675693),(776,4501537032622733484087),(777,8707894634869057962028),(778,69218936178212807294337126),(780,109962437927015),(781,77380034168475377247715372),(796,3837377679278167236613),(806,4686026994657910317094),(809,1153052361860161737),(812,125907236102188),(822,105563317854232),(827,129208186880102),(839,7121267468500743290921),(853,463922444504809545),(868,314456719431473752424658894852),(874,842266049990410284),(881,1071984269093052518),(895,9445795929614049419308),(908,9445804952206936621100),(909,17248559200),(911,3911128627875431415874),(912,14499438098204019703812),(913,14647012050793696116740),(914,163424709428498568361369796612),(915,14794586003383372529668),(916,138542559223853),(917,1783450743219552262),(918,288260065650212871),(919,1841997538375368710),(921,4381396661448205501247892283007014),(922,57177356419089),(924,1004417622379003936),(926,819747498070695971),(927,1765436344710070278),(928,14757800630218742456338),(929,1805968741356404742),(930,57181383401549),(935,3252503),(937,572022030372397118),(939,3579064689608527888401),(940,71335294371918992561193056),(942,3355648005),(946,1139539363417817152),(960,158475367750253137817556353030),(961,1783483732595408962),(968,12953460894),(969,138550679609369),(970,1837526928123854914),(973,1769972933713297474),(978,3187055),(980,3219821),(981,262470491963644309505084358662),(989,14462819345579271913478),(990,3800470659438259544099),(991,100616656674969),(1005,129205905178726),(1016,50583441154067),(1021,94019519832167),(1025,1842007436060737580),(1027,40135395975193),(1029,864780198695960640),(1035,8560181062994285076582),(1066,819744202422255670),(1068,1338787600549625932900488028667908),(1082,138549337931908),(1085,138554170384468),(1103,106115154387046),(1105,6752301057431114416230),(1111,1135036311263821868),(1114,15906676780),(1134,3691192325),(1150,14698373267),(1155,11602029752402043787644045980056605914803732529156),(1160,38387896309796549945917471),(1163,1787965339372404740),(1166,314473947251642101741538902022),(1172,12214337590),(1185,262470491963644302907209203716),(1187,2109620691987591973776025626656772),(1190,463926291855761449),(1192,106115154387040),(1208,70125667436400930001584260),(1210,69825297080375),(1224,11879653534),(1227,59380540940329),(1230,69826370822199),(1233,463904850171019305),(1248,9445872506193293516825),(1252,534855083523274103454310801556),(1257,97318120980524),(1259,47834460618772),(1264,633895425929192633554361434208),(1266,450580),(1269,6913040452),(1270,1026926275069509696),(1272,468429893161099269),(1276,33551602663442038795665414),(1279,8560118009301034098824),(1287,572004985391734809),(1290,572024230804963375),(1293,688330328327437770552456183826),(1294,109961364119641),(1298,100616656592998),(1299,1026913080929976360),(1301,69822948237334),(1305,69825297104947),(1332,483373),(1333,67627213717605),(1335,328785314464317460),(1338,531457195314110505),(1339,62870636594534725597626501),(1344,5704663065),(1350,3136275277845557878804),(1367,1053962173263970376),(1370,391847256133091353),(1372,50583441154068),(1398,5704744979),(1400,77380586962749510794944532),(1401,1153027619761234080),(1405,4353827965997123420182),(1407,491575),(1410,15906676954),(1413,11274977320),(1414,995415928669397190),(1416,101167352111273),(1419,1044961022464073892),(1421,468429892288667669),(1425,454903697760395289),(1431,837769594772832323),(1435,7248601189),(1436,56629010030633),(1438,1135007721545449496),(1440,531481937547378695),(1442,7969822190145161560087),(1454,6174711833),(1469,59380608049172),(1494,69822948237350),(1504,468430988847112200),(1508,3579064689608527872017),(1509,2576128492272046993798200480104454),(1514,3726638666390681493524),(1532,48380189507591),(1535,436899197540278292),(1549,138554170360012),(1557,396363501956341780),(1566,46733271195673),(1570,6752183928100768555049),(1572,140750441676849),(1584,138550948593749),(1585,138552693702808),(1586,468400752277266437),(1592,468404601037856803),(1593,138550948044825),(1596,59380608049187),(1599,50583441154115),(1616,3136275277845490769940),(1617,61029875048489),(1629,572024230268117079),(1643,8707854107422362206348),(1647,38387490386846387553165344),(1648,5704704025),(1663,7969961822626277163157),(1671,468429892288585753),(1696,207996898847158477818741964804),(1707,140754468831325),(1713,204819),(1716,118210453495961),(1722,117658147291287),(1760,56628540153878),(1774,38387195193896963911598121),(1775,31435650374687562276347921),(1798,572013781484757033),(1807,1053962173935091798),(1821,138550947881021),(1842,97317987090473),(1878,572010484829167638)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2475657 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xbc41d783410095 0x1dc35f88870192 0x241028009015a 0xd3410280fe8097) (w 0xd6a056c2450646 0xc2419f88db0ff6 0x35040998bc081ff 0x41407f875d063e)) (q (w 0x21146b18245103a 0xc2c0288d4081ff 0xbd2099c31f0276 0x9242f384470572) (w 0x35043c382190f4a 0x4cc075831907aa 0x182c40e836301fe 0x27ac22d85c31ac6))) (q (q (w 0x3fe4228b370052 0xb441d981b1041d 0x211425780ff100e 0x2b44608505040a) (w 0x3240258017108a 0x1dc35f8009003a 0x2534010400980ba 0x5ec1af401d8c16)) (q (w 0x12e3a187408043 0x61203bc2050519 0xeca056c54d0a72 0xb4414240c98216) (w 0x1c8c118811081ff 0x17142e383c1120e 0x1932085c00900ba 0x1aec2d581e5005a)))) (q (q (q (w 0x27940748b1b096e 0x13dc21285c3060e 0x17400486c50bfa 0xb41138134805b) (w 0x18940398061090a 0x27b42ff83c711c6 0x2cdc31f86430c82 0x237c3fa805d025e)) (q (w 0x24017800110e2 0x2405c88f305ba 0x79403f8942805b 0x2bfc07484b70522) (w 0x1904321830713ca 0x10942e18b41166e 0x17f427b89eb0776 0x18602e80090d8a))) (q (q (w 0xd41a18579110d 0x59458541338392 0x4bc00480b900c2 0x48638d812082f3) (w 0x24a40bc817b805e 0x2405c802d0266 0x13d40be8afe805b 0x1447580b511c6)) (q (w 0x2d63fa805d0012 0x21c405a8a251155 0x2d600480b911e6 0x17427a815f1255) (w 0x27220afc81d0012 0x3f40bcc50d046a 0xd1c4ae815f12a6 0x344948887000a))))) (q (q (q (q (w 0x2e405a81c90266 0x23ca016c02d0012 0x2e4016802f0242 0x3c16e402d8012) (w 0x2e4479866d0002 0x18205ac00900ba 0x15a030c3071502 0x350439087270e46)) (q (w 0x254c28280e500fe 0x1840be884512ba 0xeec020831b0522 0x27944f58643004e) (w 0xc8c1838005166e 0x1742fe85c30172 0x3c09f40578012 0x3bc10040618e2e))) (q (q (w 0xefc030884500ff 0x2cdc32186411682 0x17f42e184af09ee 0x95c18488d080c3) (w 0x1b9c043887d0636 0x236a090c71702fa 0xd04095872902e6 0x2cdc31f8121110e)) (q (w 0x2d402b892900c2 0xb400480b90d8a 0x90a090c05d0bfa 0x23cc443813381ee) (w 0x2405c8121005e 0x23cc1d1866c8243 0x64e18380090172 0x142c06188fd0bbd)))) (q (q (q (w 0xf2408541a787f6 0x1b1453585d30bb2 0x6a602e86090012 0xfe411085031239) (w 0xf043c4834b03e2 0x240ec87831286 0x6b602e8643060e 0x1aec34f848503dd)) (q (w 0x1b6c088810b0cc6 0x18fc3218291035a 0x24ac304810d0352 0x254c46d80e5034e) (w 0xc6c53489e50eba 0xffc28285a719c2 0x221c422895d05fe 0x64c006881d122a))) (q (q (w 0x1b141918307000a 0x1ba072c00900ba 0x18fc04685f909d6 0xffc3b286e70d7e) (w 0x32c33688ab0002 0x2405c88f310e2 0x24a444f888680df 0x2e4072806f001a)) (q (w 0xb6090802d0012 0x2405c813311e5 0xb40178887005e 0xa4418c87bc805b) (w 0x7943f882bd1286 0x14f427b89f115e2 0x435f86e7011a 0x2d0408680b911e6)))))) (q (q (q (q (q (w 0x190c31f860b0b86 0x27ac1dd86c5132e 0x72a037c05d0012 0x1a3c1d640e58e2e) (w 0x24a4090c3430392 0x2e4097801d00de 0x1be02e80090c16 0x37e38b80df09b9)) (q (w 0x92463282191a81 0x170c5a083630bae 0x358c4cb86430c16 0x21641418a328327) (w 0xb4c10c831b1796 0x96402d856101aa 0x141402a8193100e 0x2e403080df108a))) (q (q (w 0x182c2e18b41021a 0xeec36289970c86 0x24a402e800913d6 0x2e403780b500ae) (w 0x149418e40578012 0x13f407485d30bb2 0x13dc578855b0c7e 0x43b2817d0dce)) (q (w 0x23cc3fa80cb05ae 0x2402e860b0172 0x904399406180ae 0x79425c851307a2) (w 0x3a458d89471256 0x2e427b84f50ab6 0x4bc362805d0c16 0x144ae80e3122a)))) (q (q (q (w 0x2b40a4406f8012 0x29dc1e240ad8186 0x60434c8697047e 0x65c11c87db0192) (w 0x21ec067835d0cee 0xf2401384c30216 0x174c2ec8a6b078e 0x14343998213122a)) (q (w 0x1bc4a980ad1256 0x144ae810d0082 0xc7c07180b91252 0x236c30581210736) (w 0x724362805d14d2 0x240308057001a 0x1cbc18b818e804f 0x3b41c580bb123a))) (q (q (w 0x93c02c80531796 0x140401386430526 0x1ccc10d80ad1256 0x257403789530a1a) (w 0xc6c18f800501c6 0xe6c4948041122a 0x43405c8121001a 0x17430580090d8a)) (q (w 0x1840e4812f00ae 0x77c0008162804f 0x2e402e88f30cda 0x237409c40538012) (w 0x166362830703ce 0x186077818d00fd 0x1adc1858c6504a5 0x2dec18f86430526))))) (q (q (q (q (w 0x1be30583631ac6 0x1b142e98a6b0215 0x1fe004805d0c16 0xcfc09e8d7506b9) (w 0x9241278213026e 0x24ac4a98a6911b6 0x43448a806100de 0x207442285050c16)) (q (w 0x1d14488873e816b 0x31e4535807f0e42 0xc6405a82d30526 0x24a41b1806f01d6) (w 0x2e46b1805500b2 0x2454422850500c2 0x14c02b800d103a 0x24362810d004e))) (q (q (w 0x762030c05d0c16 0x1e0439f8c790ea6 0x83c16981b50892 0x24a4030880704b2) (w 0x14146b1805500b2 0x3440e8915108a 0x174534860b0172 0x14c02b80090d8a)) (q (w 0x9540c24027804e 0x1ca407188db00a7 0xbc27d82e917aa 0x254a02ac71b022e) (w 0xdf4495805500f6 0x53402e802f022e 0x2e4016802701ba 0xa6446d40558012)))) (q (q (q (w 0xbc0ab8a810612 0x312459140578e36 0x15c4a984891256 0x3dc01781170e36) (w 0x9c06e805502ae 0x2402e80b9005a 0xb63328634804f 0x5ca02acb11024d)) (q (w 0xc8c03240618682 0x4147568b3c80cb 0x25d41728a2a80df 0x1fe36e861080f7) (w 0x20205ac1070625 0xb2c02440bb8e2e 0x35614e81588187 0xfc4109847f04cd))) (q (q (w 0x186c33184090bce 0x403986250a26 0x23cc47188eb0582 0x2436280cd004e) (w 0x37e02e85fd0b86 0x274c1d7800102bd 0x274c06f8347004e 0x240028027019a)) (q (w 0x25740d0892a81bf 0x28c1a380110072 0x14066802701be 0x400740398012) (w 0x2402e88f30cda 0xc0c092882c801f 0x2442288350c4a 0x3c54080a3804e))))))) (q (q (q (q (q (q (w 0x40a0400f860e 0x9c47980cb0582 0x338405140df8012 0x33401c800f01be) (w 0x1824091400f8012 0x13d4007403980ba 0x3e02e83230082 0x17f41098415031d)) (q (w 0x186c451826b0cc6 0x1cc31283450ae6 0x22ac09a82c10002 0x17401388f311c6) (w 0x1c5c20f40418012 0x1041a380351182 0x44e04041804e 0x24479866d0582))) (q (q (w 0xf6206fc02709ee 0x9c00486d90dba 0x4ac0a2831e81d7 0x109411985fd0002) (w 0xd040d28bf9077e 0x37c05180ef1252 0x274c27b805d0082 0x3c0138009019a)) (q (w 0x46ab82be8083 0x24a2051c8f3026a 0xe431f80a3006a 0x1741e5812f0e5a) (w 0x407781508073 0x174479866d0582 0x2112051c0270012 0xd0411980011a1e)))) (q (q (q (w 0x182401c80a31252 0x334013800f0082 0x289a007c00900ba 0x189c39e894307a2) (w 0x76c0f282a50a56 0x14f43f28873053a 0x17f42e180270732 0x17427b8871001a)) (q (w 0x21b4002887f0d8a 0xc1c43f85130012 0x4bc173886d000a 0xe6429e87f10e2e) (w 0x3427b8425004e 0xe602e800910e2 0x3438b818300b9 0x13d443b40418012))) (q (q (w 0x221c43880410072 0x33402e800f0fca 0x2bcc45b400f8012 0x16c44ce80398362) (w 0x494331848511a2 0x334312861b0dfe 0xe6429e82c10012 0x1060468717004e)) (q (w 0x28e586829b09a9 0x252c002803909dd 0x10402385230146 0x14f405d85371076) (w 0x21f41cc8717001a 0x9c0078953011a 0x33fc0d5400f8012 0x134201cc509008e))))) (q (q (q (q (w 0xfcc0b78ab50de2 0x170c01c895d021e 0x1b1449580f9060e 0xbc42288c10012) (w 0x151c60d403980ba 0x124c4f04041805e 0x1d6205dc71b0aa6 0x2ec2a380410a9e)) (q (w 0x1061ff80270a12 0x236c06c80c5059d 0x257411e8a0f0426 0xc1c08a80390082) (w 0x2442289511182 0xbc013871b06ee 0x374443871b0102 0xbc01380090172))) (q (q (w 0x1c40d188748073 0x1c60b3817e8083 0x78c40382d1050d 0xe608a81570072) (w 0xe40ba837d05f1 0x2405c80dc8073 0x1c6c0e840398072 0xe406680dd004e)) (q (w 0x2fe40a240398012 0x18e40778a810422 0x174305802709fe 0x2ee38d84168103) (w 0x2eb44ce827306b1 0xf7a062c0270012 0x3a418f40d982a6 0xc4450d40dd861a)))) (q (q (q (w 0x1de43a78723042e 0x156c57f80e906d6 0x3c30580cd004e 0x1b1402e84f7095e) (w 0x27940048039000a 0x314319835881bf 0x28ac7068753004a 0x1b7453a899d0706)) (q (w 0x2400286c501be 0x20401c84af001e 0x3c00480cd1252 0x32012c039095e) (w 0x24a4012881d008a 0xe4257800f019a 0xd0c1d6400d8012 0x9c1bb800d0392))) (q (q (w 0x940408844804b 0xe4257800f019a 0x39409f40258012 0x3340128081008b) (w 0x2401c84af001e 0x14f41cc400d801a 0x9c006891518fe 0x200a006c03909ee)) (q (w 0x1e5415e80eb000e 0x189c06583d11286 0x2c6c3b281e50972 0x37457886e7128e) (w 0x3c305855b0002 0x1b1402e803909ee 0x23cc16087f511be 0x2425780cd001a)))))) (q (q (q (q (q (w 0xe40078081004e 0x3425780cd11be 0x1449440018012 0x1e01c80090726) (w 0x86c6ef87430ef5 0x1ccc0cc83f106d6 0x140429e80a30636 0x53c495818b060e)) (q (w 0x257407e850d015a 0x40e489531182 0x2436280270726 0x1c02e860b0072) (w 0x10c1254007908a 0x1743058007007e 0x360078038800f 0x2c2c4ae834702f1))) (q (q (w 0x401c8009000a 0x24a400680fd0392 0x4442280070726 0x360008952800f) (w 0x9c012c1c9071d 0x440038845007f 0x17400e8928800f 0x221a021c0070726)) (q (w 0x9c0e4804307ea 0x740074043908a 0xe400086bf116e 0x1e003805d0086) (w 0x1a00ec0870731 0x1c0228845007e 0x93401082ac800f 0x71c0eb83df0156)))) (q (q (q (w 0x10411780708043 0x18a43c1403f8daa 0xfc457855e8087 0x10a01fc027110e) (w 0xfc42e9834b0822 0x51c26f86090b8e 0x414083856b1256 0x25d403d875303e6)) (q (w 0x1b741c1899d1456 0x1b14000803f11b6 0x144ae881d0a0a 0x2401c83070eba) (w 0x1c02e800d1182 0x9340938070807f 0x59c1c084c70082 0x10e01382f100ba))) (q (q (w 0x1fc05387530169 0xe400483831456 0x11602e85c30002 0x10c263827f0abd) (w 0x4ac02288db02ce 0xbc401f85c30bfa 0x20743628027110e 0xe4183875d000a)) (q (w 0x17400688c10012 0x62439a4005800e 0x182c6b180590eae 0x2304183875d000a) (w 0x1b14282800d103a 0x1c01c800900ba 0xd0402a8294800b 0xfe0ae875c801b))))) (q (q (q (q (w 0xe00180510231 0x1446328283012d 0xe43058505004e 0x34443404380ba) (w 0xab2006c027000a 0x5fc06c804104f6 0x42a020c1670042 0x2418484870eba)) (q (w 0x1166b180010072 0x11446d854f0081 0x1b1429286db0a52 0x182c3a2853d103a) (w 0x9c0008953001a 0x11602e8009000e 0x15dc2d280030695 0x174c314818f1976))) (q (q (w 0x1ec42e286d90e9e 0x141400085450e3e 0xe430587451ac6 0x1f12001c05d0012) (w 0x191402186bb122e 0x11450a85c3132e 0x1b6c2b787530a52 0xe4c3a280030876)) (q (w 0x1c40e86c50646 0x3430580090072 0xe02e8027000a 0x52415b88071255) (w 0x15cc651895d0dea 0x24440f587ab0ad6 0x207400089530d8a 0x182c2828009017a)))) (q (q (q (w 0x163cd803900ba 0x10e35980eb0635 0x236c24383850095 0x18a437a8cbb0082) (w 0x171443d85d30c7e 0x10c48880050c4e 0x358c40e86c50726 0x14140048003017a)) (q (w 0x1c013800112a6 0xe402e800d0c16 0x16c1e48418800b 0x15ac4ae81491256) (w 0x2410185ab037a 0x44a980390a0a 0x27e2020c05d0c16 0x15bc08885b7142a))) (q (q (w 0x104002843b0db6 0xc05e881d0d8a 0x182c00385050012 0x1601c805d001a) (w 0x6e4395803f0e45 0x179c65d821d0432 0x10c488843d0cca 0x358c01c80270012)) (q (w 0xfe02e89970b86 0x15bc32287a903d5 0xfc21d80418db6 0x144cb89eb08b6) (w 0x343058003017a 0x1743628505103a 0xe4c01c80270012 0x740074003800e)))))))) (q (q (q (q (q (q (q (w 0x160018039004e 0x3600180270039 0xfa007c0110005 0x189c4f5845b0082) (w 0x14f406a8997017a 0x14305800f0732 0x1b14282800d1012 0xe4013800900ba)) (q (w 0xc00383930002 0x9c00e89150007 0xe00080031202 0xc00480b911e5) (w 0x4001808d0d7e 0x236a001c6c10003 0x188c00040058602 0x261ed8000800f))) (q (q (w 0x2006c6bd0001 0x22d4000400f8c42 0x762ee80008023 0x2013c3e30001) (w 0xf3c00040398c3e 0x1062648000807f 0x2021cb050001 0x1964000404587ce)) (q (w 0x14632980008097 0x202ac12d0001 0x54000405d8202 0x1c630a8000802b) (w 0x203dcb170001 0x7fc00040138026 0x206157800080ff 0x2043c1cf0001)))) (q (q (q (w 0x34c00040978c26 0x29e27280008147 0x2056c2070001 0x2a400040b583aa) (w 0x607d80008153 0x306a05cc171030d 0xaa205ec2c305be 0x9b440b82a106ee)) (q (w 0xac2062c28b07f6 0xfe01f80cb8456 0x2302058c0030161 0xaa002c015000a) (w 0xddc164831f01c6 0x12066c3070006 0x6cc46040d38116 0xf0c13f801881ab))) (q (q (w 0x25c02e82a90012 0x108c03880a705e2 0xbc406580968033 0x16202ec003014e) (w 0x16c3078bc901ce 0x2304495888701de 0x254c40e8845122a 0x14dc069801900ba)) (q (w 0x18ec0e040198006 0xbc404b82a90012 0x9b416680c5014e 0x64069828b0dc6) (w 0x3bc5e486c880b3 0x230446d888711ba 0x16402e8953108a 0xc29b8019165e))))) (q (q (q (q (w 0x6606980bd0d8a 0x6446081c90199 0xd6a002c0e1000a 0x74018820903ea) (w 0x92a00cc0030456 0x2ac39281dd009e 0x1a7c1f885ef1bbe 0x66403d8791102e)) (q (w 0x14f42b3846302d2 0xc00c817f011e 0x221c0e488c1122a 0x24ac30780151256) (w 0x37407180f100ca 0x72421a888713ca 0xc4a988c109ee 0x354058800501a6))) (q (q (w 0x3840698043000a 0x6600180a0800b 0x254a002c00d000a 0x2400e40318006) (w 0x640028016809f 0x1660998005801a 0x23cc02ec06d013d 0x166001805900cb)) (q (w 0xc05f4071802e 0x1402c80710126 0x254c3c9815680e3 0x27a03dc0050006) (w 0x7b403e408f9c76 0x1c402c807d8122 0x1a9202cc00507fe 0x1c6c24c83770022)))) (q (q (q (w 0x21d413d808080e3 0x20c05c817f01ea 0x4c0fe408182ce 0x1ec38d837d0932) (w 0x1ee0018065000a 0x262041cc4918e1 0x3c44eb4093802a 0x1405d4097879a)) (q (w 0x7f204cc00501ee 0x3cc10985bb0cee 0x3dc4ae8a1b0a22 0x2e638d8015108a) (w 0x24c20081fd00a5 0x3dc05c84c507fa 0x20c390874d0e36 0x245440e80f70e36))) (q (q (w 0x3c406e8307110e 0x1ca446d89e501c6 0xc1c307831b1502 0x254c460892b110e) (w 0xc01480050132 0xc032807b00b2 0x7b400880ae8053 0x5403e40538122)) (q (w 0x20e014801680f7 0x2ba029c05300f5 0x2440f6825b0212 0x162c0948023108a) (w 0x53403d8003011a 0x162c0948023108a 0xa4041808d00a6 0x8e001800500b2)))))) (q (q (q (q (q (w 0xda014c011007d 0x1f424c80510026 0x4e048801503da 0x16002802f0045) (w 0x56001808b18c5 0x5aa011c57b06b5 0x11400e835d00fe 0x2f41b68c1b0012)) (q (w 0x8c13640098516 0x1acc128895d0dc6 0x21140778009063e 0x72004c28b0062) (w 0x318a00ec027015a 0x2600180150012 0x96200acc610061 0x8e082833f0426))) (q (q (w 0x24ac44380ef14de 0x1444f8031108a 0x322004c0190012 0x1c2013c0f70e36) (w 0x3bc46d828b04c6 0x24013803102ae 0x1c6c6248806804f 0x3dc490883b10fa)) (q (w 0x16c011813a806f 0x55c495888701de 0xc44f80370136 0x23cc0048005004e) (w 0x5c004c0030016 0x2400980030142 0x254c03783388013 0x141a1812f0006)))) (q (q (q (w 0x2400281c30012 0xc0324005802e 0x2840094009800a 0x340048003000a) (w 0xac0008102800b 0x6bc11f816d07be 0x13a000c30f06ba 0x2605380070586)) (q (w 0x2f460d80210001 0xc4257808b06da 0x250c00f88748017 0xd74313823902da) (w 0x245440e808b1836 0x2140fa82088027 0x10c0548cd706b6 0x2ffc29e83c70026))) (q (q (w 0xc3455c82eb1856 0x3bc54086b90616 0x2c40458061108a 0x2e005803109ee) (w 0x211446d87291879 0x2e00580148027 0x35c10283a70191 0xeb408f8790802b)) (q (w 0x7246b4808b052e 0x2a00bc34300ee 0x337c1024021804a 0xe434f869d090a) (w 0x2cc331801106ee 0x2ce46e081f30336 0x23040448605043e 0x28c010881d110e))))) (q (q (q (q (w 0xc427b812f0726 0x1da010c0050016 0x5940054015802a 0x199410a87ba8047) (w 0x268c00a86f10322 0xd9c16982db11b6 0x181410f8aff0492 0xc1c01188870112)) (q (w 0x207427b812f1182 0x2c0188021122a 0x18140904021800a 0x2c0108035110e) (w 0x15c4a9400b800a 0x27fa010c00b0006 0x1a406d897105fe 0x3dc003834700e6))) (q (q (w 0x1e00580210a36 0x1a6c33181430111 0x126438d803900d6 0x14005802106fa) (w 0xa2003c00d000e 0x1c17880a7001e 0x8600680308017 0x24aa00dc0410035)) (q (w 0x460d4023800e 0x6c4639808b06da 0x211444380ef151a 0x84257800b0046) (w 0x2e03080128003 0x1adc2a0802d0f55 0xb4c2b0828f0d66 0xd541088a8116ba)))) (q (q (q (w 0x221c02d8ca11792 0x2114077800b17fe 0x24ac30183bf103a 0x13dc25780070002) (w 0x600280b10042 0x44132822b0329 0x3c17f80a70096 0x2e0028007068e)) (q (w 0x72405b853d0101 0xc1c09786cd0726 0x14460809d11b6 0x1c0058619110e) (w 0x9400284f7095e 0x16a2005c0210002 0x2ce405b87350716 0x221c3338665043e))) (q (q (w 0xc1c0e484350112 0x4bc27b83931182 0x24ac3018915103a 0x4e00286cd000e) (w 0x2c009801702c1 0x600680010042 0x834350873904d1 0xddc1d981b1024e)) (q (w 0x1c50e82050022 0x2e00081130002 0x4e0e48205082d 0x4009801502c1) (w 0x24a2000c00d0016 0x21144a9895119c2 0x221c001802f0726 0x40bd8001005e))))))) (q (q (q (q (q (w 0x1c6c07f83548017 0x16c1228605001a 0x40ab800703c6 0x922003c00b000a) (w 0x14302821f01fe 0xa8c73280748027 0xbc30280131182 0x2c00380050e36)) (q (w 0x15fc13440018002 0x1e00282fb0d6a 0x387a005c095155d 0x2ac0058007012a) (w 0x4438c849f0926 0x9a403181e104c2 0x1410f80d10cc6 0x34000820a800f))) (q (q (w 0xc00680be8017 0x400c40138002 0xcc0ca8266802b 0x4c00280a700ce) (w 0x12403980b4802f 0x4c221844f07d6 0x30a00cc003000a 0x8ac1f582ab088a)) (q (w 0x6a011c003000a 0x7b400c80230012 0xf0c11d80550d3e 0x9dc0258015002e) (w 0xc008800f014e 0x23ac1838ddc8013 0x146c43888ab11c6 0x4c00080050a22)))) (q (q (q (w 0x5e00088f2801f 0x215200cc00300ba 0x6e000880b023a 0x7600880390039) (w 0x1a011c015018d 0x8c460800783da 0x5400c801b003a 0x5345a240198012)) (q (w 0x21c4455800f1b82 0x400280130692 0x6e211808e801f 0x3e0018015001e) (w 0x1c24c80390d35 0x23040f6801104e2 0x5400c800f0046 0x172003c00d0012))) (q (q (w 0x14440e240098006 0x67413a400f8026 0x1aac57d8aed0033 0x13ec25183f302b6) (w 0x207448a81e312ba 0x11c004800f00da 0x1b1c43a801f003a 0x5c00380150646)) (q (w 0x7600280210016 0x21a00dc0030035 0x4c0f68011053e 0x6604b80188023) (w 0xfcc3558afb15da 0x78c4ae84fb0946 0x11c007881d122a 0x7a400d806d0022))))) (q (q (q (q (w 0x1b1c00a8017003a 0x8400580070646 0x132003c00d000a 0x146c01e85b903c2) (w 0x4c00281ed0932 0x6e2c58078802b 0x544c8806b010d 0x5600981ed014a)) (q (w 0x6000801b000d 0x4140aa806710e9 0x15ac0a58afb039a 0x139c06086ab07e6) (w 0xd143df80150946 0x27c0f686c70076 0x84009805f0c02 0x179200dc003000a))) (q (q (w 0xc6c1f986b705de 0x11c0f1800f12ba 0x6c443860506de 0x17c300809f03da) (w 0x1c3638001002e 0xc0098021000a 0x1b41904001801a 0x600b800101c6)) (q (w 0x139c09881770181 0x8401d8345002a 0x2003c013000a 0x67c00b4001801a) (w 0x56c00c8afa802b 0x13ec25183f30d56 0x207448a81e312ba 0x44023800f00da)))) (q (q (w 0x406786c70012 0x54191801700be 0xc00280210016 0x221c3028c448013) (w 0x24300809f000e 0x5c02f80150236 0xc00280130002 0x1a)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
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
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  intro h14 h18 h26 h28 h56 h58 h60 h62 h64 h94 h95 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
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
  have u124 := (R u60 Z3052 60)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2475657 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3916,(R u1 Z3 1),(R u1 Z3 1)⟩,Z902,Z1817,Z2651⟩,⟨⟨Z288,Z3992,Z288,Z288⟩,Z1060,(R u101 (R u71 Z1999 71) 101),(R u120 Z2888 120)⟩,⟨⟨Z484,Z4085,Z484,Z484⟩,(R u120 Z1227 120),(R u60 Z2240 60),(R (R (R Z3259 u95 95) u123 123) u125 125)⟩,⟨Z687,Z1565,Z2408,Z3610⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3937,(R u1 Z37 1),(R u1 Z37 1)⟩,Z928,Z1854,(R u120 Z2686 120)⟩,⟨⟨(R u71 Z327 71),Z4011,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1108,Z2059,(R u120 Z2909 120)⟩,⟨⟨Z526,Z4105,Z526,Z526⟩,(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u58 58) u154 154),(R Z2273 u124 124),Z3319⟩,⟨(R Z728 u143 143),(R (R Z1630 u64 64) u160 160),Z2435,Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3954,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z966,(R u101 Z1890 101),Z2760⟩,⟨⟨(R u71 Z362 71),(R Z4048 u62 62),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1148 7),(R u122 Z2155 122),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z575,Z4123,Z575,Z575⟩,Z1425,Z2340,Z3385⟩,⟨(R Z779 u14 14),(R u37 (R u1 Z1678 1) 37),Z2487,Z3810⟩⟩,⟨⟨⟨Z164,(R Z3973 u14 14),Z164,Z164⟩,Z1011,(R u101 Z1932 101),Z2804⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4066,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R Z1205 u56 56),Z2223,(R u57 Z3124 57)⟩,⟨⟨Z599,Z4147,Z599,Z599⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2373,Z3500⟩,⟨Z803,Z1753,Z2606,(R Z3897 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3921,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z911 u90 90),Z1822,(R u60 Z2661 60)⟩,⟨⟨(R Z296 u69 69),Z3998,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1072 u69 69),Z2026,(R u120 Z2893 120)⟩,⟨⟨Z497,Z4089,Z497,Z497⟩,(R u57 (R u26 Z1242 26) 57),Z2250,(R u120 Z3292 120)⟩,⟨(R Z703 u94 94),Z1571,Z2414,Z3644⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3941,(R u65 Z63 65),(R u65 Z63 65)⟩,Z940,Z1866,(R u37 Z2703 37)⟩,⟨⟨(R u71 Z332 71),Z4034,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1124 u94 94),(R u57 Z2076 57),(R u57 Z2920 57)⟩,⟨⟨Z540,Z4109,Z540,Z540⟩,(R (R Z1362 u28 28) u155 155),(R u37 Z2281 37),Z3324⟩,⟨(R u71 Z742 71),Z1650,Z2450,Z3704⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3960 u14 14),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R (R Z992 u18 18) u28 28) u148 148),(R u101 Z1896 101),(R u120 Z2781 120)⟩,⟨⟨(R u71 Z369 71),Z4052,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1167 71),Z2188,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z579,Z4131,Z579,Z579⟩,(R (R Z1442 u90 90) u124 124),Z2358,Z3412⟩,⟨Z788,Z1724,(R u57 Z2499 57),Z3818⟩⟩,⟨⟨⟨Z182,(R Z3979 u14 14),Z182,Z182⟩,Z1020,(R u101 Z1938 101),(R Z2829 u56 56)⟩,⟨⟨(R u26 Z450 26),Z4070,(R u26 Z450 26),(R u26 Z450 26)⟩,(R u120 Z1212 120),Z2227,Z3211⟩,⟨⟨Z628,Z4153,Z628,Z628⟩,(R u26 Z1511 26),Z2377,Z3519⟩,⟨Z811,Z1759,(R Z2618 u179 179),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3925,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z916 u90 90),(R Z1839 u164 164),(R Z2670 u56 56)⟩,⟨⟨(R u7 Z314 7),Z4003,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1085,(R u120 Z2049 120),(R u120 Z2897 120)⟩,⟨⟨Z509,Z4093,Z509,Z509⟩,(R u57 Z1250 57),Z2256,(R u120 Z3299 120)⟩,⟨(R u7 Z713 7),Z1579,Z2421,Z3661⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3946,(R u65 Z67 65),(R u65 Z67 65)⟩,Z947,Z1870,(R u37 Z2714 37)⟩,⟨⟨(R u7 Z338 7),Z4038,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1128 u94 94),Z2124,(R u57 Z2924 57)⟩,⟨⟨Z547,Z4115,Z547,Z547⟩,(R (R Z1366 u28 28) u155 155),(R u37 Z2291 37),Z3351⟩,⟨Z758,(R (R Z1655 u94 94) u95 95),(R (R Z2461 u64 64) u176 176),Z3745⟩⟩,⟨⟨⟨Z155,(R Z3965 u14 14),Z155,Z155⟩,Z999,(R u101 (R Z1904 u69 69) 101),(R u120 Z2790 120)⟩,⟨⟨(R u1 Z389 1),Z4056,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1182,(R Z2195 u171 171),(R u57 Z3012 57)⟩,⟨⟨Z591,Z4135,Z591,Z591⟩,Z1447,Z2365,Z3427⟩,⟨Z795,Z1729,(R (R Z2562 u58 58) u178 178),Z3824⟩⟩,⟨⟨⟨Z186,Z3984,Z186,Z186⟩,Z1028,Z1957,(R u120 Z2837 120)⟩,⟨⟨(R u26 Z460 26),Z4074,(R u26 Z460 26),(R u26 Z460 26)⟩,Z1219,(R u60 Z2231 60),Z3231⟩,⟨⟨Z635,Z4161,Z635,Z635⟩,Z1556,Z2386,Z3547⟩,⟨(R (R Z833 u18 18) u145 145),Z1765,(R (R Z2642 u113 113) u123 123),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3929,(R u65 Z32 65),(R u65 Z32 65)⟩,Z921,(R Z1844 u164 164),(R u120 Z2679 120)⟩,⟨⟨(R u71 Z319 71),Z4007,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1099 u18 18) u150 150),(R u120 Z2054 120),(R u120 Z2903 120)⟩,⟨⟨Z519,Z4101,Z519,Z519⟩,(R u26 Z1294 26),Z2264,Z3306⟩,⟨(R u7 Z720 7),Z1614,Z2430,Z3668⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3950,(R u65 Z71 65),(R u65 Z71 65)⟩,Z954,(R u37 Z1880 37),(R u101 Z2736 101)⟩,⟨⟨(R u7 Z342 7),Z4042,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1139 7),(R (R Z2138 u58 58) u170 170),(R u57 Z2928 57)⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z4119,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,(R (R (R Z1390 u89 89) u95 95) u123 123),(R u101 Z2317 101),Z3372⟩,⟨Z775,Z1659,Z2482,Z3754⟩⟩,⟨⟨⟨Z160,(R Z3969 u14 14),Z160,Z160⟩,Z1006,(R u37 Z1910 37),(R u120 Z2794 120)⟩,⟨⟨(R u1 Z401 1),Z4060,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1193,(R (R Z2219 u105 105) u123 123),(R u57 Z3116 57)⟩,⟨⟨Z595,Z4141,Z595,Z595⟩,(R Z1473 u157 157),Z2369,Z3469⟩,⟨Z799,Z1749,(R (R (R Z2567 u18 18) u58 58) u178 178),Z3868⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z3988,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z1053,(R u37 (R u7 Z1973 7) 37),Z2847⟩,⟨⟨Z473,Z4080,Z473,Z473⟩,(R u120 Z1223 120),Z2236,(R (R Z3235 u64 64) u191 191)⟩,⟨(R Z651 u69 69),Z1560,Z2394,Z3601⟩,⟨(R (R Z859 u89 89) u113 113),Z1791,(R (R Z2646 u113 113) u123 123),Z3912⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3918,(R u1 Z5 1),(R u1 Z5 1)⟩,Z903,Z1818,(R u60 Z2655 60)⟩,⟨⟨Z290,Z3993,Z290,Z290⟩,Z1064,(R u101 (R u71 Z2000 71) 101),(R u120 Z2889 120)⟩,⟨⟨(R Z490 u90 90),Z4086,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u120 Z1228 120),Z2241,(R (R (R Z3260 u95 95) u123 123) u125 125)⟩,⟨(R Z699 u94 94),Z1566,Z2409,Z3612⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3938,(R u1 Z39 1),(R u1 Z39 1)⟩,Z932,Z1858,Z2689⟩,⟨⟨(R u71 Z328 71),Z4012,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1109,(R u57 Z2067 57),(R u120 Z2910 120)⟩,⟨⟨Z529,Z4106,Z529,Z529⟩,Z1341,(R Z2275 u124 124),Z3321⟩,⟨(R u71 Z733 71),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2437,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3955,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z969,(R u101 Z1891 101),Z2772⟩,⟨⟨(R u71 Z364 71),Z4049,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1149 7),(R Z2165 u105 105),(R (R u122 (R Z2998 u90 90) 122) u124 124)⟩,⟨⟨Z576,(R Z4128 u62 62),Z576,Z576⟩,Z1426,(R (R Z2353 u14 14) u62 62),Z3386⟩,⟨(R Z780 u14 14),(R u101 (R u65 Z1692 65) 101),(R u57 Z2490 57),Z3811⟩⟩,⟨⟨⟨Z178,(R Z3974 u14 14),Z178,Z178⟩,Z1017,(R u101 Z1933 101),Z2806⟩,⟨⟨Z440,Z4067,Z440,Z440⟩,(R Z1206 u56 56),Z2224,(R Z3129 u62 62)⟩,⟨⟨Z615,Z4148,Z615,Z615⟩,(R u26 Z1501 26),Z2374,Z3501⟩,⟨Z804,Z1754,Z2613,(R Z3898 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3922,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z912 u90 90),Z1825,(R u60 Z2662 60)⟩,⟨⟨(R Z298 u69 69),Z4000,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1075 u69 69),Z2029,(R u120 Z2894 120)⟩,⟨⟨Z499,Z4090,Z499,Z499⟩,(R u57 (R u26 Z1244 26) 57),Z2251,Z3293⟩,⟨(R Z704 u94 94),Z1572,Z2415,Z3645⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3943,(R u65 Z64 65),(R u65 Z64 65)⟩,Z943,Z1867,(R u37 Z2708 37)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4035,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1125,(R u57 Z2080 57),(R u57 Z2921 57)⟩,⟨⟨Z541,(R Z4112 u62 62),Z541,Z541⟩,(R (R Z1363 u28 28) u155 155),(R u37 Z2284 37),Z3325⟩,⟨(R u71 Z746 71),Z1651,(R (R Z2456 u64 64) u176 176),Z3706⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3961 u14 14),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R (R Z994 u18 18) u28 28) u148 148),(R u101 Z1898 101),(R u120 Z2783 120)⟩,⟨⟨(R u71 Z370 71),Z4053,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1171 71),(R Z2191 u171 171),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z581,Z4132,Z581,Z581⟩,(R (R Z1443 u90 90) u124 124),Z2359,Z3415⟩,⟨Z790,Z1726,(R u57 Z2503 57),Z3820⟩⟩,⟨⟨⟨Z183,Z3980,Z183,Z183⟩,Z1021,(R u101 Z1939 101),(R Z2830 u56 56)⟩,⟨⟨(R u26 Z454 26),Z4071,(R u26 Z454 26),(R u26 Z454 26)⟩,Z1213,Z2228,Z3225⟩,⟨⟨Z629,(R Z4156 u62 62),Z629,Z629⟩,(R (R Z1524 u14 14) u62 62),Z2382,Z3521⟩,⟨(R u1 Z823 1),Z1760,(R Z2619 u179 179),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3926,(R u65 Z25 65),(R u65 Z25 65)⟩,Z917,(R Z1840 u164 164),(R u120 Z2674 120)⟩,⟨⟨(R u7 Z315 7),Z4004,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1091,(R u120 Z2051 120),(R u120 Z2898 120)⟩,⟨⟨Z512,Z4094,Z512,Z512⟩,(R u57 Z1251 57),Z2258,Z3300⟩,⟨(R u7 Z714 7),Z1606,Z2424,Z3663⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3947,(R u65 Z68 65),(R u65 Z68 65)⟩,Z948,(R u37 Z1873 37),(R u37 Z2716 37)⟩,⟨⟨(R u7 Z339 7),Z4039,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1129,Z2126,(R u57 Z2925 57)⟩,⟨⟨Z548,Z4116,Z548,Z548⟩,Z1375,(R Z2299 u173 173),Z3352⟩,⟨Z764,(R (R Z1656 u94 94) u95 95),Z2463,Z3746⟩⟩,⟨⟨⟨Z157,(R Z3966 u14 14),Z157,Z157⟩,Z1000,(R u37 Z1906 37),(R u120 Z2791 120)⟩,⟨⟨(R u1 Z395 1),Z4057,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1183,Z2201,(R u57 Z3013 57)⟩,⟨⟨Z592,(R Z4138 u62 62),Z592,Z592⟩,Z1449,Z2366,Z3430⟩,⟨Z796,Z1732,(R (R (R Z2563 u18 18) u58 58) u178 178),Z3825⟩⟩,⟨⟨⟨Z187,Z3985,Z187,Z187⟩,(R Z1046 u5 5),Z1958,(R u120 Z2839 120)⟩,⟨⟨(R Z462 u14 14),(R Z4077 u62 62),(R Z462 u14 14),(R Z462 u14 14)⟩,Z1220,(R u60 Z2233 60),(R (R Z3232 u64 64) u191 191)⟩,⟨⟨Z641,(R Z4167 u62 62),Z641,Z641⟩,Z1557,Z2388,Z3548⟩,⟨(R u65 Z840 65),Z1773,(R Z2643 u113 113),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3930,(R u65 Z33 65),(R u65 Z33 65)⟩,Z922,Z1847,(R u120 Z2680 120)⟩,⟨⟨(R u71 Z320 71),Z4008,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1102 u18 18) u150 150),Z2055,(R u120 Z2906 120)⟩,⟨⟨Z522,Z4102,Z522,Z522⟩,(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u58 58) u154 154),Z2267,(R u120 Z3310 120)⟩,⟨(R u7 Z722 7),Z1620,Z2432,Z3670⟩⟩,⟨⟨⟨Z87,Z3951,Z87,Z87⟩,Z958,(R u37 Z1885 37),(R u101 Z2742 101)⟩,⟨⟨(R u7 Z343 7),Z4043,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1141 7),(R (R Z2140 u58 58) u170 170),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R (R Z570 u28 28) u140 140),Z4120,(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,(R (R Z1391 u89 89) u123 123),(R (R Z2325 u105 105) u125 125),Z3375⟩,⟨Z776,(R u37 (R u1 Z1666 1) 37),Z2484,Z3756⟩⟩,⟨⟨⟨Z161,(R Z3970 u14 14),Z161,Z161⟩,Z1007,(R u37 Z1911 37),(R u120 Z2795 120)⟩,⟨⟨(R u65 Z415 65),(R Z4063 u62 62),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1194,(R (R Z2220 u105 105) u123 123),(R u57 Z3117 57)⟩,⟨⟨Z596,Z4142,Z596,Z596⟩,(R (R (R (R Z1495 u89 89) u94 94) u95 95) u125 125),Z2370,Z3470⟩,⟨Z800,Z1750,(R u122 Z2582 122),Z3870⟩⟩,⟨⟨⟨Z284,Z3989,Z284,Z284⟩,Z1054,(R u37 (R u7 Z1974 7) 37),Z2850⟩,⟨⟨Z477,Z4082,Z477,Z477⟩,(R u120 Z1224 120),(R u60 Z2237 60),(R (R Z3236 u64 64) u191 191)⟩,⟨Z680,Z1562,Z2401,Z3602⟩,⟨Z891,Z1799,Z2647,Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3919,(R u1 Z6 1),(R u1 Z6 1)⟩,Z906,Z1819,(R u60 Z2656 60)⟩,⟨⟨Z291,Z3994,Z291,Z291⟩,Z1067,Z2011,(R u120 Z2890 120)⟩,⟨⟨Z493,Z4087,Z493,Z493⟩,Z1229,(R u60 Z2242 60),(R (R Z3262 u95 95) u123 123)⟩,⟨(R Z701 u94 94),Z1568,Z2411,Z3613⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3939 u14 14),(R u1 Z40 1),(R u1 Z40 1)⟩,Z935,Z1861,(R u120 Z2692 120)⟩,⟨⟨(R u71 Z330 71),(R Z4015 u62 62),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1118,(R u57 Z2070 57),(R u120 Z2911 120)⟩,⟨⟨Z535,Z4107,Z535,Z535⟩,Z1353,Z2276,Z3322⟩,⟨(R u71 Z736 71),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2439,Z3701⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3958 u62 62),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z970,(R u101 Z1892 101),(R (R Z2777 u56 56) u62 62)⟩,⟨⟨(R u71 Z365 71),Z4050,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1161 71),Z2170,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z577,(R Z4129 u62 62),Z577,Z577⟩,Z1428,(R (R Z2354 u14 14) u62 62),Z3388⟩,⟨Z785,(R u101 (R u65 Z1698 65) 101),(R u57 Z2493 57),Z3813⟩⟩,⟨⟨⟨Z179,(R Z3975 u14 14),Z179,Z179⟩,Z1018,(R u101 Z1936 101),Z2817⟩,⟨⟨(R u26 Z443 26),Z4068,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1209,Z2225,(R u122 Z3201 122)⟩,⟨⟨(R (R Z620 u5 5) u14 14),(R Z4151 u62 62),(R (R Z620 u5 5) u14 14),(R (R Z620 u5 5) u14 14)⟩,Z1502,Z2375,Z3503⟩,⟨Z808,Z1756,(R Z2615 u179 179),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3923,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z914 u90 90),Z1830,Z2663⟩,⟨⟨(R u7 Z304 7),Z4001,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1076,(R Z2034 u56 56),(R u120 Z2895 120)⟩,⟨⟨Z500,Z4091,Z500,Z500⟩,(R u57 (R u26 Z1245 26) 57),Z2253,Z3294⟩,⟨(R u7 Z707 7),Z1574,Z2418,Z3647⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3944,(R u65 Z65 65),(R u65 Z65 65)⟩,Z944,Z1868,(R u37 Z2710 37)⟩,⟨⟨Z334,Z4036,Z334,Z334⟩,(R Z1126 u94 94),Z2086,(R u57 Z2922 57)⟩,⟨⟨Z545,Z4113,Z545,Z545⟩,(R (R Z1364 u28 28) u155 155),(R u37 Z2287 37),Z3327⟩,⟨(R u71 Z749 71),(R (R Z1653 u94 94) u95 95),(R (R Z2458 u64 64) u176 176),Z3742⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3963 u14 14),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z995 u28 28) u148 148),(R u101 Z1899 101),Z2786⟩,⟨⟨Z386,Z4054,Z386,Z386⟩,(R u71 Z1174 71),(R Z2193 u171 171),(R u57 Z3010 57)⟩,⟨⟨Z582,Z4133,Z582,Z582⟩,(R (R Z1444 u90 90) u124 124),Z2361,Z3424⟩,⟨Z791,Z1727,Z2541,Z3821⟩⟩,⟨⟨⟨Z184,Z3982,Z184,Z184⟩,Z1022,(R u101 Z1940 101),(R u120 Z2833 120)⟩,⟨⟨Z455,Z4072,Z455,Z455⟩,(R u120 Z1215 120),(R u60 Z2229 60),Z3226⟩,⟨⟨Z631,Z4157,Z631,Z631⟩,Z1554,Z2383,Z3524⟩,⟨(R u1 Z825 1),Z1761,Z2639,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3927,(R u65 Z26 65),(R u65 Z26 65)⟩,Z918,(R Z1842 u164 164),Z2676⟩,⟨⟨(R u7 Z316 7),Z4005,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1097 u18 18) u150 150),Z2052,(R u120 Z2901 120)⟩,⟨⟨Z514,(R Z4099 u62 62),Z514,Z514⟩,(R u57 Z1253 57),Z2260,(R u120 Z3304 120)⟩,⟨(R u7 Z716 7),Z1608,Z2427,Z3665⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3948,(R u65 Z69 65),(R u65 Z69 65)⟩,Z950,(R u37 Z1876 37),(R Z2722 u181 181)⟩,⟨⟨(R u7 Z340 7),Z4040,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1135 7),Z2132,(R u57 Z2926 57)⟩,⟨⟨Z551,Z4117,Z551,Z551⟩,(R (R Z1388 u89 89) u95 95),(R u101 Z2304 101),Z3353⟩,⟨Z765,(R Z1657 u95 95),Z2468,Z3749⟩⟩,⟨⟨⟨Z158,(R Z3967 u14 14),Z158,Z158⟩,Z1004,(R u37 Z1907 37),(R u120 Z2792 120)⟩,⟨⟨(R u1 Z396 1),Z4058,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1184,(R (R Z2217 u105 105) u123 123),(R u57 Z3014 57)⟩,⟨⟨Z593,Z4139,Z593,Z593⟩,Z1456,Z2367,Z3443⟩,⟨Z797,Z1734,(R (R (R Z2565 u18 18) u58 58) u178 178),Z3854⟩⟩,⟨⟨⟨Z188,Z3986,Z188,Z188⟩,(R Z1049 u5 5),(R u37 (R u7 Z1962 7) 37),(R u120 Z2841 120)⟩,⟨⟨Z467,Z4078,Z467,Z467⟩,(R u120 Z1221 120),Z2234,(R (R Z3233 u64 64) u191 191)⟩,⟨Z644,Z1558,Z2389,Z3550⟩,⟨(R u65 Z843 65),Z1787,(R (R Z2644 u113 113) u123 123),Z3909⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3935 u62 62),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z924,Z1849,Z2683⟩,⟨⟨(R u71 Z321 71),Z4009,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1103,(R u120 Z2056 120),(R u120 Z2907 120)⟩,⟨⟨Z523,Z4103,Z523,Z523⟩,(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154),(R Z2270 u124 124),Z3317⟩,⟨(R u7 Z723 7),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2433,Z3689⟩⟩,⟨⟨⟨Z88,Z3952,Z88,Z88⟩,Z961,(R u37 (R Z1888 u5 5) 37),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u7 Z344 7),Z4044,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1143 7),(R (R Z2141 u58 58) u170 170),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z4121,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,(R (R Z1392 u95 95) u123 123),Z2329,Z3382⟩,⟨Z777,(R u37 (R u1 Z1672 1) 37),Z2485,Z3757⟩⟩,⟨⟨⟨Z162,(R Z3971 u14 14),Z162,Z162⟩,Z1008,(R u37 Z1913 37),Z2798⟩,⟨⟨(R u65 Z418 65),Z4064,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1196,(R Z2221 u123 123),(R u57 Z3118 57)⟩,⟨⟨Z597,(R Z4145 u62 62),Z597,Z597⟩,(R (R (R (R Z1496 u89 89) u94 94) u95 95) u125 125),Z2371,Z3471⟩,⟨Z801,Z1751,(R Z2590 u113 113),Z3895⟩⟩,⟨⟨⟨Z285,Z3990,Z285,Z285⟩,Z1056,(R u101 (R u71 Z1988 71) 101),Z2858⟩,⟨⟨Z479,Z4083,Z479,Z479⟩,Z1225,Z2238,(R Z3237 u191 191)⟩,⟨Z682,Z1563,Z2404,Z3603⟩,⟨Z894,Z1813,(R u60 Z2649 60),Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3920,(R u1 Z15 1),(R u1 Z15 1)⟩,Z909,Z1821,Z2657⟩,⟨⟨Z293,(R Z3997 u62 62),Z293,Z293⟩,(R Z1070 u69 69),Z2022,(R u120 Z2891 120)⟩,⟨⟨Z496,Z4088,Z496,Z496⟩,(R u57 (R u26 Z1239 26) 57),(R u60 Z2243 60),(R (R (R Z3263 u95 95) u123 123) u125 125)⟩,⟨(R Z702 u94 94),Z1569,Z2412,Z3632⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3940,(R u1 Z44 1),(R u1 Z44 1)⟩,Z938,Z1865,Z2700⟩,⟨⟨(R u71 Z331 71),Z4016,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1123 u94 94),(R u57 Z2074 57),(R u57 Z2919 57)⟩,⟨⟨Z538,Z4108,Z538,Z538⟩,Z1358,(R u37 Z2278 37),Z3323⟩,⟨(R u71 Z740 71),Z1649,Z2444,Z3703⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3959,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R (R Z991 u18 18) u28 28) u148 148),(R u101 Z1895 101),(R u120 Z2780 120)⟩,⟨⟨(R u71 Z368 71),Z4051,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1165 71),Z2185,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z578,Z4130,Z578,Z578⟩,Z1437,Z2356,Z3390⟩,⟨Z787,Z1712,(R u57 Z2497 57),Z3816⟩⟩,⟨⟨⟨Z181,(R (R Z3978 u14 14) u62 62),Z181,Z181⟩,Z1019,(R u101 Z1937 101),Z2824⟩,⟨⟨Z444,Z4069,Z444,Z444⟩,Z1210,(R u60 Z2226 60),(R (R Z3208 u94 94) u125 125)⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z4152,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,(R u26 Z1505 26),Z2376,Z3505⟩,⟨Z809,Z1757,(R Z2616 u179 179),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3924,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z915 u90 90),Z1831,(R u60 Z2667 60)⟩,⟨⟨(R u7 Z306 7),Z4002,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1078,Z2048,(R u120 Z2896 120)⟩,⟨⟨Z503,Z4092,Z503,Z503⟩,(R u57 Z1248 57),Z2254,(R u120 Z3298 120)⟩,⟨(R u7 Z710 7),Z1577,Z2420,Z3651⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3945,(R u65 Z66 65),(R u65 Z66 65)⟩,Z945,Z1869,(R u37 Z2712 37)⟩,⟨⟨(R u7 Z336 7),Z4037,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1127 u94 94),Z2117,(R u57 Z2923 57)⟩,⟨⟨Z546,Z4114,Z546,Z546⟩,(R (R Z1365 u28 28) u155 155),(R u37 Z2290 37),Z3328⟩,⟨(R Z754 u95 95),(R (R Z1654 u94 94) u95 95),(R (R Z2460 u64 64) u176 176),Z3743⟩⟩,⟨⟨⟨Z141,(R Z3964 u14 14),Z141,Z141⟩,(R (R (R Z996 u18 18) u28 28) u148 148),(R u101 Z1901 101),Z2788⟩,⟨⟨Z387,Z4055,Z387,Z387⟩,(R Z1177 u95 95),(R Z2194 u171 171),(R u57 Z3011 57)⟩,⟨⟨Z588,Z4134,Z588,Z588⟩,(R (R Z1446 u90 90) u124 124),Z2362,Z3425⟩,⟨Z794,Z1728,Z2547,Z3823⟩⟩,⟨⟨⟨Z185,Z3983,Z185,Z185⟩,Z1023,(R u101 Z1941 101),(R u120 Z2834 120)⟩,⟨⟨(R u26 Z456 26),Z4073,(R u26 Z456 26),(R u26 Z456 26)⟩,(R u120 Z1217 120),Z2230,Z3227⟩,⟨⟨Z632,(R Z4160 u62 62),Z632,Z632⟩,Z1555,Z2385,Z3545⟩,⟨(R u1 Z828 1),Z1763,(R (R Z2641 u113 113) u123 123),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3928,(R u65 Z31 65),(R u65 Z31 65)⟩,Z919,(R Z1843 u164 164),Z2677⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4006,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z1098 u18 18) u150 150),(R u120 Z2053 120),(R u120 Z2902 120)⟩,⟨⟨Z515,(R Z4100 u62 62),Z515,Z515⟩,(R u57 Z1254 57),Z2262,(R u120 Z3305 120)⟩,⟨(R u7 Z719 7),Z1609,Z2429,Z3666⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3949,(R u65 Z70 65),(R u65 Z70 65)⟩,Z952,(R u37 Z1879 37),(R u101 Z2729 101)⟩,⟨⟨(R u7 Z341 7),Z4041,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1137 7),Z2135,(R u57 Z2927 57)⟩,⟨⟨Z557,Z4118,Z557,Z557⟩,(R (R (R Z1389 u89 89) u95 95) u123 123),(R u101 Z2311 101),Z3359⟩,⟨Z768,(R Z1658 u94 94),Z2478,Z3752⟩⟩,⟨⟨⟨Z159,(R Z3968 u14 14),Z159,Z159⟩,Z1005,(R u37 Z1908 37),(R u120 Z2793 120)⟩,⟨⟨(R u1 Z398 1),Z4059,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1187,(R Z2218 u105 105),(R u57 Z3015 57)⟩,⟨⟨Z594,Z4140,Z594,Z594⟩,(R Z1470 u157 157),Z2368,Z3445⟩,⟨Z798,Z1735,(R (R (R Z2566 u18 18) u58 58) u178 178),Z3866⟩⟩,⟨⟨⟨Z247,Z3987,Z247,Z247⟩,Z1051,(R u37 (R u7 Z1971 7) 37),Z2843⟩,⟨⟨Z470,Z4079,Z470,Z470⟩,Z1222,(R u60 Z2235 60),(R (R Z3234 u64 64) u191 191)⟩,⟨(R Z647 u69 69),Z1559,Z2392,Z3551⟩,⟨(R u65 Z849 65),Z1788,(R Z2645 u123 123),Z3910⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3936 u62 62),Z35,Z35⟩,Z926,Z1852,(R u120 Z2685 120)⟩,⟨⟨(R u71 Z322 71),Z4010,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1105,(R u120 Z2057 120),(R u120 Z2908 120)⟩,⟨⟨Z525,Z4104,Z525,Z525⟩,(R (R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58) u154 154),(R Z2272 u124 124),Z3318⟩,⟨(R u7 Z725 7),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2434,Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3953,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z964,(R u101 Z1889 101),Z2753⟩,⟨⟨(R u71 Z361 71),Z4045,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1146 7),(R (R Z2143 u58 58) u170 170),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z4122,(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,(R (R (R Z1393 u89 89) u95 95) u123 123),Z2330,Z3384⟩,⟨Z778,(R u37 (R u1 Z1677 1) 37),Z2486,Z3795⟩⟩,⟨⟨⟨Z163,(R Z3972 u14 14),Z163,Z163⟩,Z1009,(R u37 Z1915 37),Z2799⟩,⟨⟨(R u65 Z424 65),Z4065,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1199,(R (R Z2222 u105 105) u123 123),(R u57 Z3123 57)⟩,⟨⟨Z598,Z4146,Z598,Z598⟩,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2372,Z3472⟩,⟨Z802,Z1752,Z2594,Z3896⟩⟩,⟨⟨⟨Z287,Z3991,Z287,Z287⟩,Z1058,(R u101 (R u71 Z1997 71) 101),(R u120 Z2886 120)⟩,⟨⟨Z481,Z4084,Z481,Z481⟩,(R u120 Z1226 120),(R u60 Z2239 60),(R (R Z3258 u123 123) u125 125)⟩,⟨Z683,Z1564,Z2406,Z3604⟩,⟨Z897,Z1814,Z2650,Z3915⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
