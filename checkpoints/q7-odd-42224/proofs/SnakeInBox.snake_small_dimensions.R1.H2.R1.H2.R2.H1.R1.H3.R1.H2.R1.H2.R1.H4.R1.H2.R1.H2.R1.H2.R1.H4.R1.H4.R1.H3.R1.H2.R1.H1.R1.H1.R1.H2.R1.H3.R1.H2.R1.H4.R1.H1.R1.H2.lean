import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s2468860 : Store4 := (node (node (node (node (node (lf 155653) (lf 128104447385737) (lf 122610110881991) (lf 3211559)) (node (lf 1695889) (lf 106114751766697) (lf 1062977070778040484) (lf 125354526933016)) (node (lf 84122774184073) (lf 140200686117039) (lf 1941613) (lf 12885688384)) (node (lf 2617548835) (lf 3837319128084159971396) (lf 1859795) (lf 2617548835))) (node (node (lf 2483101701) (lf 1417261) (lf 5973286937) (lf 3162443)) (node (lf 14026940553) (lf 12282388627) (lf 1044962122311188646) (lf 15435874332)) (node (lf 10671579283) (lf 141300197744829) (lf 132507057823917) (lf 15436636262)) (node (lf 55528357437477) (lf 1925315) (lf 69827243663423) (lf 55528357437477))) (node (node (lf 1122439) (lf 7449600047) (lf 69825364418591) (lf 3252619)) (node (lf 15944596496403) (lf 855785096552431766) (lf 7047258185) (lf 139649252048936)) (node (lf 10805829787) (lf 581699) (lf 132507192058031) (lf 1695840)) (node (lf 1026915284114751620) (lf 1712209) (lf 141304358904001) (lf 1026915284114751620))) (node (node (lf 110511187370117) (lf 62126769446959) (lf 15504023779) (lf 15301927012)) (node (lf 87421443301523) (lf 12953559213) (lf 132506789159081) (lf 1597622)) (node (lf 35736342732825) (lf 1026930679425286276) (lf 9445818464107210014928) (lf 16107044960)) (node (lf 6715398561535624495238) (lf 1761491) (lf 3244301) (lf 6715398561535624495238)))) (node (node (node (lf 1204357) (lf 8560118009301034123400) (lf 972895731106496662) (lf 3195179)) (node (lf 1187857) (lf 132504104607917) (lf 1892455) (lf 11274616860)) (node (lf 119307817394327) (lf 17114325175) (lf 62129722662989) (lf 139650862661696)) (node (lf 11476967587) (lf 110514274869385) (lf 1040503) (lf 11476967587))) (node (node (lf 4630683653) (lf 486415151055273996) (lf 14564270233) (lf 3342667)) (node (lf 7674638256168252833928) (lf 409636) (lf 62129454243941) (lf 12215189544)) (node (lf 144131132739452940) (lf 106115557171361) (lf 62129856929895) (lf 17047249022)) (node (lf 6778363941) (lf 5436448781) (lf 572024230805094462) (lf 6778363941))) (node (node (lf 1122313) (lf 16040468655) (lf 139652943691934) (lf 1105948)) (node (lf 1946361877) (lf 101717107875993) (lf 7584161833) (lf 13087637548)) (node (lf 10671579287) (lf 1630403) (lf 8855513644349823500462) (lf 15436734566)) (node (lf 56628003282983) (lf 62128917192777) (lf 3187075) (lf 56628003282983))) (node (node (lf 110512261177481) (lf 35737416605713) (lf 15504007331) (lf 10200776728)) (node (lf 118208171548823) (lf 1564735) (lf 1080992018976014504) (lf 14362787926)) (node (lf 53330676293661) (lf 12027736546106405347394) (lf 9445818464106941382832) (lf 139653278580836)) (node (lf 26940786663461) (lf 1728709) (lf 3260687) (lf 26940786663461)))) (node (node (node (lf 1335431) (lf 11745468587) (lf 53332287348809) (lf 3350935)) (node (lf 5435957257) (lf 132504104607889) (lf 4353927054535982596134) (lf 548892)) (node (lf 6789122479188201341064) (lf 140200551833759) (lf 13429734148749316948012) (lf 1597519)) (node (lf 8338730055520019054755) (lf 7969930299079227113608) (lf 8523800663) (lf 8338730055520019054755))) (node (node (lf 13221568645) (lf 8707709974640019669132) (lf 1826911) (lf 3318163)) (node (lf 5570207763) (lf 294932) (lf 7584161895) (lf 109962437656616)) (node (lf 1302559) (lf 141300197695649) (lf 69826572574767) (lf 13422559304)) (node (lf 125905692565667) (lf 663631) (lf 141304358756543) (lf 125905692565667))) (node (node (lf 40134926016521) (lf 16040452263) (lf 53332220182560) (lf 12886007872)) (node (lf 10268876947) (lf 12819341491) (lf 128108608659657) (lf 117659287601196)) (node (lf 14966579351) (lf 55530505183301) (lf 62129856716849) (lf 17047347326)) (node (lf 100616656707747) (lf 132505178546321) (lf 3285391) (lf 100616656707747))) (node (node (lf 42334217805837) (lf 62126769446953) (lf 486445941139456068) (lf 105563317338136)) (node (lf 6715326495144419672198) (lf 1432213954964602910) (lf 7449960547) (lf 16107618416)) (node (lf 53330676293649) (lf 8486430125394151096454) (lf 974899) (lf 53330676293649)) (node (lf 468396903785332744) (lf 1613973) (lf 3195157) (lf 468396903785332744)))) (node (node (node (lf 873787397950718084) (lf 11745452195) (lf 5973401625) (lf 3342661)) (node (lf 9731940489) (lf 417827) (lf 131407277777063) (lf 1695772)) (node (lf 7969822190145161576584) (lf 4362584096) (lf 15906726117) (lf 1597536)) (node (lf 3020202019) (lf 745549) (lf 2105581) (lf 3020202019))) (node (node (lf 11074183301) (lf 7449485359) (lf 69825498701911) (lf 3211631)) (node (lf 10403111059) (lf 7010591510958326464662) (lf 7047274537) (lf 11275075624)) (node (lf 4228112411) (lf 9445602264933327044768) (lf 110621361574202983892762670) (lf 139651399532616)) (node (lf 125905692565637) (lf 1712335) (lf 1153061708313116862) (lf 125905692565637))) (node (node (lf 9740205152083120300036) (lf 35737416622125) (lf 6778806307) (lf 1105999)) (node (lf 47830433718291) (lf 104466222563482) (lf 128108608430249) (lf 131952938975276)) (node (lf 53328528793629) (lf 15369576645) (lf 508967238012370992) (lf 131955757547606)) (node (lf 127005875314855) (lf 1728595) (lf 3211529) (lf 127005875314855))) (node (node (lf 9664831620) (lf 106114751783085) (lf 486445941139210276) (lf 10201194520)) (node (lf 18143619751945) (lf 17114341567) (lf 15906726059) (lf 109964048269376)) (node (lf 106113677861009) (lf 40136939708425) (lf 811091) (lf 106113677861009)) (node (lf 92919941079177) (lf 4353854988144777773126) (lf 3277079) (lf 92919941079177))))) (node (node (node (node (lf 286739) (lf 6789194545579406164104) (lf 122609976533143) (lf 3227943)) (node (lf 1433759) (lf 97318390276241) (lf 1044961022799544484) (lf 126454038577176)) (node (lf 101715094462613) (lf 140200686117023) (lf 62129722712165) (lf 125357211287616)) (node (lf 2886000675) (lf 3837319124235667931144) (lf 1859763) (lf 2886000675))) (node (node (lf 4630585349) (lf 26941055082509) (lf 14564384969) (lf 3195211)) (node (lf 11879587985) (lf 1466531) (lf 1071984270166769830) (lf 16107044892)) (node (lf 10604470418) (lf 141300197744825) (lf 16175177901) (lf 16107044931)) (node (lf 2751766533) (lf 15705161922) (lf 69827243532351) (lf 2751766533))) (node (node (lf 1237127) (lf 11879702699) (lf 105785658223678075989245982) (lf 3187075)) (node (lf 1677893651) (lf 855784546461073558) (lf 7047258153) (lf 12215222316)) (node (lf 10805829783) (lf 680003) (lf 140203907735727) (lf 15301640271)) (node (lf 1026915284316102788) (lf 53331750395977) (lf 17248952513) (lf 1026915284316102788))) (node (node (lf 110512261111941) (lf 35737416605737) (lf 15772459235) (lf 15436144742)) (node (lf 100615582834835) (lf 1581245) (lf 1080992019110461640) (lf 13423263816)) (node (lf 53328528777241) (lf 1630279) (lf 9445818464107210014896) (lf 17046683744)) (node (lf 8486285992611741450374) (lf 1728659) (lf 3162383) (lf 8486285992611741450374)))) (node (node (node (lf 1335429) (lf 8560118009301034107016) (lf 999917878962077846) (lf 3244331)) (node (lf 1140957193) (lf 106114751733905) (lf 61029808365639) (lf 11543085084)) (node (lf 101715094462601) (lf 17114325167) (lf 62129722662957) (lf 13422362691)) (node (lf 11476983971) (lf 128106595147913) (lf 974951) (lf 11476983971))) (node (node (lf 4630814725) (lf 103915728511147) (lf 6376087635) (lf 3211601)) (node (lf 1204243) (lf 409620) (lf 7047274597) (lf 105564391079976)) (node (lf 17594132414484) (lf 141300197728441) (lf 69826572574827) (lf 13422420040)) (node (lf 6778298373) (lf 7315497029) (lf 572024230804963390) (lf 6778298373))) (node (node (lf 22541666164741) (lf 11745452199) (lf 53332622901328) (lf 11275395112)) (node (lf 1677893637) (lf 106115288604825) (lf 62129453998121) (lf 109962706092076)) (node (lf 12819095707) (lf 1728707) (lf 9372026984762365821102) (lf 16107044943)) (node (lf 1324083581899038754) (lf 53331750363153) (lf 3195139) (lf 1324083581899038754))) (node (node (lf 110512261243017) (lf 62126769446957) (lf 15772442787) (lf 92369177608216)) (node (lf 118209782161559) (lf 69823350956079) (lf 1925227) (lf 1491040)) (node (lf 35736342700049) (lf 12027736550504854511682) (lf 9445818463007429755056) (lf 131956831289446)) (node (lf 26940786663433) (lf 1728661) (lf 3293455) (lf 26940786663433)))) (node (node (node (lf 1335443) (lf 11611234467) (lf 6510288983) (lf 3178821)) (node (lf 3288604689) (lf 7084346957107568115856) (lf 4353900032388126785574) (lf 1597468)) (node (lf 7969714099905612644488) (lf 1581121) (lf 132507057873125) (lf 14362001475)) (node (lf 1351717) (lf 8560226109437932765320) (lf 7986798679) (lf 1351717))) (node (node (lf 10000375941) (lf 8707709976289488437388) (lf 53332690034775) (lf 3342687)) (node (lf 3422740499) (lf 105015777091735) (lf 62129454243913) (lf 11274936360)) (node (lf 2214846487) (lf 7121298999747529801888) (lf 69826438324327) (lf 125357748158536)) (node (lf 95119098552453) (lf 647239) (lf 140754603065566) (lf 95119098552453))) (node (node (lf 40134926082057) (lf 16040583343) (lf 1859683) (lf 1105987)) (node (lf 10268876933) (lf 12819341483) (lf 128108608659625) (lf 11543511084)) (node (lf 14966841503) (lf 55530236715013) (lf 62129722499121) (lf 14362083414)) (node (lf 127004935774371) (lf 131955422773448) (lf 3326211) (lf 127004935774371))) (node (node (lf 9887797112474236461060) (lf 62125695639569) (lf 486445941139456036) (lf 10201096216)) (node (lf 7895918115861830975622) (lf 12953575607) (lf 8255299691) (lf 17047142526)) (node (lf 87045020344130017658339344) (lf 8486466157489704943750) (lf 1007715) (lf 87045020344130017658339344)) (node (lf 468400752277372936) (lf 118761350267028) (lf 3227925) (lf 468400752277372936)))) (node (node (node (lf 1089541) (lf 15772016811) (lf 6510288969) (lf 3211591)) (node (lf 11879456909) (lf 417811) (lf 127008828350631) (lf 14362001436)) (node (lf 7969822190145161560200) (lf 35738289045536) (lf 130307900350637) (lf 15301640259)) (node (lf 55528357404707) (lf 876635) (lf 2105533) (lf 55528357404707))) (node (node (lf 13221666949) (lf 4228243499) (lf 53332690001951) (lf 3285391)) (node (lf 12013723795) (lf 855785096552530086) (lf 7584161893) (lf 125355600674856)) (node (lf 4228112407) (lf 9445602263833815416992) (lf 132507192090855) (lf 14362001487)) (node (lf 774711505958748292) (lf 1695943) (lf 140203706269886) (lf 774711505958748292))) (node (node (lf 84122371432581) (lf 62125695688749) (lf 7181492323) (lf 1695879)) (node (lf 47830836387863) (lf 104466222497946) (lf 132506789388489) (lf 139649520484396)) (node (lf 35736342749209) (lf 13490495621) (lf 508966138500743216) (lf 139652339056726)) (node (lf 127005338427555) (lf 6107619411) (lf 3227913) (lf 127005338427555))) (node (node (lf 1216014783430770704) (lf 106114751783081) (lf 130307497681093) (lf 13892780056)) (node (lf 396334361072549908) (lf 106115691372719) (lf 16040943787) (lf 12885549120)) (node (lf 88521290481808) (lf 44535120453641) (lf 811059) (lf 88521290481808)) (node (lf 128104447402149) (lf 4353854988144777773078) (lf 3277083) (lf 128104447402149))))) (node (node (node (node (lf 1161964990027153412) (lf 8560118009301034123428) (lf 999917878962176198) (lf 3309863)) (node (lf 1695903) (lf 132503030833321) (lf 1062975421309026468) (lf 131951596797976)) (node (lf 119307280507029) (lf 12819292335) (lf 62129722712109) (lf 126456722931776)) (node (lf 3422871587) (lf 3837319128084159971336) (lf 1728691) (lf 3422871587))) (node (node (lf 1409392645) (lf 216197523944275980) (lf 14564384921) (lf 3244363)) (node (lf 14027071633) (lf 1466515) (lf 1071983720075411622) (lf 17046683676)) (node (lf 18143888187405) (lf 141300197744817) (lf 15906676909) (lf 16107724912)) (node (lf 6778331173) (lf 5436448837) (lf 69826438225983) (lf 6778331173))) (node (node (lf 1368199) (lf 11879702695) (lf 140202699579551) (lf 3219847)) (node (lf 1946329107) (lf 106115288719529) (lf 57731139051561) (lf 105564659515436)) (node (lf 12819112095) (lf 811075) (lf 140203773485287) (lf 15302516836)) (node (lf 1368103) (lf 62127843418185) (lf 141304291786944) (lf 1368103))) (node (node (lf 92919001391241) (lf 26941055115281) (lf 15369789603) (lf 16107233392)) (node (lf 118207768879251) (lf 1548461) (lf 1080992019110461608) (lf 1491023)) (node (lf 35736342732817) (lf 56630687899719) (lf 8892402629997261095088) (lf 126459138850916)) (node (lf 8486322024707295297670) (lf 14430134419) (lf 3211535) (lf 8486322024707295297670)))) (node (node (node (lf 1597573) (lf 1400875) (lf 999917328870719638) (lf 3244351)) (node (lf 2214731785) (lf 132504104607913) (lf 61029808136231) (lf 1490972)) (node (lf 119307280507017) (lf 17114325151) (lf 62129722466349) (lf 13423370312)) (node (lf 15235080355) (lf 128106595131529) (lf 974935) (lf 15235080355))) (node (node (lf 10000343173) (lf 8707709976289488486564) (lf 8255168603) (lf 3244369)) (node (lf 1543675923) (lf 3355738132) (lf 57731273498697) (lf 11274838056)) (node (lf 17594132414476) (lf 106115557105825) (lf 69826572574823) (lf 13893173320)) (node (lf 95119098552483) (lf 486432745389064204) (lf 572024230268092478) (lf 95119098552483))) (node (node (lf 40133852209157) (lf 16040452267) (lf 53332622901280) (lf 11543830572)) (node (lf 1946329093) (lf 105565532897448) (lf 7047028777) (lf 11543371820)) (node (lf 14966579355) (lf 1859779) (lf 1974385) (lf 16107823216)) (node (lf 1324114368627269666) (lf 62128917192721) (lf 3227907) (lf 1324114368627269666))) (node (node (lf 7379454313395251101828) (lf 62125695672337) (lf 8634112179769926238370) (lf 94568200896536)) (node (lf 118209782145171) (lf 69823350956063) (lf 7449976939) (lf 15302312036)) (node (lf 53328528744465) (lf 127008023060679) (lf 1007735) (lf 139653412798566)) (node (lf 216195324652584968) (lf 1777861) (lf 3326223) (lf 216195324652584968)))) (node (node (node (lf 1597587) (lf 129204227498147) (lf 53332287348761) (lf 3195205)) (node (lf 5436088337) (lf 8855234388183685070992) (lf 4353927054535982366758) (lf 13422362652)) (node (lf 7969822190145161576596) (lf 35738356162593) (lf 16175177963) (lf 14362894422)) (node (lf 2751766563) (lf 8560262138234951729288) (lf 8523833451) (lf 2751766563))) (node (node (lf 11074117765) (lf 3288719399) (lf 69825498701915) (lf 3309923)) (node (lf 10134659219) (lf 100617327796375) (lf 62129454243881) (lf 13892911144)) (node (lf 4228128799) (lf 9445602264933595545776) (lf 69826438291503) (lf 126457259802696)) (node (lf 125905692598437) (lf 778319) (lf 140754603065534) (lf 125905692598437))) (node (node (lf 9740061028098951421956) (lf 1450033) (lf 6913040483) (lf 1597575)) (node (lf 83572884127876) (lf 12685041835) (lf 132506789404873) (lf 125355869110316)) (node (lf 1318945) (lf 11953832472922519257092) (lf 508967238281003088) (lf 125358687682646)) (node (lf 100617059377319) (lf 114912791167120) (lf 3350935) (lf 100617059377319))) (node (node (lf 9887797121270329483268) (lf 62126769446929) (lf 468429893160960036) (lf 13087473688)) (node (lf 7896026205551422750854) (lf 12953575599) (lf 4501501009324950700074) (lf 12885450816)) (node (lf 87046200935750735069642768) (lf 1646665) (lf 1007699) (lf 87046200935750735069642768)) (node (lf 468400752277356552) (lf 1761367) (lf 3211543) (lf 468400752277356552)))) (node (node (node (lf 872488965) (lf 15771984035) (lf 53332287234073) (lf 3227975)) (node (lf 10805715081) (lf 1499315) (lf 1071984270166999238) (lf 786460)) (node (lf 1269787) (lf 4362469408) (lf 15906726061) (lf 15302418532)) (node (lf 6778298403) (lf 12175328519692063703106) (lf 17181802684) (lf 6778298403))) (node (node (lf 13221798021) (lf 4228243495) (lf 69825498701855) (lf 3309935)) (node (lf 7748434236364146507923) (lf 855785096552530070) (lf 62129454227529) (lf 126455112319016)) (node (lf 6375596055) (lf 1597507) (lf 140203907735787) (lf 14362992726)) (node (lf 1026915284316102818) (lf 1827023) (lf 17249067249) (lf 1026915284316102818))) (node (node (lf 92918464454789) (lf 35737416622121) (lf 6913024035) (lf 14362402902)) (node (lf 1252017190694215698) (lf 103366039781530) (lf 132506789388457) (lf 12886392896)) (node (lf 53328528793625) (lf 125907571875973) (lf 141303419347177) (lf 15301640288)) (node (lf 127005875298467) (lf 5839151123) (lf 3326217) (lf 127005875298467))) (node (node (lf 1302673) (lf 132503030849705) (lf 130307766132933) (lf 117657945423896)) (node (lf 396334361072549896) (lf 106115691372703) (lf 15772442795) (lf 13893107776)) (node (lf 105563922088080) (lf 44535120437257) (lf 679987) (lf 105563922088080)) (node (lf 97318121824393) (lf 4353827965996922093590) (lf 3178785) (lf 97318121824393))))) (node (node (node (node (lf 1106053) (lf 8560118005452542083208) (lf 999917878962176150) (lf 3326247)) (node (lf 927837191354318982) (lf 106114751766673) (lf 1062977070777794724) (lf 139648178307096)) (node (lf 88520954929289) (lf 12819292319) (lf 59930565189677) (lf 131954281152576)) (node (lf 11208532131) (lf 3837319128084159954952) (lf 15168323762) (lf 11208532131))) (node (node (lf 2483200005) (lf 486415151055323172) (lf 119311441666201) (lf 3260747)) (node (lf 14027202705) (lf 3355738132) (lf 1908841) (lf 94569274638376)) (node (lf 144131132739452940) (lf 141300197744801) (lf 1957999) (lf 17046683715)) (node (lf 3020201989) (lf 7315529805) (lf 572024230805094494) (lf 3020201989))) (node (node (lf 1630343) (lf 12819243183) (lf 122609909481630) (lf 10201653272)) (node (lf 15944596496389) (lf 106115288719513) (lf 7584161865) (lf 11543273516)) (node (lf 14966595743) (lf 1614019) (lf 140203773452463) (lf 15435874383)) (node (lf 56627600613411) (lf 62128917192781) (lf 3162371) (lf 56627600613411))) (node (node (lf 110511187435657) (lf 62125695672361) (lf 15772475619) (lf 17046757502)) (node (lf 100615985504407) (lf 12953559213) (lf 1080992019110232232) (lf 1695926)) (node (lf 53328528777233) (lf 12027664488512367419458) (lf 9445818464107209818288) (lf 131956697071716)) (node (lf 1384489) (lf 1777875) (lf 3244303) (lf 1384489)))) (node (node (node (lf 1204359) (lf 1342130966160039970) (lf 1777753) (lf 3277119)) (node (lf 3288473609) (lf 132503030800529) (lf 4353927054535982596166) (lf 12885426204)) (node (lf 119307280490633) (lf 140200551833775) (lf 59930162339885) (lf 1695811)) (node (lf 15235113123) (lf 8560262142083443769540) (lf 8523800679) (lf 15235113123))) (node (node (lf 11074084997) (lf 8707709976289488486540) (lf 6376087579) (lf 3293523)) (node (lf 3422724115) (lf 3355738132) (lf 57731273498665) (lf 13087604776)) (node (lf 17594132365324) (lf 141300197728433) (lf 62129856897071) (lf 117661166649416)) (node (lf 125905424130211) (lf 1695823) (lf 572022031244836926) (lf 125905424130211))) (node (node (lf 40134925950981) (lf 12819226791) (lf 436900846807679008) (lf 1491079)) (node (lf 10182728842672787832836) (lf 105565532782744) (lf 132506789404901) (lf 13892943916)) (node (lf 12819095703) (lf 1613893) (lf 62129856946257) (lf 17046683727)) (node (lf 96218610196643) (lf 101553310987325458780586000) (lf 3252619) (lf 96218610196643))) (node (node (lf 24740957921293) (lf 35737416572945) (lf 1876069) (lf 12215058456)) (node (lf 118209782210711) (lf 1432179870104141854) (lf 7315742763) (lf 15436529766)) (node (lf 53330676293657) (lf 7896134315035445444742) (lf 974947) (lf 139654083887216)) (node (lf 468400752277372964) (lf 1777813) (lf 3178773) (lf 468400752277372964)))) (node (node (node (lf 1597603) (lf 15772000427) (lf 5973401673) (lf 3227973)) (node (lf 5436219409) (lf 1466419) (lf 4353927053985891008550) (lf 647196)) (node (lf 7969822186296669536392) (lf 4362584112) (lf 132507057873069) (lf 786499)) (node (lf 55528088969251) (lf 8560262142083443769480) (lf 8523833435) (lf 55528088969251))) (node (node (lf 13221601413) (lf 4228259887) (lf 53332690034719) (lf 3244397)) (node (lf 12013707411) (lf 105015642742935) (lf 7047274569) (lf 117659019165736)) (node (lf 6375612447) (lf 9445602264933595545760) (lf 110621361578709332567638062) (lf 131954818023496)) (node (lf 125905424130181) (lf 909391) (lf 140754602934462) (lf 125905424130181))) (node (node (lf 9740205143287027277828) (lf 26941189365801) (lf 7181475939) (lf 13422878792)) (node (lf 1237015) (lf 104466222563498) (lf 132506789404841) (lf 126455380754476)) (node (lf 35736342749213) (lf 11953940561512599404548) (lf 508967238281003056) (lf 126458199326806)) (node (lf 127005338443943) (lf 131955422773392) (lf 3178761) (lf 127005338443943))) (node (node (lf 95117487743109) (lf 97318524526761) (lf 486444291670442020) (lf 109961363914776)) (node (lf 1253401) (lf 12953575583) (lf 16040960235) (lf 13087801408)) (node (lf 106113677910169) (lf 44535120453701) (lf 1007667) (lf 106113677910169)) (node (lf 97318121824421) (lf 52232641372183) (lf 3227927) (lf 97318121824421)))) (node (node (node (lf 1409359877) (lf 1053937981860438178) (lf 6510288921) (lf 3342663)) (node (lf 11879456905) (lf 12282388643) (lf 1071984270166999206) (lf 15301640220)) (node (lf 1270064574955216914) (lf 106115691421873) (lf 16175177957) (lf 15435874371)) (node (lf 3020234789) (lf 1925327) (lf 2089087) (lf 3020234789))) (node (node (lf 7231862348606289805445) (lf 7449468967) (lf 69825364451415) (lf 3342703)) (node (lf 1220629) (lf 828762948696850582) (lf 62129454227497) (lf 131952670539816)) (node (lf 6375858207) (lf 565315) (lf 140203907735783) (lf 786511)) (node (lf 1026913085091496068) (lf 1958095) (lf 17249067201) (lf 1026913085091496068))) (node (node (lf 92919001325701) (lf 62125695688745) (lf 106993846205060452603936802) (lf 1106016)) (node (lf 1252047977422446610) (lf 104465551409306) (lf 128108474212521) (lf 1491011)) (node (lf 53330676293663) (lf 15369543813) (lf 141303419314353) (lf 15435874400)) (node (lf 127005875364007) (lf 12470404365078690807826) (lf 3178765) (lf 127005875364007))) (node (node (lf 1433745) (lf 132504104607919) (lf 1062977070778040516) (lf 10201333784)) (node (lf 396334361072533512) (lf 140200686117047) (lf 1071986469458690218) (lf 117660629778496)) (node (lf 1335331) (lf 48933703852041) (lf 549504032302579762) (lf 1335331)) (node (lf 101716168335497) (lf 4353854988144777674774) (lf 3244321) (lf 101716168335497))))))
set_option maxRecDepth 524288 in
private def p2468860 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x180e32086028bef19042fb45f38c8217ca30ec6410c39185632286228b9719142e545f18c8a18522f5c6450be1178e32185e288bf18d422f43df8c5e0f7a03dc5eb00f5178e2f1807a8bcf179c03d485f8822228a3f6c2c90fd91ede1a2885e8f170d343db44af895e1e2a467c29d057921e62708878902310a440842318a3a08c240fc5bd103d202625588088b5f0d242d74211853a0842277c29d09dd1ff605287fc8f930b143e443df86860f7a22fc34508bd14de1db85368a730edc29c4443876a110a1abc33f06ad0d5619f8354879f0ec41e748cd861216ea310c3bf0c4120a61de882880db010403643d587720f521ebc3b907ad0f4e1dc83d281e7010c07940f5808603d2078c04301e11e5e125879683c701140f14549877e15220f0c04503c1079602281e488930ef42244361868e0d822a5c3bf0a9511b61a6846c888f0ef4223437386920dca1b7c34906dd0dc61a4837090ff093443f45ad877a16b2465c2ff0b820ce2464c52d08aa1242430c36d0939201e1b688608bd317a403d4005800a201c2fa48c785360a640d185cc918b16a42ab825f0b4e155c09f82730c1f183c17745cb8b960012461c05d0405230629685a8848f130c2648766842b085411640a38146091a45fc57b08e522f607682bc917711cc2bd82ac9173084c16b48b7842a064245ac0ef057922ce00d85cc916303ac20548af810e0ae614e8043008a0ae2456c29d1157085c16b48a98cd6069434044878a42121a453c12305b12296220843f0f59228e225837707f105ce03d81730bc6190c2fe48a18a8a16d244fc5c90c2518ee02481128c1f183c03d45e98c7617a244ec5890de5226e0d286d491331634374489789aa14fc2b447ed857a0aec07387ec912b038c088489383aa0aea448c4b1098e1cd241cc5891071223e17e82fb010d22360d4819f0d75222e1588889833e1aa23cfc79f099a12dc35e479f8f3e1ac23e3c28b0f8d0c461878311010d221e0758118910b0f242ad48838ae20aaa438c46110e1220606b8431080d21fe27d821e90fb06dc240487b8426064243cc28f00d2082243bc3db08660fe22e3c6430b8e001230bc6410c2d21d60ec887380d608222edc6410bb521c629f849c90df11a42c347d1858a1f42436c449081518a61408334873b18a41ce486b834a12fc0fa4869838a0b0a0ffc2bd03fe0b0a433c3cb07091f2e15f82bd049e1f2a432c58507e5218e06480fe90c301ac1ca485f88b611743c2485d86ca124a42dc28704f2021a41dc41d10752166135831c8bcb179403d42a7834a0a9a42bc26b1095215622a848e90a7098c18e485183521ee2427c0c9055921360ec82ba909705a418e4849899e1202423c3c908a1211607682be8c4b18941ce484382c20c62420c0eb081120fe07582bc907b0ba415d483b82c6014c07f48398b161db241bc0eb05920af241ac4d3090120ce0aa831c820f041c101462783a20aea2e8c39d0ba2189a118c2e5042e08c240cc46109a62062418c4cb07920e12417c0eb057d20b6269820483870a7417982d8837b06f400581c2905705e414582cb06710bc603d82f10c1f17a431d860e9053051c413c0a3010d17be00280cf0b8e190c2f7482588c20d642688482904706dc1af84829043151417c85b4903f14f428a8560903b039c043481b82aa0c6240cc1af090109f613e8086902f144c40ac46308fd204e06983f2902301841ad839484ff0a4413f8086901f0f4404346218146092404345c98b9218841ce480d81d61f72405c52d087215b2404c45508e5201e32285ca900b0f342ad45af86e613641b745ad829a11222b6c5af0ada16b2401c5710aee16aa3fec14302f9084610887fc90030d6423f47ff8a5a1552157c297055d188e311839c8ffb0c1416b478f86161e3a3fdc7030a3e1c1a3fcc30705790bde17a82f68fef10e42d547f586120af2277c1d5060a0ae2107c225045213bc10747f38412061c10547f185e60af23f7c1d1057d1fb60ea80868fd706bc10347e988c211fa3f3c52509011f962c5858d0d7a0db435b47e38a3e12023f0c1d9040d1f7e29f85b48fbb0db420447db86b2120a3ecc1d1053e0afa3ebc1d104051f5617f85b48fa700641a3834907290bde17b80868fa307543e7c2fb05811f360e8829f0571091e12387cb828a021a3e4c27b03aa08223e3c27b010d1f16285855a8f87082c104818703811ede2c084650f6e0fca3e0c36d09411efe25d84748f7b14942ce47bb8852034408b46098c8a18223dcc455095611d23dbc0d100311ed61f180bc8f671ac439984dd0e6d1ec60a681228f5f14bc29487ad80f60e742f286450c451eae1a783f28f530f8420447a782d211323d2c43908991e8e20c872e8f430f84202479f89721cd22f6c61f0bab01ec2ea85ec8f3b064c154479b833e0aa23ccc1a905511e5e0c581e48f2b0a3c03282088f270694154479182de0c623c7c30d010d1e360b483188f1711543c4c1a108e5173e002807b0b9619142f245cd800a173c2e64787835211ca3c2c005073a173432086248f07044405f82aa8f03095418b45d3800a17542e9477f85ca16723bec4d703b208221d0c3a100311dee1e384508ef31de4209841b0e5d1de63a984170e611dde209841f0cf91dd637484130dd51dce3b9876509621d9a3b9c4bb09561daa3b8c26b062d) (ReplayFast.packedGroup 6 0x50c08b49df87560d524eec23708a2113404b813f0bcd08e630185e6846b08e411a84908fbf16f43ef49db8af61e4a4e9c19d035619744e949d9818a0aaa4ebc2a913ab15ec23a49d3855603142e549d1899e1fa24dbc53b08ce127a407c897139e203a094c11f0251024604780910ab5188617f8337066a26dc310435780460d5a438c4cf10e1273e29f85b302a616d24e6c091011a113a4e5c95b07f1272631281810b99271e0aa8338938b0d941ff49c384de27060b8831c937f10ec21987ac937b032415849bb8bca179c2e5865d01860aaa4dcc8bf055126de0a385b6936b02941c849b3897e06940f749b18536172a4d7c193056126b605f82b093570bac17687ac933f12d44cf48c78562231c15549a9805a00e410349a7879212cc3ff49a582c611324d1c1c50929268605f85ec933f14bc2ac499d815a03722d8c4b306ca0e12205c0eb1082102c2c285b105792156254858f0a5a2152464c4a91191266e21c843b05e1266614f81dd0585265e1e4844e81e310242028151016a03c2460c8c10ae6123a4cac19f03e9264e205840910da16140a988b480e7178c2ef8072931f16544c749098a0624224c8c52d118215b42ca88e6931f165c3d6498d84aa080a4c5c579091d26262338586930f034c1f98031022d26162cb85a693070d6c40948df879a237a4c0c57d07f525fe064883a92fb0d9424744cb8792132c2ac497b8a3e16724bcc1b103720e824bbc46109411f8e26e87e292eb10a41f9442f885e04b4095802500e925ce0af831892e302fc0aa811a92df186c1b3421f8496087a45cc2a31171087e0c5821e84fb0a3c13e47f1853a1fc24b6c1c5107922061b3861d0c49031e248848f0392031a2f6c0fb11021132063c5ed06cd02ee05d80f48097012c06380fe903b0b1c44782bb057a077c40e495f8a0e257a4b5c21d0321173e14f82a1068d036e06d80d90b9d17c61aa85f10bb125a61ac848312cf16041f949658b2210e42d3425184a207824b1c0ed07ca1f724b0c4f10afd1ebe2ad8557079a0f1c3d7495f88ae1e22099c133027a11324aec23f047207ba4adc5790925116631284590b99256634887ac92af0974175831692ab06542e5495384de05ae0b5831c92a30bfc15e494f87620ed4225493788b224da4a6c16b0bcd252e23284849293058c07d494781920aaa4a2c94111c5250e291893e9283147c49fc74d002e003400a801891c71d1400b800d11c52476291891c927b1b6428f86d492771a8c28f869e9273099c13886c49177069445d4937832e11ca0aec15d126b04ec07d4933834a0ac2434c2e910d124c60b7892f84e20c72496c16708a124ae1388316925307bc01081f2924f10dc22649258b7e1d8a491c763124316f43b0491f87620edc2ac491d8a4a1d9a48dc34b069a161a48cc3b1076a113a48bc74f0b7e1bea48ac5c30ec1244e48887090b7a1c1a488c5bf0b861dba487c00501bd243609a81370b55242e1db83b50b4d241e35a8906921314243124907801a005c00a863092030b9c48049058a5a163c2d349038a06115c239490186760cdc17e885a91c31bf447048d9801a236244dc19f113523d647a840891ff067c15848fd85d60bb42f348fb89ee152247cc16f02c21a7247bc6e7002e003400a864c91eb03bc224840491e7093c0f1454b893a1284128854a91e30d3c23a424984921522477c3cb0786239a476c36307011fde2c887f69183163c46048eb8bce18741b448e988aa124a473c435087a1eb2472c053099607d246ec6cf001a2372471c0150c81238600b8015001a192a46fc3c70f59237600a80170c5d236e131831691b3005c00a86429063014c20e883091af0ecc2f6836a91ab09ac2ad48d3834207d2468c545093922ae3ae84c30d71228e35986ad0b9d211e0a480b901e91e8e38b873f0b9d1e5e2a2846709fd1ca614e81ad03a20afc15d80e7060a021c032828304051c9606880e301c204442778065010d1c8617982e1058e0ccc42d80e7119d1c7614082cb06651c6609180ef029a101a38ac2a511560052388c741083e19ea349c6930e811c36396841b0e811bde375841f0cdd1b86343841f0ec51b263bb8753083219fa357c76308261d6a349c4130e79108621087a30ced108620b84210cf919d6332867f08421cc2332c41f083619da330c4630b0d197614c829b0b99196e14e830905ad02a602e80a881c30a941f180e1024202f232cc689034a1a7a01bc03700f1195e20d88468033199400c46538cbe1b82323c6470ce9193632786c88c97194435746498cba1a4a322c6630c89190e32486428c83198432046358cce18d2318c64b0c6118be326862e8c47195c31145af877616ba1d1c65b0745184632c86108693011c1a4433d8ca60cf232ac0450f2d0dce1dd837286df0eec1b7437187760dc21b5c3b306d50da61d9836886cf0ecc1b3436b86820daa1b4c34106d10d9e1a08366874719541d14017802e0e8a006c00d0745005600a83a280331c9400c46e18e32006233ac67500311b2637080188d5f1bdc00c46938e2a0062322c7210031190e34980188c831c7400c46358e520062318c6af003118be36480188c471c3400c46118e2200621a4c34900310cf619e801886970d2c00c4347868e00621a6c34d0031181e30886068bbb18442ee43df8c620f7a03dc63100f5)) (q (ReplayFast.packedGroup 6 0xefc1dc81f10ac2170c37e85650e8209541cf808184ae0c72027c289009e1b9c1dd808103260ebc2af885f0cf5157e1cf89bd11b10ebe3a68a0b0ea21d0439e84390d260e7c119c257089902063a6874105ca0a740f880810abe1672040c2e503e20214040823300f200241d782e9114d0ebe1cf831904af05a446c404f85121d3412b86cf0e82129c38783af077a0efc373804f0e8a06a415482b10aee15ec45f84750a1e141c46680290ea2197431284350b5623f413489c0809f129c38783af09ba136c35a872d033e1e6c1318853062e07bc0fa817102be08f4027865d0bcd15762ae871093a30ba43c8499582e21752144c1f10e9a0ee41df86fd05121ad414685c30acd0a2614486e68bd717ac0674789833e07ba144c6fd094e1d343c489950b8607c43a683b9077e159c12a82890d9e067c0f781c505c60bcc14e81c3140a0b0a4cac4a70dfa1e2433d86fd07760ef43d084230e5a014c0f8874d07720efc2e1856704aa0a244ca86ce88330eec1de840f08322a223c4c4a70e9a170c3a683b903e20efc2b382890d9e0954163819f150207ba386c2c701d61fc22aec3bb077a103c547426585e60cda0f8c93d15222a1c3a281f10dfa250436781a10e8a129c28083bb077e098c404874903de1e240e284530949095e2c48a0b0ea107c63a2874d152215742538a870a020e7c4e886e7151a1d44257874909aa068439685890e1e0eec1df87410e1a257c3c4847908a615e41a884a5038a07bc0f8825704ca014c1bc88e70cf60fe442f873c951b0ef41df8a8c95232a1c28083bb077e24f43a284c315221d240d2849d08a611ca548c745034a20243a24a8f91621a4a546c2ff0b712a263d0873c950f250435a8a870d9e14041cf8945035220243a481d90dcd2a1e367874d15121d241cf8a871289282e2de8a0a951723343734a8989ae2322543c501150b06a44044a8385f216fc2dc4a81838a28fa53fca231462021a53ec2470d7d29e612a8a7894f707744cc810305750016002899c90f7074c43d4a7985d20c5a53bc92b0e1129d635c82710ec129ce28d801690cf01444334a71863a0c6415882a904de23f4537c0cd0cb929b6139825f11cd29ae0d482b08c7b16ac12085a685eb01ec31e421b85ea086c16b4a698a261202533c4f905ad299628a88f681bf17a42fc80de94c7068c0ca85cc8c3f128c24e84690faa279c0f045dd8bba187a469c2c7057921ee1518469035a21ea262c4c511a5145e10b85170a7613fa530c96708fd297e40083590852259a52ec4bb0ab1296e165806502211c96007872491030d04440472980221ca24b5c46b12d529660228047094523261dd83bf0945231648588c489eb0ec427a47af923e1eba219c59311910f6e1ed843293bb24644ee4a27867e289a477c3b511dd28962c88a2493370ed44cd48df8762237a4dfc3b5137d22961da88a482bb107c0ae472585921c92473c3b511cd262e2c9898a91030ed44404613867e184a4acc69712b11ca616487288f9728743e5480d884e20324fec4d313f9267e12f899e904316fc41042158a360852461c2831185018e26f8062942f137c50b43018b820c02424c461109125ae151896a93a3250446e49438a3e27424a0c51d128524f628c8940924b2494380491d923a24f2468c46711a1038606880e08b5f011c2d74373808e0dca1b8c04706e108560d882148aa71d44006855294af062c0f1406d813a01b252ac21705b9294e00f85ee94a30d641f94a4f8a3a1672526c3c909660e02525c3c90701255615582a9019a255207ac07d00ca03d408c4a4986a606ac23a45538ea2005c00a863489eb154c27a44ad88aa12b42394a4789660d944c5c98b07f9291617188a6948707644bb4a418a4a08ca51fc2f3147b0a7415d48c38366230a440c439086a220251dc4df08fd28e61ac881589be205251bc35f090a118c006497789a625da51ac5190b3910362c282b5081928be1798a2e86df011c1b74a33911e22d40434a31853a075418282ba945f0b8c14e81c3140a0af2254c50b095118a61738628945b12cc29689f891d312b44744a2b87ca03b420643cb879605c42284a298796113a42ec4ad08aa2172513c35106a61e12512c4390fee15d41fc4a23857e053c15d4a21861216d250fc50b035212a24c6c19313190d861b083f2943b010c02282be94370814017820880bb0a0c02e8a198366082a313c29f0c4d256e4ad83fc80c7018c1ae8392940b02e450245a98b1e0bac29a85a8942f018c50ac1b70415284e37f826b0da12846179833486030c042a185b4941f10f42d544a988aa12a42394a0d8b1e2322505c3bf077a16ca504c455095212422a8c06b041513d646f855109e9281e0b7841c940b0524079404d8196013407f4a03853e077415f402d822a00b408c4a01853e0d220dfc009002606fa4ffc205013e081a422c2a1108927f623081b7035e0d2425049fb897a156246cc69911b127e61b285910872123c2b985a6904f0504413441d80a6107407f49f7802a003406a488991121b0a4fac1a9097626e24f9c435089927c61e4844a88b3115c22c49ef8a5a12424f6c2cb051609ec447808713d7039c16049e981c61eea42fc0eb084a1ea2219c43310bd184e2e3861306a9279e2a383010b691f8616487e093cb0b24073811893c70b243be49e18236) (q (ReplayFast.packedGroup 6 0x32434e4a9786da136446888f6910727b42b888830556032420f816f08a21a8c1e4869495272a4c3b384c10e6d220e026836d09b223443fac7f511052a56184829d05852a4e26384bb0e652a460ec841d12ed2a3e2c6888301921a6a3e0c1d5010d0e7e1cf87c093db16242b889ed05552a361f28586951722bc1614a018b0e10761508a00809b10742c486c1009a1aa42c586bd0b7e29cc4834a89802a003400b8652950f19641544a83925a1d9253fc58d0ae21b82505c00d0375187e1af83a309eb005400b8346883b187c20e84f4909f170429f87d48f9715c415444f58ae2213c27a87ca91e3032441d87368f971f2c06482a710761cca3e5c92d0d3d13d62c584f5141517b600a8017001a191227ac04d0bda0f8421184f50fba091c06b804d0bda107c2df88f102c629fa2f6c58d0d361d5406482a6883b187c2c6858b009a1f2c20f85ed08391f2e2df875f0ea61bac23083e10faa161c2a282a1053e0034329441d809a16fc2c6858b0f960f8454186a102c61072541c46114fe032441d89530dc529fe46c868d14e715143ea47cb8d3625fc39745ed8b1a162c07b85ed0f95228e23084d1127a20023e5c75f0f961d4a2f6c58d0b16228c3ab86a107c2108c06481630bd9228e2b88461104a13440c98801055a14643fac0c911b1187e2c4858d0eb60f8441c889d0ae2187c3c987688c3f11844a944f58b820db429f84d50c3d0efe1ad8346875f0a743fa42d186de1d5c438875881fb005c311404d81fa03dc1df82d10d561ae4358816f0b1619d435e83af0d76013427a86be809b05bc026899702de15c418e82ab06320aa435a8261018604fc0ce88a2875f163435b83e10d52162c35e84610b0e0a7c150863106be250c32b86be85a30b441df858b0e0a1d7c0b7841c85a30efc07e82d1075e1d740d28a07937a1a721d7c0fd077e03dc33a8a070df2014c1d7868e94df1c1c28a88e0946f03243474a0782de281c27ac8af0fbd0b4607b867505a21c04398805309ea1a72168c4610b1a0b4437f86dd14670f844a9c29d0b0d0b46230858d12a60f842c38a070b7a1f7c168897a940f24c439b8a07145f032435149c1899a132439b495382de0dbc438892f0eb10efe07e80f7077e1aac35c858b0b1a1f9420f816f0d7a1adc1f084230812035c3e588f1094e234448343bf877e162c4a987050ebe107c4e08a0b8eca0a9c4fbc0c90d4127060b7842307c20d644d083f292a703f41df842307c203dc2b8836d0fba035c3e5895313ee2704427c75d034a213c34e49f78dba23842a28467094a0ad42c349c1883e05bc4784953894e130c12386ed0fbe14fc15b84a291e30f842b780fb017e03241f9869f0cb223c23e5c36d08460f841ac84d107e623443e543bf8ae2162c2c687570dfe1d4c0b783bf0dc31e4c3aa43bf88de1344230880110a60efa07ec5890d821624384874f0e4e03dc2b887630dc205bc4e089f70e72014c07e804d063a0aa44a9831904ba065409d89ba93ef16242c684230eb527062c487090ec6270439c8a0713db032435249c18b1216343ad883906da227447ac3e111e9264e02180470811188631087d4925b15c43c94901827603f2457c2e90631226e11b89ba911f0714446c2e9058107860c381e0883b1cd435080c9083921b6446889b0d4d218e2c083e90909216e3198442905b277418c404f809e29fa3e3c04f0f8d209e0278a72903b013c413480f809e28da3f6c04f13d91f2e02789f68f1f013c5194751809e203a3a4c04f13251d16027881c84fb013c13e4741809e2402006c04f0019005602780148e2b013c38a4725809e1c9239ec04f10b51ca60278728802f013c00b4721809e1c82396c04f111d028e02780a28623013c188470f809e1e3a37ec04f0fd91b9e02788ae8d9f013c3e54699809e21b213fc04f04fd0bde02782f6810f013c04345ad8b5a101a2dcc04f002a00341d1891a8b47236410b868a8abf27f4416455d8142029c10440b7816e0a8c326451788ce145a153c571054d13d60b08862877f1d5429286d0877b035c1ddc29d057d0e7e2c0836d0103108c47a404f873e013c1dd86fd0e1e0ef41df873d05d21cb434c874102d20c7413582610d9e0b942af85990a4a16e43a2875105da1b9c14e855d01020b5c228844d13e61d2410685a308aa13d22afc2e5009e15342ce855f0b8920de0b788588e5b1a641dd86fd009e1cb43a0874d82d2195a33dc3651499020604084d90cf51cf61dd86fd0d320c640b4874082d709d40b54711853a20da1b3c61d06cd1ad60b88275063910361e6892c87770eec17986e687771b9c027855f0ea2020416286b50e9214b425883bb077a1c440e2849108a615cc482873d0e9a1034464c3e10b0d1d3604082c5145d1cf62af87510e9a1cf421c87408e9b0eec1de80eb081a234a388c081058a28fa35ac08107760efc0ec82bb0b061292040c0810d6919ee04086b503b2232220cc36507f10e7e1de83bf0b122a2c3a8408585d222e2040c6e701021bf4179829d05c60b64042812301021bf41df83bd15061d4414e82f305c60b641dd839f145602e439e88cf11b20b1c33d84190e8210e44d2469394de0ac211cc239039902061cf804f0e8209c4040455f877a0efc2dd43b98aea24121d7c16310c50a2606b83fe84af06940fa41f181c60afa027c04f0e9a) (ReplayFast.packedGroup 6 0x217c1b8806b0f76045c069841d0fde191202ac03b0b161af4541858b00761bbc026868301de10941f0885f1026264c1b883590f16254a01dc03b054e2264026866f05a21aa454b86e3013e1bc4263864f0ade015436e85bf13ce0b2c556829506061f1c19d82e70d8610042b886ec88030b443548821054d0a5641584450b6d015601d82a711320b44354809f0de22a5c37180550dd5027e327853f09ae16f44e7827d14ca158a02ac74d0d1900ee15382d10b1a100402a85bf05fe213c3ea82c70f96279c29382b905ce2ab419c82550fda0a5404f86b70d721afc07588d313320b0408c81110b060a843188499084e00ec01c86b109060f244fd86ba8bbb06a4369440381d6109442f89870691015615383090802177407582d1054e16342c5804d0ade21ac3ef86ab0d7e1ae420186bb09761b84358841b0792292435a8055069e109443746e181d621ac16887e510bd177620082d1054e163435b87510eb20c242c682d10d6e076416482a70ade21ac15c82bb0c4e038c07385830c922a7c4f688c30eaa1b4425d85718a161e1a200c2a70612013415382d10cd61f7c34281d90cfe163433e857107c2258c44186750cee2a4c15583c9017e1004310405587020e1c1b585dd00a910061f085450fea16ec1b184010f560e02201c42511390b462b884030dc21e0c3c982a705a216fc0f38571055222243f8c2e70f791e0e15382d10b7e279c2b882ff01d60b1c15c8aad15661e0a3e5c2ff058e0ae431446e1854e0b442df804d0cde29cc310c00d002e2a9a201c2a705a216fc2c6804d0ae2226433e82ff058e0ae431082e70f361b42168c2d108061f2c1688403009a1b842308a3305a11f2e21281e7009a1f2a370c4250cdd0b462c685710dc20a9c201858d0dfe1d4c026867d0b1610a416882710fe1100e4388403125a1c0a437c3e110be0fcc06980d1069210744374403935221c4201857114021e4e3c986ec9403079c53f88ab0eba06941f0885f14b20d3c1f98a8901a6119c5004a7f81d6079c2b88a77150e05a453f841b07c2101c218844c94ff15c43c9873294ef0db442f49a994fe21c6201858d10e21bfc44e86dc90e321c420182a7113a1bac34688a90de214fc2de851f155522a6138884a913b0f8440984611402217a438c2a70b1a162c43888a305a121c6138858d0ea61fc6425869a8807079c02684030f9722a43e54403809a19c40f382cf009a19bc2c6867d054e19fc3f886850a7e21c420183ae8fe3013413887cf909619a2153c58d0b12013444e86870cce1d6c07582a702aa1f3c38487f10d820b240ec886b1352211415f80a30ede0a7c31a805f10b2080c0d986da8fe3162444e804d0d0e199c2c6875b01d60a9c3e784250fe11f3e1638aad03be1f3a3f8c5890e120a9c0aa87f1157624bc3b747f18b120a9c0aa8a770ede16244978708854f162402686870b1a1d6c44e80eb054e0b1c3f842a78b1216343ad804d0d0e2274153876f13522adc36049a981d6199c16481d909ae26a455a4ab78b122adc55c4abb8b120134343858d0eb622740758667157a1b0416481d909ae26a455d4abd8b122ae64968768956f1624153876f009a1a1c2c6875b113a03ac33384cf151a29dc3604a8d859207644d48ab894ef16242c6875b113a15c428f8a77109206c455b4a7788c2199c28f8943109200f431a85cf15190a9e2c4858d0eb6013434384250b121c2402686870b1a1d6c44e80eb14ee0a9c36082c903b200b455ac845057e0a7c31a42a78b121da413882a694ef2ad41748589009a1a1c2c6875b113a03ac53b86c1059207640168ab9957225da53bc58914ed2aee3a48ab9883a0afa55ac589009a1a1c2c6875b113a03ac4358ab50d812ade3cd86da90d70b240ec82c0854f162402686870b1a1d6c44e80eb054e02fc089804910d52ad62c48ab50ec5204e1af8812956b162438482710b12212c352489787a2225a3f6c1d90fd92ace19c85b7013e1116222808684531434038822895630d7c557c1b909092ab60bc8177010d2aae23084cf10c215862b08aa98ac6029c1ea47e7836a1f9a553c0150c8d2a9608a811b01d201940434aa3842e1e5a550c27d0ef92a7e0ec82c91522021c2c18a9d8a8e274254dc561014e158a548ca1d06221bf23f5c1d10fd52a3e330861e94b315bc23a405b80b6046a033c067010d28de13884ca9353017c16481d905820afc50d89a9014604424f6c4d3104521a602f802d022e028c01c820283db0c5c43481ec93a312942d7849e928f135c29f84a28feb151423384a48c5316fc31041c18f3a080a026c04d153505ee28c848481df162c2c68756809b15c402689470d19013602689ed0fea274441080f7058a076417f82c1008603bc3e386270b7e18a4539833902f60274101800d0381286e2c181d90942286c20e482189a611844118a37104223da51bc1d905fe0b1454882ba93a31fd44f6804d01ee22640ec82ff058a0aec16082a101e605442df85b692c707641f0842312c60db426c8993094223442c18469001a246a3fac7f50ae228dc155488389a611844118a910b0d1fd64418a9b13da1fd437589d10fbd1fd602684d703b226dc3fa475189ae14fc52c889903b216f43ef84a3139e0c3c1b7827d0ea1100e20188cc91072a3c4418a9b8b1615c44fb82aa910715c444182ab1533)))) (q (q (ReplayFast.packedGroup 6 0x1a2431881690ae21adc1f08587031a2a2a023c10b0912010434485710d6e03ac14e80468ae305a421c804d88261132023c04d0f520f8402383710b0e0fcc1ad834d08d6241a159c097089d042e08581030467122405f80f704660aac1588577033e1e0c17281e90d36034c06887f7010a190a119c0bf053a0ac40cf823302d20c64174884105561b3418e86c7053615c20f4c16906320ac425c82ab0aee15ec14d890b109609bc0f484930682298c47e42338cb20f8433088d8821703dc11980eb01c6039c08582b30d3123ce0d183fa8d33010c14e869908261de4437869b0e761c4c17288b9042205a4538891b010e064c03b835b007d1a6606b8871068610e41fd87a7034518ee131819f0f3607d415882990536294a119c041097218ec07b86990f0608cc20987790d361cec389816914e20c740c981a504e21d543ac84db12d108ce1728211008221c421c88ef115a08ca477c43909120ba4183889900ce11340aa81128f0721bc34587ef0d9a1b1c21c841302d20bb43c1826f06391a6624488ef05ca084442082e9060e1a641b880671036044a477c68b0d9a1b1c0b487a907c229c41b883f306b221b231dc263033e214c31d81f483db098c0cf885303da18ee0aa863a913f09bc2f3484185ca062e14e818a8f5f05a445745b1878211421abc585083a2102153c4550956124a0b3c155115d010602087090ec60a9c0b384250eb61db420784290e720014207876d08521ce41b28877096e0b2406b80e7021a0ffc1fe898b087615f42bc8493038a1e743b6873906ca12dc333874f0e4e080c103825504fa1dbc27183c90f5e2934294846f0b620eac44f8356800b0d9425b8727059203dc3528169088a0c6417482c1038a124c2bd857908ba0aac1fc83fd019a10ec00240ad87ba02b41fe48a589c2137c3b78a1f0ed111060d6820304ee0a0c04342b5943e1b6a017c0e700d60b2413e820904160adc15a802f07a21bf2087c8a5120901060208701054e1d7c0b382c9021e035c07580e7021a10a43a9840f0cbe1cc425b836507fa262c2be85790a5a124c3b081c504fa0702087c75f084a10a40874235859213bc32f81d10f9a1ca417483070da6021c3b888790ec1043e11a810f0ea6103c38b82c903ce1cc425b836501a60344373869d0ca623ac45981d1131a0c5a11ac4290ea6103c38b873f0592079c39884b706ca1a7422286e7087e110445988eb06320c5c0aa8165022201241c28383074a00ac3db8493046a06043d148eb85d216944d182c09167111415882a9019a15dc2bd82990b52124c447c5cb0c02072a020c041111e10e421286fe911f01041538705081e223c06b80eb0dfe10a44e286f8911f0104153870502ce0b2420784250dfe10a437c84b706ca1b9e1fc85750af216ac44784928083059c16482a70082035c07580e301ce0434214840f11120ed421c87570e5e1a6c25b8169088a212c12a831905d2169444e88fd011209a437386d105ca084244ec71305a2064c10181c503a21244324845d11652226416888907fd20b63d3869a808310a40b382a7008210e4164840f084a1d5c389872f0d3612dc0b4831905d20bac2d282c1038a124422d88ef08a101060b382c9054e010414e86a102d20c6417482bc8083059c212840f05921f0402080bf01a620b417487cd0582188c32481c506ca12dc4e5482d90060aaa3e0c82d0e490106164804105d21f343e0805f022220b60aa844c8f831e9c321404185921fd416484ef0082017c0328087060e1f34311864906ca289215cc2b90f820b023fac81b02211d3614e83bb11e60af2125c29d05ae0aec1258a568bf31a940b485359096111424c882c86870d041a1871308720fe20b3c2a7081e03dc3a686fb0e121aac380870509721a3c21286ff087210a437c836513f2059c1ff83f90a6a15d41ee87f7027617a42fc80dc8e9b1fd43a645ad888a12644ab85ac8feb0a9c207889d0e4e1d3c360876d0d4a05a42228499063a0c64137825d084a10a42f3875b0e7210ec09d89c48317062c3fa489d884a103c44e86890d6e05a43d2489d884a0a9c2148871081e10e444c82ed01ee22740b484451096246413788fd0f0617dc1a080dd07fd2276207843901ee1a84348869506ca068c1fc489988722894444c44d02d21a841b2869490e31cec389869b02d2111442583190ae312642b8486f8d360a54368484f84d20c72033c04100cd20f6292894a83170b0c0c582d69043069453847f585860b5c12581e284a7094c4e847ef862e0c6413181690d151eae37f8439077b07643d58575077a0fea3f2c1690f970c641748a3c8f5710e40ec87f70b4e0ba429382bb0b0627423c9c2c903b201ac26c87e10412064c12a82a9062e0a5c41e478782b211323c1c44509321d4431e85e682cf059c5144751888a15dc2ba82ab12aa0fec2fa899c834715f41ee82ab0552068c0ca85ee8e9b1d8c370c73f0e2e1ae4349c9570d3a111424c85ad8ade0c7418c857184de23f22b7c15702ca179a24cca6305a1111614d89d888030bb44b94303876623aa168c69305510a9e14e80ee852b098c42540ef87ce26242c383a3001a005c00a834c81db250c2e287bc80ab057c226404d85420f9407685ad017900be017803d072500ee01d80ef0b161bbc026868301d620e402a82c9075d027e16480eb084a) (ReplayFast.packedGroup 6 0x1ac1648667022e046c4f080e302fa02941cb8391114a0d6c36d802f0c69018603582c901d6217c03087d9010900163b6873906e2217c3ad8169096e106c18c8365088a212c393800501ae0ff42be857905560aa424980cd03020e162e689dc86cf06a44eb42ef834a276c15482b108ea11cc169c299053600a408542bf85320a6c2f7428980161c24360804105121abc00587090ec61c9c2fc42a7808e2772144c6c10ec61d3c39380eb07c2101c3528169063a011c137825d0bce04c4224425387160dc211ac4910ae624120c6c1d10c4e11941698190805f0744220400b80160104017818d0cbe0d9c11a81d90e020b243c9836f12ee1d741dd80e301ce1f2c0aa811b017e034c15882890ca508d60ec865f0592017c032823501c6039c329808704a6189a11aca03057e0a84329418d805e1d7c380865f00160b24020869d046a0a9c1b9818d0ef108d63af87010cbe1c5c39f800b0592079c02082a70ea60dcc1c28731031b01ac0c6875d046a038c07382ef0b8a1d8450f86d30efe0ee628e8a88874b0ee41fd423580d60b2408b87bb01a608d43294385888a12dc1b281e9116610fc1df804907060e141d2802b0f6e123c249853313910efe0f48365096e0efc06b83fd131615f42d282ab12e20c621dfc8eb10360462153c2c901d601841f087d901a2100a144c4410bb902163dd80d3069100be00582c9008200bc328808506ce1bfc20987aa810b002c0208705010a0dcc37f82c90872104c0f486f90ca20a2406b80e301ce0fec1778575120a1c1a144c06b05921f6408b87bb0147034c32540858e0a0b24020808506e20b24075804107760714042836301460a9c381402f851200ba1dec1d909a627f43f042898082002c164828906ce0ef41df425388d2094a1dec41307790efe0ec82c90fca1a6a1dec4390082002c1648289077a0d9e0ec82c901d60214422886b0fb221a41a442ef80d6138413e88110dc1068e035818d86b2137c1ca416781a21922017c04100160b2430982ef031a0a241b9806b059200bc3ab86a10872104c0b4829d0632113c17483c10c4e0af41c880e3077d00be1ba82c908aa12ac01784130e761a6c0b48319053a0ba415d86fd038a0224249836711f900be255845500d60b2432c84390ae20a740d181670f821a8c07384e104fa00bc370c7f30fa51966164869b02d20c6414e82e905760714248863b8b4a11320b3c11902ce0af20c6c00b059203ac177806b0319184e00582c905120104177838906e6126c34f860d8ae21d5224dc06b0592137c3f58397072a0d743e985cf01c6046405286ce871301ac16480eb031b1f6407583e10f76100a051c2c900d603ac08c82890712028c50b87bb03190e26164806b01d6046415e82c10b0a0d5c0ea84071052285a177c00b05920a240208371010a0bbc164829d08721de444480d7057a0ba444c42ef85921cbc3ab873b0d361de425b884b02d2111412a8319105a0a7417485a50dfa0af4044806501c6227447e4289808601141dd41e9896e0d940f44233945a188a0f4c2890dcd068e2968a0912da202a076c6a10d4628b434a408581d61d22005c0850346002c35587050d1e0a7437a804101ee07a437f843908260bbc36280ed0e0606940238233055103b6172846101da0fa42c342ef882610e4023879b04670e24306857d100618f417781ed82760fea0f4c0eb07c207b420383070891068e0f4800b0d7a068c06980d10d1218c40b4829f115e29ea0f4c6130346002c020863b03d2104c1a1823302d2126a119c0d101a60a743218a7b05d20c1c3f788db024608ca0f4c1e90d3518ee38f87470b5a1a82309c1a3001601041fa80eb01a603443d483e106ae0d242c3846903d21a820d1c1a30c26068c00586bd00821a240b4831905d207b20d1c00b034605a402081e907ea104c1a1849b923216b20f4c16906320ba40f481ed0e761c4c2d641ed853a03ac16187a907c2126c2c341e98e3e1d1c2d641a3853a002c02081e90872104c0f686a10d160b9414e81a307c608cc0918307093322b446c423385ca168c16e41ed83da1e6c06b898083d3002c350869b053a0f840d1c98911b1051e4ed84748017002c042c6e10e01011e222849880170214355800b0dfe1bd407b86588017011c07584890e9a004c005818c80c303ac3a48103022e01841b84085828e034406980bf008e063404281a3028e02fc06980d1008e06340428413068607a4209843901ee18ec11940858d6e1a6c324816911fe1b4417280850631063614e80eb07c20eec50e891b031a161a31dc0d711e5051e0208047053a040c0a386138d6e068e2b88688828f011c14e80410206068c20987790e761c4c437869b05ca051c0b488210ea9068e0238041053a040c438857109720a74081887108720d0c07b863b03461e0c1fd82e50422035c47788ce80c3018420e410381d6045c08a809d0d9d011e07b80470d56040c06980d10d1e192c05f86f50ea2184c37f4751853e0f842c3846512661c0a34cc43907f5040e02386ab0dea122402080f702061bfc32cc68f0c27104c21c8445093218341c4863d0fee1e1c1774389882610e42ba875102660fea0a3c5250f7a051c2e2410381d6040a0a3c4db14bd042e1d5861282071ea41f08371080e0fcc1c48449028e044a023c29d0216011c08180d301a2)) (q (ReplayFast.packedGroup 6 0x4740ae8704823b27dc47786ef0b36070c350811d02c604aa47ac2f3053a0b5a479c2e7149d05760ae86a091df1a84477870502bb032420f815c91df17b435080c905560a5c37782e3115e0bcc53347d7835e1f5a084caad02121f420d1c42903450806100847e917b01ac165820a8e3b0ba438e4887884e221a130c4290d5d05ae2df87d482bb058c04f876b0e8e1c7c18e8843006e05ac130815d05e1027e04f87050b86027c38282e3117a1672465c2cb0bed0c06162828d11960c0455648eb858a0a342e188d585c6284242ec05f142920e60e8885c8ae30d642148570813f0c4c01d87470e3e027c2cf800510721a0c01b86a0813f1d1c38f876d11aa027c34189f71135027e350884b0f1a08dc0b488d50e3e027c15386bc813f1bbc14e8787013e02243ab899b0899226e1558299056205bc07d80ff06320c7409d808f0042226a46ac4130eae1bbc20f8683013e1af446a86d701d61a843c682e910812356131884b0d41230626d8800917b14542f648b386760cdc17e87c6913b1c1413886bd013e1bba41cc8390ebe001444e403782c2032442182ab063a0bb41758299056200dc07f47e191fa0c643f083168dc3065414c82a88187030c370483588c220d2414c4d714362132364c3e501ca10222fbc33b066a05e417b408181021a0a27ac35b09e9164635784df0346208c0d7834889470d644d78484874b16441d2446d8a5e072424a43ff8a7e28821cfc27304be1eb2181c3d10ad10206337846d116619fc2c4859f010213640ec839f0942128c33e86c90b06149c21c89650ada15d4174882907f50206236859f0cd6020420788f50d91020623688b306ea19fc24485890b3e19e433984011386255c2f383030bee231c4ce83ff0cfa0f8404043ff88720ffa236c8b30cfe1624189836306da19f4364843907fe289406b82e90cde0a7423648b38cd219fc33986790cea025e0b48096915f0b8c2ce47e38b8625ea294c5290fc521e615d8879062112fe13384be8883074422048a5889a04fc48c82f0913f075c54e47ef84c61fba44ec41f0d05226655680048b1b16341b284b70925222609a890085eb0edc17a8536907b0b9441e487592821dfa438c1d9109a160c25045dd8a361772437c2a1117921a60ec894690bb06bc102484f86820cfc3858a4d0e3d12b60d484ac861f075418782c288db0af423682ce907b0c2414e87c0872701a41c9482d86120aea414c0d708d91f062da859d09ee0e8a126c4fb049a15221d1c3a3002a1f0225fc4bf034207ba410c16f1231206e09a8934901713ec10f415b91fa056c42741cf839e0642403c501123a130c45d480387161732323c00f000e191a0a3c1a5028d105620a87a48fdf09ac35f47e5846a161c15283488fc7116c24744b3896612d435847e184c2056a3e5c46314d11abe1ac84df0ae31f6c2b8896884df09bc357403d807a0d1a3dfc0d30031016e069805a8c7f0aa41a789d486c301ac02f83608c0f181c31f446d83b20b0a1a2c33f068a1efc38d418f89fa063c23647c1801a005c48d46e789a61b9a3dbc2e50d1506360d7818c809f0a74027478389b21e0a3d5c1b11079063614f818c814b163c05240618b1e018222cc34508b1100e1f084028f4f134c546404f943a013a3c9c593148d110600884408f0f0b245484783884e201a2f4c2e50bd10876230821c8eeb10a44c147518b2621723a7c17914b51d36237891c816f0a7405b47498592129c3b9887515251b9e23087e68dc30a6c15543cf8aae15641d383ce8d5f059418e465f8a461dfa0abc317063209d413081568cb3180c0e540fd802a003407e415b82b62532328c0650235184e1a08345091d159e2d885668bf308f424845e98a3a085c11645dd88c6120201bc08f004226ea002c037000a1bca2b8c0d30f1508c618e8047113d055e0ab812c80c314b44604037806e01820bdc46302f508762698482806f001401b86dc82fb14741728217046208b4141807881db03b434d411f8de21ba451686e2806f05f40028571006e08741f0868d02d2047c20d86e313061e3417682eb05ca1b0c32786e50dbe0c74134826b0bce04b437882d10dda064c3f183590f1500de0028037043b1dd408fc11f0d1900de002857107c21a3408f841b0dc6260c3c682e905da0bac01b80d1016e193416b821d11ed00de346816907c20fcc1ac88f70dda1a3437286df063a0954096808904ea09a401b86f10d86145410b822e825b17942f389d305a1047e0b486e50dbe025e2228319063a0bb417589f308a2277404b82d10bd2178c2fd85df023e04ac09680cd0752088c03a4571800a103c21286e908721e9c34644bd897a142c1e488d48783017c08b4055887a01521dfc3b7076a15b21cbc1b3035a19321c5c65d03320aa2159c0d101450a2621c841113e1070623581c082fb00140be86dc81270b942c283e30b460b5c04982dc804b00942f7423588d20706151858682fb001435480050dbe1b942d6868c814b14b411a40938296048a042c15f1329018600286ea808314943bf402f81260aca005c361007a0fca002c00b05120b2438487630d4a05a400281d9063a095418c82e910d6189c15d80e30c6a0a5c02f81c0800b002c384804105121a943b1816905921db4002806b00c20dcc18e8255005e02fc06880d3056218d40c987d6805f) (q (ReplayFast.packedGroup 6 0x67c3b888530f361e2415881f5047a04d414c829b011a007c3d143b987721404291851f0eba22ac43689b887731ae438b873f0d260ee42a689230efd0ee62a686d307721d8c491860715110ee60cf83130076167c0028a070cfd0986130869d07722a24189803b000a153449086078a7a16d418486ea87730ee4369867f0192181c3228a6b0eb919162a689230ec6147c26e8a89103e14f451c8aa88c0f19fc06483b90da61c5c39f80370cea29ac3ae851f14722a221dcc54d062600ec142869d10ea0b942de8a89000a17a433f81b3035a210c32982e90e290986130876106260ee42e28a890b32181c3a386450eba1b4c106826b0a1606a4113460788ce146426987ed0d0617b443e8607007a0f8c3cf465b8a1627d21dcc7610e3e0ee432d471f8ec21dfc32dc6d3151209ac189803b0ee20c7417488f90e3e001433f426183ce1f8432d803b0ec20c4c3bf86d304d6098418e800511f219fa32dc3130b8a098436982e51512085c32d86ea84c31d84258815d04d61dc43ae831d1132064c34e813502c2059433f82610e620ba42cf873f0dd60bc416487110a5e0ebc3a9877901ae1e4a44cc1350e2e1cfc15882a905320a6c34e80cd02ca04942e585e5047708ec11247e18b321f8241ec65b031e254a3f0c5010fc21d8444c8501096220f43754899862600ec0028a990cfd1f8601d876109620c4c39f82ab0aee15ec14c86eb107a1d8c002852d0b5219fc2488557039609d430187e0907b20f451086d30a4e09ac2ab489785ee0b6244ac2c5052e0b8c17982d70386001c508889184862072100c8830f8e05dc100488d86760cd417d884891070b8c430487b8e5a0ce243cc501115d0cee163833706760a44396462b8c560f3a3c4c2670f110c96165832513d61f1a438c52d09620d944d1806090d70b243c1421981ce021a0e7c2a30432073a27cc707127e13e447a86f090d30a8c1528018800f001c4594201800e0802026c00700990426003810884c3001c1304861800e232a180c007060115c60038570909f001c44c44f5800e13d2426c00710f100f6003803c8b23001c2c846af800e1aba24dc007093518a600386288ebf001c3af4849800e2ab2420c00715491cd600387348ddf001c37747c7800e1f1a40ec00710391e3e003878e8b9f001c2e74835800e25e2323c0070c8d09f6003827c9053001c48d4741800e1d0239ec0070e790d1e0038346869b001c1a647d3800e1f4a1d0c00707410d2e003834a8e5b001c3964311800e0c42387c0070e1d1bf600386fc84ff001c13f42f7800e0bda3c5c0070f15021e0038086904b10f4486844c9033108c2024489819225221ffc00706960d344a9864c87a3099c2ab439389c20f441c9406186ca12dc296879301ae22340304249891209220c7c489031d0936244824c80930ffc024480d913e01223f6c83500911fa641480488fcb122447d47df8912213a3eec87100911e9e43480488f3f1f94024479793c601223c1c84d00911df652180488dcf1b9c024421d843a012211ac235009103b624480ec84a71224129477389122102125c489049503be0778048877b0ef4024418b8912062a3b6ca7700911dae50180488ecb2624024475f8fda01223abc8a300911d1e55180488e8b225c024473595420122390c86b00911c7e45080488e1b220c02447058f060122377c7a70091157e2af80488a2f145c02446d790f6012235ec80d00911a864fe80488d332184024454b8a960122341c7e90091199e4db80488cc7212402446558fbe0122327c9430091191e3a280488c8b1e5c024460791a201222fbc4890f3d17b640c80488a93209402445478fba01220edc1db0091077e0ef804883af075c02441d383a601220eec1dd00910db61b680488a83150402445458a8e012229fc545009114ee29d804888d311a402441d983b2012226bc4d70091134e269804889b3136402444d189a2012226ac4d5009114e6244865483c712240f144e7891215220f2c48903c912962528048893f127c02444a18942012224ec49d00911396244877289c714fc024446788ce0122230c46100910dce2448372899f122427243718912138a132c48906e101163be80488087133c02440118912139a007c28d09ba15aa003c64f00860114008800f000e0a7416182f30c960ba413286471086190a132c043008a2a54333829d05860bcc2c48004809301243af421183fa0b02100c2cb05c617dc19b828b05ed055e16382648257181c29c411d8b6a16dc08e887f05ae0b6c15287b0823b004c15187b105b1027e0cf89bc8093027c3b580490d7a047438288a90d410476377809f0ed600ec02486bd0992047434182c702561b5c133879b033e07bc14b857d038a0bcc38682c1105a1d5c06b876d08261a62095c663009b0b9c39082111559012602487650d4204ac3828169013e1dac08e86830e8e1c7c0ab86b5109608dc44e812d0eae10ec026412b8bda01243b2811d0d06027c3b5877302ba1b5c173812a82bb1e640d4850b117d012604f876b0bda146451c87350792118c350811d0d06224432b841b02aa05a438282cb02ba01241c3834f040205ea0aec5ed02ba05ec0c981af036e0ac432280bf112a1bba0aec3ed07e2046a095c2170a3a0b2c14085e9045e00d40d680790c8a05e403280d1054a044405c8a54823b) (ReplayFast.packedGroup 6 0x63c0104037831e00da359c18f113508e60c782388d33063c484439f831e0e7a34bc18f0f0919fe0c789aa825b063c0964231831e08c233cc18f131d16b60c785ac88b3063c22c4085831e0212307c18f0c1d05ce0c781728adf063c2b74675831e289a32ac18f132101ce0c7807281b7063c06d40c7831e031a328c18f11f918960c787ac8b93063c2e445d1831e174230ac18f0c290e760c7839c8bab063c2ea45e5831e179203dc18f00f5178e0c785e28c23063c31245e7831e179a178c18f05e106ee0048013037513d600a801708db00341ff433b802e282a130c2610675114e297825b0ab10efe2618146876f1344230880087670db440c41e98b1e07a21d8c58f10e10c362c9838a8127088404941078596041a13fc4290cfd0986163827e828b12d42364143828a050a128c2cb0ca108d62138260800f0b1400341bf80fe213a002c5c30009063e1d9872b031e06fc3a1846109a2125c22941bf837e1bec18686b3076e0ec4128874b000a21d434b86cd04c606fc37d823510962a22002c5bd000908d61d9872b031e0ec41db830d0d6606fc37d82510e96135411a425184e229720dfc30d0d660ecc395818f076e0ec4189825109aa13443a5874314ba095413386cd0172114c17388f3129e245c20983bf0e7617a410b82e906da0f840df82db0f622062128c18f08a608d623380b9061a0ecc395818f129e107c20986790e761db41da869907c208d4128430d87661cac0c7830d08a6118426c84978a322002229c017002a0034308430d87661cac05c84530df619d433c818f000a1d0c18684970e9612ec0ae86cd01be253c209873b09ea1c1224bc6550b7a1d14387430d876e0ec412a8a5d0e961954186827c88a71d0c1d9872b031e114c33c80b9083e253a229c2e3062613641db83b108321d2c25d891f0aaa095428588830c0e1b3448b81d7077e212438e441985c6170c1468860876b0db425043b3876602e20c7c0b9031e1cac1d9c41b129d063e0c784550e8615ec22983b707620d641d9874b096215642aa85011476121435982670d9a1b940dc81b10c220f8c4a943b38f3a1c020c7c03b07661d0c255818e876700ec1d9874b0962063a1d9c4190d660edc1d9803b031e125c25b81c5076a1caa24cc5c3115d0ed605c84990cf2107c33c80b9076a0ec422781630d2d19d620f88208933137424c86fb0cea095442586968ceb01ac10482c90dc912661468606883300ec25c818e8717105c20c418f87660edc24740df8a3a1d1a04bc51d0aa5001604b80b90076001437d86710e121bd434780218186107c01d84890192058c15580ff056215dc14c802101be243c21c87f7139a18f430740df9036283a04bc0b9012e05bc20f891901be1a9439380c91135037e05c8097083e05bc01d891908021e4418e80c3046e063c3488343091203241fa80ff011e037a0c7c0b9012e107c3c882e902de246401b868d02b61a2c3db849882b705bc20f831d0f2208dc200891902b605bc20f831d04d2246444d80cb071626ea04bc03b000a19a401d8005017219cc33c8687012e00ec0028687010302e420787770cea0f84334808106b20fcc31080bf0a32118c251408181721ddc1f080810cf219cc34086f708021e34425829d05d208dc2c3812d031e09a416b82e50cd91d4e0d287b88e7f0fb4242473186b210a43c54277850609dc04341079092075408387d08287050c46740f186da03c238fc2c90e33038c1d7455189c215420f8c2a103e11c0626d87da8ca305e43284245848a0782375c06504151b4e16487a70e6a01ac1b746b9853a20b2357c4dd0a26118c33087cb08fe0f8c0d7803c8d3b090429b467f86b201ac35781a3035e06dc1b987d307c203441f94653935a0fca303c2cb10e50ee6230858684ff22340bb827e84c30db436442118846151a05cc2610772084405c86ea8abf1464269868281731b4c38080b90d72157c303869c866f0b1417188d505e6070c19b827b1039181e33f80c90da61c04162803b11d60aac1588761052e22540d482e305e623d4492875d0f060aec10f865314ce28e22afc2c50cfe1a7406482ab052e0b8c179832b838622d4437812281730a74380871f0e02181c13384c90e020bcc2af819f0cfe0cac47287310f1207140e182c3140a02e41f084230e31157e38f84c9057607143c4421187721b4c130870104221ae4375855f0e3f2454303455f84221ae42af86d28c0f1e6c14b82e305e622bc5338a888abf13243808479858e1e240e282e305e6070c160814901c6048a1f3c4670a7613fa108ca8904220d3c38082cb0da6181c1f387610dd61d7c2af875d0e9206a423c455f83b21c341f1855e88f3142c23c460784221b4c30386ea8ca71d4c398877910e1181e30383e907da118c40985cf0b0d181e1a788510eb90846108870087df146451c421184221baa1f3c4d70b860a3428a853b0ac5084616583e707de042417983eb0f8e039c108811087cf0f9c54483f301a2034c329846b0c0d1a4e032811887d70ccc2cd833887cf0b2c2c283e707d61a4c08d871780ca1cb437e46938b0a21240bc82fb0df916462148590877309841dc8a888c8b11a4303c29f0b0d0ee61dc87008a470e24132885e87730b9c10b88f50dd5098613086b907721d8453a84c90a461b4c49582e90dd60b944568a888a47))))) (q (q (q (ReplayFast.packedGroup 6 0x1cdc37c8733003202a40b3862310ba095413e80e701a620cc0884167896e12ac39980e30542129c25887370152162c16480d10f6a04440a0827d04120754043871f037d02a600c82c900be019431182a101c602a40fc82c101a21ed40a58305010d02a602f80190c46038c15080d10f6a07fc03282c90152052c10281d5010d02a615082c904fa07f451140198592074441c827d01ce0c1c1604007800e006416481f9147d00660fd81870f922124003873b0592148c11d8019036e00e401a81b302ce035c07387c7010e082405481c5056e20ac0fb830107a507de0fb87550da2287c2e1875883ef0ed41c28738830f001c16481870fe61f1c019c2fd13d5006605c823b04661cec291800707421924128828d03ee092400c83250faa00ca128c73b047602e43e4800703260b2410481c504a201f40738167017e0c84157878684a308cc39d85230c920e8431182c9088e0ed406b816706420c0417f84e70b7508ee39d852306e608cc3e48849059210a440889e50fa61f1c3f9423381c603440b341fb800e07ec1648a3e82cf0b243e88849022103b607686a4820f03441284007800e02e2019c2330c69001e083816700661cec164800704760ce40e8872d056e01943a7827b0231001e0198107000e059c39d82c90f8e0c7c07387cd058207f44f2811104f710a415a421988720292083c27b020d059e019829d0f0e0bfc41540338e760a7401983a503aa21242198373043207440b383eb08161d6a219c2c901d61a4c37d440b8592254420580e304a10fae01983a503aa086414e884902ce0fac21980e303a216fc069863488670b244a8870502310fae0b3873b00660e940ea8219109207440e2829d05920ed406b8951005a034431a43b5882e0d9425b858b12b5059e39d858b00660e940ea8219038a0b240b383b501ae039c08087c70416129c1f58365082e256a1f5c3a503aa0ed4073808700660864071816703a2071439d80d307ea0dcc1a383a10c460e4c49f849b086619021dac033074a075410c884903a20b2408c802d00d60ed40688622876b0b240b381090e75059e01983a503aa086442481d1053a0b241da8119005a019437d8166876b00cc1d281d50432074407180eb04a3034c324421990920b24128821902290e9614e82c9064a1c5c10143858212170c05c873708260a2e21c83a4821307a405c40338172042414e873b059210a401987c705160c94073878703a207f408882b581a60c82019c38508520ad4084829d05920ccc39680650406074415b811100660344414403380660f4c0544385856a042417984f08643099442f8320865f1d643ad8a0d0ea90c8606886490c4607a431a42b585920c84197810907d50a9e3b782b50ed108ee1648203020e019443d41b9817204ee3a3813b10961a8a09dc6f102761e34351413b80760a9c342855f0476174c0dc84d309be1cdc20d813b04d2096416485230eb207a4178413b82be1bc418c8523027604fc4e28758854f1c8c20f8682837306e4351423b8e461afc3f789c310a61e6c46d819f11fe07d40f7815f05320a6c00f823d093906e6391816910961e340dc8737083608ec15386be84771e34174884b04aa174c11d83850db21f9c378858305921bac37e438583721cdc1da841b088a212c3c681690e4606640d38384876b079c222878d05d2212c11b872305520ac437882970af60a64066871110d6223c2c687588477212c2e98723032606d40db81af05a21b6400c86f1076a1c7c200876e8373174c214857103721b6437883890475157e2e984a70e921cdc30c8685085215c435181b910961b643f7861d0abd186630c84130e461a0e51786b28abf0d64237855f128a1a0a3a4c61907ea174c1ba84cd096e0dbc35f877d0de1186625385d30eb20f8430c8737138212dc35f84610b0e208c434461986b21d5c25c893f0d7e146440a45d38d461d9c3a386f10f320a6c14c857b052e29ac0d4872302d2212c3c6823b019a03244298255046e0ba42e98685111e18643a4871110d60d9c23987590ea2277a3a3c6d90de21a8c3c682e905ca22b449f43bd83b21ae21c4c06b0712068c1b983bc83731d1c0d881b906970f8c1a5423b8e461afc3f788db10a6067c47f8047024a08ec2b743b584d209642f341d388d2074c1da47478ae20d640d883f301a21efa30ec4a704fe1392245c5cd0add0da6245836912ca186c2ca861489e30b2c3a3448b8b4215fc24584f106d21874308474b86ee112a3a3c28d066509ee13d88488cbf197c22645798872104c225448b887215e41fc8573091625923a2c6850b8622bc28a86208e8701ac214811a8cbf0254225402f887200ba289c0050cbd010628980408e770b140ec8a3e8e570a9444b8121010d0b861708553042e23d43794097812e167238eca31010d1c3e00285c48e0b01ac39c470189be1f6a020c5c500811bee39688930f1d199e44380eb037e1b3a015c4d703b2199a014c02b00520ac2377c29f054218d21dec6ef01c60ef237bc4b712f91b9617b82d683d3105c21c81e88d9b06a44de461780fe0f52289c00500810626230853b0f96205c28984ff0a2e06ec0c4803c8be31a94064876f000a23fc403877f0db50ece04c820287530f841d9435586aa185c30840758be2016200ec01d075201d224ec5cd0bcd063e293849c8043) (ReplayFast.packedGroup 6 0x1a9c16481f1009e01944ff87eb036e18ba022c2c909a607640f8804f0d4227fa013c6a705920a7436280270d9601ac02281d909b221ac53c8208808b1a9c01386cb00d600b41fa82c90d8a12ac1b980450db610a405380ad09c21b64506852d017a064c0ce820304aa0c7418b8a5d012a0bac32c8650817b0aa44eb89b905320a6c014810a815b081c1ca81930c7d029e03582c913d200b41fa8373038a0744506862f0db2138440840458d4e00b41fa8373004e1b2c03582c9053a1c6418487870c4e0114317402780761a9c016841709820b2414e86c7004e15ec2be8299053629242e680ad03b2029c1dd804f144620b40c980d700ca1cd436d89b907f61b6421f8698815b1d440b386f6804f00ec353802d082e1b1c15582a9004e064c0ce80a708aa1d441b286f7015a059a053c6a705920a7436281d910d6013c17480650f02080a051c4d903a50276232870081370db42a387a102a21122044c0eb084a217c1f08265130e101c20e883f105e199c127815300cd01de0da83b300bf0b9c520405d88ce13fa022c42906b626d402d4041885e113201fc02d076a0062016c03f084a00b4022815505d20c64020402d808a00fc07582c9023200b4035806506ae20bc0ea81d9010e054c13288b0808b1c4401f4041807e0b2407587d9000e0104051803f01a2010616480eb0fb2001c022864b05422114437810303b2109c1328040808b0a7407582c900be044401d86cf075e06fa020c2c901d60f9405e8a2b02960ebc224403f80820b2403b804105921ae402e81d9007e0d3c04e88510ea900fe02082c90e321b4402e80410592026c01e8347007e080c4618277062227aa01fc6d10082026c02281d905ca0c2414e82d705b21ec401f40458082001c37f82c9050a01142a880a680bb0174044875909ae13840208007014e1bfa044c09d0eaa0224368850b150a010416483bc81130104164808903b207c40828583053e203432488c30622021c0738720820b010416481f101361e1c51188c308821922044c54d00ba02741b884290a9a017404e837100d616bc1c8800700820b241d781050ffa1d0a02ec04105920434087878700fa01940908089088201740834089824201043c3809d0da20224020878700fa1d5436881430eb209f403282c90f85050e397800702861bfa044c06500fa1cbc04e8755000e1bfc164801b02861d6413e820b032602743aa8041000e1bfc38980f7011229ac15f82a8828712f405c412180821e1c032807d013a1d5416481d90da608240a18758821f0b24150829f0c92048402e810f0da10486086836f0082001c37f82c90622029c3ee410f813a1d5414b8798821b0104087810d0f0d043e087875900d602743aa82c90242076410481438506196c368412180d60dcc2148394821f0104164810d0f0e21341c9837303b104362c282a1053e1dd4324410781521922053c0890d35027602080070dfe0b2414e83090e3e1e1c435862706e6192434d808900c7285c053806280831a6c00386ff0592041c3aa838906de1df404e80b910960954087804101c6043450987d70372192426e885c820f001c37f875b0e2602e40b4831d0e1e1e3420082eb025a1ad413488750da1041608780e7053a001c37f82c9020e041408081d10e521a6c41686d1024228f439a82e90ee206e2090c007013a1bfa087c0b9000e1bfc34d82c90f1a0ba43e68107021e1c94088805f07fd043e16483af0eb616240df814305710276164812101c603443928117013a043a090c75b00760b2409080e7030e1924083805f023606fc38e41878e26001c16487290da2061c18e831904aa284c134825905da06e4096875509ba20e20c3c17f02aa061c05f82ab056215dc14d81a70b52122a0c3c2c90236061c0328086830f0b2451841218592061c3e682e90632055408c80650241061e32481070781022600c859f053a1e1c04480b91096106c0b4878d046e229204dc05f00ca026c3244167847e223a090c4ef060e021a087c2a1021d02a615080a901c60b24087c4ef0ff2021a054c0e30592019438c858b037e034408840198b16006400386f901c60a8416480d101521ce43c382bd00ca0ba43fa40a98542034407187b50592167c39281bf024213bc0434077853e0744416403f849a233200cc10f0e72059c00c8737015201dc01f416780be0194311809b853e1e1a03bc19300ee188c0d781ad0e6612a43654077803606dc0d98733030e1b2a01fc10f0e72001c37c801901520b2404d81d10c4600fc14e8786807f1cdc069816706be00fc03b86950d9607de135884b0171059e39b83710e6601740ae86ca8137043c39c82c90136188c14f882c81370064164820706e2080c069835f007e026c027410f80321cdc054858b0592167c291872f021e188c02f80d302ce06fc02781c5043202e20b3c1110236035c207828b0171043e00386f90a461cbc296870b01521ca4365877104d60bac1768559063a155c1d380950a0a19e408740198152079c2a680190f6607dc0b34187835229ac3cc8367030e20220b3c5130d95006605c80070df202a400c87330592059c0fb86cb03f2188c0e881ad040907e602f8a1883ef06a4535836705520b4c4044187853202bc0854019800e1be416480190c4621740b3c25510961a52054c0070592129c25884b70956)) (q (ReplayFast.packedGroup 6 0x19da058c007058a0bcc14e82bb038a0cdc314873b0b8602e427280af065e02c400182a704321a1435186cd0ecd02c619b85c3058a0bcc14e82bb038a18a439d84e5017202bc19788ad05c2086449f40af858a0bcc14e832a810b0a040da82c505e6070c2f483330282005409140638d6e217c3354037806e018c3c6407b805a217c35b4063810a096401b81690b16130420d8853020a0d4c1a8833f097a115403d80f3080204fc09c844f06ee23a424780631012141c30a86390d39018e0cd82230396223c0938601015e02c4031861480f7162c260841b08aa1144059807a81e7041419f808504b209a42f38603006e05a442980f306a2189428388090336072a079c4550982162c20d808504d209642ea8633006e05a408288e90ea212441bb8107089e16942214085909600da03dc377091d00de2c584c1006e096422a8103062d00de08284550982162c20d8037091e0ddc03d805508a101ee2c584c10836041422a8037091e0ddc248807b06a60d4419f808501e61814085857f030a26c2085c10d07be02c453540f38836162c2608455020a0cfc1a8807b006e123c1bb808506f2043c248810b0afe043430a85070959021607986150b2a1144225815f010a216a087c26309890436215844a821706140e540f3885a112a039c435130900de082835306a20cfc260858b083612f401b81a112be098c0f784c5091a071c028837d01e6113c0af805500e618241074037897a162c20d810506a20d4c01b839b020e057c0b8805505ea01cc30484350b2e16ac18a81a9041e08940c1874b11d1041e25e83190167106c1e5839b016618ec17a40b38836249a02ac15f02e2179201bc4bd0836041419f835100aa141c25e841b0b16130422a8105067e0d4402a807b1012066c01b815f0166113201bc3cb0a6617542f386330c06110c2258377006d02ce09f831880ab1854083863904d214dc02a862480f7162c260841b0ea211541b2848f047e21dc0828351067e12f4059895f00f502ce30a839d0c72021429b863b144901ee2c584c108361d4422a8365091e08fc43b810506a60d4419f80b304d201ec0c088090a0e0e744df8085089901ee20d858b06ca123c11f8037111e18141ee807b07fa04f41c540b38b16130420d875108aa0d94247823f10ee04141a98351067e12f408385071012066c44783dd00c602cc1fe41078c2a0e7431c80850a6e0c6c1e5867e820b115426081a908e9040e12085f881e71154474848f047e239c29b82f50c7210dc30a406d822a01b408b40dd84da201206dc1af0139033e0d480bc815b099c3e240a783ae080a04dc1d70c0d023e0b18656811b0534223406389e62582030c4c714950116280847d08f6063c2aa400380061b0a009c1c3112223d2001c01305e6000a014c3e10846026a013c3ab074e0e1a009c0130db60a7400182e305ae070c34580b911ba13f42c383e307c2229c3688149082610e4469844d02c619b2009c00305fe0a742df82e30f81000e00186d9004e1b5400986c50d8e1d3405c868b02d2237423188c10d96106c29a400380261b1449c84c9000624ac0f9823d125e04d436380450052179a022c92f02ca1a2a001c6c50076004c495892f026a24e426480270d8e023402285ad12ae19442f1807b0bb617cc46385fd003e03e40ba865d019e015c00180b1146e2214276852d0b42117c2bf404580261b14497808d125604d449c84c90d8e0bc411e824103de24a40ca8045018624c402985cb0c550116362801312721324495892f011a04d417882410aae140411e81ef032a064c49480270daa1b1c33680450d96015c2ec85cb05360aac05f842906b2259c242404580261b1401d8939099224ac497808d026a0bc411e81ef032a09042ac89290d8e009c36a8a3706fe0dec24a80450bfe05d422285cb0bea0374230829d12a623241ec83fd0da101163638029808e1a2a013c0130d8a1b1c0d284c3004e24e412b89b3028e24bc154892b005204d4046865d047a194417840278026130c0d280bd0026130c0d286c7028e26e4154802906a2197431b851109d62372009c0270d8a19b400986d5008a0184363868b01920584222884305560ac407d80ff10360c7414c81ab121e023c06d406180c208dc421868a80c323e418e4045804e19b401fc41f017100de2478493047e072a009c02700261b1433686c701721a2c20f80368027009c14e86a70db600fc0098045036e0ffc1f18060808b0a7402280618cc22372022c6a7004e1b6c01f8013053a00ec2c083d907c60f84380862f0da21b2c210836f06be1df42428365061a10c41fe88cd01ae0c3c3f24013802611940d781d112d6254c38081cf152a0f841b780f30efa054427388cc807f0a7435386af11b9009e14e86a70592009c36a806103a2029c01f80450db61c643c3862f051e2172022c0270daa1a9c02283890d95011635380270daa011401682c9021100fe03081c50d4e00b41fa80270daa01141b9803b0db212c403186db0a5a029424a83f7034600fa031c6a700c207440e2802d07ea009c36a804506e60b2414e87190f0e0ebc31780d700c600fa053c061038a1a9c01386d5008a00b416484df09ba1b2c01f86d9082e035c1d783b10db5018635380270daa011401682c9053a20b436d80a709be137436586d9082e0182053c0270daa) (q (ReplayFast.packedGroup 6 0x1a340a1869f0cb61a8c00280490d4a02e446c815b0eca17bc00d834a82870aa414d8299052e0ac434883b90696006c1af85ef0c9e03dc0a180b881bf085c01588d901be1712015c1ff01650096347869102fe11a401586890546009435184c904e2062410c80f9833e23fc3cd885301f207d20c4c68f00561a2401286a304e213240bf8691032607d40c488ff0f36214c07cc01f053603e42f74189812619143464025842e0094015818b008606240fd40258d1e00ac34482a308d205fc348821d033e23fc3cd826311b60a6c174868d03ba064451e820d059e089407b8024843b0a8c2348219833a06440ee868c83f30514331402b80561a8c0fc82a30d1e1dc4174868d10d6050405c402b8d1a00ac46c421783e22362108c3e10421085623c804c835f2a043c4417391ae20c40b9406180c206dc0d78643054a0f941dc406189a61184351821d0fda0d3c28c854b06c60db4030869483630bcc3464103858e02c4081884905f606c419a41eb8956162c2968a0d014a01cc0e48a5d0ffe09cc0f585030a121954444862481b3185c2b240c181b2030407d421390062772104c0b9007e1c9c35280c904121acc38442098412082e36080850de508262a685f0820f0514083847f14c200e43c5420782fa1afa102c4dd0f95080e00a846c83ff06ac46c41cf839e1202001c7f1000505560aa8002823b088408e407780ee000a02fc05f000502be057800283fb2ac40014097812e000a06fc0df000507ee110833a837708840dd41f98dae000a0f9c8f300050136026800283e3145c001417782ee000a0f6c875000507962ee800283b7088440541d78dce000a0eac3970005074e2f480028127024c00141d18ee6000a0e7c8270005072e10a8002838f22e400141c3906a000a0e0c715000506fe39e8002837b088443f41b5915a000a0d9c22b000506c613c8002835b085c00141ab8a3a000a0d1c51b00050676109800283370a04001419584420a4a0c7c22f0005062e11081bc830f08b400141858a4a000a0c1c28700050606179824a82fb06e438380850de105de23588b682c306e438341138f7a000a041c2cb010605dc42041018406081403583708053104c20f841b0cde1ba437183e10eea00a2033c4df04fd00a603386a90052106c37188f707de1bb425580bd0d52064c0d480e982fa000a033c41f0cde104c374841b0dc6019c07486ed034a00a41f0840f0202194a074c15f092e23da033c1e70052104c37483e108361b8c20f866f081e019c074864d01ca034408987bb14a20b3419884cf065229942ce41178f56000a080c34f06b21d4c37640e988261ba41f081c1002d019e20d86e3071a00a412984130dd20f8420f866f081e1ea408083f28053104c37483e108361b8c20f866f081e0db42a3823501d21dd4326811702c2019c0ed84a50a8a00a20b0c40f083e19bc20986e908361b8c05186a902c2129c26882ef0dd90586207841f0cde104c374841b0dc6028c354836d072a0d3c1ac83bf0dd9028e11a836d00d6136405188110fa5046636e802d0d5502d608c80b50235057e2c087750e61057623786f90e0e1fec46040278792219c13980270ab5055647986208293020433840ad815a0604340835902921a1426d815e829305540b0800302ba19ac338826705c623d41068149033e1404113414982aa19c40ae816105c6060434081c3053a0bcc0568359076e18840bd81bb148a05240c5418182c2000c0aa86710cb61d120bac34b0542161a0b0c1550ce20b9c1798160815b057433581550ce202e433b84cd05c605d434082f30e8a0f240568161000505d60aa867105c605942df868701721d1414e817508c22324144867c82eb0554338815d05c6070c14e82f3031628141f086610c41057e40b862082bb0554338808585c602120aac0810d0e0c240aa868502be1a0425d815d00060b940b0c8ad0c41057e33481550d0a02e40b4831d04aa09c4135866b000606d42f4862082ab020434383090b7a16d429e8620829b0c7412a815e819f12ac01b80ce810302e4040859f062619cc38786690b5a1e3433582e90cde0a740ba81550d0205340b041758b3a299c31041718a2a13d20b3c513000502761f083e306960dbc350809c82c3167c18985c502c2059651a862082c3050c0a3415582aa1a1a0afc59b0acd05560b48673063a100418c82eb05ca000c134812c829b05a428f84dd000a052e18e82550b6215aa0a3c2e5000505162908002823b0b8c17c85bf0239050e0dc814184d620dc3e740c78e121dbc41b8686814b12d429683c9079a0f1c0398051014a15b42d381c90ae615d42ca8679091e1854087896e80a312d429683c9079a0f1c21c843d018e116c47388810289009e1b588d70c3601440138614827b13dc2ce41398c3e193a093c1b10005048600b800d002a0d2208bc469069902860da800280ff0f542ae807f01421fcc0f24115887604d4227410f887607b2086c43912ca01cc2b685770aea0da41fc410b8c7a197c2f2410988ba071c4f74107890e000a082caaf0005040e3a0800281e70e7c26540ed8a02142c059c77f000502c61738002815f23cc46c408581720b143148007053a0cdc179873b0b8623d415d80b1010a087c28c80af147203b405986871222023c39c40b3862602cc084867d0e260082059c70b0042) (ReplayFast.packedGroup 6 0x15820cac29d05c60b620c2c09f003500ee0c28707000a02e401d81e711c229bc27580f50a76119c2ce819d0e06130c0d2819509aa1be437082a9052e0a6c46489d70dfe0f6c33a41959536158c0d982430329067602188c10ac106160ce818505520a5c0774185832606940cf8703030a118439f419d803602e401d84c9033a02fc37a804703421c0c0d283bf137202f41a786dd053a1a644b388c907b61bfa0d0c4c901721bd4023846111c214641db86f90836195c20681590bce097c265852712ba13fc0cf81ac833b0ac40c981a5033e0aac14b8703030a218c1dc4199826205ba0c6c131031a093416b4069872a0e3c03483d6832302340b9418d8262009a0c5c08f0035054610881510751060e204815182a2060a0c4c59f0b89060e2cf8448804f16ec013417f8b66009a0b9c5b7004d05be2da802682d714fc013415b8616009a0a7c2f9004d053617f80268287150c01341418a7a009a09bc4e3004d04c61848026825f1704013412b8b7a009a091c5bf004d042e0a680b88177209408540a58b1e0292028c58f00a1008603e80208013002405d40c38b26030a08ec4c907a101de0cd80768223164c37b4095898e0252015c1270055042619f8354820b163c0844075824e073a017c413005d008e011807480c30a3c03040f9884a1b22009c32d0025036623184968117118c06c4033858e00ca00ec08b003903d628a83e681db05f453e40bb81a202ea03ec0b9006a05bc18e801b019204bc11182b0806b13d405c801b02d206b40d58147063a0c6412a82e9006a0b6c0e0807d024503a606680c50d2d00d601a818e80bb06b402e40a38852028a04cc0990221039610d872a81b3068c0fe406d848a03640f0405b81ca01b2018c007006221240bc81df0c8e160c2c284a50942204c2a084e88063034c163805b0236191c018886481c70d7408240df88ae141c23940cb84aa271a063c5c30de1030e1b2895a8177038c03640b587c2108c52840ab80ca02d407a40a98d6228b435b4097908e0b7416d814f017502460b6809101fd0106033846106b2164406883e312e9009e01386c10de6021402080b90d0e0824063870f012d010602080270d821bcc05483890ed102a601386c10de6001c38480b90e1e006c3c682e9053a21ac06780968083009c36086f3010a02a401387090156010410340ab8172009c36086f304121a1c00d82c910961e3412a82e90fd1010602087690e7202e4384870f097a025a054c0410ed21ce405c80c30e121c3c01b8097828e025a020c0c30e121ce405580b9004e1b04379841b0e1e01040658687059202a40c68635036e0d7c0bd855281971c9c04486b28187009c10540ab804e1b04379809d8efa134c0ec84610e1a208c04e40898192006a013c02700350126208867a808328d42a94027804e1dbc00280410092025a020c049028d009e26486f300821da401381a513720ac40648687009a1c3c076404189921c9c02380410e1224ac497855305d215bc11e8789028e06d2020c4c9008223fc3cd878901920a5c0e282f30d0e0b1c160803301c62912020c0ab0e4e00ec02380c30c22061405c80410836104c20f87390eb61a1c1db82c7011101062f0840d0082058c0268686818713ac2a940ab89921c9c023862d0732030c3b480ab0e1222a4495826f04e224bc2b78241079e0f142ac40c3899206944ed869908e502ae2648093030a02c405c855308c607f437780ab04aa072c1a586608157061423183c70ab2149c0d684fe8127099c0cf82288093006c00285530172145445782950e11009e133850b0342130c40485570a16068425f895d12be24dc09581cc8037009c34f801b0d46196c024401b81260b8c00d40938036170c2ce851511b101862708302808b0d3c4768044804f2364024801b0d2213ac28c80b9015613ec06186a3004e1a541ac83ef076e05ec344858b0962064c13381ef03921a340b581bb0d4a14b42ac807305c606c414e88df0262229a013c0c30d46131c02484eb0a32024c00d80b908360c4c348811d0d4a0a24298852d0cae27c434d8137086a0184344802702e5030e28c8499003502ae00d868d05c623d2049c01b01721a44263841b079215542ac850d04da096c04985bf0d4a162403988e712b2265c09a856c812722bc00d4049803602c42d188f50d1900d60c3803500f100ae058819d05461b940c18186804b0d2c4ba401b8056009434f801b0d1e033c05c402b8d1a009400d8147012600ac41e870e804b0124344868f004a059c0a381850d462364495846305d207f40e381c10c8501260128048812b0f2420d8386809302840c2880f01d22362012c0490d461a3c348809511b202ac0128688815713742318205102e064c1f482a9052e161a012c2630049025605c868f00361a4425b84b90d2a1a240338669018605bc20f8319063a1acc0658212809302e4347826b003612c402485590a5a0252024c68f028209ac00d84b10d220f2402440958d1e1ad43b8826b063a04d400d852f05e1012634a80670d12009637080f880371a3c348802501be006c0c9819f034e06640d486890d3e1fb426984610a92140441186950c8602ac2e6804904d61dc4263831d0ab6155c09a80950482179a024c0df0d1e009400d81a90d3e067c344819312761fb200dc69105520ac414b82990536)))) (q (q (ReplayFast.packedGroup 6 0x243b584028017002c00ec04f004600ea005c001017200ec009804f0016130c0d2802902ce1bc448180370dd200742968809014a29742848a6d089500de01d80b90026069426182890179007602781670de2004c05c803b07c210940a880830dc623dc1b189f1079206ac02e8381086a10f4293835101e5002e00080b90076004c02786a903360b2c20c82070016283442a81c506c604040c981d50f7203441f1834f12ea03e408f400b817200ec027801d0dc60a2400586e8803b0b2c2148065006e03440ea400b85960f84051800b11ee034c05b87648003006c05c803b00020074035402382ce04b200ec0b9003a107c056401d809e02c400e82f3036a188402780b90076006c0098167098606940b180c9009627cc45d82ad0cba1a6449f401d809e02c41798085036a241a000c66f009e006c05c803b0026107c0648167000220ec37881eb01350006027801b0172059c073841f02c6032407f80fb0026081c3bd8059000200740488455004501660c580b8803b02e400d816300e1000605c803b00361dec4f98013009e140c34c85d10b92176c2fd85df081a11440998059003a0004094409b8172107c01d85890026006c0b189f300961bc4371877b02a21ba421c810d0182113c29584590d2e153c084819708ed01c605c841f00761b8c3d28070810f02942bc867c80cb066c032408383061012038c1510dd1013e009865b017200ec017801b002606a4038804f00d606c425581a080d71bd40108148809f01c4035804e80e3006c00981a90076162407382070e4602f420d80710f36111437085770562037c066808301d1013e01d802f0036004c0d485890e0e1bd402780bd083601c422282a905620b4406f85770532033430880838b9610d405d404f802612ac261804e80d7068c01d404f807600bc35584d70dba07641648795009d019626c88bc8077019401d80b9024607cc057800d002a005c1a5834700d6055406a83f3081e269421881b311ed01ae032803b024607cc08188f68017109400583610106046c3e380a7109100de03584d9006e046a032c065007606c40738123002606a40ce403793c21f1c01b40658026019404386cd015a19ba043c1a9010e02241584087815a1a32032c013143e0194009803b024621e42574033824600ca032c03b040e048c03280330d5101961038419007500ce0b78143058e0534424809b0066021a030c00702f202aa01dc0130166196c0678013003602cc0a3803b02fa033c030812b02ae03d409b817f02a609f40c683d500ca1e5c36e4157807605f406780b302561b741648523053a04c40c8818480c302cc009865b00c1051e366867080c300ec0be812b028e04dc07a806102fe054c0ad8086828f004c25580b3035206ea067c01b016602e442b803b02fa02e4009801b016604ac06740b382d600ec05c80b30035008e01184708167051c0b4831901660ba40e38202816705a418c82e9063a095405981d303820752076c1ab01d900b60168028807700ec35580b90026055c32d82070256006c067c0cf0f5e03d20abc03b0d56055c00d41af8cae1ac20abc0b902d20c6435482e9028e06d414e81570b7100ee01d81af04c602e4425801a835f00ec05c801b035e04ec09581ec835f22a405c403b802605ac36e803b0a161c1c489819991c205040cc403b895e00ea0b5c6dd028e02cc47040ed82d60172073c013097603b2055c2cb015500ce073803303c60a7c469418d826e135c2b44185833204c40e182de82af04c40e340c3853a04c40e782bb01ae071406140b3826206d2009c013000a1d9c0ab801a8027004c38180b9016600bc03e86810dda006c0b4829d026206640b988530d760b243888627011a06f416f41578166004c0fb87028167004c381801b017202cc002876711521aec017807d0d02051c376802d053a04c41fa82d910d602340c640b383a202ca009c71b0026170c09180b900360614010868102ae1bb20c2c01b002602e4091871b00421a0402686ec82af1d9c00382c70d76091c0d740138026021437640138d76076c00981850d01004e17186ed058e055c0bc872d00260cd20edc8af03a306ac47141cf82620af20e1c1db057505be0a6816e82eb0fa41af85cf151d04be231812703fa05d40e14071878601c207ac13702dd0256029809481370a4409783388103011c2f3403781362122017c081017200bc399871b062601f40a4801b0f1a16b417486bb0dda0b2414e802d03d21e0a017c0b90626073c0b0801b000a07340b4802f02e2167427a80370e5e033c1f080f505aa1d9201bc41b006e14ec08541cf8626153432d812d83120732040c0b9025a01f4040412d839e006c0b4802f03be0f840f3812d07c207420f3c6df03a300b435e80eb019e0c6417481d0825b0c4c00d816903be0c742d684010f1a1aa417580a3025a033c13a81e182ce05820efc01b005e1ba40178713005a16b435b402f82d216241fa8413063a0d0c200878d005e0bac09641cf803618341fa869f0e3616b435d802d0dd9073605981cb835613d20ddc375017906de01d86aa836705340b941b18b86068c09b814f829e05ba0d1c2e30345069e0b18414834702e42e1801b0b3a145400a800d002e0cf447b826100421882038c50f00e20d441d641a18b86067643c89b8827304e428f80430a76) (q (ReplayFast.packedGroup 6 0x48c00a400f8002163c29680730792269c2ac84530a1a141413686550c4a239c09a89968007000c00780010012099442f8007002202a400d804100990046000800904ca217c163801103d2005c3ac40118012005c39b400f800600243328085001a006c007865702c602b2007c00100121f7c33b80310d610036004801b002e0072001c001001a003c00480210a9a0044000852d001212cc2c78613000600a401c86a8800700042a680090396000c05888f70076022c0558075009600f41f8811f00260c8c0e04021802e1bc2007c0010596163c004800f0a5a12c4011801b0dc600a436f83c900e60082011c001039602c40cd80a100be01b40c380790a7201da007c001001205f401b85c302e2003a010c9a70ab2114c286850504da239c3128159132d003e146807f001d0036000800d001217dc332801b002e004400e87df004200e401140218012072c47b803b00960d3c371866f012a1aa200ec20711e21a12006c01b001219940008009001a1f7c010866e801b0b8c00e40098172002401f800c8083000429684b10b16184c039810511fe024c08e850501d100fe00082c7000e0b8c0c04039800214b401c400d80b20004004801b001a019c2c586f10a5a01cc01f888b0002162c29684b10c261aa447b8105012613ac074403f81fe00bc0e580a301c623dc1d0834b01a225d2004c0b90012048c01f82e301d500fe0048123007e0fd4020814d008a06ca020c0090236006c04f86a9020223da01fc0090036048c01f81b308620102022c08d0329010620f89a4807f107c0b186e907c202d421189a0807302941338558803b041c0be40178b8600560b888ae8013005400680170012000400e858f0eee0d0c00d802300021ddc2c78343010e00c60008163134a01442284023804219aa00ec7590d0a069c00d4009805e0f8405a8423010600240908587014e00e420e4017801a005418980170de2000429686a90eee19bc37486df087202942b6844f133e04540b6860e802f02d405f88f70076016c057400d805e013c0064015805e00740068015010a00042c7866f0eee0d0c0224015820200740178423024201a2006c1710012012a005c429005e013c08140098b0600ec1d140018172005c00080650012058400d8041013a014c4548169035d002600b809d000200540048297053e0a84005800d0f3a029a005c79b0c610026020800b002e008c1b782c7013a03bc1d18009006200fc1d040418016010402e40178172005c03086a900ba06dc04b81b91152006a030c015002e002c02080970036058442b86dc802f005c02c405d8112005202cc12305c6053c09e88f68057048c10040178b1206c4189801505c602e400b802b0d52016428084f909921e6c2bb857d05321ba401488c50f1203743fb810f0a6208e202cc0b9002e036445780c70dc60a24374402b802e002c1008599017a033c02e82e3001602ec02583ed068e024403082a501c9005e005842507c2026c02c4015802e072c06c802b0212005407680b911c224fc00d81690cae03f2015c0150055025e0028112805707340c481f109e900560e580b10006046c05e80f5001600ac1a580590c9a034407081c1002a06fc17b8323064e06b40c780970131016600580bd084a1e7c0414017817a0a742c380170116003201fc1dd147d002e00580ad00fa014c01f80b880a702740db403f801600fc021c0ad029a048c0b98431083e269400d4017869607740798177002d00fe00580590ce6010c04e86ad01120cfc1a0870b007e014a02cc00b015a02e4022c0210035010e05c807d013a02f40e580d9008a072c00d800112fe010c08680fc808b072c06c86b10d5606c40c5820680171b7c06080b90cde016400580fb008a03c2044c0b7016603540fd404581b6022415886e303260f24263804481b702f4067805d0166036c0c9834b05520a5c06f40fb81f61bc4084c12b022503ee08480d88017072c07d80d90016045c03e811b03161be208dc1230005045e09d81611226000a022c0cf017a0112060c0c1017103c6354809f0d19030633780210d19014e2668053070500de01b817c80b3103c3bb866507c203c405a40458182011402c400182ea0002089c1390001043609780008117022c00040e381c60002084c93d000100ae0158000801f003c0004045808a000204ec09d000101060208000820f1f8c0004103820e000205ac0b500010286050800082030fbc00040ff82be000207dc1d7000103e608980008007000c00040f583fa000203ac075000103ce093800081d7059400040e782ba000203bc0770001036e06d800080bf017c00040df8772000206cc3b70001035606c800080cf019c00040d391820002067c4d3000103063f68000817b118400040bb8bda000205bc4d1000102ce2a48000815f128c00040ab83ca0002053c17b0001028e08b80008137204c00040918c3e0002038c74d000101b6407800080cb193c000405d9046000202dc519000101662418000809f136c000404b88fe0002021c485000100ee2318000806f1374000402f86b2000200ec4df0001004e212805a801700042308043028a04dc0fc806d093d00060058001009e1bd400e801302ce021439186ad034a0d1200ec00b0dbe0002005c02f0075000600e800b0002013c0264023800e0b1c212876d01d6) (ReplayFast.packedGroup 4 0x5c08c8049069e029c470401d8006000400d858b02c2008c013816902e200142ce801d0d5a241c01d84eb01a61ac418e8319083609a4228810b0786149c0a080730cfd00760048169006e00740a540278006002400081610d56005c0028067006e12dc0068a6f000e09942b0807b0a4e27e2011c00303c10066004800100321b8a010c0090002106c20982650e5e217c014401d882600b200bc0030012000435580670df10056001841b0df1004e00986ff0dba0b240614013800600241fa8118802303dc004c0b9002a004400d81690026214c3358859000600240b08037025605c431081410202158200ac0350021004e03e80118172000c33880110012006c0018001083e12c42c580c909120aac36e80d7052e15ec09882c3038a1244293802708622692008c009001b000c38389130332001a004c003029201f400180b900d6006a003c6dd000702e4000800d000612c4008814d024605cc0b784310a4e004c163800708360f244cb80cb0ab1001e00080070962002410a86b08027004400180428023000400684b100060024091811b00221b8c1e486a904ce21e42ad4011800600ac006800900361b8c047866e801b00040018123023600240068011000e0b1c0a6803302de081c39b85270f360a5c2bd883f02221d62008c6f10006))) (q (ReplayFast.packedGroup 3 0x72400f85eb00a9001600180090002001c0b0800f0972162c0058071003605a418e831904ba008400280f9089a042c09f85270c2608c2003c009000600040b0800f0b161bd453780070036238401d84eb01ce034c20d826510be1bfc023836510ee18441e185790019003e00d801d001e05a442c8001001e007400d8013002e0994358841b0022000435681690962162c18e8275063208dc3bd86a900c6265c1b28529137d005e00481cb005e03fc05780e3014602fc0124013803a003c00d80090002019c0b486570031003e00e80090002000c00b86f50962106c011800f00261aaa011c0030d56028400480010006) (q (ReplayFast.packedGroup 2 0xb443c481f5019a031414c860b0392171c10785d700de049432b8056800f006c002800f11520004001801b000a003c37a8007002a1be41e4899f0cae10340ac8080800f000c00481cb005e03fc07180a305660092002c00f000e001414a80010022003c003800504c612e40cf831d0f3623fc0f781f50536) (ReplayFast.packedGroup 0 0x2e400780050036001c133884b00060004008826709721bd40cf88ff0f36))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2468860 : (runProg 6 (evenMask 217) (s2468860,get4 s2468860 0) p2468860).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h3 h26 h27 h28 h30 h58 h60 h64 h90 h93 h106 h110 h123 h126 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u109 := (R u126 (R u110 (R u106 Z2361 106) 110) 126)
  have u112 := (R u126 (R u110 (R u106 Z2367 106) 110) 126)
  have u102 := (R u126 (R u110 (R u106 Z2372 106) 110) 126)
  have u78 := (R u126 (R u110 (R u106 Z2374 106) 110) 126)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u126 (R u121 (R u106 Z2978 106) 121) 126)
  have u124 := (R u60 Z3052 60)
  have u125 := (R u126 (R u121 (R u93 Z3138 93) 121) 126)
  have u62 := (R u126 Z3158 126)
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
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2468860 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1012,Z2201,Z3500⟩,⟨(R u71 Z322 71),Z1219,(R Z2589 u122 122),Z3954⟩,⟨Z574,Z1588,Z2753,(R Z4072 u112 112)⟩,⟨(R u1 Z814 1),(R Z1839 u164 164),(R u121 Z2942 121),(R u1 Z814 1)⟩⟩,⟨⟨(R u1 Z38 1),Z1076,(R u60 Z2243 60),Z3661⟩,⟨(R u71 Z367 71),(R u121 Z1277 121),(R Z2644 u123 123),(R Z3975 u78 78)⟩,⟨(R u93 Z637 93),Z1636,Z2792,Z4094⟩,⟨Z877,(R u101 Z1899 101),Z3226,Z877⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u7 Z1149 7),Z2401,Z3854⟩,⟨Z441,(R Z1392 u123 123),(R u60 Z2661 60),Z3998⟩,⟨(R u71 Z733 71),(R u37 (R u1 Z1672 1) 37),Z2839,(R Z4119 u112 112)⟩,⟨(R Z915 u90 90),Z2011,Z3299,(R Z915 u90 90)⟩⟩,⟨⟨Z182,Z1191,(R u121 Z2516 121),Z3928⟩,⟨Z520,(R u93 Z1528 93),Z2692,(R Z4037 u27 27)⟩,⟨Z770,(R Z1761 u102 102),Z2906,(R Z4149 u112 112)⟩,⟨Z964,(R u121 (R u106 Z2093 106) 121),Z3375,Z964⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1021,(R Z2220 u123 123),Z3519⟩,⟨Z334,Z1223,Z2594,(R Z3960 u78 78)⟩,⟨Z579,(R u93 Z1592 93),Z2765,Z4078⟩,⟨(R u65 Z843 65),Z1848,(R u60 (R u57 Z3000 57) 60),(R u65 Z843 65)⟩⟩,⟨⟨(R u1 Z44 1),(R (R Z1102 u30 30) u150 150),(R u106 Z2264 106),Z3670⟩,⟨Z386,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2648,(R Z3982 u27 27)⟩,⟨(R (R Z674 u46 46) u142 142),Z1644,Z2807,Z4102⟩,⟨(R u26 Z882 26),(R u37 Z1909 37),(R (R Z3233 u64 64) u191 191),(R u26 Z882 26)⟩⟩,⟨⟨Z141,(R u71 Z1165 71),(R (R Z2432 u109 109) u112 112),(R Z3898 u78 78)⟩,⟨(R u26 Z452 26),Z1428,(R u60 Z2665 60),Z4004⟩,⟨(R u71 Z742 71),(R u101 (R u65 Z1698 65) 101),Z2855,Z4123⟩,⟨Z924,Z2028,Z3318,Z924⟩⟩,⟨⟨Z186,Z1196,(R u121 Z2529 121),(R Z3939 u78 78)⟩,⟨Z526,Z1553,(R Z2699 u124 124),(R Z4042 u27 27)⟩,⟨Z774,(R Z1788 u3 3),Z2910,Z4157⟩,⟨Z971,(R u110 (R u106 Z2148 106) 110),Z3386,Z971⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u93 Z1051 93),Z2228,Z3613⟩,⟨(R u7 Z341 7),Z1228,(R Z2616 u179 179),(R Z3966 u78 78)⟩,⟨Z593,Z1598,(R Z2777 u62 62),Z4083⟩,⟨Z859,Z1866,(R u57 Z3011 57),Z859⟩⟩,⟨⟨(R u65 Z65 65),Z1127,Z2382,Z3756⟩,⟨(R u1 Z396 1),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R u60 Z2652 60),Z3987⟩,⟨Z705,Z1651,Z2815,(R Z4107 u112 112)⟩,⟨Z897,(R u37 (R u7 Z1962 7) 37),Z3247,Z897⟩⟩,⟨⟨Z160,(R u71 Z1174 71),(R (R (R Z2461 u46 46) u64 64) u176 176),Z3910⟩,⟨(R u106 Z470 106),(R u93 Z1474 93),Z2676,Z4009⟩,⟨(R u71 Z749 71),Z1724,Z2869,Z4131⟩,⟨Z945,Z2056,Z3324,Z945⟩⟩,⟨⟨Z267,Z1200,(R (R Z2562 u58 58) u178 178),Z3945⟩,⟨Z540,(R (R Z1579 u27 27) u29 29),(R u37 Z2712 37),(R Z4046 u27 27)⟩,⟨Z778,Z1814,(R u57 Z2922 57),Z778⟩,⟨(R (R Z994 u28 28) u148 148),(R u110 (R u106 Z2161 106) 110),Z3413,(R (R Z994 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u93 Z1060 93),(R u60 Z2233 60),Z3641⟩,⟨(R u71 Z361 71),(R u57 (R u26 Z1244 26) 57),Z2627,(R Z3970 u78 78)⟩,⟨Z597,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u126 Z2784 126),(R Z4090 u112 112)⟩,⟨(R u26 Z869 26),(R u37 Z1875 37),(R u126 (R u110 Z3198 110) 126),(R u26 Z869 26)⟩⟩,⟨⟨(R u65 Z69 65),(R u7 Z1139 7),Z2388,Z3820⟩,⟨(R u65 Z424 65),Z1388,(R u60 Z2656 60),(R Z3992 u112 112)⟩,⟨(R u7 Z719 7),Z1657,Z2832,Z4113⟩,⟨Z909,(R u101 (R u71 Z1988 71) 101),(R Z3262 u123 123),Z909⟩⟩,⟨⟨(R Z164 u3 3),Z1184,(R u57 Z2497 57),Z3919⟩,⟨Z497,(R (R u93 Z1496 93) u125 125),Z2683,Z4013⟩,⟨Z762,(R u106 Z1752 106),(R (R Z2884 u64 64) u184 184),Z4143⟩,⟨Z952,Z2064,Z3352,Z952⟩⟩,⟨⟨(R (R (R Z295 u69 69) u78 78) u102 102),Z1210,(R (R Z2567 u58 58) u178 178),Z3949⟩,⟨Z557,(R u93 Z1583 93),(R u101 Z2736 101),Z4067⟩,⟨Z801,Z1822,(R u57 Z2926 57),Z801⟩,⟨Z999,(R Z2191 u171 171),Z3427,Z999⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1017,Z2214,Z3501⟩,⟨(R u71 Z330 71),Z1220,(R Z2591 u122 122),Z3955⟩,⟨Z575,Z1589,Z2754,Z4073⟩,⟨(R u1 Z823 1),(R Z1842 u164 164),(R u121 Z2943 121),(R u1 Z823 1)⟩⟩,⟨⟨(R u1 Z39 1),Z1088,(R u106 Z2251 106),Z3663⟩,⟨(R u71 Z368 71),(R u121 (R u93 Z1279 93) 121),(R Z2645 u123 123),(R Z3976 u78 78)⟩,⟨(R (R (R Z647 u69 69) u78 78) u109 109),Z1639,(R u126 Z2794 126),Z4095⟩,⟨(R u26 Z878 26),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u109 109),Z3227,(R u26 Z878 26)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1158 71),Z2408,Z3866⟩,⟨(R u26 Z443 26),(R Z1393 u123 123),(R u60 Z2662 60),(R Z4000 u27 27)⟩,⟨(R u71 Z736 71),(R u37 (R u1 Z1677 1) 37),Z2841,Z4120⟩,⟨(R Z916 u90 90),Z2022,(R u126 Z3305 126),(R Z916 u90 90)⟩⟩,⟨⟨Z183,Z1193,(R u121 Z2519 121),Z3930⟩,⟨Z522,(R u126 (R u93 Z1530 93) 126),(R Z2694 u124 124),(R Z4038 u27 27)⟩,⟨Z771,Z1765,Z2907,(R Z4152 u112 112)⟩,⟨Z966,(R u121 (R u106 Z2100 106) 121),Z3382,Z966⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1022,(R Z2221 u123 123),Z3521⟩,⟨(R u7 Z335 7),Z1225,Z2606,(R Z3961 u78 78)⟩,⟨Z580,(R u93 Z1594 93),Z2766,Z4079⟩,⟨(R u65 Z849 65),Z1854,(R u60 (R u57 Z3001 57) 60),(R u65 Z849 65)⟩⟩,⟨⟨(R u1 Z45 1),Z1104,(R u37 Z2287 37),Z3690⟩,⟨Z387,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R u60 Z2649 60),Z3984⟩,⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z1645,Z2808,Z4103⟩,⟨(R u26 Z884 26),(R u37 Z1911 37),(R (R Z3234 u64 64) u191 191),(R u26 Z884 26)⟩⟩,⟨⟨Z155,(R u71 Z1167 71),(R (R (R Z2456 u46 46) u64 64) u176 176),Z3900⟩,⟨(R u26 Z454 26),Z1437,Z2666,Z4005⟩,⟨(R u71 Z745 71),(R u101 (R u65 Z1703 65) 101),Z2856,Z4124⟩,⟨(R (R Z938 u3 3) u27 27),Z2029,Z3319,(R (R Z938 u3 3) u27 27)⟩⟩,⟨⟨Z187,Z1197,(R u121 Z2532 121),Z3940⟩,⟨Z529,Z1562,Z2700,(R (R Z4043 u27 27) u112 112)⟩,⟨Z775,(R Z1791 u3 3),Z2911,Z4158⟩,⟨Z976,(R u110 (R u106 Z2150 106) 110),Z3388,Z976⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u93 Z1054 93),(R u60 Z2229 60),Z3632⟩,⟨(R u7 Z342 7),Z1229,(R Z2618 u179 179),(R Z3967 u78 78)⟩,⟨Z594,Z1606,Z2780,Z4087⟩,⟨Z864,Z1867,(R u57 Z3013 57),Z864⟩⟩,⟨⟨(R u65 Z66 65),Z1128,Z2383,Z3757⟩,⟨(R u1 Z401 1),Z1373,Z2653,Z3988⟩,⟨(R u7 Z710 7),Z1653,Z2817,Z4108⟩,⟨Z902,(R u37 (R u7 Z1971 7) 37),(R (R Z3258 u123 123) u125 125),Z902⟩⟩,⟨⟨Z161,(R u71 Z1175 71),Z2488,Z3913⟩,⟨(R u106 Z481 106),(R u93 Z1475 93),Z2677,(R Z4010 u112 112)⟩,⟨(R u71 Z751 71),Z1728,Z2875,(R Z4140 u112 112)⟩,⟨Z947,(R (R Z2058 u102 102) u112 112),Z3327,Z947⟩⟩,⟨⟨(R Z269 u5 5),Z1201,(R (R Z2563 u58 58) u178 178),Z3946⟩,⟨Z541,(R u93 Z1580 93),(R u37 Z2714 37),(R Z4049 u27 27)⟩,⟨Z779,Z1817,(R u57 Z2923 57),Z779⟩,⟨(R (R Z995 u28 28) u148 148),(R (R u106 Z2167 106) u122 122),Z3415,(R (R Z995 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨Z35,(R u93 Z1064 93),(R u60 Z2240 60),Z3644⟩,⟨(R u71 Z363 71),(R u57 (R u26 Z1245 26) 57),Z2636,(R Z3972 u78 78)⟩,⟨Z598,(R (R (R Z1630 u30 30) u64 64) u160 160),Z2786,Z4091⟩,⟨Z871,(R u37 Z1885 37),(R u126 (R u110 Z3200 110) 126),Z871⟩⟩,⟨⟨(R u65 Z70 65),(R u7 Z1143 7),Z2389,Z3823⟩,⟨(R u65 Z427 65),(R Z1389 u123 123),(R u60 Z2658 60),Z3993⟩,⟨(R u7 Z722 7),Z1658,Z2833,Z4116⟩,⟨(R Z911 u90 90),(R u101 (R u71 Z1997 71) 101),(R (R Z3263 u123 123) u125 125),(R Z911 u90 90)⟩⟩,⟨⟨Z178,Z1186,(R u57 Z2499 57),Z3920⟩,⟨Z500,(R (R u93 Z1497 93) u125 125),Z2685,Z4016⟩,⟨Z764,(R u106 Z1753 106),(R (R Z2885 u64 64) u184 184),Z4146⟩,⟨Z956,(R u57 Z2076 57),Z3353,Z956⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1213,Z2573,Z3950⟩,⟨(R (R Z569 u28 28) u140 140),Z1584,(R u101 Z2742 101),Z4068⟩,⟨(R (R Z806 u78 78) u112 112),Z1825,(R u57 Z2927 57),(R (R Z806 u78 78) u112 112)⟩,⟨Z1000,(R Z2193 u171 171),Z3446,Z1000⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z1018,(R Z2217 u123 123),Z3505⟩,⟨(R u71 Z331 71),Z1221,(R Z2592 u122 122),Z3956⟩,⟨Z576,(R u93 Z1590 93),Z2757,Z4074⟩,⟨(R u1 Z825 1),(R Z1843 u164 164),(R u121 Z2944 121),(R u1 Z825 1)⟩⟩,⟨⟨(R u1 Z40 1),(R (R Z1097 u30 30) u150 150),(R u106 Z2253 106),Z3665⟩,⟨(R u71 Z369 71),(R u121 (R u93 Z1280 93) 121),(R Z2646 u123 123),(R Z3979 u78 78)⟩,⟨Z663,Z1641,(R u126 Z2797 126),Z4096⟩,⟨(R u26 Z879 26),(R u37 Z1906 37),Z3231,(R u26 Z879 26)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z1161 71),Z2427,Z3868⟩,⟨(R u26 Z446 26),Z1425,Z2663,Z4002⟩,⟨(R u71 Z739 71),(R u37 (R u1 Z1678 1) 37),Z2843,Z4121⟩,⟨Z917,Z2023,(R (R Z3315 u112 112) u124 124),Z917⟩⟩,⟨⟨Z184,Z1194,(R u121 Z2523 121),Z3932⟩,⟨Z523,(R u126 (R u93 Z1535 93) 126),(R Z2695 u124 124),(R Z4039 u27 27)⟩,⟨Z772,Z1773,Z2908,Z4153⟩,⟨Z969,(R u121 Z2106 121),Z3384,Z969⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1023,(R Z2222 u123 123),Z3609⟩,⟨(R u7 Z339 7),Z1226,Z2613,(R (R Z3963 u27 27) u78 78)⟩,⟨Z581,(R u93 Z1595 93),Z2769,Z4080⟩,⟨(R u65 Z853 65),Z1860,(R u60 (R u57 Z3002 57) 60),(R u65 Z853 65)⟩⟩,⟨⟨(R u65 Z63 65),Z1124,(R u37 Z2290 37),Z3691⟩,⟨(R u1 Z389 1),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2650,Z3985⟩,⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z1646,Z2811,Z4104⟩,⟨Z891,(R (R Z1931 u46 46) u166 166),(R (R Z3235 u64 64) u191 191),Z891⟩⟩,⟨⟨Z156,(R u71 Z1171 71),(R (R (R Z2458 u46 46) u64 64) u176 176),Z3902⟩,⟨(R u26 Z457 26),(R (R Z1442 u90 90) u124 124),(R u60 Z2667 60),Z4006⟩,⟨(R u71 Z746 71),(R u101 (R u65 Z1704 65) 101),Z2859,Z4125⟩,⟨(R (R Z943 u3 3) u27 27),Z2031,Z3321,(R (R Z943 u3 3) u27 27)⟩⟩,⟨⟨Z190,Z1198,Z2537,Z3941⟩,⟨Z535,Z1563,(R u37 Z2703 37),(R Z4044 u27 27)⟩,⟨Z776,Z1799,(R u57 Z2919 57),Z4161⟩,⟨(R (R Z991 u28 28) u148 148),(R u110 (R u106 Z2154 106) 110),Z3390,(R (R Z991 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1056,Z2230,Z3633⟩,⟨(R u7 Z343 7),Z1231,(R Z2619 u179 179),(R Z3968 u78 78)⟩,⟨Z595,Z1614,(R u126 Z2781 126),Z4088⟩,⟨(R u26 Z866 26),Z1868,(R u57 Z3116 57),(R u26 Z866 26)⟩⟩,⟨⟨(R u65 Z67 65),(R u7 Z1135 7),Z2385,Z3773⟩,⟨(R u65 Z415 65),Z1381,Z2654,Z3989⟩,⟨(R u7 Z713 7),Z1654,Z2824,Z4109⟩,⟨Z903,(R u37 (R u7 Z1973 7) 37),(R (R Z3259 u123 123) u125 125),Z903⟩⟩,⟨⟨(R Z162 u3 3),Z1182,(R u57 Z2490 57),Z3914⟩,⟨(R (R Z487 u78 78) u90 90),(R u93 Z1478 93),Z2679,Z4011⟩,⟨Z758,(R Z1734 u42 42),(R (R Z2880 u64 64) u184 184),Z4141⟩,⟨Z948,(R (R Z2059 u102 102) u112 112),Z3328,Z948⟩⟩,⟨⟨(R Z270 u5 5),Z1202,(R (R Z2565 u58 58) u178 178),Z3947⟩,⟨Z545,(R u93 Z1581 93),(R Z2722 u181 181),Z4065⟩,⟨Z780,Z1818,(R u57 Z2924 57),Z780⟩,⟨(R (R Z996 u28 28) u148 148),Z2170,Z3424,(R (R Z996 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u93 Z1067 93),Z2241,Z3645⟩,⟨(R u71 Z365 71),(R u121 (R u93 Z1274 93) 121),(R Z2641 u123 123),(R (R Z3973 u78 78) u112 112)⟩,⟨Z599,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u126 Z2788 126),Z4092⟩,⟨(R u26 Z873 26),(R u37 (R Z1888 u5 5) 37),(R u126 (R (R Z3206 u122 122) u125 125) 126),(R u26 Z873 26)⟩⟩,⟨⟨(R u65 Z71 65),(R u7 Z1146 7),Z2392,Z3824⟩,⟨Z436,(R Z1390 u123 123),Z2659,Z3994⟩,⟨(R u7 Z723 7),Z1659,Z2834,Z4117⟩,⟨(R Z912 u90 90),(R u101 (R u71 Z1999 71) 101),(R u126 Z3292 126),(R Z912 u90 90)⟩⟩,⟨⟨Z179,Z1187,(R u57 Z2503 57),Z3924⟩,⟨(R (R Z514 u3 3) u27 27),(R (R u93 Z1498 93) u125 125),Z2686,(R Z4035 u27 27)⟩,⟨Z765,Z1754,Z2896,(R Z4147 u112 112)⟩,⟨Z958,(R u57 Z2080 57),Z3359,Z958⟩⟩,⟨⟨(R u71 Z320 71),Z1215,Z2579,Z3952⟩,⟨(R (R Z571 u28 28) u140 140),Z1585,(R u101 Z2745 101),Z4069⟩,⟨(R (R Z808 u78 78) u112 112),Z1831,(R u57 Z2928 57),(R (R Z808 u78 78) u112 112)⟩,⟨Z1002,(R Z2194 u171 171),Z3469,Z1002⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1020,(R Z2219 u123 123),Z3506⟩,⟨(R u71 (R Z333 u69 69) 71),Z1222,(R Z2593 u122 122),Z3959⟩,⟨Z577,(R u93 Z1591 93),Z2760,Z4075⟩,⟨(R u65 Z840 65),(R Z1844 u164 164),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u65 Z840 65)⟩⟩,⟨⟨(R u1 Z43 1),(R (R Z1098 u30 30) u150 150),Z2258,Z3666⟩,⟨(R u71 Z370 71),(R (R (R (R u26 Z1309 26) u28 28) u30 30) u154 154),Z2647,Z3980⟩,⟨(R (R Z673 u30 30) u142 142),Z1642,Z2806,Z4101⟩,⟨(R u26 Z881 26),(R u37 Z1908 37),(R (R Z3232 u64 64) u191 191),(R u26 Z881 26)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1163 71),(R (R Z2430 u109 109) u112 112),Z3896⟩,⟨Z451,Z1426,(R u60 Z2664 60),Z4003⟩,⟨(R u71 Z740 71),(R u101 (R u65 Z1692 65) 101),Z2850,Z4122⟩,⟨Z921,Z2025,Z3317,Z921⟩⟩,⟨⟨Z185,Z1195,(R u121 Z2525 121),Z3938⟩,⟨Z525,(R u126 Z1541 126),(R Z2698 u124 124),(R Z4040 u27 27)⟩,⟨Z773,(R Z1787 u3 3),Z2909,Z4154⟩,⟨Z970,(R u110 (R u106 Z2144 106) 110),Z3385,Z970⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1049 u5 5) u29 29),Z2223,Z3610⟩,⟨(R u7 Z340 7),Z1227,(R Z2615 u179 179),(R Z3965 u78 78)⟩,⟨Z587,Z1597,Z2772,Z4082⟩,⟨(R u65 Z856 65),Z1865,(R u57 Z3010 57),(R u65 Z856 65)⟩⟩,⟨⟨(R u65 Z64 65),Z1126,(R u37 Z2291 37),Z3704⟩,⟨(R u1 Z395 1),(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),Z2651,Z3986⟩,⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z1647,Z2813,Z4106⟩,⟨Z894,Z1958,(R (R Z3236 u64 64) u191 191),Z894⟩⟩,⟨⟨Z157,(R u71 Z1172 71),(R (R Z2460 u64 64) u176 176),(R Z3906 u27 27)⟩,⟨(R Z462 u42 42),(R (R Z1446 u90 90) u124 124),Z2674,Z4007⟩,⟨(R u71 Z748 71),Z1712,Z2862,Z4130⟩,⟨Z944,Z2033,Z3322,Z944⟩⟩,⟨⟨Z261,Z1199,Z2541,(R Z3943 u27 27)⟩,⟨Z538,(R (R Z1574 u27 27) u29 29),(R u37 Z2710 37),(R Z4045 u27 27)⟩,⟨Z777,Z1813,(R u57 Z2920 57),Z4164⟩,⟨(R (R Z992 u28 28) u148 148),(R u110 (R u106 Z2156 106) 110),Z3412,(R (R Z992 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u93 Z1058 93),(R u60 Z2231 60),Z3635⟩,⟨(R u7 Z344 7),Z1235,(R Z2620 u179 179),(R Z3969 u78 78)⟩,⟨Z596,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2783,(R Z4089 u112 112)⟩,⟨Z868,Z1869,(R u57 Z3117 57),Z868⟩⟩,⟨⟨(R u65 Z68 65),(R u7 Z1137 7),Z2386,Z3813⟩,⟨(R u65 Z421 65),Z1384,(R u60 Z2655 60),Z3991⟩,⟨(R u7 Z714 7),Z1655,Z2830,Z4110⟩,⟨Z906,(R u37 (R u7 Z1974 7) 37),(R (R Z3260 u123 123) u125 125),Z906⟩⟩,⟨⟨(R Z163 u3 3),Z1183,(R u57 Z2493 57),Z3916⟩,⟨Z493,(R (R u93 Z1495 93) u125 125),Z2680,Z4012⟩,⟨Z761,(R Z1737 u42 42),(R (R Z2881 u64 64) u184 184),Z4142⟩,⟨Z950,(R (R Z2061 u102 102) u112 112),Z3351,Z950⟩⟩,⟨⟨Z285,Z1209,(R (R Z2566 u58 58) u178 178),Z3948⟩,⟨Z546,(R u93 Z1582 93),(R u101 Z2729 101),Z4066⟩,⟨Z790,Z1819,(R u57 Z2925 57),Z790⟩,⟨Z997,Z2188,Z3425,Z997⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1072 u69 69),(R u60 Z2242 60),Z3651⟩,⟨(R u71 Z366 71),(R u121 Z1276 121),(R Z2642 u123 123),(R Z3974 u78 78)⟩,⟨(R (R Z625 u5 5) u29 29),Z1634,(R u126 Z2790 126),Z4093⟩,⟨(R u26 Z875 26),(R u101 Z1896 101),Z3211,(R u26 Z875 26)⟩⟩,⟨⟨Z87,(R u7 Z1148 7),Z2394,Z3825⟩,⟨Z440,(R Z1391 u123 123),Z2660,Z3995⟩,⟨(R u7 Z725 7),(R u37 (R u1 Z1666 1) 37),Z2837,(R Z4118 u112 112)⟩,⟨(R Z914 u90 90),(R u101 (R u71 Z2000 71) 101),(R u126 Z3294 126),(R Z914 u90 90)⟩⟩,⟨⟨Z181,Z1189,Z2511,(R Z3926 u112 112)⟩,⟨(R (R Z519 u3 3) u27 27),(R (R u93 Z1499 93) u125 125),Z2689,(R Z4036 u27 27)⟩,⟨Z768,(R u106 Z1758 106),Z2903,(R Z4148 u112 112)⟩,⟨Z961,(R Z2086 u42 42),Z3372,Z961⟩⟩,⟨⟨(R u71 Z321 71),Z1217,(R Z2588 u122 122),(R Z3953 u112 112)⟩,⟨(R (R Z572 u28 28) u140 140),Z1586,(R Z2748 u125 125),Z4071⟩,⟨Z811,Z1836,(R (R (R u57 Z2929 57) u58 58) u185 185),Z811⟩,⟨Z1004,(R Z2195 u171 171),Z3471,Z1004⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2468860 ok2468860)
