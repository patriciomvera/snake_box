import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s1792781 : Store4 := (node (node (node (node (node (lf 1161964988953313284) (lf 33538661720085) (lf 53332220182560) (lf 12214255623)) (node (lf 1243006692703223812) (lf 12953575607) (lf 7315742819) (lf 105565196386356)) (node (lf 53328528793625) (lf 8560262138234951729288) (lf 137455464104146) (lf 139654889193596)) (node (lf 128104447402149) (lf 9076798002144061571270) (lf 3162371) (lf 128104447402149))) (node (node (lf 40134926016521) (lf 531458844581576742) (lf 59930162274341) (lf 13892780056)) (node (lf 84023517546408279781031942) (lf 1581121) (lf 139104127639781) (lf 126456051843126)) (node (lf 106113677861009) (lf 15906513101) (lf 16577781943) (lf 106113677861009)) (node (lf 15772000427) (lf 15101272279) (lf 3178773) (lf 15772000427))) (node (node (lf 647215) (lf 106115288719541) (lf 4353927054535982596134) (lf 14362574934)) (node (lf 119307280507017) (lf 9445602264933327044768) (lf 13503584176538449985582) (lf 14362001475)) (node (lf 1315106069458231300) (lf 53331750395921) (lf 2072701) (lf 1315106069458231300)) (node (lf 7449600047) (lf 14698569883) (lf 3326269) (lf 7449600047))) (node (node (lf 10805715085) (lf 16778772634) (lf 7047274537) (lf 138549740404776)) (node (lf 6375612447) (lf 56630687899719) (lf 1007735) (lf 16913129596)) (node (lf 10846928735012546469894) (lf 1777875) (lf 572022031244836926) (lf 10846928735012546469894)) (node (lf 11879702697) (lf 53332690001951) (lf 3318163) (lf 11879702697)))) (node (node (node (lf 4630683653) (lf 32988905898004) (lf 7181492323) (lf 14362001415)) (node (lf 12147990677) (lf 106115691372719) (lf 16040960235) (lf 13893009460)) (node (lf 53330676293657) (lf 876623) (lf 974935) (lf 53330676293657)) (node (lf 97318121808009) (lf 9076798002144061472918) (lf 3252619) (lf 97318121808009))) (node (node (lf 92919001391241) (lf 105015777091735) (lf 486445941139210276) (lf 126454038577176)) (node (lf 118209782210711) (lf 35738221944865) (lf 15906676941) (lf 109964048269376)) (node (lf 1368229) (lf 15906480269) (lf 8389615723) (lf 1368229)) (node (lf 1925291) (lf 119311441666201) (lf 3227927) (lf 1925291))) (node (node (lf 1695889) (lf 106115288719513) (lf 131407143297191) (lf 16912711804)) (node (lf 7969822186296669536392) (lf 680003) (lf 17114718383) (lf 13893173320)) (node (lf 12148121765) (lf 15101206729) (lf 8389607484) (lf 12148121765)) (node (lf 16040452263) (lf 1794205) (lf 3178821) (lf 16040452263))) (node (node (lf 14026940553) (lf 173727132655668) (lf 7047028777) (lf 12886310976)) (node (lf 10805829787) (lf 127008023060679) (lf 1007699) (lf 126458199326806)) (node (lf 15503532199) (lf 1777813) (lf 9445881521099733975230) (lf 15503532199)) (node (lf 11879686313) (lf 140202833862875) (lf 3309933) (lf 11879686313)))) (node (node (node (lf 319495) (lf 101167217803412) (lf 1876195) (lf 92369177608216)) (node (lf 47830433718291) (lf 12819292335) (lf 1941613) (lf 126455917625396)) (node (lf 88521357631641) (lf 1794255) (lf 8523800631) (lf 88521357631641)) (node (lf 6789194545579406164104) (lf 6510288983) (lf 3227913) (lf 6789194545579406164104))) (node (node (lf 95118293082253) (lf 135802505322647) (lf 1062975421309026468) (lf 1409180)) (node (lf 1253401) (lf 35738154827808) (lf 15906480301) (lf 123158187999296)) (node (lf 1859755) (lf 778319) (lf 17114833147) (lf 1859755)) (node (lf 1062946280693907596) (lf 123709622395033) (lf 3309861) (lf 1062946280693907596))) (node (node (lf 113261375897744) (lf 101716973658265) (lf 9076843046387410583718) (lf 100066832859176)) (node (lf 14698127515) (lf 55530236715013) (lf 17248919785) (lf 139651399532616)) (node (lf 125905692598437) (lf 1728595) (lf 2089087) (lf 125905692598437)) (node (lf 35737416622121) (lf 2072781) (lf 3342663) (lf 35737416622121))) (node (node (lf 1543675923) (lf 69823350956087) (lf 15638257833) (lf 1695916)) (node (lf 12819095707) (lf 1646665) (lf 679987) (lf 126458870415456)) (node (lf 15503646887) (lf 47834326425623) (lf 17249067261) (lf 15503646887)) (node (lf 106114751733905) (lf 140202699579551) (lf 3309935) (lf 106114751733905)))) (node (node (node (lf 40133852209157) (lf 34638307680279) (lf 1876069) (lf 105563317338136)) (node (lf 47832446984211) (lf 17114325151) (lf 1639378441399517260) (lf 12214460470)) (node (lf 88521223381137) (lf 7315529805) (lf 17114783975) (lf 88521223381137)) (node (lf 8560118009301034123400) (lf 6510288969) (lf 3244303) (lf 8560118009301034123400))) (node (node (lf 112161730035853) (lf 1107989974287310998) (lf 61029808365639) (lf 1278019)) (node (lf 396334361072533512) (lf 869299194036617376) (lf 1957999) (lf 139650862661696)) (node (lf 55528894308389) (lf 1827023) (lf 17114816731) (lf 55528894308389)) (node (lf 4228259887) (lf 1794259) (lf 3326247) (lf 4228259887))) (node (node (lf 5435957257) (lf 864792845361676440) (lf 7047274597) (lf 13892911144)) (node (lf 10537361557) (lf 15369576645) (lf 1071986469257216176) (lf 15301640271)) (node (lf 30239724216359) (lf 12470404365078690807826) (lf 572024230805094494) (lf 30239724216359)) (node (lf 97318524526761) (lf 1826911) (lf 3293515) (lf 97318524526761))) (node (node (lf 5570224147) (lf 69823216672799) (lf 128108474212521) (lf 15436447846)) (node (lf 14966841503) (lf 3837319124235667931144) (lf 2023635) (lf 138553766936676)) (node (lf 468396903785332744) (lf 4353827965996922093590) (lf 17249050849) (lf 468396903785332744)) (node (lf 3691421747) (lf 53332689952801) (lf 3219847) (lf 3691421747))))) (node (node (node (node (lf 1409359877) (lf 32988906012708) (lf 9445746397715736690848) (lf 12885426183)) (node (lf 99516339658901) (lf 12953575599) (lf 8255283307) (lf 12080144436)) (node (lf 53330676293663) (lf 8560262142083443769480) (lf 2023543) (lf 53330676293663)) (node (lf 101716705222823) (lf 8191327264458147414166) (lf 3187075) (lf 101716705222823))) (node (node (lf 40134926082057) (lf 531458844581576726) (lf 486445941139456068) (lf 117657945423896)) (node (lf 100615985504407) (lf 35738356260913) (lf 130307900350637) (lf 138550679928886)) (node (lf 123708011454617) (lf 1679557) (lf 16577650871) (lf 123708011454617)) (node (lf 15772000427) (lf 14564384969) (lf 3195157) (lf 15772000427))) (node (node (lf 9961593105864873607174) (lf 101717107974313) (lf 4353900032388126785574) (lf 15033663584)) (node (lf 6789122479188201341064) (lf 1153027619828400288) (lf 16040943847) (lf 16912449603)) (node (lf 11611218085) (lf 53331750363153) (lf 68727732019261) (lf 11611218085)) (node (lf 12819243183) (lf 16846119067) (lf 3244351) (lf 12819243183))) (node (node (lf 11879456909) (lf 16778608794) (lf 57731273269289) (lf 139649252048936)) (node (lf 4228112407) (lf 98530627489893313900199942) (lf 974947) (lf 17046683727)) (node (lf 10847144907794660253702) (lf 1728709) (lf 140204578693311) (lf 10847144907794660253702)) (node (lf 12953460911) (lf 69825498701855) (lf 3342691) (lf 12953460911)))) (node (node (node (lf 4630814725) (lf 101716973625493) (lf 13060772241828668530754) (lf 16912449543)) (node (lf 98966516727957) (lf 106115691372703) (lf 15906726059) (lf 117659824472116)) (node (lf 53330676293649) (lf 12175328519692063703106) (lf 974903) (lf 53330676293649)) (node (lf 128104984289445) (lf 9076798001593970114710) (lf 3293443) (lf 128104984289445))) (node (node (lf 110511187435657) (lf 135802505339063) (lf 1062977070778040516) (lf 138548666662936)) (node (lf 100066162573463) (lf 35738289143856) (lf 15906676909) (lf 12885549120)) (node (lf 1400997) (lf 1695823) (lf 8389615707) (lf 1400997)) (node (lf 130303739076749) (lf 15101272265) (lf 3277079) (lf 130303739076749))) (node (node (lf 1433759) (lf 101717107875993) (lf 9076870068535266394310) (lf 17046929534)) (node (lf 7969822190145161576584) (lf 811075) (lf 140203773485287) (lf 117661166649416)) (node (lf 15369347237) (lf 14027399313) (lf 68727664902204) (lf 15369347237)) (node (lf 16040583343) (lf 1843405) (lf 3342661) (lf 16040583343))) (node (node (lf 11879587985) (lf 1564735) (lf 15638257893) (lf 1409091)) (node (lf 10805829783) (lf 117661570236615) (lf 1007667) (lf 138552827412566)) (node (lf 100617059377319) (lf 1613973) (lf 9445881521099197104318) (lf 100617059377319)) (node (lf 106114751766673) (lf 140202833862871) (lf 3211631) (lf 106114751766673)))) (node (node (node (lf 581639) (lf 12148048020) (lf 15772475619) (lf 11543969816)) (node (lf 30238650343447) (lf 12819292319) (lf 68726792478821) (lf 138550545711156)) (node (lf 106113677910173) (lf 1925327) (lf 7986798679) (lf 106113677910173)) (node (lf 8560118009301034123428) (lf 53332287348761) (lf 3326217) (lf 8560118009301034123428))) (node (node (lf 112711552966797) (lf 135801968320663) (lf 1062977070777794724) (lf 12080873524)) (node (lf 396334361072549908) (lf 106115691389089) (lf 139104127590605) (lf 125357211287616)) (node (lf 124256223805604) (lf 909391) (lf 16980599019) (lf 124256223805604)) (node (lf 1062944631225090188) (lf 1008925627905540248) (lf 3211559) (lf 1062944631225090188))) (node (node (lf 1187857) (lf 106115288604825) (lf 9076870068535266164902) (lf 105564391079976)) (node (lf 119857371906203) (lf 11953832472922519257092) (lf 17248886961) (lf 14362001487)) (node (lf 125906229469349) (lf 6107619411) (lf 69827243663455) (lf 125906229469349)) (node (lf 35737416572945) (lf 1679517) (lf 3162443) (lf 35737416572945))) (node (node (lf 3422724115) (lf 69823350956079) (lf 128108608430249) (lf 14362706006)) (node (lf 14966579355) (lf 40136939708425) (lf 549504032302579762) (lf 138553498501216)) (node (lf 1384489) (lf 52232641372183) (lf 141304359002305) (lf 1384489)) (node (lf 12953460905) (lf 8265145767599913156766) (lf 3342703) (lf 12953460905)))) (node (node (node (lf 40134925950981) (lf 30239992635415) (lf 59930162520133) (lf 10201096216)) (node (lf 47832447049751) (lf 140200551833775) (lf 15906726117) (lf 13893025846)) (node (lf 106113677893785) (lf 7315497029) (lf 17114783959) (lf 106113677893785)) (node (lf 8560118009301034107016) (lf 53332287234073) (lf 3260687) (lf 8560118009301034107016))) (node (node (lf 253969) (lf 1107986675685179542) (lf 61029808365607) (lf 13423050824)) (node (lf 88520954929289) (lf 1153027620231119024) (lf 69826438324327) (lf 13422362691)) (node (lf 55528088969221) (lf 1958095) (lf 2089211) (lf 55528088969221)) (node (lf 7449485359) (lf 2056411) (lf 3178801) (lf 7449485359))) (node (node (lf 3288604689) (lf 16845889691) (lf 57731273498697) (lf 117659019165736)) (node (lf 720662262378037388) (lf 15369609413) (lf 1153052362329948336) (lf 15302516836)) (node (lf 56628003282983) (lf 1761491) (lf 572024230805094462) (lf 56628003282983)) (node (lf 106114751783085) (lf 53332690034775) (lf 3342667) (lf 106114751783085))) (node (node (lf 1220629) (lf 11732417495893667069982) (lf 15638012073) (lf 16912842876)) (node (lf 8191210140627843104918) (lf 3837319128084159971336) (lf 2056419) (lf 139653278580836)) (node (lf 468400752277372936) (lf 4353854988144777674774) (lf 17249050817) (lf 468400752277372936)) (node (lf 3557187603) (lf 53332622901328) (lf 1277959) (lf 3557187603))))) (node (node (node (node (lf 2483101701) (lf 32988906012692) (lf 1859683) (lf 647175)) (node (lf 10537345173) (lf 12953575583) (lf 7449960547) (lf 109963242962996)) (node (lf 35736342700049) (lf 647245) (lf 1040503) (lf 35736342700049)) (node (lf 97318121824393) (lf 9076798002144061571222) (lf 3195139) (lf 97318121824393))) (node (node (lf 79791760533807327459983364) (lf 531454995955236886) (lf 486445941139456036) (lf 123155503644696)) (node (lf 118208171548823) (lf 35738356260897) (lf 139104127639725) (lf 139650191573046)) (node (lf 123708011454609) (lf 1941709) (lf 2056315) (lf 123708011454609)) (node (lf 1433771) (lf 14564384921) (lf 3326229) (lf 1433771))) (node (node (lf 1302673) (lf 101717107974297) (lf 4353927054535982366758) (lf 15302099044)) (node (lf 7969714099905612644488) (lf 565315) (lf 17114718443) (lf 17046683715)) (node (lf 12148088997) (lf 12396576851988690042896) (lf 8389607532) (lf 12148088997)) (node (lf 12819226795) (lf 1843419) (lf 3277119) (lf 12819226795))) (node (node (lf 10805715081) (lf 137451705548954) (lf 7047258185) (lf 12081004596)) (node (lf 6375596055) (lf 98531217785703672605851654) (lf 974899) (lf 17047347326)) (node (lf 11745435815) (lf 1728661) (lf 9445881521099734106334) (lf 11745435815)) (node (lf 106114751766697) (lf 69825364451415) (lf 3178861) (lf 106114751766697)))) (node (node (node (lf 73735) (lf 12349513892) (lf 15504023779) (lf 17046683655)) (node (lf 1237015) (lf 140200686117047) (lf 15772442795) (lf 123157382692916)) (node (lf 10625612834976808763408) (lf 1695949) (lf 8523800679) (lf 10625612834976808763408)) (node (lf 128105521160357) (lf 1777753) (lf 3326211) (lf 128105521160357))) (node (node (lf 110512261243017) (lf 135802102669479) (lf 1062977070778040484) (lf 139648178307096)) (node (lf 117658348617879) (lf 35738289143840) (lf 16980484301) (lf 13893107776)) (node (lf 1859749) (lf 663631) (lf 8523833451) (lf 1859749)) (node (lf 792728653582860428) (lf 15101272217) (lf 3178785) (lf 792728653582860428))) (node (node (lf 1695903) (lf 106115288703145) (lf 9076870068535266394278) (lf 11544100904)) (node (lf 7969822190145161560200) (lf 1613893) (lf 9372022478413690945710) (lf 123158724870216)) (node (lf 15369412773) (lf 15101206673) (lf 8389492796) (lf 15369412773)) (node (lf 8781505959783715651750) (lf 2072801) (lf 3211591) (lf 8781505959783715651750))) (node (node (lf 14027071633) (lf 35738356211759) (lf 128108608659657) (lf 13423181896)) (node (lf 12819112095) (lf 126457663258823) (lf 811091) (lf 139652339056726)) (node (lf 127005338443943) (lf 118761350267028) (lf 9445881518900173848766) (lf 127005338443943)) (node (lf 12953460909) (lf 140202833862815) (lf 3244399) (lf 12953460909)))) (node (node (node (lf 1122313) (lf 101167217803412) (lf 1892579) (lf 98966247473176)) (node (lf 47830836387863) (lf 17114325175) (lf 68726792429645) (lf 139650057355316)) (node (lf 106113677910169) (lf 128657491869900) (lf 7986798647) (lf 106113677910169)) (node (lf 8560081976655523119240) (lf 5973401673) (lf 3162383) (lf 8560081976655523119240))) (node (node (lf 112160656195725) (lf 855785096552431766) (lf 1892455) (lf 12215091254)) (node (lf 396330512580509704) (lf 141300197744825) (lf 139104127590573) (lf 126456722931776)) (node (lf 1351717) (lf 1712335) (lf 2072827) (lf 1351717)) (node (lf 1062946280693858444) (lf 1794139) (lf 3227943) (lf 1062946280693858444))) (node (node (lf 2214731785) (lf 833265998702641304) (lf 9076870067985174806694) (lf 11274838056)) (node (lf 10805813403) (lf 11953940561512599404548) (lf 1153052362330144976) (lf 14362992726)) (node (lf 125906229502117) (lf 5839151123) (lf 69827243663423) (lf 125906229502117)) (node (lf 1369121227842846736) (lf 2072733) (lf 3195211) (lf 1369121227842846736))) (node (node (lf 5570207763) (lf 69823350956063) (lf 15638241481) (lf 15033794656)) (node (lf 12819095703) (lf 44535120453641) (lf 2056439) (lf 139653010145376)) (node (lf 26940786663461) (lf 4353854988144777773126) (lf 17249067233) (lf 26940786663461)) (node (lf 11879653521) (lf 9371954918371161129118) (lf 3252619) (lf 11879653521)))) (node (node (node (lf 22541666230281) (lf 34638307581975) (lf 59930162520101) (lf 109961363914776)) (node (lf 84022336846697872777953286) (lf 140200551833759) (lf 16980484331) (lf 117659958689846)) (node (lf 106113677893777) (lf 14027432133) (lf 17114783927) (lf 106113677893777)) (node (lf 11745468587) (lf 6510288921) (lf 3293455) (lf 11745468587))) (node (node (lf 647185) (lf 9076653869361651826838) (lf 61029808136231) (lf 1278031)) (node (lf 119307817394327) (lf 1153027620231119008) (lf 69826438291503) (lf 647235)) (node (lf 55528894275589) (lf 1712209) (lf 2056427) (lf 55528894275589)) (node (lf 4228243495) (lf 1794203) (lf 3244337) (lf 4228243495))) (node (node (lf 5436088337) (lf 12752076954) (lf 57731273498665) (lf 123156577386536)) (node (lf 2214846487) (lf 125358017413317) (lf 1153052362061512880) (lf 15436734566)) (node (lf 56628540153895) (lf 1794259) (lf 572024230804963390) (lf 56628540153895)) (node (lf 11879702701) (lf 69825498701915) (lf 3342673) (lf 11879702701))) (node (node (lf 29138736029715) (lf 11732696719620923834398) (lf 1925227) (lf 17047060606)) (node (lf 1318945) (lf 3837319128084159954952) (lf 2056403) (lf 138553901154406)) (node (lf 468400752277356552) (lf 122610110881991) (lf 17248821441) (lf 468400752277356552)) (node (lf 3691405331) (lf 53332622901280) (lf 1409031) (lf 3691405331))))) (node (node (node (node (lf 2483200005) (lf 29140413874196) (lf 6913040483) (lf 1695751)) (node (lf 12147957909) (lf 17114341567) (lf 8255299691) (lf 12080242740)) (node (lf 53328528744465) (lf 745551) (lf 974951) (lf 53328528744465)) (node (lf 128105521160359) (lf 9076770979996205891734) (lf 3227907) (lf 128105521160359))) (node (node (lf 79791760605864921497911300) (lf 531458844581478422) (lf 468429893160960036) (lf 125354526933016)) (node (lf 118209782161559) (lf 35738356162593) (lf 16980484325) (lf 12885450816)) (node (lf 8264866511433774596240) (lf 1679501) (lf 8523849851) (lf 8264866511433774596240)) (node (lf 15772016811) (lf 123709622509721) (lf 3211543) (lf 15772016811))) (node (node (lf 1433745) (lf 106115288719529) (lf 128108608413863) (lf 15436316774)) (node (lf 7969822190145161576596) (lf 581699) (lf 17114718439) (lf 13422420040)) (node (lf 15369314469) (lf 14027432137) (lf 68727664902204) (lf 15369314469)) (node (lf 12819226791) (lf 2072795) (lf 3350935) (lf 12819226791))) (node (node (lf 11879456905) (lf 68723839311925) (lf 7047258153) (lf 12215222326)) (node (lf 6375858207) (lf 98531217821735768159698950) (lf 1007715) (lf 123159664394326)) (node (lf 12282306727) (lf 14161584277) (lf 9445881521099734106302) (lf 12282306727)) (node (lf 97318390276241) (lf 69825364418591) (lf 3244397) (lf 97318390276241)))) (node (node (node (lf 188423) (lf 12349513876) (lf 15772459235) (lf 10470227992)) (node (lf 30238247673875) (lf 140200686117039) (lf 9224444023324234498218) (lf 125356405981236)) (node (lf 10625756967207516225552) (lf 1925325) (lf 8523800663) (lf 10625756967207516225552)) (node (lf 128105521225897) (lf 53332287348809) (lf 3350935) (lf 128105521225897))) (node (node (lf 109961364504713) (lf 105015642742935) (lf 1044961022799544484) (lf 11275567144)) (node (lf 117659959279767) (lf 35738289045536) (lf 16980484269) (lf 117660629778496)) (node (lf 1400999) (lf 647239) (lf 8523833435) (lf 1400999)) (node (lf 1062946280693907620) (lf 14564270233) (lf 3178789) (lf 1062946280693907620))) (node (node (lf 1695919) (lf 106115288703129) (lf 8781695141208057757862) (lf 98967321215016)) (node (lf 10671595675) (lf 55530505183301) (lf 16040960233) (lf 138551887888456)) (node (lf 99517413531813) (lf 8265082710607389065360) (lf 140754468946156) (lf 99517413531813)) (node (lf 1450033) (lf 1843357) (lf 3227975) (lf 1450033))) (node (node (lf 7674638256168252833928) (lf 35738356211743) (lf 15638257865) (lf 1409103)) (node (lf 10671579287) (lf 126458200178887) (lf 811059) (lf 125359358771296)) (node (lf 127005875314855) (lf 1761367) (lf 9408965512754617893054) (lf 127005875314855)) (node (lf 11879686289) (lf 140202699612375) (lf 3285391) (lf 11879686289)))) (node (node (node (lf 22541666164741) (lf 1499191) (lf 1925347) (lf 100065759117336)) (node (lf 47832447000599) (lf 17114325167) (lf 1639370194860933196) (lf 105565330604086)) (node (lf 123708011454623) (lf 1679437) (lf 7986667575) (lf 123708011454623)) (node (lf 8560118005452542083208) (lf 5973401625) (lf 3211535) (lf 8560118005452542083208))) (node (node (lf 112161729937549) (lf 1107989974287311014) (lf 61029942616135) (lf 12886179904)) (node (lf 396334361072549896) (lf 141300197744817) (lf 130307497500845) (lf 138551351017536)) (node (lf 29139809902597) (lf 1695943) (lf 17114816747) (lf 29139809902597)) (node (lf 3288719399) (lf 1827035) (lf 3309863) (lf 3288719399))) (node (node (lf 3288473609) (lf 864792845495894168) (lf 1908841) (lf 11274936360)) (node (lf 86322065875085) (lf 13758963909) (lf 1153052362330144944) (lf 15034081376)) (node (lf 1368103) (lf 6107586579) (lf 69826438225983) (lf 1368103)) (node (lf 1369129474381430800) (lf 1135030266031079580) (lf 3244363) (lf 1369129474381430800))) (node (node (lf 3422740499) (lf 69823216672815) (lf 15638241449) (lf 15302230116)) (node (lf 14966579351) (lf 3837319128084159971396) (lf 2023651) (lf 126459138850916)) (node (lf 468400752277372964) (lf 4353854988144777773078) (lf 17249067201) (lf 468400752277372964)) (node (lf 12953460881) (lf 1843297) (lf 3187075) (lf 12953460881)))) (node (node (node (lf 40133852274697) (lf 279253416822489110) (lf 59930430971941) (lf 10201194520)) (node (lf 84023517438318590189256710) (lf 9371810785588483047582) (lf 15906726061) (lf 125356540198966)) (node (lf 123708011454621) (lf 1712333) (lf 16577781975) (lf 123708011454621)) (node (lf 1417387) (lf 5973286937) (lf 3326223) (lf 1417387))) (node (node (lf 647199) (lf 1107989974220062870) (lf 4353927054535982596166) (lf 1695900)) (node (lf 101715094462601) (lf 1153027620231053472) (lf 13503516619794991923246) (lf 1695811)) (node (lf 1315079681179164676) (lf 53331750395977) (lf 2056411) (lf 1315079681179164676)) (node (lf 7449468967) (lf 14967070875) (lf 3326257) (lf 7449468967))) (node (node (lf 5436219409) (lf 16778772650) (lf 7047274569) (lf 126455112319016)) (node (lf 4228128799) (lf 1630279) (lf 1153051262549885104) (lf 16912449615)) (node (lf 56628540203047) (lf 14698602707) (lf 572024230268092478) (lf 56628540203047)) (node (lf 106114751783081) (lf 69825498701911) (lf 3342675) (lf 106114751783081))) (node (node (lf 29138736029701) (lf 11732696719070564040734) (lf 7449976939) (lf 100067638165556)) (node (lf 35736342749209) (lf 8560262142083443769540) (lf 1859795) (lf 139653412798566)) (node (lf 92919941079177) (lf 122609976533143) (lf 1157564759124213952) (lf 92919941079177)) (node (lf 1482805) (lf 436900846807679008) (lf 12080021511) (lf 1482805))))))
set_option maxRecDepth 524288 in
private def p1792781 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x161c2d785d3092a05022e3c1b1093e0c522d6c5770b590bbe19b82ee85d70cdc17542ed866e0bb2173c32f05cd0b9619782e485c70cbc17142e7858e0b9a172c2c705c90b8e16382e28b1b171c2c645c18b8e17022dfc5c70b7d16e62e385b88b4b171c2d245938b8e164a185c5e10615010e2f080428003178400045b58bea16d22d4c5f50b51168e2fa85ce8b3b17e43c745858bf216122ccc5f90b4516562fb85948817178c20543598bbe0d62185c5d90615010e2ce80428b2b1654021458b8b32010a000c58b000116362c680008ef3092c3bc47fd8ff61ff23edc00f0fb51c1e28b87068bab0ccc2ea479f88b21e7a0b0c01102c10276007809c82c700440b1435985920d62205c2cb0815130619984c0868b0cb41a244bf866612fa16ac2c505a90b4e16282d2804f00340134025801a0092173c01305cd0b9600982e485c7004c17140a1801e028204fc00f013d20a614a8828869f0cd41a743f586720fd21f9c33907e5133619d84cc8f5b03643d6482f89c21522416c51f05d2112a415c09706ed1f7617487dc8b37166c021479d80021e742d348298a3a209e29d856e904b07ec411c1370b0d17162e2827a8b0b1614000482182ba05e240fc2cb09e5070e1ec856e80d701ac0e1481d882204ca40dc4fb089907be277842483bb07bc0ee8050901714f412f45d5861612fc2ea85f90bd51e0e03d880a80df19a412482170a46029c3c1403980de0c9c01c48198a4602a411c4817864a0c9c0d84815814e0e0a409c53d0346097a408c5270a89200e30881390c4d122e29e848b04bd16b62d688028e5b0a1c2b543e787ce0f9439f45ad8a760a1c39681e2886710cc021410d80860434219c5950bee16b21c4c4ab02a210ca1c1c38309f20e222f7c51f05d20e2213ec27d0b8b1714021459b8bde166a407c21d06f120361b98442901704d438a45d78a0a175a404c1390ced201e0fc871c87770eec1de82608d3b1424285869c900b07e41104803850e0afa400c46f098e13723ffc1f90e351de611c823701461de23fec4dd09be0c94244831487730ee41db83808f9314143e4474f811a0dda18fc323063e0bfa11ec26b011a08f22b6c28b051201420f8c1f10e9d0a6e14d829d00a101be014806e8ad715b427a856a8ff70cec19a84dc8ff31e5c10147f78a4e15223fac40d0fd11fce04683d907091fc63cb820487b70d4c1ed83748fdf149c2ae45818bee160400047ed84d608823f5c02d033116462fa85908fd31464263844a8ea3091c3a847e7870e0e241af83f48fcb099c35c45db8bb60c2a3f1c1f904491f861a182fa8ea708ec11c81c70ea51f7e27f84548fbb00b418047db8126023c2c447d982721c5239ec1670e791f5e04b851704451f56170844283b707ac0ed80508b2f165c02147d3880e10fa3e8c087041d1f3e044820e8f9b05bc11b47cb82aa084a352c46b0859175e28586a48ba7175c1854499861612642e947c98a0e1bfa3e3c0bb03211f1623d84de8f87059c11b47c185b610c23dfc15d08851ef6011839f01691c7628a871c8f77003c00882248f73143c3dbc5270f091ed622e815d02ed1ece12f825d0a7e03bc06947b182ba118c0bc47af850209823d6c3bd01a51eae09081f104a60b0213fc04304fe17162cd85ef0b89168600080810b0217dc2d047a9881a0b64236842e8f4f02941c247a586be0e023d1c1e100a11e8624d840f08551da6298876883c707dc0f180508f3f101c212479d8bf216123cdc5270a8d158602b8055055d157e2b084e10abd1e6627284eb0ab91e5e27585488f2b1e3402880cf052609823c6c19d0f191e4e16c842a8e7315cc39c4791882210b23c7c5d506151e36148825e8e1f053c1064297852e1c3a3c5c19f04c51e2629a853b0e011e1e06782930ec91d5e14187568f0b0f7c2ae47838cce1dec3344781852a08e23bfc16b052208d23bec3af010a03123bdc28104711de60b580508eef099c3154775833e06ba3b9c2670cf51dc60a381968edf0524109476d8a0e142432f82e90cb51dae0a4820c8ed3131c2b342658a7609923b3c2e90a3e0e1a3b2c2390ec713d4130476185b210ba3afc14303b205940ca475d82ce08ea3adc28d0a3a159a3acc40708b2109a194c1ad035e0ca401a4757850a01423a8c16b0ea11d560b382348387070c3a9c0ed00a11d4614482348e9f077c028474d828a08323a5c12301891d2628d83848e8f11ec0f481948e8b07a40f986688e87093c12886528e8303cc069473f80860c2c2cb85f90ba91cf611b823b01ea02b239dc35b059a0db239cc5310a9d1cde1ad8386815703bc055473587be0ff2399c35b07011cc6041872f829a084a396c0cf04c11cae04482128e53051410947278a2a110427782248b3f17442c7c0430b1e167a392c2670a911c8e0cf825e8e43067c099471f83da0afa2a5c4910a951c760ae82208e131454384471b8272080a38cc3c507960c522f2c1090559160e041820e8933160c2f284988b13000402185850bf2165a2c3c0010b12161a38bc1f904091c560fc82068e27000418585870bea175a0cdc1990252066a388c34d03ea1372387c29900a11c3602181d50b2a17dc2dd470b88e205bc0cc470982ba110427782208e0f026c1f0826f0e0b0ddc27882228d971c141c883990d951c1637383950d991c0e1c8839d0c45) (ReplayFast.packedGroup 6 0x171e0d884b10b8d25760a4872a92b712dc18a40d981b20db2475c3250a9d1f8601087e08aaf118c0ae82e10a2e0e5438e8443088a13b42ab83748f1724e405a88eb0b2d0346068853f0f15178e0a4866689af0a1c2f1432189ba0c8426b49598352254a4abc55d038215624aac0430be1069e14181a6929f1a6c4a789550cce07b424f81a3036200c42ef4955929e011c34d853d0eae069e0d3825e92a714f41314951893610b24a7c3d30792215a4a6c53f01a209824a5c1390281252608483fc8143166c2d580a091a7099c4694947892a15324a2c09705cd250e3cc871c8e4310540a18720928307e428a815d044924fe258849f10ed24f60d1849f0986123a44dc79305b20ebc44d493b84a600a406145e1903e178249cc01d11cd241600f8938812b105c04a48e3866e0cec22745e186621782431c8631209003600688e292730e6c3f04713858a1c4a429c33110a524a628789288e0b145c38248e580222392048c00f01210f9e19883e690db0e74436484d8662213245ec5131179248612389208b030b142c048a38592228a446c63d111902a629180a8923315dc48c48f58a3623d2352c40d0d4920f6009883c91f311bc47c483b882620ea49bc6710629243e29e890e91c7007400b88e2890f13cc2208487098124d616c836c92670b4409e842692631b9418a48bd917a0de2497c4f7085924b61408236909f148c489406780ce00bc0cb429182d60a4411b445b88b6213a495c343021610023eac45b080e1f52389c2cf05a21c4a494c3df0f0a13a41ba40f5847603d411b49278a4e1562492c53b052a159a491c36d06460b72132c91304c92246448837892430a043e1491f8a1a09cc25e855a923b044c15c491b85020aea48cc28f0992159a437c51110de165c48bc3e30ab9245619d83390ac9122624484cc922703bc056401980fe006405c49118826130c22a40678326019c0cb463f8c7e0c52487c5350a7e21da0e2c1c5038e04ca1afc5390a360d7a486c13903f601f4103490b8a52124c2a3490987ba0ff22e4c0a70a460e9439b45818b0217241694907819a03ac0644905837210041fe805f01ce162a481c1bb036e11023b4c5710a321da2480c4ef0e3523fe10188fd89de109a47dc13903a9044e08e811291f3130c209882c91ef07cc1268192889b130c209844c8227044c02847f588d61fd247ac3eb0aea159207cc4c70a32159407c856680b3016402a83fe91e722441ba48f185c20dd2477c1f9040523b6136826f0e1923ae03f807d0b0923a6170837a91cf041c05b48e582b21622471c8a10b2d238627883789117222c05b48df84e21444402417583f205d415548dd89f20db246dc52b0a9105d611081750405236613580fd0571235e15582b1115e09b4085873e91ab074c08582b091a70824101807f0bed23462cb858b0b0a17dc03e820483df07bc1014429827210a2467c07b041120961048825040908f6156823d016d2336038809c919716a404e48c989ce1512463c0090b4123162908171047d230e09a821290330e0c3f380f9103123061708444917f14b4297873e917b13b421f48bb8826140222ec13908b922e61bb84e90f0922de16f837a916b0b8421f48b38b1a172a3dfc2e10f7d22c61d7836c915f09bc456c103055922ae2c285cd05c522a609e8206914f144445347a383ea1e8a453c1f904e2088a2cfc441087e056c2cf82e2914b13ac2ad48a386a60d543894095835204ca048c09501221622450c1fd0b091efe23187bf09de1c723dfc5150f7d227e0438212913b0fac399489b89fe0db244cc527112f09c4288855c912b143c1ef8558890b12142794893837e06ec0bb489189da110a447c4c50a6e1592446c5fb0c721cfa445c21d02f522260e88273055517a603c84f28617125c18585e8910f074c08282b0910b040404980b69107008c17d4881865a0cc41fd46018f7618021afc35f0a0121fe2ca85bb03ad21f6082858a90f710442184879837e05ea43bc6e1062921d603d884a909312bc4244873895e129c33b487182120ac2437c27904ee165a436c10110d7038c0594867803a219a002c177000a05ea434c241041d219e08280b890cb0424431c32d06620ffa157c1d3020a0aba3cec79d014110ce06f80e10ab9043e219810e90c30ccc1988558903f0b2440f485f8cb20c5242ec6ad062902a6054838690b709cc13a858a88bb101c22e842490b31a2418a48578d360c52054c0a907ea0e0242ac2cd084d214e1a1833f10991e16287878485cb162c2d182e490a314540ae845d109f101c221484d87ba0f8c39f484b803a041c05c47df8fbe0e2a424c671095a0c52423c0430be212fa422c2df0705210e27f838090831014279483f87b215a241ec32f0b3e0b9a41dc5190996112a41cc0ef015d076e14082490572076c0518834906f079412982b8906b08e427a87229017067c405831490671b5c1ce86208f6f1edc36b48318d920e6436b47038c5a0e7437a46258e061b9c1cb86248f6f0e4436a461d8c3a18941cf86cc8c3b0e741cc861c8f5f0e0c1c2851f05d91e3e207850084cb0a5413245f981a214fc3d745f783f6161a2fac2950bc714ec12f45e187ba1c4a2efc75700a2033c12e45d9877a14fc13145cf8c5e04e4322445383f2088a227c44f09ee114a2d7c26b050e1edc37241418b02)) (q (ReplayFast.packedGroup 6 0x4ac12f404d915e1afc303833706560ab4155871d0216074436e873f0fea125436d404982ba087a01dc31306220c3431f895d0ce1003601786ad001a19640f986590ce2067c01ac143035d0036356802f066a0cec00684d30dad0036356802f066a0cec00681ad0dc100361fb803b0d36142c3568457009a1b9429380d9006a18844198049012e115c356803b0d36142c02686e50a4e00d431083f71066012436a83290ab6064c4028689001a12f40dd86dd02f611bc01186c8801b024c22b86bf065600340bc813503aa084c43a827a865300d4310803b0d36115c356850b009a1b9429383f7106601240498607065609dc194817902ee007443f432988ae1ab402686e50a4e012413b809303aa09ec083801d1116017c200427b8d7e0cac3ed41d58c0e0cac0038005109621fa024c6bf0c0e0cac112821f127209dc13c886f001a22840bc8007016900d6356803b0d36117401781d50daa09ec344824f00920c342c1820d006a19c409581b084f7142c19b833903f2089404683a507050756356845d009a1b9429384570a160e443c2827704f61a240fc822503aa1b742ab86c908ea1b6c20384f305bb0dc422141d58162115c285846b08de1b6c0ea86c884f7093c19441d58a4e181c19581f90fb2035c112801b004201c4437859901010366356803b0d360fdc22b845d009a1b94293850b0d7e181c0ab815d0dba11ac23786db0d9220c406c86890fb20754310827b0daa1e141ef821d06ee13b41aa89330b4109ee19b83390a3e0e9439941d58fb205640ae86bf0c0e0cac011890d00fe22142c688e50f1617444a287e081b30fdc418804d0dca1a6c285831106260c3413d81d509f213d428f86d5076616bc130863f05ba03620eac3370676075213dc3370676093c19486d50a3e075620a845483270cdc19c833b0e3a088411186dd02ae02343ef403b8d5a085c0c986210e5a1c3c36b879b0daa14243fd86e507be205434481d50af61b8410a87b912ae21a403e83df08ae1afc303886d00760074083827b07fe170c02f882302f921b61ef886d02020ff2436c60706561712434c6070656212c43685c48ff70ce419d85770ff520561888313061a18fc3f6c08910d11e6e22b86ad0326188438786d70a461cb4356802f0d7e181c19b832b066a0ce419d835b0e660e2c1d1808d0d92008c3cd86e10f7a01ec49c80b7020221a4344807d00fe117426d85770dca16243fb820102fa06dc0bc479b805e0cd419d81ad8af606b2396c33706720e341cb895a8e1f0cd4017833b09a5064e01783350676064c269c57d0359064e0178335067606b40c986d70492134c2bb857b0dca1b8428a86d50653149c19445158492148c268c0a70ef50ca61ef878511b20ff20c9c33706720e340c941d5805e0cd419d81ad88ba136a017c1ad0ce200bc38786ad0db60754268851509220c44257893f0e5a0ca436e472d8e5a04d44a989630dc91cb622b88c908491c3e1888313109212440ea84d112ce1b822e3c4911021075624881d50b8e15dc2bd86e510221b822e3c3350676137422ec1ed0ce1075601781ad0db614542488337062219c4257893f03aa1b9419486dd082a1fa2194c6ad0f3e04d4283895f09d6149410a869b04be05743f641d589220c4433884af102224fa0d6c4ab0ce1064e40a87b681af04e40bc404f8fda097a026c5770e5900be28a86590ce20c44257893f009e00bc34d84ab0db61e6c36e84910f3e04d402680d712ce1ab206bc1e906760cd40ea84dc809b145432c867103d204d40d6804f0092134419485c70d1223dc02680d7042500be3cd86dd09561b6c0f48491005e134410a85470f3e04d40c9824704861ab41338688842b0ce419d852710521b92017c1e9066a0cec26e891508f6151c024845d0d12053c1218215032200bc041832888bb099c35682471235013e33884ab062212bc49f865903d2124419a833b009e137423881810dba2584344845d0e1d24562928527122a1b923fdc28d0ad51c3e0f4833b066a13740c087fb0e1e055c19c869b100a09ac2b586e512c60aec356496183d20cec19a84dd03021fec106495b8daa148c399404f8cb219c428a85c7009e1a22387c5070a16256a027c1e9029e0124194814f0e550136027804d04c6097429d829f04861c3a2e3c491062219c4257893f12c215dc2e386ac92d301c4112495b8dba05bc34d47fb830e060c3fd482784d6209a48ac51d12291e6e23888e28a2b067c33841d58a2a115c20386bf06560ce419d817308f61b2421182cf12b6151c3cd890b09d614ac37285db0ad616fc1358221055a0aac0db805b03a9259e4b0872d86720cec396496583fa023c112445d8db60ce419d88290dca258c356891b0482091c344845d0cb1258e4ad879a92c32044372495f8a8e256e1888313061a099c344872b0c7d254e29d851912291f7e28f87de901709343a646f781ea0a4402842278dee04e4348421f844e139410f47f3839e0aaa3e0c4ef09c60882390c7f30ab9096e1338696839705a439040d184d60aaa018c03101a20f4c40540318396096c01845c784ce1532018c19f04be098c078803101a207742e34795829612dc3e041cb833e03444a983d3062906ae251895a8067099c1554031833e03440198031062a1d5c14b841712a614f40788795053e07140e581ab091d) (ReplayFast.packedGroup 6 0x1a940a5867c8bbf141419d85df0e011d5e125816f04691d4e090811500a1159629c83ef0ac91cb608c80508e1716bc385459182e2114214dc29b0b211c6e0b387708e1f00ac387471980560142387c11901991c0e125816f04751be63bb86188ddf20bc351444d898e11c422646e988e2131c227444d903623d209fc4cb0826115200cc13f0a0e0064226850b0d42140c49046dd894210c230ec5070a121ba209fc50b089a006409f861c8bbf138427282030bbe151a30ec1cb0ccd04fe00c8503027d138e1468247046d04fe0b7813e889b141c30e84d501620064226850b0a0e140c36e831109c605bc23884c7089e1bbc37bc37f10511b7628485070db91bbe14a823e8dcb05dc10a44e389c61bf236ec5030d3a1ba4375816f0a620a5436e82608dc305ac028442f85b610ba36ec913047d113600c85030bae1f240b7813f089a141426a86b8889b141438080190a0a140c3e485d702de11c422683d1078e24c236bc53f05b512b628184ac80331b5c29d85070032191c00c86d70a161b7431a40198dae142c28380190a061b84350828d0cf215dc48c81130e3d1b8636b850b0032253c36ec6dd00310d161a283fa85b70b6c18a46dd8aee131c3ad46db881a11b425387928daf141436ac64b0d9300c433e46bf8a0a1ab61ea864a8d371044280408b898e23d200cc08b00320f3c31b401980321356133882e80331424283808b00320f3437e86eb098e135447a465d85d61fd4374423d84ce0812045c4e1011608f432987250cc108f6283823d0c3b0ce435a423d847a022c272861d0de61bbc133871a8c3b006405881ff04b213841ce81090c3a1974392868989ca1c6c37c465d8a16140c133825b0d9e008c14a8239011a02da30ec4e10a0e187439286fc8c3b138439285090dd623e410a454b84ce1dcc12d82951026085211ec08b0a12141c00c8503047a1ad4357840d095b0d6c195c53b0a0108f6283823d0dfa121c417423d8a0a0cac281840d047a0d6c256882f0a02135629b8214895b099c3c485008657142428382d906561bf424386e906b60e8c1b6807b0fe10cae20c846d081a1e4c2568449065512b63d4814b0ee51126270846d081a152c3c94447852a1da2045c08b068f141c271408b8d3e00640458347070f0f5431b4347816218742988503021215c426384470ac908f617587f48117006405881ff0a0608f4329865d0a0e14243b6839d0212197c32d835b07460e1c1c0808d07de022c22484571076217c2b884c7095a0d1c26a423d8a0e08f4271c3d50c8d08f62858019047a0e8c1ad80b103fe140c17487670e6602341f7808b09c61a6c344869f87aa190a34dc5310a060f4445d885c8d130e74084844889c7115c233869f0ed2131c117844e88930d6c27180b300f60f541b686450b9e2152045c3a306b60b641b683d5011508f628480a987aa190200cc0b103fe096428286630a0a00641e68701067620ba00cc5050d721b8c362860d01621bd43818109015208f43688023016e006432583d506760ac444382ad03a2038c468444787b20ff211ec5050a120e8c37640a98a0a1ae437a810901621c0c28486ed0f92175c28180a90da211a401180b7011a192c2d883d505be15fc19d82fb056208f419e81cf088e112426e40a98a0a142437687c905d2175c281835b015119c607180b68bbf04d42ef465982ae09ac11a46218c82144c3234607901219321b1c4ff06c610c22efc4910859003600686f683e300340f841ab801a06aa2e8c00d0e3100c600680308b87003448e45b1801a2062089c00d022516be00687a28b5b00342ef4315801a0c520edc00d03b515b6006856c80d70034035429b801a0a6a14bc00d052d166600685ac8b2300343bc41dd801a07722c6c00d0ea5160e00687e683c700340f144d3801a1d5a028c00d00a1121e37e82670d69096e12d86a288bb1dcc33443718c92099c31b433b8fca1c020d1c3d502ee068c31843398c6e19a41e483d310ba0cd6209853d12790cae43984ab0cf50ca629e86fd0cf60c4e209893c86231a8c186c3d50c69085632481ad87a60f2443b417787aa0f1c1e8863e81531ccc1db80a8827f091c4964001800216c409f4141849e1f42041c237109e08d201dc11b057100ce1ad808706d900be046837a801b00cc01d833b066a00bc00684d509b2020c33886d70c421b840e78339067607b40f486ad0afe21c413386891052052412b820c806700cc041c31106260c341e7863e806719c4006802f066a0cec26c84d50076050434d86e1039e07b40f486ad0afe1964019868903d219640e7831106260c3431f80830f961b6c46184670f6a05dc36e815711c500ce1338033035a1ffc47786db026a24ba0d6c3390676209a0a0c339067620a422e857e809b14d42a7400d801a1b8401dc31306220c341ea863e804b00942c8858a801b003401d868904ce20bc22b826706521b5c19c833b0fe215342a487f70f2e1494274852b0a52085437282030d3622bc026826b04da15bc28c851b0dba1b543db81ad043a05741bc865905c211ec364404d800e099c35f86070656114c026807102810cde421845486530ca43fb86e4865300bc19a8339067615d426d856b01a3073c068427b810e0756122820e835b181c19585490f2e139c27482250886121c1b985f307fa064e085858e81b3))) (q (q (ReplayFast.packedGroup 6 0x6c629a84350a4618c43c681d90526160c17680510e3203140358061095e068c0d8465f848a11361ea82f580620bd20d6c81306d21fdc0d6436984ce085217ac227088d076629a844c818317ac260409d86d20bd404e83a50dda197c1c686ff075e1b44170845f0496023405180c106f213b4221815703b1197e19d864a83cf0d54038837883b319f40a1819103b2079c02843698cbe0da417a86f1013a092c344808d014e028c06083af0dce1ac4346838d0d9a117c170837909e213b422181570b5e064409a820304ce190c1ea86f28d130cec32146638b0a16cc0b0436986d2197e04e865984961f421b4c3690cb20f7c1d286ae8cb30da417a86b5071a196404680a70d5e0ebc47486a88cb30da417a86b5013a092c1c683a50d5e0ebc354845f05c218a61ba84e909da157432c84428c4700b4125847b0f0e18762d7819a86d30bd41c68369075e188c04680a70c3a121e24386910d0a23a43454487890e18a41bb837b09d20b8439286ce8c531644375462386d2027417a838d074a030c30ec3df0c2f1bac2c8868a81870cec06186910b221bf2061c63306e21904061807b040a13ac278837505c21524367433b849602141a3877f0676183614980508677092c1a3878706750da617a8369011a029c1d7838d07aa177c1ef86408bbf1904268837a86d30da41ea83df074a19021b4c09d071a0da406143878e6a1902061c24b070e030c2a9c0fd07f90e1e125877f005201441498754868f00a408c80c28223044439642918522014219dc6e104690aa627385530881027613d82a9013a1ae435886b70a4e180c355838d01620e9435783df04eb255c1fe83fb08660174086409d8552027434686f304ce1fdc37a409d85520bd41c68217016202742ff86870d2a1a44327869308c20e9434583df0f7209d41d7868505c20dd43f0837b06aa232c42d431186221fba04ec2a9013a198c0e3c1c7068d0276154838d05ea085c05883a5070e183436286e306761bfc376846106720ebc36882e106ea0de43f083e1013a16ac2cd81d102b60aac0e08444870f0e941c683870c120f7c253438785520e941c682f5075e0e1c243c6fd090e1fda1c3c0b1070e164613387f689cb01640be438785921bac36783df05c224a41ba831106710b2616382c90d820f7c1ba42a985520e1a271c11101b50aa634f86ad07aa18bc1ea83a505ea0ebc3208633071a0f7c25380b10c8e18e431d82e105520ce41ba44d59252134632384ad85c218ea253c00f00260dea226c23f025e097a17ac27b05e9111e3fb867a87df1abc1ef83a982de14841d384e90e9e08ea1d3c16f0a421e141358236867313c41aa8205040604dc2d042f586720bd41b0c643069f00c433a430384ea22b204ec8cd013a01dc10242e5865e0b9217ac30305ea18cc1b883290c950d1e3fb866086531fdc32442f58a420f1c1e8836100de0c52154c38d0c7618bc31c85fb0c7a0e94234864107be24ac1fd83fd067e0aa408182a50f0a24a42af88bf05ea21e2181c3d5071a0c0c34a8693074a1a2c1ef87b9063b1fdc188c2a507f90c0e1ea852106061c0419d83d307920d842a489310a4a22ea181c52106060f4c1e483610fee243c45d8876860710d413383290429089e3b98664838f193c1338660811709ac45c406f8a6622ea034c4150b210066034861d0a0e142c35080190c52140c1d480690c3a141c28586a1003218a405387c90a0601bc125878080df01a4283865f00de07fc113850b0f92139404584470405022e034834680df01a4283850b0d420064314861d0b920bb416c84750cf21044255842a80d3142c00c8503094e01bc034831d0d3a185c32883a707d6131c238857501161134388856b09fa071c3d3805080d301bc253850b0032140c18e869d0c2e1944181831104a615dc26381f308e20c8426e834f00d2066a188c50b063a0c4412d86ee863b129c28183ef02de138c1f7831d095a029c3448756895b0c4400c86f9062200642ef43ef863a0c4403780190a06184433084d50ca60ea612484d0863b129c14a80190a1212b4311430387520ba401684730fba20ec181831d10ae0fbc3d24689852a129a256c50900de196c12585030f8501be256806f0a1619764a78634895b12b4284806f0492197428184d08cbb1904339811b03b512b600c84a700de142c30b828d0c1e184c2fc881307a60c52037c65d00de1a2420684ad0cb91a261d2817300321afa32ec5090a97190429cc0310ce5112629b85390629111e2a5825a80df139422484470d6604e403782030baf0dc42b1c03108b901be22385d7094e14c428486af0a161a5c14a872300dd152e29d8562888f1124253850b0622152c27085490d110c462a0850b0622111c253456388ba0a5439144498bae129c28585090a06112435785630d2d1126224840d0959158e1ad840d014e0e1428085631189112625385090a0e1bdc32e86db08921baa37bc26701521baa2ebc1730032175c35fc8030032142c30b84a709ca080c22386f88baf05cc0ff82590bad177e417862a8baf006428586170a12188c2538503098e1fd437b8780895b12b4253c4a70a0a006431685090dda175c053850304921dea253c4a70a0a006431685090dda175c05385030bbe1c0c33145df8a0a1bec27281390d7e0cec10144a78a0a11ac20685df094e) (ReplayFast.packedGroup 6 0x23bc038809c852311643e9425b84a21d32002c00506c108ee1c7846305c223ca0c9c72108a500160028637005e001430186ab032602c41ea86b70a4e0ce435b80850ca61a5c11d868107a60f2442e825b04d614f406c821284b70d6c04287ef07b20cdc39786b50606248a11dc6b70a4e071e35b85630a91042e3618527103d030e29a835d0346022e12f834704c50016017810b038e022c148823b04b602c4002832304e2030a191c673061b052444f425b8d26096c345423b8cfe021c2f18212847312fc2ea85f30682163a061c3df0722030a0e3c10b038e193c317895d0c99071e1a7810b032600bc0e380b1000a09c41ad81d9010e0db4191823907ae191c1db83030c621f2c49142398e6202c4002835b010e09c449182390ece0ba411d423992ba19e20ecc1d90c65071e11c863482eb0c6424c410b805e071c0458291016208cc138800502ea1bac1ef83910215022e045830d01620014189c3d50c62191c29a831302ed0c36017830c800b09c41188004838f00bc0ff834f038e08cc0ba82f50c910d3e1ea862f005e0f5431a836f01620014323851f084d0d1e07880d282eb09c40ba433782ba118402487c1066d0cee0a48774866f02341c182df08850c0e17485ef0477023428f821f0446055c27587990ab60f6425c8336832708ec321823b032618da149c15d0fa9064e1d783a5047600bc1c686350c5e190431d827107be1efc06141038206064a13ac00f0022087a11dc34f074a0e34058823b0d56180c35783df07aa1adc293827484770e9401783d504760a46328865b0cc2096e1ef8898847708e411d83df04e20e3411880c38e0e1e64061822084770e9429c42398062199a085c8df0e0e030e0ac80c302160ff2119c6a304b61fda0bac26702e908c60ae8461128601243e0880c81ab12d402640c980b60c0a061c8970f32157c29686010666211a04fc4f30aaa1102002c46104e2057438e80490e121f0422181fd0f32003c19984bd058e0f8c04f85a70b5622842cd81d30009027600385a0805f00bc325802f0d910196101820903f6231a017c0650cb200bc346809d0de61644358409d8d3e00be032824b005e02741f786b70d02160435a80650496113435783df07220ea41b480a304721aa204ec02f00ca0274061823b070e14841258085068e023405180c90d961c3c14840c9874e185a061c02f00ca027426a80c90d2219041ef80d5005a030c046848681ab19041ef863306e2092c149808d06ee13c4102807b0aa60332064c065013a138c27c808506da0f24064802d12460b6c19d8233028e0252064c08504960324066823101aa1d8a271c065049602741a380a309c600a414844e3868e028c042824b019a04641484347810a092c06383470b191356032844d8496148c22643ef84761abc1c883ee8753092c1ef839106d2188c354402f87aa0ea401743a787be0ddc27483a68753019411d83878c820e441ef806504960ea211dc16f0a42092c053823a847300b4271402f870e0f54032809d0472191c1ef83910496116401782e10c7600b42c1802d0527092c2a980ca84730f54149823889a300b4268438787aa08e429182ef00ca02741c3802d0c8a134616c847906010e1e29186cb0c8e092c14983df0c76134422f802e8527148c3204239813a019411c829309aa1a44016824b070e160e05184e388f618721c3c0cb01fa0e1a26ac4e300c90a4e0328239005a092c04e80850e1e241c148423980ca092c04e82ed05260f54320824b07be1b2c2ef808d047209ac26a44e384961136053875c86d3117c170802f805e18a2149c0a70b6101961b0829300ca18dc35a86030d56027405883d50d6e149c19c8521014e0d6c1c283d90aba09ac462417b80b205ea149c369010e0a4a1b4c1d50527019422686330652191c318852106d20d7427180d30526160a271c5350346098a213c35b06d301bc0bb41d98d2607643fb42ff9202109a17ac0310cf5076601882268363033c271406580ca0d82054c139061501962238065010a021c05481b100c906b616c847505fd01960d68065041e0bd4054c3290c65022e1ea862e80cb06b404e806501160e44054408b835a02741ea80650c820f7c29a86310f1a0764046808b06d107660ec883480cb148c05380c9018e01942c6458186e21fda0d6c1ad088f0c7431b43398d5e0f7c1c88274863b00c4334431188ea226a122c31b0b0106b612281ad062202143194311848a06b4188808d014e1a2c1ef839106ee13a43c28339063a1a4a19cc24507aa18ca188c245035a193c230809d06721a4c223868b07be0e4418887f6888f10d4291873706b60b7c176838507b21fbc135823f02ae110c20389350d1d0ce612281ad013a14d419c868b07220f5434486648673148c1ad8501070a0edc1e8841710b106b60d6862f035a09141ea81c68607017c1ff41ad835a01ec04281b106e222241818205041218e42fd863d03f604dc2c288d50b2d06c629a80850c62067c391826305261eb20d6c0b1036202340538229035a0da41b886390bf619041ef839106720dda1b4c1a30f6506b612283d506d206b42234369844e204c1b441b18cbe06c4194c371065106c632f809d036218c4344869187221902344c5350f1a027432081d90b07204c0bb41d987be10d4135829309aa1c641fe80fd0189)) (q (ReplayFast.packedGroup 6 0x9dc1f3433980b616f419c81d68d671acc3ac46b58822108a359c7b105e62142358c8c30eb103ae3a9816b0f8e1d42074c0eb01d21d921a3c3470a8d00d60fc801911de081401a8222886b099c21a437d8a820a541be46af881a108a356c3810ad60bb426346a982e204ca352c1c1098111e60a3847886bf0d7c16d46a384a61faa144c289022a078a32fc51d124904c62fa813106550a6e269826085130b0c15d82890ea50a36146829a8587092415e82c303ee15b215bc253056e07c40dcc0a304690696290892c80af092c19b40358cbe00d2012c15d03f20064112880701c61ed406b81b900ae00920b2c1a502c91a5e0cf8031011519761ad851f0a01003e007879c8867197434b43e387c610cc1fe462987460e0221ac90b068a1e5c2a4854d0406159c295894a851f1324147856a808f10d4023438f8c520e3a328c651071d1236246838e8c1318241c7429d886a0a722f7c5ef071d177e21a85de80d301a41c74337866e0e3a037c06f071d1a86385838e8c4310d4310413f827e0e3a19ac335071d072e0e5838e8d3f24441c7469d905a0e3a34ac8f9071d1a46352838e81f303e41c7468d8fea0e3a345c801071d1a263f4838e8cff1ea41c746798ece0e3a0b6c16d071d05a60b4838e82e305c41c742e985d20e3a265c4cb071d130e261838e882b10541c7416f82de0e3a28cc519071d147e28f838e88e311c41c7447388e60e3a290c521071d11b6236838e88df11bc1c7445588aa0e3a227c44f071d1146228838e8897112c1c744c7898e0e3a209c413071d1036206838e85df10d417744cd886a1332176c43505d911ae235838e87c30a1c29d83e08ceb0afc15e81e504a9197e06e82ac8cb7008c4104659812e142c3eb8225037a05741724647849a1f3a02cc10700b1190e21e82248acf01fc4544555820e1002080c093020202ca2a7c1f3057d122e143848a8a2f015417d40bd8ea602f43a844d1875e134224ec5231241102615e84090585122629a834b8a9e0f1c24e412184a60482023c34b008e11ec26e84890a2d0a6e2bb87ab0535108e23a879288130a140f143e18a36159a1b3c2c3057a0a2c0f841ab86ba0d9c0d5438f8cf200c43234343871e0d0c1fd41ab89fe06aa1edc1090725000622c84070a161e7c211800b0002155211dc107003a100402f817c814320f40ae80a0813311a4284815d05c208ec2c683db088a0f8427784090f8208940e080990c85194628c8608868b01f41a246438fc21cfc2cb833f0b0a006c17d412185860aec09084d2893313cc499835386aa0d4c451871309310b5e16b83148c53131c492401f803e239a0e1c1c306f5189629e86d683b314a40ec46238a7a140230ec3df06f5020e0418762846f147411b46178e56183a2d5c53d0115123628c84c708a90a7633b87590cf10a5628e83d3052a0d6c1e4853b091a0c5214ac72b0a3a14ec14a829d0b5603dc094823e852b14741e483cf07e60a542d5c3c90b55123624685008b5715bc1e985aa815b03ac056448d891a17d2304c5371175039607283a68b1b1424170845f0885037e06f867086fb199c2f9837d0c2e15d430e437d8c2e0d6c28d85f30bfa19bc2ba867502120e7415885e50c1209ac476808d019214ec1ec874907160e8c28d837d0b1a0bb2305c33312aa13022f9c6670be6182c30e86178c2e089a30ec0b10c4a17f433786730cea025c08486088c1717cc28d8617044e187430586748c3b0e7433a46178c620514395460b8cde17f42f2887104d623b4064853b107d182605b82b1055a015c47645f3879e18c22e8c3eb0a36223c2e845ef82de1ba22f1c3c9126d177646d85d28baf0e8444e45b1827a161a0d5c1ab086100060fe8000893b1274424451786961f12275c51709d516ae26283148b4f162c29c870c846f0a5411b418f831e095a2cdc0f3077e0fca2c6c4c70add162606f886a8b031b4c2c04583877e1d020a7c20f029e084a2c0c6c10c121cfa2b2c90b0ced158e43085270dbd05960b28132883713cc20d854485ff04e417f45558442088c0af87da87270e4c39a414f829e095a2a9c53d0f1d14e6133853889d7025c275453991a6208c03e882489d723843eb44e386a60dda270c35306e91356207895088f311e4259c4110ec101a623580688043006c01044af84060b3447e4013802600442214499892a108a243c511114a1f5a01ac20100690a6e28e829a838f22040e341938032064a11cc333047108c628782308477144c11d4175865a05d2154c4e105510a4e28b829288a700643f142e580260b92213c5130fa90cae28e832a87df048449d43a988221e521d3c01908a50e1e00c88048707146c2b2434f8a3a1e0209fc519027d01a62908068868f13ac102434583f60812026c4af0099041607f8104868312cc49b433981fe21f2106c14d04190cde29087cc864705140a4864c820b04142cb4303829a1e42050c00f014108ce011846902f907662498544838f163c42685dd068902760de844080b3016405b40718a5e0f742ae4005800a1b5201ac00708a601c401a40218042239201ac2ab055a201402d81b70b1100be20786dc800b001412d802f0d0200d435b8527038e18da017c00504b600d40ec802f006a08cc2eb80b103f208143fb810b0c16027201ac00507aa18c40d18177094a07a401a409d914e) (ReplayFast.packedGroup 6 0x204cc01b01310cbe00d8352865b006c24c402180360082082c01b02090c7e00d870c8153006c05441038036040a18ec01b0b89043600d810c862b006c389430b80362392184c01b11a10c1e00d88d6860b006c476427d803609f2048c01b01210bee00d859e821f006c08742d78036216a161c01b0e7d09fe00d830a8493006c2ce421b8036176a0e4c01b0b1d05a600d85968087006c021415380361652053c01b0ba501ae00d858a80cf006c3ed4041803609fa01fc249058500f6277821b088500ce1e083c30a01006e1848307060a010401f803d00360064282850b0d0e1b8c34c82951119006e03385d700ce006c369839102a5006e019801b00d60bec343406b8746108c23c841305d211bc1db831f0629006e00d86d9014e0e8c0354033861200f4020803f060a0c1c03381530722160401983990d8e0e3400d86d9014e01ae28f82e90d2a0ee416b403380ce175c0b4861f075e019c1848307060a010401f803d02a60e442c0835b00d6108c019868682d305a437180670c5a1aac198839d07fd029e22c831c80d711bc053869d05d219e40e48301014a1c6200dc06b0d0e006c36384230cfe11b4206806706120c1c1828041007e00f40a983910b0204a4053406b80d60bee0a9803380ce0c241838305008200fc01e838d07220e742c080330c3d054e440806680d7019c197832d059a0b64363839902d21b8c17b82d90d8e117c03582eb0d1901ae1ad8651081a0d7a033c06707e60a3c371406780ce1b640a9845708ce119422c86570d8e0d2403584c307e21372035c33300d5054e035815307121b4c035815300ce1b641d686c705f611421d6c06b02a6019c36c834902d21b8c1e5831d0d160774337431d880e0c721c4c16907561b8a033c06b0712019c363438985b211d43d08333876e11c2033c06b00ce195c23482f102a605a437183ab0da60bac1ca84030d1905a6231856282a70c241838305008200fc01e85050a120fd4371406788ee019c23b801b0d0e054c26a817308c601ac121824d04a21a64355861f0a16158c37183ad0be60b6c1c4406780361a1c0a982f106660cbc108808700ce055c0b4850708be1112035c06b0d8e0a6c1f986e3078a0c5444785190a360fa2035c06b05360b6423a87a1078a0c52035c6d900d60bee22c84070a0e0c72035c46305f60a6c264846f06920d841e283150ffa1a54261806b0da615ac28484de89930a6c1848307060a010401f803d0992140c28285090dc6160444784c707060c52264c6c708c60a6c1848307060a010401f803d08a2160428f83c5062a223c26f4451872a118c198832f06ea158c1a884c90dc50bee2318331065e0cb41c683a1023e012c369861f0d8e0bac28484510db21194286837b0ac60bec04b86e300461a642f786568a1b1194201445188a21424231868d09bf158c37144c985360f14328831487e7118c36f83310666149c1f9447986b6006c21186c70a3e0ba4314447185360c52231c309060e0c14020803f007a0f54446445188be100e2898331065e18f21fbc34909bd0fa6369845f072a144c198859107d10fd61d5858087e714142ac43ed8a221ae21b4c50d06d10df60b9837c81430cbc05043eb8c42177a144c4630cb50046008866281d7094c075424984920a221f4c51311e10e6e287861c803f0e6c00f40ed88f61792074c0ed01d10d9e1238366871311dc1c440058af600121f0c3f70afd049e1fb812687af0fdc1eb43b387ee0eca1e7c3f707e90f361fb83f286c3100c1b04125824a0d8208bc11706c10f161e283608247048c1b043a187420d821d8c3b106c10d361a6836086930d241b043cb87da0d821d6c3e906c10eae1f5836085370f2c1b0428f8aea0d820b6c3cf06c104862be8360823f0eb41b0411d823e0d82025c3ab06c1011602580450b59044e2cc811f0aee044c147853b023a0a6c26483e10b3500162b88579000903e62bd81f30241029e28f82e908a1006e23c83610036195c178842308e2029c37184c70aea1c441e682eb0d12113c27d816d01f201421e6c5750ba10b561e68360814f11e41b080190d45006e178832f065a11a42c4861f0d5a0bec17b80150036006435e83050c0a0cc419786bf0dc622041b083ad014e0f341ba837b0dbe13c41aa808d0d8204e416a46c18406081c133807b0e961aaa35fc331065a00642b183cd07f60d82356c019065a0cbc2c4861f05e20e341cc839506c2029c37186a3879a158a053c4230da60d6c28f83eb0f5e02340538699074e09ac1f585750d591626234858885ab22cc16a463d86ea1646276831c884716441b084230baf1b1c23cc3991101108e23c84070db21014211459188f2101420386d90b22108e33784ab0845164623c85910dc613b4198801905da1b1c21f86d30a36175a2c8c47909ce0cc419980190ab111e600c84790db2116418e44798b22195c00c831d08be11e436343ff865a0ffc07e85990c7918b61ce886487e307a433740fb819e0fc405280fa8bcb07cc35145918032118418e4589873e220a21fc39511e10c761978333087d0bd62c48916800b0bd400281a38c920f1c0bb81a30b550bd600283d505e9001600c8005063a17942c8862c8bcb0c7413387f706c20c7413385e504d61afc33e8813129a0f4c498431d863a1afe2a083710fee192a35cc55b0ab2)))) (q (q (q (ReplayFast.packedGroup 6 0x6340d740fd8242153a00ec6330c1e0e9c13584530c72085c0b9830b04aa007405b80fd02420af2085c021009e183c04b809f0c660e9c453826b0c6e085c07e8631024219d204fc04f0c1e025c1cb8217013e0a8413884eb090e087c21e86310ed6072c12b409f8c62013c307809f0c920e5c010850b1022025c31b85270bf618e4248812103ba07b41f882bf0c5e03f405980b700f6007401187cb0c7619141a484950926136c25c83ec809f027c3248527009e18cc31c850b021618dc13887ef0ab618c41f287d104a218bc1188087113e1f2c09a864508ce224c0ec8545092a1752085c04f028218ca027c5fb0c720084027862f013e042c31b83710869042e091863103ca20dc13583ef09a5027e01082d4809f0084085804f013e11ac14d83b7078a18fa04fc50b08c2057422284410e4e139c1b98558809f07e4010836f0a16013c177846102ba1c7404f8557080e18ec32283b1069206b2027c021009e042a086c52d0909042e32287ff0fb2042c091846703f202c42fd86390a160b5432485270c62043400485a100ea106a086c5270852124409081dd0e3d042e16a837081f301ec38a404f804203e41b782eb081a12e40fc850b08d6113c2258157025e13d402740f9881a11b43c9849105aa026e4088648804300ec1c883df013609c413c82770a16008410b81f90c0202c402cc21908c501361298220807700841c8803b0136142c1ef821703f2180410c81528077142c1c8802107be00ec493821703f21804026810b013604340bd403b8042085c0fc850b07221804026809b04ee09e41ef862b012e0164229837706f6010c27485f1112a10f410a847d097d008609d8021009a026c13c827107be0e4407c817d0fa2075c04b803b0735075e3e7860e82fb0f7c04d827104f2013409d802101f209dc1c8836f0a160b24253892702f6111c1278617029a0874313403b8a160f7c1c88927013604ec0108219007505ee1ef809700b200ec1bd40f98722142c35b86490f9e191c12786610c56025c02c837b02f6196201dc3df02f609dc13c82e501f210dc21e809e804300ec0be874d004105f63e7803b8472093401d8021804218ba01dc50b07220f7c04d817b05e20dbc11c824f0766093401d84b9009a022413a862b0cc2025c0be8377044a0d440eb846b124509d6285839107be129c1b782c9021908e604d803b009a09c430186a7021a1ada110c1f3057100ee04d8271009a09ac1ef83910a162254493852509d21adc3248261019e078c01d882b0c5500ee127803a8277013434986830bfe04ec3428527112a043604d827704f209c41ef83910a1620441fe821907f611fc086833f012e138c16141df83be1d4a09dc6830bfe013434982f102761a3c04d827704f20f7c1c8821d83b2204410c8495038d04ee20c82f1009a1a4c09d840d08da171c3c9413b809a1a4c293809b07be0e441b7850b05de05f409d809702f60dec321889482fb026c1ef83910a1605f20ebc157043a22dc227404d87220f7c285804d0136075c10cc3fb00ba0ff20ebc3df094e054e13b827904e20f7c23140c987be0e4406484e4809b013404d827704f209c41ef839106de142c04b82c9094e05ec1bb837b00b20894274835505be0b940a98157112a16ec25c844f08ae075c011830b0f7a001c1e541d787be025c2858391013605ec112804d04ee09e42538059008616dc0b1404d81360f7c1c8850b009a025c0bd837706f60894274843d1129013604d83df0722142c026817d82ba118407c809f02f713c410c8376813f027c11240f987be13b407c8374813f0b7404f40f989ce10e444a404d813609c407c804d0af61222026c005009a19a207cc09b04e203e40bd86110282194a07cc6150c9e03e4340417b8e9a09343a1861882771854327868509a21a3a04dc3df07220dbc285827505921c143c2855f0f32026c274852f0a5a08841ba81bf087a04ea010c3df0722142c2fd8639013200843c287050abe1e64297852d013608840df813b84720fea010c36f05e20bac1c885fb0c72026423483df0a1609c413c827702f60ddc27884e906aa089444a81570972113c1a18639004217ec0a9830b0b76075c235817d027619120bdc27104ee09e41c885fb08d20f7c04b821d02f6118e08683fc82f70f7c064817a88a3048409182c081930f7c064443584e200d21f9c24703e60fcc09082ba87e704841f9442f84d6134c3f7855b0442014c23f81bf10990156059805501690696123816f0349109609b807f0e290fbe1298029074e0e1c046815707de1e0c0c8442380521a82201c5290a8e0ffe240847f07e90fde0df860a81830924060400b8016002410443f588be22d20fac4d304bd011e0fa804686d30e541ef836887e715b4092836687e3093415d82bd022e07c21afc4250f3e10141af43b98a3e0ba41dc41dd84d60a14269855b069a12e40ee84da87d3045c092805086c30d341b0411d823a0afa1e5c1d702f90f0e23d83f68783146c1d58568877f00642d8841d03f613cc03a820481ab001406a43b7881a130c26a849b0a7a04ac24743ad877e0f3a1c4c4d5085d0d7e290850083ef04940fb82be8343068425281ae86a71d6428c410f8b0e01aa02ac055021d006e00d85dc8673006c19c4035803600d2199c01b0869009600d80248663006c2d340018036) (ReplayFast.packedGroup 6 0x28c309800d0cda11d416c83af09661e8409a88cf06220db4254835d126d003603780af00ca19dc0518613001a19ac17884690a921e5c2a685290a56080c248827f026a1a4417685c90ce60e54170804e814700a4334806f015e00340b981ff0162096400c866b0bfa028c443853905ae19f405e828f073a04244318870817b08dc0ab851d071e197c097846109721104056840506b60caa051c66b0bfa0ab4155853903a20ce2032c0a300de003423381390cd617f4057806505fd028e037800d0cd2119c09c866b0bfa02bc17f888701ee080c005839f004608cc2fb81d106720c2433882ac80af101c2208903037a0aaa02ac055098100360068029811219ea006c0290cee0034309866900de19ac2fe833280ab07040dd82aa809b05b43184029805201bc044867b08ba1fda008c345002100a633e864d08ee10440a3832b06ba0e22006c64d02ce1934026867708ee013433b864d0496003427b802900aa028c028814702c901563bf860d046900a6326824b009a00a433b400d84960034014c0290e350136326824b0cd20134336802d017a01540b7847300ae03440cc4055817a1934026866d005a01541b7824b00de116417783af02ce11ec07a40f7840623fc0f781fb0016091207ac197060204d425740bd815e01ba026c06f009a02be22e808987aa18c2026c06f0032193402a84650496085c335808909de07ec499804d0a4205bc00680f508450136213804d07e9022603780190c9a01541ca82170cd608141018007026a0224203842705c20fd40f3804c8113193412586690a4205bc02b800d04d600a43f9819080df199403780cb0c9901be057866d017a184c037867b0cd2022433280eb0c621cac09a823305461fda075c631017700ec39540898cfa199414a863080df14d4057866d0cca022427c835d06b60bac094864d04f611a4309802300de048c09a817902ae1a7c075406f8cca0224094835b0ce613e41a88669015e19b403780bb01ee19da094c35b09f2090c0a28211010e1cf207bc2e108be0e54335864d04f6184c213802302ae056c1bc82f9011a0b4411f809104d60aba05dc08906ba19940a680bb06c502263348665025219f404485230ce609ec07b861281131994280812d011218c2096c665025a084a037c5070a1219cc1ad806e81ef0f6c16a40eb87a224da057c6650cd202f405780eb0276082c09a80cb0c9a184c07b81290cfa0b540848535078e15041e8893708fa05043978676828319ac2338909072610040ba867306b60d7a094c531025104ee0918664825315c41a541238e5618c208cc4bd02b609cc48f82a90abd03de1ce82d481d71f3c31840cb84861d32057c6310cd219ec05e86130cca0a54395867d026a00ec3fb82a502da02bc1c98672815f02241ad83a3015e0db439782cd053902f613d866480df14841e883c700de24da057c51f07460f24025c2e90cf202f4399403b829a03dc1c6803b0cda0f2409a867700960d6c1d283a10c2602bc33e80cb0a3e03ac20986228197141433585fd0eb21e7c16783d50cf6149c3f7855b09260f8c1ee84bd0586214c2aa40af86b614ec28d812d0a01012e01d866d0cee03dc1c687cf0ce602bc025867d052a199c065829305c2193427582510c25032e1e48519019503ae1e98936815f00ec17586730cee03dc336813509fe0d4427c8323015e19f40758465071a14242fe87b90a4e1fbc08f855b07ca184c25c802302f2055c22a84070eb20b8425d84f306f201dc18a40af864613fc17586730cee19b414a8667052602ba07bc14d007619b404481350cee248c27f835b06460bac025867d052a199c35980af8252123201dc089026a00ec057872f11ba19dc166829d06a6147c025867c815f0e8c33983af0c2600ec057867d0a3a199c04b851900920c8a057c3a300970464339403b8f9e02bc1c6804b075e0e8c309867301ee00ec1ef813a81ef19f409180eb87aa19ea057c0eb011204d439780f70cfa0f5433d829d059a0db41ad80af021503de08c86730e760a72075c3c901d619f408c867307460d6c17486790e6603dc1e7816c8277199c12089490cd104661ea816d0f7219ea075c3c90a7603ac1ea867b01b202be14a87cf05320a1c14b8669015e04643094123852a1f3c1d7810b0c260a1c334811986fa095a085c53b01b103ae1ad80cb87a6182449b40af80560464057877c817b03dc1e740bb89420d02056c265069d020e041892c813f091c11a80ad05810156226854a809b06fc0084039809a00e40c4824b013e02ec02a4039807201341258129033607c414581b8807311ec01c804d02860a3433e4039834a0bb42e480bd009a00e40a186728073092c07580cb010a048c026818b0496050c228856d069a00e2075c1a504960da2066c89107ee22f2065c123023e033205ec04d028619b204fc04d049605fc014856d04690136026836703be03aa02ac02901790136026805502d61d4c125809f019600a40c280bd8ada0ae204fc05502d61d4c12580a3045e07c415c405584960adc0c880290ada0152026c0bd0502013202ac0eb0571013e18d831905ed0076010816c802b00842fd804f0c1e025c1cb809f0c66229c1d384530c6e09ac13c827702ae015403e807f003a18bc08580b7002a04840f980fd03ee0aec08b80510c6206740e6875f099e)) (q (ReplayFast.packedGroup 6 0x13c01080290ce6001c00e8664804300a433980050cd2003433382d5004219f42b985310e7223ac1e3848b126d00a61d1863107aa18c402580050cd219ec135828709a619f42938631001a199c01b80290076201c023864c805318c4002866901320014334863100520ad4025c94d07a624dc022c53d0352097a014c6310792012c00286690af619ec0148631008a19dc0068667006e07e43a2800d0cce001433485270a1619ac2fe83d3102224dc24a853d034e10bc2e1404588f6016431840298aa2193402786650c6200a433b847500b100a60068667000a19a4318802b0c2610941b782f10cd617f4022802880b30b641e987a10bc5013e0ff8050809700140908668808b142c0ae885112ca22aa003c0050cd2001c032867c80530ee428f804a800f1fdc0144005801a199c33585fd000a001c33e8271006a014201dc35b0a3e064a003c631009e02bc336804d006e0e7430983910ce60114002803b001a199c285866b0bfa1c5c4778007026a181c23d802d0b4201fc0ab819503c216bc08880fa808b09ac0224005800a0a8422e8051806e18c2027c631000a0034333804504d609c433e853b009e089c06c872a809f003433380050cf6013c01d85650c6219dc33585fd0a9215342958495060e05b2027c0450c620a9c027805f080205b2027c00d0cce00ec02282710cfa09b4137826b0c6219dc2fe831f0ffe1994085872a808b003433380050c6219ac2fe80bb0cca089c01a403b807600141138631029a1caa01dc0050cf600ec20c866b0a9a1fdc2a48491090619f4292852b04fe0c5c49b84c5081e028c247403b879218c2002c489000a199400686670ae2034433e40378cca1cac1e4803b04d60f4c49b853d01b100ae01b824f0cca094c32680f5010a046c05882a1001a199c1ea816d07920f4c33d89370056031404680450ce6029402780bd12821a54336404f811a0114339800d0cce0e9c229815702b2057428f853d009e1ccc09f83ce809f147c135800d0cce11f433585fd05be0ba41bf866d08d21f84028867d102209e4027884d00b10146265856e808b0034333850b0722008433e8537074e114c135815702ba04fc265851905be070a015c3d3079224dc0b68037017e00ac339839101e619b4175804480570f4c1e4893712b20d6c01b80bf07a60f2449b816d01ea014401587af019203aa028c53d019e069c0284037806e046c04280f5018e0294046800d0cce018c1d3826b03c60ae201bc11b010a03d4063808d001a20e401b8063841e199201bc00d0cce0e9c13580db05720f4c031803681eb047c1d2800d0cce19cc0108099822619f2022c2530ce614f4326800d0cce19ac2fe8021013219f41438519027e132c097856f008a0f32079c08502360f4c3be802b006e0f2449b81b10a7a069c38c40eb81e60eb2011c2690fed007e2fe866b001a199c2a08419004605cc00f81f90732142c2b3852703b215141f184950bc2010e10c8957021d007e0fc83990a1601f44b2808f020208f41d3801f037a0724021827d0b6e149c0b1840709e60d5c06bc1d90a8a125410d40238cee003433381f90ace119405e866b0bfa193430387ff0046035c4868289110a161418585cd120a007417340d184e203aa064c1a909ad007633d800d0cce01bc318801d0cf902f61cc804c815f0e543398399071a0bc41d5851b0e660bb428d83ab051e223c263829b070624da037c54103fe18c40378664813f14a429580a68007000c003817880ff07f44b4406f8226117201fc121057a0aec08b81e2801b00fc332800d0fda18c201fc03f0502003201fc03f0cf601a60028488807f01bc33e800d00320a84057803f00721d14123833700d219b422f807f0ce60b8407a836908b604840ab809e80ff148c490800c80d3003415087450072184c248847b00fe01a424e867280ff04841e14069872e1244293889507be12e426c833d07f500fe057849100de19f4293800d003219ac2fe864d017a01a433b8607092a124c31885f900fe148401f866d02da012c33988950722032444983e3038d012e1ad83a3009500fe24984950a4e003400c82a1042e19ac2fe803f01a20e6433983e30a2a184c0118233047605e40db884d063a1fba068c527072a22543dc80c911260f8c18e403f801a048408e803f039e08cc309407f803201bc33e80af00d2181c2fe864d0cee18c42498491017a149c203875900fe19b406889330ce60cb419781fb087e0f9418a407f880e00342498495092202f4037867d0a4e006433585fd05e205b403f86730a2a184c1ce823b07c6071c25e82fa80ff0e44293889507be0f8c25e821c80d3124432680690d6a106424880bd0a4e006433585fd0cda0bb407a867306b6148c2e48613073e008c03f812304fe125c1da85e701a2154c09a813710460b6c2fb8357108210c2091c31b06320bf203fc52306b6149c00c848108fe11042ad855902ae056c07383d9047e0e0404683a10f7a007c03f807d021d03d6335839505c20ffc027827f07ca1382068c00d0cd617f428a85230c260e7c011823302f2055c0ad823f011a1ef405b807f00fa161c19c4069881a1abc235842b00d20bac312865c817b11a423384610cda1abc33b40af80de204433e40a3835204ac16d8937095210c2037c00d00cb044c318400d805201bc05780650cee) (ReplayFast.packedGroup 6 0x4241ce8003000a191403984070a0e18e403d80b3017202640088217019618bc4338017001e17d4325400f8a4e0bd448f8091001e01dc2f440118c6e000c04c839d021201ec05c805d041602c40ff80050c8a01cc31c85fb0c6a095c0b980110a7e02ec131826b01e215842d780010922024a008c00301320174105854100e601642d584fb0a7618fc0b2813307c213340c381830641002e35982cd116218ea003c89f000700143228073080e116428386370c7217ec319801304ce001c485800b009e236c4a385b5043609242df85eb0fee1e5c1018139003a007c0088103060e000c200805f0609002e31b86330026099c2a686330026009400286450c6e099c4858073080e116428386390922125410d82490fee152402d85b90b7e17ac325800b0a4a18bc00e828f04d600441e08029042e00aa012c63704ce236a009c0690c65001e03980050c8a18dc13387170c720824102890b0fee004a002c03500f6001424880070c9200943198371068d00960028097013a18fc1ae8035009a104429f820d01321a6c05d8263026609ac11581c501e2055c31a829f004a087a002c035000a00bc3198087041a01bc0c78302805f18dc0028635006a01ec38a81f9040a04d4133837106d600bc3724025810e00940628411015e112428d8500800b00d401b8411008218cc0268087086210b4062804d041a189400285008083192c0648328806f00d42088365065500d601a872f0c6500d603c85fb0c7218dc039804b0c5e00d431a846100a201040e988870562183c188863b05da172432084ad072a00da020c051009618bc03480650bf618e431b8073006a18d4230850700ce0c44020863b05da07040de85c911821902033c1ff0c6e18bc31c85fb0c1e096429c82d70c9614ec28e8237025e02b41ad869a8083014431a85fb06220bb42e480670fee0102033c63b0c820e5407380e307d501962fd86390c6e01cc025862f006a18d42308507055a0aac0e881d300a21fdc032860f062218ec17685c90c8212b41ca840300ce037407083ea80cf01ac06685a9119a2092032c0ff066100d623085070e2e23bc0ae8035128209b409b8065110e019a034c0690c91012e025805108ee1e4203cc06906e101ce039863300f204d4189864906e21fe203cc0730c66030420a831301320dc409981710c6a23bc2e780510d2101ce20a805d01020304042807304ad01d629f8047808e18fa039c0990d51010e02b8370805301fc1e140278a8a00661ce84950926150c2fd863900320f8c02181fb00fa2434103841d083e1084279835506ae01e406b8249016602d42c985cd0052041c1fc8027111a0bdc17384bd003e156a021c019073a0f8c03983dd008501ce05385f700320e741f182490bc200a2031c08900c60eec31f405781420a8403980750866015c00c826b050e0e1c11186d502ae023429380150fde19041ec835b0151028605080b781320972050c3bd014102a61d2803b0f5e0574076862e814b018c31f40a1854201cc03a84330042160c069828501de0afc2bb86d5002a19041ad83a5070a027e27a80ba80e71d4c08a802d050609740698753005a0a0c1de825c808f0c3c3728325064e011c392863700420294095808e808f0a6c1e886330102011a02dc5490f2e153429480a90405015e15081f90865015626981250811013e2a48947013d007600c8459080e0072009c139027a101c22c8019002607ec2fb85850b7a17b42d98011003b0aac156890300b623ea008c6a5003a1102005c01908b2099c4858407002623bc3ac820904060b1400580730bee16142f685a101ee01541cf83f500ae013c220810505e6004415680b701be221c050402b8c76190431a840708b2006400981f900560cb2045c4fd018d016604c808a800b01640024047808e0012067c1a10009032606a8004818f1a5c00240c583560012060c1cb000902fe19a8004817b053c00240318062001205dc723000902be1d48004814b205c00240a38ede001204ec4a3000902660cf8004812f12dc0024093835e0012047c1b50009022624f800481030524002407f83d20012024c1eb000900f638e8049011a211401e407583b60012037c33b000900b60ce8004803706fc0e083868013039c072400387320e7400482010a9a116400c8399073a0024100890b027a04d4002800303f21eec1c88495005a16843fb801b00fe168c1df815f05c614ac060804e805b195430d806f0d7600b40ab8746801307e400c84590f76101c38a87590f3e03dc004831b0a860b4c27985cb00ea1694040400383f200643dd815d00061f62042c30d000901be16382cb0885009630780970c81000e09c800300490196001807f0b41018e258800480bb1dac0024059833e1c8c40e822b030e095a028c4ab0009013e2838290809b0554002404b82a20012023c19f0bb20f5c1928327036500de02e851680570b841ca850b09ce13a4407858c8053255c10c8168804307b4002401f8382027200ec1bd02c100360a58004800f12d4002c0890c620014334800d0cce142c2fe867b0056184c02881f9009a001c20c801d04d60a1c26987d7070e088c33e8053011e024c29387ef0ab60f740df81c906b213cc086843b081500760258630800f19ec02680510c620014334801d0cda00ac30980070cee007c037867c803b))) (q (q (ReplayFast.packedGroup 4 0x5e05f80010042105403780330149004e001864b0c6a0054320835b000a191442882df002602dc055838b0e6e03ac1d0401383460004008c24f00ae18ca007c00105020114001864b0346149c1dd8046801b202c000400b800209ac14387ef0c95001e0908055007d0016006800100a221ec04c862503ea01240494003800214ec14380ba8003003c324800b002e183c0098527000209ac02283c5008d00060018011002e001c31a80cb0c5e18dc00786490c1e004c0398527123e00143228001092a124c02e800b0a0e18e42fd82af0aba0f641f386410a460e841c2822901321eca00bc0850005004e32580b1000e18d4098801186ba022a003c0010922000c02e821704ae01fc0374001800601740ff80050c8a01cc31c85fb0f3e04d4003860f01320044325853b0bea02ec31a825704d60a5c0b980530001004604d800f85aa002e001800f0c92017400580870416004412b8177019e060c04a40118006003c324800b06ca017410586e50a66025420b822d0a01002e31b800f0016183c084839d0006192403980050c8a116431c85fb0186084c39480bd026204d4317864b0f3e1d6408c831b0dca0ff411d847d1099002e0018649000a1914039825b03aa18bc31a80c304261ac409a800a801f000c00780850c1d003e00180a30c6e) (ReplayFast.packedGroup 3 0xc32581a30a0a000414084d3001618d41ec80150c82002409083a1024a0d82004c00109a6014c14086350006192c0d18505001600242fd852704d6156c00d81c9000a191431c8012800f000c32581a30a4e141400286450002119c0078635002a1904003801104d6134c15a82b300160f6400c8017074a093c01e803b0c65005e001864b0a0a068c002864502e60004150863904aa07fc00b802280330e841b040178b82149c009c07101ad001e001864b001e18d4002864503461504000800700ba18cc3ff80430c1e109400c88108023068c0008011001e05cc12a809f002602fc001864b0346149c00b807504c1)) (q (ReplayFast.packedGroup 2 0x3a40b58127099a01840368063011e060426c400580160014307400b800e18bc00686330346015c00040058016000c32581a3000e18bc0068633000a19140fc85670a4e009c2a4400b8006192c00a864106b6001c317800d0c6600240008021000a04841d080fd07d2018c01683c3012604d407c89228013) (ReplayFast.packedGroup 1 0x310002008400180070c5e00343198009000a18d41f981a5048e00e402282210106)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1792781 : (runProg 6 (evenMask 217) (s1792781,get4 s1792781 0) p1792781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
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
  intro h14 h22 h28 h58 h60 h64 h81 h89 h93 h94 h106 h110 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u17 := (R u81 Z811 81)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1792781 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z1305,(R (R (R Z2461 u46 46) u64 64) u176 176),Z3905⟩,⟨(R (R Z462 u14 14) u42 42),(R u93 Z1580 93),(R u37 Z2706 37),Z4019⟩,⟨Z765,Z1868,(R (R u121 (R Z2945 u89 89) 121) u122 122),Z4167⟩,⟨Z1000,Z2217,Z3317,Z1000⟩⟩,⟨⟨Z160,(R (R Z1363 u28 28) u155 155),Z2560,Z3950⟩,⟨Z519,Z1606,Z2784,Z4045⟩,⟨Z801,(R u101 Z1934 101),(R u121 Z3040 121),Z801⟩,⟨(R u81 Z1056 81),(R u106 Z2250 106),Z3412,(R u81 Z1056 81)⟩⟩,⟨⟨(R u7 Z316 7),Z1421,(R Z2616 u179 179),(R Z3972 u14 14)⟩,⟨Z581,Z1657,(R Z2830 u56 56),Z4087⟩,⟨(R (R Z887 u17 17) u22 22),Z2026,Z3158,(R (R Z887 u17 17) u22 22)⟩,⟨(R u7 Z1149 7),(R u101 Z2320 101),Z3604,(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 Z362 71),(R (R u93 (R Z1496 u89 89) 93) u94 94),(R u60 Z2656 60),Z3997⟩,⟨(R u7 Z714 7),Z1773,(R u57 Z2919 57),Z4129⟩,⟨(R Z938 u17 17),(R u110 (R u106 Z2144 106) 110),(R (R Z3236 u64 64) u191 191),(R Z938 u17 17)⟩,⟨(R u120 Z1215 120),Z2389,Z3756,(R u120 Z1215 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u57 Z2499 57),Z3923⟩,⟨(R u106 Z485 106),Z1584,(R u101 Z2729 101),Z4024⟩,⟨Z777,(R u37 Z1880 37),(R u60 (R u57 Z3002 57) 60),Z777⟩,⟨Z1008,Z2221,Z3322,Z1008⟩⟩,⟨⟨Z184,Z1373,(R (R Z2567 u58 58) u178 178),Z3955⟩,⟨Z538,Z1620,(R u120 Z2791 120),Z4067⟩,⟨(R u81 (R u65 Z840 65) 81),(R u101 Z1941 101),(R u57 Z3110 57),(R u81 (R u65 Z840 65) 81)⟩,⟨(R u93 (R u81 Z1067 81) 93),Z2258,Z3425,(R u93 (R u81 Z1067 81) 93)⟩⟩,⟨⟨(R u71 Z322 71),Z1426,Z2639,(R Z3978 u14 14)⟩,⟨Z596,(R u37 (R u1 Z1677 1) 37),(R u120 Z2841 120),Z4104⟩,⟨(R u81 Z895 81),(R u120 Z2054 120),(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190),(R u81 Z895 81)⟩,⟨(R u71 Z1174 71),(R u110 (R u106 Z2362 106) 110),Z3632,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z1521 u14 14) u22 22) u29 29),(R u60 Z2667 60),(R Z4002 u22 22)⟩,⟨(R u71 Z733 71),Z1799,(R u57 Z2924 57),Z4142⟩,⟨(R u81 Z947 81),(R u110 (R u106 Z2156 106) 110),Z3260,(R u81 Z947 81)⟩,⟨(R u120 Z1221 120),Z2411,Z3816,(R u120 Z1221 120)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1338 u89 89) u122 122),(R u121 (R u81 Z2523 81) 121),Z3940⟩,⟨Z497,(R u93 Z1590 93),Z2753,Z4029⟩,⟨Z785,(R u101 Z1895 101),(R u57 Z3012 57),Z785⟩,⟨Z1017,(R u60 Z2229 60),Z3353,Z1017⟩⟩,⟨⟨Z287,Z1386,(R Z2592 u122 122),(R (R Z3961 u14 14) u22 22)⟩,⟨Z546,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u120 Z2795 120),Z4072⟩,⟨(R u81 (R u65 Z856 65) 81),(R u37 (R u7 Z1973 7) 37),(R u121 Z3132 121),(R u81 (R u65 Z856 65) 81)⟩,⟨(R Z1126 u94 94),Z2267,Z3495,(R Z1126 u94 94)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1434,Z2644,Z3982⟩,⟨(R u93 Z635 93),Z1728,(R u120 Z2896 120),Z4113⟩,⟨Z903,Z2064,Z3211,Z903⟩,⟨Z1187,(R u110 (R u106 Z2372 106) 110),Z3651,Z1187⟩⟩,⟨⟨(R u1 Z389 1),Z1560,(R u120 Z2680 120),(R Z4007 u22 22)⟩,⟨(R u71 Z745 71),Z1818,(R u57 Z2928 57),Z4148⟩,⟨(R u81 Z958 81),Z2185,(R u120 Z3292 120),(R u81 Z958 81)⟩,⟨Z1225,Z2427,Z3824,Z1225⟩⟩⟩,⟨⟨⟨Z156,Z1353,Z2541,Z3945⟩,⟨Z509,(R u93 Z1595 93),(R (R Z2777 u22 22) u56 56),Z4039⟩,⟨Z795,(R u37 Z1908 37),(R u121 Z3036 121),Z795⟩,⟨Z1021,(R u60 Z2240 60),Z3385,Z1021⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R Z1390 u89 89),Z2606,(R Z3966 u14 14)⟩,⟨(R (R Z572 u28 28) u140 140),(R Z1653 u94 94),Z2806,Z4078⟩,⟨Z879,(R u101 (R u71 Z1999 71) 101),(R u121 Z3143 121),Z879⟩,⟨(R u7 Z1137 7),(R u110 (R u101 Z2307 101) 110),Z3506,(R u7 Z1137 7)⟩⟩,⟨⟨(R u7 Z341 7),(R Z1446 u124 124),(R u60 Z2649 60),Z3989⟩,⟨(R u110 Z685 110),(R u106 Z1752 106),(R u120 Z2908 120),Z4120⟩,⟨Z922,(R Z2086 u42 42),(R (R Z3232 u64 64) u191 191),Z922⟩,⟨Z1209,Z2382,Z3668,Z1209⟩⟩,⟨⟨(R u1 Z402 1),Z1572,Z2689,(R Z4012 u22 22)⟩,⟨(R u71 Z751 71),(R Z1842 u164 164),(R u121 Z2937 121),Z4156⟩,⟨(R (R Z994 u28 28) u148 148),(R Z2194 u171 171),(R u120 Z3304 120),(R (R Z994 u28 28) u148 148)⟩,⟨(R u57 Z1239 57),Z2444,Z3868,(R u57 Z1239 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2486,Z3909⟩,⟨Z478,(R u93 Z1581 93),(R u37 Z2708 37),Z4020⟩,⟨Z768,Z1869,Z2999,Z768⟩,⟨Z1001,Z2218,Z3318,Z1001⟩⟩,⟨⟨Z161,(R (R Z1364 u28 28) u155 155),(R (R Z2562 u58 58) u178 178),Z3952⟩,⟨Z525,Z1608,Z2786,Z4048⟩,⟨Z803,(R u110 (R u101 Z1936 101) 110),(R u121 Z3041 121),Z803⟩,⟨(R u93 Z1058 93),(R u106 Z2251 106),Z3413,(R u93 Z1058 93)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1422,(R Z2618 u179 179),(R Z3973 u14 14)⟩,⟨Z593,(R Z1658 u94 94),(R u120 Z2833 120),Z4099⟩,⟨(R u81 Z891 81),Z2029,Z3167,(R u81 Z891 81)⟩,⟨(R u71 Z1163 71),(R u101 Z2322 101),Z3609,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z363 71),(R (R u93 (R Z1498 u89 89) 93) u94 94),Z2657,Z3998⟩,⟨(R u7 Z722 7),Z1787,(R u57 Z2920 57),Z4130⟩,⟨(R Z940 u17 17),(R u110 (R u106 Z2148 106) 110),Z3253,(R Z940 u17 17)⟩,⟨(R u120 Z1217 120),Z2392,Z3774,(R u120 Z1217 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1328,(R Z2511 u17 17),Z3935⟩,⟨(R (R Z487 u66 66) u73 73),Z1585,(R u101 Z2736 101),Z4026⟩,⟨Z778,(R u37 (R Z1888 u5 5) 37),(R u60 (R u57 Z3003 57) 60),Z778⟩,⟨Z1009,Z2222,Z3325,Z1009⟩⟩,⟨⟨Z185,Z1374,(R Z2588 u122 122),Z3958⟩,⟨(R (R Z540 u67 67) u73 73),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u120 Z2792 120),Z4068⟩,⟨(R u81 (R u65 Z843 65) 81),Z1958,(R u57 Z3111 57),(R u81 (R u65 Z843 65) 81)⟩,⟨Z1121,(R u106 Z2260 106),Z3427,Z1121⟩⟩,⟨⟨(R u71 Z330 71),Z1428,Z2641,(R Z3979 u14 14)⟩,⟨Z597,(R u37 (R u1 Z1678 1) 37),Z2843,Z4106⟩,⟨(R u81 Z897 81),(R u120 Z2056 120),(R (R (R Z3183 u46 46) u58 58) u190 190),(R u81 Z897 81)⟩,⟨(R u71 Z1175 71),(R u110 (R u106 Z2366 106) 110),Z3641,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z368 71),Z1553,(R u120 Z2674 120),(R Z4003 u22 22)⟩,⟨(R u71 Z736 71),(R (R Z1813 u67 67) u97 97),(R u57 Z2925 57),Z4145⟩,⟨Z948,(R u110 (R u106 Z2161 106) 110),Z3261,Z948⟩,⟨Z1222,Z2414,Z3820,Z1222⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z1339 u89 89) u94 94) u122 122),(R u121 Z2525 121),(R Z3941 u22 22)⟩,⟨Z499,(R u93 Z1591 93),Z2758,Z4032⟩,⟨Z787,(R u101 Z1896 101),(R u57 Z3013 57),Z787⟩,⟨Z1018,Z2230,Z3359,Z1018⟩⟩,⟨⟨Z293,Z1387,(R Z2593 u122 122),(R Z3962 u14 14)⟩,⟨(R (R Z569 u28 28) u140 140),Z1638,Z2796,Z4073⟩,⟨(R (R u81 Z859 81) u89 89),(R u37 (R u7 Z1974 7) 37),(R u121 Z3136 121),(R (R u81 Z859 81) u89 89)⟩,⟨(R Z1127 u94 94),(R Z2274 u124 124),Z3500,(R Z1127 u94 94)⟩⟩,⟨⟨Z334,Z1437,Z2645,Z3984⟩,⟨(R (R Z647 u69 69) u73 73),(R Z1734 u42 42),(R u120 Z2903 120),Z4116⟩,⟨Z905,(R u57 Z2076 57),Z3225,Z905⟩,⟨Z1199,(R u110 (R u106 Z2373 106) 110),Z3661,Z1199⟩⟩,⟨⟨(R u1 Z395 1),Z1562,Z2683,(R Z4009 u22 22)⟩,⟨(R u71 Z746 71),Z1822,(R (R (R u57 Z2929 57) u58 58) u185 185),Z4151⟩,⟨Z970,Z2188,Z3294,Z970⟩,⟨(R u120 Z1226 120),Z2430,Z3825,(R u120 Z1226 120)⟩⟩⟩,⟨⟨⟨Z157,Z1355,Z2547,Z3946⟩,⟨Z512,Z1597,(R u120 Z2780 120),Z4040⟩,⟨Z796,(R u37 Z1911 37),(R u121 Z3037 121),Z796⟩,⟨Z1022,Z2241,Z3386,Z1022⟩⟩,⟨⟨(R u7 Z304 7),(R Z1391 u89 89),Z2607,(R Z3968 u14 14)⟩,⟨Z577,(R Z1654 u94 94),Z2817,Z4079⟩,⟨Z880,(R u101 (R u71 Z2000 71) 101),(R u121 (R u93 Z3144 93) 121),Z880⟩,⟨(R u7 Z1139 7),(R u110 (R u101 Z2310 101) 110),Z3545,(R u7 Z1139 7)⟩⟩,⟨⟨(R u7 Z342 7),(R u93 Z1489 93),Z2650,Z3991⟩,⟨(R Z699 u94 94),(R u106 Z1755 106),(R u120 Z2909 120),Z4121⟩,⟨Z924,(R u121 (R u106 Z2093 106) 121),(R (R Z3233 u64 64) u191 191),Z924⟩,⟨Z1210,Z2383,Z3670,Z1210⟩⟩,⟨⟨Z440,(R Z1574 u29 29),(R u120 Z2692 120),(R Z4015 u22 22)⟩,⟨Z754,(R Z1843 u164 164),(R u121 Z2939 121),Z4157⟩,⟨(R (R Z995 u28 28) u148 148),(R Z2195 u171 171),(R u120 Z3305 120),(R (R Z995 u28 28) u148 148)⟩,⟨(R u57 Z1245 57),(R (R (R Z2456 u46 46) u64 64) u176 176),(R Z3897 u14 14),(R u57 Z1245 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2488,Z3917⟩,⟨(R u106 Z479 106),(R u93 Z1582 93),(R u37 Z2712 37),Z4022⟩,⟨Z775,(R u37 Z1873 37),(R u60 (R u57 Z3000 57) 60),Z775⟩,⟨Z1002,Z2219,Z3319,Z1002⟩⟩,⟨⟨Z163,(R (R Z1365 u28 28) u155 155),(R (R Z2563 u58 58) u178 178),Z3953⟩,⟨Z526,Z1609,Z2788,Z4049⟩,⟨Z804,(R u110 (R u101 Z1939 101) 110),Z3105,Z804⟩,⟨(R u93 (R u81 Z1060 81) 93),(R u106 Z2253 106),Z3420,(R u93 (R u81 Z1060 81) 93)⟩⟩,⟨⟨(R u71 Z320 71),Z1423,(R Z2619 u179 179),(R Z3974 u14 14)⟩,⟨Z594,(R u37 (R u1 Z1666 1) 37),(R u120 Z2834 120),Z4101⟩,⟨(R u81 Z892 81),(R Z2034 u56 56),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190),(R u81 Z892 81)⟩,⟨(R u71 Z1169 71),(R u110 (R u106 Z2356 106) 110),Z3610,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z365 71),(R u93 (R Z1499 u89 89) 93),(R u60 Z2661 60),(R Z3999 u22 22)⟩,⟨(R u7 Z723 7),Z1788,(R u57 Z2922 57),Z4131⟩,⟨(R u81 Z944 81),(R u110 (R u106 Z2150 106) 110),Z3258,(R u81 Z944 81)⟩,⟨Z1219,Z2394,Z3810,Z1219⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z1336 u89 89) u94 94) u122 122),(R u121 Z2516 121),Z3937⟩,⟨Z493,Z1586,(R u101 Z2745 101),Z4027⟩,⟨(R Z779 u14 14),(R u101 Z1889 101),(R u57 Z3010 57),(R Z779 u14 14)⟩,⟨Z1011,Z2223,Z3327,Z1011⟩⟩,⟨⟨Z187,Z1376,(R Z2589 u122 122),Z3959⟩,⟨(R (R Z541 u67 67) u73 73),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u120 Z2793 120),Z4069⟩,⟨(R u81 (R u65 Z847 65) 81),(R u37 (R u7 Z1962 7) 37),(R u57 Z3116 57),(R u81 (R u65 Z847 65) 81)⟩,⟨(R Z1123 u94 94),(R u106 Z2262 106),Z3469,(R Z1123 u94 94)⟩⟩,⟨⟨(R u71 Z331 71),Z1431,Z2642,(R Z3980 u22 22)⟩,⟨Z598,Z1712,Z2858,Z4107⟩,⟨(R u81 Z899 81),(R u120 Z2057 120),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190),(R u81 Z899 81)⟩,⟨Z1177,(R u110 (R u106 Z2367 106) 110),Z3644,Z1177⟩⟩,⟨⟨(R u71 Z369 71),Z1558,Z2676,(R Z4005 u22 22)⟩,⟨(R u71 Z739 71),(R (R Z1814 u67 67) u97 97),(R u57 Z2926 57),Z4146⟩,⟨Z950,(R (R u106 Z2167 106) u122 122),Z3262,Z950⟩,⟨(R u120 Z1223 120),Z2418,Z3821,(R u120 Z1223 120)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z1340 u94 94) u122 122),(R u121 (R u81 Z2529 81) 121),Z3942⟩,⟨Z500,(R u93 Z1592 93),Z2770,Z4033⟩,⟨Z790,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u57 Z3014 57),Z790⟩,⟨Z1019,(R u60 Z2231 60),Z3382,Z1019⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R Z1388 u89 89),Z2594,(R Z3963 u14 14)⟩,⟨(R (R Z570 u28 28) u140 140),Z1639,Z2797,Z4074⟩,⟨Z864,(R u101 (R u71 Z1988 71) 101),(R u121 (R u93 Z3138 93) 121),Z864⟩,⟨(R Z1128 u94 94),Z2276,Z3501,(R Z1128 u94 94)⟩⟩,⟨⟨(R u7 Z339 7),(R Z1444 u124 124),Z2646,Z3985⟩,⟨(R u110 Z682 110),(R Z1737 u42 42),(R u120 Z2906 120),Z4117⟩,⟨Z908,(R u57 Z2080 57),Z3226,Z908⟩,⟨(R (R Z1205 u22 22) u56 56),(R u110 (R u106 Z2374 106) 110),Z3663,(R (R Z1205 u22 22) u56 56)⟩⟩,⟨⟨(R u1 Z396 1),Z1563,(R u120 Z2685 120),(R Z4010 u22 22)⟩,⟨(R u71 Z748 71),Z1825,(R u121 Z2935 121),Z4152⟩,⟨Z971,(R Z2191 u171 171),(R u120 Z3298 120),Z971⟩,⟨(R u120 Z1227 120),Z2432,Z3854,(R u120 Z1227 120)⟩⟩⟩,⟨⟨⟨Z158,Z1358,Z2548,Z3948⟩,⟨Z514,Z1598,(R u120 Z2781 120),Z4042⟩,⟨Z798,(R u101 Z1932 101),(R u121 Z3038 121),Z798⟩,⟨(R u93 Z1051 93),(R u60 Z2242 60),Z3388,(R u93 Z1051 93)⟩⟩,⟨⟨(R u7 Z306 7),Z1392,Z2613,(R Z3969 u14 14)⟩,⟨Z579,(R Z1655 u94 94),Z2824,Z4081⟩,⟨Z884,Z2011,(R u121 (R u93 Z3149 93) 121),Z884⟩,⟨(R u7 Z1146 7),(R u110 (R u101 Z2311 101) 110),Z3547,(R u7 Z1146 7)⟩⟩,⟨⟨(R u7 Z343 7),(R (R u93 (R Z1494 u89 89) 93) u94 94),Z2651,Z3992⟩,⟨(R u7 Z710 7),(R (R Z1761 u66 66) u97 97),(R u120 Z2910 120),Z4123⟩,⟨Z926,(R u121 (R u106 Z2096 106) 121),(R (R Z3234 u64 64) u191 191),Z926⟩,⟨(R u120 Z1212 120),Z2385,Z3696,(R u120 Z1212 120)⟩⟩,⟨⟨Z443,(R Z1577 u29 29),Z2700,(R Z4016 u22 22)⟩,⟨Z758,(R Z1844 u164 164),(R u121 Z2940 121),Z4160⟩,⟨(R (R Z996 u28 28) u148 148),Z2201,(R u120 Z3310 120),(R (R Z996 u28 28) u148 148)⟩,⟨(R u57 Z1251 57),(R (R (R Z2458 u46 46) u64 64) u176 176),(R Z3901 u22 22),(R u57 Z1251 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u57 Z2490 57),Z3918⟩,⟨(R u106 Z482 106),(R u93 Z1583 93),(R u37 Z2714 37),Z4023⟩,⟨Z776,(R u37 Z1879 37),(R u60 (R u57 Z3001 57) 60),Z776⟩,⟨Z1005,Z2220,Z3321,Z1005⟩⟩,⟨⟨Z164,(R (R Z1366 u28 28) u155 155),(R (R Z2565 u58 58) u178 178),Z3954⟩,⟨Z529,Z1614,(R u120 Z2790 120),Z4065⟩,⟨Z806,(R u110 (R u101 Z1940 101) 110),(R u57 Z3106 57),Z806⟩,⟨(R u93 Z1064 93),Z2256,Z3424,(R u93 Z1064 93)⟩⟩,⟨⟨(R u71 Z321 71),Z1425,Z2630,(R Z3975 u14 14)⟩,⟨Z595,(R u37 (R u1 Z1672 1) 37),(R u120 Z2837 120),Z4103⟩,⟨(R u81 Z894 81),(R u120 Z2049 120),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u81 Z894 81)⟩,⟨(R u71 Z1172 71),(R u110 (R u106 Z2361 106) 110),Z3613,(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z366 71),Z1513,(R u60 Z2662 60),(R Z4000 u22 22)⟩,⟨(R u7 Z725 7),Z1791,(R u57 Z2923 57),Z4140⟩,⟨(R u81 Z945 81),(R u106 Z2152 106),Z3259,(R u81 Z945 81)⟩,⟨Z1220,Z2401,Z3813,Z1220⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z1337 u89 89) u94 94) u122 122),(R u121 Z2519 121),(R Z3939 u14 14)⟩,⟨Z496,Z1588,Z2748,Z4028⟩,⟨(R Z782 u14 14),(R u101 Z1892 101),(R u57 Z3011 57),(R Z782 u14 14)⟩,⟨Z1014,Z2228,Z3328,Z1014⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),Z1384,(R Z2591 u122 122),(R Z3960 u14 14)⟩,⟨(R (R Z545 u67 67) u73 73),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 Z2794 120),Z4071⟩,⟨(R u81 (R u65 Z849 65) 81),(R u37 (R u7 Z1971 7) 37),(R u57 Z3117 57),(R u81 (R u65 Z849 65) 81)⟩,⟨(R Z1124 u94 94),(R u106 Z2264 106),Z3488,(R Z1124 u94 94)⟩⟩,⟨⟨(R u71 Z332 71),Z1432,Z2643,Z3981⟩,⟨(R u93 Z628 93),Z1724,(R u120 Z2886 120),Z4112⟩,⟨Z901,Z2059,(R (R Z3206 u94 94) u122 122),Z901⟩,⟨Z1182,(R u110 (R u106 Z2368 106) 110),Z3645,Z1182⟩⟩,⟨⟨Z386,Z1559,(R u120 Z2679 120),(R Z4006 u22 22)⟩,⟨(R u71 Z742 71),(R (R Z1817 u67 67) u97 97),(R u57 Z2927 57),Z4147⟩,⟨Z952,Z2170,Z3263,Z952⟩,⟨(R u120 Z1224 120),Z2420,Z3823,(R u120 Z1224 120)⟩⟩⟩,⟨⟨⟨Z155,Z1341,(R u121 (R u81 Z2532 81) 121),Z3943⟩,⟨Z503,(R u93 Z1594 93),(R (R Z2776 u22 22) u56 56),Z4035⟩,⟨Z794,Z1905,(R u57 Z3015 57),Z794⟩,⟨Z1020,(R u60 Z2233 60),Z3384,Z1020⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R Z1389 u89 89),Z2600,(R Z3965 u14 14)⟩,⟨(R (R Z571 u28 28) u140 140),Z1641,Z2798,Z4077⟩,⟨Z878,(R u101 (R u71 Z1997 71) 101),(R u121 Z3142 121),Z878⟩,⟨(R u7 Z1135 7),(R u110 (R u101 Z2304 101) 110),Z3505,(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 Z340 7),(R Z1445 u124 124),Z2647,Z3988⟩,⟨Z683,(R u106 Z1749 106),(R u120 Z2907 120),Z4119⟩,⟨Z917,(R u57 Z2083 57),Z3231,Z917⟩,⟨(R (R Z1206 u22 22) u56 56),(R u110 Z2379 110),Z3665,(R (R Z1206 u22 22) u56 56)⟩⟩,⟨⟨(R u1 Z401 1),Z1571,(R u120 Z2686 120),(R Z4011 u22 22)⟩,⟨(R u71 Z749 71),(R Z1839 u164 164),(R u121 Z2936 121),Z4153⟩,⟨(R (R Z992 u28 28) u148 148),(R Z2193 u171 171),(R u120 Z3299 120),(R (R Z992 u28 28) u148 148)⟩,⟨(R u120 Z1228 120),Z2435,Z3866,(R u120 Z1228 120)⟩⟩⟩,⟨⟨⟨Z159,(R (R Z1362 u28 28) u155 155),Z2554,Z3949⟩,⟨Z515,Z1604,(R u120 Z2783 120),Z4044⟩,⟨Z800,(R u110 (R u101 Z1933 101) 110),(R u121 Z3039 121),Z800⟩,⟨(R u93 (R u81 Z1054 81) 93),(R u60 Z2243 60),Z3390,(R u93 (R u81 Z1054 81) 93)⟩⟩,⟨⟨(R u7 Z315 7),(R Z1393 u89 89),(R Z2615 u179 179),(R Z3970 u14 14)⟩,⟨Z580,(R Z1656 u94 94),(R Z2829 u56 56),Z4082⟩,⟨(R (R Z885 u17 17) u22 22),Z2022,(R u121 (R u93 Z3150 93) 121),(R (R Z885 u17 17) u22 22)⟩,⟨(R u7 Z1148 7),(R u101 Z2317 101),Z3551,(R u7 Z1148 7)⟩⟩,⟨⟨(R u7 Z344 7),(R (R u93 (R Z1495 u89 89) 93) u94 94),(R u60 Z2655 60),Z3994⟩,⟨(R u7 Z713 7),Z1765,(R u120 Z2911 120),Z4128⟩,⟨Z935,(R u121 Z2102 121),(R (R Z3235 u64 64) u191 191),Z935⟩,⟨Z1213,Z2388,Z3706,Z1213⟩⟩,⟨⟨Z454,(R Z1579 u29 29),(R u37 Z2703 37),Z4017⟩,⟨Z764,Z1865,(R u121 Z2942 121),Z4161⟩,⟨Z999,Z2214,(R Z3313 u124 124),Z999⟩,⟨Z1288,(R (R Z2460 u64 64) u176 176),Z3903,Z1288⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1792781 ok1792781)
