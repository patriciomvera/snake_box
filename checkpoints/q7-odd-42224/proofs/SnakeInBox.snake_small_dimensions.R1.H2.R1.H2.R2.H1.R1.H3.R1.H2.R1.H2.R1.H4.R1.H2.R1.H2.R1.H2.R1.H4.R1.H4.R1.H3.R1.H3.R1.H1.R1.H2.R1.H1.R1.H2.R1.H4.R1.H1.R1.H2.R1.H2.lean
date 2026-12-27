import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s2292763 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 117661166649416) (lf 155653) (lf 155653)) (lf 2751766563) (lf 53331750363153) (lf 679987)) (node (lf 385055) (lf 792728653582860428) (lf 51133398294557) (lf 3326223)) (node (lf 10256777044239291965458) (lf 105565532897448) (lf 9445746397715736690848) (lf 3219847)) (node (lf 2214846491) (lf 8486466157489704943750) (lf 7584194667) (lf 131952670539816))) (node (node (node (lf 4630585349) (lf 2064463) (lf 4630585349) (lf 4630585349)) (lf 30239724216359) (lf 5704933395) (lf 17249050861)) (node (lf 5435957261) (lf 62126769446959) (lf 139103322218701) (lf 3244331)) (node (lf 1677901832) (lf 1499311) (lf 4353927054535982596166) (lf 16107233392)) (node (lf 1826975) (lf 8560262142083443769480) (lf 69826572574823) (lf 17047060606))) (node (node (node (lf 1122313) (lf 131956428636256) (lf 1122313) (lf 1122313)) (lf 8486285992611741450374) (lf 531476438915366934) (lf 140754603065566)) (node (lf 7674638256168252833928) (lf 132504104607917) (lf 69825364451359) (lf 3162443)) (node (lf 7969714099905612644488) (lf 1597507) (lf 62129454243881) (lf 126454038577176)) (node (lf 53330676293657) (lf 1925315) (lf 8855513644349823500462) (lf 109964048269376))) (node (node (lf 92919001391241) (lf 8560118009301034123400) (lf 123709622493337) (lf 3227907)) (node (lf 954848893111279762) (lf 491556) (lf 53332690051105) (lf 3211615)) (node (lf 1286173) (lf 97926090784102505085681668) (lf 132506789159081) (lf 126454307012636)) (node (lf 106113677861009) (lf 15906611405) (lf 141303419314353) (lf 14228676692)))) (node (node (node (node (lf 1106053) (lf 16913072200) (lf 1106053) (lf 1106053)) (lf 335909) (lf 101553901350691461298487312) (lf 1040503)) (node (lf 1187975) (lf 1062946280693858444) (lf 51132995575837) (lf 3326231)) (node (lf 100615985504407) (lf 1400987) (lf 811043) (lf 1409159)) (node (lf 6375596059) (lf 468418346611163204) (lf 132507057873069) (lf 12886310976))) (node (node (node (lf 13221568645) (lf 117661971955796) (lf 13221568645) (lf 13221568645)) (lf 56628540137507) (lf 51132995625029) (lf 140754468831452)) (node (lf 3288604689) (lf 11215908654132681310224) (lf 121510330736797) (lf 3326257)) (node (lf 119307280507029) (lf 2089119) (lf 130857454854342) (lf 92369177608216)) (node (lf 53328528793629) (lf 745551) (lf 69826438324271) (lf 109963377180726))) (node (node (node (lf 22541666230281) (lf 16913317990) (lf 22541666230281) (lf 22541666230281)) (lf 22542605918217) (lf 999917878962077846) (lf 141304358904033)) (node (lf 369322658980085779) (lf 132503030800529) (lf 123710025195735) (lf 3342667)) (node (lf 7969822190145161560200) (lf 811075) (lf 925801) (lf 92369446043676)) (node (lf 88521357631641) (lf 5436448837) (lf 1974385) (lf 117660629778496))) (node (node (lf 86321394720901) (lf 11745468587) (lf 977398781112287384) (lf 3293443)) (node (lf 1237015) (lf 64874877435942) (lf 53332622934048) (lf 3318163)) (node (lf 414348759850500108) (lf 117111747289221) (lf 131957033337000) (lf 11544100904)) (node (lf 8265006124671624773776) (lf 663631) (lf 9445818464107209818288) (lf 15033983072)))) (node (node (node (node (lf 1204359) (lf 14362001487) (lf 1204359) (lf 1204359)) (lf 95119098552453) (lf 132506252353737) (lf 8523800679)) (node (lf 1302663) (lf 7449468967) (lf 139103322218715) (lf 3178785)) (node (lf 118209782145171) (lf 1581239) (lf 7046996005) (lf 1597575)) (node (lf 10805829783) (lf 468418346611146760) (lf 132507057627309) (lf 1409103))) (node (node (node (lf 11074183301) (lf 16913170516) (lf 11074183301) (lf 11074183301)) (lf 10847144912193109418018) (lf 50583239802948) (lf 69827176611950)) (node (lf 10805715085) (lf 132503030849709) (lf 8265136760400524181660) (lf 3326269)) (node (lf 101715631349909) (lf 1581121) (lf 1071984270166769830) (lf 10201096216)) (node (lf 18143888220177) (lf 12175328519692063703106) (lf 132507192090855) (lf 117659958689846))) (node (node (node (lf 9740061028098951421956) (lf 17047715966) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 468400752277372936) (lf 122060220711062) (lf 141303419248833)) (node (lf 84672462880915) (lf 417827) (lf 140202833862815) (lf 3342673)) (node (lf 87421711769747) (lf 46734412161093) (lf 7047028777) (lf 10469531676)) (node (lf 123705863954585) (lf 7315497029) (lf 62129722499121) (lf 16913006656))) (node (node (lf 95118293049477) (lf 15772000427) (lf 8255152219) (lf 3211529)) (node (lf 30238650343447) (lf 12416639143) (lf 123710025212113) (lf 3309933)) (node (lf 121506840682645) (lf 1630279) (lf 7449960547) (lf 13087604776)) (node (lf 3422855203) (lf 1712335) (lf 974947) (lf 16107724912)))) (node (node (node (node (lf 1597603) (lf 15435874383) (lf 1597603) (lf 1597603)) (lf 94569275629700) (lf 8265082710607389065360) (lf 7986798647)) (node (lf 1695919) (lf 1433767) (lf 139103053766813) (lf 3211559)) (node (lf 7896026205551422750854) (lf 12953510063) (lf 57181181870116) (lf 14228185172)) (node (lf 1302683) (lf 8560262142083443769540) (lf 1957999) (lf 15033794656))) (node (node (node (lf 1122439) (lf 131955757547606) (lf 1122439) (lf 1122439)) (lf 127005338443943) (lf 990910679573102740) (lf 572024230805094494)) (node (lf 14026940553) (lf 106114751766697) (lf 69825498701911) (lf 3211591)) (node (lf 119309428007061) (lf 4362469408) (lf 860263) (lf 13892780056)) (node (lf 53328528777233) (lf 1925325) (lf 132507192058031) (lf 16912924726))) (node (node (lf 92918464454789) (lf 6789194545579406164104) (lf 123709622509769) (lf 3162371)) (node (lf 86321931657349) (lf 4094058533) (lf 9371954918371161129118) (lf 3195229)) (node (lf 14698127515) (lf 4899512325) (lf 7047028777) (lf 13892812828)) (node (lf 123705863938201) (lf 15906513101) (lf 508966138500743216) (lf 1695811))) (node (node (lf 918828891648401540) (lf 130303739125925) (lf 122060556427418) (lf 3211535)) (node (lf 47832446984211) (lf 106115288719529) (lf 9445746397716005191888) (lf 3309935)) (node (lf 990879889489084556) (lf 12027736550504854511682) (lf 15906726059) (lf 116559507521576)) (node (lf 11476967587) (lf 1712209) (lf 1007699) (lf 17047249022))))) (node (node (node (node (node (lf 286725) (lf 123158724870216) (lf 286725) (lf 286725)) (lf 2751766563) (lf 62128917192721) (lf 549504032302579762)) (node (lf 647199) (lf 1062946280693907620) (lf 53332555767885) (lf 3211543)) (node (lf 87421443301523) (lf 105565532897432) (lf 9445746396616225063072) (lf 10201653272)) (node (lf 2214846487) (lf 1646665) (lf 7584194637) (lf 16912810024))) (node (node (node (lf 4630814725) (lf 2064591) (lf 4630814725) (lf 4630814725)) (lf 56628003282983) (lf 5839151123) (lf 17249050845)) (node (lf 2214731785) (lf 35737416572945) (lf 123709890863261) (lf 3309867)) (node (lf 17593863946248) (lf 1499295) (lf 4353927054535982596134) (lf 2064519)) (node (lf 1318945) (lf 8560262142083443753096) (lf 62129856897071) (lf 105565330604086))) (node (node (node (lf 22541666164741) (lf 16913268832) (lf 22541666164741) (lf 22541666164741)) (lf 8486322024707295297670) (lf 531472590289027094) (lf 141304359002353)) (node (lf 1204243) (lf 132503030833297) (lf 69825364418591) (lf 3195211)) (node (lf 7969822190145161576596) (lf 565315) (lf 7047274569) (lf 131951596797976)) (node (lf 53330676293649) (lf 1925339) (lf 9372026984762365821102) (lf 12885549120))) (node (node (lf 110511187435657) (lf 8560118009301034107016) (lf 119311307448473) (lf 3252619)) (node (lf 954846693886673028) (lf 1499191) (lf 53332689952801) (lf 3244383)) (node (lf 51131384569883) (lf 117111747322053) (lf 131957033582792) (lf 131951865233436)) (node (lf 123705863905425) (lf 14832738445) (lf 9445818464107210014928) (lf 14362001475)))) (node (node (node (node (lf 1204357) (lf 139651399532616) (lf 1204357) (lf 1204357)) (lf 2751766533) (lf 132506252353741) (lf 974951)) (node (lf 1302673) (lf 1433647) (lf 12839366271999406604316) (lf 3195163)) (node (lf 118208171548823) (lf 1392794) (lf 7181492323) (lf 12214919222)) (node (lf 6375596055) (lf 3837283095438648967176) (lf 139104127639725) (lf 1409091))) (node (node (node (lf 10000375941) (lf 123159530176596) (lf 10000375941) (lf 10000375941)) (lf 56628540203047) (lf 50583239802948) (lf 2089087)) (node (lf 5436088337) (lf 11216124826914795094032) (lf 139103053717661) (lf 3244349)) (node (lf 119307817394327) (lf 17114259631) (lf 130857454854310) (lf 11543969816)) (node (lf 35736342749209) (lf 876623) (lf 69826438291503) (lf 12214460470))) (node (node (node (lf 40133852274697) (lf 139653412798566) (lf 40133852274697) (lf 40133852274697)) (lf 26940786647049) (lf 122060287959190) (lf 141304224686305)) (node (lf 10134659219) (lf 132504104607889) (lf 140202833862875) (lf 3178833)) (node (lf 1269787) (lf 1614019) (lf 7584161833) (lf 11544002588)) (node (lf 106113677910173) (lf 6241787981) (lf 62129856946257) (lf 123158187999296))) (node (node (lf 95117487743109) (lf 129204361732267) (lf 1008925627771322520) (lf 3326211)) (node (lf 17044108140563) (lf 64874877435926) (lf 53332622835744) (lf 3342687)) (node (lf 86322065875085) (lf 954875284611965122) (lf 1925227) (lf 100066832859176)) (node (lf 8265006124671624741008) (lf 647239) (lf 9445818464106941382832) (lf 15435874371)))) (node (node (node (node (lf 1335431) (lf 14362992726) (lf 1335431) (lf 1335431)) (lf 94569275629730) (lf 123709085524113) (lf 8523800663)) (node (lf 1433735) (lf 1450159) (lf 123709890977949) (lf 3211553)) (node (lf 118209782210711) (lf 1581231) (lf 7315431461) (lf 13422878792)) (node (lf 1319071) (lf 128107668906183) (lf 139104127393965) (lf 1695916))) (node (node (node (lf 13221666949) (lf 139652204838996) (lf 13221666949) (lf 13221666949)) (lf 100616656707747) (lf 6174711876) (lf 69827176611934)) (node (lf 14026940557) (lf 106114751783081) (lf 1826911) (lf 3350935)) (node (lf 119307817394325) (lf 35738221944865) (lf 130857387475110) (lf 13087473688)) (node (lf 35736342732825) (lf 1695949) (lf 140203907735787) (lf 123157516910646))) (node (node (lf 9740205143287027277828) (lf 468400752277356552) (lf 123709622509781) (lf 1157564759124345056)) (node (lf 86321931657363) (lf 417811) (lf 140202699612375) (lf 3277139)) (node (lf 10671595675) (lf 5167980613) (lf 7584161865) (lf 13087506460)) (node (lf 123708011454623) (lf 7315628109) (lf 508967238281003088) (lf 139650862661696))) (node (node (lf 112710479093893) (lf 15771984035) (lf 14967087323) (lf 3227913)) (node (lf 47830836387863) (lf 12416639127) (lf 123709890961617) (lf 3211631)) (node (lf 121506572181645) (lf 56630687899719) (lf 8255299691) (lf 109962437656616)) (node (lf 6644097059) (lf 1695943) (lf 974931) (lf 2064451)))) (node (node (node (node (lf 873787397950718084) (lf 15436734566) (lf 873787397950718084) (lf 873787397950718084)) (lf 1368103) (lf 8855446076609906966672) (lf 7986667575)) (node (lf 927837191354318982) (lf 1958063) (lf 123709890928845) (lf 3227943)) (node (lf 1253401) (lf 12953510047) (lf 59380607778852) (lf 14362402902)) (node (lf 14966579355) (lf 7969930299079227113608) (lf 62129856929895) (lf 15436447846))) (node (node (node (lf 1237127) (lf 16913186902) (lf 1237127) (lf 1237127)) (lf 127005875314855) (lf 1761367) (lf 17249067247)) (node (lf 11879587985) (lf 97318390276241) (lf 53332690001951) (lf 3227975)) (node (lf 119309428072601) (lf 35738154827808) (lf 7047274569) (lf 116558433779736)) (node (lf 53330676293661) (lf 1794255) (lf 140203907735727) (lf 139650191573046))) (node (node (lf 92919001325701) (lf 8560118009301034123428) (lf 123709622509721) (lf 3187075)) (node (lf 117108525703317) (lf 4026941476) (lf 9371950412022486253726) (lf 3244381)) (node (lf 10671579283) (lf 5704884293) (lf 132506789404873) (lf 116558702215196)) (node (lf 106113677893777) (lf 14832738501) (lf 132507192107241) (lf 1597519))) (node (node (lf 253969) (lf 130303739125901) (lf 1810525) (lf 3244303)) (node (lf 47832447049751) (lf 106115288719513) (lf 8302034753247350751392) (lf 3342703)) (node (lf 990878240020267148) (lf 127008023060679) (lf 16040943787) (lf 117659019165736)) (node (lf 11476983971) (lf 62128917192781) (lf 1007667) (lf 13422420040))))) (node (node (node (node (node (lf 286739) (lf 126457259802696) (lf 286739) (lf 286739)) (lf 303139) (lf 101553310987325458780586000) (lf 2072789)) (node (lf 647215) (lf 1062946280693907596) (lf 53332555767837) (lf 3227927)) (node (lf 100615582834835) (lf 101717040758936) (lf 843875) (lf 10470088732)) (node (lf 6375612447) (lf 44535120453701) (lf 1639371844329750604) (lf 139649252048936))) (node (node (node (lf 10000343173) (lf 17046683727) (lf 10000343173) (lf 10000343173)) (lf 56628540153895) (lf 102157552558725185994768402) (lf 141304224653533)) (node (lf 3288473609) (lf 62126769446953) (lf 139103322218653) (lf 3178801)) (node (lf 2147688456) (lf 2089143) (lf 4353900032388126785574) (lf 17046757502)) (node (lf 18144022470681) (lf 647245) (lf 69826572574767) (lf 12214362166))) (node (node (node (lf 40133852209157) (lf 139653010145376) (lf 40133852209157) (lf 40133852209157)) (lf 1384489) (lf 531476438915268630) (lf 141304359002337)) (node (lf 1812127763) (lf 106114751733905) (lf 105784551419033653416149022) (lf 3244363)) (node (lf 7969822186296669536392) (lf 581699) (lf 7047274537) (lf 16912678936)) (node (lf 87045020344130017658339344) (lf 1053962173398220994) (lf 9372026984762097385646) (lf 13893107776))) (node (node (lf 110512261177481) (lf 1400875) (lf 123709622395033) (lf 3260675)) (node (lf 954848892909928580) (lf 30239992635415) (lf 53332555735073) (lf 3277151)) (node (lf 51131384602653) (lf 112713432342661) (lf 131957033582760) (lf 16912711708)) (node (lf 123708011454617) (lf 8707854109071898083468) (lf 9445818464107210014896) (lf 14362894422)))) (node (node (node (node (lf 1335429) (lf 14227767375) (lf 1335429) (lf 1335429)) (lf 303109) (lf 123709085556881) (lf 974935)) (node (lf 1433745) (lf 3288719399) (lf 12839352759550854397980) (lf 3244315)) (node (lf 118209782161559) (lf 4362575901) (lf 6913024035) (lf 12886007872)) (node (lf 423355959239458838) (lf 468414498119122952) (lf 139104396091597) (lf 1597612))) (node (node (node (lf 11074117765) (lf 126458065109076) (lf 11074117765) (lf 11074117765)) (lf 10846928735012546469922) (lf 6174711890) (lf 69827243663455)) (node (lf 5436219409) (lf 97318524526761) (lf 139103053652125) (lf 3277117)) (node (lf 101715094462601) (lf 17114259615) (lf 1071984270166769830) (lf 100065759117336)) (node (lf 53328528793625) (lf 876611) (lf 110620845065368920025317422) (lf 13893025846))) (node (node (node (lf 40134926016521) (lf 16913399920) (lf 40134926016521) (lf 40134926016521)) (lf 468400752277372964) (lf 118761685827734) (lf 141304224686273)) (node (lf 10403094675) (lf 8855301943827497287824) (lf 140202833862871) (lf 3211601)) (node (lf 1270064574955225115) (lf 1630403) (lf 860233) (lf 100066027552796)) (node (lf 123705863954589) (lf 7315529805) (lf 62129856946225) (lf 126456722931776))) (node (node (lf 95118293082253) (lf 11611234467) (lf 1794139) (lf 3350935)) (node (lf 30238247673875) (lf 531454995955236886) (lf 53332488618016) (lf 3178861)) (node (lf 121506572230805) (lf 918844288368394372) (lf 7449976939) (lf 105564391079976)) (node (lf 1335331) (lf 778319) (lf 9445818463007429755056) (lf 15436636262)))) (node (node (node (node (lf 1335443) (lf 15033172047) (lf 1335443) (lf 1335443)) (lf 92370051022980) (lf 132505178546321) (lf 8523800631)) (node (lf 1433759) (lf 11745452199) (lf 139103053766869) (lf 3244321)) (node (lf 6715326495144419672198) (lf 1581215) (lf 59380608024644) (lf 1105999)) (node (lf 14966595743) (lf 128107668906181) (lf 1135039063399416012) (lf 14228488276))) (node (node (node (lf 13221798021) (lf 123159664394326) (lf 13221798021) (lf 13221798021)) (lf 127004935774371) (lf 14832836821) (lf 69827176546398)) (node (lf 10805715081) (lf 132503030849705) (lf 53332690034775) (lf 3178821)) (node (lf 101715094446217) (lf 4362567728) (lf 1908841) (lf 109961363914776)) (node (lf 53328528777241) (lf 1679555) (lf 132507192090799) (lf 126456051843126))) (node (node (lf 9740205152083120300036) (lf 128105521160357) (lf 119311441764553) (lf 1157564759124345024)) (node (lf 117108257235091) (lf 3691405347) (lf 140202699612319) (lf 3342675)) (node (lf 120407194837147) (lf 5704851525) (lf 7584161833) (lf 109961632350236)) (node (lf 88521223381137) (lf 14027432133) (lf 508967238281003056) (lf 13422362691))) (node (node (lf 112711552966797) (lf 1053937981860438178) (lf 14832853147) (lf 3326217)) (node (lf 47832447000599) (lf 12282290327) (lf 123709890896033) (lf 3244399)) (node (lf 720662262378037388) (lf 12027664488512367419458) (lf 4501501009324950700074) (lf 11274936360)) (node (lf 3615787041520735256611) (lf 1827023) (lf 974899) (lf 2064579)))) (node (node (node (node (lf 1089541) (lf 16107044943) (lf 1089541) (lf 1089541)) (lf 25841275035683) (lf 5839167571) (lf 8523833451)) (node (lf 1187857) (lf 1450033) (lf 139103322218709) (lf 3309863)) (node (lf 18143619768329) (lf 17114341551) (lf 1892455) (lf 15033491552)) (node (lf 1302679) (lf 8560226109437932765320) (lf 69826572574827) (lf 16107536496))) (node (node (node (lf 1368199) (lf 139652339056726) (lf 1368199) (lf 1368199)) (lf 100617059360931) (lf 52232641372183) (lf 17249067231)) (node (lf 14027071633) (lf 132503030833321) (lf 69825498701855) (lf 3260743)) (node (lf 119309428007049) (lf 17248559265) (lf 7047274537) (lf 117657945423896)) (node (lf 35736342700049) (lf 1925327) (lf 140203773485287) (lf 12885450816))) (node (node (lf 110511187370117) (lf 8560081976655523119240) (lf 119311441666201) (lf 3195139)) (node (lf 117108257235077) (lf 491570) (lf 1843297) (lf 3277149)) (node (lf 14698111123) (lf 46734412128261) (lf 132506789404841) (lf 117658213859356)) (node (lf 123705863938193) (lf 15906480325) (lf 132507192107217) (lf 1695939))) (node (node (lf 385041) (lf 130304007577765) (lf 53332555817045) (lf 3260687)) (node (lf 10256632915856673923090) (lf 101717107875993) (lf 9445746397716005191840) (lf 3252619)) (node (lf 990879889489035404) (lf 7896134315035445444742) (lf 130857723322538) (lf 123156577386536)) (node (lf 93469629776035) (lf 53331750395921) (lf 811091) (lf 13893173320))))) (node (node (node (node (node (lf 1161964990027153412) (lf 131954818023496) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 2751766533) (lf 101553901283135817486237712) (lf 2064596)) (node (lf 1216014783430770704) (lf 1062944631225090188) (lf 53332555702301) (lf 3277079)) (node (lf 118207768879251) (lf 105565532782744) (lf 876643) (lf 11275395112)) (node (lf 2080595991) (lf 44535120437257) (lf 139104396091627) (lf 12215222326))) (node (node (node (lf 11074084997) (lf 17047347326) (lf 11074084997) (lf 11074084997)) (lf 30239724199971) (lf 1744981) (lf 16980484317)) (node (lf 5435957257) (lf 62126769446929) (lf 139103053717709) (lf 3309873)) (node (lf 101715094462613) (lf 2089135) (lf 131407143297191) (lf 85772107743256)) (node (lf 35736342749213) (lf 630851) (lf 69826438324327) (lf 13087719478))) (node (node (node (lf 40134925950981) (lf 131956831289446) (lf 40134925950981) (lf 40134925950981)) (lf 26940786663461) (lf 122060287959238) (lf 141304359002305)) (node (lf 3422740499) (lf 132504104607913) (lf 105785658223678075989245982) (lf 3260747)) (node (lf 7969822190145161576584) (lf 680003) (lf 57731273269289) (lf 139648178307096)) (node (lf 87046200935750735069642768) (lf 1679437) (lf 9372022478413690945710) (lf 116561118134336))) (node (node (lf 110512261243017) (lf 163830319898658) (lf 1008925627905638600) (lf 3285391)) (node (lf 954848893111279748) (lf 30239925518358) (lf 53332622934096) (lf 3293535)) (node (lf 270233571774644236) (lf 117111478853765) (lf 128108541313192) (lf 139648446742556)) (node (lf 123708011454609) (lf 1695823) (lf 8892402629997261095088) (lf 15033172035)))) (node (node (node (node (lf 1597573) (lf 14228774996) (lf 1597573) (lf 1597573)) (lf 95119098552483) (lf 132505178579089) (lf 974903)) (node (lf 1695889) (lf 7449485359) (lf 123709890978005) (lf 3326235)) (node (lf 100615985488019) (lf 173727132655644) (lf 6644342821) (lf 1105987)) (node (lf 10805829787) (lf 468418346611163144) (lf 139104396091565) (lf 13423181896))) (node (node (node (lf 13221601413) (lf 131955623329876) (lf 13221601413) (lf 13221601413)) (lf 10847144907794660253730) (lf 5704925252) (lf 572024230805094494)) (node (lf 9731940489) (lf 106114751783085) (lf 9298167940976811344076) (lf 3309885)) (node (lf 119307280507017) (lf 1144019870683611294) (lf 127558852591782) (lf 105563317338136)) (node (lf 53330676293663) (lf 876635) (lf 110621361578709332567638062) (lf 116560447045686))) (node (node (node (lf 40134926082057) (lf 139654083887216) (lf 40134926082057) (lf 40134926082057)) (lf 468396903785332744) (lf 999917878962077846) (lf 141304224555201)) (node (lf 10403111059) (lf 450611) (lf 123710025162911) (lf 3244369)) (node (lf 1270064574955216914) (lf 1613893) (lf 860201) (lf 105563585773596)) (node (lf 106113677910169) (lf 6241755205) (lf 62129856716849) (lf 131954281152576))) (node (node (lf 112710479126669) (lf 129204227498147) (lf 6376104027) (lf 3178761)) (node (lf 47830433718291) (lf 64874877337622) (lf 123710025212121) (lf 3244397)) (node (lf 121506572230797) (lf 954875284410613892) (lf 8255283307) (lf 11274838056)) (node (lf 2617548835) (lf 909391) (lf 1007735) (lf 16107044931)))) (node (node (node (node (lf 1597587) (lf 15034081376) (lf 1597587) (lf 1597587)) (lf 94569074278532) (lf 132506252353681) (lf 7986798679)) (node (lf 1695903) (lf 1433771) (lf 121510733455517) (lf 3326241)) (node (lf 7895918115861830975622) (lf 2089153) (lf 59380608024612) (lf 1695879)) (node (lf 10671579287) (lf 128107668971721) (lf 1080994218401956012) (lf 14362706006))) (node (node (node (lf 7231862348606289805445) (lf 126458199326806) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 100617059377319) (lf 121510330671253) (lf 69826908110942)) (node (lf 11879456905) (lf 132504104607919) (lf 69825498701915) (lf 3227973)) (node (lf 119307280490633) (lf 4362567712) (lf 7584161895) (lf 10201194520)) (node (lf 35736342732817) (lf 1794253) (lf 140203907735783) (lf 131953610063926))) (node (node (lf 84122371432581) (lf 128105521225897) (lf 119311441764505) (lf 1157564758318907584)) (node (lf 117108525670547) (lf 3691405331) (lf 8265145767599913156766) (lf 3178845)) (node (lf 10537361555) (lf 46734143692805) (lf 62129453998121) (lf 10469629980)) (node (lf 106113677893785) (lf 14832771277) (lf 508967238012370992) (lf 13423370312))) (node (node (lf 918820095555379332) (lf 95119232770189) (lf 14967070875) (lf 3162383)) (node (lf 30238650327059) (lf 101167352037526) (lf 123709622460577) (lf 3285391)) (node (lf 990879889489084564) (lf 12027736546106405347394) (lf 16040960235) (lf 13892911144)) (node (lf 11208532131) (lf 1958095) (lf 1007715) (lf 17046683715)))) (node (node (node (node (lf 2483101701) (lf 16107823216) (lf 2483101701) (lf 2483101701)) (lf 30239321546787) (lf 6107603027) (lf 8523833435)) (node (lf 3288473613) (lf 35737416622121) (lf 123709890928797) (lf 3326247)) (node (lf 2147688470) (lf 17114341535) (lf 61029808136231) (lf 15436144742)) (node (lf 14966579351) (lf 8560262138234951729288) (lf 62129856929839) (lf 2064556))) (node (node (node (lf 1630343) (lf 126458870415456) (lf 1630343) (lf 1630343)) (lf 127005875298467) (lf 531476438915366982) (lf 17114718431)) (node (lf 14027202705) (lf 106114751766673) (lf 69825364451415) (lf 3342663)) (node (lf 6789122479188201341064) (lf 1153027619828400288) (lf 7584161895) (lf 123155503644696)) (node (lf 53328528744465) (lf 1794243) (lf 131407411994799) (lf 13087801408))) (node (node (lf 110512261111941) (lf 8560118005452542083208) (lf 123709622493385) (lf 3219847)) (node (lf 117108525670533) (lf 409636) (lf 53332690051153) (lf 3162463)) (node (lf 981871590655615122) (lf 5704818693) (lf 128108608430249) (lf 123155772080156)) (node (lf 123708011454621) (lf 13758931085) (lf 132507192074417) (lf 14227767363))) (node (node (lf 647185) (lf 130303739076749) (lf 53332555816989) (lf 3293455)) (node (lf 10256777031044749778962) (lf 106115288604825) (lf 9445746397716005126304) (lf 3187075)) (node (lf 1302559) (lf 8486430125394151096454) (lf 1941613) (lf 126455112319016)) (node (lf 1351717) (lf 62128917192777) (lf 811059) (lf 116561655005256))))))
set_option maxRecDepth 524288 in
private def p2292763 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27ae28b89e98bfe0b7a4f3c2bb01350ac616182b101352236031888c8de712cc31946c3876216b436187010de52796184828093c708244b149e187c20f8c14249df802200ec004803901ca04fa4eec10d0891276e033814893b3082439449d787ae0f842f449d5883e180a4e3c9c705d519b61d8866d0d2d273e4e78086870b139c1c2843e93a718c42cc853293a3166429641c5810e07144e7c6770dfe1a424e6c5990bc9272e1fa83f10a01272614485790501113e1bd844e938f03a40a149c581d201040a0467d8dee19f24e1c43d0a4927060ff886e90fb182443e49bf859e08624dec60d0c1e1ec2446c415111926ee16782e8935b01b40ba49a3934626b21b7c34b06dd26e601d80390e0a238c38149b78ab616dc2f549b5859e22024d9c37b088d26c610482de935f067406849ad8bd617b41f08577078926ae2398446925f182449749a981d211024d3c3db07ae0e624d2c31b0632026a448c60f0f69156644885590a861dfa4d1c34b069a0e62448c8910ee50ace16282b286570cac196809a934304340a3499f80c203024cec3f707e217aa4cdc41d088526662fa82dc932f03a4259844a932b083c1368280932709b40fe499182ae05da4c7c2390b7214aa4c6c2c900ca098217ac2f504c1262e2db855b0a55261e0368986931323cc47b898783aa05f232cc6ff0cb2001a35bc6fd0d6d261614685d48ce71bf433949838b6e14a24c0c3e300ed25864b082dc92ff163c14446c98d920ec24bec2090a96094a4bdc605106525e6200838e91730bdc14c88b892ef1c9441388f292eb18144284973824a25c616f804103fe09624b7c355085d25b6033839e8a1b142c286886a92d70dec29449698bf210b24b3c0f101da21da4b2c20910dd24fe1aa893e92c70b7c4b0c6010859257e07a861b05d525761b98524855f0afc157809a8d4b0aa435280868cf319e4043495b86e62566282852092af01d41434955880e254e04386cb0dfe19da4a8c593124d253e0dd833a929b1214216494b883a10b24a4c3ff09d9251e23d8432928b044417b487d8c1e1eea362c6c507611b061d8887d0d81250e23d893292831074215493f8a0a145249ec10d089924ee0e0811e9273121449949378a3217f4217493586aa22ca499c355086524c60da804f024924be305884a925b07fc16f492b858e17b2363c5610bd9199e1d886670d8d24a610d8524924f01d41444925844a1492491c5f70a2d24862eb83890b320dc4299491f84e20a1a449c1d1112524761ff838e910f043417b42198c32221a109c213001a086248dc0cd08ea057a48cc1950176026a48bc5b3122b161c2f149138992111a15ac2b501350d9e02e8367073d0ade16582b70135244620a809a8cb7196c36083b0921f109c303490d821a2322485c5a1097217ba484c5050a2d241e17582e901f208ac1148876920b1c0432e4903854e100c2ec437d8702157c1be49018aee0a6c2e148ff814a028c19c48fd8ada15c428a419b833611dc26c48fb883a110231bc38d014e0e2231ac2dd0c0210ba2f7c6370bde18d247cc5f50bf618ca47bc06d11e5239e15c88e691eb0ab412c48e388ca238a479c3210646026a478c29904c123be1bd845091db055c06848eb8d860ec2474c55f0f99219e193886691cf083c12c48e584da0c2a471c1d9028122fe23188be8cdb19b436448bd862622f2470c4b90c65234e185819311a5237e06d814091bb12940ec88db8822119428148d98c0a1d9246bc31d063e026a46ac26103ee098a469c2970135234618682e0919f0af42c785ec919b08ec12f48bf88ca117445f48cb8d0e1af637b86bc91930dec22648bf917e20aa463c23305ed231628285390a31230e00d88c186960d341cf48bf916620d245ec315013522ee14988b98326026a159c2b30135085e131826103ee085a45bc3a1073e0f541b748b583ca0502459c41d085d22c61bd852e8d171c0434548af915e0ae415e87ce915f1e24163879c915b118c06a81449157121421948a985fe0ae412c47e18fc2006a453c719101e026a452c6450f95228e16385e491430b1c2f5489f810e0ec433c889d8e021b0a08bc2f7033a045a44dc485037613a244cc2250a8a09320cbc197019e045244bc4b909d1225611285229127078c04d48918a8a2012447c08700aa19dc37f866e8d03021c33686808adf15bc404488d80da0302445c1fb048522260e981e70135221e11282e8910b0d3c21748838c322172440c20905b521fe02080c090e3070419b4663882e13fa2b7c56f0cc5197e03682888adf19042db88050c1618143ff87130ffa1f5c1bf85bb0b920b3c2b78871100115be16785390c1614143ea841d05d60ba430180f901f608ac114865f0ade0b7c1068513000e10ac32c83d310fb196c43dc6ed0b09197e38987fd0ff61f5428b820d000e197432f8679010e0274433487983760cda43bc007010e1974380867890eb0b3c331c3250f51198600386630cc121ce16782dc90e3114407482ea90df0b3c16f486d86b621ae00383b10cc21bf4362486985fe0cfa433c3290135219604382ab0d4b19dc37f86a490c70c24142486183ba073404d485f8aba08ec13043c18782006a42ec2250a4617fc17445a38456168c291485b81f612ec42cc4410c020baa42bc3fb090e13b242ac5490a72211a429c5490f6d) (q (ReplayFast.packedGroup 6 0x2b9e28a8ae58bfa10aa2b8c5710c050afe15f865e95c716d42f44ae18306062c2744adf85220a3c1264add851e1b0a56dc50f0c052b66283851495af169c2904ad58b661902569c6c50a121982568c751113d297e52f889e959f0a7c19a4acd86be082c49b4acb883e10aa564c6cd080d2b1e0de833a958b0a742ea4ac38b3a18c2560c3e907da139a55fc347068610aa55ec6cb08092a662848a989577166c2904ab985d228241754ab7837a19a255ac0430416094a559c071006d2ac612981ef04a12abe0da811e94bb293c52e8aad8b061b52555c0eb023d2aa62c185810a261b243358aa7884210ba4a9c5d50bb20a444a98404954b16642be4aa39046006400780170f191f6e40787da943f287c550c58f0b262a7e40f8019001e005c00d4a9d8c1a23ea54dc20913d52a661018516952f06e42764a318bb228c42018678952b299c2168a7d94fe29f2549c24d003e0942548c47d09d12a3e323864f1089229645287d2951b2a34427864b10892a36322864310812a2e1f483ef0bad2a261e583c908652a1e0e08a848d5f001c3574a8587d20fb42754a83904a191c3e14a8187f6120c2734a7f885a0f3c2174a7d8cce1b742454a7b94ce19dc33e86d70dca131420e88b3085a0f3c2454a798c9e19344204a77879213b253ac165085929ce53384c494e30d1c1a1842e94df29bc3e986430f9d29be323864d109d29b637084c494d70a8c0de833894d306ac0c5811e94cf107c237842c820312e40804a65883a1084482c9050201298e0c2863294c30fbc1f6862e946317642ea83fb1461297e2d2863094bb293c28d835b0da929663bb8a5894b7160c3624a59801e006400b86f694af091c28c4a558b4218443174a53819a038a528c4eb0b9e17ba527c5810a0e145a526c41f08fa10b2525c5d709c617ba524c59d0b021752523c04102491f6e00787da948b0cfc18d82ae94371f1450d4a0b801e282a521c34f07f20e72520c5050a7a145a51fc4070cb61b2a51ec0e9024128ee0e081b30ebd28e63d68019001e005c3b84a378532090251ac3550a3128ce23e84830d9128c62ce86d491c3184c47049f58c2227d2517c6690d760dda516c619044a14f4282852494570d5449b4a298332068423c4a278b1e18a2512c049037e0492511c04f0aae094a510c42101da032250fc7930f3a1634507c00f141d2876210842c9437006400b800f0ea528663258628942f021c50ac6f90b59284e1fd889e942312cc1b88448941f005c00c86e8941b0a9419c4a0b8032005c37f47db80321f6a504c221043e259a503c5bd0a5128162a7877c940701b414049a38fce205443b499d8b7a15f2475c26d041e08cc0fe410381aa0414081813f0642018404d4595806a1652445c063082a03023fcc2d105a619823fac05901811fc615f88bc8207040c0ad80d08fdb052409f845702311fa610487488fcb0b3c17547e182ba0efa3eec80f04da09c400787db802e1c623ebc26904da1b7c04d47bf850a0a042c48019001e085200dc72100351e9e38e87be8f1b1c8c3d347338e061cca3b8c70b0f191d4e38687708e331c643f047058e361d4a380c71f0e011bfe38286fe8dfb1c9437e46f78e0e1bda374c7090dd11b9e38986e686fb0fcc1be43c58e2e0f12359c7150d650d3601f834c86831c3c1a04711807a222a1c0c3f307010dfe1f9837e8dbf1c5c36f437987d60de21bbc3eb06ed0dd61f5837486f30d141bc4377868a0dda1bac34506e90f1638883c4803300641e2400f801e0f1200bc0170789006e3f8801a8f7f1fa400d47a78fea006a399c73300351e363d3801a8ee31efc00d47538fca006a380c7ed00351bfe3a9801a8dfb1fe400d46f78ee2006a374c78d00351b9e3eb801a8dbf1f7400d46b38fb6006a1dfc3bf00350d361a6801a86830d0400d43b5876a006a1a5c34b003519ae359866a8d631acc35846a98d661aa234fc6b30d3d1a5e35986968d1f1acc34746898d661a2233ac6b30ce9021e3748086800f1ba400346d98dd21b9a332c6f70cc91a6e37e869a8d0b1bf434246bb8dfa1aea36ac70111d51976380865c8da71c0436c46778dfe19da33fc6ff0dbd109636a84248cf71b4c21240878cfe021a33bc677010d19a633d8086800f19a400346658cca001a335c66b000d241e30b8906920326744d1485b8c36216a361c3ef0d8514361a4850c91830fdc48048b7918222da2d1c6190b4526362b0898c86cf118c1b3491f8b16247a48bc643122d242629c890886fb0d341be4425868e10922d7c3ef0b5d101e1f484068b5b0fbc2d644c787da131a262c3ed09890d861a18360880b0fa4202440987d210224c7c55d131d24661fa891888330fc420c441b87e2106a08cc03b0231045601d811491170a544454241807a09022e0c3f70b81090e01e824289b30fd426c436b86960daa1b6c34b06d9170e1fb85c28b8b0fdc2e244db87ea136a26bc3f509ad0e061a683808b8f0fdc2e3437f869a0dfa48dc16d1235066e1fa819a832f00ec0cb4a018b4227fe282852292db0dec4b649fd8d0e19f633e8086920b001c482868293f7108430145958b2a0a2244ec39d0ff90ec626283b1113a1b8232ec65d000d27e602c825893ef01041aa838c93eb168431849f381d21132137c26f050527c61aa838893df0d5428d48bb817622ea4f6c5ff0a2d) (ReplayFast.packedGroup 6 0x66404d47bf8b26162c00c454b850a16443df45378a6e14f42a588468a6f1e0429b877e984b01344bc4c238012004c3734c2182b223925cbcb05172e0b7a592cb250a413026604878717f61ee260fc54d183b0d545cc4c1b82b205e260cc5870c51305e0388288982b021c37c4c098f72193425284ad1812126451c8c1503fe08243b58787058e0a0c15f857b0bd217942b08418982b11ec3dc84ab1827258c3d74c11858e0cfa604c3e11811303e0ff8c0d88f6258a605c2690501302624c85871471301e10382010cc1301633a86be939f273c0e34c038c62167454a4c0191f208624c9c20f13252fde18581a117ed2ffe2c8858915452ff60ac817a97d309c42c485b10af92f660ac847897af15242eb4b338b1e1e82593c3e9164d297e30a8a5e824701240914a9594e22a52580c347160116561b48594820700440814b25868a2cca532c34714c9298625c8b2494bf298452f45cf87d2173a574cabf15d1254e545895294f70fb453d4a9587da2a52580c5fd16011656017859497430d0c5ec4b718be62e82309c61317ad2cee1f78b3a94270fa45094b4d87da2d3242cc61b10b12c4e30d8b1282070bf40814b3387da2fa235ac3430d692446321891095a31d5c56848b9979e22e2486c45d1219288629b8b32924f164449349f985ae288249fc2bb13f114ee29d893e9543156c5b84a8f8b162a82452ca8f11492fee3268a26941f1e4c507437d807e0df21c0c03f07010dfe01f837e97f305f40bb807102ae1bf25f7c827001e2fba57ac46515e92aee20f84210cd62aea0fdc1fb04812aee35f86c906ea2aea2a0c541054a09325fbc297065d28d6282853b14692fd6138830a97e703d45574bf187fe0e221acc359041a14625f7c8270032005c37e45cf8ba2173a5f6c5350a5509d62c5862882bb057400a83c304ea0c2a4fcc21113f12cc62bf8b3097d711441c9844a916308ec2af88b097d312e425b8afe97cf157c2954b97840a2e5a08bcbcf022d2f96256862897c70b1402c826297c304442284bdf8802070c2764bdd880213aa5edc15702f5257629d850512b92f661a9835910d52f5e25c88e10bf210fa5eac19d05ed2f4e0d0845097a3066c2284bc187722f0231fc63f08a12c5e0ff8b16979f00ec01e82f6979b0aec02c8bcb8422098a5e4c41507392f1e11d82f6978b18442d58630978712142744bc1878612c25dfc6a90d9109d614b8274977b185433c8bbb897a18ca5dcc5050a6e145a500c61114012ede1fb83f50c812ed62bb85c69767141429b85229763019c1314baf80ca098a2e7ca130b9e15d25d6c52b072614ca5a1c23f05ed00960a18025028d00a6014836e8aa315445a14bab8016005410a40b784b602dc12f4ba9878615ec18580cf02bd279e14989e6974f0c343e84a0b901624e441947598eb2282a5d2c2a506692e8e32688a08a63157c1bd8530974317e43798478973f0a5c14c81fc822b005c00c834d0e0a1334228844708b604525cec0cd08f109be2c4826e9737082416982de973310bc2fe8514972f144c554841f085d11fe23f84b709d119ee362867b172b18743014b93843609625c8c3ff09cd2b4e2838ad2971f043422b844c971b15fc5c5c47b0c512d8623f84b709cd24465b082b7063a24425c4c34f13d2146235ac6590d6a0d825c3c20905c12e16186848512c1233617e88cc95df0dec5774b8385fa04240a34b8185fa217a5bfc149032205125bec69b0cd12dee147828d0a452de618682dc96ef192c4674b49841a2d225bac2db0bfe14625b9c2050cc12db60ed8b6c96e316c44b54b6f8b6214aa493c2bd124d2db60e5809a96d71154223407982ee05d41f18078922326dc5b08910939b15d42b089cc96d3029405385d896cf075c4344b65890a258a5b1c4cd0c9219025b0c5b7034219025afc0a7014613aa0aac15508f12d761b9843e96b70d5431a4b59859e0b6a5abc2cf12bd2d561b98444824706fc09148778442087c43b4b53833e04525a8c61513752d3e167833505d2091c16d4b4d897612d444f4aeb89662baa5a5c66916931fe416e4b4793da0b6a5a2c7f90c052d0e1aa8afa9683082428d4b3f8a9608241264b3d83fe0b8259dc5a50b3a227a59cc537166f184459ac5a112b1280629b8a009667184c4adc5a112b52cc61a78514965f0ffc2754b2d861a0cda595c3db06dd2ca627185d6964f173c509861d0c612c9619c85ef11c206bc0e185a50b3a187c44f8a3114260f4c2734b1d8c3a2c72591c41d087d2c8647c82e8963f0a8419c4a5b8b02296a58ec61f113d2c6e3fc82de9633010458bc29d04b12c5630f862e9427100c5094b1381ea257c3008440948308245204b1186e614822abc3ff0aae175a073c1c106710386070800b01cd2c3e0ed82c5067d1abe357830e961b0a6c2e04b0b8b46259a2a3c3730a8d288e1528a2295d72bac3204b09835e0cda583c147028a07540724b018be6107421085250cba1ae41ba4295852a2c02582c20d05bd2c0e30a87e4960307ec13a42b585920ad257dc20913d22bea57fc37515fb1aec3624afb8412146257cc5830b0221aa57bc11f132e13a257ac41107452bce2fd863084e709cc0fe4af181e603bc43b492585aa0b5c32e45478a8e24942ff8218924b18644924aef899a111a576c6150c652bae2cc852095d310cc5268351113d))) (q (q (ReplayFast.packedGroup 6 0x208c4b287ad01e61ce40478a0d036615540de81ab064a209c30482a50fb20f9c1298583041210b45cb8abd0bf60f92129c9650f5a023c2aa8acd0c121f5c26e82a50fb20f9c2ea8a990b4a2bc453d88fa81e70fdc19288270fae023c12285c907e62834079845b08ca204c3fe85691442094a079c1a307e20fd440f84fb102611ec24e80f2903f0fcc1fa89dc8faf023c1528555102e1f641f38325104e29843eb88128f2701c406c817c80a719cc02945298972226a047c08f1045094e294881a811f023c4f4881f07e20fdc2f3829d07e61e4c15e87770c0a14a4407881b0a9e08244628253069e0d54020889c943317dc291408f976e208c04789e9103e192c1dd83bd0766181440780990eb2286423d830d12c128664f48a19103d02662528628812f0c3443c408f976e1e4c04787ad103e27a41f883f7012e17a415e89650eed025e5db881f10461e4c04783310132025c321832e811f208c04787d7902e3084074810d12761ce2047c08f102e204c40f8a4b104e07fc38bc4b90bc323e416f408f903e304c40b8a4b104e27a438b8813011e178431486050dbf11ec079c94b101d023e4f483bb011e0ef41d9828901e61d6403b830d00163112079c9e9050609b414484b900e21b7c0ab88e10bde17e430e861f088203a4079873901a60342079c7d907ce0704079833909d213ac14783cb015a227a38bc9e90e2e0fcc1dd8097011e0ef41fa83b317c2311c186875918920a0c3eb8288989327a440f85e1057a18143148777101e11ec4f14c4787ea0fcc5f089e9188b1c5c1dd8097011e0ef41d98335066e0a740dd828305121d643ebc0710fad310e02986730cd131060ab82f301a130fe14e8334987b070c3404c3b844a0b9a613c0e91841305e1088c16976f1f144f4881f07e20fdc5db882298430fcc1fa8450976f19345db85e8982718245258826976f0b043c949cb83ca272a5c4c209049d292e3218bb693d30eec1de8a1f1045279e19287ac932f0b5c07682ec91cb11ec27c487f895a126400c45c5853617122f8cbd50642026a03cc1170026003404d815300f114de2a7878085df068c19c42e785de17d417343e58c66298c2378b3b059b29c43ef42878bfe17c4174427f932e18ca13ec6590cdd07de5258338822f308408b81f70f7e2ffc42641f7822e004c136827f050e0a1410781f70f0621341588323186d07de136801304fe0a143f88287041e07fc6108c2705261e04166854f017e07dc192884f0c122e220fbc86f0f6d045e00981f704da219c13f832913ce0c9418b8117184209f43df8287050a07fc05f85490a6e00642be863b0c5211ec4378c1284fb152413687d10f061ee4152833903460f9413e89c1050d09f6136827d0412093410d81fc87cb0a14140857f03fe176412983f910fd07de610826d04fe23940fb8995050a0a042bf87bf03fe21443c185490c1230c45a085f70ca907de61e8555022e3084136827f053a27a413e820f03fe07dc2e483e5106630ec41843e5987a1554610826d04fe0a744f4827d041e07fc0fb85c903da30fc4288293059a027405f83e5003215f42cc87f70aaa17242ea85d70b06303413a865709ba0b7c2ff82d30a320d7c1aa865d0d9a10121f2c4ad07ca0d3c49b4c3f987a155414e89e903fe23941298a8b049a182413e820f03ee17240f6833911fe2af42cc85a50b4230fc3f98c4110de08c2620c6990d3a2974043861f14c530fe13f826d18420a4c16680bf0afa14dc00c4abd9516293c30485d517ae18c452585830bee187c28c834306aa196c55e4c3d984209b413f829d13d209f410781ff03ee17243c187850a9230ee3048293059a02fc5c4c537003215f42cc8aa58c6217ec16f49e991ca3084136827f050e15fc3df885113d21e0c4f38153061527a630485490fe620842ec85d50b4a168442481fd043608fc1288a930f72029c17482ef067224940c1867891cb07dc2e48c2104da09fc3e887d3061606644f3876d0f7e0a1414e8293059a02fc2a486090f7a1f0c3e881610412293c29b8019154a175431885830bf6187c16d86670d5a0c3a29bc4ad17120f920fbc013184209b413f87f1132a0a143df828103fe23943c1411784da09fc29b8c35186607dc0fe81ff022e23962a789e91861195631982a506722cfc12985d90156298c1c383c909c6254a08bc013052609fc45d88e50332026c05f82b104da14dc0fb81fd04fa1fc414e8c351866181461080150fa221342a78c3b064a19544288339187a05f406d8307173e045c42184530a0530f624f84a9108600645528a4a9877181413681f703fa07fc61cc86f0f7107de29b8c3504fe30cc302801304da086c0fb8281053a23940cc82b1167e213261bc9650f7130d611a8992986718143c149e78026279a618c285050215fc0ff85168a6f09fc00988e5033214dc4f3c9e7132914de302853704121e0a5dcc2090f0114de3028c271772004c610826d04fe2394613857f050a0664149809b017e14dc3c188490a0a26fc28c87b9069e0c942e2857d003230be25483e4985b21bc3da4bb98c0a21345dc8848985728344264c2784da0c2c0cc827f002630841588c270a9530a63be82a510812e7e19c81c10e8909fe1368013184201d40368019117a219c185819911e60cbc5cf829b04fe15f2613c26d0026083c501830b173e) (ReplayFast.packedGroup 6 0x18143bc4c65864a21f2631c3ff072130161c4839106f230140284c6181b21ba2037c4ad00dd313600780191899317e06c8c5698bb18144154c5b895a003a62cc0d900ae315e0ea814098ab08443d04c53821a2662628cc09101d21f630480cb0e8e183441e887d021a0fd44cc8784936f10544db4c4f859617b21edc3db095d073e0f081cf0135313600b87329897050c0a4810b00c2026a624c7d50ff62dcc3344c4783aa026a622c5f3085d309e138899c822b003c08a45578b32155a610ca5d0cf1304e15a885e98070bf46014c09858622360ea888c8bc7178c05f85e48cdb19b40e34c03979e0caa5edc0d900ae05225e3c06313492746031809a934b07540a44557854a155a4ccc2fd178d24be02d8025028a222401882589223086c1b889d09123034c3a940cb81960c5c065831110f91fd6322864086fb14cc1be852a8197266406587f50c1622423fac0cb081b0c9449740cb881a032c30787b88197103443e80cb0c8a183c48887a3099a0c34320874d0f0e16f425280990b262f6451c440d8c1210341928850881b032c4d28609064a137439287d3061a1d9c46b87a1186a203c0ee82bb00da05e40ac81570dfa08443fa891f081a2fba2fac01100121c02065c5f5062e032a585c3250f65032e4cc860f0c1617d4065863d864a1ed2065c0cb0c1e2f6c3dc40cb8c1e2c2c2fa89a5023617cc4888bdb06061e8c3d7830d0e9a1e1c31e870b10ce01b415d8c350abe0dec0328a07179a098c13c80cb0ee12f6e19285f48c7b25bc3d44279893212b451c40cb97b6055c18580cb04f223bc31e8628942303a45084bb78c16183441b4b7d8c0a1f425b6c5490a9a201a5a9c60510852c2e2fa860f064a2be257fc60510992be630287b886c70d8c3028aa283e3109c0f8825295df18144244911864a26f20c8c17702f6064405881ea8beb21f418886090fa621140e0891110662694304892f10fa08ec39285f30bea1e8416f812512de203c0ff804110160aec2af825c80df01bc0be4ac7801e005c00c8704957b005c00780190f4d2ac660487b6952f16f42994a67802e006400787009497181441649b388b226ca522c5b716c527a622c8aee93cf16dc2ad85e2934b183c4d283f5064a1daa4e5c0190dcd269630483f50f0926264ba8832922318244ba48f7807600fc22648f3905612943ad48d7908a12943b348d384121da245ecb53088d21fe152833a809f013c43f45f1809e17c203cc04f00f10ace02782b28f7f013c3df454b809e152a08bc04f022d045602781149177013c5b648b9809e244215ac04f056922760278a44801f013c0074017809e005a081c04f02050abe02782ae8fe3013c3f84019809e0062449c04f1349222602788ba8657013c1954867809e219a158c04f0561218602788b8904f013c4c442b7809e0ada411c04f11ed207e02788929037013c4444817809e234a409c04f11ad203e02788f28ffb013c45e409b809e026a3ecc04f10c11f5e3d186190f991f160cd844a8f5b01d414089e1006205f239ccba70ec902e605c80bf04c10fde2498bd887eb08242fa82de87e70dc41c643f18786125412943e78cae18a21e5c8490f3e2fa442643b189d20f2c275425390621d942548497154507c62558495094e1d62027c25310461814027408f85ba0b84300842f00462d2c1538ac6809f013c047854910e61eb4192882707621f1419a82dd03e217ec2ff86310b9a1452027c80f011e1f641f38549009e10bc30085fd083e108416f8b050a2a081457c404f901e0fc4047854910260ec43e287d907ce0d541ad835f0ffa1f5c16c850f040a144c40f8603009e206c1f987ad064a209c30e861f15fe2ce21f9c08f0fb20fcc1f383f505d603a4224845d08b21ce440b89031615013e02783f70a62086c11d89bb0f59207e3fe8813009e023c3ec83e707ea0fdc55d881b0a6223bc10d823b01d20b9c3d647d7901e0d7c1ad808f0a921f641f3886f05be293c3d685fb0ff20c94362882714ce18ca1f8c3f1101d1b7e153833887e310741d887c5009e023c3ec83f307ce0fc42168a7f085e0d3c0f8830d0a920d541af87fd0dbe209c19287ad059e21bc175895f0a1e081428980fb01f21ce4301866500ce11c436e839d0916157c481890710351b7e20e8a7f085a023c36f863311c2300a36fc08f0fb20f9c30e861f0daa199c35c86dd0916242c1bb861283e30ec43e2808f0fb20f9c43982dd05c20cd419b87ad0bf607c41698023054e0a8419286610cd2298c41343b187620c5c41343bb88062a5a1d8c3b110260c443d68c270fc90ec61d883110f590ec61d883bb0e7203d43f243bb9046193c4e583bb08c21b7a1d8c08f07e60fdc40b890b10360c443d683b113751dde358830e87cb007c44743bd8cd61afa1ddc3f107ea079427f404f809e1dda1d9c07102f50ec610d853284a7182430789e7104d094623d8960809f023c02788230aaa1f641f38605101e08245278afb12c60b84566835b05be1fe435586c509020c3a118c4b911f503ce60382e0809f208c4b287ad0fae137404782a50aaa1f641f383bb077a0fc41fa83b3064a209c30480f30e7228340d181ab037a06cc3ac84a509f618144078253102611643fe804f04a22ac411886310baa175c2f7861d0c3e0f341d84231811e0f9c2d085a516fa08c2129c41d084e)) (q (ReplayFast.packedGroup 6 0x17bc2cc8c9712ae0c24138817702ea126425683c51045255e191830b02b20c84547857d12ae026c4138c09095a003c00d495780120f1410a8956935b00440ab89ad0135325641688a7121630244174bd1906e151441b8c95054a16840fb4069827604e4191804f18820c8403442138dd201cc50740698f2e1e54374841d0012026c034817d08f610b20fdc1170ed1013e02782f700a60a640fd845d06fe084a027c13b0272014c22e8457194a1de45c28749009e115c652877908ba2e143a4813900a60dfc088813b0dee0bc6004837f06460c8404d806917a205d2109cbd10615013e1bf811705e21144109819b04e6013a652c45d08ae32946428ca98eb615443aa4ca7861a1d2a652c13900a611741bf813b064611440cd84d9194712640bb4ca185360df264fc4b9153908c641d82311061314e19b81bb0ec908fe25c883a80a7014c17e823f0fa61f2c6298bdc987f12144a54bdd8f9212e44c9c23b187d08fe11f80530e3a0bf411d8b5318a61e6423382f71326203c2af8105179a1e9a11fc053047e2f74647c2fd04760c343a582f713262f3c2f88105127e1bfa61fc8e10bf226a417b4bdd84760bf417b812f066a0a7459ecb3d04b1233617e823b00ce157c61f8260847f014c17e823b047e1c943d082f71326203c082893f0df908fe0298c5317ba314c46684630c0a08fa466c2fd0476119c3ca899305ee019c2af8105119a084438c4bdd85fa08ec28e842708ce0e0c033855f191a098415682bb0a5e00fc5ea809a975b18143e34b0981fa18ca344c1b917b903f62fd82dc818f12144f1405380a6031c5be87c6818f014c3e587d30eda1ef43e1851d018e03f41c1845d0f9212e464e837719161ae207ec05303fa1db2063c7cb0fa61474171811b03fa0e0c22e87c90972327454e837703061afc34480fd018e26c20fec5510f81014e0fe805316a620aa4aac3370d23069c0db86688cff0b4c16e40538efa014c5c3420191f20b72029c8450efa046c186875f10861e6408b832112aa08044078383013a30240368841185215544be8b3f04362eb42cc85c30baa175c48f8583042a101400e80530d9d0806186875f0f32045c4aa8843084e1df4233843b021a3114407806d04020ce414e8c290b1e0a2443181ff181a05e2100c30d0ebe1e6408b8955101e02743f38815023619fc0c281810306298c47c85f90c3a187c16f8207040229fc064886a8cff19fc0e386330d2217e430e861f14fe196a4aac01100121e9a33fc1c70d2219fc539487f89d20ec423e86d483fb07f4231845d07061474171811b191e2e4443f8767170a20ca43fcb090a522b3c4658829101a1d6c25c81bb067621fc1d884eb05462552465cb09170a232c3ae4b91861a1d6c3b387510eae2e443ae4c8f83fa118c22e8383191e147442888310fe620845c8883a919712e464e8a9d06ee232c07e80c705b9327625c8b22945f0fac5174c8f83fa118c22e8c8f0e4a1e1441e88330f42203c1908c090a9e195c4278209054a093410d8bad0b8609d464dc47b1295323e231845d0706147464787750ede1de45c8877a991f118c22e8c8f105220343ef879506460c844538c09105e325e152855514c1323e28e838308ba32346478c91192d32662c983e6992f283419c8c95097223842f783b10c3a187c56e4c95822e20e46048c93901e00440048704991f324464783eb0c262042648c3450c261f8a647c1c3035e278c24184e10c6617bc58e854f04122b7a57ec4b911c2184c4a084e70c3a187c1bb83c915f932363cb878b0f222e4625c841d087e0ddc35d8b90991713a41d8847d0daa18744704b91883a23845268a7f0c3a1b120fec1fd17221e0c642876499132e143b24b9183fa2e42643c669053e0ce25c8cb910c0a1de43ad8c858412234263fc30d18fb18143ad4b91970a1d542a8874883fb31f40fe8831086a1e7c06d8723104d26f60388718847f058428e88310f3e115c06d823f022e202441d878d097201c45c8898702fa04ac4de4b9188f6094c5c883ca98fb07f46338c7f18fa0434641c60508cd31f65a18c7d1903036c6354c7d86420c8c63e4c7f864604e41908c7d8c0a155e3ff88a70f2a261c24c84ad0fb61f745f4858b0afa155c41741fd83fa31e63c28c698aa2202a0fec42708ce04340fe8c6902722d0c6374c6998f207f62138467021a311419181fd0272034c06c8b43179e0d341df84d908a107f66348117042607f2634c10d16da2f3c09f880f00ae02bc0ba819b02ae0d342284b6d98822db437385510ded2db62138009101e01a4634817d042611ec24c84ad0c4e003c5f4827116da0a142be829d0b3207dc499880698f7045c3cf4c798f3e2024391880f1286261a63bc58f050901ce256807302f931d60d784e88a531dec3bc85290e9131ce5e7880e98e304ac5034c6f81a603643c64c6d81a603643824c6b81a6036438c423f820a23b20fec23f03fa09cc184804e98d3075402b806918cb05f401b84ad06d5013e0278176988b04ec503c1d510c126f609d886082230444068819b17c121f608887c501a1103601380350739032e065860b0c1e10343da40cb8c1e319406587b887eb0e3431b805081973194307887d137a0fd43b580cb0e5a281c3d4860f0c0a1ebc1aa8c44940f11741bd80670abe25b450383a107aa28e4269844698cf) (ReplayFast.packedGroup 6 0x1c7440a883f05fa115c22e88c710560dfc401854302220c84191809b013a3114216842f14fe0d5c448875f061a19fc2408337066a0b7428681a716f60b444d148919612223606987a682230bf446381110f4e016c09f81a3146e08fe596875e842f014c11f8217096612e43e4810d08ba0dfc2284217847e014c3e6821701d204343e4888d0f8e118c5aa87c0911b2a743e44217847e014c3e682170e9e22343e488910f8e118c3e08ca586e62b26661843e912330fc3e4488d88ae22443e34217847e1c34027821711161f1a10bc23f00a61f34027842711221f2423380670e1a0bf448587cf064215846418323056a026c446821690ff18746528ae10306120c43f8ac909d5320e02d80d9197e04fc4c6c1c901352246029845d06fe013c6228891129a1d3a448c2fd179e0c84191809b118e32fc584889091170bf406d8cbf101d08fe4458053131a32ec64180e9021a08fc424883b198a111265dc4631061320e4c6888b009e014c1bf8c8308ce08fc65d88490e72330416e8601087e33161b9880899770bf406d8cbf06420c8c391809a990732ec662498d91162634074810d1906118c4148cc78972331a353c6a70555331e2208cc38bf218ca660c0970eb92636445804f00a6330422e8463105220b466182fd06420c8c4538cbf18d608cc4c6890b105d33064458cc1198a320a5dfc337061a2efc3ae4cc588ae330e04b875a9983014c1bf888b009e32ec6414cbf80c2075409f4cbb85fa115c4638c6b146d32ce09f8c718392314e0ea8c94988f07246234bc98e72314a584c0d9146d222e0278b09179200ec082810900a611740748c410256222a620cc9f106d222e63884b900ce0bf4190809b111620e429f85a109720bf44fa81f718820a743cb821b04b223ac108870498e30bf46388c958642026a638ca9d111620e42d085ee9117019c2b082b511162354131802d0e0930a6056833897932c24027805308ba0e04033842705fa2f3c17b8233053230a46578bd30972226c191809b121622cc3b1834f0ac22f225dfc4b90ea21d5c48586330bde0ce41d8861d0c3e16ac5df82aa98530bdc14c8bcf08ba31c409f80d301b21c1438083230136242c00d8c090dd12c262138053009e2c24233810d06fe30a4622896e98b70b7419b84e111f131162fc86f308a131062fb862d0a4530a65c2875497a72e143b04b09884e119c086837f05fa2c245e8c0d301b22f3c17b8233077e114419184d89613109c233837f146f043417e8bcf05ee31c414c813f00c22f4c04d495586e632724a7c19b0615088e51b82f6809f013c11187d0838b02ac0e24223809e088c4214827813a203a206c19b02ed088e02782230e7221443c18c891062115c65a84b91611088e0278783009e2144027822300a6103441884631092178641d880906e6184a1a3c345068e1f8c25c843e881b20ec391879f1296045c23d8c6f104d088e02784571062013c22e8551101107f658e860281e717e4470404f809e03cc3e487cb0fa612e43b682090bc103ce3b6845708ba02fe0fe87c680d307240ba404f80a6013c01d810d020a04a40958069102a1f9c3be895507021e64407811700da261c3d3817509561264256800f08ce162c48f8c0910c6159405f840c80d3013c08680e900a601a411187f7104a1e14425883d0ece0c345c2867f129e20cc151829f08c6202c07983730cd212ec222422380d2013c08680e900a6088c3bf877b0a5212e42318b550ee5088e029804f021a01a40748cbb195e12e454e8cb280d3013c0958129021a00ec02980690f0a1e84425880f022e2fe4255822308cd290e24c8c5a80d3013c08680e900d21dec25c8a9d18cd01a60278109021a03a4034860500a6119c1908bd109722a7464a40698c0a1e5464f8796809f014c02788150fce1df403489558ebe0bc6186867f01e60906567895480d321143be883f0a8a1c74191806907021e64190880f0c0a119c4ab8c09108230a42d085650bae082452188c48147028c4e740698f32311422e8321022e090417b813918820bc43d3404f80d2013c621c0970ecd013e034804f0f0a014c42586051886119a658c4ad17dd310e3d08725101e088e1c1882502360274604884f054a28340d7820912fa2cfc46280210446310a034c069196232f604b8748996301a40278053023632c465dc463196a32e625c8c9111c2184c2f7861d0c3e0fac64b8cad037632de3b083730ea932d6642875c9963119c1c18caf097232c4659c75b061a2c22658c2e3195e32746558b91119532ae1f58345083a12e448588e10bde187430f85ab195632b2657c75d170a20a2034c60500d132b61f583390762274414f83730d8532ae0d781c3194901a60278467070601a408b87690f2a32443cb88e10c2612e420e861d0c3e0fac2f78c9713a206bc0e18ca50b563232652ca7f163901a6027846700a601a43bf877b0ed2242c3c08c09101e318600880090ded28fe138857c80d30c8c02784670706014c034832112ae324451f8bd1097223843098c950bde17e430e861f07d6325c4e881a3035e070c09f80d301b229fc38085ab113d28fe3cb8a3f09722384309813f0c3a187c1f581a3192e274251fc0d318c1274619c83b109d60a8c51f495780722742034c0530646013c2338139027601a419089ad19222f4430984b907d6)))) (q (q (q (ReplayFast.packedGroup 6 0x7ee6548383172103ce005804f042e12e407988ed03f5085e00685e1001a10ec302823d06460d1c25c804f0642085c074803b153a203c2ab82f3178d085e1908323042e17d43e2cbcf1611085e2ab8217114d17d625c85f5007205040d183b1013e0ce450688e10bde187456e45f5822e203c0ea814100c62db22f0c6050f2a10ec2a88c8c847b0c8c027882d188203a43cd8117064217d440781d518b226b4380400b801a002c3b0875d0eca1814111c90d1951002e027800b064621e45e78b09020a1e5c43c880f159226920fdc3210f3e045c391878d00e2316404d806982a601a2005c1f90f2e0bcc19081170646002c382801118e226b2005c00b0012203c5648c5e83f30c8c086844d064200fc04d81d5028202bc3e28174801b013c006801d8f9600743be87e7102a0bc43af888d022e1e6200ec77d0e3a1f9c40a82f10ebe1e6408b801d101e0c8419181d5135a052402b87a6803b1c744078321064607544d687a700ae0bcc62f400d83f207ec00687c9003a1f1c06d8ab30c0a1ce200ec97f187e1d3a006c1fb03f2007428e804f021a11341bf810d0e1a147417b8223002a003411e83230136255c0a381d516fa03920fdc1f90eda013c00e88790f9212e4548863283f307e42f080db03f62f222f0c01d03f62f240278879107612e42f080f381d203cc22041fb8c0a07e60fc81fb012e14a64d4875a83f7013c28e801d112207e458b81fb0a512c5e0f4888b19692246086844d179e088c17b837f002a003411e83230136255c58341f9812e013c00e81f90eb61e541918321022e229c0ea8891029107e6027801d03f12c260a28143064202d404d41f990f207e43bd83230972327454e837301d21dcc094814483f321e40f48caf03f2050c0a4803b020a1e5c564c80f022e015c3824879821a05140a180b510c1007643c87d110f200745d64ab381fa2382548c5fb136128de1e886b490f3007443c894f98661de2485c0ad09d521e600e804f1216049c4d48bc91352253c51b82dd0bf621e4470875c946f26a463f494f929e21e463e494f861a1d2c3ad80dd01aa1bfc225826d129d26a606d8c6b022e1e52485c2f313522f244d4804f003a28dc190804f196a0d1c25c851d064632e4470890b0c2617bc4ab861d0c3e32b40d18140946f14741908323089a0dfc4ab8141034631fc19b49d58c0a1e524d4c01d1352178628e804f00a61c8c34885e080a7014c226803f0d2126a6191804f0c0a1e5408b8321114e07540a08891935a015c38c401d803a22443b6897f1347031c3a7497f81b2034c3a98955822e1e22448c01d112222fe5c2874903f7036406981fb0ded224600e8127009e2e140f488910eba2e1422584b311f21fa416f489183d20074093804f01b2034c379888b98da045c3cb46f3889a0d3408b86f310ff17ec46982de803b007443f80e9021a327c3e4487f803a013c43f874f090a30fc21687c90bf21bce379844a90ff1c3428e804f0d22014c3e089550f911a4619183210136085e4ab8c56803b007425c841d1352007464e837307d612e454e843b068e107402781e90ee60c8c190895711c2242c2f781410b56068c43f8c2909d507a66558c9c803b00741798427195e0c8c0f481f983aa1e5c08b8c9283d31dec02781410252154440041118d7e0dd204fc4b7152100760888323003a0434027844d06e22e1404f8765166a1d8c0fc814103d202ec058897f0e9507e628e810d009e1134094837e803b1474086804f089a0dfc43e81290282068c0f480bb0162007404fcb850a8a1d2200ec371003a0d340fc8b850eca2cd43a58c770ec5007600e81ff166a027a097c5050a721492088c04f0a3a014c088832302530c844ab4111821a05040e481d5089a00fc64a409f8a0a242429088c5150a169c1a1835b0b0a1bbc37687f90cb6187c4ea405386fe24f2027c09f0fa62114029804f022220f40948217109620cc231880b06e6150c39282fd01d20414084812f088617f4292821b11163154348488b8e4a096412f82b50ac5085e62188330e4a222a094c09f0fa62114029804f02220bf42138b8508ce1d9c10b812901b2034c46386fc8d231bf43d08397841e096411fc2ad0576026a10bc067042e041411f83578dfa23ac3d0423f8212019c39282fd047e1e845e68211013608dc12f423f872a1e841088ab2842f1c9417e8cb28223115c22e883306fe211408682fd170a1d9c5e8810d0221059e06c80d30e0104de11b825882230bf465f8c72813f085c3e587e7102a014c41f804f022203a40868105025604bc41a813708c620ac54e84bf098608fc3af830d0cfe0b7417088bf0bf60b440118bc50cc2268c3468691029e0cec04f8166847f1c7417e879911d6203c03682bb0f4e03041cb8bcc826f2d4c23341118fce205441f824505c6044441a823f026e118c45f882b083a10b453f8357111a1d7c186867f09020b7417085fb0bfe0b440118bc5045b198432e86c50d32169c11685390a45223606c888c86af23ac3cc4137847e04dc17e846701b6037406a875f0f4e0c344688233162e0cd211fc71d05fa0d5c033813f03460c8411f850d997e26321abc835102a0bf440184670a860dcc1ab875f061a19fc56484bf0986234419b8335034606dc09f8041071e0e341e480230a1a14945bd81ef13450d5e38e888a8223) (ReplayFast.packedGroup 6 0x1ed2029c00b0236119c21d85f50ab207e4029882c83f3156400585f508ce10ec08d80530aa22012000cbdf15c219e433481f90d0a000407f45f58f5e17862a887a88b570d6c4a0856587a6146a2abc5ef0c6212fc2fd85f70c3a0bac28c80f906be21b2294c159194511d605589ce843308942a28c0118760a1c4e1404f844a08646008c3b11060b5416b818b0b5603fc3418687009e1972221c58b002e003c37343db8152242a1c2c4b911c223e42f7861d0c3e0ba436a8221150216b21b3c3550a3624cc28c83d308fa17dc2838509050e1b1431882910d3608ba1abc2e905d603e443b42f38876324464e88e107d60ddc30e861f15fa1ae424186d4846301c4632422d95da17bc30e83ef142d085e1af851883f701c40be8175006e11d41ed41f9957e287432e416d86aa1e3a0a1c4b90ed61de409acaed0bf60ba464e812d8a3e17ba094c4b90c2623e410c8cab0f5d042608d810908ba1ec43bd854500a504263d487730ab2014e11282191876220c143852505ae23e41f785ab068a12f407f86830d0e2494027c67d05462a4a00ec2fd021a2e3c43c88c706cd002e0058975001620cc00e800b108a1f4c0278b850ece014c0b6885080a7002c3e98845170a1d9c00e804f109607ec41e841d00a60104033880b0a860dcc21f838f09be10b2029c00b009e00743e98845170a1d9c17e81f900a603641ab405385fa05240ea8976803b002c3e988450f0a013c00e8053021231a4031800b12ed042641e8c69170a1d9c39287a10a9e082408b812902121bf406988ec82530e0c20e851d0e4a20943fb80e9153a110c25a83770d722974628884e821303640a0832118be2632029c90d18f1007600587d30f0a211442587a10a8a2e143b3804f003a042402985510082202c104824f04362f54094410990f2042406c81170df9007600587d30f0a21145c28767009e00742a8880b00a604d409687250d21014e3c2884b0aa2202c1c087d30f422e143b38725041223141a7839f18a2159200ec845170a1d9c0848845170a1d9c3d0810d003a1bf406c80528213034c43e401d970a045c3b3400b8016013c00e822d0e3a085c179883504761f2c17e8143191e2334401893510560bdc0828109066e068c0a480dd0a521e9a0a1c23b0e3a0bf40a18231021214a444642f384761c7417e806105ee0424650809a84631c7417e8b7f070908b600e8843003a08c43af883f0f961f9c40a800b048a0b8c62e830d0cfe258416e82e1091212042fd85ff0c020b445e2842f004608b2118c605009e002c0fd801d106a20fc17e82f3046114a61cb879885e71c743cc8117101e22345e34231809e002c00e882b083a200c2a18373088603a44fb81438e3a0bf46388146803b00743e8801d00160bf40278143179e085c41d899901d2331a0a1c01d17920074179800b05fa013c5e78231028604242948061192914a60a1810901b60bf41c2cc530291050e06d82fd028632fc4304231907612e44248ca51012019c1c280e904610e1617e88c718de0512179c00b05fa013c0868879127a07ec463837f00ce0bcc1b3c8ad01ba0d32179cc891061007600582fd009e007438682f3042e2f72179c00b009e1f341b383810f920e143a782fd097232943e0870d187e1f1c29480e9020a042422082f30bf229543e7452980ce0bf44638145115a03743a94385897232943e08067070a03a454e8bac870b0bf40fc88c7028a03643a9436785fa013c086893d03f60dfc3a78067028e068c302844b0f8e12cc5e1401d86ce0074027800b05fa2f3c10b8cc10972002c17e899286cf013c005801d02db0bf45e7821704760df45ea829b013601840ea8c13029223042e183e70af605b4185421784760bf4086893d128a231c497834c803b181400582fd048a013c1b38385003a019c10b4385844614e4282810d127a0bdc1b8892886cf002c02781fb06ce12e41c0860505fa0e14033852901d2042454e84410bf20c84453882d14aa00344174529940e051a1c2c4b90c0a0e14416893510090e1617e8bcf0c0a0e1407483230642026c64187c500c2034c583436785fa2f3c190832301361e5c03081d5022e31b40a441fb85fa21e406981fa85e7019c2b082b506ce0bca222c03902890e1654e844506e61ffa006c56100190bce46a88c2842f32bc25c8223012e1d6c54e80e9028e21840d1809d177d00766578097003907ee17e810d10f224f446380d9069907e608280d3028900763ad8cb71939003620a83a08017002c027801c8017002c5be800b0f8e002c3b689a300161c34027800d0f9212e454e80e9101e31640fc80d30ea6045c43f88e083f3075454e80e90282018c05787c102fa11ec11e400d821a07e422680d901a625541a6400b801a002c0fd877901b632f20fdc00d117e002a006c00b001a32143b28c7b18dd0036302800d0016085c0fd8cae84472f4c4164217911607ee1048716801b1814005800d03f614a2006c00d042e2f4c0fd8222842f0434005804f01b2034c379400b80161e0c302800b042e1dec25c876f0eea00340278779193a23ec0748323064224d43b9837712ae1ae40a081a3191508f620e83851281085e0058783009e07e43a48b8518cd002e642800a83f72e1430280f3901a1f7c178400b801a046c00580f30eca10ec17186050eb632a40fd83831195)) (q (ReplayFast.packedGroup 6 0x12e409a82f280031514029800b000204f43e387df101a2c0c5a8809701d2086c3ad811702d231ac38c805b042201c401b891f081a11741ca836511361f6c0d18528881b084402d8071006e00242068230827b1514029813d0d0a119c3e4812d19391a163de87c3059e046c21d845d0f820b7c1aa8205041a2a9c3f2850d8cd6199432e868701fe020403d8ae1177a1874519413d80a604f423383830a8a0b3c000800b19222d442ac821b10de08342868395995e0e5408b8c6c8a1b226c179885b0386241a1cac067195e045c0b48705042201c401b891f072a0d9412f8ac7027614a2206c13b0a1a0dac1568950827b117421d85450002014c0058b8516062d44074821b10de083409e8755081a045c0b480d90dcd04f65a88b03048a046c538813d084225ba09ec5590a9a04f22acc3ef07da17ba206c755022e05a461186e700b60844118813b11ea14321f9c05b04220972109c3430692146209ec13d010201ec25e81af15c22bb459783390c3a0aac3548a32827b03fc34186870d0a197435e822704520de433488ff12f100060008794825b12e44dd85ef00f2147c4744079897226ec2f785590a3e1f32000c54500a6091408d87890f161e445a8821b00f210ec22e80010f1e05b42a6887d03fe0834096879b027a15743ce83ff12420a9c602413d84be14bc02083f2825b2c0c074851d06fe3114217407988ce1e5c1c184b9193a04b417940018f122e143a585450f221e2c09c813b027a2d4410d8b0300a6091408d843b08ba17d43c7816d0a9a21f40ff8205041a00043cd80790f3a0ffc60288ff072101e6294898f0aba09745b782c900f2084a000c43b01d21474115837f0002114423d840c90fb153443e454580161ebc00587a30e16014c5c2874d0f0e045c0b4877104220364038891f04f205f44c381c90432026a095c12b0276143410cc2ad1815014e029887e809f151410c804e84ff09fc3f2468d8d1a0c2a44dc4b915da17ec2fc861d0c3e0ba442d843f0bde13ac148851f07fb284c2d686c30df60ff4340489985d60ba4151833901f6088404382a51429051612381448d830f3436040538016014c448cc370f05014e3028052910717bc319861f167520de2f786330b4a2a0458e471794a20ce2353c41d084203fa346c19902bd042e08584488c5b161c3ed45599376327448885ee82d3034c0ab830b04e209a4084817502ee01d424c8016829f161c50f40a182ae2fd400b405d890a232c216868d0cd210840dc814f09da02840b4405380a615643b640538016014c0dd805d0eea1dbc3b58779090a0ce444d847f09da12f40f48547851a0a3c0fccaf305d107a60568087164e1a9a02ec053170a03ca029c05303d201743a4875b001626fc581876101d2220c1c188c903f21d72227c5050a7212dc462835506b6113c31889f50b4e2242227c61d0c5a2c9211ec3710a49085e45b8035073d082e1058216828b17ec2ff82d505ae27b431885190ada2e820a1c37b089e03a40a2405d83d2002c02e85470eea1dbc3bc877b0972050c1798aed0c3a187c4dd823d0bde0a442418a330d8622fc597469185220ba202ec1e900160c0402985470ef22c0c2fa80e90e2e1dcc3b481170dee036402e414585ce0bac10d85fb13a5017602e81448a8f25940f443b381b20eca0f4c8370876002c3d7876b03d21a442a3483780161ee4005874d001620dc3d84891921223141ad86c0906f002c3b5870b00a60c043c381170a8e17d43b8805d01b201c45bf8bc70292026c0d18269141a0ce43db829d18ed17d606980be8a8f17d43b54053906e014c3be875f11821f2a029c0530a8e2df2344c1ff1131151e029846308ae20dc005854711221dd43b7876b0ef61dcc25c81bb15da17ec174885b06721a241d8828d16392246005883700a6115c2318547112223b4456883a91db181402948918f4a1eac17845478e9a1d243ab87510eba1d5425c8547192e216c30988e111f217bc30e861f11220ba2029c0530f961df441b875f11831f9c40a82f085470a8c0db833880a720dc02988c09197258c2168421180d23063e3874f090a230422e894b0f9123063e087c712721d3a029c83700a61d245c28778917f06bc61e488b957e1f7a441cb4f061a32a241bc8371106210a41bc83711061f4241bc8370016220c3c187b91116115c456c4b915da17e430e861f192208644108b5110b610fc2f78c971123088411681c31959222e22b883a9107181441b436d805e0db241bc83710ff1df400589650f6521f64628366906f002c02988370ef20e0c22e877b02860bca41bc00b0ed61f94074877908ce1dcc38bc769022e1c5c3e2c0d901a61bda38bc11706aa15343b680bf0dee00240388943130e05f40bd81a30392066c0ac83390136114414e826906e2152c1c483ff0f011566005838592ca1e8a0e2c4e9038a139a05fc10711d9014e00580530f861ef43d187c7137e02fc1c1845d0f9232741bb86b90d761bd41c240538016014c28e85590706117438b87af0fbe203441484b915da325c30e861f1376216c4e88221038608b238bc45d0d211bce1de83768d230e0c28e800b05e625943d84559801615642f0c9650f5d156600589650bc104a630e89d08213064c19740538016014c1c1845d021207e4094882c83f304a41794109821220da0f4c7b103d2) (ReplayFast.packedGroup 6 0x1d6c3ab81c1024a24ec04f813d09060bcc1678b5110de0ce447f8b0503d307bc1468966827b1d6c49d80e9038204943ab86c312c610b427684e9129610cc00f85f9014e0e1c2598caf0eaa223c4778bc504450206029830d00020b340f480810e761de43ca81c1027a0c0c3d782cf16a20ce410d829d12e504f6406847b06420c8c453809d00da0aac1e383b1027a12cc0ff8bd9123e1f6a155c365055504f61e783b1027a231425c854d105a20a445887fe8557123436e86670c3a18cc31884bd0b5219f2040c08116a22c0c2ac82ab0382049419c88ff10de0a341cac01f060f07bc4b342ab960603a45a8821b0ab2000417183030d7a0b3c39587290e7a045c582886f03fe081428680c308422a9c399850f06aa180c39a861d00be0aac12f84b317d5020623e848301020bce0e0893b024a040416f8205160a0704542893b024a23fc11385f917762992113c96f085e015428786710c06187436a41018c020b44169896f085e0d7c32e86710d06015403d810116bd020623e848300021cdc396872b0e52045c11381ff05b2083410282f30186108455387330a1e144428980090c06203c30e809d0576197c36a858f0e86020433c82a116761752179c73715a61984362861d0c62180c2cc85a70ada10a43a08b9904762fb2113c73708fa120c17982270bfe2c145538ad285e71cdc1aa82df0e6a0ecc47c42278a3223142a682f30e821cd4458873c83d3014c00082cd0d860d940f48b5116060e5418381c10e76287435e8226860f1b0c560840c844f0b3c5608b05044d07a600086c303d21cb418387ae83d300041b286c31582014c166832307ce1cec3bc879503820c8427684e9114e12cc15d806d07e22f6419c842503d207fc1508a8f0cbd10960e086c315821a1455243f1895a12643ed87dd0b160a121f3c6c3060e000450e836515821ca44b1820d040a24cc21684330cd6198439a85fd083a14441ad86bf0e7a1b141ba88b115ae1d021d9c4b9089e1cf44588740860f0704092893b12c610b400f822d840a2992094c7f90c6215b4362405380020b3402989650e5a1eac0e081250092010c104812905bd014e029822c82531fe464384bd11f1014e00082cd048a0c1c2ac836500a608242a7813d061a123409486dd097a199c30e8632827b0f3c2b241298a9e082409e40538a9e082423d848308fa1544005857f00a60f9c25e81af0b9204a4319422d86ca2b04445822c86cb187c25b8632845b0004104854f045a0ecc28c851b0bfa0f34215836487670d6c1e483658e760704276422d8a9e08243618001048a0c1c09ec00b00a72f3c407809d00a618742b6863080a7196c44f86ed053e2b7c0fb85848017153c54d40018002002c428404d809a21da005c00112f6014c00087d3108a002c5c2813d0ecd07ee0338365006d04f63d0811702d21bf41088071123e01e45f784ad106d014e00580010f0a25943dd40018002014c421412b834e04aa029c605000204f400587b3059e1f2c0298b790ebd014e000800b00a61e640338169022e22343d3821100e2247c01b8365157a056424c817a827b002c00087b3059e1f2c02982dd061a1d7c3cc8169022e22343d3805b042201c401b836b07ba12b449383e68003000409e87d08337153447e40bf8cd61092000c13d001607ec000800b027a0ecc02987b910e6109c18687390f3e036c08b80bf0f1a016c0388b0301d20504225819b045a0fc40bd43b388ae07ee3dc887303f620ea116c19509b107ee25c8c9116a2156444d885b0c2617bc0e183330a3e0a441168a2f0aa6298209ec605000104d61388284825719a45a482e080030004418800100a6002c3e8812b0f7204d464886bd107504d63dc879f17922c0c391854501d2016c06c80710422316409e81fa825704ac04b87d082571ee43b2879f026a1514004805b01b201c4108812b076504d62338383026a20ea1d9c7650f3e0ecc2a2c5f5022e1e321d9c21103f501e60ac8499076500060298545000201e43e3869f101a1f7c00587e5113603a40dd875b0f2a05a42ba469f90522c0c04b80e90eb617d43ca8575822e1c64635800900b608440388c59028204f60d181c90672026c14e8c0a80f304f403c854486cf169c2ba41c582b2126423c412d8a72256203cc7bd0f86014c122811b13761f9435884b9187e327447080fb0bde04b403c851f0c3a0a443e08535038a28cc34f836703de08ba358c7e513761ef43e1811b115a1ac42428a1d10de22ac011850c8d630b3c3de87c3160a14342108a1d154e21bc16e850f0c06187418786b1146522b6167887f83de0b7a43ec7cd11921f02155c47d0bde0a44155408188fa020425e82aa881b0ce420684ec8d7b12e435e8b20906f249c64c47178bf209fa361c4bd18e91a1619c84ed051e07a2206c28d03d1089e28680ff044e27f209ec5450002014c005811b16062d44074868519221af43cb8caf022e05a409e8c6d0e0a103402d821100e211ec0a0891f02f6068c0ac8339001e0a744a846bd8ab212e444d813510b632742f781c306e60a4441b822c8d0b151458180e90002002c225819b17ed0aae2f7855914661a1435488bf0b420ce41ed82aa8d0b120c2f7855914661b0c45f8716881b15645a88b03157e287457080ff0a1a1a1c113867d072b070c19c80ad09d904f6106886e826b))) (q (q (ReplayFast.packedGroup 6 0xa9c15087c50e8208ec4bc861d0c3e1cc439b840c92f3137431886330b32173460e87350a621cf42618a7a8be710742f9412b861a04aa4bbc54d13dd14f630c853c92bb157c4ae43d987ae0f6431445f38be62aea13fc0cb04fd0d5e30d8356828718540a143fd87de0ff24b9c5f3188911d61f484748d830fa4360492f801224ba2f8cbcf0be125b608b8bf890bb0024641453d8a7a21721cbc013072d257622e896c8b53185c2d4400d80ca00324adc61712b91f9606587e492b3032c4dd49558b1e2ffa1b6c3df06d9209e2b287370e62137419c89550e8208ec34a863114c616642d28533139e00fc413495589ba1f1634a89f4843b244447d8565125225541098749094a045c630880f0f8a261a109c209042608724aac9110ed21e2c10ec2a5067215642b284dd04122cfc4be88ff05be17ec2ff82d314c6082c10e49298aca137439b8729054a0ce44ec897d05be23fc2fd863114c616944e749118a920c342ac833505ba17ec31885cd12212486030825892231b0c095490d8f261dc2485c5d50bae0f3420241138076044c04d48fb8aca13743f98821109a1c5c36f88ed11971a543198a69119523b60d98b2c9163249417548ad8366047a38bc84d0e2e1594198874511da1e7c39c81d9022e31bc45687b911f620ec358878d00b60844038803702fa0d3c45848fb98de076422d85f50f1a016c58180e9028122b608b8c6f0e460bf445688490476184c2f88685127e1e32456c53f115a116c232883b12b62022476c8ed11eb21cc3dc48ed904223b442487450fe6159426e82fd04760cd419b82a70542068c47a883b0256273c0c2818311f523d622d810d128a2d0c012878c91db168407ec0fd0c6110f64fa85ef166a17ec30f82eb087a131236fc1bd0dbd23a6074899a8e2f159426e87830fe6208442682a505e20ce438b81ab037a1a54465c6310c66169453d47178f0620843f982f10aca137438b86958c3a187c206421d8146071c10e86610d2910362fc840c8e2f1d142b282a5067220843f982f10e461374318863314c616742d289cf013a2a5420e880f10761ee422d87169183045c36888bf81b2034c00d48b188f62502368c1170da122b608b8c6f03b2052402d889b8d621e32095c335066e0a9c150812a889f113c11747bf802e003c4e544438f1e1efc221488b8942164c314486d8b2628e241bc4910eb1208e02b80c08e3b0c240ba46ed830a273a36cc1ab156d10c628784308da305dc0be815700e2006a361c3430692145235ec7d902f11ac60ab868502ed1abe01187f88d3f01b440b46858926128c05041518ac20ad433a823704b5043e087815101a119d62b082b5175e026a309c98718e5171e1a283490a4116a620e8b5c8aeb019c2b08af48adb0a3c432419182ae064406845658c560cc421380428a8b008c219450d8aba171a227c6d90d39103653e8968880f0a344324387890a22ac0928021014d02062c686288087010c04087d08203164c50d40818086020400087cb081a1f1c39787bd070e101c16e887311f213841048100880f010c3e3840d01020e1c3e787cb090a1d3c0ff870d0f7a00043978205041a1e24187858f07f61aac3d1866101da1f921c3c0010e5e1f2c4b08433143a008c10480a7036a113c3a740a7886613b409280a715120e1c20380550cea1b42227c0230f7a058410286ae884b1aac18742f3840a21b2040c0430f96000420687c70e5e1ef452682f30906109416e88730bf623e404084e1144a040608f81010249109602187cb0f8e0004397840d05e611ec2e486570c5215fc16c87cb090a120c52687bd0f8615241878b990d5a143c2148b950ccd0bce52687bd0f8610b44a585f90f9218cc31889f5096612f42d2859d0f9a0ff427681bf15d20bcc3e0812101d223ba206c0430f8e0004397840d0f95020631880810c6510363de896305be21bc2fd860105a20b4c47c88e1085e12f42708125023e008448243fb901e0b0c32f43f1808209721f3c6610db6122a1d9c1170e3a2af4050891f00e20f021a8c58b04e20a0a179c01f085a10cc2fc841f0c62169459d820906a2223a155c499183507a61ad84328253120c1fd84ec810312f459d4053949a21aa021c0531062014c0008043108621c43a2404380a600043a288430fe620840e0893b024a010c16c801f01020ba45cf88ff03d102063f98821008629340e0812510421fcc5cf824b0102120c1794081949a070421686c30bf20202021ca4d0382049449d886f12c60b7c24185fb0202002c0218128844f0154075827c827b180416882d312de027e32e867100a90206342863080a70004029873f0fce20ac04082dd05c225843008a7f085e008c3fc809f14760cda04fc6db02c2122c23788f88103000439f87e7102a0c343af87990102027c0ff82d9041a0814104877d027a0c0c3d98b511606086c11181bd12ce0a4431885ef0bf2187454a4223824a2c6419c413d84121df410681ff08f61c743f38815101e208c04e82bb123e197c2bf85930b1e2af4420846d02b215240bc8b99034610a41e782270249027e3f382df0bf6180453f842f06be1fe436d848b08de18ca040ca1d12c610b44a584330bf2107c01187e700021cfc10286610dc618cc53484c480a7014c62d800100a60204438873a81032584029c001059a0c3402980810e4e) (ReplayFast.packedGroup 6 0x187417582e914ea03a410f83391192091c41d88990aad07f6304854f10920514404855b0fe60a8c2ac80050c6218cc2cc896b107610742618a75190e0ce435d829d053e0ddc2f38087133615fc37c80f9153216b4330835f11f90516304854f054600141aa8409053e05142fd85f714ae0ba20a2c6090a9e1564318863311fa16b437d868103161304175814505cd050e30485590fe61ee4027884905461c5c00284dd159e0cdc0fe81a3034e2024043846508221be40a184b30c6617bc30e85ac8287050c27d8241993620ea109c92506ad07f630483350ab21fcc3dc804f048107ce002850b0e8615a43a2414f8cda07cc285839303fa053c34b8341082216ac3a482130e951a5e325869386aa307c2bf8687928e18a21c6c88b06a218a404c8836829f0014304830d11a20b7419a83370cfe2d6c10685fb036e069c0a78631051e31220fec64b041223442a8834108ca16ac3a583210b1e222c31484910eb20c8c13889570d1a0c2c0088105123607f21a0c64b0eaa071c3c74241853e0d54151854f000a0cdc12081a70d7624d41bc8389071a0d0412583cd12ed102619a833902ca10ca0a7c41108ca192c19a8337053a068c46d8501092212cc2f78599029e17a21c9c50b000a07cc33685590d0e1e041c9876303b212943ce86d111d622fa1c9c0050f0215641868335066e102416e81b7034e23342fd8393108d1a1e3f782f10ec61e740ec84a5118119b60f980050a161d0c2b4c64b0cda15a4285466d8e4e071c39541f383e61d1430487170a1604d639187650f3e076408b8c6f0d621e34038817502fa05640a984a312aa0ac409a8aa283e71d1428586090e2e0c345ad88090e4620843f9846505e21e0c2b081f28c27004400487328b9b00143db830d16b61ea420887a50f560bc43b5856116ee1e1a2d5c64b11b915e636880d9003510265ad84088ad300143a1830d16b61cd420887370e620bc4394856116ee1caa285c6090c560cc400085650e7512fe17482eb045608a44b3447589722c4a21ec79b022e028438040c5818a047a206c579061510263ff8005100d065e228819708f10e4e4fa8bc510c90e2e03a86bc869301b438e8a02868319dc365840885eb142c29042a78196010a13ec0df02f908c61b68438842715845bb41fd903e05020f9c2fd06460c8415a881f0136018417a8146806b00d41a541c78b1e0262026c051040a09f2023c047009906460c880ff8952125c0504005800a03fa0c2c15302f10016476800482cf0d0c1a485490a3103fe53880050c121b7c2ac856509ba232a055c45906fd028e30488fa800b1824002402592ae0e6a002c5490b9223ec0c28565094a03fc0ec840d0c56059c10984dd084e0cc42ac8025054e0a8416787e516a203a410d80a3015605a408b81fd068200140c580fb0c6617bc38285f70b3216842e685150e020d5429886e68157086c3f280ab031603ec31985ef0f2e17dc2cc85a10b9a1e6c298816d0a2902ae3c587e5059e156400240a38ed205a408b87930ded00962b284dd122210340c285590672060c012807d0b4a071c31885d50bae1a4c34b861d0c3e0f3436986c909162afa012c5c90aca1374488862b11f6059c10980ab081a060c2ac80ff03b2109c19884750146175c2cc87e516a203a410d802503e605a408b81fd069a14cc38041fd83b2016c06c821111c608c20f9c79b06fa14cc29883710f1e05b41c540258ed21dfc1808169022e14ac29986f70ad20e4c01241858a9210342b2891104262d443f282cf09ba061415382a104361d243a88757000a062c07d86330bde1d742fb85990b4217343b085150a620d543aa4185881a159448882130e922d4410d87510eae137419c8183149212fc26e80ab0ec2060c3ab84750146175c2cc853306fa0dc41bd838f0ea903fe1098729081a159426e8549059e1f945a8821b087a0a9c15080ff031603ec31985ef0e7a17dc2cc85a10b9a1d0428a853106aa1cd207fc5490e621cdc002c0870d0219f434e86eb0d0e0614353822f000a07bc0f980ff0b5607f221ec40d0aca2444109872916a2086c2a487310e6e137419c8a49030602ac3a0843d097f01f42d281c70c621754349861f155910f639b84750146175c2cc852b0a66157c1b8838f0e69103631585650b9223ec0b3891106621d3439681d9094a1e1c0b481171219060e0c18a630bf60baa109c9110aaa084a1aec35d086507e618688728313169411081f8830f06240c388f905d508761ad858315cd06162d0843c82cf15942e488fb081a244410e82fd0c561bb42a48559030a0a9c1508613097e23ac190866d094a0c8c0b3466d991e1d8225fc29d05fa1e6c3c5823b05ee17c4074810d00c21e5c12c8a9d098607fc25f8c208c27156426e85a10b8e1f120c2c5650b9223ec2068911043a152419c81a305fa13742e4862b084e02ac41384a50646061408b832102cf059c11d8613179e0bdc2f8893f01a604341e085c306f9059e38f809b02ce261a0c2c2fd0f3608ec17b80e9021a1e5c20e8a9d14922a52055c5590b4227d42eb85d50b8e17bc30e861f079a02ac0c2866c8ddb24442b284dd066a0a842ac86ed0401209e17e874b13be1d8461a83210646026c11d893f05ee041437f421d8b92152410e46ed866e0cd405486ec881b152448885650e621cdc26e8929104e)) (q (ReplayFast.packedGroup 6 0x1da2151c33905461edc3f7881d080d0a8e089856d0672190c0278a2708f6049421988ff0546258c01087b30496029a151c433024a2afc10987e512b221bc24580f1051a007c15144078fca04944ac848b01e223fc203456d82261e742b487870ada15d64b287688adb084c1228339023e049407888ff10ca0a344ac45698c8602641f9819c8227023c19881130e7102ae07480f50eba2914055438b8bb2183c60f8b9915120e2a260c3250f71044e19281130f061fcc41087b909170b3c065834907ef081c437434994d62ae2089c11310860704192833102361ee4181822392b221bc10d81ff0445044e19283310f3e109c08d87b906061c8c4338329064e046c5ab895910de20ec10d81ff099a0fdc49f83490226038a1f9c4cb07ed0e9e01f84510e3502ae26680aa8693026c3ec82bb06910e2e4a9835f080a0ba449286cc816305ec0588176856b0ad415e80110012004c374419d951e287c2c3879c822b2e5c5cc411382ae1a1405083270715016602c8211006d023e0a181130fee20945c38785022a023c42741158286044c0ce8871108a2d6c08a419d8286044c4284115901610442b08b770f41044e1928113022a2d5c3d287ab033a023c245419d822a2d5c385833102360c0c16e82e1170e24d443a81ff0ed60c9c1948674822b0a3c089c11510e2044c2608840822704541f984cd0c8a1fd42cc829b074e11644d9844b033a044c20988e512c10e9e16e860112de21d20cec0ab01d200ec0ce87e501361ed404e83a687e720843f983f2822b21c408a88430c86258423d8a270f31045621d84cd148a2d8c055819d01d200ec1928114874f032c29c85c7170e0b741708121041a04f208ac5bb0136192408a88ad074d155e3c785930885131620a86c681571144055844a89831f9c40a808e894721cc3d941e9890607a2245c7b716ae20e2204c8730f6d065e269819687e72134047c33505420cdc0d5808e875b12cc2d443a790e61d32147c8730f6104563ec866309260a3c2d9811487270944314438d8b262fba1abc643144d0d161f583ed038d0d0e20184ec8683107c216433b8eca128c42141c589a60712173c0870d4619f437286690ce6049452682e7098e099c597800300a90b9e33e86e5149a049453884c709d62cbc4478021085e17e42fe85ce85470d54447429f87da091a0b4c81102d10a3e3ec84a30cc5091e1f58b23102108fe15a823e84272a1c40a41c78c1a2c8a0b4c7e3113d053e3b3875f0ec61d84522875c828718240a18821029e159426e8005066a0cdc05481b303561fcc0b4829f0d2a084a0b4c1431042053c3f982e105ba18d4011816916961b6419d80a5024905a635782e08287091c0b481430c12159400281c7000a1e720b4c143029e18242b284dd000a109c12382cd036e0b8416e89610c6a008c3fc83cf0db6122c2368a8f02d1050e0a786090aca00141238b870285091e0a781b3066d084e3048631042618ca11fc0650181084e534856c83fb05640f9c17b0d3e05da0d3c1ff1189053e186814f0c12159426e8005084e243c1668143038e20743b1879d0d2a12940b481a7151d05a63b18117094a137421382cd103a1a540f9830b04d207f400d80110fb205e403a8169014107f600480710d7907ce08b815302ae006c004823f182d071e21382cd09ba182432581b70e961e4425280990d2a30640d38a1e836f192c2c782bd0c52303c1c641a782b205a62368427059a18cc5b8842f085a29fc54a835f0916141c5a286da829f0914304856509ba0014213890f059a002c0a7864b0a9e2ee45668afb12c60b7c4f5835b0ff21b6c377848b075e1612005c57f0015053e04c86290fd230320a2c6310c660a4453d4135822e1e1a07ec1170e0103ce28580070e7603cc3ad81d901fa12943ca8117190205f435889bc81fb001c41840f3800e03cc186880d0fbe04ac3048335066e06dc0d38865051e03f2079c0f3000f053c002850b0c560cc40f98145026a05a43258007094a30643148a1f02b22fdc5ec40078a16051409a862b000a053c0f9800702d2050c325874b0b1e0af4445838d0d2e08441a0836f0ae905a619887630f3a07642528169022e15e20a1c7810c961da40e38748826b0c3409a814f000e00140a14145826a053c00381f30c12142c38b81450f061d940ec879f057a084c40481fd109215745a88117043631bc35883f30f19084e3cf876500ce1f9408b80e918de238a0fec1d90a7628d42bf81ff051201c408b8c6f11350516002830d028715643048335066e06dc0d3854710c904d60a781f3000a142c3db81350e9a1ee42d586970f5104d62e687b8809f192c0e340078a1607cc09a800712ca00143db874d0c9612945138786800f142c0f981350c12153c2ac800509ba0a8c2e6804f000e18c42f785fb0bee187430f82eb05d2082c0c582210cfa021c37286f1098a0d5c1d385850d85001e30484dd000e18cc1868142800f18242a782a30ab200142fd85f70c3a0bac174820b0442087c2d686fb0df21a040d380f70672001c12383430a31050e2a782a30ab200145678337034e19f404386790dca1be42d683ad075e141c262820b042504d60a18609026a1c5a027c609009e0d1451641438c121c5c2ac87f30f72013c0a181451012119420886090a9e21240a288090fe615640fe85fb0bf2) (ReplayFast.packedGroup 6 0x12f418ccb3b0c61073e18c81ce8b0b008c17040e185ce211c2a480e088cf019c17f826281c31e6c5778467109603843b0816b905a1c7c07e84d50e82002c3e6816b07c903862ca846710962bbc416879b0e3e17f43b080e1170a1f3415c82ff0b0a0e2a2fec46710962bbc416879b01fa1d042ebc00b062e1f322c2c6471091119e577882d01960b9c4238a4d0f36137440c87eb0c56010c23385850252175c27684850ec20c443da82cf0bfa03f43a045fd824a2e5c2ec85d3014a2cea2fbc8190fd6293c49b86c506be2c6a2ebcaef01960b9c423882d08ce161409485d7149a1fac20184df167625a431845e78226293a2c2caef105a032c2eb84e1085a18042c282dd12c606d450e84dd0aca1fac2e745858f361d042c28aef105a175c270842d0c0210cc4b48467149a06e44d880cb09ba1594173884710321fac31885a516761a941e88a308baf119c577882d05ce211c526879b0fd62a042f385ab037e1d0407e81b90ec1139627285d68bcf0b9c4238aef105a032c54084670fd613ac201888288cf2bbc065882d05ce211c526879b10321fac25e8a8108ce1d8407e8741035a2aac31988f90c3a0b7c2e8c1130d89119e24284668b572cec2f7459b88ba26820b5c0e1019a054c0b580e3055e00c44f245978fe20cfa2c2c76101fb034c06c80fc85cf0b9c3e685970b0a1dfc2cd8805041205542b4459b85ce1f3438f85850b3616ac3fe82cb03b6173619f830586220c122d5c2e70f9a166c38f879b18121ff22cdc7610b0a16563bf8209109218145b2882c8b0b1c7c17387cd0b560b1c2c28805062e16543fe458585ce16143f585cd0ec2166c416835502aa2a9c2e7c1130849166e2cd879a8b9b24e42b445858b0a21cc3da45c797f61e6a2d7c2ff071516ae17385970f99166e3e6871f0446045c2cd870102ae035c07f81768b37172417a827d0b22162424b8a668b2f19344244595882a02342b085eb176a13122c2c2e706221f322bcc06d0ff90b9e26e85790196212418687610f36163c302882d0aca212c1ab8499095a0b9c53345798662137406585790c562bbc0214579909621cc31e456d970a15a6577882c89ab1e6c38f806d10cd134e1e984ec8953162c3cd41a581e2069408f448b85721e6a233c1a909d10ace19f831b0565001e0058006873b0e041ce8466888b08243bf443d85fa08cc4908c02880f056421e427d80e209f21fdc64f0c510f96111817887bf156c2d885e480b3055c02c425f80ce157c12f40538a92258c1068205022a0d6c50e8052803b019c22b801c872b032c223891309a60002093c139024e1132017c02f07be0dba1c6c0d301b2259437b4107820e11321c5c33f03c21ff2080c1010f110d2614b857c8203162c080433383fe22bc1314307854e1f4a17ac8af182d0a8e35b86ce84272c34109424b8b360bd2113c2710fe20a12111c3131175084e26587f4837b0edc1e18596836f107454e843f01f21bca0d5c441087e03ec517419181ae06420aac3550a9a24da0a7c55d1305050e01d8444827b062c3f240ab83c6073c00040998c1a0dcc2a18524811f0fbc60a85ae80b302c440b4055842201c410c800906d212a402c817d0326026a027c49717f90086038803713921652005c14301321fdc3928825011e0c343b387a1022e0084122848b0f76203c036804f0382039c5068125053a213c005824b07f6258c431847b03e600c410a404f828602640478851061a1d9c3d0802114d61fdc4128845009e213c10485510a922b3450682a505be1fe436786d915be242a010c1430132023c3d0830d10a21c943c2814f101e05540e08143011e0264428830d0f421e143b38725029e203c0aa893b057602743fb882506720494010865f0afe163c42785491732307c15089eb00aa0d7c05540218fee07fc16f8601027a0084217415585761d9c0368117108a235c0ee81790556055c37e8211182e247c1c6414f8132050c04787a110a20c343fb88250f760b3c0a781ab037a07041998845036e0a8c427414f8662046c18181430132088c3dd4113841a2dca075c4d502a902ae102822681330c940a1808f013202ac0d981ab037a070419987510eae1d340758b5712b20b3c11582a3029d02ae04c808f0156044c186833905421b7c109874c822702ac0478099194e044c18386430b1e18a423d830d0ea21d5c3a6875f0c1e0b3c5828349014d0c1e18687628157026404780ab06721b7c150830d01d71d443ab874d0fca0b3c4ac886f160a0c1a055c08f01320c343a6876301561f9204cc113011e03ac0d581bd03820ccc04c87b30fce20545ab82cf091621bc3cc88350efa07fc0e283b3124e2104151cb970729026604780eb022606ac0de81c10666191404c857f07e60a8c203838b07c9101e0478333038206f40d5878707171524361838a85472a3c15143958a920e2a173c2710b6615f2151c79d0ad21e62075c33102360c0c089814306720a8c2e48a0d0dbe0a8420383950f4a1eac4298125023e0f943d9805501d6062c59784eb0ba22e644f58021013f081404f4055949a19dc33c82e70cde297449a801f00a90f9632284a507e6222c13a8a38872b045c5068113042619142528099111609d42bf83f3002e003c35987e5024a21bc60f80f107c9084e21382130fca04944ac886f059a0e52203c7870446))))) (q (q (q (ReplayFast.packedGroup 6 0xfc0d781c3059e05fc38c8a4d01ca00f4387871505321c8458281a90e26117412f871b120e00b201fc03d00720ce401f829d04b21c1a09dc24d0026002400886ff01ca027c127813b034605ac009800900221d4c01e803904ae0ce414e82bf9382096212bc09f049e068c0b5860f00260024008875300021c1c01fc16b007e00f44df8a0d0e3e1c842db8532849f05ac171809f007200ec09f83010e12027c01c803b027e093c0b5860f000205fc0728089007e00f414c82bf02fa00bc03a841b0a520f142c58a9706a209c412b839d0c7e15f215fc499095a0f1448f816f17e90a661ab8927057a12641a883c4849f27040b5424d82d62704384816b013e04c608e89650e0d029612680a5049d047601e80391151027e14c81310026184c072800900221e9c08e817f08d60e0c04f42078e1e173a04fc16b024a21bc00f811f01da1c3c10384b316be259404f420780760e9a08ec0130c260afc00480110f4e070438681bf02d6183c072803d007221bc0ff811d08d62564103870705e605ac38787150abe00b4173cb05097d0476098871b01ca1154389816b0c1e004c30982bf10de07fc08e80ed001200443d381c10e1a06fc01e803912b2081c38382e705e7097415c870885cf05ac4ac81ef0e1e1c5429a8b05097e19ac38f86bf0aba0de448e8720840f05ac3878715040e282215fc16b0c1e0baa14cc2cf02d504c6009816b16ae184a072c0e511ee1c6a072c08901260244128894b00260394309800900221e9c47b81310e3509460bf88a6826305ac07a811f09c22162093c0f1035a047a072c013001200443d3816b0c1e00e401d817f0e3204c40a0814701ca2934093847b0e46050c17f82510001050e0b580130719049e004817f002200e401d81310282051c0098719007e252c093871a8263004c008800902fe1c643d3803f007200ec0d1813109d213b425983f908921c6c4a0834f07360d5438941318262050c0b58013002200240bf87190f4e183c171847b090a11f437f872303ae0004180825182d6004c008800902fe1c64044803f007221bc0ff86e906ae1c840d48713116e095c4a8836f08360e6a0d4c70f0e2a0d5460f8aa70226296a098c1a302d6004c008800902fe00f401c80e5026221bc0eb81ff0ea60e3412c829d067105fe302872282d71c2c009801100120c443a9809301220224391816b0c26002c30288a682d700ec01e83250e4a004c008800906221d4c30482f700721c3c38a800105fa03f4383846105e21bfc0ec88de81fb004c0048011019f001c38c404381120024327888b0c520a242528076805b2124016883f019e1f3432780430efe08241888c2c8087010c06787cd05fe00b441f81e509160cfa070c2ff07160b143fe40cf909203843b0830d019d03863cd8043005a20fc0ec84a501fa05f42038176819f1814416879b0086046c016883f01e6212c32280cf108e163c1c940cf8c0a010c08d80f310961e6c016883f019e1d840ec84a502d613540be40438ad22124070874100161f340bf85c7005a20fc3a0800b0f9a193c02180cb10321fac42388550c5215fc4f58b9904120834102835b0a1e1dfc3cd82f911161ed453382cf10e611b4109884b031201744b48ac2831310a4301861d0d2a21ac0b189f882ff0384016883f0e82002c3e6864f095218a2070c02d107e20643f5847b09421244533856b00bb258c2198341143a0834179404395de20b4021877f04120384303854f12c62e344f54043909218143a0802d107e20b400587cd00ba010c41640e18e82002c3e6802d107e0176327884880a7143c214860280871d0400587cd09161d0400587cd005a20fc38f8043067e0b7c0d1881b03fe049414c804104b1010e16783110f6900b6016877f00ba26d43da8311005a1dfc02e80cb136a1ed4029874109ba0c94000402d80ba010c23d81a91092010c2558761005a15b43e640cf90321fac095402d9092010c24a84a714ce12ac0298741005a1e6a02ec849008611ec1738847019620643f5871f04a2033c25684a707c60f843b0882d0f36258c18b81ff1096293414482b9055e0c443bf817f0f6a062402e40cf84a2014c3a0804308f61c7c07081610f36033c5338495062220b44b181ff088a0bfc15c838b0c4a0a0c388825900c21ff2067c04309ba18145e0402d84e2162c17f82b906a20a14016820f13021c040f0806101aa04fc0678bf481c3010c3b0849914ce1d84128879b0e3e162c070822684a3014c3a0804309ba032c3e68001061a1e6c3b08499095a13545338325123e27043da40539092292c0298251008506a64b0882c80a7212402180530f9a002c186882d09561d82029c84905ce014c3b088550c0a06a441640539092010c256849914ce15ac255882d08f60b9c42388190fd6258c16c805281c31c7c2bc40438ad20b9c42a85d70bee179c3b08849084e032c26e862b008607fc3cd82090efe0ae44a880e10e3e0afc2c581fd14cd0afe2f38761084e032c26e862b00861c7c15f87fc8bef0b9c4238a4d126e0d6c2fb440780e201d420345d78bae1d0442585e70ec2038438f879b130e219a2ebc5d71095179e173885515de20b45c287cd035306a418b884a8b2b19a42f3889e8353121406582e7108e087452689690fd616540d481b90631165606582e7108e1fac27684e90806) (q (ReplayFast.packedGroup 6 0x21cc2fd82d1003e2eec470890480030174202800100aa1d9c186887080ab000420282a70c0a23b43b240018a16032c000840510a2002c41881610f3e045c0c883fb00e2037c027843503e22a8c13e805503261e0c0f582090a9e02f41b4857f0b222d044918655109910d62858405001620c4065800110a21e7c02e81c10322045c1fd85c108f610d444b8af71075170613880df00e209f40bd815303d602ec5018285042216242dfcc2b0f05142e202800b12f618141534405819600043a287470c0a142a1e4c2bb055a026a058c0b1094e05da1b0c56117610a8e1e48361054610122dcc21b008516c60bf81068b2f00f4320457988aa08d22b4c1310c9a0b1c2c381430bc9159603081468767169415fc98512b107f609281210362259a00ec01d00262e3a02ecb53019620ac02e87cb0aca21142b48843057e01742dc877d076620ac3e5800b0e7e0c343af8799022e22340fe43b390561f2c005873f0c5211ec4a588350af20c343af83b30f3115e641580cb0f961594422856985ba0b3c58543b3822e126425685f5076608443d34115807a04c408a41fd9086162c2c98abd0c4e07f2251c0e5007a04562f184d480bb01743be882b057e210c08a88410aaa165c02e82090ef90b9e2bf8a9a822b1df42b4882a80bb20ac15f8843022a017417340118272004417b80411479017616387e7102a21bc0ff879917f6163c23d828300ba10cc4b482650a0e0d5428989cd100504562d882bf1056210c4208579062e1ecc42284a30fce205408a896901962b0c02e411590de0b3c06587e7102a11ec3148549160a081408a879906b6143c2c58593031211b455e4579866215e22d8c2bf0e7e16e43be85b10ab516f60e785bc8b730afc2dc88428b7b0bec19f82cb0a3916e61228a05105616de10485978ace15fc4f545698412258c3cc847b17f5159e104844f981a18a2173c3110f650afe15f89650ace0b9a15fc567057e0b9e2bc87b2857f1df415f873f019620ac42185670f9629e445282cf10e621bc17380410242049407880f50ad227d4318863305d2169453981ef089d15a63f388150bf229d434a42e78efa0afc06582cf1086159c2db882b10de07fc167877d0f9629e445287e7102a16c412e82e7023a200c5cb8c1e85cf20ac39f82cf0fce20545cb85a10a6a0b3c06587e7102a17542e980ad05cd0afe2b387cb0b2e1ecc2dc85b10f9615a415f45b981961ecc16785b784360ba22d8c2b90f310afe3e582ff057d16be07487e48b2f159c2bcc3110f9515b612c856980c211222b3c8431056032c2b28845151a002c39f87e7102a188c3cc856702561d7a2b3c117111a261c26a45638426026a2afcbb910dd0ace162899e802b005413681170d19002600482b281c3002407041cf8012073a2aec0090b2d156e00485ae87cb00241f240ab801202aa113c009044d0166004805883fb00240fe42238012088a299c009188d00d6004803483e700240f9423f801208fa298c0090ce9054600481508a5f0024625452d801222ea126c009049914ae004889c8a5300243f042af80120aba1a5c00906950efe00483be8a4f002446143c180120f021dac00907691476004889289c30024444432b80120caa26ac00910cd0ac600482b0856f002415b44a980122462253c009102d1256004881289170024407444980121ff204dc00901350da61b48c2e826b04d43a644458f462ac43a64407897a298c27440cf8c0a033a1fdc00b0e3218143c643df917a1132016c3df0059053e0a7802c87e72f9c01643c5970200b21d3c51d176d0e764f4802c8727309c016438d936e00b21c5c9e700590e0654b802c86ff14743eb437d92ba00b21bdc99900590dbe1be802c85e714742e2429997d200b212fc8ef0059095e61a802c84a314c4016424f954200b2126c8b90059090e4ce802c8477263c0164239931600b211ac8c90059084e11c802c840f149c01641a9846a00b20bfc37b005905ae2dc802c829716f401641438b6200b209dc5bf005904e611d802c82631574016411d8abe00b207ec51d0acd03962ad802c81c714742e040938a3a090a048c53300590226296802c80ef14ac01640438a5e00b201fc51d10a900f62db802c807714741c040398a3a158a009c51d06fd004642f802c801300e401f803b007a004c00480110e461ba4021864511160fcc1e2404380861c9201ec039007a1c9439180438c0a03f201ec03b007e004c00480110e46129432282750dd100ee009800900221bfc0b581f9007305ac30782cf007e1374044803d00721c3c38a80130012004438680e5007621bc39186e903fe193c4458077041a2594102891f0e0e0f1408e82b904ba11b42488613008614d45fd857f0c0a1c8438c8c1d17321c4c1ad850f0abe00b410985f30e4a0624216403b81260244044825102d600ec43781ff084e004400480e30e1a004c09886e8807705ac01d886f007e039438681df02c205ac39184a502ee052c4fc82068077058401f89b90e1a1c0c01d871b0e261c3401f8c1f06aa15fc4a0872308f60fea072c87302d500ee01c803b08b622d204fc00b084e03ca01fc013002200240bf87190f4e00fc04f80e5187e1c6c22e89390e2500fe39180090022004c37f809f01ca093409d81390286004c00880090ea61e9c0b5809f0c1e000443781ff0dd2) (ReplayFast.packedGroup 6 0x1eea34fc4110d2f076423285028d2b0f5431bc4991961172e2c383c307721e8415e81170142305c37e452d80161d1c2a8880b1812122c14c89bf0f751406000850087cb08ec04d418b822e1f4c224806d062614b418a82af03160c240ab81590dfa1eb45f7418b8fa60f940c58bef095a21420c5c2ab10a1023e1b9850506aa16a44cd895b0a4214ec31b838903160a4447e85cb011d0e8e2b0841107451a162cd810d01562182087c10501a632fc087809a8d0325b43d0467d81b2034c37e43d5944e1e821cfc3a107aa0e7a28dc57f105e20cc3d78831136a18a426a851b062e1f1a28dc30d0f2a1d6c16184ad093201b43ee82848547146c15185d88c4b160c3124077843601da33dc543162119e60ee809a899f124425087da83a7074c267805c8cef027425f41e78a3a079c0044675857a1b1a339c45909f118b615885e8894f074c0f3809a8763163431641f382b205c63ca8117076220c433a8bf5061607cc13481710ce601c40b9806d00ea1c6404d87dd03422e720b8c7af0e760c2c13482cf06621f7c0d184a702e2042404e83570fca20bc19c886f05422c1410285c48ce70aac33981788ceb045c64081f397ea07cc24c8673895a1f6a1d8c323064a0c845fa809b00da20cc198883107621f6c2c984ad0c5205e4000850103b90ec630481610fbe11b424c82ab17b2068c0ee84b30c6617bc27483b10ae6123430986d6810b1584042455d8aba079c224466d816a026a334c1590161199e24884a1075105ae23b84d880531044072845902fe05ac1a285030742269c014416b893a079c0e9816a853f05fc5b580e5053d198e4bd865b909e002c53787a10b1e159a2e8c58b10d901fe03f85d083fb01fc0fe418980fe06222cac07f0b29195e03f8a5a8cab01fc43544bf80fe12fa095c07f0255011e03f80468ca701fc34a465180fe2192327c07f16390bc603f82f08be701fc2f9464b80fe2e5a324c07f0d49191603f867a8c7f01fc519463d80fe21da31ac07f15e118be03f8aa88c4b01fc518462380fe2ae230cc07f113d184e03f865a8c1b01fc333460780fe1b522fec07f0d9117de03f86808beb01fc33e45e780fe19e2043c07f010d178e03f86768baf01fc36245c780fe19a22e2c07f12cd128e03f8906884b01fc44743ef8ff210921f4c40b0a0503361c680cc87570e3431443a99436005c00c800f019d0e96232839988260e6a1c9c72b00161e221b4c37504950d8e20981e700b90d160bf845907310a7e2088307099205fc1278363073101fe03f8820848f05fc5b541eb89fa02f427c4169899a2b52066c4a10c5101fe0f5807e810b10442f6407f80fe0da43fd40838c1218ba03fc2470f860e4c213800b01e6091c3e180cd0eea0e4c0058737075601fc0428083074a0ea41a28169104a11740bf839507de0fa43c8829f151e207400084a28aab0e841cf83d5001d0fb62668640848f0cc41f683ef048e17bc54142478aaa20741238bfb0f21170627c8503032a079c0b5c09b056e05ac2f545b188ca0794281424781ca11ec56084a10822124415a82468aab03343ba839307de0fa42aa85d30afe159a0dbc61b036d12fe30c84be8b23184465241ab8c3606aa0c3c615030d08fe045823e8ab711742d842b383c20aca004c2f9001102ae04680aa8ab3117c47940018c9a000226ec4dd0ca511ae26e846a8963137425844af89ba12ba280c4dd0cad106626e84188837137420d44d989ba136226bc4dd09ad0176280805c89f713ec02e44ff89fe017227ec4fd00b913e627c805c8a07140c02e41e383c601720f3c1e700b907360e6805c83a3074402e41d383a60172264c4c900b9124e249805c8923124402e448f891e01720f2c1e500b9114e229805c88b7116c02e445988b20172232c46500b913d627a805c89e713cc02e44f789ee017220bc41700b9104e209805c8823104402e44f189e20172267c4cf00b91346268805c8997132c02e44cd899a0172205c40b00b9126e24d805c8943128402e450b8c92017224fc49f00b907660ec805c83bb077402e44a5894a0172277c4ef00b91276328805c88c3118402e445f893a0172202c64b00b90e76322805c83bf077c02e438d8c9e0172183c45f00b90ad60a189148003190c3258000853f0a945eb42478032005c00786b2819b0e7402e80cb060e1fec123829f0e6e2a1c3e187910572033214fc46308ba0a7a123c3070ff6032c1ce805d080a1f0c543873700ce07ac00083ef07d20ad41c6881d0a92174c3c8857f023a0fb454281bb0eae181460b880d116e05fc123438d8c860e3426a42b587de0fa414e8bd7103a0ca415a440587de0fa42858737019a0a741638bd71039033618387fb03d610141ce805d03d60fb41f783e90a92139c54285d308f6068c0da857f0eae1e442248c1704ae01b4359817d019a0f92285c331086a20742a48a8b053a156c2ac8a82886b1934163855a880b2074126855910490e762ac839c87d71814079404382fe010a1cec3070ff61814406882503d60fb4065839d048d0da61f583e90a9a0da21c9c60510190da61c4860506d10c1e1c9830710190e4e1f583e90a9a27c21b4c35510190c1e3028820853f0a7c40642a782ca0b720f5c505019614e41f583ef0a4106462c58392800300043e88605060d015633f80cb155e06d416e812505c2))) (q (q (ReplayFast.packedGroup 6 0x47412e859915890d0e04e84d48473275411c847d090605ac3c382cf160a053c2a481c50f160d0c2ca8599163e0a842724239843605ac3c382cf13aa2c140e2814f0f16287411c863d0ed20474021894b0f2d0d0e0b587870f16086c31e83f30ed10a5650e865d0a8a21ba143c5a304560a1a131cae105d508e60e18342838b1e3c4ea8c1f029e160c2c089d506aa05ac3c380050f421e2c1678b05154e250c314839d02aa081433586550c7e2b2a0a7c9d50016109c0b587870f161e7407987a10c860b3c0e2878f02da15340fc8b05154e1d2c2a881550ed2081432e867107ea0dc40a7857f0c52135423d8499095a02742158a0f00a2107c2b5826300fd053e29d814e838b1e744ea8427001603cc3d0864306620e4c0b58787038a139c6538872838b05ac3c3879d13aa109c00580f30f42190c5c2874b038a18a426a8499095a1054507838b122e15844df8768838b05ac3c382cf13aa2c145c2874b0f3a109c00580f30f421e2c2c3819d038a05643cb84d510b60c2c04e84a3052a08e22bac0f1030e12f40c644e7894a0764314819d099603442ee864087a316bc09f43cd82d61e1c5b38574877f0dec17f816b0f0e0b3c30782e910de086c0ff856c873309141bd414783ae05ac3c382ff00ce051c22e879700061e843238b0f09290b2e02585c482cb059408f41e183c20b2c060423f8baa08fc2e9405380a62e621bdc16b0aea1e1a1b0c41108ca017216bc2d713f50bde2bf844e85b70e343cf4031883a11940468885006105ae188816a85931274042426387a20f341c8423f815a192211ec21b13fe04e20b5c16b07261e54100c6050f3d06ee16d8b75168e0b441698585146d05ae3c4879f02360c941f587a0826704740d44107846a111c0cf84d8820b105411f40dd857a0d82068c4cb092213fa018c09b12ae078c1cc814706e223a200ec2fd0d2a034422e801d002604e4443401d8d2a034406e82fd128a04e4086845109661174018801d0402041206ec695021a11440d080d505fa231c06e83bf064a136206ec695021a034422b80d500620bf4083885d01ba06ec3ad8007025f0c943b341078d2a0bf411b888681bb00c406e869481a3034434a81a30062037600e833681a31a5408682fd028e019c0308887046e04e4068809a81ab1a5408682fd08b6221c11b81390156218404d861301a3068400989dc815701840f1814680631a54086837b06221a5405582fd021a231c068875301b21d3c06e87c701aa116c242813300621f04015805b0196004c22884b312d218cc27387d307f20ffc19587cf0592030206ac3110d2a0bf408688c701a21d4c018892f0272004c49e403185fa016c2cd80ab00660df422e803101960434282805b05fa24bc2708193043608dc131809b0a6a02f411e839a81a31a5406582fd128a086c09c80d108ba041c1b8812e81a30c4434a80ab01aa1f1c069874f05fa251409c87c1002624f449c845a81570bf408688c7062202ac3a9894510f204e422e801301a102ae08682fd00b604fc0658861064a02aa068c2fd10f2116c08680d117c20664192816a803b1a8c086831105fa032c192832105ee0c8c3e981390136007403087c70d0a004c3e0897312dd1a8e18682fd021a0bdc09c801d06460c8404d8061064a032c055813f0d461d6c04f87668d470bf408688c70d5e036463780cf0cf91a5619283110f9220f408d83eb1075198e191809a820b198c08286a518061a8c34a46af85fa221c11b810e8d2b1a5406846a58cc6182c030810505fa0c94055813f0d47035406988330ece0c345ad469582b60c8404d4137855a04da331c3110f82046c192880b07d62022327c05b1795184e0338465028d18360308b928bc720c406e878c891b24e4403443f891a10fa0e8c1e303a2026a246c09f0919175e22d85cb83d61352246c84f091a0c943db45ad8826026a2afc4a109222a7a28fc1e308260172246c84d0f3a07e43b181170c0a20bc005874301e6213c23a801b01b201e4038848d001e01cc0ea84d4891b247c108855e88eb034c26a8327065207544d64441801610fe57f882e835306a4021442389fe13f4208846887fb105c22443db860e104428143cf8eee17f21bbc46513b50d1e0f282ff182106e61c680e0829323643ad4089884603e4220407b8d76175a023c06708c60522001c475097210ec307834710b223842f788f901f603e42fc861f0c3a1664174843f04360a441b8851f01120ff429a84e700f6178c04381ab0c9e19bc34e83cf0722011c0288003045d01ee25c860f11c2187c21d83470bde187442c80fb11f20ba414885f9087e147c1fe84e709d6086c2cc8371011214d403d8b5f03720e441e7860d0dba0d54246407b80f612e421d834711c217bc1ed85f90c3e187421f83fd06ee139c35c86bb0c0e1bd41e985d90b590f6e25c83da83cf0e340f345bd893a079a296c49d1145062e3d0818b0ecd087e49288b105d203b410f865c844f0d7c572820a8317045c0c583b90786028437e8071044e162c428418b8662062a176c2cf17122714176402d800200b21eac61310f500b6599802d0c0a18a441986370aa2172c3c2402d8b7a1e1401687d30d2a0f5425588330a5a1e822dec5cb0d2900b63d0880b005a1054224402d8d2a161c160802d0b9219d42f487850b32198c29e87470b7a) (ReplayFast.packedGroup 6 0x14d407289d914561cd20e9c45f0e7611ec1fa894b0e7a0e841e68587029e1d1c1df872f080a276451a873508b2074c15b85e90b6a129c2e643f588be0f342c3873b08f6053c3a383bf0e5e1014163808512661cd21d0c4110e6a117c4a1873a829f10140a783a1079a245c2788ad487e71014314414f880a053c60c8405029e0fcc32085db0c510fce202814f09960204626414f88f6117c39d83cd029e252c39e43cd89220f321efcbfb01210f362508c4c878f0c943a343bf87d61d121d7c59301210e86202839886af0d5c048412d8c1604b216dc41105b50e6651380908727163c048438b899a175a1c0c09b082e06363168090830f12f45708187030606321bdc49306750dce20885b086c71cf4005882881272354049433b86c6128419d4363954612943ac42e98c16286216dc1d100b90b562c58a3e858314ac04842878c2e0dcc57585a884e70b0404842018562152a0e6c50506aa0d6c2f941c5857202420dec4b7162906a65ef840108de13aa0d0c47d085505b62158421083e19520b5c1cd0cf105765b4805081d70a442e240918f3e27543cf80eb0f1e02443c4815d0f3a1934349415d82d61e1c16780eb0f1e1e2c0a3c64b183d041e4a1862881d71e7c08387970c0a1e5464d816b0f0e041c3cb80eb000602443c4838d0c5618a40a381bd02ba2d5c395415d88ca079427e81a109b5051e083879702d61e1c075800301221e241c68411028e16c4395414782d62d5c3c340eb820e1e5c3028795193603ac04887890f42191c0b58787059e041c3cb895f0e56119418e81c481d702443c487a10c8e18143ca81070f2e05ac3c382cf02da30fc3a5895f0e56051c314815d01d606f415b83cc82bb15fc04887890c8e06740ae85990baa0a741df415d8c820c7c26b41478c0a1e540838c9b0f2d041e08384550f2a1174395845901221e240b587870f1605743a58147030306d424282cf12c608e44b28b05040a22ac5268a1d014e13b431786610a22100c1d985c682bb041c22e815c818b19542fe89f90d1e03140c0814c831319542fe89f90d1e05320a3c3170f41041e3cf82010f2a041c0c4862908f610cc0a38513089d06262bf814784021e5408381470e9606a439582d50a0a14e40b587870c1e145c0ff851506be0d6c1cc876904e602443c4878b059e0814143894d085a093424081890f410a1e0b58787070602443c58b010be6086c115879d115e07f42b083f08353041c048878902d61e1c43780e111a5051e0a3815d8e5605ac3c3809102c209cc3c582cf0c1e0bac16f80ed0b9d051e048878903ae05741bd82ff028e184a0aec0e902d61f943c3410781221e2408387a10c8e1e7a083c0910f12041c3ce864d0f3d041e16d83630c560a1c2e482e9035205fc0ae810683530a1c0d4817f02d60f7a0d4c1a902fe02443c4837d0ab6019c17f86e9006a0e7c1d08be308350ba60b587870a7e0ba21b1c16b0f0e14d416d811d05d3168430789f50bf62cdc1758a110bdd0b6e0b587870ed226fc16ac16b0f0e05fc4f987e4850f024416d878882db02440b6878884e705ac4398786849b11642668363092908e60d68574838b129c27e850309a216b20dbc5c9115e15842f2416d8a721524126879c812302443cf41698026111a0a7c50b02d104a62658bd8822315cc2b8409193aa04a42bf8c1f02da0f1c04881290afe053c2a4890302d61e1c4ea860f0f1606dc1d78507022217540e285730b3e0b5c2ca411193aa053c2a481290afe06dc56c835f149e1e3c048890302d61e1c19883930c1e1e2c15282a10ed20b3c10282390cba0bac07c80f7071617dc088824a8473053c1528769054206dc3c7812902da0f74048857f0a92240c4ea8331072605ac3c3860f0d72179c42d879706ea092c1be41b78f1e04a40b683dd078e02442bf814f0a92240c4ea816b0f0e0cc41c9860f0f1608e415282a10ed20b3c58281b70bce216c131879705d20bac31f837d01ee08a4335423982da0f1c04881290afe053c2a4890313aa05ac3c3860f0f16175416781c50d2206dc2f341c5835e0ce20dbca4d0c0d05b60a785c9025206f40b68a0e835710742a489030c1e0d6c1af81ab163e0a842ea85d90522138c17482d5036d06ae5a681aa82db04a42bb814f0b9206f4048816b0f0e27542bf80050f420cc41c98621081a190419484d509ae07e44ac87e50e96086c074815702da14ec484878f03fe11741398c590dd105b62a4838106e205fc3c7816d17e102460b5878713aa04a40a780050f421724307878b073a06f40e28a0f0aee13541678b0512b21f9404e821b0c8212cc2668797164603ec1b884a301210716094816b0f0e27540a780050f420e742bf8331072612841ec81f90e961a5c60f878e825327540a780050f4204a41ce816b0f0e07e431484a50e9504a60b58787059e07140a7833113aa0e4c307878b0a922c1411c885b035e098c3cb812912b21f9423e845d01d203dc11a844d04520dc412586548473053c4ea80050f4205ac3c3860f170a15241a182cf160a07141c1878b04720a1c2f385f70d161afc4ac82290cba0a54210847d0c7e053412580c901f20dd211cc16b0f0e08e44ac438b82d61e1c55380f9069e0df43cb4239829e275400287a102d61e1c2a48343038a0cc41c9821b04722a9c4b2886f0ed207fc289806707e6)) (q (ReplayFast.packedGroup 6 0x11ec26289330ea913ae3b282fb0e9e002c27544b185f61d3c3b2800b09621d34275c3eb025d12c64df8748879b029c0424031970600c404d42fb85f61d921b9c49d06e50bee3a882fb0ec6193425880e106221c9c3a684eb079912c617d87630c9a1fa417bc2f712110bee17d86470ece1684258853d06221d32258c2fb0c8e1d9c29c838d1402086c2e483310ea21d24188874d000606f41c18355146a0ffc01c81ff072207141f842fb89621d24188874d01c21c9c30582fb176614e428285a30fca0cc43a880f105ca192c11f42fb8b420c5c3b341cf85f6073c16044b1848a1fa417b8a4088df0a6c0e8401f803e2142234c2c705f200420d9c50309fe132423441b1828614b200fc5c90c0a20cc32d8785003e00b43b381b30fa606c40da87f70b7a1eec167846f092212845828bef097e15a2237c01f005a1d9c0d983df0fa5062e0c587d2834f03bc08f401f8b9211bc4288001005a1d9c18687d304e60e4c1ef8605062620cc32d87850a1a007c042849110162fbc1aa8299034e0d4200fc46f10a200040168767061a1f4c139839307be0c4c2e486051066196c3c2850d003e12c2286c3b907b2275c28685ec803f11bc428802d0ece0c343e985c900020e4c30288330cb61e1418887bb07be09cc08d847308922d5c3f284c5107a03a400f446f88de14ec43887d28a7721cc29bc3110f7514ae038828488df0cdc3e9849d08dd144624e8453091e132427e84a7088e004c11d446f90e60b843dd820908de0be43c244eb86620b3c22244af89220cea175c0fb05d5103e20784ae89cf146c52044e58e8a002c41844e38e6a002c3ff40938126098221bc01b0f010fee00c83fa806710dc0198b2a89b71e8c3d7800b0e5912f61af81cc87f7005c00783fa896f177c2ed828287f70fec39942878a0a0a1a24ac29705260a0216ac1010c51024616a80908403080404844938c9e024209bc1370121037606e8090891b1744048447588ea0242237c55d0121114633a8090832306440484015802a02421e4c3c90121095e12b809085330a64048427d84fa0242220c9510121008601080908433086404840ff81fe0242215cbf50121106e60b809086a30d44048407980f20242050c0a10121045e08b8090881b2554048427584ea0242204cc31012109be137809088071f74048440191d602421d0c9e101210d1632f8090863f265404842c3930e024215ec91f01210aee467809080d701ac048426b84d6024213dc27b012109de13b8090855b0b0c04842a7855a0242038c071012109b61368090850b0a14048407580ea0242141c28301210a26144809084bf218c04842238b120242107c20f0121067615d8090814f0af4048403f803614da017c4990cd1007e235844a8037213418f874300361d8c12282230f9e0c443db802f036a21bc092801f0c0a20bc24280a6805f088c3e7838d068a20e418f8743007e0c443db8605105e00bc437811f03fe03a404888af06a2157c314857f033a307c264825f100d00be0d182230f9e0c443db8605105e006c3b182cf054e10cc457844906aa00bc4034345863e1d0c11187cf06221edc302882f00361d8c07a841d023e29d42044223863e0e82017c31f0e8600fc08e8065082603040178345044500fe4268605105e10fc42684010e861f3c070803f071a0c443db801b0ec6121443788ab085a008c24681ff087e22bc20087430f9e0bfc1c1806704b2086c1028b0088032134200884f0c0a20bc00583170f9d10063f78605105e001c3e783110f6e0fd616783cd960a0f1e33b8448877f141433d42f591ce024215cc45b09f9088e4af883881c70d7c32a406d8536038a00dc31f0e860efc18887b7059e0b7c18887b7059e0b7404881ff109a0cc40b087ef057225441a8830f153e1aac24c81130446030c00d402b80da024200dc11705ea1b44547801b00560aaa062c5f90c3a10bc53f802301890516329814485eb045c17a801a877f11043e743a188821d0a02cc05913210c7e18f82ff072f10fc3e7431f887e1f3c18887b7059e0b7c0ff8959043615b421f88ae84d309a404842b784b2096c033803885230a444ac428185020242158c39701210846108809085531e8c00e876c84e31874561424d856202420f5c271012106f628285a10c2a2ce42d181bd06ea1afc35d86a90cae174c2ea8403055104a6094839d071a1d1c0e9c3bf0e5d04a639886050e760adc39682cf02521cbc0e98747049a07ac39e831f083a032c16f865315b622ca18fc73b083a0b3c58280cb0e62252c43982df116629fc2408163040a143c301861d0caa0abe07c80c8849b0b3c1e682df012207fc4ec82b906a107ae0f5873508b204a439780910c52164c2c58313189a129c26484fc83d71814349873a83a704a439782cf03a61d0c2a486050e76032c1d086410536129c17580e903d61cf412684510e6a0dc400983550712052c1fc83cd09fd07ae094872f07420244320829b094e0c7c24a860508760abc24880d103d6104c23443a189961344266873d01220abe094872f059e181439d82af12960b7c23d81ff0c520d442c98c4c8253074c3a18731077e1d1c09587270122129413a86290b2604a462642b786221cbc1df83c6856b162c04841d3829e1d1c1df872f07be0e8422f873b079a053c3a383bf0e5e10140e982b50ad2) (ReplayFast.packedGroup 6 0x23e3b6800b0ef1009629a82970a0a0e9c31580250f8e023c3e440258cf60d8a00bc393002e0fca00cc35516e9005e1c981e309a2101427880af049e06340228a1b07f6005c00c800f06960d340f184d109e210141c98263004a1efc30287db099a0eb456342638b760a4c2f441e3832e10142cb824f031a18143ed800f0032005c1a68a1b07f6011432084470b76098c16d87bf0a860a1a0cbc045080a172a0c6c045080a132c24885ca808b0e4c202804509de18a2068c7c7089e0824228876c815f00f40c64045849e10142cb80450816105c20884f3065602bc22d856f074e19042cc85bb0136066423c83bf158d02be202804509e613dc068859907da02ba068c405008a13cc2cb84110026102c12780d114361f041bf85050cf6065c3e440d1880a165c0228411002613cc205824f07f6065c022840509e613dc057c60508450116202824f09aa034415084ff0346078c5d6814f080a165c29c85050c161ef404e8427064a136c08f812501ea02bc3e4859908b2148c3e082e5008a12fa068c4d5080a093c156800b0252078c27f80d109420cec19281f914710ab61278405072618142678628854312442508a1a849f10142d9824f0c810a5e27187c0849f161c2d9840509a206342688587082e0d2404d40af849e132c268840507da0a5c563858d015d0a5e20284d10b0e15f414b838084c712442508ac6849f1014320424b880a163425085e907d20a4c25441c3884e001c00f850b16b2234402681c3098106a626a82ad0689043e1af8355021e06a208cc45d0231081e0b0837a83b30f241088280839b09a410040ff84220862002c7a30f5e00143db405981fe01620e1c4a50d3d04be22e80670ac2093c0bf812f072a15520c1c0cb027a060c597412783b2013203bc09d089101be06d804c8043037c010402d854a088459f401f80de0b3c3fb802d0e8e007c42788511312002c16f87d312ca07fc1068785038a051c405831306a2170c1e38959023a01da090c1a5038e07f45b4842481c3049c16782df160a051c3258205038e03542e28425024103560df8b69024900b60168785041221bc037402d90a2035412280e1086e2a3401683470fa500b60708245086e00b402681f900dd038606a87f701c2070c095804d11ae076433e868081c303543e988a501c1070e3fb812b0357045c026413b88ba04ba06ac85100de0b8c06a81cd009a081c28081ab0afe18a431b81eb085615f40a9832f05e604ea0d5c06f048a035421b854912ea20cc1678b05039a013410387d30fee045c33e811b00a2202c033816d0386293c1a7890903560df441e41c3869e01bc3fb81ff0a26240c0e381a901861bf403880368353081416780cb022619ac32e85c70d7e1a64131885b12b218fc1ba824b045d05b61678b050a922a9c49b82050cd62e642c085830c7e05b2028c54906aa05546318aa7040a044c32e867100a2070c0d486571205081e0e6804d048a035421b854912ea20cc150880b06aa318c0208206854307340268067040f075c17f806f12b20f4410d82f50cf907364ba883300de0b3c12280d5086e2c142a487f7090a30fc4558a0b10de10b441e834f040a07341be40d592ea20cc4288001005a01345c280d4821f144c0e340d581c21f4a037c8510a6e01bc103874680df01bc3c280d50f760c443e9860510662e1402682fd022e0c8c190848b0cfa0f2408782c30dfa189c20d40d593121eec190806f0f0a0c443e980cb00161d1c17e80d503a224d4405803188ca019c01842078fa6002c4bd418b893e0132037c18b00de1d1c005898880df062c3dd8207066201341048851022e122c33e802f03aa01bc1618bef094a12ac15a88330a02113a0c5c18b040f1eec5c3830d06221f4a0efc1eb0af905260ef804d809a0522099c31708920cf43f284dd01d204ca0e3c291057d05161d986490bb104ce23082ff0ac904be08e80670266156c293404d809a1d92057c40b03190136026874d015e0c443a74115959a0b7c07dc3ef05c102be026874d013e04ba026c965015e1d2407d8427000e1d9c02680eb80020e4c08a404d8a1a1d2405782cf160a03ec21380070ece06443b1804d01d618ec1b740eb815e002c3938749059e2c14075875500ce03ec08e8427000e1d9c0c88763009a1d740a285b912b1051607d8371038e12cc320820709aa0674496825c81e30a845948b1e81d703ec21380070ece06443b1804d126a1d72026c0fb084e001c3b3800b0e921c9c198875101d61d541aa8aa7009a0e74257838a809b0d542a4800b06860ffc0aa804d072103ae08e806708ba05fc1ca839f0eb102be3a480af0e9d02de1a7837c815f0b3c07d8751062e11244ac8767013a0b1410d82df03fe02dc17f872701d61d8c098825d015e0e4c14440eb8fca03c44ac81ef0c1e09c40a28365018a297c318848306ba03aa05bc0fb0ea202dc098811d0ec6051c3aa40fb85f61d3c005876507d61d9c26a84b105f61d3c0058727033a018404e84eb0e9a13143b1853b10de141429c85a3059e2c143058751040a14f41ad81cd0c0610b423887e5094603ec07b865d0caa1ae41b444a38c161d442e38ad109461aec1b4453d8a0a14e45cc842f0b0617ca29dc383146a00e40ff852d84ba143610d8958898b1d9417d874f00160fac3b384b100020e4c053862909aa)))) (q (q (q (ReplayFast.packedGroup 6 0x134272874500d2045c02880590f1a01c40bd827d009e1384010840d04bd008608b805100b21e34038817b04fa063c426803505020084134866c806b1e340ff8035042210e43c1845514462022034c30d009a045c272805100b21e34038804f084e1d1424f8253038207ac215815303b208042df405181be035c3c6400f814e01e4017809900e6003c5c28331019e014403484e9035e002c21689590fca1a9c0f782950d050146007809900f2029c067802f170a01cc065800b066211ec23e848306ae0e5c03482cf040a0824106854900a205b4289850f0852240c0e3810f011225643f280f70bee021c30c86bf0d3a04441ba8521045d033e538802e814f01e4017809900e62e14198886f00d1026601b802f00161d145c2804d06620262007c02f170a01340058331001e1d1401b80998146007c08b8475064e31bc3c684d506520c94299807100ae1ee40ba83d1061207641804037805e002c3a28b85009a001c08b8c6f003e11d4193878d0a6601c401b817c801f00bc0398325001d01e6017832500e5003e0178073170a0cc40078099072e01a45388078812f0b0c26a4079805e01cc31582cf027a2e142a4816d160a01e404b8903013f144c4374097859e171c2f385f50cc21a2c14a86e5084211f4263814d055d01e614880f080d3013426d813508ea1dc419380d900e201e426a853300d2123404b80570ed60c042a8813f17b604643d44099805e01cc2598b850132000402683570c8216cc13c409990de07fc0398b85009a0e4c0d44073813e007a007c2d110fe0cc40178b85009a12cc04c839705a207b44ac885309b611d419382050a121dc429984d503ea145c06c807100f201cc04582650afe003c12181d90a821daa04cc00106ae165c32085b304f208a44ac409781160f2404b406b861214a403581d8812f01ac108828880b70c9c00f40378a6601c40348175013609340ac840f104500be19880cf006e016c1cb8097009a20c43bc82a50e76012400f8475022e1c64640802f00e20c9c29980730fb60c940c882bd0d121eba04bc33100b60e5c3ef812a80b7016c0268831012e003202dc0cf0e76012400f805b053211d408b87191062290c1ab405b806e1de42e48049003e29044188643064a146a01bc0cf0e76012400f833101ce14e42828171030a0e5c05380990f5e03ac08b87191902016c108807108362cc401b4099814e141417e801d032a1c6402d821104b2037410d80990ffd0616067873b030a039a0f9c325003d065617e820f046610f45ea83c8830b05c428285390fbe04ac02681170e32320402d821100e201a401b8b31032905c6024801f02e20c943d741718092007c23a80eb83f20132073c0cf0e760cc4075817101cd03ae19880e7019e1cec07587df0256095c0268719190201c402d821100d200dc0ca83dd06d5039e073839682ef029c098849282e3012400f87df025605da075c33101ce0e5c024801f0fbe04ac0268257190211d438c8071042203fc03481fb0a6607640ba81590805039e024801f01d620c2067c049003e20c406785c9001a190c1c981c101961354314809d08f613a425986410b2e166419285390a0a148c19c87af112a08ac09e8650819f20c4024801f0fbe0cc41cb80cf073a1354095804d0ab2093c13a81dd00560aac3ed40cf90620cc41cb81c10fbe04ac5068339009a1de414e8117019e1c640388211050211040f98402819f055c0b84049849620c412a80490ef2129406780e700ea110410c83c902d60612073c83104aa0cc4006839703e6045c02487790fbe100c1d482b501cd0956418824b066218ac28080f3049e045c0e080490ef207cc19c829d01420ea41e0821106a1093e1d78be4849703cc476804c819f07fc1078211019e23440268157061609a413b816b02f1039e185819902560f24026841b02ae033a024c62b01e620c43ef833105e201340248501022e039c14e82a5072e0e641c98499095a0284201852b0e3101262a78b9b0412003421f82a5144625f455a80490546160c16f85ff05a21ad428c41e38a16007a0cbc4cd003d06561e4841a831b0b1c24e801682ef11d4026415b82fa0132014c49d0051053e326839301fb03f4224414182ee013202ec4590992017207ec415189d02be24c804c811f01d40264085801a2022040c4970099018e0ac804c808b132415c403d899219ca012c007183e1f02006c405001a12441cc400d801a161c202803d0c5212941e681eb08561a340ad8bab049a0a0a006c00d003e00942028044807b1014012800d003e00f4022c3a90cce020201ec00d003e10142c38605007a001c3e08355080a1a1a01ec7c701e623b42ac8628804b009401e84050b0e18a40428273008a0cfc0478129015e018a068c94b0f6102be27984650bd217b407e814280c701142248315082e17a42f681430af62ea407e830b00c6246c0a0408f82360c12042c2c7080a161c3148045067e0ff42f485ed0af6095425b4045894e13d4571403d880a129460c4025804a0e4c20283df0ace00ee22f84ce804b009425083de804b29641c98405058e02143df862908f6117c49984ce802f0794434400d862e101402283930c0a005c250840b07d2065c1258263032a12a42668599007a074404d85ed0076053c012800d011e02bc00580d0815f18ac2e4832509cd) (ReplayFast.packedGroup 6 0xa7417e81390be2018459e40698a9e1e0c29c83310a920e5c01687450a9a2024097883b00ce00843048337066a0a7405483c50f720b3c0348094818304d406c40958a8e1942043c605000d01662068059001a123c0038087093a1f42043c08700b2123c0038473001a1f4404a81e506c10256247816e810f123c2bf847b001a05b4247800d1062016400680fd0e8a10442bf847b010e03040a1800d0f0610441c1853501ca02cc484805d159a080c0d18125085a09245804087853611ec0068411094e01740594059801a078c0b58171010e05cc239848f00b213940f1816b02e6123c00684110fa2025402e8241106105ce0b8857702e505c60f18171044605ca04ac095094d05ce00683e1154505c6239801e82df003423d857f02d905ae006847b0afe05ac0b6c809106215341aa8ae682d7123c2064161832e007a0a1c2730bd503f60e9800b0fa103062b08411093a2282019c46500ce0ddc01983a2817b09ec06040b3929620ea053c089004f0e4c01380e50c9a03f2046c579014e091a013c605072602340138161076e19340a183df08f609cc006864d12721de405983f9083213b405e81b5067e0bfc39d4161811a009c32683930286057c49c800c82bf25940acc3110f5d050e0578628811b19343ff808d0ee602d62a785b6811b193401387ff02860b1c098800d0b920edc0ac819302be121405a808d053610645d140b58662026c05a833312c5057e07883e4828700343ea82f905fe1ea439a8181028505663ff87d508da002419f87a905fe000c39a846b1002060413f895910de07bc062415785fe039c19f4143815e0f7a013c0270b0e050c0ef40b3826224aa013c0270f7e1ffc326858d07be09cc1f18158804f193400680b30fb60ec40ab83df04e60e841ec83e30bda09b414481310ef2085449880270e7607842244159851207fc22740b3801a19340ac855114b204c4163815503fe0e4c15d8289016610620acc00d0c9a163449c815781ba18a20a9c64d020d05363e7800d0fa101b6119846300ce0ac412c84e1170501ae01b808905aa025c02d809b006a124400683c300da11e412b806a82970c2c23b84ff01660c7c0ec8528809b00ac026413d80c611e209ac36d02b5045e302804e81ff0f0c215819902690366037818b0871033e22680a7833e029a05dc0dd01b1017e05d842a802b033c05d8063079200543a9805f00e203fc04d811708260302047c08f051101b6036801e81b302bc50d40d381b2034c3a9413582c2057a026c179009904660bd804c822f07740264111894a0132087c1c9009904260e5804c805700ac02640f382e60132038c0710099036606c804c81bf037c02640f183b60132075c1d50099039e0eb804c81a7034c02640d781ae013206ec4ad0099036e0b7804c819f054c02640bb82ae0132058c62b09b9029e31584d8814718ac2e1401f8c82007a050c4d1003d02660a5801e812f0ca400f4095863a007a045c32d003d022618b801e810f16ec00f40798b66007a03ac615030d00a614f802880e7154c63140698c360baa02cc46505b5015e20f81a080a30b1c164402f88ca147a003c007005d013e01787c6809305ac02640358996007a016c8ed009a002c0178035093e0084016811700a201643c6807104fa05ac19080ff0f7226d43c14035804221c2016c00b0c0a00ba010c021005a1814017800b001e04a2016c021061a013408d80350056075408b82ab005a0ee40508605078203cc06c801f009e025a016c021023600b4186804d009207c406d809680930c3402680210092013e00784a4809300bc186804d004200d423a81d500560aac08b809706ae0364007843f076a0d2c1a6839d071615243148c6d0afe107421783551536110c37b8067074900de1ce801e806b008408d84d5005b0fac00f4021861a013408b802118de00b401a8049009e00dc058404f822e055c0a9878d013601c413481d88093045c637802b00c20b0c0ea819d02ea03040ac83d7154500d63c18035109a0a94016830d009a008408b8c6f009219a4551807505de05f2024c30d005a013401bc1f1001e081a01ac02d00420c34026803503e200dc1034035822e31bc33482c301622a8c0a98075039a026a016c30d009a008408b8c6f0fe6032c1dc83c303d610ac05081530f1a01c40ec878304022134152802d013a0b0c01a87b9064a007c2a780a30092127c19c81f706ca06bc2d28625167500d6186804d022e0ee41e180a10f1a01c40f580210856054c0ec802d03aa31bc02b82e30f720cc418083d0805b0c340268331022e0ee41e180a10f1a07ac010842b02a601c40ec8783040221341528c6f0236026c24584d5092a007c01380f306020ce40d187ec80430c340268331022e139402880590f1a01c401080950116054c191817509aa0422010c4e5084e0c3401a825303d615ac3a280211076013424f81c108f6045c02880590f1a01c402787f303b21e0c100884d09da225c274801f096a12ec1928a13005a1ee201ac30d009a045c272805100b21e34038827d02f6063c18481d9061a013408b84e500a201643c6827d006a02ec038817b031e013c140820100d2213201ac11709ca014402c878d00e205ec13e818f013603fc01a4069861a013408b84e500a201643c682110f0609f40d18a0c806b122c4484021861a)) (q (ReplayFast.packedGroup 6 0xe4c394809305ee037405781ff01b6296200dc00b0eda0f7c23d864d039e1dac001877b08ba25a413f4011886e002c00388af0036007c1c1854d06aa24e402b8aa7007e11ac1668061088a0be40b680010e8a2d6c4598011145607a4048883b002601fc2d384470966020a030c7d107260004083403f92720d5421b8c1f0afe00fc1888444807f1f4415480011716250200fc01b0016001c45784370c12007c03580cb0126111417c8469059a07a4526803f02da141429c800100c202441f782df0c060814043842107790246005861d079d01ae457843700161f443e081d30726000404981b70156113a00fc00b00d60bfc18887b90f52007c013406b80161f443e087a305520e4c00080670ac20bf425c81b7078a09842cc853904360ba4041401b8016001c21b82cf160a006c1aa893902aa2a9c10282cd0cc21aac1878b5a80370b3c0058b05000e22bc304801b059a024403580cb03020b7411c886f03d22934102830f03120314355850705ae044a035c00b0fa2074c14c8393000206040354091859e002c58280030c12141405b80cb03020b7c0f48a4d040a031404840cb8e8a1cd405dc561029d02de00587d10f82074c1c9800103020bdc0db80ab8c5202ec0ff857b0505006e0058003000e02ac00d82ff014e05dc41d813b101102ae0058003000e22bc05582ff05c622bc05b801f80ce158400f40b7886a2022055c5390a0a002c30480070fa21f043e483930002019c2b0845d036e1664096852306e2086c10b825c806b037401a409b8bce171c32e869b045e265a04ac11d0085024e0da838680ab1ef402a81d281230b5c32e86550d72169c072408d8c120b3c1fb862281030234123808108ee0502044c11d08cd00c601887e480f315fc0e3405f92ca1e0a02dc54f0412045201ac0af0fb5002e044800a806303a407a8579107500be084816a803f23c4049401b80b61f02007c00f00be0f02007c07104220af2005c0310c0a003c04a800b006a00c4017801f0e5e006c45782e3060601e40da812510de01040ff850d04b1007e00d8a6f048a02443d182a90876007c61f8116803f0e4c31480bb015e007a048ca6f00360e4c4578079022e22ac227835503fe1f0403385610a5901e61c98a6f0c5202ec03c8090805f00c408b800b006a026c01740a1890a30fc55788ab12c62874570835f040a241204dc2450f7a025404cc54901c100be0058031006a00bc04ac1f30f4500fe1af820d118900de075810f013500be2a487bd012a00dc242842d086600bc43740378e5e00dc0d580d2806f1cbc12287bd059e2c1404b87c1035600fc3a98071042207ec15e8a1b017600da01fc05f007d025612287bd0e5e0b3c58280970f8202542428c3f086602dc3e44095812a1cba04bc54906aa0554553805700e6081408986590cae19bc0ae40958356034c01f82b502a100c601887d080b704bc3e44035806a181402d800f0ed9022e1d7809680b700d408b8427001e016a00fc079003e022c26b406b817618a202dc1f3070900fe05d817300b500de0318118806b1e0c04a87d0805f081425e400f801e002a016c04d14a6056a010c549007d00662d780aa80170224005860500d5002e0f9801900d6003400d802f009e002c094803508b600b4088802110e61e940954035803200bc027806b001a006c00581290132040c3d280a108ca04ac01b8127022218a427e80350919028649a87a881330084147406b805e00c60f98134803b074400e82fd006100be3e886050fa20064006801b0f7a013c01781f309b60b3c03581470f921f040cb84590b5e112a017c7d1006e0064065800d0036152403587c9032e116c0b0802d0b320a6c15080990a0a04043e0802f013602841b8852082030e0c0b4406b8fa200644a5847b00d5006600c876d004221cc0f9876a812f0ad452c4019812e321400c40978fa2045c01b80b4805b00dc0cb816108de13f200cc0970eda00640168728812f025404b40c182521d1204bc54f0fa200dc08882e70c51006600c8783006e044431482b5075e04f452c4019818200841048ba5072e003404b88310032070c40440198412153c00c40c1824e1f4401b81110c5218142bf8101009e00d410484fd12ee11943e040978316049c0f183db0181016e0ad805b012e050a019c03306e505ce075810f00b6026a060c18b08c201bc060413d806a04f2047c3af011d05c6057814b82de02f6078844880cb12440e28313094e1124514814b0826019405e409d892218141988313094e05bc0d98449034a0fe404e8144808b12440f2804482df018c0abc04d089103ce0e2815681b709cc1378283051209ac07980db005601c404d89af078105b616080f10a3905ae078809a82a302640ef41438056026a085c1a70ca9028622d80a1021504d63dc8103804221ca07ec0f501d21fcc112821f0d7220ec2bc8379184a2022072c375025903661888c38815300ac2244087838a07fc40480cb0162158412d821b010e0c6c4ac87b8810f086c404853102a2084c3dc85050a4a000c1ba406d86221ee2030c06111e901a6118815a80c3011c18887d0808f001c043802d0e8a008403488730f72109c04a878305fa00743048337066a068c054810300c214145bd80d9101206ec02381ff00da178a06cca210b22130c328409580422e1a030c021066a) (ReplayFast.packedGroup 6 0x15fc1e98051101215341aa8a2b085e0814106841f08420f9a00bc311002e011200dc3410035005e2a48013002211ec00e82cd002e006200ec1490f720eac0b7848c8033004c005860913d60b3c3298052802f0b3c3254013802e004c008815f0039005e00980111062007400880130ef20714005800d071a079c4178021002e1ebc39d886f03fe0d4401d83ab0afe0ebc3ed80650139004e00989e30026153c00e847b153625942bf83ab00d9004e00e80190026008c21b800d093a10443c1845100b2103401e80b28047004c022401b80162874304801a802700640118437001a1e0c00e849d082211442bf800d0fe6004c06085bd0f720b3c03b85390052009a03bc2cf09121204005860913d6083410288731732058c214850f13f2180c30e86548047006400980c100ee004c0608a710a9200641c1801d00fe27ac1888b990046081409087b880ef11ec00e8077062200741d582b5075e0e343b58065147101de0d28b57001629c42448481003a182413886070dc229cc03b88828033006403e8933006101f600c8045801618242a48a1d14e210cc1a0821d06be006e02589628033004c060801d0016182423d84810912006421b8031001a15341aa87830fe628ac49a842f0b7a083410285f908421ee432a8661034a066c3718a730c710066538801912de18040a34019802603040058a710a920074404838d075601fc1888557013a1ea2009c0130a9e002c00c8227003a08244b2894b14560b7c18880d10bfe0b4416987b90f4a1ea428b866b001a0e342bf86bf0f6e0114066837514722ce42ad80fe8033004c24484810a9e0074104896505be0c442ff82d105a61ee43d2820b0a2e195400685810f6d004e00c801d0036152429c854d004200c405380130f05006e00e831100fa0b3c005860910de252c0ff820d010601ac3b787830ef600341c68045003610dc250821d14b2012c06180fe80d70bfc0e284490c1a256200cc01d062201f400586090912120423d801d00320b3c4378873083a24d4582816314e201ac1b98437055e012a03ec76b03721ee200cc47b00321dec0dc883a8033116c00d82ff0032112200dc783071a011400d4079838a0222035c7730372202200ec06b0016004400387bd009e182403e814d0a920074167886f160a01e410e8083143a012a041c00b0c12187c20f84310c0501e60058011000e013c035807d029a00741678b0510e621bc3de8609090212240b180790096108406480e901f21f2422d8083183e21f2041c513154d012e102804b001501e616785490016004400387bd009e182428285a10b4601e421082d70192187407b80f90c0e29b42f740798a0a081400581130caa1a8432b861d04ce0d9a00ec00b0022001c3b6804f0c121e8c15482fd126a1f04033801d054e08dc09b826103fe047403c82de80fb01ac0058011000e1ef4027854f041228ac0a687c108ca21bc3d182df0bfe0b44169820b0a2e198433586570d7e12044a587c906ea043459c823480d7002c00880070f7a013c30481d3029a17242a4806b0eda01fc60f802513d62e6410682050a1e0d6c09087a3064201f409c8087090210a4041808505b229d422c86030f92187408540878f7a28744a583410caa1f242b580a304a102160058011000e013c3de81d3029a152403f89eb041a081403e802517320d6c2878609090210a404182d902ca180c074861d0caa08d407787c881070044027835b0016001c3de86090cfe012a03ec011009e002c00387bd03a605342a4807f13d608341028b99004a1684500807d097a174c2ea807908b210b4056828d05ba1f2431a816480ff160c2c0864b0c020b44169842d085e1204071407d801615242d08b3906e201e416e82df0c9608145cc85d3097a0d3c1fc8a75148e0e6a03cc5fb13e901ae2a48acd153608245cd85830b02192c4b182d10902195202bcaab009709c432a401180c2004410483110c0a30e2018c085100d00460088c328037022c31440118022006c005804b00ad006e00580570622030430287f30f720b3c58283c700361814018401b803601860058057808e2df200dc0110036012e18881c50b92005c1c681330f71006e005804700350126190804880372df4060801b03160524302803f035600ca01fc0a902b500ce06b80df0f19006e00586090022152418881c50066117c247849b0fe620243dc801b15460b3c43781eb160a07fc102828300f200fa019c00b0c1200442a48311038a18143f988090f720b3c43781a5160a081400d8033007e01f42d28547038e2f5c2c18b5711060fe441d84b308a613ea01fc1a503fa012c04d40338346129c092811f05160b2a00dc7f3001615242e480391402086c28288090f720d64115822910de07f40ff83f080270bfc0f28032802310dc006800b008e05343c1818d001a1d142de87b9059e0044009801b004f257c41d401b8262114c0138511003610340d84027893a126c20585c0803700342888aa2802700343a287b90fe60fd2008c00d0b7a1ee424e8411060e014402c840d09f213245ab883a801310dc00580111062013c3bc83df0c9a009c23d84350036004c235801f1052000c0048896803f26ac0678446803702ec0274009834600243d74011886e002c00380110f061db41c9801f0036054c3b9401f801610dc013864d07be))) (q (q (ReplayFast.packedGroup 5 0x439d87af105e000c41482cf002e1de40e282ff04e20d944ac821b012a1ffc4b88019801a0ffc1c7807306f20d4c03d401780021782002c0050e890056006800b0102047408480f10ac6010a002c00b000a0cc40068015000f1114003876a802b004c03780e7000200340058003129e20ec17f80f308ae02c411d852e80270004006800b0ef20024003c0f30b9202c2002c745000a153c006800b0c120cc400080e710621ee441d806f08ae02044048069059e11ec00f888105da01d41b8830f044230942fa86ac800b003400580030f7100060058427000e004c3e88005072e003400480010169004e00280130fe61fbc55f847b07bd004e0068427000a002400a800b001a109c0028009000e016a002c00d002600141718017090a25344558aaf12c60d7c570822c802f002c304800d0a92004c2138017000a0b3400e80070eda07a452685c9003603544f5802517320814106850f00320c8459d85ab0ba608fc11e85d509be2dec043401d8622001200cc00b0c1200340f48a4d002606b402b4005802e004c005800d0b92109c00380190f7a0264002401994e2005c009800d0132028400b8013001a02643b581c50016152400c8427000e006c4f581ff011e0d440b88a388033003400b801301321ee200bc015002d004e009800d001618242428969080e07a452683bb157e0c6200ac0c70019004e00982e3001600342138007002e00543b681d3055224d464f87c101d2019c17e84010642034c01b813e802b0c44009c013001600342a485c9084e001c00b80150f7a1db40e9800500060b3c58287c9012e1f040de8067023a11740bf813b042e0e541cf8071057a0ea200ac017002600540ff80190ed607141a8808f147202bc031872d01ce055a00cc20d001a002c3048a4d03d229c4213800710e6012c0488aa70a1e0b5a00bc209002b0034005854902ce29345278427000e24dc1ad85fd0eee0b82009c7450f721724006800b0162109c00387d101e6017a008c02b009a00b418481d8801b0034008883100260044006804f02220eac1d782b502961f6a006c013001a002c00a8011000e1ef402d4015802600340058011000e00543f9805a802b0e3405a400d801a002c0088007002e1e8c00987d1022205343b687bd00320c8400d8025002a0134331401b8c961804217835f0a2603ea00cc00b0022001c00680170f46004c024401780160044003800d029a002c2a48011000e00341678b050f7a192c5cc801906b6006a006c0130292005c21b800d04e612743c18023003a307c224803100560412011c00d129624cc41d803108b210442b0850300ba240200ec00d0fe6) (ReplayFast.packedGroup 4 0x11fc58281c501da003c008c8570095003e002800d036a002c08f80ed059e2c1416f82050cca000423f8bf3017e19840ff812512ca1e0c304884d0022141429c86030c8a18740074011808204c4296400f801e121c53b8514801f003400281b5001611fc1ea86c109a5001e2ce8006800b0004002804f0c0a001400580470fa1001600080050fbe18143f9800586220012003cb6900310016000800500261782002c00100261de40088001035600140078034800b02f4002811b000d004e302801186220014006800b0c1200443dc82cf160a004c2a78209011a048c07e80a4802700443c181c50026141429c80a9002a10240f581f0802b0714054831f081200cc134802f007d004e00280110f72005c3c181c50016003411c800310760cc40548257002600cc0f88015079607ac404854907fe252414281bf0afe051200bc0110f0611ec009c257006602f401f4011800220c2003c449062a0042002c3110002001c00286050e75001600280070a7200340058331000218143d7800312ca1de40048a0105fe10d40de821b0706112401c802b01720aca003c745000a004c0058611001a039c0378c37000e000c167878310760bfc22b89c6800f0cc400680070015004e000873b0f5e25940094005862200143028005014e0084006800b0c12)) (q (ReplayFast.packedGroup 3 0x4188804e80070004008804f001e0034005800312ca00243bc8a010b92071417f821b13820ada001c965001a0004008804f001e20c4053882f0016000c414877900261ffc1ff8021000a060c5b080070cae1aec1bc809f0711004e000804f08ba019c03c817f023a085a008c06106222df457c8965001e18143dc878301b207fc035400f8002003c027873b02b2003400281b5001611fc5578609059e259443780ed160a0044004400f800a0034005800f0622004a007c005001a002c007801380aa18145d34007801a0ffc00580030ba6001c0a2400f8c0a1d14006800b0c1200140da87b912ca0b3c3c182df023e) (ReplayFast.packedGroup 0 0x5000600043ef86050fe50016023800a8007000400880030f5e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2292763 : (runProg 6 (evenMask 217) (s2292763,get4 s2292763 0) p2292763).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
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
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h10 h22 h26 h28 h44 h50 h58 h60 h62 h64 h93 h94 h95 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u29 := (R u93 Z1447 93)
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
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
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2292763 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4106,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u26 Z866 26),Z2029,(R u57 Z2928 57)⟩,⟨(R u7 Z314 7),(R Z1123 u94 94),Z2336,Z3390⟩,⟨(R Z519 u3 3),(R (R Z1442 u90 90) u124 124),Z2486,Z3868⟩,⟨(R u7 Z707 7),Z1817,(R u50 Z2754 50),Z3995⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4128 u62 62),(R u1 Z39 1),(R u1 Z39 1)⟩,Z922,(R u57 Z2074 57),(R u122 Z3195 122)⟩,⟨(R u7 Z338 7),Z1191,Z2369,Z3521⟩,⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),(R u95 (R u93 Z1590 93) 95),(R Z2615 u179 179),Z3932⟩,⟨(R u95 (R u71 Z751 71) 95),Z1869,Z2811,(R Z4016 u22 22)⟩⟩,⟨⟨⟨Z141,Z4149,Z141,Z141⟩,Z966,(R (R Z2193 u44 44) u171 171),(R (R Z3258 u123 123) u125 125)⟩,⟨Z386,Z1223,Z2398,Z3661⟩,⟨Z594,Z1659,Z2654,Z3955⟩,⟨Z777,(R u101 Z1899 101),Z2855,Z4067⟩⟩,⟨⟨Z184,Z1021,Z2262,Z3321⟩,⟨(R Z489 u90 90),(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u58 58) u154 154),Z2439,Z3752⟩,⟨Z652,Z1734,Z2692,Z3975⟩,⟨Z801,(R u101 Z1939 101),Z2903,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4112 u62 62),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u50 (R u26 Z879 26) 50),Z2035,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u71 Z319 71),(R Z1128 u94 94),Z2347,Z3430⟩,⟨Z525,(R u95 (R u93 Z1487 93) 95),(R u57 (R u50 Z2497 50) 57),(R Z3902 u22 22)⟩,⟨(R u7 Z720 7),(R (R Z1839 u44 44) u164 164),Z2783,(R Z4002 u22 22)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4132,(R u65 Z65 65),(R u65 Z65 65)⟩,Z932,Z2122,(R (R Z3208 u94 94) u125 125)⟩,⟨(R u7 Z342 7),(R Z1203 u22 22),Z2373,Z3551⟩,⟨Z576,(R u95 (R u93 Z1595 93) 95),(R (R Z2641 u113 113) u123 123),Z3940⟩,⟨Z762,(R u37 Z1879 37),Z2821,Z4038⟩⟩,⟨⟨⟨Z158,(R Z4160 u62 62),Z158,Z158⟩,Z973,(R Z2218 u105 105),Z3298⟩,⟨(R (R Z410 u10 10) u137 137),Z1227,Z2409,Z3670⟩,⟨Z598,(R u37 (R u1 Z1678 1) 37),(R u60 (R u50 Z2658 50) 60),Z3960⟩,⟨Z785,(R u37 Z1906 37),Z2859,Z4071⟩⟩,⟨⟨Z284,(R u93 Z1051 93),(R Z2273 u124 124),Z3325⟩,⟨Z493,(R (R (R Z1363 u28 28) u31 31) u155 155),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3756⟩,⟨(R (R Z674 u10 10) u142 142),Z1756,(R (R Z2699 u114 114) u124 124),(R Z3980 u22 22)⟩,⟨Z808,(R u37 (R u7 Z1962 7) 37),Z2909,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4116,(R u65 Z25 65),(R u65 Z25 65)⟩,Z902,Z2054,(R u57 Z3010 57)⟩,⟨(R u71 Z327 71),(R u7 Z1148 7),Z2358,Z3469⟩,⟨Z535,(R u95 (R u93 Z1580 93) 95),(R u50 Z2557 50),Z3914⟩,⟨(R u71 Z736 71),(R (R Z1844 u44 44) u164 164),Z2795,(R Z4006 u22 22)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4138 u62 62),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z943 u3 3),(R (R (R Z2142 u10 10) u58 58) u170 170),(R (R (R Z3233 u31 31) u64 64) u191 191)⟩,⟨(R u71 Z362 71),Z1212,Z2377,Z3604⟩,⟨Z584,Z1606,(R Z2645 u123 123),Z3946⟩,⟨Z769,(R u37 (R Z1888 u5 5) 37),Z2833,Z4042⟩⟩,⟨⟨⟨(R Z162 u3 3),(R Z4167 u62 62),(R Z162 u3 3),(R Z162 u3 3)⟩,(R (R Z995 u28 28) u148 148),(R (R Z2222 u105 105) u123 123),Z3310⟩,⟨(R (R Z436 u89 89) u105 105),(R u57 (R u26 Z1244 26) 57),Z2418,Z3696⟩,⟨Z626,Z1723,(R u50 Z2663 50),Z3966⟩,⟨Z791,(R u37 Z1911 37),Z2875,(R Z4077 u62 62)⟩⟩,⟨⟨Z290,(R u93 Z1058 93),(R u37 Z2284 37),Z3352⟩,⟨Z499,(R u95 Z1372 95),Z2463,Z3816⟩,⟨Z691,Z1765,(R u37 Z2712 37),Z3986⟩,⟨(R u1 Z819 1),(R u101 (R u71 Z1988 71) 101),(R u57 Z2920 57),Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4122,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z916 u90 90) u114 114),Z2059,(R u57 Z3014 57)⟩,⟨(R u71 Z332 71),(R u95 (R u71 Z1172 71) 95),Z2365,Z3500⟩,⟨Z545,(R u95 Z1584 95),(R (R (R u50 Z2565 50) u58 58) u178 178),Z3922⟩,⟨(R u95 (R u71 Z745 71) 95),Z1865,Z2806,(R Z4010 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4143,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z950,(R Z2165 u105 105),(R (R Z3237 u31 31) u191 191)⟩,⟨(R u71 Z367 71),Z1219,Z2388,Z3644⟩,⟨Z588,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R u60 (R u50 Z2649 50) 60),Z3950⟩,⟨Z773,(R u101 Z1892 101),Z2839,(R Z4048 u62 62)⟩⟩,⟨⟨Z179,Z1017,Z2254,Z3317⟩,⟨Z477,(R u26 Z1293 26),Z2432,Z3743⟩,⟨(R u93 Z635 93),(R u50 Z1728 50),(R u60 Z2667 60),Z3970⟩,⟨Z797,(R u101 Z1934 101),(R (R Z2885 u64 64) u184 184),Z4082⟩⟩,⟨⟨(R Z296 u69 69),Z1109,(R (R Z2325 u105 105) u125 125),Z3384⟩,⟨Z509,Z1425,Z2482,Z3824⟩,⟨(R Z702 u94 94),(R Z1791 u3 3),(R u101 Z2736 101),Z3990⟩,⟨(R u65 Z843 65),Z2011,(R u57 Z2924 57),Z4102⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4107,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u50 Z868 50),Z2031,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u7 Z315 7),(R Z1124 u94 94),Z2340,Z3424⟩,⟨Z520,(R (R Z1443 u90 90) u124 124),Z2487,Z3896⟩,⟨(R u7 Z710 7),Z1818,(R u50 Z2765 50),(R Z3997 u62 62)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4129 u62 62),(R u1 Z45 1),(R u1 Z45 1)⟩,Z924,(R u57 Z2080 57),(R u122 Z3196 122)⟩,⟨(R u7 Z339 7),Z1199,Z2370,Z3524⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u95 (R u93 Z1591 93) 95),(R Z2616 u179 179),(R Z3936 u62 62)⟩,⟨Z758,Z1870,Z2813,Z4035⟩⟩,⟨⟨⟨Z155,(R Z4151 u62 62),Z155,Z155⟩,Z969,(R (R Z2194 u44 44) u171 171),Z3292⟩,⟨Z387,Z1224,Z2401,Z3663⟩,⟨Z595,(R u37 (R u1 Z1666 1) 37),(R u60 Z2655 60),Z3956⟩,⟨Z778,(R u101 Z1901 101),Z2856,Z4068⟩⟩,⟨⟨Z185,Z1022,Z2264,Z3322⟩,⟨(R Z490 u90 90),Z1341,Z2444,Z3753⟩,⟨Z662,Z1749,(R (R Z2694 u114 114) u124 124),Z3976⟩,⟨Z802,(R u101 Z1940 101),Z2906,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4113,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u50 Z880 50),Z2051,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u71 Z320 71),Z1129,(R Z2353 u62 62),Z3443⟩,⟨Z526,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R u57 Z2499 57),Z3906⟩,⟨(R u7 Z723 7),(R Z1841 u164 164),Z2788,(R Z4003 u22 22)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4133,(R u65 Z66 65),(R u65 Z66 65)⟩,Z935,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3211⟩,⟨(R u7 Z343 7),(R Z1205 u22 22),Z2374,Z3601⟩,⟨Z579,(R u95 Z1597 95),(R (R Z2642 u113 113) u123 123),(R Z3941 u22 22)⟩,⟨Z764,(R u37 Z1880 37),Z2824,Z4039⟩⟩,⟨⟨⟨Z159,Z4161,Z159,Z159⟩,Z982,(R (R Z2219 u105 105) u123 123),Z3304⟩,⟨(R u65 Z415 65),Z1228,Z2411,Z3689⟩,⟨Z599,(R u101 (R u65 Z1692 65) 101),(R u50 Z2660 50),(R Z3961 u22 22)⟩,⟨Z787,(R u37 Z1907 37),Z2862,Z4072⟩⟩,⟨⟨Z285,Z1053,(R Z2275 u124 124),Z3327⟩,⟨Z494,(R (R (R Z1364 u28 28) u31 31) u155 155),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3757⟩,⟨Z683,(R Z1759 u114 114),Z2700,Z3982⟩,⟨Z809,(R u37 (R u7 Z1971 7) 37),Z2910,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4117,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z912 u90 90) u114 114),Z2055,(R u57 Z3011 57)⟩,⟨(R u71 Z328 71),(R u95 (R u71 Z1163 71) 95),Z2359,Z3470⟩,⟨Z538,(R u95 (R u93 Z1581 93) 95),(R u50 Z2560 50),Z3916⟩,⟨(R u95 (R u71 Z739 71) 95),Z1852,Z2799,(R Z4007 u22 22)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4139,(R u65 Z70 65),(R u65 Z70 65)⟩,Z945,(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R (R (R Z3234 u31 31) u64 64) u191 191)⟩,⟨(R u71 Z364 71),Z1213,Z2382,Z3613⟩,⟨Z585,Z1620,(R (R Z2646 u113 113) u123 123),Z3947⟩,⟨Z770,(R u101 Z1889 101),Z2834,Z4043⟩⟩,⟨⟨(R Z163 u3 3),(R (R Z996 u28 28) u148 148),Z2250,(R Z3311 u124 124)⟩,⟨Z467,(R u57 (R u26 Z1245 26) 57),Z2420,Z3703⟩,⟨(R u93 Z628 93),(R u50 Z1724 50),(R u60 Z2664 60),Z3967⟩,⟨Z794,(R u37 Z1913 37),(R (R Z2880 u64 64) u184 184),Z4078⟩⟩,⟨⟨Z291,(R u93 Z1067 93),(R u101 Z2304 101),Z3353⟩,⟨Z500,(R u95 Z1373 95),Z2472,Z3820⟩,⟨Z696,Z1773,(R u37 Z2714 37),Z3987⟩,⟨(R u1 Z827 1),(R u101 (R u71 Z1997 71) 101),(R u57 Z2921 57),(R Z4099 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4123,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z917,Z2061,(R u57 Z3015 57)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u95 (R u71 Z1175 71) 95),Z2366,Z3501⟩,⟨Z546,(R u95 Z1585 95),(R (R (R u50 Z2567 50) u58 58) u178 178),Z3924⟩,⟨(R u71 Z746 71),Z1866,Z2807,(R Z4012 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4145 u62 62),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z952,Z2170,(R u95 Z3246 95)⟩,⟨(R u71 Z368 71),Z1220,Z2389,Z3645⟩,⟨Z591,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u50 Z2650 50),Z3951⟩,⟨Z774,(R u101 Z1895 101),Z2841,Z4049⟩⟩,⟨⟨Z181,Z1018,Z2256,Z3318⟩,⟨Z479,(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),Z2434,Z3745⟩,⟨(R u93 Z637 93),(R u50 Z1729 50),Z2679,Z3971⟩,⟨Z798,(R u101 Z1936 101),Z2886,Z4083⟩⟩,⟨⟨(R u7 Z304 7),Z1112,Z2329,Z3385⟩,⟨Z512,Z1426,Z2483,Z3825⟩,⟨(R Z703 u94 94),Z1799,(R u101 Z2742 101),Z3991⟩,⟨(R u65 Z849 65),Z2025,(R u57 Z2925 57),Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4109,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u50 (R u26 Z873 26) 50),Z2033,(R u122 (R u121 Z2978 121) 122)⟩,⟨(R u7 Z316 7),(R Z1126 u94 94),Z2342,Z3425⟩,⟨Z522,(R (R Z1444 u90 90) u124 124),(R u57 (R u50 Z2490 50) 57),Z3898⟩,⟨(R u7 Z714 7),Z1819,(R (R Z2777 u22 22) u62 62),Z3998⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4130,(R u65 Z63 65),(R u65 Z63 65)⟩,Z926,Z2086,Z3198⟩,⟨(R u7 Z340 7),Z1200,Z2371,Z3545⟩,⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),(R u95 (R u93 Z1592 93) 95),(R Z2618 u179 179),Z3938⟩,⟨Z759,(R u37 Z1873 37),Z2815,Z4036⟩⟩,⟨⟨⟨Z156,Z4152,Z156,Z156⟩,Z970,(R (R Z2195 u44 44) u171 171),Z3293⟩,⟨(R u1 Z398 1),Z1225,Z2404,Z3665⟩,⟨Z596,(R u37 (R u1 Z1672 1) 37),(R u60 Z2656 60),(R Z3958 u62 62)⟩,⟨Z779,(R u101 (R Z1904 u69 69) 101),Z2857,Z4069⟩⟩,⟨⟨Z186,Z1023,Z2267,Z3323⟩,⟨(R Z491 u90 90),Z1355,Z2450,Z3754⟩,⟨Z668,Z1751,(R (R Z2695 u114 114) u124 124),(R Z3978 u62 62)⟩,⟨Z803,Z1957,Z2907,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4114,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u50 (R u26 Z884 26) 50),Z2052,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u71 Z321 71),(R u7 Z1135 7),(R Z2354 u62 62),Z3445⟩,⟨Z529,(R u26 Z1512 26),(R u57 Z2503 57),Z3910⟩,⟨(R (R Z728 u31 31) u143 143),(R (R Z1842 u44 44) u164 164),Z2793,(R Z4004 u22 22)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4135,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z938 u3 3),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z3225⟩,⟨(R u7 Z344 7),Z1209,Z2375,Z3602⟩,⟨Z580,(R u95 Z1598 95),(R Z2643 u113 113),Z3943⟩,⟨Z765,(R u37 Z1883 37),Z2829,Z4040⟩⟩,⟨⟨⟨Z160,(R Z4163 u62 62),Z160,Z160⟩,(R (R Z992 u28 28) u148 148),(R (R Z2220 u105 105) u123 123),Z3305⟩,⟨(R u65 Z418 65),Z1233,Z2414,Z3690⟩,⟨(R (R Z623 u5 5) u29 29),(R u101 (R u65 Z1698 65) 101),(R u60 (R u50 Z2661 50) 60),Z3963⟩,⟨Z788,(R u37 Z1908 37),Z2863,Z4074⟩⟩,⟨⟨Z287,(R u93 Z1054 93),Z2276,Z3328⟩,⟨Z496,(R (R Z1365 u28 28) u155 155),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3810⟩,⟨Z685,(R Z1761 u114 114),(R u37 Z2703 37),Z3984⟩,⟨Z811,(R u37 (R u7 Z1973 7) 37),Z2911,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4118,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z914 u90 90) u114 114),Z2056,(R u57 Z3012 57)⟩,⟨(R u71 Z330 71),(R u71 Z1167 71),Z2361,Z3471⟩,⟨Z540,(R u95 (R u93 Z1582 93) 95),(R (R (R u50 Z2562 50) u58 58) u178 178),Z3919⟩,⟨(R u71 Z740 71),Z1858,(R Z2800 u114 114),(R Z4008 u22 22)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4140,(R u65 Z71 65),(R u65 Z71 65)⟩,Z947,(R u122 Z2155 122),(R (R (R Z3235 u31 31) u64 64) u191 191)⟩,⟨(R u71 Z365 71),Z1215,Z2383,Z3632⟩,⟨Z586,(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),Z2647,Z3948⟩,⟨Z771,(R u101 Z1890 101),Z2836,Z4045⟩⟩,⟨⟨(R Z164 u3 3),Z1011,Z2251,(R Z3312 u124 124)⟩,⟨Z470,(R u57 Z1250 57),Z2424,Z3706⟩,⟨Z629,(R u50 Z1726 50),(R u60 Z2665 60),Z3968⟩,⟨Z795,(R u101 Z1932 101),(R (R Z2881 u64 64) u184 184),Z4079⟩⟩,⟨⟨Z293,(R Z1072 u69 69),(R u101 Z2311 101),Z3359⟩,⟨Z503,(R u95 Z1384 95),Z2476,Z3821⟩,⟨(R Z699 u94 94),(R Z1787 u3 3),(R Z2722 u181 181),Z3988⟩,⟨(R Z833 u145 145),(R u101 (R u71 Z1999 71) 101),(R u57 Z2922 57),(R Z4100 u62 62)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4124,Z35,Z35⟩,Z918,(R u57 Z2067 57),(R u57 Z3116 57)⟩,⟨Z334,Z1182,Z2367,Z3505⟩,⟨Z551,(R u95 Z1588 95),Z2594,Z3926⟩,⟨(R u95 (R u71 Z748 71) 95),Z1867,Z2808,(R Z4013 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4146,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z954,Z2188,(R u95 Z3247 95)⟩,⟨(R u71 Z369 71),Z1221,Z2392,Z3647⟩,⟨Z592,(R u95 Z1642 95),(R u50 Z2651 50),Z3952⟩,⟨Z775,(R u101 Z1896 101),Z2843,Z4065⟩⟩,⟨⟨Z182,Z1019,Z2258,Z3319⟩,⟨Z481,(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u58 58) u154 154),Z2435,Z3746⟩,⟨(R u93 Z644 93),Z1730,Z2680,Z3972⟩,⟨Z799,(R u101 Z1937 101),Z2888,Z4084⟩⟩,⟨⟨(R u7 Z305 7),Z1115,Z2330,Z3386⟩,⟨(R Z514 u3 3),Z1428,Z2484,Z3854⟩,⟨(R Z704 u94 94),Z1813,(R (R Z2748 u113 113) u125 125),Z3992⟩,⟨(R (R Z859 u89 89) u113 113),Z2026,(R u57 Z2926 57),Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4110,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R u26 Z878 26),Z2034,(R (R u122 (R (R Z2998 u90 90) u114 114) 122) u124 124)⟩,⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z1127 u94 94),Z2344,Z3427⟩,⟨Z523,(R (R Z1446 u90 90) u124 124),(R u57 (R u50 Z2493 50) 57),Z3900⟩,⟨(R u7 Z716 7),Z1831,Z2781,(R Z4000 u22 22)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4131,(R u65 Z64 65),(R u65 Z64 65)⟩,Z928,Z2117,(R u122 Z3201 122)⟩,⟨(R u7 Z341 7),Z1202,Z2372,Z3550⟩,⟨Z575,(R u95 (R u93 Z1594 93) 95),Z2639,Z3939⟩,⟨Z761,(R u37 Z1874 37),Z2817,Z4037⟩⟩,⟨⟨⟨Z157,Z4158,Z157,Z157⟩,Z971,(R (R Z2217 u105 105) u123 123),Z3294⟩,⟨(R u1 Z401 1),Z1226,Z2408,Z3666⟩,⟨Z597,(R u37 (R u1 Z1677 1) 37),Z2657,Z3959⟩,⟨Z780,Z1905,Z2858,Z4070⟩⟩,⟨⟨Z187,(R (R (R Z1044 u5 5) u22 22) u29 29),(R Z2270 u124 124),Z3324⟩,⟨(R Z492 u90 90),(R (R (R Z1362 u28 28) u31 31) u155 155),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3755⟩,⟨(R (R Z673 u10 10) u142 142),Z1753,(R (R Z2697 u114 114) u124 124),Z3979⟩,⟨Z804,Z1958,Z2908,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4115,(R u65 Z23 65),(R u65 Z23 65)⟩,Z891,Z2053,(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u71 Z322 71),(R u7 Z1139 7),Z2356,Z3449⟩,⟨Z531,(R (R (R Z1524 u22 22) u29 29) u62 62),(R u50 Z2551 50),Z3913⟩,⟨(R u71 Z733 71),(R (R Z1843 u44 44) u164 164),Z2794,(R Z4005 u22 22)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4136,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z940 u3 3),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u71 Z361 71),Z1210,Z2376,Z3603⟩,⟨Z581,(R u95 Z1604 95),(R (R Z2644 u113 113) u123 123),Z3945⟩,⟨Z768,(R u37 Z1885 37),Z2830,Z4041⟩⟩,⟨⟨⟨Z161,Z4164,Z161,Z161⟩,(R (R Z994 u28 28) u148 148),(R Z2221 u123 123),Z3306⟩,⟨(R u65 Z424 65),(R u57 (R u26 Z1239 26) 57),Z2415,Z3691⟩,⟨(R (R Z625 u5 5) u29 29),Z1712,(R u60 (R u50 Z2662 50) 60),Z3965⟩,⟨Z790,(R u37 Z1910 37),Z2869,Z4075⟩⟩,⟨⟨Z288,Z1056,(R u37 Z2278 37),Z3351⟩,⟨Z497,(R (R (R Z1366 u28 28) u31 31) u155 155),Z2462,Z3813⟩,⟨Z687,(R Z1763 u114 114),(R u37 Z2708 37),Z3985⟩,⟨(R u1 Z814 1),(R u37 (R u7 Z1974 7) 37),(R u57 Z2919 57),Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4119,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z915 u90 90) u114 114),Z2057,(R u57 Z3013 57)⟩,⟨(R u71 Z331 71),(R u95 (R u71 Z1169 71) 95),Z2362,Z3475⟩,⟨Z541,(R u95 (R u93 Z1583 93) 95),(R (R (R u50 Z2563 50) u58 58) u178 178),Z3920⟩,⟨(R u71 Z742 71),Z1861,(R Z2802 u114 114),(R Z4009 u22 22)⟩⟩,⟨⟨⟨Z87,Z4142,Z87,Z87⟩,Z948,Z2161,(R (R (R Z3236 u31 31) u64 64) u191 191)⟩,⟨(R u71 Z366 71),Z1217,Z2385,Z3635⟩,⟨Z587,(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),(R u50 Z2648 50),Z3949⟩,⟨Z772,(R u101 Z1891 101),Z2837,Z4046⟩⟩,⟨⟨Z178,Z1014,Z2253,(R Z3315 u124 124)⟩,⟨Z473,(R u57 Z1251 57),Z2430,Z3742⟩,⟨(R u93 Z631 93),Z1727,Z2666,Z3969⟩,⟨Z796,(R u101 Z1933 101),(R (R Z2884 u64 64) u184 184),Z4080⟩⟩,⟨⟨(R Z295 u69 69),Z1108,(R u101 Z2317 101),Z3382⟩,⟨Z505,(R (R Z1391 u89 89) u123 123),Z2479,Z3823⟩,⟨(R Z701 u94 94),(R Z1788 u3 3),(R u101 Z2729 101),Z3989⟩,⟨(R u65 Z840 65),(R u101 (R u71 Z2000 71) 101),(R u57 Z2923 57),Z4101⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4125,(R u1 Z38 1),(R u1 Z38 1)⟩,Z919,(R u57 Z2070 57),(R u57 Z3117 57)⟩,⟨(R u7 Z337 7),Z1187,Z2368,Z3506⟩,⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),(R u95 Z1589 95),Z2613,Z3930⟩,⟨(R u71 Z749 71),Z1868,Z2810,(R (R Z4015 u22 22) u62 62)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4148,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z958,(R (R Z2191 u44 44) u171 171),(R u95 Z3257 95)⟩,⟨(R u71 Z370 71),Z1222,Z2394,Z3651⟩,⟨Z593,(R Z1658 u94 94),(R u60 Z2652 60),Z3953⟩,⟨Z776,(R u101 Z1898 101),Z2845,Z4066⟩⟩,⟨⟨Z183,Z1020,Z2260,Z3320⟩,⟨Z484,(R (R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58) u154 154),Z2437,Z3750⟩,⟨(R Z647 u69 69),(R u50 Z1732 50),Z2683,Z3973⟩,⟨Z800,(R u101 Z1938 101),Z2892,Z4085⟩⟩,⟨⟨(R u7 Z306 7),Z1121,Z2333,Z3388⟩,⟨(R Z515 u3 3),Z1437,Z2485,Z3866⟩,⟨Z705,Z1814,Z2753,Z3994⟩,⟨Z864,Z2028,(R u57 Z2927 57),Z4105⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2292763 ok2292763)
