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
private def s2292763 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 126458199326806) (lf 155653) (lf 155653)) (lf 6715398561535624495238) (lf 50583239802948) (lf 572024230805094462)) (node (lf 385055) (lf 106114751766697) (lf 8265136760400524181660) (lf 3277119)) (node (lf 7895918115861830975622) (lf 141300197695649) (lf 1071984270166769830) (lf 10201194520)) (node (lf 53330676293657) (lf 1679555) (lf 132507192090855) (lf 131953610063926))) (node (node (lf 2483101701) (lf 128105521225897) (lf 122060220711062) (lf 141304224686305)) (node (lf 3288473609) (lf 499763) (lf 140202699612375) (lf 3342667)) (node (lf 972865490711134344) (lf 5704851525) (lf 7584161833) (lf 10469629980)) (node (lf 106113677861009) (lf 14027432133) (lf 508967238281003088) (lf 13423370312))) (node (node (lf 40133852209157) (lf 130304007577741) (lf 6376104027) (lf 3350935)) (node (lf 1237139) (lf 101167352037526) (lf 123709890896033) (lf 3309935)) (node (lf 6241394717) (lf 12027736550504854511682) (lf 1925227) (lf 13892911144)) (node (lf 2751766563) (lf 1712335) (lf 974931) (lf 17046683715))) (node (node (lf 110512261243017) (lf 35737416622121) (lf 139103322218715) (lf 3326231)) (node (lf 30238650343447) (lf 69823350956063) (lf 59380608024644) (lf 1695879)) (node (lf 14966595743) (lf 128107668906183) (lf 132507057627309) (lf 14362706006)) (node (lf 56628003282983) (lf 132505178579089) (lf 8523800631) (lf 15034081376)))) (node (node (node (node (lf 1161964990027153412) (lf 126458870415456) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 26940786663433) (lf 47834326425623) (lf 141304358887647)) (node (lf 1187975) (lf 132504104607917) (lf 69825498701911) (lf 3227973)) (node (lf 1677910025) (lf 140750441808032) (lf 1908841) (lf 123155503644696)) (node (lf 88521357631641) (lf 1925327) (lf 132507192058031) (lf 13087801408))) (node (node (lf 11074084997) (lf 8560118005452542083208) (lf 123709622509769) (lf 1157564759124345056)) (node (lf 5436219409) (lf 1499191) (lf 1843297) (lf 3195229)) (node (lf 972878685320454280) (lf 97926090784102505085681668) (lf 7584161865) (lf 123155772080156)) (node (lf 8265006124671624773776) (lf 14832738501) (lf 132507192107241) (lf 14227767363))) (node (node (lf 40134926082057) (lf 4228259887) (lf 14967087323) (lf 3326217)) (node (lf 696339) (lf 106115288719513) (lf 9445746397716005191840) (lf 3219847)) (node (lf 121506840682637) (lf 8486466157489704943750) (lf 16040960235) (lf 126455112319016)) (node (lf 2751766533) (lf 1712209) (lf 1007667) (lf 116561655005256))) (node (node (lf 95118293082253) (lf 62126769446953) (lf 139103053766813) (lf 3277089)) (node (lf 47832447049751) (lf 11732696719620923834398) (lf 59380607778852) (lf 15436144742)) (node (lf 1318945) (lf 8560262142083443769540) (lf 1957999) (lf 2064556)) (node (lf 56628540203047) (lf 132506252353681) (lf 8523833451) (lf 16107823216)))) (node (node (node (node (lf 1597573) (lf 131956831289446) (lf 1597573) (lf 1597573)) (lf 468400752277356552) (lf 531472590289027094) (lf 140754603065566)) (node (lf 1302663) (lf 132503030800529) (lf 69825364451359) (lf 3227975)) (node (lf 88520954929289) (lf 581699) (lf 7047274537) (lf 139648178307096)) (node (lf 123705863954585) (lf 1053962173398220994) (lf 140203773452463) (lf 116561118134336))) (node (node (lf 13221798021) (lf 1417379) (lf 123709622493337) (lf 3187075)) (node (lf 10805715081) (lf 279253416822489110) (lf 53332622934096) (lf 3277151)) (node (lf 14698127507) (lf 117111747289221) (lf 132506789404873) (lf 139648446742556)) (node (lf 6644080675) (lf 14832738445) (lf 9445818464107210014928) (lf 15033172035))) (node (node (lf 84122371432581) (lf 7449600047) (lf 53332555817045) (lf 3260687)) (node (lf 696345) (lf 101717040758936) (lf 843875) (lf 11275395112)) (node (lf 4228128799) (lf 57729796874311) (lf 7584194667) (lf 12215222326)) (node (lf 94569275629730) (lf 53331750363153) (lf 549504032302579762) (lf 131954818023496))) (node (node (lf 112710479093893) (lf 11216124826914795094032) (lf 139103322218701) (lf 3260711)) (node (lf 100615582834835) (lf 35738356260897) (lf 4353927054535982596166) (lf 85772107743256)) (node (lf 53328528793625) (lf 8560262142083443769480) (lf 69826572574823) (lf 13087719478)) (node (lf 100616656707747) (lf 5839167571) (lf 17249050845) (lf 17047347326)))) (node (node (node (node (lf 1597603) (lf 139654083887216) (lf 1597603) (lf 1597603)) (lf 97318121824393) (lf 999917878962077846) (lf 141304359002305)) (node (lf 1695919) (lf 417827) (lf 123710025195735) (lf 3162443)) (node (lf 119307280507017) (lf 1630403) (lf 7047274569) (lf 105563585773596)) (node (lf 123705863938201) (lf 7315529805) (lf 62129856946257) (lf 131954281152576))) (node (node (lf 1368199) (lf 128654538801314) (lf 1008925627905638552) (lf 3260675)) (node (lf 7674638256168252833928) (lf 531458844581478422) (lf 53332488618016) (lf 3244397)) (node (lf 1794195) (lf 1630279) (lf 131957033582792) (lf 11274838056)) (node (lf 1351843) (lf 663631) (lf 9445818464106941382832) (lf 16107044931))) (node (node (lf 110511187370117) (lf 1433767) (lf 53332555702301) (lf 3277077)) (node (lf 696325) (lf 35738356211759) (lf 6913024035) (lf 1105987)) (node (lf 6375858207) (lf 3837283095438648967176) (lf 132507057873069) (lf 13423181896)) (node (lf 25841275035683) (lf 123709085556937) (lf 974935) (lf 14228774996))) (node (node (lf 918828891648401540) (lf 132503030849709) (lf 121510330736797) (lf 3326257)) (node (lf 118209782161559) (lf 35738289143840) (lf 131407277777095) (lf 105563317338136)) (node (lf 53328528777233) (lf 876623) (lf 69826438291503) (lf 116560447045686)) (node (lf 127005875314855) (lf 5839151123) (lf 69827243663423) (lf 131955623329876))))) (node (node (node (node (node (lf 286725) (lf 131955757547606) (lf 286725) (lf 286725)) (lf 8486285992611741450374) (lf 14832836821) (lf 572024230804963390)) (node (lf 647199) (lf 97318390276241) (lf 1826911) (lf 3326271)) (node (lf 7896026205551422750854) (lf 106115221553312) (lf 127558852591782) (lf 13892780056)) (node (lf 53330676293649) (lf 1794253) (lf 140203907735787) (lf 16912924726))) (node (node (lf 303109) (lf 6789194545579406164104) (lf 123709622509781) (lf 141304224686273)) (node (lf 5435957257) (lf 417829) (lf 140202699579551) (lf 3178833)) (node (lf 972878685320454294) (lf 4899512325) (lf 860233) (lf 13892812828)) (node (lf 123705863905425) (lf 14832771277) (lf 508967238281003056) (lf 1695811))) (node (node (lf 40134925950981) (lf 1062946280693858444) (lf 8255152219) (lf 3178761)) (node (lf 204819) (lf 101167352037526) (lf 141302345441489) (lf 3342703)) (node (lf 6241624093) (lf 127008023060679) (lf 7449976939) (lf 116559507521576)) (node (lf 303139) (lf 1695943) (lf 974899) (lf 17047249022))) (node (node (lf 6198790635083801870468) (lf 62125695688745) (lf 123709890977949) (lf 3178785)) (node (lf 47832447000599) (lf 69823216672815) (lf 59380608024612) (lf 14228185172)) (node (lf 1302679) (lf 128107132035269) (lf 139104127393965) (lf 15033794656)) (node (lf 56628540153895) (lf 132506252353737) (lf 7986798679) (lf 15435874383)))) (node (node (node (node (lf 1106053) (lf 131956428636256) (lf 1106053) (lf 1106053)) (lf 468400752277372964) (lf 52232641372183) (lf 140754603065566)) (node (lf 1302673) (lf 132503030833297) (lf 53332690001951) (lf 3293509)) (node (lf 18143619768329) (lf 1153027619828400288) (lf 7584161895) (lf 126454038577176)) (node (lf 106113677910173) (lf 1794243) (lf 140203907735727) (lf 109964048269376))) (node (node (lf 13221568645) (lf 8560118009301034123400) (lf 123709622509721) (lf 1157564758318907584)) (node (lf 9731940489) (lf 34638307680279) (lf 53332690051105) (lf 3277149)) (node (lf 1302685) (lf 117111747322053) (lf 7584161833) (lf 126454307012636)) (node (lf 8265006124671624741008) (lf 15906480325) (lf 132507192107217) (lf 14228676692))) (node (node (lf 9740061028098951421956) (lf 7449485359) (lf 1810651) (lf 3162383)) (node (lf 237593) (lf 101717107875993) (lf 9445746397716005126304) (lf 3277179)) (node (lf 120957017759884) (lf 1646665) (lf 1941739) (lf 131952670539816)) (node (lf 303109) (lf 62128917192781) (lf 811091) (lf 117661166649416))) (node (node (lf 112710479126669) (lf 62125695639569) (lf 123709890928845) (lf 3326241)) (node (lf 10256632915856673923090) (lf 11732696719070564040734) (lf 1892455) (lf 16107233392)) (node (lf 35736342749213) (lf 7969930299079227113608) (lf 62129856929895) (lf 17047060606)) (node (lf 10846928735012546469922) (lf 8265082710607389065360) (lf 8523833435) (lf 2064463)))) (node (node (node (node (lf 1204359) (lf 16913317990) (lf 1204359) (lf 1204359)) (lf 97318121824421) (lf 531476438915268630) (lf 17114710238)) (node (lf 1433735) (lf 132504104607889) (lf 69825364418591) (lf 3260743)) (node (lf 101715631349911) (lf 680003) (lf 7584161895) (lf 92369446043676)) (node (lf 123708011454623) (lf 1679437) (lf 8855513644349823500462) (lf 117660629778496))) (node (node (lf 882795696314450053) (lf 1925293) (lf 119311307448473) (lf 3195139)) (node (lf 14026940553) (lf 531458844581576742) (lf 53332622934048) (lf 3318163)) (node (lf 1794205) (lf 954875284611965122) (lf 132506789404841) (lf 11544100904)) (node (lf 6644097059) (lf 15906480269) (lf 9445818464107210014896) (lf 15033983072))) (node (node (lf 92918464454789) (lf 1450159) (lf 53332555816989) (lf 3293455)) (node (lf 237573) (lf 105565532782744) (lf 876643) (lf 1409159)) (node (lf 6375612447) (lf 44535120453641) (lf 7584194637) (lf 12886310976)) (node (lf 92370051022980) (lf 62127843385361) (lf 2072789) (lf 16913072200))) (node (node (lf 112711552835717) (lf 11216124835161333678096) (lf 123709890863261) (lf 3309863)) (node (lf 118207768879251) (lf 35738356162593) (lf 4353927054535982596134) (lf 92369177608216)) (node (lf 53330676293663) (lf 647245) (lf 62129856897071) (lf 109963377180726)) (node (lf 127004935774371) (lf 6107603027) (lf 140754468831452) (lf 117661971955796)))) (node (node (node (node (lf 873787397950718084) (lf 17047715966) (lf 873787397950718084) (lf 873787397950718084)) (lf 128105521160359) (lf 122060287959190) (lf 141304358904033)) (node (lf 927837191354318982) (lf 417811) (lf 140202833862875) (lf 3195211)) (node (lf 119309428072601) (lf 1613893) (lf 7047274537) (lf 10469531676)) (node (lf 106113677893777) (lf 6241755205) (lf 62129856946225) (lf 16913006656))) (node (node (lf 1630343) (lf 11879686309) (lf 977398781112287384) (lf 3285391)) (node (lf 1204243) (lf 101167352037526) (lf 123710025212121) (lf 3211631)) (node (lf 119857371906194) (lf 56630687899719) (lf 131957033582760) (lf 13087604776)) (node (lf 1368227) (lf 647239) (lf 9445818463007429755056) (lf 16107724912))) (node (node (lf 92919001391241) (lf 1958063) (lf 12839366271999406604316) (lf 3211543)) (node (lf 10182981046451145162756) (lf 35738356211743) (lf 7315677253) (lf 1597575)) (node (lf 423372451981025302) (lf 468414498119122952) (lf 139104127639725) (lf 1409103)) (node (lf 30239321546787) (lf 132505178579145) (lf 974903) (lf 14362001487))) (node (node (lf 253969) (lf 106114751783081) (lf 139103053717661) (lf 3244349)) (node (lf 118209782145171) (lf 35738289045536) (lf 131407143297191) (lf 10201096216)) (node (lf 53330676293661) (lf 876635) (lf 110620845065368920025317422) (lf 117659958689846)) (node (lf 100617059360931) (lf 1744981) (lf 69827243532351) (lf 16913170516))))) (node (node (node (node (node (lf 286739) (lf 16913186902) (lf 286739) (lf 286739)) (lf 1384489) (lf 120960776315076) (lf 572024230268092478)) (node (lf 647215) (lf 132503030833321) (lf 53332690034775) (lf 3350935)) (node (lf 1253401) (lf 140750441873584) (lf 1071984270166769830) (lf 116558433779736)) (node (lf 87045020344130017658339344) (lf 1925325) (lf 132507192090799) (lf 139650191573046))) (node (node (lf 565253) (lf 8560118009301034123428) (lf 119311441764553) (lf 141304224555201)) (node (lf 3288604689) (lf 499749) (lf 8265145767599913156766) (lf 3244369)) (node (lf 972878684850667656) (lf 5704884293) (lf 860201) (lf 116558702215196)) (node (lf 123708011454617) (lf 15906513101) (lf 508967238012370992) (lf 1597519))) (node (node (lf 40133852274697) (lf 1433647) (lf 8255168603) (lf 3211529)) (node (lf 237587) (lf 12282282134) (lf 9445746397716005191888) (lf 3252619)) (node (lf 14832378013) (lf 7896134315035445444742) (lf 7449960547) (lf 117659019165736)) (node (lf 2751766533) (lf 1827023) (lf 1007715) (lf 13422420040))) (node (node (lf 86321394720901) (lf 62126769446959) (lf 139103053766869) (lf 3211553)) (node (lf 30238650327059) (lf 69823216672799) (lf 57181181870116) (lf 14362402902)) (node (lf 1826975) (lf 128107668906181) (lf 1135039063399416012) (lf 15436447846)) (node (lf 30239724199971) (lf 123709085524113) (lf 7986798647) (lf 15436734566)))) (node (node (node (node (lf 1204357) (lf 16913268832) (lf 1204357) (lf 1204357)) (lf 468396903785332744) (lf 531476438915366982) (lf 17181958382)) (node (lf 1433745) (lf 106114751733905) (lf 69825498701855) (lf 3342661)) (node (lf 2214797321) (lf 1597507) (lf 860263) (lf 131951596797976)) (node (lf 123705863954589) (lf 1925315) (lf 140203773485287) (lf 12885549120))) (node (node (lf 11074117765) (lf 8560118009301034107016) (lf 119311441666201) (lf 1157563658807279808)) (node (lf 10805715085) (lf 30239992635415) (lf 53332689952801) (lf 3342685)) (node (lf 14698143901) (lf 112713432342661) (lf 62129453998121) (lf 131951865233436)) (node (lf 1335331) (lf 13758931085) (lf 132507191877809) (lf 14362001475))) (node (node (lf 9740205143287027277828) (lf 4228243495) (lf 1827035) (lf 3211535)) (node (lf 5704491033) (lf 106115288604825) (lf 9445746397715736690848) (lf 10201653272)) (node (lf 1302559) (lf 44535120453701) (lf 1958123) (lf 16912810024)) (node (lf 95119098552483) (lf 53331750395921) (lf 811059) (lf 123158724870216))) (node (node (lf 112711552868493) (lf 62126769446929) (lf 139103322218709) (lf 3211559)) (node (lf 10256777031044749778962) (lf 1581121) (lf 61029808365639) (lf 2064519)) (node (lf 53328528793629) (lf 8560226109437932765320) (lf 69826572574827) (lf 105565330604086)) (node (lf 10847144907794660253730) (lf 8855378520966094717072) (lf 1702429936633856090) (lf 2064591)))) (node (node (node (node (lf 1335431) (lf 139653412798566) (lf 1335431) (lf 1335431)) (lf 92919941079177) (lf 122609976533143) (lf 141304359002353)) (node (lf 1433759) (lf 8855301943827497287824) (lf 105784551419033653416149022) (lf 3293511)) (node (lf 119307817394327) (lf 811075) (lf 62129454243913) (lf 11544002588)) (node (lf 88521223381137) (lf 5436448837) (lf 9372026984762365821102) (lf 123158187999296))) (node (node (lf 1122439) (lf 1433763) (lf 123709622395033) (lf 3227907)) (node (lf 11879587985) (lf 531458844581576726) (lf 436900847076114464) (lf 3342687)) (node (lf 1302675) (lf 918844288368394372) (lf 128108608430249) (lf 100066832859176)) (node (lf 441380253823434787) (lf 8707854109071898083468) (lf 8892402629997261095088) (lf 15435874371))) (node (node (lf 110510650499205) (lf 11879702695) (lf 53332555767885) (lf 3326223)) (node (lf 5704491013) (lf 4362575901) (lf 811043) (lf 12214919222)) (node (lf 4228112407) (lf 468418346611163204) (lf 1639371844329750604) (lf 1409091)) (node (lf 94569275629700) (lf 62128917192721) (lf 1040503) (lf 139651399532616))) (node (node (lf 112711552966797) (lf 97318524526761) (lf 139103322218653) (lf 3178801)) (node (lf 100615985504407) (lf 35738221944865) (lf 4353900032388126785574) (lf 11543969816)) (node (lf 53328528777241) (lf 876621) (lf 69826572574767) (lf 12214460470)) (node (lf 100617059377319) (lf 5704933395) (lf 2089087) (lf 123159530176596)))) (node (node (node (lf 1089541) (lf 97318121808009) (lf 118761685827734) (lf 141304358904001)) (node (lf 1187857) (lf 3691405347) (lf 140202833862871) (lf 3244363)) (node (lf 119309428007049) (lf 46734412161093) (lf 57731273269289) (lf 13087506460)) (node (lf 123705863938193) (lf 7315497029) (lf 62129856716849) (lf 139650862661696))) (node (node (lf 1122313) (lf 11611185293) (lf 1008925627771322520) (lf 3293443)) (node (lf 188435) (lf 12349530278) (lf 123710025212113) (lf 3244399)) (node (lf 1286173) (lf 12027664488512367419458) (lf 128108541313192) (lf 109962437656616)) (node (lf 1351717) (lf 778319) (lf 1007735) (lf 2064451))) (node (node (lf 110511187435657) (lf 16040452263) (lf 12839352759550854397980) (lf 3227927)) (node (lf 1237015) (lf 69823350956087) (lf 7315677221) (lf 13422878792)) (node (lf 1319071) (lf 468418346611163144) (lf 139104396091597) (lf 1695916)) (node (lf 56627600613411) (lf 114912724066449) (lf 8523800679) (lf 14362992726))) (node (node (lf 385041) (lf 132503030849705) (lf 139103053652125) (lf 3309885)) (node (lf 118209782210711) (lf 35738154827808) (lf 130857454854342) (lf 13087473688)) (node (lf 35736342700049) (lf 12175328519692063703106) (lf 110621361578709332567638062) (lf 123157516910646)) (node (lf 127005875298467) (lf 5704933445) (lf 69826438225983) (lf 139652204838996))))) (node (node (node (node (node (lf 548899) (lf 139652339056726) (lf 548899) (lf 548899)) (lf 26940786663461) (lf 1761367) (lf 572022031244836926)) (node (lf 1216014783430770704) (lf 106114751766673) (lf 69825498701915) (lf 3178821)) (node (lf 2214797335) (lf 140750441873568) (lf 130857387475110) (lf 117657945423896)) (node (lf 87046200935750735069642768) (lf 1794255) (lf 140203907735783) (lf 12885450816))) (node (node (lf 4630814725) (lf 8560081976655523119240) (lf 119311441764505) (lf 141303419248833)) (node (lf 5436088337) (lf 4026941476) (lf 9371954918371161129118) (lf 3342673)) (node (lf 7969822190145161576584) (lf 5704818693) (lf 7047028777) (lf 117658213859356)) (node (lf 123708011454609) (lf 14027432077) (lf 508966138500743216) (lf 1695939))) (node (node (lf 40134926016521) (lf 3288719399) (lf 549490837760467026) (lf 3227913)) (node (lf 5704491027) (lf 106115288719529) (lf 8302034753247350751392) (lf 3187075)) (node (lf 14832345229) (lf 8486430125394151096454) (lf 8255299691) (lf 123156577386536)) (node (lf 335909) (lf 1958095) (lf 1007699) (lf 13893173320))) (node (node (lf 95117487743109) (lf 35737416572945) (lf 121510733455517) (lf 3244321)) (node (lf 47832446984211) (lf 11732417495893667069982) (lf 59380205125668) (lf 15033491552)) (node (lf 14966579351) (lf 128107668971721) (lf 1080994218401956012) (lf 16107536496)) (node (lf 56628540137507) (lf 132505178546321) (lf 7986667575) (lf 16107044943)))) (node (node (node (node (lf 1335429) (lf 139653010145376) (lf 1335429) (lf 1335429)) (lf 468400752277372936) (lf 531476438915366934) (lf 17181958366)) (node (lf 1695889) (lf 132504104607913) (lf 69825364451415) (lf 3211591)) (node (lf 17593863946248) (lf 565315) (lf 7047274569) (lf 16912678936)) (node (lf 106113677910169) (lf 1925339) (lf 140203773485231) (lf 13893107776))) (node (node (lf 13221601413) (lf 1433773) (lf 123709622493385) (lf 3162371)) (node (lf 14026940557) (lf 34638307581975) (lf 53332555735073) (lf 3244383)) (node (lf 1286291) (lf 117111478853765) (lf 7047028777) (lf 16912711708)) (node (lf 2617548835) (lf 15906611405) (lf 141303419314353) (lf 14362894422))) (node (node (lf 9740205152083120300036) (lf 7449468967) (lf 1810525) (lf 3244303)) (node (lf 204805) (lf 105565532897448) (lf 9445746396616225063072) (lf 10470088732)) (node (lf 2214846487) (lf 40136939708425) (lf 1941613) (lf 139649252048936)) (node (lf 95119098552453) (lf 62128917192777) (lf 679987) (lf 126457259802696))) (node (node (lf 95118293049477) (lf 11215908654132681310224) (lf 123709890928797) (lf 3227943)) (node (lf 10256777044239291965458) (lf 35738356260913) (lf 61029808136231) (lf 17046757502)) (node (lf 35736342749209) (lf 8560262138234951729288) (lf 62129856929839) (lf 12214362166)) (node (lf 10847144912193109418018) (lf 8855446076609906966672) (lf 17249050861) (lf 17046683727)))) (node (node (node (node (lf 1597587) (lf 16913399920) (lf 1597587) (lf 1597587)) (lf 128104447402149) (lf 122060287959238) (lf 141304359002337)) (node (lf 1695903) (lf 450611) (lf 105785658223678075989245982) (lf 3342663)) (node (lf 101715094462601) (lf 1614019) (lf 62129454243881) (lf 100066027552796)) (node (lf 106113677893785) (lf 6241787981) (lf 1974385) (lf 126456722931776))) (node (node (lf 1237127) (lf 1925295) (lf 1008925627905638600) (lf 3252619)) (node (lf 14027071633) (lf 531454995955236886) (lf 53332622835744) (lf 3178861)) (node (lf 1794207) (lf 954875284410613892) (lf 132506789159081) (lf 105564391079976)) (node (lf 11208532131) (lf 1695823) (lf 9445818464107209818288) (lf 15436636262))) (node (node (lf 92919001325701) (lf 16040468655) (lf 53332555767837) (lf 3178773)) (node (lf 696349) (lf 173727132655644) (lf 7181492323) (lf 12886007872)) (node (lf 6375596055) (lf 360328107062231048) (lf 139104396091627) (lf 1597612)) (node (lf 1368103) (lf 101553901283135817486237712) (lf 974951) (lf 14227767375))) (node (node (lf 918820095555379332) (lf 106114751783085) (lf 139103053717709) (lf 3309873)) (node (lf 118208171548823) (lf 35738289143856) (lf 4353927054535982366758) (lf 100065759117336)) (node (lf 35736342732817) (lf 745551) (lf 69826438324327) (lf 13893025846)) (node (lf 127005338443943) (lf 6107619411) (lf 69827243663455) (lf 126458065109076)))) (node (node (node (lf 73733) (lf 128105521160357) (lf 999917878962077846) (lf 141304358772929)) (node (lf 2214731785) (lf 3691405331) (lf 140202833862815) (lf 3260747)) (node (lf 828750302635278472) (lf 5167980613) (lf 925801) (lf 109961632350236)) (node (lf 123708011454621) (lf 7315628109) (lf 62129722499121) (lf 13422362691))) (node (node (lf 22541129293829) (lf 15906218149) (lf 1794139) (lf 3326211)) (node (lf 3422740499) (lf 12349530262) (lf 123710025212065) (lf 3285391)) (node (lf 4093911069) (lf 12027736546106405347394) (lf 131957033337000) (lf 11274936360)) (node (lf 2751766563) (lf 909391) (lf 974947) (lf 2064579))) (node (node (lf 110512261177481) (lf 1450033) (lf 123709890978005) (lf 3277079)) (node (lf 30238247673875) (lf 69823350956079) (lf 7315431461) (lf 1105999)) (node (lf 10805829783) (lf 468418346611146760) (lf 139104396091565) (lf 14228488276)) (node (lf 30239724216359) (lf 132506252353741) (lf 8523800663) (lf 15033172047))) (node (node (lf 647185) (lf 132504104607919) (lf 9298167940976811344076) (lf 3326269)) (node (lf 6715326495144419672198) (lf 141300197695665) (lf 130857454854310) (lf 109961363914776)) (node (lf 53328528744465) (lf 1695949) (lf 110621361574202983892762670) (lf 126456051843126)) (node (lf 127005875364007) (lf 6241820741) (lf 572024230805094494) (lf 123159664394326))))))
set_option maxRecDepth 524288 in
private def p2292763 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x230a466c615119922e628688b891630c644584873858e21ca2bec3bf0af90f5e1dc83d68af70efc2bd457f877e15fa24bc3bd092d12561de849486530c3c19449398a6624e212bc3c704ad018e01a806287db0f041f643eb87820faa1f7c3c107dd040601b8100820700dc08140ff806e03fa101c0390405164e1e38592840300e410044a7878a129a199c31706650cd618b83348b2b0f1c2ca44a5878a12921a4c31906910d1618c8344868f0c641a3493b84b624ea454c3c51151216601b8858936f15c44dac4d109e526ce1f880e3081d24561a189149363197c328c651010d22d600488b50cb5223e313888e935f0fd42e845658aca090a4d6c36d0f8d18ce31980089357014c11149a9807a0c841ad49a78ae218024d2c3150ba1268e241861293430c841aa499f864213a24cec5cd09c5266e07d82be933301843c54279851609e404d4997819218da425c05d10951a6e241860286fb0df42bd869b0d921aea4cac0fd057d264e16482be93231124307498f806e263601c82c4931700dc01a811e9313162c2db498781f210624c2c03700720aea4c1c061025126062c1860c92ff071c379497d87e617424bdc5490c191a06340821092f3141c3f24977864225d64a4840092e70ce420e4971890625be2b486128c830df4320866a8cc7198c043496d89620d34206496b8c0215a42834969810e0614331c64b0d8e198a4b3c58d0c1925960f1857109ed258e2a58242883f0d0c20f496181ba1a0601e812085d30ba434080868ca31afc328495f881613d24aec54f048520f62ea883c92b70ebc23f4959852e21124abc5d90bb61dea425c3e71095255614b82b292a703443784951806e00d436788930d99253e29885870b7125360b4830892970a5c42149498b960ff4272494781f2106a443c2bf057a03d444349458892105a4a1c0dd081d0b0e06e82c290a3214429785190e912146428873c9283035c3784871851a21c249fc3f1082124f61e785a69277153411c493983ee162427f493787ee1214206493380d224ca49ac89d114624ce0ca814a8c5f1b1c31780088d131b143444931848e168a497c061045524b618d84008c8f1b14323492b8b0e13f243ac2c710e924a61408304924f157c12146a18d420df2492c1c70a420842491c1d70589248614b82b6923f034448ec5d30ff9246e1e8835c92331bbc3f8889c922f174c40d491580c20dba486c03d1219244e1a184fc9223038406f863691eb0c8447a490f89061082486c1d7041d242e07185e70569242619d84f484ef0a1c13b809a906309bc41880868c9b193404349078676241626884f092070f5c04386a30d8e192a480c56311b923fe0fc82bc91fb05ec17e48fb879e12e247cc1d70672140a41ec5db0f091a7634e837c8d330df441e869891ef0fc420048f589a21382479c0f9083923c607c88ef85960afa476c075029523ae12f830291d3065c2f983b30295239e14785ba91cb044411148e38a6e16ea470c5d70bb6205445e87848d3f07c415e463b86fa18ec34f48df83ae13d246ec0750485236e0f184f491b316941aa85690672141a429c19110a5235e29683cf06b9235607c82c0908b179442241d583c6147410641d183a2003c0ea48d3889604ea468c1a1051a20d2175c08705d61a0632886bf0d01233e05a809a8caf002406d862f0d8e195a466c5831197155c2d848c98b0213f224cc499082d231e07a809a918b0b7417b427d84fa026a461c059065e0dba460c121082a0daa45fc29304fe026a12bc0b504ae026a318c6310d320df245ec0f910fd22ee2b884890c0922e626884e2916f0ad415980e703d2079c31b48b58d9218ca459c26d07aa169a458c3490a6a0d12457c44d0c2522b6050809f05f522ae2a1854509c122a60b2844d094d229e1f8840e8c0f0d6c05183548c0b181c2de8604914b170c2e48602914701a444e487d834a21f2450c2750445224e21a8892913f15dc2ff489d845e226e095809a913315c42d048978d360df244ac49d0c1d224e0cc81208c83190435048918912180a447c3e3086a133a446c5d30e5d222e30c8306911308ac0db822c910f07d404d4885850a157c2dd48838b0e1832440c65f0d271afc349487f8686107243ec625061521ee268850d09c921e600d8877862e0c641b7487583ea0aea439c27b03ea08aa438c27b01350cde1b8836f07420cda437c1a5024121b61a1850290d721ac14082850f3121ae3a9828f0ecd21a6219812490cf0b3414082228f571eac00d486587c60dc2431c6e30fb2026a338c6bf0ce121860b2813a90bf021c1be864d0d921a6a42ec45702f612ca42dc1e30a36082a42cc163018203fa42bc489096521560fc850290a7068c04d48518a361f3a427c5e509e6173415b484d8d2e195604386410ca9212e03480b890930a2418448478326069c04d484583c60aca414c5e51051210e0e382a69083060417c483f80d2090a41ec6310d6e155241dc17b05f118de00480870c661b243264635801218dc31a48398842037415a483780120df431a86c50d3920d6166830a9067021c13888318c961b1c33a482f833a063404d482d8a6607e4115482b864210021c6c38d003520a60f184f30b9a0aca413c1e90ae613ca412c0e909160b6c411c40f0b9e0ad2410c453090a12ca40fc51f0a1a204240ec51f0f01) (q (ReplayFast.packedGroup 6 0x77c0ed8636958b059c07f4973856e13d406e897295871794071833b056e173c2084ac185ba17844aa4207852e0bdc1598207054d2afe133818305f92af6245848510bd296e2418a5a95770a9c06787be957319340618632933b26741534ab782be0afa55ac0b706d52ace0e384e8956309a4557c521038e082a556c48f0bbe15c42ff4aab85be0b8442f4aa98a2e2a82553c5750ada217a552c3cf0a2a2262551c515154315cc2d24a9f817a03aa54ec51506760d7254dc50b0bba15c448249b78a1626da483c5df0ae2241a54cc33f126d2a5e244848b05d52a5618d84e0952707f41624a91879e12da547c4ad0b492a364d385c509e12a2e2ce89c70bd21802544c2fb0c0a22440b981830aea15b42f5885f13b6271c1cf84b0950317a45404a8787e21032542c8a5056527e62a889f8817f02fc0754a838ae2269c30285e9139d2a062f5885e94ff17ac2ff49c787aa271a53ec0e31216173c2074a7b8672104a4f1c45108aa278a53cc33b09e129de1e7852d0b4929d60c082fa94e7171c52c4a0d941a0b5a28ec33b0a39296e52d860a94e30b6c537c17305f126964d282b7056618e40aa865f01d929b6347833c94d309645344a6b825e08c43ab4a678bc2299a534c1bb047109f6148827c94cf0a5c16e82b494cb0cf4531c6910d39213627984f103c2213419e4a618b921802463c2c9057a0afc0ff88c691b70a7414f86328a3b147446d85cd1089236e2f288da94bf127420b458f8b1e183252ec2dd0bc2180a52dc56909e129662ef84890bfd27a62ef840d13d217fa52bc4e10b96100252ac5450ba1294e1a1892a8b0b16142db4a51829e055c2594a4f849e092c1054a4d89a61382525c5cb09e929262c1860a948f082c522c1d70579290e34e84d50c69290638d885e947f098416f82f6947b1a74348885f09260cf251dc53103fa13fa51cc1bf0c6528de1f9840082fb05f417e4a358ada1802519c3b9077a12c2518c109041928be189830f0801070626a81c0945b19d41394a2b82fa18f2514c06f0065289e10881af041d2896037875693fb27c44fe8a238aa6194a510c7ed0032004400b87568f4f1f643d349cd939a287e2af85630fd200640088017003528762ec88a69437097c1844a1984d21d4a50bc2e505c619320e0c1c109c5276e2d389db07aa1932010c20b0042083a50ac4510965284e1dc83bf0b4928460c08a0a941f098c12682510416137c2d14a0d801219f2505c3b9077a12da504c3cb08aa12c2503c27304152816502879d0c2a1e62502c6190c462062077c48901dd280e1f98451090e111a500c15102a6180a4ffc3bf077a17fa4d2c3131349276e2d385a30796276a4fec9f109d20c9432949fb863600ca4fbc74113ed27e62a9869c93ef004400c80170d8927d634b83408d4f1a9c1eb49f38ae217742ff49f18aa2134c27149ef8b4a12b430249ed8ada15442d146a78cc21a9a3d3c0110f4d272e3c789ca937b00444de49eb809224924f4c3390ad213f24f3c2df05c218f2351c3d70c621a8a4f2c7770032004400b873a93c7032406c883693c30c8427249df8c7e277622884550d41265e0df81c5132d276e2b686529123177c44849a78bba269a4ecc63d0d220cfa4ebc5e503c614444eac4d109e9274e2af85f293a3153c2f949cf890e123442f49cd8eba1d9c2ae89c1802227024e5c019002e004438e49c9810e1b042bd49c78796217a4e2c48313870ce420c49c1802e006435f49bf84d20bea4dec019002e1b2246bc04911ad1e9e00c87a69223077c48847898f1226ee241860e9223076c48849b98b1a13f24d9c5250e8d238618686850c6d22c6164830304ee03d415f489785020b3418145658062159243bc233002d1f0e02e83e701711efe14c829b0c691eee02980b88f6f13542e847b3838e1c4a3d7c29705690e2e09c838a8f571f64118823300221e9e00b86e28f4b08bc11886a901351e8621688768f13179c4d9401b8dd6006a3b8c6e70f111d5e37687708dfb1b3437e473b8daa1d5a38ec6d70e751b8e37187aa8d9f1b9438e46cb8dd21b2a364c6cf0d911b1e37786c68d8b1b4436246bf8da61afa359c6dd0d651b6e1e188b087231b841c846858dbe1a1218cc03b06310c3636c830c86930f0c1a4434587860d121a3c3c3068d1aa637086a886830eec1a0433f87760cfa19ec3bb06790d061888340867f0c4419f433d86220cf21c8c6db0721006600c8390802300441c84017802e0e4200dc7bb00351e263d9801a8ee31efc00d46fd8dfa006a3abc77100351cee3c4801a8e3b1ebc00d46cb8f6e006a364c71d00351b1e3e1801a8d8b1cec00d46bf8eae006a359c7a100351aa63d3801a8d0b1e9400d438b8716006a18cc31900350c36186801a87030e0400d4317862e006a31fc6850c7d1a0e34286828cff1a1433f46798d0a19e2335c6850cd5198634286608c931a1432440878d66021a004c6b300111a2e359868a8d2b1acc34a46398d7e18e2337c6c50cdd1976362865c8d231b1434846538d92225a319c6c90c65193e36486a88c971b1c32545ed8d9617b2043c653010d192e32580868c7b193c04340098c7a002231cc639001118fe31f8008916f178c45b48878596221a412c5e710490df61df837c90ef1754470433790ee0cda474c47d11d1209e2f28826911f069444748c38866) (ReplayFast.packedGroup 6 0xa63f68029175e1fa4310838707120dfc2e987d9047a035c4de423d88ea17ca03bc8570fb900a63f48bb70fda1d7403b87770b5e00a411e45af878a0f1c16e87f10c2a184211ec703052e1fa45dc87af12162f22014c7ed0ba600a210dc2d5107500a63f087d9176e1d7403b87770a121fa43f68baf0f460edc1e083c7005216dc2f9825f050a113c3a08b2d0fe2071c16e8a671582084406c80c905f6294404f8ac680530dfc1c38389176e1fa43f68bb90fb2035c4de875d00ee1ddc14b82ed175e16bc30a87f105ba299c06e812f04621aa40378243039e00a43a082cf108a20e409287e50a6210da03bc7ed17b601dc3f487e117621fc415487dd0912086c25981810d4d086e3f48bb10fe212240de8bb90a120e1c04c838906fe113c2e987d901ae0fc450e89bd081a037411882c5057e08f40eb821b04061d04298814b041a1f1c0b48353096d0ae63d183b705e20ae44f346a78fc21f7424481bd0fd22ee4259818302e61a9c2e785c7054e0bc430146a789621fa45dc840f0ba61f6435388f680ef1fa43f08bb10fe20aa45d78bdb0fba122403b85af0be6174c22787d9096612c447b8a1d01a2060c0b986a786420c943538a9e80ef2ebc1c38097011e0dfc1218bdf00ee003409d4bdf975e08c4121806f025e1aa25eec0a910bd2f6e2e987d917b32f1c07c8bd781a21c0a5eac04d0c8e18f25e9c7bf159a18d25e8c7bf054d2f3e0c18654979b078c1584b83839e2e0a5e5c6e1012e023c3d24bb78f1e2ebc3f483c1078e2edc3f64bc981ba1f745e3c3c3078a10825e2c40909e92f0e1e183c51783109c20b483987860f1441c4bbf848e08325dbc623176d2ef61648bbb81f20afa5dbcbb70b6d2ee62ea8bb10fe12ede144875c976b071c1064bb3817a0ada5d8c61516592ebe1c38389139a1fb25d6c0e308421f725d5c47d08d200625d4c2310eb92e9e312819f08ea132a5d2c6190c21226e00a889a85730a9c06c87be85630ae42e182b0974717342df82b2974328bc5cfc0c90c652e76317864293df27bc17d48b581b2032445a8a9e9737174c3a64b99838e1d325cbc1c70e952e5623c83b4972711bc2634b918e8e09a44054b8f808e246a5c6c00b002a1aca5c5c2d505fa0be4153826713ce2e2606987be970f29942784b858aae17ca5c1c06f04852e0630182510bfd2dfe04386c096f32de43c14b7d851e0c2a5bdc19b00ca052a5bcc7510c46157c5b18b4d08d208cc4f24b77838a2dd60df863496e712242068ad5067e01345b8c6490d2d2dbe24e842b0991198e331818696db22944224b6b852e17940f182b696d30bbc42d45618ac215645104b678a3e1692545c3b9151528f61888a3c8acb0cc42b24b41808a246a532c31114c92cde1e183c70a012a262448a88947b0ef451e4afb94162bea507c2d511f914862908a0e8acb00bc2b24b35861e2d0256fc5df166d2a5e1de8a96954f0efc55349c78772271a55ec3bd1579208e2f3882294fb179c53e49cf877a273a532c3bd14c92ab61638b348d0f0c3c3434aa98bd62ab2520c721148122f621688bc920f098c554450b8a16241a4d5c56115bd23d614189aa8a1f143c47a4b658c3a2cca501c5eb14052b8e2988ae2943f156c50f4b638c46274a4e0c75d13811b6e01d86da869300ec1a4434780760d1a5b0c14b00de04bc3634b598fe200445ac4b5f8376080a5aec26904152786268850f13c12d6e1e7851506a928e615380d314710c8e19181cb09c92d663f88019002e1b1a5abc55b0be508ee033800d006200a411d823f01720ed40a2813a9357073c4d54a958a9e2a52436c1f90a6a21b2532c489090e29925aac53509fd0d1601d834496a7265404d4b5183ea0af25a7c48915212d3623e85f296970a34029822c969307cc27f49d58a1e27525a3c3d1030612e25a2c3d1096d242628784d112112d0e1e8835e96830c7c1918836966f122444885c708190e161c28b36967f0a0c0298b3d839e08b2525ca4b08212cee0fc82c0820303040804b35857e0af40fa8b35051a058c04d4b398bba0b7c2bc8600966f0e3c2404b3595ba0c0a599c58b0c192cc62f08a170c9a12343014b2f8bba26da596c3c7078a182a595ca73081d2ca62688b278a1613ca592c06104592c8e02f822c8203058c0804b2189fe0d842834b1f8866101258ec0d701961c1258dc2d50f3526f639189bc963309a417b4b178676177c24484f10b8a17fa467c15d119d141629a83430a092c5614b894b05ae032406c867b0c6a2c4e0ed81b589aa06d2588c453090e12ca587c3cf0961290e2698a4290d303c4434487d859a0a0443e4b0d8a9e2c2e22785f2961304fc0a184b8960f114c24384b08d0f18bc3438328960b16443064a5f8686297a581c53703ae089a580c2cb01ea049a57fc2cb10592bf6094815f02492bee12484b9096602a40ac863c95f319bc31e4af78496091c2794af583f22bce16582bc95e318544414aef8b9a210a576c62111092b960e181cb15c92bae1538ae98b9a1392573c1c30c692b96062863295bb066c56e4ae38b02244a570c58109fd2b7e14288dc95bb062c04d4adb884a105a56cc0a10146169a55bc1971069095e1838305156e095a56bc49d0c36182a56ac0a3013e12da569c33b08192b4614b82a6959f0a142d94acd83860a9a565c33b08252b260bf810e958f))) (q (q (ReplayFast.packedGroup 6 0xb4c0c087f115592b162e18842955b176c3c187d300920afc06e810e8fe3175c4098935136e06042ec87f094a714c449547f18fe220142988a52936f17641fd8b1b07821da44028425046204bc119875702fa269619784049327006435949798aba0f6c2d849358baa233c06887fc919f175448b48c7806e00ec20e48bf8c1e1834251858b0135095e12b860c91631fd423a8724914703443e4489d82aa043a44dcab902b22a42443c1d7057521de252860e90e3071c399485993762a42429c541138d211e5628416892f12e42208496905f03443fd47f1902e1fb613482fc8fd32bec17c400f801e2eaa3f2c00f11351f8600788708fbb003c46747d9801e2ab23e3c00f16a51e8e0078adc8f1f003c463427d801e09f2008c00f0021005e00780168eef003c43b4277801e09da00cc00f00311d7600788b08e83003c4434279801e09e2391c00f12691c0e00788be8d53003c4514669801e214a27ec00f108d0f1e007889c8137003c04d43c5801e20ba1e1c8a908350f0658d872e876f0c6c202402b839e089c0158404872f03443f9438986720d6a1bfc62b0be50b0e1198768847312cc1cb84b682fb1fec397847908ce288203bc47b08ca11dc4de400f936e1fb42e9800e80530cec5ad400f8fb201dc3c78741001e1f7401487e90fe20b743bb88f117ad0506136817c8053003c3ee87d9028200a45ec8776805300a403b878f05ee09941368af915a1050600787d90fba1d041e183c101a2036406482a505421c0c0a0831b06421f1c216806106d50506014851f0e820f0c1e3887b09ca1f942e284d50a0e075c0fc89a50eed003e3ec80770f1e00a43f687a3076e0fc400780d701b2032439182390802113c3ae851f02820a944f884e509d2171426a854f073e18fc31a85f30d3a277422087e10c06185c3f84141889e0be40b48141029601bc5e5423986360344381874100520f0c1e083c5078e184c3f883210f8e01841b6836b0a6a10d43f288bb0fc1003e3ec83f10e8200a43d183b701a2035c06c80c90e061c8c097800f054a1d7411886a900ae01bc0e7803306361004227814b03321f8428f89f109ca277426a863e801f035c39180c901a20f141e3800f132502660c1808f84da0bf2007c70306fe01dc3c787ed0132023c1c482c305fa05a427e87e10cd211d411c814b001e01e227ec2e105ba0edc2448183143a0e1e4f3865d153d0b0e16e82e10e061fb401483b704da1d744f386690cba1f8407582b8818319fc16b409783ae0b0a03bcb2d0eee01dc3f487f110b2025c01487ed0e8202641c48bc70fba030459b853509fa1f1c11c889710fa05a45a787e0818302641c487e512f200a42b887ed0e821e8c44b887d02d2065c3f087231176122452c8b1105ca0b8c25b85e9138d025e3a083870132025c1c480c10276065c44b8979975208e242ccb2d10b201dc1e183c712f22cb43f487f1174a1c0c0148571178e1f745d387e109122caa5d3c7ed07820f145d380cb0e452e96381877707860f145d647a58c7e1a5a03bcb2d176e1d041c48a69112e065c391877703ae255403b8bc30f4901de3ee87ed078e0f145d287f10eee0b8c172802905da1d0403b87a3076e0e24534889710fa05a40cb87e10a3e1c8c2448b11096e0f544e3883113d92ede0eb87770e062edc3ee80e312412ede1e183c510b21082596c0290fd21fc43a082c7165a1f942b88bb703ae2ca25dbc741175f0b1c15e4b2d91fe1d0258ac0c3019e18fa3a0c0770e8105061c3838906fe050409789bc95f3008c3d183b705f21ebc4aa80bd029e18de0d78636936f0f141e385d51327184c3f848c583c626da370c143027e12ca03bc7ed118a174c3ec813d0dc21ddc03b87a311d7071c58a48c587120e1c1bf89bd0fda174c3d2c0d70fb11b8603b878f0fda174c3ec81c717ae00a42958387012e0b244c982bd01e2075c09d820b032e23aa15cc489114d01de3f688c505721ddc03b85d301a21f6227ec3c3078e06ec283407780ee1c0c27e838707120dfc3ae866905aa26f2334c6e1012e023c23a8199025e2ec43d244fd8fd21fc403b84a9005209a429583c3078e0bf427e809f014e083c2d281d70ae225e227ec38705c20b7c3d183b7012e279c328864d0cd2061c09e813b01762e2451c42b98fda174c15c87d8898f2be40f742b98fda23143bb8bd7078e0f1430987f100ee00a413482050b2e0f0c4df82f7057210ac21a87dd0f8e14fc28584fc857305a41c3838907820f141bf84c708ea04fc4de4077805209a429580770fc21e8c1db83c5078e184c3f88a8917b61f7203bc7e90fe200a43f082690f460edc03b82fd0306279c2e987d9057203245bb40778fd21fc417082df05da00a42cb862b0a561f8413487a3076e0bc42e987d91406276c2a785f3089e2f6c03b48c58fda2ebc3f088c50fe2185c59648c5805209a41c3838906fe0b7446282fb05aa05a43ae89bd046204bc23a86a9176301bc0a54baf975e1fa43f84baf805209a4492801f155e1e8c1db82dd14ce0bec45680bd02e62b1a4d6c5c713e5242e244885c907706ec100483981ba104a014c0290fd913f627e87e48fd30f141e386128b6b03c4160402980522ebc3f483c1078e16d412f83c30eba0a143a085d309fa1f643f28525038e21ec108831b064200f44d646a78b8a13ca2d7c1e1041d) (ReplayFast.packedGroup 6 0x300622784b297fb11ec2ed8bfd175a1de25ffc5d30fe92ff63d082d5078a2ffc5fe8af10e592ff607c898d17f92ffe3d080f904d2248c5574bfd8ba62be4391875e88f71e842ec895708f61fcc06b8727100a2fe63b082310466263c09786cf0e462fde099847d002111ee2ec8805038e255c2ec85c3054e0b54393876108f6263c391492d889e24b2263c2690a561fb40b481730306048401e8b191426289c2634bf587821da43768a6b17970f1c558c051118f0654090483d9246082a3d0c02b0bb61bdc10282d30df20f143878af1057a2ac438643c58bb21754015883d0e22201c07c83c517ed12fe0e7876a878b175441e802b0e221bbc2ec880701f20f143d08bf5097d1e861648beb03fe0aea25fc3c50baa00ac38885d9100e231c29281c717960c6c25f87fd06421e843ea44bf8baa1764403883d01f2106c25f8404918f17543ce83c50dde00ac388880f17f220641348a0f118e1cc21e2c3c50baa00ac38885d9100e2ef441e4bfb81f22cea1e2c5d5078a20645fcc5d500561c442ec8807107a03e45fb85d5103617540e386ef00561c442e987fd01ae1cc429387d517e71dac2e0c84b078d0f162ea85d9100e00ac38885bf0b2e2fcc213842d08561ff43ea862b0a520f1419085c1161a13825f9c5d50f3a00ac38885d9100e20f407c8bf704d22fca5fbcb3b0e9d2fd6213842d0ffa2fa43ea4bf38baa00ac38885d9100e20f407c8121007a24924a7c3e7129d2fc6251809a97df0a4c2dd4bed875211fa5f5c1a1031e026a5f4c1c70a4d2b3e2998ace97cf005c37e4be5824604a407b805b01352f8e16c826505ed2f860ca809a97bf16fc15284e497af0b2c5eb4bdb8b2213e25ecc0f90856127420d484b8516065442546418c82061a5ebc9850e812f2e2df84e4975f1fe429387d0975301440944b9380ba29da5a9c05d013529de0ca8128905709a453b45c18b8220aa59dc2cb1675149e2df8526926b16fc3fd87d3038e149e190852709c9231e3b58195078d22562b1847d06fd0406250860e805700ac2eb8b2b175200ae01581010bb62e9a1dbc6170c15040601580b38bb62eb2015c0b3105e02cc49a86db076e0404065872f00561da236dc5d9100913e628386db09fd0f162ea881a816702cc2ec81010c2e22545a940b38baa247a015c423118e1274211841703f2106c07d80fd0c2611bc2c884f901360f141418b93005602cc18c81cd044d04061db89350bae176c5d781010efe0b1c34f885910262f2630c825690b3004c00586ca82032ebc2ed83b710b21e0c08085db076e24d45d788590ef2186458285db0daa255c30784a30fc2026c184819b019a1c5a5d7c1011636175c0808b2b020220bc5d785db02022e9a5d7c0d1175e04043c88181020224d457887f90fae0edc2ed85d90baa2f2445182fd04da099417c8a9102b20baa5e4c86d0fe52f1e1e38133039e0a0c4808010975f2ebc080882e975f176c0808baf174d2ee6234847d13c92ebe1db810101a21e4416a87250ebe08c4097898f0dc604cc1e381cf0f560a0c2b1883e938b03744e2489b8256026a080c89b0bae04042ed877f126a2ebc40947d9858e26143ec4baf876e0b1c30c89290ec92d6e2eb85d91001226e2ed8bad076e040442cc1f9175d040608084158ba61e6a080c859020a0edc49a85db0bae04045d68ba503f214cc2c38501058a105430941018bb2175c08048598bae2d6c42c8ba51756176c5d681810b862ee417e80cf05f20a9c2e982490302282c3de88170fa609b40e1889a9787147c29187d0977321b41db485990b22eae2e9880c90b324d45ad8bab030221645dbc5d3102d21662e9862d10b21f4a5d6c5d30f052eae16a83b7084a2ea41a18535082e26e42508077080a0cac2e98a2080ef0fec03b817c9753175c5d2c5d310252d6e2ec85d7076e0414080c957100207e408047f183ea026a080c10105890ede1db874d0ba62cb2035c06b02950ede3f883b7126a187c2ec8ba50c3e22545ad4ba781a21de25d2c895100923e6008801700321b3a46bc017002200643b847f181a21fc446b88f916f3032c39248f9876e175c3fb88f90ff214ac2df81c709c61fec2a786190be62d3430684690b1a1e9a59bcb790f012b5e2c6850691af1fc42eb83b70ba6203440988f9102e235c52fc0cb0e5d23e630e888291af14940e385d9100a175c40985bf0b2e13943b48a5f0fa614fc02488d711f2083252fc31b027a1094202823302f9233e00b801900221b2a3f8c5d5119e1ff21dbc3b70fe224d42ec87450e9a26de30b8894876f1fc449a89b7076e2cda4f5c0dd057d0ede2ec8793093a175c3cb8423082e0ce41a1878b009214bc065871908de0edc1ad49b781a226dc2ec85d70fe224d44f58a5f1026201440b858715ad297e2eb8a5f16b717645a9c5d3072d297e24e860b0ba61fdc2c387f893d7185c30d8816898f083c12684c6936f09a42ec87f1126a26dc52f89eb0fa526de2ec87f1126a26dc52fc617112a174c3f949b78b861fec4db8842885310a452f4b4f8b0e14c42d84b1b81a21fd23f8c7f116362cde068879096371fc458d8b2d81a21d0a58dc7f1105e1fc458d85d7165703443fb4b1b926a176c3f8810505a603443bc8af1057a1fe4558c1d715612be63928add8ebe2ab623e84690f551fc62e9874d0ba61e6c2e9880d020a)) (q (ReplayFast.packedGroup 6 0x2fa651f842d069613ac5f882fd05f2099c17089d917d22f243b04bf1947e0d2c0b9818313b22f2444a87609793122454349d987762762590c0d517921bbc3a7876b078e08bc42585251032071c134820b0b2b075c59082330b292f26219842d069613ac154810517921d0c3a2873309120fc450e840d067e1a5c330840317d12f26219842d17921fcc3eb87a90ebe1224095822f10c6212c49987f9089e09a429584b305e22a225e4c105055213ac1a5842d178e2f245f4c42d112a122450e84b301ba113c16280390e452256099823317be23e42cb889497cf158c1bf4bdf8462200c4258bd9878e004c00586ce97930bc45e58bc907762b7c3ed4bcb86222b7c3d64bc985e2060c0b98bc908aa12ac3018605150214940e38a4e9793060c0b982f50a4a071c1a58bc90416036402686450c862e840ec864a979314941084a638912224456f88f7096217a42f5833f072a298a5e3c7610eaa1d6c24483f1143a103419f868f0d2e19842018bbd896608e422886530bd22964448854505c202fc2e8440382e62a7a06ac40301aa206c3a6872f171705ec3de87eb17152e2606b872e96eb2e241534b5d81ae1c5206ac40316b9031e5de845712ee031c06a8b74977b18f44f3826105f52d765ae8731175f035c48e4b5d96ba174c3eb87a90e861c945cbc17b1717071c5c54b7185aa2dbe2e9872496bb035c38f871315271c6c39089b6928f1da41788c011609100e54989470ff6100c3b48b058dda1c8a56bc06f0dc52b16161817c9527251c54980f9155b174c21b4a9383fe04ac2e98a5390c61d7c556893293c71f043f7874f137326dc3ea4947937220f408e894693730fec21b80f904ae03e454980f900cb04bc03286b30d8a0c3434289b78a4a24d2032c3fb001616fc03283c5029607444adc46908fa08cc0084947928e08c43b4494787f604bc21b80f90e9a0fec3b487d30dda1d5c29785bf00de24cc227844b08fe0ea401981bd12ed01c623e8071029524d60e3832109ca25dc26984d513c5242e0b984b2907b0fec5dd84368f431d143a1890b0e251dfe4c283c68db7097c118812f0eae01bc0a5812b026611fc4ad83a3048608ec1e343c5832a0f122dfc1ff11350f160288065076f052c019847d066507fe0ff82c484af046c15f40b381f60f0a015c0b316b6175c2ed877f00561c2c07c88ef0bae02cc5ad85db0efe00ac38580f90eca040611882c5045e080a059c5db02020f144ab802b0dee095c24e86d501661de43c18617076e164406b86690e2e11d45b740b38166040608081f90b7e1b6c07c82cb05811b6e015870f04ae16fc4db83c48203095c08083c50bb200ac3798bd90e89170e01e811e84af176c2e182570f05170e2e185bf17f6095c015870e8b87095c080874c86b70d6c303804a8b7f00ac2ec85c30e0d095e2ed8257078a255c01586f702021cd436a85bf0eda186458288d117e2183a2dfc2570bb60f144ab81010e6a2bc43c0802b0dee1b6c3b9877d0a4616fc191802b0bb617642eb83cf0ba61de41908bdf013211ea36dc42d0686018429a891513720dc41d089e50942105a12bc3c504ae1b6c12b87a101f204041e285d90bae00ac2df8b3b15e21cdc3a587470a3e22f439e83cf064620f404c847b064224a62e98742907b0b5438987330466263c09983c7098e27da3d0c2570b871764080874503f20b2c59d869f01e21b3c5eb88f50ec1095e1e2810100561bcc12b86f90c320b1c49486f484af00ac08086f30e12176438386fb078a170c578870d04ae174c382851f01b2032404c82a7038618bc321804b10da1bfc1908527879e0d7a23dc35506be0d045b8804a84af0b5437886f5046208cc097898f178e1bf2080c1010bb61e0c12b847b177a1764080880484af00ac387810184ae0f1423d8619160a08142ed85bf02021b6c29281c70ba61de406b87170a4e138c3b9854f068617cc5dc883b15ad1b6e16484a3930a2f22080c257078a11ec30c8b050bb600ac37b89670c1e040425186810ba6263c04d8b1d0de21e8c035c47d00d51a06008801917cd095e1e2847b0c32176401589570e0e0b244c2825688f71b6c340847b00561be4216878b084e2fa43c846db958a1e8436d876907821bb41198a6b078e04ac099805100de004449983a3075208ec01946db8d0211ec3d0842d084e176c36d877917d21dca36dc1c70d0211ec3d0842d084e0f1436d8af1175d1b6e3d0868101f21494134883c8d03176440285c3108600ac2ec87070f26255c16a8bf90e4d131e23e893288f70f142ed85d90f4211ec26387930d021db2263c7a10bb6170c5ae86db098e210a340c49d128d131e3c180f917e911ee3d085db0bb2170c23d87930eda03e40e384c7054e1db41e087690462263c0978bcb0e39131e0e385c3054e11ec0e385d30f22131c293878a898f11ec3ca81c70a4a1e842ec87930bb61db407c83c50b7e0d0c20f848314a61e645ef84e307fe12cc25881690b3e1a0223dc5db16ba1e0c5ae8bfd08f61e8407c8bf5101a03e41fd85db0bae131c5cb893496bb2ff423d87a1040a176c5ae86d5059e071c06b87170a4e1dcc3a88c0397260f1a5cbc205078a170c1a182a714a62e5a5aec0f9078a22f429281c70a4e0b1457881d716ba1f425fec7a10b862ff442182d507821da4376823302fa1c8a5fecbfd1589) (ReplayFast.packedGroup 6 0x8b401686ce980f08c43b04c0591de06123f8c7f105751a6e2e3869b08412fc62e285f709e520f60c282cb10792e3e06b872a96bf0af415cc25916bd06160c282b90f352e26499809a962f029c4b442b9830a20340c280d505520ae41e0881b0e9a2e243fd843310a2109c1898105172e2e3c1df8b170fc52e3e53784890e5e305c3e9495b85e212ca15cc1850e9a061440d80d5030a256c15c87fb086621445c783bf0fc61f6c58bcb170f892e3e06a82b90ff610cc409813d020a2e3a5efcad504212e3e18988050fa6122419d8b1715be24dc2068b8f0aee15e417081ef10be0bc411c431386220c4c3d6848908190ae640d83fb0552041440988050dda0ae45e488bb0ed230245b0c44f0e45256e0c284270ff6061406a842d10a21ef43f5842d126a1f4a425ca810ba1061606a82a9020a212c3c6879d0e6e1e543cb851b030a1c644ad87930912035c3c884330f160cec58b8a39082610342bc85c707f222440aa86510cbe03aa4adc719084e220606b8790830b212c39b80d50f2e146c08288810f262d143ca879d091204f41548a1d030a1cdc3cb81c707fe21ea0c2c4b30962294454f80a70cba199c0c248818f2a1cdc3c3878d084e10b43c889350f15212e603803701e2212c40787df0f621d1c6138763078e08c4499895b0ee1212e60380f901ba035442588810f821fbc3a78815100e1cc416a80d7018a23f43fe826704c210cc3ea86db067618f424584129103212c60380f901ba035444087490e8a1e84244843315961cf2440c2a901aa301c07c884b16c203d401b80dd020a3084117809b013a306c2448413143a0c441dd872505aa29bc4404b61820a30142198bf09097301c08a80f110961dac1188b6104662fdc363484b980e03e406e884b0e8a122450e89289097301c07a80f9006e037461585d301aa10dc1548105045e0f1c499844f08d211f44258895046630243d3484b97be122450e884a9857174c614c75f17ea1d82613c729144f0b5406286db147e289a612c09f0cc5308e3b586ef078e08cc0ca80690266052c23e8b5897f330045fc4c2187f610cc5cb848918420b840828c2302f60b5406288fd1416099c4f388810cba0c44075841298471224082872b0e361c7c19d8b7103de1032610c4891796224456f86050bd217ac1dd8c0d183205ec60fc72b183b0cec38f4b978fb61eb45cb872697e32fc4170876109121d5438a87590eb60b5460bca39110122ee1dd8311091222ec44886050bd217ac2bc8c171831306e39380d70fe530661dd82fb04721a8c130833b06f9305e0b98183182b194432f8a9e9827004c00586c4982304cc23e823313ed303e12c82ba8d470bec11c84b704ce1a8a5a9c03516a53036134852b1511212e3fb88631176212c3fc4bdf9002146c4008bdf04d215c44f74c0b8d7e01c44e04c0994660b842448a1d09662a7c0c1865d13cd301e60080d517f130165ae875e980306ec1624bfd8e361c8439289350e3d2fc65f88bfb85aa1c52454c347115210825fcc2c504b2080a5fac48914390ae640282b90ff52fce17c817b0e5d2fc617c817b0e292fa62448804972302f432b40d595ea03525a2c5d30f21220606286db11022e0431e4a3982f22d12440c0c50b92171c51c840f0d07196c54f41ef8b9e0fe415381c5037e195a06ac0d503de10543c842e78d5a1b0c22e837b0af507be06a87950f3a1cdc3c3878d09d60aa444081ef069610b43c984891792287419f868f0d2e148434185e911222e040aa82e683df03543ca81ef0e6d22063ca879d09d60aa40828b91069610b43c984891792287419f814f11012e463ca81ef8f1614bc3c3878d1269035606a81ef17561fd2513c80b05fa0be413389e6901705ac0bb863c8db72ddc5ba4595838e08420f7c80f0b2a07bc12bc0d70e5107be3a38a3f07f61f7c27582a9020a07bc21b87ff0696095c17e82f904ce0b844f389d90cba2a7c49f4257827a28fc37387b10fbe13ac082880b0cc602741e3876283df04f41fd86e70e8e1ec43ef82a9020a101c07c842d0f9a07bc17e876304ae1b6c34ac6e717e20f1a0f7c52f147e202c3318267008e029c513820f06ba07bc1a086950ce5202e51f82e102a6280458c8605114a17a4153857b01922ddc35e45958e8e0b543948763046208bc5f48bf3078e212c4058b910b2a2aba5f9c2d50e521d8c1188be9101a0fec21b80f90b7e2fc61198133098e235a5f4c01300161dc2290c4b30472114432940d581aa10cc216834b09d60aa4082852108062fa439880d70ff92fa653787a1147e2c843f987d70e4a12240bd82fd0fda08e425b826712052c8653780d717e21c9a201c2d50e4a1cc4389871b0e421c9c2448bc9143a0cfc34786970cc2100c259823908a2194c2f487b314b2149426988538a86138a290c0d5086610b41a5852109d60aa4082881b0ff61da4118880509122f240978a1d067e1d5c06e869700de095c330814b08063002290c0d51642214c377874f0a421fb45f988188a4305cc0c1876b0dde1fbc15483c71096149440c81c715de139458c852105d5214e219842d069613ac5378be90fe61ea43a18489147e04ac3af822f10c624cc04e884b089e11a423e89d90ff212c43d3893710a52fa6537842d069613ac154810517d21d145f8c4891792287419f888191022a7a537c2e114dd)))) (q (q (ReplayFast.packedGroup 6 0x3543d086db03de143426880f911e60b0419c88de8f43019406a82cb130a2d44095809b00b629da055c53701551b6e60d848903de1434341831307761b6c4a187248d2b146419d86839072221a055c3e706e10196032880d00ca1e543a387b10fbe289c39486950ec501960328415015516fe0aa840e815701940558790830b2b5410740ab80ca20f403286d7030a1e5c06a897d0f26122450e80dd0b7e065450e80dd02420174055878b0296113c1e2440381661c920f7cb8f0fed0196032874d0ba601940f7874509121ce439f81850e92035415481050e861e845e483f1114e037409581ff08061cf419f8b530d1e1a5c090866102d22ef2201c489114e1ce439f83c508aa114419085230192036452184e503860a943198a6f0d050f161f8896d11ed07be06a897c80cb01945c580d70ba602ce3eb87a9144d01960c281050166019439784070552174c39281d103de0d2c59041ef83a20d2c20140658166061406a8065020a204c203831309120f1406e8a1d03dd0f1609783c480cb06144938185080e174c42c812b09120354117806501ba28745294065845e04ac529898d04620f1c0ca812100ba0192493c5d3055204143af8bc90776101c18989b7178d216606a87f7181203743b2823110b20f1c55884c7825e1b2a059c18501661cac393872f0ba622f40e8c71f0a5e2ff2059c18501aa02cc0e8812b1776261449380f10ec22eec1e384c714ed02ce40280d501f202cc1e28922912b2bbc27243c583fe1da411886ed0eae2ac444d41d192fa20042e98761046227ac01b80f102260f1c367889503a20f124f5c23113d604bc36749eb801a002c2df84c7118d25f607c83c2830b06143ca87470f621f7c51387290ec61a54406494789d62d7a4a1c9eb143907be20785c703de251c44846db85aa1b6a493c1250246303c058809a898f0f1c11880510d9d061626381850f35248e07c8bf8830b131c0c28b44913f0e7434346db82f6122417e8a6f05f212dc11c8821113d131e0c284c717361d0a35cc0a9096d131e0c28105070e037401b80f9098e1ae41e089230e361c9c24481ef081d1ae606e8b9706261224209840f0776171c1fb83f914b215dc5b881ef0db605ec11c869c898f1ae409985d30ebe1eac26383c6924705ec17c82fd04ce1fac3de89e70fe3031436d47cb8ba61d7a35cc769046604f40be8b04897f099c31e4185830a12241f88943070d0d9e5e483bb0912287445d82e105be0d9c25f8ad5182912fe28d8594870f13ac5fc436785c2099c1c3418587f606143a287db0f5a146c402836701ba12fc60d88951851074609981b90d9e00b40a5847d002208cc0e8436787f6306c1b381950ec208c45ec43678e8a03541b38120897f24d43e54367807a0b140eb8bb483f7121c50a418581f213ac0c281fb097e03e406a841d067202cc06b87f10e5e0d9c39686b9024206a405a80ad124e1c5235cc4eb01f2035420e86b9068d12fe27580f901aa10741a380b30d7204840b484bf0fe3035c28d8712897f0ce425f81b9063112fe00e81bd06ce12fa0c2c18509d603e40fdc095058a3004101418581aa13ac0c287f100b202cc07c81fa8fe3035407c81210312065420e803b0136096416246b980b203e406a81fb883a2d4c18c81fb058912fe26888b909e221ec5058577061e0c942aa86b90d6e1efc31885eb12f90d9e2b8892309ed06161a388f281ab0d9c06a818511e2201c3f888ef102a1ff421987d50676146437782cb01ba03c407a81190822172c27a81d7185612fc6134c2b8dde088c114827d0a711fc61b3818511e20fec06b84370fe21cc2613c6c70ed630860e68223145309d4141809a8fe301843f880f114521b1c118876a945303d403086ef059628a43b58b3f039e026c0fa822894530d943b581cf14511fc637782cb0fe1301616a87268e8307d411143678e82061447780f901e2045408c8c0508661fd412b86e705961d8c11883c700d20a0c3b880b906ce2cfa602cbab086d2b2e6108aac8e8303543a08acb090612243c980f9085a0d1c2104acb8e8203543cb8c0501ba03e43c98c270f2210cc565878a984f28743c94887881a172c44384f497d3015c610811f155b062404d483d81ae1c623a0c83d01aa1d045568c0501ba03e45f487c3902620143e18412955b10cc3fd47c386761f4a3a0c83d030a0b2c06a8c0501ba00dc07c80f101ea045408c8aad08661fcc3fb8489081e171c4f987f90a6e09f411688890dc61d0401687c297bb2f743f187cf0e5605ec16a82fd14de0be451c8a9105be20ca33bc67704e12f761898c27081e104c2e383f70776307c30185ff167205ec16a82e10aee0bf425b823917b9309e3e5872702f60b5451c8a6f05f20b7c613489f85be02a4540889f10bd309e11c8a0b0e4e2a0432a8b110bfe15dc3504c2180b6065408f47f1823e06240ca87f097c306245f04aab87822fca41ec185107a301401b80f101ea035421680dd181204545554c17826608d411b88f900e21b3a604cbf510012aae5558489077a01841a582cb16a2026c04e8c09100615c42898c1713ce0af434881d7067a13da60bc57109120b2c4d389ef17e2097c3b081d7044608c40e786ce95570b2c5558b5101352aae04e8313143a1f6c60488030ae227cc50486050bd217ac5554c0980c214dc13e87c31112) (q (ReplayFast.packedGroup 6 0x2f432b8231003a1b8a34cc2dd0f3e1f1444f436780ca0d9c38b451d917221ec192869886cf019436a80c7059e1d441188367025e1cec02c8afd172617021b3c6e70e69031e1b380c70e8e1ca441e8794818f031c28e8414935b078c484451d818e10cc213836700ca14744d6873f0e721cd43a2873d09120b740bd8a5d0b920acc41282fb147208e41238a80935b01941b380c7084e10cc28e89b3139226b440249c98ba6031a4d9c76f0eea289a28ec7170e261c8438d87270e3e0b74244851d181a209456f88911353229430285e90bd626a415940c7818e1e543a383670e5220f63d887df144d031e1b380c7107a1e42063c367018e1c4c4bac0d70e851dee0b98bce818f0d9c0634403945e1ea2063c0c705ba04143bd8407086e0d2c3da84028ef7031c60d842d03a30b7410382d503a1031e032876f0eea1de438b817b08ae217424684890ef610b43b9852f168e031a1b3c36712ea20321b3c36712ea1e6a1b3c36700ca25d43a68783131a109c4d6c2dd091229742e385e90bd62f2c2ce87eb158220942068605181a26a60ef88df030630624c6c427100925d62e98366866b00bc19a436786ce1e54032877d0e8e1fd416e87b10fbe0a5c3d787cd085a1ffc07489b3038e03644798267115a08423e6c79500ca1df43fa87b10fbe1f342978763046204bc3b8801d038e0c844cf84e50192171452e8975073e1104521497d89aa134c4ef436786ce25f43a6490390f6240a4bec36712bf1ccc118812f0d8a002c0378c11124f24cc0a5891783121706117809a86cf0d9c2e080650eda0b8c17287910f1a04f408286a3069610b43c98489143a0abc33083f10a4a071c5da80d907fe21ec5b9466189662c5c25843678b82019416e87790eea1dbc16f82e1020a245c1a5842d0ef612241f883670cc1245e16e86e78dce1de22e0c0650b821e343c3876d0f222564351834b085a1e4c5e4833f0d1e1a4435e89168d471e1c3c68791136e1e2a2e0c0650b8213ac493834b085a257c3bc87a90fae1fcc2448a5d181a17a42f58955104a1a8c0ef818311bd257e21687ac8f4b1e9419f47ad869613ac032810511de1dec3ed87ad113f081c4aa81df03b6227a493c13d00ca041449387790f521d7c11887af12aa076c05e8657003a04bc37149278a4a01943738105040e25540ef81db0fc61e7c3e2889f838e22f406480d904ce09a417a8633158e07ec598848d10a317a435147e3838e0c844bb84e50192036422a84510b8a0c544ff8a428dcf1dbc3ba89b70ee5170603281050b820d2c21686e70f6a1f0c3fb47b58f8623ba373c6e7100117060328105086e101c49388510f6a17043fb47b590a201944938437080e04142e087b50fc624d43e74001968e2944326863d113e197400080ec924f1dbc3ba87790ee6214449a4923864a23dc48cc39f09d120a605386628b3b078c28d8b6d179a2e8c4af457985ba078c4228b6d179a20a414e829f02ae15e4076865b0cbe167431946b9814a1ae248bc4891122229430285e90bd60acc32981df141215ea481c32109d225dc272839f08a2171426984d517461a74300824f0cde07b2330c8a717920cfc4ec868f0d2e060c3308bbc91e70acc15a80e7158d23be2038bcb179222441dd833f0bd217ac531868f08aa194a1dbc06f076d237e52e86050bd20efc4e448c7864e139245ec52505f6082c10881730306077c31e8647003e013245dc06f029600cc2258bec913f28bc31988db017a0ad2443c3210eb121662e885f909e520e624487350e860b7452e85c905662f2440cc4ef0c091f0e244889115be22942e388451176103a373c1050dce10b43bd87450f43146c16e85c08dcf1dcc39e82dd10a217060f18845179a20a45d184f5053e22941df857906221234076865b0cbe236c2cec65104ce008206ac023035e195a032c065122e035229dc2990536009444f41ff95de0a9c191811785320a6c32b40d580ca03543fe41018c8a013206ac10115ea019440780d70e62040416586ef0fde03541548105102a23c440383f1022e00f403087d50a320cec206893f06ba122c06e83d1153e048c32f8acb048a194208bc06501aa040406b8731059604a40ca859c82030194407874f01aa040429d81ff022e017403280d70e62167648c876a83ff201c08b80d70e621bbc3b58525038e07fc1a583f109d61bbc3f787c101ba28742088485067e1a3c4fe85c1103107fe09081ff118e2ab229dc80f117a278a08bc7ef0f8226e2080c0650e9e203c40a851b01aa04045dd853b007a071c522820c8203019440780d5124614ec08b81010ed514ee3a788150b3a1f541a4876b01ae1cc437781c710f60c6c1b785c10a7516763f7851b0f8224d20d4c4f30b8a27ca032c06515ea06a440681a90b3a1ca406b8bfe8db726b4207459d8ba6035403288f103521ffc40482cb0b3a1b9c60187628b3b035403281a90fea0fc43e685190676104406e89a9107106a636d879b00ca2bd436d806501aa21643d08805091206a403088ef01ba1f0a0d4c80509120f045f982df05c20b2c10288ef01ba03d45ee840f08260d2c2e383bb14b204a40b481a905fa12dc11c809d0b3a240a42cc8f100c91b6e03282cb0db623fc03280d50f2e23c43c982cb09121a543c580611072037450e8b4490730b2c09246db80ca2bd42e980650596) (ReplayFast.packedGroup 6 0xf3621380d587f604143c180d5079a201206ac2dd17962b04533821b15a202f406a43cd89120b745e58ac10b3a0f344128adf0c0a060c17a84ef049e237c4ec8529151107462e980008393193431e8ae516e9000600080c700ca1e6c0e487830ed20b745558a670dda29ac06e8057039e2ac448b88ba839307243c1879b05ba086a0e4c72f0ed229ac005805703921cbc3b48a6b039e22ea000c0c703a200042bc879105ba299c10d80dd0e4a04bc3af82310dc6002c02b8ab1122e04822bcc693018e1d4c06b82310dae1c64097871d16c2073c02b871900de00cc1198579039e015c03780330f161a6c1998169135623ec3cc47b58a1a24123d8c52312ed0f1617d83c50971002616e848900122a123cfc9ab17cd1d1e246890a8d37015c0e783b6878b091c1e24081810203b40f289b08d27074416e8001018e299c56080dd0d262f2c0048761183608c409786cf00ae073c090823302d204cc17d801104be2402004c2dd0b3a12241e68009104a2f2430281830676093c3da88de8d27074453380dd00020f0a08ec18305f602a425c400985ba12244778bc90c0a229427782b280030744063800100121e4416e8a67043603743928231025e1b8c02b81cf00de00cc119811d065a0e2609987a6823b073c02b806f0066002c1c483b6801300040e880c7023a002421b806101ae1c64118812f0e3a073c0378033046615e6099832d139500263c3878d052e031c1028105080e10b43c58579037a148c19080d70386072c38c80c9001218cc04086730f5e0adc1718a1703da0f443038231025e143c1af84ef0e3a153c050806f0b4a21ac12140818c7e18e4319865f01da020403d8a51166217a44ee45798f0e1e3406c80c90a460c844bb897d09c90476063811d086e074400082dd0b3a2f2c1a5829701b215e41e688ef104a060c45b457980c2306c118812f0d9e073c037803304660cb409988f88713046c565833304ea240208ec42d080e074400080c701ae299c56080dd03ae0e240e585791582299c16e8205020a1a4c064811c8d270c441878a2f0a460a9417c84af06a9047616e859d0a4604721c4c2dd0b3a2b040eb8a6701ba035c216840701b203241c485788b3b0efc1de86048af31c7c118812f171a1acc02b81cf076e046c4508aca871308140828523071111ee0e7822687130474138c30f062a139208ec2dd023a020403d848d02e6294452e8a9105f617a4138867913b90476076865b0cbe1974319869303ca079c1a0863d115a246a000c75f03a2031c10281050ea61d543ad82dd1582075c2ce8407085a04743ac88870a4615e40de81c3039600043b283890a661d9c1e788d904da11ea1c4c2290a0600f41c44001880e299c06e8ac105ba0a5c27584d103d20d1c000869b0ba203242f489de8b3b10dc3b0834b09122f2440c88ee823b1d4c06b871503a21d6c3aa811b023a2b040eb8a6705ba031c1028105080e10b40978759110e148c2bc81bd039616743b287470ece0f3c23d88ad06bd1d1e09989390a66089c57082910fca302a2cec0dd09d622a22bcc52312050746032877900ca1b5406b871703a21d420e4c115023608bc56540c7839220342e981c9020a1f7c3d880650efa1d1c3ca87f50af2202406382cf01ae03643948a670f3e03743ff887f0f9915e616e851b0b3a15e23e1c489161d07263e1841503910f3624482dd14ba17242e385e90bd60acc412840d0c0a12dc12784ef06fb271c2bd837d0d860f3432a47c380ca07243e1874d0f062e2c39783fb020a1ef43b4812f0462299c5608757017a076c00e86568f87174c0e441a98ae206a23dac6050c0615d45048a808f5b0fc41fa80ec8d47155c3d3466183b62e421b3c6d503a308cc117812b17722e220e4c1d1110207443c880650e6e1db43c3878d018e04140e482e505c614941b38661090e17ec351477b83c626d2351c297038e032406c8949080217441928a4286cf14943c3878d08aa1144158c1c7019203641ff8a4309c907263c880650eda041429281c9090612243c9877b0f2e0ac43f1878a839314943c887870f1a180c45285c50bd20acc15a81c903be076c1b380e701d218fc4ee866086cf229415a80dd16da1e5c3c9887f0d45074603281d102f60d9c39f87390e6a1d0c16e845705f6217458884b9091a0f1433bc247049615de53082b2878b02a40438a8b0ced0d9e0e880d7016507460638367078a1c4c39282dd020a2564533872b01ba07441a5887f0f6a1c9a28ec4d10a1a121c43d8321064a1eb430089a70aee14723d6c5e90bee2e1a3bdc4d10a22078c5e680dd08320ce427a46e7866e00c41b741c98392231a34cc20f00420132158c343083e037415843c586ce0b7403286e70d321cfc39c87430e8a122441c88ef14ba17a42f58955078a1814127845513ba0df43bd8a908f3f0a5c16e8a6701ba03a409188f302d2099c17d46998dce0d9c082869905ba2f2c3eb87f30912209456f88910f8630344d4469986ce1b9c082879f0d311e8612782b28f3f0b74082834b0f5a1ed43d088008dcf1e7c373874c8f3f257c373c367080e019416782dd018e04143d086e70f3e0d0c15880dd10fd0ac615882b503ae17244b5479f8eca299c097823101ba1b2c02c81248dcf0d9c37381050d3314943f186988dcf0b7408287a914ce255409781db0ebe))) (q (q (ReplayFast.packedGroup 6 0x66411888190f06229c402812f0eae015c0e7806f0066052c18d88b6914f0664215812f0eae015c53380dd02412066165881911fe204a40cc513115210ac21a88050fa60cec1e644958a2a1fac3de84950f0617ee53382f910322b4224ac7eb0a2a1c3c3de879f09520b2c17b82f904da09940b48495100a15e43318153029e229a24ac42b01f2048a06ac79f095215c430282f705f2054c136826501a9102e4d38605079a17242f582b50816125228ac70f0fd61ef43cf82ed05ba0b7c170878311e20b2c40288ff1026144c04b88bd0ed20f0417788a90a2a10d43e940978ae217142fd84f3012e1b6a45ec5130ae20fc417082df0f3e12a406c80c901ae22f413689e70f7e18d426c85d0917b22f417e48df8dea23c43b048d98e9a231c3cf4667984a061c0ec86350ccd231e3f587bd144e0344397870f117706643b48233117522f641485a4917720e423988ec916f113c47b484184622102454c231033204a402b812f0ead15e617b82f904da09942bc41eb8cde07aa450c0170022264a44fc4710ac617ca440c56313c9219602880b890a3054c331416f82de28aa420c14b025e01bc00d483d861e0c5427048398266288240cc14f00c9203e1348a3f16320bf417086628fbf14dc13e8b2301351a0e1a487de8ce3016c09440bf89a20cec1f882a90ba202fc4ea8b390532197c33881ea8bef17142fb8682817f0fc415486830ba224fc24980be8eff24cc3bf4669886a19a4091812901ea2d4a400c54f11711ffe19284008fcb02a43f1c0a106b917de2fb84f08fbf14dc432431186220c5427847cd87e22b4a28ac33b0ae2145455485a50b4613c41cc83d309ae217a3e0ca69071e04ea3cfc5f505da0fec0044795865a0ed23c2c35706be14641a0477d8aba17ca3a7c24d09e51d1e2b189ca8aab19ec16b451d88fa11a44e5400980121e4400080d10df112fe56a810e878b0f1c145883e856300f4113429b88aa0f2c25c40ef88fa11a4340400980121fec00480010103034438740098002002458d8708801300042aa800914de020438287d70302210417e825f01de2de40e3874304cf14743af40ef85ba06041538abb05320a6c06789e70c66028435c865b01de043a040c00101ae0344378800104ce02044bf426780021c04153829b01b2099c37980818dea12fc040426794de2afc51f863d16ee2f42004c00105aa0ac41338009078a1d0c3af822f0256218c141851d846204bc09986e30f56073c48043c581a2113c00086f50de602061188233025e04cc37e8681039e1e7a004c267000215543a3874f0a3a0b745608a67023a0f140c087050192002404043c58e8e28cc1e2408194660364040451d8002100c00082670aaa04ac28e87050e861d7c0c0822f0972218c1e48283026604ac1178863046208cc09787a70dc6158c11d883e8a3b00041bf80d1000204ac37984bf054a08c40648a330f62036437f86b702d206ac259809d0912147438389e70bfa21b434886350e160cf426a850d09e11ade097814b00de1bf228ec4890a3a1c1c436870a897f11f423482330d010dfe06886f484cf0b54000826705631bc4068872484cf00041bf84bf08060b745608a670b3a1554158870514ea099c06789108563155422a84510a4a0ac225fc7471466155420182dd1582299c08e80bd158e033c06c870488072e9c37b437f880600042aa820505a612fc0e385250d2616741bf869b8bd6121c30145558f52034437d437f80020dfc0e385250c6e0b5422e85550d560b84246863b0bd2180a31bc39b1231155629281c70d350dfe29281c70002113c22a8451126a18dc2a7855506fe0b8424681730b2e214430144bf800212fa201c74f1466100c35b474f8bd6121c4ad86028d6f000425f81c70a4a1adc3be84e509d2172c1cc84010e9d1df619283950e9f1c140c084b88d6f14940e3874700020814169869b8c6e15564c283c7013a15542f485430c021a4e1778a468aab18c442f86b704c20b7c52789ef0aa918de29281c709d2138c0128a430186032438244bf8dea03443af406580461ebc05e84be80030004032881a840f011c563406580022474032800101ae081c39845c180c20cb401944bf85ee0be44aa80a5048e18da103c76b046204bc36381cf046604cc5ac847d0f3d031e17e87f1097d01962e98065059e00043a7879d101e1e143f787c10ffa1a4c40a80c7040e170440389b70d35081e1038abf14e21df22e0c80f01ae1cc43b586ef0fde1f0429289350faa2e4c43f80f70b81031e000879d101e01943c287fd0fde1f040638807086e20941a5869b040e2afc3becad105b2265a34dc79d01ae1cc43c286930ed61fbc3e08105046204bc363801d0a4a071c064869b05de082c15781db0f4a24fa34dc1c7104a0a5c479826711791a4e3ce878512b2071c5b4894a818f000440787fd0fde1f0421689b880030004063880c8af305ac0e443cd8ae22a320e8c1cd03e6089a063c5d3000207443fa82570002031c3b18061025e08c43b881cf00de08cc019832d078704cc46b41d180ca00043be87f50f2a0b743ef80c7020a1ebc56081d105aa1ca43b1812f04621dc402b81cf00de00cc19983ab08fa26ac1bf41d185ee0be412380a5029e035606b8662800300040e8879a80030744000806501aa000403281d1079a1e0c53380dd0785) (ReplayFast.packedGroup 6 0x19960c3866301ae240c33486210cc919a6396876703322102332cb850be6157c4e681330e2912560c380bf047b198c386823d06c32c74378423d8c4208f4099855d0d0211d45c240bf8ff60b743c185d5092a1c3c33183610e1e198c05f844f0fa6231c190874d11ee23c440246638baa17d417680010f3e1c1205fc0bf0e1e1fec16e87830baa12541b0c367118e1d3205fc2ed017e1da438783c1033208c40a5812f144902fe16e87830baa02fc38287d70f521f242fb81ff0e860b2c47888ff0fe61fdc268836083ff071c51381fe817f1c3c2fb87d3118e1d3416588f111fe201405f88128c83071c44a45f78a1a149429187cf15ea1cf21b0c33b06c21a521ebc4b704720f5a2bbc48914f9131e3b28231098d141626b84f0801300ac004445b83ae2cba1dbc031062d0d9e21a82cb00c223c447f868286c317f427843598abe08f2103c04b03862e7205fc33b005617dc05f40438086081a18ac2a706362ba2138c23302661a020c3c0d100f9054e0fc82c482030c3c18a851f09c903562ea881880fb175403e409796a60daa03ec51f0b2e20642bb879f08ea1a4c0cc8367012e040425483fb0b3a01f41368265052e1ebc56080dd03ae03540a9812f04620edc186827102ae03a430186050d9e17142b485710b36138436583210a0a1aca0a9c1d70f5e054c0ab80e90c0618143b085c50ad215c42cd87650a0a221c27041538eaa1ebc14b859d04e10356399812f04622ec4362407d8b2e025c3cf84a901ae0d9c2bb859d05f60c4406a807d0aea061c30085a30b4a199433585e90bd60e6432786a108b628ba06ac597012e1e7c25480d710320354080815306ce0c442ce869303320fec1768829184a16942b487af158203740eb836106b204bc11883b70632141c36543b78332015c0e78893076d0d663b284f90a0e141419c8759110e0d621b0c749059e13fc283853f06c2048a2bbc51f06ce1e7c2cb809701ae040456087af052e12a42bb826d04ca075c389871b0e4209c40ab80e90c06181439385c50ad215c42cd872b09c21414190871e8aef0d9c3cf8597012e035c08087131582075c38d872109520bec18889ed0aee12a40a9872b06221c844148c250b4a15a428384f906720d0c1ae871e84e3021c32a86510ce61ad432f82710f5a07b400281af036603b4491884a8aef01f42ba81870c02168c33285eb1445102e41485a686cf1e7c2cb881901aa035c38b86f7033211d43a8812f04620d9a188c14f1402172415a41018b2e035c04b852b02010b062ba81df0aed09c62b8840a81ab1e7c2cb8819012e1a4c06b82710596035428f831104da099448482c10c8211d43bf464195ea1caa188c79f0b2e206434980d704e2025c28f82fb059612a40a9866908ea1dfc160c2cb11fe1d920a9c59d0ae2269c2d285a3062218142f485eb0732029c0a9864081ab165c40c80d7012e1e7c3498271059612a42ce80d50cd211d43bf82f704ca09b417c82cb0eca07e435b86630582053c07c8a1d0ec103562cb80970b3a0352138c5970a3e09c235bc2f905ee029442846938b2e206406b80970d261ada484c57109a2269c1e686050bd217ac15284e313c2154c51e4065854a01922bcc2d50af108ee1c1823a920b03645d048f38a46267a288c5e50a21231629a88c4874b0e8c1d285f2818f0b5406348ed8bce23ca11dc08b04750df61df837c8a43282c2904829877220a20d4c5dd03510f362ee83cc91bf0c54521477b80162fa22dec5bd17e11446288877a91bb177c5e448db8bce26b246cc015184123162168914917b177446248ad805624823e6c5e30f9902ae02f80aa9077178c48447af80561eba2b0c02b12a90eb62af8560866b0eb419a466784b220ea138c0d71032025c3cf86b70cce040438984750462304c3914101838e09c40804667812e035c3998755020309a417d859d0f3e12a40e38aaf124a22b406c80c90cce28042e285eb09ca27f419081008d6f1e7c37886f308ea09a417d81690dea08c435b480f8a561bca051c05b0445025e40c82dd01ae025c051436797621cea051c7170dee0d9c3a840978146035c40c851f0f3e203c48186930596261433487230d260b2c47f88df0eca0fc4268809705421742334c2cb11fe261447887150e561c9c54d8669183d203e3cf8693059623c44c288ff120622f4391875b0ec21d943aa880e917b1c6c390872b0e4e203e04b88bc8d271bc4097813302561bd4117823104661bf4340800b039e158c04d828311b9028e06b88190f3e203c48180a30de6236438940a38a3e0bbc17688db11da027417781c7124a2abc05181d70b4a17f434982c501ba00dc07c80f501e2044c50e809b182e3012476c79f12060bbc50982e105be23b4326490388ea11c423088ef8e2a08cc4de48ed85de284c0e38aaf03ae23b447782c5006e1c8a477c1d714261d544fe82c501ba03e43b0848f143923b638d89fd087e0b1407a80f10275236e16988b7857a075c557480f8f3e206406b851f05c20b7c254880f095222dc389847511b304bc39982310d8a002c39148b784d2284c17e8c251249203e17687010de21bcc1698985057a04ac12c809b013a203a454c52b041d03f601b80fd0135229e136817705f919a6165822f0cd1206606884948a2b236c15a4495902e23643cf82ed0e1e145424a87690782)) (q (ReplayFast.packedGroup 6 0x1dc438e86d50dc600e401a86df052a08140a287af0ac20bec123825f044608ac0de850901b203244498391023a2944419414583fe191c0b4847b0bb6005400580130ee21c7400086d50dc6024416c86cb0dd605143a483918a3e0054009800b0daa1b8c3b880d9053607fc01d86d90dbe27c448d80c911261b7425c84b3085a0f5455e86e4852b07fc323816908f6176c00a800b00261dc40008093012202243658295002a002c09981d3046624041c846cb8f3e1854365846910ed191e36986d1029601d409986468da311a423e864784660e422aac00b0026005436485550dca07fc01d842d0dba0054009800b0daa1b8c36c86df0ee2191c16689b70da1191e0ff8197131515560ff800b002600543648197006a00dc2aa811f059a074a2aac6d308f61b5401d8407086e0d2c0058013002a0bb437181ff020a03643fb86d10a4a252c0e380c90aaa11ec36c86470c6a076c105820d014201323fbc039006a219a233c467029601d43e7c1330721119e2338479072107fe00a81fe897f05fc25f403b802a00ec0ffc1ff0126024404480d10f2f1b54431403b806a00dc09080150026002c36a86e30ee200ec01a803702d21e5c25984b909060f2420c86e511ee0c6c1b583210db91e5e0b4847b002a004c00586d50dc61dc42ed844f08ae115422886c90dda065c38e800107fe0054009800b0dc60364064803b006a1b7c3a485bd1236142419b86dc8e930364064847b002a002c00982a503860be453886bf05b223843cf80990dd51cae166894b0da11b562e986ec88f7263c36a4385802a002c00982e1847a1b8a029c05308f507be409872b070a20244d582e10f2e069431288cf0e9207bc26785f30792174c2a787f70a4a257c3e7888f1022243650d85a683df0e14404846d08ea07ba395c9ab070a202421a84310f9e1fdc48687490e56204c4af8475171d257e40985f30a9e071c479472b870a2024170872b0f2d24361708797070a202439588cf93560b843cb82cd070a20240d2897d0615205616683068ecb257c17e42e19026174c3fb8765070a202440a881105c22e3a40ac5d31356041405988150b2e0e14404861712651cae3128812898f1864307447785920c0c12f827701ea047c48682ba88cb1d741178bea870b204c263838508fa11dc0f74385898e1cac09e8385119e11944dc4385898e12a42e983848e57131c3958469119e08cc3b2492787aa09ac2d3470b80b62f5a263c4c713251ba60cb82cd00c210b409444c781a21c2c4cb872b0dd21d9426389269373035c3fb49b58c3224ca490c63d136a217a0b6c3cf160e1f0c2448459096e28e40b68aa71242169208acbeb022a21d2116c061059a08b24dac89513e126ce25785a49363225434e497788ae25da4d6c29303360c224d5c70b1026174c59549a9859a0c124cfc61d11a22f5a4cbc0d713272e943fb44c78eca01bc26346498c921b0a160c2e305812616226860e92fb0a043b2497782da12ca11ec0d10479028e16581f101462f5a4b8c6250be525ae163869e92c70f44258495f85ee082c1088151049a30924adc5310b0216ca195c47906562c7a24cc02b082e1264250800084c7098c135865081e703cc20e4747856e0acc0aa80ec8db71d1c3a945738bbe1b6a27bc57303c213da023c04704d6083a022c04515911d1e2ad874692ab06f4435822c927317e42e8493590820594307479d80121e72499c5930c19166e24484128a0b15ac28245678b36216a1c7c383071e159a495c3f10f4a123c34e88370d22039c19f84108f4b0fc450e840d01ce1e92491c40f081a03a44ec484f8ae2145c0f1884e924317fc3028249150123660f888d89237148c06480d9112625da48cc5331255245e0fb8bda922b0bc44b4491182ae1eba487c5d90676146427a489d82a22272485c39b09c124261df8b7f0af9240e24186b88acb01bc01989630ac9238e06e88c78906104a45dc90f152122560e58ae69127115422883ff0b79096e12d861284fb09f414280130016005435f4861943e27342ab876690a3014c0e780329097091c17b48419666026a41fc3e711c5206602f836c8fcb120c3e647ad92de13ca3cfc61513a51dfe306861709491b2e2cb86150c1e183424184a10b0612cc4e68b0a8d2704ac117809b02660eb413c83e10d251ade1ea84b88d6b16944b884b68b27153412d859288e71cbc239880c8d2708ec41f4683877a19a2335c133002119a61dd8a870fb519962ec8a868c03113443045fb8c2622bc43045f78a9a29a22dec8df09c912560058a29170502fe11887508167198c11e870501661c940cc80bf08ea0d663af8231029604bc56b40bf847a1fea059c23d0e0a02fc33180b305aa1fec3a187a90fae17543af85790ff212541ac85fb0ef11256284852315da0f8c3e443598e860b2c3eb87a90af2175417b82f902ee05ac41982470496180430285bd11fe1fda059c23d01650b863108358847b08f433282e086cf0a94479423d85c2061c11e42e181ae1c3c33188bb0e5d07fe009800b0df902fe33184a9017e125438281ff11621c943af812b045e24cc43141ff892a0b743bc87050f521f5c16f82e10cc619a43fc81ff06ce02cc3a141ff85aa1ea43eb87050bee1f240ff8743059623c40e488ff0fe605dc3fb82fd06761f92334c2d5114e072224ac0bf092a) (ReplayFast.packedGroup 6 0x64e0c9815e88c7118c0af446188c2057a22fc45f02bd06960d2815e8847108c0af442b8856057a21ac43502bd1306260815e87d30fa40af44c38986057a1f2c3e502bd0f8e1f1815e897b12f40af449f893e057a24dc49b02bd127624e815e87bf0f7c0af446b88d6057a238c47102bd0f661ec815e8c37186c0af446f88de057a0ccc19902bd06760ce815e88eb11d40af44bb8976057a310c62702bd10c6218815e88db11b40af461f8c42057a30bc61702bd10be30f815e833f067c0af44298c4a057a1dec42f02bd0d3e1c888ca800318543108000866f09a45b342c38032005c008868482eb00ac2ce87c5058605d4219842d069d0b0e2ce87c500560b0c0af84290f1a28443808061001200041df83b90ee214cc3f3851f0b421d6c2a78349077a282c0bd87210ba62e0c3eb8337068619a23b8c3bf0772097c5b384fd8a661f9a214c59d0f8a002421481758e020b0c0af83bd077212c4505844f02d205d4390875b045e2064034814a88530d241dd87e70a3e284c12f887f0eb607dc3fb88968777188c14789a8858700242ce87c506920ef41dd802b085213f43c682c313fe1dd42e381f9081a1e743ed44fd8c4a1ca43b884fd0c4a00dc3ad44fd89fa08bc3ad487d8ba602ca3cec343012510a62ce87c50ba61f5c3f78009077a00ac21486688ee321f43ad466387760ee429186628d07174c3eb466386aa174c331459d8d0616743eb468387760ee429189a08cc70c843eb459d8ba61faa1a7c6830fad0026268802b0a1a0022198c28f10fd0b0e16e859c80130eec1df84f0800300043cd85d30f3900061a78001001208fe0658730801300041a780090ba6297a000c663005600041a780d10ff604f43b48231025e1bbc0378133058601dc5108bb1066205740d580b1016e00cc11f877085870b0c331c34f01a224742e98008869f00ac000870f0e22174c33141d590f607541a789d6917f15a4288489f850609d404d48018fee07d447288748c8f20fc400864691370b2c4474065852e00ac56880650569223e07882be8ce314dc59241a1834219c2283c1a10a0d220e5b2809a90ff0b344974879860a063c3814877868603ca406c0890c151fd613282d905f51f1e1c2814e8ec7109427f4729858e15d6182830704f61f1a1e1c7f7024d095e1718575126215820afcbab0fea203412b80d70e52057c3fa80d70e521d8c406855b0ac60f0a0afc5f308d211f446b82330ec503fe07f815f061121be164830690db113c5b1485b8612162412f885a88b70af422d86cc90cf0b34431c7cf10ab03d415d48478606210609587ce8e130b2c3664257901a1fd406887090be21d8c39182568ef71dec0a2c0f5013501960a28064905b032406c88de903f078c14b802b056e25640aa885b176a09240508bd488ef0c1c182818f04ed002e005847688cb002c23241158016045240cc00b1135204e00589349023002c5f043b780160eda349c00b0d25202600588408fbf002c3ef43c580160f12391c00b0e451fde0058bea8fc3002c5f247dd801622fa3e7c00b0fc11f1e00587dc8f47002c3e3479780161e8a283c00b0a0d0e2e005838a84ef002c13b431780160c5a3c7c00b10f10e36005838c8703002c1c0475d80161d7213cc00b04f11c0e00587028d53002c35444fd801613f21e3c00b078d026e005809a84ab0954100477186622e523a4c76d166e1c5a395c48d140212ca170c5d305c11bbe06886e30ba61d5a376c53707ce2062280c3850a011bae423841c8c23162c30844eb89d626d22c9c4eb0b2507be4ad81ee8dcb220c0f746df923207ba36ec91703dd0ae627582b88db313ac49946d796aa07ba36acaff03dd1b4e46481ee82a7054c0f746d1969207ba366c8ff03dd07460e881ee8d9713ac5ad4429885207ba323c94f03dd164656781ee8b1b2cec0f7458992ce07ba2c3cb4f03dd160646281ee89f313e40f7441f883e07ba2aac86d03dd14f648981ee8a732b8c0f7453595c207ba299caf103dd14c64f481ee8a0f1e3c0f74503947607ba280c85503dd13fe43f81ee83ef07dc0f744fb89f607ba0f9c1f303dd07f60fe81ee86870d0c0f7447b8b1207ba233c59103dd0e9e2c681ee872316040f741f983f207ba1c2c53303dd0d2629a81ee868f13ac29e42958a6207ba101c4eb040507fe28381ee829f14040f7411d89fe07ba049c50303dd0246275881e8113161c0f7403989d60d2201ac4eb0a7100562758346802720b40f7400b806a00e40448091002a002c00986ed0d7e024c30b889f0f9d024e04986ee812300d404886ef0dda024e2e983848123022401c80150016004c37684750c2e2d5c35f4089802a002c00986c90112024c04880d70f2d00d601c80150016004c36b8035029e1b2201ac0930122022401a8796806f0c24183828105a100d6068813d0072254436b86cd023a1b9436e80350dae00e41b383210a9e23dc376844f12e100d636b847b007200d400a800b006e004c0a786c9033e07fc37180d10d9a1cac08f41ff8da6005401c800b00261b5c0a786c9033e08cc233414f812602440448035006e035c06588630d9a10c44374145829e0be208ec035006e10ac437411b81a20fec059403b874e0fb201cc0150026002c36a86e301ae1bb42aa80150016004c36486d3007607fc323811b02d211ec00a800b0026))))) (q (q (q (ReplayFast.packedGroup 6 0x29ec0a740218bb6101c1898049112215dc17182e505ba12240108027030a09ac1ea82af0b4a12c42d38a1d081e150c1cf83f70c761aac0d840278912101c189802713b21dd449b8a73038b15b455389c702db08e425884590fcd009e2448407062605b43f38a90804319cc24485db080e0c4c02488910aee0b8c010818515aa0abc0ed8a1d081e104c2e383f914b2071434786bb067e15ec51c896316860dd417380270c7d07160e28632836312c425b817908b9008624482ab080e0c4c17182e505ba1a1431e86750d321a84207840d01ce0abc1398021041e18cc1a981b1096212dc2e887e708b2202a350c5cd07f22dda34cc2e505c618f433a864305ba27642cd82af04e61a62339c57705c60b9416e86a10c7a19d4503857705c60b9424485db0d42101c1898891055e103c20983f90ce62762350c48912262f7a339c57705c60b9416e80430422244c25fc63d14590126448857705c60b9416e8489080e176c07183130556103c20984bf056e171c1fc83f70672276431e81d714b219d42b4814f0a1219cc024875b122a008c46246738912038c2ed8413067215dc15582b703ae224420785c714b215a40a7850905c60b9425f80870d8219cc4ec83f70b96101c18982dd03da06bc42987c3154e0e7c3eb86a090a71424429857a912315dc24485db1122038c155840f08260adc2e384ef14b122462bb84890bb6224446ec1e30a36229442c82ab8b9e0aac207485990b20ada452c4890b9613b42064859978a2162448c89107e215dc24485db143a237415582af09da143442c4847859a065c42344ed8b8a13b452c45738aee12242b948918aee0b7424488910ae715cc28982af0351224649485d30e0a1e441dd87f89047018421981288aef15dc24484070bb60c4c41188910c0a229407480e70b8e17ac2f48569056610340eb824f067213bc0a7837d0a1212c448b863d010e1dd440586430ce60e6c1af80430096000c0f649178912176c44885eb080e0c4c30285e9104603a445282b3049e171c20684ef06fa12c425b81d70ad20ce40a78509122e2b540bc835f073618ec355832108b9246605384b0922f01ec24484070626224430289130b8e17ac2f4840d06fa0cfc258868f0d22194c35e839f0b4e15ea48ac3cf161e2a9c1cd835e830b12240c2891389121ae2484c2dd00c9064e16384290c56064c3e783048d6318ec35846318c62190a47fc265154523b616386cc917f0a5c5da8961056d22ae1f18199086a133a303c0010c49166619d84d106421f3449f883b09e2143c303835502ae093c455859912110e861b883a106dd1ff63fe877902df22fc306403f84d600fc108408f912a05bc04785cc91cb146453c48e1833a026a406c49b1019237e23084710f4d235e24485dc919f127c30748cb84f216da464c193034e026a351c55d0d4508de5c28481046e2062462c27304210cde29b833691631274307489380be089a440c22f0f56026c05b80b1047600cc1d5824290ff118423884fc90f3113425342c38c42069c0c982c28d130ca434485de90ef156c440404186760f3c54e8411082601041fc848b0c6a1732004c009136101960048064905b0024416481f8012207a0b6c00902d921be00489208ecb00243b2485f801224aa131c00904c5213600489f88ee300243b848378012224a419c009106d16f600485bc8af300242bc40438012010a0b7c00902dd072600481c89063002441940c78012031a405c009150120060048a268fdf002446f47eb801223b23f3c00912d11f6e004880a8faf002441847c580122cd23d2c00913b91e360048a828eb70024563473f80122ae2174c00905d11c86004884c8d4300244ed469d8012279a342c009142d1a0e004885e8cc700244fe4631801218c231dc0090c75194e00486528cab0024350465180121952326c0090ca1192e004864c810f0024043463d8012192a2efc0090d391736004863c85d7002417543df87be133a03fc42900fd16e621485f289fb272c00b801900220b821dfc5df10dd0ab62e682ad09e90ee61f2836a86f312742158416801300243f5437786862b6a03fc4710be50026004807e866f0f8c2dd407f80fe198c3e241758baa17fa03fc07f0f1a1a0c1fd80d1016601fc3c681750e7e1fbc1df83b9066e13f21b9c49d130d020e1b8836f0742004203fc68300fe10a45198457089e1c843ad812f04620f1c5bd868480ff01fc3f3808316c61d6a161c09b0e0611ec2dc4085886a06942674083852a113c519847107c611841a782c280ff05d439f868306f20ddc1b98085010601fc1df83b90a5616842a785f3089e28cc23a80d714811a562f387a48bbb177434a47758bce248a3b8c151122916762ce891a8623054418847018b3a26da160c5e1058119a616688008bbf0b2443c452d8bc62b4a27bc51709ed011e29680468b37177c2cd43318a6e0cc20d0c2cd034118b621688768c570b1c18346118c3a1842314c4331349189e23688b08003188c00044a9895218a221bc4a9086d10f6254843c887312a421c41ab895206aa240c4a9090111fe254847e8c4b12a431544cd895218b21f5c4a907d50fbe25483ee894f12a425344a5895212920afc4cd02bd132e265815e899313240af44c5898a057a267c4cf02bd068e0d1815e834f069c0af418d831a057a0c8c19102bd) (q (ReplayFast.packedGroup 6 0xb2c018802d06560b9c07a80f90f9e026c01c87bb11a2130c21b86ed06a10a4e0db821911da0b2c4788375069a073c19580dd01ea1f3c11581d70ec20a4c3ac41b784320b2c0db886311110d3610c834d0426219a1a6c375059608ac0eb834d11da23c436786b305260374195437591da23c401c834d10e61fdc165843311862c043c787cf11110d5e10c821715e50cfe165833e86a300e401881cf0ebe10cc314835103420dac1d183ee86a306942188128869b03c4195433f90ea0f0a195c2cb10ea1fdc08f421584320b2c10a82ba8627018421a812685270cec28c85d71495086608a829303ea1fdc1658313024e08641814313852607d43fb82cb01ea1f3c18142e78fee0b2c0d0814502450a4e16588670525045608a828d17ad045608a827a844b08945978802844b12240d482250ff10aae36786b311ae1b1a149c669060509ee1658302834710fc41941918346064404d4239889e2bea112c0d70e5907de1f2809a82db0f940af401b902e1d9c0b6872d0462174c3fc80d10e1a04bc00d813304660044038822f102105b606b816c83e707cc3ce41c581ba22b20c2c3bd07c6133a03fc0470de203440a7407d886a260a023c71b004e011c389807d00fe1c641e0890880ff069444b871480fb011c3898105004e01f4396800100fe06941668b7c80ff21f438c407d96de011c3898105004e01f438c81a508522052023c297020a1c6c0138047029e1cbc0c287af01d20714396807d0e3203643f5826b00fd07160c2856103b62564397814f07f604140e281f701661c620fbcb630e2907161f8871b004e176c227847108c210044de80d90a820c84192885e830b1cbc023802705ba1c640d284290612097c03f872d05121c5203fc4290a56168c2a785f300fe1184477414f911a1c92023c2970bb6011c28d81e3108a134442c4047840a0a5c38d80270bb61ecc292894b008e223439283f101b21cbc214814f038a061431b87fe838b076c26a8939056506162ed808710bd053e2f48a54810f0c844798b0d11ed011e082871910fa0f02013c047004215dc16e879b0526041414b85db0f7a0b8c172848902d2065c3fb84b3047212dc397845305ce06f4043881704fe053c01388a50e9a0b3433887d30676243c157859a829f205c0de8b9904fe0b341c281f70449021e24483d5038a202c52c4047804215dc16e879b05260a5c24485f5010e011c39782e7029e165c2548307059a2e620a7c817029e2e62043c0210aee0b743cd82ab0525011e0c28293091215dc16e82e505c6176c082813d04f6113c0a580210f360fec3de8407010e027418983450fa6011c0eb82af081e171c52c856903fd011e2fa804686270cac3148a6b00f1021e24482dd05ca0b8c13d8685010e1f9c32786c104721174405837b07ee29643ba8a910af509ee1a987e70965061614982970bb600842bb82e305ca0b74244879b0ff6035c50e872f055e065c18981b107e20cfc24486650f7a17d422a845104f61a0c023c047102e053c3a6852f0309011e2cb8047095220543a6433f8bd2295452c427b84f60cfc52c868f0bd2194a189c293004215dc16e879b0ff6035c3978197055715cc01388170e9a053e166814e84f717e413d42938bb60084244870f01c622b4207841303ae171c19c8a590ad213bc0ff427b8ba213b42a2833f04e71a442ef41798cca23dc1a684b0829f0a3c181404984f61fda013c5770912176c46e40218aee0b7424485db009200841558027029e05e439b874b0c460d44173871311d2065c2e9830902660a4c11b89f682f315dc16e8891004e17d40bc8799070a181c3cc87530abe08cc44285d30be60e94225851d090105e6244857705ba224402480210bb6009c0a782e309120eec0bc816d03630d4c1f8840112da1dd20bcc3bb108e1cb422b816d8ba61fe20a7c6f90de605b438640278bb6053c02488910aee0b8c17282dd0912101c2fa8597004e0274489835307aa113c2d284b70b4e15a40b481790a9e09cc18981b10de2206412c84f8862715dc16e84890bb6053c17282e311220124013835307aa244c2d3839f0b4a17e415580210ba61d0c1f88a1d08a203642e880e70fdd09ce31285f283630b34181889710821c520a7c5770092008416e814f0bb6122420383130a1222440d8835704e60dd428f8523133225521bac4890aee0b740a78049004206c41ab83bb0a3e0dd41a58bc286eb06f428487d110d608b21abc73706a2147c3a543518c4621c4144822f056f1fdc1844273859a148c0e581c30d2a2d120d8c6f90de605b428f870c82db188c147830902d21bd443684b2829f0124448857705c60b9416e8489080e176c189814f14b217142e385eb0bd210340b683530a460cfc347837d0ca505b64ec880b06a205b20a7c489112214242ed85770bf20b9417182ab0ad2053c15b82730a3e122420383130a1215ec35e86bb0d861a44327865106ea11640d884090a6106c61a98ad5150e24dc1ab839b036111661a9833f150e103449b81b10b960df61cf839b09cd0dd636186510d7a1a441be83d115310d4e48c84b284e715dc2ed84890556012417182e505ba09cc25984b1014e0b9c3f342738aee0b7417185db091215b42fc82ab0a8a17441f8889106ea09cc173c6e1054d09ce173820f8cfe0b5c15340218a4a00820a7c1d7055e) (ReplayFast.packedGroup 6 0xe6c325882505b60dd43b082b3056a1e942c080e503ce18fa1cdc2970ca614841f98451088a032448285d103660daa179c29b07260544035854f0012147c45987cb030e027c3a885db0eaa168c14b80d906fa0e74325865105e61a5c361839b0afd0e7616c87a086fb05cc16d82fa85e7093c14b865308a20dd4482865105e50a6e004859700d60e3c4e0854b00d505463e5806b0012061c3b585970c2e0e3c0a8897b1381054603587cb06fe11c41d980d70e2a06640a5406b8f9600240c3876b00d6185c06b85f308ea1c52035c09f0ea20a5c0a880090f960dfc2ed87550a3e0364035882502e60b6c1ba8761053615843d78451085a037407284ff083a079c19c8505106501ae00487cb030e1dac04f87510bb6147c1c180d902a20d2c3aa806b06fa192c32886970736079c5cf439b89a222b427a833d01cf039c1b5406b80121f2c0c3876b013e1d4428f838301b21d54035856105b203241b5406b80121f2c0c3876b0a3e0e0c064806a870709b40c183d50d6901ae3e5806b08a2115404f875101b2002428f81510eaa0e0c43785690fea09944d9406b8f96035c06c871502a200240c3876b06fe03241ab8383074e119c4088133138204ac035809a8707027c3a8875503ae1d6c36b873286fb209c0f482d917450dd6528837385b60ad21b5c297115a15840aa864b0b9a18cc44a81b486af060c35b415182a21d62179c6c303ce15fa13dc2f505e601920a8c7cb001214a40c3876b0642054427085cb0802113c2f9861708aa114441641518012154c2a887cb0642061c3b5875501b203240a885f30c2e16740e1863f10661e9451b41518642032422784010f620fcc44a884c80131f2c1bf80d107f61d543b380b30ed6185413d8759110e148c06b80d901921c541ab87010b3a1ccc0e186330c8a0d6c19c836b0a9e17cc409844f08d211f404e84011382012c1f9854102a200221b5c50f0dbd09ee1a5809f0ea21d9c3e583fb01a202cc3b5861501ae1c5406c836b0be6204c234847d07ce27042c388cd0a1a14dc13d873286d71f2c06b8715026621821b2c2d50af2229c5f182db03910d5e23a81990be6218424d82150b56182a0d8c4af095a06c405e80ec86a30704506433f894e105a11ac197013e1d443ac80270ec210b409082350eb10cae0b28878846b0164097812b0d7e08d45a94127832e027c3a882cd00c2049c2168761004e222c3b54315849a07b2106c01f0046083214fc29f1765094e1fe85d08153168c05485a083e30a7c4d7409f83e2094c04f82c906fd0b9e214876884b710d402e812884a7094c12ccb5d03e1094e3b4809f04a6096418188410e66097c00088b70ecd09663cb82590579094e182830704a61e5a0a8c39d07320d7a054c0a90fad044e30e86111192132a053c61d1301027e053875305521d540e38525062a28642ca8aaf022619043f682a7163200940a8809f0f7e093434e82ea8227029c3a9831514322abc0eb876905ce1bd45fd812b0ba61d7c059876b057a0b1409980dd01f2044c3b08a1d0906184c12d854d013601ac4e0431583e20b9c3a983fb01ae02cc38a876b0ece1da4099800110c218342f98583001e24ea173c0d103e1029e05382df86fe07c63af81eb8ba61da2053c7330e120b9c399832b0eb201840098407059604143a982a90a1a00e419f876b01660fec21981f1062a14dc3b38b2f0ae20d340de81c30446097c17e82f716ce029c16f81eb0d390d361538aeb0a76267218ac22906de06f418a41f180c20b2c4348013080e00e40eb81f1165e1afc3b3853711850cfe3998013080e00e4268850d06561d6403082cb0056223c15e8bd7057e1a7c0eb80dd0d7e08743af8a1d09061eb2173c7330026101c16587530ed22fec09582e7057a04cc2fb877f0c250b9e3a98769020a0b9a195c73300260b2c3848a4510750b9e43e876a85570d240f941fb890e17ac0fd8b8106a61cac3f3420f8bbe19543df820e852313fc14884168527145c4b2429182ce129a13dc871103d0876219832f156a2ea210bc2850ce1085624d8461099504561a281fe81471bb401887de802723c460382cb111e1d8405182cb0e160edc18b80130446215444f40138ec21c2c00980a3059606dc0fc81150e4e204413a8129167e0d9401a41158ec20874385801303f204f4017c6010229004e051802f06360b2c14280130a1a13444ae84e081470b2c13d829110061d840518215042e073c2da86ce842b028c165889b042a1c2c3678727036e01bc42882748147073405142918ec21c242cb827b006a01841658bd70116236444d86cf00ce214213dc2cb17ae022c02d876111b22cfc44d86ce84eb0b2c3bd421d805a1e4c403810510fa201210ac2cb1776085210cc42b06e5085606b87f30ba620120dbc2750e8104562c986128147028c1488bd68223015c59e402d843200b410e82cb042a0444181402d859606dc46a811505960b9c016827b067e03c406e81b711da08640de832b0662267c15581cf05261d82195c11503420b2c094819704320cfc07882e7076e09ec4768039036e21543e7822b006a0dac1f7838302750b9e0dc8218852727845fa87d484f704541658213834a04a20dbc21903ea1fdc109402d85960d5c43987f7036e0a4c01686e301e20aec10c8213842609ea016c357052621cc3fb821911da))) (q (q (ReplayFast.packedGroup 6 0x155c2ae84e909c607043408327064a134c06481a2846f1be431185f306ce188c38280d70de203bc23e8469135a08da138c0a701221be2053c0a70e1a174c00482310e0a035c378812b025e09c437e8563092a147c17686f305a625fc1348a46814f0cac388861506561c4430685690c1e1b94176802b014e143426886ff09e6075c16282bd02ce0b4c13e88090a6e191c0de889286cf0d9c30b84290e220dfe19586f886cf174c58e86f1001204cc23a8b570be6158c34042f38ab60022145c61f06ce0bcc14588cd097a29221bec61f0be50d9e30f8367170a187c1b3837d0c1616a42f9437d8c3e0d9c24d877d0d010d9e23a86f108da035c382428b88c20d9a053c70f06fa1b9405386f90012157c307860d090615a416f833b0e0e1f74145837f0ba61bc442e870486ff174c03482430e0a06f44f0437d8dca183445885690e0e0d8619d82de814f029c1b0868113220dc65b1800886c315742e98b4d06c10d9e238868086b70a5429e433f8c66049a195c87d0e1d0c4e2b1800885e7187c16142e78f3e002216fc5d70f6908d61f182348587274c00442b38abe002214dc8cb001106a628b8571079e0f541e581f3053606a430285ff03c217142e385e9101613c4329823f14d90a6e28b8571079e0f541e58489091a1c8426b89cf14ca13da0adc48d05ca2944188815a852707d42dd429188c609ea042c3e301090a3600c8011002e0c62144c3970e0d0a062f2897284f709ec238847284f7288423a89bc82bf127c0af42598bae1a9a11fc48b0b7d08d60c8815e846708cc00442258bc60cec52d87cc80830cec5a085e31586038c0f381e9008107d61448008832710a418580ad85020022048c7290c460b1c15e81d7094623b40488193015a1f6411a85d3044902b616382bd03ea1ca43ec896b0f462654146899b060604ec3e080ad0716073c2f78242846b00b411f871084530fec11e859883fb108c20b418d831a12e20f9c48714fd07ae5a383d1031b110425b412782e6060c325411588a21002054c40107ea0fcc419409f84a21d3a03cc18d11c101ae56c804a80bb07f4281811480b30f4c2d3400980121d4c3b4805d00b21d640f5875f085208a4152859c80bb01643b481eb0ebe1d6411483670a9e17cc22782a50f6101663b480590ec2027c3a885d30ebe0174013806b013e1d4402c87610ba61d7c03c805d004e00243a984290be6153c054876706fe10d40d284cf07922432054c0590ec2027c3a8805d004e00243a984290ba61d7c1f180d1010a1bd203cc0590ec2027c3a8805d004e00243a984290a12147c292850d0ece1ccc1f1828f05860c22035c47516b9017600487530ed618642e9875f00b21d8404f87510452035c38a87890dea01742f9854f00d60e3c29982a5117101ae00487530c3218342a488e91381017600487530ba61d7c04f875100b21d843b5806b01ae1c5430c87890dea03641a5822908fa11a44e082a500ba207c3998ab710d600243a9859709d5017630c858880b30164212875f085a0dfa02cc76900b20962024c9a90092205202cc13305be02a40048753032e07cc02c82cd024e0c4a02cc0090ea6065c04f875106961ccc43888e90242270402e805900f2052c23a823510b61daa0f9c0090ea6027c3a880a901ba03dc0f982cd0e6623a44e0854b0be611d45b583430b120cfa0f9c0090ea6065c18340a980121d4c054876b0c321da2054c0090ea602a43b386230ed102a613d82b30bea0a4c2cb80a903e60d0c09c829083e70a4c0f98343013e1baa0f9c1f3068600243a985810c5a018416686bf076e0e841b88b4b07dd02a604f87510152144c14d40a985260814203834b0012027c3a8875505ca0b8c289857101522a6a159c293080e0d2c004809f0ea21d54284827b040a0d242b884d1104e0a6c54d82e501530cf405486910aa2154c4268a650bd627ca14dc5710bb6269c2e483cd056a2714302427b8e6617d4149809f0ea20a6c19582b308320ce413d42b3813e1d4406e884e85370a4c1a1832b082d0a4e00482e70ea509ee2ed829284531da4004875304521d9c311809f0ea2252c14d87328453027c3a8894b0e660acc14b81eb0ebe00243a985db0eaa165c28f82a7037a072c0e180d70192034431f86330e2a1bd434b86450cb6065c16688150852009c3b0874704f6075c3ac8887079e1e141ad803d068200d411442b38ed61da417982b30e650bce04f894b0ea10ace0f5875f00121d4c06b80d10e2a1bd40cb82cd11150a6e0f5875f10d6035c0688715156e1bd213dc1eb0ebe00243a980d701a21c5437486f4842710d410941f7889a07c60b284a482a3232426484cf093e07da072c59710d614dc2d9406b8a1a147c2998766801300243b440238a8e2952004c7cb02a201ac2a78009030e034428f88b301ca23cc287893d06420f3c011826904ca29341af85a10afe192402540e585360e4c0a8806b0a9e002428f88b3013e1d443e585db0eaa03941bd84d304f6168c1be85470ade07c4437427b8f96002428f806b0a9e0394526832713e21d540e18b9f001209a4399826501ca1d64035829b075605442a7851f11661f2c1bf809f0ea2176c347864b104a1d8419e85050b0103963ac806b05360eac1c981510a9e002428f88b30f96027c3a8837f0bb61d54179826904ca1ccc14b80d904f6) (ReplayFast.packedGroup 6 0x55c3968827052e036443e87310bae1c6c0b7871f005221ec1ff80c906d6079c482864b06e60dd43938617032210ac24e816c80530a94014416f89a21434413834b13c200d40de80c9044e075c1b541578e5e008438c80d110fa1cc4075802900020acc1428813107e1c7c15289e081471cbc28680210e32034443e87310de203ac2eb88f10596004c117823111362f5c01c85990d92022c01780a30e3d03ae01087190e5e034437880eb0e2e055c43e873100020acc40983870be6022c07888d282af03ac38b80210e320344378872f0e5a061c39886d9070e185c07c820e81d71c4c4ac85110ad2008438c851b00521cbc38d82dd05de0b6416d82f10e6203ac396860d0c2e055c13e86b482af1cbc010871905ba1cc401485110ad2183430b80eb0e5a0bc406886f108a2055c25988fb0e4e120c38f842d0351055e2428a1481d71854306402980421c6439783fb047a1cc401480eb0c2a055c0b7871282af008438c83fb047a1cc439780eb0c2a00a456881bd05660a142f98813048608cc225806d137903ae39680210e3200a40758a7117c602642e6871b0192225456840eb81d61cbc010871907f608f4398861702ae1b641598285066d055e28680210e320fec11e873101a21bc42eb871f002a16641bc872681d700a43d98ad08053008438c83fb047a1cc438b872f01a21bc438d80c902ae0364014834b04321c4c00982450c7218cc32f822500f60264075872d143a096e30a89ba848b0a64566422580421c6406886f10e2e1c6c064815701b200a41a582190e26004c203803907e2018416585d70cb608940b48173024e03ac1228a1d095612b447b831b023e03d404d86ed0e5a144c1328aa0844b0bf417c8249047e192a10cc0d10a362afc11286350c5e18cc3528643009a086412d81270c960be40ac83d684b709842d7421984d21fb445481e1024d00a6010871902ae036406487170e5e1c6c38f821900021cb404c83cf005208943f68907067d00a638f83cf0a32034437885d70e361c4c0098c1d00522a7449b8505063a18c402542198e3e055c38b80d10de2086454980130e2508960df8299054d086638f851902ae008438c83fb047a1cc406885d70e360fc460e852d044a24fc24582ac82af008438c83fb047a1cc438b872f01a21bc42eb871b0c2e096c389851b05621c7c00a82190e4e0fc460e81568563008438c872f07f608f43988617119e0344378843511621c9c01c83f105620f6404d8b5307ca0ee449684ce87b31cbc30b858f0c1e126c13d89bd07b2133a158c16903221fb4599872c84b7008438c83fb047a1c5c06886f105960ac421a806116a20644580825b01350ac606886f10e2e004c1f8872f0e62185c2eb871b0e3e307428681578a5a089449f8157055b136445a41a98a2215a428d85d7055a0b7430987308043008439740498c5e190c21f821510660f241f6831d06be0274025402180421cb4311804900421cb4311850d0e261ecc4f080d10de208341df87168043135c21486190e6215c438d80210a2206a438b84590de1008626b86190e6214342148b2f03ae165c176871b0e26024438b802103460d2c19089e1079e00d40de835f015a0ac226bc4d70e260126024895289af135c38b81c709cf14442b388b889af03443788209859211920d4c50d0bae15c459781a903e607845b3889904d608242a885530f1a227434144c7845e026a207cabd150e103c52889d88987141c0c744af923e206a252c233026604421b9c0e906e50f861f0847e83bb079c0ee8734894720bc387449791461bfa088c019022112564f884e909ca154c41b84d50151044600b80110dde1bf2004c111001106de0db8008842f085c004447790ee0022239c8810011119623b800888c7227c004405380a600220e8c1d100111166232800888af16440044037806e0022229cbb10011002e005800888832404004443791b20022212c6930011104e2b28008881b2e0c00443c5878a00221fec72300110eb61d6800887ef2d5c004423b847600221fac8f500110fbe59f8008879b1eac00443c78eee00221e1c897001109de13b800887831aa400443bd910a00221dbc3c70011019e033800884830904004406f80de0022118c231001101d603a800880e701cc004406d80da0022121c24300110ece2ac8008839b0734004428385060022142c28500110a1e1438008855b21145e680dd13860ab21cfc1a5031f1d74004406980d2002204ac2cd012a063c3f0422f845e0022127c24f04a215821cdc159122108360f1820c872f18b41a1806106920aac461878e839f073c004438f8eda004c39b433d87aa169405284b4865717a451a427d8ad6271a13cc849001109c613c8008841b071c106881e84df125c25b425d88d62882107c593040722bc0f88612834713442b885e11536209c0f9833d0d2e1a4433c884d0b42168c1ea826e81df0af4306825d0376080a053c0a70df202444bf80a70df2174c38281a30e22186430684c70a9a113434080090ac603bc4a041a38012029c2e981a30e1a1c1406c8367101e1bcc37d87011406198c4f8820f046e027406b83c70de108de322804d0c962efc492420f891a28244bb820e81df029c37c84c70be603bc2c4858f05721e5c162830902ce09da0d1c5d3014e09c44bf86f30a4a1c1437d82370a9e)) (q (ReplayFast.packedGroup 6 0x2cc0c082fb097212dc22785fd0b4a006c00082c281f7061c3a187fb05da021400d85a70b4a153c2b48571046208cc43f822f033e0b743bc845b03f2054c27c81ff023a03f407d8319043e08840338242833f1ea42bc82fb004205a41ac4199872a0e6427441878bea02cc08282050ff61ea417682d3038e200401081990c0e061c134801b15ba0b0a0c3c525041629d40eb81868333021400d8269124a2abc0eb8187021a0bea0c3c2dd057a1de20b7c61b010d05b624e808682bf118c206415d88660e5a0abc75b041505460978020829f052c01041138c4607d415980ef045e026c0ae830881df0f9c5f740eb88d20082066c075004102ae0998020810b187c04284610585021630f80ab010a021c06684fd10fe1df2066c085010e187c2ab85d3019a03ac30f8475058503363c880b30196189c2f940ab8156187c2ab85f303ea0c2446484c10b0902ae1b8827b01ae025e23688de811b069441a4085856602ac04b808d034a174c0ab861f042a021413d80d711bd021630f809701de02340898085093e1c0c04d85b70b76022446883468157025c1f4861f0155023604b861f011a0fa4055c60f093e220a046c08d0516025c2e981570c3e03bc46480ab01a2237a055c113099e127421d408d812e174c0ab808d11be0dc2046c3e30c3e025c07788c9042a0a2c04680ab09760dc2055c09702ae044c066827a811b187c04b83e301de023405540ef84fe2622055c09b1192057a046c0970c3e0f8c0ab808d034e05b40a840978c3e06642e9809708e20f7c0b7814f1666058424e85690112064404d80390516061c05582d3165a03442fa80ef0ff9061e24b84d10d96239414440978566025c1be411186422baa04bc2b302de127c30f84bd030e055c0cf81990222005c00c8011062e0c640b7849f097a187c59980971142174c3d3849d0fca23e20cfc61f0936183a0ccc2b30c3e05bc25d85f2830f022414d416f8c3e183a0b6c21501ae09ea0abc583029f187c306414587f608f4043861b01ae008445589810289040e2168102828b04f4148404b8e72006c39e804b0e8504e63b68779030e1e0209bc33b1495020e4068086808f10b403085370a720d0c0238499010504d6015839b06222a42094c1990041048e02b831881eb0b5401040f1837e076c51888ac815310b4023407381b2147c06484950386225431f80a9116601cc1528a710b9902a62a885530f4a02a2025c51f0642167429380c90386225431986450096060c0f5884d116503ae06b802081cf11bc01040a3832204a4091805b0289021e04384af0e21021e04380211846206a050c633046d021e5d7881a80ff067c010c021029d01ce12785a3048e09242b0406d84ae1f5c2d34053897212cc1ca84850d1101261178139026a026c1e3846300da090a023c34900c20aac316878e80431cbc023871700421c6422c89528043011c38b80210e360344378811b0e6214cc39687090f661c4c28f8269155e08bc11881d7058a037407c80f501e21c9c04d860102761b242fd8a1d013a183c21f801d0ad2185c331882b091608da023c3fb008e1cc411e80530092149438d894b01b20344064807f05c60b9404380731159021e0e382af01da2ed4105865f0142193203fc56100e7076c50640478042011c299872c80a70084023872d00fe14cc39840478092034437881c701b2008438d80730e4e011c39880530146021c4dd86948147071c14b8b1280a7012406886f1008e1cc406481c7052e036429285db0e36014c30c88370e3209a41ab83750eb62aba039c049014601cc02940a38092034437881c70a4a2524010807301461c7c19088f3161a1002051c42b068618b4300841680e7034437880c9038e0a5c06c894b0a4a176c010859d106e1c7c1a1842d09fe105c06e8483115a0ad4259835303be1dc2029c4290c2e1c640c387308093028c01083fb047a1cc429980a307f608f4398823301b21c6c396851f01d61c9c0ab8617070601240eb80e68093028c06c83fb047a1cc4119872d01d6055c30b82030146034438986f100420fec11e87310466014c4de83930e5a147c0ab86170706176c06c80490e3e01841a480eb0e4e0fc4118871b08ce01cc36480bb026a118c04d822700da0f740de80b913e205a441b87f5081d01ce0e780730b81014e051872d0a3e0fec11e87310042055c30b83830e260364024871f069208cc075872704621c6c07381d701260ce433284830c26119c09b838b08c6014c04d40e78ac222b416c80e682af028c06886f10e26176c06c80490e3e0184010834907f608f439882330e5a03ac393851f0e36055c1c1816d130a26f20b6c5db052e0dcc28f8393074a0c4c2f983a901920db419c8665126e21bc1ce816584ca2a3c3fa4157886a183c241849b150e26f419c83a0809300841fd823d0e6208cc39680eb0e4e147c06887130de21c6c1a58321019223dc0ab844f0c2e17cc043854f0626070c36e8a4d137a064402440eb80420fec11e873101a21c4c37882ed0e3603ac38f80c902ae185c45841578642147c0688383079e1674103835e81d70d24030842d068612641d089bc81471c644a9871300530f0c11787f68043008438c80d10e5e21f43988157005208bc2c9809b02ca184a014c0eb00421c6406886f10e5e0a0c02d808d013a028c38b84d10a1a) (ReplayFast.packedGroup 6 0xc402685d3003a03440018366809b00c416a80210ba60ff400184748097185c043403185aa00840188233046204bc3ab806f076e0ff40288839074608ec1d4803280630b5425183fb158a0b540108231094604bc3ab8453076e02c405b80b5000f08c40978757026608cc51080070476104a007c3fb1589001e21282330cd5001606980c51065000e0078007003a00bc00180d705da012c0028031096605cc0648353009a158416c88950b99013615281af120a049c16c884a800b00bc003804b003a035c17680050061012e00e80d700420344047400f800e0074017800301ae008406882ed00622b44047801d0192036414b802b01a20014259835309620dd417885610f5e003c482865b024e03b40f481790d29003e0f281e70b9a19740d84005803a001422783ff05ce01cc00d4007803a00bc002800301ae008406880a7000e01c4045804b089e11f423483530962032406c805b017e013400d886101aa2fdc00781d30789013606883cf0a5609a41058211009a1914321863303b218f205fc23313ed012e00e80d700960082038c02f003a035c01080d1014e0ff4001802f00e2007406b8021046602fa06ac001130102fe234847d038e27da038c01d01a2029c02dc2cb1286004a003c173003a035c01080070965012e06883fd014d00be017801d01a21c3c00180d700420bb400d80d5099a021c118812f0c1e08bc3ab881100de04ac0a5813303ee026c227847f00a212c41d183a9079e1f4c21688c0800700741768483000600bc06a84cd006b183c043402f803a034438780d7004208c4097822f0eae2044037802f0295000e241801d000a000c01a801a8007000c02d801d01ae008400280d1014e022c03884ad0096173c200832705421efc3f482fc80970074002800301a2029c06b802100b601c41e584ad0792147c01580c906ae022c2cb848301b203d405f826505f60944126860f0c26168c5948aaf0a9e0e9c00e80d1014e08c41db8133025e01a438489f70be2012c3ca86c481eb165c00e80d10006029c241848b02b2004c4df804b0e8a03e42168387083d02fe015886f06f602fa038c0c906ae035c010808b090612e40b9807112de2d9a05fc64b0d0618cc1f984450f6d01c613282f50b9a03645e9405b803a035c010800781a201c40534003803a001406b802101a20bb40018007003600c402d808f8df6022e5178071889e0ff202dc01d0736147c03980d900b601c41ff835680e31734064863480b7093c0b2403180421dbc20180bf025e1cec11781331032204409584770062014439a82cf0e02047c5d481030ee5001e00e825b000b046c04340038532001c00e8483005617d401a801b00b606bc0d980710736079428f8299000a000c003802b00e627c441b8949064a0d5c2e884450d0501c640e84e513e2252419285d1088a019e31d85ec80b70a640e181b4806b000430740318116118c03381cf048500be408806f0256026c138813307c2219200ec01d005e00843fd8705025e08c43718133045e204403883cc805f00bc3a18035003609a401887a9038e0b5456882fd02ee05ac2bc82eb049a2aba01ac02f0e8600d40108031010e1ea416a87fb0fe2021430a82b311fa05ec10d82390be5012608b82a6806b00c404387fb025e08c417386e304662fda017c01d0e0a016c28684d1009200bc00d8285006a1de404782310dc6015c0e7806f081a2a54019408f8062021c01082d50ff62b440428615056606f42f9824313220ec42404035850a1344165801301ea1b8c02b81cf0446085c0eb890f0f9100be00e870500b601242cb808f0ef203d401a8597006200bc04340f585961a7a01ac2cb0dc6015c0e7806f036e00cc13a881105060fbc3dd83630069023e02484d10a1a1ea41b2802104621b8c02b81cf00de04ac0198a9502bd0126024801b11360502024c04911361de2024c049037a04bc07a8ad080931fec159804880b70074382805b0ef203ec07e808e81f7023c00e870500b61de407d87a906ca08c401086e300de015c0e7812b0066057c1d58332811f023c00d414181fa1de2004c285070a002207ec7a906ca054202dc2cb03f22f5c2da808b00b60fd421b86e281f701841a480fb0ef20b2c0fc8bd7050608aa07dc08f00361ea41b28021046204bc371806f039e170407d408f8062021c29987fa803b00c404387fb003a021430a82b3030217cc22789bb096500763fd801d0062021c0a9861708ea03f200ec7fb003606043d4801d0af226fc17d80210e86097c133401d8062021c28f8383030208c4047801d04ca09341288a0f155e168c010812b0e86153c097815f0dc5023e1188181020a05340ac84b3019608bc2278021094a04cc04d8359025e01d41c080b508e5007601887a9011e0b54010812f0dc601bc152851f018600743d482eb0b9a0dac31a875b055e13543a1810f09ca073c01e89fa811f050406182eb011e2b4207dc133079902ce11984fc806302cc3fd818701f604cc11883c90e8604bc09583cd0dc60f04231831308fa110401883b48167054c05940fb81f602cc0a987fb030e1d0c0cf825f046611041c4419f816607340e782e1019605420a9c0cb004103f61fb85f306260e2207dc1870e861fec07d80b30a46147c28687c9003602140c082fb096e0b7424487790aaa1fca07dc0fb0ff6)))) (q (q (ReplayFast.packedGroup 6 0x6c04282d512961e0c07c8805043205bc0428103022a06040c887d30366061210cc16f026d08562e982690f7a0b542bc87f1155e0bf412687da80eb01d41d6804d0989084e088821181ae01c2107c1110f36081e06b819683fb012c0cac16d006904460ca87370222001c3794195822207f410085250062071c0038aef0df60652101c3670e1d08061fd80d106ce128a0fec1110df21e6c2e981f781a201c2088c1110e9a012c0be81ef8be606be1798313015627da0a2c343035d04460fb8525020a00c40e381fd003602140f787fb022205143e94111838e149408841fd84d21d920fbc1290f36012c0be85f30ba6153c36d8071009a071c26488f3086a1e2a0f7c0e7025205bc0c2814083d70c84291882d09c104ce0a7822f025604ca0cec117010d03e607c819c816b0afc15e80dd03ae02d20f4c16502f2131a0f2c12b098d07660b58177098d0506073843102810736018800700ca0bf416c82db081506c605681b0828f07d40a38242816f02dc25f415b82b603340a741bf83b620ca0ddc12b01350686183817704ee0c12099c069013503ce0998034817f17642ed80130f05027e04f80070e1d027e28685d709a2027c1a58015014a1d343de810501e602fc41d833b03ae0b7c2b481a10f060b6c15781e7006210441fc805b0646225432b85cd11fa0f443f141a185960aec471808681e720143a680130f060b6c018802f084e2f040798483036a05a40bd82310eae01bc11981a0836b0bf454886b9106106ce22f825c835f049c33381fe835701a4143830305921c3c119882f034301dc0a7419b811203ec09b4095812a04f60af83c2812b0b3406b80ad0ff604f40168783004e0252092c02d0f060b340308213004e2014216812501ba22b40eb84650662054a0b0c06f046205443ab413d834a0c0a04ac805084e068404a84c681ff05ac18140a5803a0fec07f87bd0062001c387813d12121e0c0cd874d00260b2c20380a502c2134401c80550bba17f4058405585960fec3e9834d086601840de8869036e08c43ab8afd00aa026a052c0070e1e00c43de813d12121e0c1fd819b0e9a0b2c00985d505f20bdc0b480a50e12134457b81ab10461f4a0d5c50b0bba124c418419b800e00c40e38aef100206560248323069904f6003870f0a4a14343a6813d02c30b743848782827b14943a6850d05da147c00d80070e1e148c3e98047100a018401885d505f20bdc12f80a50daa1e0c14b808b027905060cd8194827b02dc41840ff8ba6007203ac16f027a045407f8141089201d422f80850945050609e8549028104f60b7813d0766050604283af144104f6224814081ff0214227854f01fe1f4c3fd85230642295a07fc45f075903be0b68140812705b40fe406381a20dfa00cc00d0c4600460448136801b0acc0068623089617ca006c1ab052a188c00c8011001a03fc369801707b615744bc80ef0be606bc23d83a906da018c1df8201012503fe0d582950c4603fc27d8979051a155c0fa81ee81ff006400881ab052a188c29a813d002d00660d58623052a06ec29a813d003100462e981ab0c460a5407f81b3002214d40b04011852a188c0da83db00220e442ab81f50b6506d614a80850c460d3c008855d065a06bc2dd85b104aa13ec1df843906d106ce0d58623052a14e40b0c011027b0f6c2ae829281ff174c0d58623052a0e3418c8317070206cc1ad879d08f604f410086ed051e02a404d80ff08420584184413d88f60a540428623077e140415980ef0be6018c04d813d06da05dc2d683088367174c0d58295010a188c47c802713ca0efc280843906d20dbc1f3806282971d8c0a583768357174c0d5844b06e106c6166815f061506ae11981aa835f0e1447341ab835e22840d587c8835f188c0d787a70d4606a40fa822f01960adc38241af810a188c0d58019002e0044186870113ee0e14147859d037a0acc1de80af848602bc1f541ab8c46157406b81a982b217ca0d3c6230be6113c1d887b1037a07d4121419f81121f1a0cec42302da106a0cdc335029d065e2e98070803f009400f808e832b039c202418b883a052e0b3814a8313054438e418782b2061a05cc2a701b20a64419405f82ca026a010c02100be0f9403480b8830f03ac4e541818ad20d84044413d827a120209dc13d027500860ce802082fb11d40104179831200820bbc18b004101a6034802082930524010406f80de00820b5c19b004105960ca802082bf065c010415b88f200820acc47d0041051e0a38020825b04b4010412b82560082098c1310041054e2fa84a8829717d425340878c26021a0a0c60b010d04de30680868267127c043412f885e021a093c3a7010d046e2508086822f119c04341158b16021a081c583010d0226044808681fb182404340fb8c3a021a07ac619010d014e187805281db17840ad40d58bc608a205fc5e30b3102de1718676816b178c09b40b18bc62392051c5d7164d023e29485268117179c1b940798596028a03ac435046901ce1f9811480ab015410e403b815e00ea00ec23d003901c600e879080b700c456840519346021a026c49b010d001e065802101a20074003846f009a08c4097875708a608bc03c40078062060417e825f009a0084068801d020a0bb4119817d094a01d4095814b035602dc0588006809b03442e9801c8063) (q (ReplayFast.packedGroup 6 0x3ec09e874d0f06071c40b84e70e021f4c0af806500aa097c17f8277124a058c2e14065824e05140f8808680ab000c01a813d02be2884066814f04860e8c0dc81d310ca0792023c7fb09461ef4082815f03621d340e3804b0a4a16743c1820d01b2032441b80470336205a023c525011500d600180f500aa08140328079008e0b4401a803b089a029c06887a7062606a2023c0f5060a011c13b40798042019402a8205000603d403c81c71172153c2f9844f057201f43bc8035058a120c0b384b304ee253203cc52501a2071c4f080a7041a1bda032c055000603d40af80650106024403c80888123000c07a820902be0084292800301ea071c06c8101019220dc04480eb02b200ec4f2808b826e00d418485690906097c13b833d155e05343ad408981ea17cc0a782410611020e00180650032006a032c00301ea08240af810500aa1494176802109a2019400d807d0ef2071c43d83ff026e00d41848569090609dc051833d096605340f087e680fb14442b4813680f303ac0ac803b0f4d01ae18982f301561e9a02ac02100aa000c035874300e70344379406b81ea02440358073090601f4227807880fb03d403985f306260bcc22687a680d7024407a806b089e01cc2418079896605a401b407381ea00d2035c0f50be60c4c179803501a211343404055800603d402a806b00e603ac0ac803b13ed01ce02a80f503dd01ae00180f500ca164c09b40658006057c07a827880bf037407187631009011e0bb804680bb0b1c5a8812b03761f3c07f405b85d214543254057884e0a0202ac15f059a011e07a8306805f035c1a64007808e1e2a001c0070ba6000c0174051864201cc52b845503d500be003802f0036081c1598a05009317cc1198186805f001c0cb80d1004200bc0244039864e072c43d402381b2032415381c3112a20cc4268455004500ce0b28179013500c606c8012805f035c37c82050f0e0364009878b0462054438e806f039e170411980ab1395008e1928a568027147c190859d019201cc04781c3112a18bc426864300d5001e003879b00920814010870f005e0fec019801b00461e0c1658013006200e428680510fa60d340de821680a3134404f80b105f20bdc125818302e620c201cc013080e0b2c044805d03f200242da87568047006c142870f0072014428684d100361c3c05f87bd040a0a5c02d8065037a072c0e180c505b2027c31a86390fa61af432f80610a6e089c0eb88ad0e8e13d42798409004615f2028c08902f61ef41028031052e01443e9815d100a0bf4045821b05b20724481808680a300c40bd87bd11fa019412482db00a206d201cc28507f61c3c05f87bd040a00e402d8065037a072c0e1809f0cae1f4c14f8061160500e61fd870f017e1ef41c2805b037a072c0e180790cad00ce387851f00661e0c009840700ae0b54384803900fa015202bc78300260b2c28f83fb00621c2402b87d3069a10cc0308823037a2bf40db805e80af02d43c140338f7a0d941fd870f017e1ef4102803100b601945f18a71013206f40e581c30b9a195c118866f01760a7c3ab81ed00de015c04f8033065e1f4a03ec3cf11fe05ec01887bd0af2026454b84b680f3022436880bb053e075c0cf8123044d011e0238792809301242e981f70092065c1fd800300f2081c024407980921be4119818703d204ca024c049000f001c3cd40498e9a1e6c017870f0f7a0fec010802b0062071c2928aef069a0c8c4218aeb0092173c3df831b02f6283c10d826115f6031c227823f131a1012001c003004100be010802f0f3501d608b8136809b147c00d403b824e04da010c021025e08bc464803a80970b240d0403b861203cc13b40218076174c08180070e1e03e4010803b0f060b2c2188b5100f1008601d810301f21ef40108365003605bc03a804b012603bc00a808880971f4c3de8365003620140c08218804300ec07c81290042050201dc0f900fa01c406883670076035c094817d17ae01a40a7403b80fa07f4081807100fa021400d895701a20d9c0258083013a00ec21a80d7009604a40be85f30992013423b403b810a012c06b812902fa053c2f9803b08ee0134265409d8a3e035c04e817d13a220f2041c0d106ce035c094817d029e08c403781510d9d01f603880d100fa080a032c03100c901f607c810300fa05b4203807100261ef43c1819502de006c1b287830f7a034401880c900b601945f1889505b61734136808705fa15a44148b6680fb01c4068808302de006c03e8202804304ac0f28463004101f60888013059603543e980d700f9035628f80d50d9904464ab87bd100a1e0c04ec3f10a3e00c414b836515a203245f1808b112a173413681cd09be213426e811511ed020e03880d1040601c404e80d7002601f43e981110a46020c00d407d82520b2c03e41118062004c064851f0f7a17641f883450fa60c8406a88f715d60a8c0de88950222213426e811588861742088c1f9059607fc2b481170b4601e412f82230232163204ec8050f06027400d811100eb0a1421a83e300ea0cda04ec09d0f7a0d92088c7d30a46020e0c080d508ae020c1d6409d80621ef456880650192225416c82db0b9a02740f241038f36174c038879b01ae012c0be85f301561b6a07cc0f90222081c3a640f9841e03e4003820281f3083c1098111042a) (ReplayFast.packedGroup 6 0x175400a81a5086204141fd87bd038e0e7c1a68783117a034c0628143117e076c31f86350c661a3401c83290aa60e5427185a70b8a00ee13580a10d0a0e6c30140398006071c3de85251566139442685c50b96111c241848f06ee201201bc0150b2e00b4102853f000614942ea81a50862071c1cf85d30f061ef43e988bd129627c406980c5028622fc0eb81db0c6a00dc18d87c5080a10fc235811d0a9a288201bc003038e149455984e5109a17142e5844709221d6c02183d306bd00d61358058805b2e6c016802f8006029420a402d805a06941e1402d8006029420a80158406032c008c0e700fe174c006c161029d00260a7806f0311001e00d8003000e1fec038874306e2188c006844f0776004400a843d005a1fcc013800910ad00b64a2818b082d00460088070801305a43158778800f006c001801d000e1d3439b82b30c4600340fa807300121cf41a3859d034e16ec0de80ae8013000c39b800d00720324311810504121cd401382970e8a10b406b80030e6a009c3a285d50e6e003428684d106e2113c159873902b203ac0fd89f7050215040a381dd037a20cc192887a800f006c001801d000e00bc06b802d00121d2416381a100020202016c0d70642006c01d854f006a00b43a440358f360e3c0008b0b11ed00be0038003003a21ac00d802f006a0b3401687830c4615d201ac0030f361e2c3b6838f0566000403085370596122407286d5045615a428681d704b205d2003c003003a21ac00d800701ae16740de803b0a9e00d401b824301a21c3c1b8862302920c2201dc52300a100de06b8035059a057c181403581ae1e6c0008048800f001c017c00901a21c3c37f80118a6e044a004c0630005001e0018027003a004400382cd0032002440280a90fa500460018027003a21ac01782cd10d600d4030853712aa0c140008010806b0eec3e9402f8a1a134400185d5003a1e6c3c58793056600040308537085a03942b482df09e60ce40eb86e7044d00ae0a5844d06ed00960018027100a1ef408285d50a4a02942ce80d90192252441b87d303f610042168325037e22fa010c623077d007e06880a68023000c2ce81250fa5002e0e3852500a9000e0018021006a174c005801f01960814387801101f6205c01287830592251c2614025838e14944f883fb1296139c06980c5028604fc47d87d3005620144108053004a16f2015c7630c5a0ddc07b811b02750046387801104121e0a008c70f038e0a5c015802f054e050c09f88fb0022205a017c1c70a4a1ef40cd8817005e050c06980c5008d00ae14b870f0a4a13440f1802b11b6015c402402b8a4a083200fc00b019600d42e9801f0e1d00a61a4822c803f00d42e98003002f00a43a6400b806a174c001800b003e005a012c3cb0c6e12e200fc01f0f0607940b581aa803f1c3c06185250f7a0bb44a580cf01e2283200bc0350ba6000c3a6801700ba1e0a00bc0350ba60084005870f004a000c07d804d102e1ef4067801f002e0f3c061802b038618cc3368037115a0c543d7403781c200ea015c7bd079e030c01580cf13e200f445687af008a075c126803711f62a440c6863707361a0a01bc171021a00dc328835d007e27d201ec3cf01c2038c0848107011e0634137831f0d6100ee0e180e301be225431986af0d1e09bc1a0810b06b9005e3a687d30692017c45687af03ae093403480ad018600dc087803d0456089c0e88301039e1d5c0ad8131002d00de03b87bd02d205fc0b8815b029e192c510806f026218cc0d68756803f00d42e9800b0e1e00840158025019e000c07d804d102e1ef41fd82ed09a2209c00f8041100a00dc0e1803b008a012c39f839b152100de1a58015079e13440158827019e21ec4f880c3006e22b40f387c50096063201bc0dd020e22ea00fc4d10056209c06780370386030c31986450076012c00f810f00f6013a025c17f02e2016a01dc0e1020e007a01bc0cf15a222e443d855305ae0ca4345867c804b000c01a85d30e9a002c0568305058e076401b401f819e070c0618b150c6a1cfc35683d5031a12e4426890b08b9002e00180350ba6057c09e874d0a4a007c0058782803f00d42e98003027a1d3401d80fb102e071c292815f02b604143de83fb0042139c012853f0fa6007c0258067115a075c0328069824e0472033c2af017a055410580db04c61962025c5610cc21eba012c13d0e9a00ac0e380fb102e139c292815f02b61ef41fd82ed086622fc0eb81db03be012c4028025007e019603b8a21029e04b4034844d033a026a01fc12703fe021c19c88c6804b071c4f8810501ba02f407481210cae00f4012803f124a2acc3f3864b0aa6167c0c6865280970ddc1a180fd03fd00ee01a85d3000604f43a6804b02be056c01d8309144204b413b404b80961e0c0e38525020a01560ea820c808f01d43fb808a806b00d402380d70ff5011e01a8b1d006a011c292800301ea082401081c701ae1ea43bc829700aa00643fc80d3018a01d415387f70286022a02ac0d70ef2000c07a807c808f000c4ba82cd01ea15d201ac0350ff602040108003006a011c07d804d02be04f43a6800b0006008401a804701f6013440b87fb005604f43a681c713e203643de82ed0f060a5c4a580c91292125419283510a9e136c2e88055087e019a02ac021000600d43de87fb008e))) (q (q (ReplayFast.packedGroup 5 0xd5426f8b0915a1005e0008071085a0184014834306921b9a009c02f002611640084013882a2eb40068017038e0044082800b1296034c062801b0ba6000c0048027100a004c3e9401b801a050c09f80030baa002429288fb161203b41e8802c802f00442e98016802300340088b1c801f00241e78003004e1684007806c8023174c38780cb0019003e2b6800e801b000400680710ba6003400180a50f35003e56c801a801b003c006800115f20764008400f8ba6003600e800f03b2003200ec0010ff5004600082310021006e00483cf06ba023c1a0831f04e5004e004802b0005000606b80d100060fec00e801f0f36004c00d82b30f0e175400480070a4a071c06c8001019217cc41b8949030e07ec20085410069007e009801f0f7a1ee4517844f06e1007e06b80250062034400980330042007a019c4590e1900c60408013102e07d4012815f05920c0a012c0d707f6004c001801d0e9203440018009004e17541fd8013000e007406c894b01920b5c33d865d004a18d2009c0d10025008e0ed80090eb618d442689268027035c00982a9000600241fd801d0072008c3c3873706fe0e3c0188bf50f16037403082cb181e00cc08f402583b60a743a34013804a000c004851f0b2e0fec00e803900461e1c39b837f0272009c06c879300261e2c0d18061069210b41a18499074202ca011c039006e008c39c813d0df5008e15182a50192000c2ea80090a3e280c44a8023109a134c2f48253149900e60e3803781b2032400480030a3e040450189f107f6007424a8035864a195406080b8804b1c3c3c185970012000c0a983fb003a1e6c0d8874d02be147c0e389f1004900b605b81568023053c03781510dc5002600480110ff600b4008800900e205f403585b8801300b41008129006a000c008801d0f3605f40044035805a01fc01a8037102e188413c4037806a021400d4035805a01fc01b8003002200740e3810101a2080c0c788eb006900de0018011003a00dc016879b02fa00e4004c231001100e60018037005a04a40314037805a00dc3a6817d035e16e201bc003005a01fc10082cd0326025201ac78302fa1e0c2dc80ab08ed00b600185d5002200b406b87a9006e14940e387fb010a10a43fc8b1d0196034c06282090ef2252c1608143007213a427181c10b8a18d4319803503320c7c01d85a6806b172c2e280030d0e1fbc01a84470922173201cc54f0b7208cc04b403781ae00443fd802d0022035c3a180ad0852023458e4029815a00a2016c0110421005600188330c660cac4f6826b0d0900460178011005a2edc3108015034a09e2016c0370ba60d2c001802d0a4a) (ReplayFast.packedGroup 2 0x2401387f300e2175400680190ff2013400781c710860b0406980c5027e050c00d87c9085a0d0c00b84b507960f541b581db0eb60054172869a802f00240018483090e123420c80230389003e0048001002601c400887fb00321fe400180270fe61d0c00b87c9079e01340068135160e003c42686910682)) (q (ReplayFast.packedGroup 1 0x422c8070800b004c00881050012000c2ea800d004e003c286800b000e2cbc2b881a303ce07cc55285510aa60012007c001002600443fd82970006) (ReplayFast.packedGroup 0 0x1800500021ea42e987bc8007029400140058002004400980050ef2))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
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
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u90 := (R u26 Z1288 26)
  have u29 := (R u93 Z1447 93)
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
  have u85 := (R (R (R (R u93 (R Z1495 u89 89) 93) u94 94) u95 95) u125 125)
  have u77 := (R (R (R (R u93 (R Z1496 u89 89) 93) u94 94) u95 95) u125 125)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u13 := (R u77 Z599 77)
  have u21 := (R u85 Z1023 85)
  have good : Claims4 f s2292763 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4142,(R u1 Z5 1),(R u1 Z5 1)⟩,Z964,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u7 Z314 7),Z1219,Z2377,Z3610⟩,⟨Z541,Z1651,(R Z2643 u113 113),Z3949⟩,⟨Z777,(R u101 Z1890 101),Z2833,Z4046⟩⟩,⟨⟨(R u1 Z38 1),Z1014,(R (R Z2222 u105 105) u123 123),Z3304⟩,⟨(R u7 Z340 7),(R u26 (R u10 Z1294 10) 26),Z2420,Z3670⟩,⟨(R Z594 u74 74),(R u50 Z1726 50),(R u50 Z2660 50),Z3969⟩,⟨Z801,(R u101 Z1932 101),(R (R Z2880 u64 64) u184 184),Z4080⟩⟩,⟨⟨Z156,Z1118,(R u37 Z2278 37),Z3328⟩,⟨(R u77 (R u65 Z424 65) 77),(R (R Z1391 u89 89) u123 123),Z2476,Z3824⟩,⟨(R u10 Z665 10),(R Z1791 u3 3),Z2700,Z3989⟩,⟨(R u50 Z868 50),(R u101 (R u71 Z1988 71) 101),(R u57 Z2921 57),Z4101⟩⟩,⟨⟨Z187,Z1187,Z2358,Z3430⟩,⟨Z499,Z1563,(R (R (R u50 Z2562 50) u58 58) u178 178),Z3920⟩,⟨(R u71 Z740 71),Z1852,Z2795,(R Z4009 u22 22)⟩,⟨Z924,Z2053,(R u57 Z3012 57),Z4119⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4148,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,Z976,Z2185,Z3245⟩,⟨(R u71 Z319 71),Z1223,Z2388,Z3635⟩,⟨(R u10 Z548 10),(R (R Z1656 u94 94) u95 95),Z2647,Z3953⟩,⟨Z785,(R u101 Z1896 101),Z2839,Z4066⟩⟩,⟨⟨(R u65 Z64 65),Z1020,Z2254,(R Z3311 u124 124)⟩,⟨(R u7 Z344 7),Z1341,Z2435,Z3743⟩,⟨(R Z598 u74 74),Z1734,(R u60 Z2664 60),Z3973⟩,⟨Z808,(R u101 Z1936 101),Z2886,Z4085⟩⟩,⟨⟨Z161,(R u7 Z1137 7),(R u101 Z2304 101),Z3359⟩,⟨(R u26 (R u10 Z450 10) 26),Z1426,Z2484,Z3868⟩,⟨Z693,Z1817,(R u101 Z2729 101),Z3994⟩,⟨(R u50 Z880 50),Z2011,(R u57 Z2925 57),Z4105⟩⟩,⟨⟨Z287,Z1200,Z2365,Z3472⟩,⟨Z512,(R Z1577 u29 29),(R (R (R u50 Z2567 50) u58 58) u178 178),Z3930⟩,⟨Z758,Z1865,Z2806,(R (R Z4015 u22 22) u62 62)⟩,⟨Z935,Z2057,(R u57 Z3116 57),Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4158,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z996 u28 28) u148 148),(R (R Z2194 u44 44) u171 171),(R (R Z3262 u95 95) u123 123)⟩,⟨(R u71 Z327 71),Z1227,Z2398,Z3645⟩,⟨Z577,(R u37 (R u1 Z1672 1) 37),(R u50 Z2651 50),Z3959⟩,⟨Z791,(R u101 (R Z1904 u69 69) 101),Z2850,Z4070⟩⟩,⟨⟨(R u65 Z71 65),(R u93 (R u85 Z1054 85) 93),Z2262,Z3318⟩,⟨(R u71 Z365 71),(R (R Z1362 u28 28) u155 155),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3754⟩,⟨(R u77 Z632 77),Z1756,Z2679,Z3979⟩,⟨(R u1 Z821 1),(R u101 Z1940 101),Z2906,Z4089⟩⟩,⟨⟨Z178,(R u7 Z1149 7),Z2330,Z3386⟩,⟨(R u26 (R u10 Z456 10) 26),(R (R Z1444 u90 90) u124 124),(R u57 (R u50 Z2490 50) 57),Z3900⟩,⟨(R u7 Z713 7),Z1824,(R u50 Z2754 50),(R Z4000 u22 22)⟩,⟨(R (R Z912 u90 90) u114 114),Z2029,(R (R (R u57 Z2929 57) u58 58) u185 185),Z4110⟩⟩,⟨⟨Z291,(R Z1205 u22 22),Z2369,Z3503⟩,⟨Z522,Z1609,(R Z2615 u179 179),Z3939⟩,⟨Z765,Z1869,Z2811,Z4037⟩,⟨Z945,(R u57 Z2067 57),(R u122 Z3196 122),Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4164,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1002,(R Z2218 u105 105),Z3294⟩,⟨(R u71 Z332 71),(R u57 (R u26 Z1244 26) 57),Z2409,Z3661⟩,⟨Z581,(R u101 (R u65 Z1698 65) 101),(R u60 Z2655 60),Z3965⟩,⟨Z797,(R u37 Z1908 37),Z2862,Z4075⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u85 (R Z1072 u69 69) 85),(R Z2272 u124 124),Z3323⟩,⟨Z386,(R (R Z1366 u28 28) u155 155),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3813⟩,⟨(R u93 (R u77 Z644 77) 93),Z1765,(R (R Z2694 u114 114) u124 124),Z3985⟩,⟨(R u85 (R u65 Z843 65) 85),(R u37 (R u7 Z1962 7) 37),Z2910,Z4095⟩⟩,⟨⟨Z182,(R u85 (R u71 Z1167 71) 85),Z2344,Z3417⟩,⟨(R u26 (R u10 Z460 10) 26),Z1558,(R u57 Z2503 57),Z3913⟩,⟨(R u7 Z725 7),(R Z1841 u164 164),Z2783,(R Z4005 u22 22)⟩,⟨Z918,Z2048,(R u60 (R u57 Z3002 57) 60),Z4115⟩⟩,⟨⟨(R Z296 u69 69),Z1212,Z2373,Z3551⟩,⟨Z529,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2626,Z3945⟩,⟨Z773,(R u37 Z1880 37),Z2824,Z4041⟩,⟨Z952,(R u57 Z2080 57),Z3226,Z4136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4143,(R u1 Z6 1),(R u1 Z6 1)⟩,Z966,(R u122 Z2155 122),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u7 Z315 7),Z1220,Z2382,Z3612⟩,⟨Z545,(R (R Z1653 u94 94) u95 95),(R (R Z2644 u113 113) u123 123),Z3950⟩,⟨Z778,(R u101 Z1891 101),Z2834,(R Z4048 u62 62)⟩⟩,⟨⟨(R u10 (R u1 Z43 1) 10),Z1017,Z2250,Z3305⟩,⟨(R u7 Z341 7),(R u26 (R u10 Z1296 10) 26),Z2427,Z3689⟩,⟨(R Z595 u74 74),(R u50 Z1728 50),(R u60 (R u50 Z2661 50) 60),Z3970⟩,⟨Z802,(R u101 Z1933 101),(R (R Z2881 u64 64) u184 184),Z4082⟩⟩,⟨⟨Z157,(R Z1128 u94 94),(R u37 Z2284 37),Z3351⟩,⟨(R u26 (R u10 Z443 10) 26),(R (R Z1392 u95 95) u123 123),Z2478,Z3825⟩,⟨(R u10 Z671 10),Z1799,(R u37 Z2703 37),Z3990⟩,⟨(R u50 (R u26 Z873 26) 50),(R u101 (R u71 Z1997 71) 101),(R u57 Z2922 57),Z4102⟩⟩,⟨⟨Z188,Z1189,Z2359,Z3469⟩,⟨Z503,Z1571,(R (R (R u50 Z2563 50) u58 58) u178 178),Z3922⟩,⟨(R u77 (R u71 Z742 71) 77),Z1856,Z2799,(R Z4010 u22 22)⟩,⟨Z926,Z2054,(R u57 Z3013 57),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4149,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z992 u28 28) u148 148),Z2188,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u71 Z320 71),Z1224,Z2389,Z3639⟩,⟨Z551,(R Z1658 u94 94),(R u50 Z2648 50),Z3955⟩,⟨Z787,(R u101 Z1898 101),Z2841,Z4067⟩⟩,⟨⟨(R u65 Z65 65),Z1021,Z2256,(R Z3315 u124 124)⟩,⟨(R u71 Z361 71),Z1353,Z2439,Z3746⟩,⟨(R u93 (R u77 Z628 77) 93),Z1749,(R u60 Z2665 60),Z3975⟩,⟨Z809,(R u101 Z1937 101),Z2888,Z4086⟩⟩,⟨⟨(R Z162 u3 3),(R u7 Z1139 7),(R u101 (R u77 Z2311 77) 101),Z3382⟩,⟨(R u26 (R u10 Z452 10) 26),Z1428,Z2485,Z3870⟩,⟨(R (R Z704 u74 74) u94 94),Z1818,(R u101 (R u85 Z2736 85) 101),Z3995⟩,⟨(R u50 (R u26 Z884 26) 50),Z2025,(R u57 Z2926 57),Z4106⟩⟩,⟨⟨Z288,Z1201,Z2366,Z3475⟩,⟨(R Z514 u3 3),(R Z1579 u29 29),Z2594,Z3932⟩,⟨Z761,Z1866,Z2807,(R Z4016 u22 22)⟩,⟨(R Z938 u3 3),Z2059,(R u57 Z3117 57),(R Z4128 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4160 u62 62),(R u65 Z25 65),(R u65 Z25 65)⟩,Z997,(R (R Z2195 u44 44) u171 171),(R (R (R Z3263 u95 95) u123 123) u125 125)⟩,⟨(R u71 Z328 71),Z1228,Z2401,Z3647⟩,⟨Z578,(R u37 (R u1 Z1677 1) 37),(R u60 Z2652 60),Z3960⟩,⟨Z794,Z1905,Z2855,Z4071⟩⟩,⟨⟨(R Z87 u74 74),(R u93 (R u85 Z1058 85) 93),Z2264,Z3319⟩,⟨(R u71 Z367 71),(R (R Z1363 u28 28) u155 155),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3756⟩,⟨(R u93 (R u77 Z635 77) 93),(R Z1759 u114 114),Z2680,(R Z3980 u22 22)⟩,⟨(R u1 Z827 1),(R u101 Z1941 101),Z2907,Z4090⟩⟩,⟨⟨Z179,(R u85 (R u71 Z1158 71) 85),Z2333,Z3388⟩,⟨(R u26 (R u10 Z457 10) 26),(R (R Z1446 u90 90) u124 124),(R u57 (R u50 Z2493 50) 57),(R Z3902 u22 22)⟩,⟨(R u7 Z714 7),Z1825,(R u50 Z2765 50),(R Z4002 u22 22)⟩,⟨(R (R Z914 u90 90) u114 114),Z2030,(R u122 (R u121 Z2978 121) 122),(R Z4112 u62 62)⟩⟩,⟨⟨Z292,(R Z1206 u22 22),Z2370,Z3505⟩,⟨Z523,Z1614,(R Z2616 u179 179),Z3940⟩,⟨Z768,(R u37 Z1873 37),Z2813,Z4038⟩,⟨Z947,(R u57 Z2070 57),(R (R Z3208 u94 94) u125 125),Z4132⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4167 u62 62),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1005,(R (R Z2219 u105 105) u123 123),Z3298⟩,⟨(R u71 (R Z333 u69 69) 71),(R u57 (R u26 Z1245 26) 57),Z2411,Z3663⟩,⟨Z591,Z1712,(R u60 Z2656 60),Z3966⟩,⟨Z798,(R u37 Z1910 37),Z2863,(R Z4077 u62 62)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u85 Z1103 85),(R Z2273 u124 124),Z3324⟩,⟨Z387,(R (R Z1388 u89 89) u95 95),Z2462,Z3820⟩,⟨(R u77 (R Z647 u69 69) 77),Z1773,(R (R Z2695 u114 114) u124 124),Z3986⟩,⟨(R u85 (R u65 Z849 65) 85),(R u37 (R u7 Z1971 7) 37),Z2911,Z4096⟩⟩,⟨⟨Z184,(R u85 (R u71 Z1171 71) 85),(R Z2353 u62 62),Z3424⟩,⟨(R u10 Z462 10),Z1559,(R u50 Z2547 50),Z3914⟩,⟨(R (R Z728 u13 13) u143 143),(R (R Z1842 u44 44) u164 164),Z2788,(R Z4006 u22 22)⟩,⟨Z919,Z2049,(R u60 (R u57 Z3003 57) 60),Z4116⟩⟩,⟨⟨(R u7 Z304 7),Z1213,Z2374,Z3601⟩,⟨Z535,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2639,Z3946⟩,⟨Z774,(R u37 Z1885 37),Z2829,Z4042⟩,⟨Z954,Z2117,Z3227,(R Z4138 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4145 u62 62),(R u1 Z15 1),(R u1 Z15 1)⟩,Z970,(R (R Z2165 u74 74) u105 105),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u7 Z316 7),Z1221,Z2383,Z3613⟩,⟨Z546,(R (R Z1654 u94 94) u95 95),(R Z2645 u123 123),Z3951⟩,⟨Z779,(R u101 Z1892 101),Z2836,Z4049⟩⟩,⟨⟨(R u10 (R u1 Z44 1) 10),Z1018,Z2251,Z3306⟩,⟨(R u7 Z342 7),(R u26 (R u10 Z1305 10) 26),Z2430,Z3691⟩,⟨(R Z596 u74 74),(R u50 Z1729 50),(R u60 (R u50 Z2662 50) 60),Z3971⟩,⟨Z803,(R u101 Z1934 101),(R (R Z2884 u64 64) u184 184),Z4083⟩⟩,⟨⟨Z159,Z1129,(R u37 Z2290 37),Z3352⟩,⟨(R u26 (R u10 Z446 10) 26),(R (R (R Z1393 u89 89) u95 95) u123 123),Z2482,Z3854⟩,⟨(R u77 Z682 77),Z1813,(R u37 Z2712 37),Z3991⟩,⟨(R u26 Z878 26),(R u101 (R u71 Z1999 71) 101),(R u57 Z2923 57),Z4103⟩⟩,⟨⟨Z284,Z1191,Z2361,Z3470⟩,⟨Z505,Z1572,(R (R (R u50 Z2565 50) u58 58) u178 178),Z3924⟩,⟨(R u77 (R u71 Z746 71) 77),Z1858,(R Z2800 u114 114),(R Z4012 u22 22)⟩,⟨Z928,Z2055,(R u57 Z3014 57),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4151 u62 62),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z994 u28 28) u148 148),(R (R Z2191 u44 44) u171 171),(R (R (R Z3259 u95 95) u123 123) u125 125)⟩,⟨(R u71 Z321 71),Z1225,Z2392,Z3641⟩,⟨(R u10 Z557 10),Z1659,(R u60 (R u50 Z2649 50) 60),Z3956⟩,⟨Z788,(R u101 Z1899 101),Z2843,Z4068⟩⟩,⟨⟨(R u65 Z67 65),Z1022,Z2258,(R Z3316 u124 124)⟩,⟨(R u71 Z362 71),Z1355,Z2444,Z3749⟩,⟨(R u77 Z629 77),Z1751,Z2666,Z3976⟩,⟨Z811,(R u101 Z1938 101),Z2895,Z4087⟩⟩,⟨⟨(R Z163 u3 3),(R u7 Z1146 7),(R u101 (R u77 Z2317 77) 101),Z3384⟩,⟨(R u10 Z453 10),Z1437,Z2486,Z3896⟩,⟨Z705,Z1819,(R u101 (R u85 Z2742 85) 101),(R Z3997 u62 62)⟩,⟨Z891,Z2026,(R u57 Z2927 57),Z4107⟩⟩,⟨⟨Z289,Z1202,Z2367,Z3500⟩,⟨(R Z515 u3 3),Z1606,Z2606,(R Z3936 u62 62)⟩,⟨Z762,Z1867,Z2808,Z4035⟩,⟨(R Z940 u3 3),Z2060,(R (R Z3129 u29 29) u62 62),(R Z4129 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4161,(R u65 Z26 65),(R u65 Z26 65)⟩,Z999,Z2214,Z3292⟩,⟨(R u71 Z330 71),Z1233,Z2404,Z3649⟩,⟨Z579,(R u37 (R u1 Z1678 1) 37),Z2653,(R Z3961 u22 22)⟩,⟨Z795,(R u37 Z1906 37),Z2856,Z4072⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u93 (R u85 Z1060 85) 93),Z2267,Z3321⟩,⟨(R u71 Z368 71),(R (R Z1364 u28 28) u155 155),(R (R Z2459 u64 64) u176 176),Z3757⟩,⟨(R u93 (R u77 Z637 77) 93),(R Z1761 u114 114),Z2683,Z3982⟩,⟨(R (R Z833 u21 21) u145 145),Z1957,Z2908,Z4093⟩⟩,⟨⟨Z180,(R u71 Z1161 71),Z2340,Z3390⟩,⟨(R u10 Z458 10),(R u26 Z1512 26),(R u57 (R u50 Z2497 50) 57),Z3906⟩,⟨(R u7 Z722 7),(R (R Z1839 u44 44) u164 164),(R (R Z2777 u22 22) u62 62),(R Z4003 u22 22)⟩,⟨(R (R Z916 u90 90) u114 114),Z2031,(R u60 (R u57 Z3000 57) 60),Z4113⟩⟩,⟨⟨Z293,Z1209,Z2371,Z3545⟩,⟨Z525,Z1620,(R Z2618 u179 179),(R Z3941 u22 22)⟩,⟨Z771,(R u37 Z1876 37),Z2815,Z4039⟩,⟨Z948,(R u57 Z2074 57),Z3211,Z4133⟩⟩⟩,⟨⟨⟨Z35,Z1008,(R (R Z2220 u105 105) u123 123),Z3299⟩,⟨Z334,(R u57 Z1250 57),Z2414,Z3665⟩,⟨Z592,Z1723,Z2657,Z3967⟩,⟨Z799,(R u37 Z1911 37),Z2869,Z4078⟩⟩,⟨⟨Z141,(R u85 Z1108 85),(R Z2275 u124 124),Z3325⟩,⟨(R u10 (R u1 Z389 1) 10),(R (R (R Z1389 u89 89) u95 95) u123 123),Z2463,Z3821⟩,⟨Z652,(R Z1787 u3 3),(R (R Z2697 u114 114) u124 124),Z3987⟩,⟨Z864,(R u37 (R u7 Z1973 7) 37),(R u57 Z2919 57),(R Z4099 u62 62)⟩⟩,⟨⟨Z185,(R u71 Z1174 71),(R Z2354 u62 62),Z3425⟩,⟨Z493,Z1560,(R u50 Z2548 50),Z3916⟩,⟨(R u77 (R u71 Z733 71) 77),(R (R Z1843 u44 44) u164 164),Z2793,(R Z4007 u22 22)⟩,⟨Z921,Z2050,(R u57 Z3010 57),Z4117⟩⟩,⟨⟨(R u7 Z305 7),Z1215,Z2375,Z3603⟩,⟨Z538,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2641 u113 113) u123 123),Z3947⟩,⟨Z775,(R u37 (R Z1888 u5 5) 37),Z2830,Z4043⟩,⟨Z958,(R u10 Z2126 10),Z3231,Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4146,(R u1 Z17 1),(R u1 Z17 1)⟩,Z971,Z2170,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1222,Z2385,Z3632⟩,⟨(R u10 Z547 10),(R (R Z1655 u94 94) u95 95),(R (R Z2646 u113 113) u123 123),Z3952⟩,⟨Z780,(R u101 Z1895 101),Z2837,Z4065⟩⟩,⟨⟨(R u1 Z45 1),Z1019,Z2253,Z3310⟩,⟨(R u7 Z343 7),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),Z2432,Z3696⟩,⟨Z597,(R u50 Z1732 50),(R u50 Z2663 50),Z3972⟩,⟨Z804,(R u101 Z1935 101),(R (R Z2885 u64 64) u184 184),Z4084⟩⟩,⟨⟨Z160,(R u7 Z1135 7),(R (R Z2299 u13 13) u173 173),Z3353⟩,⟨(R u10 Z447 10),Z1425,Z2483,Z3866⟩,⟨(R u77 Z687 77),Z1814,(R u37 Z2714 37),Z3992⟩,⟨(R u50 (R u26 Z879 26) 50),(R u101 (R u71 Z2000 71) 101),(R u57 Z2924 57),Z4104⟩⟩,⟨⟨Z285,Z1199,Z2362,Z3471⟩,⟨Z509,(R Z1574 u29 29),(R (R (R u50 Z2566 50) u58 58) u178 178),Z3926⟩,⟨(R u71 Z749 71),Z1861,(R Z2802 u114 114),(R Z4013 u22 22)⟩,⟨Z932,Z2056,(R u57 Z3015 57),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4152,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z995 u28 28) u148 148),(R (R Z2193 u44 44) u171 171),(R (R (R Z3260 u95 95) u123 123) u125 125)⟩,⟨(R u71 Z322 71),Z1226,Z2394,Z3644⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u37 (R u1 Z1666 1) 37),(R u50 Z2650 50),(R Z3958 u62 62)⟩,⟨Z790,(R u101 Z1901 101),Z2847,Z4069⟩⟩,⟨⟨(R u65 Z68 65),(R u93 (R u85 Z1051 85) 93),Z2260,Z3317⟩,⟨(R u71 Z364 71),Z1358,Z2450,Z3753⟩,⟨(R u93 (R u77 Z631 77) 93),Z1753,(R u60 Z2667 60),(R Z3978 u62 62)⟩,⟨(R u1 Z814 1),(R u101 Z1939 101),Z2903,Z4088⟩⟩,⟨⟨(R Z164 u3 3),(R u7 Z1148 7),Z2329,Z3385⟩,⟨(R u26 (R u10 Z454 10) 26),(R (R Z1442 u90 90) u124 124),Z2487,Z3898⟩,⟨(R u7 Z710 7),Z1822,Z2753,Z3998⟩,⟨Z902,Z2028,(R u57 Z2928 57),Z4109⟩⟩,⟨⟨Z290,(R Z1203 u22 22),Z2368,Z3501⟩,⟨(R Z519 u3 3),Z1608,Z2613,Z3938⟩,⟨Z764,Z1868,Z2810,Z4036⟩,⟨(R Z943 u3 3),Z2061,(R u122 Z3195 122),Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4163 u62 62),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1000,(R (R Z2217 u105 105) u123 123),Z3293⟩,⟨(R u71 Z331 71),(R u57 (R u26 Z1239 26) 57),Z2408,Z3651⟩,⟨Z580,(R u101 (R u65 Z1692 65) 101),Z2654,Z3963⟩,⟨Z796,(R u37 Z1907 37),Z2859,Z4074⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u93 (R u85 Z1064 85) 93),(R Z2270 u124 124),Z3322⟩,⟨(R u71 Z369 71),(R (R Z1365 u28 28) u155 155),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3810⟩,⟨(R u93 (R u77 Z641 77) 93),(R Z1763 u114 114),Z2692,Z3984⟩,⟨(R u65 Z840 65),Z1958,Z2909,Z4094⟩⟩,⟨⟨Z181,(R u71 Z1165 71),Z2342,Z3412⟩,⟨(R u26 (R u10 Z459 10) 26),(R (R (R Z1524 u22 22) u29 29) u62 62),(R u57 Z2499 57),Z3910⟩,⟨(R u7 Z723 7),(R (R Z1840 u44 44) u164 164),Z2781,(R Z4004 u22 22)⟩,⟨Z917,Z2034,(R u60 (R u57 Z3001 57) 60),Z4114⟩⟩,⟨⟨(R Z295 u69 69),Z1210,Z2372,Z3550⟩,⟨Z526,(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2619 u179 179),Z3943⟩,⟨Z772,(R u37 Z1879 37),Z2817,Z4040⟩,⟨Z950,(R u57 Z2076 57),Z3225,Z4135⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z1011,(R Z2221 u123 123),Z3300⟩,⟨(R u7 Z339 7),(R u57 Z1251 57),Z2418,Z3666⟩,⟨(R Z593 u74 74),(R u50 Z1724 50),(R u60 (R u50 Z2658 50) 60),Z3968⟩,⟨Z800,(R u37 Z1913 37),Z2875,Z4079⟩⟩,⟨⟨Z153,(R u85 Z1109 85),Z2276,Z3327⟩,⟨(R u1 Z401 1),(R (R (R Z1390 u89 89) u95 95) u123 123),Z2465,Z3823⟩,⟨(R u10 Z664 10),(R Z1788 u3 3),(R (R Z2699 u114 114) u124 124),Z3988⟩,⟨(R u26 Z866 26),(R u37 (R u7 Z1974 7) 37),(R u57 Z2920 57),(R Z4100 u62 62)⟩⟩,⟨⟨Z186,Z1182,Z2356,Z3427⟩,⟨Z496,Z1562,(R u50 Z2560 50),Z3919⟩,⟨(R u71 Z736 71),(R (R Z1844 u44 44) u164 164),Z2794,(R Z4008 u22 22)⟩,⟨Z922,Z2051,(R u57 Z3011 57),Z4118⟩⟩,⟨⟨(R u7 Z306 7),Z1217,Z2376,Z3604⟩,⟨Z540,Z1650,(R (R Z2642 u113 113) u123 123),Z3948⟩,⟨Z776,(R u101 Z1889 101),Z2832,Z4045⟩,⟨Z961,(R u10 Z2135 10),(R (R Z3232 u64 64) u191 191),Z4140⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2292763 ok2292763)
