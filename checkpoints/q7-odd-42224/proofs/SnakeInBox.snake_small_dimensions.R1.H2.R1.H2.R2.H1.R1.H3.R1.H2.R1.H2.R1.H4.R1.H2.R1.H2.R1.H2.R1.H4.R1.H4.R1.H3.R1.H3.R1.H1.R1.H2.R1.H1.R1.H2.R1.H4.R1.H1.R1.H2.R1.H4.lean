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
private def s2292763 : Store4 := (node (node (node (node (node (lf 155653) (lf 101716705222821) (lf 119311307448473) (lf 3162383)) (node (lf 1433745) (lf 417827) (lf 53332488618016) (lf 11275395112)) (node (lf 17593863946248) (lf 5167980613) (lf 128108541313192) (lf 12215222326)) (node (lf 123708011454623) (lf 13758931085) (lf 1007735) (lf 131954818023496))) (node (node (lf 73733) (lf 1053937981860438178) (lf 53332555767885) (lf 3326241)) (node (lf 10805715085) (lf 101167352037526) (lf 7181492323) (lf 85772107743256)) (node (lf 14698111123) (lf 127008023060679) (lf 132507057873069) (lf 13087719478)) (node (lf 3615787041520735256611) (lf 62128917192781) (lf 8523800679) (lf 17047347326))) (node (node (lf 40134925950981) (lf 1433771) (lf 139103053717709) (lf 3211591)) (node (lf 696339) (lf 2089153) (lf 130857454854310) (lf 139648178307096)) (node (lf 2080595991) (lf 7969930299079227113608) (lf 69826438324271) (lf 116561118134336)) (node (lf 92370051022980) (lf 8855378520966094717072) (lf 69827176611950) (lf 131956831289446))) (node (node (lf 95117487743109) (lf 132503030849709) (lf 123710025195735) (lf 3162463)) (node (lf 10256632915856673923090) (lf 4362567728) (lf 925801) (lf 139648446742556)) (node (lf 53328528793625) (lf 1925315) (lf 62129856946225) (lf 15033172035)) (node (lf 127004935774371) (lf 531472590289027094) (lf 1157564758318907584) (lf 127004935774371)))) (node (node (node (lf 1161964990027153412) (lf 8560081976655523119240) (lf 1008925627771322520) (lf 3293455)) (node (lf 1433759) (lf 499763) (lf 123709890961617) (lf 1105987)) (node (lf 119309428072601) (lf 5704818693) (lf 8255283307) (lf 13423181896)) (node (lf 106113677893777) (lf 8707854109071898083468) (lf 1007715) (lf 14228774996))) (node (node (lf 565253) (lf 792728653582860428) (lf 123709890978005) (lf 3326247)) (node (lf 14026940553) (lf 106115288604825) (lf 59380608024644) (lf 105563317338136)) (node (lf 4093911069) (lf 1646665) (lf 132507057627309) (lf 116560447045686)) (node (lf 93469629776035) (lf 62127843385361) (lf 7986798647) (lf 131955623329876))) (node (node (lf 9740061028098951421956) (lf 35737416622121) (lf 9298167940976811344076) (lf 3162443)) (node (lf 237573) (lf 17114341551) (lf 130857387475110) (lf 105563585773596)) (node (lf 10805829787) (lf 8560262142083443753096) (lf 132507192090855) (lf 131954281152576)) (node (lf 30239321546787) (lf 5704933395) (lf 17249067247) (lf 139654083887216))) (node (node (lf 112711552966797) (lf 106114751766697) (lf 140202699612375) (lf 3244397)) (node (lf 100615985504407) (lf 12953526449) (lf 860201) (lf 11274838056)) (node (lf 53328528777233) (lf 5436448837) (lf 508967238012370992) (lf 16107044931)) (node (lf 127005875298467) (lf 122060287959190) (lf 3219847) (lf 127005875298467)))) (node (node (node (lf 1597573) (lf 1400875) (lf 4501428942933745877018) (lf 3211543)) (node (lf 1187857) (lf 1499191) (lf 8302034753247350751392) (lf 1695879)) (node (lf 972878685320454294) (lf 954875284611965122) (lf 15906726059) (lf 14362706006)) (node (lf 123705863905425) (lf 778319) (lf 811059) (lf 15034081376))) (node (node (lf 13221601413) (lf 1062946280693858444) (lf 121510733455517) (lf 3326257)) (node (lf 7674638256168252833928) (lf 105565532782744) (lf 59380607778852) (lf 10201194520)) (node (lf 121506572230797) (lf 360328107062231048) (lf 1957999) (lf 131953610063926)) (node (lf 303139) (lf 101553901350691461298487312) (lf 1702429936633856090) (lf 126458199326806))) (node (node (lf 92919001325701) (lf 62126769446953) (lf 69825498701915) (lf 3342667)) (node (lf 10182981046451145162756) (lf 2089143) (lf 7047274569) (lf 10469629980)) (node (lf 10671579287) (lf 876635) (lf 132507192058031) (lf 13423370312)) (node (lf 56628540153895) (lf 6241820741) (lf 141304359002337) (lf 56628540153895))) (node (node (lf 385041) (lf 132504104607917) (lf 1843297) (lf 3309935)) (node (lf 118209782145171) (lf 565315) (lf 62129453998121) (lf 13892911144)) (node (lf 53330676293649) (lf 7315497029) (lf 132507192074417) (lf 17046683715)) (node (lf 8486322024707295297670) (lf 123709622509781) (lf 3285391) (lf 8486322024707295297670)))) (node (node (node (lf 1597587) (lf 11611234467) (lf 122060556427418) (lf 3178785)) (node (lf 3288604689) (lf 531454995955236886) (lf 9445746396616225063072) (lf 15436144742)) (node (lf 87421711769747) (lf 56630687899719) (lf 7584194667) (lf 2064556)) (node (lf 8265006124671624741008) (lf 1827023) (lf 1040503) (lf 16107823216))) (node (node (lf 1237127) (lf 7449485359) (lf 123709890928797) (lf 3326269)) (node (lf 10335994003) (lf 173727132655644) (lf 4353927054535982596134) (lf 123155503644696)) (node (lf 120956816408716) (lf 468418346611146760) (lf 69826572574823) (lf 13087801408)) (node (lf 303109) (lf 123709085524113) (lf 140754468831452) (lf 126458870415456))) (node (node (lf 110511187435657) (lf 11216124826914795094032) (lf 69825364451415) (lf 3342673)) (node (lf 47832447000599) (lf 17114259615) (lf 62129454243881) (lf 123155772080156)) (node (lf 14966579351) (lf 1925325) (lf 140203773452463) (lf 14227767363)) (node (lf 10846928735012546469922) (lf 1761367) (lf 141304224686273) (lf 10846928735012546469922))) (node (node (lf 647215) (lf 132503030800529) (lf 53332622934096) (lf 3219847)) (node (lf 2214797335) (lf 1614019) (lf 128108608430249) (lf 126455112319016)) (node (lf 106113677910173) (lf 15906513101) (lf 8892402629997261095088) (lf 116561655005256)) (node (lf 468400752277372964) (lf 123709622509721) (lf 3178761) (lf 468400752277372964))))) (node (node (node (node (lf 286725) (lf 128105521160357) (lf 123709622395033) (lf 3211535)) (node (lf 1695889) (lf 417811) (lf 123710025212121) (lf 1409159)) (node (lf 119307817394327) (lf 5704851525) (lf 131957033337000) (lf 12886310976)) (node (lf 88521223381137) (lf 15906611405) (lf 974947) (lf 16913072200))) (node (node (lf 2483101701) (lf 95119232770189) (lf 53332555767837) (lf 3211559)) (node (lf 14026940557) (lf 106115288719529) (lf 6913024035) (lf 92369177608216)) (node (lf 981871590655615122) (lf 7896134315035445444742) (lf 139104127639725) (lf 109963377180726)) (node (lf 11208532131) (lf 53331750395921) (lf 8523800663) (lf 117661971955796))) (node (node (lf 22541666230281) (lf 1433767) (lf 121510330736797) (lf 3227975)) (node (lf 237593) (lf 12953510063) (lf 1071984270166769830) (lf 92369446043676)) (node (lf 6375596059) (lf 8560226109437932765320) (lf 69826438291503) (lf 117660629778496)) (node (lf 94569275629700) (lf 8855446076609906966672) (lf 69827176611934) (lf 16913317990))) (node (node (lf 95118293082253) (lf 106114751783081) (lf 140202833862875) (lf 3318163)) (node (lf 10256777031044749778962) (lf 4362567712) (lf 7584161865) (lf 11544100904)) (node (lf 53330676293663) (lf 1925339) (lf 62129856716849) (lf 15033983072)) (node (lf 100617059377319) (lf 531476438915268630) (lf 3162371) (lf 100617059377319)))) (node (node (node (lf 1106053) (lf 8560118005452542083208) (lf 1794139) (lf 3326223)) (node (lf 1695903) (lf 417829) (lf 123709890896033) (lf 1597575)) (node (lf 119309428007049) (lf 97926090784102505085681668) (lf 7449960547) (lf 1409103)) (node (lf 123705863938193) (lf 1695823) (lf 1007699) (lf 14362001487))) (node (node (lf 4630814725) (lf 1062946280693907620) (lf 139103322218715) (lf 3260715)) (node (lf 11879587985) (lf 105565532897448) (lf 59380608024612) (lf 10201096216)) (node (lf 6241394717) (lf 44535120453701) (lf 139104127393965) (lf 117659958689846)) (node (lf 1351717) (lf 62128917192721) (lf 7986667575) (lf 16913170516))) (node (node (lf 9740205143287027277828) (lf 62125695688745) (lf 8265136760400524181660) (lf 3195211)) (node (lf 5704491013) (lf 17114341535) (lf 1908841) (lf 10469531676)) (node (lf 10805829783) (lf 647245) (lf 140203907735787) (lf 16913006656)) (node (lf 56627600613411) (lf 6107619411) (lf 17114718431) (lf 17047715966))) (node (node (lf 918820095555379332) (lf 97318390276241) (lf 8265145767599913156766) (lf 3211631)) (node (lf 118208171548823) (lf 17248559265) (lf 7047028777) (lf 13087604776)) (node (lf 53330676293661) (lf 6241787981) (lf 508966138500743216) (lf 16107724912)) (node (lf 127005875364007) (lf 118761685827734) (lf 3227907) (lf 127005875364007)))) (node (node (node (lf 1204359) (lf 163834346455083) (lf 14967087323) (lf 3227927)) (node (lf 2214731785) (lf 30239925518358) (lf 9445746397716005191840) (lf 14228185172)) (node (lf 972878684850667656) (lf 918844288368394372) (lf 16040943787) (lf 15033794656)) (node (lf 123708011454617) (lf 909391) (lf 679987) (lf 15435874383))) (node (node (lf 13221798021) (lf 1433647) (lf 139103053766813) (lf 3244349)) (node (lf 1204243) (lf 1400987) (lf 1892455) (lf 13892780056)) (node (lf 87971467575436) (lf 3837283095438648967176) (lf 62129856929895) (lf 16912924726)) (node (lf 2751766533) (lf 132506252353741) (lf 17249050861) (lf 131955757547606))) (node (node (lf 110511187370117) (lf 62125695639569) (lf 69825498701911) (lf 3178833)) (node (lf 1237015) (lf 2089135) (lf 7047274537) (lf 13892812828)) (node (lf 1302683) (lf 12175328519692063703106) (lf 140203907735727) (lf 1695811)) (node (lf 30239724199971) (lf 50583239802948) (lf 141304359002305) (lf 30239724199971))) (node (node (lf 647185) (lf 132503030833297) (lf 53332690051105) (lf 3342703)) (node (lf 6715326495144419672198) (lf 581699) (lf 7047028777) (lf 116559507521576)) (node (lf 87045020344130017658339344) (lf 7315628109) (lf 141303419314353) (lf 17047249022)) (node (lf 1384489) (lf 119311441764553) (lf 3293443) (lf 1384489)))) (node (node (node (lf 1597603) (lf 129204227498147) (lf 1810525) (lf 3211553)) (node (lf 5436088337) (lf 64874877337622) (lf 843875) (lf 16107233392)) (node (lf 10671595675) (lf 12027664488512367419458) (lf 7584194637) (lf 17047060606)) (node (lf 1335331) (lf 1958095) (lf 974951) (lf 2064463))) (node (node (lf 1368199) (lf 7449468967) (lf 139103322218701) (lf 3350935)) (node (lf 204819) (lf 1581239) (lf 4353900032388126785574) (lf 126454038577176)) (node (lf 120957017759884) (lf 128107668906183) (lf 62129856897071) (lf 109964048269376)) (node (lf 95119098552483) (lf 132505178546321) (lf 2089087) (lf 131956428636256))) (node (node (lf 110512261177481) (lf 11216124835161333678096) (lf 69825364451359) (lf 3195229)) (node (lf 30238650327059) (lf 1144019870683611294) (lf 7047274569) (lf 126454307012636)) (node (lf 1826975) (lf 1794255) (lf 9372026984762365821102) (lf 14228676692)) (node (lf 10847144907794660253730) (lf 52232641372183) (lf 141304224555201) (lf 10847144907794660253730))) (node (node (lf 1216014783430770704) (lf 132504104607889) (lf 53332622934048) (lf 3277179)) (node (lf 1677910025) (lf 1630403) (lf 132506789159081) (lf 131952670539816)) (node (lf 123705863954589) (lf 14027432077) (lf 9445818464107209818288) (lf 117661166649416)) (node (lf 468396903785332744) (lf 119311441666201) (lf 3211529) (lf 468396903785332744))))) (node (node (node (node (lf 286739) (lf 128105521225897) (lf 1008925627905638600) (lf 3244303)) (node (lf 1302663) (lf 3691405347) (lf 123710025212113) (lf 12214919222)) (node (lf 101715094462601) (lf 4899512325) (lf 1925227) (lf 1409091)) (node (lf 106113677893785) (lf 14832738445) (lf 974931) (lf 139651399532616))) (node (node (lf 4630585349) (lf 130304007577765) (lf 12839366271999406604316) (lf 3227943)) (node (lf 10805715081) (lf 106115288719513) (lf 7315677253) (lf 11543969816)) (node (lf 1286173) (lf 8486430125394151096454) (lf 139104396091597) (lf 12214460470)) (node (lf 11476967587) (lf 62128917192777) (lf 8523800631) (lf 123159530176596))) (node (node (lf 40134926016521) (lf 1958063) (lf 139103053717661) (lf 3260743)) (node (lf 204805) (lf 12953510047) (lf 127558852591782) (lf 11544002588)) (node (lf 6375596055) (lf 8560262138234951729288) (lf 110620845065368920025317422) (lf 123158187999296)) (node (lf 1368103) (lf 5839167571) (lf 69827176546398) (lf 139653412798566))) (node (node (lf 95118293049477) (lf 132503030849705) (lf 140202833862871) (lf 3342687)) (node (lf 100615582834835) (lf 4362469408) (lf 7584161833) (lf 100066832859176)) (node (lf 53328528777241) (lf 1053962173398220994) (lf 508967238281003088) (lf 15435874371)) (node (lf 127005338443943) (lf 122060287959238) (lf 3187075) (lf 127005338443943)))) (node (node (node (lf 1204357) (lf 8560118009301034123400) (lf 6376104027) (lf 3178773)) (node (lf 1695919) (lf 499749) (lf 123709622460577) (lf 13422878792)) (node (lf 828750302635278472) (lf 112713432342661) (lf 8255299691) (lf 1695916)) (node (lf 123708011454621) (lf 663631) (lf 1007667) (lf 14362992726))) (node (node (lf 11074084997) (lf 1062946280693907596) (lf 123709890977949) (lf 3178801)) (node (lf 14027071633) (lf 105565532897432) (lf 57181181870116) (lf 13087473688)) (node (lf 6241624093) (lf 44535120437257) (lf 1135039063399416012) (lf 123157516910646)) (node (lf 2751766563) (lf 101553310987325458780586000) (lf 8523833451) (lf 139652204838996))) (node (node (lf 84122371432581) (lf 62126769446959) (lf 1826911) (lf 3244363)) (node (lf 696349) (lf 1499311) (lf 7584161895) (lf 13087506460)) (node (lf 1319071) (lf 745551) (lf 132507192090799) (lf 139650862661696)) (node (lf 30239724216359) (lf 1744981) (lf 140754603065566) (lf 30239724216359))) (node (node (lf 918828891648401540) (lf 132503030833321) (lf 9371954918371161129118) (lf 3244399)) (node (lf 118209782161559) (lf 1153027619828400288) (lf 7584161865) (lf 109962437656616)) (node (lf 53328528744465) (lf 7315529805) (lf 132507192107241) (lf 2064451)) (node (lf 6715398561535624495238) (lf 999917878962077846) (lf 3252619) (lf 6715398561535624495238)))) (node (node (node (lf 1335431) (lf 11745468587) (lf 14832853147) (lf 3277079)) (node (lf 3288473609) (lf 64874877435942) (lf 9445746397716005126304) (lf 14362402902)) (node (lf 7969822190145161576584) (lf 954875284410613892) (lf 130857723322538) (lf 15436447846)) (node (lf 123708011454609) (lf 1712335) (lf 549504032302579762) (lf 15436734566))) (node (node (lf 882795696314450053) (lf 3288719403) (lf 123709890928845) (lf 3277117)) (node (lf 188435) (lf 1392794) (lf 61029808136231) (lf 116558433779736)) (node (lf 120957017759898) (lf 468414498119122952) (lf 69826572574827) (lf 139650191573046)) (node (lf 335909) (lf 132505178579089) (lf 17249050845) (lf 16913186902))) (node (node (lf 110512261111941) (lf 62126769446929) (lf 53332690001951) (lf 3211601)) (node (lf 30238247673875) (lf 2089119) (lf 7584161895) (lf 116558702215196)) (node (lf 14966579355) (lf 1695949) (lf 140203773485287) (lf 1597519)) (node (lf 56628540137507) (lf 14832836821) (lf 141304358904033) (lf 56628540137507))) (node (node (lf 385055) (lf 106114751733905) (lf 53332689952801) (lf 3252619)) (node (lf 7896026205551422750854) (lf 680003) (lf 132506789404873) (lf 117659019165736)) (node (lf 87046200935750735069642768) (lf 14027432133) (lf 9445818464107210014928) (lf 13422420040)) (node (lf 26940786663461) (lf 119311441764505) (lf 3326211) (lf 26940786663461)))) (node (node (node (lf 873787397950718084) (lf 15772000427) (lf 53332555817045) (lf 3244321)) (node (lf 5436219409) (lf 12416639143) (lf 876643) (lf 2064519)) (node (lf 10537361555) (lf 12027736546106405347394) (lf 1639371844329750604) (lf 105565330604086)) (node (lf 2617548835) (lf 1712209) (lf 974935) (lf 2064591))) (node (node (lf 1630343) (lf 1450159) (lf 123709890863261) (lf 3178821)) (node (lf 237587) (lf 1581231) (lf 131407143297191) (lf 131951596797976)) (node (lf 2214846487) (lf 128107668906181) (lf 69826572574767) (lf 12885549120)) (node (lf 95119098552453) (lf 132506252353681) (lf 69827243663455) (lf 16913268832))) (node (node (lf 110512261243017) (lf 97318524526761) (lf 69825364418591) (lf 3277149)) (node (lf 47832446984211) (lf 1581121) (lf 7047274537) (lf 131951865233436)) (node (lf 1318945) (lf 1925327) (lf 9372026984762097385646) (lf 14362001475)) (node (lf 10847144912193109418018) (lf 531476438915366982) (lf 141303419248833) (lf 10847144912193109418018))) (node (node (lf 1187975) (lf 8855301943827497287824) (lf 436900847076114464) (lf 10201653272)) (node (lf 18143619768329) (lf 1613893) (lf 131957033582792) (lf 16912810024)) (node (lf 106113677910169) (lf 14832738501) (lf 9445818464106941382832) (lf 123158724870216)) (node (lf 468400752277372936) (lf 123709622493385) (lf 3227913) (lf 468400752277372936))))) (node (node (node (node (lf 548899) (lf 6789194545579406164104) (lf 977398781112287384) (lf 3260687)) (node (lf 1433735) (lf 3691405331) (lf 123710025212065) (lf 12886007872)) (node (lf 119307280507017) (lf 5704884293) (lf 7449976939) (lf 1597612)) (node (lf 123705863938201) (lf 15906480269) (lf 974899) (lf 14227767375))) (node (node (lf 303109) (lf 130303739076749) (lf 12839352759550854397980) (lf 3309863)) (node (lf 11879456905) (lf 101717107875993) (lf 7315431461) (lf 100065759117336)) (node (lf 4093878299) (lf 8486466157489704943750) (lf 139104396091565) (lf 13893025846)) (node (lf 11476983971) (lf 53331750363153) (lf 7986798679) (lf 126458065109076))) (node (node (lf 40134926082057) (lf 1450033) (lf 139103053652125) (lf 3342663)) (node (lf 696345) (lf 17114341559) (lf 1071984270166769830) (lf 100066027552796)) (node (lf 423355959239458838) (lf 8560262142083443769480) (lf 110621361574202983892762670) (lf 126456722931776)) (node (lf 25841275035683) (lf 6107603027) (lf 69826908110942) (lf 16913399920))) (node (node (lf 112710479093893) (lf 132504104607919) (lf 140202833862815) (lf 3178861)) (node (lf 118207768879251) (lf 35738154827808) (lf 860233) (lf 105564391079976)) (node (lf 35736342732817) (lf 1679437) (lf 508967238281003056) (lf 15436636262)) (node (lf 127005875314855) (lf 999917878962077846) (lf 3195139) (lf 127005875314855)))) (node (node (node (lf 1335429) (lf 8560118009301034107016) (lf 8255168603) (lf 3162391)) (node (lf 927837191354318982) (lf 4026941476) (lf 9445746397716005191888) (lf 1105999)) (node (lf 972865490711134344) (lf 117111747289221) (lf 16040960235) (lf 14228488276)) (node (lf 106113677861009) (lf 647239) (lf 811091) (lf 15033172047))) (node (node (lf 11074117765) (lf 1062944631225090188) (lf 139103053766869) (lf 3309873)) (node (lf 14027202705) (lf 101717040758936) (lf 59380205125668) (lf 109961363914776)) (node (lf 121506840682651) (lf 468418346611163204) (lf 1080994218401956012) (lf 126456051843126)) (node (lf 2751766563) (lf 101553901283135817486237712) (lf 8523833435) (lf 123159664394326))) (node (node (lf 92918464454789) (lf 35737416572945) (lf 53332690034775) (lf 3260747)) (node (lf 696325) (lf 1499295) (lf 860263) (lf 109961632350236)) (node (lf 14966595743) (lf 876623) (lf 140203907735783) (lf 13422362691)) (node (lf 56628003282983) (lf 5704933445) (lf 141304359002353) (lf 56628003282983))) (node (node (lf 253969) (lf 106114751766673) (lf 9371950412022486253726) (lf 3285391)) (node (lf 100615985488019) (lf 1597507) (lf 7584161833) (lf 11274936360)) (node (lf 53330676293657) (lf 6241755205) (lf 132507192107217) (lf 2064579)) (node (lf 8486285992611741450374) (lf 122060220711062) (lf 3260675) (lf 8486285992611741450374)))) (node (node (node (lf 1335443) (lf 129204361732267) (lf 14967070875) (lf 3326231)) (node (lf 5435957257) (lf 64874877435926) (lf 9445746397715736690848) (lf 15033491552)) (node (lf 972878685320454280) (lf 1630279) (lf 1941613) (lf 16107536496)) (node (lf 8265006124671624773776) (lf 1695943) (lf 2072789) (lf 16107044943))) (node (node (lf 1122439) (lf 3288719399) (lf 139103322218709) (lf 3309885)) (node (lf 10403111059) (lf 4362575901) (lf 4353927054535982596166) (lf 117657945423896)) (node (lf 990879889489084556) (lf 468418346611163144) (lf 62129856929839) (lf 12885450816)) (node (lf 2751766533) (lf 132506252353737) (lf 16980484317) (lf 139652339056726))) (node (node (lf 92919001391241) (lf 11215908654132681310224) (lf 69825498701855) (lf 3244369)) (node (lf 30238650343447) (lf 17114259631) (lf 62129454243913) (lf 117658213859356)) (node (lf 1302679) (lf 1794253) (lf 131407411994799) (lf 1695939)) (node (lf 56628540203047) (lf 120960776315076) (lf 141304224686305) (lf 56628540203047))) (node (node (lf 647199) (lf 132504104607913) (lf 53332555735073) (lf 3187075)) (node (lf 1253401) (lf 811075) (lf 132506789404841) (lf 123156577386536)) (node (lf 88521357631641) (lf 14832771277) (lf 9445818464107210014896) (lf 13893173320)) (node (lf 26940786647049) (lf 123709622509769) (lf 3350935) (lf 26940786647049)))) (node (node (node (lf 1089541) (lf 15771984035) (lf 53332555816989) (lf 3277089)) (node (lf 9731940489) (lf 12416639127) (lf 811043) (lf 17046757502)) (node (lf 14698127515) (lf 12027736550504854511682) (lf 139104396091627) (lf 12214362166)) (node (lf 6644097059) (lf 53331750395977) (lf 974903) (lf 17046683727))) (node (node (lf 1122313) (lf 11745452199) (lf 139103322218653) (lf 3342661)) (node (lf 5704491027) (lf 1581215) (lf 130857454854342) (lf 16912678936)) (node (lf 6375612447) (lf 128107668971721) (lf 69826438324327) (lf 13893107776)) (node (lf 94569275629730) (lf 8265082710607389065360) (lf 572024230805094494) (lf 139653010145376))) (node (node (lf 86321394720901) (lf 106114751783085) (lf 105784551419033653416149022) (lf 3342685)) (node (lf 47832447049751) (lf 35738221944865) (lf 57731273269289) (lf 16912711708)) (node (lf 35736342749213) (lf 1794243) (lf 1974385) (lf 14362894422)) (node (lf 100616656707747) (lf 531476438915366934) (lf 1157564759124345056) (lf 100616656707747))) (node (node (lf 1302673) (lf 450611) (lf 53332622835744) (lf 10470088732)) (node (lf 2214797321) (lf 46734412161093) (lf 131957033582760) (lf 139649252048936)) (node (lf 123705863954585) (lf 15906480325) (lf 9445818463007429755056) (lf 126457259802696)) (node (lf 468400752277356552) (lf 123709622493337) (lf 3326217) (lf 468400752277356552))))))
set_option maxRecDepth 524288 in
private def p2292763 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21de2e7887690db133c436486585f621921d7c38d075d15161c985448a8f0e4c2a3445f8722117a185c2f106150eb61c683ac87630e341d848cf89ee233a480c395120118361cc860c87830e541e043bf872a0efa1e1c395078503d601c80f481e700e407941ef807607ba0f6c03b03d907c601d81f088db0e64236431185f20c42189c2f90625156e1cd855a8abb0e6c2ae446f873211ba235c39908d50c9e17d832686470bec191432585f60c92430c39910c1202e01c880a928714e424d84b891630c8445849418c2a181e303807a90d300244348610927f0f242ca452d8a5a08c249ec3430eed179e2f380089277013c1034939807e0c0c19a49378a72170248bc213122d24d606983ea8437086c115493386060cba498c303096120960558824925f1644255492d84d6023a130c27304c2023a400c0591001192e22685c286a70d4c2a2864b0cf219aa495c383070a08b2494c039006e0432493c0ed07cd2496076810e924706d43514921878e1652484c909052d247e181891d91ce0f4a48dc31707d517de1a985f70c41243e487807a923311e419583dc922f07240d049158b8214c426449138a62130a488c07b02e6243e30086770c3124361cc8395092d242e118851104510fb619083ec9213034c08849078bca18f2482c0d3007e043a303c66f0c0d240e1ed84ba92030ddc1e148ff8356145c11847f78b321fda47ec27f038523ee2ce859f0e5520061dd880091f309fc14a48f780c604ca47ac0c70d410c5617c831491e700e401b867f10aa19f2478c4f50a9e15f2477c27f0ff523b60ab80b891d70194474c1bd045d239e2c783cf0959239620983e49117166444548e381a60f7a470c2c50586023a401c80309e6136c37c480390061bb2131c27504c5237e16b82d9011d237602b80b091b70f141f048d9874a15aa46bc0d3089a0fa246ac1bb043208a2469c2190351234608e8134919f07942a884c0919b153c27a84c087970f2c22783dc9193018c46448cb90a6216c464c1830275178e33b85e30011231e11b8566918b0bf41e945fd8cea17f2461c54f097d23061c2806a917f149c11846518ca20d4a45ec1b509ca07fa45dc0c71173165c3d648b7874e0cda411c2a10486208a45ac69f0f42214a459c5970f9522c602e8344915f128425187ea915b0c8425f48ab81ae03543f948a98606223a453c44d07dd229606c85ab052d097e137825f011d1f8e12b87e300f5180e301807a91470c64450c49b096d227e034822e913b0ebc44dc07b0ca619dc30048998a56220244bc16b05cd22561d28480912703c415047f78b3e1cd2326c64d06a519261a987f70c9122461e283d2911f126c254488d81da0faa271c30309c612c2445c59b0f892226034813a910f06142dc83870275221627d857e8c9f166c2cf87c510e21cd22f8c3530be2193a441c1c509752206034823090ff074425d487d8b1212aa43dc569065e14c418b84c8900b087411747ff82fe20120e1c5a90ffd06fe0df800f038518360a780ab011d034600480d10bc619dc306487981d60fa243bc54b10eb147c2ba487388c20f92132c265011d099e13d8267011d17962f2864906a521c6076883090df14e422985c490db126c255486b852e0a5406e81d703aa1fca434c6790bcd219e12a83ab0ad5219619384f90645218e04a809305c9142e283850b095121860aa841708d9217e1e283de8b8f0cd404b832e8b8b171c2c085c490bb161c2c685c290b7018c4294859830a061c3a2485784ba081a42ac4031089214e16682cf011d2146121820c909f14e42b2484d823a02e2425c64b06a5212627c87468fcf0b4c3f3484784320ad2422c187021d17de2fb8650904f0af4413484388a6170a41cc2b5029a20e2420c43f030e0edc2018498907f165c36f483d85920b2c047483b841a068c10748398482023a41bc26d0a4e15fa41ac1e7041520ce30a86458cde1912418c32107d520be0ef82a0905b126c26784ac90570074414c2f905f60d12413c2bf011d209611e8823829a023a131c263011d20861a3834506ea0c5240fc193021d207619084c49037206c134826d0e91206e38182770e2d20661548269040d1d6e3ad801c902f1a4c3c4808e902b17443a2462b8cde18aa409c2770aed183e33b860e902301ec1a986030cf2192a407c42302d611ea406c1d109ba07e2405c151016e03ca404c45308f5201e0e884b8900b0644047480389ba1dfa305c07b0bee182a2f4c5e90f05200603180b08fff074414a47fd8b521f623fdc1b5051d1fe601f80b08fe305bc17145e98bd217b23ebc063046117a62e6854f0efe166c2cb87790d1a1ddc3a883250a96154c13f85e90fe21dea2f4c27f099e166c24d87770ea20a5c14a80dd01be075c0ea85e90a2e03342dc87d70d9d1fde2f286670a3917a634687770eea1d3c25581b90012179c2f4860300f602443f347f582d60b8a3f9c00900f6179c33c86028bdb0b4439145eb801217b42f547f187de1fbe06982968fdb0c1c3f5c00906a617ac33a864c8fd30aa417647e785aa023a3f2c07b04b21f8e30086770c591f86159822c8fbf062c0bd808e8fbb13dc0f3820c8fb70c0c1e9436186c200723ecc1d10972164414a47d78866111c1b247d583ae14ec25c47d381be11543e8c3df0b260a5a3e7c4e1099e1f023e6c4e10e61) (q (ReplayFast.packedGroup 6 0x18f62f1863d061520d6153883493a70c844e94a4d854e03a408a4a4b854e1f72524c1170296044a523c2a703ce083408b811302960992522c239046e12e2521c5910ff529062eb8836947706c40dc8a3a947f0a3c2c884ac947b06c42f54a3b817a179a51ac189146928e62a488ac946f1524260488184da220251ac179011d28ce1f983e4946304d4099838500d928be04a80970ad528b60c287e89457153c0ad85cc9453025c049847e944f0c641ee4a2584fe0a3a511c27f114928860d8828e943f0c641f1410182da040250ec1cd03921fca079c15901e5246e14c84bb01a6246a50dc5a511f1286613f82e1052a07d41474a17849e05c41734a1588aa113c40849cf889a273a509c92f051d28460da84b0941f13940da81f8941b136429d4a0b8a7a14d4408484f874a135c427453b8a7615a2504c0b501c1281e26b8319066d28162668a038b42280629c88a0928713344a149ff8b46228e29c88a293fb0bf425449fb874a11fa4fcc2b705c527de23a85688ac7158c4a985ad0b8127d617285c51086058c0b8853d0a6a16bc408896912a60dcc23c49ef8b5a27ba4f9c3c507b927c642e8294930b14644c249ef8b5e20424f6c5af0b7d254e1d589528b270364452859307bd25d60da897493d71074210896e93d30c6425b44f1874a13c42b449e782de0b924f2c18904ea0bb24f1c6370571137e18c84de808f094402349cf939e17324f0c16305c5277611f89dc93bf16943ad49dd834e0882132c27904c9276e18d89d98c8619324ebc1b509590d261db834893ab16342e0421f843e06a243fc285050e179a26fc4df10fe16440e1487f8b5221fa4e9c46507c927462d285c2939f14c425b49cd8b46114c2df49cb8952163c1e9426f84de1f5a2a6c54d0af5272609e814508f5271e11d823903f1271611c83529387127425449c18a9617324dfc64d093e17aa4dec6cb102126ee12482e093731934321881108ba0c6a4dbc1ad0bcd19561e383d2875f19541d749b58a6a17024d9c38d072211e207dc0fb03f526c617a82f107a526be32983ac835f127c0d7425b8c5a096a4d6c29512920a5a4d5c0650069261e4bf89871353146c32d49a78cd6151a44dc5670ad608ec44d83ac934b14c428a49a38f3a006c00880190e0d1d563c4875492bb25744d0c5270a561e6400d8011003200724cfc59d10bd06be0d784aa933b0eac2b449698ad625a41d58602804707e401181fc9337107423d49998ba6176c3df4815902a1d324cbc38d072615a24cac16f132518de004863693270e341c8847e93231e7c2e9873c931f0e842108478931b26343a685cf0e9126362e985d90f91262e09f85c293130e4c1c885be92d315ac2b383a112d1261e4bf84b1060e196a4c1c6f11305261628d864c9307004400d80190ce926060fa84ac8cb319641d7497f8a321274255497d8ad211d42e2497b8a6a14642b346598c2e19623aac0110ea9241e483830a92f30bb4162825e92b71cfc4ad494b8022252a4bbc2fd073a0d0a4bac49b09a612aa4b9c3af0bca194a4b8c7270036004400c86ea92df030406787ea92db0c0c256496b8bea257e20e84210ca10e7e1d3839f12bd25a629a865a9087168c42149378b4224da4b3c5f30c860c724b2c5a903a2134c24d84ba92c7149c2dc49618a2e16e24afc45108ae2042023c04709e207fa4aec70d0e2e14944a7c011129d256e00d801900221b324acc07b12af19c42a249558a4614524a9c3a110212546226831707cd253e00c801b0cdd253612882e49297006c00c86788eab006c3aa4949839a072445549478aaa12fa4a2c4e90ded05460a880b701e922be031822890cb1d843c787f29097155428a4773843206ec0ef81a88a5b00cc296476f80b20eec058476b85020a0c2f5476784de209a3b1c117021a0fd407a475f836a1b0a3adc27f052d0d7e090835e8eaf1e2410c821d00221d5600c86928ea3085410c8661011d1ce611682290a42006c00881c08c9f0fec327401d8d360072390c6970e711c1e34e87208d5b19f435646eb8d0a1c1a366c6870dd51a4e349875a8cff1a54366467b8d3219ea33cc67f0cf119de34f86768ceb1a0433a466f8d0619ba331c68d0cc51a2e1cb886486cb1a441b2463b8d1e18ea17dc03d05f50bbe34482ee864f0e5c1934323872e0c8a192c397064919863488660863f0e3c18f431d871e0c7218dc38f06350c7e179831e863b0bcc18e431b85e60c6a1b2c68b06c9006e00d8364802300441b2401980320d9200ec76b00391ce63b1801c8e431dbc00e46ad8d5a0072383c72100391bae39c801c8d9b1d7c00e467b8ece007233cc6cd003919de3b9801c8ceb1bac00e466f8e0e0072331c751003919863ab801c8c771d5400e435f86be007217dc2fb00390bbe177801c85f30be400e45f58c7617d231cc63b0c7118c631d86308c5318ec31446218c76188230bc63b0c2d17fe31d85fe80f7198c03d40098cc600222f7c66f0bdd189633a86248c2719d430946438cea190a32dc6791095179e33c85e68c1319e432d46018cee1802302c6770cc116c633d85b080f7182403d46018c0201ea2f9c60500f500262f980088bdf17bc00445f58bea0022435c5a710d51f4e2d587d286a70e4c1a9482985ee22ba327c5990c9d20864148820910f111c44347d58b521f52402c5231009) (ReplayFast.packedGroup 6 0xb940ff813d01fa21a606780c110d22822423c4ef05ca15a409d843f018e1efc36084f108ea1e144cf88710f6d077631b84ef048e025c0d581a303fe265c0fc8599044a066c172886302ba211c298853d0a7225bc3b689a503ba2a663ad89af819e030409e8a1c934b188c313898700f616bc4c5496f844e086456285151137133400d4847932e25fc2cc8567150a17044be851b0b1216bc25682f1060617944d7463781f200545628219044e091c04b8225037606ac0cd86ef0dd21bf437986ff09c21664412897f099a006c28a85310ace170428d85af12dd025e0d18ac50432089c1178517159e1f2c04b86fd125a046c15a40978b3213843b6879b0ad6159c29e85390f8606a40e281e903fa008c3998097052a0a6c172887f027a180a0d1c1a3002a2b1410c82270e961d3415a8153125a1b9c567822d048e209427085990e6e1cf43a58125036a25fc266801b134a159c2e0851b0b1a16bc14785f10c6a0ae2266c4470275068e07c8015158a0864113819b024a0b743b388d5045a2b3c11685170f561db437e84e915ae284452183090572030431b40f9802a2b1410c8227033604941e68597099a2b7456d81a3035206ac423822d0e72145c3cd876d0f8e13a407c87cb0b322b5c508858914861704014853d065a1d2c15c82bb104e18cc31a8733012217ac30380db0eb50cb62e1825105ca283c0ff856b0136262c196836908ea226a07cc4e90eda0b04168874b0e6609442cf82e50eb607fc05a80f91531211e00a8227104a211c0a98261043213340d181a9044a1d9c1238add15b6165c562874b0f8e13a456f82d10f960b9409d843908861ef400d89a512f92b7e10c8015044e20944238153099a2b140d181a9044a2b34425801b088604ea0d1c4cd15ba089c56d8597002a08640e281a30452091c423815304c2283c3e34add83c2234a56dc5970df92b66506863c925b00544964ad7845a08a428b81ab095513361138015108e054c266892d925a2352266c597099a06d437e4a6f836a1bea266c59715a229bc00a8ac50432089c4238ad10a2e08b40a9823d011e02bc26686fd0f86126c47e84ad0e660bf4168855d0a2a006c1c4c443071129be2cb87c714de1f0a56ac94d0f8d2b4610c82b502a6089c00a8ac504c22b4439c4ad38dee09443dd4a5b85ca05bc35f422784320054562806900c6006c41387e7056a054c42982db14b60914113851495a3086400a81bb115e0ad452d8153011d2b3e295852300351ce611685290e712b3611e8acc899b133426984e50f81133637d84cd0df12b363b382da9597011445b4ac9801600543314ac781921daa562c11f108d276e4ed84b6958715f41bc857684df09bc3808aa30e652b0608f8136957f147c2dc4ab780ca08c2137c733088a1ca41378185157909be39985d9087e111c55b843312e22afc0d581b50dca1c0413b822b04de144c2bd857709f60efa55fc41b0e6611143948abd0bb210cc2238971156e1a14393882704f628b43728abf09d2247c3914abf8ede0eec098857b0a260ad255ec0c70d4d2aee13b82ec956f0e0c55b4ab9842a08a255bc433156b147c4b841b383662ace0d685ea956317fc3234aaf88ca0fe42494aad827a0734487c90f02e92aae42e81c291a706ec4694a9d856a056c54e4aa98a5214844d14aa7823e04e2552c21d0a42152428a4a87823e1062542c4e10ad1291e15480570219158e1c685628203010c08049b985e626e2296c30f0a59276e17989da93eb114c4fa489b932e226a4dcc391137128e627b8a46942b0adc44b452d806214b2506c2f1150d0e7e1c8839e8b47168c5424a0b8726282a4a9c38d12a527fe1c88a148fa316ac3e845938b56164a4edc39113b518f6178863c937b1b444de482394fa208a438c3fb10e1092e1258a0c927713344ff48818a522202454c26b1275134626888a8934313d451c49998a46268240ac99910292a8e2ec8962929f1c344a7468b807a1a2a193c03d064d0c9601e8324954304ec09a8065023a19da110c7a1002208821a4c40306912a7e0d381ee89b3136412881f8953b090416d496d893613444b64a9b843a0ad254cc02101a1135e1d284d7065d2a5e1d2832e936f0a3c06489b6860b0c140dc84ac84431e8400d80190ced048629185b8802f048400b836304420ad249dc1bd127527f628b89fc903b079c27c881c93b7114c22889da952b13e42604323807a0c8a549c4470b712a4613a804f041d2a3e07883ee951b0e9c0b8848095170e9c23f4a89823a04e2543c301060a1faa542c4531507210c2c583dc82af055c1504a8182b60fba53fc86107dd112e1ac844a8b97172c1f74a7d807200ec1504a7b84d6013c53cc1bd041d29de0f382a094eb16842a185c088970d8c2254a738c621942110c241044129c62d2860308ae170a537c49b099a12aa536c5a1128529ae1cd83990b9929a602e820e94cf130419d84c894cb003400b81c094c70d8c28982b5016e048a530c0cd01861ad2496c23d1259297e15b874a92971b4c4a54a5d84a20b82263c4f90642131a52dc241048606a210dc5210435084e270827f11de0ae406080cf0c6618d42f5862b12fe072424f81a103f208d4109441f883e114423d4a59838a081a52bc3a508f126fe24e89be94ab145c529c41b0b712946094812d0901293e20f845108f1))) (q (ReplayFast.packedGroup 6 0xd543c68789011601ac4d2872680d701ac1cc873f05c2093412a892d1449022e1aa87890f1a022c1cb8395018e0a3414486b307160bf4181877707f601741a0438b81160e5c1cd882d0f2a13240e281e7052a1c9a1aac78907321cfc035879d0ea60e2c1e280cd019e0304369858707a6106c38684e106aa0a344bf84ad0962162424f851706e617d42f585b90c9a257c20687910b8617443d043558836022c17082e3048e05741aa813b00ca19844d38add0a2e223c3ca458787321cfc035858705c20b8c12a824d05fa031c35980c1019e022c3a9839707160e54181877700ba0d04201879102c6180c2f985e70ed628822c3c2fd019a1b4c06386b3019e022c0358397072a0a242c3872705a21e84181877700ba0d0c1a084f908061e5443787908b0f0e6439f829701be034c17e808b00d61d4c1cb838b072a0c0c3bb805d0686215427c87910f2a21ac0b8825505c912fe0b8825505cd0e661cc82c10f410e661cc878d05761c9c54c875a87330e6415d872687331bc41cc86b301b21d6a1ccc79d07320e542c386d30bb6235c1ff84be8de301ac1cb839b0f2221bc3ca82bb0e4e1d4447c46398c720ae21aec5f50c8d0d6e05d80c50be9022e04586f086ab05741ad835d06aa106c09588d1129524b6013875307160b8c3ad88f9016a04f444dc19d0fe51fe603281388ea3071426444918b32167c3fc87a0842707444a1408b8f3a1d442cb8789024a1244393806b01161d4c0da82128ea30d741ad835512961e742cb84bf819a1e22248c08b05761cfa046c45310bd022e3ce85970f121e7404587270ea20e6c16887a1011a01ac12881f30abe0e5c4a682e109220fe4201878d0eee140c49d84be892305741ad835d072a0e641aa8491087e04a44a5408d80d6094427787910ea60e2c16887a113ea2b7c3c6408b8f3a226c3c8808b0f421744535408b85220b74046808b0b760b6a486c0650275226e035859f04a21d4c1c58a0f117a00844a6875b10c602d40b18a1c908f17f4025479988a6203a0f6c49f0341069e0d381ec80d701ac3ce44bf897e1e52035c06b108e1e641ca839b0af2091c1cb870d04da1bc42cb84bf0f121e5427481b5105a07fc17e8303007e24f2348c589097107f60e781fc80d71e7403588470f32175c1ad835d06aa165c3c48659019a252a32cc43f0b7101ae3ce859700d5020e15b87f480d71e443c4890d0e1a01ac39384cb0f321e74423875307160e541cd80830af616e4123826d08361bc453587a1036a277c50d81ff019e030417289c901262872041c90d0f321e74386806b05ba023404585cf05b501ae3ce8adf00d61e643c8889b0f420a443c684530cb211ec0b780828cb31e6444d87a10356132c2cb8789108616241e884ac81071e443c684530f3224b423d817102c6020c2b9c58b0b85020e23c8799125a0f7c2cb878901062242035c799125a1e4444d87a10522211c56f878d08a601ac2b985b90b2e106c3c4847b08f222444cf80c702e2058c041c303060e1964504406b908e0d6c041835d06aa08c4570894b00d60adc006869095c3211c11582190462114c0328661023a210c2c583df01a602e256fc5970f1226964d280ed0ea3031c35946918d220d6c045808306ba0d5417082e3048e05ac1158231129601943a84ad1809617f42f94acf8ed60a3a566c11d053e02e2562c24705c12af60b8860a956f074413e4a9981a626924d7c1bd156d269e348808b010619843a881bb0455243639f88470f320e541cd890d0f3926961cb839907dd25f618280d092df08dc0fd490d8bb224342bd492d8b32226c3d0490d84e21c3246bc193121923560da81fa9137173c535484786b60d744ae879c8ff30b443934637888e10cc00d45878bb6063421f84948abb09142ae44cd82ae0b34047400f812e0054007808f023628c214dc4e90df50a4e0ae82e484fb0a6c2c38292845f159c2f3897f138e269a113c5910b060a52112c8d70b8507764d881518182179a07ec5e30bf1029e4be82e4812f2b1404b80a7159e2aa43e340a7812e005410c8227045a029c3e382610236209409940a784320054113822d0ece08bc0dd81ab01f22b140cd8ad1104a08f437d87970ed21ea413e84e9014e03f416887c90b32133400d85050a2a14c42e085890b5e12ac25680cf01820dc43f540fd8e620aac2cf80c703ba1af204bc015012e08643f38091044e0b5449682b505a20b0407c8ac501fa2b3c117822d0356091c41280a70556054437986e50b3e031c35181dd821a068e069875a82a304940a887410e6e084c38e415182a2166c2cf872f1096226a0a8c2e509c2265c266801b1096145429885c90b7210fc0d187290e5a2af4278810d022e1c8c1fd8150834707e4406875b0f4e1d944d740fd89c2024410c87ab0f361db43a586fd0e6609442cf82e502ba03f40d1822f03562a640fc41a3843208940da81f9038a06a207ec22d0452145c0d5856b03fe0e743fc4097958a086411381a3012e235411682290a2e2b3c0d587cb0dfa13842cc8ad7142216241964097834618dc27780f9002a2b1410c8227048e025c11280fd0f5a1eac41282e5099a006c28a853112fa1e9421f813a81fb068c31b84ef002a2b1410c8227048e025c11281ab0abe066c0ee87cb0ee20ad4412823d02a62b3414884cd00361454298855d108e) (q (ReplayFast.packedGroup 6 0x2ad616682cf0b2e13c63bc88170e1e232421984470eaa1d5c55285230a2a13c43d441a983522abe3b8879f0dfe07a65588784835306a41e6840501da171c0f4810b155d06a61e6840501da171c55a8097037e06a255ac0ed107a29f408686f1009a027c0998861023a0bec1f7483d959a20f4331867505de18ec558c4e913d520f61e6800b0de2017c41e813b035606fc20d8433088e16dc0088aa5043a2a641168515048e14c4053891f0f012abe55780970e312abe47d86fd079a1c643c1869d0e0e13cc3788065119204cc20d841508920df401a81ab123d2a3e293822c80cf111c033813a93d706d418184ad123e127424f89ea83d7058c23d41e9879a10140768a7d0b060a8408681eb03d20b3c47d808f009a1c1a515c1e709ee13123ccc6f50de61e64361494794fa1bc22c1c1030b0523ee072884c835307a40d4821f056601aa41ec1831079222e167808e907b013402f864f827600d4223831080d701ac09a45c78212160e0c187768ab304243bb40f181e202e44308a8e890f03c433080b8859700b40198342858f0b1c2cd859f0e5e0b4444542c78b3e193c24388fb107a1a9c16384650d0a0b2c39487330ba22bb42ac80cd0e7e1b1c21f8aae8597193c57542c78b3e193c163873285930cd42e38048858f167c3278487107a1a9c16386e50d0a160c38e85d305920aa458782cb04c60bb22c1c64f0b3e121c47d82c70dca28ac398883d0d4e251c39185830e5928ae342854f09ee173c515826515862c2c55a85768b07139c2c18305107a167c2ce859b074a165c3948303160a12fc275494787f60c8402e84f91162251c1a3837512e211a41f247f78b2e1bca2f6c3a5067113ae1978339063e2ac402442c789d6167c39985ed058e121a275c7f7090e17b42e982c903e6167c2c182c709d206d42cb8729019a1b1c27584ab0e46145c19085b915c6212c0d389789613004400d8b088fef121c2f682c711f517b658a85ed0fee0fec1fa859f0c9e1ca458687228bdb2c6c58a87f703e6121c2cf85ed0d0a0aac0da80cd0d8e13ac3918af50f1117b6243859f10e206d427585ec963b106c23d4b1b8b3e193c51c87289633165c3d24b17888e004258ac64f11f5231620d88c495f3013450ac183021d1fde41e859f0d4e193e16884878b3a166441e87f70d821edc0768487163116160de871a890f16643fb883d0d821a7c2ce87b70b0a0b0c58b848685870b0c58744878b0a166441e86c10b3a1edc50a84e9036a2be417e84870f5a0c0c3278784890f16642ce87b70fee03b41f4848707ad28562cc874d0b0a1a7c41e86c10fee1efc58a87c904a2285457786e08b0b161415d87f694ef03b453b45858b3216143e48b158b3220f4360859d0f6e1fdc0768b190b321f2c2cc81b50d3e20f436087f70b2e1eb406686e109d61e1438d8ae990021bc22c2c5990b3a1edc41e86c10b06157c58a83f507f60fe43d687850bc213b457483030b0a29542544b158b321d3441e86c10b3a1edc3fb80ed1632094458a4b1994ee1bfa58bc3f507f61eb45868784962b166441e86c10b3a1edc3fb80ed021e00fc45e48f1877623c2589c27b0afd2c461be8448961f063c0be808e961b06d42754b0b88d21732584c0190d5903ae088811701d6015c0474b078306023a582c583051a12b2581c21d109513c629884f09603261c30147dd84ca1f7257dc2a715f52bfe2ac868a900309cc0c1880095fb15d405785768bef17dc0ba4afb94fa1e3257cc58309592bde026811695eb01643ed4af380b2023a3edc183022d13c612884f08b0b16143ed4a77854e29da578c051022513ae2c184ea9227071418b891289d70c0c27584ac95df060c3784aed8ba21732575c59f14711a2e264868b09812ba62cc87ca95cf004c005867a95cb0b443974ae38866111c4b8495181a62542570c59b0b3a1ec256fc5970e952a6627084e70f0129ae2cb87bc94bf165c3e34a398b2e1cca144c3cd05120d5251ac5970f85052e09a8139029602840cc49d3818e1ca24d3c0110032006c33f49a58032004400d872084df09bc39849798aaa13224a1c0c30dbd24f600c801b002219ea496c5970f4d0fde1fb89d291c3153c27a857491bf031c3d248d7818e1bca447c0c70f4d20f641e859f111e031c465c2d10e51223e2cb883d0b3e216e168873290a7006c331483d8b3220f406387ac907b16644594839807200f41f548278f4a10fc36a48258f7e10fc3704823818e1de23ffc50512a503ce07983e48fcf031c3d5463784a20b9a035c06b0c6d133603584cc801f01ac007426380d6098a39cc06b0e71025e035809681f301ac07c47df80d628e23d0c06b1469099603582648f3b01ac4bc401180d6004200cc06b0031097e035825e8ecf01ac3b3401b80d6006a3cac06b11c11e4603588248f1b01ac46f478980d61f9a130c06b04c11dde03588228ea701ac465426780d6099a3a8c06b10b51cfe03587fe8e4f01ac41c470d80d620f2378c06b10a51b4e0358826811f01ac04746b380d61f7a330c86107d1161e034892b0275135e52f86de815302a4057820c892310b4543439b818e1e8a1ccc31706690e5e1b1842f06a90e562f085b887171f0c38c8aa50f8d0dae23d836b08fd0d563d586df088610c44d14289888a10bc220894a80d712443ce859700d5022e18c84d680d7) (ReplayFast.packedGroup 6 0xe3c0ae8b2d113f0b941b5847f049e25ca3a8c03715e5017e0d482cf00d61014084805f059a23dc593897d0b46114c1c785c50a622cb444f82b3043a04d40998433088e0d943a8489f859e0ad408f82cd1332145444f808f0ea6200422380110039227e00583650382227a47bc013023a23dc0474a678f4e205c43788010f5125f63d884dd0f622cac1288539014d017e08481a9059e01ac2028acd059a017a0dfc66f00ce253a02fc7110e2a19bc22985a309ba21bc00585c5096a1c5c047805f0ede091c170828d03f101ae03582a10352090c54f83fb064a06fa035c10903520fec1fa897d0de60334361806b07ea25f437983fb019a1b0c0d4832501e2042433a829d80160c9416782cd011e017c53f8132837f29fc15a406b864a025c14e83ef037e218410f806a92fb06a41fd880307ea25f404189b6939b19e40668692936f1b2c36886d513d61b3a4bec1a907f60c9408482cf07de21842368955886604d247dc2450d15234e229899e811b1ed404687aa913b0b8c0b586de906717142acc4530f6906a60d482a70ab21d343a28a770feb1d0c22987dd83ce20ca2acc55903521a5c15381e714d629dc38984050542234c37884f901ca29ec39045598352156442387dd0fea1b823eec7f50fb9211e15381e7056e1b1415088d314fa133407288a90cf120ce421858b11c60a823eec83314ee10141e687dc906b02d406847dd83ce20cc15380f7054229f40ab81070fba2a641708b27048e081c0d5828f0b1a16441408283108625f43bd4833854e079c02e84f9158a08322acc1a9054e079c2ac869f0e360a8446986f101ca22a433b4559835229dc4198a77106a10042cb8558906b0a9c0f384050e1e234c150805d09f2039441a81bd0d2520ce15381e709660a4407b83cd080a0ca402e84f91646083412e826b098a00f40ab808e8fff165c3a0461f8c3e170a32bc1691515187e05e858d0b1626dc1ef83ad8c2228220d4c1a9075a2b7c3a043ad83521d143a686e70e6e1cf4259861f075a0ca41fd874308a62c8418e8b1f0c810eb60d48745075a1b9a30fc7450e9a12cc14880f70c3e0ca41fd874308a62c844cf831d027a20ca30fc745075b1cec27987370e7a27aa0d4c1a9075a29ac3d2460f85c6057c0b385f28ab706cc56343ad8f7e0eb42ad8605819a1b622adc6f705c604944dd86970ec21e3c25980f70ab6243c04886f08ab726ec09f898b14ba171442e85ad051e151406081b30cd90eb63df86f701ee0adc36c87bd0e26025c16687ff0c0a1bc419480911002018c3dd8ad309de22f450781c514ce14c42ad85670ad2201428d81c1075a007c42386568c0b0adc36c8713012e1ffc3de83cd0dee1df420284f307b203b42e386f100c61814172824715a6149c3f081328c0b1ef415b86d90e26025c3ff86f101221e3c07b8605027e171429880970ffe1bc403188c902660acc219844712aa2692302c60502ea171430f860f0c0d1ffe009800b0e4118160ba861f0c32181c302845f0b5e1704307c28d138d0b9e23d836b083a196a0d4c1a908020fec19484b3052203dc307861705ce1b8406687ac85cf27843cc89bb0ebe1e8c3c386d508a605ac173863706d611fc127889c8ebf27840668b310dad185e15b86d50dc21b0c36586d10dae114c590899f063a19043238617156611ec1b5841d0cb616b43af89cd09d2127428384aa8c1f06a420083fb0652183c259829101ee1f2c3d58719012e1ed42298b2111f6267c18e870701a6191c03285c70c2e04ec5598b1c8c1f06a430787ff0dfe1c6c34f86f1100229743e447ff88020fec19484b313c22c943d187590de6114c4dd82cf0e1e0b3440b88c90122200420d8433088e259c3d484790eaa0f2c3ff4b2593c20fec19484b3052203dc59286f51663114c590899f063a20ce4198a08964b0fec25982e313760ca40b1817112ce2c843888a5d16552c8622989f292cf0e3c4b3460f835210041fd8329052203dc590869f0dfe1edc3d6871b0de20b3404b87510122200427487c9036a09440fc81ff038a299c298855b0ad220140e0801f129a012c0b184750bf2267c3078a08964310041fd832909660a4407b8b250dde1ba43798b210de92c9620083fb164a1e8c3c387590e1e0b3c166881710021ea4596c25109de27d2592c0f7052212cc19483fb16462c945938b2c965f14ac1ca4b2d929a0b945958453108617141b585ad0b5e2712595c0970f662004594c6f10026002c33f4b25964e2c941c785a30f152c9e17985a30eb92c960b88163164a108423985c30b8a27bc27481b5138d2c960b8816305be13a40da8329164a07e4067804b0bf617e40ee81c70c012c9627481fe93b3114c42185a3112211e42d685af063a0da44ec4b238e221c143858b2188a60f144cf83dd063a1904323861715662c7e23d836b083a196c2d688429567058c50441a983522acc04186de958f2b1c1474aeb819a1b12559c1a915d502fe58d8423123e02fc0658ab2963717cc12482e4962b1b84586c0cd11712bae57585971617020c36a4b05856e2bb62cb86d495d7033436786c3156b1b2c3688ab083532ad40d487ab07aa1c6434e875294af01943494559824a12cc3d5871907ea23ec04b87830f6a1c1c229806514ae232409d81030ab1295e20d835514ae0e2a55ac1a9156a1fda561c5970809)))) (q (q (ReplayFast.packedGroup 6 0x3940f186770ee61c6a0f1c0e900ba1a7c153833f0e3629ec0de808f03c6082a19fc33d0e3606f44d542438d3e0a9c4be40f187ea1eb406686e101da1562015c3e30e8a06a4012802b01da0394081810701e210043d286050d2e0a9c38987730de2018c135872101620cfc53d40f194d61012015c7b901e21a5c153802b080201743d2810d059a18140ecca6714e500ae3d787610f1e0a9c0f982910efa136c18c82430db20adc05e857308b211740ec82e305c205740b3810d007e0cdc19a8369005620a425d8a45033a21920ecc2b7017a0a3c064858d0b220a0453a84bb0bce188c0ec42438d2e160a078c3fb064a0a9c41780f10e420144086815d048627e436c43e383520f8c47f844d08a61d0c07683fb064a0fba47fc3e303521d1c47f80d301da1d0c53f87410802287c39d4a7f933e1d0a47fc3e303521d1c53f86c911fe1d0c066874108021cec540c3190ae715cc1ee48ff87ea23fc3a04a7f87c61a1c2c18024875f16b453f89c9027a108417383af08fd29ce0bb808e91ff00942ac888b819a1b222acc2a714fa15622c1c2a70ab3299c37843e38b0606a447f8a731116034c07685590f861ed454083e294e710043d5488b91fe160c01281a9064a29cc2ac888b0f852a0618c878294e7090c54048ff8b0623fc06980ed158610043d1845314e518be317825894e715cc1ef48ff8b06009447f840116160a9c16682cf14ce205a47fc58314e62a0456148a781220b8c15b88ff0dad222e17a82a703e6170c2e285ad0b5e0e4c29c8543111604340ae82e508fe0dac04e88a691170b3401b805711152a061fa8b0a94e706a4192802504862b0a533c057030604324becaef021922760c189cc8f6705dc583461f89ae22722c1c0250c3e160c01c80e501d206a41fd80d312ee040c3d9497791a61ec23d9c97d08a6017415382cd011e25dc3d984d50a72114c1538937014e1e641238711038a081c3b981bd0cfd25f6153897d139b0b34047497d933e25dc3d985390b8925de02e84fb04ca1dbc41d820f005e19fa488c09d05c9160e30f802503520fec02e83cd054e07cc2c18a9f112e0434229815d0eee11ec048842311ff114c36586d110de170c2e282e506d616b42d78543114f29cc12c45838b060432325c58b0c960fba3ccc5890b7a12e230fc025054e0f3420280ed0542077c0d4832501e229f430f89cd00a204340ae87770f22028444b8799019a1b3a44bc0cd0db51e663cc8423060620b426888ff0d891e66453847a8c3f0f342028325048703b41538a7d0542160c121810d00ae2a04047408d86322c82012c025011a1d2a2e3c09b12210236012808d0f7905ce4308134811b009437e80250f9600940b981a9011a1eac20087c30ab71ed43c183190b450bd617982f50eba114c1ee408d8f960f3414880f70f861ed40468a8b164105ce01283f50f5600940d483fb10061db43cd83fb13d61e0a035c9ef0b2900960d480250e9a1d143a3806b0d9205cc3a18453019a1d04200873b06322a0a165c58b108505ce36483f5015f03343a0406b804a1b9c0d4874709ba03dc03587430ffe1d143a68453024a0a444cf80af0dce1d1c0da83d1105902be23d84791392282404d86130c3a05ca035c7450dce1cdc39e83f507f61d044f5873a80bf05dc09940258352017c01c80ed01ca040c012878f0ec21bdc2e383270e261bc404b806311921c8409984450866111c00884050a46201440087e109fe02bc165402580be03b406981a9004a01ac3b8879f0dfe1f143db86e1056e033405e88970f5a093c12484010f0a156c18c85f308aa0f8a035c02500be03b406981a900d61be437a879908a6100450f86ec80d70a440d4805f01da009406980f716562a7c22983e3133e0bcc30f86d4804b017c08180ed007206a403586ff0e361f1437880971542111401284048c1f10cc58b406b80be03b4069806b0dea114c4cf87f680d7017c07480ed01a601ac2cb81a9080a0b344be8453133e299a035c5970e1e234c388405f8352017c3c787610dee01ac2e3c6d9053b0adc05e855b03df26ec307406b8f7e1bdc3dc84dd0d2e0b3c03583270e260b343788597080a1d4440087bb15a614e427f8569036a25dc41640938126243a035c7130b8e0fec166809703de0a84566829d0e41017e02f806b039f020c370406b80be01ac37f81a90f8a165c0e784049567111c11041cf8e361a7c378802586521e7c07b809110021f24128894d02c606d445e8a0f105a00940e78ad080bf017c55980830d852ace02f806b035203dc5598b2b88022b14592c453164e210c2d185c50b5a16bc1c78b2d153205ac58ec6db15e70c643674ac581061b5a559c291080a0ca454f845315661b543ac861f856e278430f4ab385222a7c5908ab30c2e1d7a559c453133e0a44545c38f05e6114c43788430b8a16b42d7854315162a6254fc6d7019a1e8a02fc59700bd2a661c782e506d6227c124831906a52a2e0b1817114fd017e035840506520a4407b805f012e1b8c3878b270e22210c2d184530b5a16bc1c785c5133e2cb444f816302e229fc2a18b2294ff181c30a8a0880bf01ac20281a900be1be437a86e310de1bec40086f114ef004c005867492e7087428a405f859e01ac20283290352017c1668751164e29dc4b9897c94ef1c444b9c4531086168c08685ad0b5e) (q (ReplayFast.packedGroup 6 0xf14259869f0f3e1dc4069899f07c2113c18e8641130e2ba43e44107821e0b3450a8a72820b1efc4388aae81e31e7c3b881e8813f003437f87bf0f8a1374012809f0ae6041c078803f0f0a06d40fd81c502ae06a204fc00d0dfe1efc3e280cd0dc2009404f80f10f0a041c082869f0485041e37f87c501e21e14193871b019a1b8434f81b5105a0bf41a28ae909fd03c63cf84dd0ee227aa04fc0cd020e1b82006c00d004a027c27880f10b061d14153855b108e0b8c0ae81168b07079c34b82a700ae0a8407488fb011d156e34b855a89e3027c3de809f09e21b640668b1889e3165c012800d0596027c3d787b9054e13c434b8af50de113c6012800d013e1e941e2877d09b60c641f080d31272160a04fc09f0e96027c278861e8ab7156c07482a7113a045a2adc2a70222299c3bb409f801a0a9c012809f0ab603c43fa455b801a00943a3855b0e86114c540873b00ba160c069899f0ffd160e15381128ab70094165409f8ab6027c012800d01e22b14229800d054e1f722adc025001a027c1d6c2a714fa03c40f3868b02ae09141d640f183ce0a9c076888d112620bc57882fa813f165c00682a703e60094278855b013e0174078455b8056133c24d80ed111a0a8418b888289e3003401282a714fa0b3416783ad811e015c3ed42cb854e15ca046c4fb011903c654f84530056020c36a899f01a604543bb815d114d027e54f80830daa2c74590408d87760d1a006c00d004a0232006c00d15be00343a0800d11160034343802501e21d0c22986f10306267c069810f00b2027c39d813b08360a7a0f1c1cf0da900ae44b87a6801b003437e8597001a078c37a84530dd21bbc0158025052203dc3798b2110be034c16782cd05961bb418e87510c82043c0ae8b1e8597114c42f86e90dde0a7c210841d0606139c06080cf137e12b40d8828d0bce27841d6429f878a246444841e3801a1bf401280f10d8603343fb400d810600320e7c7870eb20a72006c02b01ee00340e786df07b20a442cb86d5067e078c194875e83c70cfc1948616839f003401281e308a6073c42682ca83c700ac2c1802b07b2165c2ad82cf05ea114c01282cd03c6034c01c899f0de213c414f8af483c70b3416781e30cc229f42c241e389e2078c40b466188a6198401b810f02ba0dac0cb82e5129a210c2e285ad1389198604b86f10306043c02c883c8b07165c14880f70e1e2c841c783d905ea2ac4591455b859e00943d3897701a61c5404b82cd15ce1bc40c18af911ee19ea006c02b001a1b6c36b86df0b2e21c419fc6cf09e626da006c025001a0b3c2b98a7d0b0a039438885730de2160c3ed42cb859a1c6404b869d0e0e019457c808f00bf046c02f400d81e21c4414f82cd012e0b3c006867f00262bbc47b400d801a002c3788583142903c616780ed07d60b3401e808f0306043c04f8661026500ae012802b011b1d1437b86970ec21e3c14e86d90e26025c04686f1059a0b3c0c188f7022e0134390408d8d2e1bc416682cf030623dc390804d053e2852015c02b0dce009404685730e86114c078855b0b8503c62b98743133e034c19f402b811a03c430f80250ae61ed4229802b039f034c16583de81e3165c0418025011a073c36a870f059e0b3404b8817030603c408b41cf804a02340e745858226044416680a5011d073e2b981cf0dea0b3c2298b21133e0c6406986ed0352044a0e7c573052203dc0d28a9f039e044408b803901ca1c442c1c6f1012e013433f457381da0cfe0898111014a1dda046c33f0e960cfc04687fe8ab71cdc39e858b0b5a16bc1ee8319036a25d4416802906e2241a2acc3710c790cfe046833f090f2b6c37943e3813a11fa19fc29f067e187c19f8025011a0f8c1668025158a0bd422984b3059e2c94421886f0b4617143a885ad0b5e2a640ae810e87c712cc16682cf07d60c943a8810f02ba2c1417143af8b2e1c3a19fc08d067e00ae259802500561a74121855a805700ac1f5803d04850cfe16780250b2e1c3c04b82cd102e060c08780f191ee0134349408d81e2023406980ed11a61d0a046c0f111161a1c2598025048600ac39d808d0e85090e16782cd011e078e3a88a1481e303c422983c511c603c45908319071e114c4cf83d905ea009414880f703c61bb416782cd0ea2210c43785c5021e150c0ae83af122211fa0f1c0f70522069659084531516267a078c0f10dea137414f83cd153e0b3c0d281cf83061c4404b8b28834b1d743c586f5004a043c0d489eb0ef5065e228899a81e3073c16780f101da00941f58317019a069436f8a010dba078c08781970156028445f86c483c712cc076802507d606a419240f1896603b401283eb064a121c0d4810f02ba065c05580a101e2069606684dd0d8503c618b80f105f6069406686df14021b1454786dc81e3007c0d58a0101e1073e01284b3020f00ac08382cf03530b343a8410781da043c0bb818307d600f44e640f1893621b425b882d132614fc17883070a3a19a4333876b0bca16bc490402b864a2232012c02b0e9a1efc0d4802501e21edc0f181cf0f8a1eb420087850632136c34f82a701a60394074810707c2163c25d81c5067e1614121433f8d3e081c105826509f9073e0e7869f0b05078e015802501e20f34066840503c61b82121c6770e3606ec103825d04d6023a0f1c05d0486) (ReplayFast.packedGroup 6 0x20b4181830709fe170449b853f0cad13fe2d685bd13b513ce24d84d303a22adc06983e7062e12ea165c82100660d120dbc1b70b050a7e2c68591050a0a1c49785c1095a141c506419786420fb4069874e8227041c0068113032e1bbc37486f30dea114c27f864f13a216b42d788f9053e171411d842112be0d4c27989fa835309fc4ef80d301be0444330815d049e0b920cbc113020e03dc0cb8b270f0e1e8c22987d30b46210c1658b2d10e1065e083811301ee065c0d441a584760a520cbc0f70652065c2ad82430f61044e08981a50df9044e083800d055602fc0d286f313be19a406987f70dda1b8c04b81130ce9069608383d9001a0aac05f80f70486069439583210e9e034c418474f84fa0a5c0e2858d12291cae38a89df0cd2025c069867b0227014c08941a5820e069407b81a989d21d3a0d2c0f70eb2277c47c866903921c3c05a80d1012e007c349410783520f6407b800d0e521b940d28197020d06a60068733001a1b1c00681a90e55195e436882d060e19220d4c00d0dca1a1405f82ab0e02025c08386690dd6014c0328a4915ea045c047815d042a25341728731048e2a3a083c1a90dc902fe08380bf0dee1b6441e8744817f02fc32b8ade8e4b06ac4064657817e10041fa8107001a220c39286ef0dd21b9437a86ed08a605ac4e8858d052a1f4c172865706d608dc4f74725801a041c05f83f50802220c392888b10de1ed2445c597017d1c9638f87250539220e36386c30da21b2c36b86cf08a6137c59687d30b46210c438c85d0b8a16b42d78865052902fe05f87450dee041c36c883d8ec21e3c14e4829849e059c17240bf820e02fc4458740817f041c05f86c3019a1bca279c163157902fe08380be83c726c43ac40bf81ee02fc1ec84050652156c0f140bf817e2a7c1fd833f94320adc19f40bf801a1c7c39287290d8e05ac211880f08ae114c39583fb0e4613cc54680be820f041c41487bc820f041c414874a820f041c00688290dfa1ccc41e83f510df114c4e8858b0b5a16bc59381c30f36286c3e983dd0b8a2cb4432c1cd0b0a05c454c483d87ea1ed2417c11b026920a62cb8106862700c41894107820e1d14006872d0dee1e943b0878f04fe1d6c41483fb0f5e037c4a281b5019e1984127886303fd20a6202877d801a1cb43d287610f1e1df42798713012e19a4390801f036a0c0c49884ad018216244e8891d06e610344df47fd893e12744b54107820e1ff437e480389ce0c0c3ffc82d0c491ff600681070ffa1bcc19483fb0dea13fc32747fd801a1b943ad80d30de6101437687f78dc6025c18184e70dce19a433a800b00ca1fdc464813b027205740bb8861023e0b9404783ef048e085418b8739065e0e9437d47f78836111c219891f130606ac40245c788f6171c23c41a983521ca2334c0e71099041e00681070e7a1cdc38e874111fa1fd419483fb0e862c8418e86410c8619b433447f58e6e1cf43a08ab10e75041e006810709661fd419483fb0fee1ca43ac87870f46114c4e88b2d0b5a16bc47c87d3113e07340b885848fef0fec0cb435d86ba0c720cbc3290966003407b864f0e561e2c3ae8a1911f207340e481968feb049400680f70fea1ca43ac870f012e1d6c47c80d3039202d4068801f109a1a4a3fac4e9001a06a407b874f943223e40e681c90fb61d3c3ba8197836a15cc06080cf049e094416f85e7143a065c53884570fbb16b444f47db836a0c0c48f84ad0182033c210841d0b120bdc4c489be8ef7053416d41a98e3e1c945588722820f003407b810706520fec0d4855b05961e9a2adc2cb0c9d06a60d487b0834b1cac0d2872e820f003407b840507b21dec401855b020e1e9a2adc803001a1dec20283d901ee041c3b2879313d61dfa000ca8d1392180c2f9855b0c260004071477b8e3e1c943948723100627aa3bbc30711221dce1b984b08ed717142e084590b1a16242d68297095a037418487ec8ebf047c4aa45438136243a0e1c1d109ba2aac55b82271205008e0e881c315562adc3fe8285050e05142a180e30c22185401185e687c702641f1466988a6210c42e85c50b5a16bc14a865b039a263c2a24625860612c448f84ad06e610742c4849d093e089c32685c1047618940ed4661852a0a5c06e8a1c8c9f0f645938b2110860e3c18e85ad0b5e276432084210cb5185e032864e8b0b27442e285ad072625622c1c309095915ce27482e503f207fc0b18171039a17cc2fe802100951056032813b026600d420a8b108ab726c42f3887f016a0a5a2acc3030e1113fe22986e50de613c64e8858d052a2c841d6c4b50b890b2e22988430b4621742c581c315160f7a0d4c0f703520fec39586f50487137408341a98e461bb4401810783a2070c55b87fd044e12ec143885d0726150c179845701c6184430a887f0047181c1278022804b009c0ce80d0801b00344598024820b0a0414180290ab103c6140828301a1009600680250f59027e2fd804a804b027c0068025019a1b841d6800d0f7e0334370809f054e1a7c3cf8025052203dc3e282cb0f6e0f14078803f00ba1e1426d831907ba236c19b845501a60e9c50481110c2a0764119860681e30034012809f019a1b841538117030622d204fc00d0f7e1bfc012809f020a041c0788059001a22d2083c7b701e20334370869f0e3613a40da81070652))) (q (ReplayFast.packedGroup 6 0xe5e1e682b709ae1c6404b86690e0e014403289df01a6043c1f488610b460e5c09c44eb87ea10561e680f70e6613ac20a87b48b47053c23645859436277c1d689e101060b8c1708a25016a1b2c0b88237033a009c3f944eb964e286c4ef8083004b289405a8024882b114c5938a1b075a19243e985a30b8a05c416f84b5047616144b384ed13e906fe2cb80008353087411641038c0617cc51d8ac6800300043d58001015e00343a581030e6606a459384f10f6906a639987190c3e277c34e862501a6014403281bd15f213ac20a41038206020c3a541038e661b7c38c81bf0c4a002c0288065037a040c0d441bf880a0ca40df87b483531b7c38c81a90c4b19a404b8706835306f420a400f823e10cc3fc4001815e06a4000800f0e8218a43c38759001a1d6c32480d302d61b5438781130c4918a63d189df0106034c36a86690e1e189604b8693001601440de806515f2043c275c15d02ee0b9404782471571003e27581a90002003a2e3c11f0866106219ec4cf114105ce273891e801f1cdc39e80af03e603dc47c875b067a114c0668b211086037c2e28173001e12d42d6823b0e76132c2e3895f0c5218940ce81da867b1d6c06988f901ee1d0c19e87370e7a033c1ccc0c107310cf60ce81d5067a1d1c418873a844b089427882f11121089606782248caf0b942f7848089e3114c27889f08c97220459741eb88ae07aa322c2e5090208e419f45ef846e0cfa279c39901c6074c4a044eb83520004057800d01ee277c50d80d309d62c9c2788711153e025c08980cf0cfe089402881bd00ca106c08788050272057408f82e50022091c44c44f1875a114c32481bf0fa62c842e28171063208ec32b858489d706a44ef80d3000200341f48861153908961d68a1b13be26c406089c901c60e6430a81d30c0e07660b882e5013a12020dfc45309e2193a000c1a9015e003400081bf0e821d643c389df1436020c06981c50daa025c089869300a206f40328035100a07641fd8225061a19243aa815d0ebd07660de805100ca00d400581d90c2d06fe0d480af037e13ac202874302e62c82275c7370e7a03dc1ec83fb0e760cf40d881b901821d6c1ccc5f50bde179c30a80e300ea01bc4e48a710b5a257a19ec7370e7a033c06084e70606247c3fe84ac837f02bc0df8405035200040068a1b038a0eb4593832904fe033c11286490c9e1f4c0b8886a844b017454f8097022619fc0de8065006a201419e830d0416269c084875e83b304240ec831104ba22620dfc3fb07b206a400080af001a03344ef8a1b01a6071411281b90732286c4ef81f301ee13ac06081be89d70bcc17889b109ce0a341718477065d06fe1d684e7037d08961d68a1b038a277c06980cd07f60f6406780c1044a0e621d6c393072217121ccc6cf012e044c564866300a206f430b810910ae0762112c1f301ee139c1124279837a0822112c1bf03870bc417b84ac837f06fc03a806f08ae058c4e489d113f60b942d682590c62257a0dfc0e30c22185430985e70c8a074c0ea831f0be6218c45b400180021c3a0b9c45311f2171400784b51091003e22988f90b8a13cc25a8746800306a405781f301ee1c0c382870b143607140b983d907f6003c384855909ce070c0d581b10372000438a81bf09ee1c5c1d2887b04aa13aa0dfc20b098a00fc1cc400187b2277c0698a1b04fe12cc24d81d7064a00043258595018216b44b54173880a1c44194845316420eb4327400f8e06033436281a90e161c14084810b143607144ef80af03e603dc1ec83fb0cd21c242ac84e7038606ac0d881b902e61c540078717074a13ac4318338801f1d7c46784f7041228dc13c800f037d05ce1ec80d30966075c192800107de106c0b941c389ce1ffa0d4c00d0e52003434280af019a1b1c380809702261bac0de8065100a2b8c09d88c902ee02fc0474103820604240ec80bf84ba2ae2057c0af0f7a165c05780f70f1e1d84006872d0dee1d143d280230f7202fc15580cd019e1b644ef81a901a61ebc418877c804713740e1802281a308943ad40af81a22b7c05745bd8b7a0ad2324c45313a216342c585ad0b5e0a543e983dd0b8a11fc11d84b50747254c2a283530ce60e8c305429f852e0a5441482e501be073403d825112ad090e0fa829e81f30db432440d1801a034439586fd01ee1ccc07c876d0f361ed422989d10eb6162c2d685af01be2cb450d83dd10ca20ca07cc1c30485034600680af0e561bf439980830dbe0f3407b876d0e3219a407c89df14361c1c05a81c9003e0342395c597015d195e2e285c30a7a263c4f7462f878a0f2407145bd82a6048a2c1c51f0ea9158e0e4883489e723e459089130b89044e08e82b5043a08543bd8133026a01a42198018820f047454d8018815f041c05781070dce02fc089441f836a030406783d1137e12b2089c741001a1c7407b84e902261134229874309e61d1c0cb87db0e75044e27487410e6e1cf42e1885d0b1216b414a8297036e07340e4811301ba037c2fa895f0b8d044e42e829701a62aac3a3874310621fd2083c00d020e05ac08986ef0dd21b94379842305ca203c20f848108ae0cfc2adc237047214fe4ea8294867f027403d85630c5d044e08380cd039d041e05f810702261b0c36a80f711fa277c36d80d3067e0ca4418855b0dad13fe24d84cf08a2) (q (ReplayFast.packedGroup 6 0xcc435086a3087e0944172815d0d4a0b34314c0970829189602b82068c3f24343754507818e117a257c87f052d117e3e3850706620b7435f845f0e32135c0c38097095e1ccc30f87b509e21c1c02881bd00ca00d409d82fd0c49187e0c383f90cd21c1c02889df01a6043a257c0970d3a0a9c30f87c303ce0e5c26684af11521c1a30fc4d50c3e0fe420187b511461e0a22fc79b0eda117c399811993be0b8c08c8a2488bf1e6c35f876d066211c415382e105c60954126815d08be1ed4081890f027e04f442f445f87f203b40884025866211c429c85c505c20b8c09f8255049a00921edc9370b8a28042c685af052e0f6c22f4415905e1052283c7c7018e1bf43cd876d09de0a741988a5d0d7e0944172815d08e2033c060828d03f207fc01f88630a0e1ccc30e813f027a217c3da83f9124918760498175038e17ac30e46258836224227fc09709fd187e04b8187022e0144278870682070b841718255049a040a2f7c0190022214a2d1c43b0a5616e22c2c52b12e115ce215894a8a830134058451d827e243a283c8f9155a1d6a27fc13502760474032801c89e70bc417b84a889e30474257813489d7018c39344af885a10f40834119827a0032077c0ef023202e220fc3f9064628aa1ccc057022d0e5e4648946872b145c436436b85e60bdc25b4349878a289a19fc05d09f60d220a5c11d029602e2198c5bb05ba0f3402a42ad86620ce426d831e850714942dc424f8a56256a11ac6330571015602a87410002031c3544225807e08220f5c0970d2e269408381eb037a0d820f5c0970d2e2694083880500ca0d820d9c523043a08aa0d1c433158103e621083a10901015602a87ab00aa000405dc0c70d7d01560008055015f237c35c40558002068c05781b303d6000406680c70d42000405d8923036a015435280f90d4d02ee00086b1144a0a3c3538283019e02ec35180f90d4906ce00080af036607ac06688f48367000405781b303d71fc435a41b38002068c4d980af0182031c06780bb0d461a9407c82250d4d03e61ca8097059e0b3420a815d05c502ee4f08a17137617cc0d98ace815f000415b824f015e0adc00081a30176106c07c86b50de61c3c0b7809703d60ab43948a1b13be0714069884d0d260194454813b029a06620f5c78708360b3416788170122018c0f5836706d608d422681ab150e20143aa41eb87d207aa11ac36f06d607a4416845309ce1e9c3d1881d0ef107ae213865d0be216b42e185c108ae150430340f981f2031c02ac9df01a6286c0e283ad00020a4415684f10d4a025c067805503620e6202ac0cf0d460eb420e8421100603041e886af109a26fc25686ad099606f402a820a81f3031c00086a70d460a34358841d08420f4407c80cf018226fa07cc4ad105a139c32786bb0d5e207435b40bb815e00040d181eb07d202ec50d89df03b208d40b786b5018213c407c423583d626cc32b40f99366033c27940bb8002078c00083e903d626cc05781a3059e0e5c35a86f30e1e05bc166848108f6205c226826b00c6107c54382e501760cfc0d5824d13321f5a05dc16f090207ac4d9864505ca17042f7833f0b1a16242d6824d046a03e40d080c5017612bc1b48ad8883f111c21987550eae148c116439780020ac406382cd00020b3c3518395051a025c4d981730d5e10540ae839708f5105647b813b00ca1ab21cbc45309fe1adc40e86ba872b025c2238433020e2c243568523043a23aa158c0c70d49093e35080c70da902be00080af0562078c50d89df075a068c1ca86b513ce093c0628948872b068c210841d09d2107a158c1eb1366068c0f18a1b13be076405a8a1d018a033c35a41e393a61a9a057c1e30002068c0f982b1075a0fa405741a38eb2031c35540af800202bc0da84e903d20adc21381a30cba115c2f885ad0b8507a61b78772834713a40da81e8815f13a40da80010836108420e89eb015e145c0d1839508ae058c2af87dd0b85078e1f489b303c60e5a1f4c5af08a2170a1cbc001036a13a41cb8415095a12c42c7836d07a60fa220ac30706d20fa635a816f09010e5e27481b503d600040f982b103d302bc0d1ca7d0de202440d185ad0a0e17020d1c5e51022199c12489c7014e1472057c4e9036a12c42558029137e02ec06086b4801b009c3ad80b503d10006000800d0f9501160228a1c801b000445c80af0002003406681a30dc10c3602e830d006907a617082e311f2026411b889a83471c6c04b81130cee06f40328805001e0884223864a815f165c00680010dfe1efc39a879f0ee21eb40df87c5015e068c3db8ab103d1068e3df879f0ee213a44f58785034620c2057c0010f7e00343d680af0f6e101419481e98e9a033437087350e361e7c3b880f7012e044c33b801f036a1f4c13f8661049e15ca0dfc8fd0e6902be00087bf0f5a1e7c3b883fb03d1000600080af0f79040e0af8102815f165c00081bf0f4a1814000800d015e1c4c02e8113012e1c840de8065100a00d418689a5023e10cc09c41bf801a000439687a50e8a1e3c05780f70eb6286c0df82b70db21c4c08980970e4201440de8065006a0c441bf844711020e520dfc2e105c608dc04c813d004b03344874001800206fc3a54001837e00040068415000200340df84eb015e1ccc1cb8025024a1612012c3cd01ee1db450d802513bd) (ReplayFast.packedGroup 6 0x3740d785450bd60c24285412b8b3213a4414811306060964124812b0b1a16244c082948257166427483ad0b82170c28585450ce6182c0a2845b052e090c13e40cb8b320eb43b6873300461f0c414811308e226ec171812b02be1e0c03d8603080619c4065844d0b8617142d6854481971db41d681970f6a032c43f86608257166417083ad0eda1ccc011812a82eb141c27f842502ea07bc066807503ee0edc26386c305e21b1203ac5d70226139c18180c100ea095428b85b908360f4c14688e684ab0a3433440758bae11c412a80fd0d9601d219ac5a3036616e432c857284ab1c1403a41ef8bae03340f781f70806131c36282cd0a4e168c2dc842b12960b3c10e87510b7a004c072825483ef175c36780fd0e1107be0da84e9060619a428b88e714a60f4a095c249060620a4274811305c607bc0af864302560c7c1978335072e07dc1b6866882570c0c095889084b30b8409482e482eb109408984ff0a0e0334260407585c20b8c51f8099036206e42f186190c5a05d403a82588a0f13fc08984250d7a175c53086a101fa1a9227fc0cd0d7e166422f842503531a7436f8719030e025c278870700ca04cc09d811f023610f418982610352268a271c01300161ab2263c5d71081130636e843f0dba1c5c0c384fe8943298435044258b3216ec16e800106621ad220fc295052e075c0ea88aa882b114c2c943ef8e2a025c083867a87b7144415a43b187de202c20c43978c02194c1d8433b894212da199c2c700a90bde11f83d685e313ec52042558e7e043a019c03305f103f62938658808b01240d880fc80830104022414b8296070e2218431020d04fe20f81e70fbe015c2664113818e009204fc11b026d024e17882f709c212b2038c5990a0d00962cc802480d71d441a0402589c2157c28383db066210fc0e18187072e16ec012809f08e20f3416e83ad00e20954126827f0c92286c06981c5012604fc0898097082a0bbc035814501be170c2e2867f0b1214c429c8561095219ec18184c70cc504fe0e28649027e051406f85c30b8a1c442c485310a72158438a84c70ab212a209fc7050c9209fc1d6806a81271b8c0898097121a19d2038c33108e203341cb83db075a0b941b5809300e214f40ba85c10ace15a430d86210b5a16bc1b686090ca210944d840938abe0cc423880cd0b76141c012809f027e0e5c1b583ad0386061c1e682dd0a86024c2b485310c92286c06981c506760ccc0898097082a0bec264867a882b061c02881bd10aa185a199c7150d16132426383170e121564199433b8df20aac26084c90a060cec08843db89c20e5c19880cd013e286c324827f08e20f6c12a824d038a1b0c36586d100d6051406f85c30b8a1b5c2c485310a72158436d84a9098e0c0c36743db872e0cc4066809f0d86286c0e286cb0da211c4172836b12f61054238813f0db60dac3688543012615a429884c90d160c5c19083370d9d070e04f86a3072e0cc423884e104fe192450d81c507b6095412681c3028a037c2e185c50d6e162429885390ac21aec25484c706061aba0e1c4e10d561ac4035c07b0c16181c31386650c2a070c31781db000a06740cf80e30eee01aa1edc3970662033404f86a31436071427086ab0d6211c4172897b06d604fc35d83db082b01c429e81750b82159c30d85af13510f6e3588543012615a429884c1099213e418b83370d5d0e5e2dd83310abe141c01280cd05ba1b1c3538187087e1c0408980970c3d0dae09e898b0b1a0a5a04fc0cd09de027a0a1c53d039a14fa0a0c1430282217414b41c38a720f6a012c3310abe141c20a80cd03860a9c01284e1075a0dac12a824d0d2e138c28e843f072d147642386da89c7091c15387150e0a079c15084cd01a603b402b8711040e267c22e81ab08b22c021b5c3310abe141c20a80cd0386138401282e502ba0a9c23883ad027e147421f8397054e1c5438281e70542133406980ed01221c444cf845d08b205d414689870c3504fe1d68539126e15a42b3836b0b8a16b42d7836d013604fc2fb40258abe141c0668331082a070c153847105c605741d680250a3a10fc1cb82e1049a095417182a70e2a079c271890f054204f4076899f0e21147615386c512521b6c56e82cd059e023c0f388a90542039433c4025875a00920e1c55f09c2070a271c2e305c2026428e441589c2157c28380cd0d420cc421f84150d4a0b3404b861d09c616241468629095a1acc18188f30d19138e35085c10ac20a3431484e30d6623cc35746978a72126c49b8a030b8a16b42d7828d095625b428d89b8801b0a340064103856e040a0eec0cf03b919a6273893089a716a4269464f89f2193a1bcc37706f216e2068c2c701a119862d58660832f16940cb43a387260e8a173c99305cd150e1c68542883f100c20f466785ee26fa266ca7d0999195e04b8aa08b0316043cc44d389a61f62327c3fb1161084e2d082128693169c1a4408d80b60232325c18f148d1926163875a8c8b0b1c47c43138a4e2aa211fc3810625069e11f81a6882b1a843528097059a0cc421f841505c9187635286a105c610560ae84148387033428383310c8a187404f86c3087e025c53b8752813f06d40e1809e8c3b03343718705013f094417283ad066211c40da8a0f117a218c06780c10c3a262c2c485af095a261c181809e8c8b))))) (q (q (q (ReplayFast.packedGroup 6 0x10fc01540558b7a00bc3dc840307fe1dfc3d3833f0df201543e183ef087e225a1f7c7c30b72145c0da866880ab00bc3dc80b700aa1d1a19fc0b70e8e00bc3dc8055058b16f405b8747055200bc3dc8193058a0bb20d4c2a90a2209d436940b78f86165c3d38715005e1ee405b87c10352225a05bc5970b7a03dc01187c5005e1ee421786db030e10fc29f813a80ab176c3e1402f805e1be405b88ef0e5e0aec01786f9016e0b1c477872f0a861aec23882d1000100be2a186bb00aa11c416387c3005e1e9c06686db0866111c38a893d0a4614cc00083ef043a14fc474402f8f86015422286db005e1d1c19f87c1085f1e4c3b28102805f1f0c02a842f088224f422285430d7600bc38a40b78f86015405b8447088200aa05bc0550b3a049405b893d085e170205bc05508e2165c225402f843a148c1548269036608b401781bb118219ec0c78057021a02dc54d459d80aa1b6c219893d0db61674299c7150d32148c29984fe8b3b0cfc3e085430d76015423882c70e8e000415b85bb0e2a1b6c2228433088e14fc1f787a7127a201427081bd0bed15861d582530ad5150e3e185430b3a1b6a2a1c7c300aa111444745338d3214ca02ac0550a8511a60c282a900ba0fec08b40558ac21b6c1e685c7058e11c42dd8055018e1aec0c2813502761c54032806908d1171e06386bb0f8a158436d86990b8e1c54464870c8b8f0cfc3e780c70e8e17dc35d85c70f8917de06780c10f8a0cfc3e087930eca1be41688251036a2ac445e8a0f0e5e25fc19a81c9039a07742fd866b0096151c4ce45c78ac21b6c34c87150a7e025c09d8a890f6619ec0de80be8b8303343d345818be61604408420f80ba0aa4107458186a625fa2b4c4770ad115e61a9864c8ae71d9c176433f867e1d1c2bc85810df215cc3bf81b50f26131c2a1452d8a5a0bb22b9c33f0e8e1a642c085730b821b4c13d818905da0abe15d82ae8b830cfc3a385730d321c5440086d28b7b1aec3e18597111d1676066892c8b031f0c2c0833f0e8e09dc2ce86bb05521a64288459d867e1d1c06180c70db61e9c2228aa30e29164e15485108b030cfc3a385798bb21f0a299c0630da50cfe2388533058e1f0c15b86db0e2a149c2cb87a706621f140fa8433088e0cfc49e453385ba11c416385330b7628d402a45338f8a14cc57245738db615860668543946a1e9a29fc7150d32018c3c4453393c20b1c3c98765001a2892297c5ff0ce514b615f8266858b09a438a426385da0b141314009818e002228ec32706861012278c2a703be189457d4469823e0fba0ffc5db0b7102762788136808705b40218481013a07fa21ec4f50a9215da1c0c11d08790c5616383e510e611a4000403180620e0418a40e781ce0faa288c2ed031e1b4a127c24f0e05142e1208514849f148c127450786661d3219dc533067513fe10e8767045913c615e87a089d71584406435786ae0d8c29743e1878a0d7422c864d0fd6190c06e831d07c10d761e2899f07ba03741ae43df87be0f7406f8966898f139c06080cf066a247a260c4f7118512ee0f28afe89230514324445f83222c3c00044438b3a0c6426d84ba887b0284393429f837a019405f800b061e110c14f813b029a023a1d8c431154d0e5e0328035121614b21a9c1b914790cfe10e854b0a290cd6210841d07a20462179c4630921028609c80a102690996132826d0026002c00a866e85e326644ae851f0e2d0a7e02781bd006909661dd88848487149c389423988d20ec202dc05b068507de226834883eb173c4b141ef871e0e4409f41cf875612020dbc6df087a1ef20bac4690b8d059e1c8815e82571e2c095415f871e27cc3c5413f8b3a27ca095c75d1021046633384ac81fb047c065c13909d604d203ac0970e01008e21280090d6a008c36a818700ea10fc3878097027613c452b407580121eaa011c0090d6a109401182b70f561bcc3ac87870b321c3c08187a9019601d408c87288197132c2738a41076e1de203ac6f3054e1e1c3ac81030f52166417082e302ba059c0af89290fca08dc11c85c10b8a160409f87a68047073c004c175022610942dd82dd0a0e13fc01184c10bae002421f8abf0b72257408f8a9d150d002621284ff0046044c0ba85070012130406585d70d8a149c13685a3066a01d40de81f7062a0cfa065c6fb0bae1b8c07e86c280470adc01181750012044c1d6859905c20b8c0b3815f0ab61f92011c1750012141c08984250e6203343638733098e01d439140098a0e1664089842509d20eb406580cd025607bc00485c10b1a16242d685af052a06dc0e481b5095a03043f640098b32109408984e90a0e032c066812b03de0eb401180090b1a16242d685af052a07341a9830713ad07be3b486cb0e0a06a62eb80fc8013166427483ad084a141c06580cd0256008c089827f036a286c06789c70392030447380090b2a19c424e85448257044c39886c70bae10fc4b187008197032c09541978716268a095c5990352117a011c59900460bcc4b240cb8b32117c1d6876d0e66008c065812b0f06100c1db859909d21f0c09587830eda0eb40cb858d0b5a0a5c14a812901a60724172883103ea1ed414f876a832f166427487c302561e0c27a876d10520eb408985c10b8614c445687b508ba04a458d82e50c86091c124831d0af201ec46d85170ce2) (q (ReplayFast.packedGroup 6 0x4f63de80af027a1e9406780cd01821b640f987a5058e1d141988945036a15cc28b824303e61d843dd8ad310da06bc1174573858e1d1419887bf0b7210cc22389a50e26108c47e82d10e59155e04380370aab2bf4264413d91be02bc35c813d0dee155c29f454985860a94176827b09ed04f60da82dd0a921e92057c13d015e1e940da8549819a03040678745058e1d8415d872d04fe289415c86330bd6072414a40af8dee02bc09e87a50a921cb43a285550abb015c1c4455784d21c4a2aac7450552033436c88590aa304342a7c0d30c91152609e82bb0e8904f63de87a5058e0cc43df80c70d7216d4389860511921322006c13d001907960f2808e8a87030406786668a2323f437d42758a8614440be825e84c709d446e400b8016098a0d4c00b03510b0e00582c28a87002c2b9452d801614b229fc00b0b250276005809c88bf002c22f44ff801613fa1c0c00b070103f600580fc8a67002c3d94033801600ca288c00b0a21032e00580ca8a3b002c58740eb801603aa280c00b0f4113f6005879c86bf002c1af425f8016097a17cc00b05f113e6005882a86c3002c1b044f780161e5227ac00b0f21138e005878c8993002c3c4426180160982133c00b04cd1316005860c8987002c39344c180161c3225ec00b0de10e2600586d2811f002c047430f861e0e2203ac0750d8d09be38e826f0d8d013e2cb804e887b031c34985970e0d016e27d83bb00b503ce07983ea805710f401544bb898200aa259c4bb0055112e54a802a8883292c015442f89662b821fbc3f70055108e581802a880b23c401543ef91c200aa1f6c97900550dee327802a86cb1a2c015433f87da00aa193c4b30ab90c96552802a86432b7401542f3934200aa162c84b00550a86467802a84f323340154237906200aa0f2c1e5005508d625e802a83c307840154205864200aa100c551005507fe2aa802a83f7152401541f18aae00aa0f3c1e70055046627b802a821313e401540b789661402043c4f50055021625981f080fb13240154055898600aa01cc4c5005500de2a7802a806312cc1934015896613f2009c4b30649002e01b8031007201f400a800b00261a7433780550ba2168c179836480ab015434f407d806e01f434f869d00ab165c02a407d807200c400a800b00261a7421f85d1024219ba01cc0150016004c33c807d010e0214066833e806f00c400a800b00261a1c01b81fb0cf100de043808500fa0cfc0638125006223cc343867d02121a5434680370d0e00c412a83030a2e224434e841b03fd00de34380b7006200dc00a800b0072004c0fd8679031a046434980c70cfa0b140864119816e0054018800b00261a1c0fd86790232138c10283f10401081600a800b002607ec33c811909c602dc41c820194461a5208cc3ff023107ee043808500fa00dc01c80cd0186205c33e83ff103d04f609e82e2823300dc01c8844821300dc01c83f9103d00f606383cd004500ee1bd83c080630054009800b05421a4c066869d03f6005400580130cf204641f780310212057405b80150016004c39086cd05421a4c01d80370d1e00f40f986490c8a0b9411b8247040e08340d584cb019e030419a820103b227243f2420189c20054009800b05421a4c39080cf01f20fbc08c86890d1e25fc26380c1066a1a34240847b07f60eac4ff8694807b0fbc018815d016e167c00a800b00261b340008681016e00f401d88fd129a1a6434d854f099100c605b829107de00dc01c810d05561a0c1f780370072043410080b70b3e0004150811900fa00f401d823504f204ec018806907861d7c1b2852312f206cc10e82050a3a172c28a42798866111c1b2880502622a6a11ac1f5110209b421981b306c908061f780370072043405b859f002a002c009872100020a84349868f035608d41008203019e03043af866f098e1a3420281f50a4e173c2bf857706ee09e2202c3ef02320fec34a80150016004c39082a10d2601f401e80370d1e1a6c270833511220bf41a183c31202222211ac0b705220aaa0fdc00b0026005433c81fb0d2a0fbc08c83fb0d1a0054009800b05421a4c344868f0e4208d41548ab10d0108d61f78185125107ee1f7800b0026005433c8185006e00e40fd810d055207020fdc683016e0a8408c83d9080a0ca40058013002a0b7434983ef01ee033c211868109d223bc0da80c1085e08d204ac1f9012a07ea217c0b70d1217f42f581c903f207ec04a804a884700ec01b881887df00541f74119802a04641f7c4e3010e021403e80c7067f0a8440b4119806e00e408780150026002c15086930e4200f401b803902ba046423d8481089a0e741f3869511220bf41a083030d1904660ae80150026002c15086930e42108c210841d0cf2061436683d1002a004c0058693019e030401e80370d1e0cfc08c84c709962084346433f851a0b8a162c2a911de1a02150c5970d3909e62a58364816f1a1400a8087010a01f434e80b709c6031c2cb8816816f00e401d82d10d3e0054009800b05761b342cc82a1006e1a243478001054e015434083ff053a211433c4055802a002c009804f80121a4a017c04f04f100ae3e18055005e1ee42de80b70e8e064c16386990bb60b1437c802b0932124c2dc844d0b2e145c0da87a709d20fbc3bf83b90956162438685c30f8900ae01787b9086e) (ReplayFast.packedGroup 6 0x17e2257c3fd1025027638d809d0dc1035643f84af052a03540e485e686eb0c1c2e542998c92034c325409d812e02741ac8363020e19dc03284ff0a461f2a04ec2dd0139097e13f88d5120a0a620dfc00104be1bfc2808375088a10143d681bf0e35097e12f85008b0f0edc0c38403090914061ba848f88662aca12fc51f06c60d6438d826d012e041c4d78676837f031c3608771092e1e1440084bd037e0c92077c001091d02763a6838900c60af428082bf04be0274159811f0b0e088204ec74d013a03bc11084470f9503be0d187ca81cb039453380ef011d17ce32b871a86eb258c38d4345868e0dd41a242738a2e1ea43d687290f5623bc2dc84c904e60b043a04273856e1c3c36a8273088e10cc0318757045914a628d85288be3136c4f445e58316023a2f0c42b086e1d5220fc091083d177e27b819500151776130857a830306040ca808e8b0714942c145db823e032e38787ab1536032c21984470ea901e627d8078814b029404745d7823e02822eac42b086e057a2c2c41708d915e6291858480e701cc2bc400d80e600322a1c0730a851606039858087c301cc1f045d180e6261219ac0730669172e03987ea883f01cc20f410380e6040a020c0730081171e03987e48b8301cc4f7429d80e60a722dfc0730ccd16f603986608b6b01cc3f1457d80e628322abc07312bd14fe0398a1c8a5301cc4b4450780e626b2277c0731021131e03985e4898701cc2f8439380e6196a1c6c0730ca10d3e039860a869b01cc303434b80e6180a03dc07300f50d060398600861f01cc326429f80e617ca0f7c07310d5059e1d9848482cb0cb42dc415f92b6006400d8011009d05361dc834080e701cc3cd412b840a28ca056c48b015a1222039c14d00e501e61db857e80e701cc14f877480ef16642df407382ca1cf418783cd018e008c0b2873d02be1bbc18780c70d620d3c039807900ee0d2c1a681ef02561e7c1fd8205062a0e4c1c6870b02ce26643cb80010aad12de21c892687230d1c1a283750021059616e8391072605942e2899082cb12dc3cb816515461c2a100c489090a053c0ca808f04ce08042be416b8806064c2424165810e106c4d98437076e10ac0b58164896f057c377830f069e0d341a5807900ee01cc1c9838d09de159428b85b9083626cc20280cd13790d762d5835c883f16a420f44998b422a021efc5ab07bd06660cc84c6892f066455841438b4a050a0a0c5a5028112562d38a2687330aa41cc40e787f6039a131c18f04c5002e151800a88bf020422f449387aa209a000c5d9000111c623885de881311c4204444988e21122247c4710bc10efe23883be878711c41e1446d88e211b2235c47108d502be24b80ae891b1254057448b892602ba244c48f015d121624c80ae832306440574195832a02ba0bdc17b015d05fe0bf80ae83030604057446188c202ba216c42d015d10ae21580ae885310a40574193832602ba1f8c3f1015d0fe61fc80ae8807100c0574483891602ba233c489015d119624680ae877b0ef405743b9877202ba1dbc3b7015d118e24280ae887f119c057443b88c602ba21cc465015d0ece1d980ae886b10d40574437887602ba212c5d5015d108e21c80ae830f061c057418b831602ba202c43f015d0ffe24180ae87fb177405743f787fe02ba1eac437015d0eb62eb80ae873f1744057418d831a02ba196c5db015d09961fe80ae82d707ec43a40018b9e175c000416784a22a120b2c01b0032004431d415f865a02bc16381990eea057c0b386b1132a059439e416788020fec0b3415f83321dd4163832d015e0e7c39e89950d6201740a6800107260e3413283ad0f2e13842b2870b0a2e04241c8899302d61b442cb89af0f0e2084102815e875b173c20284c884cb0e4c1c68247150a1e5c16a8264873f0e7c3588165865a02bc1c8838d08f2264c20d815d02ca1b44385838900c604ea1cfc2dd072a1e5c2708997048e14fc1d68990872b176413b853e865b0eb4196438f8b2e008a199c20500710cb60cc87750b2e1e1c3cf814d07220b1c1fb815e853f0e3c1c684e7053d0c3e2cb8786853f0cbc2cb829e83330c3c0cc8786861f0e3c1c684e712650a7e18187868333165c3cd416782ce1e1a0a6c49b058e133c1c78393096d052e2918422800300043a585970a0d000621280010296030c370414b8002109419985971285000626182c7000210943e580c70f56049438c8097029610f403283b1072a0a244d1890d053e053437e8199036a13a4056830f0a2e14a4508887d065a1f1a1cac4c3084a031c3d582c700021f2c38c80af02de052c04b843d00ca08742da8a9b08360f544308809090211ec52d82e30f6a0e7c12383e50f0608b4146839504090e7e282876d058e22541cf838b14ea136c52d8589148916d610e8065121a04e408d8199015622bc11681bd0a42168e56a86fc8987109406388b90b2e0cca212c2c700021afc360859708490976135825d011d028605084c30269003613f82c7144a003414b459d89f629a21ccc18f0731164e0e28038822303a408840e7840a039a2b9c0370b99155612682e486630fcc11b422f80ae04520f5c53d027b231c32240af94d604f437b87a50f7a02bc06686d9045e1c4c2dc8433088e07aa121c03702321552117c7a5019a1b6438987bd0a4614ac4d285b701f9))) (q (ReplayFast.packedGroup 6 0x944371824d01b61c2407c81ef06fe05a428b84e110ce0ebc15885450e02167c320834b0fa61c4418d833b06f5036e38480f903de0dfc1b381690a2e01cc2708867075e151438082b10b3e1c141138251049a1b8c13f80cf02ea0b9c1a587d305be1c4414a82970aae0dec06d81d50be90b9e13f839305ce0f1c20e840f03ba16540cf8644844f07bc1b3816901f2145c03984e110ce0ebc08985450e02167c382856704fe09e40d2834b044e191213cc16305c9089e11d827f0726107416f81dd069e09e20f7c0730abe03e41ab81ef129d087e1e284e110ce167c1838309043e155412685670ad608ec23a8295050a0d7210fc9ff07bd07be07c850f00e6157c1ab81690a8a1c041d7851702261c6c15885b307b6173416a84c908d6033432286490d8a0714069811d03de1344436870903560fec10f8af90cdd07be27083ed062e08143848559152d05a62a28701075e03e403981130e36157c2cf8705073e0d5c0b4894f0a1e132413f80cf0c8a192404881c50b9a113421c871113e6037c18b81ef00f905a607c83af056210dc1c380cd0d8a061c09d40f9875e01cc089871b01f20e7c06685b9080a1b1207cc5450e0209fc0b48073075e0ac42cf870509c2033c11387d302c60b7c38880f90c8a192420e83fb01a6036c11b83eb03aa0c5c19d85ca844f01cc1d781130e36151438084e10896033c38283ef044e0d2c32281d502a10fbe2a287010c8a01cc1d781130e36112c06083ee8897024426443ef875e0fbc20e8421019e01cc27081690e0a112c2c085310aaa09342b443ef875e0fbc06785b902d201cc089871b0182073c2e4844a87df0ebc2a287010b3e0334362827f02d201cc089871b083610cc22380c1039e253c16f83ef03fe1914067844b8a8a1c0438281c50a7e112c37143ef8a8a1c042cf827f075e106c16f8073039e1354113834b03ba0dc60ea8644844f1f540eb822685bf272414b41cf82e2073a0b4c1690e1109e633981d50a8d05d616f800c82d30ebc03984ed02261c6c18181690952163c1e9841b0b720e7c210841d0a8505a6039851b0a320ebc18181130e361c1406780c102d216e41cf8199036217d42e585570ca905a618180c108360f4c0b983c706a61742039c3af0562031c1e687050e2e008c38d85cf02ea1c242ac84e7019a033c06086c502d2125c0cc86e30362179c2fd82c9062e09e428b85b90992106c219844701220f4c4a78049078e14141b8807284f3134425d41758e2e0ebc1e680c700461c6c2e782b102ea05a457541758a8a1c0438b83af079a031c011871b0b9e033436281750b72132421984470776253c1f7887709f623f437141758a8a1c0413f83af019e03343628717079a031c011871b0e0a147c1788175023e1c4426487d3056a02440f789dd04f1035e06b814108ae051a0b4c405030e16e4178843b08be15bc2e640b588ee11d40b480b501c50cfe0d789e282ab06142a287010e12015438883fb021e1c240298059030a28c42a2870100aa1c441fd85bb11fa0cfc0aa8584822b06142a287010552017408a83fb0e22015438d85d304f72794260418f831e09ec05843cf879e16522ffc3b7080602ba143c287127d17de1fe819305d9177e1968718822f100c02c81168a8b0aec2a2459d95d6167203cc3fd00f10dc61b8836d067115162a285c185621676387858b8b2e1c62082c28f147e041450945458e061c6407b82d1071e1c6a288c10903c1140611b83e502b211b226bc26d0b39117e21d842b091903b626b82a701da0b3c166808f00ae0b44163845e89af0b4415d87430f6e03dc1c787b4896f0fe425b445f88be043225ac05114f1105602e840302290e8e02b8a58803b00741d1417f832205fc047401d807a1f2400e82d10e61101e1fc80ad815a1322200c0cd0db90f8e21c84e307c3064406ec3b9015d00763e3871701ba1b7404b85970f52031c35e80230f920f7400e800f00ca0f8400880670306132206ec0cd01b90f860a58805037a14421eec4c905a60b540c188f68747297c3d441e183c20cca1b9c0d304f90dbe246848b076e101a1a0c3bd07110cae13283b709090a6601286a1018e0c72012c6cb06561b0c01282990d92135c006429985320e22012c32b0d8603dc02a80250dba00041a0819305522aea1a0c38f0d910096576832b0d8603dc02a80250d920cb40d4432b84fe03dc365831d0c92037c19586dd004a1b2406785bd01220e22195c645039223f436f831d079a03dc195834100461b221a0caa30d890cae1e286cb00aa167c20d843708560f4c4a580cf0a0a0c0c18383e0863b20fc36a430f860619a452a889085eb190c187425b827e2244195847882d3026c1e283d312320f7a06ec5970f51026e04d847a80f70d0412d406f80ba100408b4055882a114c1ec859f05ea1f4442185c510ba037c06e858b0b5e16b4298829507ba071411d8317096a01541d184cb08f201bc1a0807b07be17042fc862706de0ce402080490006076a037c4530b3e210c2d783d905ea17142d687d101be217414a823b0b160f7425a83a308f211fc0e28531062e0154265806f145205a419c836f0986197418184268137026c23c406f80de114c1ec82f5108617141f1858b0b5e16b41ee83a3063a11e43208643072619b41b9856b0a890f8e22983e289ff0ff42ef44c7898e) (q (ReplayFast.packedGroup 6 0x1b1c06386a1054e128c201805d059a05fc5268117011d128e06386a10d8e03b41e286df0dc20e7c2cd86cb0d9e2bcc2678145892a07bc46d81450783128c4344225844a1b7a0b5c3fd02d50e762f185f90816117c2e5839d07820bfc19c80910091089611286dd0bb2149c11286dd0bb21b0c06386a111fa1524363422589d6174c3708539044a134c15d86c6844b13ac2e986e1099e0cb453681c50abe0b7436586c305761b1c02a825706520c0c4b683a5002a06ac19c8169044913ae27586c30a4f06a447a44eb8a4e1b1c0da84d309d621b2293c0c70d420b0e15282c304150af615e808e895f07ec2574523813a1d32290c8bb0f951436032822c8a030ff41f8842908c2122c0c083e500260a82224c42b036d06561c481950a590a5e06f8296876b0ed422441cb83aa072c37244fd84e625d226bc7e70d7d134641186ae810b021410644cb87861bea21ec01b087913064bf84b1095a146c19a849f01f110f600c8011087912ee2b8856d045510f621e86ac8483126c0f74227848208f41144017844e005a0bdc17b002d12d625a80168943135c00b447f8af2005a1eec3dd002d052e0a5801684eb09d400b425d84ba005a017c02f002d0c861908016864b0c9400b4477921a005a237c899002d0e5e1cb8016817f02fc00b41c38386005a235ca9b002d11a64d78016836706cc00b400f801e005a216c8f7002d041e0838016812f025c00b43138626005a090c121002d107e56b80168437086c00b441d8eae005a20ac92b002d10364648016880f201400b4401906e005a030c061002d085e10b80168447088c00b406580ca005a10cc219002d08b6116801680d301a400b422b8456005a118c231002d0fbe3f0801687db148400b41bb8376005a135c26b002d09b6136801685370f0c14d43e18866175a1e1c7c70b2e1ea41e1840087bf107c1c443db893617c21e1c7c707861af42cb80c70f51018e031801687030e0446843c387860aa41e4c01d0e910f0e00e874905761cc40c283af8aba15420bec2a9011205f40754215842a005a11dc23b0c8908a61148016837b06f400b43ab8e3a03b4373439b88a216bc2cc85c2872716b44da426184c2005a1c3c5fd053d087610e801684af126c29c85a5140a1f540ad831b0c8e190c31885d10aca159c1d58256869317ec025834b12de22f207ec0fd073e0cb4360831986321aa207ec59706922984350801701fa101409085b90a562c221a8c523002d0d2620284a085930eb41a882c9069221dc23189c086af0eb42dc4351875a0d4455f83ad06a20d5c2e6856d0b710d5e1d6835108760a0c5844351880a1a841ea80cd0d690d262158348869f2a8c00b4349886e2c221a3c425087215ca19ec5e702a10c661c786be85cf14ac00b42c9875a0ab20fac1f5002d0ac62cd833c815f0edc05742ad92c6005a143c527002d09ee21c8406828f177400b414188ae27240a0836b028d09e621681b682d70edc0b5427187361ada134c5a91235021641d8084836f09a421b81b684d3268c202894a84ab166c34840af82fe02ba113c52312e5082e27e801683df169c18c89cf06910786138801682f7098439c4175865a0bb40b4c269002d056e22889ec82ab2a341d3840d08fd05460b181710695045620e83d281f30f4c1e483c70b9503ce0bd85e480db28bc0244027875215aa00bc0270e061c6403680170e12162c387832d01f20a340cc406d802e1c642c5870f0e1203e412a85170b72106c1468172802f1c6400b87110a8a1c042cb870f00da015407985450e02005c38885970e1e01b402a80270e060cb42dd85b9022a0d5c15884030326122c0ad846e822b005c38885450e0201b402a80270e060cb42cb870f076e031c0b586a481e71014575406d8e36009c160870280a7113c1ae4017802e0fcc38783fb0561005e38c859d0b82005c0138703030a03cc02982a9022a1052029c0270e06061419486e3110e043c02c805300da04ec202815509821c6a079c0d30a8a19243804017804e1c0c00b871b0ba61c6200bc0270e06005c38b85d90e31005e0b481ef0b7605442af817501e6081400b850081e705440f082050a8a03ca0f0c1e1040a009c381837b01ce0174154866f00660d141a38a91078505d62a2870109aa05d20f7c5450e02132c0b4810902eb14e42cf89370b1a280c14b89510b8905a62a287010dc623f42a2870102c3081449a864882a3009c2ef870281f31c64013870301f21c5c2ec85450e0223bc0a886e281f3151438088ef0dc6058413f858b0e1e009c381859f0e0a157c270828f035606e40d880c1018e17d42f386a50c8e17ec15481a9065a0154388829501f207143848559074a0ab4164803f063e005410541618e361c640b481610dc505a62a288ef0e0105862c5870f004e1c0c2e980cd018e1b1435282a904f505462c5870f1036033406386c5145a1a9207cc58b0e1e009c38180cd018e1b1423486a481af058406b40db8abe206c27d8576804f009c38c407387c21322013c3af02d203e428b80730226031c270886701b619a426888d906060e940138251049a270c19c85650a8e14bc02440db83de0d9c0b480f90a2e01cc27088670a8a1c041d7859f0e0a036c1a8849d02a2159c13c850d0a6e0a1c2c04151875e01cc27080f90a2e036c4e1830912fe1c140d8815100e6) (ReplayFast.packedGroup 6 0x70c1c040e7880a161a017c3fb00ba13ec1798205005e0c541c840e1858e12441b589fa81bf061c012409d84a20734507401f8f96007c0704049835a072407d827c803f007c3e5809d009203ba04ec8b30f5a1f2c06680e6803f007c024c8b30f5a033404e401f8f9604f41a880490dfe06d406f88b30f5a007c14882ab019a00942dc821d0836145415a891f02a6091409787850ea2154209ec8b30f5a03943e581bf091e1f242dc851705ce088420580490dfe06d406f88b30f5a1dc406780c112fe06bc1ba8a1081bf012427486fe80931f2c02481f3099606fc58a404980921dc406f810301cf009441281870be5037e024874d102a06a2059c0970049022e1fd802e80931f2c00f829101ce037c012813d01de012428b85b9091e0874235851502360b6c19381f08093007c0f980e70996138445987ad019e037c012813d0e9a1dc404b80f700921e1402e80f9011625fc17e886d043e0dec3db408b85fa007c3b881ab094e219c045813f016619dc0328034827f06c413f82c706a617d42f3829f0c8e188c16f87d30c8a155c18d833b03b503e606784e1018213040d883530bea03e4433808b051a278414f40f98a32146c2ab80f88093138418181990bda03040d883530bce17ec024817102aa1744433413d81be00940f980e70996138445987ad027e1e1418185ed007e04f209fc0df004a017409ec1850552154400f40e791661eb43e581bf01cb0334012401f8f96007c070c8bb0d81007e00f86ff0e6a165c3d680cd004a0a9c04b82cf059a12f412e80e5081a19dc2db84688097108c012401f803e1484360401f81c21cd406f80e704a203dc012877109ca06d43e58097097a0b34167809103061034216841b080a111433b87ad003e05cc4a681f902c603041a488bd0bce012c0e38386822f179c1a440e7804a1f240df87ca81c3148c06fcb0d0f95037610e851481730634012c025063901ce160838905d6192423880d300e5022e11d813c810307ac2da856a80e70fdc154822e80b70ff40ca402f8212017428880e709f1009636f80250d8e00bc15d86c8805f0094363803d01c100961e680250dc2002401786cb11de033c06086450392278a012c0730dae016c01286dd005e13a436583470992024406781b50c8a19240608335139214fa039c05b004a1b7401786cb05321b842e7857309921134048899f01be09fc06785bc804b00bc06386a109d206d44bf80c1019e016c365808b0dae0094370808101721ddc18786cf06ba014c201844d00e502e60e4864480a7014c2e54081805e031c35080250dc203040da827f019e13a42cf86cb0102174c19a86c904a2073c16f853f141d022e01780b90116020205cc02f018e1a840da84e911ce016c04580b90d9e0c0c3348a5507a502e61fc81608117031c35081b504fe167c02d81990d9e0fec3f7823681030cb41cf86c902261b82017c0810d86016c1e680090dc200bc022c001050e090a017c1450d860204067805b079a0024370814b0dba022c01785c906c900be04080c70d421b0c2cf80cf008a1b3c02e805b02120f3400486e102961b7404586d70d9603742258117129600bc2c98644805f016c1908317027e236c22680d30b9a08d4264826b005e19e41af80b8822f167c13f829709c20d9c1bc82e70b720df40608343062e04fc1e58581034a03a612689f70aa903762018073089a10ec4f9894b062e0d12022c05b079a0024370814b0dba022c36b84e1018e1b0c35086cb06520c0c0608891008a106c1cf85b9061e145c17381b10966270c4a5817f0739022e02d83cd00121b8406386c30d420b74365808b0d9e0304022839f089209ea022c30309c2031c22583a50332011419c408b821201741fd8205062a0d144a540818d861b241c4864901a6031c32586a080b7089436480c70dbe0e3c37084c90116089436480c70d421b7c13580570102024407486c70936133c08b86dd0faa09fc1c786e10b360534367805b105a0f4432281d503ba0d2c14b82df0dae0e7c0bf83f90872037202dc28d00b50536194896d002a06ac1048145838a191208bc6df044a1b24063838f0dc2022c02d8001050e09b426482590d9e0a344b640e98dbe089436480c701d1022e11286c90dbe031c04586c701d30e3c070c2d10dc1022e47e86c280b70894364805b0d96003202dc6cb0182033c04585e700b5022e1408a2080b7089436480c70d421b1c36580c1022e033c0458329028a1b0c07683d900620174153861105c605740b1815101c208cc4cf847308ea224417e810d01d2023c02d86dd09aa093429d4145818e137450b814d0bc6179c2fc804b028a05441714145849207f2045c2250d92045c06780c10d8e1b7c36586cf028a000436e84bf074a022c0a6863704960cf2045c6cf074a136c06386a10b361b2c36180ed15e6022c50383cb06760bfc2638048828b1b3c08b86c7018e1a840a28ab501da1b0a0a6c1ad05020a3a0a2c6cf09b6045c11286c9079a002437080c70b361b2c1e28af3092a07bc46d84550781045e11286c9079a002437086c70dbe031c350859b0d960e7c08b86c309ba05343678013096e1b5c1e28af30289053611286c90dbe0f3400486e1073e0b6406386a108060f8c36b8031078a128c16b808f0ea20ee40a688c50909128e16b817e822f089436483cd0012)))) (q (q (ReplayFast.packedGroup 6 0xc35f803d008b01c400f809707ba0b4c38384c905aa0b442998065009a1ccc0998551056604fc155403d806a031c35f80cd004a002404b801f07ba0b4c383853300ca011409d4007806a0b440024003806a00141688035000a033401280c705ba000c00383c9001e00f4030c6ab1362106c02fc40d099100f601a849109c203e4067803d00be0f440e7405f853e03042f5403d847603a2007c0250e3e078c03a83dd0dd60b4c032800f099214cc02f847f00c2013437282ab092e043457b80f50e45001e01a800500061134066803d000e191201ec001004a07d42e6854b15c5001e002844d000215cc24881d703ea106c0ee81d90695001601e801e80070a040038035089a0b1c066802505ba16ec04f83c900ce06740cf80bf0922074c2708281000a000c00382c701f225fc19a88e7060e073c2ca840f09dd02fe3e684ad12fe239c1838595081e130c2d8406785ba00d40668025089a027c1e48281033619143e681e307ba0b4c0d8849f0dd614cc26481a109560194007806700fe084428b8011058a04fc26c86e4813f00040fa85730b9a152c1b88ae280c301fc12e8061037a08c2027c2d3003d0116299806500be04cc0478261023e0ed42a0403585ba013c01a80450792027c01287ab0de6094435a801d003e0f7404b869307c20194169853300ce1d54168814b080e1c94394409f85ba01141e487590205011602280250f56020c0184045809e1ad400e801f008a0c941ee80970d261eac30781f480a303c41474045806a1bcc2af801d003e25d43d585cf05a209ca01ac04f0d6a007400f82dd008a133c24d80bf02420f2413681570e52027c04b869300a206f4032846913fa00d204fc759013d055e136849b054e03b40ab869300a206f410384a1038a110c3bc4121809e1ad4090804482af0a9c0dd81df09e2055c12e4121817e126c26787590206009404b869300a206f4032805f006a27f40c340ef85a2007a05fc01d003e232c00e801f0eb20f7404fc025056e0032022c04f0d6a0b7404f80bf0089027e16e8045009e1ad404f875902060c84012869300ca01440de805f006a061c1bf8310808b01141e440cb84da046425a40bf803a007c3ac810302e1027e16e80450792007400f87590206009419083dd0d2601940de812f00be0c34299813f0266047c20e4045803a007c02287aa809f007400f87ab009e157c01885cf050e05bc16384c90b72024420d847b089a17342b9853105a2133c24d84b905ca1ca440381d70922171a027c7ab003a007c3ac82dd0792013c1cf84c90206009424981a90242062c03181a30ea9013e3d582dd079205bc3ac8103129a0b9401286f3048e025c027869300ca06f4114846f0bb61072027c11d019500760d387ab01de00743798405009e0694034846f017e0974079809e834b1eac07782dd00620f242ed8097003a1bcc3ac841d02be0d440d240ef8f56069c16e85bb01de008c0d4809702de007437985db05ca091c083815f06c206f40d941a985ce2a4a0d3c1a70045013e01181bb037a013c0618025023a0ad410a822301e604da0d3c0c30049069615a8153020609740128469023a013a07fc36906da12c200ec5bb00461eac3ac82dd053a009400e80ef012e279c123825107920ab41438433088e041c20e850d0d250076018801d04a222f407f82e4832b109400f41918e66063651187b4830f0974234418184ee0ff401b417f8a7e07e20b8c3dd0049058609d802482ab1764143814f829e0e2209ac1350049053e1dd8b12829b069c28a410f88660092072c145004902b60188782811b10c40124059823e0092018c3ad006210ac1564031875a0164018801f011a057c2ea8282811b00c400f83ad0a3e165c04680e5075a1014156408d8e82008c06184930b71016604680ad075a147c2dc814f03c20534176815501fa016423384030af615fc05b81fa80b305341c482bf077a15ec2bf81fb14c602dc02c810e82ab03dc157414f84ee0eb428f85b9029a0bb41a0857b0afe144c10184ba829b0604241854c815b0eb42028abe811b0d3c0db80cd00d70f542f0403783261fa2018c3ad02e20a1c2cb806b086e0ecc0b380ad029a06340a784390a6200dc0bf808f00620b240aa808d11ae031c2dd855f05a213f20aac4d1093610bc2f8827080d70a1c0358356828f0c0c51f406b850e055421f83ad08c6051c0b0818702e210f400c801b00220be417d8155087e118c1d68287031a01ac2f785970eaa10e40fb89a6831b154c11e857a82ab02b41d6857302c2061c2cb87550022006c00c82fb087a05c42e683e50aa6055405785ef09b60902056c171075a02b20c3c171075a10ec21580ac82e30a1c1d6817107fe16e20a3c037028d05c60b083ad0ae605c41d983bd076e119c271818707f217a421785cd0a62154c047815308320f6c4d34187875a15cc0b883b70026119c1d98161087a08e40b883ad08ce11942cb836e82e313241d6816102e2031c07e8191091a117c06681b682e305841d682870b2e17842dc4161875a152c2e6851f0a960eb421f8147087e147c1de850b011d05562158437134d05361d68525086e15ec0b3823d0989039e1e68009003e109451280cd004a039c42d40f587f603d20a2c12504f104fe12e81bd045104f610a817a825f06f405f41138e3a1ca4089873081f7) (q (ReplayFast.packedGroup 6 0x452098c00700190476011811c825f0094092c0af0711009602c80250711006e0b4801a8143078410d822b0462085c050806300ca023c476836080f7156c03d41238392172a076c20b015e13da06cc0af011d0356031808e81330364069876d03a2035432087b506620c7c565878280fb025c0a6807c80df01bc05382bb0e660aa41d7406f85761ccc15480cd0f5609d404c82bb0e66015403740dd80c60e2204cc18100e501be3da83f5073205f415e405f85ee058202bc00901ba007435f80070eda017c0068733079a048c37e82a701da166417182e102ba026402b849b148a04940378782824b24ec24c845d0b8d048e00e8007036a290c14e811b80a20c140824057800e0b84123801d05ba0a9c0f384cd00ae110410383c90356040c1478051020a1644182405f89d21bf426782dd09c20f2400e86bf09ce1e0c01787b500ba001c2cc82e305c2091c04c84410e6609fc02f8122822b046c08a41238ab6171a06ec597001101c613385f6809b0fdc05b80310f061bf41fe801f0e66024426f85310f6a15d42bb846310f2099a00fc313003e00c42148009009a0ff43a5404d825e007c2148009082600c43a5804d032617fa026c4290245007e0ca801f00e203740928413009a04be214803109ad049600f850f0249007e0ca801f07da049601883831345007e209801e824700c420d851702450376018841b0a2e0374091c7830f56139c18189ca81bb10a4189409b818e0c62048c6fd09a61cca043c3fd0a9100b603a8011850e004404385d9029d0066198809b025500462cb8287002200642ec802d0bb207840668a610de60aa4150851d05d9006600c801109d20a1c01885d9036a03743ac834f0836043c05e8a6101920b0c1c487290c8a0244033853e81bb294c48f402d821e16e200cc7790032004200dc2a9014e0bb200cc0cd021e0d3a008c0110a3e07ec06e4011802217bc09287788023176400887550b06048c1a781e1082a0de41c2857f043208c408c81c1018600b435a818f0711004601885d9024a006c00c801105de125c4c1811904ee06640d582870802028e11880a3077d04962ec8525019a048e05285b8824317642dc841b070a05cc0d581e10461047e3a480310e9500960318024823b016420c411b847e0582014c59700650086014802100c103a61b1846b02a603a208ac04b07ad041e1f5809b82b2026a07dc09f0d9903c605280f081f3027c23540f5851e033c14085ca81e723f438e40f1821e256a03fc07f011d03a60928122804b04dc01240e38272009205fc405004902d60bb8024816305e4012406380c60092032c065004902be0c480248157060c01240a7830a0092052c447004902860988024813f0474012409d8b7611c204dc5bb08d9007e2e6801e812f07fc00f408985aa007a03fc2d7003d01e616c801e80eb0b0400f40718aa6007a034c54b003d019e2d2814080c313b42f6405f8b560a5a026c403015d011e1e38114807b09dc03c403b878629ba01ac0a3007500260048034806700d43a040238876007a00ec0c3004a031c01a80230846001c00e809701f61c1c032847701e60b34097873311de1bf2011c0070fe1007606385970069001e003801d0b2e00d4063800301f9007600382b7004a03dc2cb8023003e017c0018404801f0e7c00f4007856e0094003800f003a00f402380330141011e04b811d02361c1c0478065042a04fa01ec06300ae10340c1826b026602c408f83771345007637e801d0f8e094400782b7004a00f42eb89a300d20a4c09d403d856e003c01280338512000c0a2401d801e001c15b8025003a0a2401e8144803b175c20680a11346046c034813d011d003e15b8025000e025c3b682c706b20d8c10e846b020e046c3838065027e1bf40bd87c704a2003c048840d00661ccc168801f09d201c400e842305ca029c1f481630a7a14a45054033856e009404b835906c6041c3838065043a001c235811b027e003c0c1804d05221ccc16e82ab0aa1003e15b802505ba025c1ac8363020e1c1c10e800708d6046c032813f0dfa05ec3e3825101ee023c25e84c9044e007c016802305560b940ae8762800f0adc01282dd012e135c07d870700ca001c044807f02360b3c09984c90ef5001e26b83cd056e003c1aa821d0a0a1afc00387b5004a108c0b7841b012e03ec383806507621db409f86fd02f61f1c240880908f6007c227845505a2254c04e8732801f0adc012809709ae03ec383806508ee04e40a482b3027e0adc012809709ae03ec38384770d7e001c00780ab00ca04e40a483b1045205ec3e382b7004a025c26b80fb0e0e06f437e847702ba2532007c4bd0321001e15b802509ae1afc003809701f61c1c032813908ee0ec427a800f06260fba007c09701f61c1c032813908ee05243e3800f04520e5c10a80a4801f1c1c0d58033037a0f5c37e83f3008e1e0a003c2b7004a025c26b80fb0e0e01941d883cd0d7e108c1aa816f043a11ac08d813f02f6168a002c0c9017a172a001c007006a01140028003019a009406382dd001e018401a80c1019e09fc16380c700ce11ec04d847905be1914324807503ba18440a880e303ae096c1ae407583a6075414f86130169019e01a800505ba106c1e881f501f20f22022c03d006a031c35f80cd004a0b740224003806a033401280c705ba) (ReplayFast.packedGroup 6 0x59403580e914ca0ba40d94037819a00343d5801f001a03343798169065a00dc530402b855205a41c483a30c89008e0b48068803f003409d401380060e4c2e5400d808a004c01c803d03260fdc00681f314be00c40f083fd004601040b583b70852007c4d1857b005614c40438090808300e452f803d03260fdc02082a5022201c2020c03914be0ff401e819307ee008c018800d03e60e241de8485085201340cb40398072165c1948003001a13a42cc803d03260fdc07b83cd0eda06d415d81050e66084c06480bd024e04b412f81c90bea17ac31f80410616146c1b484ab0ad61624036c253022e12442e14041800606d43b684e9142212b42e885890b1e1044226845902561ed201cc03d0abe00340f98503000613a42cc819307ee06d415d85970e661db43c1821311de25fc06480bd024e04b412f81c5039217ac020857d0b5e00e406883228083000c0da84e9142212b42e885890b1e104422d853f00820ea419c402784a6009a025c0ad0f01003656d800d008b000c02b8ade801b003402282bb02d2157c01b832d00e61cca022c00300ae2b7c01ec1390186004e02580b9002303740b0400f82c204d403280fa801b132c018800300ae047c37e818100621afc27f873304fe00340078011114a1ed2008c11907e2004c2808011062612ba009c3fd086a0ecc1004011806214044d1400f80621afc399876d04fe03141ef400d806213fc39983fd076e099401e801f06261224230818c8017132c001800d0f5600cc379834f0bb2004420d8395001e004c20480170f4601540058808802f239408383e4801f0214019400b82ba002c394400d8996000c004800d0dfa1b9c14385d900220784022800f0dda02dc0cc81210afe06ac051400f80061b9c008806d0182176416186e500aa09fc37a83fb019a000c37280550dea16643738011099e126c1a782870dd2029408783e9130609a428280a1039606ac2e583071059003626580030012003400b80cd001e020c13782a301da000405d400f819a0c0c265800f0a2e01dc15d826e80ef1d2c1d5800114a6224200bc00d0006002440d84cb0112000c03b82a905761ccc3918017002101de001874b0e761c741d582870002017427d82a708a6036c220820d0a62133c0e2825500ed003600180091036132c00680cd033206ac00785170119003e273800e811b023406e8230811b06640d580cd0e9600042dc822b043a03c2006c00d0113020c06386bf0d5e021627d81548107026c001400d800601540048083001a0aa401680cb0f6a022c3c1408380060154004881b01060aa4148881b010a005e02e84fb002d02161ca87828107133c24d80030b3200243a5873b0e860a1c000805d09f60fec06d8531056212e418b81c505960822014c0a5005101fe084833280f3166413f80c50a0d006600c8079025501f600180550f6a1db42cc84e90332033c06088e7066a1e0c1f483d307f60c1c091825e80f3023403ac417026901a6084820e8043008432285630c91011e47e8732808b031c3514029821e1d52001c0750005007605880d8802f2144042400d803a1cea003c00701f20d82003c065037a101a001c00d0b2e000c003400f8606011c4e584210111001e003800d001e0f0c08a8287131a16e40788069002d003e0068029018e003c0068045000d01b618481b91059014e06780c1051e06c41a985cb0ba210840294059815602d4047404f819e00ba022c0cd0d5207cc39b80cf005e1cec059804f0d9a01940de830d080e256c0788044809f03e40274053860e272a017c4e106060664060804700c206c41a985e30ba217e4036400d801a1d2a00ec02f0e85001e0038597003a000c373405185ce046a00ec0070b2e039c0038029079a000c00e8115000d0076003800f005203bc0da81990d5203cc00e84e9019e06d438e80c1066a239c1e9830704fe0b1c28b84a50b2a1424028804f81e204cc02740518e3a1cec39b807d012e14543a1821100a607240f6401d89d2033c38e80c111de1cdc19f4007800e00743a5404580b2038a003c6fd0e9601143b683cd001e001c0da84e914860414182808300a1000e001800e808b003c022874a806b138414d400f80ea003a011c43502cd003e00785970239003e08e8033018e03f400780cd01be02fc03c807f00c60582007c0d5020600cc08e80310786031c07e800f026200d420180cd001e037c05f85b90916008c23f40358062003c06680df017e05842dc803508fe008c246413189c2033409880bf12c213ca08ec103001b03bc39980070eda0032081c74b0b2e00cc3a580cd001e02fc2dc811d049d035608180d5022a1bf208dc3511305040e08d813d01aa040c1e48031056e23bc07787328207165c3b68102827b035409dc0cd0065046e06a874b022b033401440d5822a1b9c06a801d0d45045606a8115026e13a400381b5003a290c355811a827303f435f4137879a031c07e84d6822b0354354874b0b2e039e063803281ab035437e800f017e16e41a882e7023a260a03ec20500f9035608a8007036a29741e4803101aa1eac09b80e70f0504de0da84e9028d045606f874b001e02fc2dc85970a2e093c0198023036a122c33484030e75035602580df032a0cac08a40898606139c2a184a8809f0584027808901a904ce05580b5009e023a08ac04b07ee))) (q (ReplayFast.packedGroup 5 0x1ad439487a9014e01543d180170de60aa41c983e90c8a071403f8779003600fc2a8401b801a0e9419b8061063e0c0417a401780021ca40068003001200b43d480550f461ad400b80210ef1005e0538001001a000c1fd82050166005c007400980121afa00cc00d0006006408480b1015e079419940098006002416e800d0036009613780250dc9006e01380a7000200340018055090e1ed4154801b07ea027415080ea804f000400680030de6002c012c01b0abe0272004c6bf001213a400680030b320b7400080a70f561ccc3da83f500321e0c02f827f0836005c3fd825f00ce0c5c15c81cd15960d3431a4009801a000c02a87328003033400183cd001200ac3a5802507920a1c39b8599001a002c27481b5019e000406085b9066a239c07883e907a61414013402b804a00ac3b687691362106c1a7402b857603341e68025000600241378003001a16641e680250016002406788ef01820ae4319802b0bd500960638024805f0724006853f0bd617442b04025819a00941488003001a0f340048037005e1cdc37383190756013c469873b01a6017415382cd00b20432017c2bb004900ae0e48285052900960128003001a13842af83cd001200dc01587370dce0c640898055019e1d0c017873b04ae017408483fb040a022c1658315068a0194203815e805700dc01881ab00721c7c374802b0d5500e6145828d0182000c2cc800d09c20e6c1a980530ba212742d683cf138500de0da8031819e0304006800309c2024c1cd897f079a00242608027860e0e3431c80f4804b1afc399855f001a000c04e83cd00121d2c00d86fd014e13840da897f00f9007e03d817e801f058409a8065013e1a4a006c00f001a1eac00f800d001e00cc05f816505ce0d440978754801f007c09b80df004a000c00680090e9602fc0074025803e02e40128027026e00c43e381e107fa016c06e8389036a0ef43b7818f0f06042c4b6848507160392018c137004e007c05c8031065a02fc0b2803b0a2e0bc4334804b080601d42454027803e00942748003001a00240da809312fe0aec01381b5000623bc0a1827f0182033c15c86330c6a17ac315849f122d0096001800d0012009400f874b017e00dc007c0b3001d00de0018025003e037c04d4025803e02e401b86fd017e05940128050806f000c00f80b9026e0aa40ba806e804f1ccc05f80b90e660594012847e803f000c2cc800d003e03343ac803703e613a40da87ab00620cb43d48a610186032405e827505861ca44778143025a049c01c84b1095606bc2c485eb004e03fc180806d0ad5009e2c78589000618f42df80270822116c14f40398a2e) (q (ReplayFast.packedGroup 4 0x23bc06480bd002e165c001800d00aa1ed400a8782802f001c09681290006166400684e9112a294403383a7003d00562a783308023003c2cb86fd00de000a007c007001e2982004c00d074a000c02a856500120202007c5970d7e030c00340098a6a0022003c001000e00cc2cb80070006015c3a540078002001c3ac85970eda001e15d8006801328bc00d40078012000400680030b32001c27480150e5206d4024807906b6010c32f81e907d2109a003c001002a1bcc00880010166003c0038028801f049400740158b2e004615d8009001a000c2cc80150e66031400884e9036a01e408080990129004600a86fd02d2005c24d84cf01ba004420f821d051100460b480dd083e085400e8010802f002400a873300421bf40b48003001a035c02a87b505ba037400b828900320e2c10e878309c20e9444a822d02da145c04040218836005e0928010802b00043d5400f800202cc00740098576000400b80090b2e1ad2004c009002e133c006800305ba00042cb872900aa23f4379800b14da0aa41ca8257038a0ca41c4801500c602a413140178d7e002400b80030b4200340538021004a015413f86fd0f6a0aa41fa8908804b0b740068025000500860238008802f000435a872911fa009a004c2bb0012165c004802d006a003400185990002) (ReplayFast.packedGroup 3 0x3000a00043ac85970ed9000e02b8002800b000400880050e52000415d8032800b004400680030b32001c02a8009099e23f40058a6d0a72095c0ea815b109e146428d800480130004008800f0f5609fc001800d00aa1e8c0198599000e00b43d48035001206d43fd80c9017a04a409680170ef20fec102801508fa0e8432281c907d2004a00ac00d00061134228845707ce00bc1b94009801a00040088033001e1eac01687a9000601543d186f3002a1de41d28035000e038452780090ba2190c18f832f094e29445124015800200cc1fd805d0046081408482ca8023011415d8adf1472001c00881b511fa))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H4 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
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
  have good : Claims4 f s2292763 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1007,Z2264,Z3382⟩,⟨(R u71 Z321 71),(R u57 (R u26 Z1244 26) 57),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3900⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u50 Z1724 50),(R (R Z2697 u114 114) u124 124),(R Z4000 u22 22)⟩,⟨Z794,(R u101 Z1938 101),(R u57 Z2919 57),Z4110⟩⟩,⟨⟨(R u10 (R u1 Z37 1) 10),(R Z1072 u69 69),Z2340,Z3475⟩,⟨(R u71 Z362 71),(R (R Z1391 u89 89) u123 123),(R u57 Z2499 57),Z3939⟩,⟨(R u93 Z644 93),Z1799,Z2783,Z4037⟩,⟨(R Z833 u145 145),Z2025,(R u57 Z3010 57),Z4131⟩⟩,⟨⟨Z157,(R u95 (R u71 Z1169 71) 95),Z2372,Z3644⟩,⟨(R u26 (R u10 Z450 10) 26),(R u95 (R u93 Z1583 93) 95),(R (R Z2642 u113 113) u123 123),Z3959⟩,⟨(R u7 Z716 7),Z1866,Z2821,Z4070⟩,⟨(R (R Z914 u90 90) u114 114),Z2060,(R (R (R Z3233 u31 31) u64 64) u191 191),Z4158⟩⟩,⟨⟨Z285,Z1212,Z2409,Z3750⟩,⟨(R Z514 u3 3),(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),(R u60 (R u50 Z2658 50) 60),Z3979⟩,⟨Z765,(R u101 Z1899 101),Z2863,Z4089⟩,⟨Z947,(R (R Z2194 u44 44) u171 171),(R Z3315 u124 124),Z947⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z1019,(R Z2275 u124 124),Z3388⟩,⟨(R u71 Z330 71),(R u26 (R u10 Z1294 10) 26),Z2472,Z3913⟩,⟨Z591,(R u50 Z1732 50),(R u37 Z2708 37),(R Z4005 u22 22)⟩,⟨Z798,Z1957,(R u57 Z2923 57),Z4115⟩⟩,⟨⟨(R u10 (R u1 Z44 1) 10),(R Z1123 u94 94),Z2356,Z3506⟩,⟨(R u71 Z367 71),Z1437,(R (R (R u50 Z2562 50) u58 58) u178 178),Z3945⟩,⟨(R u10 Z664 10),Z1818,Z2795,Z4041⟩,⟨(R (R Z859 u89 89) u113 113),Z2030,(R u57 Z3014 57),Z4136⟩⟩,⟨⟨(R Z162 u3 3),Z1187,Z2376,Z3661⟩,⟨(R u26 (R u10 Z457 10) 26),(R u95 Z1588 95),(R (R Z2646 u113 113) u123 123),Z3965⟩,⟨(R u71 Z733 71),Z1870,Z2833,Z4075⟩,⟨Z919,(R u57 Z2074 57),(R u95 Z3246 95),Z4164⟩⟩,⟨⟨Z293,Z1219,Z2420,Z3813⟩,⟨Z525,(R u95 Z1637 95),(R u60 (R u50 Z2662 50) 60),Z3985⟩,⟨Z773,(R u37 Z1906 37),(R (R Z2884 u64 64) u184 184),Z4095⟩,⟨Z958,(R (R Z2219 u105 105) u123 123),Z3320,Z958⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1023,(R Z2299 u173 173),Z3424⟩,⟨Z334,Z1341,Z2483,Z3920⟩,⟨(R Z595 u74 74),(R Z1759 u114 114),(R u101 Z2736 101),(R Z4009 u22 22)⟩,⟨Z802,(R u37 (R u7 Z1973 7) 37),(R u57 Z2927 57),Z4119⟩⟩,⟨⟨(R u65 Z68 65),(R Z1128 u94 94),Z2362,Z3551⟩,⟨Z386,(R (R Z1446 u90 90) u124 124),(R (R (R u50 Z2567 50) u58 58) u178 178),Z3949⟩,⟨Z687,(R (R Z1840 u44 44) u164 164),Z2806,Z4046⟩,⟨(R u50 (R u26 Z873 26) 50),Z2035,(R (R Z3129 u29 29) u62 62),Z4142⟩⟩,⟨⟨Z181,Z1200,Z2385,Z3670⟩,⟨(R u10 Z462 10),(R u95 (R u93 Z1592 93) 95),(R u50 Z2650 50),Z3969⟩,⟨(R u71 Z742 71),(R u37 Z1885 37),Z2839,Z4080⟩,⟨Z926,(R u10 Z2135 10),Z3293,Z926⟩⟩,⟨⟨(R u7 Z305 7),Z1223,Z2435,Z3824⟩,⟨Z535,(R u37 (R u1 Z1666 1) 37),Z2666,Z3989⟩,⟨Z778,(R u37 Z1911 37),Z2892,Z4101⟩,⟨Z969,Z2250,Z3324,Z969⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u93 Z1054 93),(R (R Z2325 u105 105) u125 125),Z3469⟩,⟨(R u7 Z342 7),(R (R Z1365 u28 28) u155 155),Z2487,Z3930⟩,⟨Z626,Z1773,(R u50 Z2754 50),(R (R Z4015 u22 22) u62 62)⟩,⟨Z809,(R u101 (R u71 Z1999 71) 101),(R u60 (R u57 Z3000 57) 60),Z4125⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u7 Z1139 7),Z2368,Z3604⟩,⟨(R (R (R Z436 u74 74) u89 89) u105 105),(R (R (R Z1524 u22 22) u29 29) u62 62),(R Z2616 u179 179),Z3953⟩,⟨(R (R Z703 u74 74) u94 94),(R (R Z1844 u44 44) u164 164),Z2811,Z4066⟩,⟨(R u50 (R u26 Z884 26) 50),Z2055,(R (R Z3208 u94 94) u125 125),Z4148⟩⟩,⟨⟨Z185,(R Z1205 u22 22),Z2394,Z3696⟩,⟨Z503,(R u95 Z1598 95),Z2654,Z3973⟩,⟨(R u71 Z749 71),(R u101 Z1892 101),Z2850,Z4085⟩,⟨(R Z938 u3 3),Z2170,Z3305,(R Z938 u3 3)⟩⟩,⟨⟨(R u7 Z316 7),Z1227,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3868⟩,⟨(R u10 Z547 10),(R u101 (R u65 Z1692 65) 101),Z2683,Z3994⟩,⟨Z787,(R u101 Z1934 101),Z2908,Z4105⟩,⟨(R (R Z992 u28 28) u148 148),Z2256,Z3351,(R (R Z992 u28 28) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1011,Z2267,Z3384⟩,⟨(R u71 Z322 71),(R u57 (R u26 Z1245 26) 57),Z2462,(R Z3902 u22 22)⟩,⟨Z579,(R u50 Z1726 50),(R (R Z2699 u114 114) u124 124),(R Z4002 u22 22)⟩,⟨Z795,(R u101 Z1939 101),(R u57 Z2920 57),(R Z4112 u62 62)⟩⟩,⟨⟨(R u1 Z38 1),Z1108,Z2342,Z3500⟩,⟨(R u71 Z364 71),Z1425,(R u57 Z2503 57),Z3940⟩,⟨(R Z647 u69 69),Z1813,Z2788,Z4038⟩,⟨(R u65 Z840 65),Z2026,(R u57 Z3011 57),Z4132⟩⟩,⟨⟨Z158,(R u95 (R u71 Z1172 71) 95),Z2373,Z3645⟩,⟨(R u26 (R u10 Z452 10) 26),(R u95 Z1584 95),(R Z2643 u113 113),Z3960⟩,⟨(R u7 Z720 7),Z1867,Z2824,Z4071⟩,⟨(R (R Z916 u90 90) u114 114),Z2061,(R (R (R Z3234 u31 31) u64 64) u191 191),(R Z4160 u62 62)⟩⟩,⟨⟨Z287,Z1213,Z2411,Z3756⟩,⟨(R Z515 u3 3),(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),(R u50 Z2659 50),(R Z3980 u22 22)⟩,⟨Z768,(R u101 Z1901 101),Z2869,Z4090⟩,⟨Z948,(R (R Z2195 u44 44) u171 171),Z3317,Z948⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1020,Z2276,Z3390⟩,⟨(R u71 Z331 71),(R u26 (R u10 Z1296 10) 26),Z2476,Z3914⟩,⟨Z592,Z1734,(R u37 Z2712 37),(R Z4006 u22 22)⟩,⟨Z799,Z1958,(R u57 Z2924 57),Z4116⟩⟩,⟨⟨(R u1 Z45 1),(R Z1124 u94 94),Z2358,Z3522⟩,⟨(R u71 Z368 71),(R (R Z1442 u90 90) u124 124),(R (R (R u50 Z2563 50) u58 58) u178 178),Z3946⟩,⟨(R u10 Z665 10),Z1819,Z2799,Z4042⟩,⟨Z864,Z2031,(R u57 Z3015 57),(R Z4138 u62 62)⟩⟩,⟨⟨(R Z163 u3 3),Z1189,Z2377,Z3663⟩,⟨(R u10 Z458 10),(R u95 Z1589 95),Z2647,Z3966⟩,⟨(R u71 Z736 71),(R u37 Z1873 37),Z2834,(R Z4077 u62 62)⟩,⟨Z921,(R u57 Z2076 57),(R u95 Z3257 95),(R Z4167 u62 62)⟩⟩,⟨⟨(R Z295 u69 69),Z1220,Z2430,Z3820⟩,⟨Z526,(R u95 Z1642 95),(R u50 Z2663 50),Z3986⟩,⟨Z774,(R u37 Z1907 37),(R (R Z2885 u64 64) u184 184),Z4096⟩,⟨Z961,(R (R Z2220 u105 105) u123 123),Z3321,Z961⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z1047 u5 5) u22 22) u29 29),(R u101 Z2304 101),Z3425⟩,⟨(R u7 Z339 7),(R (R (R Z1362 u28 28) u31 31) u155 155),Z2484,Z3922⟩,⟨(R Z596 u74 74),(R Z1761 u114 114),(R u101 Z2742 101),(R Z4010 u22 22)⟩,⟨Z803,(R u37 (R u7 Z1974 7) 37),(R u57 Z2928 57),Z4122⟩⟩,⟨⟨(R u65 Z71 65),Z1129,Z2365,Z3601⟩,⟨Z387,(R u95 (R u93 Z1487 93) 95),Z2594,Z3950⟩,⟨(R (R Z699 u74 74) u94 94),(R Z1841 u164 164),Z2807,(R Z4048 u62 62)⟩,⟨(R u26 Z878 26),Z2051,(R u122 Z3195 122),Z4143⟩⟩,⟨⟨Z182,Z1201,Z2388,Z3689⟩,⟨Z493,(R u95 (R u93 Z1594 93) 95),(R u50 Z2651 50),Z3970⟩,⟨(R u95 (R u71 Z745 71) 95),(R u37 (R Z1888 u5 5) 37),Z2841,Z4082⟩,⟨Z928,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3294,Z928⟩⟩,⟨⟨(R u7 Z306 7),Z1224,Z2439,Z3825⟩,⟨Z540,(R u37 (R u1 Z1672 1) 37),(R u60 Z2667 60),Z3990⟩,⟨Z779,(R u37 Z1913 37),Z2903,Z4102⟩,⟨Z970,Z2251,Z3325,Z970⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1056,Z2329,Z3470⟩,⟨(R u7 Z343 7),(R (R (R Z1366 u28 28) u31 31) u155 155),(R u57 (R u50 Z2490 50) 57),Z3932⟩,⟨(R u93 Z628 93),(R Z1787 u3 3),(R u50 Z2765 50),(R Z4016 u22 22)⟩,⟨Z811,(R u101 (R u71 Z2000 71) 101),(R u60 (R u57 Z3001 57) 60),(R Z4128 u62 62)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u7 Z1148 7),Z2369,Z3613⟩,⟨(R u26 (R u10 Z443 10) 26),(R u95 (R u93 Z1580 93) 95),(R Z2618 u179 179),Z3955⟩,⟨(R (R Z704 u74 74) u94 94),Z1852,Z2813,Z4067⟩,⟨Z891,Z2056,Z3211,Z4149⟩⟩,⟨⟨Z186,(R Z1206 u22 22),Z2398,Z3743⟩,⟨Z505,(R u95 Z1604 95),(R u60 Z2655 60),Z3975⟩,⟨(R u95 (R u71 Z751 71) 95),(R u101 Z1895 101),Z2856,Z4086⟩,⟨(R Z940 u3 3),Z2188,Z3306,(R Z940 u3 3)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1228,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3870⟩,⟨(R u10 Z548 10),(R u101 (R u65 Z1698 65) 101),Z2692,Z3995⟩,⟨Z788,(R u101 Z1935 101),Z2909,Z4106⟩,⟨(R (R Z994 u28 28) u148 148),Z2258,Z3352,(R (R Z994 u28 28) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1014,(R Z2270 u124 124),Z3385⟩,⟨(R u71 Z327 71),(R u57 Z1250 57),Z2463,Z3906⟩,⟨Z580,(R u50 Z1728 50),Z2700,(R Z4003 u22 22)⟩,⟨Z796,(R u101 Z1940 101),(R u57 Z2921 57),Z4113⟩⟩,⟨⟨(R u1 Z39 1),Z1115,(R Z2353 u62 62),Z3501⟩,⟨(R u71 Z365 71),Z1426,(R u50 Z2547 50),(R Z3941 u22 22)⟩,⟨Z652,Z1814,Z2793,Z4039⟩,⟨(R u65 Z843 65),Z2028,(R u57 Z3012 57),Z4133⟩⟩,⟨⟨Z160,(R u95 (R u71 Z1175 71) 95),Z2374,Z3647⟩,⟨(R u26 (R u10 Z454 10) 26),(R u95 Z1585 95),(R (R Z2644 u113 113) u123 123),(R Z3961 u22 22)⟩,⟨(R u7 Z723 7),Z1868,Z2829,Z4072⟩,⟨Z917,(R u57 Z2067 57),(R (R (R Z3235 u31 31) u64 64) u191 191),Z4161⟩⟩,⟨⟨Z290,Z1215,Z2414,Z3757⟩,⟨Z522,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R u50 Z2660 50),Z3982⟩,⟨Z771,(R u101 (R Z1904 u69 69) 101),(R (R Z2880 u64 64) u184 184),Z4093⟩,⟨Z950,(R (R Z2217 u105 105) u123 123),Z3318,Z950⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1021,(R u37 Z2278 37),Z3412⟩,⟨(R u71 Z332 71),(R u26 (R u10 Z1305 10) 26),Z2479,Z3916⟩,⟨(R Z593 u74 74),Z1751,(R u37 Z2714 37),(R Z4007 u22 22)⟩,⟨Z800,(R u37 (R u7 Z1962 7) 37),(R u57 Z2925 57),Z4117⟩⟩,⟨⟨(R u65 Z64 65),(R Z1126 u94 94),Z2359,Z3545⟩,⟨(R u71 Z369 71),(R (R Z1443 u90 90) u124 124),(R (R (R u50 Z2565 50) u58 58) u178 178),Z3947⟩,⟨(R u10 Z671 10),Z1831,(R Z2800 u114 114),Z4043⟩,⟨(R u26 Z866 26),Z2033,(R u57 Z3116 57),Z4139⟩⟩,⟨⟨Z178,Z1191,Z2382,Z3665⟩,⟨(R u26 (R u10 Z459 10) 26),(R u95 (R u93 Z1590 93) 95),(R u50 Z2648 50),Z3967⟩,⟨(R u95 (R u71 Z739 71) 95),(R u37 Z1879 37),Z2836,Z4078⟩,⟨Z922,Z2117,(R (R Z3258 u123 123) u125 125),Z922⟩⟩,⟨⟨(R Z296 u69 69),Z1221,Z2432,Z3821⟩,⟨Z529,(R Z1658 u94 94),(R u60 Z2664 60),Z3987⟩,⟨Z776,(R u37 Z1908 37),Z2886,(R Z4099 u62 62)⟩,⟨Z964,(R Z2221 u123 123),Z3322,Z964⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u93 Z1051 93),(R u101 Z2311 101),Z3427⟩,⟨(R u7 Z340 7),(R (R (R Z1363 u28 28) u31 31) u155 155),Z2485,Z3924⟩,⟨Z597,(R Z1763 u114 114),(R (R Z2748 u113 113) u125 125),(R Z4012 u22 22)⟩,⟨Z804,(R u101 (R u71 Z1988 71) 101),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4123⟩⟩,⟨⟨(R Z87 u74 74),(R u7 Z1132 7),Z2366,Z3602⟩,⟨(R u10 (R u1 Z389 1) 10),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z2613,Z3951⟩,⟨(R (R Z701 u74 74) u94 94),(R (R Z1842 u44 44) u164 164),Z2808,Z4049⟩,⟨(R u50 (R u26 Z879 26) 50),Z2053,(R u122 Z3196 122),(R Z4145 u62 62)⟩⟩,⟨⟨Z183,Z1202,Z2389,Z3690⟩,⟨Z496,(R u95 (R u93 Z1595 93) 95),(R u60 Z2652 60),Z3971⟩,⟨(R u71 Z746 71),(R u101 Z1889 101),Z2843,Z4083⟩,⟨Z932,(R u122 Z2155 122),Z3298,Z932⟩⟩,⟨⟨(R u7 Z314 7),Z1225,Z2444,Z3854⟩,⟨Z545,(R u37 (R u1 Z1677 1) 37),Z2679,Z3991⟩,⟨Z780,(R u101 Z1932 101),Z2906,Z4103⟩,⟨Z971,Z2253,Z3327,Z971⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u93 Z1058 93),Z2330,Z3471⟩,⟨(R u7 Z344 7),(R u95 Z1372 95),(R u57 (R u50 Z2493 50) 57),(R Z3936 u62 62)⟩,⟨(R u93 Z631 93),(R Z1788 u3 3),(R (R Z2777 u22 22) u62 62),Z4035⟩,⟨(R u1 Z814 1),Z2011,(R u60 (R u57 Z3002 57) 60),(R Z4129 u62 62)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u95 (R u71 Z1163 71) 95),Z2370,Z3632⟩,⟨(R u26 (R u10 Z446 10) 26),(R u95 (R u93 Z1581 93) 95),Z2639,Z3956⟩,⟨(R u7 Z710 7),Z1858,Z2815,Z4068⟩,⟨Z902,Z2057,Z3225,(R Z4151 u62 62)⟩⟩,⟨⟨Z187,Z1209,Z2401,Z3746⟩,⟨Z509,Z1606,(R u60 Z2656 60),Z3976⟩,⟨Z758,(R u101 Z1896 101),Z2857,Z4087⟩,⟨(R Z943 u3 3),(R (R Z2191 u44 44) u171 171),Z3310,(R Z943 u3 3)⟩⟩,⟨⟨(R u71 Z319 71),Z1233,(R (R Z2459 u64 64) u176 176),Z3896⟩,⟨Z551,Z1712,(R (R Z2694 u114 114) u124 124),(R Z3997 u62 62)⟩,⟨Z790,(R u101 Z1936 101),Z2910,Z4107⟩,⟨(R (R Z995 u28 28) u148 148),Z2260,Z3353,(R (R Z995 u28 28) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1017,(R Z2273 u124 124),Z3386⟩,⟨(R u71 Z328 71),(R u57 Z1251 57),Z2465,Z3910⟩,⟨Z581,(R u50 Z1729 50),(R u37 Z2703 37),(R Z4004 u22 22)⟩,⟨Z797,(R u101 Z1941 101),(R u57 Z2922 57),Z4114⟩⟩,⟨⟨(R u10 (R u1 Z43 1) 10),Z1121,(R Z2354 u62 62),Z3505⟩,⟨(R u71 Z366 71),Z1428,(R u50 Z2560 50),Z3943⟩,⟨(R u10 Z658 10),Z1817,Z2794,Z4040⟩,⟨(R u65 Z849 65),Z2029,(R u57 Z3013 57),Z4135⟩⟩,⟨⟨Z161,Z1182,Z2375,Z3651⟩,⟨(R u26 (R u10 Z456 10) 26),(R u95 Z1586 95),(R Z2645 u123 123),Z3963⟩,⟨(R (R Z728 u31 31) u143 143),Z1869,Z2832,Z4074⟩,⟨Z918,(R u57 Z2070 57),(R (R (R Z3236 u31 31) u64 64) u191 191),(R Z4163 u62 62)⟩⟩,⟨⟨Z291,Z1217,Z2418,Z3810⟩,⟨Z523,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u60 (R u50 Z2661 50) 60),Z3984⟩,⟨Z772,Z1905,(R (R Z2881 u64 64) u184 184),Z4094⟩,⟨Z952,(R Z2218 u105 105),Z3319,Z952⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1022,(R u37 Z2290 37),Z3422⟩,⟨(R u71 (R Z333 u69 69) 71),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),Z2482,Z3919⟩,⟨(R Z594 u74 74),Z1756,(R u101 Z2729 101),(R Z4008 u22 22)⟩,⟨Z801,(R u37 (R u7 Z1971 7) 37),(R u57 Z2926 57),Z4118⟩⟩,⟨⟨(R u65 Z67 65),(R Z1127 u94 94),Z2361,Z3550⟩,⟨(R u71 Z370 71),(R (R Z1444 u90 90) u124 124),(R (R (R u50 Z2566 50) u58 58) u178 178),Z3948⟩,⟨Z682,(R (R Z1839 u44 44) u164 164),(R Z2802 u114 114),Z4045⟩,⟨(R u50 Z868 50),Z2034,(R u57 Z3117 57),Z4140⟩⟩,⟨⟨Z179,Z1199,Z2383,Z3666⟩,⟨(R u26 (R u10 Z460 10) 26),(R u95 (R u93 Z1591 93) 95),(R u60 (R u50 Z2649 50) 60),Z3968⟩,⟨(R u71 Z740 71),(R u37 Z1880 37),Z2837,Z4079⟩,⟨Z924,(R u10 Z2126 10),Z3292,Z924⟩⟩,⟨⟨(R u7 Z304 7),Z1222,Z2434,Z3823⟩,⟨Z531,Z1659,(R u60 Z2665 60),Z3988⟩,⟨Z777,(R u37 Z1910 37),Z2888,(R Z4100 u62 62)⟩,⟨Z966,(R (R Z2222 u105 105) u123 123),Z3323,Z966⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1053,(R u101 Z2317 101),Z3430⟩,⟨(R u7 Z341 7),(R (R (R Z1364 u28 28) u31 31) u155 155),Z2486,Z3926⟩,⟨(R Z598 u74 74),Z1765,Z2753,(R Z4013 u22 22)⟩,⟨Z808,(R u101 (R u71 Z1997 71) 101),(R u122 (R u121 Z2978 121) 122),Z4124⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u7 Z1135 7),Z2367,Z3603⟩,⟨(R u65 Z424 65),(R u26 Z1512 26),(R Z2615 u179 179),Z3952⟩,⟨(R Z702 u94 94),(R (R Z1843 u44 44) u164 164),Z2810,Z4065⟩,⟨(R u50 Z880 50),Z2054,(R u122 Z3201 122),Z4146⟩⟩,⟨⟨Z184,(R Z1203 u22 22),Z2392,Z3691⟩,⟨Z499,(R u95 Z1597 95),Z2653,Z3972⟩,⟨(R u95 (R u71 Z748 71) 95),(R u101 Z1891 101),Z2845,Z4084⟩,⟨Z935,(R (R Z2165 u74 74) u105 105),Z3304,Z935⟩⟩,⟨⟨(R u7 Z315 7),Z1226,Z2450,Z3866⟩,⟨Z546,(R u37 (R u1 Z1678 1) 37),Z2680,Z3992⟩,⟨Z785,(R u101 Z1933 101),Z2907,Z4104⟩,⟨Z982,Z2254,Z3328,Z982⟩⟩⟩,⟨⟨⟨Z35,(R u93 Z1067 93),Z2333,Z3472⟩,⟨(R u71 Z361 71),(R u95 Z1373 95),(R u57 (R u50 Z2497 50) 57),Z3938⟩,⟨(R u93 Z635 93),(R Z1791 u3 3),Z2781,Z4036⟩,⟨(R u1 Z827 1),Z2022,(R u60 (R u57 Z3003 57) 60),Z4130⟩⟩,⟨⟨Z141,(R u71 Z1167 71),Z2371,Z3641⟩,⟨(R u10 Z447 10),(R u95 (R u93 Z1582 93) 95),(R (R Z2641 u113 113) u123 123),(R Z3958 u62 62)⟩,⟨(R u7 Z714 7),Z1861,Z2817,Z4069⟩,⟨(R (R Z912 u90 90) u114 114),Z2059,(R (R Z3232 u64 64) u191 191),Z4152⟩⟩,⟨⟨Z284,Z1210,Z2404,Z3749⟩,⟨Z512,Z1620,Z2657,(R Z3978 u62 62)⟩,⟨Z761,(R u101 Z1898 101),Z2859,Z4088⟩,⟨Z945,(R (R Z2193 u44 44) u171 171),(R Z3311 u124 124),Z945⟩⟩,⟨⟨(R u71 Z320 71),(R u57 (R u26 Z1239 26) 57),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3898⟩,⟨(R u10 Z557 10),Z1723,(R (R Z2695 u114 114) u124 124),Z3998⟩,⟨Z791,(R u101 Z1937 101),Z2911,Z4109⟩,⟨(R (R Z996 u28 28) u148 148),Z2262,Z3359,(R (R Z996 u28 28) u148 148)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2292763 ok2292763)
