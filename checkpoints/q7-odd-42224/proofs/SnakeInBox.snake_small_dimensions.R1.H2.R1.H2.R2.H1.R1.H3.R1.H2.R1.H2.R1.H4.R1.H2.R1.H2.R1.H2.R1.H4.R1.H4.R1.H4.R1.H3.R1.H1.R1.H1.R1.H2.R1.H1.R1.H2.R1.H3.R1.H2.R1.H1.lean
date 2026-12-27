import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2454422 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 109962706092076) (lf 155653) (lf 155653)) (lf 8265006124671624741008) (lf 7969930299079227113608) (lf 68726792233005)) (node (node (lf 1187975) (lf 117661166649416) (lf 1187975) (lf 1187975)) (lf 129205167038635) (lf 8855446076609906966672) (lf 1007715)) (node (lf 47830836387863) (lf 417811) (lf 123709890928797) (lf 3326211)) (node (lf 121506572230797) (lf 1581121) (lf 130307497435301) (lf 3309933))) (node (node (node (lf 2483101701) (lf 13893025846) (lf 2483101701) (lf 2483101701)) (lf 3020201989) (lf 1925339) (lf 130307497500845)) (node (node (lf 3288604689) (lf 15436734566) (lf 3288604689) (lf 3288604689)) (lf 8707655931444491223180) (lf 999917878962077846) (lf 8523833435)) (node (lf 6715326495144419672198) (lf 3691298838) (lf 69825498701915) (lf 3227927)) (node (lf 6375596055) (lf 141300197630113) (lf 1908841) (lf 13422878792))) (node (node (node (lf 1237127) (lf 123157785346106) (lf 1237127) (lf 1237127)) (lf 1324114368627269666) (lf 15906611405) (lf 110621361574202983892762670)) (node (node (lf 3422724115) (lf 126458199326806) (lf 3422724115) (lf 3422724115)) (lf 1433767) (lf 977398781112287384) (lf 2089087)) (node (lf 119307280507017) (lf 103366643761306) (lf 122610245099679) (lf 3326257)) (node (lf 53328528793625) (lf 117111747289221) (lf 132506789388489) (lf 13087473688))) (node (node (node (lf 13490135177) (lf 138551351017536) (lf 13490135177) (lf 13490135177)) (lf 15637880997) (lf 62128917192777) (lf 508967238281003056)) (node (node (lf 86321931657363) (lf 138554572243056) (lf 86321931657363) (lf 86321931657363)) (lf 12953460911) (lf 53332555816989) (lf 141304358772929)) (node (lf 120407194837147) (lf 17114341563) (lf 9445746397716005126304) (lf 3211601)) (node (lf 123705863954589) (lf 1646665) (lf 1941613) (lf 13087506460)))) (node (node (node (node (lf 1106053) (lf 117659287601196) (lf 1106053) (lf 1106053)) (lf 6644080675) (lf 8560262142083443753096) (lf 139104396091627)) (node (node (lf 1302663) (lf 131954818023496) (lf 1302663) (lf 1302663)) (lf 1417261) (lf 121510599237829) (lf 811059)) (node (lf 10256632915856673923090) (lf 3959840803) (lf 139103053717709) (lf 3227913)) (node (lf 6936696433977169445004) (lf 4362469408) (lf 61029808136231) (lf 3285391))) (node (node (node (lf 4630814725) (lf 125356540198966) (lf 4630814725) (lf 4630814725)) (lf 10773348923200854310916) (lf 6241787981) (lf 9298226494919463764140)) (node (node (lf 10805715085) (lf 16913129596) (lf 10805715085) (lf 10805715085)) (lf 1433647) (lf 123709622509781) (lf 2072701)) (node (lf 18143619768341) (lf 12953526455) (lf 69825364451415) (lf 3326235)) (node (lf 1319071) (lf 1613893) (lf 7584161895) (lf 14362402902))) (node (node (node (lf 40133852209157) (lf 138550948364346) (lf 40133852209157) (lf 40133852209157)) (lf 15503581351) (lf 663631) (lf 140203907735783)) (node (node (lf 5570224147) (lf 125359358771296) (lf 5570224147) (lf 5570224147)) (lf 35737416622125) (lf 6241869907) (lf 8523825246)) (node (lf 119309428007049) (lf 103916399599773) (lf 1843297) (lf 3227973)) (node (lf 35736342732817) (lf 8412634141899923931268) (lf 1080992019110461640) (lf 14228324376))) (node (node (node (lf 86321394720901) (lf 1695939) (lf 86321394720901) (lf 86321394720901)) (lf 1044931881714614408) (lf 101553901283135817486237712) (lf 132507192107217)) (node (lf 117108525703317) (lf 11879686289) (lf 68725987057693) (lf 141303419248833)) (node (lf 102815008776339) (lf 17114341551) (lf 7181475939) (lf 3342675)) (node (lf 88521223381137) (lf 468414498119122952) (lf 68726792478821) (lf 14228357148)))) (node (node (node (node (lf 1204359) (lf 131952938975276) (lf 1204359) (lf 1204359)) (lf 11208532131) (lf 1695949) (lf 139104127639725)) (node (node (lf 1695919) (lf 1736911) (lf 1695919) (lf 1695919)) (lf 486415151055323148) (lf 990910679573102740) (lf 2072789)) (node (lf 100615582834835) (lf 3355738132) (lf 9298167940976811344076) (lf 3211535)) (node (lf 8117414155484147122316) (lf 12953559201) (lf 131407277777095) (lf 3187075))) (node (node (node (lf 10000375941) (lf 139650191573046) (lf 10000375941) (lf 10000375941)) (lf 15369347237) (lf 7315628109) (lf 69826572574827)) (node (node (lf 14026940553) (lf 15034122336) (lf 14026940553) (lf 14026940553)) (lf 3154468903) (lf 123709622509721) (lf 8389607516)) (node (lf 17593863946260) (lf 105565532897432) (lf 105785658228184424664121374) (lf 3227941)) (node (lf 14966579355) (lf 1459221259950268420) (lf 62129454227529) (lf 16107233392))) (node (node (node (lf 84122371432581) (lf 12885549120) (lf 84122371432581) (lf 84122371432581)) (lf 8486322024707295297670) (lf 1712335) (lf 140203773452463)) (node (node (lf 84672462880915) (lf 139653010145376) (lf 84672462880915) (lf 84672462880915)) (lf 62126769446957) (lf 8255168603) (lf 17249067231)) (node (lf 7969822186296669536392) (lf 139101174472877) (lf 53332622934048) (lf 3342663)) (node (lf 53328528744465) (lf 56630687899719) (lf 7315742763) (lf 126454038577176))) (node (node (node (lf 112711552868493) (lf 15302418532) (lf 112711552868493) (lf 112711552868493)) (lf 1400875) (lf 132505178579089) (lf 132507057660081)) (node (lf 954848893111279762) (lf 132503030833297) (lf 123709890978005) (lf 3162371)) (node (lf 981886983952629915) (lf 17114292407) (lf 1876069) (lf 3277149)) (node (lf 123705863938193) (lf 110514274869385) (lf 62129722662989) (lf 126454307012636)))) (node (node (node (node (lf 1597603) (lf 105565330604086) (lf 1597603) (lf 1597603)) (lf 1351717) (lf 1794255) (lf 139104396091597)) (node (node (lf 5435957261) (lf 15034081376) (lf 5435957261) (lf 5435957261)) (lf 103915460010125) (lf 51682885648406) (lf 8389615723)) (node (lf 118209782161559) (lf 30239992635415) (lf 9298154428528259072156) (lf 3326223)) (node (lf 2214846487) (lf 17248559289) (lf 1071984270166769830) (lf 11543830572))) (node (node (node (lf 13221666949) (lf 12482895930) (lf 13221666949) (lf 13221666949)) (lf 30239724199971) (lf 15906513101) (lf 69826438324327)) (node (node (lf 7674638256168252833928) (lf 16913170556) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1450159) (lf 119311307448473) (lf 16980484317)) (node (lf 84122774184073) (lf 67074169126938) (lf 123710025195679) (lf 3326247)) (node (lf 1318945) (lf 125908377215173) (lf 15638257893) (lf 94568200896536))) (node (node (node (lf 13490004101) (lf 123158187999296) (lf 13490004101) (lf 13490004101)) (lf 12416508041) (lf 1712209) (lf 1974385)) (node (node (lf 1946361877) (lf 139653278580836) (lf 1946361877) (lf 1946361877)) (lf 11216124826914795126800) (lf 14967070875) (lf 141304359002337)) (node (lf 32437673631771) (lf 1135011022429847708) (lf 123710025179345) (lf 3260747)) (node (lf 87046200935750735069642768) (lf 127008023060679) (lf 16040960235) (lf 94568469331996))) (node (node (node (lf 918828891648401540) (lf 17047249022) (lf 918828891648401540) (lf 918828891648401540)) (lf 102816082665643) (lf 132506252353681) (lf 8892402629997261095088)) (node (lf 1237015) (lf 132504104607889) (lf 121510733455517) (lf 3252619)) (node (lf 51129237069845) (lf 17114259615) (lf 486445941139456068) (lf 3277151)) (node (lf 123708011454617) (lf 128107132035269) (lf 62129722466349) (lf 100067101294636))))) (node (node (node (node (node (lf 286725) (lf 11543371820) (lf 286725) (lf 286725)) (lf 1335331) (lf 8560226109437932765320) (lf 110016382146554406048989228)) (node (node (lf 1302673) (lf 123158724870216) (lf 1302673) (lf 1302673)) (lf 837765199746654370) (lf 6107619411) (lf 1007699)) (node (lf 47832447000599) (lf 3959873587) (lf 139103322218701) (lf 3350935)) (node (lf 103914386137229) (lf 532528) (lf 1062977070777794724) (lf 3162479))) (node (node (node (lf 4630585349) (lf 14228570166) (lf 4630585349) (lf 4630585349)) (lf 6778363941) (lf 1053962173398220994) (lf 139104127393965)) (node (node (lf 5436088337) (lf 16107044943) (lf 5436088337) (lf 5436088337)) (lf 8707709976289488486540) (lf 122060287959190) (lf 8523833403)) (node (lf 7896026205551489900678) (lf 12416639127) (lf 69825498701911) (lf 3277079)) (node (lf 423355959239458838) (lf 9445602263833815416992) (lf 62129454243941) (lf 1105999))) (node (node (node (lf 1368199) (lf 125356808634426) (lf 1368199) (lf 1368199)) (lf 12282290339) (lf 14832738445) (lf 132507192090855)) (node (node (lf 5570207763) (lf 131955757547606) (lf 5570207763) (lf 5570207763)) (lf 16040452263) (lf 1008925627771322520) (lf 69827243663455)) (node (lf 101715094446217) (lf 106115557187757) (lf 140202699579551) (lf 3350935)) (node (lf 53330676293663) (lf 125908377182341) (lf 16175145189) (lf 109961363914776))) (node (node (node (lf 7379382255801213173892) (lf 139650862661696) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15637880969) (lf 53331750363153) (lf 508967238012370992)) (node (node (lf 117108257235091) (lf 139654083887216) (lf 117108257235091) (lf 117108257235091)) (lf 16174686383) (lf 68725718605853) (lf 141304224686305)) (node (lf 102814874558611) (lf 12953510063) (lf 9445746397715736690848) (lf 3227987)) (node (lf 106113677910169) (lf 44535120453701) (lf 62129722712165) (lf 109961632350236)))) (node (node (node (node (lf 1204357) (lf 123156845821996) (lf 1204357) (lf 1204357)) (lf 2886000675) (lf 745549) (lf 132507057873069)) (node (node (lf 1433735) (lf 138551887888456) (lf 1433735) (lf 1433735)) (lf 59926672416811) (lf 14564368581) (lf 679987)) (node (lf 10256777031044749778962) (lf 3422855189) (lf 121510330736797) (lf 3326217)) (node (lf 8117288054694580748428) (lf 4362469408) (lf 495453140528414790) (lf 3309935))) (node (node (node (lf 10000343173) (lf 126456051843126) (lf 10000343173) (lf 10000343173)) (lf 11611185315) (lf 7315529805) (lf 9298240007367613317292)) (node (node (lf 14026940557) (lf 17046683727) (lf 14026940557) (lf 14026940557)) (lf 3288719403) (lf 119311441764553) (lf 68727732019293)) (node (lf 13745439023113) (lf 106115288719513) (lf 52232909938719) (lf 3178785)) (node (lf 14966595743) (lf 55530505183301) (lf 62129454243913) (lf 15033491552))) (node (node (node (lf 40133852274697) (lf 139650460008506) (lf 40133852274697) (lf 40133852274697)) (lf 15503646887) (lf 647239) (lf 132507192058031)) (node (node (lf 10134659219) (lf 126458870415456) (lf 10134659219) (lf 10134659219)) (lf 62125695688749) (lf 8255152219) (lf 8523726942)) (node (lf 6789122479188201341064) (lf 139100906021037) (lf 53332690051105) (lf 3342661)) (node (lf 53328528777233) (lf 8412670170696942895236) (lf 1925227) (lf 117657945423896))) (node (node (node (lf 95117487743109) (lf 1736899) (lf 95117487743109) (lf 95117487743109)) (lf 1044936279761125512) (lf 101553901350691461298487312) (lf 132507192107185)) (node (lf 117108257235077) (lf 16174686381) (lf 68725718491165) (lf 1157564759124345056)) (node (lf 120407194820755) (lf 17114341535) (lf 6778806307) (lf 3178845)) (node (lf 106113677893785) (lf 468418346611163144) (lf 59930565189677) (lf 117658213859356)))) (node (node (node (node (lf 1335431) (lf 138550008840236) (lf 1335431) (lf 1335431)) (lf 11476967587) (lf 1679555) (lf 139104396091621)) (node (node (lf 927837191354318982) (lf 14362001487) (lf 927837191354318982) (lf 927837191354318982)) (lf 95119232770189) (lf 1761367) (lf 1876181)) (node (lf 118207768879251) (lf 3355738132) (lf 8265136760400524181660) (lf 3244303)) (node (lf 8117414157133615890572) (lf 17248559293) (lf 131407143297191) (lf 3219847))) (node (node (node (lf 11074117765) (lf 105565599039546) (lf 11074117765) (lf 11074117765)) (lf 15369281669) (lf 3984911095072614285324) (lf 69826572574823)) (node (node (lf 11879587985) (lf 15302557796) (lf 11879587985) (lf 11879587985)) (lf 7449468971) (lf 119311441666201) (lf 68727664902236)) (node (lf 13745371906056) (lf 1531963) (lf 105785658223678075989245982) (lf 3211559)) (node (lf 1302679) (lf 117111747322053) (lf 7047258185) (lf 16912539772))) (node (node (node (lf 9731907717) (lf 13893107776) (lf 9731907717) (lf 9731907717)) (lf 11208532105) (lf 1695943) (lf 8855513644349823500462)) (node (node (lf 1220629) (lf 126459138850916) (lf 1220629) (lf 1220629)) (lf 62125695672337) (lf 6376087579) (lf 17114718431)) (node (lf 7969822190145161576584) (lf 139101174472861) (lf 53332622835744) (lf 3162443)) (node (lf 53330676293657) (lf 1468220762757857351) (lf 7449960547) (lf 131951596797976))) (node (node (node (lf 95118293049477) (lf 15436636262) (lf 95118293049477) (lf 95118293049477)) (lf 32438613270563) (lf 132506252353737) (lf 141303419314385)) (node (lf 954846693886673028) (lf 12953460881) (lf 139103322218715) (lf 3187075)) (node (lf 981886983952621714) (lf 17114292399) (lf 59930162520101) (lf 3342685)) (node (lf 123708011454621) (lf 114912455614601) (lf 62129722662957) (lf 131951865233436)))) (node (node (node (node (lf 873787397950718084) (lf 13087719478) (lf 873787397950718084) (lf 873787397950718084)) (lf 3020202019) (lf 1925327) (lf 139104396091565)) (node (node (lf 2214731785) (lf 15301640271) (lf 2214731785) (lf 2214731785)) (lf 130304812884109) (lf 47834259308566) (lf 8389615707)) (node (lf 100615985488019) (lf 3691397158) (lf 9298167940976408625308) (lf 3178773)) (node (lf 6375612447) (lf 17248559281) (lf 127558852591782) (lf 12214919222))) (node (node (node (lf 13221798021) (lf 13893058618) (lf 13221798021) (lf 13221798021)) (lf 56628540137507) (lf 14832738501) (lf 69826438291503)) (node (node (lf 1204243) (lf 17047388286) (lf 1204243) (lf 1204243)) (lf 11745452199) (lf 123709622395033) (lf 16980484285)) (node (lf 119307280507029) (lf 67074169061402) (lf 140202833862871) (lf 3309867)) (node (lf 35736342749213) (lf 117111478853765) (lf 132506789404873) (lf 100065759117336))) (node (node (node (lf 10268844169) (lf 125357211287616) (lf 10268844169) (lf 10268844169)) (lf 15637733513) (lf 53331750395977) (lf 62129856946257)) (node (node (lf 1677893637) (lf 131956831289446) (lf 1677893637) (lf 1677893637)) (lf 11879702701) (lf 122060556427418) (lf 141304359002305)) (node (lf 10404368998033204142098) (lf 12953542839) (lf 9445746397716005191888) (lf 3293515)) (node (lf 87046201075363972919820304) (lf 7896134315035445444742) (lf 15906726059) (lf 100066027552796))) (node (node (node (lf 918828892453707908) (lf 13422420040) (lf 918828892453707908) (lf 918828892453707908)) (lf 129204361732267) (lf 8855446076609906966728) (lf 9445818464107209818288)) (node (lf 30238247673875) (lf 450611) (lf 139103053766813) (lf 3260675)) (node (lf 51129505521685) (lf 1144019870952046750) (lf 486445941139456036) (lf 3318163)) (node (lf 123708011454609) (lf 114912455598217) (lf 68726792429645) (lf 102266124582956))))) (node (node (node (node (node (lf 286739) (lf 13892943916) (lf 286739) (lf 286739)) (lf 2617548835) (lf 8560262138234951729288) (lf 110016824881924623630434348)) (node (node (lf 1433745) (lf 125357748158536) (lf 1433745) (lf 1433745)) (lf 1053937981860438178) (lf 5839151123) (lf 1007667)) (node (lf 47832446984211) (lf 3691405347) (lf 123709890863261) (lf 3178761)) (node (lf 121506572181645) (lf 532512) (lf 1892455) (lf 3211631))) (node (node (node (lf 2483200005) (lf 117659958689846) (lf 2483200005) (lf 2483200005)) (lf 55528357404677) (lf 1679437) (lf 9298240007368016167116)) (node (node (lf 5436219409) (lf 16107823216) (lf 5436219409) (lf 5436219409)) (lf 8707709974640019669132) (lf 118761685827734) (lf 8255266875)) (node (lf 7896026205551422750854) (lf 12282290327) (lf 53332690001951) (lf 3326231)) (node (lf 10805829787) (lf 1614019) (lf 7047274597) (lf 1695879))) (node (node (node (lf 1630343) (lf 126456320278586) (lf 1630343) (lf 1630343)) (lf 15503515811) (lf 15906480269) (lf 140203907735787)) (node (node (lf 1812127763) (lf 138552827412566) (lf 1812127763) (lf 1812127763)) (lf 1958063) (lf 1794139) (lf 69827176546398)) (node (lf 119307280490633) (lf 106115557187741) (lf 9371954918371161129118) (lf 3178821)) (node (lf 35736342732825) (lf 8412670172896167502018) (lf 15638241481) (lf 10201194520))) (node (node (node (lf 42334217805837) (lf 13423370312) (lf 42334217805837) (lf 42334217805837)) (lf 828759099600830600) (lf 62127843385361) (lf 508966138500743216)) (node (node (lf 117108525670547) (lf 139654889193596) (lf 117108525670547) (lf 117108525670547)) (lf 132504104607919) (lf 68725987057741) (lf 141304224686273)) (node (lf 120407060603027) (lf 12953510047) (lf 9445746396616225063072) (lf 3277139)) (node (lf 123705863954585) (lf 40136939708425) (lf 68727060930667) (lf 10469629980)))) (node (node (node (node (lf 1335429) (lf 125355869110316) (lf 1335429) (lf 1335429)) (lf 3422871587) (lf 876635) (lf 139104127639781)) (node (node (lf 1433759) (lf 139651399532616) (lf 1433759) (lf 1433759)) (lf 59926403964965) (lf 14564368533) (lf 67076786634802)) (node (lf 10256777044239291965458) (lf 409636) (lf 139103053717661) (lf 3178765)) (node (lf 8117414157133615939732) (lf 12953559225) (lf 495453140528414758) (lf 3342703))) (node (node (node (lf 11074084997) (lf 131953610063926) (lf 11074084997) (lf 11074084997)) (lf 15369281699) (lf 6241755205) (lf 1957999)) (node (node (lf 10805715081) (lf 17047347326) (lf 10805715081) (lf 10805715081)) (lf 3288719399) (lf 119311441764505) (lf 68727664902236)) (node (lf 18143619768329) (lf 12416639129) (lf 69825364418591) (lf 3178789)) (node (lf 10671579287) (lf 55530236715013) (lf 7047274569) (lf 15301927012))) (node (node (node (lf 1188963496839159812) (lf 13087801408) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 127005875298467) (lf 778319) (lf 140203907735727)) (node (node (lf 10403094675) (lf 131956428636256) (lf 10403094675) (lf 10403094675)) (lf 62126769446959) (lf 6241869851) (lf 141304358887647)) (node (lf 7969714099905612644488) (lf 139100906021021) (lf 53332555735073) (lf 3211591)) (node (lf 53330676293661) (lf 8412670172895966150788) (lf 7449976939) (lf 123155503644696))) (node (node (node (lf 95118293082253) (lf 14362894422) (lf 95118293082253) (lf 95118293082253)) (lf 1044936280432230536) (lf 132505178579145) (lf 132507191877809)) (node (lf 117108525670533) (lf 106114751766673) (lf 12839366271999406604316) (lf 1157564759124213952)) (node (lf 120409073868947) (lf 12550856879) (lf 7181492323) (lf 3195229)) (node (lf 123705863938201) (lf 468418346611146760) (lf 68726792478765) (lf 123155772080156)))) (node (node (node (node (lf 1335443) (lf 139649520484396) (lf 1335443) (lf 1335443)) (lf 11476983971) (lf 1794253) (lf 132507057823949)) (node (node (lf 1187857) (lf 14362992726) (lf 1187857) (lf 1187857)) (lf 130303739125925) (lf 52232641470487) (lf 16913301716)) (node (lf 100615985504407) (lf 294932) (lf 9298167940976811344028) (lf 3260687)) (node (lf 1302559) (lf 12953526449) (lf 130857454854342) (lf 10201653272))) (node (node (node (lf 13221601413) (lf 13087752250) (lf 13221601413) (lf 13221601413)) (lf 1026915284114751620) (lf 14027432133) (lf 62129856897071)) (node (node (lf 14027071633) (lf 15436775526) (lf 14027071633) (lf 14027071633)) (lf 7449468967) (lf 123709622493385) (lf 8389492828)) (node (lf 17593863946248) (lf 32438948806682) (lf 123710025195735) (lf 3227943)) (node (lf 14966579351) (lf 125907840344261) (lf 7584161865) (lf 17046757502))) (node (node (node (lf 10268778629) (lf 14228652096) (lf 10268778629) (lf 10268778629)) (lf 15637733541) (lf 1827023) (lf 9372026984762365821102)) (node (node (lf 1677893651) (lf 131956697071716) (lf 1677893651) (lf 1677893651)) (lf 62126769446929) (lf 14967087323) (lf 140754603065566)) (node (lf 7969822190145161560200) (lf 139100905906333) (lf 53332488618016) (lf 3195211)) (node (lf 53330676293649) (lf 1468229558850879559) (lf 8255299691) (lf 138548666662936))) (node (node (node (lf 112711552966797) (lf 16107724912) (lf 112711552966797) (lf 112711552966797)) (lf 58827831877675) (lf 123709085524113) (lf 9445818464107210014928)) (node (lf 954848892909928580) (lf 16174817457) (lf 123709890977949) (lf 3195139)) (node (lf 1286173) (lf 17114292383) (lf 59930430971941) (lf 3211615)) (node (lf 106113677861009) (lf 128107668906183) (lf 68727060930637) (lf 138548935098396)))) (node (node (node (node (lf 1089541) (lf 109963377180726) (lf 1089541) (lf 1089541)) (lf 55528357404707) (lf 1794243) (lf 132507057627309)) (node (node (lf 3288473609) (lf 15302516836) (lf 3288473609) (lf 3288473609)) (lf 6936768500368374268044) (lf 51682885550102) (lf 8389615675)) (node (lf 118209782145171) (lf 3691397142) (lf 1826911) (lf 3227925)) (node (lf 2080595991) (lf 17248559265) (lf 1071984270166769830) (lf 12483354682))) (node (node (node (lf 7231862348606289805445) (lf 14228602938) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628540203047) (lf 15906480325) (lf 110620845065368920025317422)) (node (node (lf 1543675923) (lf 123159664394326) (lf 1543675923) (lf 1543675923)) (lf 1433771) (lf 1008925627905638600) (lf 139104127525053)) (node (lf 119307817394327) (lf 549471593488007194) (lf 140202833862815) (lf 3178801)) (node (lf 53328528793629) (lf 125907571875973) (lf 16175145191) (lf 102264782405656))) (node (node (node (lf 110511187435657) (lf 126456722931776) (lf 110511187435657) (lf 110511187435657)) (lf 15637815461) (lf 62128917192781) (lf 62129856946225)) (node (node (lf 1946329093) (lf 138553901154406) (lf 1946329093) (lf 1946329093)) (lf 106114751783085) (lf 1810525) (lf 141304358904033)) (node (lf 87421711769747) (lf 12953542831) (lf 8302034753247350751392) (lf 3342667)) (node (lf 88521357631641) (lf 8486430125394151096454) (lf 16040943787) (lf 102265050841116))) (node (node (node (lf 253969) (lf 13893173320) (lf 253969) (lf 253969)) (lf 102815948431523) (lf 8265082710607389065360) (lf 9445818464106941382832)) (node (lf 47830433718291) (lf 483379) (lf 123709890928845) (lf 3285391)) (node (lf 103914654638235) (lf 1144019870683611294) (lf 468429893160960036) (lf 3342687)) (node (lf 7084274890716363292816) (lf 128107668906181) (lf 68726792429613) (lf 105564659515436))))) (node (node (node (node (node (lf 141839281831940) (lf 14228488236) (lf 141839281831940) (lf 141839281831940)) (lf 2885984291) (lf 8560262142083443769480) (lf 132507057873125)) (node (node (lf 1695889) (lf 126457259802696) (lf 1695889) (lf 1695889)) (lf 1053944579064422562) (lf 1522266157846519826) (lf 811091)) (node (lf 47832447049751) (lf 3691405331) (lf 139103322218653) (lf 3211529)) (node (lf 121508719730837) (lf 4362469408) (lf 61029808365607) (lf 3244399))) (node (node (node (lf 4630683653) (lf 123157516910646) (lf 4630683653) (lf 4630683653)) (lf 6778298373) (lf 5436448837) (lf 9298240007368016167084)) (node (node (lf 2951695242168969035784) (lf 16912449615) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 8707709976289488437388) (lf 122060220711062) (lf 8255135803)) (node (lf 1253401) (lf 101167352037526) (lf 69825498701855) (lf 3244315)) (node (lf 10805829783) (lf 1630403) (lf 57731273498697) (lf 1736839))) (node (node (node (lf 1122313) (lf 131953878499386) (lf 1122313) (lf 1122313)) (lf 12282355879) (lf 1695823) (lf 132507192090799)) (node (node (lf 3422740499) (lf 139652339056726) (lf 3422740499) (lf 3422740499)) (lf 1450033) (lf 6376104027) (lf 8523825262)) (node (lf 119309428072601) (lf 139101174472891) (lf 9371950412022486253726) (lf 3195205)) (node (lf 53328528777241) (lf 7822338331541218279556) (lf 16175145161) (lf 13892780056))) (node (node (node (lf 9887797112474236461060) (lf 1597519) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1044936280432230564) (lf 62128917192721) (lf 132507192107241)) (node (lf 86321931657349) (lf 12953460909) (lf 53332555702301) (lf 141304224555201)) (node (lf 120409073885339) (lf 17114341559) (lf 6913040483) (lf 3293523)) (node (lf 123708011454623) (lf 468418346611163204) (lf 62129722712109) (lf 13892812828)))) (node (node (node (node (lf 1597573) (lf 126455380754476) (lf 1597573) (lf 1597573)) (lf 6644097059) (lf 1486246157188972620) (lf 130307900350637)) (node (node (lf 1695903) (lf 1736783) (lf 1695903) (lf 1695903)) (lf 59926672416805) (lf 121510330671253) (lf 2072805)) (node (lf 87421443301523) (lf 409620) (lf 139103053652125) (lf 3162383)) (node (lf 8117414157133615939724) (lf 12953559217) (lf 468430992672604198) (lf 3252619))) (node (node (node (lf 13221568645) (lf 138550679928886) (lf 13221568645) (lf 13221568645)) (lf 11611185285) (lf 7315497029) (lf 62129856929895)) (node (node (lf 11879456905) (lf 14363033686) (lf 11879456905) (lf 11879456905)) (lf 7449485359) (lf 123709622509769) (lf 8389607532)) (node (lf 18143619751945) (lf 12953526425) (lf 105784551419033653416149022) (lf 3195173)) (node (lf 1302683) (lf 1459208065542299652) (lf 7584161893) (lf 15436144742))) (node (node (node (lf 1188989885118226436) (lf 109964048269376) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 127005875364007) (lf 909391) (lf 140203773485287)) (node (node (lf 10403111059) (lf 138553498501216) (lf 10403111059) (lf 10403111059)) (lf 35737416605713) (lf 6376087635) (lf 17249067247)) (node (lf 7969822190145161576596) (lf 106115557073053) (lf 53332622934096) (lf 3227975)) (node (lf 35736342700049) (lf 1630279) (lf 7315742819) (lf 125354526933016))) (node (node (node (lf 112710479126669) (lf 15033983072) (lf 112710479126669) (lf 112710479126669)) (lf 1044936280432214152) (lf 132506252353741) (lf 132507057856721)) (node (lf 702645114753925252) (lf 132504104607917) (lf 12839492372788972978204) (lf 1157563658807279808)) (node (lf 981871590655615122) (lf 12550856863) (lf 6913024035) (lf 3244381)) (node (lf 106113677893777) (lf 119310502125765) (lf 68727060930661) (lf 125354795368476)))) (node (node (node (node (lf 1597587) (lf 102266795671606) (lf 1597587) (lf 1597587)) (lf 93469629776035) (lf 1925325) (lf 132507057823917)) (node (node (lf 2214731789) (lf 15033172047) (lf 2214731789) (lf 2214731789)) (lf 130303739125901) (lf 51682885648454) (lf 8523849851)) (node (lf 118208171548823) (lf 1499191) (lf 9298167940976811278492) (lf 3293455)) (node (lf 2214846491) (lf 12953526433) (lf 130857454854310) (lf 10470088732))) (node (node (node (lf 11074183301) (lf 109963645616186) (lf 11074183301) (lf 11074183301)) (lf 1368103) (lf 14832771277) (lf 69826572574767)) (node (node (lf 14027202705) (lf 16107864176) (lf 14027202705) (lf 14027202705)) (lf 11879702695) (lf 123709622493337) (lf 17249050861)) (node (lf 17593863929864) (lf 67074169126954) (lf 140202833862875) (lf 3309863)) (node (lf 1826975) (lf 112713432342661) (lf 132506789404901) (lf 85772107743256))) (node (node (node (lf 110511187370117) (lf 117660629778496) (lf 110511187370117) (lf 110511187370117)) (lf 12416589991) (lf 1958095) (lf 9372022478413690945710)) (node (node (lf 1946329107) (lf 138553766936676) (lf 1946329107) (lf 1946329107)) (lf 11215908654132681342992) (lf 14832853147) (lf 141304359002353)) (node (lf 1269787) (lf 1135012671898730668) (lf 123710025212113) (lf 3244363)) (node (lf 87045020344130017658339344) (lf 1468229559387799623) (lf 7449960491) (lf 139648178307096))) (node (node (node (lf 918820095555379332) (lf 16913031292) (lf 918820095555379332) (lf 918820095555379332)) (lf 10994736874783114616866) (lf 132505178546321) (lf 9445818464107210014896)) (node (lf 954848893111279748) (lf 16174686353) (lf 139103053766869) (lf 3227907)) (node (lf 18143888236565) (lf 17114259631) (lf 59930162274341) (lf 3244383)) (node (lf 123705863905425) (lf 119311039013061) (lf 68727060930605) (lf 139648446742556)))) (node (node (node (node (lf 1409359877) (lf 12214460470) (lf 1409359877) (lf 1409359877)) (lf 6778298403) (lf 1925315) (lf 139104127590605)) (node (node (lf 5435957257) (lf 15435874383) (lf 5435957257) (lf 5435957257)) (lf 8707709976289488486564) (lf 122060287959238) (lf 8523833451)) (node (lf 118209782210711) (lf 30239925518358) (lf 53332690034775) (lf 3211543)) (node (lf 6375596059) (lf 141300197695649) (lf 130857387475110) (lf 12886007872))) (node (node (node (lf 1122439) (lf 117660227125306) (lf 1122439) (lf 1122439)) (lf 1324087980348203042) (lf 13758931085) (lf 110621361578709332567638062)) (node (node (lf 1812111379) (lf 125358687682646) (lf 1812111379) (lf 1812111379)) (lf 16040452267) (lf 1008925627905638552) (lf 1153060608667254972)) (node (lf 101715094462601) (lf 12550758555) (lf 140202699612375) (lf 3244337)) (node (lf 35736342749209) (lf 125908377247941) (lf 15638257865) (lf 105563317338136))) (node (node (node (lf 13490069641) (lf 131954281152576) (lf 13490069641) (lf 13490069641)) (lf 12416491657) (lf 53331750395921) (lf 508967238281003088)) (node (node (lf 10182728842672787832836) (lf 139653412798566) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 132503030849709) (lf 68725987057755) (lf 141304358904001)) (node (lf 102815008792731) (lf 12953542815) (lf 9445746397716005191840) (lf 3178833)) (node (lf 106113677910173) (lf 8486466157489704943750) (lf 130857723322538) (lf 105563585773596))) (node (node (node (lf 1216014783430770704) (lf 14228717640) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 129204227498147) (lf 8855378520966094717072) (lf 9445818463007429755056)) (node (lf 30238650343447) (lf 417827) (lf 139103322218709) (lf 3293443)) (node (lf 86322065875085) (lf 1144016572148727966) (lf 486445941139210276) (lf 3178861)) (node (lf 8265006124671624773776) (lf 8560262142083443769540) (lf 59930162339885) (lf 13087637548))))))
set_option maxRecDepth 524288 in
private def p2454422 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24a60208928957311d4049499b8c66266a55bc53b0abd269e39187158e2a01fa38fc007134e1c7a37ac6f5000d2ad602982649567178414f4ab181a60632557c6330d8d2ab613f829e955718b42c64aa98d3a0ce24a8c2fb063502ce0598950954f1a242bd46f1800e08a437887910e592a9629d8473095e156a16fc2f105be024a48dc05d12352a8e13f821695430ba404946f782b6001c37b87268eab103c31e87550f261e1254fc05502a52a7602d8a4302aa110c018807a9537110422182a2953300440208009007e03d40a54a978c9a19ea250c11909411e7641d879c952b1a5c3594a93886e110433d4a9189ba2582547c6170b052a364b083610ff52a2e02d814a9513170c33f4a8784760c6a542c961102d274e4e9814c94e729cc18e4a838a5a14a44984a818dbe192433b472b8e5601fa0ebc07f03ae1cae38787910e5529fe10c8a0094fb185c52f4a7b8d8e18b433b42ed85da254a53cc08501060dfa53bc9f9107d098e131840094eb115422885628e5f08a439987930e5d29ce07c814e94e31bcc3a247158f121c52537c523144529b6420884b0a4620fa48dc4771235296630e867a949b293452c43cd874a0f32535c5bb0c9219f228cc1750a3129a602f80b894cf0cbc1d14a658bde1ad2531c1b301a1298611b831a923b178448e4a5f8462160a52ec4dd1471296e22b84530b39296633e867f088217642114a5789aa127a52ac0f9093110ee21d843707fd294e030815494a30d941b18092949f0d143ed4a4d874a0e9c1ff494b85e6252a525c32504c929261bb83790125291e08c8152948b034c4824a4380b602e2520c45708a219f251fc5fd0bee235228dc4610cc9145628d84150a2928f62fb86b49477092c1934a398d2e1ac23cec79d012528de4c8830e946b03e428e84a2946717741424a3184560914517c27d042d28b6124864b0b2d28ae17b8a2980be09b2513c32504d92896241851f092d288e34b86c8944301b40f48192943f1e443788006943b0ebc3a4c78f0e91286e15686609433018413647098f1e1c2250bc6490b29285634e8a1389d21ac23aec75d081d284617d831e941f03641874a0d8d2222ea505c501096a1242504c46307d5253e4a78247064d281e34888e4940b15b42b7890094070f642ca4a0185f60c324ffc0ff01f6242a4fec46107d927ee28e84a693f3040c18e49f787a2163a16ec2ed05ba024a39ec2d70e7a01fa388c71100fd27d61e889f38ace162a4f8c0d3061d27be0d8817293db044c06849eb8c46275a4f4c1cd0715279e230855493cb047419347578eae103a4f1c1c5070927862b3857893bf046425249d3819e274a4eec0d304320c424edc1b90715276617a867e8eb31dc437ec40f0dfa1d624ebc075054d275615d8215050d274e0d6817293a31acc4e7c6810af50a961a582810549273608c8326939717dc47f49c98b72099a4e3c6810d5d27162f786ae938706ac05980928e37001c06f86f10f221c6a4e0c36b135926fe3048674937b190c2ca49bb8a6a127a4dcc6e903f215924dbc1b9070926d610c830c93670b8c04949b180ae0eec20249af8b8e19fa4d6c2f905ca024a3a9c47701251bce3798753081d26ae31985230d9526a62b3857a934f1e4c37a49a588ce19924d1c3df0b7e0f6a4d0c6970d5d267e17e8312933b0fa404f83e69337159c2c649998d460cda4cbc6850d91265645b86e31161264e32682e30cf9264634286b0931f0db41b78092931b0b04136498b8c66197a4c4c3d9094d261e0b180d0930b1d54207498386e60dd4049498183da05324b4c4b912d11c0e392840f0e061d724a9c35d12a525fe29186c892fb06944b8c341035225c24bdc6910fe925e61b4836b012525de136821104dd25d6171826c92e70bac118826e92e30af4049496f845a09aa4b6c2eb0c3619fa4b5c24b04d525a625d88b092cf0f6425249658d2e258e2fe86ae92c31a74358495f83520e8a4aec243064d256e17d831092b3159c2d2857c92af006c4aac3a5074e10124a9c35f0125254615c894f8352024a4a6c2e1048e09b24a5c2e101252526137826d042208d24a3c407080a10d41e6494583f205324a1c3d90b3525064a082e705d6217a4a0c7fd05ea204249fc2310b8a09a249ec4b901c60542435c86b003524ee239840692731e9c4488092906b20d43ce801a926f0bd433b492f925e221249ac2f50cf9161e2c386c6926718d4317893180fe103c38887930ea9145e2108516925f170c444492d82ae0ce2495c5b90b2d24a60d680cf0241249e2918550924b092c2cd4923835e136a490c0470269247e03f804f0e1e1e44382491d89ba1ad238cc07f0e061c6248dc06d01712466111830c922f043c0684915842a0942489c2f700b609b2488c2fd061d084e15382a304260a1a487c1d3070924362e182f704de02c433f490b800e01fc37a87930e21242617e82fb106e0dc440e46f9800e1bde37c86f6920f0bf4186490585f60c3a481c0f906392406003840f0dee1e3c3ab48ff8d3a1aba380c0070e061c0247ec2eb0ced23ee03f82d90e7b1c3c3c8873c91f30d2419f82a291ef07c40f0809291eb16f4125826c883f107c00d48f38d120c6a478c23d0c6a1632477c1070a4a23b624c868b063923ae22e84e70aa923a647488d30b522352474c5af0b4a236a473c2d10705) (ReplayFast.packedGroup 6 0x1a643574b898772160a5c3c6370c6224c25c2c02b006e09aa5c1c4610b56262a5c0c22f00e60a9c14e85db050d2dfe2d586350cc52df605e810896f716ac1e883ea96f3168c31989f29337168c4cd49f58c6627d25bbc6810d652dd6324859e96e7129424f81b501960482386caaf0d02162a033c70f0e1a019a5b8c4610aa52dae34f8b6a95eb178c57a4b6f875a21d25b6c633155e1b2c34f8ad096d71a844984b69858e09925b3c6870b152d9635086c48e77119c39d4b63820627e4345849896c30f442c540f78be61982078c0f1001603da5afc1ef16bb0bcc1d14b5b84460c525acc1c702612d5e40b869d105d2d560e1838496a7054c0a881e901e92d4606981b902a92d3e113831093670bdc4d94b4d8d4621225a5c3d30e9e1d5a5a4c4fd08de159255cc55f0aca14f455c4b4789e214dc2af4b458d0a1b1a5a1c483090a24025a0c4590cf129663ab852b0dfd0c1618283070de91d1e1d787470e0d0bc6178847114b12cfe1a783a2967b148c36245d38ba61a32499c6650cc2119c22e8932832f065c1c24b3b898e288a0cbc19706712ce61578754966f15a42bc4b35860603fc18e4b338c8a1b52598c7570ad61be2597c5bb049a165a301c603165b103c3c04b2b839e0e2a594c8d511921b7446c4b27838203fc09a4b258c621b1a3acc75909d92c8e2fa86ac9643028c3324b1f889211342a74b1d8892113c32f4b1b900624c258cc1cf0dfd19063c28640962f22a400c800f002e1f8258ac51d0d9121a64488868959f187c5674b138c36188c589461f8c26187c589c8a50032003c00b801a959f235444e86190032003c5674b1183a60e2a587c1cb0aa92b6e3328adb08ce1c42586c2fd06712c2e0e68384961311242278662960f11242268552960b1bd43994b03837e0e1238fc6db0dca238a086c71f02192c060cd86c883b71cac0ed4aff889e11343624afd8d462bee29386c895b71994330845d15b52be635186370d8d2bde316859695eb17c43ab4ae986a22ba2579c00d01e52bc631986c495df03340794aed88b2154a575c5e30ad215ea434c00f10d12ba61d1836505b92b364298acc9587003c561446988d21bcc3af4ae781f204ca572c1d3038a1fb2571c8210032003c00b87a695c31a8c4bf4adf8d462aba56ec97f10492b6e318876695b31bfc3a783d4958b003c5624ad7835e06dc26d4ad586a22b4e30d86be95a314842938930959f005c3c44acd8032005c00787989563055c5584acb8bae2b2603f878b0c791cee22e893084ef175c003c0070e7609da563c92d03192b1600c801710692b0e00c80170f1d21a600c886895831c9c0ad4abf85a2199255ec1ad019e0492526c34900da0a720a1c2690286099a4f6c8971215268e23c86dd0ac9261616685e51261255623c86dd0cfd245611b831f01f2053412c814e8a5f1a5c511838507061ac40cd84c70a5e028438c877c90f309f41158243042d043e0718111021e052c1b6805b012521de1e1803b0c4a0a9a14bc0e313d90a5614b8295007921d617f83010df121ce02980b890e31484291875d0dfa1c4c380856b0d19043e087816901a121be35a86af09c613ac34c875690db05540a584ad024921ae17d831c90d3005c3cb442384f209f4211809290cf00d403b472d943e1be439687570bf608a2426c8530502003c429827d0502005c3cc481b8112255200dc7b100351ffe3d5884c8fc31ecc40d47c18f2a1f023d3c79b0ffd1e663cf87e08f2f1e9c43547938f521e4a3c8c7af0f211e3e3cb878e8f131eb43c447838f6a1e0a3bdc7990ef51db63d0876c90cb114c4d147438f461d0a1d3c045074d1da6021891487bf114c1ef43db88a60f6a1eec45307b9108e3d2876887af112c1eb43d588960f521e9c44b07a5006600c8422801f003c2114017802e108a00dc87500352136437801a903721dc00d47c18f82006a3ffc81b00351f86426801a8f2721b400d479190e6006a3c7c7e100351e26438801a8f0721e400d477b8ffe006a3b6c86500351da6434801a8e87219c00d441d883a006a1d3c3a70035104e209801a874b0e9400d47418e861d0239cc7430e711ca63a187288e4b1d0c392470b8e861c2a243c77b090d103e3bd840e80ff1dec03f40078ef6001a37dc7890df51d6e3c7875a8e6b1e3c39a47318f1e1cc2390c78f0e411c763c7871c8e9f1e3c3a747678f26261237ac7930de91d963c9876c8e8f1e4c3a3470f8f221c3a3b1c7910f05121e3b384868eb71d8c24347178ed2121a389c765090d103e3ad840e80ff1c5c03f470f8e1e01fa37fc71300fd001e37f80068df71bec003497d948229323aac44f0ea92556047897c928f25544a34a2b8b8e28aa52fc5b914bd26c625c89b0854b184415249a98b4a26a24d1c3a713452aee181831c92e7170c4b9494d8652253231fc44f0c7d11a622484688c7b113c31e4641889e1902299c44d0a6514be226852e8a631134298446b889211aa516c5bd1459270e22a89c2878f0e941e34063807e018a23fc45108fd11f6228847c89031144240447b88a211ea092c04102490486020812082470104091491585762452329c4570ca5094602182508a8b11542a243c5874a0f121e4c3a507910f2e1d283ca8cab115c32a454788aa151a1efc3a707bd0f6e1d383da8caf115c32b43dd874e0f72519c2bf1465)) (q (ReplayFast.packedGroup 6 0x86417e827105760cf40ad87270df2087c13385c3105123e633e84390ced01be559806f05de29743cd882112a601b40c788f902ce18743058ae29567297465d818d02ae01bc40b8ad5105e0bf45ab82ef067a0c34357827104322aca037c06f1062297465c818d06c2205c657882f16ae055c66187f8995f205c3fc868f195d01be6588a5d1972064c037818d0d82330441786e5195a2b8c0b38a7899870bf419e830d051a1aba65ec51d144532e665c882f197a20c4660c7f912ca20a43498822997f170c1344cbd81a60d8448888169973034c3fc8a5d0dca1afc3098b5b105132c66588cb9197732cc40b4cb98f3620844a94cb782ce063a65ac0d316b532ce0698910996329740c681570f3620844bc89531062205c586c6a3161932be5428828995b182435f4cab80e60a9a3c5c07f0f1527064e083a2995317f43594a8585fa246252ecca909ba29741b08a8494bb32a452e8830995320bc2868822994f0bd41d14ca584c219da651c279053932860f780690325327e2fd8c9d89ca1ad264dc697183a268435885fb09be24c25cec315061a2e746334c9998be085c15e837a8e5718543038b1683b31cac0ec4a2f845628ba57bc23715ed325e30e860b162d32560b3819097b30a0430586430bbd2e360b384da95170cbc5454877878221da087c011021d18ae1758bd88c4f189c20b862a90e311344384b0985aa2e32499cb0912652fd62de8bf490ef00d443b4b87889e2e1a39dc4490e75147e226851e94b3113452c4a83889a2a0a55cca751571043e196810e95a311345684b4b889a2d2a649c01114a131e61948c78970300345c0494f98ae253a612c5b918490b8619482e093eb168c4fa49d78c3a275a627c2fd141d2ad61748ab4989317146274be38b8a312240dc08310352c4e2dd8be28c3f1844589460d8c1a187a56ac6e515a92b1641d8ac490cf10fc4334865808a21921efc04507bd0f7602283dc99230d240c9818d00e6058c3c14c81915a003c6404c8f89aa151a646c2810681322e0818b58991313a435a45ab88c216ac1f34c878106016c0928152990b13c427e801899070eb4113857c990322b400c80170f0531fe01280de8b4f159c2d3857a987b0d5430886be82db05b400a8421187a0d025b3cb67093531f61258c7698f70bcc61a4ab5845e2ad21fac4a707ea128a4a1c24b0b7e250a5a5c5230a422d2a63ccb5f14a131de2dc859a85c3253412382e118ee00b413343db808a0f6a63bc08500c6253263ac50f0d7d30ee2f98c3a984716ac3198c2298e709142cb4c71962a129a637c6970d8d047608e84a698db118c0ea855498d7118c2a94c698692058c0c849f78b4e159c4fb4c67983a2e92632c46307d9318e1d583ad12013186291897f0d06125a62fc1b3064d31760db84a698b71a5c3624c598be6088c61d4b6984322da262bc04100860c9a62ac267005a09b2629c2e900a63146117826e989f01641de8402989b17dc4d04c4b8c761b1a624c059188f08cc1374c458bc22682621c43d0799310642b82d1101130fe42e82d1101d30f615e82849877159c2d1857a88ab115c22a86d49873176432b4c3780c209ba61ac05f04dd30ce0ea8337040e0aac4854c3181d212e42484c2f81b6012409b4c2d849a0c9a615c02f079902be13380af04d530a606c87c8984f1a5c5094c25846608b41d3859a95871f9c5614c2387a2148c2c586810d8916762df83d90b39308615e82c1042d307e2298455094d2ab63058aac983b1a642f486ae983717f460cc2231731305e17d891889c3138429085508e271d5c389869f0d1930560888326982711842a74b318ad22cc2608c2f314a1303e088893c981b046425684a4981728dc10f822701ae1cb25efc4e901b228da3a9c6df0ea52e4e41c8bdf1092302410f822717260c3c06b86f910de17ec2f487571753138c5d44b938d0a264443a8b9298130c5418680d701ba1a1417f89910df22e4e35784e309d62e4a603c2230bfa30161868c038d0a1aba600c4e10a42153a3a9c3690ea51d1650f8745075d2ffe2f987fa92d70cb44b54bfd865a04540a94bfb865a23d25fcc6490b2d2fde0aa81a702a12fd6196824b04da05540a881a713652fce39a86fe97e30abc156858c97df092c19689cc97db16f450b496d8dc625b25f5c21f044e21d437a8be981ae0c3a5f3c30d0d1215f25f2c21f0df10b6611182d897bb07bc5ee4be38c86280a5f0c6430b2d275e17589d697bf1a4441e4bdd83be024a5edc4ab093d2f6630b823114be0a9c01a8693087e0f1a3a9ca6b179a1d4a04fc09d013e19925ebc1eb14cd2f5601183b097a716dc50b4bd197421aba5e7c53b0dba1b525e6c649036e1b525e5c09f0136154a5e4c5c70cf92f1e02f8402978b08141864bc38d3217b43574bc18eae081437c4bbf8bde26825dec7fb0bfa210a5ddc21f0619261616a85f513092ee61e8849c976f1dd42984bb5886a0f1a5d9c10307a2126c345831e97631a2c24d4baf8b362eb611b89509757137c5d4c69b0d612e9e27285f50d692e9635886af0862137c3ab4ba38372052a28fc5250a3e24c25d0c6810af12e7e18a830d173b036c43a4b9b8e221bfc37a887501aa0c3a5cccaa706192e5e0f78a50972b2ddc2bc4b938bd21d5a5c8c21906292e3e10c80d306292e2e2f28b8a971b0b344c289311717) (ReplayFast.packedGroup 6 0x33be34888c499db16f45fc41a7831a06440d380a90401304627e84a91822003c00b83a7093d33ae007801700321e4a674c017001e00643ff4ce7802e00641d24ce5802e00640078790877f0efc31085829153142c4544bcf8c922f3a3d2c53b0f4933861dd849099b700643b64cd18c3211b433a4ccd808201142524cc78c9a024a55cc8f71571324e45885070fd1321634788b898f31df42994b5f8aaa131c2994087810e2d7a60fc087198d252e043894a9543021c55049c1810e2702608c08719090ae604382b897eb021c6084753810e1d4a5eec08719252e5e0438c78971b021c5cb4b2b810e2fd2587c08717b926ce04389b295d3021c574400f810e003a00bc087002d043e043810e85bb021c16e42ed810e0bb200cc087003129460438a508167021c0594a49810e29224c1c08713050b7e04382de929f021c4a749ad810e26b24b8c08712e125e60438978931f021c4c74953810e254a049c087012523de04388f689af06240c984d702e522b603a829d153600dc0c948a981da0f0424848a1843e1cb2015c22f04d200bc0158490913b02c405b826c91330354380489589ea2e32448c42109ee1f1a429c8dd10262f64470483b87721242402c68f11651f9e2a884290aa51f1e45c87f50a1613e458b461f8a1a13dc2848ac2810f021c454445385aa2caa223c1d505aa0e2a20dc6a3067110462338b0e87cb24a4253409187ca04ca043c7e71122021c450885308221a7404887c70d62271435780e903d6137444e85e10bee20141738231069e0a7c0c6827102ae0cea208c453115a228420888528123187c44c80871142214c223809108360ccc34e8b8b0d62271435784e509be22742f085f70eba20141738231069e0a7c14382031222208606a80db0e011f9e30f889908a622b445088530fce2854208461f9122114c45688a110a61b8441087c7096e187a410c453115a2284429836110760d9c410830313f20c7444a80f9183d332e34b8aae94bb0ce41c181970d621334584498580c60992450c8a110761a7435789850d61296e1e88496930b228441d82fd0d3a021c0cb844706720e0c26689849143297445684538d2e021c55788a108a620844d089510bde08dc52d889c88a7021c229824b18ee2efc44e4a5b8b72296a52ec08706e220841c182cd05aa28044828025088e0e144358951017a0664485c205121522962fa841989d61ad2208c41b083210441b08ac488af17dc357445594ba0c52228c68315e1021e22b845108aa2294043867919be0bd44294c33869a1afa043c087115322a4348889097770bf457e890712221a8c19c802507060e1405f8c3290fb14843644087914a021c4028c0719c1021e6688ce5010d1e96254849e884721d45dd86f8811f087c480408799a20a2466684550f4a111c20c808f010e106c208889909be13942748ac310fa1a1434e8699061a0c3c5628757043200941a4871d07060b1c14f82a700e6108c05d890f01bd21f62d088a5113233342e185bd0b8e2274450887d0ace320c6658cda999b28dc35a86b113221a6c34c8ccd061a2084012844712a221ac10280bd0e5933962238ce5115a1a5c1c186c90d8e268451c83850b9a0abc21884c7160202844984ce588aa229422884570dba337c33d4ce383aa1c62670c5c3113933462d08455114a114422b88530b8616f42e382f5113a228443e867b0dbe1ba437288ad113222a434b856719a2320c66d4cab845e32aa66dc44718ce21d41874cd18d2e28e4665c4df0ace111c60d8c8318ce30743578875061a1a3410f80c30e5929d6641871a8d6f12b424f461f83f229d222ac8a50d6e106430f8c9708aa33444108617113a332c45085a50ace178422389a90d5e1a6c34c85790d6a10b43ab8029043e241437c8cd7817a21aa668c5e10d5e333620c841b08221a7434b8ac506e222b222ac8a50d6e106430f8c970bc23334357869708aa22b2666c237114a1adc30b889d0832187c64b85e1199a111c20c841b08221b7444c86af0d6a3074342869d0d361394186830f158a1d7410f822706e21c044108a41817a0c7a35bccd1148208dc66b86b71151335e2f08419083610444d086af115a1a1434e8ac506e20c6c4104cd3859e24c2520c805114a114422b8a4110a60bd4669867d113a16f466b88a09483229466d889d0b86290266dc8050bc2088c4d488a10b7a2902668c80519b6106c2088cd10c5129065208cdf858e0e0a66ec76705920b3c3884cdb914a332c45084190836335c5674cd98d820df266bc5e119ab088c4d44cd38b860bd45204cd18d262242667c30701f60c7a666c9a11159332e2de8a5a99930c0c18d4b5f868a2d7c4a94cc798be0db40494cc588c2197a660ca350d91287e50f870499730a8c14e85e1043215ea550c27d06920d040d7801305be32e215cc01319720ae466081af1541330613e8349068132ee17d89f8997309f40098349045629341a08c21035e024a56ecadd104d2ace06c83148a2f105c28b4a5d81ba21d232dc6a10a421b1432d854e80df208403781ef0f3625e44188953102e0e5c1ce81f3104e07ac0ef89ad17ba29740ba82fd156620bc56a86bf0c261fe448c88289963178447f4caf8bc21aba559c6a30f76207c17e830f1472036c06a84df15fa0c344d082190bc22acc14f87f91786086c37c8ba49567))) (q (q (ReplayFast.packedGroup 6 0x126c5b385250d161a1c2c78237136a237c44683d10b5a1ed4455826504d60b1c4d988e30b92118449985ab0c5e15c45bd842f14e22f52390c3d1144a16b46ac83d111761ed4455812702ea3604390804710960fa41f589071222109c0148d8f1b23121405e849a9b1f281438d8d8d840a163a6c5c22b04ca362616d8d8585d2024a6c0c32d1ad135f625688ba9af3039c070879082bb05740684d5f848e0992381c6a30d8d05163818859145e232c196814501f2046408a81411abe12e44584d77870a0e0c05082c903b1357e45e87ab110616b41e8849b16ce1a2c34386330b1e233411b89b3136a09920a2c8cb1abe25a40a24d73865a0db43d5824310f20dbc405809311ce28ac46641459ae6051445e832d062e220c25e85ad07a203a407580e30fda1ffc6b6824316d32da41c14d73865a35cc0308d6895db35bc5764d73917a225c1968317110612f42d683d11a321fb45f48d3f0a5214b46b68385070606e40e4814b008e0fac1f48427005228142c78bf113db08144f64d6d97d20c5418680dd0d0a1a2417f8c4b0b1e359e37a8733047d34663d5812702ea1c8442086a305fa241c19c8911066e081c68c4d5f895a22c2381ca2f0e06357c28e852310ae046425983dd094d357e3818a2f10ba31fc42b88550972213c6a4c3d11a7f360424b4c7f895a21524d5cae11065246e030879f065a2b8436589ab144620cc316885f10c20db42e38c6b06de26cc049891b129211dc309867898d701540738d6c95db07740494721865a03a46b7898e8e0728bc0938d5f0dda2bb438180f902321c846c2817518d6288c46e4c6b98d6126424e868b0d06121422583d10d8a222c31c8ba5061a0c3c38e8c7e98d7224c46288810d2e28e462d8c4b16aa139426f8639126207546354aed896612e445788b5111e22e429186971472139426f8c5b15e2312c5aa89a10c5a18e445b85e11262171c0ea8aed0ce91c0e6af8a2f07ba34fc25e87030e43148c4628d6114711c0e18b81270e0635cc6c2872111ba309c3f84721862e049c5aa8d7f16fa1c846bc80d3061e1a143458b3d15fe125c31c83d1174a222a381cd7d1ace35245aa89a114721a5c62d8b7d0862137c57f86390e0535ce19680e91ade0db41b7809314461eca69fcd3f1aed357e6b980f90232357c25c88af1b07148c6c14d8796161fc26c2cd7f1b0712646c0c6830d9135fe58587ea94db35f4536844d177535f636486830d46126441f4d73945e35cc25984b9115e22d4570883d1aea0cb41b6836f127235bc69d8243145626ac45b4d7b8d2222d26b9cd731aee357a6bcc32d1ad20db401f805b06de024a6bbc4ad1aeb2c2c3f44d73945e0f7469f8d5e9ae30f441f44d6f80b607a40a54d3f865a12b44ae8d3b1a7d35b60a58d1b83ba346a638c68318e11b0e34086c30b1935ae4fd85509ad326dc0a54d67908a359635186c89a7f04641968c57064e34fc160814b00b631740494d63846e163a6b0c54b0709357e34884bc9abb1fa46adcc27117135460ee81889a970f443f14c2d859e0e2a5f7c4fb03192e8e162886494eb215c2918a5584962952517ca2f10c62fbc53a84b910a929d642b8859097a1a445378860945f0cb41258a75112e28bc3f68d55139a0f6c6a188cd065a0c9c0a0838507060b1c16682651a9a086422a4a2f94ea234444b812702ea35545d184bd07b6350c4668a2f10820bf4351838515f2352a517c0e90f560cb41258987183e239c4058a2f156a1ffa5d1c32d049604644f28c2d0ffe0e140738055174529d66a88a751ab32c2c3fb4a75961629d26abcb93108529564bf868314aa0c9a6a8c1750496049c6aa8a7517de12f41ed8c771a8623644718d5110960bf44838911004a087c38d80bf0d222aa44724d5181d21ed4196824b130e307c4738815145e354253acbef14e934660128d1894eb092c6aa83db18ee0cb4093832718ae317c0a08d1519e60e0c163826504320c3418a86850d120bfc180897f110229d445f4d55865a092c03085bf1aa7337c1364d51956a1e0a6a7c1cb18d535360dd81c90dfd2fa61808be89a97065c1c180a103b12df65be8109018e0c3a56cc44b15b1115622a830c9a93231457088489a8f03a469d4d45838615426a1c24b0b7a166a6a0cc57131d34fe09e8d369a7b038407387929a7703840738796930f04444c34d39832600f428783c49a6f07a44a74d35865a04642568c0d07ba018449e815101d625743c84d338226261a698c3e9133a0132697c223101534b6409834f0fe9348600780191a410146073805103d2053226bc06d09ad34ae0fa8a509a530be433f4d2784962fd41364d2580b6054a691c1f503c6024a47ec5bd11f9348600b87c09a3f053c0aa811700b6024a68ec2cd0705346e0f480929a3302fc38d4d17801e005c00c87889a2b26cc47a4d0f865a343a689c62d10c9246e0f4891a9a2302dc33b4d0f98ae29224b7c24312dd343611980690079342e0738d0980a20552683c05d03d2055251dc32d14752a7e02a8a9f02a202cc01b82649673173459c4d0580a600f2432c59f10ca165a608c4f11821331631685b51989340e1a98b969a0316cc60d4cff8d26234a67ec04707d133ee46689c5119133e6348886099ef092c6764cf399e623542d9888899eb10b41f34cf38b6a16bc442461f8c3e1f1a678c69111b9) (ReplayFast.packedGroup 6 0x2c2c09382fb061e2544391886a945f20bc34b881f184e28e43ed8bbb09ba03a440b84910d26268469988290bc22714603882d0ff22a841758d5506921e9c01a82a68e7712b41bec1270e760df24f9c69100a11cee17d830f12a221ac5858723940202f45a8454b8e221bfc5f5845486fb2d544128523103e2b7436583830d060abc54f84990e2a1c8a028c85500a233f445c414795ee1b1a085c5b10be6118455f40519a72051c42a810b0a46223c0a2886b0e762eec07c810703aa073441e87e912a23184365834d0b120ad42a588e7100e0df4028410b915e223c09382fb177620f44358b0b01f21fa41a68bc100a2201c08580bd061d014615c87971a76002402a822f00e601440a681b903ba0e2404982c71945269e0b384fb09b50f162d289f2876f149c6a2410b87062d5416782c9134e042a0a3cd39028a356442a888f177620f44358b0b069603e43f482b906fa34ec3cb8055045e01cc347803d054a051c25988af076e1cec43481b91591051e117805500e600f40048a2f028e2bb41e282db13d53576227844d0d95356669c82fb024e2154403830f10d62c2c50080bd0436088438d4ac9869a2b226aac22f04561e9a69cc145104534be16d8ca29a3321d410d830c9a0f038c6ba4755998221aa0b7c16f06811cee29186c90d0a1a0c34f86a1063623bc24b86cb0aa60ad42c4845f8e7618f43aa878d08be1c6251ac31d146a288a596c42b165933f634b8cfb9472358436443bd877a160a3d5c6330f552e1e5c38b6b0d8d2b4e1aa8ad282df06bc0b74ce38c1221a21bec34d01c2058c1a0828104f20df40c4818d00ea13ec00b4c9982c6323400b4bef855a0abc5a2831a928f251c01d8404965b2cb43024bc181c234ca5d1c1c319c52df601a83c886fb06a41be4b53886215fa564c16717dd2a7e0508d5894ab18b411b8598945f01cc69c454b8d921b2c34f844f159105162a58863028a1fdc58588d08e430cb408c8c0d1b2625746d941458a96218c0a28a55065a1ed4074872104962a7c6da8111022a35541ed8c7711b21a444728c07102a28bc02a8783146208ac64c4a2f865a1ed40aa81e9145e024a390c0e902ea234419687b511be367446383df0e4222340308d071b3605545fb809303723694123838b11c60b1c1688265102a08ac11787828e43049c2d683d10e4203e424d868b0d0e1214187830d0b1e2d460128af1840a1c6a53ac2ff06021c6a52ac54b117528be12387b5131e0b6c42582651237086448347ab8b1a1a04578454b828a152c48d87ab153e28bc1258859065a35541ed8c77119222c41938111022a0e140dc815501a603ac18a8a550ffd28be12587ab065a016c19381151746024a48dc54b145e246c4674a6d81c603ac3ff491b90b21eac1968145134222c453687ed14ea018448d8119022204541ef8da51b5623342f788c894eb232c44b888307ba29d460688bc94db28e426e869711961eac1968d9d01d2346445e83df0922044408a83a914da220c1dc8da519f529b62d683d119fa29b249ec691116111462288498923701841968151127a034c075891b0ffd29d65f483170b5a0f446a48d6d0a5229b402383e907d6109c0148a050b16163c31c8bc094db0f446d180f909361a2c1878b51070928be3488a2e94ab362c6974a2f8a9622c248dc9111ae621022a5c32d028a2d4c2a5879f14ea218448d8c270fbd246e42e86970f3e0cb40a28d9d07be215c291891b1a92044408a884f10aa36946ca454b96a60cb40a28a2f18ae2a7c2a58a551afd152e5be8db501f2360c12588c514720e142a58d1318b528be5a98d5d14da35f42918a2e9afb365c4624a6d96a63574196814518ae35f46da80f9022a36dc02d8a6c9b6f36d408a80f901d20cb40aa81e914db024c1b68a6c9b6b03a4196814f1ade253a6bec8af0a4622d46a4887f00c236d407c88b9093a112c6be4db5865a257469d81509abb0cb40a281191b26277c6ce895d07ba01846ae8db3927a03ac1d34b5396a634da53aca9f14e93656578885e9aeb03ac3cc491b8a46352448d884e9a6f1a4442a4b5396a61a4469b4d3f849616e4612896a9a6f05141968c57153e2df64578a558a460cb452a4a9f84960cb408c89df13ca257454f83a696a71a446ba8691028a3674457852307be1a441968ae116a6018469b80f9022a126441e868306da24e445a8af116fa22da69bcd3702a52d4e57085230d2222d41968c570d22369c69f80f907a220dc1b7836d012631ac6ca805b01c22d4a6d8c68f1b5f1a444594d9d865a364c0708d9c9b4b01842e389b3136236926d6c0611b570ee42e284049b2b36546d4c03f02a1369e24e83d110fd2df62e38b7c9b4b25dc4ab4da3936e054a6d0c3d118c1367e030832d0b8a25bc2038405077a255c0888153016a253a6cec32d0232364c4ef895d01ce0e9a6cdc11101c20542611cc230ed9366638e80de96fb11dc20347238e462df26a8c15f1aa1365e61387ea9b2b05440a7836d015a024a6c9c11902a2053c056894e9b1f10bc3a24d7d8d2e148c51c84e509be312c62d8b550c7224c40ea838b1ab302942a94bd5877600f2538c5db19d528be5118385039a1fd22d5c7850c7d05160a2886311a228bc6be88c711be22ec25c888d0b561c840748d588b57237c45d84b9111a0f4451285ad065a03e408a8141093a)) (q (ReplayFast.packedGroup 6 0x1ad2552c53b0f4a2ccc6088aa5179e0f726f5c8b9100e223c6fd8dff1bd622c26ffc807111e15246ff8371107937fe5e1869d1986258462786af099a18043ac4dfd8c2a19fa6fdc8231bf30bec18e838502520c3a1e0c349045e01cc69780090782142c02981931036024a6fbc22f00e632ac4eb8c950c16003a0d3c349034d325627c8c9497ab08bc0398bd490ef0d24039803d10ee0a0414e4b818bde22ca100c201010a0ba45c04ab789522ada5eac05917a9264e2e38473096a14044c94df58b8e08c41dc8a8e8b0708c430b85c312e624342c183c300c52dd61258b7493f727ec5b84ded845a099a6f5cdeb1bda2c426f9c0f910d537c628584f919d137be3ab869b1749379e43a8de69bdb18042f6828f061a2e7c342875709be1ac26f5cc03061e036c357869b1bd32f0c35786b50d0a13943ab8de7861e03540e44de58d3613944804de3840a1bc26f0c5fd0b4f088c2d34ab99402086c50082211735264e4c98ab897cb089c5f2420f841e08142bd48958a6e22526efc19101520632029c053045e00f24d1c9a3149137761568382935f11dc4d743f5894e0fd41ee4ddb920a209a6ecc2fb05fa205a6d9c905105918363068acf0c122352552c6dd1549362617e8371107d346642287af131d194e36b8ad2857f177415f865299a71fd428288ce94d326cc5344c6983a62c1a57fc6010d690c2657f8697114d09ce184827313312f060b3819119a6063257bcc6900ea326254cc01b001236246554995887e2bda4b6c2b90f211b0e347817a8977088418a41c99a321be20bdc17b0fd2374c34a85070a92072440384bb116e265456944bb8392201c3e4817b0fd21a546e98507111e1524651882307060cb4166819b0d92265c351830f107a034c5e041c982f622cc4478dd30a9237620bdc7c91ba605ec459888f1b66201c4f688b7097607246518822897716842d9896d08e621fa0e4c32d111e27b445b817507060e140dc81c903762a6447d82ad055e1b1c36586850d461b0c1878b93116a034c25d4db39166223c1118383070a11541648d4c82f722cc44788b9070a302451c817b1b652aae55586769bb3088c6bb8385061a1a145804dd7802200243e04dd59472235a6e9c6c1070201443e44dd184462f9a6e7c31b063a08f411d89fe96c7148c5b14dcd81b224126e5c6390d8d372640782b919321e426e3c6f70df2139c3ab41598d4605642938997067137162ed83409b870c0c4fc4dc184361c046dd4b39934228e421884c7167136fe26f8dba9b7b10c43ac4dbb8c0217b43ae4db98e1e1d7c2354321846e0c826dbc5cd0adb15b42c54bb182062ec26dac0ed032536ce10f822704460c3c4d08c1d17520c043964dab81ca03b43ff4da581ca006a660c6a319822aea6d1cb7d09212ec65d889f89b3b131c2418496968b0b3458c4a5582062d1452a83209b3707945fe4ce181d633826cbc03b074934260758d089b2b1a4c3e74d8b81ca03b43e041a7834e360e28584f9193135f634887d4897712ec1258b2b00b6307a66ec5ad0b4a22123c6c3031992266436382b50bae337431e87390f1935e62fd85789aeb231408c87d49ae7058c3c84b45968a27e26b6c19916021a1418e4cdd86061a8c66e8cc8833b067c0ce899706392ac64888ab1067135663d780931af228820cdc385070602840cd4cc38d3a330a693c43708721afa5c3cd5d170d117e227845e95db315c5764d138652349a630c3491a2512ee25d8c60965b11245964c1f98ae307a648c2b9192132de1a48cb698d700246354d558026362a686c0531a19270636f89c0946b0d3451a4aa186962a824c3c0e5130d32661a48c98951707d45454c978c36325a395c6130e552df621f8b7c9a8b016c1324d4186020c3a69dc1c9071534e6182831c994721ac1c289051946280247bcd2f11ed33f634b86c719fa1aba689c2b91a2527b61c1838505aa0b344f64cdb802e003c66d4d338c462b8a0cdc19b03b12c660df8b189a2706340c9816300e6006a5e0c349178133f632e838299bb0cdc105c20b048132de0b18cb70319334e0368970996f13d42828c98994706641be415d8b8e26cc61a824704cd046e08d815c986b171c4d98c350125318625883db1a852fae02d815481ef0b4407b4bc19442350249dc5c712752d4e2fb87f295cb0b245724147828e33220d3c163034e03425a8c20519912bde01a83c69537185c33f4a939536110c54982bf04252bb662f89b304c928be517885495cb2f0c6694add90ea1d6c3464ac9846e011c1344abf920a208a550c61105020a7a51ac4fb196d28be02887c9121e22c24f9cae50709242e350887c8e4710b45a9414596aa33741c1405180a2218c0a2883111a222ac17d830f16aa0df4500452f96aa2f0c669838286fb009443580bd07060e144a880a1055a242a028c37d00a227cc4678859028a209c391852f11960bec34b8a35145d14be44b852e8b0f1a4c464452f8d2e161c4358a23189612542974a2f92a21b1c11b8d128b0f0bec346858712a127ce348837c93db06ec2a5470d8c661c3239dc22b048a09a2391c2fb095a22f44358951020a041c1878383070a280401282ad014227b21bec8b100a305141be881900a227cc4308a6f0e46215c43082fb14691c8e43084ad14de215a38bc7010e2d0df60a2837d00a205144f9873b145e) (ReplayFast.packedGroup 6 0x380e5f287569bcb09044a84a478966291a6c3c2ed074525b607080e712d9300e6018cb31089300e069872711b6361c407869111ba17dc601830e9b0f35cc3f880d319e213a451b4d7381da03944b64c3985720d3c3d78d830a1613e43c88ce500e6380a565c2b9031a36d46b94963865e38a2393c96311ba2b2c4158d8705f61c9c42e82f51cbe19646f287d11cd60d1c1a88c389cd70cbc3d78e29074621140fa897911be399e351878c9cb70d4c5eb4de59cbe1c9c42e830f01b21fc445a89190a1a2b544074963959620ac17d8e5f113e258c3e8830d061e089c10f80d50df2319c60e8de51cb5258e73387f11b0e1c9c42e82f51cbe2f5c1a78e5112c6203a733cacb1056361c17d872710ba0bd472f87af17be1f4448c832f101e285442283431c51361e565882b05f6397c393885d0cb21b9436f88dd11be1a5c48c88b5101e1e344228d8706861fc442e87af193a0ae4733879102c60394734cd830319399e32c8e151b6a187430584f919c92e7671a8b9c9c2f385c1864e658b662e62731c35b108930e64228a85101d26be23b80850b8e19f461c89ae95971c9c42e836711be0d6c42286a305fa1ebc52880950cb2227c19b82b3033e2b2c3634e6181a60c4a623c055188d37b61218dec9cbf33fc45a4e5d85fa0cf268ecde71a3912ee06d84ba9cb71c9c72bc85d1ca21ac26c3c72710ba1b9436f88dd184e237a393c7270a920e0436080511cb51c9e46f8e5b1cae20ac1b88383108a0e140e188b51222241c01282fd1b0e05d40938659113e397446e869d0d621abc70284e509be0a3c30185cf0ba21a3419e80c302b6037c38e87269cbb1b5c2868ad30d1e203c11188d29cb7243c3e84e59901e1ebc03689829caf2d5417d889f06f9395634d84df0d59394e2f08a949ca31a7434b884506c2237a727cbf50745393619682431c9735146874e49865a04446b78d0e97e7227c105c69d06060e0c1c2831b066e065c15680a117e6082a723c303032e0df6500837d061d37260b38dc89b6b01cc6da4e458a0237343f84e43977e236a720c349193a063a6dfc6b11b7e1aba71fc2fd0d3a1abc2fa8a5c987f0e0461f83829c7b1a4c45a4e3b97ca2e7a71cc697173b319c5f28b9c968b0e145a283828b6317bc2d8857897630f445d84dff8b76190c33b4a0b82c637fa1dcc3b9141538de4b0869d05fa2e2c35785f50eb2133419c4e3581aa3502719c0610b7e09aa718c69d05fa258460e86af08621d642b98e2f89921a32605c6b50bfa1ac434c8ba918151c8603084ad0e4127be349885a9377127c4dd853f00a10ef62e283bc887f13644f74035806a10fc1e64e2d85fa1a8c346411382261292715c4e9147938a61d181f512a5389e0fa83a29c4b1a346418d79890a120c5a18c631af1388e159802513320ce436385d7040e02fc00342778566009455d8cc913321b1c05e820504ed098e13183fe961322945844e219bb20c32673c3bb0766339a108c21110c9387e2d78c189c3b00945cd4e1b8d3a1a3270cc04b03a204d26fbcdf710bd322e06c8c8a9c2f0864111894104dd37ee48388329bef1ff44a082b90692069c6fd8df70f31385614489411955384e34c85e90d59384623b867c9c1f0ae43dc4b398d2e288c36383831342197459c4e0b8f9235f41e0c3c11b2935f66be87c89b6f1abc35884311b6e180a0cfc339033e1b22704cbc30d6a381e27287568adb18bc2b64b0997520e0c1c281bb1611380e14082ed054532761ae8b0e87831f341c087c5180e38143dc87bd07821a144c88c6709d21f2443a87b7003a0ae40d387c0878338143de8c070f7230743e2830d061e0864113821f1c061a6c1e089010e5a32721e0c0d30176035c3e487b706920ae43e083c100e63254007828119be0a72701cc670d5e380c37c4e0585fa1a744838911142a1abc113821f0e36380e2b98e049c0328ac5244dfb8572069c07687989b5317bc60242b3866e0acc3634ad98932125c0838ad89a3b2f0c5d241a781ca069a608c2431aa92a6e2e18a9a977b01046d44b1b983a2f0c4064ab98d621ad434e8bbc94bb1a7452e428b8d3a1abc19b819707060aac14588fa956f0684435471583ee348c028453187a216b42c74453956e114c3fc890f104e1b747014453956e2ae46fd88090206200c3608e0b1606152436e881108a634745c587150ef214c435786b10bea304458d4dfb95722adc3608dfb0a921b747004ab99bd62adc55c8e090dba14ec2548811094603e47034e0d885a15e2703c80308a62c0c68e871105f60c3c500831f01b6035410286f495732adc55c8e068f17113c3c5863e95731b746168b531606239c4518ab89c1738246fdcb0316a630b448788bd020637ea616c1cf18592ade55b8e071c13243c4054e0796a6243c1c288971bce2c62702c0c30d192ade6f58ab7102620bc7028cbb1189381655288e711c137fe6ef8970956f37ac55b8dff0ff232ec4044e0391ce20b2700c385037e073c70088e7118537fe6ff881f070a379c5a98b189bcf379c1108b9e9bff15243608385037e073c6ff8e0182062d4c6fd4dff91262d4c55c4dfb9bf6112c226849c9bf71c5438c87790a621ac43578dbb1823120c26384988a631a0c34d853109312d4e1648382956f2a945a989e3070a1f640dc8501156d2d4e1c281b9038a2adc26e850116a6)))) (q (q (q (ReplayFast.packedGroup 6 0x1ecc65e84a68e5f1cbc3d9878d8102022c044869112711cbe0208043064e0cb402183710f6a004c008800906b61e6434b87a9008a1b1c316872f0f1e1e342cf87ae8f1b0dc43da86970d8e18e4364852912fe1e8c0ba8a391b7a2682397c01313c6375a2c1c019050d115e066843e831335ec39788db08ae0624465858310ba227c3c889b908f223743d78e5112a61e34422472f91ba225440788b510560bec482830d01a6009410c82fb0f22062446584570b0621740fc87af065e24541328887029e016c2fb85ef01f2024c18f82a9040a1cbc12048b591ba19642c1885d06ce237c7218e5e912b225444fc4dd11ba160c72b489591ba1e440c488cb08ae160c42e81f9112a237c34b88b5108a0bf444f89111c460c3244fc8dd0312232c2c1885d08ae07e43c8889e916b160c1af885c913f225462688de912b1b8429e855e910f160c42e8e510d5d1e362c1885d0f5e29444bc882b0f1a237a407c58310ba1ebc4a547f1865e0d1c71482f312a51e4622b81890f22232a2c1c89f08ae062446585830f2312dc45a45838f2221146bd88dd0fe2234c5f9882b0b06203c11884570312232c3d788871129227e3c888451af623745f9882b08ae300c4c94895865a366c135826f056e3612443c791108a35ec46e87f111a6227c2e18e3f11b51fc63f88887116a35ec46e8791108a1a7417e8457113e2fcc2d9882b0d5e34d42f488c1120e087c2b98e248fe3115c0c488cb116a12dc6bd88dd0f22211434e806117e620ac39083df1276271446d45838fe2237c6bd88dd0f22211417e84570312232c3d78bf3105622d425b889511b61b7452481f716922d1c2c18ce4912b35ec46e8791139621123f8cd7b167223723c8cd7b11ba115c0c488cb0fe207b43c888df116a14040748acb101e38f44b288d28f2325b40c488cb0fe21ebc3c888d30b8622541ba8954912b062446586070c2a225467249558dba26cc4aa8cc70ced1e466bd88dd180e1e44407496d91b630fc3c8c7f10312232c22b81ed069225b415c8cb70f2201cc0c9850111691fc66bd88dd0fe220ac1b889939672237a3f8c7f1116a33fc6bd88dd113e1f4660e8ba9120a280406e80d71816087c27589008b070624465891911a6239c46d86dd05ee19142e186070ced115e6ac87d108ae21742c189e30fe1160e72f88b5180e203c4c988451ae6160a4c9c1750312227c47bc2fd1c620c322c1c333116a062446585010b06115c1988d1903e22b2a22bca4711b635ec46e88b50b060ca441587d1120a03643f88457101e264c47b884488af35ec52388db11ba394422b4a478312232c5538a4703e61fc461c882b05f6283c3e84c398652160a553c8b50b061f440c488cb1c8a39c2523c189119622d43748a4711be19643d78aa70952159423c8a5112a620ac7338844954f23042c187d1197639c2552c2c50cad291e0c488cb0dd222d43e8836106ce37644158aa513f22302505c2231cc923de0c488cb03e614046b98aca8b071f4444f8d7b11ba160c32c8e3d11a623a46d485ef044e087c35786810d361a6471a85790d6a10b448045839cbe160c4228d7b11ba22d40c488cb0fa21ebc50586850d2e237c18780d301b21fc448c830d0a0239644078219069223dc5654a0b91b6160c4228d7b11ba22d43e8889f148e17842fe880f05d6282c3f88a4d81b217a42fd8e35061e0c5417f82271202138c51b4a0b8312232c3d785011ae60ae41a48acb1956282c3c84a479af61abc46e458385fa160c71e891911a5160e6bd88dd0b06236c4c9c7d105fa0c3c06c8189113e38da2c1ca4710ba35ec46e88b50312232c59c88df101e0bf43e8889f0f5e1b7418780d90fe2241c4c98e310b06234a523ca4d0312232c3d78a4705ce2a9c4228343074607ec4a94aa78fa206244658a4d148e0b9c5538c4f0fe12a9e0f98b3e948f293445a87d10f5e203c52380d90fe2021c4228a8519fd291e18782fb05fa291a526c8b50312232c37486e711ba1b8446f8e4319fd291e731882a934729240f889a2903701846958a4684ef1a8c13b4189831222d2393c30d0a2f1a8c7114189831233c2247c919044617cc55342958912123c0aa4189903613740c489611089062640d84dd0e4e236c0c48a3d101d06263548c390fa2206c39385491cea014473b8e790882062428b85150d2618920c4c81b08820a2439385490f5e0d2415c896d1cb20dc46978d5104a2346c049818905d2016c5218a4d1b9209a423d83f9052939e673a8e7718721f442a4805110ba0a243d78e79069225b472c8d2f1aa236141534e798e4e236c44f8b090fe139de3938e7911b539d639388db18721f4473a8e771cf308641188da911a539de1738343065e1ebc14f835b0ed235144a94e75923a206a04dc09b07d539ce25584a29ce30ca44154c39987235666bd88dc987330e4487885c987322d440d84dd0e4e236c5ef87f112c21ad442285e10bee30e44074c0380b6343a40dc8b519e222d439388db1c7a23a473887f111a6300c44f85ef1caa306c40789a1138a2e645c586b511be1a7410c8227043e1394422890106922b2c15c8e591c6a206c6978d590fa139c645a8e3d11a633c439388db1cdf17bc6444e6d8762009c01483128c8339545c589a10d6a13943b3864095970d245654dad897236b2735c061065e09ba601cc031169) (ReplayFast.packedGroup 6 0x258e004896294bf0024720471580121c5252ac009178129460048c9c949300246734a478012346a51dc0091c0128c60048d96945b00247144a17801229a2501c00918690576004815c939300246cf49c380122fd24e0c0091a4526f60048d1e912b002444a486d801221b2043c009010d26e600489c08ea700243a949b580122e5a4d9c00917191e8600487a0935f002458749ad801226ca4d1c00915d10b7600482dc874b00241d2441d801210724abc00912ad107e004841e85db002417644138012104a4c9c00914a102ce00480b2931f002452449838012260a16fc00905bd262600489ac930300244e14971801225c24bcc00912f125b6004898e92a700244a940938012024a4a5c009129525ae5ef87d292cf2804482886f0442035c0e447a5985a1e924aac69d0d5e258466184cd1b751e9617e830d04360c3c5818b531c3915665c088b680df20643ed806f1059123606c8b5881df03bc3d387e081df03bc3cb874311421a4c3c440ef801213743cb83a5074e12343c180ef09221a4c3c48c070ef6255434d84df0d5e27143ff85e100361e9425a86dd0f261db46ce83d101121e3436a82df0ab219ea4aace350f2e1a4c3c48e3b183a1d0c70380090f2e137424680ef0d261e2460e83a509221d0c3ff84b50eda278c2d98759075617ec5e840ef824e243c07787fe9143307471a8c0713221ac435a830d10561a6c45047a78d221e5a246c7970d221e5c3a187e10d261e244d08a4d183a17ec51c8e351c722cec3ac40ef8f0603bc3cb80090d221f8428080d3061e1a1417d87a70d2612343c489a3138a006a4a2c5c708ee2f1a386c3d10b5a1c324a1c6971a3916162c28aa4927716144d742bf8b0a0afa0c4cdff031124e65f68188842308440c449339c660622495ccf703112496676818891fb2fe40c443f58b0a0fd247acb750311051e0a3818891d32fec0c448df937a062246eca550311236e639818891a731f40c4473b8e760622465cd430311230669f8188916b24ac0c4489f91fa062244acd150311221e5e7818890db344c0c4486594760622422c8650311203e4a181888f6b2f640c447b3931206223d8ca31031116762ce81888f5f31dc0c447ad984a06223a9c753031118ae31581888f532ebc0c447a3940606223d0cb2b03111e7e58981888f2b2f840c4478f92d606223c6cbcd03111da65e981888e5f2a040c44657965e0622328ca2d0311193e52f81888c9729ac0c44649924a0622321ca17031117264e481888b7f259c0c4424f849e0622124c2490311164e2c98188848b09140c4424d849a06221ecc3d9031116f632581888b7719440c445b98c9e06222dbc6430311092e12581888b2316440c4459f8b7a06222cdc5b9031116662df81888b2f16ec0c445958b0a1da2128c58504a10f7e2cf818887bb16640c443b98b2e06221bec59b031107fe2ca81888117161447440898c920622040c58507bd01162c28656808716142e440418b0a0f7201fc8f50311004e2db818880230bd4544400980120ee43d18ca28013004c00480110f2e1e7c00480110026010c1dc82fb061e00fc3c780d30082375c04084a90089020600980d30012004401f878f0082203a022ccbb0f51010625b8044807f034c0458089010200fc02080d912721e5425b8944808b00fc02089808087004c00880090f2e1cbc1be83b905f60114009800900220c5c044803f061e034c021878f03d60cbc436404387720bec187830d004a08641be81ff008a12b43d484b90f42004c00480110ffe010c2748ba917d21ad435886810f1a1dec3d88205043e14c43d6832f05ce27243d747b187720bec186830f004a2ea45f484e90d6a1e3435886990f461cb23c6c7a31b810df6009800900221ffc1dc81ff008a12b43d4879911de0bec3d1837c808b0ee417d8013001200443cb8691136a1e340098dd70f6a1ea40ff84ab0f4230bc00480110ffe1ecc18687b1108a01140208d6a908b1e8c3558b9d0d261eb23d8ce35008600fc3d180130012004472a86af0d6a21146f4869909ca1ec43bd875717ca1eb41758cbe908b011402089fa8f1b004c6eb884502521e3242ece551265211618e83b88f6b004c3da483b935200a42bc47b58f6a375a415c0db169d07fe00981ff101f375c66687a90f6b32ec1dc479b81fe0704098478d920a0ee20ffc3b905f60c3c01f804101a605345de808901021e3419781fe8f1b00fc02080d3029a06e40098009002207ac1c287988e5f1a443d943b98026002400887970d221cbc3d983b90f3e0bf434e879b002600240088c57072e0e341b3832b0f6a375c1878a3901a6036426e8ac70f1d0ee63c687b3101e1cbc34e87a90026375c00880090d621abc17e830f1c6a241c06980db0772243c3ff43b980120044009872f189e1e3c21880810116022449c879b008a1e8c2a48e310f5a31f41dc81890f420f442d68d9d0eb228142e6858a901f010c3cd872f007e241c10c832d0f3b337c132479189ba20ea3c6c7b30026002400887970e5e0bf434e83330f36022c02287a3002600240208011094a303425484ab1bae129c3ff87a1061a147421f8bdf061e08643c780d31a3a1abc3588b9d0ef6178421884dd09be243c3cf834f031a06e45b887b10c060bbc2e58287053d1cbe3cd808b0112020402280410f3a0dc43da872f0f1a)) (q (ReplayFast.packedGroup 6 0x16d458e888f0d26210444d448d891a023c1f085871146167c6ae88ab110e2162397c691111d12366ae872f0b661232397c72f0752112c22483e68e5f223c413888f089e11242d9872f1146197c420c5ef0d22229a41cc2fd05f620e41b8881e8e5f161c2cf88ab111e0f84397885118d21f14420885987b6190a397c5870b3e0bd434883610e5e229c65888389083113422484ad0d22229c2a784dd09d2124407487e48783125c34383c0904f1a4c44d45878b0e159c246c48d11351fb61b3881e8b0f123444d85a507811236349888e8783112c227858a80a30f0402888610d2228ba010ce35091a03640e3830f026e0c54482868505fe008457d897f02190146028890f011d01460288e0a878301442c387ed0fae0f046e9480b9472137c2728b5515c91fb6047890f0b0d1f3624a868c8b0f01442c38863145e214404787bf0d2e347471a8a391342137c21887cd0fda1ffc60e89ee8fff380c30147ed8d2e27144f747cd8f7e38d4428830d062a37ec17f80db1bee2e2c480458780a2023c2c387f7145e023c3db87e51c6a38e434987ee8b0f2f7c61387d685db0d0c516420186860bb414e41a785d20b6c049413f96b200fa047cbfb027e21040d387ed119e225c17e869d0d5e0c3c2fd85e901ba035c4838ba9011d04fe405813f10b20b9c1a18201045609f41b0829f11a2311446742019162069c3f6813f10b20d6c4a988270b0e29b41004587979a1f32100c2fb027e21644818a8a834f04fc42c81a71082294440582b910b20d3c17388b11b5608043ff822f00e636d414e82811be108060b18e68834f22c42c388cf02ea225c47b41499522064a09fc80b119e1aa40d387cd040204fc458814901d20d24441822f00aa01cc43b8d511a5e0ba4049488390160d2415c87ff02c6360c433cddf12e206320a4c8cf027e233444b8b090fd904fe40588c90462069c3e682eb112e04fc4418bd8827f04fc40588c90c2e170c1188a8f0702069c3e6805105d608040a4800b002a22f41b8859504a20a7c15080850692219a45ec6170b8608c454782eb011219e43498bb48293202c46482310b862a3c30b81a70f9a0bac1008897029225cc441c32d1946209a0a4c80b00aa016c3ff82b904fa219c150413f9016232411885c3151e0ea41c081a70f9a0144175826717c209a40238061029204fc02084a5110616b46b888bc9193069c3e688c913ae0cb4413889719451f46500821f004a1f4438d49d78702069c3e6805104022e041c081a70f9a01444678201112e24143e880d30fda37cc6b789828403233c420869d034e1f3444b8201065a391c4134201840223344678841112e38fa100c8cf10821a740d387cd0d5e1784100880b112e0bac4eb817517b223dc46489730b860154547826717da1a4c1e34bed882e01d44f94bd98b8e30da4ebc84111621a4c46482fd13ad27ce4ea82a093af210446787ed17521a7435886af0862225c60e87570fda0c3c18680d717c9080648d8840834f0e0440588cf112e049c45889f302ea2f644648201045e069a100c9f310162f644648175119e225c100834917e908061c08127116227cc4058bed119a0bac5ec88c902ea233c44b89d70402069e0d38bf591ee21020d3c80b0572069c3ff4201901601cc0768cab053a176c6f88ce91b6a064464a816104012fb65ec88c9119e225c5f683e1114316bc2f78da90d5e089c10f86810af238d4450842d0e892fb65ec88c9119e225c4418da91c6a2e2c4e2821f0d021a6c63185b0943b03641878685149a1aba492c245124921be2d786af0d0215e42bd88a510de00a450e4933848a24ca5f5c3031c352d9e0fa8bea937326e4392c1f512f11c2e523814a8213016c13740018a5216b45e189a10c021d5c3a48dbb0e4a1c2c29683d116ce042400083b11a612d9e1e88b67093618ec3458a831cda2672587c599161d202e5fa8bed104e202c6058c2d0222309462b88c911a630d44604c57980e233a61fc69d138930e619688f5112a30d603083da985b302c5fa8bed10ca209a612c11910c9302e467880b17b223242fe8cd490370cac40d4bfb97b223225fac8cf10162fd460388c897f3092c1948a2b13252fd63e688cf1016225c6f38bf511a228e44d08bc30c022cec3ab4bf58f9a233c3548bf510b21a4c6f54bf597da0d9c4134bed97b2202c17d8bec97e7088c6d44a19865e28625f6c91911911d4e17a875297c3004c47e4bd98d2622c2089c3d902252f4e2568d92979f022436a493d8b3e0f722dfc4ab0b7d233e49e88ce979b03646ed4bc78b6e177a5e0c59f0dca0bd430485b70ced2ef64e081528c6f18dc50dca1b12a12c166648abb048203ec5824baf8e4201046064b9d8ace06ec2a58b9797e20e0a5c6c5f31c3d06ee0dd838497030dc44134ae7849600fc193804715cd2dd60d98120969329ac5a44b5980b6264a5a4c32b07460be44c94b479be6052a597c32d049624ca595cc6b1627045404944d79c920ddc6878a470106135a587c99300ba21b2574c249012528260258a0895970ae4528801b01ca3182516ca69145a078c16e4aa785e6290a552caa5154d05be00a827d057205ba313c2890c4d2b1e26e8a94954f1a4447085e11342238a552c85f15130d8442340098012393a540c0091a051fc600487f09037002440d4a6b801234aa534c0091b0d) (ReplayFast.packedGroup 6 0x10c44f64c5783e2024a622c6970d62284c26e8479162a158261bc537179d2dae4b288b28f1b02241e0867c8c8f167c5e7878d0a6e2dac4d68646986b13cc281886898630bdc49d4c2d812a247a605c105093530264c981fb00112fee1b5894a97eb022444f4b7b83522dea5f6c8ff10792f8612589cc97b71054210862485bf0b7c33d41e783ce07ec0494bcd91721a3c459817b17c2186c5dd8807179a1fa45ed87a516b620f40698866979b2f3445c4be191721afc5ed8bcd0fd12f6e347817b069a0d5441e87a5100d2f3634789e302f52eee30c8ce28ed713bc379876a976b171c33b4ba588e6101a323c46f08f2024c43486470c1219da5d1c479011d2e7623c8992973711e433d4b818c3a182c434428b86060e0c1c280a105152dee15e809293af171c4eb4109865a04246874b6d80be09a2367c67f0d9e19e25b5c53d0da62d9e4d6867c968b0d0c53481fb12a52d0e5f2857306021a34061830e96030a245804b31886217343014b018d2e0e0c1c280a1055e2c0447a486782ce219a195c4f30a06111202ec119065607e40a9805d13252c7e26c8544919f1ba40fd81e7119d29b61ec8bdb0b2e29b258ec69d10952c661d78b098e921d0a3a3c747009d2c1e13f8611053d14963088d3280930f442308b7b0936127402484850a4a1be437f4309861237ba405c30910151ffe18487fe95f70c2465147d186121f4247bc30911ed228618488a0943b0c2450e486f861221ba000c30900012bd61848b9c95cb0c246df4a4d8612293256dc30916892a9e1848b088c830c24320420b8612082a548c3091c8d2556184895494fb0c2471c49438612250a3d2c3090f49259e184896694bb0c246bc4a2f86123822516c30915e9285e1848e24940b0c246db49ff861238c2234c30908d10a2e184828a93db0c2452e49818612371a498c3091b7524061848900924b0c246dc491f8612373a47ec30913d923ee1848b1883370c240cd454b8612152a47ac30911f5051618481448a5f0c2429748ab861235da453c30916d5228e1848b3091370c245d141d78612075a449c3091775223e1848d4c83b30c240ec473d86121cf243dc309193521461848c668e270c2438948418612318a41cc3091811207e1848b6c90070c245d247ed86122e6a033c30900cd1f961848b428f8b0c2456d41db8612076a3b3c3091261180e18486028eb30c243ac440f8612103a379c3090de51bf618486fc8ebb0c243b3475786121d7238cc3090e311c46184871080ff0c2403f470f86121c3a3a1c3090ead1bfe18486fe8e5b0c24396472f86122812321c30913fd18d6184891e8b0f30a43f4448d88de1592227c8d3049627941ed444d849622d2222c0170032003c3d343198d120c64298417f88ea1002079c17f00621114079816d1b8a005a225c3a306ca0b72224c6350596198a1f7c9810ab50c26447869311360c2440188a28613112c2c3848d10f6165c1dd83090e5e229c226844f0892316c583854f115606e427480890c8623f4492892b10721f943d183ef046e1d0c40f831f1126039408189150f89112e47a844b0f8a210458f830888971a4c44d88031146161c6ae88ab089a112c2cb80890f46224c24e830918d2214408187ec90830c2439788a709ba13a461887e486130c246ae88ab0dba28b2401c72f114e113c224884086131cbc349889b061212342c38a1710f6228c23988030c9628ba401c2eb10061cbc45389ad0a7a25944554a6d88e612d429a83d90f3e29241ff4a5183f2053a184c587145a0c2447a859708e6156c04784f1016625f247ac48d10f51da623784fd0ab50f0623c8978861328b4397844d089612a425b84b511261f1443d83db0ed2226c1e0849d0612040c45588f5103d0f062d983c08ed31da42d683c08ed31cbc3b48a2f861222aa516c8a3142f1cbc453844f08921a4c44d88418bde21024f7c3d917b502d62af80b50ab50f06226844b0781275e239867e937f14ec2504963848a209a481c407080a10d400748d18ab615940d581fb119f024c4c488cd8b7a19f2464c96903f21592437c5ef10dd0ace35182b2833f1a8c0cf413f865e04fa45ec083142d22c61978b66822712cc089489783ea2a9a004c32900111c560428714910f170c53e46ef89723382375c4ff1925014637280508a93152437546ed8a921bb225ec5490979130e2a484c2897f152425f45138a92144a288c5490a21158e2a486ee88fb152423e44818a92120223dc54908f515162a485448a2b152428a408f8ac6023a2aec55d011d15862b0808e8abf157c047455b8ab6023a2b2c565011d07de0fb808e83f707ec04741e183c2023a0f2c1e5011d079e0f3808e8a6b14d404744f589ea023a279c4f3011d13c6278808e83f307e404744a98952023a258c4b1011d12be257808e88f311e4047447588ea023a239c473011d155e2ab808e8a7b14f404745398a72023a29bc537011d14ee29d808e88df11bc04744fd89fa023a282c505011d140e281808e8dbb1b7404745018a02023a0f6c1ed011d07c60f8808e8a0f141c04746e98dd2023a25bc4b7011d13fe27f808e8dc71b8c04746d98db2023a370c6e1011d07ce0f9808e8dcf1b9c04744b5896a023a441c369135d21de2db89be80a31b5c371805090b30d1c37282f512c521062d7865e904f0f641be448d891a))) (q (q (ReplayFast.packedGroup 6 0x197c6638ccd91b21c0c4214cc7917617cc36386a30ff532de12588449903107c32a8844984b235c421880d147e23fa456c9c3027e22b25cfc32d15332d6413248ad84960d6c4238c2506ce238c35186c70c5a21120bfc17f13251b2e24884350d260f22045c08b075f1b2c470408b81161a5c34e8afb1902238a045c8ad196e235450e8889116e301c42886b10d5e204457d874909ca20b41d78a990aea022c5cf87d295332d0c5f343af8f4a0eba50ec6b10b66139435785e916222d0c40148ad916e1a4c45b8a1d0fe6140445687d311aa301c4088afb11ee20b44238e351c76307415c8cc70bc217ec3a184c5153203b46d24a998692318457b81e11531331e357868512da0c3c0f880d318c1287645687d3143a32fe46a8cb78d2622da215c42f08560f9a456c8b70d2622b248ac915194707dc64ec1e5012522b645688b711aa33cc60388110f1e1fcc47b850103da03a46308846915b22dc45681ed01d2294c1968afb105922b657d882d115a22dc3908c0711a91c8603087211b5a326e0408646915b2bec41687f3116e20440458c690f1f20e4113821f1159022e2d0808b00c20cb43c78c0f045e08ac00d4c938d260bec6494c998d26324e48c88d4990320b41b8884698fb07dc0494a918d3a2a42456c8ad149931de5d68268855b0ab447a4c738352024a045c693011531a634988d4911f1be44474c678ac2157c23984c0979b11e44a94b6f896a11cc2b24b63882a11bc2b081b70a8d0a361468cbb0f6d2b6627f849094a725a4529428d8132229c3fa828d153f2bec3ef428d851a0bec18780d30fd212dc458895294df1a4c3f4428d85f61f74483891111fe2664146851691db1a3c348817a914f1a443f4470f8f7a1edc7078d8a8e0b1d3c3a146cb8d2222da31ec18d0062063a24bc63d0aa1117e277855087ab018425c815481332d8c29188ed12fe1b2c4cb81070d061a8434f862d0636125c11b82b5079e16241ee845f0b42153c04c870f00fe2b6445387050e6e10b41f6804d0006090204cc52312fe1a84365869f11da041c4cb831b056a1a0c24b858908be153c2a982370c5a0f3c1ee85a114de0f545e581cb07da10b43b54097812e02642a9463d8146153a1eac07d0a4625fc3658a9f0d061a8434f849708be0f542a7874d0e9e1d743c384310cca18f254fc523153d2dae3738c0896c31ba460447798dfa1de2588cc050bd20c345f38b6f06110b76374893684030ae416e841708420a0464c878300e608bc10042dd87020b72580c47303da25a42b24a5f86da024a3e8c6a90fa1293635786850d021a6434d830f0af21ad406b842d10821d123e8c8e5180e20543e889af907222b62fd85e90bde2ea45f487fe8fa32394602821f115a223443787d111c522b62d986af0d0a1a0434c869b061e15e406b88408fa3239414488150fa21f5c06c88bb061e37d434288d9149a1aba3e8c81505d6171c09380610fa220c4196826f12e6086441c88d88fa3205448288bb01ae37d43e888d885bb0ae4431895300da0d744d7835f05ba0d0c52f833f02c6059c3c188ad1901297e4318a5f1602320428588ba960313e445d49758d321abc2e7c5cf0b9a06ea4b7c5010fed0ade15b82509183171c239840890cb09244ba45ab8b3e092c3ca411b8eba16aa070c11101c235bc08d80928f4b00a401383148e1717bc5bb85b0889b08840e44109907a0424226870b11761e943e48383120e0b1c10c8afb1046092c1968e4a8f4b113445b8e35120e1c9c34e8383070a321416688fb17ca22ca393c2fd066e0e0c1c28907122238d4155820711f6009437c470b916e20f417e88e70d871c9c488464790ca0444460444d889a1c2c57d864689af2a14459444d89ae22e422688bb0ca7082c323c92b1045113626b88b90d3a196410588230d8e18b4580844d16d6201a26bc6a90c8e22ec5e686eb189e1b0a1aac479131d06ee2d68b60825f1914599853d05bd04260dd8b11107a0bf408488b30ace0c3c4838a85004a087c403812f06aa145c45d4355821222cc542880706aa243c47b43558fd222e4329890f0dd504be3f4883d05fa05ec38d88bb01861a3434e88b906aa135a084ccdf025e04243d288070c2e243c4eb470b912622ea084c12f0fd2337c2e187c900c2042445d86a30e162a44411470b865a25bc623826d0f2e351c12381110e15042648387c900c2170c10c82690212106e11b8951104504be66f85c305fa21fc2d6830f120e086409787c9083622ec0848c6395f6208a20dc2fd033e224c4558516825f0bf4187887f0f4a201c4438a9b075211641f6812f070906ee588883d03760bf44888383070a02840bb8c63083622ea631c91101ae30a4483802505fa2bec4118c6305560cd257ac5a515e9318e10c854b0e2222cc37a821b0b86201c17581089623318c5888c8511652c4645b883d15be22ec63188b905fa16a41878907004a088c10f880718d22bd463387e90dd60d545aa84d70fda0b3458844d78fd2034c3e4871b09ae02f46394c6985aa0e0a633c83d116e241c1118807043e159c56f88bb18c622e417e85a9061e00940698af50fd20d5461e86bf0bc2188c2bc8869098a319c3528c691c6a02f43e484d718e721ac4114c698e36240458187ed084e0b343324c6785fa065c34680c30dee0ce2631c83d05fa22dc4f6c96111fe) (ReplayFast.packedGroup 6 0x9b410c8247120e024c41b83710e2904fe01d805500b61db40888d0f111a21fc07180d102ae06bc049836d161a20da01dc32d048637b462f89ac80132d640044031862622fa004c031027e00ec0ac87970222060c069800904320d6c4cf883c82b300c4004832d02b100ee09f8009065a00ec0acc037030604544a58a26827f0cb44e189768077056425b803b073604fc5d7879302fe0bd400d8367153105fe01d8159096e0cb41368237073604fc5d787930eda1a1c07c818306ce22b20acc03b073604fc5d7894d13820cb414c8bfd01f2252c4bb826d0eda1e4c11b8686807704fc5d78081073625344e0832d097226c45fe8957129625da018c13f00120cb42d080311036171c2e280810076056425c8c0f04ba100422c829901f205fc1b38993066e1e4c00d84510f050cde45880d30012086409f822b06b60cdc1c786a50be610dc40a46a5801208644cf8846886f18cc4e7438f91b2235456f8842866f26a446c898b11a905fe09f881b010212e40bf4299865a0a6212ec32d181e002451883f9076608ac535832d04ba0f52189cc5910110976074807b112e264a0acc031103622bc0ac835b107a0d9c57088ba82b30cb409f80090062206c2e385c5007607e443681110f2e08ac0ac403b810200ec01b822f02b212e4377893b1162100421b848082b322dc4598c59100d00c6004825504ba04fc1c7815900620c4c11980370066010c0c18367023222ec4578da103f2264c5ce8a428627002412a813f065a1e5c115822d139a201c4598043115e0d9c45d8da112ca07e437488b913262a0423c87ab112d00c609f832d022227941b388af06b622ec41e8da10d4600c455788b682b30564004821906ce0d6c13ac9071095056613a839b027e0104606838f0b42002410c83370f26080c115822d1012010c45f89650ace231442c86e5150220fc3f582fd0d461a941598159062625644d48c8301ae0eac2f588710df2353c37f46a5896e1a9219bc6c1073604fc0208c0d065a0cdc0fc84b712762ff407486a5083a151c38f870d00351c7e0fc86e91746264a352c1f90012097409f832d045608b402186e9132611e41c8ca9d0ac90cde6d0813e84eb0e3c004832d006e060c49d813f008203e4004823300860d9c32c822f181a26e446388d9102a0cdc5a4839104e90cde38f8de111c909d609f8367001208cc46c856707a208bc40a8033003a09742d0812713260d6c04a88731096116417e8a8b163a2d8c3528275066d2d8e1e887430e1201341f54b1d875617fc2bc4a8b8906126a4dcc13f001208cc1178041181a049c6d088bf101225943488d74927707e425b8154871f0e3c43f439b8222038c0c1438f827e0d9c4468041181a2204004821906b620dc17e8993071e3984458438f95c212da1b1c0370ed90a661b18bbc83070cb41b189c1029500c64c982f300120d8c4e0832d16b2052c01b8b610dd22e74521829903061eaa004c009151608dc09f803107360e3c40d893b11110e3e018813f00120e3c5458237118624ee2d4893a873700c409f8009071e2a2c11b85ad073624ec461444381c603ac3c9439b827e16b40188009151608dc5d7893b116d00c609f838f06ce00c2004c38f06ce04fc0048031918e2ebc45d4009865a04fc1b38a6b1516090c58e8b5902a6052c17a8bd906b609bc2e189b9065a0d9c1cd8a6b00122a2c1218b1d16b2054c0a5838f05ea264c2588b9d1a7a290c3f580310886311403d8351118926e602089b9097a22cc2b38c711c5a20f23d5c07b0887110c5b1438f973e2d64196839b14d6002409f8a8b163a054c3d5886d096e0e3c137823710fe22dc2e189f711652e7e5ac832d073629ac004813f06ce2a2c58e81530f5612dc1c7826f0b4208dc45d893b8c662abc340858c90db01844b481528f5704fc1cd8a6b00120d9c3d5886d13260d6c1c7893b11c62b84423486d89262c74535832d10da264c02d84bd02a521b64368a8a963b0c94545c39b14d600241c78b9e90db29ac1b3813f065a090c4dc886d00aa0c940a5486d89260d9c09f886d02222a2c4c94a9998461e0a3d5ca6b06ce04fc1968a99173e08dc1218993064a016c54587ab02a52a661cd8a6b071e00223d5c7ab097226e23d5c5a9117619ce29187aa873719cc1cd824713820cb454c8b5902a52a66192839b865a0e6c54c44518a461142587c693008519ce09f867309621b843748969096e0d6c587887f116e1c3445d4b0f9186231c56f883e8ce70e6c33949b981d622b2339c673027e2c3c196899306ce016c2a4826f0d1e010a339cb0f072604fc535832d05ea26e4372899300b609941378243064a170c339814b148600c434a88ad808230344564b0f865a2c3c17a8bd8961f0e6c25c881b00c204fc1968e6b04ca0d9c2d085c5046e2c7458788ba963b230c463899b117d2c3e29187ab116d22b6071886d8f261db46d087828d0f0f4429886870935084645c80eb0fc104fe196824b13862a645ac886d0b42191c10c824b065a27341b38b0f045608443168bff0d2221b42d08647138604fc1ad88ad184a32045df8b1d138932064e788e497ff0d6c4568ccd1176273e36389cf0d462ffa587c24b065a27341b383270222264c0fa808510da168432389c3027e0d6c5878c81006e00cc117887302aa116465b862d0caa105c23d84b7116e)) (q (ReplayFast.packedGroup 6 0xcb40f28d0f0106016c17b83f71822314c1cd43f785ee04ec687813d1012122c09d8d0f010622fc40483f7118626b402d832d12910fde02d88810012215c19683f68917016c0418881027a22fc0048857065a00741fb88c3135a09bc10c8437827a22fc09d800910ae049c2008b5b080b29d418643f7996a042c0fb8155096e22ba17bc3db0c91079609d8d0f03ca230c030813d117e0cb417b824b04da0ba45c6880885ef01840408405097222ba0f2c13b065a343c51d894502870204125413d8276050c41f813d00c2191c04081e511860bdc4a28d0e85ef04ec03086470102272419685c507ee343c1bb808305ee280c2c086ce83cb04ec19680610b8a246c13781e51a1e0ba440441e58012239c42b413d828620fc09d832d027a090c1168c0318be355457688091186272c0f2413d87b6234c09d86c10012215c09e839b82fe1e4a1b7cd3d1c9104f609d813d1a1d0d8e1968b2a827b0f6c469832d027a1fac69e8d6f046601540048857065a292c17b82e90116239c404420388021faa0a1c371027502de5f180b7189104f609d80090802215a09dc13b117e1a4c457413b827a04ec3f5800910ae231c093857102f60a5441f82030286202214ac2fd0d46224c36482b30335080e0748203130e0d2415c81150f26069c03988a9045e32ac14e8c9514e104f609d87eb0012215c46381270ae205ec074832d096e224c41f8203130e04f40a0814310120d2415c879300e608bc6da82950079050e6038cee8277002442b88c7115e04ec45f872107b6234c0a184b7184e079634788c48277002442b88c7115e049c09d84b7184e23b4462413b8012215c09d88fd011504ee45781e501a604ec1cd41e58012215c0f281430f410796004885700c20f6c0a188ca8277080c08a800910ae0cb422180e9027604e443c87eb06e220241b1889503c90d8e004814310ad080e0048857065a0dc41b6836f0126016c38a8153096e35fc196836d01d235bc1b14143918e114441f88af065a080c08880e3021e054405681428407231c228883f115e0cb421b811504061e4c221805502aa1c5452f420388a220fc43c8809070a080c0dc848b01a60c3c18a868506020884625888e89170cb40aa836d00b6024a228c385161a05dc4884437865a0e140dc8153029e016c069891112da20fa200c04108022c2c25889be88033624360817f061e034c457830d04322c2c601832d096e2fdc60184b70802022c004832d02aa06e40fb838b012604fc6204401865a26b419b879300aa09940aa824718f90e6e488883e86f70ad46b3436386de024a0c1c69311b105fe0548127017604440bf8d0f06c6060c0a1884b1222241c1bd80250fee0e6c4638af1071d0e6e19689cd048e03821bdc1110176002418b80dd11762ebc06888c7071e08146b381af05520dea1c7c53113ee15bc378436382fe343c0c1817f1a1e04441b1884b0287050c068436382fe343c542831391b20b6e34988ba83cb239c045417f80b60444196817f0e2a052c0c1c0e3117505fe02d837102d2034c0718911107905a60888d80815302a4004884f02220cb443f80e302d22234687805b1ad105a6071811101a2055c3608b0d106e043c38a814382d2297a054c0a910fd04fe16d8d5e8153050c4468c03027e22240ac80a9043205fc3b6822d0456221461d880082ff0074119822f110a060c40040a982862234004884f027e0564196817f04861db4687888901d607941e1803d1a1a01ac05487e31002055416889e9096d07964448043110a314c247880082ff04fc1968b0f04d5050e09f888902b20cb4360887f175e22040a1876d00aa03ac56f883702fe1c5460f8237048e19cc64e417f8296055407c8451096d050e004884f15be20dc43c88e7100104fe004884f024e196409f892f028605fc3b68337111a0c4c0f243379c9a0bdc6874313980e200417588791c9a20dc446825d85fa1b0a0bfc1430012213c32c813f125e170c0ac832d024e007402a817f111a05ec075818310020bac132824711da222c3c787e300e6291c01e848b02a9060e1118b5b123237440c189a882ff0024427832d00aa05fc40082eb04ca21fc07583251ad105fe4848918828704fc32c892f043205fc3b6825d0286223212ec009109e08bc400812712ca0796476888a82ff0864101822b10022d6c4d48959004e10bc3a283010619050e484830c827f05641968337062605fc09f8143135a04540f28153096e21fa0a1c26f12ee0d8a09fc32d02b20cdc1898055027e1db4442824304ba2004175822b02850cde02d82f704de25dc13682190eda08dc119822f110a20042b389a9180e1784445805115550c4e004884f065a049c0bf8313022a07940a5814f027e12dc0bd8d0f11190c4e0bf8009109e0cb409389ad0126091c133826d18aa086409f876d110a08ac6878801111a05ec4b28959096e222c1d48ad882ff0024427815902fe22141968cdf04ba200414c876d048608ac133429980aa314212ec22316b6374418689a90f4a060e17f80c11b1d05fe004884f065a00ec3b68c47058e26b417189e9022a31ac3f1415980120cb42d085a90b5a1694444884f110a00ec09f81590eda311c16389ad022a05fc4ed814a82ff03ac43f41598b5a21fc2d685a5110a04442d085a9111204fc19680e301a2052c0d289ad04de) (ReplayFast.packedGroup 6 0xc1c52046a18d3a1fea221c6610886197a1c7c0a1164109761c78367102a0d6c12e87fa8ce7167c33e464b8dd2275a2c0c6e903e614045b74443814a1cf2200c5ef07ed0f3636f836903ce15821c7c38f079a1ee4200880d0b02200432588130ce6110a343c567172d168e2d1863e8ce738d471d876f0b661e3c4d08a3914fa17ec59d84ec8c971a444034581900e1604324c691102516061f08401101a0f343dc87fd062e228440885c70b020e0c163890f167211cc40a86478dba192a2c0ce351c761e1c60e83e1114216942b38437044e087c37a87330b02163431685a311f618fc1c589a114fa0b1c2f084730cf1168e15783828b03377411f452387a6123e2c5848f0b1d128637a858b0b1e1ccc247c2b5047d122e71a8d6705fe2f12221c37110290f361e6880d08031a4c40343fd865a166c1258c15183e1eb405743cd865a1ff41e6880100c20ff412585991aa50ff61e6880100c215c419681270ffa16941fe881502f610045b48437861a2f9c5cc82ff06021e946c7440180c20cb4607801d0926020411b824313361dec40885c713610ff61b8838e879b00742d9832d071e0c5c1fe86890d160bfc1808c830df2100412583cd064e307c62f8371043203e402d8895102a2e6424c88110a5228b2200c9f706f606ea1fec01d062e0c3c18680250432087c1e6856713ee0f440dd8d9106f50f36196838f0ffa092c60f805b0f390e3e40387fb05fa0f343dc801d09261a4440983fd101a1c8440083db11a60c3c1e8830d004a0e3a1fec40107fa2002200c7fb0d3a287447b89af0d5d0ff63fd869d065a0bf403084b9061e1abc06985ef17ee2044483821902b90e3e6c88de3071d0f3634883cc80e32c0c17e830f01aa036c4f187270d4e0e141c181cf0fda1bdc03843f78d2620321e6c7fb05fa204c34e83cd07fa1a4c1fb880c87fb20043fd869d05fa12d41fe880d061e1ac4069879087fb313c47b43f7861a087c18786b11042139426f8b1b0ead0f363fd869d05fa0c3c06c89070d26203450e89fe879714a43ac439b8a3a148c27f84b50dc611cc2ad43938b32258a1c8c6a10d910dbe1e88d9d0936296c3ae8101176d0cee25b8a50866f0324081875a866b264c1c98c30864b11dc45e42f78b8a2e2212dc4a909490956254849e835b06b426d42358a721582101c24b0b320ca41b28993129628a207bc5c701ed07de1758bd882ff14dc279856082a30f6c1ef413d83ee016c05c8155072206142b2413b8e721d5a08ec75d176d03de0308969174901c61558031866a1a1419d401d865a007403884b3006201045f04039861e034c6b44031803a01c407b832d13ca091c01880d304960464253851d096600e40bf8997061d03de00e811900e212b4196895d0f2e007408c8071095a038401c832d023a31ac07b81cd0fd1047600e832d048e2732038c071037203de1c2803880e3007408c832d02a6018402d89cd048e092c038809281c3007408c832d09622734123824b00d2253c049886d00e306dc02084a080d3016c0fb81528073002400e8039065a04644ae80690f3203ac42a40698012007401c80e310a900e6196811912ba002401c879913ca364c123824b09660104018403980120464196805518fe0542018c32d1b2612c408c80e101a204740d784d9163e0dc40b8401d82760cb400e824318060dc441f803112362bb2018c13d117e00c4034801d048616942b3836f10120ea410188c280630074121836f101204ec1968c5f027a22fc00488571872230c2d780f6803b01a409e88bf0276002442b832d00e2007460a8c03146209ac2d08aed118603dc196813b003a3054601806914622bb4461826b027a0954034832d0276007460a83a50072300c518826b04ca0ff40598154803b01a401883a5003a092c0388235027a096c45f42558cb2010a11ac13b1a1e020c0348031146204f445f824b0ace01c41d4832d02ba230c2d182038be615e2018c24b00e20a24034813d02760cb4005811106e20bdc687837900b6080c20a8171046a09541e5815d0062230a12ac0e301a108d609e800b00e205a6144823480e301a409e813b065a20240b48371182a343c41f805b05d2080c48d80708407002c1e48c0f079901c620b843d00e227ca0b4c80900d204ec1968a31074a05a455a898e82d3202409d8c0302d201a401c832d027e04f412582030fd6291c1b1815518a60ff40214203901204ec60181691186092c09e88bf0012215c0f2caf505aa34ec57a41698276002442b832d05d600fc5ec820305d60cb4132813f064a31aa034c13b065a07940b488c30b3e171c0348809066e0e6c12a822f182a1e4a1cdc13b066e04ec360800910ae0cb40bf840118061e4c3f5813f1a7a01cc0298362866f08ac19b4069865a07940b488c30b3e171c0348c1507ee0e6c3c943f782760cdc1b88219120e20fa1cdc1e5027a22fc0b488c30b3e171c00e825b844610da034c13b0d82002442b82470486096c12a88af088605fc20087930fd600f4034836282d304f41cd816900610e6e00481691012215c09e88bf03ca168412580f7908a18b407b416982d2092c1b7c13b065a30546018d0f18be2ad4608879282d319640f2813d00860184004885702760cb4687808318220dbc0b4879300d6014a1b7c443115d0bde1b7813a83cb04ec360800910ae))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3242c840978eea2d542998711012e0b3c0ea84631796029a08dc75d0dfa1b3c3c28771059e18fc27783b70ecd031e14485710bfa259472a8b1b0235019e36683ab0ace16cc1e889f70b16289415a852f0b6627dc2b383d10b160ad451286cd075a0eac03382cf018e08144d485eb0dfa1d5c28f87711136117a063c3d10b160ad4512807f11de051438886f5060a12142c8407f87a2162c15a848f1ace1cdc242807f0936068452d40678b6627dc2b383d10b160ad451286cd075a0eac36785eb0bae26a4148821d00ce359c2428591018e126a033c8ef0716075403346cf8eae0e1e44d83868d9b159c2d982230af91b0e34887c88d4312a46604649945e1abc0e4868504420c320f0c1e118ad17ce688847c82a3093432b81508aff0b4c4d2454381321f2a052c63307a61d3c2a1898b0cc2029422e881e8a87179c2fc8b4b16ca1d0a26bc8af0132208a139c69110aa0d4c139882300122dac54083670f921b9445d88b70b6a11845c68465061e0c3406d821b10421d2c1ad883d15f22bf43f682d30096319433285f91cd9119617e82f786b620f2139c2730dca22dc5c6880484e70f84139832f08ca141c261868f11660bdc542883c85ef119427d850f10d2141c139832f0f920bec1f082230b660bdc2bd868109ad0bde2f988b717820d8417b80411176127c04c88ae89af088c18880d5105616cc2a1856b0afa0eac26b454384460c4406a882b0b66172c2a18901108217fc2bf454384460c4406a882b0816135e2e583611176134e43886c888cb0d4c35f868f0bc2114e50588b284e7021c41e868f09ad031635182fb15760ce413986c915fa0c3406284d304421bda0a3c6a3028d10d62328664880314040f980ed031a32840af83f786ba024a17bc35f06c21512017c02f100d09761248a18834707040d141058cb225045da402f8c9200bc12e87f905f60c3410c810510220fdc35a85e10bde0bdc40643f784ba1fe4082881117160bec187830d004a00bc1f085430ffa1a4c40689c510de174c10f869b0fb210b4480843501aa1ee2082c6930cb209743fc82fb061a0864187802f07ee20542a187fd101a2c6c4a085c71cd61ee406c80d50fb22f941b086cf0d42200a017c3f7102a09743fc82fb10021a44409810510221b0c01787b9061e036422987d8820b1a44409810509ba100435a41059002041412e87f910021a444098905005e1ee406a8b8b05f60c345d58693101a087c42085d28d97087c34d88408d8713742a187fd07ee20543488a8d10250fde32483f704ba1fe4320c2fb0bab1a5c4d085e90bf60c3451c8b430ae638bc3a145d38bde16bc5e845b18082127a2c8c5d50ba5149e478823d11e5068e07f819d0a4e068a2b6c00b02e5150e12e8afb0ff110f637386be886b0cbc0f580e9086a053c07c825d10d61fe221ac4b9096e12b4400802f09ba1434409825d0ff2202404c8a8d1029109634e8a1c8847197c157873c822f384c35685fb0ead04163488813005e1ee4349880d0b66041440885ef163627145cc8e350d021a6c10f88410b61041612e87f905f61a44409802f0f721a4c40685b30cb204142fd85e9105638d418684230ae61ffc352868d09921ac2082c813101a1ee408286af0d6a10b45d04105902609743fc8b1b0d5e1ad46e6869b0eb100be349825d0ff2045c40885b50d22204c36183e1005e0f6c404880d0bde041421284b709220ea42d886890d0210d4316865f08b21b1c40a85bb194615743668564886b12dc12e87f907be092448a442584ba1fe40178809022e20442da869110261b0c08285ef0b6a118432f851b055e1902082c56713ee0f442d8823b0ada0ea41d6849114ba12dc24d8a25020a21020d8c6cb0ac9045e348812704ba1fe44098693101a0bec482830d004a087c08b8a1d183a1a6c38a80251912035c396411784ba1fe4017880910261a4c40682fb0b660c3408b8815043e241401280d307c20f6c09384b709220ea422989390fb20f4406b8a1f1a61045e10f85b30d2e268460e8573142d00be34984ad07c2045c34888130d8612441e4802f03621d1421281eb13821f641b48c27102910961978154836312b440685b30d22204c3618491075209743fc86ef08b20f9c1e78df30949045e25681170d86124208bc425082a0f8440685b30d22204c256849307522df421e84350d861bbc38f854310221d140d884a3093e045c02089890cf6164433f45438b661c2c2f785b108c2137c59b856707ce1d0c3a783d68363204c3a28543102a151461381e30362062c3ec45438a860da445880928e8b09743b687f88e3f09743fc84ad101a1a44361871f0e8a14743ad86df0edb2bec3fe475b902620442b1870b0bde2dc427488ff03721f643fd834503251d1612e87f91be6128a38fc813102a1a5c50e46ef8dde15740f6878f0fb11bbe28e853b14462052361c25d148a1fe2229c80104ba1fe417d830d0d8600940ba88070dde114c38accd70e35114e012825d0d52035422986f10ffa28741b086a08ddf087c1fb46c3804a05d412e87f9100e1b0c367880100822544435820501f202f412d871b17622022367c6dd0a021aa412e858116021ff422987b88d871b7401282190cb209743fc86a912a221ac11b8205017a1c6c09384531282167c133878d06611a9e13b89068d4b1a6434d8742860f) (ReplayFast.packedGroup 6 0x1fcc06c87d303f20cbc1ea893b00aa050447084b71162211c4bc88e312c205e4586414183f212dc27f86e70361021e4238303061d006e0f183af02821f4c0a488e3003605d43a28087108e0bf43b0830d061e2eac51c80d309ba0674199882d13661d6a0cec2fd061e035406d8b0d033a2d4437b476180361d140438847070205d40f98401005e250459f4745916e052435485490a0207cc3a280d30ec2211c1ad8c61105a324c01747618e8a034c0a486a90a9207cc45b850111c605d4200802f069e06343afc15716191d6e017834f032601b44c947459b660d6c38a4149829222da392c237113905260f18a890d22052447044018d3a23fc35885ed0c02330c2668758829305240a087d306670bf43a2414986661004017834f06ce25e46ec806d061e034c0a444018116220c42f401b916e1c940a087d303c60ca4416838106662a9434888e108020bec00d8c99005d006e1c0834506662a9400d8d83159510061a283811c2a00bc200874b85f60c345d5830f0436035441089310c91006e15c8e1500351c96348872484c309841dc47258e4a034c0f183291b651c960f1884711c20ca441682fb02821f4c392802f0e8b0c3448889550436088444c472583c60ca441681410fa605d41a787250a0207cc0c9818d1b6a01d44948cbb118612a4248869307520f2446a85bf13fe2562392c1e305121a74194882d05f605043e9830d061e1ac45d580d509ca23fc3ff8c1d18d11c7e51f89a08283050419781e28e2b244442341418282034c045885f001236ca0a0c08b10be07ac0a088e106a61c5437385071cb606340d7894a8e2b022c42f8009105a1c540a088e106a61c2c4718099118612b445b41418116217c004882d03d61c54354871f005e25041a78bd7168e050402d88b712f2152419d471f8116217c004882d05f61c5409381751b6622dc25c84ad12320c3444483db11862354110821b0e360c1c6c8823707a21eba38ac715029e03e4435882d0012078a38ac1eb03c7022c42f408d865e02340f189bc84f309e4017470b8db60b4237ec26504ce018402146ef856a254214ec29d005d1b3e08983d900c216641c989b112ad1b3600e88188cb71a7c59246178106254a04bc10306a2155406387770eea139419b80968baf12a429d84a282a71edc08187ea8197054c065815486a32d7c2a942d7860e1c6a052c5670c662de4478810b07a602943a8874f0e8228b432f866108ce0b5a177c62306a21b941778a9315a9169e22887be8b23111c5aa857d87060b3437f453388ea130221ac2d308690cd619a82028a5f182432285df16660af429e8093135a2e6a155c2ab11e9019e2d28067044610da295c3d107890bc6178802e8a43165c3d1445188a235f228fc6090a37186422244518d2e33ec22843878a221a5c405838715c9114647687d50d2e1444228819b0d91144634b8c4b1671114647687d508a226843e489af1b29114647687d512ca14443e7429588a20a52288c6930f910ac630b802e80632544158803089a3134433244198bde16bc230841909a30abc32f42318b8a08c473544cf81da03943c444cb88e6232224ec019001e005c1d34495846200ba243c67d11f211f444e80850162120e4bb825088d7104c20e851088c7118c2818cd288c72c5c2838ac2883316d428d40a387060b3c5e188ab0e322ea449884190ead026e051809a88bf2eac5a9852f09ca2bfa206c4dd17290f8e26f865b1ca90eb62728b22813b11843ae87670e9a0f5c4ce83eb013a008c1d68100876f2a3c01743b1934600ba024c3d114122ecc081823b047a01221d6c5ef0a350d56177802e825f0d540974343868600ba097c60b025d0b46197872505a10e46519828305760ee218cc351005d0c1645387f50d3a27143f742d197f60e8a148cc4f1aad0a3e62787f6843b0d9c506420d81ca1e0a0a2c0d916b5046e1a183511091040658483b081fb012c1f580a3026901fe03385670b660b441648101044a087414785790ace16cc4fb83d1075601fc07e83eb124a046c23581a11a721d8207ec5b30ace27dc03f83d10b1603f408d81450b220c6424d41458d16125418e411b87a2296c24e84850df2041c37f40fd87560f443f280fd14b2296a07ec7090df2013407e849a820308340a283ad07560b2416883d10ace16cc2c589a907d617ac148804d02022a0c2d1878b0f0a14ac08d410187a2296c24e848302021d9a148c5eb07561c1c384811b14b2120c52d420d8ace16cc2be414580ce0b441d5846b0ebe1d8c3b082c907a2159c2d9858b135224942f5811b0c7e14ac1c8411b8bd617fc3ae40679616019a04bc5910eb9019e5a98067014e0e2c5aa82cf0e21019e2d986cd0ace025c2c583e30b1a019c1d683ab0236051439b82910d1a083418086f4818f031c2aa42918522121c0618b5a828b16cc2b386cd0756019c04b858b07c6046c2c683ad028a1a34148875d0bd6169a08dc76502361d7434c869f09de15542a781c3113631e2148c4cf0992153a0a2c20d060a08fa08dc4d10996153a085c52116c9025e0858097081a0e140e181d512161e2a063c4c70aa5029e0e181d50e21025e08586cd0756031c08d85eb021616cc2b386cd0756031c08d863900ce0eb44d4821d012e1d942778b5518da1bd431c87190dfe1df439a85330a9e0f8c24783051a72)) (q (ReplayFast.packedGroup 6 0xd6c3ed81530fee204c24d8ab70d2e1b1c3778a6f10f61fba3cec81314de1fbc0a987f70eaf0bf42ea44bb86b61f6a0a9c15314de1fbc25d87dd1026175e483869d0d5e2d0c35244bb86c20b620a9c2d90fd212ec3ed836106d225e43ee81e706060c7407c87410bae054a3a0c4b7065e349225dc36705b1126e16c836114461fda1e5ce3509760522185c5fd11fd095e40282570f390b6653787ef07961f7c4078813183a0c2c5d58c9f0eae1d0424d89910d6a0c342f782d8893729bc3f7878f0f6e327c5d586a50796169426e849b0d5628743facb43086d126e53787ef183a1fd41e585670b4a1fa42bd883b0af21abc5f283a916321a0c05e849107c212b424d87ea861729bc3f78813183a203c1e585670b4a0c2c40f85790d6a10b43ac481f901e204c1858a6f0fde1f7c60e83cb0bde17ec3ac875714721d0416c80c086171fd453787ef0796159c2d287e90d361ac426e84c709921a341858959086e0ea452d849109521faa409c97b0fd1203e3f480d312f61fd63ef8a6f0fde0f2c18783150d0a27141c8478193421a5c3638a23098e2cc224dcd4b093508a6114800501bd047608e849a885336743ac842919e907660ec8de70dfd10663f486910d261fd460387ee87971fa420c8a6f0fde1a443fa8c1d061a28046d4868513221f6c3f986af08621e042d085b30fc624ac125880f0fee0ee43f5862d0d8a2cf41e54781861a264426e8da90fe60c540698a010fb61a143f4843717ce0f8450e83a9092212a4393c3db119510663ef87e90d221a4c3fa87ef153e089c3ed84190fe624ac59c87f6883317bc4e28c1d0ba61ad434d842d0eb21d7458c8419014f029c1c24295852a134e351872684630b9c11844cb8b3201841c9811312ad0b7611b837c851f0bac4eb411d8342047213ac6e909950836302840f0f01082610488a30de10716485874310ea134a0a1c313028607140e387f703a6218c50688e51c6a301c352820117ca09d20e2c2db11b22834472814303720a3c43181c505ba1fdc45d88f71096301c3b082b903621fe4106428f851e20c417d82db02860c740948812851f283447282db11b22d8419a835b111a212c6808333051d206e17a832915cd20562b285610a6a130216ec1c512de22ea0e4c5b705b9050e0a18a0d11ca22ec3c78182829319245e181c90292200a0a1c14311751e962378dfc8287060c0a1888d0ae20e1443186e9102a1a4447287a50fee14040f983330402212c17e869d15611e9606c87a4902b340450348138dd2241448887a51062212c3fb834516c1204637484a909e214d42af81e7093e160602086508287049c1f084730d2623642e38143092629b42d285671c6a10dc10c821f044e088c37a82eb0e9a1ccc1e9858b0b1e123c3168237062e19f413386e90661050e34988d9096a11cc0a180d90fee16041c28862828724144188315026e0864111804705d6101c0a182688f4b2364482829116b620c419488068f1f38d471d86a48e7f0e0417d8dd9149e01ba352c851193e1a92083c10706391a1e00e88248907120c13645a39032205c1a1806e85b316942b382d88723089c2b385a510ea1cfc16cc383070a2fc405082d88183169460e8567180e28044ac8315061a1e9417f80c110ea1e3c3c3871b0b461a1c245858c81df0064077427f84fe177a077c017001e03bc3e042ef90ce1ffa017c2ef005d08c6118802e825f04bc0174299853200ba144c289072104f6144813c8237046c017413f827e00ba0fbc1f7005d2036549802e90170a246124201840200ba292c525005d0b7e16f802e90132e040174807968a00ba402cb07005d20065ea802e8fff2bdc01747fd97ea00ba176c2ed005d05be0b7802e834f069c017444b889600ba079c28901e5193e327802e8e771cec01747b18f6200ba3dac7b5005d1fee44f802e8ff336d401747e594d200ba3ecc9eb005d18ae315802e8f73295401747ab85122ae23d0cc11005d1e76551802e8f232a6c017405380a600ba3c6cd2f005d1e2e6c1802e8f0b221c017477d991a00ba3bdcad3005d1dd6655802e8ee32a84017476f9aaa00ba1dfc3bf005d0ae615c802e805700ac017476d992e00ba3b2cc3d005d1d8e65c802e8ec33244017475b956a00ba0b6c28902d91d16556802e8e2b314c01746f7909a00ba314cad5005d188e43c802e8c43288401742a5854a00ba30ec973005d186e49f802e8c230a244a4406d80da00ba035c06b005d09ee13d802e85270a4c017407b851201ea140c281005d09fe13f802e85370a6c017460f8c2200ba305c60f005d1806144862880e701cc017427d84fa00ba173c2e7005d01e61448078850b0a24142428385120a0a109c213005d0a86150802e85470a8c017407580ea00ba27fc621005d0ebe311802e853f0a7c01742a7854e00ba1acc28906b10d5e305802e869f1874017434b8c3600ba1a4c34b005d08be117802e845708ac01742e985d200ba175c2eb005d0cce1a7802e83630d24017419d85120d5a045c4fb10cd021e3968a4c80370ebc045885f010e006c1b088e2829318040e486a48037006c3e9808b10be002441682fb0baa32fa00dc0870116217c00d87f301b20d6c6d94141985a254a043c847010e006c3f98a15075d021e043882d03c600243e9801b0fe6036438a408783c622dc04380d30036) (ReplayFast.packedGroup 6 0x18a420a835303e61afc0b084730ac2136403c818d031e03cc5b08a7882c31b8c1e084f3011607cc0d586910c5210540bf881508f201e426c816702c205944c98c6706fe04842c084a68357022c0fc81ab06a60cbc0fe41ab8356054a11ac539124507f604583c109e61b8c35f83a3131219c411a41ab8dc60f04279808b0c5236c411187f1034b241c5c9407986a6063c31e807882fb278c0a9408b8d22022c37183c10d1e05fc070885502f6042441189e31976054c4578535134d022e37183c10d1e05fc070817d03561a444598d3702f6042409384c113c606940a9834b069a32d404541ab8d2205fc07086e30d1e140c28f86e3078213cc34781fd0bc21614239855b0356054c4f1885483fb1b8c1e084f30d1e141c35f41ab878214e40bf86e30d1e22cc0be81ab0b0a11cc32481e1183216842d288cc834b1b8c1e084f30d1e1a4414786be82fb0f0429a817d0d86046425884a282fb0f04279817f0dc61a3c0d2877b02fa12a4257417d878213cc29a84db0dc6157c2ad849f03c205f423980410b7a093c35f866f0771069609383c109e614d426d86e30b0e157c0d281fc8b0f05fc07086e30d1e1a4425785038696140a257c4af01c2161c2f0850283fb157c05a81fc8b0f12a42c2c8b30446399443f456988e619f20d5c2eb0dc60f0427981ab0b0a15a435f45858dc61a3c34888b30a3e2154084834d0fad15a633885610a7226b228fc69102fe0384347817b10a906ae1e084f3135a06940d584da8783147c34883c08a5f167c33f43ef88de0fbc24643c18dc60f040bf80e10d1e140a147c6e3051e141e0bf80e111661b8c42a87d102f60d345ad81270b0d140e42a87d102f6278c0a986eb1865111665184b113790f061e0844502a6140c1a385070a371b0c34782908a0f0f0400486911046140c18c86910d1e1f6a281c6e30d1e11140a9869105ea2f045b584630d86208c4598c2905f60a445a7814088c707e453344458dc6141c1a98cac879b15a42f5857a8783111428d846f0dc605fc17a867f0cf616142cf417f8cb214bc309817f0bc20d2c1e08537159e140c60c43c188c6184c1e083cc8a07186432c8acf0b6616943a98cda88c714bc195417f8fc6184c23181f90a5e1b8c0bf87dd0a060024168801115c60c6460b8d168fbb1b8c30983cd0a7a2624369867a88c7184c34886e30fc61f740f38463079a1f7c29e89890c95118e36187e30dc6184c3ee81e702fe14bc354850308c6004468b8c4f06c22e4a3f1c3c10c251f7e1e685650a7613023eec2e5152d1f5e0a281528c2714bc37186130d221f4461a83710d1e1afc41188b3182e0d22309c6e30c260d2c3eb83710d22208c3edcc1711651f5e34887d08a5f1b8c29747d1821221523cec1a7045e0a723c5c22f0f190bbe3c582ee8c8f11cc3234783986e0382265c4b300c2171c3cf83d9099626ec48147618ace232a2e8cab71ada2dc2003c5d1000d07b60f681528e830ccc1d1472180b6032c64346cb85ce0c641d146498aca323c047463580aa0e9a311c4dd09d21244189c0e902a5050e19981528277066443540e1941a04ec3eb814311c60c4c07082fb11ca22842f785d30d5e36a4187802907561a6c34c821f01aa2402310c6350265060e0e8809f026d04ee50688e5030604ec0f681530fa20c4a09dc183027612dc45d413b8c4204ec4314621865e038448280d31be6053a244c2b902a50ff625984ca85b7254c100c05b168d060e45d8a0706261f440a988bb01d204ec431832f03d60f5444684250b66212c60d820082772bec070c8bb01c204ec43181831616054a0c1c18305b61f5c07480e1141a239441883fd111a0cb42128c071096188c4c381b112da1e0c0f4806d0c423424244805287fb20c416d87d7065a283447280e100c21c8460788d90fa2054c7028c0701d2212c40086230f050b6e09d8863121e038209dca0d11ca038441880090fae050c00d854917be2eac0a989b51c6a0ccc2fb864881c3283447280e10fae050c00d813b111a38d45c582db11b236a42e986cb138904ee47280e10fae050c00d83e111420c4a070c8e510620cb4070813b11b21f440a981ed14a603a445d413b81c21e7441840e18e8220c407088e5111a0c3c51b86850d120bfc17e84dd0d5e212c218876111b20ff40ac83d112ea123c6ce813a8ec31f445ad8153117607b407487608e832394069874110960b6c46c87d1180e054c0f687610a0222ea3dbc50102a51d06472874106251e76070849312d2018464d89c88e831f4447b44bb994605540a7805b1625106606c8152860b07cc0a942d98faa23146e18848847316842d285af003611e4044867c82a7054c3f98a6f0fde0b643f483050fba08e43db8009065e1f6c4538c1705da0a361b08953073a21ac2a480f90e8108e60a987f305b229bc18287dd0fde08e441582fb097508e60a987f305b229bc18287dd0fd20d841ad82390fee1f6c14687eb09521d5434b897a8473054c3f9841905b229bc18287dd0fde16bc1c087e906c20d6c4a987f70fb6025414681a30cb6242c17d814112a221ac3f580f901f616fc3f18461093617c43b3823912010276318809c8c6f1bbc50d449b8c6e1cf4332415382a61fdc409879d0fba0b643f4835b12a6126c3ed851d051a1fac3ef86e9095207ec5d147df8f3a1f7416c8953012a))) (q (q (ReplayFast.packedGroup 6 0xb3c0df40c191ce2352038c9e302a6074c13c807111ae243c71a80c110861a7417e8b031222241c4b088ff01b61bc42188207067a1334276815b0e521dca060c0130a0206c415c84cf05de0a643c44071921e03040e9827913c6054c009850100e221240d882b9052607943ff87e105331fe41b981e080e3241c10f807083a7038426989e302a6004c0e980c1121e140413c884903620ae40f282ef05321f820e9c0e113c6054c00982d503a6224c1c58843058e06c413c82b911ae133c4d082ef0bc21dd43c442d593c6054c009850107ea210c0d882b9099e0bbc3c4829980e61fe43c581e085270ae43dc80e501da107213cc691002508e636c80e083cb03b407287e082f7037406b890082230cfc3ce40b783b22122041c083034e01ac11782a680cf0dcc07040138026318a01cc5950541004e00987c9121e019a009c067065a0e040f287d102f6038401c8d0f002602dc3cb81111616054c6a38d6e816f343c02d832d048608b4576868f0ac5004e01c801300ce05ec0708d0f065a0ddc00e8493010202dc58584bd02a6291c685410997be1f22033c17b01c20424033417d8362054a033c17b01c20e0441e87d10dba1b6400d82391171004e01c817b01c205f400d8013011209e4033883c84f300e434788b902f603840be8653003505f601c868f117205f441e823985fa27b20f2c17b03b30dc4070417d82f60384084cafb06e2208a033c37108360ee201cc06710461f6c01c40678212006c0bd80e1125622cc01c80670212006c01c88b300f2301c45c410991662e3401c403d880a0c5201cc8b302121f240bd80e102fa00e401e801b18c60bac2b3832d003a07643cb8055045e09940fb82370a6221fa01ec8b302121f240be803902f6038432c8afb1046076401e81e502a50766196822b0486393462f81a6807b0cb43cb8d4700aa08bc039813f007a0d8c52382e90e2a21cc1fc80428073318c0bd80e1065a0dc40888d0f107a016c17e8038839f02f4190417d82121f240bd80e102fa318a0d7c2eb0b3e0a620bec32d0496343c60a808300b61d6c3d08796821322cc0bd80e102fa22e40d7865900f21b5c1a581d302120d244c186bf012a13742a8851d0daa2f3c31683710b4a159c2c68389104608f455b88f4835f22e40bd80e1003606bc1a4890f0db2260c47e81530dd608e43b281f100da28d443441af917205ec07083810fa2243c36c417d818222ca0bdc17d035e22cc060817a835f06bc67e817c835f07640d7890f039d0766288817c839f05f42b881cf03b21a5c3c086b083b306bc0dfc38513c606fc0ec41cf835e073c1c241af98c611440d7857102fa1a5c35883830f0205f434b86af0d6210c428885ed059e00745418a22835f05f434b86af15f61444411838302fa17d42f2869705aa19743628a83003905f60be88b904f201e400d8c85171a22ca0bec17d117209e403c801b035e0e0a13cc8b90d1e243c0bd4239875e31d20bec17d190a05ea0d7c8b9047220f4642817b116613ec13c82c7035e0d243ec88690f72034c56d8e3517ca0c5213cc34902f60864115822f0f4e2acc0a98163068209e414981e1031d06be30782810ee208ac0d744fb990a05ec1638239107a22e419586eb0ee203645c8441989ba15520d7c349068206bc47e81a702a61dd40b187a687230a042ef42399172134c476412f8dba0382060c78f01820c3c11c841881833074603812707021a144c889c50d5e078c2f085fb07220c5406c8759098a131c51180e101821b740448cdf0cf611bc077812f0f6a37621c8c6850d5e264417f8c1d180e38d4113872d098e0e4451180e087231a1435785e1070227140f18c070dba0e443fe4239983a301c71a817511ee0e04186882b09f61a0434b869b01c2140c35a8759085a15e42e985b30b4a078c66f86dd0c8e08e46fc883712da2072281c21f0e5913ee60e86b10d5e17ec2b98e2f0eb113e629d80e087eb0a54070433b8d3a210a080c4b90d9d03a6004882901d20cbc08081531166309c48280d31be60cea168c2f50dd2118a080c0e90d2e0024414810111aa0bd45eb86e9013222fc45984ad0ea904060f586a9001220a432c89a10bee0fd40d588b3051a210a074c00910520bec19780e10e160b4446b86df0dc2235427c81eb116603a41ea888519e624141868bab004a2e2c5d3810113fa011c5a344f985a21b8438588d702a60d84257ca15108509ce06c827302a50fd619782e70e81022e34b86e908f207ec58a85610d8e13743168a950bc2022a1f2c5f30ce90f0655e814c8327064c0a9434d8dca0d2c19a89528667054c199818c866b11dc69442f98c1a1cac47042e1918a0264417428f89f6054a127cb31134107f634b8b3c83cf13e40a941ab85f61a9c488417f932620720b0c56f1b19022e23c82f90cf501e6045816112a601e20b0c69102c206ac0f384c1011605fc371808308f207ec32441f38b7a19da03cc1ab00f207ca0f3c07902a606ac361808b0d1e079c23c8953052107ce28d815283cf079c3718161078213cc34881ab102a06e429a807902a61b0c2cf80d9026203e41fa41e781161b8c0b083c109e61a440d5881503ce14d426d88cf00820b841f2416182c2022c0bf833516c1058634881ab0d8601e40a980d9157d03ce4578103104501e60bf81ab07821b8c279808b0d22) (ReplayFast.packedGroup 6 0x624236869110d21074122837c82d3005c0b58916802b03c407a801502d239aa0c4c1890d7600d20c4c6e5042d05d601a802f0b2e1b9435e818902ea085a0c4c2e503e505d622c8079005e05d427b84530a1200d426e8319068e0624141829319d60e6c2a7418982ea13dc2848bc1003105d6017818900f2165c01a835307b205d425981a980421f220baca57087605d20c4c02f17f2135c03c4035831200bc01a83d90d2201e419484d6831300bc2cb86e503120cd44a982f50cee0e8c2de81a913260dfa0c4c035005e1b9417a83a30352165c10a867d07e60b240c442158b7a164c5158092831311dc338895f012500d601a832f005e165c0ff85bd006a27043728ca6806b00bc2cb81ff0b7a0df437282f5006a0964129895f140500d63488079005e165c3478189082a07fc10a8669051212fc46582f50b7a18b426283e10cb2100c621803500162dd4253851d0a82024c04a80b903721b142a987e70d3e11a210ac1890dca01e41ef86bf042e137422c82150aa90a261ff8c2b080d08560e386c2831300bc2cb86e5042a0ff40c488df0825062610a802f0b2e1b94219859319a212743048293066a06244a9828906a910ce10a83fd005e165c3728795082710cc00b4215805e1b942cb84d3042a1e5420942158b2e08542c9829319a20062269c02f0b2e07fc01786e50b6e104e219801887fb00bc372859707fa104c3ca84d28827165c372841308ee11b400785b70c120a4c4a9867705760a0c1aa44138b2e1b9443b8413001d134e007843388da104e30c821687fb00bc20f83a7074a104c21985210b7a232c4a283fd01262dd462e4433886601e2229c5bf09da27ba219cceb0132232c571402f8d2200ba032c5ff09ce01941d5843286830bd41a4402f8d1e21fc01785e108a60d2a142c911108509ae210816702da254c1a081ef050a2bcc0c6402f805e1054372868f07be134c13588b289a71b9418c835509a630a4197865113820e8a269c355063201e4372821708fa02ac5c882a687bf0d4c14786be86930cbc0f583a2805f2f0401742178b3e2762017c6e50d1e21a44598bbb042e00bc135c079182e0084411824380121b0a017c02f06920d54693852e842f0d4c28186be8273165c708411587561d9a01dc32d1a0e090c01d8115064d00ee6838243065a2e3c01d884f00c209ac2e3856f10bd00ee6838243062e1b342498b8f07c20f6c09c803b07be085c4658c210bba134a09ccd0704860cb45c7895d03b204e44198aed10be272c67c456f971e1a4c5978c5910b500ee18b86cd1b421c3442f8079007621844b2885a822b045409c87a08aa3090c25c80610ede09940598bfc8a93022449e40ad895213e4251408792a208dc18b837501261a444308c07015a20e44828ba9183a089c10f80d7010d02b6036854703d2064405980ad06622e3c132454780da054a11ec51d01f21eca013c06d0325007e013801f05f1076e11e81da8a8b0c4c3db84908a7f18bc32f44a5894a13b60da84ec8a7b058c209427d84fa1e6229dc1630ef9039e0b3818c80af015c07381548a1f190c43544758366128a11ac1e90125057e02f847500da02e202cc17d00b20d0415e815f0dee01d4282850f02a5057e27a84db046a33640ad405982fa057c0b18167034e05bc3cc805900e61e2c04981f108ea02e229cc075054d14de2d98ba90a6e1a046418c1d180e20e45f4821f010d14de60e8ba90d621abc2758743168620e2295c62d01c1147e0f884f50ac1146e4fc88568a2b26b45e442df86ae0b7a289c59f03fd0fd61fa869310b6038431683bd01122b342b38769096a12a442781bb10ad0fd6349885b09e2056c1fa80e1096a12a43168089109e14ac42b43f581c202d42af83f518e5144625a8d01109d143e0f889708a1b04bc044867482eb05d4289435982ea0d6207ac17501e9063e0ba851480f705d403d407782ea01da0b8c17502e103c60ba80f082a7063c0a9418b8316054a0c8c19102a506360c6815283e307c40a945058a0a054a27ac4f502a507760ee815283bf077c0a9406d80da054a0c2c18502a501ce039815281cf039c0a940ed81da054a0c3c18702a507be0f7815283d307a40a941eb83d6054a285c50d02a50d161a2815286a70d4c0a940e581ca054a03ac07502a5141e28581528a07143c0a9416782ce054a0c0c18102a5057e0af815282cb05940a9416382c6054a280c6c10a9113ee36086ec86ff1b041bf44ed8d821512022c6c10089134e3608654899f1b042a340e18daa038225ec53d01c112ee37080e088a316e4070437586ea03821b5c36b01c10da61b480e086ef0ddc070437986f2038220dc53f01c110162dd80e086c30d84070436786ce03821fcc6d101c10fd632680e0877b19140704089811203821c5c6d301c10e2636f80e086e71b6c07043718ace20ea1b1c4cd13010b3e20b880c84af08ac12b407f859e01fa17cc5b513f90bbe19684ba8047008c3a3402f882e00ba01dc5c300750b5617a864a80bb25a402e42c98b3e219215cc3430fc901ae175879080a701ac02942998ae20be2149c609178d08ce11983bc84530c6469641e5802621520f0c86100f2006a0e9c6630cc211842fb888a837f0bf40388591061e0c3438e8731004a08a20d8c1e102a501c6009869300e1056e29b80e080e3243c03883830592)) (q (ReplayFast.packedGroup 6 0x111c2938b5504b100c6417888b1b9a1f5412a8849120e00c4542811a80630bec187801f17d2096c0de81cb02ee00c42a58a870de1096e2308191018e23ac08d821f17ca2404516853e84b3152c08d4255905e1964197811b18b20bb414688b884a700243ea8c4f06b621220cfc00d170a0adc62341918b5e046e46b86931171023612e89c08097235c01e804b086e218403f886104460b9c10f821911160c3c06988b9011a1f5406c882104521d4408d8329105e09dc424819f01322314255824d053a0a043e381910922059c524424d80da254a0cfc2290f6e0c140c9818d091201cc0b187e08237088c114830f1172034c173819f04221edc182819300da046a108c22305ce086444585010b8e099c11b821106ca25444174211846e222c501815d049220bc2b3858f01320f4a0cfc229074607bc08dc9530a2e2122046c88b10c239ac004832f00c22f642cc882f1276238404c80a4809700f4430807f00960c3203fc2fd05f621241ad882e8097012c046849311ae089c1f088b900fe1f5471a821f0e021d441eb8223007a218418780d301b208a40868a09023621241ad882f03461fb44a8831d12160ad409586c707d21a7c420411b8566067c3f6408d917201fc3ea88d7007a21844628cbb105e0d6c42482fd061e0c34542851680ff235c01e886100120cbc41782fb120a246418680d304ee212408d82ed011a231404c82d10519012e45c88d7007a218403f882f05f6241448c830d01a609dc424804b02361f5410888c5011b12b4458808d07ed08464fa809905a22382025c8d705f60c3410f8567190622e471a8be50df6012c087c9f9118904363db84a9060a02866d181928097124c17d856719060f84020891f063a012c07c825b121631941d5871280ff235c2b38c83007a218418b80090faa38d403f835b10920a4454282fd0566067c114830d0916087c4cd810d0fda238470c8b6080ff159c4fb81bb0c76122a01ec01304f2235c03887d5049a2bec417832d003a0a544248385070606e4050810f007a159c5f8807f111610dc1ea821904461544108407f80fe27d46a4852d11e900f61c182c700e20e04196824b183e016c474826503c6086447e830d007a10dc3448c82849b16941c085af03c601c43ea85b31116132c4628061070a0e0c16380a111d220bc17d810717de305c47a41f385fa1a8c1c28383032e24644cc80a1055504f609e85448367109c58c413d96fa064a047c163031900d603c8035096e22e201ac079001220bc0fc832f011e00d41af81b31092053c18189f0811f023c0db8474811f0024374832f05ea049416a808f0aae11e404982c50cee16c42cf408f931207e43748125011e19ec27c82c501260dfc09e8806806b07e4374898900f2091423781f3006a20ba122c125011e19ec26a84cf071507ce4c481250dd207e423c8093058a19dc03c82bd058211bc18b83a30b86002c0f9822900ee29fc15041f3982e235a092c07901660854092886100261edc0f989e30b4d07ce122821500f217840f9876d0cb20a6446b812510c2004c2e384b508e6110458b806108120ea412685a513c1093603c85ab182e20ba092c24500f211040f98215024a2c5a122c07903e6085432c829911ae1db42f08a0b111508fe1ac895308f204f2112c59f0f29085605985e1158d01ee1ac807b12a611e444b41f389e202cc2f084dd00f206d654a88b8816701e405984f1123a22e20c4c36702d7208c08ecdcd0f9102ce059866b0bb2199c0078473025e11044be84b510d102ce08e800f08e604bc33e85e109ba01e4239812f0a2a12f4059808f096a1ad445c411d8b8e003e00780790cb224740c48298801f003c459812f023a33740b5411d801e21fc03c800f1172178426e811d075607940da857b0446087c40484c509ea0d9c41186b3120a1a640bd41b58bc213745bb411d8bc2103200cc4f901c1003e278812f0882178426e81b506ae1db468b849d001e006400b8cdb035a1e4c2d986b30d021a0c34c869b0af204740b5c08902d506d603c85e109ba06d435a88d6836b01e422086010b96176448e81b4823b0f441d5811d14b506d609785e100f21964445816b0082159c0d688c513ee0f440dd89a9040a0ad431f82250f0e1cd437c823f090a302a0d6c4f904a904962ec8124831313c445c4045858a0114241818780b6052a0bac2d100f20d840a5835908f20a6c44b414b86d60da404941258b8e11cc37489348017002c02a8265006e05540a584b1024905ae2cf80e10aae06dc5b340ef8b3e092c133405d81de2b3201ac6e9169207e403c836713260d9423c808f09aa133c6c981870a3212dc0fc86e906ce264c1b2835b08f234240b8808f099e01744ef89cd052e010412683a6805f1b9400a808906d626241b4809302720384017841b07b6144a017c6e5002a02241b5898906d2024c0178bc1093a144a017c61908e219ea00ac6e5005e165c01a80150d7624da00ac175005e16dc2de818908ee11b4049801515ae127200ac1890b7a00bc23b809308da16dc03c8015001e1a440b58541035905ae0ba85bd005e062423b809308da16dc00a800f02d61a4403c84a7035b2fe426b416b836a06b200ac175031216f40178477012619b423685b70d1e00d41a983190b2e1a4400a81f3002e05ac26d81b501a107ce01785970b6e) (ReplayFast.packedGroup 6 0x65a060c0010146001c6d7838711ad000602a80071b5e235c00080c116c20d142008842818336bc46b81bf014500066d788d70146015418b800710b622cc03887cf03da0074196831309260f541ed88850182232c0008d48832f250c3e740a380aa0d9c45981dd00aa36bc46b800710b601c43e7801d065a0c4c5e181e9014608041ea888507a2076442187ab05fa1a740cb8911120e330c6c8822104360d8a100c9b710b507a66d78055000e076440541dd80aa0d9c42d88b300e21f3c0e5c313096e097202ac1cb1b5e235c414800700aa1d2c3e74055800e20a402a81cb063e36bc46b80e9068a0ada0e5c0551b5e235c0038a39134210c42f68b3b0eb106fe38f800680ab20a46d788d7000e01543e7874b0f9e01c442d82fb09760c1445987b7037e2dbc0a7804113f206b445f414f85ea167c0a741bf91aa36bc46b807110b6001c4e583611085053e25d828c80ab20a400388b3029e216c02a8daf08be235a02ac8b3062607b425b87b70a8a06fc46a8b2916de12342af8b7d079213e40c58055078106fe00388291166053c473885a829f0c4c0f5832f016308040a54007800e01c43e780b11b5e235c0a781bf15f620a400e869703fa1ac45d5824e837f36bc46b80710f9e2bec414801d03fa18cc59c414f800e01c43e7825b03d20774049814f108606fc1bb81ca84b7053c421800700e21f3c009831304b606fc0e58277000e02c4009814f108606fc0e588d504b636bc46b869d00e21f3c18989070d622eac10c84e505d60f5407788ff110a173c301427797a622fa12dc14f1086001c03887cf037e0cb40e541bf829e210c00381bf0161072e6d781ca829f076412d800681cf07a40ee8302800f36bc46b814f0d2e216c058800701ce210c17e829503d60e7c1d081ef03be1f3c04982a90a020c3432c86b1061e2eac10c84e5004a09dc06a88ff1052122c1048b3101de057466e858c852b039c42182fd13e2216c0a780e710860a5426e81430ebe063214acdaf1ba9039e003885b073a001c0a788b3016236bc28080e701ca03b4244878881cf22cc42d814300ea0a540f380e6852b0d540a18d1702270a041ab824d0545001e0a7885b0286001c42182fd061a0c3c13b882906520a2a003c85b055a36bc46b814f0d2e216c0a1829510860bf408987cf061a28e418784dd01a6035406d82b3134206340ab800706790a560a788b310b6050c6d788d705720cd44a9839509ba079c2838d1700da0a0472982a2829f216c0a7819183de052a0a7cdaf11ae053c421869d05fa216c0a186b1061e1374069892d0319001e1038006822736bc46b811310b5053e1b0885a829b07bc0ef83028227050c07440b1829e0a5c4218295029e01c43e7834706261edc25b82971086044c03887cf03da0fe42ae819106f20ddc04980b1029a0c8c0aa41919b5e064214bc14f00e21f3c0f683470f6e0a5a1a3c013029d0bce069818c852f0c4c14b414f91661edc089885b09760c140a18399066a210c0a7834710520bcc4c943478f9e36bc46b86970721053e3db84b70626151409e8155029e06341fd80cf087e157219ac1430669044e08980710f9e07b41a387b7062612dc14b88430abe14742b28365105235940db81ed02b60ddc049806d0162274c0c543659b5e235c08980710f9e07b41a387b706260a5c5488842852f122414b43478026044a14bc17d031a064c0b182968227216c0a18113181220a2089c85b060a0d1c42188b30f6e0d940a1811311aa2dbc09e87cf19761a8445f413d8f6e12dc189813c822736bc46b885b060a0d1c42188b30f6e0d9434e8143155e044c3e78391997622fc254875482271edc25b83130a8a157c0c68193036e10fc26c8b7d0226133a1b2c14302960bce03682f2868f216c182814311661edc19ac95300da151c0c9816702c603b40b78788863f2bec42d430380ce024a026c04d05f10bce659819285db0c3c16dc0d3065e07ac16d42e5851e0612164c3af0a710ade0628842830b0614156c1ef12a50a161ad828485570034143879c84f713642a3814a830b059c2a3895283030d543a2829f054e09ec0c2818100da01cc0498a63083d0a6e4c48e26848b09142b242998716158210ac561042a19ea03ac50700ea064a14bc0730f110a4e081831e851b022433e847902950a2e22581ef13250a260f78092850707ec5ae420b85e6052a0f9c951055a0e0a083c10710522ce4105812f10861ed43c1837500ce07ca083cb39020d09e60368092820f04bc08380e10f060ddc25e81f39a2e0bc404940a380e21f3c45981f3061e034c22f84b7014620a412ec37705dd028e044845f025e006405188be83e70bf417d884303b220a2083c5b70b9619643da83571086177c4b082fd11fe1a741388431067a133430140a380e20bec5a9845f020e028a028c051007a07cc2d5825b95f620a2028c85b00a2096c42b886100f202642d5881880a31e7c2498051007a01c42d381f315f6007441441f3934217842db8965072219640f98afb0b56205a028c5b7082e216c12d886100f21824028859f07c9096e3ab8c070f6a20ca019c2a3053e00cc03b42598a5a14a454187190bf6383408b406588b6019212ac1250c4d094e1de85de8397235c14588288323235c548882882ef01c442b40318062094c585886080630644417803110c2)))) (q (q (q (ReplayFast.packedGroup 6 0x6cc5ca401980a60064041800100f2006c05a8b8d063102d625d82830295020e00c808300f2041c00d40ab91e21d9a041c01900a60cbc36184bb00020c64348808309f20d841b5814b06d20e5c06686bf0ac2183c05582ab016a03462a38aef032503361b0832f0d861bac05acc4f1725020e25d83190d220cbc361832906c20dac0a58397024603345c980f102ea02d419784bb06321a441b0814b072e0334078832906d6048c27981710656183c04180d104ae107a0bac14b06d60d8425d831902b60e2c0b881750d7e0ebc30785251b8633aa0bac3190d720344041832b04fe107a066c6eb02b202d605a85330ac1015612e80008033014c1b3800100a6006402a80cd02960d84417817300d20a443ea4069896237cc0344173905e231465d8d7d025e22e2066c4bb02960a0c4178c170451015600c8055105d02b6542884880ab014c00c82fb065e1f544fc88c5015a0c7200cc19d00aa014c0a581fb06d6252c1b084bb000200645f9801b08f208542b0851f077a13742828ac50d3a32a200cc05500a6052c0fd836b12960da41b383610976050c03680cd02e611e400c8561024a084a0b9c05309760dac0a5805502860a0c0fd894b0002006c2d785ef02e61164295865e82e701b42b080b90a0a097c153829d0bb61892066c1431296118c03681fb019a11e419282450ac21edc26040cd80da050c4a58001003617bc07581750d5a13742a38193019a05cc2108bdb042503ae3de8dd902310156029814b06c212ec02a828302f20d6407541758d0a1a7453b8b56825f07ec09740eb82f2014c0a584bb0716056c27c836b06ce0d8400081750396006c23c80eb05e20b7c65d8cea82eb014c1b0800102ea072c00d412f896e04ba0e5cc3f172505d61b5894b029612ec23c867b05e20b7c0ba8d20833b04e4000417980a6052c25d8055050600040a185fd17e6006c66a814e80ab014c1b38361000201540bc8dd9141d05e60008053071a0d9c0a581fb06c20e040bc8bf3182e01ba0bcc1590f6e1a520acc06d0a8e115c0c941579976208a02ac32f06ce0e2c0a581fb06c21eec3de869d138a006c60b8054825f0cbc39041198d3a244419c86b301a6055c0bc84dd066502b607c80ad117103ae23c815b07160bc416f8ae280ab0d5425d836b00aa052a059c4fd0919015623c82f105be08540ad8d2080a70794348805300e200040f280550faa301c05940d784960ee2059c13911ee1edc3de870f02fa03a403681f080ab000413b8055171a006c08c8c07105e07645428b9280ab014c13b81e5000203ac417832d003a01540e588fd00360bac09780b311160f6c0ec87611726056410c821f044e03bc48885310376035c1bd40eb83ca12dc000819d003604e4075419d8ba6271453283a90d0a13744f88490823304bc0f284b703da1edc5b78119033a04f213bcafb00a507c60f8819284ab301c00041bf87b602a40df4239811219ca059c2eb12d211cc05989d683d3351404940538002014c11c81e50d22014c43080010bfa079413b82230a2234046d48b991352213c42f85a103d216ac239850d05c618041f7805309fa13c412a4279982e000212ac255159a0ef433a42778002014c60b881884bb16bc00d425b971a006a11cc239025e21845f9801a80a7014c127c861047f1a440f24053800204e402941e9825e16842d285b3011215a4427405383ca00040f487bf00a6217c11f8857197620640ec8200847f04bc27c83f4840323dc41940538f7e17bc47f883303b2206417d851b1066076440c8df30159001e47f8833091205f44e88b950d5a384c10c821f044e0ea41d5869b120202ec3cc80ed00e6014c3c6800683d3079400084b701d6151400d83a90ba507764ea82a0837f092c2a441a581121fea09cc1391072087c1138ba9183a24040bd8d40832f2ea40bd418b987e1ef20acc1d9034904e627585fb0d6902ce059876d02b6156a00cc3bd0031046609785650abe11e425e8302820f2e3400040eb896e151418987b703da04bc5b7848d0abe04f45be83c9097a056c0be856d031503a6033800681830dd403382790325001e1ba8092800300046d788d7000e309c06080071b5e235c0008bdf0f9e03a4075836106b103ae6d788d70002001c5ef87cf01d20d0c25740c18002001c585885a81470e2409c814a800f0304000800710b600243e780d90509001e0038daf11ae000451c8be909d6138c4d080a301d62f0c3a1844d08a903ae32c8b3118dd0306414800101d636bc46b8829000222cc18f80c1020e1ba417a832f01d212dc11f40c19052000406080eb9b9a1f3a060c8291b5e235c18f82fb000203a41a1884312c224140bc8aa8800f030408c8007018201c43e7801d065a01844b484931166303c07588e711aa03dc46080810776022432b878881d7001c06080710f9e0cb403088b3181e25a40ac8551027e1e2407582ee82b308ac1178788800f0304003811986ce216a003c0c11b5e235c000800703b2210c3d5891102f2330a003c0c11b5e235c00080710f9e007444280a30cb22ea4003815907a2076419d8a04818303044144107800236bc46b8a3f12cd030657d890510b6000406980d90f9e22cc25b88b10295028e6d788d700022a9c46a4055823202b2003cdaf11ae0224083400180aa001c6d788d701460004060885b0012) (ReplayFast.packedGroup 6 0x1b407c85bf11161184070895b0432087c15386430bc218da070c0d3025210640c940a385ce050c0518089047206941b083e108721db40c8847d1122056407041a785ce050c09f8329105e0bec3ea882b01e5060e17d882b043e05e406a88210df21fb43b98467018e15545168e0d09dd05e609880fb0c861be40c18467018e28b2058c00701021a4418981eb00120cbc058882e810322e40408179000e1f240ccc361052105e603f8007065e0dcc36581f50295020604088b882eb0d9c41740f3985a052a05ec14305ce0d22040c00700fe02f4040802f00aa00bc00d837302860b9c10e813f0f92208c07986b9051e140c434845102962544036823704c20a9a079c37302860e0435f85e1075e183c31b886906c220f459a84430c5a03841cb827a8103006405e800700fe00042d2821d05ce05d432c87c910460bec41581790a3a020426e8497123d0206173837302f214743e48143027e08742b386bf0bc20ebc307857910d20ea413d841b03de020425f80f3115e12041318da683030a3c43441798ace0dcc0a180e1057e052c036876282eb0b9c1b9814300360d2c314836906c205d4109806d029505d60a182e7027e06041de8ca482ab03e408185bf118902360308599011a055205bc1df0511028e04480a3111501fe05b8001000e088c603807f0619028e17a80a282e3002441140b7800202dc003802f04b502365fb894b011904fe0c883a2816f001c00080b7027d054669c8710827f301c54280d786c2212205bc0b70002035c00340df828a1b0a06bc5a50702088c361831504e610da066c7c31b9a207205bc007003200040668c59003600241c480d7182e02dc41740d780120d041a28c17102e0c2c41740cd8002001c60b80090d22208a05ec0bd000d030e1b5829b0295030618983d4817b0dcc1a9820b069102de2fe8c88814f263424140878f361882003c23f000d020e03887ba800f00040038223180e305c4178907016d014e2cc8826805300a429d841e805301cc11782a4800f08fc0038071000e006400080530faa021c014801b15f620bc196801d01061694053888b086e08640fb40a78ace06ec1c28383055e07540e188f481070074249832d0112054412581af182a1f82014c7d50cb2158c57d88fd105e007419685af062600a4041888b086e12e403083d504322fdc09f8234810720bc1e881d901062122014c01d088e0cb412581d91092244448382190052030c05e84990a3a03841628379034e07a2043c013000d020e17e8447061e0c346c8802880a7001c00c800100a6004c04380830036169404485a1014e035c3dd40a780360bac18b83310d4a2414500821917ca073c13340838b4a168404181cd09d2006c04482eb02ea3222041c01b062616cc2d285a105d6020c2ba8a01061a241c4c884dd014e0cb40b88bd3037d029e066881681070c4c05388ff0d6a1abc26e8685061a086404180de814f0bac5008219044e087c482871b0112236c05d8307046e152431a8268810f004c00d82eb010e029c0bc81390bc210dc10c86a516861a7406087bc82f3006c0438139014e05e435587f50d4905e605385e105d625844c8830d04322bec06080df902e20dc19681f6814f301435a86af044e139426f86810d322c642bc408780360bac04380a70bf62c2c2f0842516221ef410c80c0814f2c2c043805d18da178400d89610d622644340830d190608642bb80a70d4a0bac3848d310182205c196801d07a203ba060c17d054e01b407440a796aa07ca043c087191223fc3de84890e1e3954602821f183a327c4e38219044e24042bc80bb07521f0407480731a09021e64486b5138e15e41d48623095a30743578685061e1a0c602822709ca39543a1871d15f6037c05e86871ac21262041c17d0105014e0038019000216bc2f78a650ba636a435784e509be089c34c8b1908c217bc33282cd0bde39545d38c1d0eba029a014cb5517ca15f2003c0190002079401489410182049c43080e7000e16842d9884f00a6076440c8331175a09b2003c1271282006c003884f0b8e014c0ec88190662017e17d8e1680a7017c074400783b2049c003805d09ba0cc4029405d8d562872029c12710320f845ef817d173208640298087069e0d5c02e816709b6147420d885702062ee2029c59f175a099a003cbdf000e17840ec812710320cc417d882b00a630b40744087854e0a7c03680730b2a2612029c59f011219e41ba806706361c940494029803219642b1800110c203040f280e7010e076401484e5109e17bc72a85af10320bec41580530ace15e458c86991389014e40c859913f2215c4f783d9071607fa014c5ef1caa16bc5ca89d11c2600a458c805308ba07440e0811588461992043c01917be05f424480010bde16bc0f2846109a2197c31681d91032045426e80e1036e019c043809302c60cfc036879d0f31045623085ef1caa16bc2aa8b951c2607440e0811482eb15542f08b4081e3299400040c190c204e406087bf03ca03c40734171897201842e38bd9181e188c091c977146103c600d80cd0a0e079c56686f706ae094a073c8610bae20ca066c17d0626020a060c1e510c239bc3df83130bde16bc47f883302fa039c074808300ea0ba403684dd03ce1bdc5bb8762816b0bec31b81d703320c72041c0e70181014e72a85551c26)) (q (ReplayFast.packedGroup 6 0x12dc34b83d11a92162c31c8259133a0ea429b85448057002c00380350036169c0158083011e016403885a680b3215c40c8dc3106600dc0ce8058811f171c23983e1006e0bac5368007000216942b386970d9231bc31686390cf21784356857906e2131c2168b188107006c00580350056001c2d38071000212d4239800702721edc3ab8833000e1a5c364851d01661572015c0350016006c01580830126001c2d38071011d020e074859f0952001c34b80c301061b2428e8c6f094618b407c83210771030e25480070d2e1d5440c40938b3e0f6c00385a702ee024c46e80828127001c2d3859f10320bec16e8292811f213c42b8bb1103100ae01a800b003603f4393824b006e167c00385a705d6000425480710186024c09c87b10f6e05f4015879901ca023a07ec0070b4e1a5c00085670b4a03a40bb8071109e04e40dd8c8307a218ec31c8429152a17ec511852904b21d0c07e88750f9903a60038041095232f424f40c38002024c09c80b386da06c2049c0070b4e00040388291040100d600d800b006a1ba400381f9096e1a5c35884dd162a157a01ac00b003600d40038037000204e43ab87b702860c143de870f00fb009c4a94035870200dc01a80c3000e00dc00087570272168a01ac0070dd200dc6e687b7060a06ac5118cbb0a3a157c2b084a908f2254c41f400b803601e401b8007007a07841aa86e900fa12dc0fc832f001200d405e80b30abe159413a81b708f2024c16082bd001601dc1e4849101c61f8411582670cde0a8203ec0790faa03a441782fb00fa041c087859f006e12a408a8811021a1db40e441158dd213f423788d0821b01e44088b16820f00dc03c87d5105e043417d8107021d04366e68142820f12a4020810716e60432083c2fb000220ac0a0829080fb01e4074882f1b9a01f2074c03701872d841ad82910285017e00386410001004e00d81e5002a05c400386970002004c50e887e8027079419780130002171c030805e802b006c00380371172079431486e5002a137401980c30082130c07088af0132249c41181b906520ec2070ca5701bf129424f40c383ca1b9401b834b000e004c2e38105069a18b4381883c80670d541978319069600ca060c3d90f5102de2818180806718a43728859059e02f436581f516f600ca046c32f011902c638886ff0dea1cd41208cce806f041c01b408d83d60302040c62d175a167203ec6e9060a1edc5b740699aca08f455d403784aa00dc03e8d7d028a000201bc255006e001c01e81e100fa006c00482d1065e01e4417835912a601a40b9403780fa00dc6138006806f001c03e8001006e037c010c0210fa9019601085a6806f006c03e8081000e00041118065000e00042d085a50b66005444588b900c212e417a832f011a184401b8bd88103001c01e807d0002088c42f808100cb10dc032830d08aa0f34342887d0e85020600085a5010102b61b680b680ff2684003407d84aa01f2027c453009e27ba03ec0b10036001c01e800104f201f400a807f06b602b2058c0010b4a006c003803d044601f413c807f1352178402583530dca1afc28584650619025e32889bc8103001c01e859f04f22064366824b065a244c60f89aa80ff20bc1a9806e80fb001c01e824e809f079c26c818c80470e240614019838207442a68114800f0204027801917be0204000804f00fe001c00c807d06ce028c00d838106c2008a03ec007072e001c19480010032013c040800700fe02c46d482190cb2050c354838105ce008c244807d00da0a9c14e82810c4a110421c815310e614f203ec07f000200640038381009e03a4011c5ef0b5e30fc40b8dd90c6e20ac5cc821f012e01f455b81c1164e1f9c5b880230ba5025e22180e103a2119c04f80970269038632181508163006c2eb839706aa0e240a1836106ce052c40b8dd9012a01b4435882b064a247c41b82390b66116407081588147050c1c48355027d0206027819d009e01fc00380190002028c0408389003602c41b0818a8163006c61f810303d6050c058410386c220f2058c3130182052c03a847b00da225a051c019009e001c00080b10bae028a07fc0d312221c3a058c32f000d028e1b087bc8103050c173813e809f013c0038199000e01fc04086910162028a063c5991cd502c63ea8219001220bc17d8a61065e0b9c0c382648147001c0278001120e0d845c9404f81021a44003817500020204348801901621f5405180070712015447082fb1056013c0aa8461018e21ac07f812c818f11840ac8aeb10d6118407f8103025604a417c80c706a20eac3bc415985f620ac4ad879b10d604b610f810301f62f9437a87770e9a0d441eb812d07d50556445815510d5013e0408691000202c43ea801901460bec415800707120154470807f05ce159c478804f07c2012402188c50306086410f81a502b238640c887ed034f2adc5b841a582f207443218133159228420c1c3e1008211842b388f105f620ac4ac895b15d603540438a11047621040c880c6810f03e409489fa809f159c47882fb1056280410f808701aa1bd438381590322060c09a807d009d06460e881c102a1056607f81290305021e0bc81d10c86021a051c00700fe020434882e7016200640a18001027e0ca40d380a311c201541cb87d5105e0bec415814306c2052c16c886b012a) (ReplayFast.packedGroup 6 0x212435180271b96000401680330006009c2b3800b000e00dc0a183290516140401d835b10921a8c45c801d12fe23140028035135215e410c84270756153c445851d1ce6047c0ae4035806e0b9c00081430bc210bc4ac8219006a0a9a013c00b000e00dc0a183290516140445c80270b56187a01dc5a50b662fe44454005806e050c0198007001600b4001803b00020d6c42482fd10560ca414585010cb21a8c17383170de6103c3a1877f0e6e1d3c364860510e2001406a8ae70622159c2d282111c5a15e424780c9012100760168001000600cc003835b10921a8c26e80270ace169471684c9003a372c3b5401d88623832001c0030066001c000835b0115000e01980430002001c005802d0d2e0c5c02e86ad0bf6178470980370ace169400e801b06aa1d5c0a1832906b600ec4bf81170e8620fc39c874f0d921474001803f10ea02ec00280d50d1a0c4424780c904320f3c09982a7094e011c039811f0f4220d2001c5670006320c291405d8002001c2d286970d5e013e00584e509be001c34b80010bd201743fa87428087001c016800100661d5c02180f100360d6c01385ab0a0e079c5624043805a00cc26e8027800e002c01b814306520a2c280881b13260e7406980268077002c4858006806700040218007006616940254033805a00040198043105e001c00582fb10560264462809700762124351870319922aec6b2806912161bbc07c80fb0a3a222c58284a70b6615ac10283cf0af62b74215807c807700dc1738007001600040d18099118a050c1c0824d0f62017c01d861f009e214c140888b0b5e11844f382a303a2178424d40978066010c0168001105e001c00582fb10560264462803709ba017c42486a30e06332455d806912161bbc07d888b160a16cc2b582050af62b74391807d8b9a1d0a02fc1430f6200ec156807c80a30cdc5604043800e1a5c000803702860e0402f89c500dd00fe000800700161a5c54a8e130bf60712019c8b900be208a015c14312a60d7c015402d8066090c0198007005a000401b8143001600fc3e487d506520a2c280804300a22bf443d808d812a264a021c1430f7a1c3c04b80ad00e900fe0048033807e1b0c0168001007e16940058007006e0e0434888230132004c4cd832f00662b7c0528237107a0f844a9804300da227444b403f800e00b40008037028600fc04687d5003a1d5c3e987bd0e1e028404bc2e70286044a046c03f000e002c0f58313011a026402f82fb118a0cbc2568a72811b00dc0a183810016025c003403f81ca1f22016c08d0486023401b81430016001c059800905ce0ca4125828b0a0200fc07785ab005a08ac0618993073a1f0419380cf0a8d02ce0468317016502360468691011a00bc02a800b000e00dc3e48823116e07ac04c88af05f60b9c197865b1216254411b805310fe02740238b4713ba099204ec00b08c200041f582f907ae0eac382408d806e02343e487d50f7603fc003800b01321f2c01b87c90002050c02787c30b6610943de809d0fa61ed4050c2ad00eb030c03a80c7031902760038697001600042f7846107c618dc1d685d1013a197a027c0370286002c003804f0b32077c0f78ae9104d0236003803702860e04005808d012f038c037408d81ca0c4c0f580370016001c04c808d118a0cbc05e84ad012e1402046c0070d2e002c04c80e5000202840468a1d1101028601b81eb02860c4c03a800b000e12b402780a109ba079c070849d01e2006c112832f049226f2072c00b006e001c00980e3817a196428040c782ce3482061c50703ce3482049c24d054d021618c82c90ee20b945714081812a2e1a015c06d0a8e0444068400b8016024c0f28305006e050c000800701020cbc168802b116e2efc45c40818016079404980370002030c04085b300aa21fc071812505a9020600587c90102030c01b81e506b6208c04280071172024c1828001152a137407188b7003a1ec407280d3018d03960f281430326063403981630f2d031e17d882b12b6087c06340e385ce0c140a1895308f201b443980d0818f18dc287809f071e04da061c00b0f92001c04088b90002022e3ab883c810b001c00580811172079400085590eae20f404589528103024c00581e5060a00dc0a1800700f21b9c3758b6b087a22dc41183af0c1e21a40c2815715ae20f4457837f15be1c0c29a8085010211fc2b040b382e21f22049c00b0126067445c4093812600dc00582e706321b9c5b5846302d502a617380c68127002c0f240838002087c0418006811f00dc00380010ace18cc47884428107196c48040518c7631ba01ac06d132500ae37386ca801700ac000800b0b5e00d201dc0e501da1f8201ac0070d22012a015c00b00022efc003401d9996001a005c01b006e001c00082eb006a00ac25b801d0016171c03080f711820f3c1d483b3077600ec39d83a501c60144328816919b100ee2b385a512b208646b1826880170074015800b000e00dc00081390baa00ec0be8dd880b3000440c8641000d00ee0f6813c803b00ac25b803700360bac196801d0b8e01840fb8c0f0246230200ec02b003a124c01a801b001600041ed87610076232c00e8127000e00040548d49027227dc0dd82b5033500ee000801d09260f6c3b084b7109e00ec17782a9048e01642cf85bd07b9016600380010b66))) (q (q (ReplayFast.packedGroup 6 0x843a585f70f92272c187896705b620f2010c0050042178447f81028043023c173807d01260a7c1c987a300a60aec2288361050d007603e800501120e2417a83610cee32c441e400b804e002c00bc00503c9002e00580ad002e001445c800510460bec61382ec802f001400588b9000a02ca005c00b000a026426b801d0016005c04e800500fa023c173832f011600841338995082e077204ec4b307b2037a00ec00b000a007404cc02f007621a200ec01d014a024a00ec017001616643d180530586029404782e701160a7c00e85dd0b05005e0058343002e024e002808f05ce02a40454017868605bc04782e70116017414f801d074a0a0400b400b80160264049800b00561404002809d1171024e005809301330264056c005117202866138823018a20f204cc00511721a5c61381eb068a059c41182fb0d620c3c26e82f28127002c20a8021811a001403e82e7065e022c04083c68017001401084dd001617840da400b800a024c04c80b300fa002c4174099800a024c050802109aa063c04c80ad000a130c2518617024102b6002805d072611aa049c021000a024c45c84dd12c220f2049c0050042063c01fc143011e0b9c0494021800a00842f089a111710086002803f014202c401080ad098602cc4178cc1109102ce04f87c8815b01f43d1805d072618b420e8165015902c60028021068a0d7413540a18142027c17040ad89b614743628c5b169900fe0528421000a01f404782e701160a9c14f89951ab606144ea837d07e200fa025c04b0153265415340a58042050a039c24900e502862a187ba805300a400d409f97560f2a04ecc27017902661a2816c812f313400d4001833e0002001c00302350046008800081231e94000408f892a0002046c2310001022e3278000810b0efc000408380061bc2040cc47000101fe227800080fb166c0004073916a0002038c0031cd901ae3d7800080d3172400040659bda000202fc62b00010176119800080b301ac00040558f0a0002027c7ad0001012e1db800080871874000403f8c36000201ec607000100ee3058000806f08b400040358b820002019c615000100be27f8000805b0f0c000402b85620002014c5c30001009e3478000803b0ed400040158b8a0002009c90d0001002e0a38848800f00042cd849505ce0cbc0c3826e800b1a4c00040038ae200060008007007a000c613800a8003009c00e81e502e200740f280270016001c0008003006e026400980050b4a00544cd86590c660294173832f046e08ec0858b830dfa178c2f8821902f6256a002c00b003a07940138013117200bc45b8007013222bc014887f08c2000402a80030ba230040028a2d0e9e0f5c1f38577140100a60f280370966018405483d90b32251a009c01d004e000c005800109d22994009401d80521a4400380030016309c00e4029805200240134029804e1a44001800b000e00a4613882e8053002c0038001000600a42d2802a8053001c0058099000600a461388c48053002c00380030002040401485b30057309c02540298006002c0038c271115009e001800b000e06a4001800b000e009c03280290d86000c1ad82908053000c003800b0043309c01040278006002c003802700c900160058461000e026401b865f000a126a013c6910016001c0018027184e1f52013c00b000e00040018037038e2f7c06c882f05f60c4409884e110560b9c07d802711d6020a013c00301b2002c0e38007026203ec00082fb10562f7c188821f0df6138464587170df2086409b88e10052159c2d2868d0e261a7c0134029808e167c63b4027804e139c2bc84270aa9009e0058003038e001c2708037041a2cb42188554800b18c401540038006079434880270006007400080050052169459c8006800b000400285e1000600742f781e3006616942b3803700160bac2fd85e9000e1a5c27d831701ce00b464180350b4e36843664035806e05f400185e10016001c00081c501760c0406a831104320a9c14f807304f900ce01b80030016001c27d87fb0c5a000c00e8c6f000d001600181e50d22009c001801d000200142d280298052001a016c0010bf617a42f08007001600dc42781050c5a0f145a58c5a800b0014013c00300fe0072002c003003a001c00285a7004e00a60278a38804f007400085ef003617842d98575003a001c00584fb006e1fec31681fd140220742658824803b001c01e8860800b000c03880588007000c0028007003a009c1ad883d00162be457e802d004e00740018005000e0d6c41e8001001616bc57c8afd006e0e04046873d0f8a102c014402d800217c4014402b813e0272014c00b000e264c4858080804f00b400580070002000c1c080050b5e007441181a305f620ac014808f0c6e009c664820f1609009e0038001005a002c00180050b5e007441180290c6e0e040d1808f05f620ac0138033043e07440584029805a0004003800b05f620ac2f885e3005220f43518d65157603ec4384029800600dc0a18489005600a405b402b806e0ab40168127005500ce0038001005a002c00180050b5e0e0401b8027043200d40d1808f006500d61738085102d00ce0008227043e002c2d7863702f2035437a87331bc9009e5cc8000803b1a4400140058d52002c01b80150036142c3144003800e00b4001803306b6) (ReplayFast.packedGroup 6 0x6c00282f500521ba403c88b90d2e26842f08a7a8017004c003800b0006006c00a85ad000e0d5401586e90052015402c808f0cee02441d4845908f20fb4023804304d20ca42ca82c304a20a840068076802b1ba400087c301b20164482847902fd002e00d80030015004e00480050045002e374805908f200a405e81431326002a001c013004e000c00a801900020084012801d0042049c017882f01ae001c00081271222014c500801f043600c428e803307a2364438d4033800e010446286b7117100c6003801f08c216a4224800107022dc40eb82d30136074c2c482d6805f001c2d485f7174e2e2c5d5857f0d5e1d7418486850e0e1d24186807104420132012c00708c216a401884e9174e2e2c5d58a130822155434081bd0ece2fc45bf40218002222c40e80211c56272c48282db106d0086000801d142a00b200cc003002a001c00085a90702008400c802508c2112401787d50f7617dc5d38b8b175615fc05a81a70ecd00be00380010082027c41780d7000e027c2d48049118a0bec230844912222cd4186801f04361fb40438e188043001c2d4803109d200cc5ef8ba714262e2c5d5841113ce1eec34081bd0155006601080190faa00bc0a185e1007623fc3e487bd029a03fc03a402f82860b9c047829f04e200bc01f87bc805f1f5434e89111716200c72e801f017e366200cc00708c2050c173808f0b5219640008381029602540f7806d054e1784017866509a2006423d873d017207040d089208033001c23085a916e200642a740218002222c3e1881d004200b61b088368043001c17d869d1222241c47f8ba717162eac71a880301b61cb4104823b05262b7200ec00705ce023c19781430296016c03682650b2a0a72001c0270006002400180150036001c1c48001065e00a417a8487077a0112001c003002700541b340038026000c00e87d51b9a20ba00ec4e917562fa451b80dd0291000e009801500061cfc186830f04420d845d5809f02921ef405f8cc2802700b4009896b11c1004e0168015003a00841c480128067222c5ef87c2802700ac00083290052023c02c8013010a11f2016c015003a006c19480a2803b00cc00d81430052002e005801c8047001c000832f003600a417a808f00aa00ac133899500710076000801b05ea008a00ac027002a0004004802d0036001417a88b90f92027c00e8022805b001c000801500120ca432c86330b521404085802d006a00940e98b8305960b4c2fb85f90bce2b443b58c12806b0294145402d800e309c01840259116027c3e14015804e001445c8c27004a02cc0508c4d068a0052012c00711720004613869702860b9c5578023811e006c014804a802b006c17a8029065e0e040378951046e29fc133400b800e0bd400081430056015404782a7005a0a7c036859500c609a2000c027006a00140048007004607e44b48025002a0cbc0308a530002002a01ac005004a1f2406c830f120a0bf417b88228047000c01a802509d20054030808d184e008c51e801a8047001c197800900460bd41ac8067090500d60128033800a0082012c003004a00d41828033003617dc4d086af06c200da019c00505aa11cc37485e1024a00f4019856110d226840ad4035800e0c1401a801b1996015a01ac02b05a900960128003011a002401a4037800a1a7441e4035806a006c2fb8037000a2fb201bc0070b5217dc00a832f00c20d7424182c71296065401b4035800e00d4197806105ea029a01bc85d000d009600288b90f92027c0128037107a241c47f82190bc20054173832900ba019463d8bdd0f2d00de002835b004b001c45c87c9013e208c17d8037107a388434e891112c22cd45d58e35004a1394041872f0476081c5f58a1100a20cf201bc8b90f92027c003801505ce023c1ae8953091209445b64007800a07940038037049601f4194899300fe013c05740378406001a010c1091171001e01380068017032c07a4007806e008400288b90016001c0028822800f00140f2814f0036001c2fb8966800f00140f280070239012e015804a806f000c00281e50042002c03e8005104600dc08e8097065e1ba417a809105a2020403d403785ce023c03e800510460474197806904de08dc02d8cc912a620f2010c0170016017c0108037000a12ec1b0814f003601cc19780bd1bb20224417830f01a611141ed8a6100d502262fb8bec80e7002c02f8037000a022445c836100e502260058361004206c400282e7011e050c049836b029600bc01d806d053a0aac2c184f501a1017e00281e500be00dc002800b1172001434b8073028632bc049405f801600dc02f80051172001462689a1116e17843748bcd042d017e1a2800500be024a039c4011079015e173815f029500de00281e5000a002c01b8073104500de182807d065e25a403080cb00ae255c01b893280e701f400287c919760304457405f805e00ec434834509ea0612005c017004e002a029cab702762dc2005c0050016208a010c40500e5002e00288b900160bec002802117560c3c186802502922fa405f8345198620f2010c005003b050c1a18a151079002e00282fb00160074457802114022eac187802502920c1c6c88237079e01aa010c07d000a008443f83db0126017c0ff85e1198a006a010c005115e02344fc87c8803b0bec002801d0036)) (q (ReplayFast.packedGroup 3 0x3c3dd87cb120a28041e88161032d003e0038dcd01b220941878a370d160dba005c007000a16a4006800b0bee272c357800f086a0d843de80070d0a0c34110891f102d003e000802c8017001c001830500020034020814306c20b9c0478dd9029601b415385e101d6046440b883d13f206b441f4005801a0d9c0038003001a002c00080410022003c00281ad02d5001600385ad000a1eec4128e3501b20f4418783150d120bfc11084a0800b373400287c8801f00a400d830505ea12ec000800e8023000400a400f829611e4008867d001e0a6200ac00510fd004e013882e801b003401380051172332c003400d8006) (q (ReplayFast.packedGroup 2 0x34003832f030e07e400080410296003c0058170801f24140698b46801706b40974005801a0d9c0028d7d0016036448280128017000c0068001000a35f4013888b105e0d846ec8849166a001c1c0814b01e60c6c04a81db185d00160068367000e00142d4800100060034020800b114a2e2c0c481ad019a) (ReplayFast.packedGroup 0 0x2e00140048003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2454422 : (runProg 6 (evenMask 217) (s2454422,get4 s2454422 0) p2454422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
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
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h26 h28 h30 h33 h42 h44 h58 h59 h60 h64 h84 h95 h122
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u31 := (R u95 Z1553 95)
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
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2454422 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4005,(R u1 Z5 1),(R u1 Z5 1)⟩,Z809,Z1866,Z2773⟩,⟨⟨(R u71 Z319 71),Z4106,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1058,Z2061,(R u57 Z2923 57)⟩,⟨Z500,(R u57 (R u26 Z1245 26) 57),Z2368,Z3327⟩,⟨Z687,Z1606,Z2586,Z3816⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4040,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u26 Z881 26),(R u101 Z1901 101),Z2798⟩,⟨⟨(R u7 Z342 7),Z4123,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1125,(R Z2218 u105 105),(R u57 Z3117 57)⟩,⟨Z540,(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),Z2385,Z3425⟩,⟨(R u7 Z723 7),Z1652,Z2647,Z3916⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4058,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z940 u3 3) u20 20),(R u101 Z1939 101),Z2832⟩,⟨⟨(R u1 Z395 1),Z4142,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u95 (R u71 Z1172 71) 95),(R Z2273 u124 124),Z3211⟩,⟨Z581,(R (R Z1498 u89 89) u125 125),Z2421,Z3551⟩,⟨Z765,Z1756,Z2685,Z3947⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4077,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z1011 84),Z2028,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z467,Z4163,Z467,Z467⟩,(R u84 Z1213 84),Z2333,Z3300⟩,⟨Z629,(R u95 Z1583 95),Z2485,Z3690⟩,⟨Z788,Z1818,Z2753,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4009,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u1 Z821 1),Z1870,Z2781⟩,⟨⟨(R u71 Z327 71),Z4110,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1076,Z2154,(R u57 Z2927 57)⟩,⟨(R Z514 u3 3),(R u57 Z1253 57),Z2372,Z3353⟩,⟨Z699,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),Z2613,Z3823⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4044,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z887 u20 20),(R u37 Z1907 37),Z2804⟩,⟨⟨(R u71 Z362 71),Z4129,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1129,Z2250,Z3158⟩,⟨Z547,(R u84 Z1425 84),Z2394,Z3449⟩,⟨(R u95 (R u71 Z739 71) 95),Z1712,(R u60 Z2652 60),Z3924⟩⟩,⟨⟨⟨Z156,Z4063,Z156,Z156⟩,(R u84 Z950 84),(R u37 (R u7 Z1962 7) 37),Z2837⟩,⟨⟨(R u1 Z402 1),Z4147,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1184,(R u37 Z2281 37),(R (R (R (R Z3234 u31 31) u59 59) u64 64) u191 191)⟩,⟨Z592,Z1534,Z2435,Z3635⟩,⟨Z772,Z1761,(R Z2694 u124 124),(R Z3951 u42 42)⟩⟩,⟨⟨⟨Z284,Z4084,Z284,Z284⟩,(R u84 Z1019 84),Z2034,Z2888⟩,⟨Z479,(R u84 Z1220 84),Z2345,Z3310⟩,⟨Z637,(R u95 Z1588 95),(R u57 Z2493 57),Z3706⟩,⟨Z795,(R (R Z1842 u44 44) u164 164),Z2758,(R Z3971 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4013,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u65 Z840 65),(R u101 Z1889 101),Z2788⟩,⟨⟨(R u71 Z332 71),(R Z4115 u42 42),(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1100 u30 30) u150 150),(R Z2165 u105 105),(R u122 (R u121 Z2978 121) 122)⟩,⟨Z522,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2376,Z3384⟩,⟨Z703,(R u95 Z1635 95),Z2626,Z3866⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4049,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z903 84),(R u37 Z1913 37),Z2808⟩,⟨⟨(R u71 Z367 71),(R Z4133 u42 42),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1141 7),Z2256,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R Z1443 u90 90) u124 124),Z2406,Z3491⟩,⟨(R u71 Z746 71),(R (R Z1737 u33 33) u42 42),Z2659,Z3932⟩⟩,⟨⟨⟨Z178,Z4068,Z178,Z178⟩,Z969,(R u101 (R u71 Z1988 71) 101),Z2850⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4152,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1197,(R u37 Z2290 37),(R u95 Z3247 95)⟩,⟨Z596,Z1541,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3651⟩,⟨Z776,Z1773,(R u37 Z2710 37),Z3955⟩⟩,⟨⟨⟨Z289,Z4092,Z289,Z289⟩,Z1023,Z2053,Z2901⟩,⟨(R Z489 u90 90),Z1224,Z2356,Z3317⟩,⟨(R Z649 u69 69),(R u95 Z1592 95),Z2541,Z3746⟩,⟨Z799,Z1848,Z2765,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4035,(R u65 Z33 65),(R u65 Z33 65)⟩,Z864,(R u101 Z1895 101),Z2793⟩,⟨⟨(R u7 Z338 7),Z4119,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1119,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z3110 57)⟩,⟨Z529,Z1355,Z2380,Z3390⟩,⟨(R u7 Z710 7),(R u95 Z1639 95),(R Z2643 u113 113),Z3902⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4054,(R u65 Z70 65),(R u65 Z70 65)⟩,Z928,(R u101 Z1934 101),Z2817⟩,⟨⟨Z386,(R Z4138 u42 42),Z386,Z386⟩,(R u95 (R u71 Z1163 71) 95),Z2264,(R u122 Z3201 122)⟩,⟨Z574,(R (R (R Z1470 u30 30) u31 31) u157 157),Z2412,Z3506⟩,⟨Z758,Z1752,(R u84 Z2677 84),Z3941⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4072,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u84 Z1004 84),Z2011,Z2859⟩,⟨⟨(R u26 Z452 26),Z4157,(R u26 Z452 26),(R u26 Z452 26)⟩,(R Z1205 u20 20),(R u101 Z2317 101),Z3293⟩,⟨Z602,(R Z1551 u90 90),Z2466,Z3666⟩,⟨Z780,Z1799,(R u101 Z2729 101),Z3961⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4102,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1051,Z2057,Z2908⟩,⟨Z493,Z1228,Z2362,Z3322⟩,⟨Z659,(R u95 Z1598 95),(R (R Z2562 u58 58) u178 178),Z3754⟩,⟨Z803,Z1856,Z2769,Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4006,(R u1 Z6 1),(R u1 Z6 1)⟩,Z811,Z1867,Z2776⟩,⟨⟨(R u71 Z320 71),Z4107,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1070 u69 69),(R u57 Z2076 57),(R u57 Z2924 57)⟩,⟨Z503,(R u57 Z1248 57),Z2369,Z3328⟩,⟨Z695,(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R Z2590 u113 113),Z3818⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4041 u42 42),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u26 Z882 26),(R u101 (R Z1904 u69 69) 101),Z2799⟩,⟨⟨(R u7 Z343 7),Z4124,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1126,(R (R Z2219 u105 105) u123 123),(R u57 Z3118 57)⟩,⟨Z544,(R u95 Z1373 95),Z2388,Z3427⟩,⟨(R (R Z728 u31 31) u143 143),Z1658,Z2648,Z3919⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4059,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z945 84),(R u101 Z1940 101),Z2833⟩,⟨⟨(R u1 Z396 1),Z4143,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u71 Z1174 71),(R Z2275 u124 124),Z3225⟩,⟨Z586,Z1528,Z2427,Z3613⟩,⟨Z768,Z1758,(R u84 Z2686 84),Z3948⟩⟩,⟨⟨⟨Z189,Z4078,Z189,Z189⟩,(R u84 Z1016 84),Z2029,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z470,Z4164,Z470,Z470⟩,(R u84 Z1215 84),Z2339,Z3304⟩,⟨Z631,(R u95 Z1584 95),Z2486,Z3701⟩,⟨Z790,Z1819,Z2754,Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4010,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u1 Z823 1),(R u37 Z1875 37),Z2783⟩,⟨⟨(R u71 Z328 71),Z4112,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1080,(R u122 Z2157 122),(R u57 Z2928 57)⟩,⟨(R Z515 u3 3),(R u26 Z1296 26),Z2373,Z3359⟩,⟨Z700,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z2615 u59 59) u179 179),Z3824⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4045,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z891 84),(R u37 Z1908 37),Z2805⟩,⟨⟨(R u71 Z364 71),Z4130,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1132 7),Z2251,Z3166⟩,⟨Z548,Z1426,Z2395,Z3469⟩,⟨(R u71 Z740 71),Z1724,Z2653,Z3926⟩⟩,⟨⟨⟨Z159,Z4064,Z159,Z159⟩,(R u84 Z952 84),(R u37 (R u7 Z1971 7) 37),Z2839⟩,⟨⟨(R u65 Z415 65),Z4148,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1186,(R u37 Z2284 37),(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191)⟩,⟨Z593,Z1535,Z2439,Z3641⟩,⟨Z773,Z1762,Z2700,Z3952⟩⟩,⟨⟨⟨Z285,(R Z4086 u42 42),Z285,Z285⟩,(R u84 Z1020 84),Z2035,Z2889⟩,⟨Z481,(R u84 Z1221 84),Z2349,(R Z3311 u124 124)⟩,⟨Z638,(R u95 Z1589 95),(R u57 Z2497 57),Z3742⟩,⟨Z796,(R (R Z1843 u44 44) u164 164),Z2760,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4015,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u65 Z843 65),(R u101 Z1890 101),Z2790⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4116,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1108,Z2170,(R u122 (R u121 Z2980 121) 122)⟩,⟨Z523,(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),Z2377,Z3385⟩,⟨Z704,(R u95 Z1636 95),Z2639,Z3868⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4050,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z906 84),(R Z1931 u166 166),Z2811⟩,⟨⟨(R u71 Z368 71),(R Z4134 u42 42),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1145 7),Z2258,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1447,Z2408,Z3500⟩,⟨(R u95 (R u71 Z748 71) 95),Z1749,(R u60 Z2661 60),Z3936⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4069,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z999 84),(R u101 (R u71 Z1997 71) 101),Z2855⟩,⟨⟨Z440,Z4153,Z440,Z440⟩,Z1198,(R u37 Z2291 37),(R u95 Z3257 95)⟩,⟨Z597,Z1542,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3661⟩,⟨Z777,(R (R Z1787 u3 3) u33 33),(R u37 Z2712 37),Z3956⟩⟩,⟨⟨⟨Z290,Z4094,Z290,Z290⟩,Z1028,Z2054,Z2902⟩,⟨(R Z490 u90 90),(R u84 Z1225 84),Z2358,Z3318⟩,⟨(R Z651 u69 69),(R u95 Z1594 95),Z2548,Z3749⟩,⟨Z800,Z1851,Z2766,Z3976⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4037,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u26 Z869 26),(R u101 Z1896 101),Z2794⟩,⟨⟨(R u7 Z339 7),Z4120,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1122,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3111 57)⟩,⟨Z531,(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),Z2381,Z3412⟩,⟨(R u7 Z714 7),(R u95 Z1641 95),(R (R Z2644 u113 113) u123 123),Z3906⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4055,(R u65 Z71 65),(R u65 Z71 65)⟩,Z932,(R u101 Z1936 101),Z2824⟩,⟨⟨Z387,(R Z4139 u42 42),Z387,Z387⟩,(R u71 Z1167 71),Z2267,(R u122 Z3202 122)⟩,⟨Z576,(R (R (R Z1471 u30 30) u31 31) u157 157),Z2414,Z3524⟩,⟨Z761,Z1753,Z2679,Z3943⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4073,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z1006 84),Z2022,Z2862⟩,⟨⟨(R u26 Z454 26),Z4158,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u84 Z1209 84),(R (R Z2325 u105 105) u125 125),Z3294⟩,⟨(R Z621 u5 5),(R u95 Z1580 95),Z2482,Z3668⟩,⟨Z782,Z1813,(R u101 Z2736 101),Z3963⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4103,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1053,Z2058,Z2909⟩,⟨Z496,(R u57 (R u26 Z1239 26) 57),Z2365,Z3323⟩,⟨Z665,(R u95 Z1603 95),(R (R Z2563 u58 58) u178 178),Z3756⟩,⟨Z804,Z1857,Z2770,Z4001⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4007,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u1 Z814 1),Z1868,Z2777⟩,⟨⟨(R u71 Z321 71),Z4108,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1072 u69 69),(R u57 Z2080 57),(R u57 Z2925 57)⟩,⟨Z509,(R u57 Z1250 57),Z2370,Z3351⟩,⟨Z696,(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),Z2594,Z3820⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4042,(R u1 Z43 1),(R u1 Z43 1)⟩,Z883,Z1905,Z2800⟩,⟨⟨(R u7 Z344 7),Z4125,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1127,(R (R Z2220 u105 105) u123 123),(R u57 Z3123 57)⟩,⟨Z545,(R u95 Z1384 95),Z2389,Z3430⟩,⟨(R u71 Z733 71),(R u101 (R u65 Z1692 65) 101),(R u60 Z2649 60),Z3920⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4060,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z947 84),(R u101 Z1941 101),Z2834⟩,⟨⟨(R u1 Z398 1),Z4145,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u95 (R u71 Z1175 71) 95),Z2276,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z587,Z1529,Z2432,Z3632⟩,⟨Z770,Z1759,(R u84 Z2689 84),Z3949⟩⟩,⟨⟨⟨Z267,Z4080,Z267,Z267⟩,(R u84 Z1017 84),Z2030,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z473,Z4167,Z473,Z473⟩,Z1217,Z2343,Z3305⟩,⟨Z632,(R u95 Z1585 95),Z2487,Z3703⟩,⟨Z791,Z1822,Z2755,Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4011,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u1 Z825 1),(R u37 Z1885 37),Z2784⟩,⟨⟨(R u71 Z330 71),Z4113,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1083,(R u122 Z2159 122),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R Z519 u3 3),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2374,Z3372⟩,⟨Z701,(R u95 Z1633 95),(R (R Z2616 u59 59) u179 179),Z3825⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4046,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z894 84),(R u37 Z1910 37),Z2806⟩,⟨⟨(R u71 Z365 71),Z4131,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1135 7),Z2253,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z551,(R u84 Z1428 84),Z2401,Z3488⟩,⟨(R u71 Z742 71),Z1728,(R u60 Z2655 60),Z3928⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z4066,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,Z958,(R u37 (R u7 Z1973 7) 37),Z2841⟩,⟨⟨(R u65 Z418 65),Z4149,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1191,(R u37 Z2285 37),Z3245⟩,⟨Z594,Z1536,Z2450,Z3644⟩,⟨Z774,Z1763,(R u37 Z2703 37),Z3953⟩⟩,⟨⟨⟨Z287,Z4088,Z287,Z287⟩,(R u84 Z1021 84),Z2049,Z2895⟩,⟨Z484,Z1222,(R Z2351 u42 42),(R Z3313 u124 124)⟩,⟨Z644,(R u95 Z1590 95),(R u57 Z2499 57),Z3743⟩,⟨Z797,(R (R Z1844 u44 44) u164 164),Z2762,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4016,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z849 65),(R u101 Z1891 101),Z2791⟩,⟨⟨Z334,Z4117,Z334,Z334⟩,Z1109,Z2183,(R (R u122 (R Z2998 u90 90) 122) u124 124)⟩,⟨Z525,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2378,Z3386⟩,⟨Z705,(R u95 Z1637 95),(R (R Z2641 u113 113) u123 123),Z3896⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4052,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z915 u90 90),(R u101 Z1932 101),Z2813⟩,⟨⟨(R u71 Z369 71),(R Z4135 u42 42),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1148 7),Z2260,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z1468 u30 30) u31 31) u157 157),Z2409,Z3501⟩,⟨(R u71 Z749 71),Z1750,(R u60 Z2664 60),Z3938⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4070 u42 42),(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z1000 84),(R u101 (R u71 Z1999 71) 101),Z2856⟩,⟨⟨(R u26 Z443 26),Z4154,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1202,(R u101 Z2304 101),(R (R Z3258 u123 123) u125 125)⟩,⟨Z598,Z1546,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3663⟩,⟨Z778,(R (R Z1788 u3 3) u33 33),(R u37 Z2714 37),Z3958⟩⟩,⟨⟨⟨Z293,Z4096,Z293,Z293⟩,Z1032,Z2055,Z2906⟩,⟨(R Z491 u90 90),(R u84 Z1226 84),Z2359,Z3319⟩,⟨Z652,(R u95 Z1595 95),Z2554,Z3752⟩,⟨Z801,Z1852,Z2767,Z3978⟩⟩⟩,⟨⟨⟨⟨Z35,Z4038,Z35,Z35⟩,Z871,(R u101 Z1898 101),Z2795⟩,⟨⟨(R u7 Z340 7),Z4121,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1123,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3112 57)⟩,⟨Z535,(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),Z2382,Z3415⟩,⟨(R u7 Z716 7),(R u95 Z1642 95),(R Z2645 u123 123),Z3908⟩⟩,⟨⟨⟨Z87,(R Z4056 u42 42),Z87,Z87⟩,Z935,(R u101 Z1937 101),Z2829⟩,⟨⟨(R u1 Z389 1),Z4140,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u95 (R u71 Z1169 71) 95),(R Z2270 u124 124),Z3204⟩,⟨Z579,(R (R Z1472 u30 30) u157 157),Z2418,Z3545⟩,⟨Z762,Z1754,(R u84 Z2680 84),Z3944⟩⟩,⟨⟨⟨Z185,Z4074,Z185,Z185⟩,(R u84 Z1009 84),Z2025,Z2863⟩,⟨⟨(R u26 Z457 26),Z4160,(R u26 Z457 26),(R u26 Z457 26)⟩,Z1210,Z2329,Z3298⟩,⟨Z626,(R u95 Z1581 95),Z2483,Z3670⟩,⟨Z785,Z1814,(R u101 Z2742 101),Z3964⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4104,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1054,Z2059,Z2910⟩,⟨Z497,(R u57 (R u26 Z1242 26) 57),Z2366,Z3324⟩,⟨Z681,(R u95 Z1604 95),(R (R Z2565 u58 58) u178 178),Z3757⟩,⟨Z805,Z1858,Z2771,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R Z4008 u42 42),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u1 Z817 1),Z1869,Z2780⟩,⟨⟨(R u71 Z322 71),Z4109,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1075 u69 69),(R (R Z2086 u33 33) u42 42),(R u57 Z2926 57)⟩,⟨Z512,(R u57 Z1251 57),Z2371,Z3352⟩,⟨Z697,(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),Z2607,Z3821⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4043,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u26 Z884 26),(R u37 Z1906 37),Z2801⟩,⟨⟨(R Z360 u136 136),Z4128,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1128,(R (R Z2222 u105 105) u123 123),(R u57 Z3124 57)⟩,⟨Z546,(R (R Z1391 u89 89) u123 123),Z2392,Z3445⟩,⟨(R u71 Z736 71),(R u101 (R u65 Z1698 65) 101),Z2650,(R Z3922 u42 42)⟩⟩,⟨⟨⟨Z141,Z4061,Z141,Z141⟩,(R u84 Z948 84),Z1958,Z2836⟩,⟨⟨(R u1 Z401 1),Z4146,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1182,(R u37 Z2278 37),(R (R (R (R Z3233 u31 31) u59 59) u64 64) u191 191)⟩,⟨Z591,Z1530,Z2434,Z3633⟩,⟨Z771,Z1760,(R u84 Z2692 84),Z3950⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4083,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u84 Z1018 84),Z2031,Z2886⟩,⟨Z477,(R u84 Z1219 84),Z2344,Z3306⟩,⟨Z635,(R u95 Z1586 95),(R u57 Z2490 57),Z3704⟩,⟨Z794,(R (R Z1839 u44 44) u164 164),Z2757,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4012,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u1 Z827 1),(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2786⟩,⟨⟨(R u71 Z331 71),(R Z4114 u42 42),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1089,Z2161,(R u122 (R u121 Z2977 121) 122)⟩,⟨Z520,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2375,Z3382⟩,⟨Z702,(R u95 Z1634 95),(R (R Z2618 u59 59) u179 179),Z3854⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4048,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z902 84),(R u37 Z1911 37),Z2807⟩,⟨⟨(R u71 Z366 71),(R Z4132 u42 42),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1139 7),Z2254,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z557,(R u84 Z1437 84),Z2404,Z3489⟩,⟨(R u95 (R u71 Z745 71) 95),(R (R Z1734 u33 33) u42 42),(R u60 Z2658 60),Z3930⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z4067,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,Z961,(R u37 (R u7 Z1974 7) 37),Z2843⟩,⟨⟨(R u65 Z424 65),Z4151,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1196,(R u37 Z2287 37),(R u95 Z3246 95)⟩,⟨Z595,Z1540,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3645⟩,⟨Z775,Z1765,(R u37 Z2706 37),Z3954⟩⟩,⟨⟨⟨Z288,Z4090,Z288,Z288⟩,(R u84 Z1022 84),Z2051,Z2897⟩,⟨(R Z487 u90 90),Z1223,(R Z2354 u42 42),(R Z3316 u124 124)⟩,⟨(R Z647 u69 69),(R u95 Z1591 95),(R u57 Z2503 57),Z3745⟩,⟨Z798,Z1846,Z2764,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4034,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z859 u89 89) u113 113),(R u101 Z1892 101),Z2792⟩,⟨⟨(R u7 Z336 7),Z4118,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1112,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3106 57)⟩,⟨Z526,Z1341,Z2379,Z3388⟩,⟨(R u7 Z707 7),(R u95 Z1638 95),(R (R Z2642 u113 113) u123 123),Z3898⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4053,(R u65 Z69 65),(R u65 Z69 65)⟩,Z917,(R u101 Z1933 101),Z2815⟩,⟨⟨(R u71 Z370 71),(R Z4136 u42 42),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1161 71),Z2262,(R u122 Z3195 122)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z1469 u30 30) u31 31) u157 157),Z2411,Z3505⟩,⟨(R u95 (R u71 Z751 71) 95),Z1751,Z2674,Z3939⟩⟩,⟨⟨⟨Z182,Z4071,Z182,Z182⟩,(R u84 Z1001 84),(R u101 (R u71 Z2000 71) 101),Z2858⟩,⟨⟨(R u26 Z446 26),Z4156,(R u26 Z446 26),(R u26 Z446 26)⟩,(R Z1203 u20 20),(R u101 Z2311 101),Z3292⟩,⟨Z599,(R Z1548 u90 90),Z2463,Z3665⟩,⟨Z779,(R (R Z1791 u3 3) u33 33),(R u37 Z2716 37),Z3959⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4100,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1046 u5 5),Z2056,Z2907⟩,⟨(R Z492 u90 90),(R u84 Z1227 84),Z2361,Z3321⟩,⟨Z653,(R u95 Z1597 95),Z2560,Z3753⟩,⟨Z802,Z1855,Z2768,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4039,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u26 Z873 26),(R u101 Z1899 101),Z2796⟩,⟨⟨(R u7 Z341 7),Z4122,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1124,(R (R Z2217 u105 105) u123 123),(R u57 Z3116 57)⟩,⟨Z538,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2383,Z3424⟩,⟨(R u7 Z720 7),Z1651,(R (R Z2646 u113 113) u123 123),Z3910⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4057,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z938 u3 3) u20 20),(R u101 Z1938 101),Z2830⟩,⟨⟨(R u1 Z392 1),Z4141,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1171 71),(R Z2272 u124 124),(R Z3208 u125 125)⟩,⟨Z580,(R u95 Z1487 95),Z2420,Z3547⟩,⟨Z764,Z1755,(R u84 Z2683 84),Z3945⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4075,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u84 Z1010 84),Z2026,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R Z462 u42 42),Z4161,(R Z462 u42 42),(R Z462 u42 42)⟩,Z1212,Z2332,Z3299⟩,⟨Z628,(R u95 Z1582 95),Z2484,Z3689⟩,⟨Z787,Z1817,(R (R Z2748 u113 113) u125 125),Z3965⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z4105 u42 42),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1056,Z2060,Z2911⟩,⟨Z499,(R u57 (R u26 Z1244 26) 57),Z2367,Z3325⟩,⟨Z683,(R u95 Z1605 95),(R (R Z2567 u58 58) u178 178),Z3810⟩,⟨Z808,Z1865,Z2772,Z4004⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2454422 ok2454422)
