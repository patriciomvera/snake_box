import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s2477327 : Store4 := (node (node (node (node (node (node (lf 17314627618) (lf 17047347326) (lf 17314627618) (lf 17314627618)) (lf 792728653582860428) (lf 122610110881991) (lf 1153061708313116862)) (node (lf 927837191354318982) (lf 531458844581478422) (lf 105784551419033653416149022) (lf 3211583)) (node (lf 2214846487) (lf 141300197695665) (lf 130857387475110) (lf 1573016)) (node (lf 100616656707747) (lf 1794253) (lf 7449976881) (lf 117659958689846))) (node (node (lf 882795696314450053) (lf 7449600047) (lf 794713) (lf 3252619)) (node (lf 10403111059) (lf 67624193466427) (lf 1843297) (lf 3244363)) (node (lf 158331889238032) (lf 6778593349) (lf 7449960491) (lf 1573020)) (node (lf 26391030841380) (lf 14027432133) (lf 679987) (lf 138550948364346))) (node (node (lf 110511187435657) (lf 26941055115281) (lf 14832853147) (lf 3260687)) (node (lf 7895918115861830975622) (lf 1423205656064114732) (lf 1153045214430691536) (lf 3211631)) (node (lf 2751766563) (lf 7896134315035445444742) (lf 8389501005) (lf 11274838056)) (node (lf 8560118005452542083208) (lf 1827023) (lf 8389615707) (lf 1597519))) (node (node (lf 253969) (lf 417827) (lf 123709890863261) (lf 3211559)) (node (lf 102814874558611) (lf 106115691372703) (lf 59380406452260) (lf 1105987)) (node (lf 1026915284316102818) (lf 128107132035209) (lf 1957999) (lf 109962706092076)) (node (lf 129205167022243) (lf 712787) (lf 16980484317) (lf 123158724870216)))) (node (node (node (node (lf 1597573) (lf 138552827412566) (lf 1597573) (lf 1597573)) (lf 1062944631225090188) (lf 122060287959190) (lf 141304359002305)) (node (lf 3288473609) (lf 104465954168982) (lf 140202833862875) (lf 3326271)) (node (lf 6375596059) (lf 140750441922736) (lf 128108474212521) (lf 1245263)) (node (lf 127005875314855) (lf 1794243) (lf 60480387940400) (lf 138550679928886))) (node (node (lf 1630343) (lf 16040468655) (lf 123709622509721) (lf 3326211)) (node (lf 152835740385303) (lf 4501275802401721630746) (lf 436900847076180000) (lf 3178833)) (node (lf 2617548835) (lf 112713432342661) (lf 16040943787) (lf 1278031)) (node (lf 26391030824968) (lf 14832738501) (lf 1040503) (lf 13423345736))) (node (node (lf 7379454313395251101828) (lf 11215841098488869093392) (lf 6510321755) (lf 3227927)) (node (lf 101165338640520) (lf 69823216705591) (lf 7181492323) (lf 3342703)) (node (lf 3020234789) (lf 44535120453701) (lf 68726792429613) (lf 13892911144)) (node (lf 32438613270563) (lf 5436448841) (lf 8523833403) (lf 15033172035))) (node (node (lf 647199) (lf 499763) (lf 1135030266232520860) (lf 3195179)) (node (lf 120409073868947) (lf 105015911309487) (lf 1892455) (lf 1695879)) (node (lf 1368103) (lf 8560262138234951729288) (lf 7449927727) (lf 123156845821996)) (node (lf 59926403964965) (lf 761939) (lf 69827243532351) (lf 139651399532616)))) (node (node (node (node (lf 1597587) (lf 138553498501216) (lf 1597587) (lf 1597587)) (lf 3288719399) (lf 1777753) (lf 141304291885248)) (node (lf 5436219409) (lf 106115288719529) (lf 140202833862815) (lf 3342661)) (node (lf 3468267126628559306774) (lf 565315) (lf 128108407095464) (lf 15302066276)) (node (lf 8486285992611741450374) (lf 1679437) (lf 974947) (lf 13087752250))) (node (node (lf 145140366835721) (lf 12819226791) (lf 119311374549144) (lf 3227913)) (node (lf 118207768879251) (lf 12752216234) (lf 141302345490653) (lf 3244383)) (node (lf 6644097059) (lf 918844288368394372) (lf 8389501035) (lf 15302099044)) (node (lf 97318121808009) (lf 15906480269) (lf 8523800679) (lf 15033958496))) (node (node (lf 86321394720901) (lf 106114751766697) (lf 8389402717) (lf 3244315)) (node (lf 972878684850667656) (lf 69823216672799) (lf 1876069) (lf 3277179)) (node (lf 10773348923201055662114) (lf 396356904081195016) (lf 130307900350637) (lf 126455112319016)) (node (lf 96218878664867) (lf 5436416017) (lf 2072701) (lf 15435874371))) (node (node (lf 1302673) (lf 1499191) (lf 1826911) (lf 3326251)) (node (lf 121506572230797) (lf 140200551866527) (lf 531485236082262054) (lf 15436144742)) (node (lf 56628003282983) (lf 745549) (lf 140203773485287) (lf 139649520484396)) (node (lf 3984712917445207425036) (lf 761925) (lf 572024230804963390) (lf 15034081376)))) (node (node (node (node (lf 11074084997) (lf 139653278580836) (lf 11074084997) (lf 11074084997)) (lf 4228243499) (lf 53332287348809) (lf 3187075)) (node (lf 14026940557) (lf 105565532897448) (lf 140202699579551) (lf 3293511)) (node (lf 12819095703) (lf 1614019) (lf 8255283307) (lf 11275567144)) (node (lf 1384489) (lf 6241755205) (lf 1007699) (lf 117660227125306))) (node (node (lf 92919001325701) (lf 1450033) (lf 8255168603) (lf 3326221)) (node (lf 100615985488019) (lf 4094124077) (lf 1013431976714764496) (lf 3309923)) (node (lf 11476983971) (lf 12027664488512367419458) (lf 68726792478765) (lf 94569274638376)) (node (lf 128105521160329) (lf 778319) (lf 7986798647) (lf 17047224446))) (node (node (lf 95118293049477) (lf 797232803100295312) (lf 139103322218715) (lf 3244321)) (node (lf 155037179559963) (lf 106115691405487) (lf 59380406698052) (lf 11543830572)) (node (lf 95119098552453) (lf 128107668906183) (lf 139104127393965) (lf 102266124582956)) (node (lf 129204227498147) (lf 123709085556881) (lf 68727664902204) (lf 17046683715))) (node (node (lf 1433735) (lf 279253416822489110) (lf 53332690001951) (lf 3244349)) (node (lf 120956816408716) (lf 9371806279240076607646) (lf 130857454854310) (lf 11275534376)) (node (lf 56628540203047) (lf 876635) (lf 1076488969238724782) (lf 13087719478)) (node (lf 130303739125901) (lf 4353854988144777773126) (lf 140203773386943) (lf 15436734566))))) (node (node (node (node (node (lf 1106053) (lf 123159664394326) (lf 1106053) (lf 1106053)) (lf 1062946280693907620) (lf 122609976533143) (lf 1153061708313116862)) (node (lf 1187857) (lf 105015642742935) (lf 105785658228184424664121374) (lf 3244351)) (node (lf 4228128799) (lf 106115624272048) (lf 128108608659657) (lf 1245251)) (node (lf 127004935774371) (lf 1925325) (lf 7315529777) (lf 123157516910646))) (node (node (lf 1122439) (lf 11879702699) (lf 729161) (lf 3260675)) (node (lf 10335994003) (lf 67624059232299) (lf 53332690051153) (lf 3260747)) (node (lf 158336117121054) (lf 6778626117) (lf 4501501009324950700074) (lf 1278019)) (node (lf 216195324652584968) (lf 14832771277) (lf 549504032302579762) (lf 139650460008506))) (node (node (lf 110512261177481) (lf 3288703017) (lf 14967070875) (lf 3326223)) (node (lf 7896026205551422750854) (lf 1564735) (lf 6913040483) (lf 3244399)) (node (lf 55528088969251) (lf 8486430125394151096454) (lf 8389500973) (lf 13087604776)) (node (lf 8560118009301034123400) (lf 1958095) (lf 8389615675) (lf 1695939))) (node (node (lf 385041) (lf 3959873587) (lf 139103322218653) (lf 3227943)) (node (lf 120407060603027) (lf 140200686117047) (lf 15906709733) (lf 1597575)) (node (lf 1026913085091496068) (lf 8560262142083443769540) (lf 7449960551) (lf 11543371820)) (node (lf 1053937981860438178) (lf 745555) (lf 140754468831452) (lf 125357748158536)))) (node (node (node (node (lf 1204359) (lf 139652339056726) (lf 1204359) (lf 1204359)) (lf 1062946280693858444) (lf 118761685827734) (lf 141304358772929)) (node (lf 5435957257) (lf 101167352037526) (lf 123710025195679) (lf 3350935)) (node (lf 4228112407) (lf 1153027620231119024) (lf 128108541542600) (lf 1695896)) (node (lf 127005875298467) (lf 1925315) (lf 7382630448) (lf 139650191573046))) (node (node (lf 1122313) (lf 11745452199) (lf 119311441666201) (lf 3350935)) (node (lf 152837887868951) (lf 4501284809600976371738) (lf 436900847076114464) (lf 3342673)) (node (lf 2885984291) (lf 125907571875973) (lf 130857723322538) (lf 1695900)) (node (lf 97318121824421) (lf 13758931085) (lf 974951) (lf 1572943))) (node (node (lf 1155085) (lf 97318524526761) (lf 68725987057755) (lf 3277079)) (node (lf 118757524684936) (lf 69823216705583) (lf 6913024035) (lf 3252619)) (node (lf 55528357437477) (lf 40136939708425) (lf 59930162339885) (lf 117659019165736)) (node (lf 58827831877675) (lf 6510223437) (lf 8255266875) (lf 15033983072))) (node (node (lf 647215) (lf 417829) (lf 9298167940976811278492) (lf 3244331)) (node (lf 981871590655615122) (lf 105015911309471) (lf 61029808365639) (lf 14362402902)) (node (lf 30239321546787) (lf 8560262142083443769480) (lf 8523735087) (lf 125355869110316)) (node (lf 59926672416805) (lf 680005) (lf 69826438225983) (lf 14362001487)))) (node (node (node (node (lf 1597603) (lf 139653010145376) (lf 1597603) (lf 1597603)) (lf 4228259887) (lf 6510288983) (lf 141304291655872)) (node (lf 2951695242168969035784) (lf 106115288719513) (lf 140202699612375) (lf 3211591)) (node (lf 10671579287) (lf 581699) (lf 1925227) (lf 15436284006)) (node (lf 8486322021408760414342) (lf 5436448837) (lf 974931) (lf 109963645616186))) (node (node (lf 145140367032329) (lf 16040452263) (lf 123159866572952) (lf 3326217)) (node (lf 100615985504407) (lf 12752216218) (lf 123709890961617) (lf 3277151)) (node (lf 3615787041520735256611) (lf 1026932878448541828) (lf 7315742765) (lf 15436316774)) (node (lf 101716168319113) (lf 1695823) (lf 8523800663) (lf 15302393956))) (node (node (lf 95117487743109) (lf 97318390276241) (lf 68725987057741) (lf 3277083)) (node (lf 118759605084296) (lf 11732412989545260630046) (lf 59930162520133) (lf 1245319)) (node (lf 95119098552483) (lf 396360752573235208) (lf 139104127639725) (lf 138549740404776)) (node (lf 102816082665643) (lf 6510223377) (lf 68727732019261) (lf 15436636262))) (node (node (lf 1433745) (lf 34638307680279) (lf 53332690034775) (lf 3178801)) (node (lf 10537353356) (lf 140200551833775) (lf 531481387455791142) (lf 16912539772)) (node (lf 56628540153895) (lf 876621) (lf 140203773485231) (lf 102266795671606)) (node (lf 97318390292645) (lf 50583441129540) (lf 572024230268092478) (lf 15301640271)))) (node (node (node (node (lf 11074117765) (lf 138553901154406) (lf 11074117765) (lf 11074117765)) (lf 7449468971) (lf 6510288983) (lf 3195139)) (node (lf 11879456905) (lf 101717040758936) (lf 8265145767599913156766) (lf 3342663)) (node (lf 14966579351) (lf 1630403) (lf 7315742763) (lf 11544002604)) (node (lf 26940786663461) (lf 7315497029) (lf 1007667) (lf 123157785346106))) (node (node (lf 110511187370117) (lf 26941189365801) (lf 6376087579) (lf 3162383)) (node (lf 118209782145171) (lf 8389107771) (lf 1153045214564942040) (lf 3342691)) (node (lf 93469629776035) (lf 12027736546106405347394) (lf 8389501029) (lf 100066832859176)) (node (lf 6789194545579406164104) (lf 909391) (lf 7986667575) (lf 13422362691))) (node (node (lf 112710479093893) (lf 864788446912512144) (lf 123709890977949) (lf 3277089)) (node (lf 87421711769747) (lf 106115691405471) (lf 59380406698020) (lf 12214919222)) (node (lf 125905692598437) (lf 119310502125705) (lf 1135037413930598604) (lf 12886310956)) (node (lf 129205167038635) (lf 123709085524113) (lf 68727664771132) (lf 17047249022))) (node (node (lf 1433759) (lf 531458844581576742) (lf 69825498701855) (lf 3277117)) (node (lf 120956816408716) (lf 106115691389105) (lf 1071984270166769830) (lf 11543969836)) (node (lf 10846928735012546469922) (lf 12175328519692063703106) (lf 1144045712696787118) (lf 109963377180726)) (node (lf 97318390243469) (lf 4353854988144777773078) (lf 140754603065566) (lf 16912449615))))) (node (node (node (node (node (lf 1204357) (lf 125358687682646) (lf 1204357) (lf 1204357)) (lf 8707655931444491223180) (lf 122060287959238) (lf 140203706269886)) (node (lf 5435957261) (lf 855785096552431766) (lf 105785658223678075989245982) (lf 3277119)) (node (lf 6375612447) (lf 1153027620231119024) (lf 128108608659625) (lf 1597592)) (node (lf 100617059377319) (lf 1794255) (lf 7382859856) (lf 125356540198966))) (node (node (lf 1237127) (lf 11879702695) (lf 6510288969) (lf 3285391)) (node (lf 1237015) (lf 4501284810151336230954) (lf 53332689952801) (lf 3293515)) (node (lf 158336117121040) (lf 11953940561512800755778) (lf 16040960235) (lf 1597596)) (node (lf 22542538801160) (lf 15906513101) (lf 2072805) (lf 1572931))) (node (node (lf 110512261243017) (lf 3288702993) (lf 122060556427418) (lf 3162391)) (node (lf 101715094462601) (lf 34638576148527) (lf 7181475939) (lf 3285391)) (node (lf 3020202019) (lf 8486466157489704943750) (lf 7315497005) (lf 109962437656616)) (node (lf 8560118009301034107016) (lf 1712209) (lf 8523833451) (lf 14362001475))) (node (node (lf 647185) (lf 3691405347) (lf 139103053652125) (lf 3309863)) (node (lf 120409073885339) (lf 140200686117039) (lf 15906676933) (lf 13422878792)) (node (lf 1026915284114751620) (lf 7969930299079227113608) (lf 8523735147) (lf 13892943916)) (node (lf 1053944579064422562) (lf 6107619411) (lf 2089087) (lf 126457259802696)))) (node (node (node (node (lf 1335431) (lf 125359358771296) (lf 1335431) (lf 1335431)) (lf 1433647) (lf 999917878962077846) (lf 141304224555201)) (node (lf 3288604689) (lf 855785096552431766) (lf 140202833862871) (lf 3178821)) (node (lf 6375596055) (lf 140750441873584) (lf 128108541542568) (lf 14362542166)) (node (lf 127005875364007) (lf 1925339) (lf 7248412720) (lf 12886425658))) (node (node (lf 40134926016521) (lf 12819226795) (lf 123709622395033) (lf 3178761)) (node (lf 87421443301523) (lf 105015911211163) (lf 436900846807679008) (lf 3277149)) (node (lf 6644080675) (lf 125907840311429) (lf 1941613) (lf 14362574934)) (node (lf 97318121824393) (lf 15906611405) (lf 974935) (lf 1695936))) (node (node (lf 147339658526733) (lf 106114751783085) (lf 8389369947) (lf 3326231)) (node (lf 118759605084310) (lf 69823216705567) (lf 7181459491) (lf 3187075)) (node (lf 6778331173) (lf 44535120453641) (lf 68726792233005) (lf 123156577386536)) (node (lf 10994736874783114616866) (lf 6510223433) (lf 8255135803) (lf 15301640259))) (node (node (lf 1216014783430770704) (lf 499749) (lf 1135028616763637916) (lf 3260715)) (node (lf 981886983952629915) (lf 140200551866551) (lf 61029808136231) (lf 15033491552)) (node (lf 56627600613411) (lf 8560262142083443753096) (lf 69826438324271) (lf 126455380754476)) (node (lf 59927477755949) (lf 761945) (lf 572024230805094494) (lf 14362992726)))) (node (node (node (node (lf 873787397950718084) (lf 126459138850916) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449485359) (lf 5973401673) (lf 141304157438144)) (node (lf 9731940489) (lf 101717107875993) (lf 122610245099679) (lf 3227975)) (node (lf 12819095707) (lf 680003) (lf 7449976939) (lf 16912679036)) (node (lf 8486322024707362447494) (lf 6241787981) (lf 974899) (lf 12482895930))) (node (node (lf 84122371432581) (lf 16040583343) (lf 1794139) (lf 3178765)) (node (lf 118208171548823) (lf 104466155389082) (lf 141302345474265) (lf 3318163)) (node (lf 11208532131) (lf 1630279) (lf 68726792478821) (lf 16912711804)) (node (lf 128105521160357) (lf 663631) (lf 8523800631) (lf 15436611686))) (node (node (lf 95118293082253) (lf 106114751766673) (lf 8389369933) (lf 3178785)) (node (lf 1269787) (lf 11732696719070832476190) (lf 55531981545509) (lf 1278087)) (node (lf 125905424130211) (lf 396360752573218824) (lf 139104127590573) (lf 139649252048936)) (node (lf 129204361732267) (lf 101553310987325458780586000) (lf 68726792364093) (lf 16912449603))) (node (node (lf 1695889) (lf 30239992635415) (lf 69825498701915) (lf 3326257)) (node (lf 120956816408716) (lf 140200551833759) (lf 531485236082032678) (lf 17046757502)) (node (lf 30239724199971) (lf 745551) (lf 140203773452463) (lf 12886392886)) (node (lf 97318390292621) (lf 1761367) (lf 572022031244836926) (lf 15302516836)))) (node (node (node (node (lf 13221601413) (lf 139653412798566) (lf 13221601413) (lf 13221601413)) (lf 4228243495) (lf 5973401673) (lf 3219847)) (node (lf 14027202705) (lf 1531963) (lf 9371954918371161129118) (lf 3162443)) (node (lf 14966841503) (lf 1613893) (lf 7449960547) (lf 12215091254)) (node (lf 22542605918217) (lf 5167947789) (lf 811091) (lf 125356808634426))) (node (node (lf 110512261111941) (lf 3288719405) (lf 4501428942933745877018) (lf 3211535)) (node (lf 118209782210711) (lf 68723570860077) (lf 1153045214564942032) (lf 3178861)) (node (lf 1351717) (lf 12027736550504854511682) (lf 7315693645) (lf 102265856147496)) (node (lf 8560118009301034123428) (lf 1712335) (lf 8523849851) (lf 13423370312))) (node (node (lf 112711552966797) (lf 450611) (lf 139103053766813) (lf 3326241)) (node (lf 102815008792731) (lf 140200686117051) (lf 55531914428452) (lf 12483354682)) (node (lf 125905424130181) (lf 128106595147913) (lf 1067481769849749676) (lf 11543273516)) (node (lf 102816082649251) (lf 941365585509941392) (lf 68726725247036) (lf 13422420040))) (node (node (lf 1695903) (lf 531458844581576726) (lf 69825364451415) (lf 3309885)) (node (lf 14765236364) (lf 141300197744825) (lf 127558852591782) (lf 12215058486)) (node (lf 10847144907794660253730) (lf 1695949) (lf 1144045712428351662) (lf 12214460470)) (node (lf 130304007577741) (lf 4353827965996922093590) (lf 140754603065534) (lf 16913129596))))) (node (node (node (node (node (lf 1335429) (lf 126458199326806) (lf 1335429) (lf 1335429)) (lf 1062946280693907596) (lf 999917878962077846) (lf 141304359002337)) (node (lf 2214731785) (lf 104465954168998) (lf 123710025195735) (lf 3309887)) (node (lf 2080595991) (lf 140750441922744) (lf 128108608430249) (lf 13423018056)) (node (lf 127005338443943) (lf 1925327) (lf 7382859824) (lf 126456051843126))) (node (node (lf 1368199) (lf 12819243183) (lf 123709622509769) (lf 3293443)) (node (lf 47832447049751) (lf 4501284810151336230938) (lf 436900847076180048) (lf 3342667)) (node (lf 1335331) (lf 125907840344261) (lf 15906726059) (lf 13423050824)) (node (lf 26391030841352) (lf 14027432077) (lf 2064612) (lf 1597632))) (node (node (lf 7379382255801213173892) (lf 3288670225) (lf 1810525) (lf 3211543)) (node (lf 119309428007063) (lf 34638576148511) (lf 6778806307) (lf 3309935)) (node (lf 6778298403) (lf 1646665) (lf 68726792429645) (lf 11274936360)) (node (lf 1400875) (lf 53331750395977) (lf 8523833435) (lf 14362894422))) (node (node (lf 385055) (lf 3959840803) (lf 1135030266232520908) (lf 3326247)) (node (lf 102815008776339) (lf 140200686117023) (lf 1062977070777794724) (lf 1105999)) (node (lf 1026915284316102788) (lf 8560226109437932765320) (lf 8523735143) (lf 117659287601196)) (node (lf 1417261) (lf 6241804357) (lf 69827243663423) (lf 138551887888456)))) (node (node (node (node (lf 1335443) (lf 126458870415456) (lf 1335443) (lf 1335443)) (lf 3288719403) (lf 122060220711062) (lf 141304291885280)) (node (lf 5436088337) (lf 104465886920854) (lf 123710025162911) (lf 3195205)) (node (lf 6375858207) (lf 1597507) (lf 128108541313192) (lf 15033630816)) (node (lf 6715398561535624495238) (lf 1053962173398220994) (lf 1007735) (lf 12482797626))) (node (node (lf 145138219352073) (lf 16040452267) (lf 123159866687688) (lf 3211529)) (node (lf 100615582834835) (lf 104466155389082) (lf 436899747296051232) (lf 3211615)) (node (lf 2886000675) (lf 1026932878649893058) (lf 7315742821) (lf 15033663584)) (node (lf 101716168335497) (lf 14832738445) (lf 974903) (lf 14362869846))) (node (node (lf 147339658756109) (lf 106114751783081) (lf 6510321741) (lf 3195163)) (node (lf 972878684850667656) (lf 69823216672815) (lf 106993846205060452603936802) (lf 3219847)) (node (lf 6778363941) (lf 396360752573235268) (lf 110016824868412175078228012) (lf 125355600674856)) (node (lf 10994736881380318609451) (lf 53331750363153) (lf 114248139091603012690067514) (lf 15302418532))) (node (node (lf 1187975) (lf 4026941476) (lf 1135030266232406172) (lf 3309867)) (node (lf 981886983952621714) (lf 140200551866543) (lf 531485236082262086) (lf 15301927012)) (node (lf 30239724216359) (lf 647245) (lf 110621361574202983892762670) (lf 138550008840236)) (node (lf 59927477723173) (lf 729157) (lf 572024230805094462) (lf 15033172047)))) (node (node (node (node (lf 9463472261) (lf 138553766936676) (lf 9463472261) (lf 9463472261)) (lf 3154468903) (lf 729175) (lf 3162371)) (node (lf 11879456909) (lf 106115288604825) (lf 140202699612319) (lf 3260743)) (node (lf 14966579355) (lf 811075) (lf 7315742819) (lf 17046896766)) (node (lf 8486322024707295297670) (lf 7315529805) (lf 1007715) (lf 13893058618))) (node (node (lf 92918464454789) (lf 8781505959783715651750) (lf 6376104027) (lf 3244301)) (node (lf 118209782161559) (lf 12550750362) (lf 141302345474257) (lf 3228003)) (node (lf 11476967587) (lf 56630687899719) (lf 59930565189677) (lf 17046929534)) (node (lf 128104984289417) (lf 647239) (lf 7986798679) (lf 16913006716))) (node (node (lf 112710479126669) (lf 106114751733905) (lf 12839492374438441861196) (lf 3211553)) (node (lf 155035032076315) (lf 106115691405495) (lf 59930162274341) (lf 11275395112)) (node (lf 125905692565667) (lf 114912455614601) (lf 130307497500845) (lf 100067101294636)) (node (lf 102815948431523) (lf 123709085556937) (lf 68727664902236) (lf 16913031292))) (node (node (lf 1302663) (lf 34638307581975) (lf 69825498701911) (lf 3195197)) (node (lf 14765236378) (lf 9371810785588483047582) (lf 130857454854342) (lf 1278104)) (node (lf 56628540137507) (lf 876623) (lf 1144045712696983758) (lf 12214362166)) (node (lf 95119232770189) (lf 52232641372183) (lf 141304358887615) (lf 15435874383)))) (node (node (node (node (lf 13221798021) (lf 139654889193596) (lf 13221798021) (lf 13221798021)) (lf 7449468967) (lf 6510288969) (lf 3227907)) (node (lf 936845489248239752) (lf 34638710399019) (lf 9371950412022486253726) (lf 3195211)) (node (lf 999903581552459926) (lf 5167980613) (lf 8255299691) (lf 12483526714)) (node (lf 26940786663433) (lf 7315628109) (lf 811059) (lf 126456320278586))) (node (node (lf 92919001391241) (lf 3288719401) (lf 14967087323) (lf 3244303)) (node (lf 6715326495144419672198) (lf 8389107757) (lf 1153045214564909264) (lf 3195245)) (node (lf 24741763391523) (lf 127008023060679) (lf 7315693613) (lf 12886278184)) (node (lf 8560081976655523119240) (lf 1695943) (lf 8389615723) (lf 1695811))) (node (node (lf 918828891648401540) (lf 483379) (lf 139103322218701) (lf 3178789)) (node (lf 120407194837147) (lf 106115691372719) (lf 486444291670442020) (lf 1572999)) (node (lf 125905692565637) (lf 128107668971721) (lf 1135037413930401964) (lf 13087637548)) (node (lf 129205167055019) (lf 1008921229322190992) (lf 141304224653533) (lf 13893173320))) (node (node (lf 1695919) (lf 531454995955236886) (lf 69825364418591) (lf 3326269)) (node (lf 1302559) (lf 141300197744817) (lf 1071984270166769830) (lf 12483493946)) (node (lf 10847144912193109418018) (lf 1679555) (lf 7449976913) (lf 13893025846)) (node (lf 130303739076749) (lf 4353854988144777674774) (lf 140754602934462) (lf 17046683727))))))
set_option maxRecDepth 524288 in
private def p2477327 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9743d687a70e42116c468838f014a076c13e82c3056125be223888d0f1a25bc4d4875b0ba21ec421084d70f66273438044d7884216bc12e89710bba268c26b826e939b111c0ad84e70752119c220843f139925c613689cf12e20fcc2e984d30b45273e2ce83eb09b9273636f87a702b6139c18e832b07e60f8415b87af03ae10ac00a897b816210224b7c25d0b5e26a43ad87ad0f561e943d38347088e174429683ad12de1ecc284815b0aa20e3c21f85d70b3216f439087b908b61ec430a842111e60fcc1c989750e02161411c80450ac206fc301816912f5272e2ee826d11d925be296844712dd27260ad84e6938f02dc204489585120a1c0598894938b0b0c4e1c5610bdd270608c8080937f10ac19f89bf08ce10fc20249318b5224c24dfc3a907460d8a4dec33f09ee103442bc56110ad21e6183830d023221e216fc2e105be02024d5c60b091a12fc1ed89aa9377053c0a4874e9373097442249b78e86214438c49b586320c6c1b149b3829225724d8c3c30782180a17ac25710f10bce17982f5010126be05b80d0935b062448d49ab913a17fa4d4c4471339269e01f809e90530e0c41449a5804603224d1c5db134316641f9499f87c20ff24cec2bf132d266e1bf838908cd2666446873c919f0eb42af838d08cd11be15f88cf108911a6237838108d1265e2a185dc932b16f42ed49938dba02024c8c0a508e210224c7c52903c526360a981d70401262e0eb813a9313054c0ac8015130f038407b43e587ca11cc1fc49858b7a17c24c1c05501f9235646a80fc930317042df837a92ff1b3430b800092fb14ec4b8497b858609ea4bcc045038525de46e84a7095204041e683d3064a048434786cf0cad25d6228858d079a0e4c479497386ca239c1b646318d9618c24b8c45112df17742eb826d124525b6353837a92d705340d4496984ba09fa4b3c3cf06a50d6e204835b081d223615d888c92cb01141b4496392c213cc27781770ac620ba4b0c4c9099620ba4aac02b12a9257e19f84f692bb0974485493d864224f24adc3cd06a92566238840e92af14ec49c495582d2069a157c0dd055d254e12a824d010125461fb83528ce70924339806c8c3b18744a7c63d00d9253626184ee929709641844949822e03ba4a3c189050d25161e684ae928702ec14549418b5e1e2a49fc6a106f524f626184d8927702dc20549398642138249bc02b035124960508924926b130c29f84da926702dc14449318b562072497c0b7052a0a22496c32109b11a8e11c83028763178c1d880fc83030604143462586f61894351492b80ba082a494c16f058a09ea493c22b02720792492c11301dd248e2cb84da923f0ae448f492183b6082248fc25f108924761e68352923702dc1454919867e140c27e49178b7205cc13d49158a0a06f2489c5b3122316f4454490f82e60682486c1730349059e16b82b282c30584003816692170afc1374909875a149c1c7490784ae0a5c18549058c821b1434249038a761762480c15f02ae005247fc48d068123f605a840891f7121c20248f98166020247bc4890bf523d609e826e91e7175c2cc85c10b7e0fcc1bd83250d3a1b3434646198c321a741bd48f1816e223a477c56708ee17ca476c4c309b523ae367861a91d30f4c2c648e7868a141c1a048e58566110c30248e38b7a1762470c5250af608d411782b091bf045c221849c91bb0f841fd48db86a2022c1a745f583ee03f22f9c5f50b1e17ca46cc5c90549235e2ca859b0be1235602a88c091a716d4164827c91a310b406548cf8b36176a460c8c10102233606e82eb056523060e988c09197074c45848c98ace1612463c33f081d231607080a291871a7c1bd48c185d20ac245fc4910bfd22f628387b49177037408f48b985de0bc404048b7891a17fa45ac2c90f7122ce15988b181ba0202457c1d7056d22b61bd862b8c561a9a43fc2d910fd22ae0e982d9056122a623b85f0914f092c04041dd83ba0ac2452c2ed0511228e0e982ef056122860c282e90509227e3048307113b0b9417380809137070c09a81c491331144257489785ae0a2244ac1850101224e17a8288912306240e046978d8a1a5a447c33f081522362e185da91171834186488990ee1eca443c1810515221617185fc91070054440c31906360da243fc2db010121f61278185038521ee1de83bf06d521e6127808090ef130c26e433386d60da41d0833290eb0bc41594873867e13f2438c6470c9f1b3c327486f8a7e1382436c1cd0cd21982435c15b0a1206fa334c6cf0cd121a614b82510375219e3c886dd0029181e30387b08cdb1b143364865885a0342322c68d0d9a1912431c11701d5218616485f090bf01b41bd863d0d9e1a7a42ec0d5054d216e28284f890b3044c05080be90af11c42f64855822a1112429c17309e12146230845b071d213e06e82b2909b16e4278859f04fd212e02a820a90931a6c423c06d0c56190a422c14904dd210e0a7826e908302b4051483f8272065a41ec14d04dd20ee1f085a29073082c103813703c920de000806d0c361b3c31e483580021886310861e9067097c1374831814a09f2417c001105b0dec415c61f0d961a82414c38d08d919ce31d86cd0ce5209e1568206904b0e2c00a48238c7a18fc30e86210c361924000816b015105e60bc856909e120861fd85a104f9) (q (ReplayFast.packedGroup 6 0x21ac161842d13f6227443f89e10ee61e8c238825d04f609f42de85ef02d202942eb85610ace2344066853b0f3e0bf43ce8503097e0d5c27d49fb85860f041de877f097e097413e82fd137f0294066486b885a0f6c02089df087e12fc17e80d2818f26a414c80c70df626fc4fe8447111a174423489e710d6093436988b30dfd21ae4df89fd088e0c0c14d89fb0046009c37686db10d6135c37749fd8ba211a412a805513fa27fa4dfc5d113ce111c46789110da621fa488c88d0dfd233e2e8846900e6095402a80f30882119c1c183ad104e20e2063c5d113ce11a44d48299068e111c063875d0ec61b643ab87690b5e0974210888d0eb224444678239137e280439c8a0909ae1d9c3b5842b13c6286e13f81a71433029450ac02b0195280612788b2937f08e422387690b5e097421087630eba0d1c02082570e72282426b876714021daa4bbc0a50195233e22389a90ed216bc12e888d0eb224442e888cf0ec60c24181860f052e179439c84d70ed626fc4bb842b13c609ec13f80a50216032c0158a13034d25de4d484470ed2135c2f284210b5e22343ac825d0db21d8c3ae85d113ce11a41a38767141225c411f824712ee1db44f482b301ba020424d85750c0926fe4d484470ed216bc26b876b04ba01044df8a018856032c052827f13c705a40b989190ed926fe0388073010626a4223876909ae1dac2f284210b5e22343ac825d0ec61d742e889e7068e1d9c4ea8a09063a25c411f89770eda140c27389e90562126c09b898f0c0925de0b9891704fe069405389be92230b0c48882dd04f61d9c3b881690b7a17bc2eb85670a761db448c876a818f0a644f18a01018e094412689769417281c0404977847217444f38469068e111c5058421142a00ac0118081140e2234507873d0f1e1e544b581a714121e740b4817312ee1e62505c6ed0102281c5054a1584720d1c2238a15004a1b9c37086ed0db61b5c50486eb142f10ac0654a15888e223411c85d113ce11a41a38081140e283c39e879b0f1e1e545048799141b10ac05a80ca9413135c4ea897512e22742503c0dd056a07d407940c7853217444f38a011412278c1a3844706120c0c30782970bca031c01286e1004600a437686db0dae10842d7825d09ae032c377842b0dd622344ea831d12e20d9c28186f102e6245c13f81a50342029c044823f137f0b5401886310d05031e14c85d113c60c0c14b83090c1e280422389ed141e16bc063802b141a111c50785af0bca1744446879b09ae1e745038799142a140c4df4a15911a1e5439e825d13e61e7c0b9827f034e042c509c23f048e284616a8905920a01b2320c6c50c81281e2d7888d0e7a135c3ce878f068e0f844b881a502d205cc3cf850309fa281c19a827707f925c613689710bb9283e4468772818f174414c89e3140227b422380c7141b1084505c88d0f35031e2e8829913c628044f68303052e0c2430789e71412111c446873d0ee61e6c12e84d70f3a031c21580cb014a09fc0b4817312ef24643cf40c78ba227b4223888d0f36135c3ce825d0f2a1e3c3cc83e113aa0c7406385030f3e05cc13f897707360e4c2eb84a70b2e0fdc279497792ee11cc1fb896109e5031e4f689e7133611a41b3836d066a0d1406383f908e2282c078811f0c0a15d40404a0b88d203cc220846707060eb41038839045608bc27c4a0987460f7a503c88d0ee609743ca878f0e7a27cc13d827d02d205bc053882309f201b42b08a0387a6091c2c549e39402280c12882fb13c6281601289a493c717444f3844710fe22744f14a039402280c0118a010ba2279c2238a03004a1bb436d85af019610ac375888d0dba0b7437a847713c1280e2e889e7088e21fc44e860f061a0a5c4f1c941058627cc44687730f36278412e827b09ae278c0b489190f3928062e8846904aa010402a89ff813e0e8c233844101e527f6021829b060527ee2e88447111a27b437f49f98a5a175a4a0c5a9128127de210870e93eb05343b5491185860b74488877093db27a44f683ad08cd27ce44687730e7a1e7c4f8c25d122d27be2108417100527b64f3846913d2119c1d780f313d7232c10349e988820aca4f3c37d070a119a4f2c5ad0b5e1e024f1c79b0f4611dc3cc49e18586261437a887f0f45277e04f83af00aa11b24eec2dd0611276e3c888510e3d2766012802311a21b4a4d5c4271355275e14b830c92df097441e48b185ba076c18482b5049a095445848a3913a0204126830885331dd44b7873f0532228a418c25d0b5e22343c682b301460b0c41849d587c2105c1f948a393521d6c3d687a7088e1c8438088a309ae27543d848a38e021c844d4875b0f5a1e9c22388a313ab118422d842d071e0334052825d0b5e09f444682c313a71e34479c1db0561228e39089a90eb61b7c3d687ab0f4a0d1c22385d10f621084446878d13a623cc2eb839110eb16f423387b9088203cc02a88a310ea02024e9c4210f661c0412e85af0f4a0d1c223897113a20fcc1f087af0856274c0b4817312321ed24e9c27f034a029401580ce93a30e6c192868f0d1a1b3c366862f0c2e00044e5c16b03420694123803092e309b40a089a300020e6c31483250d161a424b7c44712de141c28487b50f6614ec4e5496f8eea16bc223888d0f1a26a43ad896f0e421c04230804512e1273607882b692e3) (ReplayFast.packedGroup 6 0x96c3008447111a1e4c3cd877304ba1e543c786dd0c2a1cf432a8309104e183c1e68945094e041423888ad04de27e42e986050ac216124fcc447111a1e543c7879b0ba211a42eb852d0a8226dc21a846707060ebc41c80f3041a2494207891d866a24740168830915b050413680010bb6268c31485c10b7e0c7c4564827911a1e543c7879b0f320f844ea831f0d3a11cc23c8945136e2604350869f0d961b3c30f8657000204840a08826936f175c2ed853104da0dec350869f0d961b3c30f865700020484413c16b005a069234ec4a706920fe232ac447018e269444686010f261cf43cd877304ba1e543c786dd04b617444f382c3119e22744f9827d04f61e8c4f0810d02d216f423a85ef0bae158428a8501066a25142a0891d06f600b434e8655024118562e889e7052e0c3418188cf113a183a300c0c704b618041288239134a111c30a802700521bb437286db0dae09741e684a70b1611c42b085010de2245c2b382c30c0a1bd230ac5d104aa093423489e70c2a282a300c25b0c021b4c2e88469133618544f68055060627a4079829b08ce03844c683ad1256056400a460184b6031c4d288270c021b6a4d2c42308421f82300c25d0ba211a42238601052e209c37386e10dca1b5c4d285970b3216f41f986f5063e0b744c089e90d42119c36583ad075e24ac30f8207027a00040e389b582d604ca4d2c827088e180414b86ed0ba21b5c37286e704ba0f344a284a7020a11c44d283090c1e26ae30285610b1608fc1238830934b00a401382c305ba245c37a86f112e717bc2b0850090eb24ac432c33109cd209e2e88469133618544f689e900aa119c07983a301c2277c01a83ad002a075c10346158ba2279c467887e8c03174412e89e706060b0c16d82d9119e09f404080a51349096e06387750f521c043d88447084616bc446878d04ba1eac3d285d108d2279c30a83cd128a135c25381050f6611c430082390b1a162c29885410ac2209c39f825b0c061ee423a85eb06f609ec350816b1069096e39f87ab0586089c13d825b02de020c418c06d024218ec32ac6cd0ca9209e2b086df0496094c0408a0705e20b0c3dc827b0ace05a442d87b48c0317442348447111a1e3436f899b0c020bf448080e1106118062e884690dbe279c223852d075a21d42eb42fd88d2279c4cd820b04060154078805903a6075c00a884101010a66079820b01c224020dcc055104e03ca063c9a90532031c17e86fb0dee06e4369870b06ae12ce223891086af0954126808110fe281a0dcc6d3088e06e414d830d0606182c385835712210d96039807105f10d5e43f805506ad0d6e4fc820686af111c07988270a5a175c2de87168373111c2e8870b1222116c1ab835b10fe0c2418184b713fe0c6418d89b503720d921abc3db06ad0d6e22d84b3096a0c2443f83578086277a17ec35705fa1d5c38d825d0eca1d7c216844710a20d6c11c88650e7222343ac8a1b02e61db430085bd0ee2182c16e887b8ae217f2300c75d068e175c2ed853b0ed6278c30048658eca1b643af842d088e093c12b8297008a02044328879016a12dc3b3887b12e50d6e223888d0eb20d6c2de877106c7182c4ee435b888e09741b187390eba0d1c2eb85db0a761dac1ad860194021d9a1adc42d13c609fc13d80a505860c24258835b01950d8e14b804510ca029418182c304f90bf617e83578b5e27944a086db0efe26aa17ec363088e10b417e8251136e095412683470daa1c74391871906ae02041b087370b7a26542eb853b14021cb405a848f1412101a1b1c447085a0bf412889b704aa093411c835706c6283c2168447111a1cf436e808114421e8c3058491097e1804511c3c50ac2162a510c88d0f1e10b41a385bd132a175c29d8a010f3202d42478407066a0cfc1b6879e936f0d1c3df877f0e9226dc12e860b100216f42ed85d70a761fd45108a010fd928861df83c1080e029413f816902e624643fc436385fa0944126825506ae276450543618c1622fa1abc42d088e0b0c17f82fb06c626dc43f8081113a283c08e8119097e21941ab836104ba111c44689f30f4609ec2de85ef02d2287e2b084fa936f0f041de84be86c70094011886485fb0bf41b189b6943b223438f49b786060c2414b860b096e12c42e8886b105210b41a384470e3a1c8c4db873704ba16f44ca85d70a761cc4500872d1412101c05280c504fe0dac0b985030e65282619a833f0e660db60b9856709e90d8e1b182fd06060a5c18484b1096e182c1b648d1857626521b6c347088e22343b9878f0f461cf412e85bd132a175c29d879d06da0314500835b0f310db621688d1014a09fc0b481730f3e140c48c836d0f3221ee18e89d486c70bf418484b706060a5c258860b085a111c1b18417141227fc1df877f0e9220043f6825d0b7a175c29d87f5080e031443d4a0986320c6c3e38365018a101a1b1c3630ef21dfc4ff4363885a0d1c223825d14120efc3df8749100216f42eb853b0fea21ec01580c5143a0c741b185030ff205cc4b881a4943b0efc4ea84070fd921ee21688d110f60294281827f02e61fe2504c42d068e111c4ff8319061e0c6c3ed874306ca16f44ca80c50bae101c29d87c71403275413689d093ff23cc42849fd888e22344ed440d867e103217ec9d905f921ae1be838508d90bf6223888d0ba2))) (q (q (ReplayFast.packedGroup 6 0x8410481d7002918061258253116512ce2de82c305d20bac4c285ef010211ec23a856b0106217a258c4470ba2031c36f825b0f7216f42eb853b0f6614b44f3899b096227a423383af053112c629682e905d6020402a829884b7279c4cd82ed05620acc46089e903ae242407880e108ce00541d483a3037207cc04d80208373082c00c89de818f26a40dc871b018e26a40dc87610eae16bc3b286d90ebe1d8c3ae875b04b6111c23088510a2622343ac84b30c1612d425887710b7a26542eb852d0a7615043b588230c020c0c11c826d0df6034c01581a90e7206dc0d8803910c918062d7842304ba1d8c3ae826d0df60a5c39c89ab0ece27e4052827f02d605cc25bc0010c521a2c35386bb06f6133c1f185a2896716bc211888d0eb2144c12e87650db21d8c3ae84b30ee216f44ca85d70a82208c1848307047209b437d82970e720d2c0d081a90ece05ac0b7802d085200044df861b05a21872259c423111a1d6412e87630eba0b741848307047222dc3b386fb052e1ce4456834b04dd0d8615d871e837306e4063825b0c021bdc25987070e160d821f7c0a5081d0d861b086d306ad0d8636984230e0a214449688270c1622c20dcc25b018e111c30081b90ef6283c38e877f0db60d5c3bf877910a2076c4e6892d040214b42a8813d12721e120dcc60104b6031c22381b908460d84446879286c3108c39384230dca1f7c1ab84230fbe1ef442881db139a24b4100852d0aa204f43f183ef09c106e6300825b018e111c44681b90fbe1b943c9872706ae1f7c3de885103b62734223892d040214b42a8813d0bae248c3f141b9888e2234300825b018e06e43cb86dd06c208e4128824d04aa1cf404084b70f46182c44e88be896f22343ca878f0b7a26542eb834b0f3210a424780b5115a27e21b0c4470b5e06e444687910f2e276c36e825d06c20a5c25b860b06120b0c13d89f302d215c42fd88ff0a0112de22385af111a06e42e8825d143a0d8414b873d0f2e276c289845b0f2a1e3c3c886dd0f46209c2de89950bae14ec2a0879d13561e644568429137e0b0c18484b7096227e405a80b1018a24044ef820303aa02024fcc0cb080e00ac19a81a90b060d4a4dfc27d0bde02942c089b086c30c0c18682c3096a26fc13e41b9888e06e437186e90daa21440ed83610472094436b89f90dea27ee16e82b093f3008c37086e7004a26541a586eb08db10a406543618dd2111c36a86e310a2144c01186e10dce009406480cb052e12d421486d706121bac16e89d50dea0c7c2de89951356175a0dcc5d1037221ac23687370c160b74184825506c111b622387290e46174443585bd132a175c298854108da08e4128824d04aa1c6404089ab0e5a09b421480b5136328540d4446d888e16bc2e8886b0e461ca42de85d70a621504411853b0e6214b44ca872506120c0c25b84b509620a5c38c89ab0e5a26c423682070416074c480808101ce02c408f49b1936211b61d789e908d926c604f80c5081126ae2d7834b047e091c2c085ed105b11fc23e885e904716f412e82c310fe09f42f78985010615ac086806d0c8618fc34586cb0d4e19241bd847d015506e60dc82551046182c16e89b106c30b7430583611145208e0dc8251047216bc12e844706ae0f0c1e083b3077e1efc4008749132a0d2c3f68429080e029413f816902e60d8e28087f8869716bc1f089d504da06a40d0802d069605bc1fe80a7104601b20dcc3630b5e111c0dc87c3100216f42eb852d0a761fd441682970e9226ac14c80f1056526ae2d785bd0bae1efc1d9825d058627ec13e827b0bde2614214816f0afe04343f683f706a6208c016806c905b0c0c18684b513f506e62d7845b088e209c0dc8309060612dc25a84b1052e24b418c838b00260c6c3a187db0b7a175c29d87cf105a03c415a81d303ee15ec0c784e70a02143a416c5410a6216f43e0831b061e17440798207041603740e9813d0102277c01580c5034a06a4203816b0b021f1c00085ed08fa20b2496c85103b6273410341b9837221fa413c4470a5a175c2cc85bd07e61f6c19088510aa22062300c25b018e111c3d387ad0f521c84428888d0f1a076c4e68601041214b42a885d70f66165c496460188461b7c3d3813d01e6038448087b305fb0c844e783f284b7031c4d4825b0eae1bec4d4875b0ed2111c4d2888d0eb21d8417e82dd0c0208e434fc3cd094e162c23886558ac21812300c9a9088e22343ac875b05ba1d8c18182970e720f344a284a7020a11c44d542fd934a26a43b484470ec2135c3b5825d0b5e1d8c3ae87710b7a175c17e8239079a25142a08531094e162c08284750ac2159c2f5856b06f61db413d869f02d21b3c28084f90c7a0cd4282806d06a600b439c42fd93521da422389a50ee216f42eb85d10eb622343ac87610db21d8c3ae89e70c1e0c241e689450a8214c443f84a7020a020c23a812106f618ac32e425b8c0216bc063877b1282164c12d89a5088e174437e8a0f05ba1b6c23489e71336111c4f48467075a0ebc07980dd01c20fcc19087851202254c17e461586060c3416e860e8c03185411c8447018e269444686010f26096c3cd83cd0b1615842c68541094e11c42e889e70dba0954126808101fe2514128873d0ee61e543c786550c0a1e8c2de8475136d18563008447111a1bfc06389a50ba2) (ReplayFast.packedGroup 6 0xa64226845504f617bc0b58565105d274e2e189cd857617624dbc7c90fde1e0c43a879a9327260c44e825b05860a5c4c980f701aa045417c822d040604f40ad89b7137f1e8c3ce853b05320fc4270499381fa2504161852d03fe03dc06a811505f208c40de81bb008a264c4dbc25f0b860aec15349938f461e4c2de85ef11c6159c136879f127214143ce493784ba09ea484c5d10c1d0bce250860e84b7260c43f40f581ea1c820d6c1ad0191067e22885da81eb03d43c6819f09621ec44c9870081eb03d40638937121203f207ac72104b61e3415d85c3033e031c07a878d0f561e944d487b881eb1b7c3d680f505e526a615d85a912a226524cdc09701f924de49b8700925b167c26d465f81760a2230bc6211259054600081510c2e1b3432f4937926e1e3425887b1033e264e4c9888d0f561e944a8c455089a0fa44a849938b5216b43dc87af016e10a4246840892a30aec2e1825f0b461764137812d0a2e20ba07ac2c30f1a015412f885d01e924de39086df0f5a1e9c063893704b7067c36f87ad018e0ba4175825a926f0d2c310c62101f9067e390819f0e0124b6101820b03ae016400a851b81c20aca0cfc775033e146c3c687ab0f4a21d228dc51b11a224260fa82b091a3031c07e451b8f561e9428d88750f19232e052816904fd21d615d85c304ba16bc4468903089a11541f485a30bb209bc09689610a6221ae00084cf0c521a2c35d484187da223236ec08103a60ac22fac1d705610d2e1a589830bea07dc15845f593d603e228dc6df0f5a1e9c06386dd0a3617d236ec0c7130517d61a585f50c4307e415845f581f2232c100434b841601541a5451b8bea0ac21a5c20b040601640e981d70102005406e8840833f067c16187750f4a031c1a5878d044b16bc446844d044912c6228888c8697089c36f87ad0696096a234c5570aa20e3a1a5c11501f207d415b42258576170c12e827d054a0a9c137812b020e06e606c80010c4219420cfc1b9033e12c20dcc775058616bc3d587a503ce113422a819f0f1a0974234419f8eea067c36f87ad018e17444c188b90c21067e28d84b10a36089439f82c304ba16bc36f87ad0f561e94063886b0dba09ec13e898311721ee44ca898508e212ec21684290f521ebc0dc819f069521ae28d82250e7e0b0c12e85af0dbe1eb43d587a5018e1ec4210891704f6260c3da816911721ee42de89850bde11d423b847b0bae1ebc2a0857f0a7612bc3d989b712321ea2234c46904f51b76208841709761ebc238848d130a1ee2112c0c70a361b74250822509611b7616185af04ba1ec413d81690a3622343c686df0f5a1e9c06389890dba015402c88b90f7216f44c285ef08ee175c2b387af0a5a14ec3da87b30a0a246443a46dd81f218ae15682008a370b0c12e85af0f561e940f380c708a2113422a827b08d208943c644698b860aec152826f0bb204ac10b851b039a0dec3158670844b1ec416185af0dbe1eb41128471023a26143dc82ef04b7260c0404225897612f4216898301fa01741ee41b988e212ec25e8429078a25443d740c79352031c0dc875b0df621ac46883010472111c12d87650db211a439c82250c1612d436e8770844b111c12d88d110d60c042e8888d0eb227a414382b108ce089409c838303c5234646886fa91ff11c420248d1888e096c458c293060522562df85310bad21ae37d844704b6209e149830688d30a4c12b824f010202cc06481ad0509096e17182d70ee223443ac41b9818e06e4234825a817b02f414444698dee1744234824d088e0954458886b05262814413808090530a4c144461d875a0ebc103446988d21bda259c025004e0a3a234c29306060b5c2e8886b105227f42344357852a225212dc7210373031c0dc825b0966111c30e8251049a0954458823906ae1d24385844705260c1c30584b510021b762de86dd0bb523d605b84068dbb09b449b80d286af111c30e824d04aa22c41ab82930db90d5e223861d049a09544588307096a23d403b88bf06ae1bfa47ac081119f00940138284917f02cc06648b185ae0b8444688518f2e264a30ec4470c3a0c0c149870b111a1b7637f870513fd1876223888d05ae1bfc16b87970dba0b7c02a845b05260c3425a80f3124a033212dc1b90f5a1e9c428861d0f5a06e412d82270f4e214406384471162015425886df0f4e076c17682b70f72038414c852d0a76082448087b291631b7c3d680c7088e020417584b090cb0114069425b83721eb43d3885104b618764e984b3888e223212dc1b9018e1eb43d386df08b6111c12d852d12120a643dc82ed05e61e3402a825f057623d410042998b7a175a12dc7ad0f4e111c49684b08373031c12d81b9088e0a6412a824d0ba2279c223808105be187425948278526208a259c4b31222208e05982888c3b09542e889e71181180637c814d0e2106e612d80c7088e06e414cc299111a1b7214cc027004a0b5c14741b984b6031c22381b905320c0c259c29312210a662e889e7119e0b7a0dcc5d105ae27a4181829108ce0ebc1d68207125604dc1d1899b13da0a640dc816284b7111c12d84b1911a1e3212dc5d1018e1b7c12d87b90b5216f43d887ab0f4a279c4cd84470bae150429884b1096627a423383a9075e08e42de85d70a761ecc29689950dbe180439f826d01e606a4070802b1202)) (q (ReplayFast.packedGroup 6 0xe2e305830a844b182c24684ba841b1c8c394871f111a21d44d484510e3a1cdc39782e30c160c2c14986f683a3031439580c50dee03d40e8829305ae0c0a0e8c0c501ea0e2c112820d03a21c72187c33f12c9074620b84230b7a097439187290e4e1cb4187861f0e320fb42eb85db0a8214c429d826d03a21cc416784d702d205cc48c8732841b16f41c5829d03ce1c74391872904ba0c3c30f87190c52265414c826d0a8214c429d81d1041a0b3c2d183f313a226ac26b817302d621aa314c25d0e521c8c314826f11c618860a08531000220ac310462984ba09b4321823f02de068230fc25d052e0c0c161887f04fa00fc2e9c0a50191135e13f81a1034a02ac044864b099b190403644b7800223ac323438b8b5e1c72112c0f5018a0894210873713ba182c397422581ea0a740f3871d0e461ca439b825d13ba0b7430583030e5e0a5c228871909ae08941c585d304de22b44b8438b88a216641f9825d12ea08fc1c58a13021e040c254438b8b7e09ec48b816b000218a434586a70d9226042b783cb0b090896391872909ae114412e87370bb6175c13685410a62074410683f313a20f344a284a7020611c450986550b1508362ce83e306f61a8435386cb0d16187c338800102d604cc10c81ce83a309ec48b816b096d0316062870b044a03d406380c5071608341818291099a0c2430587170b7a1bfc12f82bb0bb209bc296813d0c0203f407b87051256080c02a805903a118f62f78587047e18f2310c44d0c4118f62f68587021e091c30ac90505a513361c580c50c2a2234228870e8717089406388d4844b0314385822484b71fe428284f6844b031437e825b099a031431e80f50612182c062838b0dba0b2411246dd818a1bfa30dc61b000118f616186ff044b1c0c112425b818e03d412d86dc8c2f024433944cd818a03d406384cd13ce1bfc2d784b1111a1f243f789508c2b1e6c2bbc4511221133612d830305361c144c48616818b03d406380c507661efc266877f05260c0c17182d7100226a43cb44cd8f7e0ecc26688750f2d133612e85af0f7e0ecc3e183bd078215dc25e84b90c1610b421488010fbe1fb42de83e1061e168c30a87490f220b3c07e80f700b2038400a81d7099a080c09e890112ae1fd2266c52d0532113422a863d07a2133403647918e920f8412e85af0b7a168c3df83bf078609ec48b85ef02d205ac3fc856509f61444268886a8d771a2c31480008c4311541bd46158b5e0f041de85770972104425e842d0fbe182c40085bd08521fb412e87c3052e262418182c304f609f44c285ef02d20fdc2b381bd03761fe4282802b0fea0c841a8457784ba16bc1e083c30ba2185414b87490aee0c24302860e8aef0efc1e18469858609ec48b836382d20d8a062c0f5018e03141498303041b260c16f40e38ace17ba062c0f5018e1aec1848303052e038c30580c5041a1df43bb878b13521dca106c46912820834420820d082e108c20887910e7a1e4c3cc89830aee26fc07e80f700ba01640e8820312020284065888f005624343cf420d84ba0e2c2de820d0592223411283e906970c5c2d1420d84ba0d2c4c1838b061e16f43c8878f0f2a15dc4df84d101fa03dc02e805913d60744040826f0406083448086430142175c2a085310c4228044e887930f320fcc216888f0b3a1e7c2b388528c431e543c783471356012423687988aef1e4409e814d041624ac101879d00b203dc0e8c9eb03a20202234c9410a5a260c2bb846913a61e422bbc78b0ee616f44e6446984ba14b407b834b07160a64471830f057609b43c78795137e190c234820d01be02021c5c7ff0fb221d43d1434b8e7a1d043a38874861f0b4413e810d130903164a081e7053a18841a5838b0012004c3bc87db130620ec07b80dd0102074c101816309a20c3c2088423082e1ef43e38577111e140c06288808aef064c2bb8236861f09742de874311660b4410687c1061e09bc32185d70a8214c442e89d107e616741f1837b0d421a9c365868b0c3e19c400089b5839e26d242ec25d0e861f04187800906fe0d1c4d583dd00921f1c21484b9019611c405285ed10ba09fa321c5bd089a11542ea83e90c7a168c266806d048e022c0d444cd8c8618fc34586cb0d4e187c1bd84cd00012426052840a8c7b16142c68565048e217a071c0f50d760c0c14b80c713be18f448489b71306114450784b10f22135c3ce80fd01ee017402c89eb01020744101890101c60e3c2b9852a93d7037c06d838f002a24040ec820283a307540e8838f01c6005226bc45109ad279e3c18451141d18f6296863d13a61e6a31ec52d08a210844c98a0f111a16643c8878f0f2a1cf426b83f30f3a25d423480fd01ee08fc12380e300b2005409380010c52186c34586cf0d4e18f44c0806d0796226408284a693bf1aec06386dd930603dc06e86dc93b711c4302499388a2175a484c0f50d76242418448b384f617bc42ec1690ac208da41dc13d0406074c45946bb81ea031c16186bb04be170c15d885c8d77096c4c1889d1326276c4a082c30ee61e8c3c7873d04ba16f413d827d122e27842f7816b021a15944ef89bf00021344314861b0d161b3c35d8647099e20ec05549df827a080c1168081022a03da42ec85d01ed276e4c98983113a250412d82c30a5a274c3b987a30f1e1e5439e825d0b7a) (ReplayFast.packedGroup 6 0x29a616382c50c4d299e02f80fc94cb299437f40f5913a28bc07a484b84aa212a4c0c4c51301299646985c30e061c2412f82bb04de188644686210bb1298e080810d0951298613387c2842b087c10a81a094bf131426c492984c624a252ec59d09e5296e49f84c710692966391885e94af114414c4a55859217ba529c3e307e5294611c8586949f04b42d14a4d8aca17ba525c33f080929261618288948f1154522c5410bad290e1da83b9094d290618a831107e528fe0858107055528f61da83bb0b09289e2638a2691a7234c37c4a3b8ac613ba09fc13f147305ac0d040f581ea228a51bc1a90252069a469c8d30e2928d6163827c93cf26f44f3853d0d4928ce360856e945b0b8c1434a218ac214aa4e6c7fd00260024008872491a7288437f89cd0bc617242d4852d0e161c2438185a50e22180448f84db09c21bec4e784c506460c842ac85530d1a10d4009800911a5273638b85e30e161b4c48f86fb0e021bdc07e89cd145928c62d688dc945f08e41844a2d80aa22741844a2194421bfa515c2d1059e253a514c5a50f39289e0a184da94432884380860d0e1e16a44f989eb0b921c2438186f701ee03544fe85a50e2218044f689bd0c3620d44a7893f048e14f44954a258b4a1802511c3d30b1524ae2c6892b07a6253a510c7170c121c0250ec34b04c61dda50dc4490951181e30386090c1a204a303c6070f7128561da83bb0b15283e000867c8d1b25b430c86bb0d1a282e13387c3064928263ff86090f551ab61e5844f094d115e31286ad08ad281e30d8660940316943d949ff8b4a20624fec3e3089211d421e49b78b9204344db49f9820604142f849f587760ee42f6434b862a0d2a4f6c26713d927ce2e4847b136d27b60a184c7139e168a495c58d0b0e0f2c49549eb8b920b2c2b585ee93cf26f427083230d491afe3a486be93bf158427c49d18a7a24fa35fc0090026004435f49cd83fa03f24e4c471137f159c2d885ec937b14bc26284da936f0b342f849ab861a0c1c1708952920b1eb448248b3801222ca4d4c14913e9263e19a856109ed262629e858c9303052c26d49758a4a15e24b8c77f0026002400886e292cb172445449638b92038a4b0c32109b9255e35d89518892113c4b64945879e0f1c486492b8aca1a92454c5b31151038e2d880e29243189c34a833a918700244614911878a1632486c47508f6217a46fc00911bd2416009801100121b52480c53f127123ae1e5885e91cf11c419a840691c31484337c0010cde073246fc01100261ae2438c0d910e202aa469c0110e09230e009801110cd22ce00980110d9906e621d81b8915b0edc424833c910314fc2c6487d80e2096243cc5b504f521d62b884f68187044c05080c2835f05a413f80a5019606bc066485d8ae214aa411c2d705260c0c411895290b3094414b830290831fc420d87ec8fb7109438347d784c220d23e9c7a705651f3e17682b08f9700dc04f42af849a095415747c7898a168a3e1c4c70b450abe43f82af01011f0638c814d0e611ef612e827c8f4f03a41c4477983a6075c35a80808ebf1eb40ed80090f5a075c0ed80110da91d0e2dc88408ddb10944a240158dda0052392c6f30ebd1c1636987048dc71b6c3a146d58dbe1c92368c6eb0da11b3e37886ce8d9b1b5436646cb8dde1b2a362c6f50d891afe36b86be8d731b6435c46b78dca1ada350c3bf0d410e3e374838e8d171b9c345431b80520c6a2fbc2350bed19060138640868b0efc1a24341877e0d021a1c3bf06851ad637486b4867b0edc19e433b876e0cea19cc3b706710cf6189833c86770c4c19d433986260ce21c7c6e3071d004e009838e801300241c7401180220e3a00ac7cb00291d7e3eb80148e0b1c1400a47438ef20052392c7a700291b463e380148d9f1f4c00a46cd8e4a0052365c7cf00291b163ed80148d7f1d0c00a46b98ebe005235bc7bd00291ad63e180148d171f0400a43898712005218dc31b00290dfe1bf801486330c6400a46898d161a2233fc68b0cfd19d634586748ccf1a2c333465d8d161972326c68b0c9918e634586388c671a2c319437b8d6a0dea000c6b500011a6635a86988c471b14311463b8d9618ea331c6cb0cc5192636586488d2b1b2c34a46a58d9e230a30dc6cf0c351a3e36786be8cef1b3c347463f8d9e19da036c6cd00d9173e36885ce899f1ae4267463b8d6e133a1bdc6a506f501b631d806c8c4f18fc03640018c4e0002311c623000117de2fb85250af5210618f89628d3b106434e483f8a0626f241dc02510f120ae18b89608f230f0c470433391020cca1d8c465076105e62dc81788dbb14144e446a78aa62482350c31b11cd19c613188d28cab0a4443e44cf862e133a192c311064915be1dd856e890b0ee4242448187721202241c3b909050f561da83d48c870bb4302433186320cc2024c0230091011e011804687bb0ef41ee43df877a0f7a060c0250181030e01280c2817f009405f4641845620fa0cac0270329064601381908af30f0c2bc418f804e063a0cbc027032d12761e0849c865f0c64197457b878615ea2bec3c30af9127e1e0849e89370f0424d434586360d121a0c31b0681064e013819286870c6c1a14629845e263a106c3c111bd0746012885881eb227430584910c06288c25e40c581ea03140e8820c8c3f159c26bc4c309e1)))) (q (q (ReplayFast.packedGroup 6 0x2c8c3b24b6f8c122c324fdc1691655185e26185ab0f5a0ecc0f381d702a617d412889fb05860b5c10188010efe14b42b3825d04fa05e42f985870b0a043430b48b9846a15f2457ca9110fe0c1a140c14d102909e6140859504f108c645781d704621f3c2e888b90b4d0d6e0eb8231001a22bc45c87cf055e2dbc07e844706b52dbe4fd85970b7a2dac40c4b6d937a25b24c8c59f0b2209ea4c6c9910be1229e520861a8f9f22bc0eb8231117226344fd87b3131a075c158823105e2229c3e789fb115e079c14e87b716da082409e873f0f4a083c3ba44b7896e02a24c6c98d115e075c11888b903ce0a743db87b90f660ac415b82c3022a229c39f8b6d040e08e42d487a50f561edc0a689bd16de004c51085870bde14f42cd85c704de189433d82c096df119407e498d801a22bc0eb823111720a7409382af131a081c5b681e70faa205c3a98b6b141e2b8a118c2310be9262e0c1898a914f00344c68253114d2dae10382010a5a04f426d48b982ae08242a88b6a8463075c00688af00ba0154009887f11720adc08a88c105ee08c411a81ff0a552db62ac855300252dae2ab801296d314ec2704967805a259a43cc2c910f122be07288ae96cf03e402a88a296cb091c11f890c96c7171c23a85ed0afe129a5b0c3e108ee16cc1fc4b5f84be0afc154826f03d217625aec1e1056d2d6e07280f896b301641054b578be208842f64b5583be0ac25a9c1d304012d4607282b2969f149c15849c180a203f204dc023061a0c1c113809b13812d3622985dc9697050441a4b4988ee0fe4569833b006218cc34d4b4791ae245a4c5c1531315277e0b489de968b03942224b43852e2d0601f80c894fb0c4c53e40e9801603a259fc45113291a36188868c8c7b27d431e474386221d0a4a2c3b912892af61dd8abc91d70ed44754acb87722b2a410c5bb104120de2dc8836905b0ee4416490d8772243259cc2ff167129f61dc8a7c96370a4458d4b2d85222cb2560c5c7158129663948a5891e310ac4784b058a0a2c12023c291008d2ad611f8ab48757140c1d549fd8b8e27f2518c4171461237e3b288de91871e5c46146a180521a821a2c02906890d0e0148342967b035407882ab038e081a59dc0fd01ee016407086c4953b20040048a9c94770f8c35d8a3a96730c041118285166f04e40c84a3b8d3625b419c8a3a966b10fc24f4b3389862582598c1db056d2c461e6834e953b200400980110d891f4e2a985e283e7014c00c81f3013d03a6074800f000a0e343e98b11056d0ff619b8a9d07f92cbe0c4865490e70624283887294fb11dc23a8a7c965b0c1c54882de8cab141427e40478caa06141278047003206f21a0c0290681011e03980470ca902f616f80bd01012cae16b8286965306141748286964f095c01b81c4964b02ec2074523814a267a0e5c5630396148a591c53f029e23b2590c025004e0a2a52eca5d07f92c7e15d82b90edd2c760a288348183150c47140a18142030258dc2d705120a1c0c2830304ae020408981668c8b0fcc53183250c8a02a258cc15d03892c5e2de80e2962b104c22884770b7a175c253857f14e92c4e1648962962308b40f14b0f8b6a28ac4a7847b0be1187e2d8861e961b0f0c1e085fa8183044c060435989f20d642804b0b891217fa584c005001e058a583c1bd01360702582c15d02aa0c6c27e48b38e5622ca27fc507067e13fa118c22d046204ea581c3bf0782103a580c25d04dd15262a482bf029e2b1a107c25d12de0b0433c867b106a19b44de816b098e04cc0d0820f039d2bfe0c4828a95fb05a40dd4afb815e0a2a57cc3cd094d296e2628a5a95ef159c2784af5852e095c12782df01020a36059828c95e718242ff4af184ae0c0a577c90b0b361762445c29704a2222a576c52d15d7111c2f14ae995c6136a573c53f0eb12b962ba82e50bf9224614a889095c7167c41e4ae184de167c26e4adf828e20d256ec14d09c12b6e05680c895b303dc07983af00bd0eae48c8a7312bd007600e83ab06612b5e044808b0b192b56171830695a7022c04384ac906f245c0b9859f09e114e62df85390bb114d60b7816b106d02fe08d80be828714d40a1882e95a3112c2e085da959f176c2ec839f089624fa566c2c306052b2e23c847310bd2b26052828a958f24b41374ac58a762a62561c14d03412b0623e85b30ace17b255fc5310b7e176255ec56b0aca217a55dc3cd11912ae6100852703c92ade0b484f4956b15a42c54ab38b62159c4a64ab18b2e175a557c18b051d2ab61e684ac9557038c2cb84ee955305240d44aa7866e13d231ac06d0c6a0132550c5c515412a961f083f893a314bc4e84aa38ace038c2f985c512192a862e3885e953f02942034a9d8b3a13ba54dc5c70bd923ae1e988ea953305344764a97879a162a54ac53f0b0d2a4e2cc8a749523095c1864a0f941e0b02547c2350af12a360ab815f10492a2e3b985c30f112a2613f827b0c46042c543c64b01552a163498338950708ac09c81e2950315fc1a74a7f912e1e8253ec33914f71a5449f484989e213bc0b88849067129e62cd85ee91f30a4c16f82870512063447c49818a6e2602132c2650c3529de2b985fc94eb16cc23b85ec931f16cc1fc898f0bd929ce119818e94e313642ce83f294df150c2ec40f58c1603d2536c51d0b4529ae13182c9122d) (q (ReplayFast.packedGroup 6 0x1e5e38c87970e71278602080d2935701040404987852a2bfa4b0c039019d254e2c8896090e705a419a8a1e817b124c2ff4047852206244a188730a0a2c140238b0701791a8628086a109f123e63048ad491cf202415d879891ab1edc15d878c91a3002c001800d0da9230622e846512e122be05288e68d530a4435480271655228e2d585ad100d0ece0c482e30765227e30588b680af015c07e489d8b4a207a43fc0110012004c00a483b81ba183c06248238b4a206a400c2bb04dd1ff62b885008ff3004400980090d9d1fd62b888848fe3292c3da47ed8b561ed23efc5ad0f5d1f3e2d487b88f7f204c23187368f5b16943f3479788ba154c35f477f82d21d9616182848e9326ec4d48738817f02fc202472b895e10dc2424017802e22ba118c01704610d6e00b835a8137005c04d42f5802e0bd2385c01716cd1ba600b87ce8d6b005c57a46a9802e2c6a05ec01701791a1e00b8b2c81eb005c07a463d802e23e230bc0171355002600b80088023005c008460f802e254a157c017055d004e00b80128ab7005c41142df802e0b7a26ac01711450fbe00b889c8787005c41d43c1802e27821abc01706ad0efe00b88d4877b005c44f4395802e23021c3c01710fd020600b8080870b1dc415f881e86fb03cc07e844101dd08361068408865b017430e80fc85131edc15f875a82bf155c0af832d09cd096e582891483c712a41ca84ac802f005c12d87fd161a16a440086090f59005e00b87ac836f0cdc588407f8116162a03ec5c9054d005e12d87fd002e2dbc4004017802e0b0c1c283bf00fe01f41e185e5036e1e5c17c89630ff2062428041b7802e06dc3f682c305ae1dfc14487bc836f06dc12d87fd07820ef45ba84d4836f005c16183bf07861fc44b288ef0f2e1fe416b877f159a24da00bc1b70f2e1c2c1c2825b0ffa005c03f838710b20ac40f18b8d0c2d083e35d869a836f1c2c12d87fd06fa1dfc10783ef0f7a02941c2829704b61ff410783bf0786156c18383030c1206dc40084fb12c61fe22adc385052e03221f7c37d0efe05a42ad83ef0f2d156e3858385070e0ac442c8a8287df096c3fe8263041e09ea1bec25b0ffa2e24400838505220df43fc856707de05a426b8b7087df0e141d9c291050d0df64a3838485130294581425b84b620043d68289111a096c40087ad077a0f0422384510fe2182c25e425b8ba20e141df83bd07820f0c2f283ef0c1e0df438580c7097210a421687ed0fbe0ecc12d437d8ba21eb41c2838706fa1fd42ad853b11c60a6415f82bb088e1d94395879704a203f402c89870dd111a612880c487df031c38585bd0f5a0e141de83c1097a1fc44c985430eca09444eb43b38ace16a42de87ad070a107419b83fd09ea038c052816904ee0b0c3bf829105090e1600b874886f70cdc1fc43638a82177203ac05901f5005e03a80170f2d01d61bd877f04ba16bc1df83c308d201d4159401780ea005c1c2838706fa0d8c446437b80ea005c1c2838706fa1eb41bd82bb02ce230a1bdc01716f201d41c2838706fa176c1b1c44701ee22ca169c2c3056501d603a84d485130e1c1c2837d11860f041e182dd0c0901d61c3838506fa2d7c4618b73077e0f0c03a877f05120b0c4f88363126d0a261c3838506fa2d7c46182d305121d92169c0170a860fba144c387070a0df45af88c301c20a242fa86b48513005c0c5c05911a101d61c3838506fa2d7c46187ad05ae0e1c1c2837d16be230c1e183c10c86200400b8b7904e22dcc070870b0ba206643df83b300fe01d414983070606183c11c825909420a2405b87ed03161fe42b380e3137e18f42c5810f08fa1504298837b0c321a1c35482d300c6087455383d483170a1c0b4818b034e1ad4015805901a612d407e4b7387820f0c2d485af16ee20025afc0d5002e170c3df825f05762d7c15482a7157e09bc09582190cdd25762e182bb12050fbe00b83c10786052415f88e31002190c4ae877e841f0f041e182c305922dcc40040178ffa16941f780170efe0f0c3df83bf0fea0534107824316460d8c5614acd82d21402420c13f0b1a06a44bf83cd07a61916316803089ab0e1c1c2837d11650fbe00b877f04ba16bc3d687fd070a0e1c1de83c106fa135440082c90b920fbc2f887ed08ee1fc45ba88b289ab1eb45b787fc802f2e3c3cb82710f5a1ff40cc8385070e0ef41e0837d16de20042d485c90e160a4c4598b750fe2210412f89f3002e1fb42d48a750aca159c23b87bf07660f843568a310b4602a426a864d12a113562d4847714620f844ea8acd0d3a08e45a4864509aa06a200bc3bf070a01f403a83c1164a02dc5c580ef019210ac079801700912e3e3d687fd05ae16943fa814d0e160a4c14381690d4606825c6c3bf078604e42804b8b877e0f0447a4b8987820f0c3024b8780b203f25c2c599137d2e0e2638132831f04e40c743ff814a0ffa5c0c0310c62189a420c8410e152d660b982788ef305645ac46e98dd201f403a86b50ef2054c10143ef877e0f041f7827c96ff08440d24acd959a22a2420c3bf078210444204b7d85ae0c1a586c5a9161a2002420c8f510812dee0a681a496f30e141c383c106fa0f0c2e185bd1186190c40042f78bca0bda5bbc6430efd21e613188788c2f185c3fc4b758c1a118c25e4b738c12180a30bc61716e316943fa46178c2e) (ReplayFast.packedGroup 6 0x21743d742e985d21e342e489b1084213a42b6893105d61eba4d8c7b711aa2cfa175c9bf08e2101c19a8a4885d313a409c842109d215b41748a370f5226c43d742e985d60ba448180ca949711d450d4a498ace13bc27a859702d2038c161828e946f0d0c49d456d8ada1ee2516c12909e527965918770914317242f7456d8f6215b4450847108ee1ebc05b842b12430d0c20748a19142029405b8a310f5d1dfe1fc85990b3a17c43bf84f29143248414a88a1085e011406448a192420a5452488a0925f00e406448a1924217c42e4878d052a2c84450892f05d62d0404049b1866e1a8a4d6c2b1050e25661158b36924315b449087b90f621edc2de87ab082225643d7847708a226aa4acc5bd0f56104405b842b068611444ac89ab96ae12a425389f912af023c418494195a606a23e2c313062a1f1423b83f8924310442b689210f5e24c63d887b908ee09c451889411261254e53a84eb0b45250639f87b50b4a1ecc0a683f110ed24c625484a714c602a404786490cb20482490c7b10e7e1e943d5841108561f7e3ef87a8920f21743b348c188ca2a7209cc1391181240e01189aa82730a3c09c82b0919f117407b48cd86fa045407948c1851e0ac4115819090bb11dc51847cf8f5e11dc0c487cf0b322b241fd456d8f621ee42b6885d0f5e11dc14a818905160294518485d852a26b23e7c18911520b0c143456d8f621ee420887a50f5613a4138856d0f5210ac3d784770d4628c419d86930d361934054810102161f3c2e288a88adb1ec42b687b90e7e2cfc3db841110b9228e0a68a008adb1ec43dc873f08221e943d584e904e215b4451834708561ebc23b86a314620cec349869b0f9e19342e288a9021602a245bc4510fd9228e39f87b10f5215b445187b708a21bb2451c4110f6221d63d4885d8f4a1eac3efc4b3140115b63d887b9082213a4138856d068e10ac3d784770d4628c419d81010d361934054456d8f6210442748271085e1ea41fa856d00c602340168967146e1f7c0d3456d8f621ee43d5856d0f1a27cc090865b13d613322b6c4110f621ea43dc87a50f5612cc3d9842f0ada11ec0818827930a1fb62d287b68adb10443d287ab07ea13a409086590cae196c32e86950c7e133419e87ed0f6e16f45ab8475094a0d3c18f896d0ada17bc109821d169606823f6c29d0ba20b040a4823b042a2a5a3efc17f067a1a6634c86648f9f12a40f184490d491a8e23b8aa48b230edc49044b3864205341b343b388ca016c07e436789ba0bf41adc4c5098e255a112c225119a0202197c0fd004211941974225831a0ba4147418b8176083405140578032007c1b34047808e228c2d585af0f0e1c4c05b89310fbe1fb4023c5af0f9e015c0c5804713ca1bf439d848d08520ecc1ad82970c16089425f83a315220f720c5c5af0f9e011c37e80570e76062c3c4835b096616443c144b3857612cc16e87728b1f00ac06444b3857e21643ab435b8b5e1dd4023c6a303161f3c2c7882703120d6c1718291050a233c05b80470e2a1c442598902904f1a8c02b87cf0df202dc39f87df85c620a2371c35111b600ba351c0570f9e16b4386874b052a062451687de831716bc0c587cf13ca1bf402b873b0db61dd43048ae5052e1a8c17382f506191a8e48383bf961a17fa1d9c42b067e0114283830f10ea0dac1d08971092610120c5c7cf031602f41adc18b0fbe02dc4c380570e7d062e3e780570df20ecc380405786b6015c1df87cf031616bc4f286fd0f1210a4063822486b70efc3e782e30b5a062c30588270c160b8c45b870c8317015c2d786a30f061e242c883bf0f9e16bc15d82bf0ee61c743ab82dd06b6146c0c586e28d4721741df87cf05c60a4c46080b7050a05a4064802b0d46069a460c5ad00ae202440185910f9e0efc171885d0526233c02b85ad118202dc41448c19012239c15f855b0ecd21763e783bf0b5e1bf402b871509661c3c2c8c58f033d12ce17182bb057e1bfc37b86fb02ce12cc41d405792821f3c1df860915ca06642d7859100ae02f42d28785029a1c744a984db0ef614b419f85e3118221740c787fc817b0a4c47c405792821f3c1df860915ca16bc37e82e30fea17fc05e8499001212cc04086f708ca015a004c00900262b324a0c7cf077e18242d689e50e1a160e1498ad4877f160c3ef83bf08521c021dfc7cf0b5e1dd43d889410f6e031c2288b4508de1c843c683bf0eb525063ef85830e0210ac3d485a516061eca2c1c7cf0b5e16b438085830f5e1dd424689c68b0725043d9814d0b2a09bc4a087b30b061ea41908a4a8b071ec421089410f66053438085ad0f5e16bc3ba80b70b2210342388a4b09b60fc42538583136125062c787b1128216940cf87b692831f3c2d787750b4a1edc46a87210512031c1dfc2ed09660efa3e7c5a90e2e16b44058941016e1f3c1498b1b15fe1d5258dc5a90e2e16b44058b1b08561fa45968b0310312cb62d487170b5a202c4a080b70f9e0a4c44b87a3163610a45964b458b1e0aec0cf4b2d8b52204c2d284b1103d2c6e4a085a90e2e16b440587cf016e0a4c06646b583121ad2586c49901012c1e0c486b503850ea6198805d075203f2581c14d12a52bd605b8896959b00443824aa7819a034c05a803f0101292e2c8826d09b9287e004801100261b2a4f4c9e916891b1e2b780010d8d))) (q (q (ReplayFast.packedGroup 6 0x1aac1ea49618ab225c249ac545105d00d601a809e923b04bc0be48db86220c5c26c40b98172036c05148bd86460fca0c8c191050922de189831709dd10561f0837b882a0dea43ac44d0bb521ce0a58934834700c40d1482790f2277c2f747f18a7e20323bfc55912091aae31986aa8dd3019c38046a3805606fa26fc45d16b50f3e22783cb095d0d9e232845d00110d6e3eb826e865f171c23a85f086530e644b0406780ce1ee213cc02d0a69062e02283290041019e03387b080eb159c555406780ce10843db84510b7a1c843d589ab08ee24743d740678842062c3d287ab079e09e403382c305920b44167878d065e11dc4ab8075089e112445b875b0f66053c43a432f83160f3c03382c90f1a0b3c16882c304f20d6c3ad80758bea1b7c390851b0b4a1b54197844700ea260c06e8826865f056401c872100b2008435384210f56255c238832f06522414072845d08890d6e03387a50f5609e40cc85a50f66053c1b383f106b50d9e0a787af059e0b44210825d0f56255c23885eb09be0bf413f87a9014a0d9a26fc7af0f4a053c17e87a909be1aec30d869b0cc20ce44a6817c89bf05dc3f84367880e103419a894d0f690bf621082fc80cf10843d287ab04f2066449b87bd00ce11dc35188a9014e17cc45e887309da171410f87a90f6a255c28289510f66199c3bf812902f9019e3de80a5126e1ebc1b384210f4a1eac0334367884204a40bb83670f6a223c3d4432f8072056419743cf89be10440c585d104f21eac1e7842f0f5e011423b86a311ba1c8445e80a705920b3c4ab878d088e1ba44b986d502b2016403a80210d4e03941948904879f10443d287ab04ba09e40cc83f508561ea41b385a50f660c840a380010c36019c33287bd04fe0b3c515817d079e236c1aa84ed0112162a033c6bb0c46186c32580ab00ce01845318b0f0b8a25421b3c7a50f5616943d9832106cd0d6e1ad84dc8a6f0eec1dc85f289bf062c20882790eb61eac3d28b1b085e1ebc1a384770d4623740538b210f66053c45e82cf12ae113c22483f114b621dc26f833b0a6e29ea45ec477126e17cc43984ed11792c8623b88dd014e1a8c3d5850910e60b3c45b895690e711dc49b85f310e613b43da4b1b88221e943d5842b0f5216943d9814f064224e426e82fd0a96112452d418b83161dd2586c24b16a509e613c87b086971f542de834a81d70ac407582b6960716943b54aff8656139a174c56705d121ce209887295ab0c841a74acd957a2a842f74aaf87c202aa075c11501d52a7e05a84068967107c2594873926e1a8c43985f292e7038415b81db01e603dc02e845d002122460708b310021209e15881d3010117a60b984f5109a0cd454f427983161cfc21087750f4a1eac448827905a20b3c41387b312e6255c23a85e91361135e0b984d6936309740a689cf07e6168c1918a5a92e71e943d5844f0892053443ac3f114b61372413c18b0eea224439f8279059e0b4439084210f5622dc4ab84770f5e169448e4279831610843ba88270f6621d423884770f5e25cc3da8279155e1ea243ac4210f4a1eac2f888d70b8a09ec13e816f02d621d405386bb12a2255a43ac421130a1edc46b827d014a2d1c3da87af111e21d2413c721104e11dc3d78acd123b1edc59f89b1018e2472566c18b0eea11dc3d78471084227c43da827910e929e653c827a92e7130c0b98b59014a101c19a84f286670ccc00f836884f30cfc20680a504f209f40b4859b12e5224639087b10e7e22440c5877505921e3416782d108221eac566834708561ebc23b8a3104ee255c56a84510fdb1fb43d94ad587c205345bd83f110ee2d224abc4a912ae129a566c411085e21d43db80c7167e24761448231118a2e1c36a48c581622312448c41103161eac3d2877513e224741a3842b0f5e1a8c19d88910d252476208893702de05a44f887b50f7a1e943d587a910ea1edc2de8451132626142f78a630a2a15844a28501123a12ba564c20f06752abe0a6832105fa137422784490b2e0c5c4fa8a5a94930e4c1f949c7864627544b0c39f09c1233e07288ce92630234498489188ee22a42e285c70d5a1a923e7c945069d1dfe19084e105fa13741cf84490b2e13142638991127e17bc10f866302f915b629a827a865f0164197431b8ed60c843b0418b83161ee2174c4f10b2e26fa0c5c7b103160a542b682e906361ebc20d87ce85d3062c2b687b50efe1ebc14a847708360ba43d48891014a24ee5c283fa9123011406742e9866e0ba2067c295019d1dfe2b6877e8fbf06242828b0511210c6e0c48295016e24ec4a1888712c20c6a3bfc295146d0ffe2cd826e85d30ffc3bf418b83161ec2112c10b07f5062e39f82e9044a1c84210878d123e1d6c4f9825f0b921ed43d287ab03161ebc23b83e107f229d44d58b570b460cd42b0844f08921474280885f02d2091c106cad3034d062e210856d016e1024238856d031602dc3c685c90f5626ac2f8844705862abc36a8059041a03ea112c4210f5615b411287b70b7a11444d5847108ee271c3d742258e421b7c17487b50ada1f7c3d78477146202941128a31014a032c02080950f5203f42238a488fbf108439f87a50f5623c43ef4a4987c21a744ea494181ba03ca174c2e90f6109061208940946f02dc0664931812212b2175c5a50e910ba617480a5016e) (ReplayFast.packedGroup 6 0x14d41e98087095d02b606d80ac80a3154c02387f70fa21bc43078207061207543048081103a020c4f9853510f10136389873310b21d4403e8447008e1fdc37880f100b2015402686cf00a21e1c0c98929015a183c040830903aa08dc304856114aa2072056c0ff015a047c238895680a3216414988b1015e09340c8404d90b2154c0ec852b009a1e1c05e88b1049a15f2026c56103b2011c1388a55103a18242b98309032a07ec09d404b80fa1ccc3da87f70fa22f6c3b68bdd009603c40b38b5d0f0e18d440e8051056a071c2d28815029e14fc27084db03e2131c121804c80a3059c3c386f105860e1c3de8051014a028c3674bdd8f6a1ccc5ed876d0c6a20742d28bdc97bf021c1a94bdd8fee20540a7853f09b6138419180f314b603544fe46358c1218d25edc6f10aa62efc5cc4bd9818e206a5ebc2d705612f561e982470b192efe11886f1177d2f4637882bb057e1ccc3cf876d130603dc1c380dd0c1e0c0a03ec42100f92f3e596879e96a70a5c41dc0450dd310ac069407d907620544be881b0e662f3c02384a10bca1ba43fb86f10e2603dc07e80d513fa01f44e78b6107e60c8c52d84db175a14fc3cf876d1306213a03ec0d5102a09b40a7828104d61db43a8805900ba21645a982c300fa1e7a5e7c81d10761ccc37887b50c1203f41d885e3179e1db44c181fd07de0c225e7c81503ce2e742ae879f05ba2d3a5e4c6271792217a41dc7b510762f443cf483b979e1d44399883b10452f4e084811090771bc4577876d107603da5e8c4b110452f3e3da88230fee1f4437884690eda2f3615f8bcb921614e20e2c045052e07125e4cadf13792f1e1618858933b11444ce4bc58b4a20524d7c42b135d2f0e186830704aa0e1a5c3c5a505012cb611880f7170e2cb2400c25f1001213e1c388ab109d2f061c3884e877f0fbc1df4b1980722c625dfc05500b20e1c28d86ce8553097c1544bbd8b82112c2eb4b1b859e2c6a5ddc019013d21862e4886094df1db415ec2bd14dd18d616e8634913f0b7444f4bb98b8616f43cf82dd103924b629f892c9573183c04080551572212a5a9c0e516a52ede16482a6976b18342f14bb384be176c1cf804716ce0fa45d9434588560d125d9c5170b452bbe228846e91f70afc0a48aee90671edc06387ab0f4a2ebc419814902821d6c47d878d0b8617642a0853116cd2ec620b88e4975f2ebc46a48338f6e031c41988fb0eb60a24577c54315dd2ebe14488fb846203f407b805901c21b522a6c0450a0e070229cc5390a9a21d449f4067808e101447d849300cd2bfe2848afe9293110c4a44bad808e097c2e485a2975708fc12384cc975302c4205452181ca03da165c27f04f6042c055412b859623642f78521025619ba5d3c2cb059221e446c85ef02522382562c6ef0de61b5c56286f0974b2de4137493b86c21cd20b0c169126d04d60b081350d411dfe3bf875a8b6716cc49d4ba38ad205c427a4ba1805a091c0d34a558b9229525cfc14903412d262e185a2961714b43bc477f8aa61dfa200c401068120ce3c688d5106528860b48959144213c2547c5e70b45264616189368cc7091c11f885e8c6b0ac45ba85fc873b2a3c58541eb83d6162a042c563169101360268245047a281c0be89370c3628aa026c1f10b0e16341ce856b010a013431a863705a2198c0be8990973b097c0a782b904dd2e6e1c38b4e800b001416e83ef00a223325ccc1db055e081a1ffc53b07fd0b2e16582a5043617ba2c0c581121d0ffe1ff85d8972f0e041c6855c972b2b2423e882e9593105c1f08ac907f12e4e1fd83f9014e16425b9c24316e52e462b3817310992e3e5b082fc8ffb1ecc3ad814b0e7d143e3fe850e971b0b1c588c10d0f791eee2d6833709e50c46189831116221eea5b0c44f08920fc45b0484f909e0202558cab109b500de01b815900412e2e1e2858497131da43f0880d170b053c49c4b7984ba097c3b94b7785da0a1a0f7c58703de06825bac529045e15e25b9c14b03412dc639a846110212a961dc8aa496df042c0878a3096cf21d44174aa5876e2a943f548e58b5a2a92431c44310c5190e32188e510c5153622a854c950714a4541454d8a9a17724d8c5c1089a26c20e7c1cf17050d8e22a836290eb170443a49f593ea16f43fd4b6194b613720e4c267039223625afc3f10b46134c2eb414394a6296c26e814309b1242e41a87d7028a242a529c44d14a52d6e136893896b3002c001870495c7053457184dc96a71db411888910d9d07460e884448c5718ac0794b49899213ba413c5b5104d26362e4898d0ce12d1e2b384ee803f007c18c46c9810e06a2333c6670d912d1640480b70e292cee3c785c914392cde188831709ba1f32596c0e10d9d2c8608089f90b3609f258dc56b02de29e2084c109020e235c13e49b187c610f22f4c0471361164e1f085928b7316e42f441cb8a66072a26bc5b909ad28ee2098b60861f141c18743a587460e942f145938b2628ea566c537159915b62dd856c960f0a4458342e98b620ba203ac5b100e9296e18b8a5a87fb16dc1fe4af584622cea0e5c5cb039529960cc8a648f2f0eb43cb430f88560c3a20ac5b708292aae1498af48f7b011c3de4937808e24da4fbc4a113ed063e115818e94f700fc0dd49df8b4a1cc24d5c5870b160e5c1ea454788aa151c2eb49738062)) (q (ReplayFast.packedGroup 6 0x8ec15f86b900ee01bc03c801508a2223442880c701ee03f4072805d11e60e3a120c451112908ee0da800d0016000c11b88d1002a0304379845101ea097437086e7033e268c43a85dd04de2f2c2df839b027a1ae449f824116961b5a060c0030016003436a823b0dd608dc0ea842b0dca003400580030dc21b9c00a82bd052e1b5c25980c0857b281411b423b846e000c0068023004a08ec06482970b4a058a11dc23b03ce03d40ea83f5085e0d1c001800b001a174411b80150dce169437782410dae25bc0a689c7057a19e4160838b126e0d14534438b868e03d42d786e10dce05cc0b58ac90d7611cc5b64345834202240d242bd81ea1b8431889cb10690906013802310d108ee36c80f5036a000c005800d046e174400a80230dc21b9c01280c9052e1b5c48f81490b4a1bbc4c089c716c20af451884a90482029c41885350476068215ec0f50dc21b9c23b84730c4a173c2f44237801a2d620ffc65b0241076619d869902f90756006819516b106d6006800300161c14208819580460094065412b8052009c28040f591a21b6c0138025051600341498b588183169437740b18026079203ec07d0a4a17f42fd82dd05ce02c4060800b000600344a486cd061a07f407c40c18c1e0c32058c5530aa214944428527000a14b405882e505ba04ac0608027032a0fbc4c1829701e904ae17d82dd0a1a0a5c0da82010256015407ac0f50dfd04ae17382e505ba274c42840c1800a14b405882fb05ba030438f80f58b8624ec2ec40c185ba03040058023129203e456281ff037d03064c183ee81630b9c379860f061a205c54c8715052e1d4a03ec07d01620e3c184825501e902c6008838f05ba0b9c077870b116501f61ce88f6800b02c4002880f075e02c42d28005101e1ed4058860d03aa1c4c378881501821e7c14085e30ea214b403e8ae88183001440787b5016218340ea871304be04ac3b6888b0ea2178c03e826e8163206c06381d90f3e02c43b68b2d0e6502c6002880f0f6a02c40638237057a0d1440e81d501810d16305849109750af63da86f105ea183c3a888fb0ed908de38987b50de203143b6854311f61d4414b81d5000a203c3da85d911c62ee41c5881c83b3170c53781d50f6a1fdc3e886f108d2064c3a841d583aa0af440d41d58162001440787b5008e1bc430681d90ea2075426084bb0bc60f1423885a50a5a01f440a83450fca0f6c26d858d0b2e08e418482c307de17c440e41d5800a0ebc40740b18e260014407842d0fca075411b875101620af440d8345075f118c3994345857a206c2f185a50a5a01f449c8814857b031c15f82bb0eda2f3c39940b183aa001440787b50de2183425a881b057e2f44058876c846f1ed43898005101e0a5c0ec860d096a2f4440d41d98e261ed414b86f1061a0c1c17a825105b61db415c879e83ab1c4c002880f0f6a1bc40ea881b0c1a07643b682370ea20a043cf8b9d17890a0614b8016846f001440787b50c1a1c4c48f88450f3e09743c381f185262df20ecc1d510361c4c002880f085a1f943da888b0ea2169440a832115c507563da87f70fa21bc4063873317961db42348b2d0ea21e7c0c9c5c30c4220020c8c6670add04ee2fe85ff027618a4158413b801e218c159412b973a205206cc5c3057902c618080c4815b0afc060407d82920a042aa876c80af0b8c579400580fa00145ec404b8b922e9a002c0051789006614983030472183c05980c912aa0a12002c0190ea2001438986f1029a25bc026826f0f0e1db412f879f0ab61ed200cc0050e2601f400c881b00962054399804d08ba11943fc87b50eda011c3e8825110b22f6c4eb82c30f3e182412f881d04de01462e4812a809b210c0a7892c8097208c00cc07d088e0064446879e8033001403e84470032265c3b640198f6a174400287130096006409e815b07fe205200cc251052e01f425086f10416006410183af08d611040b388590c8229ec1c3404b800a01f4223852d0bb900661288859177e18aa002c07d0de2001440d87b505760afc399879f0eda08c45df80f312821104070860f0d9e00641d687f903b608040ac80050f6a206c03e873305761e7c15f876d177e03cc2208941046203843678019075a1fe42a888150a5a111c3a8828115610066378860f177e01f425082070416119c0e980190746027c040400580fa00142328732800b1ed4389807d008e1ccc22e87f900961e7c15c876d0aa601341618051000a0a5c1288779061a1b3c304881d0b9225942f8880708e22d4c0588920800b1ccc03e842100a20b0c2a9879f088e144c3fb87d10de21d44002852b038e015c40e85a507de0b9c02a884b16120df202bc25f008e17244f989eb0be20aac23a80d911d6194432984af169613345d586c8800b1bc445c82350b4a0b9c55c800502c501462a986f1001e076429588cd117201541f7404d80fa1ccc22e87f900961e7c15c876d0aa61c4c3da86f110b201343c38293017a185c458860f049a02cc2be8b390a55013603e87130f6a1ccc22e87f90842011c025879f05721db402688590ea2154c22384a10fee1f44378892900a201c407f83df015a03cc492813b151a205428684b30fca015c367812703b2229c2958207129e158411c8a2280af006402b8345019504ee2a9842100fa111c3fb87d1041608e45c381a10352) (ReplayFast.packedGroup 6 0x141a092c70f024a0a0448f86dd0ed21e0c1498616850320443d88607050211fc12f85c9123e1da436e87830e1e1cbc00c82c305fe0b7c4c180550bbe2cf407946cd8d9a204236ec91f008e27ac2e487c910f22954164886102d615945c6863f84be19bc0dc82aa88ff204430382810d9a0496387879b0f62011c3e487ef0dba1e0c12e8b01024a0b0433c863f106a05ac13d83451455049602387c90fde090c36781a9027e05a40b9861b0c5e0494401847f0a6a28ac01887bd021a17c42e285c7105e15141e4858c88ff090c016808b0fc2163415e87f0824b1f2441a86590c3605cc12187ef024a00b40458ac90b16163423e8565126904963e487ef0a6a28ac092847f014e2f4a36ec29305ae156c3b482878d9e05a414346cd829a1b32367c243173d0a063a6870f10221ec4303804706a2159c367878314aa1e6c36f87b1052e0a0436e46df84a21da459186cc8dbb1ec414b83030db7032416186d9814a1ef2367c7b11022181c1a88297008e1b3c40189ef07c215f43f080450dae1b640e18509101a130c5918bad0ed2156c3cd46d9852e0bfc14682f48daf20440b4861f0d9915f62b38337156e15f2367c29715561e6c4b182c3126515fe0238a5486a31ec414b835102d206243c18879126e1e6c161830305660bd406e872e86a3011c2d2880d0f620a5c36787830afe15343f089a506420d443cd86d904a21b5a36cc80d0ed214fc5c446d7852e06ec140c03f05010d4602389eb173a21843388769171a09440dd802b06a20d541fb83d1115915fe12e80470f620a5c09e826f0e5e1b5c05280c9019a2d0c0158045036210443f0830306422d6c1c383550f3615fc52a46d78ce21ef43cd82c306060acc369c0dd05e91b3e14b87c9071e1434041803f05162cac0dd80a5016e1e6c09e880313de27ac4de89c7105a2372366c5a510191b2614a85708d6b0a540c4854c8d43074c04040eb938a0a1a044c17304ba011c13f89f10216243c5bd821301122e02007c00f03ae08c40754281870e0c0a001c0030501006600180188d33000c5e146878006213a333c00317810efe00183be8cab000c5cc465380062e6a00fc003003d11a600184688a1b000c286464180062a9a281c0030a05005e001801685eb000c17a463d80061a1a31ac00315190e3e001838e8c2f000c30b463180061e9a307c0030c1d0c6600183188713000c1c4462b8006220a314c00310490abe00182ae86ff000c1bf455b8006156a062c00301890b7e00182de89ab000c26a43ef80060fba1abc00306ad0ef600183bc872b000c1ca438780060e1a040c003010107ce00183a3075a016406e860f065a082c0e981f30101188623d89f9095117a612185868afb0cdc2b383fd014a1d9403a40bf817e102a274c4e90c6904d62748b74800b04d4002457989d228822a6c54d000915d627489748ae7209c0024571928e00122aacb2f0009149e27489ac8a1f1f7c002413989d204e2286c6b50009142e42d80048a0f21ec00245058fea0012187c30f0009140e58380048a03261c00244ff8d42001227ec4e912b11036206800484b7096c00244fb918e001227cc98b000913de478800488db13fc002435986b20012235c65500090ebe582800487572b9400243a992be00121cec3ab00090e6e4c78004871f18f4002438b8dba00121a1c83f00090cfe48a8004857b2464002423b911e00120c6c18d0009061e0c380048307060c00241d5867e00120dac5750009065e2b880048313062400241958a0a0012095c507000903d6281800480fb13a4320407989d215e203bc4e9032d01be2808004805313ec002402789f20012012c4fd0009005627b8004801b13a4285400b89d20d0a001c00d0006002c00a86cc80470c2418382510535005600a86df00fa01bc00180230db20afc379860d08c60ec45334023802a276436f8023004a1b4c06482970dae075437586e5032a01e407a85af0dc21b9c0da86ef004e183430584b50de61bd407b80fd163616f4072805d148e0e3c28981db0aa214ac2b085ef0bda2dbc23e882d0cc60f442c54027802a276437286df0da607543758023004a032414b86d7025606d43778003075201e403b806f0052009c18485a50de6031c07b80fd01ca017406081fd03f60e3c25e84e70a1e127a0dac07d0dbe00545ad814d06422da429689d50de6111c5da412b80f203d42d781b50dc21b9c16182dd0f7a24dc4f886f5014e09e4378812b0dde0c844b5853501220d52095c5a50de616f44e1812a80fb1b7c07a825d00461b84012826f0da6032414b86d712de2d2c37786e10dce16943798875157e0d8c49f4079801a000c00586df0d9a0034001800b10ce005403e82bb00f21834379407d801a002c001886701ea008c37086e7004a1b4c06482970dae25bc0c986ef0b4a1bca03cc00d0006002c43380f504e201e403b806f0052009c15d82b906fa1bcc35c805d08c6178c3e9838f01ee07f42218309097a12ec17c80c100fa0d7c27e423787a216120eac023004a11b2060c3a707b90056006800b000608dc0ea8015036a03d42d7807900ee01bc37086e701821bcc22888d1111a214411d82c305ba1ef449b86f50782298c48985bd053211d437580ab0bde10ac323864b043e145437286a5099a251418f84af010e0d5211dc00b001a000c36680c10de6))))) (q (q (q (ReplayFast.packedGroup 6 0x106c45485c707ea1f142f985c51042029c46b827b043e16641fc84ed11d6129c0308ad307e20d52403c08f094d0186030847708360fd43e288a90ffe16642e385c507f223ac19d84a70d261a941cf858c90071eac556420d88ee08343ffc477126115c614885708cab183431e44df8522062459543858ba20aec1c287a303e61cda073c28101ce02021bac3230f910ab63de80a5168507ce11881f307060e340ed88910d8a016432a82af0aa2154c09e8819103e2bd422386e083ef015414041f395ea07cc0fb83ad153a10fc4f4837501e507de0f981f710960e1c3ff82b503ea137a0fbc2ad03e60ad40fb84de83e7039454e823101c207cc36247ff8462082c02c851b0d89143e0238968865b09745bd8a1904fd0b6e22e88c0855b1ee41c3805505b6183c26f82ad01ca0cb454e44df81f2137c54e84650a1d137e26f850f818e207a0f6c58b03da16121d0c2f504ae037414040b9815e2d0405c808086d30dac1d083688a031404057850e8ff7150c2c347f9868200523fbc48d0bfd1fd605b829301a2010416f89328fe7110c24e46978d2e1aca3f8c55312c1064e2b0801480cb01940c947ef80ca2f32044c06501111d9603287648fd701945e447e580ca2e523f0c06516cd1f7e0328baa8a73019429c47dd80ca2742331c0650cc51cbe032872e88af019422b47d180ca2d820a1c06502851f26032882e84f3019413c47b580ca2a823d8c06514b515b6032856c8c2b019430a47ab80ca20c22c9c0650b2519ce03286728f4f01944a8479f80ca2c3a3cdc06515451e560328ace8a6b019429a478780ca28423c1c06510911df6032892a8ef30194534476d80ca28aa3b1c06510bd1a36032868c8e8f01944f3461980ca1862312c0650c491a9603286a48e8701944b6472980ca211a266c06509991c26032894e80db019403646f380ca24fa313c0650c4d1a2e0328a128b070194415453780ca1d0a1ecc07107b212f426083bb8852127a1dcc1890a1501ae306806a876f0f341a78355005a22b21dac60d0bc50dde03d887c84eb167c13a84f286eb01541c3423d8ad208f42c5436f885223d20cec3db024901962c1806506de1fca032c065033a1f72032c70907720edc0328bb10fd5019607a81d5057a0ea4119837500ca10ac247808112060f6c1b5406580ca1fec22886f286eb10ac0ea80650ff60ee41da840d016a0204481836b07b6114421084a686df01943fd83bb076a14ec2c2406b88be178a032c7ab07720eec1da80470a6e1d1c0328a090c1a1bcc22387290bda17cc2c585c90586090c3ca87630a3608c434389c10d1501a621684c080cb0ddc1ba836f00d601a403283bb076a161429685e3088e1bcc2318a588ed316d4025476585762eca375c5b50dd51d462dd8ac88e9b16d44c6457d8b6215f2399c5bb17251cbe08188308e2706745c7464385da190a2dbc103164112ce0ce84b287830fbc1e0437b8b6e0dea387c5b5163504262da81088e1714fc5c246f58b622d1a366c42b0d99184e2da886089430a7449d442f894210ba219c4a10865119e2508466897f128430943df89420f7a24ec4a10939126e250849a824b12fc09244b98972049225ec4bd024912ee25d8124898313040924487890e049222dc45b0249116622c8124885310a40924427884e0492216c42d02490f661ec812487b70f6c092448f891e0492248c4910249122e245812489131224092448d891a0492230c4610249117e22f812487af0f5c092446388c6049225ac4b50249182e30581248c1b183409246f38842290a29bc5a50f561fcc38483bb076a28542c282390a7e275c3b18a09178e14da378c1d5004906760ce87470de204943d587090e161fec44587630dea1bcc5c287f28de71c2c37946f58a7e1bd2385c7ab033a1d1c51e84690a861d8a37ac5a50fe51bc621283b7076a1bc456a87f28de31bcc21286f0833b0edc1da80470e12108c1a9834f06422a943f9819d0dea0492378c451148506762d280470ff627d43ff819d10021e5444f87aa833b12342148047033a102405280b712d21df22c1c583024a108437884c30fe61bd652184510de5160e3d585830e111bce2d287fa8b070eec1db80470b061df437982970e151bce2c1877d0de61ffc30586f505ce0c1a385c74702e613d237ac6f10b3e0c1c16189170e8e0bd418645838de61ffc30585828de71bc42cb83b90776011c2f646f1808e0edc1dd84ee878f0f1c22984ae8ae70b242b946eb8bde17b4167882c8dc314ec558435b96960d6a157c2af040104963d881250dd61e6c370872f0ddf031c36b80c48dd70494375874d0fde1f240c9c2bb03250df6057837c8497094c12580808dd7049437084690f6108260ed855104111b9e2b0806e8dcb098c5a445038256011428146d386061b4c07b46e1824a1da43f787c917991b7e14b89788daf0abc30781f501ba03e2366c1d5175111fe0b986ce86a3053c4374125824a1ec2140c3870565049614088110e1e04943a6829713ae0bd41a887830a1a0b84059828511261b5c409435193ae000c3cd8257052e0ef44098b1306a10496366870f05022044092881308fe1e6c48f87690b4a1cbc05e83b10f061b7c43f845d01ee260c06f84d48dbf06642a986dd07de01544258b0911991b7618485070472243a23fc2dd0e5e0ec4467887f09d2) (q (ReplayFast.packedGroup 6 0x16bc42944818bda17bc168848084471d6c11182930df514363a387088743240c4d742238742088a20fc42d13c1027621687f5060e0c3417182e105be02740ce8b3509810e863ad8411083d088e1d0875b04460b8c16b875905be020c16187710b9216a43ae85f10bde27ac4f98475157a07fe26681ff079d0e863ad822305c61dc416b875905860e8430686d087431d6c11182e30ee20b5c3ac85c90b520b7c161830d013a17c4238850d0979088e38d875b0f961d645eb83030742088c12c850d13351f2e3e5876f0df61d6c47c8771000a22c439c8239060e18343fc828502d22b0c58147f9814a02dc48347cb8eb61d742e186fb000a20044e9873902821d92368c25f008e1d743b78b1f00a3014440046c58a221fe2339c0910ce51ade30587f68d3f057435c467f85da04e2333c12b03051436063876f088e011c3ae871b08ba119423188df0842144c37d8005017a1dc4281850d0ed61d244e783f306461bcc3a187b10fae19fc5d685bb858209ba286c0c70b4a1dba281c4750b8e292c5ab83fb0c421eaa20fc41708461bec3b387f50ec10d7e11d840502361272145c1730a1d06c60cd85868357107c34f41858b760f942c184f282cb0f842098477073503b6305830a8173044c22240af8912116425e401b80360a5405b8887000a02e436a89430cbe28dc0c281890856002c05740b9816e0a5449740af852a28dc21480b70172028c592811508861fcc45280ec80371ebc002c503000a06c414a828a800b0a540d5891b000a0a54069400583560a540028afb00350016281815502a606ac14a828d05ea070c002800d085a0c0c16182e305ae200c28688ef13c9006e0d58295051a0bd40e180050a060594057815d00360d7c00641658da210440d58295051a0bd40e180050b56140c33380a5133e0cdc35b850903d20594365897d10ba1c9436286090c2d199e0028295050a0b0c17182d70d8a258c43341ab8a060a540d586670f81006e00d87ca851b0b8414648039032258c3ce47ff8b9229d23e0c29501911bae022842d01a1140e281863c8d9316ac52e466785060c0a2c8c03f15f9140e14a850306060b7c01f81bb05060322286c80b12c61e62281c25705fe0d5a21fc43f093513fe4f28818851700fc057c2df0605001614a81890a1a001405781ba800b0014057c03f071d0016280813d03120a54364891b05860b8c0578153000a158426f8503008e1f0433385ef1246172457340af83120a5448d86c905c6011c14580af05860e3c0398501027a143426f85030b22006c0ac87cb078a13fc2b085850dd61f0640c88a10f391bae02386670a7e17bc2e487588ccf1fa4480877089ff062427f45918c5215ec27f4539921614e22b6c3db0101106e24684ba8307060c37843f98de210341cfc169014a143a1ccc2bb0e290ab603586f683d310b4432406b80d61c641cc87350e4216bc0f4839f057e1c6c42c82c3055a0e1a1cfc8e30a8611a438d41e984ba1c8c38f8361059220044e988d903d201421ccc06b0e321c8c03085af07c21c8430680030e3e2c4c43c8bad13d604c4503817c80d70974391806107320e7c39a83f90f7a029c2bf87210e3e15b40418247070e01aa1fcc39f0e6a0e6403082c305921c8438f860d061208e4035c60d0b0e14b42f1806b08b2169445982b10e62076c29f871a873f0f841cc825d0e4601842d785bd0fde168c2f6871b08e2031c0628239148e162c2c383c50a2e12e4375842d07a21c9a1ccc5670332097439180610b5e0e6439887c10e42105c1f0839f0e6a183420d859107f20ca445e459182d6131c547827a87f316bc1fc87e48837171453643f9864224e457689d4873f16f42a38b5f02850e6639085610b4a1cd4391841704ba1fbc38d85bd07c216bc06282390c1e1c3c07f839901ea009c1cd81690bd609ea1ccc72307ea0d04393806f02d22e840d083499696189a106c60d0e410186115825d0b5e106c0f18061059e0b4423b83490f6e28c413b8399041a106c1f083f908ee23941a582c30bca113c224839f0ec62e841798753052e0c1a1fcc5c514da29d21cfc39f067629d434985c50d490e7e2f385a307f2199a1a4c451073d08ae3ff81e308ee16441a4822a8fff078c38a469d90661c82333c51d06761a543794349883623944ea8349094d16462288714873f018416782d108ee106c139c4a907f61eaa115c5bd00c20b3c1688477083616bc1f0845104e628ec4a9841b11ca0fec2c8420d87f60f841f9869d0e65078e20d85af0732018416782d105920b0c23b83f50bca078c04187ff07f60f4c223858b0b1a15842968807041a200c37f86f70562199c11584fe841b018420d84770b5e0b44167839903c60fec1e987ff0b1a0e7c2c585e704e608342d283e108921d3c406c7b10b45201e25f85e290070a5c401830310b216941d0871b0a7e1cc2401c8590eb214fc51447c583060e222d0c5a50e210fee40384a8841b16bc20d839900c20b3c168847703c6083413b8a3083c711dc1fa87c507f6164439983e515262af43d581e287f711dc40142738b4209cc1fd43f988ee16741fc859709d629d21ccc06108ee106c2d9827705d1018623b841b07ea16bc3e28821115217cc46b80a70b32171c2e2827b07f2087c27688eb094e018403687330f6a18b41cc835504f200ba030c4770b5e) (ReplayFast.packedGroup 6 0x88c3ab85a5068e1ce43a483b10196237c020803b00be03f423181dd0ee20fbc36e41558eb6088c3ab801f014a02d404d82970e720ec446f81550586060c2f1846305160754283851c83070b0c11187570a4a17f43b882c9169e1d620aac2230f7a1d5a04dc75b0136034a00fc1550eb6007c3b886090cd21dba00fc01f05d502fe5618247039d007e00f87590636007c3ac85c907f2088c2b98756803f0fe42f2815506f6007c0ea80e906bd007e0aa801f03aa088c05f401f830607543ad830f0d9a011414b86b9003e0da41b58b2707bd0dee1118757064a17940aa82f303320fd41a382230eae1d7416882cf1606159c1bd8ab287f305541fa834704461d5c3ae82eb03321424095876b0ace130c0bc832515660b441bdc3390ce61a54297853d0fba29f42e389be864b159c2d780e30b3601d413e88af0be50c6e1118b130ead0bae11187570e720bac4f882230eae075448487bc85d71ce42f2815504461d5c16182c90eb20bac159837b0636101c19a836c8637088c3ab80a517210bae0aa81d505660dec202415587ea1d6c11187570b5e1834305876f0ee216f40aa82eb03aa04ac07a87390ed614ec14c831b0ac20c9430989850eb20b0c0378223074f063c158432583aa23fa18dc5ed0bde161c08784370fbe1acc24042eb84461d5c2b382eb02e60e9a175c56704461d5c39c85090ed614ec58b82d1059e19ca0aac2eb0eb618343b7860b0ee20c6c19a82230eae0db439c85670b7a16bc55984ef0bda1dac2cf84710df625ec19281550f950db62d7836c864b1d6c11187570b5e0a5c1b6873886370bac202875b0c161dc4306876f0b7a2722175c75b0c1a182c3b8876f0b7a088c3ab85af0752215c1fc414385d6016e3b7871b00b6105c3b386fb0822050c3b080c70eb61b64003c0070e710bae111875704ba0c6c20b84230ece1d8413786d905d50c6e1118757160625bc39c84d1064a09743ad85af0eba09bc09e81470d76186c37d87690d3618bc32382970eb2000c30680610ece0b2c36c81690ec20c6c1e683550dc600ac19e800d03810c963b8841b0ece105c02d832488371dc420d83258ede1fcc19287388fe7088c3ab896f16050c963ad86090df60a5c19246d98eb62d4c37d46d3884e12343fb819d07dd106e3ad80c700b619a4208860b08351ade21680d28d3f110c08bc117093515b625d84c1092215b2348c41700b519a6210805a8a3f147c53643ed9532289c56e856f07e2229c36043c195961cca1dec56114a1073e12e850f126e042c38486270cd2186c56f81ce868700c40d3428988c6178a0aac1550d3d001e11187570b5e0fb414480070c1a182c3b7877100b616f414c84170a761d9c3b589e30a1e02941de8342800f0a241f6819904461d5c2d784c109760f141eb83db08e21a443b7805b111a0f0420b83090ece08e424680fd0b1a162c3b8805f0a76159c003839d0ed51a462d285e301ee1dac4d4852d01aa273c56e84db0646165c21e87b085130d1c111875704ba06642d7875d0842016c3b780f701aa1a4430485a50bc61dac4d4852d065a25bc0448a2709b6248c0b788350756131433c847d0cde0b0404182888d230d1c11187570ee20dec03081dd0ece029414581d508090fb6348876b0b4a1dbc1f6805a8d2305341f883ed00b61dbc27087d10a5a0ed228ec49d0809133e36c80c888fb0fbc4a541dd84461d5c3b080610ece10ac0ee80ca877b159c1d3c2e908e216e20eec7610076010456c82230eae01843b3842b0bca07744f8840d06f7045c3f941dd8076088c3ab82c305921d6446280dd0d720774481437384461d5c14b804501a210ac3b380610ee21824192ca9107790a263bc82aa8327064c2c2423788e20dea0a1c42300b504363b4880080b7088c3ab85af0e361bec12e875d021a1dc42de80c7148e03dc07e814304de20043ac80e500b620d430d828907d2114422685d50b461bcc28e85130bda17bc46f84710eda0e9c25c842d046e1d82144c75d00b61aec34880010c361bec38d810d0ee2031c07b80d501fa088c3ab85af0b7a291c12e85d70a7614c43e483e314a6140c4d885a3064a11c423e84cf068e1d9c58b84290eda12e404180c080b71c6c08687710eb6031c07b82230eae16bc3ae825d028620043ac80dd01c2039407e81270d72270402d838701022d5446f41438b7a291c1368875157e26543e483e9149d04363ae82890e720434136814106c62afc3f0410d8eba0a2439c80650bca088c3ab86d302e61d74111875705121ce42f280650da605ac41a86c302de1c6c06380f701aa0dcc086814307e21b821b9c37308aa291c2a0856f0b3229242c2410d8eba20d434180650eb2088c3ab875b05ba179412e85bf021a1ef416a810f14621ada086c75d106a16fc30d86470002088c3ab85af0ff2043405386b793621d9c3e4853113261ada3fcc627155e091c2d181a9099e145c56b46d3926e143c0d0810b0d150a2611187570e361bec12e86d304de200414487588da71c6c37d82230eae09742d7875d04da21d41b18abf0f921bcc0938129025a192449b850f0586042c0528aaf0b46170c3ac851b0d7224bc14b875a8513174414482dd052e031c36945bf8b7e170437943eb87d6168a339c5870ce616123e5c509008a1bac46581c08337191c123819b0e120b2c053827e8da3))) (q (q (ReplayFast.packedGroup 6 0x1c5c2e489eb13e603ac388857105860b7c19780830a19072638080570c1218f20c0c70100ae0bf4057870100ae1aa437f8291008e1c0c2e489eb13e6159c0e48963137e0bac38682c30cbe0604382828f039623ac1b2858b0a8a091448641eb8e02015c35486ff052202bc4fb80470e060a2417e89eb13e6159c0e4896305d61c34161865f03021c140f5828f86361bda0f5c1cb11d607ac1b242898d521bfc14880af051223e438b42898b92062409e8291008e03ac388814f000e09440de81bb025600ac383832112b5015e51285a500ad068e475858b095e091c3d540578e021be4388828905ae059c0d187170c12221402b85610772110c0048367000e156414786f686cf090c54a41a38e0202bc144816701aa1c4437c82710e0627f43a3862f0cc20d9c003887302aa090c480853f07a6161c513856b02fe068a1b3c2890e2202bc4fb80af0df21c0c25981e70e02059c06a89fd0e8e0a744de85d106ce109c04183950ded109e31780310e122dfc4b5436788f61ab41a7c6f30c4a1f5c33d85ba85131c4437f8047015e27dc4de86f90e02174438184b3173a001c37b89cf0fa20fcc19182890e2e1824442828f0a4a0d9c469428f8e020b8c02b80470bc60d9c28284c30af20a3c184811b0c1d0a261f985c90a061a32076c4cd121a196c0908aac815f02bc3068700815f1c0c2d2871101da1bf405787170512109c1a7870d0dee178c29680f701aa10c40a7826d000e08ac28e85210dfd10c602389bd138e23b426d84c70fc9109e23186f6869f0a2438384270b4a02bc38b87010dee12ec26085e308e2121c1d283db0c2614742ae86530dfd0a262d28711015e1c5c38082890e16001c12e87030a5a15642a9893916b6002437b876901f21bfa057c70104ba169438880470a8e17ec2ff82c304fa0294057870d0da61024207870708220cd40058321069e065c1e2845f097902be38085a50e22151c2ff82dd0dfe2e7400383ef07ea14a422c80af09760f6c21845478b4a1c4438184710912123438685470a52001a2a3c53f029e2c8c38584db098e1d42294c6f70a3b118c3e985e30ab20022076c7010a521c5c171851d052203b228ec5290e2e1474386805708e20b8c2d287110df228c4052828f02d228bc56145298b4a1c4432a86f90c0214a438386f70bca174423188d30bc61e4416b8a2f0a5a16344768ac3078a05a41ac84c08a53169438889390a5a0a2614486f68a3b123402b445f88b2117c00444ef864626842a34175858a05d449b41c58b5625320adc50902b60712112c567079a0f4c1e582eb0a3a0ba42f985ed02e2165c2cc85c50f6a13bc3528225150914762b383cd07a60f2c23b847b0f0613244868a7d1745141e23d82d114c604242db8110877314a415841f788b60ee207cc45b01ca07dc07c44e9885a12ea0abc157000d127e0ad800680ef226c03b448186fe0e2423343b98772117c5b843b9939a118c459436591d616120e5c4c9039503b630580ed06ca17fa075c3b9031203aa112c4790449023e0478bde88a70f4c498858a8837112c5b18bbc881b114c5224407879a1a943b18693067a0d4c043889887f32d5c1fd870887bf132c0b68af687af185c00343c388e20f1425e436589220bd2113c29707850466183830d06ca0464113808086bf1cc41af87350a76170c25085d886bf0d7c39843c3860e0c3417382f486bf0d7c39b86f70c120dce14b8b9d06d7001c128830c86bf0dac1af871d055a1cb416485e5053a184c4b1847106e61bda1bdca6110690dce3068297085212ec183812508be0d941ee83c308190dae1af871d05920ab42e482630b5e06645898671126e184c4f989eb0afe2e7423a856510e20aac097886d12390d7e00286f686370664003867304a22c2a17ec29111f2001438b42eb88ea2a6a153c44907e508761f983e30f9105ee10e817a805f2b5c017422b84be17245db42238ef600143a241dd848a23a20e7c22b0e1907262b387fe83070ef418440918ace0ce434d8695030623242c3809107961ca4168879a830714cc2a28a7d15361bca0aac2431101050e2e482b904ba011c15381c90be227cc0dc411d829e138204dc5c90ae5017e1e8858c80b71834184400780b616943ad805b00be001c3b0860d02861dac136871280bf001c02d871b0ec2050c2d2876b16b614b42f1844708c609b417e400780be1dbc00386910ecd017e003876704461d5c02f806102aa088c3ab80070ece017c03085a50eb618342f285e30a5a2e5c37d842d0976130424f83c5023a28bc2c6405f80be026c0aac4630e35026e04d805f0eb61dc430486fb085a13042b683d705ca29dc46f409b80be1d6c3b8860908b2055202fc75b0ee2182400385a50e36017c2f18b970eb6182404d85250762237a04dc5fb0bfa0b9c24d405f8eb6088c3ab80070ece1dc42d2876b0e3616bc12e86fb07c20d1c0a1846508ba237c136805f098602242d18739008a0a5c0a1875b04461d5c27487590542133a02fc6090a0e065c173843f0bf5007e2398750800f001c21586fa800f1d6c00f805f0ede1bec0e78771030608ec063871b01360a5c00341cf8eb6017c3b78669003e1b4a0c1c5bd0cd2031c4e484ba80bf017c38d41558b4a055202fc01f0b4a017c22e8155972e178a02fc6fb003e1d6c0aa805f052e0dcc375405f8eb6) (ReplayFast.packedGroup 6 0x1c6438f87230dee128438e825d07be09bc5a5868289432f5c14984fd16ed0f7e2d5806d02e60a2c4f8821f0336029c16a42d7801a1cd416b88010b861c8c4e983430eca050438c42d789421cd43918538844b0abc38e400d8b4a00320e4c2c305ae27c438e400d8e6216ac39185510c12183439b84210ace0bac006871f06be1c6411283df106a1f74464400d8e62154430684210c121cdc2b3800d10e6072438e855787d21bda006c7310aa2182439b860d0842187c0b487230e321aa438e81e301220d1c1908b33127a0f34006813d0a7e0d5412886a28aa3154438c835f0e3e000c37b45518e62154438e814d0aa701b42c088ec8aa31cc437b88730a9f0a4c1eb412d825a1ec40a8454780ae1c52294c01b0f01149e0bb816d0e75028615980a10cfd01de03b81c284c7098c5318a3482b726f427084dd0a7a1f44263821c800f056c003447d8dde001a07cc0f9000d079e0f3847c8a43079c5cb44ff83ce13fa0f9c1f3000d14760f38b1e8a1b1fc4003437783ce0dda104c209000d141636b8006801f003c003424b8496001a1c5c38b000d13e627c800689e71a1c00340238046001a275c699000d006600c80068277079c09d44d79156001a26ac1e715b113360f387fc806f00dc00344c9961a001a256cb31000d12ae0f38a82846308c4003415f82be001a23dc7d3000d11d65b5800688d317d400340e983ce03a222fc635000d112e3af8006887b216400344278c1e001a1fcc61d000d0fa62ad800687bb135400343d591e6001a1e3c6a7000d015602a800680a7014c00341f983f2001a0fec1fd000d07ee0fd800683eb07d4003424d849a001a0edc1db000d0ee60f3855e8733154c00343958aa2001a1c2c1e70ab9016602c800683af075c003425184a2001a12cc1e704b10dee41c8006840b08140034207840e001a02ec05d000d0dc62ab800686db156400342038406001a105c20b000d05660ac800682a7054c003425384a6001a12ac255000d0d9616b8526846b10a425d4079846a01e20a1c2c902850d263f7834388d2001a092c12509760e8c1ee41d383a6001a113c609044d087e10f8221126d0c6e0878b108403080400343138eea006c39f42cf87a6162c04684aa81af0f8c23a85c706e216a42f6856b13fa18841fc82a7059e0fec31386770c9e20d450580d685d30f8c23a85c70b5217b42b5832f0c420fec30a837b0c4d0b3e2128af8855f159c036428f8c321af42a741eb8b8a29320d3c3850f7106161478421030a098c48b82c300da15844ed82630b5e24a40b98917058e0a3c0d382730b5e05cc157806d095a11241f4851f11d506160b9887903d6207c13189170b5e0abc14782c704fe24a403681a70ac610841e78289030a066c15085a3098627fa0c2c173055e098c48b82c704fe24a40c2856309d60fdc2d184ad0b9a23aa0d3c7ab010e02340d342af86260c5c279428f83d605cc1318917058621e40368561051e0abc40f860d0612169411c8ac3103109261248006851f0b0c14788b4855f05cc43c826303d6245c161806d0ac20a3e2fe86070c161eda144c3e3155e19343a142498c1e0c220f5c5af04e2170c50e8064834b181c40f419b84ba07ac0a0826e80db01b41fa81730b5e22dc36884cb03d501b60b9806d034e08fc12381a5106e16bc45b884d02160d22036c19b02e616bc03684f500fe162c1a683430d5626aa036c4d700da1fb40cd806d09ae07bc11c8837058605cc184860d0c16207c1b6828b07ee0ba20f7c8090b4a2012036c19b02e616bc41b86d109ea21342cf810b03de09243ef864b00da0cdc165406d906e05cc2d7884d021601fc27a819b049208fc0368644849301fc2c3858b0a820d341ea86ab068501fe123807e83df05cc0d3823904860316062800683d709745444089829a02220e5c72b0959066e0b981cb0336090c0f7419b83961b44265883702e6213408585af116e07ac0cd81a083d7084c12388350c4d066e36884c9099616742cb859f106e05cc426810b0b5e13d426b88b71696186c328864703360b2c15d840d07ee160c06b844b0879072e36884c90996165c2cf8173106e135c2d788b704de2d2c30d879504de21140cdc5af0396084c0cd41c989ae16bc45b81c9102e092426b87b30392205c41b82c302e6066414481eb01060d1409e82bb0e921e7439882310a361b2c02c89410d420aba144c5af042624a40d0879d0f6606643a486ef0e6107ae26b81c9102e1b44264883702e6213408585af09ea22dc39484cd0d361a1415d82d50f5601841758339078e1d8a0e4c4d70f66072426b85d1106e05cc36884c90c121b3c0e582c3145d072e54b81a70b0e162c04583970686153c347862e8393135c41b86d10992165c0b9884d021616bc45b81c91032078c2f682cf100a11c42dc842b0fc62a5c5d081ff16c907260e581c903d61c5438182498da22afc2cb84cb0bb611543f041eb8e2a09c40cc829b02e61c041cc82bf0dfe001c37b86990c1627c4145871705860294174830308e222ec30741cb83921c542288aef0dee223438080070dde1bfa0e4c4d70b4106060ea8025075205a42b08a788123130c2b385b5156605e4175833901221a6c34a86750fba16142c383d3049103ae1648a6b03aa21e42f781690dcd015e0578703008e1c0402b82910d521bfc0f581810392)) (q (ReplayFast.packedGroup 6 0x35c3e443bb80821ecc2d487cd0b1a161c1e28565077610841e983cb0f3e1a9406bc44901ad0eee138804108c6183426084bd0bc611c429085f10586016c183837707760a6a22ec47d0019114e5a8800c81fb03f400640f781ee003220dc18f0a550e9e40480610f1106060c086f105860e9a20cc45d001907de0fb800c821b097415d810c831b063401343fb85921d321f6c4cb145908d624382348793122c42a43bf885219021d8c429091e23f21bec32106461a321b9c7a50fdd0d8606387ef0a0a0312127c297049e0c0a1adc58b0ff60d6a124c5bd04910d7e3a087ee86b70f343f3435595521d4a195c12b07510bce06387b685d31a7439f42e182b21322124c54313250856002878883e7011c18d85b7155906962a08b4c823b04043de40418e2e085440f89ff0492069425f8421008204743aa82e104ba011c3ec814d12de154c4de800d0fa207cc3d1892907be098c41a82db8d86189c2b78a02834b092410a81a48493085440f82e105d2206416d83990f72178c2238513023a1d540a6804104ba011c3ec800d0f7e07cc210871304de1e8c0ad87e90112098c1ef8929064609cc1f7801f08e218fc40584fb058602d412442e9842a227216dc00d05c2085440f85a505b620642f1852d06da2a7421a811d0eaa05343ec89bd144e0dd456e42e1842a207c4ff8215103e04743aa8149008214fc1708607084217a410889bd07d90b8617082b90f4600343dc8215103e04743aa8041119e052429f89390fd2090c1d88a9d0a260ba421081a102de0fb42f442e9885a1efc26085e307b6194a170c11d0eaa05245808040842b047410a8754823b047440f87d906921ee2156c32b061d04762d28819023a1ee430382ac80d710ac03542d786060b0c169c387034f00fc267411d834e207c4ff87b9023a1fa4190870b047600ac169411d808213443ec8347008a0b4c0a784ff0a7e04744de84db063a0c8c263830f003e202a169c29700821b6c21e42ad80060dcc3d1426984a2275a0d3c5d105e61ee414b8451034e1774446854309d61e8a020c71700821d543c580050f710106006878b0f72085440f87170526010448f86cf13f61e8a020c7b905261f640f9854f0c0e169440c84b30fd2006416f82e1008201541be80c8842b069c3ec80a0836f10640db42138792162a0c8c53f02962dcc10a8981144e06440bf4211843e161c1088213126d04c6098813a84770f342128354843316a44f5400784a2001a106c255060504ee16e860b0bfe08344ee413185ba182c09d406b8256011433386cd0c55003603587350e461c841a486f70e4601ac39a871900ca1c7c47d8131001a1cdc063872107d21c7406282ad084e1cb424780b5085212ec0f1c301019904c60358735001a1cdc2de8721148e011c39184510842106c0cf8993162a18841b085310e5a1bcc09887190cc62d2c3e486f703422aac0b5871c826301ac39a800d0e6e16f4390819f057e0bcc12889d70ded003637b8721001a1c6403587350e460d22006c721001a011c03587350e4623ec032871f05ba02840f18219048225f413682d304760f8c2e085a310d604c413481a085a715041e5858d04d308e4062423b8e4201ac39a88fb0e46019438f82dd043209043798b4b00d61cd439088fb0e46019438f82dd04320904390806b0e6a23ec39180650e3e1d0c35d83e9018a1c7411c8a388433182c06285ff041b124421341e38e4601ac39a8269014321d41b18abf06b61bca035c0a100d61c74006872109be1c6437b80bf87d20a4c4fd86ce817b298c29a406b817a277c37b814d137a25bc050829d0ba21c8c106872d00d61cdc0f18a0f029a0974263816b126e04cc10c80be803f007c3e4420d817a277c11d82d7041908ee05e89df0dee05344e780a1001a0b5c11d872708460c8449c8aed07e508ee214825d0b5e0754366823b080a029443182d304f90b5e37b814d04ba16bc00684210e261f4439381d5085608ec20280a508e2143c13e84a907f605bc39741e38e42182416e813a817b1c64050800d0e461c8405e86f70006089c30687370842078c39682d70b4a1cc4389815b0e4e0c7418742d78e3210f40a789de817b028416183870f7a02945a186f681431c8438f85a50e6202841af87188143097c5ce80470e46053413786f7077e20d417480a10e6e19c438e854f05ae1832050c609017a028438e43bf93da0f7c2e4871d017a1cda174c04704be05344e783dd173a1c8c1df82e9136e12da1dfc6f70e6e0efc05e89290e390f762e587c6877f1c8c1f783dc814300341d5827d05861de42ff808308e20efc05043dd8e4619bc51f83dc87df165c2e6837509b90f7e4f6816b05462e0a1eec00d0e6e182439188350c461b0c313864b0ade020c05583ef07ba105c2ff847108a61242174c0471252053412f89cf173a1c8c2e48bad055a19c44f684c50cde188c51f8a8685af16a421089f313d61724391814d05d21d1c16b42e988920ba216bc00d0cc21c241a289ed02fd00360068720844b11cc50d41c9828209841374167883e0202050ca310e59003600687350e461fbc050800d06861cd209cc5e505e5028616b871f0aae0284112871881430b5c38f871903921cdc1ef80a10e3a05cc14589f102161a2c05dc26d034102865eb8167094204e405080bb026a190a1efc2d70e6e) (ReplayFast.packedGroup 6 0x15845c584bc831f135c02d85750a3d02fe2438711008e02fc0018005052e275c3ce8785060e094412b82b90586137419787bd00c2041c11540bf8e222bac264874f031e153c05f81a3923e1e720c7c74f0842144c3e68785031e158403681970e1e035c18b81a2831f1e143a780470a56063c28f806f004e0cd4288835903aa0d7420888048a3f0abc28f89f0899313642648a1e8abf037407b455d836a124a2adc16b0f9115662b387fa85630b74158455781c200322aac28101ba02022a6c25709b90bc6178854c875f0bbc1d7455181ca038450f86cb03b60164103454d81ba0aca29cc0550101147e16184928a3710a42468a9e8a0f10a440443ad832e106c037405380a60eb41d18bbb041508361718293041a0e3a282c2e3071e0a4c10680050ea60d9e138819183220d9a066c2e309160c2a04ac29307ae033425a809489ff016407e40958526032407e8095071d13f600287530526090c0a481a102d2247c59587a0875f074c15842d38ea61f9c40b82d3075e1c52208c52301950ebe28483ae85a71d4c3f381890f1205a41698714855b0ab403543f7808a0a5c35b43af808a1edc14b86df0a9a0bd456d83ae85a701143db82970ba6143a10ac2150fce0b4c480843c85a7011c10a87e7000a1e2412e82970586133c13e803f014a0e1c06687a10c2615fc389841108522024190893907ee2a0210ac0050f120a5c02286b700c21ba440441e9902e1edc16981e904de097410a871483d31edc0a781e90fcd11a602a8059070e11a439280e1050107a6128871513ae0a5c09c81e885a7011c40b87b70faa0c8438a8ae104d6001414b814f0f120944181804b05860b4c3d044df84be09743d084df0f1113ce3b980610f3107260e4873e89e31f9c40b8423064229c2277c75300da1e2226ec2e705ca020208dc2e3092d02e608d80b889b310642f144d5801a082c58480ee899311942f141b98b920aac0dc85f088031ecc19084230a76100452984bf8f621362256c05501f5127623880a509f507260e4870088c303ec0fa82b483931e940e480a10f6e11f4451826f04be1e3407b80fd0b4a03843d9804d056e016436a41c98d3a228c3d281c90d761a6c34e8a01008e108458087750f4a1c4c0ad89bd0f520cec19180d308970f9427b87ae856f075c00780e5056d102e205811b09390f2607086d485ef119425f426181c212b2069c26f04c21f2201dc03b01a50226044877485c3065c24c806f02320d02021c04307b6015404f422d807a0acc15b822d05c2112c02e846101f50b8622d844507920bdc1d5403d81ba0384072824b001e1b5401e82e082a7054c0ac86d485c30164170808107b6027a03cc49900f2125a25fc419120903ce06e811e8133026407e400d81e6003207dc0fb00191186230800c88b7116c006405580aa003202cc0590019017602e800c88cb119400640e581ca0032078c0f10019037e06f800c81bb037400640db81b60032070c0e100190be62f282f8896f1794308449d8bca1272250c5e50af501063028040893317ec02044978bfe0102249c5fd008112463018040891b1244020448b8c1601020cbc1970081122624b804085df0bbc02042f185e20102173c2e700810b96172804088f7124c0204463893201020dac1b500810b7616e804085c70b8c02044398bf20102176c2ed00810f7e304804084cf099c1ef44138b3a164a18bc5b50a0d0876520821c825b0c5c096440f883a15f2200c45509dd0f8e5d7872087b316d42db43158b5613c2112c41304490a2618a8288854f0f8c153409d8526027213ac59504e904261688108851b10b43fa419d885a067201bc053006d085e149828c82bb057457f40c1842e247204cc09901810eee00d855507ea0d020cdc0470335086e10d88e0876715844ed80408757122402043978c122c4c020405184be0aec023805087272c7413743618a3e1d8a1a9c0470fd60de438487630c360f8c21c87c2804305640104107820e21c21a4c1db0a5508c61c9839709c10466246804081f303e408c8817057e0d0a08cc2970c1a000c186879d0572094207cc005052e06ac11385e5102e1834001830d0232094407c800c844f06ac4718543068506ae3e68041044e0d2440b40ed8f3a1c441e684250f9a0d4c3a78231094e12bc08283e90f0a16bc0d582c305ba010403081eb0e1e0abc07688ad063e1f3a0d5c711079a12bc1f48785094e04143a787ab0e1e08fc0d5804084631c443ce83530e9e10943e6844f08a2003440b823107d21e142d7836107aa146c5a886cb0766287a1b0c2c305ba01040f581f30e1e03b21a9c0050f0a079e128829705ad04ee0418387087904c621a83cd0f9a0b2433889eb13e6184c0f580a508e2103c19a87cf06a60c7c076828f15ad03e65a1829713ae032417a83070072045426a405b8f660d8440b81990c1a03e416e83ab0262016c09d81e708c6266a07cc361102e18340cc8271077613ac14d800d0c1a03e4231847b09e60f6450f436188021ecc3ce87cd06c20032200c7cd00c90eee02087b313660abc12185a908020eec0064401902e18342cd84870a5a16342c383c50ac2179c13d8169001a183423184c1097a01bc1ac8400890f178c23ec46300190eee02087b3048604fc38789b3102e06643e683bb0a5a1514299847d08c60ed223ec0410842)))) (q (q (q (ReplayFast.packedGroup 6 0xbdc0d540a994c602a20cec421029a1c4c3d480470f4a23b451384e109b60c8c1f884c5114e1f24349833b089502260a687130ba202240ce8421029a1dd43e889cf07e60c8c12e896f008e1e9429684d30b4614640e382f703561e3413383ee838f1dd43d487a503c2065c29587af038e007c0b58b82833b10840a687750fa2273c1f9832304ba25bc3898089008e1e9451384db114e000441a84c50c8e19f400f82cb058205bc13182da81cf039407d40af88e61f7201ec0af007a093401e848b0b4e137405781f1061902be2d3803d01ce0a5c05740e7807a039c14980af0b4d034624580d081cf00f40ce848b092600f40ce85a701ce122c184822904b207c604b847d01f9039e01e848b01cd067614d85a7033a10a423e81f0833b00f426e848b05da06741a085a70a220b7c01c8b23002a065c23e8487097a0e941c242ed85be00f42d3848b09ba046421c847d007201a459186c485bf00f42d384dd08fa1222126c48b060d08ae11582f5091a093216bc25106110ad6245830b04720bd424684910ac21fea126c48b092d08d622380f68457122c1844227923e1e8210ec197092501a61ed8068841f122c14982e3060d081629d88db158e17742ec8adf08aa16fa02dc2f1075e092c040805507b6269a01ec701040a1edc01e8039029e016a102c03d03ff152401c403d8e0200f43db860708fa178c3bf83ab0976026625e842d013107e64938204829716b42d78312807b052c01c84010f5214ec2e882f313a61e3401e80f683eb0e6435f41f18c0e046425d41d7815e1c520a5c7010e7e075c0d380390296016e01c853f009a24e415c87a900b61e320d3c1a70f6d075e39f81a703ae00e20f0c1d50759077e3f3842300720c8422381f709e2144c29e821c83af1edc303847d0bc614b43bf83ab029a12ec49c842d0f51074e19084be839b0ebc1788080835703f41d782f10a71069e39f8039029a17441ff86e1088e0f8a059c0b3084d068e5948af10aa900e601c871081f3122c16e830680731ecc01c80f883370b0c0d384dc807300e440b82bf11f6089c3a7415185da0f52098c0e501ba119c04081d307f1014e02a80fd001a0394070846707f2014c098413b8606109c06e82b503ea0032098c1d70901041e1288291060503e63d980f90072205c0638107018a1e74097c42705fe04a606e846081f303e43ce87b3020f00e440b87cd068601943a740f98f6613ac01c881701f20c2412a824d0aa903e617d80c481cf125c068c309091a109a02dc47d0c0e178c21684bb098212341d283db070a02041778b4e80731ecc01c878500b61c4400282930e9e247c36789fb0f39016e01c878500b618341ef871107d21e7438880050e9e086402389f30f9a108406b801901570b0c16f808303fe2b3201dc525075100e601d805b07be1834030804700721e7415c82c90ce208ac19781068073016c1ef860d00760184388804701a2108412e87cd007209bc0a286230c3603b432584470832119418b8503143e02ac28987bd0f921db41e585450d5a09142f5858880731c4402d83df0c1a00ec06880ed083203e4388805b07be183401d806101a20a5c210880501da111c2328317143e20ec38880ed088e0a5c3f183cd15f21bb40f68561043e17ac29587ab099e077c0f080830072039c36540f98e22016c1ef860d007603442ef80ed852e03dc06e82f505ad034621087cd0e9e26ec367816b01ae0ddc35d85330a8a1d0a01dc0d100b60974023871101da1e7413780f9056e00ea07cc7cd0e9e054421e8129132100ee02d83df0c1a018412e80d1008e03b43ce87cd033600ec0b5820e81a3016c12e804701da1e7411a80d081db18341ef80610b920b2443c867113e6086419781eb020e0aac09781cd0cd6192405540d180b618342e883df00c21c44402829d001e0b0433c869500761d3c14b843d02760b0c1c380ed0f7a00fc3f180a50856034201dc29d01f2016c30683df00c21c4440282af067a04c43f1842b0d9a1b2c02c803b01fa003418084650aa104c6210896701d903e602d860d008e17441ef8061084220142ef839906da287c075879d0ce2184c0528471072e13ec09887e281d7039425680fb070e07e415a405b80b603ac31e878481d71c440d180f901d6016c3e6800302861e720d1c05b04a2275c38840f981f21c420c7c2dd08a503e60d5805a81d7016c07c8710817f0b74249405b8e221d3c075805b13721e140f881a280b703ac15c879d13761d3c05f852d0f9a1c440f88785031e016c1bbc2431081016e23e842900b612ec1578118831f1d3c075880505721e7405f818f00c20b74184852106ee126c24b418f88fe016a075c74f031e02fc1cc836d143e174402387110a9e1e140c9842108b21e7420c84a30262172407587e2894711ec24b84dd0913015407e4459817e0e641b68a1f046b10641ae419388b208d20c7c0470e9e02fc1cc836d143e201420b83e10a5a1c442a78785031e0184108841906ba1e740c28193068e10442218499092e158426e85850106128c39944438912110c21384ad09931374184441180c2105c131827301fa11c402a84dd092d064e3f1851106820f340c9435d89ae03942568554831f153c3c2874f017e0e641b68a1f0a5a11640c7879d030a0d6421684bb08e2184c1d543598a220d0404d80150756) (ReplayFast.packedGroup 6 0x34105820707462c2409b8163006a04c41bd807b01dd02260028297087a066c3c440798e2a10843ea82690ea605342a787890fa2027c02bc2c309ba24dc3de80830179002600f80210012066403c808900ae0a6a044c3df061a095409940798012022401083df003e153c01e8039033200841ef801f029a2cdc3e8808d0832119403c821d013e25c203cc021003e023420c85e100f1027e2498497061215842388239084e0b3c56180ff0a6902361ef85e301fa01540fe84c8811300841ef801f007200240cc803d098610840a68a9910ee14b41f884d900f2124c24b83090ac211c42138315059e12a407f81710f5501e600f802105ba0b9c26e842700aa1352004c021003e00f401c808900f21be44fb82fd011a111c520846508320f7c004821d032e00bc17384990e0e0cac21f408d8dfa0f7c2f1839906da14b4004808d0e0e054c38684430422126424b8561058619cc05387bc80f300f40448021003e00e437c82fd13ee0f7c128830d00f2111c2f080af08e2129c1e2802309ba015404f81b3041502be26183df0932125c09a84dd00aa11d203cc3df0bc60db41cc807908860022044c02107be007c01e80390112153c3a08047015e00bc3a280bf0f2e106423281510d7d02fe044874107be153c39d825d005e10842f1852d02da08440c7844309461cf424b874b09ba10441f08083089e0f741e040af804202241ef801f0a9e1cec01e84210e8200e42618179005e056422380af017e126439e847104c609ca057c42109861cec0bc87410ac204d418a81c50562149c39e88a704c620d4349867304e602bc19c415987be02242f1839902da110c03c415183c208740cb815082a711ec0e880e6809b095c2aa401f803e00e4080803d009a15243ea814f02a50136026801f0072152438a404d8042007c01c8101007a14fc02685490a3a1f543a985050f42137c14b878905ba0d440ee821106060bd407f842107e20c8c1a98272803f040401c814f007a0564381801f02a714fc1bb8190803f00e40a78101004214fc01e84db098e0d444de83df009a2e745ad83230e0e1be402b86ff02561bf400f80bf02a61c3425586f082b3008408083df0072053c01e808902b214fc0c88b3706ed056629f8b9d0e7a0b740c180be82a70ac4010413389ba04ca0a8c2e7087e12620a5c4dd060d051e16e8291034504ce1ef830682032c8c01c4089852e0f7c183854d13ad008638080390042053c04487a5007a14fc48087a9008a2c8c1a889bd09b604ac18e8323098e0c3c3d7801f0eea0a540c481c3077a009a073c47b09f502362108321054e29c422781d28053037c07b4021807a00e43d2819d0112066438080290eea0c4c1f0802f0f520114046815100421e32060ca6308f22372010c0390332052c21084c304be168c2e683dd0f4a0084054c26f028e2b7c3e487dd089e00ca010c25f007206640a584c30b460f7414a87a5054603040938147026622240b4831d15f61b5402c8020811b0a540c48afb02a61ad2014c02909861c040cc87a50296097401787a9008a02a43c6808d1602051c35d80e707c20f742d187a70b9a0dd44ea40e788422c040a386bb0d362b7c35884c302f20ce40e2808504361e9c1318273090a10ec2e682a8811b130c12e87a501ce02341f083dd0b46030613683ee811b108426181790f521c043d287af0856030406580a504fa0a8439785a307a602344c4841281cf130c12e814702ee04cc14f827a81830f3c261841307ba168c2e687c881530adc05486d500b205640c583c7120a0bdc07340a984c2071a014c1990f4a1c040a580a90f1a00a4210825d005e2c040a38adf0d76000434d8665067604040be80c104220b1415285cd0fb90406311864b0d760974287827b0596042c55783e507ba1f243ee87a700670c8c53840298e0202a43c681990f4a10840a5825d005e1ea40958045006604040ec81bf0472092c07f8a0d0f5e0f841ee8029043e05d42c584a50ea100a63d583d30b1616342b0856f0a7a00a4360833507ca1a920ecc1990f4a1084380814b005e1ea409e8159137a273c03587d10f5e098c4e3801f14c205d42e687ab11d61d1c0468a330b1504060cc87a50e02052c12e802f0f5205a40d7850f04f610ac08082c505421ebc3d583e107a602341ee8a610b1a14f400f403383321e942108701029600bc3d483cf006607d409e8159137a01ac3e887af04c612bc112801f02ea23aa019c70103321e94210814b04ba00bc3d480450472092c07f803304fa143c16282a1141a1ebc1f0899f14c20762019c4210e02052c1e787a504ba00bc3d480a5019610ac3d783e1044a0f7400f874302ea18e4319872911d6013c019809283eb10840cc814b079e04ac022825d037e05a4287827b014a0a8450b87af07c20894406402f88420c8438982a70476051c56f897f0fba18b401740a9838e0e6405441f180a607320cec03d033a00e20d3c97d0071040e12e82110f56040c080827c833b25f43db408981121cfa0b6c36d03e902a60cb8348811300f401c8089099a02a4439836681531dd429f87a506ed02260d3803d0072022405481510f1902a60a68421008e097c4e783dd0f4a1c040ce87d107e6134c2d183ef107a0a8c5c1816d0e260c8c2e686f30d2a0cec3a1864d04e21ea427b87af0152267a0a8c151038f)) (q (ReplayFast.packedGroup 6 0x100c051411382261c0c3f7871483271e241fd87a0822705f41c681130536063c21981390172109c18640b9892a02e42044191803a082a0c7c0f5075204dc11980f509420ea2089c38d02b205dc12881630416080c00e81130751062e11387528313061c0aa402185c203d40104039857e23ec2a180388297122c14b8a910295060e05780d5139905fe0128a73002905f60e786fc80030ab4000401b80360b4a0bcc3bb000105de24f8000800f001c0004175803607ba0b6c45f0001058e1c5800082c3006c147415782ae00020afc50100010576104800082b72c640004159832a00020aac50b0001053e235800081eb03d4000414d873a000209bc2bd000104ce19f80008257057400041298f5a000208bc25b000104560af8000820f006c31d40d5872a0002057c371000102ae27280008153139c000409b89c60002048c5a5000101ae193800080cf1424000406181361e8201cc5d90b861cf2017c2dd0455006e2688000801304e42a7400180c209c400480390036045400087a50e7e1c04189802f10ba1ea405280450f81000603080d50a8e00040308009022a16a401c801b08420a4c00283e90e821cf406b89eb13e602ac1818255084e085c0b4861f071d018605780090072006c000811501521e9439f87010eea01843d7802f0f520244022812b08560754035833300ce02fc1b48059120a0f1c3c640a9801216a408385c9143a006c21080390012035c2e485a9015226f44e7837d02b5041e00485a9022a0004083813d01521ddc3a08b3b02a61c0a054c26b04da00242d480390036108406b8adf01521f7426285c507d6297a08ac0090b5200e400d8421029a2cdc4de80d702b6041c19185c913da1f22083c01b0842002401c8b3701ae26f406a800102b60c8c1a740af81aa1c543c480d50036002409c80010f6e09a43a98039029a26f405740ef81062b3206ac1a70035023609484268097111c076401b8012041c077801b0f6e11f4000808d0f1a097c01c814d00121e942d48219022e289c09b89bd01ee19bc06a804b0229045e000808d0f1a002401c82190b921e942d4852f029a053c4f689cf01ee2eb406a84c3022b097c01c814d0012172400088350c3619bc33082ab02fe0b341a2862681df03bc00481078072006c29d829907e22b72077c039003600040a68b37137a075c077829d07d2055401c814d000200244b7870f04ba0b0433c867b106a19b426389b481df006c01c814d166e26f400081070c1a11f41da852d06da0e645138add06461f2407e80f7086a07f400880ef022a0c22083c009003600e40a68b3703ae26f400085a90f42172412f89eb13da273c33785a30986012c3c48293071e015420f81df01f9012e33882c9136e06e200dc039022e006c10280c70ba20f8a00dc001022e00243db847d00721cfc3d285a900961dd40eb801b011a0f843c68bad0b92097c4f580f701fa1314263866f01aa015415582c306ad012e00481170f6e11f439f87a5000202343c68b130ce2184c2bf814f0096108c20b87a9020e1eba025c0090b52045c16481eb136e184c4f585c900721e94000804b14e20c8c099404b801216a408b82c903d6184c12e80390f4a000421b845700960ca2046c2b70119053e01c852f0a7a00242d480010b9219c416489eb0c2626dc099c28914c218fa08bc009022e000401c853b0532111c09980c512ba0954213873d01ba0e1c2304133822e00041a141178002002408b87530c1a11f41da852d02da03ac469873d02a2053c0998b130c260d6423884e8822f002401c800103ae0a5c08b81e904da08520aac78908fa1e241da80eb0a1902ce41480b30605054e14b8251087a0b0c1c38591126d054600282930ea618341eb414f8e761e2414b811682671d4c3068193026504de01c80090ace23b40d8861e80bf091c02f41358abe109a099c16d0bc5045e306836a820311a407e40cf89f2023607e80f700b20f22037c40b0809012e136804a800307fc0004033938601ba000c0010e1600e2000c033007214fc0a7800104860554118896b15ae25ca000c0330002075c04682230f5102360eb808d0202033c00287530c1a0272067c7010e7e04ac00485a906261ad42168045082e0ccc19a8523019d02363ba873b07ee075a000c039029e14fc00485a909b6131c10888db04ba2c8c21880010c461994325817d059500ce01c853f0012108446d8033029e035c0464113845e128201dc3a900761bc411984a0820f15842f5816108d902fe309849d0ce102f6052885d168900ce227854b006502be004806110121f542d4803908421c4c4e787d10fce140c1f9842b0646156c196409f8d4a1db201ec30d04aa052a004c039001225f401e408d8f62136a03cc2e3020d00d618d8aac8043065c013401f85860b9c17287bd120625da004c0090e2a008400f800901121d4c01a82e3003100d60108039007a007c0048421008e02243a9814d137a1f543c4825d12de154c4e787d102b60c8c03c852d09a6168c01a84350f92189413385ce80f305344de8047144e084441a867905b6098c1604035807a008400487d50842007c01c807901121d4c3c4814d0fa2015c2a984b30fce01ec4e6803500ba08e41808427001a25ac089858e80f70e0c0cb81e108ce010408b80f6806b008400f8009007a02244e6805d01fa) (ReplayFast.packedGroup 6 0xbc00d829704d22de40118789077e0d040a7816904f609fc16180a5035a0c12011c0d90f1e1fba00dc00d001e000400d803103ad006e006802f0916028c1288177004600ec26e80af01aa015410080b108b603f2007c001001e006c00ec7a50fde1eda00dc01b0eea1e943db810d0f19006e3db801585e6031412580dd01f600740fe8162801f00040ac800d001e006c03080ad052e0564037825102ee09a421e85f70266061c00a82f907620d0200dc00f02b201840188342801f00340008047001e006c14b80ad0f12137c01480ed077e0d04014829702b200942aa81af096a2a42014c2d9049d006e0068001001e004e05681d6801f094401d800f018a060a000c199008e00341a3801300520104380800100360dcc46a8b7903320124545878107c2176c22684550b4604b45d240498332010e3c687af0b860f842ed844d08aa1b94096880080830d1c0cc870100b60dcc00d4029801a004c1a383f7019e00a4018c7030fdd00a6245825105ae010c26e4013801a004c3ba87a50f6e00a43c682c906e60142014c7b70f4a1fbc1164017815a0d0a009c34700260664056801a8027066412880c50035003e22d80ea801b024400687a5001e1edc17487ef08a222343c681cd04a60312006c091001e005c00687890e761144063846f111a035c3b9400d802e011c007825d00521f543a980130fce00340a48845079a090c367837703da04fc0b785330d8d00361e684210faa097402086ed094e11c418d804907c22754239831f00ae00343d089290f5600c412381610a2a2a5a006c4690276125c00680fd0602014c098404980c602241bc833d0d2e1212020c3cd08421f5412e84470892113c02c83e100921e844948027008101662278449088e0f3421087d504ba01243d08929004e0edc1f380418062058428b85190b4500c65ea83610b09009e18d82c7023a2ab2009c7530faa011c1a380f50026090c3678355027e05a44bf80270c5a158403f803080271f543a984210026202407a805d13aa030418e805700b201ac3d0892904e611c40208197036a01ec0938157114e02a4384852d17a901ee0bf8335133e02940f2807b088203c40c18467040e04541bf80db084d01ee006811f0a7101ae15b82b30882038423381150e490176223805981ee03f434f805d00aa13740208197036a02044e6404985ba02340f8401381ea05341d4813702ae065c0b4850f014a039c0c1801300d602a2014c00f002e011c2108451018e290444687ef0052090406f8057015601ec1fa80c501ee03f42178097011a030c02c804901961bfa055c0c701561e4a03dc3cd0dda129c08280628053114444684210fde031c06f8057018a03f40fe8427011a0174014807b1185037e063873d01af0b74055c08d01890206014808080c7022419e869b0d2a197416d8063024102264b387ab024205bc11f8657152e0994110827a802f005c3c4842101560d0a00bc00f002e1084023808904ba02ac0678347068210bc0a781af0e29033e0cc801a8157114452087ee814706d40c44017811205640cc8047133a1f5400d83cd014614b400b40a384ba08440ee85850ac205540b4827b04fe042c3c3862705720e4a00bc7d504ba10842a285330e2a026c3d082b9072609bc379813d002e0a9a04dc29705ba0c0c17a80b508c603ca044c34301121c52007c091001d00de06f80fa801f003c008c2f30f6e1e941748b3f0fde033c46a400f801e004408b4017863a02a2008c00f01d2004400785a904921e242108017006e1f9c3a987d504861b3c0f98192806f03d40c04017852e04e400b4011801e092438a400f806e0394089809b006e003c008806f0b522cec21080d7015501be0ac817704a20a5c0b180a3037a00741c181f8802310ac0ea806e801f00dc008845d0f121f9c01d875308421f542d484690272035c0f9870f001e0e440778a2f152e1df428a816081df0b0c0778386801f119c4e684ff01f6003c0708628813700dc04d80e58a5a295c0c1409b813602e62bb8714813700dc008809b007705dc128819102c50046007814d02ee09440b1812b040601ac18c81db002100de1c0838d01720ee405c852d006e04e401d8a57074d00ee21a803b01ca00ec29685a914ae1f543c487a10fce1084134875303e615fc02f814281cb14b421a85a909d60a5c07287d50f121f9c3a9842103e60f3402f85850287040c1e78abc81cb14b42de85d7088e03aa05cc0370172039408bc249074d039607280e984921f543c481430f4103961c6818f02fa1f543c487e7084203a4072815b088e0c5c08b875304861b3c0c9c27906a9045e14b811704ae0a020adc0e501ed045e0ac815b0f8a045a0bec5bd057e039411a85da817302e4089c3a7167e0aec22e84f28147001c05140b9806e10d41c68381031e028c055835d0882031c234800c81570fd42d48b3b01561e243a987e70f42108443c81f30592184c49485c902d607ac31f40ab8b522cec2de840d14ae14c405582bb167d02ae3b9873d0f2610840f9870f080d028e0ac8251052e058c0ad833080c301843c44037806e031c38a409b853604e42754037871a0e0408983b902fa044c2968037007610cc52b8192807703d401d4037822604e41c6809b0156135c01d84a10866005405c8081006e0a6c275403789f200dc1c48631088a))) (q (q (ReplayFast.packedGroup 6 0xa4c059401380220014004801300f21bfc06c871480230244004801b002e0084008899d00490046000878909de1d4c2b48010804b0004003842506220f340138ab508ba0094008c0110001009e22e84b10e79008600080070fce1dec3a288fb00da061414589f10ad21e4c08587870106073200bc017004226743c480270f420b7401540278002109400382b9004e00bc0198473036e0cdc29b403380021094580814504ba0f3411e83110b560e4c35886270c36072c122808f0c8e0d6c27682ca805f00041e6823d084a2ab425387ab010e0fc411d402b80020a5c003809b0606202411c841507660d6a010c0070fce1dec00b82bf0a8603642ee804b0f25006e00480070fb6008400d83cd00021bf437c8ab5002305cc0c2828b13e22e8400840218002001c2d58311003e1c1c1e6823d0e2a1bf415f8543034a2afc56881dd020600d43b1401f86861c5200dc0070e0d005e000825102ee0a5c21e84dd007e01540dd807d0401002604880010b62001c0068567116e002412487e709fa006c3c440098002159c09c800d001209a42a784ee8013000409c800d08a20024446826908ba005c1578772803700042d8856705d60f3455d858b047a15142998245013e1e6a003c091000d00661b28000800f006c010802b000e007c2458019013a00043a9847f0f11007e000801b004200ac00387d500321d4c12182af0ace1e24149828d1012247c36783550b0e105c3d0816902e201fc2a28533083e0e1c142882d014a16ca00cc01b07ee0082003c0010036008421680070032122c2a7878909de158400f84928033000401080070ea60abc3c483e90f4200644b1402b8036008401588fb005d00c61218558805f006c010842d005e153c24585bd0002153c245829301c60b0c18188bf084d00be010801b005600bc3bb801c805f006c010802b000200bc245806d0ac227c416180d1092100be1578000805700ac0188023005e0d7a018c0ad005700042168007018a117406384270e7a00ec589873b052622fa010c715002b00c422e83430029006e000800d00362674010800505261d4c48f83650f410086000801b133a1e24010847f0ea50086000800d003626743c48067052e011401087a10052013403b40218a3a2c0409e80c9073e070200dc001001a1084003802100361f543a9878909de27c4145821f02160abc2b1818505aa1a2c340868900821e9c4534021801a0a4c2a7813905c602ca00dc00108a2001c2108a41002e1174062888d04721dcc05081730175005e22e8998801b003405c4013828e04e431e400d801a267438a401182161e1a006c45d0e2900060488001001a005c0088012802f05e4022815e802300040068293000a004400b848b01f2153c01c84fc802f00340008011002e267427e4017841a0002008c011001a000414985a9002e00841c784fd07d2025412a87a1016e0c0c2e4834105860a0c0194017801a00041498005002e1d4c05e88970f42247c0044011801a0004149800500560b8c0088753050e0832008c0f500220b8c14980050036122c066854f043a096402180688037267400d402b81ea0034000829300560e3c0398071074220240b384771462059405285c914fd00ae0068001004302b400dc0c504aa0e3a00cc2c30031005e006800108a204e42a782bf13290036380800d0e2900460da818c801b000400682e30022122c10e80430062122c000802b023500462288703111a1fbc22e86fe801b1c04006800f801e075c00b8014801f075c056845c801b003c0068010801f1c542de819f05761bfa006c7150b7a067c15f845c800302440008013001e0004006848b003600dc3c4875304ba05241218845034214740b487a100420b7418481f70aba03f404b825880370034245803d0536006c021802b013200ea021c0c703ed006e0cb80d5003500ee24584bb0057122c2468489084e132200dc41b0041003e0008013001e0004006801b006e1e243a987150fce1f5412186cf06aa09e4015831b05a20f640848111014a029c28380ca806f00dc3bb87ee806f0afc12e884506bd006e000801b0eee1e2439d801d818e019406281350ee5006e000800d008e003c00d87530faa1c3c01b87a10592172433888790c2607ac4db803a803709742de80c7018a08e412a842701fe0d2c08681350f261cf453280a10e1e00b447383e10b460074020801b020d01060b58141034100b6214848f016a078c092401d8c6e19643138123005a0f44123805f01261504027400f8002003c009c1c905e60f8a007c3470002011c006800f002610b405687d50f121d4c121813f0d9e0d5435d816900561a6c09b80cb067620240528417133d004e007800d0025003e0008047001a003c00e87d50f121d4c38780370f420b242e480bf0ce221e430981eb02ea029c01dc16b0c7d00de234810103ee05742ab816c803b03d4216845d018a109c1d8801d0eee1cec012c0650ee500760628427018e08e459d810d0e7a1e640508025003a02bc06a81fd006e230a012c1fb01f9007620b83e10b7a02a418e839b13aa11c42ea89110971006e29885650b0d003e00680010536075c0078015818e299437c400f89d60314063812e80030034000800f003600743db8047002a23540cc8775018a010c1d8824a80371c04007c00d001e028c00080470916) (ReplayFast.packedGroup 4 0x3c16e8022801f0a5c15a400d800216ac19b841d0d9209d413d87bb0586167411b8490800b002400a81d6800700040048003000a00342b382af001e090c0a4891f0d9e06a42c58171011600441a680750dea18542cb810f137d00460038128801f00042b381990b56001c00580910fce13bc14983e90f42172420785ed02ea11c41b7400d80020014001803100020abc2b385ab162e0b0c45b801700390016004800e800700042d58009000e004c00685670022000c3a2841d066e0ff400d80748007105c0008297000a159c2d58007116e0064306800300420cdc56083fd0dea01d404284f509960b0c13b817b0616198411c82130d490086000877b16261e4a00cc0010ace1f9c3c4833707fa01d413b84f480230024009800d015a000404880190002159c2d580070b7a00443a2841d066e038c1fe801b89ea09dc39d82930af9004e0008009001a004c3a5852916261e640f380ad1012183400140138036004a00fc0910f11006e056800101221d4c00282970f122c4c3d08029077d00660a887530f1205dc58981530f41004e00080910852004c0a887530f1210f416183248027001c0628255005a109a008c001087a0b0c58b400d801a02440568714801b1be4048801e8013024400880090026003414982e3002e006401c818a802f)) (q (ReplayFast.packedGroup 3 0xc00287a50b562afc1b18875000e1a9406283350d5e092c07f851b09061ebc20a8a310f52029421680450195003e001800d0f6e0bcc25b80010b7a159c0628239137e0f0c2c5400d80061edc1798451111a1e340d580030f6e114417983e31329002e00183e28013000c1744007800221d406983ed0fc1001638080038012000c002820f000200240028003000e002c00780110026003408c84290809004e007801e801b122c003809100021f9c2778753101215840b9800c80230024001814b0009003e00480050006003c01b801105ce109c062401189160c2411c8427091a12442b0858b078a031c25e400f8686) (ReplayFast.packedGroup 0 0x404880088003024400187a50f6e1fbc00187b705e60034005800f0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477327 : (runProg 6 (evenMask 217) (s2477327,get4 s2477327 0) p2477327).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h3 h10 h26 h28 h32 h42 h52 h56 h58 h60 h64 h80 h94 h106 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u9 := (R u42 (R u26 (R u10 Z450 10) 26) 42)
  have u12 := (R u42 (R u26 (R u10 Z456 10) 26) 42)
  have u14 := (R u42 (R u26 (R u10 Z459 10) 26) 42)
  have u2 := (R u42 (R u26 (R u10 Z460 10) 26) 42)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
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
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2477327 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),Z4131,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9)⟩,(R Z1123 u94 94),Z2201,(R Z3261 u125 125)⟩,⟨(R u71 (R Z333 u69 69) 71),(R (R Z1366 u28 28) u155 155),Z2404,Z3608⟩,⟨(R u7 Z710 7),Z1650,(R (R Z2646 u113 113) u123 123),(R (R Z3945 u12 12) u32 32)⟩,⟨Z945,(R u101 Z1891 101),(R u56 Z2863 56),Z4042⟩⟩,⟨⟨(R Z87 u74 74),(R u7 Z1149 7),(R u60 (R u42 Z2235 42) 60),Z3322⟩,⟨(R u65 Z424 65),Z1451,Z2435,Z3665⟩,⟨(R (R (R Z779 u12 12) u14 14) u32 32),(R u42 Z1726 42),(R u37 Z2716 37),(R (R Z3965 u14 14) u32 32)⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),(R u101 Z1932 101),(R u57 Z2928 57),Z4063⟩⟩,⟨⟨Z185,Z1194,(R u101 Z2311 101),Z3386⟩,⟨Z541,(R (R Z1524 u14 14) u32 32),(R Z2487 u80 80),Z3820⟩,⟨(R u26 Z866 26),Z1813,(R u56 Z2767 56),Z3985⟩,⟨Z1020,(R u101 (R u71 Z1999 71) 101),(R u57 Z3111 57),Z4083⟩⟩,⟨⟨(R u7 Z304 7),(R u57 (R u26 Z1244 26) 57),Z2370,Z3500⟩,⟨Z631,Z1585,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3913⟩,⟨(R Z912 u90 90),Z1863,Z2806,Z4005⟩,⟨Z1067,(R u57 (R u42 Z2067 42) 57),(R u122 Z3201 122),Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4145,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1127 u94 94),(R (R Z2219 u105 105) u123 123),Z3294⟩,⟨(R u7 Z340 7),(R (R Z1390 u89 89) u123 123),Z2411,Z3612⟩,⟨(R u7 Z720 7),(R (R Z1656 u80 80) u94 94),Z2689,(R Z3949 u12 12)⟩,⟨Z952,(R u101 Z1898 101),(R (R (R u56 Z2883 56) u64 64) u184 184),Z4048⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1165 71),Z2256,Z3327⟩,⟨(R (R (R Z514 u3 3) u9 9) u12 12),(R Z1472 u157 157),(R (R Z2458 u64 64) u176 176),Z3689⟩,⟨(R u1 Z814 1),Z1751,(R u101 Z2742 101),(R Z3969 u14 14)⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),(R u101 Z1936 101),(R u60 (R u57 Z3000 57) 60),(R Z4067 u32 32)⟩⟩,⟨⟨Z190,(R Z1203 u32 32),(R u42 Z2330 42),Z3425⟩,⟨(R (R Z593 u74 74) u80 80),Z1566,(R u57 Z2499 57),Z3825⟩,⟨(R u26 Z875 26),Z1819,Z2771,Z3989⟩,⟨Z1028,(R u56 Z2023 56),(R u57 Z3118 57),Z4089⟩⟩,⟨⟨(R u7 Z315 7),(R u26 (R u10 Z1294 10) 26),(R Z2378 u106 106),Z3519⟩,⟨Z644,Z1590,Z2594,Z3920⟩,⟨Z917,Z1868,(R u56 Z2813 56),Z4010⟩,⟨Z1083,(R u42 (R u10 Z2124 10) 42),Z3227,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4151,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1135 7),Z2223,(R (R Z3312 u120 120) u124 124)⟩,⟨(R u7 Z344 7),Z1425,Z2418,Z3641⟩,⟨(R Z728 u143 143),(R u37 (R u1 Z1666 1) 37),(R (R Z2699 u120 120) u124 124),(R Z3954 u12 12)⟩,⟨Z966,Z1905,(R u57 Z2920 57),Z4052⟩⟩,⟨⟨(R (R (R Z163 u2 2) u3 3) u12 12),(R u71 Z1172 71),(R (R Z2273 u106 106) u124 124),Z3353⟩,⟨Z523,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2464,Z3753⟩,⟨(R u1 Z827 1),(R Z1760 u106 106),(R u56 Z2755 56),(R Z3974 u14 14)⟩,⟨Z1008,(R u101 Z1941 101),(R u57 Z3010 57),(R Z4072 u32 32)⟩⟩,⟨⟨Z284,Z1219,(R u42 Z2341 42),Z3445⟩,⟨(R Z597 u80 80),Z1572,Z2541,Z3870⟩,⟨(R Z887 u2 2),(R (R Z1842 u52 52) u164 164),Z2786,Z3994⟩,⟨Z1050,(R u56 Z2030 56),Z3158,Z4093⟩⟩,⟨⟨(R u71 Z320 71),Z1341,Z2382,Z3525⟩,⟨Z687,Z1595,(R (R Z2616 u52 52) u179 179),Z3930⟩,⟨Z924,(R u37 Z1875 37),Z2843,Z4016⟩,⟨(R Z1099 u150 150),(R u42 (R u10 Z2135 10) 42),(R (R Z3234 u64 64) u191 191),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4157,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u7 Z1143 7),Z2228,Z3318⟩,⟨(R u71 Z364 71),(R (R Z1442 u90 90) u124 124),Z2427,Z3649⟩,⟨(R u71 Z748 71),(R u101 (R u65 Z1692 65) 101),(R u37 Z2708 37),(R Z3960 u14 14)⟩,⟨Z970,(R u37 Z1910 37),(R u57 Z2924 57),Z4057⟩⟩,⟨⟨Z181,Z1182,(R u37 Z2290 37),Z3380⟩,⟨Z531,(R u26 Z1505 26),(R Z2483 u80 80),Z3773⟩,⟨(R u65 Z849 65),(R Z1787 u3 3),Z2762,Z3980⟩,⟨Z1016,(R u37 (R u7 Z1973 7) 37),(R u57 Z3014 57),(R Z4078 u32 32)⟩⟩,⟨⟨Z290,(R Z1231 u120 120),Z2358,Z3471⟩,⟨(R (R (R Z621 u5 5) u9 9) u14 14),Z1581,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3902⟩,⟨Z902,Z1852,Z2799,Z4001⟩,⟨Z1056,Z2052,(R (R (R Z3180 u58 58) u64 64) u190 190),Z4101⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z1362 u28 28) u155 155),Z2389,Z3601⟩,⟨(R (R Z702 u80 80) u94 94),Z1605,(R (R Z2642 u113 113) u123 123),(R Z3940 u12 12)⟩,⟨Z935,(R u37 Z1885 37),(R Z2855 u120 120),Z4037⟩,⟨Z1112,(R Z2191 u171 171),Z3257,Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4140,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1124 u94 94),Z2214,(R Z3262 u123 123)⟩,⟨Z334,Z1384,Z2406,Z3609⟩,⟨(R u7 Z713 7),(R (R Z1653 u80 80) u94 94),Z2676,(R Z3946 u12 12)⟩,⟨Z947,(R u101 Z1892 101),(R u56 Z2875 56),Z4043⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z1158 71),(R u60 (R u42 Z2237 42) 60),Z3323⟩,⟨(R (R (R Z436 u74 74) u89 89) u105 105),Z1456,Z2437,Z3666⟩,⟨(R (R (R Z781 u12 12) u14 14) u32 32),(R u42 Z1729 42),(R Z2722 u181 181),(R Z3966 u14 14)⟩,⟨(R (R Z993 u52 52) u148 148),(R u101 Z1933 101),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4064⟩⟩,⟨⟨Z186,(R u56 Z1195 56),(R u101 Z2317 101),Z3390⟩,⟨Z545,Z1553,(R u57 Z2490 57),Z3821⟩,⟨Z868,Z1814,(R u56 Z2768 56),Z3986⟩,⟨Z1021,(R u101 (R u71 Z2000 71) 101),(R u57 Z3112 57),Z4084⟩⟩,⟨⟨(R u7 Z305 7),(R u57 Z1248 57),Z2371,Z3501⟩,⟨Z632,Z1586,(R u122 Z2578 122),Z3914⟩,⟨(R Z914 u90 90),Z1865,(R u56 Z2807 56),Z4006⟩,⟨(R Z1072 u69 69),(R u57 (R u42 Z2070 42) 57),(R (R Z3208 u94 94) u125 125),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4146,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1128 u94 94),(R (R Z2220 u105 105) u123 123),Z3300⟩,⟨(R u7 Z341 7),(R (R Z1391 u89 89) u123 123),Z2412,Z3613⟩,⟨(R u7 Z722 7),(R Z1657 u80 80),(R (R Z2694 u120 120) u124 124),(R Z3950 u12 12)⟩,⟨Z958,(R u101 Z1899 101),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z4049⟩⟩,⟨⟨Z141,(R u71 Z1167 71),Z2258,Z3328⟩,⟨(R (R (R Z515 u3 3) u9 9) u12 12),(R Z1473 u157 157),(R (R Z2459 u64 64) u176 176),Z3696⟩,⟨(R u1 Z817 1),Z1754,(R (R Z2748 u113 113) u125 125),(R Z3970 u14 14)⟩,⟨Z997,(R u101 Z1938 101),(R u60 (R u57 Z3001 57) 60),(R Z4068 u32 32)⟩⟩,⟨⟨Z247,Z1209,Z2332,Z3427⟩,⟨(R (R Z594 u74 74) u80 80),Z1568,(R u57 Z2503 57),Z3854⟩,⟨Z877,Z1822,Z2772,Z3991⟩,⟨Z1032,(R u56 Z2025 56),(R u57 Z3123 57),Z4090⟩⟩,⟨⟨(R u7 Z316 7),(R u26 (R u10 Z1296 10) 26),Z2379,Z3521⟩,⟨(R Z647 u69 69),Z1591,Z2606,Z3924⟩,⟨Z919,Z1869,(R u56 Z2815 56),Z4011⟩,⟨Z1089,(R u42 (R u10 Z2126 10) 42),Z3231,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4152,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1137 7),(R u42 Z2224 42),(R (R Z3315 u120 120) u124 124)⟩,⟨(R Z360 u136 136),Z1426,Z2420,Z3644⟩,⟨(R u71 Z742 71),(R u37 (R u1 Z1672 1) 37),Z2700,(R Z3955 u12 12)⟩,⟨Z967,(R u37 Z1906 37),(R u57 Z2921 57),Z4053⟩⟩,⟨⟨(R (R (R Z165 u2 2) u3 3) u12 12),(R u71 Z1174 71),(R (R Z2275 u106 106) u124 124),Z3359⟩,⟨Z525,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2472,Z3754⟩,⟨(R Z833 u145 145),(R Z1763 u106 106),(R u56 Z2757 56),(R Z3975 u14 14)⟩,⟨Z1010,Z1958,(R u57 Z3011 57),(R Z4073 u32 32)⟩⟩,⟨⟨Z285,Z1220,Z2343,Z3446⟩,⟨(R (R Z598 u74 74) u80 80),(R Z1574 u32 32),Z2547,(R Z3896 u12 12)⟩,⟨Z891,(R (R Z1843 u52 52) u164 164),Z2788,Z3997⟩,⟨Z1051,(R u56 Z2031 56),Z3167,Z4094⟩⟩,⟨⟨(R u71 Z321 71),Z1353,Z2383,Z3545⟩,⟨(R (R (R Z699 u74 74) u80 80) u94 94),Z1597,(R (R Z2618 u52 52) u179 179),Z3936⟩,⟨Z926,(R u37 Z1876 37),Z2847,Z4034⟩,⟨Z1103,(R (R (R u42 Z2138 42) u58 58) u170 170),(R (R Z3235 u64 64) u191 191),Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4160,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u7 Z1145 7),(R u60 Z2229 60),Z3319⟩,⟨(R u71 Z366 71),(R (R Z1444 u90 90) u124 124),Z2430,Z3651⟩,⟨(R u71 Z749 71),(R u101 (R u65 Z1698 65) 101),(R u37 Z2710 37),(R Z3961 u14 14)⟩,⟨Z971,(R u37 Z1911 37),(R u57 Z2925 57),Z4058⟩⟩,⟨⟨Z182,Z1183,(R u37 Z2291 37),Z3382⟩,⟨Z535,(R u26 Z1507 26),(R Z2484 u80 80),Z3774⟩,⟨(R (R Z859 u89 89) u113 113),(R Z1788 u3 3),(R u56 Z2764 56),Z3982⟩,⟨Z1017,(R u37 (R u7 Z1974 7) 37),(R u57 Z3015 57),Z4079⟩⟩,⟨⟨Z291,(R Z1233 u120 120),Z2359,Z3472⟩,⟨Z626,Z1582,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3906⟩,⟨Z903,Z1853,(R Z2800 u120 120),(R Z4002 u32 32)⟩,⟨Z1058,Z2055,(R (R (R Z3181 u58 58) u64 64) u190 190),Z4102⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1363 u28 28) u155 155),Z2392,Z3602⟩,⟨(R (R Z703 u74 74) u94 94),Z1637,(R Z2643 u113 113),(R Z3941 u12 12)⟩,⟨(R Z938 u3 3),(R u37 (R Z1888 u5 5) 37),(R Z2856 u120 120),Z4038⟩,⟨Z1114,(R Z2193 u171 171),(R (R Z3258 u123 123) u125 125),Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4141,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1125,(R (R Z2217 u105 105) u123 123),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u7 Z338 7),(R Z1388 u89 89),Z2408,Z3610⟩,⟨(R u7 Z714 7),(R Z1654 u94 94),Z2677,(R Z3947 u12 12)⟩,⟨Z948,(R u101 Z1895 101),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4044⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1161 71),(R u60 Z2240 60),Z3324⟩,⟨Z493,(R Z1469 u157 157),Z2444,Z3668⟩,⟨(R (R (R Z784 u12 12) u14 14) u32 32),(R Z1735 u2 2),(R u101 Z2729 101),(R Z3967 u14 14)⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),(R u101 Z1934 101),(R u122 (R u121 Z2977 121) 122),(R Z4065 u32 32)⟩⟩,⟨⟨Z187,(R u56 Z1198 56),(R (R Z2325 u105 105) u125 125),Z3422⟩,⟨Z580,Z1564,(R u57 Z2493 57),Z3823⟩,⟨(R u26 Z869 26),Z1817,(R u56 Z2769 56),Z3987⟩,⟨Z1022,Z2011,(R u57 Z3116 57),Z4087⟩⟩,⟨⟨(R u7 Z306 7),(R u57 Z1250 57),Z2375,Z3505⟩,⟨Z635,Z1588,(R u122 Z2584 122),Z3916⟩,⟨(R Z915 u90 90),Z1866,(R u56 Z2808 56),Z4007⟩,⟨(R Z1075 u69 69),(R u57 Z2076 57),Z3211,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4147,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1129,(R Z2221 u123 123),Z3306⟩,⟨(R u7 Z342 7),(R Z1392 u123 123),Z2414,Z3632⟩,⟨(R u7 Z723 7),(R (R Z1658 u80 80) u94 94),(R (R Z2695 u120 120) u124 124),(R Z3952 u12 12)⟩,⟨Z961,(R u101 Z1901 101),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),(R Z4050 u32 32)⟩⟩,⟨⟨Z160,(R u71 Z1169 71),Z2267,Z3351⟩,⟨Z520,Z1487,(R (R Z2460 u64 64) u176 176),Z3746⟩,⟨(R u1 Z821 1),Z1757,Z2753,(R Z3972 u14 14)⟩,⟨Z1002,(R u101 Z1939 101),(R u60 (R u57 Z3002 57) 60),(R Z4069 u32 32)⟩⟩,⟨⟨(R (R (R Z269 u2 2) u5 5) u14 14),Z1210,(R u42 Z2335 42),Z3430⟩,⟨(R (R Z595 u74 74) u80 80),Z1569,(R u57 Z2506 57),Z3866⟩,⟨(R u26 Z879 26),Z1825,Z2773,Z3992⟩,⟨(R Z1046 u5 5),(R u56 Z2028 56),(R u57 Z3124 57),Z4091⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u26 (R u10 Z1305 10) 26),(R Z2380 u106 106),Z3522⟩,⟨(R Z649 u69 69),Z1592,Z2613,Z3926⟩,⟨Z921,Z1870,Z2821,Z4012⟩,⟨Z1091,(R u42 (R u10 Z2130 10) 42),(R (R Z3232 u64 64) u191 191),Z4117⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4153,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1139 7),(R u42 Z2225 42),(R (R Z3316 u120 120) u124 124)⟩,⟨(R u71 Z361 71),Z1428,Z2421,Z3645⟩,⟨(R u71 Z745 71),(R u37 (R u1 Z1677 1) 37),(R u37 Z2703 37),(R Z3958 u12 12)⟩,⟨Z968,(R u37 Z1907 37),(R u57 Z2922 57),Z4054⟩⟩,⟨⟨Z178,(R u71 Z1175 71),Z2276,Z3372⟩,⟨Z526,(R (R Z1497 u94 94) u125 125),Z2473,Z3756⟩,⟨(R u65 Z840 65),Z1765,Z2758,(R Z3978 u14 14)⟩,⟨Z1011,(R u37 (R u7 Z1962 7) 37),(R u57 Z3012 57),(R Z4074 u32 32)⟩⟩,⟨⟨Z287,Z1222,(R u42 Z2346 42),Z3469⟩,⟨Z599,(R Z1577 u32 32),Z2551,(R Z3898 u14 14)⟩,⟨Z894,(R (R Z1844 u52 52) u164 164),Z2797,Z3998⟩,⟨Z1053,Z2033,Z3178,Z4099⟩⟩,⟨⟨(R u71 Z322 71),Z1355,Z2385,Z3551⟩,⟨(R (R Z700 u74 74) u80 80),Z1598,(R (R Z2619 u52 52) u179 179),Z3938⟩,⟨Z928,(R u37 Z1879 37),Z2850,(R Z4035 u32 32)⟩,⟨Z1105,Z2170,(R (R Z3236 u64 64) u191 191),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4161,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u7 Z1146 7),(R u60 Z2231 60),Z3320⟩,⟨(R u71 Z370 71),Z1447,Z2432,Z3661⟩,⟨(R u71 Z751 71),Z1712,(R u37 Z2712 37),(R Z3963 u14 14)⟩,⟨Z973,(R u37 Z1912 37),(R u57 Z2926 57),Z4059⟩⟩,⟨⟨Z183,(R u56 Z1186 56),(R Z2299 u173 173),Z3384⟩,⟨Z538,Z1509,(R Z2485 u80 80),Z3810⟩,⟨Z864,(R Z1791 u3 3),(R u56 Z2765 56),Z3983⟩,⟨Z1018,(R u101 (R u71 Z1988 71) 101),(R u57 Z3106 57),Z4080⟩⟩,⟨⟨Z293,(R u57 (R u26 Z1239 26) 57),Z2365,Z3475⟩,⟨Z628,Z1583,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3908⟩,⟨Z906,Z1854,(R Z2802 u120 120),Z4003⟩,⟨Z1060,(R Z2060 u120 120),(R (R (R Z3184 u58 58) u64 64) u190 190),Z4103⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z1364 u28 28) u155 155),Z2394,Z3603⟩,⟨(R (R (R Z704 u74 74) u80 80) u94 94),Z1639,(R (R Z2644 u113 113) u123 123),(R Z3943 u12 12)⟩,⟨(R Z940 u3 3),(R u101 Z1889 101),(R Z2857 u120 120),Z4039⟩,⟨Z1118,(R Z2194 u171 171),(R (R Z3259 u123 123) u125 125),Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4142,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1126 u94 94),(R Z2218 u105 105),Z3293⟩,⟨(R u7 Z339 7),(R (R Z1389 u89 89) u123 123),Z2409,Z3611⟩,⟨(R u7 Z716 7),(R (R Z1655 u80 80) u94 94),Z2683,(R Z3948 u12 12)⟩,⟨Z950,(R u101 Z1896 101),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z4045⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z1163 71),Z2254,Z3325⟩,⟨Z512,(R Z1470 u157 157),(R (R Z2456 u64 64) u176 176),Z3670⟩,⟨Z811,Z1750,(R u101 Z2736 101),(R Z3968 u14 14)⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),(R u101 Z1935 101),(R (R u122 (R (R Z2998 u90 90) u106 106) 122) u124 124),(R Z4066 u32 32)⟩⟩,⟨⟨Z189,(R u56 Z1201 56),Z2329,Z3424⟩,⟨Z582,Z1565,(R u57 Z2497 57),Z3824⟩,⟨(R u26 Z873 26),Z1818,Z2770,Z3988⟩,⟨Z1023,Z2022,(R u57 Z3117 57),Z4088⟩⟩,⟨⟨(R u7 Z314 7),(R u57 Z1253 57),(R Z2376 u106 106),Z3506⟩,⟨Z637,Z1589,(R Z2590 u113 113),Z3919⟩,⟨(R Z916 u90 90),Z1867,(R u56 Z2811 56),Z4009⟩,⟨Z1076,(R u42 Z2122 42),Z3226,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4148,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1132 7),(R (R Z2222 u105 105) u123 123),(R (R Z3311 u120 120) u124 124)⟩,⟨(R u7 Z343 7),(R (R Z1393 u89 89) u123 123),Z2415,Z3633⟩,⟨(R u7 Z725 7),Z1659,(R (R Z2698 u120 120) u124 124),(R Z3953 u12 12)⟩,⟨Z964,(R u101 (R Z1904 u69 69) 101),(R u57 Z2919 57),Z4051⟩⟩,⟨⟨(R (R (R Z162 u2 2) u3 3) u12 12),(R u71 Z1171 71),(R (R Z2270 u106 106) u124 124),Z3352⟩,⟨Z522,(R (R Z1494 u89 89) u94 94),(R (R Z2461 u64 64) u176 176),Z3752⟩,⟨(R u1 Z823 1),(R Z1759 u106 106),(R u56 Z2754 56),(R Z3973 u14 14)⟩,⟨Z1004,(R u101 Z1940 101),(R u60 (R u57 Z3003 57) 60),(R Z4071 u32 32)⟩⟩,⟨⟨(R (R (R Z272 u2 2) u5 5) u14 14),Z1213,(R u42 Z2340 42),Z3443⟩,⟨(R Z596 u74 74),Z1571,Z2511,Z3868⟩,⟨(R u26 Z882 26),(R (R Z1839 u52 52) u164 164),Z2778,Z3993⟩,⟨(R Z1047 u5 5),Z2029,Z3129,Z4092⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R Z2381 u106 106),Z3524⟩,⟨(R Z651 u69 69),Z1594,(R (R Z2615 u52 52) u179 179),Z3928⟩,⟨Z922,(R u37 Z1873 37),Z2832,Z4015⟩,⟨Z1094,(R u42 (R u10 Z2132 10) 42),(R (R Z3233 u64 64) u191 191),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4156,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u7 Z1141 7),(R u60 (R u42 Z2226 42) 60),Z3317⟩,⟨(R u71 Z363 71),Z1437,Z2424,Z3647⟩,⟨(R u71 Z746 71),(R u37 (R u1 Z1678 1) 37),(R u37 Z2706 37),(R Z3959 u12 12)⟩,⟨Z969,(R u37 Z1908 37),(R u57 Z2923 57),Z4055⟩⟩,⟨⟨Z179,Z1177,(R u37 Z2278 37),Z3375⟩,⟨Z529,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2475,Z3769⟩,⟨(R u65 Z843 65),Z1773,Z2760,(R Z3979 u14 14)⟩,⟨Z1015,(R u37 (R u7 Z1971 7) 37),(R u57 Z3013 57),(R Z4077 u32 32)⟩⟩,⟨⟨Z288,Z1225,(R Z2353 u14 14),Z3470⟩,⟨(R (R (R Z620 u5 5) u9 9) u14 14),Z1580,Z2560,Z3900⟩,⟨Z897,Z1851,Z2798,Z4000⟩,⟨Z1054,Z2048,(R (R (R Z3179 u58 58) u64 64) u190 190),Z4100⟩⟩,⟨⟨(R u71 Z327 71),Z1358,Z2388,Z3599⟩,⟨(R (R (R Z701 u74 74) u80 80) u94 94),Z1604,(R (R Z2641 u113 113) u123 123),(R (R Z3939 u12 12) u14 14)⟩,⟨Z932,(R u37 Z1880 37),(R Z2853 u120 120),Z4036⟩,⟨Z1108,Z2188,Z3246,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4167,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u7 Z1148 7),(R u42 Z2234 42),Z3321⟩,⟨(R Z386 u80 80),Z1449,Z2434,Z3663⟩,⟨(R Z754 u80 80),(R u42 Z1723 42),(R u37 Z2714 37),(R Z3964 u14 14)⟩,⟨Z976,(R u37 Z1913 37),(R u57 Z2927 57),Z4060⟩⟩,⟨⟨Z184,(R u56 Z1189 56),(R u101 Z2304 101),Z3385⟩,⟨Z540,(R u26 Z1518 26),(R Z2486 u80 80),Z3811⟩,⟨Z865,Z1799,(R u56 Z2766 56),(R Z3984 u32 32)⟩,⟨Z1019,(R u101 (R u71 Z1997 71) 101),(R u57 Z3110 57),Z4082⟩⟩,⟨⟨(R Z296 u69 69),(R u57 (R u26 Z1242 26) 57),Z2369,Z3488⟩,⟨Z629,Z1584,(R (R Z2566 u58 58) u178 178),(R Z3910 u32 32)⟩,⟨Z909,Z1861,(R Z2803 u120 120),Z4004⟩,⟨Z1064,(R Z2061 u120 120),Z3198,Z4104⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z1365 u28 28) u155 155),Z2401,Z3604⟩,⟨Z705,Z1641,(R Z2645 u123 123),(R Z3944 u12 12)⟩,⟨(R Z943 u3 3),(R u101 Z1890 101),(R u56 Z2862 56),Z4040⟩,⟨Z1121,(R Z2195 u171 171),(R (R Z3260 u123 123) u125 125),Z4130⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477327 ok2477327)
