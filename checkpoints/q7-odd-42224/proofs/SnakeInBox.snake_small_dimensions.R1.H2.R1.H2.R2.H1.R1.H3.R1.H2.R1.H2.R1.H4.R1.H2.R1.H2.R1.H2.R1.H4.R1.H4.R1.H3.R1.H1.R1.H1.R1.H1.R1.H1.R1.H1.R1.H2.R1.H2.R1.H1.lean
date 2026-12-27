import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 7010609527555859234970) (lf 1007723) (lf 141839281831940)) (node (lf 7822230220957683957892) (lf 21878325319) (lf 3522869) (lf 7822230220957683957892)) (node (lf 123708011454617) (lf 68725987057749) (lf 3359103) (lf 123708011454617)) (node (lf 4228243495) (lf 1925227) (lf 126456722931776) (lf 4228243495))) (node (node (lf 9731907717) (lf 106115557073053) (lf 1153060609606910140) (lf 9731907717)) (node (lf 119307280507017) (lf 14027432133) (lf 3375445) (lf 119307280507017)) (node (lf 11611185315) (lf 53332690051153) (lf 126454038577176) (lf 11611185315)) (node (lf 11215908654132681342992) (lf 139104127639725) (lf 138553498501216) (lf 11215908654132681342992))) (node (node (lf 10805715085) (lf 4228309039) (lf 1157563658807279808) (lf 10805715085)) (node (lf 1286173) (lf 14698586323) (lf 3391845) (lf 1286173)) (node (lf 12282290339) (lf 1053968771944571042) (lf 102266124582956) (lf 12282290339)) (node (lf 3959873587) (lf 62129856716849) (lf 3959873587) (lf 3959873587))) (node (node (lf 46732801187861) (lf 141300197744829) (lf 3293455) (lf 46732801187861)) (node (lf 1318945) (lf 53332287332377) (lf 3457393) (lf 1318945)) (node (lf 127555161325704) (lf 130857454854370) (lf 105565330604086) (lf 127555161325704)) (node (lf 100617327796375) (lf 2056419) (lf 100617327796375) (lf 100617327796375)))) (node (node (node (lf 10872832132) (lf 9224218816401005428890) (lf 16980598971) (lf 10872832132)) (node (lf 100615985504407) (lf 5973352457) (lf 3408193) (lf 100615985504407)) (node (lf 2885984291) (lf 51132995575837) (lf 3473791) (lf 2885984291)) (node (lf 12819243183) (lf 15906726059) (lf 125358553464916) (lf 12819243183))) (node (node (lf 24740957888517) (lf 139100905971885) (lf 1720442135784570974) (lf 24740957888517)) (node (lf 720660063086346376) (lf 15906480325) (lf 3490133) (lf 720660063086346376)) (node (lf 125906229436579) (lf 12986944727638820388896) (lf 98966515908636) (lf 125906229436579)) (node (lf 12953460911) (lf 8855504637150434525356) (lf 131956831289446) (lf 12953460911))) (node (node (lf 1812111379) (lf 106115691405471) (lf 3350935) (lf 1812111379)) (node (lf 8117288054694580748428) (lf 12544200349672429731908) (lf 3539301) (lf 8117288054694580748428)) (node (lf 127005875364007) (lf 13134550210374361710628) (lf 123156845821996) (lf 127005875364007)) (node (lf 12148170915) (lf 13577312604388730732592) (lf 12148170915) (lf 12148170915))) (node (node (lf 99516339626131) (lf 1153027620231151776) (lf 3522841) (lf 99516339626131)) (node (lf 53330676293661) (lf 14564368537) (lf 3391859) (lf 53330676293661)) (node (lf 1053937981860438178) (lf 1908841) (lf 126456051843126) (lf 1053937981860438178)) (node (lf 104465887019158) (lf 1728691) (lf 104465887019158) (lf 104465887019158)))) (node (node (node (lf 10000343173) (lf 139101174472891) (lf 2072701) (lf 10000343173)) (node (lf 1253401) (lf 1794253) (lf 3547567) (lf 1253401)) (node (lf 11476983971) (lf 139103053766813) (lf 94568200896536) (lf 11476983971)) (node (lf 16040452263) (lf 68726792478821) (lf 1835104) (lf 16040452263))) (node (node (lf 1302673) (lf 1564735) (lf 1720439936224313406) (lf 1302673)) (node (lf 972865490711117960) (lf 6510223437) (lf 3375457) (lf 972865490711117960)) (node (lf 12148056197) (lf 6913040483) (lf 116558702215196) (lf 12148056197)) (node (lf 106114751766673) (lf 7584210991) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 10403111059) (lf 105015911309471) (lf 3514795) (lf 10403111059)) (node (lf 6375858207) (lf 12544200349672429617172) (lf 3457383) (lf 6375858207)) (node (lf 15637733541) (lf 1062977070778040516) (lf 102266661453876) (lf 15637733541)) (node (lf 12282388627) (lf 1007735) (lf 12282388627) (lf 12282388627))) (node (node (lf 117108525703317) (lf 5704884293) (lf 3227943) (lf 117108525703317)) (node (lf 106113677910173) (lf 14832853147) (lf 3219847) (lf 106113677910173)) (node (lf 11068532859376786292772) (lf 7584161893) (lf 116560715481146) (lf 11068532859376786292772)) (node (lf 3691421721) (lf 17248887001) (lf 3691421721) (lf 3691421721)))) (node (node (node (lf 7231862348606289805445) (lf 139100906021037) (lf 1711436586065690716) (lf 7231862348606289805445)) (node (lf 84122774184073) (lf 5436448837) (lf 3424585) (lf 84122774184073)) (node (lf 55528894275619) (lf 9298167940976811278492) (lf 116558433779736) (lf 55528894275619)) (node (lf 62126769446959) (lf 62129722662957) (lf 2064508) (lf 62126769446959))) (node (node (lf 1187857) (lf 4362592287) (lf 141304224555201) (lf 1187857)) (node (lf 87421711769747) (lf 62128917192721) (lf 3490145) (lf 87421711769747)) (node (lf 125906229502117) (lf 15772459235) (lf 126454307012636) (lf 125906229502117)) (node (lf 8855301943827497320592) (lf 131957436268718) (lf 8855301943827497320592) (lf 8855301943827497320592))) (node (node (lf 46730922074131) (lf 4362592289) (lf 3162383) (lf 46730922074131)) (node (lf 10671579287) (lf 990909030104334484) (lf 3285391) (lf 10671579287)) (node (lf 96768164659336) (lf 1062977070777794724) (lf 123157382692916) (lf 96768164659336)) (node (lf 103366241173652) (lf 1007667) (lf 103366241173652) (lf 103366241173652))) (node (node (lf 99516339626117) (lf 125908377182341) (lf 3375413) (lf 99516339626117)) (node (lf 106113677893785) (lf 68725987057755) (lf 3441021) (lf 106113677893785)) (node (lf 8707709976289488437388) (lf 16175145191) (lf 116561118134336) (lf 8707709976289488437388)) (node (lf 11585104751532957909034) (lf 1900760) (lf 11585104751532957909034) (lf 11585104751532957909034))))) (node (node (node (node (lf 1204357) (lf 9224227824150620029098) (lf 1007675) (lf 1204357)) (node (lf 1237015) (lf 5436399685) (lf 3359035) (lf 1237015)) (node (lf 123708011454609) (lf 53332555767837) (lf 3383707) (lf 123708011454609)) (node (lf 7449600047) (lf 7449960547) (lf 131954281152576) (lf 7449600047))) (node (node (lf 10268778629) (lf 139101174472877) (lf 1153060609606779068) (lf 10268778629)) (node (lf 88520954912905) (lf 14832771277) (lf 3391829) (lf 88520954912905)) (node (lf 12148056227) (lf 12986944728738600517712) (lf 131951596797976) (lf 12148056227)) (node (lf 11216124826914795126800) (lf 139104127590605) (lf 126459138850916) (lf 11216124826914795126800))) (node (node (lf 10805715081) (lf 4228309023) (lf 3195139) (lf 10805715081)) (node (lf 10478164982626875818004) (lf 14295916691) (lf 3424613) (lf 10478164982626875818004)) (node (lf 15503515811) (lf 59930162274341) (lf 105564659515436) (lf 15503515811)) (node (lf 3959840787) (lf 13577312605488510992464) (lf 3959840787) (lf 3959840787))) (node (node (lf 86321931657363) (lf 141300197744817) (lf 3326223) (lf 86321931657363)) (node (lf 53330676293663) (lf 5973385241) (lf 3482023) (lf 53330676293663)) (node (lf 1400875) (lf 127558852821158) (lf 116560447045686) (lf 1400875)) (node (lf 105015642742935) (lf 2056371) (lf 105015642742935) (lf 105015642742935)))) (node (node (node (lf 1089541) (lf 106115557187765) (lf 16846250171) (lf 1089541)) (node (lf 100615985488019) (lf 12101532535098593296452) (lf 3473729) (lf 100615985488019)) (node (lf 11208532131) (lf 68725718556701) (lf 3506559) (lf 11208532131)) (node (lf 11745452199) (lf 16846282987) (lf 126458065109076) (lf 11745452199))) (node (node (lf 86321394720901) (lf 139100905971869) (lf 1720442135784570942) (lf 86321394720901)) (node (lf 972865490711134356) (lf 13758931085) (lf 3539285) (lf 972865490711134356)) (node (lf 12148121765) (lf 141302345474209) (lf 100066027552796) (lf 12148121765)) (node (lf 16174686383) (lf 1957999) (lf 138554572243056) (lf 16174686383))) (node (node (lf 10134659219) (lf 106115691372719) (lf 3416479) (lf 10134659219)) (node (lf 8117414157133615939724) (lf 12544200349672429731860) (lf 3359079) (lf 8117414157133615939724)) (node (lf 1035927981531652258) (lf 13134568224772871192612) (lf 125355869110316) (lf 1035927981531652258)) (node (lf 12148170899) (lf 141303419363505) (lf 12148170899) (lf 12148170899))) (node (node (lf 117110136283283) (lf 1153027620231053472) (lf 3195163) (lf 117110136283283)) (node (lf 53330676293657) (lf 15101272217) (lf 3252619) (lf 53330676293657)) (node (lf 1053944579064422562) (lf 62129454243941) (lf 131953610063926) (lf 1053944579064422562)) (node (lf 100617260679318) (lf 137454121795762) (lf 100617260679318) (lf 100617260679318)))) (node (node (node (lf 11074183301) (lf 103916399665325) (lf 1711436586065690716) (lf 11074183301)) (node (lf 1677893641) (lf 1925325) (lf 3211591) (lf 1677893641)) (node (lf 8338730055520019054755) (lf 139103322218701) (lf 98966247473176) (lf 8338730055520019054755)) (node (lf 16040583343) (lf 68726792478765) (lf 1867876) (lf 16040583343))) (node (node (lf 1433745) (lf 4362592315) (lf 17249050865) (lf 1433745)) (node (lf 1269787) (lf 62128917192781) (lf 3408225) (lf 1269787)) (node (lf 15369412773) (lf 7181475939) (lf 1277980) (lf 15369412773)) (node (lf 12953460881) (lf 7449960551) (lf 12953460881) (lf 12953460881))) (node (node (lf 14161207443) (lf 864796144299262110) (lf 3522821) (lf 14161207443)) (node (lf 10805829787) (lf 121510599237843) (lf 3506535) (lf 10805829787)) (node (lf 15637815463) (lf 1062977070778040484) (lf 105565196386356) (lf 15637815463)) (node (lf 1482805) (lf 974931) (lf 1482805) (lf 1482805))) (node (node (lf 99516071190661) (lf 6778626117) (lf 3391789) (lf 99516071190661)) (node (lf 106113677910169) (lf 14967070875) (lf 3375485) (lf 106113677910169)) (node (lf 97318390292645) (lf 15638257893) (lf 1523770) (lf 97318390292645)) (node (lf 4362526745) (lf 17181769944) (lf 4362526745) (lf 4362526745)))) (node (node (node (lf 1122313) (lf 106115557138605) (lf 208915598770268) (lf 1122313)) (node (lf 119307280507029) (lf 7315529805) (lf 3490121) (lf 119307280507029)) (node (lf 55528894341157) (lf 6510338139) (lf 1245208) (lf 55528894341157)) (node (lf 62126769446957) (lf 68727060930605) (lf 125359358771296) (lf 62126769446957))) (node (node (lf 3288473613) (lf 4228341815) (lf 17248952545) (lf 3288473613)) (node (lf 102815008792731) (lf 1728595) (lf 3514795) (lf 102815008792731)) (node (lf 125906229436549) (lf 15369789603) (lf 131951865233436) (lf 125906229436549)) (node (lf 1466419) (lf 131407344877742) (lf 1466419) (lf 1466419))) (node (node (lf 15944596496389) (lf 4362477601) (lf 3211535) (lf 15944596496389)) (node (lf 12819095707) (lf 990910679573102740) (lf 3375473) (lf 12819095707)) (node (lf 127555161342116) (lf 1892455) (lf 125356405981236) (lf 127555161342116)) (node (lf 99517749035156) (lf 811091) (lf 99517749035156) (lf 99517749035156))) (node (node (lf 117110136348821) (lf 125358554316997) (lf 3424565) (lf 117110136348821)) (node (lf 106113677893777) (lf 53332555816989) (lf 3473789) (lf 106113677893777)) (node (lf 3288719403) (lf 1908967) (lf 1572928) (lf 3288719403)) (node (lf 11585104751532957909018) (lf 17181769944) (lf 11585104751532957909018) (lf 11585104751532957909018))))) (node (node (node (node (lf 1335429) (lf 9224227824150620029082) (lf 16980599019) (lf 1335429)) (node (lf 1252030385236402194) (lf 7047094341) (lf 3522875) (lf 1252030385236402194)) (node (lf 8265006124671624773776) (lf 53332555702301) (lf 3408255) (lf 8265006124671624773776)) (node (lf 11879702699) (lf 7449960491) (lf 138551351017536) (lf 11879702699))) (node (node (lf 10268844169) (lf 139101174472861) (lf 1153060608667254972) (lf 10268844169)) (node (lf 119307280490633) (lf 15906513101) (lf 3424597) (lf 119307280490633)) (node (lf 15369281699) (lf 12986944728738600517664) (lf 138548666662936) (lf 15369281699)) (node (lf 11879702701) (lf 139104127590573) (lf 131956697071716) (lf 11879702701))) (node (node (lf 11879456905) (lf 106115691405495) (lf 3227907) (lf 11879456905)) (node (lf 10478164982626875768844) (lf 119860996235410) (lf 3457381) (lf 10478164982626875768844)) (node (lf 12282355879) (lf 13134568226422340206660) (lf 116559775957036) (lf 12282355879)) (node (lf 12282405043) (lf 13577312605488510992432) (lf 12282405043) (lf 12282405043))) (node (node (lf 99516071190675) (lf 869299194305052832) (lf 3277079) (lf 99516071190675)) (node (lf 35736342732825) (lf 6510288921) (lf 3506545) (lf 35736342732825)) (node (lf 32438613270563) (lf 130857454854310) (lf 1490998) (lf 32438613270563)) (node (lf 855784546461073558) (lf 1859795) (lf 855784546461073558) (lf 855784546461073558)))) (node (node (node (lf 2483200005) (lf 106115557187757) (lf 16846119099) (lf 2483200005)) (node (lf 86871620378770) (lf 12101532535098593280008) (lf 3506497) (lf 86871620378770)) (node (lf 11476967587) (lf 139103322218715) (lf 3539327) (lf 11476967587)) (node (lf 12819226795) (lf 1941613) (lf 131955623329876) (lf 12819226795))) (node (node (lf 918828891648401540) (lf 139100905906333) (lf 1720442135784439870) (lf 918828891648401540)) (node (lf 972861642219094152) (lf 15906611405) (lf 3359067) (lf 972861642219094152)) (node (lf 11611185285) (lf 9445746397716005126304) (lf 102265050841116) (lf 11611185285)) (node (lf 12953460909) (lf 7584211051) (lf 12953460909) (lf 12953460909))) (node (node (lf 10403094675) (lf 106115691372703) (lf 3449251) (lf 10403094675)) (node (lf 8117414157133615890572) (lf 12544182333624451366932) (lf 3408231) (lf 8117414157133615890572)) (node (lf 11879637157) (lf 13134568226422339960868) (lf 126455380754476) (lf 11879637157)) (node (lf 12550856883) (lf 141303419347121) (lf 12550856883) (lf 12550856883))) (node (node (lf 86321931657349) (lf 1153027620096835744) (lf 3277083) (lf 86321931657349)) (node (lf 53330676293649) (lf 123159866671256) (lf 3449251) (lf 53330676293649)) (node (lf 1417261) (lf 7047274597) (lf 138550679928886) (lf 1417261)) (node (lf 104465886920854) (lf 974951) (lf 104465886920854) (lf 104465886920854)))) (node (node (node (lf 13221666949) (lf 103916399665309) (lf 208915598884972) (lf 13221666949)) (node (lf 84628054144109948558278664) (lf 1925339) (lf 3342663) (lf 84628054144109948558278664)) (node (lf 1351717) (lf 139103322218653) (lf 100065759117336) (lf 1351717)) (node (lf 1450033) (lf 68727060930661) (lf 1884262) (lf 1450033))) (node (node (lf 1433759) (lf 4362592311) (lf 17249050849) (lf 1433759)) (node (lf 10404368998033204142098) (lf 7584096337) (lf 3440993) (lf 10404368998033204142098)) (node (lf 15369281669) (lf 6778806307) (lf 123155772080156) (lf 15369281669)) (node (lf 16174817457) (lf 7449927727) (lf 16174817457) (lf 16174817457))) (node (node (lf 7748434236364146507923) (lf 1581121) (lf 3547567) (lf 7748434236364146507923)) (node (lf 10805829783) (lf 990910679573217428) (lf 3539303) (lf 10805829783)) (node (lf 15637733513) (lf 1044961022799544484) (lf 116560312827956) (lf 15637733513)) (node (lf 1387137825643986964) (lf 1007715) (lf 1387137825643986964) (lf 1387137825643986964))) (node (node (lf 117108257235077) (lf 6778691653) (lf 3178801) (lf 117108257235077)) (node (lf 123708011454623) (lf 1810525) (lf 3391869) (lf 123708011454623)) (node (lf 8707709976289488486564) (lf 15638257893) (lf 123157785346106) (lf 8707709976289488486564)) (node (lf 4362510361) (lf 2097384) (lf 4362510361) (lf 4362510361)))) (node (node (node (lf 1677795333) (lf 106115557138589) (lf 141304224653501) (lf 1677795333)) (node (lf 88520954929289) (lf 5436448781) (lf 3195211) (lf 88520954929289)) (node (lf 55528357404677) (lf 6510338079) (lf 123155503644696) (lf 55528357404677)) (node (lf 62125695672337) (lf 68726792429645) (lf 126458870415456) (lf 62125695672337))) (node (node (lf 5436219409) (lf 4228341807) (lf 17248952513) (lf 5436219409)) (node (lf 981871590655615122) (lf 6107603027) (lf 3539297) (lf 981871590655615122)) (node (lf 1368103) (lf 15772475619) (lf 138548935098396) (lf 1368103)) (node (lf 3691421747) (lf 1974385) (lf 3691421747) (lf 3691421747))) (node (node (lf 29139004497941) (lf 1441187619047604256) (lf 3244303) (lf 29139004497941)) (node (lf 14966579355) (lf 1777753) (lf 3408241) (lf 14966579355)) (node (lf 127554490237064) (lf 108203214782563847118798918) (lf 131953475846196) (lf 127554490237064)) (node (lf 103366241058964) (lf 679987) (lf 103366241058964) (lf 103366241058964))) (node (node (lf 117110136283269) (lf 116561924366468) (lf 3473717) (lf 117110136283269)) (node (lf 123708011454621) (lf 51133398294557) (lf 3506557) (lf 123708011454621)) (node (lf 7449485359) (lf 1908965) (lf 123158187999296) (lf 7449485359)) (node (lf 105016045559979) (lf 1024123) (lf 105016045559979) (lf 105016045559979))))) (node (node (node (node (lf 1335443) (lf 9224227824150619963546) (lf 16980599003) (lf 1335443)) (node (lf 100615582834835) (lf 5436383241) (lf 3375425) (lf 100615582834835)) (node (lf 2617548835) (lf 68725987057693) (lf 3441023) (lf 2617548835)) (node (lf 11879702695) (lf 16040960235) (lf 1736788) (lf 11879702695))) (node (node (lf 83572548509828) (lf 103915996946589) (lf 7449862207) (lf 83572548509828)) (node (lf 119307817394313) (lf 14832738501) (lf 3473749) (lf 119307817394313)) (node (lf 99517413499043) (lf 12986944728738332016672) (lf 94568469331996) (lf 99517413499043)) (node (lf 106114751783085) (lf 139104127393965) (lf 138553766936676) (lf 106114751783085))) (node (node (lf 11879587985) (lf 106115691405487) (lf 3252619) (lf 11879587985)) (node (lf 121506572230805) (lf 1744981) (lf 3506533) (lf 121506572230805)) (node (lf 15503646887) (lf 13134568226422340206628) (lf 1409068) (lf 15503646887)) (node (lf 12550840499) (lf 13577312605488242360368) (lf 12550840499) (lf 12550840499))) (node (node (lf 117108257235091) (lf 1153027620231151792) (lf 3408153) (lf 117108257235091)) (node (lf 53328528777241) (lf 15101272277) (lf 3359091) (lf 53328528777241)) (node (lf 58827831877675) (lf 130857387704486) (lf 123157516910646) (lf 58827831877675)) (node (lf 104465887019174) (lf 1859763) (lf 104465887019174) (lf 104465887019174)))) (node (node (node (lf 78582687194285503361908741) (lf 106115557187741) (lf 1135045110511911098) (lf 78582687194285503361908741)) (node (lf 100066162565266) (lf 181426532859980) (lf 3522881) (lf 100066162565266)) (node (lf 15235063971) (lf 121510733455517) (lf 85772107743256) (lf 15235063971)) (node (lf 12819226791) (lf 62129722712165) (lf 138552693194836) (lf 12819226791))) (node (node (lf 148437157003280) (lf 9298023808194401632412) (lf 1720442135247568958) (lf 148437157003280)) (node (lf 972865490711134344) (lf 15906480269) (lf 3318163) (lf 972865490711134344)) (node (lf 15369347237) (lf 1859683) (lf 105563585773596) (lf 15369347237)) (node (lf 11879686289) (lf 7584211047) (lf 11879686289) (lf 11879686289))) (node (node (lf 12013707411) (lf 105015911309487) (lf 3482023) (lf 12013707411)) (node (lf 6375596059) (lf 12544200348022960848916) (lf 3424615) (lf 6375596059)) (node (lf 11208532105) (lf 130307766132901) (lf 131952938975276) (lf 11208532105)) (node (lf 12282388643) (lf 8892402629997261095088) (lf 12282388643) (lf 12282388643))) (node (node (lf 99516339658901) (lf 1613893) (lf 3522845) (lf 99516339658901)) (node (lf 88521357631641) (lf 104576584825608357357961242) (lf 3187075) (lf 88521357631641)) (node (lf 26941055082509) (lf 7584161895) (lf 105565599039546) (lf 26941055082509)) (node (lf 4362526773) (lf 974903) (lf 4362526773) (lf 4362526773)))) (node (node (node (lf 13221798021) (lf 139100906021045) (lf 208915598884956) (lf 13221798021)) (node (lf 88520954929301) (lf 15705260236) (lf 3408201) (lf 88520954929301)) (node (lf 55528357404707) (lf 139103053652125) (lf 105563317338136) (lf 55528357404707)) (node (lf 62125695688749) (lf 62129722662989) (lf 1966192) (lf 62125695688749))) (node (node (lf 11678236816) (lf 4362592303) (lf 17249050817) (lf 11678236816)) (node (lf 10404369013426501148690) (lf 6510223377) (lf 3473761) (lf 10404369013426501148690)) (node (lf 99517413499013) (lf 15504023779) (lf 125354795368476) (lf 99517413499013)) (node (lf 16174686353) (lf 13503521126143666995246) (lf 16174686353) (lf 16174686353))) (node (node (lf 1220629) (lf 4362592305) (lf 3227913) (lf 1220629)) (node (lf 12819112095) (lf 972894631594852500) (lf 3211631) (lf 12819112095)) (node (lf 15637717129) (lf 1062975421309026468) (lf 1474612) (lf 15637717129)) (node (lf 103366241173668) (lf 1007699) (lf 103366241173668) (lf 103366241173668))) (node (node (lf 117110136316053) (lf 6778560517) (lf 3309873) (lf 117110136316053)) (node (lf 88521223381137) (lf 53332555817045) (lf 3416479) (lf 88521223381137)) (node (lf 8707655931444491223180) (lf 16175145191) (lf 125356808634426) (lf 8707655931444491223180)) (node (lf 1531963) (lf 2097368) (lf 1531963) (lf 1531963)))) (node (node (node (lf 1188963496839159812) (lf 139101174472885) (lf 141304224522429) (lf 1188963496839159812)) (node (lf 119307817394327) (lf 7315496973) (lf 3244363) (lf 119307817394327)) (node (lf 55528894275589) (lf 1843297) (lf 125354526933016) (lf 55528894275589)) (node (lf 62126769446929) (lf 68726792429613) (lf 131956428636256) (lf 62126769446929))) (node (node (lf 9731940489) (lf 4228341791) (lf 17248821441) (lf 9731940489)) (node (lf 981886983952621714) (lf 5704933395) (lf 3375461) (lf 981886983952621714)) (node (lf 1324087980348203042) (lf 15504007331) (lf 98967589650476) (lf 1324087980348203042)) (node (lf 3959857203) (lf 62129856913457) (lf 3959857203) (lf 3959857203))) (node (node (lf 46731190542357) (lf 106115691421873) (lf 3260687) (lf 46731190542357)) (node (lf 12819095703) (lf 6510288981) (lf 3441009) (lf 12819095703)) (node (lf 127555161342088) (lf 108203214782563847118798886) (lf 138550545711156) (lf 127555161342088)) (node (lf 105015642841255) (lf 13651140118577370775602) (lf 105015642841255) (lf 105015642841255))) (node (node (lf 7822122132367603810436) (lf 125358017388676) (lf 3506485) (lf 7822122132367603810436)) (node (lf 106113677861009) (lf 53332555767885) (lf 3539325) (lf 106113677861009)) (node (lf 7449468971) (lf 1974505) (lf 125357211287616) (lf 7449468971)) (node (lf 138001528627387) (lf 8389615675) (lf 138001528627387) (lf 138001528627387))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2220fc41f03b9122e19b8362879309741e48461091516de0cd839b04ba16dc20a41b7836e18b2358c12b038e084c0eb4613839a184a0a4c66f03ce07a40a4862e8d5f073c356c1d1001114b610e852c8d5712a42e683c48d5316bc27d84148d3310542e683c28d0b0b7c168868504e21762301c05f06161a6430146a7843a0762352c34507b60b22293c52709da002234bc53900f21a5a351c6910a551a860e281da8cf3089c33c469f8c0613d430bc2e3056a039c30b469d8cde09a233cc1c50cea076409b81270cf11a6e17086608d3313e425282d08d2f19e429c41c383860afc1ef435d87660d72344c49104821a242ec4469827211a2235c23b085502d623580b48d2b14d4113854884871a4c29a42418486090422d469380d21a4603c80088d1f0bdc19242ff845208ac29342b385660bfc191468d84621972345c403047a1a261d8842a893f04dc0ee4397872e127a343c2330859193e119867684c307140f381eb0bae09843274429875e0fb42144685857a0bdc1654683875e19dc2e5c5cb078911661368269049a116211cc2370472114a340c4a70b5e0d22264c4c9069119fe0f381eb01be012c046467d81d6039429a467b8bd20f12272c4e5078d19e6034800886eb0cdc1ba46778806197233ac1c503ad06461b0836303220ee2339c2750691139e273865c8b7b130426e85bc85630adc15885f089cb139425c83288cbb0fb41d7842a8c47126426f461b8932141a2f8c31b063a17621d3c223074d140e15f82ca89ef0e6432344f18392049c0eb44ed839601a40ec44eb85661762274c43309c70ddc1fa44e18b8a10aa1d3c423084a101420383a7052d1126224828089a30d541a982a904f9030e18380e9018512ee06c8051011d12be0d68264895b0ab415482d8817717d401b80bb040110c61ff8430805f12bc017447189d611c2248c4f10c4500062788000801f1244007449989da12621efc4f707bd126e25d849a88c3138c270445d89c61342177c50305dd0f7e27483de85df12b4177402f88c200ba229c45d005d003e229800e831707340f44111839a186a063c18b022102f606380bc89af0ebc198835e8887197c20b4207840e00ba000c443000112760108158890b07ec24884848907140c2414463808e17c21dbc50308c50a3e14783b7093a13c426b44d9825a056222fc65d082d0f8e1fe8416840f136422f4201840e0f8c100467183d2079c04486108cdf093412580368cdb06cc2f5466b873e0e6c2d2466989f2104a333c3fd0859115e2758456814706b413340438086004405180268bbb0dfc2ee45ef83d607a40c785ee83cb07940a781da8ccb102c1784663898a0d1a330c3010595197e1eb82ca8c9309d4324465d8c4e0b2a32dc43d0b61196620a85cd0791195e0a085d688b306c40d380368343068422c802e8cab13141a245fb882613162fd84c488d3086c0eb445588aa11a222dc45b005d037603d81d8817f037405f4653891e0972328c14703cd0a9615282a30849193e02581d88c9b04cc0eb464b886616c2320c2b50651127e24f828e8947128c320464986620d12323c27506e20d32322c0610c870c0c320c2df04ea0b4231fc23103cd18f617583f686eb0dd41a9409d813a05621d1c3a306a518ee0a081e68c7307140f54637868e0f5420a42f1839a091410240bd809a0bc405e463581fe06cc13546338416177a318c37d026a0572317c089006d1406280850308f10e2e1c583ea8c5b06ac01b462b85720f22254c3fd082910c60df81d509521052217c43107a210ba314c40303f1189e27c84a589da1292312c3af0785188e24e828e8c4307140ec45f5848e17d230fc0d3040a0824307c0d70c1d18760d280368c37051412781e48c331714279461786020ca230ac43707e9184e12281e88c23051401b460f831a00da306c43d07f5182e1d283528c13051c0ae46078452075a302c3fd073e1052301c30b0c030ffc20b45ff87ae105a2fec43307e917ee27184fa8bf305040e781ea8bef0ba421b83f6889f1314227847d03a917d612480368be7051412581ec8be306242f7c0d7006d17b60d4814502bd11be22a846e8bd706a401b45e989ba130627b84c08bcf048c0eb45e58392075a2f1c21f03ad173e185841888d713c4235447389ee11ca251c3290b9e128a2f0c1cb00ca0762225c4c1089613741e445df838e075a2eec43307f5130e27684c28aa7154c21b855e8bb7171425845d9805e0a3c22d84f10939175e0f381eb01be02322eac37307e9123624684b9897612e22e9c2e907f1174619284f589ea173e27b84b28b9b16d426e45cb8b8a136a2e4c1cb00d6076220ec3e7083a075a273c4e70a01133e27684ce8b8f0c0c07483248b8b140c28045c380fa07722e0c1c503d116fe16183ea8b7b0ebc1e245bb838a051c0f3836306ca0cf40c983b88b730b041f544e78a06121a240c4550901125603382c305a9118e27383de88931254017844908c50446088814a8953113427c445188a212a22dbc4890b6b13dc27a45b385d20fda265c5030995043e08783408b630dfc1fa4447800200bc22184f108b511160008447088916be27184c4891f115424745ad89ee128a277c001051e1114275849e88f7087c210444d889a11ea23ac3ff0829116622c84ef08e90de61bc814702bd0c1615983050651) (ReplayFast.packedGroup 6 0x2441fc861505da009c2ca83af0b3203641fe80090d320e341ca8593026a09e41ac40278b2a001c04880270c2a0ad417283af0b32022c1fe81b3006a15cc05d853301ce0c1c022403583ee1a641c683950736164c2a3812f02c20d4c01f833902d605da013c0350be6009c001808c85a70dec16942a389c20ef4048836906de0dc415185a305a7051c02942c1866e0d840c88293070e0d42151c36909c20a8c0a3848a85470dbc2ca40278066009c2f6424f839a051412781e680a70d941b1805307ce175a028c211039a0bc402881e88543046c1cc86f8852b10dc11285ea8147088c051427f86621424275845d0e0d053630c86768023196c28d80110e21043e29581f30a5d004628d865b0022182206cc0070c75004628d85b10876196c1bf83f900220bb438b84330b3207141bf83f9087610cc37d86a103b204cc095814d042a0364087829105820c3c13f82d8821f15cc1ff86a105ba071414a82f505a6043c1c08319054603ac15085d1082e13cc2ca85c5076a0ac2151c57f0a860a8c2c042a187fe0a8218cc59b0a921674151c39f06da1b2a150c0eb0089043e207810f07d50a5614a82a1081e16fc00442a18526002413f82c305b10a561f2834105b20a4c13f40d9828e03641b2414d86fe0984117800905860a5415182d904fe0a4c15482a102990a8e1518318852b0a54206810f0b710a8e14984ad0546053608783eb03fe079c0a2814d07760f3a022c4f5065100460e281230282011400842b786da0cc433940ed856e03b41944717826201f435040118022057238ac1eb01be079a389c5ad0c8514de29b80790e091c462bd870f83e61592386c56703e615f2368c56303e615e21e4c0eb056a0f22227c3990236113c37c46a585ca0ad43684419883213e425284c30d491c2e08d81d4854f0b5c16a82a704fd1b4607383070da20ca2332c15b008a06e232bc11503b5116e1ca86a908b518ee0e78656804306bc010812d02c10f2e0e7863a81e3051c0f5405180a20f2a06cc1e703d6037c14340bb839a091410781e903ce05140a080f1035a06cc01b80bb01b219940b44707827a10021dac3ed046e0ed421546bf81d20c0c35f46e98dd20772276c21d09da1c1c00485e78392179a383c0790e0d1aae1ca86aa8e131674273c4e704b91c1600480690a6d1a8e295822b09da1c140e480090d461c1e09881dc8e0b14ac27681d703b2048c351425984b21742381c5790336151236ec3950dba116a078c20f01e20992380c701087a10dc2d547018b0610cc2c246ff8afe10f42d246fd847619da37dc06b0011116e1ca86f884830fbc120845b063a10b237cc33106d60d1a35fc6bf064913161ca83fd09891bde1f684d68deb160c0fa855c8de7066c2a346098af617960fa85568117074404544c588260fb4262408b8cde022c01b44e18aca07c42ab44c5875e13cc229c4cb080111162bd843d0b2d1006198836b06bd022e04581e882f7111411981f904ba05ec01d845287970364046437987fa0fb41d784a90d5613cc12b84e0808b056c022815c84c3051c1bd826106f2079c1f383628717018402e851886f30dec1bc814703260d8c19ec6c5028e0dec19e84c50796057a1bcc1470da909860a386d5028e07440f381eb010e037c041826106f60fe416e86c500a610ec21e8433036e0de400d85330bca155c1c5851a877303a41fe83070ba10e2e073805d012a119c2da81f508021612029c1d103ce064c0f58053067a0e2c1dc45e58a3a15f40fa8558898b051c1bd86d506c60f9c19f81eb03ce002406f8193004200da130c261028e07140f5837b07f2175c05086b30c1109860a381c503ce07ac06f86c5010e098436a82870af60dec0a381c503d61b1404381e700961a8409581d90266045402983f905ba07fc10b83eb065e16ec21d85330b32164c2c8851b0a8e0e7c07583070c0a131427c84fd098612e41a58285065104a609485e48de3197c20946ef836606a433780370cc702240f643238cc6181217dc2fb06360c8a376c089015d035605880d501591bae238845281f7046422240f181f603c401b401183b60044013469b86d20fd22ffc5b50b5a0c042ff869a8dd307640e586b28dcf13cc25445db885a176c19246238c460a322e5c65d075e172a32ac41b07b61952306c37f0c191b9607c807101551b8e18084168b9b0ff420985cd0c491b861b983f88dbf0df41fa46dd898613e425446a7838a1a9a36dc3b1075a17622e8c5d1082d0cf619e83b889eb13d420b46d986fa04bc0ad46d7856a0dbc31246d586f60d92143c19304a5024e143809305a11afe35f84b28cb30e541b886588da709c414546d189ea106a26bc36b09ad1b3e18f84408d9b0df41fc46cb866213163508115068e131420d4401860e0f8a193c2b5064d0ae61e082b9080210aa364c12b0c0d0d461ba827d84fa0d42285c37b07f10e5e1c78396885f0ebc32e842f080217c2275c5050a161424260849b08c20d2414683c7022a006c0ca815885730ae427546c787b60d2a13ec01704f91b161bd83f48d830ad436046c387320f12360c2df06511afe2d682ca8d7b0df430a46bb8986137c312469d85ca0ad4251c05f01ce0c0c25145eb8d761a7433780f10bd6099a35dc0fb036609b235cc2e707ed1ade0e486568d6b056c0ae8045004d1ace098862d8246)) (q (ReplayFast.packedGroup 6 0x48416c8158800716440c980030b2a002c0328073013617e4004400b8c321a8408a812b02661acc2a38593010e0cc41b682750b8218e41a4814f02a2130c054809f09f200cc30283170b31000e0c98003013617e42bd859500ae0b7430c85570ba214cc01080e90606002c2cc85fd0b2e0dbc15a83af0c8212c425e84b70b8a11bc23080c50c4a0f1c01d829f04ae0664217400b860603a41fe83b907c6117c27984f909fa0f6c26585c5094a12e41da82d106520ac4142828306b9000e2bd80030326002c2ca85570142022404382dd0c3214cc07483030042035c1e58009003e05840ca81b70b2e0dbc15a83af09c9008629980e902d5002e0c9859500060284044808705ba186405c80d70796002400581e102ba007e09680e08017002c04881e70ce204f401c8021005603840b08019032a06dc06d826f0b2e08e41b782b5075e115c1e3801f0c4503862a38115026a164c0c5833106da09d41a484c309f218142fe859881b706540db859706de0ad41d783c709b6132c2e2835f07aa197206bc1e302be06240db8037035e062c1a88631001102e61b483f106fa0dfc2c9818b0b2e0ad41d784a3071a0e542cc822d0621000e001857a813f02a4313813101de187c30840038326027c2ca80b90aae07440f482310a6603a400180a90bde118c01c80e0800707440f4823103d6051400182e9003600940a78155006e094406d857300aa100c0df83e50576134406b40e181c205840b5c37d06fe164c16e86190a66165c08cc3030bd21912070c11505ba186429985bf00c20c0c07082d1059609c41ee83d703aa140430e40e1894212ac25285c5090211bc25a81d5018a0ca41ec829d0c3902e60e881e9046207ac0a2800305d2189c30580370152094405c801b029e055402a83e5057613442ca857301c206fc2ab40e18806035e16e86190b260cc41b6827507be0edc24b850509420a340b5842c813f17e40c980090046165404f85f9015207fc01981ed03d205141f381bb00120384005863701ae0b741748593066215cc20186190aae171c299831d00c20c0c1c08645023212842558483076e123c23782bf02f6031206bc6df06fa0d4c0b08047079a11042d781b88067035c019825283ff02a404f85f9032607340f485ef08c6010400482e90c6e00640b0837d06fe09ec148829305520b141a083eb03fe05e40c54637822a04d41c0c6190aae14cc2c9836d04ea19141988680813f064c2ca85f9013e04460118008813f17e408886270152027c077861104a6187c0ef818906fa0dfc0ac8009025a062e2c983810b2d044631381110316094401b460b8c4e18da2e3c5c70ae6182c25845c78b0e171c299463781de00da313c02501ee02a2305c5c50c15184630881ec8c3f07340ef82530312057a30ec42b076a0ecc2f845bf860603a42ed83d70b7d182e2018686862f071410b81d903ae026c31c810b0c1508662048218862310942108311062e101414b461985d2161a305c2170c4217ee032832580e60022071c0e3064917b63208653097917ae20484208bd3129425a86408327051c1bd819285830dcc160409f813e04c22e8c06300da0022098c0f70bdd01f60ed8131054d01ae035807d0011173619e85568b7f018435f45bd828e1bba2dcc1470dde057a2d8c0ff01e600da2b5c3ef0ad516be097860a8433086421045a387a21b8a019c033020915a616f8586867b0cf41b144f587a609d416f82c886cb0fb41f7856886c70fbc2b2433d89ea16041bd81470a36064e1b1836507ce07ac0f3808703260cf22c0c3ed0b2914861f685208a870f9c0a383628a57166c0bb859c89eb0fbc27a85648a0716bc1a244f587da13d42ca40538d8a0dec0a3843b00a513d604884f50d8a07d422244f5828e0dec1de805289d707340f544af86fe16a2256c37b0ba5128e0bb85e90785127610c8178891710dc108842088fb10d41fb444b8456112a238c4710471119607c84ae883304c420c445d856a0dbc18085cc85cb0dac172444786f60d8220ac049088d08161cd84148117022c102444d81f20992225c06f0c4110ce1618008883301cc0ee440f84ea0e5416486270825103610b81d8879f04ac0ee43bb80f61a9a1d3c3010bf605da1d0c371056a112a1c0c3af0aae1bcc2a3839905420dac33d4351824a0df433243438e2a093c01b433988821b12190c64706e2130c26f82b50785050e19f814306f60d8a18cc5bd0df10c3e283865c85e311f422685af09f218da172c3af0d550b660d7861c859b0e541a642ad88420ab421142a3838e076202cc0590a050a261cf8275083109fe2d685b50de1021610384650109063638a81e702260634129408d85d6023213cc0250151091e1f78688830f0b8c25140938512024a003c0070d6d00fe0d7803e82ef0db432440318062187a0b5c32105910436011863102c2061c0a540d980e604c40ed40d581aa023a05dc3a1084102361bf843b07f5022e1238209021a05a202ec2750599014612281cd03cd00fe096849c806b0e9c2a2402789c20ef404882d30546155c0fa84e10af6009c1be8595056a0b9404883ed075e164c01a8599052a10dc299805d007e15cc20181bf008a151c051823108561434284827f090211840ea83430c4901161cc86bb054100fe122840900a100d61d783fd072a1a62013c2b5063e) (q (ReplayFast.packedGroup 6 0x7cc07582e10e2200ec0e2831d0106105c27984ff09f213f42e2848f08aa129425c842b04ba0164194817d007a0f040498085012a015c0ed8011026600842d2408384aa1c440e282e101d60c041fe823104ae08cc21381e90ae6105c04186b109fe13e427d84fd08aa129423084b90652041409183bd07360f14220869a8247024c04a805700be076410a80110a75041636080110a9d03de01780c1825a144a010c30107fa008419480c10bb20e4413a8105082503061ce80f70cd102660918131013205ac06080e502f61c340e2864b0d9209842cf85490b3a066c12e84870912171423986770ae6085c20481c70072075c3598133009a166c104839902c605c20bdc231046a08cc086856682d7026409881190a69057e0e285e70486076204cc131024600bc04c8229042e15cc119810f02bb057c2a3410f842e15cc1198403045603ac17f810f0c96098429d85390336139a04cc123026200bc38886210cea004c04c80c100fe012c2e0823102ba057e0af80110b2d057e17080eb0606027a0aec13b0a8d02660f987110c4219d4009815f013215cc0ae82330e2218840e280eb0336097424385c50c9e179c34b8261028e01a42eb40998c4219d4009815d0072071c0eb80130bce04cc04c870482bf057c351415d8bce192c0ae800882bf1ba42f386750276004c293415d80d214ea0aac31d01ae176c25985ad0cbd04ee0e286c881ef0a6414d80f68263026c2ac8123005e04b600880270ab9048e04d802f0a261474089805700220464291850f01d20c0c16f86c1096616b4168864304de147c099837d0dbe0d5420e83588227044c28e801102321ba4291850f045203a418182df013e144208cc22b01b61ba2089c231046a08cc28a810d8ae607142e081e7042e10340eb810b8096042c009800881b708ac2f38692813700bc04d80db0af903860c0835e81b7145c0e9802700221bd205ac42b016a10b204dc1f5013503661bd814702b502d618e86da813700bc28d407d80e604ec0ee4067800a019a017c02f0b21019e1be810c805f15ec01780670b66044c2e94067805e026c174855700ee007c1f485b30d9a0b54005841e803f01dc00f82c303b604cc03e402f8b0e15ec06d80e100ce08d404d85690b320ff418083e30aae00ec27984f909fa0c6c18e84830b8a129425c80ed016a0ff418083e309e6171421583ab09fa12e427c84c309fe123c18e831b018203a412e832902fa0ac4017839307060ecc0b68595045e071c06c8447067e0cdc2c9800904ea019432b834a816b08d42158533042a15cc0e0862903f605fc1c280b482270dfc22040db81b615ea082c0f709f102d63428241009202d207bc4c3094a1b1c16440e38bc20022070c5870af60b7c06d806701c60382077c3990b95038e11a80e903de0c0c2ab82290a8e027c325859681c3036c03381ef0aae08ac29940db8172026c2ab40d7863a038a05cc5e70bc21064004409f833617b204dc1ef00cd02661cc819b074213da033c0030ac9011e20181c1046a0b7c15a86c1096212f425a84830b8a123c24c86290cba10ac345825d070a067c12384490da500fe039849e80770ff412c86670a0a16d41f1402f807a00bc15c8477034500e60e3840c80670d3c2104017894e0f54281400b854e005c16b40038006002c0e280190d9a142c1fc83f706fe11042c986c90b220dfc1b485470b2a161c2cb83af056a0e642514019838a00cc00c801e8067008c03b81db024604cc21982a6803f01dc0ed80d90c59006e0a083cb067606340fe81128033019404380ac801715ec001850b0b22155c00186cd0016008c01280190ba605540ab801b010e022404c8037054e093c1f283e9031a002200dc5f90d5a07aa00cc00300160094011801b0d9a15a42c98019010e022401b80b90075006601185f9001207440f5815507f1002e00d8003003e15a42d985d306fe1104019808701121b342e9837f0b260da42ca818b0b2e002c1d7833100ea04b40588105008e010401f8019027a09bc20084cd099e130428383450c9e0e3424e8572803f006c00186cd003e174c1b4837f0066021c04485930a6616540c585970072002e0048141001500e615a83af066203a403a812d0162041401c8041007e006409e826f0802133426984cb098212e426d8345064e0c1417d83c7071e0c740cc85d8806702b42fc806700ea002200fc0030d9a006c2c98033010e022400f803b8a66161c2cb80e90231007e1bf8063036e05040b080090b2a007c2c340338006006c056803300ae04f401d86cd0b2614cc2ca85870b2e190c1d78453094100ee1bf83f88037000c01d801b0046009404d8569013d026e01280230d9a174c038809b054e05540ab808707ca0fa400483430319027e00186cd013e021c0448037049e15cc05c83f90b260da42ca85870b2e09d415a864f0c360a3205cc24f0ae6100c0a286cd0bba0dfc0d5815b0b2a164c2c380090b3204841d3839f0a8d027e2fc85d101561ab42f7403b8006027c044803b0d9a035c01b80f7017202c206bc14500c616540c5800b034a1364004406386fe018a05cc0890b2a17440a083cb0016035c1bf818a813f02b42fc85d0806700cc057409b80e202b4055862700461abc2f74063836e057a019c4eb006607b201dc08700c602b2015c21703ad008618d868e8017) (ReplayFast.packedGroup 6 0x156400884350d72006200dc11b008d003600d8003001a0082017c13300d61a82006c00d05ce1b3400d4029867a026a006c00d0036000c010c09104aa00ec36f400d8036000c048800d004200a42c3400d80a616040068586805300a42b5800c8037000c0fa85990b26006c38780028037006c01785950aae09540e280f10ca209840a380df01ba1b5410a8286805f024c00185970122004200dc00303ea007c001809100360fb4176802e8037000c04880110035007e00c8587003e0032023c39f064500be1fc850b0b1600a4257401b8006095400685550b121b44006858f0b1a0954075801b0b15007e02c85808033161c01485968007000c12a851b00321b3400f80030a36155c19e8255008e00ba00fc5930006146c2ab8077003e146c046c4ad0b2901de19e8255005e023400d8596803f146c00f833d001a09540178077013e162203bc33d04aa00bc062833d001a095401780b50b1e162c04680930b19007e00180e50aa9006617585cd005d000e28d800304aa006400f802f095a0d9200fc2e900ee1b342d9801f07d20b5404a832b016102e61cd841a812b008c153401981ca146c00182550ac608d41f7802f05d602e4046809f0a1616342c4858b06d6024c2c78217045215cc2a287030129000e28d80e504aa041400c858f032602d42c583ed00050416072851b020a00661748018820b09540c9858b07da00bc046809f0b1a024c2c440e985ce11f2072c00d005203942cb84e90b01039600685cd001a00a41b185970b020ddc02c83f905ba064c1e983d10a4a147418085a308be13e402b84a50d4213d4099851e80b708c4119810c8053095402d8711077a00341f6802900b700341f680e5020a041c2e6836301d2066c02d81930a9903a605a844b0a6603a42c84107820a00341f7833d0a2a1484289811904c103a618180e904ba12343604105801a04141b181930b01041600683ef067a0ef412a85150a42144c075c0eb0671039600682330ae608c41f68363039a012c0f3405b838a08a40728606801f016c0074067826a019a007c277001d03de1b5831881db0dbc251404586d60112075c0590105035e07f82788187087c2f340b784360f3a042c4090915012e0a38594805302441698594804310ec36f401b875e0e541fe84a90dba0b94279819f0332132c2e284d70856041c11a801a803b14f40348084803711c409f400f8052047400e800f0991003612a80c30c12030c04880110b2e09540618711001a006c21a86df0d8a024400883f506d2071402580390041012e12a80c30e220244006801b086a1b7c362801107ea0da40e2867f02a200ac010c5730b2a08cc33b850908c202da00dc0c3012200442cb80210b320954061871101220044041859507fa04cc33a8255038a006c350837d06de0ebc1bc838d06a60d64197801500121ad4025813d0b820d7c11884cf061d008606182550e22024400880830042035a04cc3710131035e17185a90b56169406b82750a9e1ac433c85730c0614ea010c0c304aa1c4404880110106024400885990b260e541b8802081cb178435940d78c0a0e7c27c84c302ed02de2cb83af0b26035c05b86c90a8d036e01280b081af066c36140c38a36030c00680c585d6142a05bc0b70b31030e28d800d05d611f42cc8595001a146c04f808d016f164c0498596816b10d431e409f85d61b3204cc275072a1aa4166409587321a0a049c36b072a0de2041c37b0b75016621d84e2808f0bac23e85988043165c1bc8594801b003412a809b0ab200bc010851d04aa1c34008859f008e066c02c85a102f6085c11585730cfa0984201870880b3167c208839b088212a436286df09f2130c295404785c6152434a82290426168422085730dbe180c13a859a8043003412a82c70136156401780210b42026408a8255008d00860108059001a095404d8559005e0ff428e82550e1a00440af859f01ca16da02cc255013600342ac8549025600bc023c51d0cea1c42010c255013600342ac82330aea071c11a8567046219d42e086210216079a006c255005e026c0608083001a008408a8255005e011c2cc82550e2219d408781c50c0e0572023c0590ae6100c041800d04aa00bc292811300ae036c008850f0a4603a418182df013e19042ed81550a2212c425e831b027617142478515085609741df8046810b1a4429e4059801a0164010408380420034041402b838e00aa041c2330ae601660e3811503ae085c2cc403b80221102006c255013603dc18083fd0822008408a8255005e003407582e103e600ec388831d01061a8402b83e30bfe117c27c848908ce12cc28282bf094a0974194842b02fa00f404280930129003618083fd0042045412a802f07c613cc27e84830b8a12e416f80ed0076035c18d80590ae608cc21580b500ae00340ed81bb0c5207ec0bf8109082902d618083e309e617141fe823308560c6c16f84fd097203b427c84a50906198416883dd04e218a405a861d02fe0e14147405986020f8c27e84b901ae13e425284ff08de123c08a81f7038e076c0eb80570426085433085110a1e0afc07480c3016e0314236816f040e08dc12e402184aa0b1c04c859904aa0b1c04c802f07fa0c04010841709fa12e416f80110a46110432082b50dbe096c32c851e80430c041fe8255058e026c04c80f7005e)))) (q (q (ReplayFast.packedGroup 6 0x151a07dc2270a8d03d610d8546813708842324063800615ec21b806301350096012856081e708a42a340e18272151a041c57301060a8a06ec65b0b19012e0aa804a81b3000c2bf40c7825e151a05fc5c90011021e2e48086817b070411d862881630e1c07440af871a0e6c0638546815708342a340a9871a0e6410c8546813b05540b840978dd604fa04ac4ed0a6502261118546810f170c004408185ee0b2203ac18301c101be15e82fd059101b60ce862a80cb03b40a1406381ea037201ec3c5078600f40d0403382f6087c01981728097052c1f94037829a0352015c04b02150096005801f800615ea009c1bf089d002e0128087003e002c09a81250011002e0058025011219b40ae8087003e045406c86190b261acc13a833106da155c1a484c70986114427c86450a6600ac14a8573017a1662005c0250112007c01b8013020204b42d88097028a1b3403183f7001610dc2c385970b26014600b8598806f007c0ab83f88027183400f80b100ae045406c86cd07f20544028801300de0a542e88121006d004e012801f0026021c31686cd003e004c02b8025010e045406c8081058e16cc21b80090242048c04a86dd0b31013e0aa83f6806f048c2cc86dd0b2d00962f985b1004a02bc16e802505d200dc0ae4025803e053c012866f03d900de2f985b10152196c2c386130ae617e42e8853308060c0c00f8013022a0364004859700ca013c1b781810aad007e06c8075013a02ac09e8141006e007c05780a900ae02fc2e886190a66057436f806d0b261c4c26640bf803e06d41bf8160806f02ac0a28075006d02ae03a809d017e040c336825f0cc500de04481e30c6a00da04ec0f5013901d603a80f3027a05040a280ab01b209542e88437088a055436685330b32164c18384c4815716c406d862f015503ce08f8159003f0094337801f0ce101d603a866f04c60094079407580ea0224050866d01e70fc40b04075803e07a2036c5970dee164a00fc0fb003e05640b0809d03c2077c13583f1015d007e33680f301f6022405480570dda1bbc0a983e701b21abc03a806d002a0d541f681c505ba1bbc0a981ad036a073406c801f0aba15442ad853f0aaa14a41b580ff0c2a157a00fc6ef027a06b40da85970b2603641d781cd0376100419884d5099a120426082a10a82151420181c307be075415e801f072e05da07dc1d1039e044206cc11301b204340128157021e03ea091c55b0b4e15dc2a5866b08610436076810c8207056404e80250245020e081820b0105040e296856e81eb06a42d840d7828e02fc08180f50cda099a069c3f10285031e0d6837d025e05d40ad80c701e1022e0aa808a80cb019404380d6818305a40b182968063071c13382690cda00c4069840b040218cc2f380c0820719bc08180be81c7099c13480f50cd901060bc81750082183a01fc21b007e038a0c4c0f5020600da0bec0030af1022e106808b04ce040c2fa417b882205f4001813306fa050c0bd418582ba0fda0c0c1bf067a01840ea847908fe132c2e284510596165c1ed83af06be024c32e813d0c7e15920bfc1030cdd00a621b802882fb101c20283e1052e0df41d1417b8aa61b7a0b9c21f0ce905c60a583f6808f100c023405b8806016a00cc3990031024e1f7809282df0c7c176416b865a1642081c1030b2103d607a859082d30c342c84101820216420b1c3130b21057e18a859082bb0bac2c84155887e16420a5c2e70b2103f607e8590829310d42c84147887216420a1c61500520fd204ec5b1028a02742f9413b89f212942618275059e0f6c05a40ff87fe0c2c14440db81fe036a06bc1c50be6035c2d8866f03ca02a2098c5c900121acc2e1412d87d216c407f824b0ce1026e108809a824719bc135411f84c6198c336402180421632084c43d07e2042201dc2170075005e180837104ea0e5432a801681b303642ca411d82861652033c35b00cd04661608594822716f42ca410f8a861652086c5b90b29042e1b38594821306442ca41078d8a1652082c6e10b2903ee0a4859481e30dd42ca40ef86e61652076c37b0b29031e1ad80c681d70d6c0a540e986c21652073c3370b2903962ea8594815b0ebc076401784ea0b7c180840f002e0b22026c04d01590376108809b04d206cc2fa40d587fe0812067c245039a080a05dc223017502f61808600811709b413481b10be900e62048211086e108a015c20f048a1132006c1c7007200ac12480bd001a022a062c1c70c9903060b9818502d102fe1368269049a19b205ac39506e20d12056c2f3017d027e18380b8813709b413380ff0be9025612a8587088a0ba41fd837f0b2d024e201846a802300442974083842a14ba008c05f05c20c2c04180e709660c2c170832901220ad40088582810716b42da844280ef1a4c298405b847e07ec067842c80b308442f54053831e0562014c4350051011e11e81f902fe10aa01dc409084500be06a80ac80430e542c4401f823e03ea00cc11b0c8d0036205803a800f09f41a94003800e179400140078032000c0488255001a1c44003802e801b000c04880110b2e003400c80210006007c2b980e904aa1c4409d80830806164c2a383710732066c07783c90b39007e10b802b0b921aca00cc01f001a000c04882ed0bba006201dc389041100860068003012207d4387805b0182) (ReplayFast.packedGroup 6 0x5e270851a802300040028557000615ec2c983fd005e0e540088061061604ec2e7401182aa01fc03c8010802b055403d4013800602742bd400f805e00240008005001b009c28d4001800615ec0178593000200341fe800f02aa041c198836b07da013426585c50dee1974214823100ea0344018857308b60b9401b8117033a025a007c593001a00bc0008003001e005427d846109f2130c1cc8371056a1b5c1e180ed023a0eac074832f07ce01ac1a3400f801a00bc2c980170b0d0036001857b002605540b88593005e0004001857b00260554083836b0662002428d83990b0e09d40bb82e3097e131c2cc848308a2009410f806f00e2017c00780d7001a017416885650ae60afc184801c8027000c2bd80010026166410f80c30261004e2c3802f000615ec15a8013020e006621b85988027164c017839901590006001857b0b2600bc2ab801307fa00040aa811b08b6041a000c59300260ff42ab811b005e116c1cc800900020dc415a801b0d32009c19783ab00561452000c593005e155c1b880008027000c2bd8013013a1664001857b005e155c2c984370075004e2ab803900321664001857b02aa0094004838b020e164c001857b005e0ef400985730812021410880590712033c2b2403b856a011408340398aae07c4004851a804b000c2bd8155005e0ef403c805500a600ec01c8423080a00940884019805e155c2c982b5008a01942c9802f056a0114024811b0732163c13a801906420b7c021404986e2164a000c02f056a0ff42c983990236006c0de84a905e219641ed8333066a13cc27c870b032e06742e284c304820d3413982770be2124400082f90091009615280248087131c26183b1075a126c22884b909be0a2c021806d05021124249831d05661242026c593005e0e643734025855e009200ec01d0179012602482ee804b0154012804d00c5016602c82ad0221019e013802e80770154033400d881200ec006805880f704840bf826704d2044c0c44071843e10dc071406780a6109200ac0d5013e00540414037847600da031c0cb0a6501560af853280a708942994051843a14ca006c2110019013e077805280870af40404035806a05f2018c20b0061010610580c4805303740be4025819a14ca011c3bb0a6500760b2816709dd005603d8532801300fc2cb8003003a002421b857a8013041c00e800902920612004c0090046007400a840300c615ca00ac003004a155c002857b043e0e6421b85e1002a045402181dd03920c92012c003004a141426082a1005215ec04480a3021e01041364025875e0fb42158231000600a402780a9073215cc11d80a30049013e0bb84c309be1b5a00ec0090046000c2bd8051009d002601182c7007e01c40ae801d000a165c004859300aa0462004c593003e007410f85e1025201f4004401d8aae01c42c9803f0b2e008c00f82c702320df41fa815d001615940de82c701a6007402ac5990736117200ec00b0aca019c1be83af021e031c09184d102c20f941f3833b014e0294050800901d601540c780b304ca02ac2b98403003a08ec242850c80e31b342c9402f807e165a011c587000615ec2fb85990c32007c0118155005d008e011802f8b66161a011c587082200fc367803f0016165c04683af0116008c017839b07c613cc2e2801d0b2615cc05580ae805f0ff4209808d007e165c016c4fb08c21b5a011c00b05ea0c1c04384950a6601c407c86e501b600bc04784bb0046037c064809b055600b2045c331072a0ff436b84dd098216d405a841304de021e17a830705b601c4299407f81fe14ca026c04d02d501e607e853280e70e6c352406b80d6195a027c15d009d01a6087808a80af055436f405381ce04140728109016203c2021c1150236178c2ab404182ee0adc1c681150236010201fc0030cb615ea002c0b7003e03d409285fb000a146a00ec0930ac9005637c80f7097e06542e2868d04cd0046087826c800b010c0488087000a05bc1fb4005803e004400280f5087a10dc0928597007e03d409280870012146429281cb07fa014c08f81150132147a008c005016e01cc28d40058006111400880d9000602dc034807f00f2010c002869d0a5d0016008804301b202dc034807f000a10dc00b869d00390046034807f01b200440018103000a02dc02185370afe1bfc07a84370bbe169c34f85728023000c0818043002a014c00881d6802b02dc00a810300860b84001807900ae0f9c1ab838d021a11142cc830104fe12cc30b853281b3021c2c34069810e072c03480bf02f901a603480030396010c07980d9002203840eb40f3839602fa034c003016e01a402180f30e020ad40c3852f086e14f2079c0430006005c22240bf8202014a03fc091016e021c03f80fb024a1a4a05bc0b7003d004607980fb00221612043c0870206042c00f80f5017d021e093801f01ea021a093c003039215ec029c0f503ad010e093801f016e03d408080e3021e09b40c4804300a502ee20280ba824f055400f409b8136151a045c08b0a8d00fe01f8546808301042a3412589e2151a006c16d001902ee05d8546816f02dc2a340a38146151a091c6d90a8d048622c8546823f11a42a34113834e151a088c16d0751043e0d68546805b05b4016410d874a151a085c1270a8d040e09b8546820304ac2a340ff8442)) (q (ReplayFast.packedGroup 3 0xc0068307005e001405c839b005900160028008801b0254004c009001a0002003c6fd0007007c076800300220fd41fc80e902120a4c1c38006801b003401740038012146c0768003003e019c0254003803e000c00d400180ae000200ec0410001006e0278000802f00cc000401582f60002009c6bd000100460738000800f001c000400f8dbe0002001c1330003003c0008013000615ec0088155002a163c01a80bb018100560088013000200142ab833d000615ec0aa8029007e164c01080690ae20dc40df847509e613ec24185c508c2011c02d803d075e041a008c0030af6000400280090022005c00a80890b31) (q (ReplayFast.packedGroup 2 0xc0058004800700240028003000e0fd400b8598800f0064001c00f0a36000c0048005038a02fc12a80730889000e0018009000a071405f82550046014422286210bce0e6c22e8076800b001400380130ad9001e0008003001200742b9802f000e142423086d7071a003400a843708f500362cc80058002) (ReplayFast.packedGroup 0 0x1f0002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 5 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h30 h43 h58 h60 h63 h64 h84 h92 h100 h107 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3923 u43 43) u107 107)
  have u67 := (R (R Z3924 u43 43) u107 107)
  have u33 := (R (R Z4087 u43 43) u107 107)
  have u97 := (R (R Z4088 u43 43) u107 107)
  have u36 := (R (R (R Z4106 u43 43) u100 100) u107 107)
  have u39 := (R (R Z4116 u43 43) u107 107)
  have u103 := (R (R Z4117 u43 43) u107 107)
  have u124 := (R (R (R Z4144 u43 43) u60 60) u107 107)
  have u99 := (R (R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103) u107 107)
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1494,(R u63 (R u57 Z3116 57) 63),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z491,(R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43),Z3570,Z491⟩,⟨Z803,Z2341,Z3880,Z803⟩,⟨(R u7 Z1146 7),Z2700,Z4074,(R u7 Z1146 7)⟩⟩,⟨⟨(R u84 Z179 84),Z1540,(R Z3206 u122 122),(R u84 Z179 84)⟩,⟨Z581,(R u101 Z1932 101),Z3707,Z581⟩,⟨(R u84 Z891 84),Z2437,Z3955,(R u84 Z891 84)⟩,⟨(R Z1203 u20 20),Z2788,Z4151,(R Z1203 u20 20)⟩⟩,⟨⟨(R u71 Z362 71),(R u63 Z1571 63),(R Z3314 u127 127),(R u71 Z362 71)⟩,⟨Z652,(R u121 Z2096 121),Z3776,Z652⟩,⟨(R u84 Z945 84),(R Z2537 u97 97),Z4001,(R u84 Z945 84)⟩,⟨(R u57 Z1248 57),Z2869,(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨Z459,Z1636,Z3388,Z459⟩,⟨Z758,Z2236,Z3829,Z758⟩,⟨(R (R u84 Z1022 84) u92 92),(R (R Z2641 u99 99) u123 123),Z4035,(R (R u84 Z1022 84) u92 92)⟩,⟨Z1381,(R u121 Z2939 121),Z1381,Z1381⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1498,(R u121 Z3138 121),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z525,(R u36 Z1836 36),Z3615,Z525⟩,⟨(R u1 Z817 1),Z2347,Z3884,(R u1 Z817 1)⟩,⟨(R u71 Z1163 71),(R u101 Z2736 101),Z4134,(R u71 Z1163 71)⟩⟩,⟨⟨Z264,Z1544,(R (R u63 Z3232 63) u64 64),Z264⟩,⟨(R Z593 u92 92),(R u101 Z1937 101),Z3713,(R Z593 u92 92)⟩,⟨Z899,(R Z2461 u64 64),Z3962,Z899⟩,⟨(R u84 Z1213 84),Z2802,Z4158,(R u84 Z1213 84)⟩⟩,⟨⟨(R u1 Z392 1),Z1582,Z3328,(R u1 Z392 1)⟩,⟨Z700,(R Z2138 u58 58),Z3783,Z700⟩,⟨Z961,(R Z2565 u58 58),Z4010,Z961⟩,⟨(R u121 Z1270 121),(R Z2885 u64 64),(R u121 Z1270 121),(R u121 Z1270 121)⟩⟩,⟨⟨Z472,(R Z1655 u92 92),Z3439,Z472⟩,⟨Z774,(R u124 Z2265 124),Z3835,Z774⟩,⟨(R Z1072 u69 69),Z2647,Z4045,(R Z1072 u69 69)⟩,⟨(R (R Z1390 u92 92) u123 123),(R u121 Z2944 121),(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1530,Z3158,(R u65 Z63 65)⟩,⟨Z546,(R u101 Z1891 101),Z3620,Z546⟩,⟨(R u65 Z849 65),Z2365,Z3941,(R u65 Z849 65)⟩,⟨(R u71 Z1174 71),Z2758,(R (R Z4140 u43 43) u107 107),(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z320 71),Z1553,(R (R u63 Z3236 63) u64 64),(R u71 Z320 71)⟩,⟨(R Z598 u92 92),(R u36 Z2022 36),Z3758,(R Z598 u92 92)⟩,⟨(R u84 Z904 84),(R u57 Z2490 57),Z3971,(R u84 Z904 84)⟩,⟨Z1222,(R u63 Z2815 63),Z1222,Z1222⟩⟩,⟨⟨(R u65 Z424 65),Z1591,Z3337,(R u65 Z424 65)⟩,⟨(R u7 Z725 7),(R Z2143 u58 58),Z3789,(R u7 Z725 7)⟩,⟨(R u84 Z1000 84),(R Z2588 u122 122),Z4018,(R u84 Z1000 84)⟩,⟨(R u121 Z1277 121),(R u57 Z2919 57),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨Z479,(R u36 Z1723 36),Z3501,Z479⟩,⟨Z787,(R u101 Z2311 101),Z3868,Z787⟩,⟨(R Z1098 u30 30),(R u36 Z2659 36),Z4056,(R Z1098 u30 30)⟩,⟨(R u28 Z1397 28),(R u124 Z3095 124),(R u28 Z1397 28),(R u28 Z1397 28)⟩⟩⟩,⟨⟨⟨Z87,Z1535,(R (R Z3183 u30 30) u58 58),Z87⟩,⟨Z574,(R u37 Z1906 37),Z3654,Z574⟩,⟨Z873,Z2379,Z3951,Z873⟩,⟨Z1191,Z2766,(R (R Z4145 u43 43) u107 107),Z1191⟩⟩,⟨⟨Z334,(R u63 Z1563 63),Z3306,Z334⟩,⟨Z626,Z2031,Z3762,Z626⟩,⟨Z908,(R u121 Z2519 121),Z3975,Z908⟩,⟨Z1232,(R (R Z2856 u103 103) u127 127),Z1232,Z1232⟩⟩,⟨⟨Z444,(R u28 Z1612 28),Z3382,Z444⟩,⟨(R u71 Z742 71),(R Z2168 u122 122),Z3823,(R u71 Z742 71)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z2593 u122 122),Z4027,(R (R u84 Z1017 84) u92 92)⟩,⟨(R (R Z1337 u92 92) u122 122),(R u57 Z2925 57),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩⟩,⟨⟨Z483,Z1758,Z3563,Z483⟩,⟨Z796,Z2332,Z3876,Z796⟩,⟨Z1128,(R u84 Z2680 84),Z4070,Z1128⟩,⟨(R Z1469 u30 30),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),(R Z1469 u30 30),(R Z1469 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1495,(R u63 (R u57 Z3118 57) 63),(R u65 Z21 65)⟩,⟨Z493,(R u36 Z1819 36),Z3589,Z493⟩,⟨Z804,Z2342,Z3881,Z804⟩,⟨(R u7 Z1149 7),(R u37 Z2712 37),Z4075,(R u7 Z1149 7)⟩⟩,⟨⟨(R u84 Z181 84),Z1541,(R Z3207 u122 122),(R u84 Z181 84)⟩,⟨Z583,(R u101 Z1933 101),Z3708,Z583⟩,⟨(R u84 Z892 84),(R Z2456 u64 64),Z3956,(R u84 Z892 84)⟩,⟨(R Z1205 u20 20),Z2796,Z4153,(R Z1205 u20 20)⟩⟩,⟨⟨(R u71 Z365 71),(R u63 Z1572 63),Z3319,(R u71 Z365 71)⟩,⟨(R Z675 u30 30),(R u121 Z2100 121),Z3778,(R Z675 u30 30)⟩,⟨(R u84 Z947 84),Z2560,Z4002,(R u84 Z947 84)⟩,⟨(R u57 Z1254 57),(R Z2880 u64 64),(R u57 Z1254 57),(R u57 Z1254 57)⟩⟩,⟨⟨Z467,Z1641,Z3390,Z467⟩,⟨Z768,(R u36 Z2238 36),Z3830,Z768⟩,⟨Z1023,(R (R Z2644 u99 99) u123 123),Z4041,Z1023⟩,⟨Z1384,(R u121 Z2941 121),Z1384,Z1384⟩⟩⟩,⟨⟨⟨Z35,Z1527,(R u121 Z3149 121),Z35⟩,⟨Z531,(R u36 Z1839 36),Z3617,Z531⟩,⟨(R u65 Z840 65),Z2348,Z3885,(R u65 Z840 65)⟩,⟨(R u71 Z1167 71),(R u101 Z2740 101),Z4135,(R u71 Z1167 71)⟩⟩,⟨⟨Z284,Z1545,(R (R u63 Z3233 63) u64 64),Z284⟩,⟨(R Z595 u92 92),(R u101 Z1938 101),Z3715,(R Z595 u92 92)⟩,⟨(R u84 Z901 84),Z2477,Z3963,(R u84 Z901 84)⟩,⟨(R u84 Z1215 84),Z2806,Z4163,(R u84 Z1215 84)⟩⟩,⟨⟨(R u65 Z415 65),Z1584,Z3331,(R u65 Z415 65)⟩,⟨Z702,(R Z2140 u58 58),Z3784,Z702⟩,⟨(R Z969 u67 67),(R Z2566 u58 58),Z4011,(R Z969 u67 67)⟩,⟨(R u121 Z1271 121),Z2894,(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨Z476,(R Z1657 u92 92),Z3443,Z476⟩,⟨Z777,(R u124 Z2268 124),Z3854,Z777⟩,⟨(R Z1075 u69 69),Z2648,Z4046,(R Z1075 u69 69)⟩,⟨(R (R Z1391 u92 92) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1531,(R (R Z3179 u58 58) u64 64),(R u65 Z69 65)⟩,⟨(R u28 Z560 28),(R u101 Z1892 101),Z3644,(R u28 Z560 28)⟩,⟨Z859,Z2369,Z3942,Z859⟩,⟨(R u71 Z1175 71),Z2762,(R (R Z4141 u43 43) u107 107),(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z321 71),(R u63 Z1557 63),(R u124 Z3301 124),(R u71 Z321 71)⟩,⟨Z599,Z2025,Z3759,Z599⟩,⟨(R u84 Z905 84),(R u57 Z2493 57),(R (R Z3972 u43 43) u107 107),(R u84 Z905 84)⟩,⟨(R u84 Z1225 84),(R u63 Z2817 63),(R u84 Z1225 84),(R u84 Z1225 84)⟩⟩,⟨⟨(R u65 Z428 65),(R Z1603 u127 127),Z3338,(R u65 Z428 65)⟩,⟨(R u71 Z733 71),Z2144,Z3791,(R u71 Z733 71)⟩,⟨(R u84 Z1003 84),(R Z2589 u122 122),Z4019,(R u84 Z1003 84)⟩,⟨Z1288,(R u57 Z2921 57),Z1288,Z1288⟩⟩,⟨⟨Z480,(R u36 Z1724 36),Z3528,Z480⟩,⟨Z790,(R u101 Z2317 101),Z3873,Z790⟩,⟨Z1103,(R u124 Z2675 124),(R (R Z4057 u43 43) u107 107),Z1103⟩,⟨(R u28 Z1400 28),(R u124 (R (R Z3099 u122 122) u123 123) 124),(R u28 Z1400 28),(R u28 Z1400 28)⟩⟩⟩,⟨⟨⟨Z141,Z1537,(R (R (R Z3184 u30 30) u58 58) u64 64),Z141⟩,⟨Z576,(R u37 Z1908 37),Z3658,Z576⟩,⟨Z882,(R u63 Z2385 63),(R (R Z3952 u43 43) u107 107),Z882⟩,⟨Z1197,Z2768,Z4147,Z1197⟩⟩,⟨⟨(R u7 Z337 7),(R u63 Z1566 63),(R u124 Z3307 124),(R u7 Z337 7)⟩,⟨Z628,Z2064,Z3763,Z628⟩,⟨Z910,(R u121 Z2523 121),Z3976,Z910⟩,⟨Z1235,(R (R Z2858 u103 103) u127 127),Z1235,Z1235⟩⟩,⟨⟨Z451,(R u28 Z1623 28),Z3384,Z451⟩,⟨(R u71 Z745 71),(R Z2169 u122 122),Z3826,(R u71 Z745 71)⟩,⟨(R (R u84 Z1018 84) u92 92),Z2594,Z4028,(R (R u84 Z1018 84) u92 92)⟩,⟨(R (R Z1338 u92 92) u122 122),(R u57 Z2926 57),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩⟩,⟨⟨Z485,(R (R Z1759 u97 97) u100 100),Z3566,Z485⟩,⟨Z798,Z2333,Z3877,Z798⟩,⟨(R u7 Z1132 7),(R u124 (R u84 Z2682 84) 124),(R (R Z4071 u43 43) u107 107),(R u7 Z1132 7)⟩,⟨(R Z1470 u30 30),(R u124 (R (R Z3104 u92 92) u122 122) 124),(R Z1470 u30 30),(R Z1470 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1496,(R u121 Z3136 121),(R u65 Z22 65)⟩,⟨(R (R Z519 u3 3) u43 43),(R u36 Z1830 36),Z3596,(R (R Z519 u3 3) u43 43)⟩,⟨Z808,Z2344,Z3882,Z808⟩,⟨(R u71 Z1158 71),(R u37 Z2716 37),Z4077,(R u71 Z1158 71)⟩⟩,⟨⟨(R u84 Z184 84),Z1542,(R Z3210 u122 122),(R u84 Z184 84)⟩,⟨Z587,(R u101 Z1934 101),Z3710,Z587⟩,⟨(R u84 Z894 84),(R Z2458 u64 64),Z3958,(R u84 Z894 84)⟩,⟨(R u84 Z1209 84),Z2797,Z4154,(R u84 Z1209 84)⟩⟩,⟨⟨(R u71 Z366 71),Z1580,Z3321,(R u71 Z366 71)⟩,⟨(R Z678 u30 30),(R (R Z2112 u97 97) u107 107),Z3780,(R Z678 u30 30)⟩,⟨(R u84 Z948 84),(R Z2562 u58 58),Z4008,(R u84 Z948 84)⟩,⟨(R u121 Z1265 121),(R Z2881 u64 64),(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨Z469,(R Z1653 u92 92),Z3427,Z469⟩,⟨Z770,(R u36 Z2241 36),Z3831,Z770⟩,⟨Z1028,(R (R Z2645 u99 99) u123 123),(R (R Z4042 u43 43) u107 107),Z1028⟩,⟨(R Z1388 u92 92),(R u121 Z2942 121),(R Z1388 u92 92),(R Z1388 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1528,(R u121 Z3150 121),(R u1 Z43 1)⟩,⟨(R (R Z541 u67 67) u107 107),(R u36 Z1844 36),Z3618,(R (R Z541 u67 67) u107 107)⟩,⟨(R u65 Z843 65),Z2358,Z3886,(R u65 Z843 65)⟩,⟨(R u71 Z1169 71),Z2753,Z4136,(R u71 Z1169 71)⟩⟩,⟨⟨(R Z296 u69 69),Z1546,(R (R u63 Z3234 63) u64 64),(R Z296 u69 69)⟩,⟨(R Z596 u92 92),(R u101 Z1939 101),Z3733,(R Z596 u92 92)⟩,⟨(R u84 Z902 84),Z2485,Z3964,(R u84 Z902 84)⟩,⟨(R u84 Z1219 84),(R u63 Z2808 63),(R u84 Z1219 84),(R u84 Z1219 84)⟩⟩,⟨⟨(R u65 Z418 65),Z1585,Z3333,(R u65 Z418 65)⟩,⟨Z704,(R Z2141 u58 58),Z3786,Z704⟩,⟨(R u84 Z997 84),(R Z2567 u58 58),Z4012,(R u84 Z997 84)⟩,⟨(R u121 Z1274 121),Z2900,(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨Z477,(R Z1658 u92 92),Z3446,Z477⟩,⟨Z778,(R (R Z2271 u100 100) u107 107),Z3861,Z778⟩,⟨Z1076,(R u36 Z2650 36),Z4048,Z1076⟩,⟨(R (R Z1392 u92 92) u123 123),(R u63 (R u57 Z3010 57) 63),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1532,(R (R (R Z3180 u30 30) u58 58) u64 64),(R u65 Z70 65)⟩,⟨Z568,(R u101 Z1901 101),Z3651,Z568⟩,⟨Z864,Z2371,Z3943,Z864⟩,⟨Z1182,Z2764,(R (R Z4142 u43 43) u107 107),Z1182⟩⟩,⟨⟨(R u71 Z330 71),(R u63 Z1560 63),(R u124 Z3302 124),(R u71 Z330 71)⟩,⟨(R Z621 u5 5),(R u36 Z2028 36),Z3760,(R Z621 u5 5)⟩,⟨(R u84 Z906 84),(R u57 Z2497 57),Z3973,(R u84 Z906 84)⟩,⟨(R u84 Z1226 84),(R u63 Z2824 63),(R u84 Z1226 84),(R u84 Z1226 84)⟩⟩,⟨⟨Z436,Z1606,Z3339,Z436⟩,⟨(R u71 Z736 71),(R Z2166 u122 122),Z3792,(R u71 Z736 71)⟩,⟨(R u84 Z1006 84),(R Z2591 u122 122),Z4025,(R u84 Z1006 84)⟩,⟨(R (R Z1313 u30 30) u58 58),(R u57 Z2923 57),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩⟩,⟨⟨Z481,(R u36 Z1726 36),Z3545,Z481⟩,⟨Z794,Z2329,Z3874,Z794⟩,⟨Z1124,(R u84 Z2677 84),Z4058,Z1124⟩,⟨(R u28 Z1406 28),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),(R u28 Z1406 28),(R u28 Z1406 28)⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z1538,Z3199,(R u36 Z156 36)⟩,⟨Z577,(R u37 Z1909 37),Z3663,Z577⟩,⟨Z883,(R u63 Z2392 63),Z3953,Z883⟩,⟨Z1198,Z2770,Z4148,Z1198⟩⟩,⟨⟨(R u7 Z344 7),(R u63 Z1568 63),(R u124 Z3308 124),(R u7 Z344 7)⟩,⟨(R Z647 u69 69),(R u57 Z2070 57),Z3764,(R Z647 u69 69)⟩,⟨Z917,(R u121 Z2525 121),Z3978,Z917⟩,⟨(R u57 Z1239 57),Z2859,(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨Z452,(R (R Z1630 u30 30) u64 64),Z3385,Z452⟩,⟨(R u71 Z746 71),Z2223,Z3827,(R u71 Z746 71)⟩,⟨(R (R u84 Z1020 84) u92 92),Z2615,Z4030,(R (R u84 Z1020 84) u92 92)⟩,⟨(R (R Z1340 u92 92) u122 122),(R u57 Z2928 57),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩⟩,⟨⟨Z486,(R (R Z1760 u97 97) u100 100),Z3568,Z486⟩,⟨Z800,Z2336,Z3878,Z800⟩,⟨(R u7 Z1139 7),(R u124 (R u84 Z2688 84) 124),Z4072,(R u7 Z1139 7)⟩,⟨Z1475,(R u63 (R u57 Z3106 57) 63),Z1475,Z1475⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1497,(R u121 Z3137 121),(R u65 Z31 65)⟩,⟨Z522,(R u36 Z1831 36),Z3614,Z522⟩,⟨(R u1 Z814 1),Z2345,Z3883,(R u1 Z814 1)⟩,⟨(R u71 Z1161 71),(R u101 Z2729 101),(R (R Z4132 u43 43) u107 107),(R u71 Z1161 71)⟩⟩,⟨⟨(R (R Z189 u67 67) u100 100),Z1543,(R u63 Z3231 63),(R (R Z189 u67 67) u100 100)⟩,⟨Z590,(R u101 Z1936 101),Z3712,Z590⟩,⟨Z895,(R Z2460 u64 64),Z3961,Z895⟩,⟨Z1210,Z2799,Z4156,Z1210⟩⟩,⟨⟨(R u71 Z368 71),Z1581,Z3322,(R u71 Z368 71)⟩,⟨Z685,Z2117,Z3782,Z685⟩,⟨(R u84 Z952 84),(R Z2563 u58 58),(R (R Z4009 u43 43) u107 107),(R u84 Z952 84)⟩,⟨(R u121 Z1268 121),(R Z2884 u64 64),(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨Z470,(R Z1654 u92 92),Z3433,Z470⟩,⟨Z771,(R u124 Z2261 124),Z3833,Z771⟩,⟨Z1032,(R (R Z2646 u99 99) u123 123),Z4043,Z1032⟩,⟨(R (R Z1389 u92 92) u123 123),(R u121 Z2943 121),(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩⟩⟩,⟨⟨⟨Z61,Z1529,(R Z3155 u127 127),Z61⟩,⟨(R (R Z545 u67 67) u107 107),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3619,(R (R Z545 u67 67) u107 107)⟩,⟨(R u65 Z847 65),Z2362,Z3939,(R u65 Z847 65)⟩,⟨(R u71 Z1172 71),Z2754,Z4138,(R u71 Z1172 71)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1550,(R (R u63 Z3235 63) u64 64),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R Z597 u92 92),(R u101 Z1941 101),Z3756,(R Z597 u92 92)⟩,⟨(R u84 Z903 84),Z2488,Z3965,(R u84 Z903 84)⟩,⟨(R u84 Z1220 84),(R u63 Z2811 63),(R u84 Z1220 84),(R u84 Z1220 84)⟩⟩,⟨⟨(R u65 Z421 65),Z1590,Z3335,(R u65 Z421 65)⟩,⟨(R u7 Z720 7),(R Z2142 u58 58),Z3787,(R u7 Z720 7)⟩,⟨(R u84 Z999 84),Z2580,Z4013,(R u84 Z999 84)⟩,⟨(R u121 Z1276 121),Z2908,(R u121 Z1276 121),(R u121 Z1276 121)⟩⟩,⟨⟨Z478,Z1712,Z3458,Z478⟩,⟨Z785,Z2299,Z3866,Z785⟩,⟨Z1088,(R u36 Z2653 36),Z4050,Z1088⟩,⟨(R u28 Z1395 28),(R u63 (R u57 Z3012 57) 63),(R u28 Z1395 28),(R u28 Z1395 28)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1533,(R (R (R Z3181 u30 30) u58 58) u64 64),(R u65 Z71 65)⟩,⟨Z573,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3653,Z573⟩,⟨Z871,Z2375,Z3945,Z871⟩,⟨Z1186,Z2765,(R (R Z4143 u43 43) u107 107),Z1186⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u63 Z1562 63),(R u124 Z3303 124),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R Z625 u5 5),(R u36 Z2029 36),Z3761,(R Z625 u5 5)⟩,⟨Z907,(R u121 Z2516 121),Z3974,Z907⟩,⟨(R u84 Z1227 84),(R Z2829 u39 39),(R u84 Z1227 84),(R u84 Z1227 84)⟩⟩,⟨⟨Z440,(R u28 Z1611 28),Z3353,Z440⟩,⟨(R u71 Z739 71),(R Z2167 u122 122),Z3820,(R u71 Z739 71)⟩,⟨(R u84 Z1012 84),(R Z2592 u122 122),(R (R Z4026 u43 43) u107 107),(R u84 Z1012 84)⟩,⟨(R (R Z1336 u92 92) u122 122),(R u57 Z2924 57),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩⟩,⟨⟨Z482,(R u36 Z1728 36),Z3550,Z482⟩,⟨Z795,Z2330,Z3875,Z795⟩,⟨Z1125,(R u124 Z2678 124),Z4059,Z1125⟩,⟨Z1447,(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),Z1447,Z1447⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z1539,Z3200,(R (R Z162 u3 3) u20 20)⟩,⟨Z579,(R u37 Z1915 37),Z3665,Z579⟩,⟨Z884,Z2435,Z3954,Z884⟩,⟨Z1202,Z2771,Z4149,Z1202⟩⟩,⟨⟨(R u71 Z361 71),(R u63 Z1569 63),(R u124 Z3309 124),(R u71 Z361 71)⟩,⟨(R Z651 u69 69),(R u57 Z2074 57),Z3775,(R Z651 u69 69)⟩,⟨(R (R Z938 u3 3) u20 20),(R u121 Z2529 121),Z3999,(R (R Z938 u3 3) u20 20)⟩,⟨(R u57 Z1242 57),Z2866,(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨Z453,Z1634,Z3386,Z453⟩,⟨(R u71 Z748 71),(R u36 Z2234 36),Z3828,(R u71 Z748 71)⟩,⟨(R (R u84 Z1021 84) u92 92),Z2616,Z4032,(R (R u84 Z1021 84) u92 92)⟩,⟨Z1378,(R (R u57 Z2929 57) u58 58),Z1378,Z1378⟩⟩,⟨⟨Z488,(R (R Z1761 u97 97) u100 100),Z3569,Z488⟩,⟨Z801,Z2340,Z3879,Z801⟩,⟨(R u7 Z1145 7),(R u124 (R u84 Z2691 84) 124),Z4073,(R u7 Z1145 7)⟩,⟨Z1477,(R u57 Z3112 57),Z1477,Z1477⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2478513 ok2478513)
