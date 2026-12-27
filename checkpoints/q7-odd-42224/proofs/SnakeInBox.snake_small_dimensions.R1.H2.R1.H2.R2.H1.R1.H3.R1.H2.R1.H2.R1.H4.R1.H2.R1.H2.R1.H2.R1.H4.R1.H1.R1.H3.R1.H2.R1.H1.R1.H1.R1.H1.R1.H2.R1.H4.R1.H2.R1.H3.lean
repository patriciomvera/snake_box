import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2294913 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 138553901154406) (lf 155653) (lf 155653)) (lf 417827) (lf 9298167940976408625308) (lf 3227973)) (node (lf 82814444134824463330082835) (lf 8523358255) (lf 16040960235) (lf 3539325)) (node (lf 8117414157133615890572) (lf 14027432133) (lf 2039929) (lf 10469629980)) (node (lf 10920688686960707141640) (lf 123709622509769) (lf 3178765) (lf 12885450816))) (node (node (lf 319495) (lf 417815) (lf 9371954918370892693662) (lf 3539285)) (node (lf 83418980840616371454885892) (lf 46734412128261) (lf 8389500973) (lf 12885426183)) (node (lf 123705863938193) (lf 62128917192781) (lf 208915598770268) (lf 116559507521576)) (node (lf 129205167055019) (lf 9150593986187843240136) (lf 3522841) (lf 15435874371))) (node (node (lf 900803498022609030) (lf 1116998273120764056) (lf 565285) (lf 3514795)) (node (lf 1253401) (lf 44535120453641) (lf 110621361574202983892762670) (lf 16107044871)) (node (lf 1351717) (lf 102157552558725185994768402) (lf 17114734817) (lf 123156845821996)) (node (lf 385063) (lf 68725987057755) (lf 3424553) (lf 14362001487))) (node (node (lf 1187975) (lf 139100906021021) (lf 8121016361) (lf 3424627)) (node (lf 10404369013426501148690) (lf 12175328519692063703106) (lf 1007735) (lf 10201194520)) (node (lf 99517413499043) (lf 47834326425623) (lf 3162371) (lf 136351522422836)) (node (lf 91882494582086001678942224) (lf 105181121517887267174711324) (lf 3359031) (lf 136353669906516)))) (node (node (node (node (lf 1327238) (lf 139654083887216) (lf 1327238) (lf 1327238)) (lf 169328347856932) (lf 69825498701911) (lf 3195211)) (node (lf 46730922074131) (lf 1040431) (lf 16040943787) (lf 10200743943)) (node (lf 6375596055) (lf 15906480269) (lf 8523849851) (lf 126454307012636)) (node (lf 828755251310133384) (lf 119311441666201) (lf 3211535) (lf 116561118134336))) (node (node (lf 1368199) (lf 106115288703145) (lf 193520556818524) (lf 3539287)) (node (lf 117110136348821) (lf 13691846853) (lf 139104127639725) (lf 13422362631)) (node (lf 8265006124671624773776) (lf 62128917192721) (lf 2089087) (lf 131952670539816)) (node (lf 26941055082509) (lf 6241869907) (lf 3326235) (lf 17046683715))) (node (node (lf 42334217805837) (lf 12617998490) (lf 7449927751) (lf 3359083)) (node (lf 153933305790484) (lf 972891882211819716) (lf 140203773485287) (lf 16912449543)) (node (lf 3020202019) (lf 51132995510293) (lf 16980582625) (lf 138550008840236)) (node (lf 1450033) (lf 68725718605853) (lf 3326251) (lf 16107044943))) (node (node (lf 1433759) (lf 106115557073053) (lf 925737) (lf 3424633)) (node (lf 119857371906203) (lf 128657491869900) (lf 1007667) (lf 126454038577176)) (node (lf 2751782947) (lf 12618104422856248573974) (lf 3252619) (lf 12482797626)) (node (lf 132503030849705) (lf 121510733455517) (lf 3211583) (lf 126458199326806)))) (node (node (node (lf 4630585349) (lf 169328347742228) (lf 105785658223678075989245982) (lf 3178833)) (node (lf 29139004497941) (lf 21475369008) (lf 8389501035) (lf 11274616839)) (node (lf 14966579355) (lf 778319) (lf 8523833451) (lf 139648446742556)) (node (lf 58826892337187) (lf 123709622493337) (lf 3326223) (lf 131954281152576))) (node (node (lf 40133852209157) (lf 136901614280873) (lf 15101321377) (lf 3211615)) (node (lf 1237015) (lf 98531217785703672605851654) (lf 139104127393965) (lf 14227767303)) (node (lf 2886000675) (lf 132506252353737) (lf 17114710238) (lf 98967589650476)) (node (lf 11068532859376786292748) (lf 6107586587) (lf 3522845) (lf 123158724870216))) (node (node (lf 112711552966797) (lf 106115557187765) (lf 130857387475110) (lf 3285391)) (node (lf 119307280490633) (lf 972891882211819656) (lf 1974385) (lf 85772107743256)) (node (lf 29139809902597) (lf 12544200348022960848916) (lf 16980385985) (lf 12080144436)) (node (lf 62126769446959) (lf 68725987057741) (lf 3178801) (lf 16912449615))) (node (node (lf 3288473613) (lf 139100905906333) (lf 8121098313) (lf 3187075)) (node (lf 1279072873654468628) (lf 7315529805) (lf 8121147495) (lf 139648178307096)) (node (lf 88859811084653856798556166) (lf 122060287959190) (lf 3326211) (lf 116560715481146)) (node (lf 106114751733905) (lf 123709890863261) (lf 3375425) (lf 139652339056726)))) (node (node (node (lf 4630814725) (lf 103366442524836) (lf 140202699612319) (lf 3375445)) (node (lf 46732801155093) (lf 680003) (lf 7584194605) (lf 12080021511)) (node (lf 106113677910169) (lf 1827023) (lf 1711436586065690716) (lf 105564391079976)) (node (lf 102816082665643) (lf 136904298930377) (lf 3375385) (lf 13422362691))) (node (node (lf 79791760605864921497911300) (lf 136902151184537) (lf 1925283) (lf 3375457)) (node (lf 5838659603) (lf 1035945575865442438) (lf 69826572574827) (lf 15033171975)) (node (lf 1351843) (lf 6107603027) (lf 17114833089) (lf 109962706092076)) (node (lf 8707709976289488486564) (lf 14967070875) (lf 3506467) (lf 138551887888456))) (node (node (lf 647185) (lf 103916399665309) (lf 843817) (lf 3457393)) (node (lf 7969822186296669536392) (lf 745549) (lf 7583965233) (lf 102264782405656)) (node (lf 3020201989) (lf 120960776315028) (lf 16175079617) (lf 117659824472116)) (node (lf 35737416572945) (lf 51132995575837) (lf 3424565) (lf 117661971955796))) (node (node (lf 5436219409) (lf 8523358267) (lf 1925227) (lf 3416479)) (node (lf 121506572230805) (lf 5167947789) (lf 1040503) (lf 102265050841116)) (node (lf 1384489) (lf 123709622509781) (lf 3514795) (lf 131953878499386)) (node (lf 434227) (lf 139103053717661) (lf 3506497) (lf 138553498501216))))) (node (node (node (node (node (lf 286725) (lf 139653412798566) (lf 286725) (lf 286725)) (lf 417811) (lf 1826911) (lf 3211591)) (node (lf 1220629) (lf 8523358239) (lf 1941739) (lf 3359103)) (node (lf 253979) (lf 14832771277) (lf 25233924214) (lf 116558702215196)) (node (lf 6789194545579406164104) (lf 136904298930391) (lf 3195149) (lf 109964048269376))) (node (node (lf 581639) (lf 319511) (lf 1843297) (lf 3359063)) (node (lf 99516339658901) (lf 5704818693) (lf 68726792233005) (lf 12886007872)) (node (lf 123708011454621) (lf 53331750395921) (lf 16980484285) (lf 117659019165736)) (node (lf 129205167022243) (lf 9150593986187708924056) (lf 3195163) (lf 16107044931))) (node (node (lf 24740152582149) (lf 1116998273120665752) (lf 7315431461) (lf 3539297)) (node (lf 13745439023113) (lf 44535120437257) (lf 140203907735787) (lf 16107233392)) (node (lf 29139809902627) (lf 1744981) (lf 17114734785) (lf 126455380754476)) (node (lf 11745452199) (lf 53332555816989) (lf 3522857) (lf 15033172047))) (node (node (lf 1433745) (lf 106115557138605) (lf 6912811049) (lf 3252619)) (node (lf 102815008792731) (lf 1794253) (lf 974931) (lf 116558433779736)) (node (lf 99517413531813) (lf 12618104422856248672326) (lf 3187075) (lf 138550545711156)) (node (lf 91882494649641645491159056) (lf 123709890978005) (lf 3408183) (lf 138552693194836)))) (node (node (node (node (lf 872488965) (lf 138555109113976) (lf 872488965) (lf 872488965)) (lf 169328347856916) (lf 53332690001951) (lf 3244363)) (node (lf 29139004465171) (lf 1040415) (lf 1925291) (lf 10201653272)) (node (lf 778271) (lf 8707854109071898083468) (lf 8389615723) (lf 131951865233436)) (node (lf 828759099802173576) (lf 136903762043033) (lf 3244303) (lf 117660629778496))) (node (node (lf 1630343) (lf 106115288703129) (lf 1585320401457348688) (lf 3490139)) (node (lf 98966516727957) (lf 14228750533) (lf 139104396091597) (lf 13422878792)) (node (lf 1335331) (lf 101553901283135817486237712) (lf 8523833455) (lf 136350717116456)) (node (lf 59926672416781) (lf 6376087635) (lf 3391773) (lf 13422420040))) (node (node (lf 9887797112474236461060) (lf 103366643761306) (lf 7449927719) (lf 3457387)) (node (lf 1261021641035644936) (lf 7969930299079227113608) (lf 131407411994799) (lf 16912539772)) (node (lf 3557072931) (lf 1531274456545771588) (lf 16980582593) (lf 139649520484396)) (node (lf 35737416622125) (lf 53332555767885) (lf 3391789) (lf 16107823216))) (node (node (lf 927837191354318982) (lf 103915996946589) (lf 991305) (lf 3449251)) (node (lf 1286173) (lf 1679437) (lf 679987) (lf 131951596797976)) (node (lf 3154452519) (lf 122610110881991) (lf 3260675) (lf 109963645616186)) (node (lf 106114751766697) (lf 139103053766813) (lf 3244351) (lf 131955757547606)))) (node (node (node (lf 4630618117) (lf 101716973625493) (lf 140202833862875) (lf 3211601)) (node (lf 46731190542357) (lf 869298094524989600) (lf 7315742765) (lf 11275395112)) (node (lf 14966579351) (lf 909391) (lf 8523833435) (lf 94569274638376)) (node (lf 10994520702001000833058) (lf 136903762026697) (lf 3358995) (lf 136352327729216))) (node (node (lf 22541666230281) (lf 136901614280857) (lf 15101272225) (lf 3277151)) (node (lf 1677910035) (lf 127008023060679) (lf 1135039063399416012) (lf 14228185172)) (node (lf 10699336765825203077155) (lf 132505178546321) (lf 17114833145) (lf 102266124582956)) (node (lf 11068532857727317475340) (lf 104576584825608357357961242) (lf 3359011) (lf 126457259802696))) (node (node (lf 112160656195725) (lf 106115557187757) (lf 925799) (lf 3342703)) (node (lf 6789122479188201341064) (lf 972891882211803272) (lf 62129856946225) (lf 92369177608216)) (node (lf 3557105701) (lf 1531274456545656852) (lf 16712081633) (lf 109963242962996)) (node (lf 35737416605737) (lf 53332555702301) (lf 3244337) (lf 16913129596))) (node (node (lf 5435957261) (lf 532539) (lf 8121098281) (lf 3219847)) (node (lf 1279072873654468620) (lf 5436448781) (lf 8121147479) (lf 92369446043676)) (node (lf 127004935774371) (lf 118761685827734) (lf 3350935) (lf 117660227125306)) (node (lf 132504104607913) (lf 139103322218653) (lf 3408193) (lf 126458870415456)))) (node (node (node (lf 1105927) (lf 103366442524820) (lf 140202699579551) (lf 3391829)) (node (lf 29139004465157) (lf 1613893) (lf 68727060930637) (lf 12080701492)) (node (lf 88521223381137) (lf 1958095) (lf 208915598884972) (lf 11274838056)) (node (lf 102815948431523) (lf 123709622395033) (lf 3408153) (lf 14227767363))) (node (node (lf 92919001391241) (lf 136901614182553) (lf 15705358498) (lf 3408225)) (node (lf 84023517438318590189256710) (lf 1646665) (lf 69826438324327) (lf 15033491552)) (node (lf 11476983971) (lf 5704933395) (lf 17114800369) (lf 11543371820)) (node (lf 8707655931444491223180) (lf 122060556427418) (lf 3522851) (lf 139651399532616))) (node (node (lf 647199) (lf 139100906021045) (lf 7584145481) (lf 3482023)) (node (lf 7969822190145161560200) (lf 876621) (lf 13577312605488510795824) (lf 105563317338136)) (node (lf 3557072901) (lf 118761551593620) (lf 1144052859925168320) (lf 123157382692916)) (node (lf 62126769446953) (lf 68725718556701) (lf 3473717) (lf 123159530176596))) (node (node (lf 10805715085) (lf 532527) (lf 7449976939) (lf 3441021)) (node (lf 121508719763613) (lf 7315628109) (lf 7986798679) (lf 105563585773596)) (node (lf 26940786663461) (lf 119311441764553) (lf 3547567) (lf 136351925076026)) (node (lf 3959857203) (lf 139103053652125) (lf 3522881) (lf 139653010145376))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 136355548954736) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1482805) (lf 53332690034775) (lf 3227975)) (node (lf 15944596496403) (lf 483375) (lf 15906726059) (lf 3383707)) (node (lf 6375596059) (lf 14832738501) (lf 16711884985) (lf 117658213859356)) (node (lf 828759099802173604) (lf 123709622509721) (lf 3326221) (lf 12885549120))) (node (node (lf 1122439) (lf 974871) (lf 53332690051153) (lf 3408215)) (node (lf 117108525703317) (lf 97926090784102505085681668) (lf 139104396091627) (lf 548871)) (node (lf 106113677861009) (lf 62128917192777) (lf 16980353213) (lf 123156577386536)) (node (lf 1053937981860438178) (lf 1794139) (lf 3244315) (lf 16643981379))) (node (node (lf 24740957921293) (lf 1531963) (lf 195720318058532) (lf 3391845)) (node (lf 1261021641035644936) (lf 4899512329) (lf 140203907735783) (lf 16643981319)) (node (lf 2751766563) (lf 51132995624981) (lf 17114603713) (lf 131952938975276)) (node (lf 16040452267) (lf 68725718605909) (lf 3195179) (lf 15435874383))) (node (node (lf 1302663) (lf 106115557138589) (lf 991345) (lf 3375481)) (node (lf 120407194837147) (lf 1925325) (lf 974899) (lf 117657945423896)) (node (lf 94569275629730) (lf 12618104422856248672278) (lf 3195139) (lf 139650057355316)) (node (lf 97318524526761) (lf 123709890977949) (lf 3424567) (lf 139652204838996)))) (node (node (node (node (lf 1409359877) (lf 139654620758136) (lf 1409359877) (lf 1409359877)) (lf 1387137825643986964) (lf 105785658228184424664121374) (lf 3260747)) (node (lf 46732801122323) (lf 11732696719620588290078) (lf 1941613) (lf 10469212167)) (node (lf 10805829783) (lf 663631) (lf 8389615707) (lf 136349911810076)) (node (lf 828759099802157192) (lf 123709622493385) (lf 3260687) (lf 123158187999296))) (node (node (lf 1122313) (lf 136902151184565) (lf 193520556818512) (lf 3244381)) (node (lf 116558702772373) (lf 1630279) (lf 139104396091565) (lf 1105999)) (node (lf 2617548835) (lf 132505178579145) (lf 14093884496544902529118) (lf 138549740404776)) (node (lf 11068262641749675245580) (lf 8255168603) (lf 3440925) (lf 116561655005256))) (node (node (lf 9887797121270329483268) (lf 103366643761306) (lf 61029808136231) (lf 3211631)) (node (lf 153933305790472) (lf 936859236700815496) (lf 8855513644349823500462) (lf 17046683655)) (node (lf 29140078370853) (lf 1531274456545771540) (lf 16980517089) (lf 102266661453876)) (node (lf 35737416622121) (lf 68725987057749) (lf 3457325) (lf 16643981391))) (node (node (lf 1187857) (lf 139100905971885) (lf 991273) (lf 3506553)) (node (lf 51129237020685) (lf 5436448837) (lf 1666398940255895602) (lf 136349643374616)) (node (lf 6912548903) (lf 122060287959238) (lf 3285391) (lf 12482895930)) (node (lf 97318390276241) (lf 123709890928845) (lf 3277119) (lf 136353804124246)))) (node (node (node (lf 2483200005) (lf 103915996881045) (lf 140202833862871) (lf 3342673)) (node (lf 29138736029701) (lf 565315) (lf 68726792478765) (lf 11543085063)) (node (lf 88521357631641) (lf 1712335) (lf 8523833403) (lf 98967321215016)) (node (lf 10994736881380318609451) (lf 119311307448473) (lf 3195157) (lf 138551351017536))) (node (node (lf 40133852274697) (lf 106115288604825) (lf 1925351) (lf 3318163)) (node (lf 2080579607) (lf 963883583378350214) (lf 1135037413930401964) (lf 14362001415)) (node (lf 11208532131) (lf 8855446076609906966672) (lf 17114833137) (lf 105564659515436)) (node (lf 11068532859376786243596) (lf 14967087323) (lf 3424547) (lf 131954818023496))) (node (node (lf 112161729937549) (lf 106115557187741) (lf 991335) (lf 3408241)) (node (lf 7969714099905612644488) (lf 647245) (lf 62129856716849) (lf 94568200896536)) (node (lf 29140078338053) (lf 120960776315076) (lf 16712081601) (lf 12080242740)) (node (lf 35737416605713) (lf 68725987057693) (lf 3375413) (lf 17046683727))) (node (node (lf 3288473609) (lf 4362559535) (lf 7583899689) (lf 3375485)) (node (lf 1279072873654419468) (lf 6241755205) (lf 991351) (lf 94568469331996)) (node (lf 127005338443943) (lf 999917878962077846) (lf 3416479) (lf 123157785346106)) (node (lf 132503030800529) (lf 139103053717709) (lf 3440961) (lf 131956428636256)))) (node (node (node (lf 73735) (lf 101167217803412) (lf 8265145767599913156766) (lf 3424597)) (node (lf 46732801187861) (lf 5704851525) (lf 68727060930605) (lf 12482723847)) (node (lf 106113677893785) (lf 1712209) (lf 208915598884956) (lf 109962437656616)) (node (lf 129205167038635) (lf 136904298930329) (lf 3424537) (lf 14362001475))) (node (node (lf 110511187435657) (lf 864792845361676440) (lf 892997) (lf 3440993)) (node (lf 118208171548823) (lf 44535120453701) (lf 110620845065368920025317422) (lf 15435874311)) (node (lf 1368227) (lf 6107619411) (lf 17114800353) (lf 116559775957036)) (node (lf 8707709974640019669132) (lf 1810525) (lf 3211559) (lf 14227767375))) (node (node (lf 647215) (lf 103916399599773) (lf 7584145449) (lf 3359091)) (node (lf 1269787) (lf 745551) (lf 16174948529) (lf 10201096216)) (node (lf 95119098552483) (lf 120960574849172) (lf 1144050660901912768) (lf 126455917625396)) (node (lf 62125695639569) (lf 68725718491165) (lf 3506485) (lf 126458065109076))) (node (node (lf 7674638256168252833928) (lf 532511) (lf 7449960491) (lf 3473789)) (node (lf 8117414157133615939732) (lf 6241755149) (lf 974951) (lf 10469531676)) (node (lf 26940786647049) (lf 136903762043093) (lf 3178761) (lf 138550948364346)) (node (lf 3557187619) (lf 9298167940976811344028) (lf 3547567) (lf 131956831289446))))) (node (node (node (node (node (lf 1335431) (lf 138554572243056) (lf 1335431) (lf 1335431)) (lf 29140480991253) (lf 69825498701915) (lf 3162443)) (node (lf 29138736029715) (lf 1040443) (lf 1958123) (lf 3441023)) (node (lf 253975) (lf 15906611405) (lf 16711876792) (lf 123155772080156)) (node (lf 792726454291169416) (lf 136903762043081) (lf 3162383) (lf 13893107776))) (node (node (lf 1237127) (lf 1396180759026647062) (lf 1585320401457348688) (lf 3424599)) (node (lf 117110136316053) (lf 117111747322053) (lf 132507057873069) (lf 1105987)) (node (lf 123708011454617) (lf 53331750363153) (lf 139104060407996) (lf 126455112319016)) (node (lf 1417261) (lf 6376104027) (lf 3277083) (lf 16912449603))) (node (node (lf 24740957888517) (lf 12617998506) (lf 1892455) (lf 3424613)) (node (lf 1261021641035644936) (lf 5436416009) (lf 140203907735727) (lf 16644104312)) (node (lf 29140078338083) (lf 46734814781461) (lf 16980582641) (lf 136350985551916)) (node (lf 1071953480082866342) (lf 51133398294557) (lf 3309867) (lf 15436734566))) (node (node (lf 1433735) (lf 139101174472885) (lf 925769) (lf 3408249)) (node (lf 120409073885339) (lf 1925339) (lf 1007699) (lf 123155503644696)) (node (lf 1368103) (lf 12618104419007622332438) (lf 3227907) (lf 105565599039546)) (node (lf 106114751783081) (lf 139103053766869) (lf 3506487) (lf 123159664394326)))) (node (node (node (node (lf 2483101701) (lf 139654889193596) (lf 2483101701) (lf 2483101701)) (lf 1387137825643986964) (lf 105785658228184424395685918) (lf 3342667)) (node (lf 15944596496389) (lf 1581121) (lf 68727060930667) (lf 10470088732)) (node (lf 10671579287) (lf 647239) (lf 8389615675) (lf 138548935098396)) (node (lf 1400875) (lf 136904298930389) (lf 3293455) (lf 126456722931776))) (node (node (lf 22541666164741) (lf 101716973658265) (lf 193520556802128) (lf 3277149)) (node (lf 116560313417877) (lf 56630687899719) (lf 132507057627309) (lf 1695879)) (node (lf 2885984291) (lf 132506252353741) (lf 17114718431) (lf 139649252048936)) (node (lf 11068532859376786292772) (lf 6376087579) (lf 3490077) (lf 117661166649416))) (node (node (lf 95118293082253) (lf 12550750362) (lf 16040911047) (lf 3244399)) (node (lf 153933305774088) (lf 972888033719779464) (lf 9372026984762365821102) (lf 17046757502)) (node (lf 3020234789) (lf 1531270608053633044) (lf 16980517057) (lf 105565196386356)) (node (lf 62125695688745) (lf 53332555767837) (lf 3522861) (lf 16644694136))) (node (node (lf 1140957193) (lf 139100905971869) (lf 598057) (lf 3539321)) (node (lf 1279038238836817932) (lf 6241787981) (lf 8523817079) (lf 138548666662936)) (node (lf 6912532515) (lf 999917878962077846) (lf 3293443) (lf 13893058618)) (node (lf 132503030833321) (lf 123709890928797) (lf 3350935) (lf 138552827412566)))) (node (node (node (lf 4630683653) (lf 846777897163456660) (lf 140202699612375) (lf 3277139)) (node (lf 46730922074117) (lf 581699) (lf 8389533805) (lf 11543830572)) (node (lf 123705863954589) (lf 1695943) (lf 2072701) (lf 102265856147496)) (node (lf 10994736881380318601250) (lf 136903762026649) (lf 3277079) (lf 139650862661696))) (node (node (lf 40134926082057) (lf 136902151184553) (lf 1892515) (lf 3342687)) (node (lf 5838675991) (lf 1035941177416278150) (lf 1957999) (lf 14362402902)) (node (lf 11476967587) (lf 5839167571) (lf 17114833121) (lf 11543273516)) (node (lf 6936768500368374268044) (lf 14832853147) (lf 3457315) (lf 136352864600136))) (node (node (lf 139271) (lf 103916399665325) (lf 843849) (lf 3441009)) (node (lf 7969822190145161576596) (lf 630851) (lf 62129722499121) (lf 98966247473176)) (node (lf 3557138469) (lf 990910679573102740) (lf 16711950529) (lf 116560312827956)) (node (lf 62126769446957) (lf 68725718556749) (lf 3391797) (lf 17047347326))) (node (node (lf 5435957257) (lf 4362559519) (lf 8120770601) (lf 3391869)) (node (lf 121506840682651) (lf 7315497029) (lf 8523800663) (lf 98966515908636)) (node (lf 1035923583015338118) (lf 122060220711062) (lf 3449251) (lf 126456320278586)) (node (lf 8855301943827497320592) (lf 121510330736797) (lf 3473729) (lf 136354475212896)))) (node (node (node (lf 188423) (lf 103366241058964) (lf 9371954918371161129118) (lf 3490133)) (node (lf 46732801122309) (lf 5704884293) (lf 8389501005) (lf 12483354682)) (node (lf 123705863938201) (lf 53331750395977) (lf 1711436586065690716) (lf 11274936360)) (node (lf 102816082649251) (lf 136903761928345) (lf 3490073) (lf 15033172035))) (node (node (lf 110512261243017) (lf 1116998273120764072) (lf 892965) (lf 3490145)) (node (lf 86871620378758) (lf 40136939708425) (lf 110621361578709332299202606) (lf 15436144742)) (node (lf 1400995) (lf 5839151123) (lf 17114800321) (lf 117659287601196)) (node (lf 401455) (lf 53332555817045) (lf 3309863) (lf 14228774996))) (node (node (lf 9961593105864873607174) (lf 139100906021037) (lf 8121016393) (lf 3391859)) (node (lf 10404369013426501156891) (lf 876623) (lf 1085498367919390896) (lf 109961363914776)) (node (lf 99517145063587) (lf 1761367) (lf 1135043461647171776) (lf 131953475846196)) (node (lf 62126769446929) (lf 105180088500219139439820828) (lf 3522869) (lf 131955623329876))) (node (node (lf 1812127763) (lf 1040449) (lf 13355992209000642732074) (lf 3506557)) (node (lf 8117414155484147122316) (lf 7315496973) (lf 974935) (lf 109961632350236)) (node (lf 3288670217) (lf 119311441764505) (lf 3227913) (lf 139650460008506)) (node (lf 3557187603) (lf 9298167940976811278492) (lf 3178821) (lf 136354877866086))))))
set_option maxRecDepth 524288 in
private def p2294913 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23724e9c083041527463118664939f23ac29049cd83f205da471c61f11c614824e5c6690cce19ac33c867b0c36272628e84e70695271e19b8366938b138428e4401805a06021fec40105c60ff24e1c9430415270628484ef137f23ac28e49bd89d6138c31749bb804e00ac1bb49b98d3e01aa4dbc9b70c5e082c27089438bb2250c28e49b789ca23ac49b49b58162100c1b841b782ba066c0db49b3867a10141b145618ce2158400246018cc618022bfc6630afd2296452834a919b10a4313c8cd0c4d26c627e880291a713fc3f8467791a619da4d7c20b135b216c1a649ab8a06199c33c861b013a25fc31749a98a1e269e1ea851c934b08a410b460f8c1e0b824d1c0991335268612b821e933f03344cec8370521266e4c980ce933307e405b89979326031a4cac46d0e5d167e2cf86410cda140a4c9c59f0c821774105499187ce0eea475c8eb0ced263e04180ce931b261c4c5c93d0a3926261328216930f0f341a6498589ce0d324c1c0b5016615a22ebc5d70c362606106897f89d60d324bec40306ed25ee471859e8b43125c28d459d8cd616722bdc57b0b4116262c4805e92f3029c10d49778152086a2e0c66b0b812586049896092eb15243fd4973864a10ba305c60b05c10e8e1d1837290c3218430d4971866e0d2a4b7c38b0a0d25b604e896b879e259a4b4c1db0521259e14e835292cb075c1484963866e1fc24b0c037019d257e2788802906b02641a7462f906a140a306c62f0adb0b842b6860c92bb02c4481495b8c82167a41bc8370b39256600f8021044d255e43c851a92ab0f9c1ae495381320842311c6850c4525461db80e8929f094410c45ed8b1a19442f6494d89de140a4a5c141041107a60f4806a928f251c3478949886e00224a3c4550e11181e159836c8ac7158c30382e0928b142428d49438cd619ea4a0c33706c924fe0a98760927b19ec30ec66b0c3924a60f5892892770e6c49149398336091a49bc4e90a3924d60c782469267153c4604931891a149a497c60905c116be12b82488af315e42d7492d87aa10ba495c4e30a0524a60ae8182924f038c126492583360932488c0a51221248e08f80d48b231644123492183ca01aa48fc211123b209c2d6491b894214822bac5d70aea199c48cc4f50a0504d60c581350319245e1e6842e922b216c1a74913833606e2488c3f906b110e621c82e8921f058410f490d89e213cc39382b30e45228e0b088a28b5719e42d5490b89e6140a484c163120f07bc0c64905842221c643885d692070acc1b9490188ca1f7a438c57510e123fe28488fd8942146a47dc4f511ed23e6139877491ef233c14848f587b623ce287851c91e3139c28e42cf859e0aaa477c8e511db175c475c5750cce140a474c1630319239e1c98506859f0b4416782a7066923960fc820c861306dc0dc830900a5238e320867e91c311943af48df862a0c5c16845b18af616c22e6c65b0b9923760f3806a8c8b19e432248db88ca1d8246cc15f0431235e22a878e91ab114c3ff48d38aea18ec21748d1845e0c02467c5f50aef15dc334850286030e7c28342ab85a20b3c18082aa919b15dc31e48cb88ca1ca2464c3d501e9231e11c8506824f049c06a48c5866e0d3a461c13702c9230623286ea917f10541b845a38ce6168a45ec5f30b9719e42e548bb8d86002245cc6a3103d22de3638008916b22941a948b3877a0d62458c163043922be45781eb03de1e42457c73503e61d12456c69b001122ae41085f291531a5c00445c58ce61712453c23503d6060a452c82d0ccd228e1368218907b20f42d548a1845e08d43a7489f873e0e543f0489d847608d43c947bf8d661efc035489b8d460022323c66b0c8d226634f8008912f14dc3c648958aee18741a9489383e6062a448c22b045e1c62447c5770c8e1112446c74f0ec6152c3b0488b8fb61f9429e87e0911308cc117872a910f0e7c1c487ec822304440744885860a0aa2441c1390431220602f82e10b1219cc304487f85ce0ffa43ec29b06b521ee1f7835890f320ec148463f8c8218fa43bc23310eb0e5c2834873885219dc33c863a90e317cc148486f87220d62436c3cf08511a0e342868290d719ac334410f821e02fa434c4090851219e1fc85268bcb19ac2f248658cd6189a431c57b0bbd218633c859a90bf13b428e865d0d0a19d242ec85d0cf615dc2ec861d041211041a5485d8a3a1484274843f087a08241a5885b9082177242cc3db0a39215e32e84ec90ab017c01c85870ce215f2429c0a9043d214612c821e8b23066c004457380be15cc2c8484f87aa10a2426c14d041101f6027807c82ef055c104413b827605da425c1fb1093054c1044847866e13b2422c38b0f5d210e413867a908315e430f483f83f6082a41ec6790be520ee2f988398cf219da2f0c6850bc120de33585f48ad3001402f85650ce616222b3c0050ad2159a41ac6670aea175c105483383f60822418c1f9041120be0fc820a8bf715ec2fd482d8cf2186a415c083043d20a600282e10ace198c30548278aee1762412c50f0a3515c600285730ae1208e33b86790ccd208633c85d68243017c0f085870ce2174208bc121022e01aa40fc15f00112076394875f103708c42834819853a0d2a40bc1370011205627f80b706cd0f4e19083d3085d204e1e184050851204623284550ff9) (ReplayFast.packedGroup 6 0xcb418546b3812a2414148800f0d6507d604a81f5019e166c410882d041a006441a491582b608320fac00f002224520f4c1f503d12b3e0b1825704310b2e14d82ca922b2454106458381e203d4081804d0b061622566c5cf0c152b2e2ee8a0992b618fc5044ac9805e023c0674ac78402080c2b24ac5814e2682466c8cd0cc52b0e43c85209583099437c4abf892e148255ec4f7081214b255dc49702a6146c42182089553125c554489581260f6c44a88f4819721840654ab982c2198255bc339078a2a9c28e4ab5866e0f3428c867b0cfe187431f834d155e02643b24ab3879a225428c49178652245a558c4ff0c112abe1e68868955b058444d4aab82c222ea554c50f03b6255a44ac8950cf52a9e33d861d06952a563e18a94954b1ec415987e69547074c4ab4aa186760d3a54fc243042d2a760e982909537124428d4a998d9a1ea44404a978d821e8c4404a958d721e7c440460d83b20a4205ac0b501990f7e30683de9527099413186f495230c341888426951f0a6414a834a948f291c5368880951b1cec34a873711012a2e0eb87129513077c47b4a8780a20c2a3e9c7d305d12a1652584ab0f2125062798940950719cc3054a818256226253fc0eb015929f600f801d019929ee0a0821e94f3099c13786fa94ef14e42a887fa912f225c3cb4a7594e620242a687fa94e714dc29a87f494e30c34188842c94df0d3417a834e94db0a6414a834e94d729ac3cb85350f2129ae29c854f101129a618983110a59299e14c860894cb119c38e4a6394721c8a530c4530e4d297e431820f82ae083a52ec32b0859296e3a481610cbd29660ed8a4294af02c40644a5586720efc1a64a53916e11645144a51886e22da527c8ab041129360488a4294931bd43a08a490e7d292e3c382e894930cdc51d4a47803e00740654a4588ce1daa521c871107d29061388526941328240644a3f829a24124b3c281050615aa2b1c32b0ac618424b0c96101260f3c2cd882d12cd28f606483650c46166251dc093079e0d3251cc3870a0d28de2b58a358b9e0ac2519c0b7146317744ad80c8945f099410d4a2d8066033a515c469100928a621b87fe944f0cec0598080944b0cec1a64a238a9614cc3cb4a21870e1e0a50fc0990415287629d88069437200450cc4370cbd285e0b08218942b11a44034a138dd210dc32d4a1188d21fd2507c469101128361908880941711bc3da4a09936a10a2502c0b70191260e2a585490f1924be2a5873490ab152c38746bb8f2208b43af46b3906e033a357c3d501e11a3e0e8848f11011a162b986368827104c1dd467983d608d4149467383fa07fc2b34341880e10242b683410c1119c624b87288cd7054c379466389fe2812330c6bb0011197e36580088cb71a2c00446598d660022328c6b70011192e34780088c931b3c00446418d26002231ac6ab001118ae35782e88c2f1ab40044605803600222fec02b00110c5e3538008827700a409d42b9862e0ae215ac31705690ade18b82b68bdf1abc00442b1861e0a5c15845c98bde17222d4c5ef0b5116162f7858480bf18d402f40058c6a0012266c6510999173e33186048b8719cc49745658ce615922cac6730b29160e33985828adf19c42b741338bfa04ca2ddc5fd0b8516e62fe85ce89db19ac276458b8cd6162a2dac6790b690ece32083b28b67196c2d945878cb6161a2dbc65b0cb111fe342847e8b1f1a142c740818d0a0202276c66109d916d632f84ec88ff192423f45b38c9611fa1d9c62b07650d0630b8340826716ec09945938b7204ca2c7c5b30265162e2da81328b0f16dc09940818b26020202fc58f00bd15be2c3805e8ad7162c02f40058ade0012266c56b0009073e0ed81ce8983007c4c142e186260b8225fc01d10a912f61c38902883f0c4c25f4171804205c21a0c29906810cae186832a88230c4c25e440f86261302206c31108210cd6188840c854b0a541524039803a00e2158c02305610c56188840e8177007c05d4041804a01020e1c315066902fe01380be8277070c09d431b8636133218cc319083d133e18d84ce883b0c6420e442186321082503c0f912a1043e013810e940b0cdc05b83648b1b163402f49c387b6270a334c5030cd219ac33d8a03879a1472500c1ff03fa05442b349ff813220fa4fec0b70ee515962b2800493ef0f344fb49fb887a0d3a4fcc50909de27de475851890af00fc3c1464d83f215d62ba820a8c131a1442b407d8272002201ec03d00f90b8617084bd0c1219cc326461b8d0619922efc66f0cce17f433c85df0c3625fe4bf820a93eb14744f9c843042126e6232846b0f691dbe3b789b893e310d43c745d78132175c33c86670a06139427189ad041927be074824893db11ac3c149eb896e14c24f4c16703150af621382bd06c5270e04e89c293cf142428e437585660dd24f2c4650d85077624b8518839f073c0ee85ed851a17b402f458d8ca21632423c7750efe10243b9407d866601f232ec6850cba211a4f1c027004a1a3c49d868a8c3f02742ecc1f9041617642ee866b0c8219ec30f851f869a0d4c273843d0a3d278601682d0914b0cdc452850293bf110c10449dd88d61c724edc3370699276635f800893af140c4afc29d1395250e2848942860713bc4af42c9860a0c0c16449d5805200ac22848dd8d2611dc35541f183e2)) (q (ReplayFast.packedGroup 6 0x2c1434e87690eda166613d827d0ae615bc2e8859907820f4458f860f03c218a628584950a3516662b785d10a3a1484285850d0d1e220425181e0870727a411342bf80822c1415e8af90efa1db414885f30bf220b441c863f0a7a1dd415f8771079a061428e842f012e139c03b834b04f609f416184be857f2be43be853d0eea0af414885f90c7e17cc41c80410d3a1da43b682bf06fa0e4c3b9876b04fa00d45a38b1d064a2c0c217840507a209ec44042bf8a7a1dd457c877d052217cc41c88210be217840208b050e2e0af434e87690eda141c29d82310ef21d3458e81f90412082c00a80870186125c4ab852109c214341e882270c1604b42b340cb857e12fa020c0cb0ece010413f8b248083032c3b38041057a0a442fa859d07061db43b48af90efa0af402080cb0ece2c1438b877506be16643b8837d052217cc41c88210a0e08c43a681f904162cc4041850906b21dfc1de853b167e2b0a2ccc2910bf218fc2fa859d0be620e41e68b55016a10bc561851d05e21424285850d0ada15a6319840c870727f406642af960a1c5c11b88e71489032e2b482bd160a1c5c2ab823701961dc4588877316ae02dc27f877515f21df434e87690eda142420482890aaa1de406685990b3a188c341863d06ca2af4216833d09722832065c5570eea0af457c877d079a14fc2aa877f0ef2142406589ad0e99032e15e8af90efa179c58680cf12f61462020c2af0eea010415e80cb0e9a07e450f88270cf62be43be85530a7a1de4583877e855f010415e80cb0e9a2be4593877c8197032c3b98041160a1c5c1188a39055e179c3b3876b08ce2bda157c2bd0082032c3b982af0b36033a157cb050e2e08c457c877d030a1dd41c18506830b20e441683cd11e2261a065c041057a02dc0c28767055e1d342f380cb0bce0cdc57c877d130e155c3ba45e7960a1c5c11b8a2f0579061657b81d70e66010415e80b703922c1438b827f019a1dfc2cc859b0bc220e4157874d02c606143b58a8109a714f43ba4185960a1c5c11882bd016e13fc57c877d10360e640c2877502ce0f3449b8226855f02644cc40418ee201043ba853d0efe1dc43ba8b23160a1c5c031c23715f901064cb8b5d0ece2c44473853f0392108c15e87730ed61a7c15a80b709fe2c1438b80c115f21df43bf8847055e1ddc2aa87790bce134c1b284eb044e059c0c58451086a133c031804089a71424312886510721a1c4a284d315790abe15783690c522d7e2bd80cc96bb265c473876b15022c443b94a81857a2be43be8b570d3a1da43b680b7019a166c2ce88390c7a09ec13f877f0a761de40ef8b0316ba10143474997960a1c5c15e869d0ed208dc11887670e9a07e44cb837d0726266c3b9876b012a021c27f80b7019a16642cd85e11042089c104827b025a15942de845702e1265e5828717046e1d9c5ab899715022bde3bc853b15ed2a06582871715f21df411b87670d3a1da43b681df03a22a045ae8b3d0d1d2a06340886315012d7628d8521163a14341e8888095032c1438b82310e9a07e415e87690eda08241058015150213024cbc2bd160a1c5c11b876704621d340fc8b57132e020c1ac83bd16ba166c0664b5d83f22be43be869d0ed21db4410883916621484284850d0efe14ec3bc8b5b83be1a3e24d868e96b313845984b5784fa0a2c3b385698a7e1dfa0b5c3c107a2170a0b4c16b02d215a2582c4591609179e2f3895b01992cc61058b310a3928be0418093145d106e24b8ac2817f106c05f4b55879a10a25a9cac70b112d461be8b00960b2c143bb4b4f8112025c2b24b4d815221ea5a5c4e90a352c3e1768880857b0af43b38af7161e2d1e29d8778961f2d1c5874b498782148215ec6d904720af4180876a968f0af43b586d9168b08ec1804af3847625ba15ec6d908de1c5c15e853b15e50af615e8b438476141a5a0c555167f125c3bc42bd95f21df41c5839d072e0af43b84b3d87822cee286851c9673126c2904b378a3a146c17d8b358782182a599c5f310422b9a313c627084d2cc604188b2965f08441048b2d812a19ca595c5890ad61594339808704152ca624e8520964f0f344d6c099135a1a0433d88630c3a25fa4d6c099126e147450f84e713592c9629e877e96470e3c2834a2f945e1be2590c53f0ecd2c762478b1c963f07443478881163b142c28d4a01842228041054b1b866e26361e6898c96330cdc04c8986962f21cc28e4b15805a062a589c9770ee12c461be850695cb2b9431d4b0f88d21c5a55fc67b157d0af63b983370eea0f343bf88470a1213dc28e86750cf619fc311861d0c7e0af41a546278c4e0d8a586caf9092e1df2585c51b0a3a15cc1e082fb0922183a584c233060126ce15889b2960f125c4a24b05886e2262581c32508592c061b98afb95f60db257fc4b10a4d2bf613f876695f7044c05f404b8ade16040254af98a961d9c2998af784fe1dfa57ac1df05212bce233877895df14445774af1866e0d8a577c51311012bb61f38358941b0ca45064aeb855a0da24c9c99301912b8e0fc8ae295d3027414888ab9156082a573c1f910912b96416834c95c702645198a1e95c3055c1084adf89520ba256ec34d10c321840644adb82be2262442c88506b12b66127824704aa03a256bc98715ab216c105483b9076146a569c37d06d92b461188ace8617) (q (ReplayFast.packedGroup 6 0x76433d82771615304e2a98bd71011304627c87970e5e13e42a38809181f076c0a98bd8981b2e7c44d47cb89c613841e687ca98172e7c32f4c0989fe1e2a603c803180b10dc3244c0389fe1fba600c71117ff2e7c3244bfd813203225fdc0c9136a2c0a5fcc3e707ea2e024c6c09913192fde23387ac97eb075c4388a1e97e70acc5804bf1886a0acc1b682c9076a2e025f7cbe50ef5250e4a1820897db1bec5f5c3e907ee10d45254be990722cc25f3c54f10092f965cf88b697c72f5c3fa4be1886e22ea5efc4370cc12f7621a8b809157139404888ab12d12126272884897b71fa434787dc97b31394527ca4f05212f5e27084e515752f5621482ef08592f4e27282d705b615940ca813297a30a7441a4bcf847621d25e6c38b06d92f2e12f85269793004425f4bc782962caa5e2c11d0cf11f1e19b87ca8bdf17bc3e34bc387822d6a5e0c497172d2efe09682269313143c4c44bb587ba14825c5c021044d262624e851a927b047414947d7971608423e7c13902c917be22985ee8f970a7424b834b127a14623c3c0a3131117be3e585ef0f9e15543c347cf8bde1f2c29d827f0fad17be3e785ef086e2ed25dec07911012eee12d821a92cf259c0ea8290977320e434f4851815221425dbc3d513811f1e3e384370bdd2ed622a87c6976707544404bb18b86072c0ea8588975f08b410c4bad845223625d5cbab04c204fc1234bab886e2ea6229880095bf0f34561492584622362490c1070191129e3ef875f0dd62c9c3fa443982a61d720f6c4f70eb106f621c819b124a09740f684a7037907b612e8925033610e44908adf142a07b25d3c46f0f75249e04c86ec894f2b7c2534921833610e412e81bc83db1cb44938007036e07b44904ba58e52054c3af4ba3900a125c40541bd827206f221cc92508712e863c8878308b61e3a56fc4b115bd10e6028843891d305844744a6194c2116423487fc94c329843944b9f84ba24e25cec46914152e6e048890497331d1c29e874a972f138428d4b958d9a14f435c4b938f2e14f43c64b91901a2e3e3fb8541100903fe07e80ff00f601525c6c821107224dc105487f85ca21fa5c5c09b0ce5249612e80e712490d3604c834c9713209c33d88fc970f209c33d88fe91e320b441c88f0930320b44c04b5381ce0922242c485048d2cb624f83d10a411f4e4108839042208245968b6c82a3028c5ae414382a2050c2b344a7895e129c3e9434194ce0d0256ec09315b9229627988a4840702241014b1f879a21ce284851d081221ca55bc63f08510d061888340941b077c58f44d5861a13522f3ca710bcd237e00e8b5282d30c345064021804205a2167c8df059d17fe14a85fe95331f5454c4a978f922a5a513c50d156d080e1018a26970b08ec522441387c6104a54dcafd15352e0e054865894ef028c32d489794ee225a5c0c7cf05d10ae601582b8856f00ac15b477b80821dea5bbc26516ed2d4e019802f16a52b761ed8adc849b06741264b7f82c219225bec8430a412dee24e8b6e89af1f5c17444d589ae13525bccae314721fc25bbc23116eb23643244b7394a21ffa5b8c247033622da1b9c02700560dca15ac02b05692dbe41c852096db211c59b4b6b8a1214b25b4c15704e21cd25b3c8d90cbd2d961928062939320b441c89c8910b22141ad406387aa018a5b1c31d005a0b32558c3cf156122e645c821896c3057c4544b5d84b2086a471c09307b6238c1a64b5782be19225a5c25b04912d1e0af88ba9683201c2998808967f1e2c0eb873e96772c940eb8a230f292c963a485330e952c8e3c481d70e792c863c781d70e852c5e58b85550a96201a58bc7910a8e1e5258acaaf0f2e2c3629d879095fb154c2ab879095f31e2c2aa87ea95ef1e242a587e29307226c2aa88ba88ff260c3fc41918aca064423f4ae582ce2c52559c15f0cbd0d1e28c867b0c8e11141a3885e95632b942144aaf8a7e15544044a9b8f1a15543fa4a8184d6085a522c03f0319135650684d508fd28be052839506ad27f6052868e93d30f6c4ed49ad813a024437149ab87aa2c5a4ccc509134d265e159845091e3261428c48e984d6214a432c15303fe021c10648478a162a6a1e1c3c3080e10a23b9c3d5012226da3b5c3c916751a7e0ab84a1169608222ffc5610bfe0a92343c3cf135519de2628530821b036c08680d88bcf06fc217842900f2042c2b545958296056c339856509a7022c10542c58296159a15fc3fb0956149a15ec04108ca1dea157c37b06d9039603b842c814303941dd40638cee1482020cb050e2e02840318af90efa01041578b410ecd0abe13f80a080832be43be80a10a12146c33f863f00820af413f87670aae15543ba8779055e1dc455783cd0ee626b43a685e714722acc162876a81431dfc59084d3057e0724020802d160a1c5c05081f90d0d02863b687690d3a2be43be8b05057e010403a8595039200b438b80a10b321a04431820b0d0f1d34118853b0ef2075c47487328bc70df440d45958bc6030e41c85988143010400682bf00ea2c1434e876d0d0e19d4340867f10c618fc13e827b0ae6162425f80a1085e0c945a340a18b2a0af402080c3001a020c57c877d0d3a1da43b683bd079a0f541e083d10ee2183c285868f0ee613fc1138ab1067e02842b2812d04111a3e1be83588d0f010457c877d00ea) (ReplayFast.packedGroup 6 0x10f2486c4e309ca14e456b880a887b10f4486803709f220345f7854310092fbe01b8bd71015243627c8037184e203221ec4e309ca30dc486872117de287c2ee8827108219ec41a843d172d2fbe61b8bef183a14dc396490d97de307461b890d0a821ca2486cc25186e2fbc60e84f30e4610541bc836d121a11c438e4c3788da309261ac5370a82201a612c037184a202c3958bef084613e45eb8b90986725946114bef806e2fbc618c72b09e230be39384370c812fbe2368bee985b10dc1b9800897df309401b87930fee202c01b86c50f4a1f3410284e109ca24fc1048bd9104e07640e981cd0cf61d1c28e88ab108e0f441e0870d110209dc5f74a858f2212945424c2b88de1eda612cc1d006e309439584650a6a1ca2612cc251839309e2348c22984b11b401b82050f2624fc61181db17b1308e29a8804983b13e439784f9006e11b44064c19901e1f9440487fb0f961eea5fbcafb0f752f4627f87d894bb29743924afb88de1cba1f9c7fb07e61c42354cc271725042629d87fc806f0424272850117ee13e401b86a91116287c2ee884109c6141c60e8bd10f7614ec3da410982121384272850117ee13e401b86a915f52fde084803709f203041028423164e30643f2853b09fe129c3ec8a3917ed306601b84f9184614ec612803711ce2c4460c4c21981a1cd257dcafb11152de604180c8821300dc27c81090a7614cc5a08c031472303a084c4f912ea30ac61080370d9a1f545bc880f0f76151c51184ff1682026427c84e309ca268c10589af006a177441383bf12b618fc2fa8bfd16060a44084840d03a21a12615c03709f2308c2998b11180530a60df8b2a8d531aa42834c278aae14fc3fd4c2596222f8a611c4ff16221fc2532cb9d14ca1ca24bacc2312ea203a611c5330a7a1fe2610c7e50a661f8a60fc4fd0f6530761c383990cd507d62728a1f104e17d42ee895b0132138c4d180c903ea2bd41488107037e12fa5f4c4fd17d130662338bed89fe1eba5f4c4ff0fd12f8e27f87ea909313f43fe46a986fa0e3c335c4ff0fcd17be0ab81530e2500de2f780c1040a138427285330a7e141429d853d0d5219ac42484a7006e1f6c57dca1f154b209c60e403781821aa42f7853b0a7a0814299853f0cd6141401b8849094e05e427084e5164e1ef4358879b134e209c1058209012a052c24b895703be074413e8b2a934f17d44c6c67b12bb2bd42cc8290909313e427286c90fa2300c40387f90fc613f427f8a1f100217745f4895b0f7225745fe46a98bde14fc29984f909ca1aa458a879509fa13fc3c7878b092e2e5c34088630416020c0488bed0d1d1aa62f7853d0a76141406086a90fea13f427f87f30fce119c3d88aa515f51aa601b81790bde14ec28284e109ca263435487a30d8213fc3f58c1909fe1fac27e87fd0d821e8c3e480c118262fcc3da46a9931a14142728c1f0b3a209c105808309fe269c424867f0c7e1aa418683110f8210ac1de868e8d5307440ef84ff09fa13e413e86a9064a29f45f146a98182308435e86b517e61aa2610c4e50416021c04a8209018216246108799178d30860a585650f3a2fcc3d04afb95f6240a60fc4e1183b19ec2d04c1b902a10324c6c5ef0a76141429980c11806201c27e898d181f119c3dc4be9864a1774413863f0bea09f457a829103a22f8e2b98637160610bc1d3840c931b2fcc400466b89f2138c2708b930f2a26343c440378bde14fc29984f909c2139401b8719162a2aec3ca40378bde14ec299850109c2139401b871f0e361a44394872d0ce2255c5cb81df03ae0744340871310c6082c1048095012219ac0a58b2b04ee1dec5accb9f0c8100de2f7853d0a7614cc01b8a5d97c61fe2424c4e516b100de2f7853b0a6613845f488490bba209c52e895b0c7e17d433d80370c1a0a4428e8a7d14e203340e681db07a20f0408387a3108e220252ec5ef0a6614ec5f484e10bba209c31f85f50cf61834148851d039a076c1e883c10f921e8c42385c3152e184c0858a5c97d3303c40349a789ca13841488be90be517be27c85ef0e96269c11b8797183a203c60d8553101212740eb8879172d306e27c8c1d101e269c27f87f109fa200c11b879702f2141460d4c1d89f2269c11b87970bde1d2c2a388091617075c0ab8bd8934f13e42f7874b0e5e269c0a6879703a62f622f7c50509f21394585880f0bde154c4048497172e1a044318a1f04161f94041809110f61c422f7c4f9101e14142f784fd100613fc3f882370f2e05e460dc7d50f521b3406084e109ca1fec59387e516a20acc3dd8c131833082c1048b3101060254043814b0d0219fc34785670bf618fc1de8c178bce0a42609c5dd104e256c2fa867b052208942cc8c11806a0332585c4f909ca2c2c3f280991822287a585c4f909fa200c28284ff0fe203045a882b316161c44048882f182317744ad822501912c2e13883f90a4e0d5425882a88bdf17bc4d3c4f90e5e1384272854b155e2aec40748ab89c2269a2f7c4f91822203c3cb872f09c213942f78711012222ac1058809104e154c33d89a70ff517be27c8c110e5e13e44078c1309f2203c3cb86cf0a021fec60a8b0b0ef507c62f781f0837b17bc0de41e98bde07a2174c5ef05d101ae2f7806a822f17bc08b4c15973e0022585c4f90faa1ea436684e102a620cc5ec8827039a)))) (q (q (ReplayFast.packedGroup 6 0x36410e8027103d313615c82aa98971ffc624c4650ff9311e22a89d8988b115c3d84c2f892e1fd2613c02501b1307e0538884983b097c3984be997d230ba60cc1d911ed302e12b874898131d0c558cb9f13b1037e06f875c89a72ac40ff84d297fb0f545c64bf184b608625f7c83f0ecd29061fc8a4097db09244a8c95106b12fa622a84590e552f8e03c842c8fb31f643ca4bdd83b215aa5b7c49716dd2f664be886c97af115c3da45778aee18f25e8c15f0cb12f0e08a8bc2928325044e8c9d10a0525fe410882d12fd2f0614b82990f3a10241b145158a2a07ec3044b89803e008c1b44b0b84e2208a30dc61b12992be61f580fc95d30f3c04e89da81bf10dc456408181be0202558c1430fad28fe0ff808b0c5d28de4e9877494071d044e9cb9f0cc126c62048af0932f0c3c51b498b8d9e1dfc60a874a8faf1f5c104490d973e1962411c527095a15723ecc5090cd11ebe20487ae8f97302c3a447af8a1226aa272c1d3147d0e160af88b686ab236445b41ed806e07b43b2430388da1c9a01bc4f5006d0b2604e8ab08553208c2f740bd86b20ef42144037806e02f44e941d18ef6049605f874681af105c29840bf97ca1c3205ec03714a100f6092811900d500de01b803d0a7e02f42a585550aae0a3c0e880bf07160df437582a90ddd02fe48680bf01ae0e7c1cb8c1909ee1f6457c87cb0f5d07460e8803c8553307437341d18a7e00dc05e850681af1fec27b87e6817f203c27b87ee817b08e45fe403d817e13fc3f680370dda26c401e837f07120e143f087b70fee262c405853508ce201201ec0bf136214a401e8b91187202fc4d8803d0fee14dc405852917220c0c27f87ed09fa1ffc01b86ed056600fc16482aa807b035c05f84e109ca202c01e8b890e8d00f605f84fd0ffe0c0c211855f1362131440584ff0fda00dc37686c709c213940f781d11386262c38687b7120600f44cb80bd02ea01aa0e8c0bf09fa1ffc40584ff0fda00dc37684e109ca1f845ee851d0d02218c105808317e2221206bc9b1017e1e4c29a880516161d1c15480bf136214d440284fd0ffe13fc3f687930d8a1f340d3835503a2035c38641d189c61394574809d079e077c0e8820b0bba15e442080f506a20be4372c0130b05035e13880d686ab12c42548b81082e0db41598c38855302fc4d88535100a13f43ff84ff0fda1e4c3f08b0b0e8e0d5415486e5109309cc3bd46e584be10d45fc8526855312c42548b810552105c30340d781ae149a36fc17300110c0e05f872b185602fc39584ff0fda00dc37689b10a5213841c4830310162f5c5738b91104e19ec28e85ef17dd0c0e05f872b184e26c206bc435188502fe4d88303017e14ec42480d708ce307a06bc03701ae2fa4335c23b1471035e27e86e8817f0c0c01b80bf0db622744b78c08817f0c0c4d880bf0cd614ec57986de8077035c06d80bd007601aa36fc0370dbe119c37540bf8cd60acc1c3853b0a6600dc272853d120628e411d86e10dba1a2437786e70dd6280c5e0815b02961a042fd886315ea09f410580bf0dc602342b2827b0b1102fe05f8ad28cd700dc372823b10ea2f445ec8bed0a66300c29e898b0cd52f6601b8b450dc92f0e08d806a8dcb13fc3724abb8a761ca252ec53b0a7a1fd2501c4e109ca08245ec88270cf609f428d8bc30a3921e643c88aa93fb029444245ef89c2280a181c9b109c21394299853b06061c643ca8abb0f210c0e4d88be30a760c0c29985ef0a7a29722f7c53b0a6614a410284e109ca17bc5a08ba50412209c33d88ab0a3a1c2c1de83cd13fa1f7a2f7c4e508d21c7c38d86910e5a2f0434085fb10c62bd413e820b041209ec139856b002a17bc0a580410ace022c620cb590de52f8e620853318062f5c29d8be2988313fc39143038a6614ec181403d823600f24f5c9eb09b5307637187cb14721b7a4c5c4e1079a262c60e4303806e1b4c18186ee983b138c40c49b1983a13e44d84c3f89f21e5a60ec4f91809234e27c88d297fb13e43784bef8fc22f761de83d506b20294386435586aa0f9c1fa8bdc97bf10dc44d490d8de213dc372430397ae1baa0fac4b107f6149a01bcc3f03ea13e401b83030a8230fc4088c4089f711e4440443d89522e02181c303101907d627a81f487472f7c3f94357896206920fac35717de00dc3fb87e1013207d4486879283eb00dc3fb83570fc213945f78c1d143e17744ad8bfd016213ec06081f5056e0e8a0fac037087a2c9c40587cd02f20aec0fa8c2298870fac1fd8b8086af2fbc1ab8c3f188213c423285430ff92e265c48176988300dc61f89d289f713ec27884f30fd113ee3f684fb0ffd30fe27a8c1c987b10fc28d4c3b88ca1fd21abc4f506ad30c623587b298270a9c1744357806e0d5c4e9c4fd0ffd0d5e01b87930fee30c461d86c50f4a1f3421e81790182081427084e506ae09044e9820b04120254043814102ee052c3a3856703de2db40c68681005a15ec11280cc97e30dec5f8835893a71b143d287cd0182304c61287b686af2fbc01b8c311876201461c82c989ca0dec159836d086a105c5e08b810d020a9c164886313a60d5a61dc03709fe1fb261cc4670f6d30c601b8bef101630746188c22986f115c3db4c31806e2352612c37b17e5307601b8a5097df13e401b8ad7901a3014181443d887a00dc618443d88da) (q (ReplayFast.packedGroup 6 0x1dfc12b8b7f0431261e0518a80875708cc1e6851d0a1e1dfc2738521075617cc41689870106086c12b84a10e950eae1e6851d0a1e1dfc290848d0a1a1f543d486cd13220a443a581c904ae0eaa151c09b017a203c3f287fb079a1e5c15185f3104220e44e488310887110c29042a383f20f341518acd0f521b344d886810cfe218c31f88310296159c60b49b183f20f3442ec51d09ce2172317c1d90c5d264613e83cd0a4218a425187d997620a42292c0bd0ff61e5c04d880f0faa1ea436685250eca27b41ea83d107821c44281866f0cce17ec41c827d108e0a444d8872f0fb209ac4c8874a93db02f43cb809b101e14943b285030cde199c2fd883904fa211c28e85210a1e143424f84a10efe0a443a582570fb21cbc4d8cc190c5d26460e5889c8a4b02f43cb809b101e1fec29283d50e2207e4281866f10c605dc40fc74b04e6207a292c7fb0faa1ea43668524922705dc2508b7c8a4b140c33786670cda17ec41c863f04fa147429088470a1a127c29248a397fe1d2a44ec27d0c522ecc148462f839a2a62292c5c3052209ec55b8588813702f43cb87fb01361d943178233113a1f941cb80a712f214941ac489d913a244c397489d913a08cc630871118be020c32488a30e96074c14885f3105a25ac58487ba8c5f02f404d87650f2e18bc489c7d9113b096c439c2730efd1f661178b748c5f02f44ca880c875b087c09b86488757244c324409b817a026c1d58b43075910860468ad515410eb63978547141d0eae1cf87bb06ff151c0dec4671011026e05e87970ff620340de87e50842026c38887d50f521b34139827b04fa07e4281862f147e23ec332866f0cda020c43185b10c7e0d641de842909260eac1d68608813702f43cb880d037a1f94210871104e61dfc13d827d0ff607e43ea87a90d9a0dfc281862f147e23ec3f8866f0cda026c43185b10c7e20c440986df092626c43a54421817a06f43f28797014a0fe4139877f04c2149c2ae84ab094a135c5768af901ce26441bf8115084106f605e880d0f2e1fec0fc85170faa1ea436686870a061c4433788630c5e09f4418809f011a09ec139877f0dbe06f43a546df828e15942c482b583aa23ea106c5fb10c60a442698bdc837b06f432440bd98aa31f4106827f017a029c15a87950fb21e2c36f8359077a21ca36fc397072a27b43c942b598fa083405e827f045e029c5dd8348817b083413f874f017a31f415a8793113a21d215ac2b503f21b7a4a3cb8702ed1b7e3ca85090a0619bc333886310722cc215ac39513d902f61068c7d179e09fc4a3878b081208343c985030cda18fc36f82b5017926c61de896f84be208a36fc79303f231ea15ac947041a0e5415a827f0f061e4c3c585030cda18fc332868308121a8c35087810f0a31f45ea842d064e0a2c144845f15de1e3c55e84b70dbe11424a3c20d18fa0dfc5a1827f0f2607e463d827f0f2608341bf835907ce0fd4525845513e11f661bf80d9845e03623ebc9470e1916562c4856b0b2a1f5a249c42f0bce01e43eb858d0ade169c2c080e101e203cc04d82f303520132106c493041a31f43ec823b04fe1e5458f896f0f151f66106827f0fb1235e0fc89c28fb31f643c9485b904e20c2106c85b04fe08341cf88b98a8e2f7c5d0485b841a2d0c63e460788ce1d7a2dec4670e150efe31a8467117508362498c7d04fe0834450874f1172096c1a4420d84fe1e4c10686870df609841a4c2870ecd083613f87930a0619b431f86650c4607e43c08785041a102419b89b108520f2c1df86090a221154305846b1469083613f820d050e1d9c63887930a06199c322866f10c631f40bc815711ca16f41a483bd126211122dec78b0512140c336863f0cde218c33285e10cce07e421484030b7a11ac11387830162216a2dec82d144a1e2c0fc86a10f0229e423587830c0e15942de845502e1181e0b7860690b70dd446b42a3813e0a8c53c885b06a52ba60fc8acd811a317255bc079085d29e604f8914841b124c1068c7d04fe22843c9874f117229e41e78c870f261e2c4b6c4090a062adc336420d8926083428b827f0f26140c333882d12da1e2c5748acc92db1e4c2818667105a145c1c4878312da2b3637d82870ece06f444d4aa1811a2a82106c20d092709fc3c4420d83f2321413f87850f021e4c28186650cde199c336862310c6191431f8c8907421e2c15d84091362055c106842907960efc1a48455088a0ac42498acc99131e4c643c38913d9321613f873495f3098457c40d181a20872641c673028e082255ccab90431320623387b098ff210c4174c7d84fe31b638c889b086e31b2638cc710e6931ee041862e96632cc43ca4c7986e63052191c16908220b8432983230ae531de09c864098eb19ec4cc4c7388da202a606cc0d0df531ae38c86a308ba31aa638c939113531be23782b30f0531b622c878e98d725243c74a25811a2892634c169085d319e3a28b9f117531965cf88ac98c708cc2834c618146317e119821a96bb028c1198b5c98bb0cec4d746078c0e1e3a489c1611225316e03b842e98b3228c0044c57813a20ba62ac27f0f192d665ac871298a709fc38c4af981ce2be2556c735155a087a628c27f0f1d313e4068c05980a1154401416b82d616221dac3b506b1307e0eb88f6903f2ffc3bf40d981b200fc60f40d9814e) (ReplayFast.packedGroup 6 0x18240bfc22502fd32ee5638cb98f4a1ea429d87a2952b142c302ca99152a150454b4317862e0f5c24f8520862f080454f8057193a32e428e850b048e2a340cd8605062e220265cc3cd04fe32e45cacb950d8932e61e6820104fe32e458e888115322a5429e87a49973211c54b888115322ce629d87a4953f015c0418a69150618342fa85c103b200cc64e8181133d15b641c8201105a147429089c9151e142c17b856c8303088c53d818094d332744c8812480af09f402b4a0987ae0a7c4e4405789ea015c2808083193a0a3c06088f70a0619bc2bd8a7d14d205e45044a6988ca04824f7c3d71671015e2808083051e030402b89ef03b223ea4f7cc9d15f22a7a02bc4f504fe23dc28181c903be01d433786670cda15ec41c863f019a015c100c50d13dd015e1008839105a327453489c9151e148417b805694d308040418c9d07ae015c6308736840320e4423405780ae025c04482450b86183c31885c90ae2065411180b7040210345aa80570c1e15c40368249048e04cc0a08a69033229bc071806b004a00a40c34a6f8e221c1c2a0870a94d31d2c3a085410e89160653485090fa10f661ec8a6f067603c21e3c56f0b0216342d38583009a0f1c077807f01c132de0be80cc996b057c10f4cb39566087a658caf9043d32be6418566970f08bc5c34cad8f961c3a4dec9bd069d2426117803f1211284e22a8a129957096c2934ca982c6090a5b8cb710ef5329e09c89d8917b0a4445e81ae994b1bf412e87369947114c3844ca188a61d7264fcc9d0dee09743984c9d84b2095c37a4a299452201264dc38510a114960eb85249933148464bc4a3092a183a5b8c25716e1325614d8444992710dc15b4c91982a1c32647c2570b21134e01b84d294032cbc0a18087140131e61be8c78991b119c3a94a8784b225da257c75f169a1c2a197c32f095e2a1a645c75308de1c52551c4a1154532263d684670fbd2e0e5cf8b82826b07a409a4a29916e114c5144be197c21ff2643c38b073a07b405e4aef95de1b6263ec459142531ee2348714951725a4545829086eb0e041ba448b891604fc21d4c7184de149a630c16313410a86150835298bf2b1c2da43b386720eca5e9c72b0dda265c3b04a358e8610dc45446df82aa1b7a037c01d00dd124e0df84928b8b17145e9432386260c8a037c06f146928fe01b8a3e94a32b445284b3184622cc2210c1ff0841265e117835483eb09c40fa40238046265a343c0370d0d22b605188ac975b099c5d6478784561e1a60ec25b183902360468c5d83fe082a238c4710f71316e04980c8970f0e6c5c34987845e261a5c3c03f170d31564c7821e98332a0c38b4c1788ce1ff2605c23b04621b5a50fc1f9143d25ee049897b10b12fbe234871e97bf126c5614bdd95621c225d9c45d10012aae555821892f725ec0644bb1806a267a317c839163a18ba5d4cba9100d2eae5558744974301c40904b9b907221625c3c11f0146036a5bfc26b1321261e0b1898693df0f1428e42e785ce27ba5bec641026e091a5b3cab30e592d861c2872a96b324d40d743b18146087219dc3b1067603825a1c25b18152be657c816316c12be657c87129667140c3fb49818396260241ec093079e20f2598c25916cd2be60b0864095e71cdc37e8b9f062d20d604b883495df2e7c32d4ad598ca1bda566c5ab0b352a862a387c895072d643794a818bea17e42ce863f18b6033a525c92515a222a251ac00b009528860d188b6907b0a4441e80f082ff05fc0664a0f870a087a2cfc6c50b3e29f24cec1d7133a0322504c24304352646118821a91df119437644d384fe1e2426980bd0f1a1b6c593879489a709fc28b88ef162e02f413f87890db602642eb866f10c62fbc13f878d0f1202f42eb84d30db626441e786fb04c2055c63849918132177a477c4d3017a09fc1a4878d0db61e2404c89910df60f3c0a9815b12fe1e142cd863b0192033c217810706520c9414484be8baf140c3c944d389a6145c13f8b17017a09fc2eb878889a709fc3c6878909a60f3c37d89910691175e47786da89a709fc3c680bd0f121b6c04c85d709a61e4c31d89530bba21044ed8a090f15264628b8990941310bc5048325144127c614e878293db168c2c449919756226a477c09911de1e4a4c0c6291765039607280cc916720e4314862e906b00bc067462f90422e3410583c51505169613980408a4b055c5cd44d390422602151c1d511ed083614c82950f3620d436e40bd817a149440682a3013621dc3b2409b817a1e5c292880d05462f3c39787d50f521b340fc809b0d02218c13e817704f609cc3a5877f17fe0834388409b813602f4292880d0546203c3cb87fb1166134c1ea862f0e21134e3cb88b30e961f543d486cd11e61474290877f0a1614345e7872f13220bc417f8bff0e2227b42f985f90b5620845c6863f01e6134c045842b020a169407049ed84fa0a4413d81d90b1a15ac2d384d30bba15e407a89b181e6022c0704991966609f41d5498b8be620840bb47d984fa1f62459c1f9179e1cbc438c84d03a621c2317c0bd0136149440682a3072e0294459862e90330e5c1ac462f901e23cc4c543ab8c5e0a42151c0bd0ff61e5c04d880f0a4a20343f282a30eca0eac33d861d0d0217ec11983cd13221d2c14881d30e5e2bcc3f88b09066e20643dd499184e6))) (q (ReplayFast.packedGroup 6 0x129c1228b2714ba1fda122c53b0ec106062868180822f091408b42a1820e28f2122c02104fa14f43d286c50f9a1d8450f8225904e073e2fa867b0309015e3e08056835b317c2c441178a8214f44024021804209fc08b8872828b01d44c7411784e6051408b80210d3a1db43b4877504f609f427a850303570f34336863f085e199c41c866f0bf60a44100851d139601e42858b0e833f26041484145822e15041398144832b19bc33385fb1072061610089ef03032834148414580421a743bc876d0ed209f427a85030cce20e44f784f50a06199c41c8201141a23ea08bc8490043008418881170f9a05143e181810e02024c0ca41818f9a05143e18259048e1ab418881950106205c10f414584fe14f43ea41178042045c3e18a710c7618f441c886b0bde140a08bc27f0faa0b7c16e82d500ba016c02c8313061a15043e48117151a05142d7870101ba024c1ed80f10b5a15e430e867f05fd051612c89390c2d045e0eb849d09b6195432b883910d62e5c281411189e6274457840cb87720442044c1170056194420a843306dd015e3ce86b51101010e1eb82c28043010c1ed80930042091413f80cb030a06540e785f30216007c14881d5037e015c04482d88197010c1ed8093062e00840df8057004206fc0ea804307b6091413f8b9501120b6408381ce811306fc1ed80930d0216c407880f5020606ac2c485a30676238a021c0210b1e02240a28043093a2b7c13f82910be6172c06585f50b3a09ec13e81808197096406587108303091c0c781b1035e01bc0a08c54828b0f5c2518ac2825700cc14885f50b8205144cf80830301010e0108089052217cc41c86290be2188c021812b09422b7a095c839040209fc13e8663016e13fc19a89c70c6218cc14b85c307ae15b2021c089052217cc41c82010bf218fc13f827d00860f345aa856d0ad1010e13e827b04fe163c150802101120a442f988390c52080441685cb0bee17d42f88b950c0a160c124824701ba063c10184ed0256067c561851d062a128c2738829012e010c1a880190359067e15082470c0a13b40cf8007049216741a2806d00d6038c065c7070a7a1c32044c02103a606fc0ea81d70b1e09fc13e85b305b219d4340867b0c4615ec30e8089066e02dc27f89db06ce0d2c066809701950226112808885b308042c982c389461482112c6810cf619fc2bd861d0c7e29f45478b55085e15cc2c486370c2a103416c8a550a1a0ce4513832b012e0b0c56380cd044a217a18acb950112160c2b9820119310a8612c87110e1614ec38640898cfe2e541d985830ae6092431b80dd062a022464b86050766091c2c18b950cf61874340834705421302302c7fb0b8b20242a9880c8543025c15044c18cea0ecc12480dd04062e542c485830aca04ac2764347831e16e42bd84c10106025c02583468b6709f401081bf03aa075c2c7827f078a0f5c2c986810cf619f42bd85b9068b0f345ca85730ca616241eb83c5079a0ecc2c182470c1e325c0c7850b068a13060c780c9019e01bc0d9800f02921302276c6610a7a22da1a2c097068a32ec27685b309fa107a2c9c1d503ae18a454c8a971672260429d86c48b1f00842c781bf052223dc2f984e1107223f22c7c8fb00ae00822c5c4f31281160e3cf87a90a821e8a1d9c25914dd0d1e53d81b280af13d413e85030cde199c2bd882d107229f4100862900ae272c547852105ee260202bc1d503ae09fc1e683d70c0900860108057068e17cc1d981bf05210d1e049827f030a0d1a1d9c2f900410d1e1ed85ab01e203742d78b990e810be61ed809305f20c5e14885f3105a20e417fc98510b10be60e7801f07b6024c17f86810cf615ec2d8861d019e03d41a9807500160be42c142ff839e007c1ed809310b214844c286210af616c406780f500ea002c17f858280af015c0df829111ee17cc2708b9a839f25ec2738adc80af0f6c04984f504fa23ec02b850303b219bc33389cb0af616c447882f714fa2b242c1417f82fe2a0a010c27b04fa00820cac1850c762d52044c50d078a0eca010c02104fe02240bf8a83039e065436286cd0a761b020cac021011205fc5418145193a0654340867b0bf615ec30e82910192033c41a8a6d044608840be84c1126a162a0cac089004209fc0bf8a83039e0514100819505220c5c2f94195840206541a380c8832b08040bf8a83048a088c1108195068f166c18bc82d14da211c44083d70a3d0656100805f0b8e033c41a817d19721304423819511020f5c28e89851082164a16bc40d05b20caa0e7c14503b60a442f985f5105a20e42ce8201163a27bc523417f993a292c09240898042022408380c90b36256c41688390cda140c27189fb172d051651688370c1902260448021048a13d447d850303b2199433786670af620b441c8a7d0192033c41a8a6d00be088c110817d0982171c42381950b1d0226010805789ea23ec281866f0cce15ec416883914fa033c536820100ea04844f78a0c804309f454f827f00ae020c5348a83012e022412283170cea1a0433d85fb0af618741488a7d00be16242e3817f05ae0f5c0108ac7169e05142bd8a7d044a32dc2e2417f8af6073c547857b14fa16245a78097158e0224010805f0b8e05fc0a2c245028a04cc0ca850b09220d1a0e7ca7d0b1209140e78097079a0f141a28a951976) (q (ReplayFast.packedGroup 6 0x74c25f4011805e2b8c03781370a6e00bc139827b04fa026450f85dd12b60324059884114aa208433388270bea18fc2bc81f91336007413f80370a060a44163877b00ea16242b985a30c6e038420681ff085a2f543868261003a01d42b78611143e091c0c78011039d01be09b853703be1fda01acb03006a01ba09bc02f15c600bc50f88270bea177431f884112b617540fc827d04f609cc13f82030a0200843e886c9013204dc52a89a3052201d42b785730c2218dc206842d17aa085c4038bf50007076c00140118bba18fc420895b0baa026413f81db0021085e26881ce840700bc04c8021101600dc281866f0cce218c4168953088226f20efc02f038b07e41224117843e32a410d406f8d0a1032017c117005e01bc0e287610a6a23820e2c533005d06ae23486f280df01bc27985010a6e140c33786670af620b40d581c509e6140c333882d0cde15ec1af847311ee075c5248273016e316c06486f90de6020c63041c580de13cc28085030cde15ec333882d0356199431182730cc6100c29882bd04de091c5a98489038a04fc0d281f505d106ae29a8337051e03045398a3b016e0324385808304de0a7c10d412b816e162a037c12b016e14cc29b87f704e609ec13e877b1696096c12380dd031e064c3868b5314421c343e68c43170232ac17581f5091a1d1c4b281d70be6267c2e5806f0361064e0498c5b159a07fa0bfc533100904ae13f80210a6a2d04402402f822e00843b1802f004209cc3be80b709e61404060890b11ee19bc2bd8c5b01921c3c0418259042d00be0108763022e202c13f80210fa21b241af8c0304f602dc29d880712ea00bc387809318b60f3c2cd859d0b5620b42fa863d01ea0d4c4b28af507a61b92017c02104e61df413e827b0f4e1f4459882590e5a09240ed80dd0522267c09585f1005e237c2f082031715045e1398116826f1fe429e880a822f045c09b88db004214cc3b14137822e04dc15e405f8ef61dd4239871700421df434e876d04fe09ec13e84f50a06199433786670cda17ec2bd882d0c7e2bd44b282910e6609b40b1882b0007017c2e3858d0c6615ac2bf80cf14aa004420681931606000c01c4137822e0b6401081370fde1f9c12d827b04fa091c0c7817f0a661fb20bfc7c10d6a09fc14784f508e623ec281872303be2cfc332866f0cce19b40b1857b105a18fc10f8083002104de08b81ab04b614cc123828f018205fc1218bf1026e2df423988b682ff045c0d585331696037416c817f0586024c17c81ff0b5a1874435892b14750be604987c30d7209ec13e84f511f6140c0eb81df0cde199c2c6857b0b6220b42d38c5b019e03bc1ec800b078d0b0e12d8533048e063c17c817904fe09ec13e82c3058e13d447d850303ae077c332866f0cce19b42bd882d0c7e00440418cb0802316343198a55019e29b4206842d160612fc008834f09ce135217cc70711f6075c501417f82f22d2c06e87f70f9a09ec13e817f01260f3c0ff85ad0b56167430e85f30c76033c1a98af5034725cc5e4417f8f9a05e412d8247031e2d2c386817f16a6283c071896503ae020c45b8a070be617d40d182e91262172c2ce82eb036201bc06741ab85b2008436487d10ff209ec13e81ab168609644b281d70e1e17d42fc8093079e20f42ce863f01922a04214807f075e27b407041ab80421fe4060824901ba043c0d582f90e5a11d43dc84bd17650be65988ad10e1e1d240eb883c835713440d542d980420b6429b87ee85b3008429e853710160b645a181d711f50b660108537082a0304124810f09a214c41238489038a0c6c1ba853d1016008423841ff879e03c208bc021186a09fc08b88070ebe1de413d827d1682096c3fa828f018220140ff808317760a7e10f8b47048507fe3e486c103fd045e29d8021053e008461a82c3058e045c041809305b214d43b142d98042030429a880b0e1e096447d821799660a3c121872d042e074c52d42c78f9a1f0c27a857714e10b0e36284f50b3d045e0108c35022d0a7e29a877c822f09f413d8021022e0b0c0ffc4f503fe140c1e5829f11690b0e29a880a83ff09fc27a88fb0a0619bc333866d0af620b431f80cf14aa01d42c6856f0c661844206842d039f0b1c19541178a6a1fe2010c27f0042045c36687d50eca1ea459387fb03fe09dc4ff81fb104e09140e785c483ff09fc08b80210eca1dfc0ff880d04fe045c0108765164e1fec3d487d50d9a09f450f8827039e154c40441ff84fe2c9c3fd8099006e1ea43ea86cd136e091428183bd078a0f5c1ed81fd03fe19bc333871110c620b44a989bd00320a6c31788b3105220243a58479065e0974150cb5309ad091604c8574844b075c24e8ac283570a3c2af419588b21c920c0c10b054105a6083810b0b15045e08b802102d209ec13e84f50a0619bc4318a1f0eaa1a643a881ab0eb505a608b802104fa13d4281866f10c6287c3aa86990ea206542a0875e822f09cc010811704fa09ec16182250686030429d84a702d22c9c50f87c30f3e1ae441385f50cf606020b4c50d0a161d5434c87510eb60f340b4842f0c8618ec2fd8839030327bc0c04225822e09f412282d9164e287c3e1879f0d72089216cc2450042045c13d877b0eaa1d6c1e6851d0d0217ec4b2873105f22b52122c021022e0912161c761164e1fda122c0c10686) (ReplayFast.packedGroup 6 0x2b0c12285fb0af618fc0ea81cb103a09f42b9858906fa0e4c3298063109e1fac3da831f080a281422b87d9011e021420f850b032101160b4853b0e1500760b487470e1a202c00e84a10f4a1f3436281d704e60a4456185f307ba0f242e58839108e183c2e4827b04fa15cc022812e803b202c3a384a102d21c344028b8f07aa148433f863f003a1ffc262853101db100c427401d82d21d1c4058b8f0e1a12841ea85210d0209cc3bd8ac30396075436287cd04fa15bc308867f0c7e15ec0e480030182111c22b80ed016e2814066808f003903b63db88050fc21fb41bd80ed0a620dc4261810f087604fc12740ed880614bc215831d0656137c1758483096900c614885f50b3a17cc2e585f10bc2267c0648bb1006202140768589158e15945df81b4857b182c2868b36836319cc0d8427185820caa101c49d03ae080c4b2416982d214cc0b4872b0e8e09c43b089cd104e17d4619427180061f8464d8848840717cc56189570d6620841e883c109d2142c30581b18416021c657416984061d240b481b104e21cc439d87370d2a14ec3a28497042e17cc4108839105e20c442385a10a420254043829f829614341e88828842f09f413d8af512ba1a04431882f106202545e3420382d206c413882030ec6055c41888270bea259450e4203853e080c16382c4840703041be83730a76085c15e82c30be60ef4410868f0406020c58082b3105e3282163c0b709fe14ec10b82bd058617c42f985f7093a075c31188390b6e146c2738365080610944f542c58f821e743ac86b504890b0e10b82bd16f617ca15ec75f0f461f243608244842f2594148875f0f461f243608216853f000c3de86b10f3609143ab4271800609cc3bd81a304b21c8412388c310a506c60b486c50f9a1e943a3880b03621d84122c217052217cc4108839106220bc314814702aa021c2b38571166e143464b882907a22b0a10bc27d04f607542cc884303d9080e0048c93160106c600187e11092326c39541978a7a1d02097c1b1036a04bc0cb41ed9062051c41881551655073e17a844482d305a442441938006222a0b4c1690326073c0efc53d0e49073e00181a3038b14a40e2853d0ff21d6c3cf87c30d721d0424e803703f2075c5618291077a17c42f985f70bc2208441c85b7106220bc58e851b028e055404180870a1a1a3c2b388290fce193c17780b709b609ec113844b081d0716001828f0e7a1d5c59181f913160a420d1c259046208644bb8bd0832729740b44181946620ba0b4c72b02d2000c3fb815b0e8e202c3f0828f0182326c3b08241010e025413d827d03020a442f98821177106063e686c5039207542b581f9006e1e943628caf0baa17742f0895b044e2b94066416980061fdc0ad8747133a2e3a0adc7e1016202dc3f68379117d05660ad82c481431064050413787e20f9431540f992fa2d52078c41706e103be1c38bf280df2b3c3a5404b8a8e203a017c59b105a008604989e880231154400400b91b222ea001c02f001609fc010897500960f3c0498003066e0d7c13f80110f521f54366876503da0d34574897f135e0b240c086210be618ec0fd840510c616c424982908097004413f8873005e000c13f80210022203c5a580dd016e064a017c01104fe1c4400580030042203c01785230a8e2d04025871110e612345a58247090a039c0c7806f09ae1cbc25881db0e96053c45e402f800609fc008802f00972b8c3b2402f84fe0044010880f04de149c07c88728017004413f80ef0016004413f880d0042203c388826f0096000c279801104fe1c44281866d0c7e05a4010880f04de1ea43ea86cd026e149c1de83fb07d623dc4528429085e135c0df840500f20bb427d4003804209fc008880f01e2151c5a08975005e1d9404c827304f609f450f85d50bba209c4ad88410c7e17d400140f1802209fc01780ef8eca0714406406f8462017e5ab8bf0805f09fc0108011101e01bc4ba85490a8e2d0401783cf012609fc0108011101e1f54139827b04fa017c5a580dd034500be13f806f002200bc388827f00420044407854716821524291848d051e09cc02f8b53048e121426b818f09621d2c59d88bd0282053c5f882310e5d01be078800b8126004413f880d0042203c3ea86cd15ae09cc13d827d11f6140c3bf866f169615ec2d880dd18b6033c077806f03fe01d417e800b14ea307c1e340f1802209fc010880f005e148c025c711101a12343ea86cd15ae09cc13d827d0a061dfc3378b530b72091c242818f09ae0bac25884ab0e9620240eb8a89035e06c40ac804a805f004413f80f10eca0264010880f038a20344ba8547168200bc29383bd12fe17cc2cd863b124209cc13d8a1f0baa17744208002805f09fc01089750022203c2a38b410eca0264147802f0e220f3c4bf85f3052209cc59d825f0efd03c613f802101e225d4008880f0a8e2d042a487d504e609ec13e805f169632ac06e83bd01f21c4404981a380de16b42d5859d0c3a17cc31d80cf06a62bd44b481a281f3203c12d8247169603e41d641378e220fcc63840f1802209fc4068021101e0a3c0608ad704e6140c3bf866f1696096c65585b101ba0ef4037871101f2087c5dd8b57048501be04980f0805f0984138877f0e96075c521400384fe1f54366896505222bd40014011826e14cc008401d80ea))))) (q (q (q (ReplayFast.packedGroup 6 0x1d14544827b163a163431980630a36147424d80bf1519032e01a801d09ea14a40e284230a82035a01ac035003a13d4280828f021e1a5439b873b0196157c3a084d10a0623dc33786670cda15ec41c863f01e216640588be308060dc41bb837b0361032e2a0841506f21d141b880b10e761cdc34a84f50a062a24332866f0bc2218c13e827b0b12032c37a8b4d0e6207e42ba8831044e0254043812d0ac9032e281866710722c74544873b0e6e1a543b588f701962a32087c035003a13d4281866f0af6043c53e813106f611ac0cf41b186d619dc15b419f8f621e643d580308263007427a85030cde15ec53e8c2d0362115400e410f8a820de420a8371016204c427a85030cde15ec53e8c1f0f461f24087875e8263081427a85030cde17ec13e827b0cce20e42dc857b0cca178415a8a7d183e033406487a30f9212bc00680850b1215cc3b58ac70aca067c64b8227026204b402481b2842f13d42818667107219bc2fd81c5042e1a5439b873b12ba1d0210bc4f50a0619bc2bd81c50d2a1cec39f80b701e1071627a850304fa199c41c86650c4609ec15a81c509ea140c336863f0cde15ec332862314e229f40188297053220543ce41c58f3e1ae43f380b7018506c63f987a10f8a00c20aac1b102aa2cba061c0c3061e0c441b4412f852e0a641b3410f8a0623ec33781d50396218c13e81ec81af140c332866f0cce188c2fd883904f60a440eb81d504fa1b043d187c901ae1faa078c0cd11f601d413d827d0241035e05b80c38b1a15cc31980630a3a146c64b80bf867a0e9c1b2406389ce143419a8364806b000c3f1801d00061cf43cd86b10f7a00c43ed8541120100c627a88fb0a0607540618666803b00d42998849003e00d405f801d051e03040188715047a2c4439180b7048a02446204031803e00743498c8e803f212403180f101ae00d429d853d0062007c0488095010e1c3c37e868d0e021c2c24b81f9042e17cc410883904122c742d0829f0a4100c6383809103021f9a00fc1f9003e00c43f740f1817e00d400e8b9f01e20e4c1df853b006903c600e80350a7614f40788b9f0bfa00240128061059d03c605f806301ae00745cf80f11109007e122882f003e02dc41387eb0f821e744d340f18106060432840d7909200d40608529017e14f41be853b00c600740d38c7901e2043c06b8b01025e0acc5d440d786fa1a3c1ad887f060a035a097c0c101062c04159812f19460f540adc82f104e2afa097c70b0d821f2441783d504f609f42ee88270af217d407a8ba10521043e294803500c602fc1be853b0a7a007463c80f1021e201c38787b9012220bc2ee895b0c7e2fea087c10f02b60244097415b83f200dc41785d50bba209c2f0895b0c7e17d44ac8bfb0f561e6410b410f8e1602441ea8acb105d03c64ba879f0f861ae43fa821f0e0d032e5ad8bb480c721240788035017e007456887630196319437b808f006a14f43ad875904fa09ec05b8755006a14ec3af8193092e0f54031852106521a0425f8b5e81e3007407886cb032e1d8a078c849006a02fc00e81a715a21a643aa875101961d6463286f70a7a1d6c50283d50b3616742d588390bea18f413e80f50a420a44409807104f62d6c09040cb95a20df429d853d01961a3c1ad830518ca21fc06bc3ff082e035c1db8ad3049e113c0cc831a81972b440608c65015502fe05f808300061c8401a801d0182032c4d687031092000c48640cb80061d5c11888b0817f000c3f1801d006a000c39080bf105e209c33d85f50f361ac43de80cb12ba14ec3ef40cb8a7a1f6a05fc0030eae2b444244035803a07143b0803501221c343638c15109100d605f801d038a00d43f681810ec100d63b0884917ca1c34048825f00061f8429b87f70a6a2014060827b04fa00d45fc819d086a092c08780cb06e2056c1bb403584be0d7c3e686c50a52030429382c1074a105c1dd882f021e1774078895b0c7e0dec06780350f6d07160e2801c858312c421e415b86f60ada05fc80b02b61fdc00e81c50ec209cc3bd80bf003a09cc3bd87a50f9a1b1c362882f0bba209c2bc85f50cf60a442cc8071119232420adc01d000607143b082730ef6056c05f8245946220ba05fc091017d08962878aa5107d087e048882f04fa209c2fa867b03bf0a443b58b5b176a28320e2c27316e1065e1398c8f0ef50646048882e82d323cc421883e808b03244da884e803b007439580450a661cb2022c169003a1bcc389872b008a127454585f3107214841ea81de808b2aec395401d803a14cc00e81690e8e1c3461180450a4a1d82022c9650bea16740eb80450fda281413980830ef6096c10f8141093224d445e404580061f8406084670f6e309446a4031816e264a00ec169003a01140188191032e1d240e285250ec5071600187e30462239c607419787aa089439d87370d2a065c39881f90122082c5c688270be626320cbc3d5044a000c39e823111ce1ce40c9c49716c9064600187030e1e1bf434687010dea080c37b823111ce04be23386fe806314a40978975032e07141188191093a075c14885f3107214845cb88e70a7a1ec43cf87c30d722c443f380b704f609f401841918a52064a097c53d0e0d011600e8a1d003a011429d8744808b007452e804507aa14a4001853b09421f7c36087a30f92148433a86810cfe) (q (ReplayFast.packedGroup 6 0x20c1b5821c81b305e41ad878f00621fcc28b833d01b21ba413f8803006a095c1b840d987220362084c667107219bc2fd81de80630d6c3c7807d0ffe1f143d086bd032e08543ee83390e8604241218179006104260cb82150fba0ce43a1835b0f1e08bc39381d3021108560cb835b0f1e01f43ff84f50f8a1e8435e8003079a19a428186e90a1614343378667139608bc2fd88390e4e09f4306852105ee08541484339867a095c1ad878f00fa1ffc19c86e9022e043c1a2870886730cf419d8ac4832f01f43ff835b0f1e1f143d086bd0212065c3a181d30061065e0cb833c842b0734440419784ae0ce209cc3cd139d042603e87ff06b623ec3c7407d86b61e3c13f880302120cf41ad878f00fa1f7400186e9046604e410d825704fe200c29e87f30d7e065c4008b5d0e122c841a3413986b61e3c03e87dd00061ba435f833d046604e410c82570e861afc1ad878f067a09fc401807d0fba000c3748197100214f43f98b5d0e120f3c29d87fd16420eca09cc2150271065e119825b17e204e640b824680fb0d6c3c7827f100614cc400813906b61e3c13f8803032e01f438483d5075901f619e86bf00fa21420cbc35b0f1e09fc40183ad032e12841ad878f067a122c29086810cf617ec2d88647048e093c12c80dd0e121abc0798291010606a464a835c832f1d0c19e82570916091a09cc801077a0d6c3c7850104fe200c1d787e90d7e002409c83b90106029c3748317140a16742fa8a9d032e1d0a1dcc35b0f1e09fc401833d043a26841198743062e0ede25081d315850ece24e835b15861e3a1d7c35b0f1e09fc401853b0bc629821d6c53d0fe50ea629987fe874b14cc400431f8ffe09fc18f43778f1e09fc2998802867b0d6c19e4375976e200a1adc35b045a1ffc114830286e31afc2c8436f88ca1ffa1adc35b06de200c12882870eed0dbe1b7853f0ffd0dbe408835b04a21ddc13388010a1e099438485550ffe13d41b783d5137d0dbe2ac87f286d7058c250874286cf0c0c3ff435b994e08621a6c7f30aae14f41a643518f8e1fa21a6cc5110050d2647387b2868f0f5420d43458152028c3ee80030dd10cf63c782730eed0cee0b089d88673285c4ec43358a961524098432f84fe0074401432b98121dda194c02306d10c7e29d88028637200c3938b45062f140400e86e8862b1344408431381221932182c8390a122db40ac87d285ff056459742fd88d2031a17cc08718b9068e61081a285eb00fc0c442f387521822178c0c70f25010e31480430402182a177c0b701322182176c0370a290b661ea8b2885af0b5c2aa87df05b208e447342d98a96201c29f8809072e0a3c54d89fd0e160f5444280a70ebe2e940fc894285af2f3c164c5550fbd02ee11381070175077e13e81de858f304c1ad42c588ca2032161c01516550b06104821103f602443b382610df50a7e2a48533020909c61ed85190cfe024c4208352838b0244502418d8282055c457818c834720cc3b341318a6602f2082c4d30f2d00be01781c48003000437d40c7818e2c54082874f0692226c12b8938820b2c541438767018e1e4429d8b1702623032077c3cd08122332070c2590df5031e1388afd0f2214ec0708735162a2c5c54d829f0df609640d18789018e1e2c0778925113503be29d81050e321164237878f01de1e0a0d1c259068602a44bb81a30a0a1c6422c835917d61e3a14fc8ff0cfe18fc08286db00020f543c488690f162d442f1871908b231bc3c742718e6a2c5458b874f036307e44a3417b908605da082c073036103863b382871629031e54d8b1f162901ce03988770f1101fe0bd822680e72c243c1807308ce2bf2039c783053a1e3403f88b90f2a0f34631838b0f160cdc1a5861d0cf601cc24b8b0c80ff30fc05e4073928a2e4c28d85210a1e0f543b38b5d0df5013628584910a3100061ed80930f0a1e0412586250b3618ec217884f053e188430e85b10cf607fc07a88f513320804290851d020a01cc17984e109ce142c30785c30b0a16a4309863101c21034000807f009a031c1b3849d04e10a7e04983db06a6092c51d84e30042199c2eb863b109e100c2cd809314ae1e2c1b8838713e1092e41688390a3d087e2048368842f007437641c5812628120d9c27f0fca000c37841b1817a00dc3a7419f8c522cda098c0370f2e134454d8afd133202f434086db025f218c0c8412d8cda18fc214810b14e219bc2bd8a7d0b1a18cc217866710721994311840d09e6148428e82f10a16220405b812e821f0f5408789c1052206fc09686650cde199c33686230af620e431f8a7d0ed6148428e884f085e29c417884e70a16042c03c88810b1a0a5c3198c1a825b04b40d3810f052206fc1ea89c10a06242c27088ab13561a0433f8311021615ec31f8a7d085e01e426c81210b1a15bc23b86330c220b5a096c919021e0a4409681d5153a06fc1ea89c10a2e199c33688390c7e1dac2908629109e128c0858035153104b60878291037e0f5434a87370e762464333866d107218fc3b585210a3a213c21782f10a16042c5de410f8be617d441c886b1156140a078c27f125e1d1a06bc179006a2d9a065c027184d02fe0a784a1153a17cc322844480c710c429840119432004201ac0350196007427a873f0a06199c41c86650c4602dc39d86950a52085c13e84230a82) (ReplayFast.packedGroup 6 0x17ec1ac83f701f60fa407b80ff0c5609cc126876e81ff2a7434b40d78d3607e42ba8025004e020c06a80cb00ca018406b812901b708d406cc46d0d25035e27a8503004a009c04180d5019619b431f86671072001c33085010d4e1ab400d811d113608fc47d817912220d6436583bd156e1662059c0a7045e032a057c5370c9102ae13f853d0c910206033800704c2219c1238b53090a0d5c315403d8d4e006c14685eb0bd2159c2d1808701660202018c03d00621fcc055878f062a15643fe4043811a010a055c197015600c42a087f281571ff418a803d807a1ffa04fc03711d900f61a680318416035c3fe836f00621d7401e8801015604c4374403d813e0ef406b87fd007a1ddc28780ab0dd211943ff80af072e0e7c1c587dd06a21eca057c0310eba035c3fe809f077a00f43bb88f308ca1ffc340886303f605dc3a18833028205a4041851701561ba421186bf015e08ec01f8b85179e036c0f28bc307f900f606b80ab0dd2027c1de87fd007a1d0c24e85210cf621ac05780d9168a1ffa01ec03d01ae1ff428b809f077a125c4088467043a1eca01ec0ab0dd2056c07f81eb04a61afc0dc8199007a19e20adc517013e035c2118307156221fc25940ab8156092c3ee809f01ae108c3c781df0ffe157c101815a83bf027c1de80d70ffa00c43ae87c50f421af4280827f065e085440185f30a66208441c88010a42280424d848f0a3a143430540ab84961f7404f83bd00621d7415b8091012a021c0ef870910020fdc1f480ab05d21ffc23c853f100614244f386750cfe18fc401809f077a035c3fe80310eba00dc3e287a10d7a10bc2148321080e20a40fe8340856f00c43ae864d013e0ef4018875d0ffe152c29f8801100631fc4f3424b813e0ef4018875d006e000c04c8b270bbe1e3c40085030a961ffa0efc0310eba024404c81de8417035c530420380620c4c3ae41df8fba056e1fc8708815700c43ae809f077a035c3fe80370ee6140c3848667107223cc125409f81ae29840ef8801013e1ba4018875d02b61ffc101853f100602ac06b87fd164e2f6c3ee8509046e125c28d83490cfe18fc2048b028407035c3fe81df100200c43ae815b013e1ba43e287a10d7a1e3c1978203042a1d0c2f988211072280458e8b3709d2143c105877701222f720efc15b0ffe152c1bb409f82b61ffc055809f10321f7204fc0310eba056c3ff809f100204c601b84230261027e018875d03f20f3404f815b0ffe187c384831f12860a1c3bb825503bd092e2908777093a302204fc0310eba035c3fe87c50f421af43c7824b10020f34574861f0e12176404f8185104e20c415b85f31072110c4e442b781ae1ff4018875d0f8a1e8435e8af504fa09ec2b58273195e0caa0c2c5f50cf609f40c2424b80621d7401b8423017a056c1d44225879a23ca10ec8010ffe00c43ae878f04fe14843408863106200c421c831a83bf00c43ae815708721d0c5e2872682d709dc13a816b11e5006604f89bd00320842021ccaf008502ae055815b0ffd05360ac860a815f1ecc06b8c16815702ac3ee81df043a0e7c057803f0cd63132057c7dd00621d7401b8423026220041e68083015e1ddc0fd88f30d02218c11240af8e4e00c43ae8037084604c440087dd079a020c06b87fd015e2ac43a1849d029a27cc29040af806202ba112c03104161d7210ec0310eba00dc211813110020f34041821d09d2139c4d7421d879a1ecc06b87fd064a092c31d842708060adc58d8bcd0fd1077e05587dd0dd200c4001878f0a962004593875c8263152c09840ab83be1ffc0558777043a1e3c13f8803074a020c018875d044a029438483d502d1089606b87fd00621d7452c8316843b077c3ff80ab0eee020c06b87fd00621d742a582251001085606b87fd12d20cba0efc0310eba02ac3bb81fb010615d2055c0310eba02ac3a1821d1002035c3fe849d03be1ba404187c50f421af410a882f04061ffc413878f0cf6251418fc53f1005087605581df0106035c3fe87430dd208741b74303806e307a10ec0310eba14042a5878f09ca0cba0efc0ab0e86020c06b87fd00621d740528709042a1ffc10e81df1001087663f82d883bf00c43ae81f9084600dc29981df01350856018864d0eb9077e3a180310eba1c2406b87fd0a96200416c8a5f0d0102ae06b80ab1895056e06b8c4881572ac438480310eba00dc055833510020f5404180d70ffa00c40ad875c81af00c43ae81f901ae1e3c2a785431002200c4a38743050e1ddc0ef8bdc833f05540cf41df81ae1e3c2aa854f0a861ffc1ba880081af035c18f413f824228042b5400f841607f410880370192033c47b810700ea003c61440d980621d7401b850281af00c43ae803704fe233c401853504fa200406b82910d7a1e843e280310eba200413980d90e1103fe0ae89d881b30f5401b8a3f0a0619bc333866d10c616c441c863f0ed6124a06bc2730eee00c43ae87c50f421af460489cd108609ec0fc84a112262d241e8889c806300c4400833d04b6091c09f89d880fb039c07f403181ae036438480310fe601f43ff81df170e30c20efc07d06cd035e19e80d90e1209641ad878f068a01f428b86e900061f744288977022e090c06b819784fe200a06cc07d0ffe0c0c1ad878f00fa1ffc06c87dd00060f6c374822f1232199c41c824b0a42))) (q (ReplayFast.packedGroup 6 0x24432487bf0d160e4406a806300c20204172805300aa006434d800703f213d4281866f10c623ec0e4827f0c9208240a084890902130c0dd80f68103003400c869b03f20154003864b0aea020c27a850304fe1924030806700ca19bc4318c570f7e024434583910102104c31583ed06b100f61c880a50079015635184f500321a6c281866f10c607e40068025000e009c2ba8083017a192c09180550166196202ac0af0d46001c00680190d3607e42ba80bd0c960954091808300ce019403083ef01fa040407380cb00aa0b940d28ad88197006434d8007001a07e42ba80830d4602f432580af04aa048c1f780fd01ce019407c819d15b1030e1c8803c817b020c033806500c20094013809d01221efc3458391024d02ce50f80db0d1502be0068007113209cc14386a30a8a192201ec025004e248a00cc00701ae0064139889880330184033806500321efc006803d0d160e440538025004e035408f8081000e02cc34984f501ae140c33785fb153a22a407d824d015e0f8c1f6862a815f0184033806500321efc01e868b014e21bc006408180ca254201ec4f501ae140c33388390cde15ec3328623007a1adc030806700ca00643df800d08461404353801b016e09cc3b780810d9602bc12b827d0d2e09ec15a827f018502be280800d00c2019c03280190f7e035c27a85030cde15ec01e86b7016e1994139876f01021b2c06086671072188c14784230d4e006c47d80c9019a09f40df808300ea09fc08b80c30d2d0206060828f00ce0194003825b01020b9c12381a516f2045a01ec06100ce019400c87bf001a0de41b94019800e032c44d827f00321b2c00380af0019006600380cb1136000c34584f50a0600340128027003200f43258a77023e034c11788dc807b003427a850300321aac1ed895e8033000c345802b004a1a9c356801b000e0e6c00c864b02120f6c36189cb06620b2a00cc68b004a001c0138a771275003601e800701d219643308019079e13d428085030cda18fc4368403085e003401289bb05360c7401582cd074100f600380e90cb2198400c83cf09ea00ac0138503114a19b435b863f17b1006600380e90cb200f432580d90252198405e86cb079a13d42818667105a289441c866f10c607e435386ad0036006433489cb0402148410480430a160bdc0a088a90c1604b40a1869281b3001c33080e90cb202f436583cd09ea1a9c356801b1136140c33786670cda17ec41c863f04f609f406c86690402148428582f705222adc44040d989ea001c33080e90cb2140c1e689ca817b036401e84f5017a14d44f240d9800e192c01e80d9025104c62378692825304740128007004e1a6c456822b01a5036627a81f90a0619bc431894b025200f406c812d80520094453412989ea140c33788630d2e04a40418ae08253001c325803d023a009401380db81b6034a07cc0f90217040407e805101ce18aa07dc06700ca01840038a9d04e622a412b876e81f30fa41fb862a81d300f4006839501d100f6003866109ea140c07d8659007a1adc336863f0056009c08580f90d95042e003865b01f6196400186a30a9e279207dc03d0d6e00341bd80e988d61aaa06bc6a30197036401480250452062c0f989e4812f02dc27a8227038205b4011403d800e196c27a80070cc2140c33285e10c461a0c01e8649188e275426289e4807b02dc204821f06ca13ac2738227157a113425b89d50d7d003600684f5000e032c32d85030cde15ec01e86b700562c0201ec0831409003600683730d6d003606b84f5000e032c32d85030cda18fc337857b0cc2019c0328061016e025c3df800d10d203240668429085e101403b806700ca0184139827b0ede04b43658aed010203a2006c0070196196c05b80d709ea140c336863f0cce20e4337857b10c619942f086610d4603ec34d81f9044e070407f8649025200c40b781c50a721b2c479803d067e00340858428801b1a9c00d828d0bd60324066800d0acd00f605b85e103f2089c0b781c10c460d942058405007a025448a4129800e1984065865b01ae1a8c07d869b01fe192427a85030cca178405b81f9044e0704030806700ca025c3df835f0cda18fc31186a7003604a426286c30262139c1b2840b080a14e4365850b18d104c6003866101ae03fc324835f00c2019c03280970f7e13d42818129098a1b0c33388390a720774365412980ca14c41da841c81ff13d44b640fb800e035c27a85030cda18fc33388390cc203fc07d88690d9d03fe003825104ce099444c86cb1352192a07dc06100ce019404b87bf000e13d428186671072198429c86cb01f6192c1ac83f707d218ac21a8031043608a4230869281f7019c032806101d626a45f6876e812f001c065865b016e035c27a85030cda18fc333882d0cca188c2f086610006276c33183370d4610242058649012e14e43654097800e192400186a310721ab400d8937044e07042a186c3122e17b404b86a70d5a006c142850f0359035e00386610196196c27a850306e61adc06b8083077a199431183590cb2000c1e686630d461b2c20485390c9103a603280070c9603a40488b4b0d35035e337857b1409032e06580d681ef1b0c60f869681af00ac012846b05561aaa065c4f500ce01940308025000e009c06b80a70166032c06a86930456140c44d81290cde) (q (ReplayFast.packedGroup 6 0x27c37d83f9129a19bc43185010aea08440fd876712de055c39a409f929a04bc3374015806e006404f85030cde19b4431857b0c7e29f4538801504fe1c443d48091001d005600c809f006e140c336863f14e219bc2bd8a7d0bf601ec00a880f0f4e03e414188f7037e035c4b340f980f60054407827901ef1f2c3be4015813e000c280827f0fca0fe400a8b0b0e95005604f800304fe1f941fc87a9003200dc281866d0c7e29c4337857b14fa0c0c00a88090efe098429382bf094a0a8206bc03711ee0754281866d0c7e29c4337857b14fa218c007809519062caa04fc0370136284a03dc037013601ec04f80d70de203dc36a827915dd03de01b88f70dc21a2436e80190a06270433383c107a220e4141898081af00dc2818667107219bc431866500f6035c14c87a905da1da434f803b0e6d035e04f827f0032027c01b85030cda18fc538866f0af629f443188f7037e035c07b81d503d903de04f881f00f5035e13e809f806e026c03d87970f0a00643c086db129a199c41c85090d4219bc431819f05f227044a283c105f6068c423814c80f700dc2818037013600643378667107201ec38888630dfa006436887010d1a0be4182407b8ee6266437840198746065404f87f700f614a400c86a8813f30ec03d80190a861e3203dc7fb00f60a1c3ba407b8cc202ac094809f00321e34129866101ae03dc0ae81eb03360c2403d80190f1a027c12981eb046e0a4a07bc09f01d6049c04f80190f1a09a407b875b04522ae207bc0f7006e03e4412867b10d62ccc00c82870d5103e607b80190f1a125c3fa8543050e1fea00cc11f0fea03e400c8135179e1b9a00cc1370eb603dc3ed813b02c61c1c00c868110c6315a0b1c17311f104ee07b811f185d04de09b811f91f204d4373809f01ee047c3ad816302762b144c389090fee1f6c38387b109ea0f6c4eb411f823e04d43738037051e14ec04d417393a6027a09ac135023d027e04f875b001204ec03287f682b708a41328976826f1fd409d80f8813f1d040ad8137013e1fda09bc4d1026d056e0fc80f70e821fd424e815b0dce30ec3fb8177104e19ec4a287fb08d2007429f878c82b71fd407c815b14221c920adc23b0fea141c1cf8c80813f07e404f817680fb0b8c1f4807c828f08cc4bc413b8cc202ac0a3872502761b9c4688c44828f117409bca9b14ba04da09dc3a308a604ec3fd814384fe2a6a09dc3a30a0214fc3c68131032904de13f87fa826b140413f87fb026305e400e412d817a2c02094c4550fed049e51b870681ef03dc08fc7f70217115401540fb992a255207cc4650fed03de4ba827f08fd03a658880db82f2140411b823b0f221bac13f801d101103665a3894e81af07ac0db406b88aa2f82033c8bb100a019622a80aa80c71d14030c9390011014e16b86ea800f001c62c403d800e04d201dc007182900ae00380d68053001c01d4027800e07c2012c00703d1006e003806a80330f6c2904015806e0a8c0fd80370a0619bc4318209028e15d413b8275058500363a28269045a2eac10c40098012001e01480db01b2001c006845b0c69003600d8015007a018406d8019038600340158025073e0b4200dc0070036009c31a401b800e036c006801b046e152c32f865b00c6192400c803d0cc2019c032806100a6239c32880ef0f7d006e06d801902f2001c00d402981b600640bc800700ce00ac0148081090e133c031801a81b7001c3208469001a001c45d89830a7609fc324400d801a1b1a06cc0190d8500c6528803081af252401840d5920600c2065c1750061030e0b98030817b0acc01840b3899200c2057c4cb006102ae21b80308113111c09d408188a200c203fc447102101562628030808710d40184035888e0ae2013c4670d8600640984015800e005401a8693004e006e44d80430d160034363823b000e226c13f86490d86019c0308029004a1a9c356801b10ea062c0c485330cb207dc0a081630d961a6c42d81848087001c006827f003a1922013c007007a198400a800d0d8e0184015802500861adc02a86ab059e0e4c1cf86590cb6018c36780ef004d018e006853f0d8d015600686c7002a0b9429f86c300ce00ac01484cf08b6114435f4043807a005402980430d55014e00686c700c200ac0128387059d010e00a84670d8500f600686c7007a155c351403d800e003405586c6806b005423486c2804f152c3654015801a1b1c00384d100321a4c23786ab065a00541cf83930cb6196400189828033001c00c8027113609fc3674027801a14ec3634019801a1b1c0148025046e224a00ac02b004a0b42006c4f5000e003400c869b03f2140c337866710c620e4057805500a600f409b8575041209fc04180150c92009c031853703f21a5c426806700ca018435386ad00361b2c01a80430d16030c3df406384ba042a013c00700321a6c27a850300aa003433285e10cde218c029827f0c9207e41048141051e14040338029004a009c08f88fb0cb609040e48089030602dc03f8692807b10d401880190d3607e42ba84f50a0619bc43182090282020c02980eb00aa0a3c0068501000e23ec0e4803d0cb2287c4f1845f0d5500f60148025007a21ec120838d03061aac231869280a7015427a80190d36140c337886303f20034033806500c2009400380270c9615d413f8c570106) (ReplayFast.packedGroup 6 0x49c0ba83d5005a19ec31e8521102607aa016c59d0bca0324066808f005a2b1c1c1406f81a21bc401787e50bc61fc405b823111ce017c2f985f5107216740648083110a05741ea891a80bf203c02f8231189d017e037879700be21ca037c22904ce2dd202dc06f04ae09643a5805b0e2101be01787e500de1c445ab885080df203406886f10f2e2b5c281866f0af605e43d486cd00b6042447b827d04f61d2c0908145022d016e4068ad7119e203456b829104fa09ec0ea88eb0d9a04bc3d486290ed607ac5da8a98805f081c14e87bb01a21bc4001802f101a01bc02d880e80df081c14e87bb005e203448c86671072034437880030f2e08a40de871101260f6c47a88f10efe1284037402f81a21bc400187970452152c5bb8a39101e1c4401787f0840f03443788003040e199c105880f14460852105c20b0c3a19ec1038667043a1c4410f80d10de2000c3cb88950efe24644068aaf15a20b643a5421f81a21bc400187970306058c1628808843b03443788003043a1e5a105c2070cce034437880030f2e082c0498711043b2ddc10ac80d15ae140a105c20b101e034437880030f2e0d3c1a984e307b61c445bb85031019082e06886f100061e5c0de871101260d4c1e78896840f03443788003105a081c388809306a60f6c1e78897101d081e06886f100061e5c0dec26504522dd2068c1bd0f7603444068455040e030c3244207845e2d5c17a41bd81a211ac40640d1845e23443dd8b57037a1d2c2338809120e034428341bd91a208bc0de417382e6141a101c3d5128506f63dd81bd040e1dfc5ae87110406082a0dec1bd0f75081e2a3880f0942143c28d867b040e082e43b87e4840f128414e82070282223a103c20307621c42101c1bd053a05d42a383cf101e1284290867b0c3a141c1a5838b12c5080613389a483ef0a9430080fa83e309fc0ed81d7003a1d2a00fc01f0579053600f814c827f007c09f4109803e04220b5c01f02d5003e00f800e83db007c2b141eb803e325a0f4c01f0b29079600f86de8243007c09041df803e1f620e2c01f16d9070e00f8b2a8383007c2cc41b9803e22020dbc01f07bd06b600f85c2826b007c307412f803e15ca093c01f0b11047e00f856e81f7007c30540f9803e15aa032c9270fc101762a5829e80b3016463680a300b2015c44d826b124a01943c9405b88ca29aa02cc0a300ae028c001865b00062e7c13986d880af1b540018734803f06e428081b70fa2015c3de80f9079a2a4431d8839138a007c02b87bd036e1f44097811f0dc1007e00f875500ae1ef411682330359015e02c805d00ae1f0402d86e080af015c08587cd003e1d5405383971109017608587cd003e1d5402e85e30e3d017602b812680b3015c3d584670f92042c3e6853b09f21f5202bc10b0f9a007c3aa805716121b8202bc0590f82015c02dc10b0f9a0c44187813480b3030408587cd0726007c3aa881b0e3e116408580fb0f99015e08587cd0726007c3aa81c1036e1f4416f82dd05aa017402d805910361c7c27f805703861e1413f87d50a761f240ed88790e0202a434783e909fa06920e1c10b0f9a007c3aa822d147107060e087d503161f2423280f8838306dc07c84ef0c36160207cc7cd02c604ec07c41bb817a0aba0dcc10b0f9906de08587cd00f62a820d6c78500061b820d2c043058d068e27b821e833f0e4c40d40158a9e00520cec4230ab5066e211855c832f108c2af419588460c6200cc3810031062e2a08018830b0fbc00c41838ab200620bac553003105ce1ce801882c7155c00c415d871e0062091c123003104ee29e8018826f154400c40158a6a153400a412788de1eaa07dc0bd16a1007e28080fb024e007c3e441298732006200fcbef003e1f44299854b0a92005200fc1790a02145c094823b046e1b843c2827f003e1f52094c03702521b8409b812f0f7904de188830f16221f0409ac135016e0da209ac50101f60064311863914e104be28080fb0032145c00183cd0f0a2a4429f86390faa1a0c2c04129806e047e08f8506824f155429d8014823f0c44187830d072e0e2c1ce87bd0f8200641e683370c4d03ee3e6853d0aae03e63ea827f0f09035e53885e707a22cd204dc2f905fd005606b801504fe301a00ac01501ae09fc40684570f7600dc04d81b308a620242a3880f11ce047c248849f0942005406b827f003200dc04d86f10d9a08143ea823d02f203ec2f9829104fa06fc13981210ef601c407c87110122232448e882e823f005406b827f101a114c4048547101e006422c811f05222b0c4ab85f307a2142c07dc821107203ea08fc01501ae09fc3d486cd0faa006408f88270cf61664290882503aa0f543bd8c010e95047e06b827f139a1d2c06b8037013609fc378882f01221c4400a80d704fe09cc5ff877a820b0f5404889f481f700dc04d80d704fe1bc417c87a90d9a1f5400c82ff057903e625088a281af005404fc793018e01ee00484530155005601b809b002a1b6c3cb894d0cde218c03d8795013e1bec06b820916d200dc04d80150db61e5c4a6866f10c6035c104807b0f2a041404f86fb07f214040ab88230e69035e06b808300f600543ca8105006e026c36d8797013e1bec4a686670c8a19bc4318501040e0b042ae886709a2123407d8a8481af01ec00a8795020a00dc04d86db0f2e)))) (q (q (ReplayFast.packedGroup 6 0x1e540ca87190462064c37d80a916fd064e47387830326031a030c25700c106560a882fc831b064c3c1415b80e61b6a0a8c263045a285c004411f8256047a094c3cd0a31047e28081510eca09fc446811f0ea60e1c3ac83930eae056c36b812902a21d9413f874f0a122ad424b85550ebd056e3a9839f023d05460a886d70a761d7c08f839f1919054629f85010e9e000c0988757023e0e4c645414d84a6015a0a2c3d5085504ae30385550a761d3c13f8764823f047c3a7827f0eca14ec3af812b18f504ce1ea8ac2825714040988c0b0a0d047e2aa85070ebe08dc63d4117904e19ec4124113885e0e9c216406f962e09fc5a0853b00dd04462f08623022e089a084c50d078226fa02bc057146903fe22c802a81f7218c2fd8af504f609f40f440b3816614c2078c2f3036d039602a853081c3142c28680fa81a70dec069405788aa015a069c0bd01aa044c1b640578e8e039406080f10e92034c3a28109040a03fc29f873500ae038439e871302221bd4054812b15521ce43bd8393193e01f422c81a4822303943a380ff0a7e1cd4070871301a61d1408f80f10e920f544b48b6f0be503fe07880d30e8a04243a3811f033a044454988a9124a03fa088c111023e03c43a483d502121d1c069819d045a1d2c3a2867f0c7e25cc434814d0e71044608f80f10e920f54069874b0a1207743a241098e62042407280f10e92034c3a2811f0e6e1a5439a819d03e2007414885f3104220e45008b1d003e0f445ef41098e8e042411b811082131cc408480f10e921d1c072811f028a1cf4099814d94721cfa089c1130329042606981090e890516473874682670bbc58c412b81ca038423a871281e3145c078411f8e8e058c3a3873504fe04ec3a540e58daa0394088c71301a611a43a2410988ce1ce207fc4690e2503c63a3874901e22c92069c0d30e8d03963a3823b01ca0c0439c40e58e8e119c069874481c309fc098874a81a714ec2aa8c850e950346395822906a9032624f814c81732a9c112409788ca01aa045c887108a1eda040c183100901fe1ea852080c7022c0ac85e6805f01fc021402383aa072c07c40178812008c0958287005e09fc0688081002e13d428181110b1619bc03180b1044616ec3ca870f0dde1e1c08e80c9014608ac559814101a60724200872c80470344017846b002e0a2c143827f0812025c01180e1017202dc4a680630cca188c0d140e1810203844bc870281c3054458940b98dc61b6454386d08047102413f82870516005c017846b01a2025c27a85030cca19bc33686830af618fc5b5802308da02e2031c4f50812140c332868316d6188c08b835f178219b431f866710721784284846b08520f441e0806306c216d2031c227089a0ac430180630359008e3118409016e03940118368812f13d43ca877d0e1e1f8c543815b04561cb428186ef0cca19bc33680b70bc2188c2bd863f01ca0da408b809681a300bc235801705120a2c143827f081213d428186650cde19b4311857b0c7e034407f83d50f2a1df43f1825101c2086c11582290dde1cb405b846101ca0ca2070c083014e2814377402385120a2c224802281a313d420485030cda18fc43640c9845624f2040c08104a20382040cac10ecd00be00b87630ea21a64017875309ea140c332866d0c7e14243418abd05160a24333886907a20f0441c8409085a0c9c0dc806388f6146a017c0170ec62c7c3ab8509081213d428186650cda178431186830c7e2af421483bd07aa0f041e886f708aa11943a8828905c20a1c3a6827f0e9e095425b811708f212ec0408227016e1b5c5178b531825005e143814508da09fc00b814100c614a406480d1005e04243a7846508d6215c0c641098a5209fc00b814508da0a1c0a0806301920344017854f08ca042408f82bb1371047e3da803f0319034638a8015119500be2808235005e2282064c9330db5018e0318bf10173224436d82290da5018e38b8767175a226200bc45508120d7c27a85030cca199c33686230d06191431f8bc1002e2af427385130a220d8c214846b0562180c05c81ac802f13d4281828b0512115400b8465081219943118b8906be2f0420880630cda18fc21640b985f6073a031c653025e193c2e78323064e26ca00bc4f50812140c336863f085209fc145828908da13d4281866d0c7e10243328623171212e4064852b022e199c2da833708fa115425b80810cde04cc23d82db0bc2089c05c86450b72218c0a28287077a06bc00b820900c50326064811f0ba2078a00bc46b002d018e0688cab0211005e22285ff002e23940688c1d00c6153c25687348103059c1118aeb0101057623d8410828b115420484f5016e253433285e10c461a0c08b836506d2089c27382ad02ce2af425b8080822f13ac1108364821304243a740d18e9a1c5c3b886d9045e029c06841098a9e1d7a068cbbb0e2e1d9c56d8200819310245f1406f86fe203a02fcc870a0d016e2a3880d002a1d940168994805f00540cd402d805e1f9402f802d0f2e08a40de8b750e22098c128874b0efe016c3548aaf11ce12745b287ba80b7203456b88eb131226a40c18808805b0a3c02f802d0a0209cc02d877e805b0344378805f005e1f943d486cd101a08c42f187f111a602dc139877f150e2b44388874b00de09ec13e8291039207c40ea8809025e) (q (ReplayFast.packedGroup 6 0x58c083c51701df00b4463819c81d308e443a40a5814a0102070cc05101a00b403d880881af00b4063c453000d03160168467000d02fe232800681370614020406f8122010202fc123008101160aa80f880831f5c016870b03561404020823b046e1b4437d813104fe1c42020c02d0e16140402086fb04fe1c4409886d108ce011202dc831011a056407c404586021bfa020c16300821bfc01685bc808321544738703147214fc180871101361b42016c53b09a21554063827f005a1c44037805f0de201043978231023e06442ee863f12b602440ba81b303021fc41be8547008a203a020c05f0aaa05e403780410479012e0838103018a1abc0be891e808314ec2688555018e09fc016871102ea012c00083d5076d00b60ba84d10aaa031c29d827f00b6203c02f86f10f521b34037802d017e1cbc118811f017217cc148827301ae01040ea803a8173208417c80b8817f06cc13f87f106fa203c37880e901c2047c00080a910fa02fa070c80f0f521b3407040e982f217cc54e8001047903864108865017100ce14889050be6021c05c402d818e09fc378880f016e038408f802d00021cbc0e984a115460654561850d0a1600cc1e8827b04fa2a62070c80f0de21ea43668205048a08f40438179017217cc2cd8291019a01d406bc27d04f607e4090817b038102e6410883905fe035a04dc0ef0e0901be26880e90256026c0ba853b04fe017c0d988e70f761bc43d484d1162201bc3f880b90be620e406bc1c5165a038205cc5d30f521b342688291037e02e40f080b71822166c2ce88390c7a211c06b40b98d9a09f4011409b8a7609fc02f81b311ce1eec37881750f521b3426880b902561cbc04d8b1100de177441387f112b619ec14881c1016e3042095c53b04fe017c0d988e7174d02e629d827f00be06cc47387bb0be6208457d809b8a7609fc02f81b311ce1eec37887a90d9a00b404d812a80bf14ec26880b900be047c0a8802c80bf134402f815184fe03a62aa80c680bf134458a853b017208ec102828f00bd02e629d84d101721554063827f0e5e2c2408f8015101e2b9c41385f50cf614ec13f8175108e09f45968b3d075502e62aa853b09a2031c13f8bf6803f159c00f40ad81222ff202cc6ef00061f8a003c0270e5100060038001015a08b405c85330a76003402c87e304621c843c482330a0229fc381820315521dea02cc007015a08cc1168059000102e600380ad046608b4000805902fd02b628080ad0ef603a410740ad815a02e4139815a817301a429f81a7050e1922056c0c10002001c05680b9041d0006000822d040d036e234800c800300040fa85010415000600381a502b61e2455681cf017200043ca400782a2063406d8007144608c417e8c52800f001c06d418d8a96036e06d800902a206940f182150f2a031c37d82fd0e3208c4473818c842b01a45d7420f834e00220a8c15104fe1924016872f08b202aa0b2c16505d107d60fa800882a306942998150841703a442441a582760692103c0690435016602c80ac834b05d40b1807b0349036e06d800882ff06cc3c4406180c2201c404806b02fd018640388bb00d62014102827f0d7614a40d282671105015e030805684072e0c02b420195fe015a0d3ca1700ad01f60d3807c800f001c02b41f5921e015a0f8c90900ad07be5e5805683d707d402b41e99482015a0f1c8e900ad07764948056809f013c02b41658952015a0b0c1a702c901460288056823b12b402b411984be015a074c25700ad036e0b0805681b307bc02b40c984ba015a05cc26b00ad01a61318056801b01ac40287df100e014c0348809034a20140068031850e1dea006c22d129e009c39480b900ae0034018870b0dd603bc3f5896114721ed205cc027034e1f3a034c06b100a14fc3ef806b0f22201400186eb004e1ca42378b090f69014e0358805027601ac4028163034900c6131822b155500a65678056804f019c005c00b0f2214040d281310dd6036c01388750fbd009e06d8501001606943c881310dd60c043da813b0052141c1c587eb066e009c1e687a30d820a741a586210c3a218c33d804d00621d7c4188a270a42108406440318a020f341a5861d0cf6148405c84a10ef600c402b40298a02002c0d280db0f2204c4375830117ad009e005879104fe2d02005c02900161bac280828f004e1c2c034875f11a22f5c5f0400b80a61d7c28080290182002c08c870a80a7058c0148099051e2c5c1e685d880530a3c06d8501059203a43f580290ef603643af81f9162e2abc0b187af0e16251c01d40278a02009c12a877b00530a1c5574027851e058c58b853f10121424005875f00a6140437581f9023a036c1e682870ef6319c58f851d0fd61a041c58863041e020c01480270525002e06d82650015046640286eb00062c5c3c88163155e046430e8c7482331bac04980db00061e440b18b1700421fac51c896b0f6901a63c88805162e2abc28488d6805308d40348119005106660cc8056837b14cc2a581bc839f09b402b41c9918209fc29a86f0837b1bc413f86da81bf047c3b081bd09e2037a0dec11f0a061d820d6c37b025900ee01d8056834b202413f80c6834719743f6419b83f2080a0cac0b7133d05460a8805682db05b4015416b806e143c533816a83270074369415182a201842d2415182a2) (ReplayFast.packedGroup 6 0x9f4067403b801e09fc070801d09ca00b441385f50cf60a443068b3d039a211c596803b152e010401cc0ad0be60a442cd800f04fe0384025801c8067003c362827f01c20074102893f02aa084401981050bba209c0ec81cd0a1614342bc867b0d5e2cb408181b8805f003c13f80e1003a008e405802d1429003e232806b0086003c00a87a6801f003c01b85030cde218c0bb81fd15c202542bd8a7d05f223dc0e981d502ae008c2b080b50afa11ac01c400f81aa00bc1898041000601d402180df00de0fa4050800f0efa03245a9400f806e140c337886300861b243d3857b001e025447b81bf0cda18fc13b8833029611940e1806b00da2f8c00d8403098e14c2037c0370a0619bc431802f00861b243d3857b001e025447b81bf05f219b431f8003012e09dc419814b02b2070c31685e700f22f8c089840307c20bac03782e881bf05fc06ac0e104f20c4c04bc041008603dc017c00300ea0304075802f07ce035406f811d012d037e0f481ef01be0102075c0d5005e0f9c13f80e1003a03ac0f481ef0a6a0104299877b100a076c52640eb81aa047409040d584fe03840e480ea805f0354017801502621bac0de88ee8263010406f812f802a048613f80e10a660466515801c81e31bb401686ea81d714cc37640e58f4a00b43d140df806e024428185750cde07ec431857b0ed21a74007402f8232005406f82e9005e09fc0708533100a11a410b40df87ea080206ac1e903d60592067cb2d167a05f2011c037041219cc01188f6819b01d406780370a0619bc43180cd0d921e9c06f808d04fa035206fc0cd019e037c139877c81bf01d43438cac81ab20c413d81e4819f03343b1827f01c214d404b40cd80ea033401b82a901bd033603a83cd0a06199c41c866f10c604e44e5893713be01d41e689bf0a16140c333882d151e042409c89cb05ee04d4336863f0cde17ec34c827d04f60a4455b812e8173032402040b384b2010203ac10b0fc200b43ef827f01c211a439081310dc608ec233807481630664123407586021eb2037c45501650116022813e808700dc001806f0f36119402185030cca19bc33686230af618fc058807508d61e62058c7a305320a5c01b879d17820d8c070840308aa039203ac45506f606ec05e80d5080602c421680cd063a2782037c043006e140c33786670af629f405c4043806e0304281866f0cce17ec431857b105a20e434f806f0d4a083423287a301d613a428d848d008608440a98291019e24840df80750241010e0fd876901220104652845516a611ac02182e902e61e62075c06f006e140c333866f10c620e434f86650aea299c048850f15e61da2037c0f10aea03ac03740f1806e140c3338839108e19bc431800309d207ec49b85a10a3601ac24f80f1042202440db83a702ba06060c580e082bb00dc28186671072146c2d086650d0614b401b85030cde218c10880910082199c41c869f02ba00ec34e415d806e140c140866f10c60be417f864f08aa0572078c0370a06199c41c84e9187903ae01b85030cce20e433280eb000603c428480e102ff11940c5806a81e3211c4df851b093e03c20b5c84b104e19ec2fa85d503f6211c306816a815728a445b8a530e5607c461b80aa82030404020417d852207340dc4093812609c4478829b0b3618ec0678b631259045e08b883e82e70a9c0b9417b808205d601d877a82c305845ce802d185505ce1fb805106150586230802a82b70fa4020405980b21e520aac02d09a2060c0698b9082a300b45b941438216034a095c02d08aa034a094c71900061c82091c871052213a441d4107823e1d82069c27f0f2502a6395807d805a001a03bc0a90081005e39686d3020e038400b808b0e562534337866d0c7e199c41c857b00421c6c03e892d07aa0f0c4fc804d092e127c23581ed00ee315203ec08b0e56142427780210082214c39089f709420a1c60c401795f2084c045872b01c214242778021040a12845db828713ee115402087170e4201f400b872301a62772083c08b0e56041c38c8543017d041e045828f0485022e0458233020d022e09187210a0204a438c80030da6022c584871c82530084441812902c20002094c021175d048e0108147020e31dc10c41078a0208b409440218246042c39580210e4221d4085810702531c6413f819301c1048e08581070e3209fc070872b0466064a083c10b0e560084390822d020e239c38e410782161cac000802d000e099c396849d04ca01045b281628043042c3958021020e058c38c41078e5609fc039c13b01c10086395808b0e3a008438c800316121b4a010c08b0e3a1cac01681070e5a0004003849d079a148433d861d045a099402080730da6008453140738a7e01ca083c72b04ce1c6413f80ef8a660382062c3cd0a41022e062872a80bb022c02e802d000e0e7c505408b81c209fc016805d118e1e42039c02d00ba041c1a18061801a145c030405d820e0d0c070827f011601742a58073023d022e07081230256125c0838509025219fc31f8467079a14040778869011503be07781228257114c50d412381c205cc13f823b047231aa083c123020e0384234827f162d048e08380e104fe2bdc070827f0256152c0838bcf0e59041e0168107073e0e5c644410781c209fc083814302461e24070846904fe04ae5e787188247))) (q (ReplayFast.packedGroup 6 0x1cc00280130012005c24c81d7003a00bc0cf8014803b0d0c56f8058802f0aec0bc80270016039402580f101aa202c250807f07aa04cc13980c90d0219f433f81cb03aa1dec32385b10c7e09f407c8127002e015402140178c02005c07980f501ba023c042824f158e159c0c7814902de161a00bc047009206a415284448013001400481d700e61264008800f0006004c46880158266202a004c013007e003c1178027002a00bc44f80a7021a00f4004401580e6001400880130016202c250800300fe19ec30e86810b620f5401f800f003a00ac013803f045e005401284dd021a005c443829b12e100560058014803b08bc04188b703fe057c06e818901860224139824f0ef5005e16980350599005611783851489003e0858005020e003c0ab8015003a03c200ac003000a004c0398015002e008401781d7093204cc5e7880a8043001403980130006005400b81d7020e055c04e8904802f002c072804b002e202a00ac10702ae20c441385f512ca041c00a8026802300ac22980208007000c0098179017e01ac00840038022004c04f80370156013400180e1005d0136055820502f22f4c4928008806f0044035809f000a004c0bc800703ae126408381570022273413985db0ef617340568b588023042c002801300e6027c008802700160394025880b002e00dc06a802f00ee09cc3bd80b3141d00de03980050026004404f800b01ca012c4058017006e002c40580e50096265c00bc107139a07e441389130bea19ec1e883c1108e077a008c011013e01cc2688013002e065c03b80371321005e04f800503ae1264039802f0006005c56f86ee802f004404f8017006f02cc42440178022004c0bc888901410046002810702ae007404f40058026001403d806b004d001608180050216003c083827300ae1dea002c00500220014405801300161bbc2338b450f710016081801300e601ec085802701b2002c0bc80f101be0394025810703f200140178037091a124424f843f0412177441388210af218fc2fa867b04fa2cf409a82910b5209cc0e0877b00f201c4026801f002e0f544d888c8809b115c02a80870806051402d4037809a037c083804b01ca1484340867f10c618fc4188037105d005e00b809702b62e0403a84df066602c202dc1790be60a440e0827300da02c43bd4037806e018c099404d87aa00de005827303a1001606f8107001607e402580e501e2009c06c83cd000a10fc10488270cf62172002c3cd006e05e40fc85210cea1a0433d85e110c61874418808d14f205040a58441000a13344b885bf0b2e02ec0b3818704f600fc61b8170802f02e4052801680270134009805b00d6001a02dc465009a004c077872a809b11b400984690041011622c8150804303bc0358804802f02d4071401380e6004c06080ff0e321cb4094800f0e2a008404580170e56086c0878076808703b404340138026039c08580130e2a31b4039872d0d221c6c395802d00fa19c402183d50a4203ec340404380261cac03e871518da010c0ab801d0e29010e0098c6d04e63062009c013004711b4011401398fa010c636804d00e611b406f884903a61284099814f068602cc0a387a50d8a004c34085b9035e063c06640138942053c0e9862916922cb40ef85f30b9619140da846f088a004c022404398da01cc236810708d203940258042809b016c636802f00e6036c026802f00e631cc1e680c503a6053c250891b04e604cc34085b9035e063c58280cd8166091a062c46d01bd016e0398c6d019a041c0628073005e31b40668107005a042402d8006821300b40398c6d019a041c23488070f461b04021404d8e361a44396872b079a13d428186670cda20e4504863f009a10bc08488f704fa09ec03c81b8818b202c39587a50d8a010e57388270bea19ec306804280b71c6c348872d0ce2031413d827d0d0217ec4318af500b5031e22c80c6820b058c40540f780d2034206dc02d01b6022a06fc00100661bb2039c07301be00ac22980f6816302e405841038216027a07ec455013d037e0c080de80e703fc039872b030202fa07bc0731721039e0458be8816302c4073801a81c7040405880e701c503262fa867b052207540e040b5816a032400d80b901610286050821a80a3025c028810081d7015404340e78172024412440e3809e006a033c9b91872019a070c077196a002206fc465004d035601684d101e2000c3c94035871200d2067c4530259010607e804081930454020404f809e010205ac11b008102b61308040815709bc02040a384ca0102050c0a3008101460288040812f0fdc020409581ce0102048c0e30081021e29880e080eb130c070405580aa0382037c54301c101ae29a80e080bb13fc0884045852a07da01dc001024900e609d805c80670004055400b805a002a017c0750f1100760fc81d7149d003e007812f0039007e04b87b6803b003c13f80e1003a00bc035801f00de010404880ad07aa00e42f9816912d20a44306877b01ca012c0e68045007600cc402401f80d600bc007827f01c200740e98a9d09ca21c409185f3012a021c0fe84a3092a127441c80e50096007a037c00f00de05d204bc02d0f6901be035802f001e09fc070801d08d2012c0b5406b84fe038409d806b001e09fc08c80e080d7003c0aa404b8d8a00b43604043908e) (q (ReplayFast.packedGroup 5 0xac001810b005a002c000845901ed001e0858003050e002c0bd4005800a004408587e1000609fc0b1809e800b000c13f810b013e058c085800b000a00cc083800304fe027c01081f9026e202c28489c302490016001827f0216027c0b1800b0216001c001801104fe027c00a801b0076041c3768099002e00342ea8619000a110446287ed0032033a006c10b000609fc04f801708a6006c005810b000e000c00a803b020e07e400984f90a1200340d1401b8216000c13f809f0306019a00ac10b0026145c001827f013e060c5d186ed0ef600540838099022d005600a800304fe042c00e809e802b042c001827f013e007c003c00304fe042c04f8163000e000c13f810b0036027a003c00300261424010800b000e000446b811e800f000c13f810b013e002c3958007002a041a003c10b0dda000c13f809f004e001a010c10b0041007623480168027042c001827f0025005611480288023000c00880150059006e234808080230054008801782c60202008c469002100562368011800600446298011003a058c3954011802e000c00d80110072009401f8039001608d423288b708a60052016c27f013d009e001819110862c1a012c46501a5006e00b84d1002200e40334011800609fc008801d0027027c09b81048023002c00e809f0022041c005801700062c1c34088630042058c0a686ed105e0644041809b00be04040288041009e0254048801b08a6004c5c040218062000a00ec465002f000c003807d0285001e0c18006802b030c0ee401383ce032c0d080af038d002e005802a801b0064096400b88a600340058052801b002c0c1802b0256000a005c02b08aa0054001827f05e2002c4028027045a004c28b800d11ce2992009c00b000609fc00e400b805a005c078800b0042009401787e10006116447f80130ce900be1ea80030a12116401687af0fda128461580bd01250096001802d04fe0bc400a80d104a200c2009c00302c205b40d687ed0812004a010c045002a000c13f82f1005a007e05180d08017000c005827f0a9e0bc200bc00304fe0bc400a8017100a03a40304017808a0054001827f05e202a401581f3045600b422b87b716c2291200ac02b08aa041c00a8016803b2c5c4024017800609fc0058b17000609fc5f382f0802b06c40014013816e0172008c06900020342007c8b7027a0772004c0090da608dc376400b901600b44034009846a08e439540038056031c0378002800b041c03288e4800700ac07e810b0006001403980130022002400581d70932119c09987b88017009c005801f1016128403f867f0c7e213c201845701d50026008800f0006) (ReplayFast.packedGroup 2 0x15810b0002041c001802d0012035c2a58007000600140a9819b0045002601584590056000c085802d0012114c5f34009821600ac61b810b0002041c003880b000a000c4cc868110c60644376802d00121cac01f8003021600b4005800e8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2294913 : (runProg 6 (evenMask 217) (s2294913,get4 s2294913 0) p2294913).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h27 h28 h30 h31 h44 h50 h52 h58 h64 h66 h73 h113 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2294913 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4160,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u57 (R u27 Z1250 27) 57),Z2381,Z3635⟩,⟨Z410,(R u31 Z1562 31),(R u101 Z2729 101),Z3879⟩,⟨Z704,(R u101 Z1932 101),Z3052,Z3969⟩,⟨(R Z991 u28 28),Z2254,Z3372,Z4065⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u31 (R u27 Z1353 27) 31),Z2433,Z3715⟩,⟨Z465,Z1730,(R u50 Z2771 50),Z3909⟩,⟨Z799,Z2025,(R (R (R Z3184 u30 30) u58 58) u64 64),Z3990⟩,⟨Z1064,Z2270,Z3439,Z4093⟩⟩,⟨⟨(R Z189 u66 66),(R Z1443 u91 91),(R u52 (R u50 Z2557 50) 52),Z3763⟩,⟨Z546,Z1825,Z2832,Z3931⟩,⟨Z864,Z2086,(R u128 Z3298 128),Z4010⟩,⟨(R u31 (R u7 Z1146 7) 31),Z2332,Z3510,Z4116⟩⟩,⟨⟨(R u71 Z319 71),Z1536,(R u52 Z2656 52),Z3837⟩,⟨(R Z625 u5 5),(R u37 (R Z1888 u5 5) 37),(R u57 Z2919 57),Z3949⟩,⟨Z895,Z2185,Z3317,Z4031⟩,⟨Z1205,Z2354,Z3572,Z4137⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z4164,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2388,Z3663⟩,⟨Z444,(R u31 (R u27 Z1571 27) 31),(R u101 Z2742 101),Z3895⟩,⟨(R u7 Z723 7),(R u101 Z1941 101),(R u57 Z3106 57),Z3975⟩,⟨(R Z1020 u116 116),Z2258,Z3384,Z4070⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1431,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3724⟩,⟨Z485,(R (R (R Z1761 u66 66) u97 97) u114 114),Z2788,Z3915⟩,⟨Z808,Z2031,Z3211,Z3995⟩,⟨Z1088,(R u37 Z2281 37),Z3449,Z4101⟩⟩,⟨⟨Z267,(R (R (R Z1496 u89 89) u95 95) u125 125),(R u52 Z2600 52),Z3801⟩,⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R Z1865 u116 116),Z2843,Z3935⟩,⟨(R u50 Z871 50),Z2135,(R u128 Z3302 128),Z4015⟩,⟨Z1182,Z2339,Z3525,Z4124⟩⟩,⟨⟨(R u71 Z330 71),Z1540,(R u52 (R u50 Z2660 50) 52),Z3860⟩,⟨(R (R Z647 u69 69) u73 73),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u57 Z2925 57),Z3955⟩,⟨(R u27 Z919 27),(R Z2195 u44 44),Z3322,Z4051⟩,⟨Z1215,Z2362,Z3608,Z4142⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2408,Z3689⟩,⟨Z452,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R u50 Z2758 50),Z3899⟩,⟨(R u71 Z746 71),(R u37 (R u7 Z1973 7) 37),(R u57 Z3116 57),Z3979⟩,⟨Z1030,Z2262,Z3390,Z4075⟩⟩,⟨⟨Z156,Z1435,(R u128 Z2471 128),Z3752⟩,⟨Z493,Z1788,Z2799,Z3921⟩,⟨(R u1 Z823 1),Z2054,(R (R (R Z3263 u95 95) u123 123) u125 125),Z3999⟩,⟨(R Z1100 u30 30),(R u37 Z2294 37),Z3458,Z4107⟩⟩,⟨⟨Z293,Z1527,(R (R Z2645 u116 116) u123 123),Z3823⟩,⟨Z587,(R Z1869 u116 116),Z2859,Z3939⟩,⟨Z878,(R Z2142 u58 58),(R u128 Z3306 128),Z4020⟩,⟨Z1191,Z2343,Z3545,Z4128⟩⟩,⟨⟨(R u7 Z337 7),Z1546,(R u52 Z2664 52),Z3866⟩,⟨(R (R Z675 u16 16) u30 30),(R u37 Z1908 37),(R u57 Z3001 57),Z3959⟩,⟨Z940,(R (R Z2219 u105 105) u123 123),Z3327,Z4056⟩,⟨Z1225,Z2370,Z3614,Z4146⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1336 u89 89) u122 122),Z2424,Z3707⟩,⟨Z456,(R u37 (R u1 Z1677 1) 37),(R u50 Z2766 50),Z3903⟩,⟨Z790,(R u101 (R u71 Z1999 71) 101),(R (R Z3179 u58 58) u64 64),Z3984⟩,⟨Z1051,Z2266,Z3432,Z4079⟩⟩,⟨⟨Z164,Z1439,(R u121 (R u113 Z2532 113) 121),Z3758⟩,⟨(R u27 Z509 27),(R Z1817 u97 97),Z2808,Z3925⟩,⟨(R u113 (R u65 Z847 65) 113),(R u57 Z2070 57),(R u128 Z3294 128),Z4005⟩,⟨Z1124,(R u101 Z2317 101),Z3485,Z4112⟩⟩,⟨⟨(R u7 Z306 7),Z1532,(R u52 (R u50 Z2651 50) 52),Z3829⟩,⟨Z596,(R u37 Z1875 37),(R u52 Z2878 52),Z3944⟩,⟨(R u50 Z883 50),(R (R Z2166 u105 105) u122 122),(R u128 Z3310 128),Z4026⟩,⟨Z1199,Z2347,Z3566,Z4132⟩⟩,⟨⟨(R u7 Z344 7),(R u31 Z1557 31),Z2700,Z3875⟩,⟨Z685,(R u37 Z1912 37),(R u57 (R u27 Z3012 27) 57),Z3964⟩,⟨Z970,Z2250,Z3337,Z4061⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2374,Z3618,Z4151⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4161,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u57 (R u27 Z1251 27) 57),Z2382,Z3644⟩,⟨Z440,(R u31 Z1563 31),(R u113 (R u101 Z2732 101) 113),Z3880⟩,⟨(R u31 (R u7 Z719 7) 31),(R u101 Z1933 101),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z3971⟩,⟨Z1017,Z2255,Z3373,Z4067⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u31 (R u27 Z1358 27) 31),Z2435,Z3716⟩,⟨Z478,(R u50 Z1732 50),Z2773,Z3910⟩,⟨Z800,Z2026,(R u128 Z3199 128),Z3991⟩,⟨Z1067,Z2275,Z3443,Z4095⟩⟩,⟨⟨Z259,(R Z1445 u91 91),(R u50 Z2560 50),Z3764⟩,⟨Z548,Z1831,Z2834,Z3932⟩,⟨Z866,Z2117,(R u128 Z3299 128),Z4012⟩,⟨(R u71 Z1167 71),Z2333,Z3515,Z4118⟩⟩,⟨⟨(R u71 Z321 71),Z1537,(R u52 Z2657 52),Z3854⟩,⟨Z628,(R u101 Z1891 101),(R u57 Z2921 57),Z3951⟩,⟨Z901,(R Z2191 u44 44),Z3318,Z4032⟩,⟨Z1207,Z2356,Z3574,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4165,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2389,Z3665⟩,⟨Z446,(R u31 (R u27 Z1572 27) 31),(R u113 (R u101 Z2745 101) 113),Z3896⟩,⟨(R u31 (R u7 Z725 7) 31),Z1957,(R u57 Z3110 57),Z3976⟩,⟨(R Z1021 u116 116),Z2259,Z3385,Z4071⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1432,(R (R Z2459 u16 16) u64 64),Z3739⟩,⟨(R (R Z487 u66 66) u73 73),(R (R (R Z1763 u66 66) u97 97) u114 114),Z2793,Z3916⟩,⟨Z811,Z2034,(R u31 Z3226 31),Z3996⟩,⟨Z1092,(R u37 Z2287 37),Z3452,Z4103⟩⟩,⟨⟨(R Z269 u5 5),(R (R Z1497 u95 95) u125 125),(R u52 Z2601 52),Z3806⟩,⟨(R (R Z570 u28 28) u44 44),Z1866,Z2845,Z3936⟩,⟨(R u50 Z873 50),(R (R Z2138 u44 44) u58 58),(R u128 Z3303 128),Z4016⟩,⟨Z1184,Z2340,Z3528,Z4125⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1543,(R u52 (R u50 Z2661 50) 52),Z3861⟩,⟨Z652,Z1905,(R u57 Z2928 57),Z3956⟩,⟨(R u27 Z922 27),Z2201,Z3323,Z4053⟩,⟨Z1219,Z2365,Z3609,Z4143⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1328,Z2411,Z3690⟩,⟨Z453,(R Z1653 u95 95),(R u50 Z2760 50),Z3900⟩,⟨(R u71 Z749 71),(R u37 (R u7 Z1974 7) 37),(R u57 Z3117 57),Z3980⟩,⟨(R Z1044 u5 5),Z2263,Z3401,Z4076⟩⟩,⟨⟨Z158,Z1436,(R u128 Z2480 128),Z3754⟩,⟨(R u27 Z496 27),Z1799,(R Z2800 u114 114),Z3922⟩,⟨(R Z833 u49 49),Z2056,(R u128 Z3291 128),Z4001⟩,⟨(R Z1101 u30 30),Z2299,Z3477,Z4109⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z1528,(R u52 (R u50 Z2648 50) 52),Z3825⟩,⟨Z593,(R Z1870 u116 116),Z2863,Z3940⟩,⟨(R u50 Z879 50),(R (R Z2143 u44 44) u58 58),(R u128 Z3307 128),Z4022⟩,⟨Z1193,Z2344,Z3547,Z4129⟩⟩,⟨⟨(R u7 Z338 7),(R u31 (R u27 Z1554 27) 31),(R u52 Z2665 52),Z3868⟩,⟨(R (R Z676 u16 16) u30 30),(R u37 Z1909 37),(R u57 Z3002 57),Z3960⟩,⟨Z947,(R (R Z2220 u105 105) u123 123),Z3328,Z4057⟩,⟨Z1226,Z2371,Z3615,Z4148⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1337 u89 89) u122 122),Z2427,Z3708⟩,⟨Z457,Z1712,Z2767,Z3904⟩,⟨Z795,(R u101 (R u71 Z2000 71) 101),(R (R (R Z3180 u30 30) u58 58) u64 64),Z3985⟩,⟨Z1054,Z2267,Z3433,Z4085⟩⟩,⟨⟨Z184,Z1440,(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3759⟩,⟨Z515,Z1818,Z2817,Z3926⟩,⟨(R u65 Z849 65),(R u57 Z2074 57),(R u128 Z3295 128),Z4006⟩,⟨Z1125,(R (R Z2325 u105 105) u125 125),Z3486,Z4113⟩⟩,⟨⟨(R u7 Z315 7),Z1533,(R u52 Z2653 52),Z3830⟩,⟨Z598,(R u37 Z1876 37),(R Z2883 u64 64),Z3945⟩,⟨(R u50 Z884 50),(R (R Z2167 u105 105) u122 122),(R u128 Z3314 128),Z4027⟩,⟨Z1200,Z2348,Z3568,Z4133⟩⟩,⟨⟨(R u71 Z362 71),(R u31 (R u27 Z1558 27) 31),(R u37 Z2703 37),Z3876⟩,⟨Z694,(R u37 Z1913 37),(R u57 Z3013 57),Z3965⟩,⟨Z971,Z2251,Z3339,Z4062⟩,⟨(R u57 Z1242 57),Z2375,Z3619,Z4152⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4162,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1288,Z2383,Z3645⟩,⟨Z441,(R u31 (R u27 Z1564 27) 31),(R u101 Z2736 101),Z3881⟩,⟨(R u7 Z720 7),(R u101 Z1936 101),(R u128 Z3097 128),Z3972⟩,⟨(R Z1018 u116 116),Z2256,Z3380,Z4068⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u31 (R u27 Z1360 27) 31),Z2437,Z3718⟩,⟨Z479,Z1734,Z2781,Z3911⟩,⟨Z801,Z2028,(R u128 Z3200 128),Z3992⟩,⟨(R Z1072 u69 69),Z2276,Z3445,Z4097⟩⟩,⟨⟨Z261,Z1447,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3776⟩,⟨(R (R Z567 u16 16) u28 28),(R u52 Z1834 52),Z2837,Z3933⟩,⟨(R u50 Z868 50),Z2124,(R u128 Z3300 128),Z4013⟩,⟨(R u71 Z1171 71),Z2335,Z3519,Z4122⟩⟩,⟨⟨(R u71 Z327 71),Z1538,(R u52 (R u50 Z2658 50) 52),Z3858⟩,⟨Z629,(R u101 Z1892 101),(R u57 Z2922 57),Z3952⟩,⟨(R (R Z913 u66 66) u114 114),(R Z2193 u44 44),Z3319,Z4033⟩,⟨Z1209,Z2359,Z3575,Z4139⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4166,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1312 u28 28) u58 58),Z2406,Z3666⟩,⟨Z450,(R u31 Z1577 31),Z2753,Z3897⟩,⟨(R u71 Z736 71),(R u37 (R u7 Z1962 7) 37),(R u57 Z3111 57),Z3977⟩,⟨(R Z1022 u116 116),Z2260,Z3386,Z4072⟩⟩,⟨⟨Z141,Z1433,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3745⟩,⟨(R (R Z488 u66 66) u73 73),Z1765,Z2794,Z3919⟩,⟨(R u1 Z814 1),Z2049,(R Z3232 u64 64),Z3997⟩,⟨(R Z1097 u30 30),(R u37 Z2290 37),Z3454,Z4105⟩⟩,⟨⟨(R Z270 u5 5),(R (R Z1498 u89 89) u125 125),Z2613,Z3820⟩,⟨(R (R (R Z571 u16 16) u28 28) u44 44),(R Z1867 u116 116),Z2855,Z3937⟩,⟨Z875,(R (R Z2140 u44 44) u58 58),(R u128 Z3304 128),Z4018⟩,⟨Z1187,Z2341,Z3531,Z4126⟩⟩,⟨⟨Z334,Z1544,(R u52 (R u50 Z2662 50) 52),Z3863⟩,⟨Z670,(R u37 Z1906 37),(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3957⟩,⟨(R u27 Z926 27),(R (R Z2217 u105 105) u123 123),Z3324,Z4054⟩,⟨Z1220,Z2366,Z3610,Z4144⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1331,Z2414,Z3696⟩,⟨Z454,(R u37 (R u1 Z1666 1) 37),Z2762,Z3901⟩,⟨Z785,(R u101 (R u71 Z1988 71) 101),(R u57 Z3118 57),Z3981⟩,⟨(R Z1047 u5 5),Z2264,Z3413,Z4077⟩⟩,⟨⟨Z159,Z1437,(R u121 (R u113 Z2525 113) 121),Z3756⟩,⟨(R u27 Z499 27),(R Z1813 u97 97),(R Z2804 u114 114),Z3923⟩,⟨(R u65 Z840 65),Z2061,(R u128 Z3292 128),Z4002⟩,⟨(R Z1102 u30 30),(R u101 Z2304 101),Z3481,Z4110⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1529,(R u52 (R u50 Z2649 50) 52),Z3827⟩,⟨Z594,(R u37 Z1873 37),Z2869,Z3941⟩,⟨Z881,(R (R Z2164 u105 105) u122 122),(R u128 Z3308 128),Z4023⟩,⟨Z1196,Z2345,Z3563,Z4130⟩⟩,⟨⟨(R u7 Z340 7),(R u31 Z1555 31),(R u52 Z2666 52),Z3873⟩,⟨(R (R Z678 u16 16) u30 30),(R u37 Z1910 37),(R u57 (R u27 Z3003 27) 57),Z3961⟩,⟨Z950,(R Z2221 u123 123),Z3331,Z4058⟩,⟨Z1227,Z2372,Z3616,Z4149⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1338 u89 89) u122 122),Z2430,Z3710⟩,⟨Z459,(R u50 Z1726 50),Z2768,Z3907⟩,⟨Z796,Z2011,(R (R (R Z3181 u30 30) u58 58) u64 64),Z3987⟩,⟨Z1058,Z2268,Z3434,Z4087⟩⟩,⟨⟨Z185,(R Z1441 u91 91),(R u52 (R u50 Z2553 50) 52),Z3760⟩,⟨Z526,Z1819,Z2829,Z3929⟩,⟨(R u113 (R u65 Z853 65) 113),(R u57 Z2076 57),(R u128 Z3296 128),Z4008⟩,⟨Z1127,Z2329,Z3500,Z4114⟩⟩,⟨⟨(R u7 Z316 7),Z1534,(R u52 Z2654 52),Z3833⟩,⟨Z599,(R u37 Z1879 37),(R u128 Z2905 128),Z3946⟩,⟨Z891,(R (R Z2168 u105 105) u122 122),(R u128 Z3315 128),Z4029⟩,⟨Z1201,Z2349,Z3569,Z4135⟩⟩,⟨⟨Z386,(R u31 (R u27 Z1559 27) 31),(R u37 Z2716 37),Z3877⟩,⟨Z701,(R u37 Z1914 37),(R u57 (R u27 Z3014 27) 57),Z3966⟩,⟨Z982,Z2252,Z3351,Z4063⟩,⟨(R u57 Z1244 57),Z2378,Z3620,Z4158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4163,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1296,Z2385,Z3661⟩,⟨Z443,(R u31 (R u27 Z1566 27) 31),(R u113 (R u101 Z2738 101) 113),Z3883⟩,⟨(R u31 (R u7 Z722 7) 31),(R u101 Z1939 101),(R (R (R Z3102 u116 116) u122 122) u123 123),Z3973⟩,⟨(R Z1019 u116 116),Z2257,Z3382,Z4069⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R u27 Z1365 27) u28 28),(R (R Z2456 u44 44) u64 64),Z3719⟩,⟨Z482,Z1749,Z2783,Z3913⟩,⟨Z803,Z2029,(R (R Z3209 u122 122) u125 125),Z3994⟩,⟨Z1076,(R u37 Z2278 37),Z3446,Z4099⟩⟩,⟨⟨Z264,(R (R (R Z1495 u89 89) u95 95) u125 125),Z2594,Z3778⟩,⟨(R (R Z568 u16 16) u44 44),(R u52 Z1837 52),Z2841,Z3934⟩,⟨Z869,Z2126,(R u128 Z3301 128),Z4014⟩,⟨(R Z1177 u95 95),Z2336,Z3524,Z4123⟩⟩,⟨⟨(R u71 Z328 71),Z1539,(R u52 (R u50 Z2659 50) 52),Z3859⟩,⟨Z635,(R u101 Z1901 101),(R u57 Z2924 57),Z3953⟩,⟨Z917,(R Z2194 u44 44),Z3321,Z4050⟩,⟨Z1213,Z2361,Z3578,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4167,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1313 u30 30) u58 58),Z2407,Z3670⟩,⟨Z451,Z1606,Z2755,Z3898⟩,⟨(R u71 Z742 71),(R u37 (R u7 Z1971 7) 37),(R u57 Z3112 57),Z3978⟩,⟨Z1023,Z2261,Z3388,Z4074⟩⟩,⟨⟨Z155,Z1434,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3746⟩,⟨(R (R Z491 u66 66) u73 73),Z1773,Z2795,Z3920⟩,⟨(R u1 Z817 1),Z2051,(R u128 Z3245 128),Z3998⟩,⟨(R Z1098 u30 30),(R u37 Z2291 37),Z3456,Z4106⟩⟩,⟨⟨Z287,(R (R (R Z1499 u89 89) u95 95) u125 125),(R u113 Z2632 113),Z3821⟩,⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R Z1868 u116 116),Z2856,Z3938⟩,⟨(R u50 Z877 50),(R (R Z2141 u44 44) u58 58),(R u128 Z3305 128),Z4019⟩,⟨Z1189,Z2342,Z3534,Z4127⟩⟩,⟨⟨(R u7 Z335 7),Z1545,(R u52 (R u50 Z2663 50) 52),Z3864⟩,⟨(R (R Z673 u16 16) u30 30),(R u37 Z1907 37),(R u57 Z3000 57),Z3958⟩,⟨(R u27 Z932 27),(R Z2218 u105 105),Z3325,Z4055⟩,⟨Z1221,Z2368,Z3613,Z4145⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1335 u89 89),Z2420,Z3703⟩,⟨Z455,(R u37 (R u1 Z1672 1) 37),(R u50 Z2764 50),Z3902⟩,⟨Z788,(R u101 (R u71 Z1997 71) 101),Z3158,Z3983⟩,⟨(R Z1049 u5 5),Z2265,Z3427,Z4078⟩⟩,⟨⟨Z161,Z1438,(R u121 (R u113 Z2529 113) 121),Z3757⟩,⟨(R u27 Z503 27),(R Z1814 u97 97),Z2806,Z3924⟩,⟨(R u65 Z843 65),(R u57 Z2067 57),(R u128 Z3293 128),Z4003⟩,⟨Z1123,(R u101 Z2311 101),Z3483,Z4111⟩⟩,⟨⟨(R u7 Z303 7),Z1531,(R u52 (R u50 Z2650 50) 52),Z3828⟩,⟨Z595,(R u37 Z1874 37),Z2875,Z3942⟩,⟨(R u50 Z882 50),(R Z2165 u105 105),(R u128 Z3309 128),Z4025⟩,⟨Z1197,Z2346,Z3564,Z4131⟩⟩,⟨⟨(R u7 Z341 7),(R u31 Z1556 31),(R u52 Z2667 52),Z3874⟩,⟨Z682,(R u37 Z1911 37),(R u57 Z3011 57),Z3962⟩,⟨(R Z969 u91 91),(R (R Z2222 u105 105) u123 123),Z3333,Z4060⟩,⟨Z1232,Z2373,Z3617,Z4150⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1339 u89 89) u122 122),Z2432,Z3713⟩,⟨Z460,(R u50 Z1729 50),(R u50 Z2770 50),Z3908⟩,⟨Z797,Z2022,(R (R Z3183 u30 30) u58 58),Z3988⟩,⟨Z1060,Z2269,Z3437,Z4089⟩⟩,⟨⟨Z187,(R Z1442 u91 91),(R u52 (R u50 Z2554 50) 52),Z3762⟩,⟨(R (R Z540 u73 73) u91 91),Z1822,Z2831,Z3930⟩,⟨(R u113 (R u65 Z856 65) 113),(R u57 Z2080 57),(R u128 Z3297 128),Z4009⟩,⟨(R u31 (R u7 Z1137 7) 31),Z2330,Z3505,Z4115⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1535,(R u52 Z2655 52),Z3835⟩,⟨(R Z623 u5 5),(R u37 Z1880 37),(R Z2908 u116 116),Z3948⟩,⟨Z892,Z2170,(R u128 Z3316 128),Z4030⟩,⟨Z1202,Z2351,Z3570,Z4136⟩⟩,⟨⟨(R u1 Z398 1),(R u31 (R u27 Z1560 27) 31),(R Z2722 u49 49),Z3878⟩,⟨Z703,(R u37 Z1915 37),(R u57 (R u27 Z3015 27) 57),Z3968⟩,⟨(R u52 Z989 52),Z2253,Z3353,Z4064⟩,⟨(R u57 Z1245 57),Z2379,Z3632,Z4159⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2294913 ok2294913)
