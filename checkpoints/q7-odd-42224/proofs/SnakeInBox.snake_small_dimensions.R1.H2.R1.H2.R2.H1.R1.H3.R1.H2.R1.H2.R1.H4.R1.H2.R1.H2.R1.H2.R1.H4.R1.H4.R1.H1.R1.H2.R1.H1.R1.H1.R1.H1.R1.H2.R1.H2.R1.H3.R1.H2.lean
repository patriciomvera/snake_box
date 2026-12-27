import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3457387) (lf 286725) (lf 286725)) (lf 3422871587) (lf 827461) (lf 59930565189677)) (node (node (lf 1187975) (lf 16912539772) (lf 1187975) (lf 1187975)) (lf 32438747504683) (lf 1728595) (lf 8523800663)) (node (node (lf 702645114753925252) (lf 12214460470) (lf 702645114753925252) (lf 702645114753925252)) (lf 12953460881) (lf 68725718491165) (lf 3326211)) (node (node (lf 1286173) (lf 16644751446) (lf 1286173) (lf 1286173)) (lf 102816351084699) (lf 15772442787) (lf 3424567))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (lf 55528894341157) (lf 1477237857751449608) (lf 130307497500845)) (node (node (lf 3288604689) (lf 126454038577176) (lf 3288604689) (lf 3288604689)) (lf 33538393350181) (lf 186923151294484) (lf 8523833435)) (node (node (lf 118207768879251) (lf 125356808634426) (lf 118207768879251) (lf 118207768879251)) (lf 12282388643) (lf 69825498701911) (lf 3244303)) (node (node (lf 990878240020267148) (lf 17047683198) (lf 990878240020267148) (lf 990878240020267148)) (lf 68723570810909) (lf 1062975421309026468) (lf 3408201))) (node (node (node (lf 1368199) (lf 3473791) (lf 1368199) (lf 1368199)) (lf 125906229502117) (lf 1679437) (lf 140203773485287)) (node (node (lf 10134659219) (lf 16644276252) (lf 10134659219) (lf 10134659219)) (lf 1062946280693907596) (lf 123709622509721) (lf 14020102025499227422780)) (node (node (lf 31338296188937) (lf 1597519) (lf 31338296188937) (lf 31338296188937)) (lf 99517816152213) (lf 8265145767599913156766) (lf 3522841)) (node (lf 14966579355) (lf 106115691372719) (lf 1071984270166999206) (lf 3359063))) (node (node (node (lf 9887797121270329483268) (lf 1105987) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8486322024707295297670) (lf 647239) (lf 974931)) (node (node (lf 15944596496389) (lf 100067638165556) (lf 15944596496389) (lf 15944596496389)) (lf 11745452199) (lf 14698569883) (lf 140204578824383)) (node (node (lf 1269787) (lf 14362992726) (lf 1269787) (lf 1269787)) (lf 100617327796375) (lf 1013431976714764448) (lf 3326247)) (node (lf 106113677910169) (lf 12953567392) (lf 7315742763) (lf 3228003)))) (node (node (node (node (lf 1335429) (lf 3408241) (lf 1335429) (lf 1335429)) (lf 11476967587) (lf 125907840311429) (lf 7315693613)) (node (node (lf 1302663) (lf 94568200896536) (lf 1302663) (lf 1302663)) (lf 102816082665643) (lf 6107619411) (lf 7986667575)) (node (node (lf 810733705035423876) (lf 125356540198966) (lf 810733705035423876) (lf 810733705035423876)) (lf 3959857203) (lf 139103322218701) (lf 3482023)) (node (node (lf 85837127663781805736230924) (lf 126458870415456) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1126004372998078618) (lf 59930162274341) (lf 3391803))) (node (node (node (lf 11074117765) (lf 3219847) (lf 11074117765) (lf 11074117765)) (lf 11611185315) (lf 876623) (lf 1067481769849749676)) (node (node (lf 9731940489) (lf 94568469331996) (lf 9731940489) (lf 9731940489)) (lf 90673421238059478307651596) (lf 12618104419007622332438) (lf 16980599019)) (node (node (lf 100615985488019) (lf 139650460008506) (lf 100615985488019) (lf 100615985488019)) (lf 6863008549520194945170) (lf 69825364418591) (lf 3440913)) (node (lf 2080595991) (lf 34638576148527) (lf 61029808365607) (lf 3539273))) (node (node (node (lf 1677860873) (lf 10201653272) (lf 1677860873) (lf 1677860873)) (lf 56628540137507) (lf 14027432133) (lf 1144045712428351662)) (node (node (lf 10403111059) (lf 100067101294636) (lf 10403111059) (lf 10403111059)) (lf 3288719399) (lf 123159866687640) (lf 139105000063196)) (node (node (lf 10330428900450345582600) (lf 15033172035) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12148048020) (lf 53332690051105) (lf 3375389)) (node (lf 8191210140627843104918) (lf 140200686117023) (lf 1908841) (lf 3490135))) (node (node (node (lf 112711552868493) (lf 1695879) (lf 112711552868493) (lf 112711552868493)) (lf 11879637129) (lf 1695943) (lf 1007667)) (node (node (lf 1677893637) (lf 12080242740) (lf 1677893637) (lf 1677893637)) (lf 16040452263) (lf 53332555816989) (lf 140203706269886)) (node (node (lf 32437673615379) (lf 15302516836) (lf 32437673615379) (lf 32437673615379)) (lf 104465887019158) (lf 1859683) (lf 3457325)) (node (lf 106113677893785) (lf 1597507) (lf 16040960235) (lf 3424613)))) (node (node (node (node (lf 1335443) (lf 3506545) (lf 1335443) (lf 1335443)) (lf 15235080355) (lf 6912925767) (lf 68726792429645)) (node (node (lf 1695919) (lf 12886147096) (lf 1695919) (lf 1695919)) (lf 129205167022243) (lf 14698569875) (lf 16712007896)) (node (node (lf 47832447000599) (lf 139650191573046) (lf 47832447000599) (lf 47832447000599)) (lf 3691405331) (lf 1135030266232520908) (lf 3547567)) (node (node (lf 86322065875085) (lf 126459138850916) (lf 86322065875085) (lf 86322065875085)) (lf 33539064504365) (lf 13134550210374361710628) (lf 3326271))) (node (node (node (lf 13221798021) (lf 3441021) (lf 13221798021) (lf 13221798021)) (lf 125906229436579) (lf 1794253) (lf 7449960551)) (node (node (lf 11879456905) (lf 12886179868) (lf 11879456905) (lf 11879456905)) (lf 97318390292621) (lf 122610110881943) (lf 17114816731)) (node (node (lf 7895918115861830975622) (lf 1695936) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 33538930286629) (lf 123710025195735) (lf 3211543)) (node (lf 6375858207) (lf 69823216705567) (lf 108203214755541699262988326) (lf 3342667))) (node (node (node (lf 10268778629) (lf 12080021511) (lf 10268778629) (lf 10268778629)) (lf 11745419427) (lf 15906480325) (lf 13577380159482921549904)) (node (node (lf 14161240211) (lf 13892943916) (lf 14161240211) (lf 14161240211)) (lf 7449468971) (lf 6376104027) (lf 16980476124)) (node (node (lf 119307280507017) (lf 15435874371) (lf 119307280507017) (lf 119307280507017)) (lf 30239992635415) (lf 12987084341976450596896) (lf 3522847)) (node (lf 18143888220177) (lf 140200551866543) (lf 860261) (lf 3318163))) (node (node (node (lf 918828891648401540) (lf 15033491552) (lf 918828891648401540) (lf 918828891648401540)) (lf 15637815461) (lf 663629) (lf 13651140118577370775602)) (node (node (lf 3556941829) (lf 125356405981236) (lf 3556941829) (lf 3556941829)) (lf 3288702993) (lf 6510321741) (lf 8658083937)) (node (node (lf 102815008792731) (lf 2031823) (lf 102815008792731) (lf 102815008792731)) (lf 31339772813337) (lf 7181492323) (lf 3375413)) (node (lf 106113677861009) (lf 811075) (lf 16846282987) (lf 3359079)))) (node (node (node (node (lf 872488965) (lf 3424627) (lf 872488965) (lf 872488965)) (lf 29140078338083) (lf 5436399685) (lf 130307900350637)) (node (node (lf 2214731789) (lf 13892780056) (lf 2214731789) (lf 2214731789)) (lf 1417261) (lf 186923151409220) (lf 8389615723)) (node (node (lf 84022336846697872777953286) (lf 12482895930) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12550840499) (lf 1135030266232406172) (lf 3178765)) (node (node (lf 720662262378037388) (lf 16644882534) (lf 720662262378037388) (lf 720662262378037388)) (lf 68723570860077) (lf 1062977070778040516) (lf 3227975))) (node (node (node (lf 319495) (lf 3359103) (lf 319495) (lf 319495)) (lf 12148056197) (lf 1794243) (lf 8523735087)) (node (node (lf 7674638256168252833928) (lf 117658213859356) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 130303739076749) (lf 972895731106496662) (lf 2072701)) (node (node (lf 13745439023113) (lf 15436611686) (lf 13745439023113) (lf 13745439023113)) (lf 11363464596172608782356) (lf 140202833862815) (lf 3408153)) (node (lf 12819112095) (lf 106115691405495) (lf 131407277777063) (lf 3424597))) (node (node (node (lf 24740957921293) (lf 12483354682) (lf 24740957921293) (lf 24740957921293)) (lf 15503581351) (lf 15906480269) (lf 13577380159482652917808)) (node (node (lf 29138736029715) (lf 126455380754476) (lf 29138736029715) (lf 29138736029715)) (lf 11879702699) (lf 16846135515) (lf 115457138711704186634616894)) (node (node (lf 972865490711134356) (lf 16912449603) (lf 972865490711134356) (lf 972865490711134356)) (lf 93696104703966975552176150) (lf 123710025179345) (lf 3309861)) (node (lf 10625473221738958618640) (lf 9371810785588483047582) (lf 16712016101) (lf 3440993))) (node (node (node (lf 385031) (lf 15436144742) (lf 385031) (lf 385031)) (lf 127554490237064) (lf 6510223377) (lf 1859763)) (node (node (lf 86321931657349) (lf 139650057355316) (lf 86321931657349) (lf 86321931657349)) (lf 12953460911) (lf 68725987057693) (lf 3227907)) (node (node (lf 120409073901723) (lf 17047347326) (lf 120409073901723) (lf 120409073901723)) (lf 94905178115550791936065562) (lf 15772459235) (lf 3506485)) (node (lf 8264866511433774596240) (lf 1859779) (lf 7315742821) (lf 3506535))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3244399) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6644129827) (lf 565253) (lf 68726792478765)) (node (node (lf 1302673) (lf 17046683655) (lf 1302673) (lf 1302673)) (lf 32438613270563) (lf 712787) (lf 8523800631)) (node (node (lf 810733705035423890) (lf 13893025846) (lf 810733705035423890) (lf 810733705035423890)) (lf 864788446912544912) (lf 139103322218715) (lf 3350935)) (node (node (lf 85835946946058649289785356) (lf 138552827412566) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 138001260044443) (lf 8634112179769926238370) (lf 3506487))) (node (node (node (lf 11074084997) (lf 3277175) (lf 11074084997) (lf 11074084997)) (lf 55528357404677) (lf 1477237857751433224) (lf 139104127393965)) (node (node (lf 5436088337) (lf 16644243480) (lf 5436088337) (lf 5436088337)) (lf 59927477755949) (lf 1761367) (lf 8523833403)) (node (node (lf 100615985504407) (lf 126456320278586) (lf 100615985504407) (lf 100615985504407)) (lf 12282388627) (lf 53332690001951) (lf 3260687)) (node (node (lf 990879889489035404) (lf 139654889193596) (lf 990879889489035404) (lf 990879889489035404)) (lf 68723570745373) (lf 1062977070777794724) (lf 3424585))) (node (node (node (lf 1630343) (lf 3506559) (lf 1630343) (lf 1630343)) (lf 125905692565637) (lf 5436448781) (lf 140203773452463)) (node (node (lf 10403094675) (lf 138548935098396) (lf 10403094675) (lf 10403094675)) (lf 1062944631225090188) (lf 136903762043033) (lf 14020088513050138345532)) (node (node (lf 10330320810210796666888) (lf 1695939) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12148162724) (lf 9371954918371161129118) (lf 3195163)) (node (lf 12819095703) (lf 106115691372703) (lf 1044962122311188646) (lf 3408215))) (node (node (node (lf 86321394720901) (lf 1597575) (lf 86321394720901) (lf 86321394720901)) (lf 11879637157) (lf 778319) (lf 974899)) (node (node (lf 29139004497941) (lf 102266661453876) (lf 29139004497941) (lf 29139004497941)) (lf 12819226795) (lf 9224371956933029675162) (lf 140204511707358)) (node (node (lf 32437673631771) (lf 15033172047) (lf 32437673631771) (lf 32437673631771)) (lf 105015642742935) (lf 1013431976714698912) (lf 3309867)) (node (lf 123705863954585) (lf 106115624206496) (lf 7449960491) (lf 3342691)))) (node (node (node (node (lf 1597573) (lf 3441009) (lf 1597573) (lf 1597573)) (lf 15235063971) (lf 112163408068740) (lf 8389501005)) (node (node (lf 1433735) (lf 98966247473176) (lf 1433735) (lf 1433735)) (lf 102815948431523) (lf 5839151123) (lf 13798732086115580952630)) (node (node (lf 1237015) (lf 126456051843126) (lf 1237015) (lf 1237015)) (lf 3557187619) (lf 123709890863261) (lf 3490053)) (node (node (lf 88521223397525) (lf 16644833376) (lf 88521223397525) (lf 88521223397525)) (lf 1126004372998013082) (lf 13134568226422340206660) (lf 3440955))) (node (node (node (lf 13221601413) (lf 3375485) (lf 13221601413) (lf 13221601413)) (lf 12148056227) (lf 12175328519692063703106) (lf 1135037413930401964)) (node (node (lf 10805715085) (lf 98966515908636) (lf 10805715085) (lf 10805715085)) (lf 90673421238057828838834188) (lf 12618104422856248573974) (lf 16980599003)) (node (node (lf 118209782145171) (lf 1572931) (lf 118209782145171) (lf 118209782145171)) (lf 1482805) (lf 105784551419033653416149022) (lf 3522833)) (node (lf 6375596059) (lf 34638576148511) (lf 61029808136231) (lf 3195211))) (node (node (node (lf 9739988966106397196292) (lf 10469212167) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 56628540203047) (lf 14832771277) (lf 8657952877)) (node (node (lf 12013723795) (lf 102266124582956) (lf 12013723795) (lf 12013723795)) (lf 4228259887) (lf 136354006220952) (lf 16980590828)) (node (node (lf 88520954929301) (lf 15033983072) (lf 88520954929301) (lf 88520954929301)) (lf 1499191) (lf 12987084341976450695248) (lf 3391773)) (node (lf 1318945) (lf 105015911309487) (lf 7047274597) (lf 3539287))) (node (node (node (lf 95118293049477) (lf 14362001415) (lf 95118293049477) (lf 95118293049477)) (lf 15637815463) (lf 1827023) (lf 811091)) (node (node (lf 3556974613) (lf 13893009460) (lf 3556974613) (lf 3556974613)) (lf 16040583343) (lf 8389369947) (lf 1148555359906676926)) (node (node (lf 10404368998033204142098) (lf 15435874383) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 100617260679318) (lf 6913040483) (lf 3522861)) (node (lf 123705863938201) (lf 565315) (lf 15906726115) (lf 3457381)))) (node (node (node (node (lf 1597587) (lf 3539313) (lf 1597587) (lf 1597587)) (lf 15235113123) (lf 98531217821735768159698950) (lf 68726792429613)) (node (node (lf 927837191354318982) (lf 10201096216) (lf 927837191354318982) (lf 927837191354318982)) (lf 837765199746654370) (lf 981902380672499858) (lf 16712007896)) (node (node (lf 47830836371475) (lf 12886425658) (lf 47830836371475) (lf 47830836371475)) (lf 3959840803) (lf 1008927827197264028) (lf 3383707)) (node (node (lf 121506572230805) (lf 16644866148) (lf 121506572230805) (lf 121506572230805)) (lf 33539064504349) (lf 13134568224772871192612) (lf 3350935))) (node (node (node (lf 1105927) (lf 3473789) (lf 1105927) (lf 1105927)) (lf 12148121765) (lf 1925325) (lf 8523735147)) (node (node (lf 14026940553) (lf 10469531676) (lf 14026940553) (lf 14026940553)) (lf 130304007577771) (lf 119311441649815) (lf 17114816699)) (node (node (lf 7896026202252887867526) (lf 14362869846) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 33538930286613) (lf 140202833862875) (lf 3277079)) (node (lf 86441664369572614550798358) (lf 69823216672815) (lf 108203214782563847118569510) (lf 3440973))) (node (node (node (lf 10268844169) (lf 12080701492) (lf 10268844169) (lf 10268844169)) (lf 12282290339) (lf 13758931085) (lf 13577380159482921549872)) (node (node (lf 7748434236364146507923) (lf 117659287601196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228243495) (lf 6376087579) (lf 2089087)) (node (node (lf 88520954912905) (lf 15436636262) (lf 88520954912905) (lf 88520954912905)) (lf 34638307581975) (lf 12987084341976316379168) (lf 3178785)) (node (lf 53328528777241) (lf 140200551866527) (lf 136904835916005) (lf 3342687))) (node (node (node (lf 918828892453707908) (lf 15301640199) (lf 918828892453707908) (lf 918828892453707908)) (lf 15637717129) (lf 6510223437) (lf 2056419)) (node (node (lf 86321931657363) (lf 126455917625396) (lf 86321931657363) (lf 86321931657363)) (lf 1369121227842879504) (lf 8389402717) (lf 8658067553)) (node (node (lf 102814874558611) (lf 16912449615) (lf 102814874558611) (lf 102814874558611)) (lf 1531963) (lf 6913024035) (lf 3391797)) (node (lf 123705863905425) (lf 1614019) (lf 16040943787) (lf 3408231)))) (node (node (node (node (lf 2483101701) (lf 3473779) (lf 2483101701) (lf 2483101701)) (lf 55528357404707) (lf 4765294601) (lf 139104127639725)) (node (node (lf 2214731785) (lf 117657945423896) (lf 2214731785) (lf 2214731785)) (lf 26941055131685) (lf 186923151409172) (lf 8389615707)) (node (node (lf 84023517438318590189256710) (lf 13893058618) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12148170915) (lf 1826911) (lf 3326221)) (node (node (lf 8117288054694580748428) (lf 138553901154406) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 68723570860061) (lf 1062977070778040484) (lf 3260743))) (node (node (node (lf 581639) (lf 3383707) (lf 581639) (lf 581639)) (lf 15369412773) (lf 1925315) (lf 69826438324327)) (node (node (lf 1543675923) (lf 123155772080156) (lf 1543675923) (lf 1543675923)) (lf 792728653582860428) (lf 999917878962077846) (lf 70926889607261)) (node (node (lf 31337759301653) (lf 2031808) (lf 31337759301653) (lf 31337759301653)) (lf 11363446580124630417428) (lf 140202699612375) (lf 3424537)) (node (lf 14966595743) (lf 106115691405487) (lf 128108608413863) (lf 3473749))) (node (node (node (lf 24740957888517) (lf 1572871) (lf 24740957888517) (lf 24740957888517)) (lf 15503646887) (lf 8707854109071898083468) (lf 13577380158383141290032)) (node (node (lf 1677893651) (lf 16644407340) (lf 1677893651) (lf 1677893651)) (lf 11879702695) (lf 14832853147) (lf 115457138711704186097745982)) (node (node (lf 972861642219094152) (lf 16913031292) (lf 972861642219094152) (lf 972861642219094152)) (lf 93696104730988573316399126) (lf 123710025179297) (lf 3211559)) (node (lf 10625756950164884652048) (lf 9371806279240076607646) (lf 136355080093924) (lf 3490145))) (node (node (node (lf 647199) (lf 2031623) (lf 647199) (lf 647199)) (lf 127555161342088) (lf 123709085556881) (lf 1728691)) (node (node (lf 99516339658901) (lf 102266795671606) (lf 99516339658901) (lf 99516339658901)) (lf 12953460909) (lf 8389369933) (lf 3252619)) (node (node (lf 120409073868947) (lf 123159664394326) (lf 120409073868947) (lf 120409073868947)) (lf 94905178124557991190806554) (lf 15369789603) (lf 3522869)) (node (lf 1335331) (lf 1613893) (lf 8389501035) (lf 3359083))))) (node (node (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (lf 87650737709102135901454371) (lf 6778560517) (lf 8389501029)) (node (node (lf 1433745) (lf 17046757502) (lf 1433745) (lf 1433745)) (lf 58827831877675) (lf 745555) (lf 7986798679)) (node (node (lf 810731505810817156) (lf 117659958689846) (lf 810731505810817156) (lf 810731505810817156)) (lf 1466419) (lf 123709890977949) (lf 3416479)) (node (node (lf 85837127663781805736280084) (lf 139652339056726) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 855786745484361882) (lf 1876069) (lf 3522871))) (node (node (node (lf 13221568645) (lf 3449251) (lf 13221568645) (lf 13221568645)) (lf 55528894275589) (lf 647245) (lf 1135037413930598604)) (node (node (lf 5436219409) (lf 138548666662936) (lf 5436219409) (lf 5436219409)) (lf 59927477723173) (lf 12618104422856248672326) (lf 8255266875)) (node (node (lf 118208171548823) (lf 16644522042) (lf 118208171548823) (lf 118208171548823)) (lf 12550824099) (lf 69825498701855) (lf 3293455)) (node (lf 4228128799) (lf 11658900734477227884572) (lf 1892455) (lf 3457353))) (node (node (node (lf 1122313) (lf 3539327) (lf 1122313) (lf 1122313)) (lf 125906229436549) (lf 6241755205) (lf 1076488969238724782)) (node (node (lf 12013707411) (lf 139648446742556) (lf 12013707411) (lf 12013707411)) (lf 1062946280693858444) (lf 136904298930329) (lf 14020102025498287898684)) (node (node (lf 10330428900450345598996) (lf 14362001475) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12148162708) (lf 1843297) (lf 3244315)) (node (lf 14966579351) (lf 140200686117047) (lf 1071984270166769830) (lf 3424599))) (node (node (node (lf 95117487743109) (lf 1695751) (lf 95117487743109) (lf 95117487743109)) (lf 11208532105) (lf 909391) (lf 1007715)) (node (node (lf 1946361877) (lf 12886376500) (lf 1946361877) (lf 1946361877)) (lf 16040452267) (lf 1810525) (lf 140204511707326)) (node (node (lf 32437539397651) (lf 15034081376) (lf 32437539397651) (lf 32437539397651)) (lf 855784546461073558) (lf 1013431976446263456) (lf 3326251)) (node (lf 123708011454623) (lf 106115624206496) (lf 7181459499) (lf 3375461)))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 1204359) (lf 1204359)) (lf 11476983971) (lf 125357547602052) (lf 8389500973)) (node (node (lf 1433759) (lf 100065759117336) (lf 1433759) (lf 1433759)) (lf 129205167038635) (lf 14698602707) (lf 2040040)) (node (node (lf 30238247673875) (lf 16644489270) (lf 30238247673875) (lf 30238247673875)) (lf 3557187603) (lf 139103322218653) (lf 3514795)) (node (node (lf 88521223397517) (lf 138553498501216) (lf 88521223397517) (lf 88521223397517)) (lf 1126002723126591642) (lf 13134568226422340206628) (lf 3522875))) (node (node (node (lf 11074183301) (lf 3391869) (lf 11074183301) (lf 11074183301)) (lf 15369281699) (lf 1695949) (lf 1135037413527748780)) (node (node (lf 11879456909) (lf 100066027552796) (lf 11879456909) (lf 11879456909)) (lf 90673421238059478307602444) (lf 122610110882003) (lf 16980598971)) (node (node (lf 118209782210711) (lf 1597632) (lf 118209782210711) (lf 118209782210711)) (lf 31339638579221) (lf 105785658228184424664121374) (lf 3391763)) (node (lf 4228112407) (lf 69823216705591) (lf 108203214782563847118798918) (lf 3244363))) (node (node (node (lf 84122371432581) (lf 10470088732) (lf 84122371432581) (lf 84122371432581)) (lf 10846928735012479320070) (lf 15906513101) (lf 7449976913)) (node (node (lf 14161207443) (lf 12886310956) (lf 14161207443) (lf 14161207443)) (lf 7449485359) (lf 136354476007576) (lf 16980590812)) (node (node (lf 88520954929289) (lf 15301640259) (lf 88520954929289) (lf 88520954929289)) (lf 34638441930791) (lf 12986944728738600452128) (lf 3490077)) (node (lf 53328528793629) (lf 105015911309471) (lf 7047274597) (lf 3211615))) (node (node (node (lf 112711552966797) (lf 14362402902) (lf 112711552966797) (lf 112711552966797)) (lf 15637733513) (lf 1958095) (lf 811059)) (node (node (lf 29139004465157) (lf 117659824472116) (lf 29139004465157) (lf 29139004465157)) (lf 1450033) (lf 6241869853) (lf 8658083965)) (node (node (lf 10404369013426501148690) (lf 15436734566) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 104465886920854) (lf 7181475939) (lf 3178801)) (node (lf 106113677893777) (lf 581699) (lf 15906726059) (lf 3506533)))) (node (node (node (node (lf 1597603) (lf 3359091) (lf 1597603) (lf 1597603)) (lf 8338730055520019054755) (lf 963883583311200390) (lf 68726792233005)) (node (node (lf 1187857) (lf 13087473688) (lf 1187857) (lf 1187857)) (lf 1053937981860438178) (lf 6241804309) (lf 2056315)) (node (node (lf 47832446984211) (lf 12482797626) (lf 47832446984211) (lf 47832446984211)) (lf 3959840787) (lf 1135030266232520860) (lf 3178761)) (node (node (lf 121506840682637) (lf 138553766936676) (lf 121506840682637) (lf 121506840682637)) (lf 68723570860085) (lf 13134568226422339960868) (lf 3547567))) (node (node (node (lf 73735) (lf 3506557) (lf 73735) (lf 73735)) (lf 11611185285) (lf 1794255) (lf 8523735143)) (node (node (lf 11879587985) (lf 13087506460) (lf 11879587985) (lf 11879587985)) (lf 130303739125925) (lf 999917878962176198) (lf 16846250171)) (node (node (lf 7896026205551422750854) (lf 15033958496) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 31339638464533) (lf 140202833862871) (lf 3326231)) (node (lf 10805829787) (lf 69823216672799) (lf 128108608643239) (lf 3375445))) (node (node (node (lf 684626317392527492) (lf 12214919222) (lf 684626317392527492) (lf 684626317392527492)) (lf 15503515811) (lf 15906611405) (lf 13577299093589848621104)) (node (node (lf 1220629) (lf 123156845821996) (lf 1220629) (lf 1220629)) (lf 7449468967) (lf 14967087323) (lf 115457138711704186634747998)) (node (node (lf 119307817394325) (lf 2031683) (lf 119307817394325) (lf 119307817394325)) (lf 93696104730989123407855654) (lf 123710025212121) (lf 3244321)) (node (lf 53328528777233) (lf 140200551833775) (lf 15638257893) (lf 3375457))) (node (node (node (lf 385041) (lf 15301927012) (lf 385041) (lf 385041)) (lf 96768164659336) (lf 794705) (lf 2056403)) (node (node (lf 99516071190675) (lf 16644472884) (lf 99516071190675) (lf 99516071190675)) (lf 11879702701) (lf 6510321693) (lf 3162371)) (node (node (lf 120409073885339) (lf 16913129596) (lf 120409073885339) (lf 120409073885339)) (lf 94905178124558541550665770) (lf 106993846205060452603936802) (lf 3424565)) (node (lf 123708011454617) (lf 1630403) (lf 9224444023324234498218) (lf 3424615)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3506547) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 55528894275619) (lf 1477237857751449668) (lf 139104127590605)) (node (node (lf 3288473609) (lf 123155503644696) (lf 3288473609) (lf 3288473609)) (lf 59926672416811) (lf 186922480205844) (lf 8389615675)) (node (node (lf 84023517546408279781031942) (lf 117660227125306) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12148170899) (lf 53332690034775) (lf 3162383)) (node (node (lf 990879889489084564) (lf 139653412798566) (lf 990879889489084564) (lf 990879889489084564)) (lf 33538661785629) (lf 8707908163813707907236) (lf 3342663))) (node (node (node (lf 1122439) (lf 3408255) (lf 1122439) (lf 1122439)) (lf 15369281669) (lf 1925339) (lf 69826438291503)) (node (node (lf 1812127763) (lf 125354795368476) (lf 1812127763) (lf 1812127763)) (lf 1062946280693907620) (lf 999917328870719638) (lf 14020102025499227553884)) (node (node (lf 31338296188949) (lf 16913006716) (lf 31338296188949) (lf 31338296188949)) (lf 11363464594523139899412) (lf 122610245099679) (lf 3473689)) (node (lf 10671579287) (lf 106115691405471) (lf 131407143297191) (lf 3490133))) (node (node (node (lf 42334217805837) (lf 1572999) (lf 42334217805837) (lf 42334217805837)) (lf 127005875298467) (lf 1695823) (lf 1007735)) (node (node (lf 1946329107) (lf 138550008840236) (lf 1946329107) (lf 1946329107)) (lf 12819243183) (lf 14967070931) (lf 115457138711701987074490430)) (node (node (lf 972865490711134344) (lf 17047249022) (lf 972865490711134344) (lf 972865490711134344)) (lf 105015642841255) (lf 123709890961569) (lf 3227943)) (node (lf 88521357631641) (lf 106115624206496) (lf 1925227) (lf 3514795))) (node (node (node (lf 647215) (lf 2031751) (lf 647215) (lf 647215)) (lf 127555161325704) (lf 123159329751244) (lf 137454121795762)) (node (node (lf 99516071190661) (lf 12886392886) (lf 99516071190661) (lf 99516071190661)) (lf 11879686289) (lf 6241755165) (lf 3285391)) (node (node (lf 981871590655615122) (lf 125358687682646) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015911276715) (lf 15772475619) (lf 3359031)) (node (lf 2617548835) (lf 630853) (lf 7315742765) (lf 3391851))))) (node (node (node (node (node (lf 1204357) (lf 3375473) (lf 1204357) (lf 1204357)) (lf 11208532131) (lf 6778626117) (lf 7315693645)) (node (node (lf 1695889) (lf 85772107743256) (lf 1695889) (lf 1695889)) (lf 10994736874783114616866) (lf 679955) (lf 7986798647)) (node (node (lf 810733704834072708) (lf 123157516910646) (lf 810733704834072708) (lf 810733704834072708)) (lf 3691421747) (lf 139103053766813) (lf 3449251)) (node (node (lf 85837127663780156267462668) (lf 125359358771296) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 1126004372998078634) (lf 57731139018789) (lf 3359035))) (node (node (node (lf 10000375941) (lf 3187075) (lf 10000375941) (lf 10000375941)) (lf 10773132750418740527108) (lf 745551) (lf 1135037413930598572)) (node (node (lf 82209907429036952849055752) (lf 139648178307096) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 90673421238059478307651620) (lf 12618104422856248672278) (lf 17114833147)) (node (node (lf 118209782161559) (lf 138550948364346) (lf 118209782161559) (lf 118209782161559)) (lf 12550824083) (lf 69825364451415) (lf 3326223)) (node (lf 6375612447) (lf 1564735) (lf 61029942616103) (lf 3490121))) (node (node (node (lf 1677795333) (lf 10200743943) (lf 1677795333) (lf 1677795333)) (lf 1368103) (lf 100344827939109294114897932) (lf 1144045712696787118)) (node (node (lf 14161191059) (lf 98967589650476) (lf 14161191059) (lf 14161191059)) (lf 1433647) (lf 136354476007638) (lf 139105067180253)) (node (node (lf 10330428896601853558792) (lf 14362894422) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 99517749035156) (lf 53332690051153) (lf 3326235)) (node (lf 14966841503) (lf 140200686117039) (lf 1071983720075411622) (lf 3473751))) (node (node (node (lf 95118293082253) (lf 1105999) (lf 95118293082253) (lf 95118293082253)) (lf 15637733541) (lf 1712335) (lf 1007699)) (node (node (lf 29138736029701) (lf 13087703092) (lf 29138736029701) (lf 29138736029701)) (lf 12819226791) (lf 6510321755) (lf 140204511576254)) (node (node (lf 50031738724379) (lf 15301640271) (lf 50031738724379) (lf 50031738724379)) (lf 104465887019174) (lf 1013430876934635680) (lf 3375405)) (node (lf 88521223381137) (lf 12953452704) (lf 109412288176133265261609002) (lf 3391845)))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (lf 12013854883) (lf 1630279) (lf 7315497005)) (node (node (lf 1695903) (lf 102264782405656) (lf 1695903) (lf 1695903)) (lf 102816082649251) (lf 14430134419) (lf 2040024)) (node (node (lf 30238650343447) (lf 138550679928886) (lf 30238650343447) (lf 30238650343447)) (lf 3959873587) (lf 139103053652125) (lf 3522821)) (node (node (lf 121506840682651) (lf 139653010145376) (lf 121506840682651) (lf 121506840682651)) (lf 9224227823600260169882) (lf 107598382910851810972958756) (lf 3326269))) (node (node (node (lf 13221666949) (lf 3416479) (lf 13221666949) (lf 13221666949)) (lf 99517413499043) (lf 1679555) (lf 1957999)) (node (node (lf 10805715081) (lf 102265050841116) (lf 10805715081) (lf 10805715081)) (lf 97318390292645) (lf 119311441748119) (lf 17114816747)) (node (node (lf 6715326495144419672198) (lf 1572943) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 29140480991253) (lf 105785658223678075989245982) (lf 3424531)) (node (lf 6375596055) (lf 69823216705583) (lf 108203214782563847118798886) (lf 3260747))) (node (node (node (lf 9731907717) (lf 11543830572) (lf 9731907717) (lf 9731907717)) (lf 10847144907794593103878) (lf 14832738501) (lf 8657952849)) (node (node (lf 12013756563) (lf 13087637548) (lf 12013756563) (lf 12013756563)) (lf 3154468903) (lf 1794139) (lf 139105000063196)) (node (node (lf 119307817394327) (lf 15302418532) (lf 119307817394327) (lf 119307817394327)) (lf 31339772698647) (lf 12987084341976450695200) (lf 3522845)) (node (lf 53328528793625) (lf 140200551866551) (lf 860263) (lf 3277151))) (node (node (node (lf 918820095555379332) (lf 15033171975) (lf 918820095555379332) (lf 918820095555379332)) (lf 11879620745) (lf 1712209) (lf 679987)) (node (node (lf 3557007381) (lf 123157382692916) (lf 3557007381) (lf 3557007381)) (lf 3288719405) (lf 68725718605853) (lf 70927023841377)) (node (node (lf 87421711769747) (lf 2031695) (lf 87421711769747) (lf 87421711769747)) (lf 855784546461073558) (lf 6778806307) (lf 3211569)) (node (lf 123708011454621) (lf 680003) (lf 16040943843) (lf 3539301)))) (node (node (node (node (lf 873787397950718084) (lf 3391859) (lf 873787397950718084) (lf 873787397950718084)) (lf 1351717) (lf 1035941177349128326) (lf 139104127639781)) (node (node (lf 1140957193) (lf 10201194520) (lf 1140957193) (lf 1140957193)) (lf 1053944579064422562) (lf 6241689621) (lf 8523849851)) (node (node (lf 47832447049751) (lf 13087752250) (lf 47832447049751) (lf 47832447049751)) (lf 12282405043) (lf 1135028616763637916) (lf 3211529)) (node (node (lf 121506572181645) (lf 139653278580836) (lf 121506572181645) (lf 121506572181645)) (lf 33539064438813) (lf 130307766132901) (lf 3211591))) (node (node (node (lf 188423) (lf 3539325) (lf 188423) (lf 188423)) (lf 15369347237) (lf 1925327) (lf 7449927727)) (node (node (lf 14027202705) (lf 13892812828) (lf 14027202705) (lf 14027202705)) (lf 130303739125901) (lf 999917878962176150) (lf 16846119099)) (node (node (lf 1253401) (lf 15302393956) (lf 1253401) (lf 1253401)) (lf 11363464596172608782372) (lf 123710025162911) (lf 3375385)) (node (lf 10805829783) (lf 11732412989545260630046) (lf 131407277777095) (lf 3391829))) (node (node (node (lf 1155085) (lf 12482723847) (lf 1155085) (lf 1155085)) (lf 12282355879) (lf 14832738445) (lf 13577380159482921353264)) (node (node (lf 15944596496403) (lf 125355869110316) (lf 15944596496403) (lf 15944596496403)) (lf 7449600047) (lf 14832853203) (lf 115457138711704186634747966)) (node (node (lf 720660063086346376) (lf 2031811) (lf 720660063086346376) (lf 720660063086346376)) (lf 93696104730989123407855638) (lf 123710025212065) (lf 3359011)) (node (lf 53328528744465) (lf 140200551833759) (lf 16712016103) (lf 3408225))) (node (node (node (lf 647185) (lf 15435874311) (lf 647185) (lf 647185)) (lf 127555161342116) (lf 663569) (lf 2056371)) (node (node (lf 99516339626131) (lf 138550545711156) (lf 99516339626131) (lf 99516339626131)) (lf 106114751783085) (lf 53332555702301) (lf 3195139)) (node (node (lf 102815008776339) (lf 17046683727) (lf 102815008776339) (lf 102815008776339)) (lf 94905178124558541550665754) (lf 15504023779) (lf 3473717)) (node (lf 123708011454609) (lf 1728707) (lf 1941613) (lf 3457383)))) (node (node (node (node (lf 9463472261) (lf 3539315) (lf 9463472261) (lf 9463472261)) (lf 29140078338053) (lf 1477237857080344584) (lf 139104127590573)) (node (node (lf 5435957257) (lf 125354526933016) (lf 5435957257) (lf 5435957257)) (lf 24741897609229) (lf 1531274456344330260) (lf 8523833451)) (node (node (lf 100615582834835) (lf 123157785346106) (lf 100615582834835) (lf 100615582834835)) (lf 12550856883) (lf 69825498701915) (lf 3211535)) (node (node (lf 990879889489084556) (lf 16913465468) (lf 990879889489084556) (lf 990879889489084556)) (lf 68723570810925) (lf 1044961022799544484) (lf 3375433))) (node (node (node (lf 1237127) (lf 3441023) (lf 1237127) (lf 1237127)) (lf 99517413499013) (lf 1053962173398220994) (lf 110621361574202983892762670)) (node (node (lf 82814444134824463330082835) (lf 126454307012636) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8707655931444491223180) (lf 136904298930391) (lf 14020102025499227553852)) (node (node (lf 31337759285257) (lf 17047224446) (lf 31337759285257) (lf 31337759285257)) (lf 11363464596172608667668) (lf 140202699579551) (lf 3490073)) (node (lf 12819095707) (lf 140200686117051) (lf 1071984270166999238) (lf 3539285))) (node (node (node (lf 9887797112474236461060) (lf 1597447) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 127005875364007) (lf 663631) (lf 974947)) (node (node (lf 3556941843) (lf 139649520484396) (lf 3556941843) (lf 3556941843)) (lf 16040468655) (lf 14967070875) (lf 115457101795695841518534718)) (node (node (lf 972865490711117960) (lf 14362001487) (lf 972865490711117960) (lf 972865490711117960)) (lf 105015642841239) (lf 1013431976714764496) (lf 3309863)) (node (lf 106113677910173) (lf 12953567408) (lf 7315742819) (lf 3539297))) (node (node (node (lf 9961593105864873607174) (lf 16912449543) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1400875) (lf 114912791199888) (lf 8523800679)) (node (node (lf 99516339626117) (lf 13087719478) (lf 99516339626117) (lf 99516339626117)) (lf 106114751766673) (lf 8389369885) (lf 3293443)) (node (node (lf 981886983952621714) (lf 126458199326806) (lf 981886983952621714) (lf 981886983952621714)) (lf 105015911211163) (lf 15504007331) (lf 3408183)) (node (lf 2886000675) (lf 6778626117) (lf 68726792478821) (lf 3441003))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x94c5084b1d82221a241ab4b1b8c0a265a58cc4110b612c5e17f82f7012526ce17989b300fd2c563f5858a9627074c2a94a5b8d7a1fae52d87ea8e771cec41287d9134d1d06412873a8e231c443a0471f8e3e01fa588c411161f15ac2d64b0d93860cf20e0c3a707c905fe0e0817e9617096c1b34b01889a112c3684afb8cee0d0a542c23b0685151e35389a10d4e151c515c997135b176434645478d4e26842a3868c934f11d42a9481582560daa2a3c6a70a8e26823d6c7ad08551c4e4f887b68e1315ac2c545478b9210042a386a70cee1a3c1a2834301aa085c38986d109ca2bd43dd87090fd616442b585d713391c4e200888512ba17dc2ca87eb0e121eec2508afb131e13d44d688c48a8f1a9c4ae8979150a1ab449486a911f20c244d089a70a8e229c075893f0d1a17644cb84010e261fac38487770f760cf457a822109ca2b7c46f47138bae26742ec89970ad6172458085910c460bec10b86d108ae0b122a3c6a71342151c4ce87058bae1a322a3c6a713421a3435388f913422c2c2618985098a263c356892906121a542e485470bb2265a2a3c6850822120c200856b1456205440b87130e0a1e7c3da87c3083a12642a384a496171a9c34789a09613049c25c4b078a920512582c4010ba2165256cc0c915b12c0e0778af69603237c568c60915a12bfe2c8866b09392bf628d854c95f712fc4c28af9880228f257bc4f515eb10042504af3874e0d9a578c4c30d1d2bbe262868e95db085c19d4aeb8baa166a574c0eb09392b9e1bb82ad074e2b9617683dc95c707a43688ae188b2068a0a6c14d04e9269e4bc895d07260e4446288df134e2b7e31186d08f5f094c1b346fd88561bf43d74add80da0b1256dc2e1041a0a5a56cc1bd02fd1cfe3ee873e95af196420e862f081e171a56ac23d04f2166c2cf8451004a102a569c12706d52a0e34e86ed075a1a0c54186be95a317242c585950ad608842eb88d8959f175413b4acd806e00e41ac4acb8b1a199435f4ac981d60cfa3e0c83b0f812b1e18f83b907112b161cf8336958711542f6843e9583030c55fc4db02f92af60f8830107c92aee0dd8ab9816a024a149c6a70aee190430b85c10dca17d42cd825504b20efc11b8292956f14c424684b4956b048c04949ed93da1e1a41cc83910761dc2559c5f10cf92ac605a82df01252abe31a85210db52ab641486f6955711e432d4aa98d2e1afa553c82510612a9624184a68dbb107c04f841c8db71b7432e86da95471a8c1ba4aa18cc619a436c41eb83d207ac49a4a9f90621ee641287b8953b0bec5484a9b8d060eb41ab474d8cd21b021e6c74d012605c41e683888e9b0a243a64a998c6a19423d5c7ab08551d361e583868e1b1c343a64a9782e207221e9c3d107a6024a54ac5350dcd2a4e1d6893e952308a413a4a8f8e261e1c1bb4a8d85160e32381c7030f61293e1dd8a4e9517148436c4a6f836a0e241c681b914dd2a2617a8092950f0f3c1b449ad868a0d0c07b89ac94a31c145284a858d521aac21f4a838db22a064ff882a94ff0f8453ec3c70792024a103c27b040e09f253dc6f309e6154a53cc3b906d129de12b809294eb27ac24e4a7393d60cf2538c327064a005a537c2e3012529b62bb859894d7187c2cd4a69845e0d0a3a5c82f0e95299e2fb8a6589ca1b22531c4c50d25298635386c88f3720143cd438f8d660e3a52fc9cd0b61297634e86c094b7203c4194a5984a60c841b5425184a209d252bc1f5098a057252ac3c50dc9294e4e1859094a31f5c2a94a4f877a024a526c7eb101e1eea525c25707820db2524ca070a99291e16e81b90125291617c825704f51d3e388874e8ed3203c3b44a4385f2024a520c8090fcf20bc3f34a3f84560d0a51ec483093928ee1d08a3989fe1b0a3a1c73110521d0a51bc553140f281c3db4a35863a03d41a24a3385f608cc13a4a318c3e1b2a517c2fb04e928b618c83429457120c33847e9904a1fa248bc91710b2005a514c23b0691289e49b81f5130d28962ec869294471b54510c9ff0fa9287e2d08a1d889e1b4250dc31d0689286633c859e942f07040be4a15875a1b62509c07f08561c7c41487aa94230d9c1b581c30261283e35386ca941b174c34647db8fba1f6a505c54f141320b4503c82f0fad28164e78808940727fc40347f5904a1fd23c2c7110f0928060b0837693ff20ec41c49fd862e0da24fdc6ad0cf91fc63f885ae93f315dc2ea85c08f0320943c049f7907e1f1641287c48ef71c443bd49f5828e27ce3b989f1905e1ce24f7c3c50dcd27b641d882a93d71ef43bc49e989fe1b024f3c21704f9279640a867093c7019c162479d8f3a1c9e03f87030e4d278627c854e93bf0e7c4eec221066d276e106826093b307940fb809293af0c24361833913ab1c1c41847bd8e1a1ef24e9c3090671274616282c104120a5a4e7c82f10591246248867c939b1f944e5c83b0fe11df641d877c8417082c2c149c98312061402d816502c6271e001807f0dee20a438f46fb80061be637d86f8938b16344e1c7771383203c3f549bf891a12f24dec307067126ee41787b69373000c21586f910421eb2383c7070ee926de34e86be936b20bc3b949b38e3a209c3b649b184660d0a4d7c37f058126b61158239002d26ae49089a98802126221dc43b002d269e283850f087d269612586370b5d) (q (ReplayFast.packedGroup 6 0xac03748278026203a412c687166d0a4e2ea82929047022453748218d122ab200bc871002d2076440881c9037212440d481990fa206240bc855102d203e42e880e901b214c406480190da20023ffc8790ffd1ff642687fc8ff721d43fd47f7910a1fda3eec84f0fb9207e017840a887f21a421f47ab90ce1eaa3c9c0330f250fd602183f487d321841f442e180820b8220ac4690829105e23484168fa321a43e8441388c20fb4209443f90c610fa00ac015087d002e005843e8027004c21f40179296005a40ec95b002d206e44a80169033255c00b481791fe005a407c92d002d203647380169003251c00b47ff92a6005a3fec8b5002d1fee4a780168fef257400b47dd919e005a3e8c943002d1eae4a080168f27217c00b44398872005a1fac3f5002d0fa61f4801687ef0fdc00b442f885e005a1f9c3f3002d0fe61fc80168e031e4c38047918f261e423c7c7930f1d1d863c987608e8f1e4c3a347358f261cd238dc7930e3501fe3e8807e80071f440014575904215d23aec8210eb91e6641087988f2b20a43d546f790521bda387c8270e1d06ce3ca81b2814f1e54053401d8f2a00723b5c7950ed51d464128750817f209405f47a3904a1e8a397c82f0e5d1ca641787288e4320bc3904789905e1e2237fc7dd0dfd1f263ee87c88f4f1f743d3472b901e1caa3f1c80f10191f8640787f68f4b203c3d2472d90761cb2102c83b04091a2e411868a8ce3206c33847b3903a19c23abc81f0ce11d4640c86708e5f205c33845e78ffe179a396c7fb0bcd1cae40085e68e531ff42f345758fc215d2392c7e30ae9111e3d98446840b1d5c10241b38ea206ca05fc72f017d1c8639680be814f1cac053471d8e52029a03fc72500fd1c3e38e807e8e171c8403f401d8e1e007237fc70b0039000e37f80028e031c040014b3787fa2cda4e4c397139129c621c8a7096bf1a145af4b31806e2cc256ac00b15a90f3618f83cc96830bfc5ce4a6f811e29ba557c6f1155d2b8e2878ae2934b1a1c4d2459d8baa167254dc30f1535093601c824c823300dc08c424f8072093a2bac3f10ae918fe232863e8a5f118c297452b88c614aa296c4630a59012e01a804a882700ec209411d806e047208dc03702352aee01e8b40956311b45584a6988d62aea4edc31b14d1102e1f9840a80ab00f402a447f88ce11fa23ec46708f904c601f8130826b00fc09a412f807e04ba170c2e113b51916236864484c30104130454388d6150a249c3f7092510361f9840c8c8f11b4323464988da1922105c3f90415160e1fc85828a8311ac2a0441587ea105220bc3f5082d04ce01f813296af0b945b84ac1807a2d5a0c9c19315812f3631a8bcb8ad616ba5e4cb330d812f1e1e283e4978b14d42b04aad89060444253438b871601fa398c003155a1cc23bac4ff0ee91bde37b800297870a5c15d4bc1809e09d23c6c7950f191e1e41d8786948f02d45234bbf8cda16325dec12b06d1279641d89e49777000c2ba87010f261f8a5dcc28b070d1d9635a83868e0703c437cc16b00061be43a2437f86fe0aea215c42b0e061d925dbc12d06d12ed633b86e689b3136426a86e696532ca419c4bb388aa115c1604bb197061b9c12b8baf8cee0d9a592cb250d812a9e48d8aa6975b1ad41468386842317a4372420f8422083c33e4bab87420e544574ba397460af25d4c2fb07cd14a6294852714251d4e3a9807e8833152c20c84a483b301fc0ec87538e3a209c3a94ba7810a020c1ed4ba58c821b923bac3a101de1dd2402c46b08ce1592391c6970d810e2e4028722870b0e2c33b8384974717dc35e4ba188aa1442538c4db174206640358a709743136426d8388973f247c494852112392e760fb83e697371a5c36c4b99877e0f8a5cbc1cb07c51fc641d87f08a2f060428b4b95824212da2cec2370aee16725c9c48309352e46012859e94ef0da41b3812314ed2e3e12b8366971b07a40fa85149717070c0494b8989ae135425a4b8787860f040494b858602290a5c1c6e90dce11b433b85f106ce096c3224b8187aa0f5c0494b7f80a602e25bec65f0b192dee180809296f3120c2544b77887a14425bac4750cb5146612c86430b81145628c84310a292dce331866116a91dd63ba8338954f216404947758eea2a9c360432d8cde0cb424e4b718be60a525b7c22905160aea5b6c28b04292dae184839506791476244851d09492da634b86ef0db12d9e03381e703451bd641386f500052d96164865296c703ac07781d896c3042c2544b5f8b9e10445aec41d094a2d6e3e0879e958719d41fb86cd0d96135c5614a51897212ec2468542905b29444164b5985f60f7a5abc0af0042054c02a4b5586722d4e4f5849a96a31a745a7c4f90d811ec63d8842a93e303ac5a6477381d613cc0a489f10ee52d360a489f306712d2e24780d286cb0d94132834696932cd454f86c0968f1ad45634b45872a29725a1c0eb02912d060128054967f011410b8274967b1fac2c64b3b8906100424e8b39949a162a59bc5cf08062cdc2d885ad049218c44dc4b378ae215cc4dc4b3589e6126a599c66709352cc6087810d138d2cbe183833a93a70e544e94b2d848e0daa384c4010e111ede23a84228ee71dcc3db8b2b86762ca6337849a964f1b0c592ca9f09352c8e25f868e9637176458d4b218d7e2c7e502865a9423) (ReplayFast.packedGroup 6 0x2c7466088208be3172407285f10bae17644cd899519d23382675c1c3025d33a6200856b0d0a104459d8a3d0f6a1eec4e587a50b5a193420e4ce7846628b2672c02d020129e618f8a7899c32c8c4c145f1931a13d40e980e50b9217c448785d70bb2266c4ca84750ad61a1c57a840119c21ed43dd87b906e2272c3d289c10fb223dc49e84230b16154c02286090c9623742d782471465338e2d7866b1825338627a80e519c22bd22f8c98d09ea074c07285d9132a11d457a8a070a9a154c28d86f1127a268c1e286e70dd219dc2f883670b720ba43224ce18f7e1c440e98149028a1ee43ec87bb13821ed44e584f50b9225cc4ac84010092011c2eb899b08ea15ac34385530b1626942c8864b166207f42d74cdf836e04ba66ec0cb0269336e33486d6956b2e1c1b3836904be2ad266cc31706d51226244848b1371148e14882148227284c3d685230df6044c5524cd7993609041a48679063a0c6c2d0802f122d335636a8cd394061942668caa9140a194a667c6c1153e2e4a3a0c7410fb1286e48b8c711435333631785ac9997270441986be99931a0429086d4998f1afc5028650998b128461c83fd14251d1e24e87138e26051a2f0c58b0cd612620b5c37506ee17840b587470f61330e25e812f03860f82660c7c90f05288e511854a997f0d141a4831d0636090412287dc997b2624591897e997722a45f087dc994b22fc07f8ca4997322b407f8816994f13cc65386bc996f1e943dd4cb593d228246574cb3863a0c6c40c4cb188f2075c53d4caf88ea074c53d4cad89e611d435e84230f4620c260ac31718120d14016822f182932ae5c383e099531ee43f485950b16085c335834901aa12721d5c3ab07521c2a653c8310f721282652c8bf01ee1ffa4f1c2ff13c5328e243849c99430f841f382ff14f9327e18a84870e5d27a634e839b13d131fe187810f18fd32763d6856f0df531be1a18349063a0c6c6374c9b84820d0a641cc8307b9326618e881a992f0e544724c95875a1b5a649c4850931324631986d6991f0f141b44c8d88be118c2a54c8b863a205a644c45f08ca1942643cc2918b6284a642c967129a21cc5094c8393c62e1a640c5350ac531fe1d5835698a330ec62886070f2931f618b83c506cd1c0630385f90b121ec4380848701b6127263dc975002a002c009881c97b31aac354889900162f6263cc3fb0b4131de35486ab17d1203635486ab1019209e41388cc98eb0c245f24c73876a0ecc38f4c7181ee31be07f891697b3226435486ab17b131b60ea855298d703dc07f881a98d3139c2a74c67862e0d12632c3f707f219f2631c4450f29318623984f10a95111624d84450939317e37b875a8a5713442954c5d874e2fe262dc3ef07d6127262cc61f0d9d134624284d1093530de35181af186d1d4e0d281a70db1076e3a981da98af0fbc1f889e498ab1a8c2928c3698a71a8c1d786390dad314661d8595080e1e52627c62f0b81313611f83489897181c3d64c49878a0f825fdc1d309ea11d45fd4c47842e3022622c1c117f1310e004810498831f8c3bb4c3f8a3630f631a867f0da930ee2fc856d0b1930e624284e7093530de1d886d8986b01a44e84c338d022602618ca030ca50de60b28378985f0f9c1f083c3162d30ae4c48c2b12fd2fa64988be8985b24d425f89329857120c6094bd380162f4a614c037006a051a5fac5fd17e9309e3f387a0984b1fbc2c8480d91d62032611c10b028d30862f48644983f0d9c1b581c3183b03040984c1b920600540058013102d30663e08736982f29043294bfb97f6196260ac0f7101d304e07284f509353046066867c981f1a8c5454c0d8aee174c2cd4c0b8d462fe2604c3170685301e2df85c305d2191a602c0f11371300e36a89f70949300616f864497ff10042c84bfd89ce13c43d84bfb90221f6c2a94a8b8d022a2a5fcc67f0c6a1b5a583c11109061dc43bc87c10e7e1ef45834bf78ad616c2583c821160e126a5fac60f17d92f560058bd497e71aac3664bf1837e071c2714b7180162dc25eec97117b92fbe4b888db17bb2f7c5ee4bed8a3e14945094205850615cc102474380161d0a5f5c4870935203600a8013001620325f4c0150026002c40748278d9a1aac36886230c3624c45ef8015104d2f6e44c8bda97cf03fc07b881897af246c5eb4be581d60ce25f1c60916091cf63d2873c97af2f7c5eb4bdb97be2f6a5f0c31d01ee0d123b1c0030ec60a1a5efc6cd0da21aa4355862300151d0e00980150fb9046e05e816b0e86046a5eec6cd0da21aa4355862316e12f6e36686d10d521aac3118bd9802a004c40d4bd78d9a1b4435486ab0c462f5600a8013122d2f4e00a80130ff92f463e7852a979f151c3664bad963a20841d3851b0dcd2e7626986f896e300540098818938f0a044e34b37880612823cec4610f3a104a556c5d30aee29be2cf859b08a2102a4aec68306a9256e32085be92af06f4064813492a70bec1ee494f85161d9400a494b864e2eb40094947860e218c19c8943936a1dfa4a0c6b709c50e3e18f83cf071d24b61938325087123fe0ba86b7158d239e185830d0df520be35b882f0711233e18f83cf0d660e1a45ac2f705fe2256527809302e20e1241dc4db0d6e20ec434c3250719218e183835690bf0c1c1aa483b8d6e10e44178327071920be0bd84389053))) (q (ReplayFast.packedGroup 6 0x17fa6c2c7eb155117fe48981131b0a24741768109124e2c8c48f84f31b0e052439c89bb15ea17fa6c3c1cb07cd36161768113048a23ec088891313ea238c67e87138e2633f42418109124e2e4c59a84ff123e22bc6c1c1ef07cd33f606a8349068a0c7467e49f582220c1c07589f517c936061d383de9aff1f342964d7d878e2762118c23118dd35ee201849c825f14d425a84bb0cea123c09781c30dcd35e618d831d122d35de33784a89aeb1b64510854e9ae71a1c088841116f130c661886d69ae320f43f3858a9adf036c07486f69adb13ac5094d6b81ae1bea613cbf90c6a30c24d5ca8117f124663828922922b1f045bc4113911e35ac08988e290af162c613841c822704244938857122a2464346868f13561c142ec84c3098a1ed43dd89231242247448f87c113961e944e081129ad71a3466b85c90bae17644d58923124229343844d3d8212249c2ec8d3c9ad30424376892693571a342ec89ab0d1d359e2eb8635124526ae08489ab124d2ea60f48ba89acb1a6c3604d6393761262502c6bd140a2a626b0c40116b9357e3f087ba9abb146c6664d5b949a356a606cc0d115d091634685c90d1e04244938705135a248c49086050e121fb43de8245111e26ae26184c5123a247c27989aa848b1c14491868d135a248408489270c0a172438487ed0f7a100434782451ab534e652a86e90d6215025dac1b703762ed258fc1ed03be2e1c69c45ff935a248228ecb1f0d89044e20085cd0ad61a1420887090b22147436e85ad0b6218442ff8225043a0b540894b5381d62d4c41b88310ef61ee45944b5381d61d343608be50cce2d4a6adc109124e28f4250891d09e612fc48f4d59839604626abc6ed155117ee2fd86990d7d355631c863314252d2624184f316912d6e5ad841e9aa7120c0758b34941328243604d51804200b413c4d4f804a00c413c4d4d8bb208dc13b4d4b88ea173c54c4cd78212249c2fb860d0c0a232c66b89209a93175c2e24cb7996e108a6a3c47509e61a5c35e8831106620d43dc87e30fb6194465885530c7218cc09e81cf198932b630284010ba2329c09f8cac9a8b1e9c2114abb8bb20bec11b827d13c62aec2d14d438c0a174459041198c0a11d43848a7b0fb61fb205dc0bb023135063ed8419093134fe35e8a090a952c3e2e5867f0c6a2c3a5e6c5cb17992c463408635162134f63028920976b2ed41b44d3b9a0212aa69ccb1707bd34de205861d089e1b3c339859a9a1311d42a841098212244a638c4b9096a0714060812e8f031e0c3c087c9107e3422503ca070a9d3036638834497af303438ccbd70b31017e387871900bd34d627883fd18c234ce5038498965b0c145964d298d3e34a2698c483094934be20e85ad13961e7a625c5f9189534b631a8bf90db61a7c5f64d2b88ea15ac30383ff153229042c54d298d42284a693c52117da1e741ff841c9a4b20f442188410fce1e9c3f185910846196410b80451a470bb413a4d218cd616b268fc6a10da934763fa883f0da9279e4f385909a33044458e866f094d3426253866715152f5e018840a973f0c1c0758b0717c92d7e28d86e295f72f5c465446f878e1912084c109123a120c34685c908de247c2ec85d71242248c2b5840108ea1a14208841d16be1e7c28d8b9f13961a9c6664a438b5a1fe43fa87c9107e12943338cc882130424578888e8213290c08485f7135a248468c88fb0c120dc446588e304661ede57d86ca84232bd43dd87a50f6d042634682110212176449041098d1a1724237891f0bae248c23a87090fd2202c54c810884231a342e485d91242175c49182110fd21c22108c80b0fb211bc48f84750d1a17242d28a991252151c10888af03a613d42a6851b0dce1b8c1e38c208423246c42c86cd0a0e143c68b8bd514fa0842521c68d0b9211bc48f891b10b2245448c85d90bae248449184750ad6100468c88fb1a3a22bc68b8d090bee162c3f4880b153224a453f8a7d14852a663788a989a13246c36886cb0a0e143c6844d1d8d0e10042b5847501ca074c27a8af50f6a1efc3dd87b913961c444e087d9134a05240a2858b0aa601240238b310c9609242d74d1b93d62bd268cc2450d1a176449084010bae248c2b5846f123e11d42e4891b10b232ac45781d309ea2bd43dd87b913821f642c585530bee1bc4084ca0f1251040e0818007021132ae68b8cab170e290e0ef8a4307bd345e0f68d1586020f9a122c0d501d6319c4714231848a08c46384d1389ea33e6241849b19f21292685c411094933e64dd87c288df1a3467c89211646247423785f71a1534463e4877888df11bc2eb892288df17342374d0f81d6251a237c56b090611bc20084e51a1b162c2afca4d093111be2088685090615ac2008b3b0b161f943f687c10f4e12a4252841d083e146c23781390abe131444749ab890626aa685c91b0d961b4435586a90a122f52684c6a917a9341e2538c19028934160e981449a07113c2d14d018f921fe2122c345063a0c6c122834899f3246c68086ab0d5233e45ea85090da1340636686cb0a0633e267fc5e90d9533f611c822b122d333666686e299f71aa43654cf99236185c30e8bd499ef15dc2e14245848a245a67ac751106133ce4f58338982b30544664cf18efa0d52677c2e705d21b92676c22506752ee61928bb899c30c9c0b983889983) (q (ReplayFast.packedGroup 6 0x193e200856b0c9e1c22423c9ad113e1c14450856b0d1a172430288470de62274591889b08021c2434284110c9f1f9442b89cb0c9e16b2423c9ad113e181438288a10d1a1724423889d09e6379438448478c0a15ac4498847112e2c8c44d84010e12120c34284110fca1fb43f488570f82272c3de883108e211dc25484a50b5a12642fd81af0c6e35b26f3c2171bb137963f586c49bc70034002800f101d378601f804106d5377e1cd88b0848b074c27c8244860709dc6b483029bbb095c1ea83669bb71a1433286670b6234042544dd98c0a332c6d44dd784ee008c13d4a11864228426eac2fd009e374e11a827c8f5f0c843d74d8f84b60daa5a3c2190df503260648d8e912b0c7c1dc836906ce095c1298db705f60c040498895037a2d1c14a4dd1848e36526e7c23d04f937362798331066a1b1454f8b348ee71a5c302877299330d241a2822b047232626e5c22b04721fda6e4cbe11b8e005c51fc31b147d371e07f8dbc9b8b0eb46074dc3887a144a6e0c60519a136fe07284ff164936ee3fd80f7117932e6456881797c236ec18d8817197236f611c83489b7722b45f08343068a08ac65c4db989ca1b326c2c6051b0a36a26dbc09f07b936d66c4833c9b6723e41b889109b630eb46054daf85c60a526d6c8ef06e2241a6d5c3b907bd36a63028da49b4f1a0c639871f0a4a1b626d2c56b0b9616325e6c67f179936461918d909b4724141b888ec9b4323ac1b889029b232e1c6c84d9f9b2623f26c8cd9101253676236846b0dc5366e0498a7d07ca06ec3734d9983f20f926cbc30f075a0d6a6cac56b0b9616ba6c9c8e506e222426c8c12906d10fbe1f783eb093d363e0de813081cf039c02381489b1b14cc35886e69b170564010815c8b7716ec20b4d898ef21c1c3de88311791361e27f8b9287eb0c841fa4d79931e1bb44c64d6984ee02c413c4b4f8d2e2d3a559cab30c8d205619188149acf15dc11e822d07ea170a6b2c4010ba2196440489bb0fce2bfa6adc997160623e25e9c8b717a534ce699854a9807175c3484a4388221a042908a430cca19ac6014d3d92e2185c30e8b70957306d455c4c7b8d5a1adc63d4cfd92520e6c4624cd785c60b9c10a4c9d872e0dda4dfc43910020fd401f89be98df0054009800b087e0ca46324c3196661af2606c3c507bd2f2e24e866b0b152eae2c48701090a127250dc4750a95249e2b68c9c923b0c0417c8b870126048c1b644ef89de3592274c4e91233147c2a548fb8c860f1c37248e38246057242cc2cd059216ba416c3370cda164239bc21d0df5027e0f681df0125027604e809f0cb51c4e0f483e68bff0f141f083df176a2ac2237c4d509b211bc3714551813e026c2a8434d82122492089c41110ad04264898113069a24a43468d3d0212249c48d885917460f7c1f383c714fa072c4ec8d17123e22bc37984f908ea091641686c482331c1417d8ca104660d0c1a483df06362b041e3826104e9044e12288fb022604641b888e3122617fc46582fb04660d0c1a48d790042009c39b45ff848a23ec089811906e2238c084892707461c4c63788ae869b091447d81190bfe0d3434189190fe61a342e485d70bb2359c4918bcb124117fe6b4824511f61a0c08489270d2e1a346b385ff15021b5a48cc9cf12311c4e084892707460e7c45788e3045608e450d411982321c4a48cc68d0bff042449386971a7a1bb435f4231848e09e208cc9190212249c48985ff008a246c42c823111c60e7c5d588cb1a2e0bec1ef83e71b06072c0ef891f01260b9c13d8d4d0b92046449042318212249c489891d0d2e246c42c8c0d05da0bec17c83011196024c3768cd7074622bc11881df12420f842e583a7184d303608489271226247436985ff008a09141ef83e703720f6c1738a3304ea232c1158239074635e4606491d8bfe01141228109124e246c42c89290e26244c5d183e707be29f468b80ab115e2eac1d188e3119608cc39bca330e0a0b8415d47138e26238c347868d0bb2248467e8d890802356a389c24511f60c1c0898be50eee2704389868c8c071a6430186be8bff244c6188109124e1cdc42c891b174624a437685ff07c20e9c48e868c98630424493873710b2246c5d189290dda1a5c17d88cb0c1a0c0417c80930226072c0f281df123e22bc27c86bd106e1c44072814897470c0417c8a7d07c229a437386e90d5e286638286448ee7172c61347378ee6247c2ff8113048a23ec0848927123621641ef83e7074e072c0dc8a1914fa345c05788af01ca052439b87390efa26ec3f38b350cde19841aa824704f61c4e2ec871294330e9c48f8113026e0914084892712520f6c377808505ce247413b827b0046015248ec24511f61a0c08489270d2e172469e8d6718611dce0898109124e360c1f388af0396039427f81490e7226ec3f38b93123a12fc51286930e27362449045ff8212249c17685ff12261c4c4718bab1b06247c279839f1196044c075891b10b20f7c1f38d170396077c53e81490ee6024c4948739042e0b8c34b86ef139e2e8a389c109124e33f4389891d1646247c2798d8709422bd41fd89210bb208ec50c8a849b0f044c4898cfd05da1efc3888d8702911c4e4898cfd05da044c12288fb02221c4a6c4c5c90bae34f438489228bff044c2ff88e3048a23ec18382ed13e2361c48945ff99fa) (ReplayFast.packedGroup 6 0x2a64663880906621f9c6d44a0989f20e845048552980f17243464bd78aee16fc60384330bd22f5a6fdc043082937e60428055148937de5c38bb7012509e66b4805504f137d64d688f116b623ac42984750de228dc4558cab11c90f2e18f825707960d9a65bccb70931032618f8ac701920da26f9c50f0da137be11086091b49379e180804f04f92d6e5ad8da191ea0dc44864d9f83ae35525adc68d08ea368409b8d9f0de217242ec85d716b619fc31a8de706e221544848401146e34944568d171b760e9c5278c0b0211379e2eb8b5b0c6a19fc2ec85c908ea04dc6d08d9f0de2214c4788401146e22ac68b8dbb074e293c0848dd1981634962b588411a4a1f846e84dbb87be0f8417c809e827704fc6cf893f0e0a24e44d68937027624d423a86f1146e22c451f8be11b76203a09dc5cf0cfe2c8c4998b110822100409d4a438b9e18d43788a429bcb00240108d51005e09f42cf82db0aee098251bc1d309ea28dc6e1c0e515ed36ee6e388b09ab313d42a94a819502302a666ca4d160932b62bf82550b812fde2e68bf6942300445084c1d850a1cb258cc48f025612f251ec5cd0ad62c6248ac3ff080a26e2426c56b0b9a10046b98df10b21070e1b581c306cd04ee3f987f913761f2451e813b16f104fe4d6884d027e24da199c8bd01fe36ea09fc84d027e1a3c34685c90666245425f89fd0c0a24d42798cad080219943338d0c96f71acc1e786e493fb1bcc49a491586661c1434685c9109a04fc3028933122a24e2426c13f0d1a1724382833316f627f4302884d16463074666896d122a258260ec879122a21b25adc8f306e2242a48ac7090d0a33a420887e50276245251cc69d0c0a28e430288310fd21ee420080e5179521364fe868d0b9221344b28dad10e2046446a8c1d02122d6c45d8d171bdd30761df8de496b70e8c302869d080213fc2f047b389521f243d945e78c620a142f3484d8c0a30744268da1116e28fc5f08dc70fa121365ad8605183a1bcc382868d1ab222b445f884d06e22e8c6f788ab07ce0f7c04280af147e0efc130810904ea1a741cc8de69ab31bcc68b8def10f235641df8dc29ab317246ac83e09bdf29f46f2cba307bd2d6e3798b5b1b87042434e8cac9a7708cc1a44cff87ce0f7c1e3809e983b09141cd83a302122d6e35983bf1b3a37941ef49fd935a21d44b4890906e223c408c88d70c1a2e8c1f383df078e0efc4ec809f0212261c45e8399048909b624184ff01ca2c9a09fc9ad027e21d44b489951b8626b449b813f8d1a172438283331a7637cc13689fd126624e447e8685082204442008ce916f204fc5ad4a498a8a13224fec6a70d1e1a342e484bf0ab2146c49a8db908ea27f409f814114922bd24fec47508020844211813d0f461f642a64211880208422acc6a70dce1b8c1758cfe84db1a9c38283330ab227f418b826d1bba307467f86e2983b1a3c18b868d09620dac1338c0893fb1a9c347868d0b9224e4499856b097e24d423a840113fa108c09f8a0f0bee1c243f687bd1b722bd24fec4010f4226ec3f3858b0bee1b242728af501d623922acc5590e0a1a9c37386e307aa33fa2acc4a30e0a24e4353868f0d1a1724264851b08221a142aa86c9090617dc6f784a4804b009413a426d862e0d1418b8ddd0d4e3674382868f0d1a26b44fe83d7183a0dac020825304da09ac5c08df518ca009c26485590dc6191421e85ef092619f22acc55b0ab202e26fac6a7018e132433e85830bde17ac37185550d9127f618b8ddd13fa2e0c0e28c1c9be734ec49e4df18f921fb269dc68d06662dec69d8df1110225d453e8d170be2230a6f8c68f0d1a172438289ad0d4e36746e186cd0d9600f4020885510f213942fb845506e2214c51986290bd21b8c28d855510e211d4200870919521fb43ec87a70a9a05042114b5f8c5e2d7a586c60904422c346d24ded81ca33a269dcb7b066634ec6dbc2f907bd34ee3828ded0d1a17243698d3b0a8e1abc4ba899b121e191434383710dd223dc28d811911ba18246db8983082204442558def8f861f9c3844db792ea36dc3464d3b8e0a37b434685c91b3a1b9c372851b0c5e37bc4cd890f0ad634ec4c18db78a7e024c2f883011b6e230a69dc6870822044469d85ac9bdf36746e14ded8116220435386e519ff33fc3224b7b878a2dec6f4c03f1b3301041b64b7b878a1a3c6f68b8308d61a345bd8d99013e37a41f24ded878a02345258ddd0cee0c8c37384b102612dee3478b2316f602345258ddd1bd70c8c0984b7b878a2e0c235855b0a722dec5e34d99878a36645c1846b1bd53666042808d05f236626f5c3c50d1a2e0c6068de9860209ac04981c506d9091623a86f30489178636188310f721fa42f04de585f6213c5d14d7d873e088419e48478ba210043dc87e9108e2f2a666cba307be35f41f34847866a2c12199c89910920ccc4528dc311210cce4d6889f0e0a22844238333199a227434685c9113221244488ba31ab20f9a666c56b0d1a17243478b2311362cec666860511490cce06a83331932222a423c847114a37944484ccd88221a1424184010d4e15ac59d849d0bee1ed436489cb0aaa33326f2c8991092370e35387050d1e26b45d18a0f0d9a0f9c1ef84550aba0efc53e83c51a2e370c2378629023231ba6e1c4551b8535b637286e3038e1502449c5f70d95)))) (q (q (ReplayFast.packedGroup 6 0x25bc43d8955012a0c04027827d0b9211d427b85690b5e272c3fa8807107e2a6432c8c530e1e1db45fa82f289ef0cc45ad85450de22cfc49d813d132614844c081370da60d7c10a82530a360c04027827d10fa16ec58c881908ea172404a8257133219fc4b8896f10f6255426684b5090212343d185a107f600ac2048ae908fa2dc43da87b9017217744ff87d90396027c6298553118213dc5f647a392de21ec4aa86f10bee34f46a3899e809f21f402783ff882e2c6440c421593320c244b8887d07fe0c843d7822d0af60e9c5c3821518160c0413f884504ea1e340548aa3072a0e444cf88db0e5b187c16243ff902a25c443e8819047a163c5c3836d025a0ffc049458f86022f021ffc2f907820f7a1afc97110fa096c2bb85d514ca205452285c11032359c3238d4f0bd2168a09ec96f10f6255449d813708ea174409e851b0a4226041af85a504b62df449280d911b60bec3d140d98c120884292851f0ba211d4378830907221cb406c86510cb618e41788d2717da1e843d483ff0fce15bc2c740d9902620243bd87e7067a16342ca80d90ade2452396c6a30c1218cc2b68c3b050a1cb43f247a98c1208842e887a90f421dec3f3833d1876165406c89148f4714844c0813708ea174428d835f04b620544b8887d0f4620643d78a9d170e02bc1f347a384b6338c096810b0ba211d44b8887d046a304c13a8b870126011400f83670cf237d42e3840f08421ea438880eb042215240a1435f8b0a25c443e8999082e176c6fe8b19148a236c17d8bab04a637e46ea8818827b1bc409e88430fb634240e988c112e221f4655893a827b33dc2e8847512e221f449d86f1027a236c17d8d1d124a1a8c1848c3d1332096c69283a7170e0d7c36d8c0f0c5e260440a8c13103215fc1148a9d0b8e085402280a9015e103c13f84210f3e1e8c3c387d915460dec2a5839302c213940cf88c09a4b1bc468e89250d4630f44cc825b05f6174423a897110fa0d9c3d786790646206411a8275008a013c00f8d250cc21a044c0812d0126367c2e38df585ca0aea6cfc40f08421e844dd8d9581d63596200849c9a4b1bc43518c3d133211d44b7887b12aa1b5462a862f0b8e103c21087a10f4626ec3ec80eb18c230e46cf8d089a3b0bec6d5413d8ba211d449d8dfd1332096c09e892516fb0ee418f8366827b182411085d108ea1bc4351830907223494684813d1a3a0cf41d387770db227045be4d258c12211c3ec4d1d861224ec0e5813d067a1ddc3f183dd05da196a67bc5d108ea24ec378813719ee236c11086091bfa266412d836d06d629e41d38679060a249435183911a3a18bc2e3840f1a4a1b6432f8d2b8802215a692c84510861dec3ed833d027a342268eccd30db533de3788cf7130229e449286a319c6091c12d89990cfe18d468e8d9499c70bec4b8887d102a0db41b58b870642338a67bc2fb12e221f42518a431332096c1b68a1106d62e1c1918ce39032304e11a8bc09757375c13b822910312cfe19888f494cb1ebc1168d69170d1fc62ea8cf68e6b1aa42c4c6170d950cc67008ce31bea2d6c3f889ad066200e452185cf0c6a19fc23a834b0de203ac5328c5b0b1215ac695840117562bd4692849d1a5e2a6432c8667090e11842fc82c90daa2ff45f685250a921cd4024811d08461cf40a1458981d6173c2c486350cfe169423a86f110ea25a460984170902199c3358cab117a074c27a85530942288c3ea87df0a36272c38884bd0b5a042c20d814294cb173c31a84750de21eec3dc87a513821f8c3ec865905da299443a8969167e074c7044b3f92d221d42a984f51c1129962b58401167d0cc64d687f10072173c31a867f19c637d423a8b5b0de224ac4978937066215ac49e80eb0802349453282ed17562a642fb8d650f761e944e08b3f88462cfc2c84d6588021bc457a849d09ca199c3678bf90cee2bca5d5c809101626ec3f387a31c0e211a532c0eb0cb23594404880b044a08744dd8bab108d1fc66718df516b629944d686f10fe218d433f803f10ba21d41b68a791b2a0e9c08487f98fea20fc60547f19486173c23a87f912fa25a449b87f106020be45c38093025a0db23fcc5cf0c6a19fc23a8d950fe61fe43f387a71c0e1c223f8c93712d218d433f86f11826199c33585af0fea20fc36b83a707ca072c3f88e08982725a46098e09995622f2532c5cf0c6a19fc671847516b61bc43da87bb0f72272c4ff87e30fb236542d78a990cb215a433285f705da1b5c1d387af06ce0db433b8323007e382449b83e5039629ec2a98a65132938262ec8ad507e616623f8c4f51826154c33587f10fa9338e4d68e010b9e18d433f8041048e11d45ad86f11c1225a449b8cab117a074c27a85530faa1f5c4e589bb19c5382670082471bea174423a867f0c6a36543f987f9139626ec3f387a7100e2a64703c56b0ba203ac2008c5b1a5e108c57f803b08c2011c702c21d175537566ea8df69bf319ec1b084bc948b291412b82f91bf2008c13b4e018e0a2d6c49c8e011c0726b44c84e0192da21e423a86f1146e32ac45f4dff948624e22c4c4750de204dc33f863514862584436897d0662260c65588b901c6032408486a306120e4c6fe88d316b20e9c36b8845108234943bd87e3067a162454c4dfd8c1237bc5208a9881930ee435680c8866318d437886970c0a) (q (ReplayFast.packedGroup 6 0x42c25e430388d611b4181480583ea201252dc02d0fa121a62b5841114be1c22239c4f314b61c22181c3c50dd10a3e578896084a707bc2868562841b0c943828e050d5a0834216843712621b2c36689ad0c520a2c17d838d031e0f9a106c00f1c020834705893e841b28fc0078e0111ca24ac497885b0586233449c86ad1c1a24d419286f10c6a083412983cb1bea1ebc1818095074e24dc2e58def182e37f43f282ef08e508360078e0112721ab47068935147e239416188cd051e083428786cf0c3a24dc1ecc5cb08ea37f2147c9390c6a1bc4369892b125e216c35683250b020a44434838702e20e9c14783d90bea0b1c66b85f70c2e085c49b8da50b96305c3f28dfd05e211ce4ff84729c23290c4b04e0f845a08a43144e0d8a1a1b32147c2eb0c91083616186ad064a00540ba8507071a1b3c106828f060618a2705c6ad1c120c940088d9b0d961b3428380150b0217a433e86e3092612b43474e0988da11ac703c6e312f1305e3048c169c0b381449e4c179bde172c60b4303845a17641814e0592ea003c700cd17149e36ea239c4731a4937d60e183cb0125358e58285d10fd2202c23a8650951b06b40a24a899ac636921e6c0eb113d0b0e546800f05160f347008b6f148e08a454482c302e237d2700c28b079a38041c24a8d879a0a2c0078009151a00544348e0182e22a22565c7770e0e27044188aca965703ac27986bd106e20c43bd87b9165527ce4f981449bff1a044764df98dda24fa6fac455033d253e35686ca8e6303ac45140bb81e2037c39880ba879b003c0048a8d00da0f344a74b6d84aa2db2674c63519d12a260078b6f05fa2a226f6c2c1057617dc10b858c9bcf264c302899e9bab0c1c58e43cd8516003c0048a8d064a01b40338015149e0f4c2c088690d6a06fc1e683d919ae0bac15c85f49b8324cc49a8dff127d36be311861b0029367e30285949b3b130c6fd4d9b8d4e365e36584550d9925761d6895c96ef10cc5bb474d936a273c3a683389b230c641a24a8d82ea1adc4968a8c99db03ac6768e0506753616075849a8c9b1a8428f86d50c9a152a40bc181102d359e1dd83849ac718d460b4d5f8a1a2f3a60dcbf31835356627984a09aab01ac1624c8b8636322a6a7c6d905ae1b52547c161151d30c64dd89cf1861351e4dd8b2a90d31ad44344b8b85120aea3b2c5ed0ec90b7601e83e707c20b740588b8a816700f429a8565016629f25cac5350e67123c5ca411d87161ccc08e4ccf89fe333a5b6c3250afe08a45b64c4f848e313a69bc4f501de120c5aa4d2d82ea2502693c05302ad1226342848888df1ac42374d0f86e2343a5cfc371173d0ffe00683fe8a4716042914cc58d661abc3588b708c5b11a423685c4883313cc37786970d8220ac3e084830d02148441887b9093220d43ed84188c4f189c219862c8913173c24443ef87de3312692c6f11a5920961f588249a4336746cd464f8b9e193a492c685124908462e88210881b34dc206446f887a11ba68cc4651aa933de3448d188a53118c2944cd18dda33425f6c46317d90506342814099d31bb46e04c7b8b9637b263cc00d1b2131ae2e78ce8929f0c944a74c138dda36123b9c6ed0ee5303e2ea8d669423003c5084b5187362d42588c5cb162127d61b889f4976b0f5c5da4205862608121ffc6b707fd2fd617e8c128e1317343844bd58d06365a09dc1370275148e19285228f3b00ec3ce48238106208a5e0c0fb18d5256e2be895a8e8723443a14b7192362f525adc97116e12cfe35a8c7a9053114c41444178086105a55fc1a3033a01ac0b987f68e1f25e4005870e8eaf2c743c2875694cb15ac2418411080216c4504cd5f0939249620884830ad6173420085910fca1fb43e087a70f7a12a420f849d0216011406a815a922b358c3d0448988221f943f687c106621e9c2548631083a11c4244482f851a0e32409c61b0d951ea637986c48f47020c029813502b91db620282250b211c3e4bc801500261fda2ddca4311d913de5f08a3f1b8e1fda22dc44908fd105603280070062008c15782b5071202e422d818f02f908261dd838d04120a521ffc17b064e0044003843d105e36bc1c643318b9e10440a040a18146028432b413d872a04f41dc892482831f044e58d21095104f61cf83dd05f6236a027c6d3026e1bc45ad8331167e24ec43e8971027a264c027892507720c7c0a0835f176e1ebc1b4889507962664049812b118220640e9823d1bce172423a83ff082a267c34b8a08882b1ab41c48abf0d9d0ffe23a86f10bee2a6440887db1ab105065ad8331167e04f40a08992809f0cc459f8b5b027a264c0278140842b0c8c40c4141930221f420a8a431332034e12d87f0809f013c3518331167e2d6c09e899312761bc4369813706be266410a867f0c6a30f41238253108a210c420877b0f1a1e9c3ed87e10fc6034c23a85cf1a122a642d781410bee15a463c842281a70c2410b823d046e206446d83230256123c1c88369074e0ddc0b080d301aa0cf2027cb3f06622d6c09e899310fa24ec37886d3026e146c290898106be0854129804f047a0ffa027c33116b61bc459f893b027a264c2908981026e1b4c1af821504ae146c4b8887d009e37dc20b8df8809f0cc45ad86f1167e24ec09e89930a42260409b86d306be08541298247133218d433f85250a36) (ReplayFast.packedGroup 6 0x294602a8caa8233015408c4a4f80aa2c7a523c0551745027e02a809e9483015465049d980aa2ad24e2c055185d002e02a800a80270154009497980aa2f7a4a5c055129525d602a8b16916b015445a401580aa00524b8c055170d25b602a8a4692d301545c043d380aa0f4a4b2c05514f9258602a8a7692630154528491b80aa2b0a48cc05513b1240e02a8a7e91d70154527409380aa024a468c9c5066d233e1a68c97127922de330865d113313cc702480591fa1a1c49c47d1915a1a1c45f478191be0e7c4d1440980da0aec5d9802d0345090e31082430812168a3a3c93f0d4e366c36686cb0e8e2fa430d85ed119a233c1c8834c8e8f136428383cf11620e4c1a6462d981e2b3a106c39106790366341820d121a19fc4cc825b0d02260409b86610cbe198c06c899f102a0d7c4c980eb1b2a10043df87bb0ef627046be88db12760bec5d585c91bce162a234c39512762df41a64253874e1b6a06cc683041a243433f899904b61a044c081370cc2198c07580d9102a0d7c4c98d950f7e1dec49d8b7d069a11a419e822104a511a61c8825286bf175423440d980aa1a0410689810d06243433f899904b620544c580eb0da604dc19586610cbe198c378804f12762df41af834d132618b433c83211032001423a84011b2a174451b87bf0f761ee4460877b0e221e944e087e30fb22f9419d80d90b162b5c1c88217039617dc1768c8311b518b602a80eb0d060834486867f1332096c33086631bc20dac0e1810b170a10046ca87470f7e01143bd8aed04e90366195804f0de2266412d887b12aa25bc0a28d090216036467188da841b0834341867f0e0a242a235c5f7167110b64e0858a841b1a3c340867f0e0a25fc25f898901d610b4106899a885b015433f86610cba1bbc2798b2507420e5449c88bf069a0c7c6f08894841b19fc382868f0d0225fc25f898912a225ac330865f0d1a17242ec820d0de211d44c887bb0f7210043d289c10fb210742c584130bee181c2fc8797085a1b42234c577181e2b5413c44678cc2361221bcd9508022ce221ac6a90d562d6a216c79509ca2462206c9eb17c90a3e4f5833a84a7236c5ee85090a062d6c3548812844f01541618819000a2c5a109c99f131a12fc4c1420d933226b46ca899080ab01544b889790cfe1a0c4b6862d1205015602a897081230c5c542408f8a421e0202ac0551261021e3848a410ca101564bc870512da015448d808f12c22c8c4d6868d12ca25a42e48475010e0e9c70b8b59120623442348dfd11d5023e382896d12f20244402808e8123089c4ba870512da25e4233846b113226b44b48a4312ca094c63d88b6811f290c4b2408780aa246c4bc870512da18d4591896508021bc423a8dd080ab021c02a87e5044e25d42168b3f0d9617dc382896d135a1c244b44087844e25d43828c1318da10b459f86cb086e0c9419389ad0fa218a417d8b59046a09d41be801f057501564e5822712ea1c146098c6d085a2cfc36586cd09ca10dc233846b041a01543e8808f04a625944d6868d12d218a42e4808705f608d4240827508ea10040228cb680ab08344e58227085a2cfc382800700aa0e34068868d010f10dc2ec85830cf9015611389750e0a304c636842d167e1b2c4b689790122021c21b8295056a0acc518827512d20154588828e811f083411389750e0a304c636842d167e1b2c4b68979086a02440478087086e1f440be838d052a0ad41598a3107ce09d44b4805103f22c445918960841b089c4ba842d167e1b2c21a808f086e0044004820d1c1e05f41c6828b042618a42ec840d0b3d31b6113842d167e10d4048808f04c20b84008820d064a05f41c64c1396fa0ee4346826b07bd2dc62e78411022205024bcc22712ea25e43538e088e5718cc3954a5b88f231b2234ca3f08d211ac58c8c6714b6302251cc9b10c5120a611c8e0c844f089c4b8446d84d20f72113c2271052259459189611b0626b44b4860516220c0e4e68708844f0c0c498846b08da25e4113839507321b8c47588d1140b19dc4d848299b06384434b8d8310522894239896890531a5c6c18931010e130c23989690bb221642fb860d11a208dc17d8abb0b4620a4162485988ea173c27986970de62812239c6f30c0a11ca181c3031b051d662618a2488bb13cc5a9430396e228e4475893108ba25e43ac8303074e240c347868710b21bcc4b28b23098a258444c88658222343a42cc931147223ac22e82270d3a181435f88310fd21c2222ec5cb0ad61814432845d0d2e1bb4554867f0c6a304c674882b198e08844e589ff014a216461e8bf9036226ca51cce071472360e382896c947308ac11c87d1042e26b44b489310b96304c113868d0d3a09c46ec86f312ca360c51a88b714722262703c3430d1a175c4b68a2d123626b44b4846b08da19dc18b89031c0e1a7430286ed15520eb44d54b71935a25a23acc46b08da1ba2113cb7112f1000e0018759044d331602a82748c5b096c2eb862c8c17130c25d45018c1614043624b71886e10d42168b7108d611b466283bf0dd5386630686be841308241c44e1788d611b41d383ad0dd225e270ac1e907b9384e3338c3c9c1b03f41a44e0b81aa0d22702c4010c0a126454fca9f0d79355607d8348900b13144024ce5821612aa66bc2351aa92576187895c982f30246728c6694bf))) (q (q (ReplayFast.packedGroup 6 0x29e2674c6b10a761b8a641cdbb1181320611e822d103129ae11b8a6a8c33188430c8b5a97bf223434388a09733004c40d4a7182b2057c0928053012525a60058013002a1fea3cdca711a591b8635386e485270a4c49d41e783ce055c345c0f901e620620adc127094621f41a586d30cbe169412d868b06d60db40ad879b0cf208544b484c108262e645ef8bf51316264c2e486e111b5056e43e836b06da056c10a4bdd8c862dca548cbf505fa2a4440c429397ba2bc41494bdd8e0a2f7263dc3a70c5e146c3744c6d91361a1445048b78de622da4d4c66113512f7e028825b06da0dac1fa8d5112da055a5ccc5d515a9056e0288d8b02b625b4016827495d3175c20b4a9595e2119a370c4750dc1119e63d867f0d0225fa16dc8a70cfe2282149c0d9112104f643e813d0bfe267a06cc46705b60a4c1958da1127603644d083c51b5e21f45d8853f15da0f7a500c53b0dcd1d1e10a8bbd1031119e06c82db0526268449d832b1b420f1409b825b06ce19dc233898b152a3742233c29305b604dc1958da101b2268449d83c50a9a264c12d83670cee08541b685a510fa0dc432f8467094604b43458aed0f3611d42e8841311f634845fa88db0dc31824695454d84b60d9c191835e88cf0a4c16d893b01b226841958da1078a096c1b6813706ce0c8c09881c518d90a4e3a3854d05b603644d0887d052636bc4cc85350d0e24341e286e70cee377453b891906022f1a149c7470a9a036416d89a1026e198433180eb1ba20a4c4c98d950f7e1dec5f28467133e2e6467481ef1181119e4d086a7152a0efc1a68d5f07262302149c2db026e153406c89a10e8e374429a887d0cc2197433185d50aee146448c8293133e2e645f287710ef21e1c3de846715d213941fd8c81151e19045ef83a7077e2594370834d140233fa5efcd8d16b611342cc4a8f90fa1b8c37486af0d62259423d8b5a85270b6c43e854d0e8e03644d085d50aee146448c81371ba2197433186a719062f7c1498a9516b62f941d383bf12ca140c3b8834d151e33fa6e8c9810d12243412d83c518da0db41b385391bd531b612d83c5175e1b9a5b9cdfb0b8d233e30d8b5a8fa30cac46745ff8d4e10da2a6c5ff05b6262c0758c6d0a9a2664343890d1ba224ea2a6c2db0bfe03ac4c58c6d0a9a2dcc27284f30d9a267a2a6c2db0bfe03ac4c58c6d0e8e1f444c9887d0cc2197c3318d9508021efc3dd87b90ef627043ec833b042e088446d82fb0a9a0efc4b2834d072623044f185f71beb17442c5454d91f621f437383e30a36072c04f8475118213d42a64dd190fa10da6ddc5070a1e2d6a3e8c2db01d631b443e86610cc617542bb851912761f444cf8ce909e623045aa809f17330e541cf834d11b60bec5cc4895912a01045be44698c2e168209ec87d074204f423488c104ae027a6d7c9810d0a26621fac67904b6170c6eb83f49b3309fc15d49c39386164a6c1c2570125350e247867c87eb0c8c1fa4d3985d20d9a611cc23097933fe29a8c8108f62d6c24684e299d319843318ce8990714246414ce989fe0e845aa4ce38026002c00a80169957004c00a800b0ffd320e30e8a6098db198433186a70d66267c1a684f3072a2d523e8c7d117bf1b345078a311a7a236c283839d11812a1e18f8a8695972b2c19b4bb58d660c7c33e4215864208523a3c2db127517fe16d80d9134110de2ff8a5485b7036434782db0e0a31b421b8b23126a262434380b5120d10de34780d905b61c146368b8517ba2ce41e28c490ab61b9c374867719550b6e09b82db027e0364382868d086e268c58d874685b710dc16d87050d1e2ed46718ce9016a320c5ef4ce9990624f2671c0d91906268a5dac70505b610dc2a2868d0b92036432e8bdd163e31ec59c83c5135a2e0423a86050de6350c66382ed0c5e2ed41f24c8381d613cc5b9443785b604dc21b813f19061de43de80d90a8e198436684e51b09293e37b87cd0a5d1f466dc8b72886f03642a3870511261d1a16dc70501b210dc5278545167e1a3c32e89ad05b602d45ef839507420e7c1a687d10d660efc670805507be001400782fb0fb90b6e49b893d08e624e205ac3c518920f7c05a8ce30cee37841b382db14ed338e1e28a550dce17fc2588d98967f2f7458f839507420d345c386b3077e1b9c37283df07c20b7c0ef8645087a1502527c885127e268c4ce878107421a1c4628911149e27123a3c0d90cc226b4671443781b21c143a385470d9617dc3668d970a8a1a342e486610cbe26b4671846f0a2633a421b8b3e99d3295452885e9087d338e4ce8997100b1c245268d948e8f1d1c4024cab9bc217fa5dacbb51a7131b64c7899d097e31b2650c9870e12262264bc98f0a1a2312641c66317c930be2728c2e98f731b44ce4c798aee08dc2cf4c6f848e0e9c1b64c6d8d0a2612617c5f714c1304e2728c0f8d4e1b325efc99b0d0e243a59fc9910d0e242259ccb39167d2f76499868512712e8e2fb8a0e970f22e434288be970b2624342897a970325f4342899096731a1c59c4b3f92161a244bf4b1f963e260a59cc68512092c7e342899a80ab01547004b1780aa37d2161c05505850b7602a82dc816701540594aed80aa2e1256bc0551b5d2b0e02a8cfe9573015455c491d80aa247255ac0551b7529fe02a8c6e912b015444a4a7d80aa31e253bc0551bed) (ReplayFast.packedGroup 6 0x7461247478f5e1d1a6a8cd5104f1332e2e88cca9b3f181420086bf10621ee43f48bca965b272c2b58bf7165a2792665c4010c0a332c6cf4e2587da0fc42d64d0b8906342a360c4eb0d8127ee4fd8a2d1b22031c01683f694cb17345324e238c0a1c22710c63519a134062088b791a0216ca70fc2390ff9313e119822b04721f725f3c77d13fe257462786d68817387c461402b8056102a08ecbe7118100de01b811c93ef27dc5504e1f81fe207270ec475146d32e665c8e1b147e302470b802d1975386e51f8349068a08e4119831d0fb9017e00c805e95f71b343568afa9c2f0c5c4d84c99993228fc5e04e138d6e05d449683889c2326b449b4e0f85a616ba704c62317d1381e35686cc9c03121c4f24dff880e128213bc5d704b609da6fbca8f0fad37ae2878507016137762878dd18c461b3a6a3c9b51a8d31be1868c6e9b831a8428f86d89b7728fc51a8dcb1c1a1fda6d7c0f501fa1fda679c0df19e6328a1a3c679068d15e651f8829146a005a234c57908d136362ea859e974b2e9445c4d838376150a6afca43120907f60fe824e9a8327ac2504c6f81be31ba696ca3f135234861a48345063a1462651c0df1945344e17a8b8a99cb148436e417d870e05f41c649158ba2100448a841c97d7037c5f5417d837e05f266dc0fd189912461938490905f0c9c0b9882f002503ee07d8d9098df121c5aa4c6d85920b3466d8354845f08fc07a822f101d31a607789bc9867165c36549fb863227ea216c7bb0cca10b25efc61f129d2f5e20088d6978b384c25348d18cd2199446845f58af217d2594c7c119ca2ca245bc93b116e1a3a5d2ca43117d138652188d28927138424941dd82e207723a6c4f90e992e8e28f8c689413120c2008a0916212e6658887e10ce12e560778d12965327fc5944b81845608e44074b4b845608e44004b298f82272c25286670cd61b6463785b0956f37a46c1836c916f22dc49d84c31b812a5e2b584010abe16422dbc4ff0b6d2a3e4da89bb165107760ee819894eb143c3874a1b89ea03bc5c94a0b806e00ec5bc886a9403150c25e49a981ea03f440c48b78e0a24ea36ec6f11435198e241883d108626ec3e48d408cbb174c5eb45ff81e603e440045bd898624ea2dbc0ef0d2e1dd43378b248a3308ac11c8818852728fc1a28a750685089e61989a082b701346ff88f881b3107c36e804a816b00bc2cf40b3878a37a42ff40b1801600545cc404d81b20a4c05a887d114601346d789990cfe1a1c4d0890d078a049c1b4836d0cee1b9c677853f157a024a026c0d9016a228c43e8293044e267c02689a1016207c40f481f505b62594460898b0c8623ec37486b3069a146c27c81cb0de6282c5a840b1816a089c4cf80d9114626a405889930166130445b898a816702d44d4804d13420364451887d05260cac28c896502b6262c29a8b95178a02cc2b2815f151e11ec3208b5b156e14142de85b71aa2041a28cc9a9016a01344d0865d0cc62d6c0ad898b0a6a2f14225856482b702d40588993044e22dc4cf40b1816a0a4c02689a1016221f41e48aed07ce0a4a058c29307ca26a405a804d1342089c4cf80d9114621f405884c113161bcc28c815a816302d402689a113520a4c1f280d9114621f40588519824a2bb2058c3e50aee05742ea8aed0a3214fc0588675096d26a605a804d13420a4c4c086891892243248ec25b1239198e3588a008cbb1abc5d2404d816a089c4cf80d9114621f414986610cba198c3418681121a26040938cff13520d341ca8a970982262c37784f3168a2c9441580d50f0e055c5c083a712e20ddc0268161042a0dac12e8b4b10312e064d483e0844f036405a88a310fa0a4c11386a711f60b6c5c083c9016a21f41498aed07cd2e163bc87bd16052e0605a829310fa036445182270d4e23ec16d83e0967f0cf43bb89c117c529d6016881881630f9437380b10a7e024a113c0d9016a228c43e82930cc2198c4d086830d0224344c0812719fe0d344d489c5167e236c4c98391044210045c08971044e29d419e4a978526036405a88a30d0624343408981024e2a5c4d4c87d03e225c45ef89a8967f0a4c05a80d911462684341890d10fa2cfc4b885d500a605ba113c0d5044e055a59fc0b501b2228c59f89a0952f21f44d4815d12e2089e05883e682df096c48e827a82b7056c23a84f301b202d445182930cc2197411386c1164a20ac4188833106a03c407780df0f0e1ee43f187db1182126453d854b07f6146c5c280b5121a15dc06c88a310fa21ec4aa896f0526197433185d500a214640298965012607240b0816f02e220641a681fb04aa08b41bb86fb13f2168c1d5862f0bee0282113c39507420d3446083bf1746089c29f8a9682b7036405a815b1145089e1ca839f07420f741a688db044e230259ecb3d0d7d2f7e0f881e1029e024c12f836c97471acc6704b8581aa055a5c0c0b501b2228c59fc683121a1a044c08127163f096c1b649a990fa0da41b6821504be362c16dc1f103c2024a05ac293016a2bbc14980b501b21c1416d868f09862e144d48b3f163e036438282db016a13cc59c86610cba1bcc59280ef170e2a560f48c4893531a3c38280b50986036416d868d0b92197c3538db9135a2e0420089a90f7627045d1858a816b03643828c6d17be0b6c05a868e85b72a5416d4cff824e)) (q (ReplayFast.packedGroup 6 0x242c43c897f18561ed43e081191c62208256fc67d1aee0c74675491995be114c36686cb0a06186c65544538d561aa46554209878e246452041938632364451683bd0326114c1044e6983a20622733c69d0d2e248c1df899c9ccb228451a8a3f10521ffa0a9c99902a6380a72dc3191509054e1f0887902a622841ef8aed156a079445f89891332291c4ce82518de238720a9c3e110f20b6c17c8153047208ac51a87fe82a70d2407e80f502a609443ff475f8ebe22fa718c521133927b66e389ec9c1313d45894df582aa1a3a16cc2af05b20a526eac3c1123132961f383e107862bb2546c99912720c5c1a18345005a1a345468ca503020404060826706d5329643c8a51117d313620c897e95d718341224a8d862e0d0c1a28a35005a27b651f87fe8ebf2f844ed8ca5189a1ffa395c37713da1afa360cd67033d185635b86b51955180e3028df486b315dc57542d38c06185436087ac83fb1a8c142872a82ff137c0bf407f822203ac183804d0f6a1efc3be87c10ef61c446ea835916f20cec0a38145151a0b4c04d807f08221d7c0fe4d11809a0c2435189e499bf123c09084b8996b13e43798e30992b0f9c1ef81f111d5271e35183771546058c0b289c6947b28f44e68da482670304099414b8296030466f4bc5966e233259ec6810f8227fc5e24acb959623443368b3c95a7130c569867b161131ee3518c94980b120c302804d08022c143f287ef0fda17844f2877b0f7a13ec275856d0ade0cf46518c04966f186c7044a0b81d22cda255cc770a1e22c20a0c1110f82282c0a08c7b09552c566888d7294a7294c19e48b7996a22c22accb150d7908be4d6893715de100449a8559127a13cc34784c31266120c24c87b9106218141174559916e1004353868f098624cc2418db909321c142ac87b4845f2bbc49a89fd1cca396c11789130d3a13cc35e4e658d7e1b1434e84f91cca244a72dc8cd0d720e8c72d8e6581f622c2117c319068a08bc1a14e318c1a0e8c3624bc99376273c5e446d987620ddc0d586d88c6318c47184e6385ce09d26b3c09f0512359a2afc4010abe2f8a2acc7c11272342c28d855885a30ebc1ba82d10dad2b5e36886cd0d562b5a730caef0d4e22da72fc431087a18a272ec68f127529365268af88eeb0c1c3ba46db8daa1b6c1658d28977b0c5c5de4bdd84b22f7272dc93d119a0e644894e59836e04c272bc3b9127939560d788629ca70c8c5de4e51846e11a2467c623119d27ce4f989bc9c8708d47214e4f8c0a0912726cb4513aa274a725c2211b491cde11287369c9303fc07b87f69c8f274403380929c7313c427384971c7137fe30285d1167619946cf47cd8f9a25fa6c3c0e51b0d27ee51f89fb0b061b2a6bbc4170979124e47a88c1062e124a6b7c8d5130e33061108b0498c713c46ff4a0b8d1235da432c51b1a1514b637e87cf0a591f36479886512151e0e024804719ed1d5e0d7852c86af1a241ab45e5879e0d9a1abc69d0906128c088830f06ae33043ab877f0f06118c1f8878913761f241ba83771416134c0d585e5040614b43e68d6f18c537f6110838f935a261a068c0d1071d2eb671687710f821df41838bac8be7365c36585e91bf90b962f982e50c8937f621f8dfc9c8b121424d4dfd802637f2721c065057d390627a81849833128c5058c19185117be2f985ef071e03445da4a8d834a2a3271dc95f1c7538fe0758e2d022227ca097c4bf025d186630c88da9c7b17a42f982be942f137c50b4e3b928a21ac509461589f6185436246c18d361b0271cc9270b210c4e18982831545178e355801288a71ad42f1402b88a600aa38cc7190b3538de16187fe91cf239c562c0f1043e0cfa473c6fb11ce08645624c9389d6324a71ac00d000a206a67bc35506ae092c1248b308b2719b42c9408f8222148404749f791b20b0c3d787fe868f172c1a3430b86161bda047c08f163a27dc67b45e38bda0e32154c5e3055138ce2758485164938c62b885ac9aef04446bb4be78d062f9a6bbc77d0f8235da210c247179900d601d8035084135de6bb8b1c9c4f18d42e785ac806300c41f94039807600e42d8449397c20a4a068c0d1092537f6005801518c902d605a8a6e9bcb0c3c3518e2712b92a864ff877d035606a4550835694d7228c69688f4882b175453540e18862105200ec0e100392a5e2e68a9680bf00d402f4b95809a2e5258bc31f162d21a634288688bcf17f42f34d8d8632326a20ac08308291d5e3448756803b101400e464d8de21932544c5cb1511021e2e780869a031a14680405f812e017a2dbc3a10b6d249e1f88926962f378458b48698b9a21a2198c68506612afe1618abe8bcf1a942f34d71847a3792679c5cb1bf9251e0268946861b0c346794b4f8dde2d3a432c68910c929963428a649a1f01346874d518aee3632685c6851a1528f63428a3c98f3175463c4d2783e2349a431c04d10c5217e026885e99170c5c6454a6b8aee29aa5b0c0df061a0ce21a3cbf90ad635c213cc5d9047609e46a8834715a9160e2f58582965b120c57c87b508221f045b08b2c9c5f20e463a4e2d860e2f92126c75d049930ce3568c329c5718743a14e298d521aac5e94adf8a122b7a619cc331459102e46180f70815389e1ba8c2583fe093a1f5c3eb07e2162a417c6b719c11ebe41786b50025007602d8223008e) (ReplayFast.packedGroup 6 0x11d42e88401093232dc3df87bb0f721dec4e087d9105a0644672801b043a23644ce86f70e2e012c04a893912ca2d620c8c9dd044218245df4159820a228405388f302b224e44cd8a8d00be0e8445f81e9072a248c1cf88d90322066426d854503ba0b0c0b987ff174221e44ba819100be151416082c50a220a24011844b0172024a0acc1051142266402f830b02b224e2185c0a711e61ab422989230a1e0e4c45f41598412128c3658d9702b2267405388f304121484378805f09ca120c23a86dd1a661f5c20089bb1322286c30b88bf0a0e32aa0acc05f0a8a11bc6b685e91955041602f80a711e6041437986f11272266c4ce854708de05645078d9b1956204c2f488d90dc20e441df892282b3017c27280a711e6056454787a118de266409b854512a221dc346868f135a172426489910946100423a8af50422011c20e87bf08261dec3cb830b17c907f61dc831f070d056605380eb11e5041608288bf03a6029c47980e303fa017c2728a8f02b104160fe81051336017c27280a711e6141c2878453195603ac365861b0c2e23644c882211a360cfa0fec939014e23cc0fe88bf073a0e4c46c8923020a266c5ef8e1d132107f6082899b014e23cc43c81fd11b20e441bfc055124507f602f850f0a0e32ac2298812820b017c05388f310f2041449c83a1072a0e7c45f892311b20bfc0c78d6682b31f5c4d34105814e1174479405f93320414450815913361bcc05388f3142a11740ac899b00be029c479887912720e841ca839f117e248c46c81910d82068c0da81ed12ea23ac1ef4191858621e448c4159814e23cc08288a101d6266450a8b251c0e248c63a87790f7a30e43bb89c10f4e11d405388f301d625ac4a88877135a1a344c885c908022bfc5e58423003608743804105814e23cc4cc8105133624e4104805f02b222fc50d87b90fb213d46728aa482b32b8c22986cc820b0564485805f127226641bf84f30de621e4082897f090610644ce83c5135a2af44c889611c0a0c7c34e892282b3017c49c899906fe13cc37980a711e621e40ac88bf01de2f243eb819111b22b7c23a869d14f6248c0e582fe832313cc05388f30de60c1c02f893913320dfc0ac88bf01de36d46c481fd0c1a35f46e6899109061d644bf4159927207a402f8879033a05640df8aed0e25056649c81e900be26641bf887907ba06445238159133a130c626437f814e23cc43c83a1072a0e7c45f892311b207a45b3819d11d605c44ba83dc83fb029c479830709e61bcc49c899900be0dfc45f81e903fa0f4c20c897f0efe07a426181590216029c479887910c60e9c0c843d390f226741e988d90c1a1b1441b877b014e23cc4ef8e0287a707a45b3890283fb13cc379805f139e1c8c0fe87a903462674491860d07a50dfe0778d8918d107f62798a5c837b08d4689414f85b6053c5254191833a0f740de8aec820b21e40938d2714b2292c16d8a7d02ae01443ff405f80be2662081cd190db6194a02fc0a701aa23cc026896b0aa222840818a15030204144cd8e0708562c9449189910d9a1b445e7830918ea1a8c22985f70de21dc43bc87770882188c3c389ff0e7e1ef43b488d905a21b6461c82210322017c4f881d7190e15b40fe4191855a0aac1788285190d04162a888a112722854053810311e621e4379845d072a0e7c49188d903221b04033806b00da23ac30a81048323040c0c580c302e206440828975005a0dfc1f1418b8316359a17fc3e707c20bfc4754b25814e23cc3668e070da2114c4918623072223622a8cb25151a266c36682090a8e1bc42a84b2584120354592899b0aa22ce63788bce8aa31a342ec89910802172423a80d515f21eec3d284230f721f643da89ff0f8204dc2a88aa5981e26722a8c0a711e601344b588770a4233947038aa51a12154427a8923186e314c0ec4b258de637fc7014a8d814e23cc1ca839f0742248c54688d895bf13cc23a8bc90fae152c28d841716922c944bf8481098612d2546c8bf01e603e471b4a4d8d3638ca215c42b0d99285645080a7009e04fc4ce4a0586e62bea4fbc309072a0cda4f6c0511b9d2466033806b00da23ac3ff86158c2a33823afc09f1ace0a240c682c087a7236443c806b00ce01b44fb83d31c25029e05389388cdb1a8c50a458987323862215c6d10c3a114a14dc4530b1232aa143c1d31ae90826578897e816b0d241a186790169029e053899102a726b44cc40a79cca04dc0a983a7151a242c4b5895110ee266410488d9050e32f4304868d0b9210042158ca9117e1e2c0728af916761ed43df87bb0cda15bc3be89c1163a2f8c09f8217044626745168923072e2a8c4e3829b053e07440248477014d18465268be2811f1bc40474287841223643048287133615144cc85851cca04dc0a98a8d085622fc3088343042e33346e14611947e19dc3478adf09910a1e10488d91cca0a1c45f842b97c227b2143c3a31c9d08264cc875f1232266c27f81531cce0a6473283a7151a242c4b5895110f228142a28b23041232f459c899d168204442418d8711d61ed43dc89230efa1e1c3e08831061e0e6c5ea882113ca0dd436185270ade15b416782870c2210aa502c9891b861ee43ec8cae92332664732875f0302276c2c2813702a62a3448c8c2b140a2b7e36686cb1b2e144c2c184d509ae2b7a615c989151a))))) (q (q (q (ReplayFast.packedGroup 6 0xfe0198431011200fc2a0886d10fa003c002800d002e10cc0458475061638d4206813f135a10ac43a801b0c8a104437186a711021bcc2e8887d135a21d4302842b003602043448041007a05043f288071b52085c691865a881b21f40458043008222143238a4308190c2e219843110fa022c021804106160cfe323833f081b352443c430b807e21f4206830a807f21f4215803f1092130c1b7442b8e0a21f201fc87d135a21d42e8800f001a00142008041007a006c2b5803f0e1216443048217145e1f7201fc081001e0014006887d007e022c21986450322245c187801b0d0e26b443a85d1080200cc00b8475026e04fc43088670fca1fb43be87a70f7a108c6e187830ffa0e9c6f986e511021a54239403f90fa003c002800d0066005c219808b0112010c020803f110a191c49886f11a92130c00d8e350c6a003c002800d0066005c23a887d135a21d451b80870ffa18146f98880806721f4591886d10fa02044338033001e10ac2628e3508a6214c1b880eb00fe2be4185445390ba0204088887d008200f4430886700661c144d68a33003621d4427884d08021824111821b09121c22215c00f10fa020401e803f10ba295c3498e350bae176400d887518d6213406a80eb042e0d24429440d90fa00fc01e8a57086202242a0886d001e001400680170da60f4c37383bf122e10346cd8880881b120c37984f30d3a38121e9c4830d2a151c44086f3113106461df819086df1a3c43e433f910a21f40448043007a003c002803f001a295c00b85431486182c436429b89d6391214bc39318d108264368043001e001401f800d0fee151c4df84bd0dc619ec2f9408190aa003c002800d1bc60cfc040820910a60a5c42a8041001e001401f800d05360e441c987dd0ffa0dac33b8ddd0d9a204c283843e85370824429800f06de0a6c71a80eb10fa1c144d6801b10ea013c6358871164621b214dc855007e010414d8de30412214c040800f001a00141b683a706d619dc351804d052e010c01e83d310f90dbe0208855007e0a6c6f1820910a602041b586770d460a5c1b7884910fa00fc020836d074e0134021803d001e001400683d394ae2b4c00b886d0a422a2c6dc866286df215401f804105360824429808106da0e9c1b586790d4601340218c750ee227fc1b7437f96ba2d7c697429b801e0014006880f001e0014006885505360cfe3fb83c51bd10a6e007800d000a0a6c37880168537003c0408855007a00fc14d86a310ba21f41048a5710a62c8c71a804d10da03ac38289ad00362cb443a429b801e001400687f710aa010401f885d078a0db214bc8551102217414b8041007e0db41e286ed11090a5e040888110ba08244298395009a0a5c436869d10aa010c020803d001e00fc14d867906da0e9c1e2888510fa120c20c887114ae38d419f836f8dae18bc2e38c0b00350cfe41e89bb1b2a0c2e4d688748537378442a42979102003c002800d101e21540218041052e2124569887c852f082442a8041001e001401f800d052e0db443e83c5164622140278016852f003c0068005010208244298395009a21540218041007e31d43b889ff10fa0dac1b6867b074e0f1459184bd110a005c28d8b68841321540028c8b1bc1020642a808b01120204020800f000a00fc0068aa7063e0dbc1dc880e83bb18c42944015802a0a5a061c0c302fd006e00d899883231acc372405f992a0f8418088ea8037017c00d8aef131104be35986e50dce04bc5ab8387070a0c9c50b412f80220c9450b838880bf017c4cc41058d3a1622064c3a109fe2a3a053c39f0c1a355a02fc05f1142029c47980c9133624e40828191117e13fc09787bf0f721dec4188be50cd21b0c4d686051321064649c887900aa248c064899b1142017c49c8105014e23cc63a87790eee1ef44e089ad132210046ca81538cd6180a097c0a711e603ac00d898909422e4c200897f132212fc5124105814e23cc43c83a1072a0dfc45f40c99272029c479801b1312017c450896b10ee105c082899d0a8e0324485812f12fe120c03f8bad1b0a139459241059142029c47980eb0036262402f896b10ee2c8c65e80c9121601fc5c984e51c0e2c9449183ad0f99032600d8cbd13122c8c45080a711e603ac02f887914a226b406488bf1322248c57c83090726103202fc8a10036262405388f310f224e41b88999121626b44c880eb08021a3465e8af90f7627040ee89c51baa2d6200dc01b00be28544cc405f9272266402f810513362e3470186f308ea006c02f84e5014e23cc30285d1108e20c440586bd0cb6399c572410582a6242c49c899900be08240c8899d0a8e1a3423789ad020a26443dd8401138207744098d9b1955077605388f315a223620c8c0a711e624e402f84e5009a21e4378852119ca198c3eb866d1376248c50d8055117d054e0a9899882b31a9c4f7415380be139443c868f098625fc0a9899b020a1ee43ec8ce5133a24e42a38436820b120c02f84e5014e23cc24c8a1b080222fc082899082a724e42a2805f0d1e1ae45bb86f308ea130c4bf84e5171a054c3eb854b19ca146c4ce83c507ca3004374415380be151435c85150de6029c27288f3139e2d1444a8922820b141c287829a8097210c3ed8ce48037266405388f302a626440ac81051142017c272895110f221dc104848318de) (q (ReplayFast.packedGroup 6 0x100431687ed0f7a372445d84ff01ca128200ac935002a23bc2bc87631176227407284c909ca0054477898b131a1a342e485d90a52261c2b5840109421eec4e087090b22165e2fb82170f6d13263b1801511de262c4c68c0f0d9a19dc33a86ab0d1a0d141a18597005a1a3c08080c10a5209c426483e71b061c022cbc98d002a23bc4c586d10d9a19dc1a1868d0b2e261c35485e311aa085c1a280d515e218444bd4763802a37244774015802a262a018c6ad1b560ee456383e105f21fc2012c0310049157e189814086f70ecc31c8b6510bd093e4ae8a9b049e043462f42a5831e0e22150c30901e203bc06f8763173a0dea0e0c24703820d52106c2a50542194a084c98711aa18246b74015931a24d4084898f0a8e0054106855f130e00fc5078c0f1b36185c2378ce28abf2354609855e841b204c6078d9b19c611bc2e04015931a22744d68014821324d44d68871113a00560758987126a10042e0856b0b9a042427284a10f76270431685910bee085c110894f11aa0bec5ac86cb058a0af435586a908ae0b8c00a41099c0e042418486d10d9a17dc35487090bc61fbc46a877b04420832438c98710e22bc44bd86cd0d561aa467185e311aa088430880d501de2b8c45d4871930e13942af88d510ba0424578897b0906100424c87b51a2215ac2e0486d87260cf22afcaf112f6120c110855e8b670d3c2d945e395ae25e436886cd002e188c2f1486784b2024a431c4110d0a2de46f8870890c30e845a7485d85fe21240f085a490ab0c045bf417d80220a2c161817c90a70b6c5bf818f12a5213e0c7809310460f72002c0051949017e002805e829f00140a7418b800a062a17fc00505fd1d7e002875e8d830014360484d800a359a018c005006121260028c94908f001472346e1800a1b82321c0050c851e6e002879a85b7001416d483b800a29c221bc005086d05be002816e80ab001402a482d800a2bb23ffc00515851fc60028ab88fbb001455a47cd800a29da3c1c00514a1046600281188ed30014523409f800a027a3acc005148116fe00285be8ea700146324717800a27122d5c00512591696002897487e700141f943f9800a0fe221cc005087110ee002843a87ef00141fb4559800a20ea21fc005116910be002842e87a700144b84383800a25b21bfc00512c90dbe0028960861700145584209800a29a20c7c00511d5024e002809282830e5c4e340e1800a112c22a806b02e2063c4ba8409058a26bc144838307020384049408b8a4a1d4c2a7408981c63412040cb09024e1304500403d81c60e844de400f89fe03bc1d0800f067a1de438387bd106200ce59986c2801f19a43378b26801b13cc37985d10802181418586670cd61562002c87d0d1e21f4007800d000a203c0198017028211d42ec87fb0b4a02041a5808b011200f436986350de2021c2fb86050c1220743ee894f07b62d6201ec00f001a00143fb8209007a1abc358843e841321f40a0800f001a00142ec87fb041217dc30286cb103908260078005001a1fdc1bf887d028200cc1b784c90946203c00b84750bb21fec2e485a5010e1c2437987ed0fd220743ed880b0caa0bb41f386cd0412072c2728afc86ff003c002800d10fa05042ec87fb080200cc1b784c9027e203c00b84750b4a15ac2e480810d0e00f43178ce9032210fc1a686af061e1b941d3837f0e12215c3f285ab19e10dfe43e8141001e003400285d90ff61814304881d10261f721b7c00f000a0034019801710fa050423a85a50bb21fec2b585c901021a1c1b784c31002290c208840107a6120c1bf87f68b4b21f4294814085cb1694172401b97ba006a1acc35900351c162d28c208e0316946bb46e18b4a27ea36dcbe700351b16656801a8b0716942c146899b1e006a331cb0b0035034e069801a882b105400d427784ee006a32ecd51003519262d28ba48c8b197400d4643923a006a320c9f9003515362a6801a8c5b169465043f587ea006a313c5a5170d119e2d284668c432c7c00d461598f2006a0b7c16f0035182e5b9801a8bb718b400d45d79806006a1afc35f003517565b6801a8ba71fc400d45c791f6006a2e2caad003511be2d2846e8b8729b400d45c18e0a006a2dfc9d9003516e64ad801a8b3b167400d45b5959e006a12fc25f0035096612c801a84ab095400d425d84ba006a2c4c5b9003515fe321801a8afb190400d45778afe006a12dc25b003515b62e9801a8aa3175400d45298bae006a170c5a505c114562d2864484c3169413044898b8e006a239c5c50035114e2e0801a885b170c00d442b8b7e006a20bc5a50c9110362da801a84171694105433f8afa006a13cc5770035010e2d285da8083169420b403f941a006a01ec0330086003c002800d002e00fc22a8279007a220459c803f001e00140068017008609e401e888110fa21d423a85f70e0a006c6cd80870c6a221201ec8750802174442e85f7008200f435c86f30616189c3338a33194e03ac4294279801e00140068017008604dc01f887d0102010430e86211102213c37984f3067e09e4429433f86e20e7c5a9404380862122185c4010de613cc702842d0931010e43e84330862022c02180411bc60cfc43e800f000a003400b84330862022c369836f135a10ac26188750c8a21b41e98d6c807f003c002800d007e203a0a0c68d10f9) (ReplayFast.packedGroup 6 0x1c7e03b8a128e1701dc62846fd80ee1bf2330c0770f29197e03b87b08b1301dc393438b80ee0e2a296c0770e3d118e03b87ac88c301dc385445f80ee209221ac07716610a7603b89c884cf099c21a40d381a6096c40a8dfa84cf118c230845f0a8e1ab434a8437047a08b411b842f069a236c47a8309072214b42e4855104ce1bc423a86351486260440a890d075a179442288410f1a1f8c1ba8d4b053a1962296c4610ce628742cc449583ee0f4a231c23b08bd118635589ad1a79117e3558673135a34f450f8434887f03bc19586f108ea13d40278df71c1110a64d688f4854711d431a8d4b05461962213c067031d109607b80ff119a276c407438f8c6e0bbc32c407780ee25ba03ec1e5012501ee092882c80ef10fc34685c90852109c212807d00f601dc1c7868f097e257c342846110a90e3e330868d092a14b4474838f12e610a4213842500fa01ec03b846308be13cc6468d330fae10044dd8c85166a15b406a868718ce240224ac38f12e610a4213842500fa01ec03b868f0d1a17243d5896708c2125471d4461871e25cc230845f0b12100432f860510ad1eae346856d0f5621bc4af47ab871e25cc34784958de612fa21fc43f0b810e3e1c7887112de119625f868e886f1424368438f92de11943f889ad12ce1bc41c789770a8e1a1c21b44658f56225c3f8849511d2119422f896f135a259c1c78087146e1a1c3048cb88f571fc424a88e9147e28d441487aa90eb151c3654437925e10dc480487192de257c3f8886f8d0a10fa2c4c46308c2117c2c44855807e32123f8c5c112dd040e64481028abf0e5c2af47b78d0e33da3b1c3ad1bc901fe1b8807e8dc31b842e0475f8ba2367a395c69d0e550b4635182d08db31a8c36c46db86e227ca338c3a10ce1023e341808e8d771a0c550466d8c123302322c3711c7d18b633f8e268bdf07c442a45e58d0631ea2f0c6830cd915961b88e2c8a8b19fc4d044c78a8a131a266c545099907e62a281f88a27151428945118a8a144223ec54508f9150e2a285428a8315142a040158aca00522b1c563002915862b080148acf159c00a41f383e600520fbc1f70029078e0f1801483cb079400a45318a620052282c5050029140e28180148abb157400a41f583ea00522adc55b00291306260801488f711ec00a45578aae005229bc537002914e629c80148a6714cc00a45358a6a0052285c50b0029142628480148a1b143400a45558aaa0052262c4c5002912fe25f801483df07bc00a45b988aa340a2d6c23706b116262418d608a5b12542e044a995de005224fca63002912564b7804d087f0e3c4d68966871f1194230845f0ad617342008d2e85eb0e744ee42af824a072214dcdef0b81097e1d686da84bb10fc15d424d83be027c2d28b8a802f005c3af83dc802f0abc21f40159316093444e80151176005c1c78dad0f0624d2126c01504be22ea0f5c2fd05ea024a00ac62d130e00544c5414d85b6095c0a68a4a802b0e3c47780ef002a13fc1d086050802174425085e10f7619944e0860282a715ac2e7863117ee16b43d682d5049902ee2008153093d005e4c589ad130e0e3c47780bb123e005c45d801509fe06f60778401094227ac4e940bb84ba06f449a8d1d017506f600a8017117624d405d82fb0d72241c1ef83bf131e1a5c6bc8774802f02ec49a82fb03d6247c1f380bb0586027c4268173031a06f400b41eb926a1f7449a80bb05f600540f588ef072a0a6c10b823713ee261c38388310ffe263c1b2c6051aad0a6e14d89350176097c17d82bb00d6019c196c3e7013e0b9c662429b926a02ec17d82e3013e0f9a12fc0bb175224d205dc0bb04bb23bc0f5c38f131507764e789bb074606be27f803282130f7c0f8837e81a30c5c5258d2705b60f4c1b281568177262c3b18495120e005446a839f009a25244378109130e02ec36986ed144a3674261864503ba25ea05dc98f002a23543068763092a241c05d89fd1bfa003c54a88ba81771d8c578898f0212261c00a88d50c1a1d8c24a8907026e0e7c0268963129221bc4bd848301a21afc41588310f82272c3dc803f0b9e104468586310952042c0d78a87123e0c244f2857301760a6c222852c81a337ec4bd80150d3a247c18f8a870bca042c12381eb04f215b42dc825f04ba2ed414a80d083d7173c2088dda821324d408488d5092a241c3b18221002a0e7c66586950d3a1a5c48f898f16f62df467f85ef0d1a16246778514821323543b181eb0ba208842c28015073e258c4a4886f021210043f687bd15e225ec1968483180a1aec24c41eb91aa08842c280150c1a1d8c24a8907073e1ae42e88acb11a235e44fe81090fd220c40f58c488ec723544c587630f6e17644c347b7802a18343f887b71bfa0054306889d073e1fa44188d57131e04fc56447f1802a18343bb89c10f6f392c2e041dd8822173c30686971aae18d4710882b198e0bbc17889cb165211c40ee47638d1a262a338c0ef09fe2d5224ac495131515ee2bd83f8892b23544d68987044200543068935060e0e7c02685c10ad636a43f787e913821dec4188d7d01de22ec02a891f0d3a19c424a86c28c5b26b44c5457984f219f2158c43f0b4a0ac40b886c089930e544db438f871e15e444e41eb802a1b0c27f81eb11750e3e2e084c9071d178e27f8a9f1b0d13262c280150c0a))) (q (q (ReplayFast.packedGroup 6 0x1d1c47a88c1191e247c0638b19074e0f0c0268309072613d44d080950102146c19e86a3099e1dc43bc878713fe1ef41bb86df0942058c31d863d07fa1c7a062c14d0036031408f8123105a079c0a8814f190208f440c8043040d08f60a780c5023e053464089931302048c4168217003608d446d80430c12375c1238a3c829f03140f3814f024620b408f814d003613145e3836f047a08b42c1880086df031409181e7029e006c4168bc708ce1314085814d042e0dbc13d854188222de46f884e18ad617345ff436f83ce0314262811f029a085c00d897d169610042b585cd11da16443f687bd16061e0c45c41e78d1e079a13dca43132d079e13d81e703e20f4c0a68217003626041b78215047a24944c9427b829a008c029827307a61a4410a836e83cf057c0628123105a15041b1827b029a00b4062811f00361a3c40c822d0085031652582db04ca05740a68a4b05b603141b6826307c9031606289810906053452582db04ca055c0168215191e268443d895501aa085c00d83a707a60ee404a834d1412264c11d8237045a23d446d81e706120e44460833d0ee21de43c387bd1af6157a062c265018a1312132c14d04ca014c1e9836c818b292c16d8157029a00b452582db0b4e296400d84e10b7e091c06245bf86d6336419181068b4f2f1c138868c818b035453c834d14b2006c062898514ca28aa062c01b09c203443518a43018913864818a430bfd034632488c4818b13d40a6802d042e006c400898501a203142e784e111d905061898140829b0534002458394861fda0a6c2c3029915061f288e31059129e26a8540891713fc5e4427787222c3200dc25b0c86006c13b827500a2014c10a85be8037190c00d805304e60fd42df401b803607c4002416f93421bb44cf415b88760fe4323860a8037096c2df83d30cf20c5c3108123024e024c305801b0c5e1884093816f0a52190c0cb83e51c2a07d4213815b134223041a689810d46148427a845388ea288a213c6f11341078e0f981e301250b4e4e788e705a5103612385c90c5e169c2294409946a28fc3fe8e1f1c190df62458115094d0b0e17c82da8567095421c40a38146153a0a3c2790b35028e051854a8137051404d814685631bf45e8428f8dfa1f3a12ec6130b0509362418411122907063798b74832f096c5be40178d720e541d087811252005c462418b863a350a070c2ff0d5a0bec0188b59031e02ac05782bb04ea09f448d837d05c2103433e40b9831e0f8a00bc2c3002e10cc21e87af0fee0a34035823504b9005e00b82b101c2062c05c870f0d6e05d4360806700d616ac15240b9858601b40cf817302e21fdc016840900420b14144844d0172024a070c01705862afc426818d02e6093411a87f6802f0384426801708aa1c3c26b84d5032e1e6c2138198832f005c22a870f11fe244428285f701c2213427b89a309ca0b0c06a8e49032e240c47c88a7009a0c1c4d08db30c4a1bcc618828f0efe085c12e82b30382353200bc01713c6063c17d8668802f038442684e50586085c00b818f0772019c488819901aa392401688f90fee03cc4538db3165e1de43de8af5046e265a070c1750e1e0b0c0b980e10fed19a61618add058a0af4035828d0fee20bc387428f89e603ac5958669051e2cca344c39f08b9160e1108aca88a709e422944f78a0e29d2105c4f7127e245c10589a3123228b46338a790182372a105c93f122e0c5c6dd8091181228fc60b8c670a8e031c0608689124619f42c1820b0d9e10cc45d492391aa234248cc929118a36ec4538cfd0d3a24644d084650d1a261458d826c923f0f4c5c787cc9233245c48c8e1711bd24666dd8aeb114d245e48b8907920e265a48bc4011232268c2a389170f76270436585f71342247638485c09233003448c87c31b76229c48889a108ca17046b98984922f36ec48b88a6923336ec45389bb122f13dc46280e50942139427f8bcf1345242e00684a881a303d408f80d0920f26b44d048e796c2239a481c0f901e61fda094c3c302520db2480c1e50a6e005247dc0950f6d23ce2b0844b002923be28184cd171123ae28486c891d318d46698c0a90471bc454c8a03181519561d388d085b311dc32a41b586320f7c1f0882d104606d435a8385145a28fc16c48d9905a0f9246ac3d303ee00120b2c16502ce2152468c3df07c2079441648bf8c5222ee21e8512916b07940fb85a506fe0f7a08cce170231228616282bd0156221244ec43307be0f0461a83d2910b06e44424625886210f4312489983ca07dc049489784f208ec2a88ad514dd225634e89d6910b0b8c04948818a6a1b9a43ec2ff07be07dc0c748798a0614245f440d782ca035c0c24061815209d200cc01908860182322c04d06120ce43b8877d18fe2c1c58e864513ea0ea404dc09b03b5099e4d6826690ef14242548bd889c30c24026839301de0cf43b88779139627fc3de849b0cd618d437885af0bca2fe41238af31abd054e57884e080ef01dc0a9455f80ee157a03fc07700fd0b4e03b82d290e301dc625414180ee0502437c0771c71215603b89b88f6f01dc3db403780ee00da414c0771a51209603b892683b301dc0ec47f180ee33b23d8c07713651eb603b8bfc8f5701dc6d3479580ee34920b5c07702d50fbe03b83ee875701dc1d541db80ee076a393c07718e5) (ReplayFast.packedGroup 6 0x38aa0dbc13d11b626b446d84bf11a604a446b8605036e232408888630b81070e03f8d94836f236c25f88d3090604a42e08c6b032f201406a8c67118d05be0e384a682b3303c6cd88bf141d054e703894f08aa22fa094c1291111050e1e286e70dd219dc3578d390a2904f634788da8253236c09e812911bd04f604888db027a176446b88cd02a607d400d88c90cfe15ac02f8af11196234c18786a30283120c5cc413d8d1a236a094c5c1135a235c2e6856b17ae2bc434788d3098a0034208848308ea237448a80cd985e215a04fc0e30d1e027c21f84be813f282446940918b82236a02dc6ed0385007e02d8059061e0502009c93b124601f400f8013013e260412380911326319c06a8a64813f027c4d0807d0656004c0f388a3019a0d3435184930252074c5de83a709ea109c095848f0a8a26846ba851b099a12da066c07d062e24ec1dc8bbd0525027e49d80cd181901f60f38013019a24ec00f8257114601f404f813d113223541ee413d82de26844cf88f5009e16dc3c188c0813f01f44cf88a311ea03ac12b813d013d04b628d8d3e813f0f145c183e50a36072c04f8899118213cc3798bc90fae278203ec07d00620d3203ec25700fa0f143538a55004a1e0c3828515086610f42898a6080fb23d44518257048e268403e83a7075e0ec40128427009e00944d088a31486010426689810e8e050c5db812d0cf612e20a1c9a11486260402084750b9e1a8c31a804d10f6255404980950b12050c24684b50a3630f45118cd510821eb43f085df0b5d050e4d08a43130201042a184b5090219d40a188db00ca08d446782c482870c240758391018a2d544c984e51a7a1b3a03ec8a304ae01f41e18363124601044d08a43099a260425c84bb09ba150a03ec5cf134223d40128a4308ea065c4c0882307260e443a385f71182335c46d4025844e01f41f2401f819a24ec0f3801302b223d4398801f06ce0f4c4518025074e0f141dc834d0286264c03081b711b5018611b80610e5906de47a81b71341085602d8403008e1bfa0dbc3911246065e213804f1c5e302a0a1c9a111ea0c2443d89551246109c0278c0b108a20f43bd89bb0fce1fc4384402591ea0ee41a683c507a60e9c4cf8395133e2684351816f0386302c3af88db107a264c4e7848b046e1afc46085f713c5007e0ac88f503ce1cc449d80cd0026228c33c830506460c7c1908215069a375c01285c904620f4c1b68043190209d42d08045003e0e440a180b307ba248c4d081cb009e27c20a1c5f702160d3447a899f032e050c264401f819a24ec1918321042a0094009815911ea079c398831f069a375c45185c904620f4c0db80430cf232042d085f704ea007c010804506da042c46d861f133e1a741ca823d09e613fc46081ef034508c618f834d042a0c141188bf50b1e264c46d82170ad610041c88a52836f1394451873106460c8410a80251bae0c7c1a6867906da042c0db899f0d3a0e540218c8104ea168402285f7047b1b0c0a1c8370e222e5c0a141b786da1cc402082151bae1724191867b060a0f940db8e59047a133447784b50a8604f43c181f90462163c4c982170ad61004529423d8aba155c02084b484630c8c10a8c810b1d089e0fb83e483e7104431a86df108621043e487e1094a19ac31641c3950204120cbc6b9181a05ba0acc93b1812146440a89810476264c10b801318fa151418b836b02161502094c51918110336176801303ce24ec17d882d05f20c0446d83c3019a23d40cb812906da042c09681c5036e070c4c085cf0cf207cc0ac89a10c6a290c19887e51bde264c640822708b611fc30e85a0844f132c00a41f3863e0d341c8899f0c1a38845c189a0832f0bec46d82f9105a0bb4123826304d6065c33c86770cf60c7c1b0834d0082228c11389a103e6260425c84bd099a14da113c78314aa230438280e30b3603144c941f39486248a0cbc5cf0786065c0f989a10c6a2edc4c08369021634020f9cc8f038a05620cbc3c30b9e267c1cf860d1c42268464781c517050336009893b105a0f0c17d88db062e2edc4c080cd04d2098c54281f2819b0c5c0e140139276079c06680131325033612d854d0aa2034c1e98c811ad1004e0f388a30026236c0cb834d04b6033411380e50925089e47a8317044e1fb43de8af9130220541494227988e2f8a0adc7790eee1ef44e08bca819b0c2411083910e622cfa009c01307a62d62009c25b17ea08541b58013102a2a4405782dc8027065c12d8bf5042a0d9c1e283a706d6020c04282310aa2172417d88a3130228440ad8c1f044e033469d88f5047a09d40098ab30c15004e10b834d0612268435185690ce60cfc13282730026211c3678521084e2304272828684e7264c4cf8de702de16343f584c884cb085c4c985f70b1a1f9424189e4847b021417d8273015208f4305833f178508f671e864684630bec12d8bab07ea20541b383c5078237ec2168473067e191a103ca1b01de29ca0f9c99300861824118886883cf006c49d4151888a13440a7c6611afd05360b381630e3d049e02981f302b9048e091801b0b7a006c72e4123803624ca08fc0511ba5004e36485090a06004a062c30904ed0206184886c8037053410b801b008203140938cff1496099452c834d05b605740ab84c309820354016895510f626a434582151032)) (q (ReplayFast.packedGroup 6 0x23e075852109061a04378808f02222084183807f160e0ed468387c70f8a0cec24e84450fe230e40eb87e3107e161c081428d84ce28c211bc237012108be117889084bb17c434641ad8ae2179a012c02504ba1b9a06dc52113fe272c31a856b155e2cf461e8361062206b4351865f0f220eda068c05511e9016e18783ad154501562e0805500b623e442880d1111626b4478828d0d1e12fc4768b1101b61fca0a2c71701210346254805580b623e402a888b15e216ec2e0405580b623e4378847511ca0514455805501a223dc2e087dd0b9e0e9c47485f70d9637cc40640d180b623e402a86a3028a22ac09b86f111ca13cc00688f1065a1af44e784f300b623e402a86a30de2239409b814511560034478832d0d7a20ac2ec88091a9609e406888e101a7034c12d835e865b17dc3068abb012101561a688e5028a0154455414580b623e43788475146e10a4478414383a6039470487410289016e4d6805a819b1a1420887c113963574685405b80b6222c478868f0952130c476800d08ea23dc06685c081d31d64048405b8d1e239402d80e911c20cb401f81430ab63122196c8e501d223841e2805b097e23b442888f1051a036c3e185c110ca2ec2074c05b135a23c4196828c81b7100424189bb0fce2be424c8c930c0603a406d84fb10490cb602d84bf11da17046b987c3135a1f9c71188f080b7016c4d688f080b71704472832d0fda1ef46e1805b11550cb600687090bee283c47b428d91ca23dc34784c5097e222c476828d0a1a22ac072829a851b1a3c25f88ed098a222c47b828d053731ac2e0428d81aa039445581ef03461b3436884591019097e41f88310d060eb43768b9b0d7a146c272856084bb14e441642438e36197a100c5f7129d002e33d8675091a123c1c38bb90ea60a34121800a837f1bc4664412f877e2d64097414187620b6c1e38db68213202c6a540d1809e097a02dc7690ffd000e03b8dc717c228fc3fd8003103a0344379869d0c0a2f846e38d170fba17041d3837f0b96082c613805b05da313c389832c8007371c51f8be1085e10ec3fd80030d9a1b4433b8a3880071e0c40b85c11a2e1f741bf820b0d460e9c06886f117f221043f08bcd04921f8c41e87e7137620fc343830f0ad62f8451f8dc707d21e4c19584e5193e1d44241880115e232645058d4b09c2182400140d19b8e28fc5f0842f03de234468b85c107620f9c1d3820b05da0bec416877300e206fc40e850d033d01de1b988b3117a230406881091186181434e814108ca170445c856b0b96189c208886908021c24241864f0fca215c4318e0513ca272c23884eb06a2080403b414186e6034408488c3027b003445e4109918222f42e08109141e1b4436588c50cee38a431a89b10686142404882170de218246b141098812221c2e088bd0bee04242328923117222b40888862821317dc2e088bd0212303c36688c50cee18d43788343042e358a084c4550d8e144c72f8d970d9a102417d8e1716b2204c08c83e703722e9c5e981f90a05034646088bd1156042446185c101a223142a3868f027a283c3668d9702b2186c2378bd2819b10442e5856b08020334126413d898a12fc44388b901d631aa068c8ab0212230c2e083090d46034409e813f88ca22e209ec56b009a0502068c5c10c6a1b4c455804d01a211d43788af119e6221c048804f01d6021c17d8b590bee0f9c1d386d111421b5c27282171a8e20f2084c8ab027a04242e585c0827b1bcc37688c50ed20ec41ef81f706fd042630284c910621fa4084829b0121042612e82fb027a231409f8109076104f614c8605099220cc3f1882b13fe1e1c1ca8309009a212c09e425d8c0a132441987e3106e1dec41589ff0f0e0e5434e8309009a212c12e89f70122085c1dc88c5027b1b64629813d0c6a17021dcc2fb07620f7c1d3837f06ea02ac6cc43b187c20f9c1e4882c875f1e64438436f86de26b4009436f8166082c3c188c51246265c2b585cb0a8e356c365840108d50dae37d811708c10d8628f8d1e867f139c24c43218932121c242885486230b5c70743058bae267a16ec3970d463274189816485871214276849885270c7421d428785e22aaa13bc32b04e73684451426b8d5a099c490426980262432132c6a304bd098e161805e847b0eec1c441b3839e0ed40d9423189f22c4a0d9c10f0d7614940d941e78eba118209ec653027a19420e3c3111c0106de13386cc832f099c2bc413d814a1ec2094c66308420d9a051c51f0d422e8c6a780a30116076204fc07f1aa5024604f88dd012204f400688d6813f233446d8091025204f446b809f118e065c45485c11b861eec4e084e10b2e1c220cbc09f118e060451f8dc71975027e46d8197119204f446b81290b821e0c01888a911960e4c04f80b311bd065e46d8091032e22a42e080550fba345c46583a706fe237c34685c908ea208c2fb86cb1be61aa43558742832f060409e88d7012204a40a98dc311961efc1c9877b0ac904f64d688da812302440db88dd027a1b2c0db88dd027a1aa435584370e8504f646d813d097e234c20881b711ba17dc0cb854704ce235c38489cd161d065e2fb88db027a12fc46984830252079c464868d0b92071c46b856b032e2cea0e3c1b711ba071c28186cc83cf17dc46d813d097e234c094811110c626b446b41c78c2e) (ReplayFast.packedGroup 6 0x22bc09e88c30d5a17044498251025e2312128c475117a1bc4121c635010d04f64d6813c84831cec0a441c38dde0e8422e415981d613fc1d084a113d615920aacb150ac904ce309840101d608840998d950cde19ac4e18d7c8267088430987bf0f761dec4e085931af904b607583710c89040610b82210686015207ac70909c217dc10b82210ae103a67038193129d0376071874c8163120c0e1409192fa2e7c44f403f890e037424d40039c3600fc6fa8e1b01aa024401f80f5020206140018bc101fa1ff427a8af11002120c24d87b90fb203a46728dae807f0404001803f012202c408cc00d114900fe0018101030a386c04882410cf219dc33d831d06320c5c347868d069a0554058889f0266206c08c88a5007e00bc34e81591492090c23a812d0e01055608082410d1e386c1a0831d030a024407e8af102aa1fec40085c501d2160a120c003030a386c1a18493047e227c07a87fa8277369454487e505da27fc62e83de8233139427986cd0275000e0808233145a0d341208585023202443788e1d0005090612083c10699090612080911c3604040c2833309ea074c08c86f1134e1f544ff868d0a52302c1d384a48483024409b81010d1e29243468119030a386c1208493051a134401f8c090cf60c7409d8159069a18d433f813309e61a74380851b08a50566379813a8233040408c820a82030244080893d045e386c21286f3116e0d340068596820302441178e1b084a22c41468937020209442a34101812208bc14689371c36109445882510122209c70d84251b2e144c26a86cb088624fc26c86e305d62862052cc3b0b2a2bfc2c8860710de15bc190409182b21a3c0c284bf098a040410b8241047e24dc0488891126624f44078605160a2f843f688b10f7a361a048c0a502b21b4c2a38090820302940ac83430cee02441a183490d1e13140ac8425063a04040178319069a19e425f81850d1a04ec34e8ddf080a18141218936880b2244499826d11610566052858701d104ee45285f10815029605285411c3502962cd893f045e056449e8697014a23f43478c15097e22c42598932814b166c49f8159127a18146fc8697125608bc1a5813b0ba217041e08635069a1794549830f108a1dcc1a388e90f0a029420287b68b3738440c28541068a32fc1a4831d047e1fea2cbc4d1126d150611988d105f60f9c44c8ac11cc512ce37686050bc50566413887902971aa42a0413b827608ba099c133029612cc25784b1198502460ac8090823f047c048406180c2024214cc2991cbd054e14c81528017002c048458f8e5a02422c3c8b50121046608c80908af33744048457790fa0242070c0e1012115c645080908adb2174048456999b602420bec17d012107ae0f580908ab7214c04845578b5a02422a7c615012115362ce80908a8b175404841938532064a2a0c81301210bfe17f80908a6f2b5c048451f9c86024228cc8cf012113767288090882b105404844d19b1a0242265cded012112ee5dc809089732fd404843ff85320ffa252cb59012112664d880908927326c048448f92960242239c953012111be2d2809088d72dbc0484467953a024222dca330121019e033809080cb019404842b7856e024217bc2f7012101ce14c807288ab0a6431542b985720242221c61b01210ad615a809088670a64314406b80d60242145c28b01210bee17d809080e30a64038429585320a5215fc2bf01210b06160809080db01b4048406980d20242216c62301210af615e8090858b0b1404844298c3e024211ac235012108a61148090847f08fc04842fd85fa0242119c2330121109e2e38024884313042b0440985d614521fcc0df0e050fd626283e9802a1584225847e8783339c048428d851a02421dcc7f91799023604681e110750c46131893285130a2404842d789ea1484188426384c6212216ac2d505ae217a0d8c1b11ca90aee15d80908247048c47e43b78d3e324200bc017127d05760ae80c102bd056650786cd0a062cda058c3b71b2e1b3434683b902b215b439a846f016105660ac889e8773326434681b7077230cc1e043b981662234453888f075a06dc34685c9076e1b2c2fb8475104617020acc585016622341db86cb0bee06dc64c81590dc2229c44783ad07710f4e3668d970a250f065168153129e381c11f8623056a15642894159823205621d7c3af08250ede133889f076e0244059888d0d5a223c35388a7075a06dc30488a307731bc42e085cb08ea23a21dbcbd90c460bec3688bd90c461ab435481b71bd6115c5d989d1010a023417181f907c502ce1db88a7016622421dbc8a3036e1bc444889ad0062170444f863508ea021c2fb8609112602445ec82fb11390ec61e983de836f228c0db8890819b15ac06641b7876206dc44f43b187620edc5ed8090876f0ec434784bf11361b3433b8bd9076e222c1a2834301aa085c30843b78442184406a80ef110e37cc0f78ae087631a3c20084bf1136120c27288770932224c3dd89c1123906de0db87350761033638480cd0fc90ec628185090161090e2fb860d0b4209061208090830b276c048409798b2024200cc1d30e7e1c343ed8149031206142a78553012e006422184d304850b3632d82cd0ca10dfe281896886e7140c2848b5a86bf0e7469b43518aee0fe2188ca071435040e18483931a6d)))) (q (q (ReplayFast.packedGroup 6 0x1ac012406380c6009207cc0f9004903fe07f802483db07b401241e983d20092079c0f3004903de07b802480db01b4012444b8a1e00920bac175004905c60b88024831b0634012417382e600921edc6d307b5109e3698542882f1b4c20b44258da6191a00bc6eb002d1086371801688171b9c00b44078dca005a202c6e9002d0fe629c801687e315f400b43d187a2005a1e4c3c9002d0f1e1e3801687ab0f5400b43d787ae005a1f5c53b002d0f6629f801687a715fc00b43bf877e005a1e2c3c5002d0f3e1e7801687671ac400b43998d5e005a1c1c6b3002d05361cb814c84bf1a7412f408f86e2023a0a8cc5b02a1026e614809a803f0e5c00f4153873e054a1bfc0ef07f10df61d98c6c83e719fc0f9437b85f6156a151c6f1054503761d080dc86f30fc45dd406185f601821a0c395112900f61b8803c862f13d418b40898d4a022219fc485067d032607780c886771adc24842f384660bca17ec2fd0a3d05f6192817c865f0e0c2b8432d80362912156c6a905590c861678c24830b000c0c242ad8c2e17d209ac13519ba30420c1c533002d044e0c182ad02c6044a18bc0e503a606220f5cac516c22d1c19b4065810607ac0328235058904f613e8275027a14a20d4c44b08f9046e0d4811a862b33d435f43118a6a005a01cc1410da600e44c941418282005a182c0d1121a36844de42f5861e007c734855e85e70bec15d42d188c21c7c37d8285062a0de20c2c185135215a465983448347068c01240898c02307201bc309009a02241c982d1006d0ba6377845c85cf25744a18296833b067401242d38a0e009211fc23f1c36008401382cb88b60bec56d82ba850714c4210427b8e260092114c50317e5082e141828510a9078e0f184c1107505361ba8c9d050205320eac3fd10a906fe2b585cd1a55054e4da82d282770be41ee40238cf2008c5c8411385e21c7a084c1cb134d040627987a881f7100419e8a530ef219ac3de8d64807300e42e040db98ee01e65e286ca807312a400b863503aa172c2b581130b0a1bc407a869f0d461a841a680fb00aa08040808a0509ca0b2c112821d00721fcc4e589bb0fce201c1f5858b1532194c20384790cc21dbc179807917d6215201cc1d5002e161408980f50d460d3407d80550d3e1a841008101140a13943338af1062219fc2e586351c4a15ac01c82cb043a089437885211a1a101c42a8beb0f6a1f041be80da82031bc431a82211ac503ee00180fb02a503d6378813701ea0154001822f0c1228d409d8217020235541a48677063603f421c83d281eb15ac33f8109107a20fc4dd87e71bde03d4241875106120d3457d820109ca3694197849a81eb2bc449984a505f603d41f341098de218d433f86d7074e06fc08482010c120d341d684a50245042638487e90211044e25481d5001a005c25481d50452044c105827a8227044c1ec805485971bc431a8d628453005c49e895910fe12a437881d50226015402685c10ad6172c31a82cb0d262ba406984750802021c66f85f70bf2181c114804500a2108c40e879f0f4207ec4ff89bb0fce0d8465182d78eda2152114c2fb003608a411a82d704e908a617d801b103a08a423382d785c20af2165c4c301a509ee4c184c30bad044e254800d02261bc400186091306130c23a82430609044e089820b8946034c2e04113800610641cc83a302260d320eac68f098613144d6897d04f617020e7c14b05960dfc36641af8a4218d43788a1b05ae07543da87b9039a27fc3ec81bf155e31841d9882882ef014c0ae87a2822703ec01240d39486260a03ec2fb07cd005e03e820b11f2005c1b888a71342034c4d1868d095226b42a38af10b82172423a8997130a15ac44984010225034e0bb820b11f201f400b837105ce229a00bc9a1180e005c45389a10952034c0bbc9a1001a28aa069c017114e268c49f89a1041623e403e830715e2261423a8177004a0d7c08180d282ef26842a386cd09ca13dc39a8997049a170200bc20b11f201f418380eb02ee009400b81af1346151c36586cd0bee13dc2218735132e1004110815b0675005e0bb80171346151c64b86cc802f268410588f901d601f400b8565135a265c302840102b505de0bb8906835f082c47c80170de611720bbc93f041623e407581770ef21ddc38389c110621ef410588f901d606bc0e789a2835f082c47c80170c0a06ba0e7c9a10a8e224c48e4177841623e403e8307137a0bd459780170726085c4d180e1125102760eb809d0291025e133809681a715b4494407d927e0ba4488801b114e11d44d0807d13461bcc10588f9002e220c27980eb001a2f2452689970fae2024512823114f632c42a580d3149200940e785cf09460cb429782cd02ed01f6488820b00fa17041b7893e85d32444491893e8187030c2b142e78952268216acd3f0aa6069c0ec41ef83de0092165c5090af10b261d18244804b0094460425185d209d20c8c2d50ca60b24165885e82f70dec3d8865a82ef16243e94069864e0e1c1c4828902f605dc049848f03d601a4162413f81fa01440af413d85ce0982097c27f057901de4e0866c804b22c42e089ad117a01dc457812f019a009430487090fca272c588813e819b0bec2bb4025935a22f409785d100ee22bc46286b3077e0094213888103220b7c45c85770c120332097c9ad00ee) (q (ReplayFast.packedGroup 6 0x10dc01bc909004200dc027801b113d00de37884f50d4600844788393061203bc0268d37067231bc547897d0ee21ce43eb883d15e21e1c52d808b006e227a0d7c26d035e25a200cc26d12d200640d7c5471b2d006601088f102b6253c49083930612253443983ad0da210dc272899304e206bc378802111e203bc026894d1a6e31a44be87710ef22bc44ff889f076e0062138c02111e20e4c4a6887304e206be1b8889f0b822bc40d7897c84e300844788993075a0c1c4a688731a6e31a44be87710ef22bc43c3870d113e007c18b426d8d561b2a074c6ad01d109ae0a28495018108e60f481a302ae00941698ad8804300844c9422b854a05c4049411383da0f9a063c14503be07b423783b081830f7c1f082f7113102b60fb8d148043008400180ad132a183449b8039147e030444f87fb1b7a0b2407f4021818e000c05689950c1a24dc2e085cf00421a5c3768655184d008649b802111a204461808294818f0bb4010c937147e030411587fb0692008413583de818324dc01c889f000602b44ca860d063a0d1407b83a3048a11944be826d0d2e234434e83bf069902b649b81110226062c05682ed07be0f9c0dc8181147e02bc135822b063a0d1411c80c70182151c355868d0d1e109c57484bd149109ae604813c815b17040c5889f0226044405682390a8e1a3431a85c917f508e600181938d9a1b2c6cb82990331062e01c89368227044c18e831b066636f43fd417f92ae0092089c345068603dc1154111926e044414d84610d9a19dc34682710685044649b846512fa12a444f8229015a039446883a70222170449189091ae61f0c3e289bb107e044c3668bcf0d2a2fe2089c4e50a122ccc4b48bf90d5217cc0c54111926e23441d38229015a19dc18c868d0d1e1b343658d97124217242ae85f712d20f9c2f482ed03161a8c6138528815b24dc056822903261b3470386d10cee1aa41a28969089a116408986550221044e0f780f70ac605fc0cf4111815a24dc0c986cd04521aa44b484410cee0d0c10b834501aa1b442fb868d04d6151c34a846512fa12a444f8003129a21cc1cb85c1124609c431a81f312120f9c29381111ae6072c44c83310f961f1416387490ece1e340d6801f0225064e3478937015a08a428489690d521b2c2f4818b0952227c23080e509ca11944be8003129a21cc2ae83e107ce0e9c0c98921072e20b41e185c1121235cc3e587c30f1a1d3c4dd82f4831710842aa868e815b24dc00186f10a8e1a3c36686cb1b2e0a644b48199060617ac2f48421080e0a541e481ed094e0f9c0c584ad015a05fc33e802506360cca115c23904561fea1b1c38307a20d8a1c3c6cb0d9a365c22182d312d100a616082bd005201ba17cc1f500a60a541f2882d05f20fe420285150732102a14ec3a9075635ac14e436d8622102a1b4c5d11325051e13c814708aa0fc41cc842b065237ea1b1c289070d0d7612a8522829b0eb40a6434787f21012194c31108410c0e18c83bf0ec9053e08b814e85fb010452f42f594160bd2172c05305290a6e0f783e6852b0f241e3809285170f14205425b87660e645ad422f869a0e4406841db80120ca2081c981069a040c06841bf887a05d41ff82a5071a07b414a8c43033905f611080ef15ee0e74539415b88961b42099c3110ac104ae033819e80f301e449d41298496076a091c28b02fa05d41c640db8c5e101203cc0db15e201e44d689370ba2100411788e51122364c07581230c1208840ad8b2e824726b449b8123001a24f42e080db0252151c3658bc508860fac2044129801a24f423a86350265048e23280db80f226b449b822f11ca216c49980b101b6224203cc9ad126e23f403c88910246036e485893d1cc212a42e084750822093453381be80f326b449b822f11ca03ac03c829b126501e611788e501d626b449b807902520e9c06d812a82671bc40438a370bee1b2c25586d0825703ac200893d0266181434b86ed068e1d7c12d87d1162e20542a28362825308bc47280eb00f226b449b812b127a181434b86ed0ebe1f4418f8663060604a2095c22f11ca03ac03c89ad126e036e34785c1097e123c23a86f1146e036a03cc9ad126e08bc4728465001a24f42a3868f0b8204ac1ec84b114b201e41b4836d1ca6101c55b831f04ae203c17287051226031417e4079845e23944d6893708ca003449e868f0b8204ac2588a5907b20f3c1ea8913012601e4062835d06460d8e25c880e8257151c205842107aa1c143654079935a24dc11788e50a8e1a3434785c115d2031420f83d707aa024c0958a5906c60fac03c4363884212f458c82e50e0a0bf41fb412b883e0f5c1ea809302560d8c25784b1097219f42048581101d107e1b484b1081508be11785c088131084204840a845f26b4248822f000624dc30484010e1204e43f689330f7a107c23284a1001a13945e7893c883f03541a48345063a2e0209cc6090e121fb43d384010b9e104463584790272107a248c0030d1e3844247c6090e121f943f489cb10162c446a58c2c81b7209c169844b01b511e6304886283f305c40e44181830207e20ccc1810a25041e0c0810680e70604039406f830201ba012c1990049067e0cf80248337066c01241a183420092230c50d0049116e285802488a7141401241df83be0092033c067004906560ca802480d7) (ReplayFast.packedGroup 6 0x35c03c81930316001412e808b0a8e0f140a2828b033e00da045c5c104e6243417d84f501a203bc2a388a300fe0a6c10b82230266102c1f5851916b6022c368429b970a2cba12ec36f0a8e0bec1ef8875077e110c36681e7048b13542044223877e0d345c282968283050403c421b874e23ec14a41b585f609ea0c9c07901ae0bec1264111933e097445240d78222035c2e081b4822304442a38192836b267c08cc18b02270034002411181ae17040688269022200140c5830702f9044614d807881af00140c580790222044c12281b5053604641cb80d70d1a393c2f841ad835a1fd431840d783a6172c304856b12aa21ec4cf82690de632d427c869d061e20ac41b88331bb2272c3a787e30436088c4d280d7050e0a7437b872b02c614b214dc24d060220b414a81df07c106d61a683bf03690a4e18783ab0f6d09361ef83e703da0a52122c5470226064e0c581931b2e1b2c2198a3f03760d146de8292837703dc07f843a8227001408880790316044c06886091bde1fa44188091069a06ec06280eb114906ee37984c881230e0c1df809108160f841ef81bb0615044e068818b000a0a9403c8547048a101c1e48295105a044a0b7c0d104d209cc3988b2e822300140c5807902de04440068475133e2bc44c184f5049905be14d8d2d0a8e1b340c5824502dd0a9611084f502fa19bc54b429b80f2034414d800504c60d3407780c485470034487429b822201e2141c10b050507c600d81f102ed0a662a38301105a0a5414c4101873e0402088c1e907c2044413d429987b2102a141c24706b50a0607c80f3103109b63ce879910e20b3212fc4010f7e1fbc19f88710e6e03ec07880a484af01ac40c4251858a0af4033806b05c233120b7c40708422bc40b7419f87a6101a061c4610346030c0cf407f90f62604068807f121909163658d970bd210ca107c94f1b2e10ca0f3cd9714fd073e1078260831701e40b5c18b02d610141f083df03ca0c2a0dbc37506ee0a04190816303cd062e03c83f9105a0f7c0b5c079015a0a52099c39907e2101a098c3c507c104ae07284ff02561b0a096ca3b025720c43dc87e9017504262548018813f07bc0b54039852a0f82019c04d01d63064096402180060614451401787060f4400b82df04a100660db88a4800b00840028019126e00e402781ce803300644ca8033000a008447883a1126e00e40c5889f06e2242412283c50c1a129201cc937000a04ac00c8995004223c401983a1007209b2002c99300660084478809f126e006c44f80e300322654002869707421bb42e08041199e36fc4be848b090212fc25a883d187d001604f8937000a0f1400d81e51132095c5258367175e0c8c14583110261027e4848993006600844788019132a013443984ff01de11944be807f1726227c3da8a27098a127c3e085291a16104428d8b7907ea042c093403384be04ac019809f0032265401088f1126e006c30683cd09e630c409987d7021109c64ff82ed188909b622e889e84bf00cc49b81ef000904ce0028033804223c40c5889f013e00cc4848371060e00644ca839f17ca1c1c418802111e2006405389948067242401088f100660dc40e789368067242401088f10032265404f839f0316227c019812b08b900ce4c9889f004223c400c8995013e0e7c1838be50e0e20c43bc87bd079a24dc0f788730c1a00cc2728235124204b44be84bf026508d60f783bf07c10826012838908ae01ac2d58510839f00e444f412b80321bcc4ca409f932600644ca812b013e008447881cf12420e5420c897d15e2227c02782e8839f24dc0e781d583da077c0c7846f07bd073e17f8936813f24dc00c8995025613cc01088f10de6027c4908395168a20dc3bd81cf113e15940638908839f07a40b5c3e707c20f24237409f82560e0c1df8091013e077c18583de813f15b444f8383077e102c00c8995004223c4439814507c62424237809f07b225f2095c993025624dc49080c103de05144848019132a008447883950d3a0c244a68873074e073c3768039113e0f341b8812d0aca343c726897d0ee21c1c086810f09d613ec25f878702d6097a0e7c1ef079209b2095c93703de0bfa00cc019126d048e192812281c305d4095819f031e0adc1c2403784120f7a00cc1cf01c200e444f89930b8200642fb802111e200dc484803106de2484027830917ca31046a54037839e00e444f802111e203ac0708019132600dc14c85c10bee253443983710aca1dc43bc87770f7a1f8c61c8d4b0a8e1b346cb84e512d231bc2508a0b0bba17a41fe809110aa248410c82490409073e0708039113e264c2e0802111e211944be81551246242202ec4fd00ba0ff422284710f72111a070c019132600dc14c8039113e170401088f1129a21cc117839d1c0e1ab4018844b09ca1184484896906e217742f4868d01221bc431a80e10b920a8a070c0eb009a201c40489ff1376351c1b08beb0942282c10c81d481230efc203407f81d601fa01bc0391326170400c802111e2110c21684a512d20e9c35581cf070e1b341e684d709aa038449083930122242401b836e8123227c01088f106e2251c17e809081c3038415a82350ab109b623783e6835f140c0fa828280ff01fc5c9415b88c21b4200cccfb0031022e22b82c4803309b44b48019035e264c4a7892102b6))) (q (q (ReplayFast.packedGroup 6 0x2cc1a6804f0726302c547883c808b007403e81cb094a0e9c00285cb0ad600dc378800301a20bec063813303da0d344428c0b108a20f438887e70996065403686d10a6e1b3415c813d17b201140278b42808700dc03c801d05f60004002895510f609a400988a3013a1bc420085d11c3a0474068827301d60c1c04784e709e202940618042818b00142e880370de2007407d8d63074a17e43c787ac818711d4378868318aa17942f08d190a92012405dc1490e7a108a052c0eb108a20f43bd89bb0fce1fc45e5408f806e001404780eb08ea174420086f10d06007457a82110f6a1efc3dd87b900921df44ff81b30f4a1f8c3ec817b083a19341d7409d8002228c009826910f6255401b801d000a1bc42e58635080211d470e8087023a17e4068827301d60c1c03b87ad0f1e02241d28305061a1dec12f4089806e0eb40444077800a00dc31a86f108ea021c2fc86070802172c2b58683094208443da87bf0092272c4ff81b3134a01961b0871e808704cc1a6403b81260a241c24001822600ec2e08005080200ec00e818501a200dc4aa8269133e0da43788475000213d458187bb0f721e943f187d9083a296c67284e90aa6152c20981a704d9000623a80370de201e41b4801d000a100417d81e907ba0e9c021834d00021a8c4c084c71516019442180451a89010e0f48545031e0eec140806706f606a40d14001803a0bec0f483dd074e11d401b86f106d221ec4aa800508020614068804d069a010c02284230f3e1e843c389ff13761f9c62a85e11b820edc6298ca300ee000410e80a480ef328c01b86a3003a00141508c6315fe089442a404383d2010c14081570472048412b406583d2057c140804384aa119a01dc041000a17342b5803700f2006c00e818501a2013420080430de211d431a80871a5e17dc30385f900760fb403b82a301a6130c66f806509ea2c0c3da87b913961f644d28a5b17da152a032c0370c6a00143788475010e17dc00e82fb030a03440f483dd074e02241a6818f00ce0194235881c811300142b58401009a173401b863508ea34bc1f6803b0de2021c2fc86070d460ee42f28249107a26ec3f38c9f067e0b5a03bc037000a03d434a86ca8087001420085cd0ad601e400e82fb030a034402181b501de13d458182110f7601144e089e6803f020441c85e4803b007c01b8079003a1a5c37680890b82062c4ff865517f10076002801f00ee00dc03c80890b82172c2b584a90032119430484010e1204e43f287ed130621ac4a287870f7a027416188d101ca007449180e91aca1284482834d090e13f40a04089806e1bc400f84750b8200143048243006d01de0688077006e1bb434b8089000901de00f80d1000a01dc05d80c50cda17043f289cb0185031600f809d08ca03bc2e08005044200dc03c86091b4a03143f2834d13961ab44a7820f162217b40fe890480ef0014068801f017601dc33687e5139602c40618528816321fc24f8693003202c410940c3806e007c0028b1104261a3a03bc005003e0884183809d073a030c19b80770eed030e1b88108813b01e40f7846102b6381c36686a9013a10ca05dc0d1000a00dc23a8cf30b82007a04ecb010185012e378804b1515007e002801f006e1a5c376808901a2182404e83a309fe2aa46658831042e1ee43f48e0b0175027600f8005006e1a5c3768089023a0342044c221073e332a00fc99f000a10041b4887b12aa00dc03c860904d2022404e832b023a29ac05688d1031e0e9c654834d0f161a8c1878397003e0dd414280f9029a0744178804908ee1c7207cc4fd08e2111a04ec03700f2004c134800501a2088433683070fca1fbc3c3877b02de07d4131834d045e1a8c1d6833d06ee0354077816108c20672044c037000a1bc4044832b023a3874535408988ea00dc378826901120014200836912aa01e430480d1013a088433683071146358c3f687e902fa07a431786390c661e9c3de87db10161074211833f050e103c02280f9098e128c209879d0f2e1494630866081f305740af80f905020d4412a8488811300dc03c899f000a182438487e91016352c3f289cb179a1fb43de87870ad618d4200836910f62554134824903220cac08e8a6b003a234407283a701d23594250834d0cde199c27e8397011205941bb4191800a00dc30487090fca272c5e682690492004c03c87ef0ef627fc3c3867f0ad618d443d895501a20884183816f04c60d3411786a3018a0eb46888377038e03bc07886df090a06ac37c418d8a4610920c5c0050b9600dc31a86ed0c121f94403882b1b5208346ab40c388b2030a08eca3f0239027609b80d10e6221ec4aa8037009e001411086f10c1209a4009816f0ee21de43bb877d13fe1cfc3de89c10fc630e42c6809d03221c2c33287aa828b048440c4141872e082c02d411d823a3482099c3e707be07b40c741198c761ca2088c6610e4d035e1d983eb081502be0c68384806f046406b8037000604444cf40ab84660bec25283e7077e0a5419780ab015e0bcc2f682ca8223035c03c808b8296000c1198499145a08fc659403781ae01e40c58005032600dc08888f7133e15b41a68393061213d4077895910fe0bec00d85d11606084407d87bf0f76011410b8225043a1d3c4e0827d04ea14a417087090bee181c2fc82bf02ca015c0c340378282) (ReplayFast.packedGroup 6 0x2e49d899f09e6031c074800b02f600740b9811d00ca0d3407d85f707f61a741cd88a30d86039441887b91ab1002e4cf84f312aa21ec068805f0de6002c1398019073e02243068831106a1ee43ed847517d629ec2a581a7004603bc0078a1b004d008e4cf80d100be002c13980ad05b6006404488310f72243418380e909e6008c4c08dfb098e2e4c061817701aa0a54236815e8047267c04488350fb61bcc27984750a9629ec0d388310f722fac1cf895510f6128c0118db5004f293410f8219149d008e4cf80fd069a1a7404488370ed620ac3c3860d073e035419a8075004604cc0908d2702ae0a5413783dc8047008c0134075833a068c0b0805715cd009e07a8510804710c421e8455004e00ac01284db0345006605682db0031002e068890d00161bcc18384f312aa21ec1cf80890c1a054c41b87d710121dec3b589bd03d61d54401847514f6152c0d38b6300ea02841788099055218fa005c0ad01d213cc379800b05b60402005c16705f6034407480c711461cc403f8e4d069a0e0c1df813d0a8a002c0a5833b0cfa2064011827c80bf2434068830701d2267c063805f1b4209cc051886101de0e8441b88310ef61ee419e82171ab20fec03240a3933e13cc37781b5073e1c8c41589ff009a21ec41a87db0832028c41987e30f0e1df40f48697060e183423a827b07c20bb441683a70382195c1de8113069a0d6c08d837680bf267c34b86ef01a203a4279890d018e1dd409a839f05d21c8c451882b03d2099402f834c826b2434068899f0d2e1bbc3ba84f3027a17dc35e8831036a1ee43988d5907f604e2001c109024602440014125821204d41e481c50815040617d816708e60b9413e40ad87a602b207ec1e9077e0f74416812507b207e2044c60d020101de0748077147e022400e831d011e0fcc05d40fb818e03ec51a801d04b2095403282db07e604fc07e80f900a2131c416812502ad05ce00e80cc810f021c23140e182e610ea054c16705f602a40a440cf8d6e12345f881e1024a14f40bc81c8814b03a407c82b3014900ee0ba80e103da077c0c7803a819706fc0ba823c815300ac1624007800e076a038c0cf0196066c0ab80a900e1034e08486ca815b0964069403983ea02b401c41818f0a0a0a0bfc34d000b001417f40018af600020a3c1470001008e011800082fb0ab4000417b9cb60002006c00d06f105be26e800082cf08dc000415d885200020adc4150001053614680008297186400041498a9a000209ec5570001025e04b80008273153c000406180c20002099cc810001002e0058000825b163c000412b832e0002091c7350001044e20680008213099c00040fb912e000207cc9ed000103d62dc800081d3154400040d38c820002066c3590001031e13c8000818b170c00040b5816a0002061c5d3000103062da80008177197400040b38e320002058ca6f000102be2348000814b176c000409d9a7a0002047cd710001022e4d68000811328a40004087801a15d203ec00d0e4901de542800080db185c00040658b3e000202ac22d0001010e30e8000806f166400040298b420002013c5a3000100862ec8000803b08ec00040198002154411b82fb04fa0b941f2400d8b0a0002002c1df03da11bc0c78093051202bc16040038d9a0b4c0f34001800a00040014005800a0034001c079003a00140108027000601b4014826b00aa006407584650b8231ac6d14029803a009c0018055006e01e400286970c0a00a407784ff025900a60f7807c804f008403c801d00da009c014892304ed009e0368021006e01e400e869704d2004c17d827300ca386c11980d500ee010c27f834d07361b0c41588370f0e1d3c02d827f05e60af402b8459004e062403781cb010a020c1ed83dc80ef01b40108013023a09ca036c079003a01b2018c1f508e60bec00980310776063c14081e300ce05fc6934021803a008403c806d83ea01f2010c079004207bc00e807c8087007402183c101a1010e02188a28043007403c80cd00420d32014c0d10006267c0a5837317dd0086002802909fe00840de80d080430e6c01b86a3000a0074010812b00cb01e400e85f700c900a603c801d003201f400e807900da0e4c63a877713821de438680e5000a072c0f2889903ee11bc03b808709ca140c284818900ae022401482bb0bee146410b8da50b81022603c801d05c60302043c00500f200740368077058e1b442fb80890ba2021a044c6d1088610b41358c1a810f0e4c63a87771382013418480370d4600143b88c570f0e1df41d682e700b62b341bb81ff02ce021c3b1824f0eb6089438540878e12001203bc99f0be202c4196890e80db0344001808b133d019611982fb094a0cbc1f34045822a0daa021c005006e0e8401e89d506c900c6091846b0d6e1ad40368b5a8003010c2e08043006e1bc400080050062229470e801d0006034445280eb006e013c4ac887f0c6a00142e586f100f20bec2008475010e034c30385f9008a243c03b8065069a395c1e5831f08e607b43e64065809a00dc37880050612029462a8c5300c901de02481d70175011623a8005006e18d437880870bee03ac00e834b060e01dc0448251042e0312018c03700f20074252807d03720e9c31a86f100060344002804501de0604042803107b6080423a8086806313d437880d10062)) (q (ReplayFast.packedGroup 6 0x267c37988a3072a1172000c0031146006402083bf070600040ea814b02ea00ec27284d704121334638807e8053087c040400189760bec0b382c500d201ac00083f30051006e00182fb02ce07a4239829500a6019c13a82e10575006603680d1005e004c0018955003600ac4dd8789136a1d2c23a86f10c6a21ec33f890d060e006407784f5073a0cf401f84a109362ccc61c821f04320ff43358a2302821bec42a85250e8a17f408c816d053e061a015c0030b9e1bc43d087d7101220f401a4019800604dc23a85cf0de218d443d802b09ca006442188410fb61f8c2a986dd0cb20e3c29282f103b10066001802b089611f464184e503d2290c4c085cf0de2255443d8109006e017c1a6881100321f6c20b86dd02fa146c1488281009e0c045bf8063028a349a027c1e9031e08ac0498381055d00ae00181e914862604378863502121b3c2fb809d1a96123440389ff006e0d340ba80cf128220b428d825307b9006e00d802b0006025c0ae82fb02ce04b415e845705c2018413a805100dd00be068806d11461cc40278065005e001a032c00308ea173c378863510f6025c272802b03a6050c7048bfb04821f54024877d13fe09a4001867f021e0192015c09719060bec0b3816f005604b201ac0030cfe18d41b084751a9600d432c838f0c1e17f417887950e3e2fb40d28d0880db000c4cf80d10d2e1bbc31a85cf08ea015c03680030dde1a5c17d81b51b0226ac430406d8006267c42c85f70c6a034434b86ef0b9e11d402b84f311461cc402781c31c9a05fa032c37d0f61017e001867f0c6a0d8423a8d4b0cb20e3c30785fd05e204443ca40578c1a0e7c663402d805a041a02ac003087a091201cc8a300260c1201bcdb1000500ce41c89d2800717040014023863a03dc1a240038026000a006c75716f1000e001801f1276000c0068023001a000c4cf8039121a034418388a304e600cc27f83a1007a0564338870707f6199c41886c30bee18340a4403381a2228c13980550e620034001890d03de02441a683950066260418880570c1a0d0427280e90ac6017c12d844d006d017e006800306520db41f8829508f62d6a01bc0c70166112401b4057801a000c04f4055921a0c1c006800312aa0ecc0c1840b074e0efc14a834d012a1a741ca835718ea343c4c087710ef212343be87870f7a217c1ba8377059e07fc0b0843509c61394505400d8006007c0064025875a120c1ce80ef18d2251c3b88779022a1e1c3de8d7b0281007e0848229013a1b2a006c0770019003e085809a801b03444cf8697127624344aa887b01d21bb402a800d069a0e54036800f13d22754038400f875a0e5437683070d2e1a0c00f860d020a2a0c395882b106e134c0d5877d0f0e27fc3bd805b06260edc1bf833d043e1be405e81c717aa01f43b08320801b1bb4074890d01a20c1c34b8683127621ec001805f03ea0194306839f0d7e20dc418877b0ed61ee4038800f0032139422d8b5b0bba01cc0f1898109062e4c18a8beb01e200340fd821904060aac153805705da009407c80e080e703cc140813306b901c6074890d060e000c06380ef199e0cf44c08217098201c4046808f016101c6074882d04fa03040298866801f000c49d81f501d2006400780f3050204cc12a818d0d89003e0fa801903c6003a032c14b0151017e48680d11146017c306839f0d7e27542b2405f829604f202ac99f0dda03a406886971276031c218843d00ca01541a6839500da017c00f893a80db243406880c7114609cc2b282650ee10196068890d0006114c26b84d501de0e843ba8ccf04e626042608733096e01ec0524055887a10c4074899f018e015402fc4550165015635b80e901a22434001816705f602a401d877504e609f40fa80f90032014c2d5884e8087042402188ea80970e74634402782121184366402382e603a4063801d00ca11440a380aa803f03a406382fb02ce047c0584019877604ea007c19d02e2255c4168d270171002e229803a800f042436681231905000e03b893b0032002c068890d060e000c27a815b073a03bc02a804308fa027400780ad01d2031c00f827305b6001c4c084c7024a081c6c582170161001e0ad806d01ae001c14a80730bdd007e1a680d1073a03bc27a830710f60a5c0818b55151e1dc406b86670efe1e1c1d3829510be02540db4019801603444868307000613d40ad839d01de015404e80c7067604cc05d83fb09421efc3bd8c6904e6098c49d40038016003c001893a801f01dc013834d0d4624341d68019045e0344183800b0de221ec06380e9001e13d40778023009614944c08055013a01b400380b1042e0cf400f87790c7218cc3de87db14b60fba02ac0e9019a031410b83fb1a820cf2007c93b00be03a4013834d0d4624341d68019045e0344183800b0de21a0c4aa81e9001e010c04e84cf05a601540368981090614846e28d35108a20f43c6872f00b60c4c142808680db1234095405581d2031c00380b100aa04cc140807080bf0064013822f069a0344378890d018e228c13985650ee203a413240279276098c013400f8212003c367402780320344005893b1146009c017c39d087d009e0748027190601b4007402782121b3c04e83ff019605d409985ab017600bc01581a080471bc436e8a210bc100660a6800a801f031c062844f0165) (ReplayFast.packedGroup 6 0x790116004c04580031a5a0002001c00302d60014001808b133e0424365802b0d990016001800102f60d34002839b011602ac57588a28007000c045890c8007001c001808b0011000e001800102f60d34378803710821f8c6a585f701a6001c045899e800f001400086ed02f6022c1a6890d006e20f44e789e8800b00040118a3f003a0d2407f81bb016a10bc21c802116b500060458001000a001c0fa81310006001c00280d1009a255443d8001121a0c1c00585cf002a0e74077800f130210442418017133e00bc1a681ad00321dc43da833d00222e4c222821909da1bf40b288550f9e045400687210f850066001839d0822173c02681ad0032120c07787c1139600a45bc8d0b0c5e18dc08b834f0a3610140a885b1052a1efc2b980950ef600440224019890603bc183804d18d22d543b884ed09fa1f04147800c802f000c24184110c1a13fc0ee805d164e33e43e186990d36053c5bc400f8006001c00080d1000a002c0fa80410072003c1e3802c802b000c005890d060e07d40268041029a267c1d080ef09fe003c4c08483172619c43da87b9139600a4418856d069a1a744f4864b164d003e18884c10ac223cc5c485168017000c486830703ea01344aa887b004e267c2e7801b073e183400589810822120c17c8235069a1a740d6800f164e13ac27d86fd0f9e00343e587c30f8e1dec3c289bb0e5e1f843f18b6b093a085c22f81150e4205a400a8247049616a413a871f05da0b6200ac00306b634041d3862f068e2362006c00d1a61003e0018483082204dc02680d501e2037c0ab810b16f21ecc3e187c70ae6273c3d286f50d861c5424b80d8801707d418884c1002a0fa405b824c800f004c00188a3000200140688955121a09cc183800701c6002c4cf8109029a012c1ce87710ef205543be898106da086c10f82148017000c451800701a224341838273000200144aa887b00820e840ac84ff019219c4201807f18de1dfc3f98739090a086c22f841b002d001e00180d1121a0c1c13988a300020014026895510f601040138019133e0d341ca87310aca05543b8877913021df439f831118fe00d41b684050cea0e6428a84bd058e003a002c0130006000400281f5121a0344003800b003e267c0218635009a098c1a686a3075a03bc012803108fe0fa428d86df107a00cc2b389bb130213945c9403384c6010c0fa81af16b6240446c83db05d60b8c0be4031860200c41134025800603bc1d686a30b9e18d4183804d12aa21ec26089810822120c0f981ad0a4e009401987710f6a0044040844504320b7442a81650f16045405f4033939600a2018c08501060f6a012c48301de0e741838b5509fa009200fc00301a20e742e78635009a21ec34b86ed014e183402b882b1062334423b89ff0f720bbc5fc86d5076a0e2c3e780ef199e14aa005c007121a05344cf86ed07421a5c183804d09fe03bc6678723130220ac26089ff001600dc1a6400b8006059c17d81f508e60e9c0c78bf900a6049c422818104e9001e00181f5004e267c34b86350dda173c00380a7073e1834415827119a1001e0018027133e1bb434b890d03ea0bec0b3847300620e9c1a68bf9072a211441e878d139e016c0038d56800b004c00080050013007c4cf400584e6243445180d112aa000437680090e6200cc01d834d000a002c0a5400980061bb431a803d00122dc43b8403b81a2029c1cf88370ef60c12019c033006d00260018697007a0e843b887070efa27fc4188c3d0362002201cc311098212d433a836c805b000c021810900820c44260883b0812337c016881f015d00d600183a7052a086c1aa80950252039a00cc0010469005e188836d01ca19d4611400989de17ec28082b0800f17dc09740018006005c00c800701a200bc1a68309029a000402682690012128c208835f14362e5426387b50a3607c44e5829501b600a600184110b9e16cc198401181da00a2004c00104d2004c00b8019000e0534017822f069a042423a80d112aa21ec4c0829909ea03bc00480d707ca00d404e81cb05b61f543ef87d70d920b1c3c3877b0e9e26ec0cc8081031239045998c390882087c10c805902c60b42004c00301de0c2402683a7052a0f1c02980390f6a1efc3be877b0102085c13a824704c20d6c00880090216041c6934039800603bc27a8309007e2ccc61c849b0942120420183fd04160dd43c587070102085c0e78274806b0f9420581cb15f9005e00080d10032267c01a8017007232d200bc035133e1bcc00b834d16a200e64158831106a272c3dc87db000609a427c86f308ea173c2a9854b14b6073450d800307421bcc43d80ef149a2cd4297866b0f9e26941c540358006267c01c860d073e1bcc23a85cf006a0d34082869d106a015c59087db0c6e0bc409b887b09e60b5201cc0130035005e17d8167077e0e0c1f084bb05b60d8c1448327057a0e1440c814b00a2137c00b4035800607a437984750b9e0efc1ee82ed09e61472000c0d10032228c000814d000e03ac1ce81d3005e0d3400180d104d20c1c00982731146255443d80390db62d343b8810d0092011c3be82930f6e1bec1a98219040900be084894f1c0e00ae02a809c8003004c4cf86f301a2228c23a8273000203743eb8230800309cc0688001133e1bcc34488a2800300041a6827301a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 6 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h36 h42 h44 h56 h58 h60 h84 h92 h94 h100 h122 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3806,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u1 Z825 1),(R u42 (R u36 Z1726 36) 42),Z2760⟩,⟨⟨(R u71 Z319 71),Z3936,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1025,Z2064,(R u57 Z3011 57)⟩,⟨⟨(R Z488 u106 106),Z4039,(R Z488 u106 106),(R Z488 u106 106)⟩,(R u84 Z1225 84),Z2349,Z3327⟩,⟨⟨Z652,(R Z4144 u60 60),Z652,Z652⟩,Z1490,(R u121 Z2532 121),Z3575⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,Z882,(R (R u36 Z1843 36) u44 44),Z2798⟩,⟨⟨(R u7 Z342 7),Z3955,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1087,(R (R (R u42 Z2143 42) u44 44) u58 58),(R u57 Z3117 57)⟩,⟨⟨Z523,Z4059,Z523,Z523⟩,(R u121 Z1276 121),Z2388,Z3385⟩,⟨⟨(R Z703 u94 94),(R Z4166 u60 60),(R Z703 u94 94),(R Z703 u94 94)⟩,Z1519,(R Z2592 u122 122),Z3653⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3884,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z908,Z1905,Z2843⟩,⟨⟨(R u65 Z415 65),(R Z3977 u60 60),(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1126 u94 94),Z2256,(R Z3181 u58 58)⟩,⟨⟨Z563,Z4083,Z563,Z563⟩,Z1322,Z2430,Z3439⟩,⟨(R u71 Z746 71),Z1584,(R Z2642 u123 123),Z3716⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3913,(R Z270 u5 5),(R Z270 u5 5)⟩,Z969,(R u37 (R u7 Z1971 7) 37),(R u57 Z2921 57)⟩,⟨⟨Z451,Z4017,Z451,Z451⟩,(R u71 Z1167 71),(R u101 Z2320 101),Z3252⟩,⟨⟨Z599,Z4117,Z599,Z599⟩,Z1381,(R Z2484 u128 128),Z3506⟩,⟨Z790,(R (R (R Z1655 u92 92) u94 94) u128 128),(R u37 Z2710 37),Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3827,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z843 65),Z1757,(R u56 Z2766 56)⟩,⟨⟨(R u71 Z327 71),Z3941,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1051,(R u57 Z2076 57),(R u57 Z3015 57)⟩,⟨⟨(R Z492 u106 106),Z4044,(R Z492 u106 106),(R Z492 u106 106)⟩,(R u57 Z1242 57),Z2369,Z3335⟩,⟨⟨Z678,Z4148,Z678,Z678⟩,(R Z1496 u94 94),Z2560,Z3591⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z891 84),(R u37 Z1880 37),(R Z2802 u120 120)⟩,⟨⟨(R u71 Z361 71),Z3961,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1100,(R Z2194 u44 44),(R u121 Z3136 121)⟩,⟨⟨Z531,Z4064,Z531,Z531⟩,Z1282,Z2401,Z3394⟩,⟨(R u7 Z716 7),Z1564,Z2607,Z3660⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3896,(R u36 Z159 36),(R u36 Z159 36)⟩,Z932,(R u101 Z1932 101),(R Z2857 u120 120)⟩,⟨⟨(R u65 Z424 65),Z4000,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1135 7),(R (R Z2271 u100 100) u106 106),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R Z572 u44 44),Z4089,(R Z572 u44 44),(R Z572 u44 44)⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2439,Z3451⟩,⟨Z754,Z1589,Z2647,Z3722⟩⟩,⟨⟨⟨Z289,Z3920,Z289,Z289⟩,(R u84 Z1002 84),(R u101 (R u71 Z1997 71) 101),(R u57 Z2925 57)⟩,⟨⟨(R u42 Z455 42),Z4023,(R u42 Z455 42),(R u42 Z455 42)⟩,(R u71 Z1174 71),Z2333,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z611,Z4121,Z611,Z611⟩,(R (R Z1390 u92 92) u123 123),Z2488,Z3531⟩,⟨Z796,Z1659,(R u101 Z2729 101),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3831,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z853 65),(R u36 Z1773 36),Z2770⟩,⟨⟨(R u71 Z332 71),(R Z3945 u32 32),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1067,(R u121 Z2109 121),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z503,Z4049,Z503,Z503⟩,(R u57 Z1251 57),(R Z2376 u106 106),Z3339⟩,⟨⟨Z683,Z4153,Z683,Z683⟩,Z1505,(R Z2565 u58 58),Z3612⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3876,(R u65 Z71 65),(R u65 Z71 65)⟩,Z899,(R u101 Z1891 101),(R u56 Z2807 56)⟩,⟨⟨(R u71 Z366 71),(R Z3965 u32 32),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1105,Z2203,(R u121 Z3143 121)⟩,⟨⟨Z541,(R Z4069 u32 32),Z541,Z541⟩,Z1299,Z2409,Z3424⟩,⟨(R u7 Z725 7),Z1569,Z2618,Z3670⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3903,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z944 84),(R u101 Z1937 101),(R u56 Z2880 56)⟩,⟨⟨(R u65 Z431 65),Z4007,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u7 Z1145 7),(R u37 Z2278 37),(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨Z581,Z4093,Z581,Z581⟩,Z1355,(R Z2460 u44 44),Z3467⟩,⟨Z769,Z1594,(R u56 (R u36 Z2659 36) 56),Z3756⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3926,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u84 Z1009 84),(R u56 (R u36 Z2023 36) 56),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u42 Z460 42),Z4028,(R u42 Z460 42),(R u42 Z460 42)⟩,(R u56 Z1198 56),(R u42 Z2340 42),(R u56 Z3272 56)⟩,⟨⟨Z628,(R Z4127 u60 60),Z628,Z628⟩,Z1397,(R u57 Z2499 57),Z3563⟩,⟨Z801,(R u37 (R u1 Z1678 1) 37),(R u101 Z2740 101),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3837,(R u1 Z36 1),(R u1 Z36 1)⟩,Z869,(R u36 Z1819 36),Z2786⟩,⟨⟨(R u7 Z336 7),Z3950,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1076,(R (R (R u42 Z2138 42) u44 44) u58 58),(R u57 Z3110 57)⟩,⟨⟨Z514,Z4054,Z514,Z514⟩,(R u121 Z1268 121),(R Z2381 u106 106),Z3372⟩,⟨⟨(R Z699 u94 94),(R Z4159 u60 60),(R Z699 u94 94),(R Z699 u94 94)⟩,Z1509,(R Z2588 u122 122),Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3880,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z904 84),(R u101 Z1898 101),(R u56 Z2815 56)⟩,⟨⟨Z386,Z3972,Z386,Z386⟩,Z1121,(R Z2220 u123 123),Z3158⟩,⟨⟨Z548,(R Z4074 u32 32),Z548,Z548⟩,(R Z1311 u58 58),Z2418,Z3433⟩,⟨(R u71 Z739 71),Z1580,Z2627,Z3710⟩⟩,⟨⟨⟨Z261,Z3908,Z261,Z261⟩,(R u84 Z950 84),(R u101 Z1941 101),(R u56 Z2884 56)⟩,⟨⟨Z443,Z4012,Z443,Z443⟩,(R u71 Z1158 71),(R u101 Z2310 101),Z3234⟩,⟨⟨(R Z595 u92 92),Z4099,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1365,Z2466,Z3495⟩,⟨(R Z779 u32 32),Z1604,(R u84 Z2688 84),Z3760⟩⟩,⟨⟨⟨(R u7 Z312 7),Z3930,(R u7 Z312 7),(R u7 Z312 7)⟩,(R (R u84 Z1020 84) u92 92),(R u56 Z2031 56),(R u121 Z2943 121)⟩,⟨⟨Z477,Z4033,Z477,Z477⟩,(R u84 Z1213 84),Z2345,Z3321⟩,⟨⟨Z641,Z4131,Z641,Z641⟩,Z1472,(R u121 Z2519 121),Z3569⟩,⟨Z806,(R u101 (R u65 Z1704 65) 101),(R u56 Z2754 56),Z3791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3821,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u1 Z830 1),(R u42 (R u36 Z1727 36) 42),Z2762⟩,⟨⟨(R u71 Z320 71),Z3937,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1028,(R u57 (R u42 Z2067 42) 57),(R u57 Z3012 57)⟩,⟨⟨(R Z489 u106 106),Z4040,(R Z489 u106 106),(R Z489 u106 106)⟩,(R Z1232 u120 120),Z2358,Z3328⟩,⟨⟨Z673,Z4145,Z673,Z673⟩,Z1493,Z2537,Z3578⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3855,(R u65 Z64 65),(R u65 Z64 65)⟩,Z883,(R (R u36 Z1844 36) u44 44),Z2799⟩,⟨⟨(R u7 Z343 7),(R Z3957 u60 60),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1091,Z2170,(R u57 Z3118 57)⟩,⟨⟨Z525,Z4060,Z525,Z525⟩,(R u121 Z1277 121),Z2389,Z3386⟩,⟨⟨(R Z704 u94 94),Z4167,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1520,(R Z2593 u122 122),Z3654⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3885,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z909,(R u37 Z1909 37),Z2850⟩,⟨⟨(R u65 Z418 65),Z3978,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1127 u94 94),Z2259,(R Z3183 u58 58)⟩,⟨⟨(R Z568 u44 44),Z4084,(R Z568 u44 44),(R Z568 u44 44)⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2432,Z3443⟩,⟨(R u71 Z748 71),Z1585,(R Z2644 u123 123),Z3718⟩⟩,⟨⟨⟨Z284,Z3914,Z284,Z284⟩,(R u84 Z997 84),(R u37 (R u7 Z1973 7) 37),(R u57 Z2922 57)⟩,⟨⟨Z452,Z4018,Z452,Z452⟩,(R u71 Z1169 71),Z2325,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z602,Z4118,Z602,Z602⟩,Z1384,(R Z2485 u128 128),Z3524⟩,⟨Z791,(R (R Z1656 u94 94) u128 128),(R u37 Z2716 37),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3828,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u65 Z847 65),(R (R Z1760 u100 100) u106 106),(R u56 Z2767 56)⟩,⟨⟨(R u71 Z328 71),Z3942,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1054,(R u57 Z2080 57),(R Z3024 u60 60)⟩,⟨⟨Z493,Z4045,Z493,Z493⟩,(R u57 Z1244 57),Z2370,Z3336⟩,⟨⟨Z679,(R Z4150 u60 60),Z679,Z679⟩,(R Z1497 u94 94),(R Z2562 u58 58),Z3593⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3873,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z892 84),(R u37 (R Z1888 u5 5) 37),(R Z2803 u120 120)⟩,⟨⟨(R u71 Z362 71),Z3962,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1101,(R Z2195 u44 44),(R u121 Z3137 121)⟩,⟨⟨Z535,(R Z4065 u32 32),Z535,Z535⟩,Z1288,Z2404,Z3399⟩,⟨(R u7 Z720 7),Z1565,Z2613,Z3663⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3897,(R Z162 u20 20),(R Z162 u20 20)⟩,Z935,(R u101 Z1933 101),(R u56 Z2861 56)⟩,⟨⟨(R u65 Z427 65),Z4001,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u7 Z1137 7),(R (R Z2273 u100 100) u106 106),(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨⟨Z573,Z4090,Z573,Z573⟩,Z1341,(R Z2456 u44 44),Z3452⟩,⟨Z758,Z1590,(R u56 Z2648 56),Z3724⟩⟩,⟨⟨⟨Z290,Z3923,Z290,Z290⟩,(R u84 Z1003 84),(R u101 (R u71 Z1999 71) 101),(R u57 Z2926 57)⟩,⟨⟨(R u42 Z456 42),Z4024,(R u42 Z456 42),(R u42 Z456 42)⟩,(R u71 Z1175 71),(R u42 Z2335 42),(R Z3263 u123 123)⟩,⟨⟨(R Z621 u5 5),Z4122,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1391 u92 92) u123 123),(R u57 Z2490 57),Z3534⟩,⟨Z797,(R u37 (R u1 Z1666 1) 37),(R u101 Z2732 101),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3832,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u65 Z856 65),Z1791,Z2771⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3946,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1070 u69 69),(R Z2112 u106 106),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z506,(R Z4050 u32 32),Z506,Z506⟩,(R u57 Z1253 57),(R Z2377 u106 106),Z3341⟩,⟨⟨Z685,(R Z4155 u60 60),Z685,Z685⟩,Z1506,(R Z2566 u58 58),Z3613⟩⟩,⟨⟨⟨Z88,Z3877,Z88,Z88⟩,(R u84 Z901 84),(R u101 Z1892 101),(R u56 Z2808 56)⟩,⟨⟨(R u71 Z367 71),Z3966,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1106,Z2205,(R u121 Z3144 121)⟩,⟨⟨Z543,(R Z4071 u32 32),Z543,Z543⟩,Z1300,Z2411,Z3427⟩,⟨Z728,Z1571,Z2619,Z3674⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3904,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z945 84),(R u101 Z1938 101),(R u56 Z2881 56)⟩,⟨⟨Z436,Z4009,Z436,Z436⟩,(R u7 Z1146 7),(R u37 Z2291 37),Z3211⟩,⟨⟨Z583,Z4094,Z583,Z583⟩,Z1358,(R Z2461 u44 44),Z3469⟩,⟨Z771,Z1595,Z2675,Z3757⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3927,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u84 Z1012 84),(R u56 Z2025 56),(R u121 Z2939 121)⟩,⟨⟨Z467,Z4029,Z467,Z467⟩,(R (R Z1203 u20 20) u32 32),(R u42 Z2341 42),(R u56 Z3278 56)⟩,⟨⟨Z631,Z4128,Z631,Z631⟩,Z1447,(R u57 Z2503 57),Z3564⟩,⟨Z802,(R u101 (R u65 Z1692 65) 101),(R u101 Z2742 101),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3839,(R u1 Z38 1),(R u1 Z38 1)⟩,Z871,(R u36 Z1822 36),Z2788⟩,⟨⟨(R u7 Z339 7),Z3952,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1077,(R (R (R u42 Z2140 42) u44 44) u58 58),(R u57 Z3111 57)⟩,⟨⟨Z515,Z4055,Z515,Z515⟩,(R u121 Z1270 121),Z2382,Z3380⟩,⟨⟨Z700,Z4160,Z700,Z700⟩,Z1510,(R Z2589 u122 122),Z3647⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3881,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u84 Z905 84),(R u101 Z1899 101),Z2817⟩,⟨⟨(R u1 Z389 1),Z3973,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1123 u94 94),(R Z2221 u123 123),Z3161⟩,⟨⟨Z549,(R (R Z4076 u32 32) u60 60),Z549,Z549⟩,(R Z1312 u58 58),Z2420,Z3434⟩,⟨(R u71 Z740 71),Z1581,Z2630,Z3712⟩⟩,⟨⟨⟨Z264,(R Z3909 u32 32),Z264,Z264⟩,(R u84 Z952 84),Z1957,(R u56 Z2885 56)⟩,⟨⟨(R u42 Z444 42),(R Z4014 u60 60),(R u42 Z444 42),(R u42 Z444 42)⟩,(R u71 Z1161 71),(R u101 Z2311 101),Z3235⟩,⟨⟨(R Z596 u92 92),Z4100,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1367,Z2468,Z3500⟩,⟨(R Z782 u32 32),Z1605,(R (R Z2694 u100 100) u120 120),Z3762⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z3933 u60 60),(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R u84 Z1021 84) u92 92),Z2052,(R u121 Z2944 121)⟩,⟨⟨Z478,Z4034,Z478,Z478⟩,(R u84 Z1219 84),(R u42 Z2346 42),Z3322⟩,⟨⟨Z644,Z4140,Z644,Z644⟩,Z1473,(R u121 Z2523 121),Z3570⟩,⟨Z811,Z1712,(R u56 Z2755 56),Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R u65 Z19 65),(R u65 Z19 65)⟩,Z833,(R u36 Z1728 36),(R u56 Z2764 56)⟩,⟨⟨(R u71 Z321 71),Z3938,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1032,(R u57 (R u42 Z2070 42) 57),(R u57 Z3013 57)⟩,⟨⟨(R Z490 u106 106),Z4042,(R Z490 u106 106),(R Z490 u106 106)⟩,Z1235,Z2359,Z3331⟩,⟨⟨Z675,Z4146,Z675,Z675⟩,(R Z1494 u94 94),Z2541,Z3579⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,(R u65 Z65 65),(R u65 Z65 65)⟩,Z884,(R u37 Z1873 37),(R Z2800 u120 120)⟩,⟨⟨(R u7 Z344 7),Z3958,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1094,(R Z2191 u44 44),(R u57 Z3123 57)⟩,⟨⟨Z526,(R Z4062 u60 60),Z526,Z526⟩,(R u121 Z1279 121),Z2392,Z3388⟩,⟨(R u7 Z713 7),(R Z1524 u32 32),Z2594,Z3656⟩⟩,⟨⟨⟨Z141,Z3886,Z141,Z141⟩,Z910,(R u37 Z1910 37),(R Z2855 u120 120)⟩,⟨⟨(R u65 Z421 65),Z3979,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1128 u94 94),Z2268,(R Z3184 u58 58)⟩,⟨⟨(R Z569 u44 44),Z4087,(R Z569 u44 44),(R Z569 u44 44)⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2435,Z3445⟩,⟨(R u71 Z749 71),Z1586,(R Z2645 u123 123),Z3719⟩⟩,⟨⟨⟨Z285,Z3918,Z285,Z285⟩,(R u84 Z999 84),(R u37 (R u7 Z1974 7) 37),(R u57 Z2923 57)⟩,⟨⟨(R u42 Z453 42),(R Z4019 u32 32),(R u42 Z453 42),(R u42 Z453 42)⟩,(R u71 Z1171 71),Z2329,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z605,Z4119,Z605,Z605⟩,(R Z1388 u92 92),(R Z2486 u128 128),Z3525⟩,⟨Z794,(R (R Z1657 u92 92) u128 128),(R u37 Z2719 37),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u65 Z849 65),(R (R Z1762 u100 100) u106 106),(R u56 Z2768 56)⟩,⟨⟨(R u71 Z330 71),Z3943,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1058,(R u121 Z2102 121),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z496,(R Z4047 u60 60),Z496,Z496⟩,(R u57 Z1245 57),Z2371,Z3337⟩,⟨⟨Z680,Z4151,Z680,Z680⟩,(R Z1498 u94 94),(R Z2563 u58 58),Z3596⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3874,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z894 84),(R u101 Z1889 101),(R Z2805 u120 120)⟩,⟨⟨(R u71 Z363 71),Z3963,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1102,Z2197,(R u121 Z3138 121)⟩,⟨⟨Z538,(R Z4066 u32 32),Z538,Z538⟩,Z1291,Z2406,Z3403⟩,⟨(R u7 Z722 7),Z1566,Z2615,Z3665⟩⟩,⟨⟨⟨Z178,Z3898,Z178,Z178⟩,(R Z938 u20 20),(R u101 Z1934 101),(R u56 Z2862 56)⟩,⟨⟨(R u65 Z428 65),(R Z4002 u32 32),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u7 Z1139 7),(R (R Z2275 u100 100) u106 106),(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨⟨Z577,Z4091,Z577,Z577⟩,Z1346,(R Z2457 u44 44),Z3456⟩,⟨Z762,Z1591,(R u36 Z2650 36),Z3752⟩⟩,⟨⟨⟨Z293,Z3924,Z293,Z293⟩,(R u84 Z1006 84),(R u101 (R u71 Z2000 71) 101),(R u57 Z2927 57)⟩,⟨⟨Z457,Z4026,Z457,Z457⟩,Z1182,(R u42 Z2336 42),(R u56 Z3266 56)⟩,⟨⟨(R Z625 u5 5),Z4123,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1392 u92 92) u123 123),(R u57 Z2493 57),Z3545⟩,⟨Z798,(R u37 (R u1 Z1672 1) 37),(R u101 Z2736 101),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3833,(R u65 Z33 65),(R u65 Z33 65)⟩,Z859,(R Z1813 u100 100),Z2773⟩,⟨⟨Z334,Z3947,Z334,Z334⟩,(R Z1072 u69 69),(R u42 Z2124 42),Z3105⟩,⟨⟨Z509,Z4051,Z509,Z509⟩,(R u57 Z1254 57),(R Z2378 u106 106),Z3351⟩,⟨⟨Z693,Z4156,Z693,Z693⟩,Z1507,(R Z2567 u58 58),Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3878,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z902 84),(R u101 Z1895 101),(R u56 Z2811 56)⟩,⟨⟨(R u71 Z368 71),Z3967,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1109,(R Z2217 u123 123),(R u121 Z3149 121)⟩,⟨⟨Z545,(R Z4072 u32 32),Z545,Z545⟩,Z1302,Z2414,Z3430⟩,⟨(R u71 Z733 71),Z1572,Z2624,Z3707⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3906,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u84 Z947 84),(R u101 Z1939 101),(R u56 Z2882 56)⟩,⟨⟨Z440,Z4010,Z440,Z440⟩,(R u7 Z1148 7),(R u101 Z2304 101),Z3232⟩,⟨⟨Z585,(R Z4097 u60 60),Z585,Z585⟩,Z1363,Z2462,Z3471⟩,⟨Z773,Z1597,(R u84 Z2677 84),Z3758⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3928,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R u84 Z1017 84) u92 92),(R u56 (R u36 Z2028 36) 56),(R u121 Z2940 121)⟩,⟨⟨Z469,(R Z4031 u60 60),Z469,Z469⟩,(R u84 Z1209 84),(R u42 Z2342 42),Z3317⟩,⟨⟨Z635,Z4129,Z635,Z635⟩,Z1469,Z2511,Z3566⟩,⟨Z803,(R u101 (R u65 Z1698 65) 101),Z2748,Z3787⟩⟩⟩,⟨⟨⟨⟨Z61,Z3840,Z61,Z61⟩,Z873,(R (R u36 Z1839 36) u44 44),Z2796⟩,⟨⟨(R u7 Z340 7),Z3953,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1080,(R (R (R u42 Z2141 42) u44 44) u58 58),(R u57 Z3112 57)⟩,⟨⟨Z519,Z4057,Z519,Z519⟩,(R u121 Z1271 121),Z2383,Z3382⟩,⟨⟨(R Z701 u94 94),Z4161,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1517,Z2590,Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3882,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z906 84),(R u101 Z1901 101),Z2824⟩,⟨⟨(R u1 Z398 1),Z3974,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1124 u94 94),(R Z2222 u123 123),(R Z3179 u58 58)⟩,⟨⟨Z558,(R Z4077 u32 32),Z558,Z558⟩,(R Z1313 u58 58),Z2421,Z3436⟩,⟨(R u71 Z742 71),Z1582,Z2639,Z3713⟩⟩,⟨⟨⟨Z267,(R Z3910 u32 32),Z267,Z267⟩,Z958,Z1958,(R u57 Z2919 57)⟩,⟨⟨(R u42 Z447 42),Z4015,(R u42 Z447 42),(R u42 Z447 42)⟩,(R u71 Z1163 71),(R u101 Z2313 101),Z3236⟩,⟨⟨(R Z597 u92 92),Z4102,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1378,Z2474,Z3501⟩,⟨Z785,(R (R Z1653 u92 92) u94 94),Z2700,Z3763⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z3934 u60 60),(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R u84 Z1022 84) u92 92),(R (R Z2058 u100 100) u120 120),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z480,(R Z4035 u32 32),Z480,Z480⟩,(R u84 Z1220 84),(R u42 Z2347 42),Z3324⟩,⟨⟨(R Z647 u69 69),Z4141,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1484,(R u121 Z2525 121),Z3572⟩,⟨(R u1 Z814 1),(R u42 (R u36 Z1723 36) 42),(R u56 Z2757 56),Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3826,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z840 65),(R u42 Z1729 42),(R u56 Z2765 56)⟩,⟨⟨(R u71 Z322 71),Z3939,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1046 u5 5),(R u57 (R u42 Z2074 42) 57),(R u57 Z3014 57)⟩,⟨⟨(R Z491 u106 106),Z4043,(R Z491 u106 106),(R Z491 u106 106)⟩,(R u57 Z1239 57),Z2365,Z3333⟩,⟨⟨Z677,Z4147,Z677,Z677⟩,(R Z1495 u94 94),Z2557,Z3589⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z885 u20 20),(R u37 Z1879 37),(R Z2801 u120 120)⟩,⟨⟨Z360,Z3959,Z360,Z360⟩,Z1098,(R Z2193 u44 44),(R u121 Z3132 121)⟩,⟨⟨Z529,Z4063,Z529,Z529⟩,(R u121 Z1280 121),Z2394,Z3390⟩,⟨(R u7 Z714 7),Z1553,Z2601,Z3658⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3895,(R u36 Z156 36),(R u36 Z156 36)⟩,Z917,Z1931,(R Z2856 u120 120)⟩,⟨⟨(R u65 Z422 65),Z3999,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1129,(R (R Z2270 u100 100) u106 106),Z3192⟩,⟨⟨(R Z570 u44 44),Z4088,(R Z570 u44 44),(R Z570 u44 44)⟩,(R (R Z1338 u92 92) u122 122),Z2437,Z3449⟩,⟨(R u71 Z751 71),Z1588,(R Z2646 u123 123),Z3721⟩⟩,⟨⟨⟨Z287,Z3919,Z287,Z287⟩,(R u84 Z1000 84),(R u101 (R u71 Z1988 71) 101),(R u57 Z2924 57)⟩,⟨⟨Z454,Z4021,Z454,Z454⟩,(R u71 Z1172 71),(R u42 Z2330 42),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z609,Z4120,Z609,Z609⟩,(R (R Z1389 u92 92) u123 123),(R Z2487 u128 128),Z3527⟩,⟨Z795,(R (R (R Z1658 u92 92) u94 94) u128 128),Z2722,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u65 Z851 65),Z1765,(R u56 Z2769 56)⟩,⟨⟨(R u71 Z331 71),Z3944,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1060,(R u121 Z2106 121),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z499,Z4048,Z499,Z499⟩,(R u57 Z1248 57),Z2375,Z3338⟩,⟨⟨Z682,Z4152,Z682,Z682⟩,Z1499,Z2564,Z3604⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,(R u65 Z70 65),(R u65 Z70 65)⟩,Z895,(R u101 Z1890 101),Z2806⟩,⟨⟨(R u71 Z365 71),Z3964,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1103,Z2200,(R u121 Z3142 121)⟩,⟨⟨Z540,(R Z4068 u32 32),Z540,Z540⟩,Z1296,Z2408,Z3405⟩,⟨(R u7 Z723 7),Z1568,Z2616,Z3666⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3902,(R u84 Z179 84),(R u84 Z179 84)⟩,(R Z940 u20 20),(R u101 Z1936 101),(R u56 Z2867 56)⟩,⟨⟨(R u65 Z430 65),Z4004,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u7 Z1141 7),Z2276,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z579,Z4092,Z579,Z579⟩,Z1349,(R Z2458 u44 44),Z3458⟩,⟨Z765,Z1592,(R u56 (R u36 Z2653 36) 56),Z3754⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3925,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u84 Z1008 84),Z2011,(R u57 Z2928 57)⟩,⟨⟨(R u42 Z459 42),Z4027,(R u42 Z459 42),(R u42 Z459 42)⟩,(R u56 Z1186 56),Z2339,Z3267⟩,⟨⟨Z626,(R Z4126 u60 60),Z626,Z626⟩,(R Z1393 u123 123),(R u57 Z2497 57),Z3546⟩,⟨Z800,(R u37 (R u1 Z1677 1) 37),(R u101 Z2738 101),Z3783⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3835,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z864,(R Z1814 u100 100),Z2784⟩,⟨⟨(R u7 Z335 7),Z3949,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1075 u69 69),(R u42 Z2135 42),(R u57 Z3106 57)⟩,⟨⟨Z512,Z4052,Z512,Z512⟩,(R u121 Z1265 121),(R Z2380 u106 106),Z3352⟩,⟨⟨Z696,Z4157,Z696,Z696⟩,Z1508,Z2580,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3879,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z903 84),(R u101 Z1896 101),(R u56 Z2813 56)⟩,⟨⟨(R u71 Z370 71),Z3970,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1112,(R Z2219 u123 123),(R u121 Z3150 121)⟩,⟨⟨Z546,(R Z4073 u32 32),Z546,Z546⟩,(R Z1310 u58 58),Z2415,Z3432⟩,⟨(R u71 Z736 71),(R Z1574 u32 32),Z2626,Z3708⟩⟩,⟨⟨⟨Z247,Z3907,Z247,Z247⟩,(R u84 Z948 84),(R u101 Z1940 101),(R u56 Z2883 56)⟩,⟨⟨Z441,Z4011,Z441,Z441⟩,(R u7 Z1149 7),(R u101 Z2307 101),Z3233⟩,⟨⟨(R Z593 u92 92),(R Z4098 u60 60),(R Z593 u92 92),(R Z593 u92 92)⟩,Z1364,Z2465,Z3477⟩,⟨Z776,Z1598,(R u84 Z2682 84),Z3759⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3929,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R u84 Z1018 84) u92 92),(R u56 (R u36 Z2030 36) 56),(R u121 Z2941 121)⟩,⟨⟨Z472,Z4032,Z472,Z472⟩,Z1210,Z2344,Z3319⟩,⟨⟨Z637,Z4130,Z637,Z637⟩,Z1470,(R u121 Z2516 121),Z3568⟩,⟨Z804,(R u101 (R u65 Z1703 65) 101),Z2753,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3841,(R u65 Z62 65),(R u65 Z62 65)⟩,Z881,(R (R u36 Z1842 36) u44 44),Z2797⟩,⟨⟨(R u7 Z341 7),Z3954,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1082,(R (R u42 Z2142 42) u58 58),(R u57 Z3116 57)⟩,⟨⟨Z522,Z4058,Z522,Z522⟩,(R u121 Z1274 121),Z2385,Z3384⟩,⟨⟨(R Z702 u94 94),(R Z4165 u60 60),(R Z702 u94 94),(R Z702 u94 94)⟩,Z1518,(R Z2591 u122 122),Z3652⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3883,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z907,(R u101 (R Z1904 u69 69) 101),Z2832⟩,⟨⟨Z410,Z3975,Z410,Z410⟩,Z1125,Z2255,(R Z3180 u58 58)⟩,⟨⟨Z560,(R Z4078 u32 32),Z560,Z560⟩,(R Z1314 u58 58),Z2427,Z3437⟩,⟨(R u71 Z745 71),Z1583,(R Z2641 u123 123),Z3715⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3912,(R Z269 u5 5),(R Z269 u5 5)⟩,Z961,(R u37 (R u7 Z1962 7) 37),(R u57 Z2920 57)⟩,⟨⟨(R u42 Z450 42),Z4016,(R u42 Z450 42),(R u42 Z450 42)⟩,(R u71 Z1165 71),(R u101 Z2317 101),Z3237⟩,⟨⟨(R Z598 u92 92),Z4116,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1379,(R Z2482 u128 128),Z3505⟩,⟨Z787,(R (R (R Z1654 u92 92) u94 94) u128 128),(R u37 Z2706 37),Z3764⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3935,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1023,(R (R Z2060 u100 100) u120 120),(R u57 Z3010 57)⟩,⟨⟨Z483,Z4037,Z483,Z483⟩,Z1222,(R u42 Z2348 42),Z3325⟩,⟨⟨(R Z651 u69 69),Z4142,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1487,(R u121 Z2529 121),Z3574⟩,⟨(R u1 Z823 1),(R u36 Z1724 36),Z2758,Z3805⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
