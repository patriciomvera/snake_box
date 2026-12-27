import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2207824 : Store4 := (node (node (node (node (node (lf 17314234372) (lf 69825364418591) (lf 17314234372) (lf 17314234372)) (node (lf 1318945) (lf 974935) (lf 1318945) (lf 1318945)) (node (lf 1540277) (lf 3440961) (lf 1540277) (lf 1540277)) (node (lf 6107619411) (lf 131954281152576) (lf 6107619411) (lf 6107619411))) (node (node (lf 5435957257) (lf 1013430876934635680) (lf 5435957257) (lf 5435957257)) (node (lf 123708011454609) (lf 16980476092) (lf 123708011454609) (lf 123708011454609)) (node (lf 1135012671898730652) (lf 3539285) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 12618104422856248672326)) (node (node (lf 46732801155093) (lf 8389533805) (lf 46732801155093) (lf 46732801155093)) (node (lf 3959808043) (lf 3326211) (lf 3959808043) (lf 3959808043)) (node (lf 106115489988768) (lf 3359079) (lf 106115489988768) (lf 106115489988768)) (lf 1810525)) (node (node (lf 10268876937) (lf 1657386792662171696) (lf 10268876937) (lf 10268876937)) (node (lf 106114751783081) (lf 3244315) (lf 106114751783081) (lf 106114751783081)) (node (lf 6241755205) (lf 3441021) (lf 6241755205) (lf 6241755205)) (lf 139103053766869))) (node (node (node (lf 1122313) (lf 140202699612375) (lf 1122313) (lf 1122313)) (node (lf 53328528777241) (lf 8389615675) (lf 53328528777241) (lf 53328528777241)) (node (lf 1414197357163462698) (lf 3547567) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 46734814781461) (lf 1753174) (lf 46734814781461) (lf 46734814781461))) (node (node (lf 14027071633) (lf 23891312676) (lf 14027071633) (lf 14027071633)) (node (lf 3557105701) (lf 2089087) (lf 3557105701) (lf 3557105701)) (node (lf 1581231) (lf 3539287) (lf 1581231) (lf 1581231)) (lf 12618104422856248672326)) (node (node (lf 99516339658901) (lf 893005) (lf 99516339658901) (lf 99516339658901)) (node (lf 1351139265060569100) (lf 3482023) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 5704818693) (lf 3408241) (lf 5704818693) (lf 5704818693)) (lf 68725718605853)) (node (node (lf 17044376608787) (lf 1085498367919587536) (lf 17044376608787) (lf 17044376608787)) (node (lf 132504104607913) (lf 3522857) (lf 132504104607913) (lf 132504104607913)) (node (lf 15906480325) (lf 3359103) (lf 15906480325) (lf 15906480325)) (lf 123709890928797))) (node (node (node (lf 92919001391241) (lf 1585320401457250336) (lf 92919001391241) (lf 92919001391241)) (node (lf 35736342700049) (lf 8255135803) (lf 35736342700049) (lf 35736342700049)) (node (lf 139101174472891) (lf 3244363) (lf 139101174472891) (lf 139101174472891)) (node (lf 1531274456545656852) (lf 2064508) (lf 1531274456545656852) (lf 1531274456545656852))) (node (node (lf 29138736029715) (lf 1966313) (lf 29138736029715) (lf 29138736029715)) (node (lf 303109) (lf 1720444884832075870) (lf 303109) (lf 303109)) (node (lf 17114292399) (lf 3490145) (lf 17114292399) (lf 17114292399)) (lf 123709622509721)) (node (node (lf 116558702772373) (lf 1957999) (lf 116558702772373) (lf 116558702772373)) (node (lf 4362477615) (lf 3178761) (lf 4362477615) (lf 4362477615)) (node (lf 712775) (lf 3359091) (lf 712775) (lf 712775)) (lf 68725987057693)) (node (node (lf 120409073885339) (lf 974931) (lf 120409073885339) (lf 120409073885339)) (node (lf 3557187603) (lf 3424565) (lf 3557187603) (lf 3557187603)) (node (lf 7584096337) (lf 1245208) (lf 7584096337) (lf 7584096337)) (lf 139103053717709))) (node (node (node (lf 148437157003280) (lf 1013431976714764496) (lf 148437157003280) (lf 148437157003280)) (node (lf 123705863938193) (lf 208915598884956) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115557138589) (lf 3391829) (lf 106115557138589) (lf 106115557138589)) (lf 118761551593620)) (node (node (lf 15944596496389) (lf 1941613) (lf 15944596496389) (lf 15944596496389)) (node (lf 1333091880732491784) (lf 3195139) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 21475369008) (lf 3424613) (lf 21475369008) (lf 21475369008)) (lf 6241869907)) (node (node (lf 1261025489527668744) (lf 140203907735727) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 4362477585) (lf 3178773) (lf 4362477585) (lf 4362477585)) (node (lf 181426532859980) (lf 3219847) (lf 181426532859980) (lf 181426532859980)) (lf 105181121531399715726917660)) (node (node (lf 51129237020685) (lf 679987) (lf 51129237020685) (lf 51129237020685)) (node (lf 169328347856916) (lf 3359035) (lf 169328347856916) (lf 169328347856916)) (node (lf 132506252353681) (lf 1474612) (lf 132506252353681) (lf 132506252353681)) (lf 69825498701915)))) (node (node (node (node (lf 1409359877) (lf 123710025195735) (lf 1409359877) (lf 1409359877)) (node (lf 35736342749213) (lf 8523849851) (lf 35736342749213) (lf 35736342749213)) (node (lf 12617949332) (lf 3473729) (lf 12617949332) (lf 12617949332)) (node (lf 5839151123) (lf 1572928) (lf 5839151123) (lf 5839151123))) (node (node (lf 3288604689) (lf 23891640388) (lf 3288604689) (lf 3288604689)) (node (lf 864779649611399312) (lf 16980345020) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1135011022429913244) (lf 3359063) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 1540295950055694418)) (node (node (lf 29139004465157) (lf 925805) (lf 29139004465157) (lf 29139004465157)) (node (lf 7181131819) (lf 3350935) (lf 7181131819) (lf 7181131819)) (node (lf 1613893) (lf 3424615) (lf 1613893) (lf 1613893)) (lf 53332555817045)) (node (node (lf 14563877013) (lf 13577312605488510795824) (lf 14563877013) (lf 14563877013)) (node (lf 132503030849705) (lf 3522847) (lf 132503030849705) (lf 132503030849705)) (node (lf 14027432133) (lf 3473789) (lf 14027432133) (lf 14027432133)) (lf 139103053766813))) (node (node (node (lf 1677795333) (lf 139652943790294) (lf 1677795333) (lf 1677795333)) (node (lf 35736342732817) (lf 8523833451) (lf 35736342732817) (lf 35736342732817)) (node (lf 1414197357163462682) (lf 3375433) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 1531274456545771588) (lf 1835104) (lf 1531274456545771588) (lf 1531274456545771588))) (node (node (lf 10109185075051814354963) (lf 195720318058532) (lf 10109185075051814354963) (lf 10109185075051814354963)) (node (lf 2751766533) (lf 14093884496544902529118) (lf 2751766533) (lf 2751766533)) (node (lf 2089153) (lf 3277149) (lf 2089153) (lf 2089153)) (lf 14899937495)) (node (node (lf 117108525703317) (lf 139104396091597) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449468971) (lf 3514795) (lf 7449468971) (lf 7449468971)) (node (lf 565253) (lf 3441009) (lf 565253) (lf 565253)) (lf 68725987057749)) (node (node (lf 32437673631771) (lf 1085498367919390896) (lf 32437673631771) (lf 32437673631771)) (node (lf 132503030800529) (lf 3522861) (lf 132503030800529) (lf 132503030800529)) (node (lf 15906611405) (lf 3383707) (lf 15906611405) (lf 15906611405)) (lf 139103322218701))) (node (node (node (lf 10201727113) (lf 1585320401323032608) (lf 10201727113) (lf 10201727113)) (node (lf 53330676293657) (lf 2072701) (lf 53330676293657) (lf 53330676293657)) (node (lf 103916399665309) (lf 3260747) (lf 103916399665309) (lf 103916399665309)) (node (lf 120960776315076) (lf 2080894) (lf 120960776315076) (lf 120960776315076))) (node (node (lf 29139004465171) (lf 1908904) (lf 29139004465171) (lf 29139004465171)) (node (lf 3557072901) (lf 1720444884563640414) (lf 3557072901) (lf 3557072901)) (node (lf 2089135) (lf 3514795) (lf 2089135) (lf 2089135)) (lf 123709622493337)) (node (node (lf 1761433) (lf 8523751535) (lf 1761433) (lf 1761433)) (node (lf 62126769446959) (lf 3211535) (lf 62126769446959) (lf 62126769446959)) (node (lf 5436383241) (lf 3252619) (lf 5436383241) (lf 5436383241)) (lf 68725718556749)) (node (node (lf 12483526811) (lf 974899) (lf 12483526811) (lf 12483526811)) (node (lf 3959840787) (lf 3473717) (lf 3959840787) (lf 3959840787)) (node (lf 6510223377) (lf 1277980) (lf 6510223377) (lf 6510223377)) (lf 139103053717661))) (node (node (node (lf 1433745) (lf 1013431976714764448) (lf 1433745) (lf 1433745)) (node (lf 106113677861009) (lf 1711436586065690716) (lf 106113677861009) (lf 106113677861009)) (node (lf 139101174472885) (lf 3424597) (lf 139101174472885) (lf 139101174472885)) (lf 120960574849172)) (node (node (lf 29139004497941) (lf 68727060930667) (lf 29139004497941) (lf 29139004497941)) (node (lf 11812544648) (lf 3227907) (lf 11812544648) (lf 11812544648)) (node (lf 21475368992) (lf 3457381) (lf 21475368992) (lf 21475368992)) (lf 6241869851)) (node (node (lf 153933775577108) (lf 16108085422) (lf 153933775577108) (lf 153933775577108)) (node (lf 7583834161) (lf 3408153) (lf 7583834161) (lf 7583834161)) (node (lf 1794253) (lf 3375485) (lf 1794253) (lf 1794253)) (lf 123709890978005)) (node (node (lf 8117414157133615939732) (lf 1666398940255895602) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1387137825643986964) (lf 3391803) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 5839167571) (lf 123157785346106) (lf 5839167571) (lf 5839167571)) (lf 69825498701911)))) (node (node (node (node (lf 4630814725) (lf 140202833862875) (lf 4630814725) (lf 4630814725)) (node (lf 35736342749209) (lf 8389615723) (lf 35736342749209) (lf 35736342749209)) (node (lf 1482900) (lf 3506497) (lf 1482900) (lf 1482900)) (node (lf 12470404365078758055954) (lf 1736788) (lf 12470404365078758055954) (lf 12470404365078758055954))) (node (node (lf 14026940553) (lf 23891640356) (lf 14026940553) (lf 14026940553)) (node (lf 3557105701) (lf 139104060407996) (lf 3557105701) (lf 3557105701)) (node (lf 1581243) (lf 3424599) (lf 1581243) (lf 1581243)) (lf 1540295949585891398)) (node (node (lf 46732801187861) (lf 68727060930637) (lf 46732801187861) (lf 46732801187861)) (node (lf 7315267627) (lf 3416479) (lf 7315267627) (lf 7315267627)) (node (lf 630853) (lf 3457383) (lf 630853) (lf 630853)) (lf 53332555816989)) (node (node (lf 972865490711117960) (lf 1657386792527724592) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 132504104607919) (lf 3227943) (lf 132504104607919) (lf 132504104607919)) (node (lf 15906513101) (lf 3506557) (lf 15906513101) (lf 15906513101)) (lf 123709890928845))) (node (node (node (lf 2751668233) (lf 1843297) (lf 2751668233) (lf 2751668233)) (node (lf 53328528777233) (lf 8523833403) (lf 53328528777233) (lf 53328528777233)) (node (lf 12685107355) (lf 3490121) (lf 12685107355) (lf 12685107355)) (node (lf 1531274456545771540) (lf 1966192) (lf 1531274456545771540) (lf 1531274456545771540))) (node (node (lf 1220629) (lf 196820501119046) (lf 1220629) (lf 1220629)) (node (lf 3557072901) (lf 1720444884832141422) (lf 3557072901) (lf 3557072901)) (node (lf 17114341551) (lf 3375457) (lf 17114341551) (lf 17114341551)) (lf 123709622509781)) (node (node (lf 117110136316053) (lf 16108069068) (lf 117110136316053) (lf 117110136316053)) (node (lf 1450159) (lf 3522821) (lf 1450159) (lf 1450159)) (node (lf 5704818693) (lf 3457393) (lf 5704818693) (lf 5704818693)) (lf 53332555767837)) (node (node (lf 32437539397651) (lf 1085497268139327664) (lf 32437539397651) (lf 32437539397651)) (node (lf 132504104607889) (lf 3375413) (lf 132504104607889) (lf 132504104607889)) (node (lf 1712209) (lf 3408255) (lf 1712209) (lf 1712209)) (lf 123709890863261))) (node (node (node (lf 1946263557) (lf 123710025212121) (lf 1946263557) (lf 1946263557)) (node (lf 123705863938201) (lf 1711436586065690716) (lf 123705863938201) (lf 123705863938201)) (node (lf 139100906021045) (lf 3342675) (lf 139100906021045) (lf 139100906021045)) (lf 990910679573102740)) (node (node (lf 46731190509587) (lf 7449976939) (lf 46731190509587) (lf 46731190509587)) (node (lf 161631296618535) (lf 17114710238) (lf 161631296618535) (lf 161631296618535)) (node (lf 1581121) (lf 3375461) (lf 1581121) (lf 1581121)) (lf 123159866687700)) (node (node (lf 1753240) (lf 8523735147) (lf 1753240) (lf 1753240)) (node (lf 4362477609) (lf 3244303) (lf 4362477609) (lf 4362477609)) (node (lf 180325276237892) (lf 3449251) (lf 180325276237892) (lf 180325276237892)) (lf 68725718556701)) (node (node (lf 1286173) (lf 1007699) (lf 1286173) (lf 1286173)) (node (lf 1482805) (lf 3506485) (lf 1482805) (lf 1482805)) (node (lf 132506252353741) (lf 1376296) (lf 132506252353741) (lf 132506252353741)) (lf 139103053652125))) (node (node (node (lf 1425552) (lf 1013431976714698912) (lf 1425552) (lf 1425552)) (node (lf 123705863905425) (lf 208915598770268) (lf 123705863905425) (lf 123705863905425)) (node (lf 139101174472861) (lf 3473749) (lf 139101174472861) (lf 139101174472861)) (lf 990910679573102740)) (node (node (lf 46731190542357) (lf 8389501035) (lf 46731190542357) (lf 46731190542357)) (node (lf 15570698409) (lf 3252619) (lf 15570698409) (lf 15570698409)) (node (lf 175926222913568) (lf 3506533) (lf 175926222913568) (lf 175926222913568)) (lf 14967070875)) (node (node (lf 153933775577096) (lf 17047609518) (lf 153933775577096) (lf 153933775577096)) (node (lf 62126769446953) (lf 3424537) (lf 62126769446953) (lf 62126769446953)) (node (lf 1786060) (lf 3391869) (lf 1786060) (lf 1786060)) (lf 139103322218715)) (node (node (lf 8117414157133615939724) (lf 1040503) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1387137825643986964) (lf 3375425) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6107603027) (lf 131953878499386) (lf 6107603027) (lf 6107603027)) (lf 69825498701855)))) (node (node (node (node (lf 78582687194285503361908741) (lf 140202833862871) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 35736342732825) (lf 8389615707) (lf 35736342732825) (lf 35736342732825)) (node (lf 12617949332) (lf 3522881) (lf 12617949332) (lf 12617949332)) (node (lf 1744981) (lf 131955757547606) (lf 1744981) (lf 1744981))) (node (node (lf 11879587985) (lf 195720318058532) (lf 11879587985) (lf 11879587985)) (node (lf 335909) (lf 139104060407996) (lf 335909) (lf 335909)) (node (lf 12953542831) (lf 3490135) (lf 12953542831) (lf 12953542831)) (lf 1540295950055694406)) (node (node (lf 83418980732527781374738436) (lf 1024109) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7315218469) (lf 3449251) (lf 7315218469) (lf 7315218469)) (node (lf 696389) (lf 3506535) (lf 696389) (lf 696389)) (lf 68725718605909)) (node (node (lf 1269787) (lf 132507192107217) (lf 1269787) (lf 1269787)) (node (lf 106114751733905) (lf 3408169) (lf 106114751733905) (lf 106114751733905)) (node (lf 14832738501) (lf 3539325) (lf 14832738501) (lf 14832738501)) (lf 139103322218709))) (node (node (node (lf 9740061028098951421956) (lf 1585320401457348640) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 53330676293661) (lf 8255266875) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115557187741) (lf 3195211) (lf 106115557187741) (lf 106115557187741)) (node (lf 1531270608053633044) (lf 138554572243056) (lf 1531270608053633044) (lf 1531270608053633044))) (node (node (lf 15944596496403) (lf 196820500791334) (lf 15944596496403) (lf 15944596496403)) (node (lf 434213) (lf 1720444884832141406) (lf 434213) (lf 434213)) (node (lf 2089147) (lf 3408225) (lf 2089147) (lf 2089147)) (lf 119311441764505)) (node (node (lf 117110136348821) (lf 16913375436) (lf 117110136348821) (lf 117110136348821)) (node (lf 1958063) (lf 3547567) (lf 1958063) (lf 1958063)) (node (lf 1671365) (lf 3482023) (lf 1671365) (lf 1671365)) (lf 53332555702301)) (node (node (lf 10404368998033204142098) (lf 1007735) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3959857203) (lf 3391797) (lf 3959857203) (lf 3959857203)) (node (lf 6510223437) (lf 3441023) (lf 6510223437) (lf 6510223437)) (lf 139103322218653))) (node (node (node (lf 13691388045) (lf 123709890961617) (lf 13691388045) (lf 13691388045)) (node (lf 106113677893777) (lf 208915598884972) (lf 106113677893777) (lf 106113677893777)) (node (lf 139100906021021) (lf 3375445) (lf 139100906021021) (lf 139100906021021)) (lf 120960776315028)) (node (node (lf 46732801122323) (lf 7449960491) (lf 46732801122323) (lf 46732801122323)) (node (lf 1384489) (lf 3162371) (lf 1384489) (lf 1384489)) (node (lf 175926222913568) (lf 3391845) (lf 175926222913568) (lf 175926222913568)) (lf 119311374647448)) (node (node (lf 1253401) (lf 8523735087) (lf 1253401) (lf 1253401)) (node (lf 7583703081) (lf 3522835) (lf 7583703081) (lf 7583703081)) (node (lf 180324605132808) (lf 3187075) (lf 180324605132808) (lf 180324605132808)) (lf 68725718491165)) (node (node (lf 51129237069845) (lf 1007667) (lf 51129237069845) (lf 51129237069845)) (node (lf 169328347856932) (lf 3522869) (lf 169328347856932) (lf 169328347856932)) (node (lf 123709085556881) (lf 102266661453876) (lf 123709085556881) (lf 123709085556881)) (lf 1826911))) (node (node (node (lf 1187857) (lf 1013431976446263456) (lf 1187857) (lf 1187857)) (node (lf 123708011454617) (lf 16980476124) (lf 123708011454617) (lf 123708011454617)) (node (lf 139100905971869) (lf 3490133) (lf 139100905971869) (lf 139100905971869)) (lf 1761367)) (node (node (lf 29138736029701) (lf 893035) (lf 29138736029701) (lf 29138736029701)) (node (lf 15570641032) (lf 3285391) (lf 15570641032) (lf 15570641032)) (node (lf 12953559201) (lf 3539301) (lf 12953559201) (lf 12953559201)) (lf 122060556427418)) (node (node (lf 1261025489527668744) (lf 1974385) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 62126769446929) (lf 3490073) (lf 62126769446929) (lf 62126769446929)) (node (lf 6241787981) (lf 3416479) (lf 6241787981) (lf 6241787981)) (lf 123709890977949)) (node (node (lf 1288081172622204954) (lf 8523800663) (lf 1288081172622204954) (lf 1288081172622204954)) (node (lf 169328347742228) (lf 3408193) (lf 169328347742228) (lf 169328347742228)) (node (lf 5704933395) (lf 1523770) (lf 5704933395) (lf 5704933395)) (lf 69825364451415)))))
set_option maxRecDepth 524288 in
private def p2207824 : Prog := (q (q (ReplayFast.packedGroup 6 0x52c1cf43d5828e0f5414d430f83be06fa0ccc30f033105560a8815488cb09f412b82ac84db05a4136433b8226040a14ac2cb06c20a5216fc24106760904112405985be0162231c3b107b109fe01f800b00bd06a616c827f03fe06a2230c3c904490cbe0e8832e88370a0c20d41a182a209fc0fd81a088b706b40f3844c852b105c14a41c5838a07e41074347868e064a1d4c24308390a5e05783a8806703fc07b8033008609dc1f782bd052e07240eb845a888302bc123846101ed0ff6054822a850b0a14220433b86760ff218ec31d05fd118613b8296853b051c0e583d50539114e1e98414863b0ec42294245848a0a72166c2cd063903ae0fb80ea88bf03fc07b803f05f511760e5835180820d441b38361059e0c6c209435180820fbc14c834504ea0d4222dc23d02b111660a88281045d08ee11d84588613034c18482d308b30a1414b432f865e0a6222bc33b0829115619b844488a709041fe4411809a04121a3c14304450d061a0833486870a0420842e382d60a8a155c1c105450686116834706860b8c1b781a104ea0aaa073c423012e039c0a044518082112605780fe85770aec179430f861e065a0a7c167029d03ae22482b481c703ac07142b387360c64159444f8096065a226c14f0325112e0f28175044108fe11f831486bb0d7414e436387460d8c14e444984a208b2223c445048e0e8c1b18296855709fc0fd82aa888b091c18a43b583960ed2221c17f031d053606a8438815705340558228888308f414b435587620d5221fc0e5028110f604880188877021409d4439812604f221bc0dd02710e060ae824b070110d60ba821c8867035409e432b85f60562028c07500a10afe047813a83b307640b0c18d02c2063a0ecc2bf065607620fec28d03fa0aba215c041085502ce0598228838702bc0e1442f808202bc0a3842f01f9070e1a680fa82fb05f40e1818c886309fc1c4440d814a103407b43cb879603da215c42b077510be17a82cb080910b6054822488570f2c09d42c5814a0b12214c33f04510d26146836a84c30d24130435f851a0d7a206c2f307460d3e1f68224869b0bcc1d1834e82df05cc0b7834c87cf047c028436b84fe0f9a1afc27d04a60ab21a9c0a9069f051c114434d83f207f41694345808203e2199c24308190c9e06a81388573030415c4315814e0892132c0db04c90c360bc82208613034c11d82d285f703c415e42e586a60b9203fc30900fd00ae184802a800f0c2400342e986120ba2175c30905d50be61af82fa85c70ccc19342d786660c3216ac34f06990b361a78344830b0c540c2407f85c601fa015c2d70055006616a8018800f0b3400342e180820eea15dc3a3045509ee1b582f8819b009c066406f86d609ea000c06f00020aec1704413882603e21a0c36b068208b2205c40b00c9080610081ff05a506260a381890315109e141829883130624114442582f60632178c28305e1108e094801c875310641d440e181ce0382210c13300391076057822487f709cc138841c85e30bc41fd829886af0a0c15742b786ae0adc000441f84960a7a20ec0f906a30d440c6419b83e6066a20dc1d10531106613b829b0676089220bc275031910560a38222882709e40c643f185360fc40c643d58676088a1b2c29506770f5419d42df86ca0b7a1aac241052d0b761aa82dc882305441164311809a040a0acc31102b1103e043813a881b051c115440b801202e2204c09300b50f3e0a383ce880f051c0c844058082063a189c0af07ea088a15fc159057e0c4a201c33305bd0b26164833b044910060f0819a8647010407f42d986d60c8a023c001008e0adc1ab82d881c7038c00e40e581da039400e43ff849605721fec283052d0fee1aa8360834705ec0d1402182ae00840aa42b3808203e413c818e85630acc13782b087f30a3408443f784e609dc15743f5874a03da1f9c0a906f10fc61b0831b86aa0c6a1f7c27705310fb611c829e87d703bc07e43e9826200721e2c04b0789049e093801c87cf07ec15743e58092040a1f1c1f30673045c15142c7858e0ce411443e1848e0a721efc1f307bb047415143db825a00721e2c1f3032d0bbe1e580fe8147028c110416782d2059c14f42c581fe0bbc16283c487b30a0c1ebc247052d0f561a7836287a70cec1a7831c86cb0ccc1b240cd819a0072070c0e100390d261a4833786be0cda1e8c11b02010f3e0bd818e876f0edc19b43cd81f60bcc164833b04510f2e1cd82fe87930d5419c435982360a8a0cec04d03390c3e0b3814e85a700640ac82d306b20c3a1e3c1f305450d761d9813c86630ccc198432f841e0d741af832e878b0bfc09e434386aa0d0a1e1c11b0205019e033810a86d30dac1b4432586de0bde1aa8324859f0b3c17b435185960bd213dc35104f50f0605780f6877f03bc1dec0a901ed0c7e049813a85970b2c18f43bb81de03e21dcc3b302750ede1af82fe876b024c09d829907670bfc1d8c35f06b90ebe0bc821c875b01cc0df43ab86d60d0215cc00100320ae41ac82d286430c840c642bd80020aee15e82ba875303dc1d3c225074b0bcc1d1c34f06750e8607780f686430c8409b8307859e0c1a18cc35f06310e7e000815905760d4c188439d83ce0a7a161c2c705e10b0600082c305810e6e1af82ee8733026400e4397828e062a1cac0db0271) (q (ReplayFast.packedGroup 6 0x4e409d80d101060b940b8418b86ea0c9c17e815f0711041e0d3839080bf115417f404986f200e41c6805f009206841c8404986e20de4024837100a60e241418106809301241b9410782f60c4a01cc10700720de4020822e820f00e40838057030e062c0824149823e0402083c25f0291018e1b983e506f100e61b8803904be05241b983e506f2018c1ca403984be08d41ca82fd06d20d7c1bf40078072001a06bc0d7020d05960f78164800f052c00341a38502068a11ac1490476040411a423b822a08d61bc8045045f0e5417f839b089105260a483908453021c01e805a82930e3406d8148832309d40c840b585ca02d2107c45103f70bcc1d1839c83b307bc19c41c585060a641638360836b021421e4149863a04e207cc00505f502c61a881d300820acc0a48015876208ec07c400b8506111a003c0150162002c003842883170f9c08040c7828e0be419b80c7021101e603c818a818f10540638228834f0f641238456834304540b9c2a3054207741ff4171820a00b41e7822f062e02d41b4846482bf0544023c17b008d054e0e38298820f029c0b8405f80be0e2a071c0d102bd017e1548135030e038c1bc815303420e440b9815303420e44083802d0556017a0d0c1a102a704d4154815280bb0c9c18082dd00b9068614183b48323076420b405d801a01720b9c11f06e6073401e805f812604ec17f8301060a0c6416e833100bd05c6121825282a701841b8405f8322084c0a9805e81c7038c1c1405980b2106a0afc28508d103e61cd83d701f2071c19540f7815e0e82078c34506760c8a071c38501c601841c5837108ba0e42071c06106e20e2c1c2809308560dfc07181c1039a0ce41b940e380c20dc41c5838500820e5c17f831e815b08d40ac40a585ea0b2c1e74077848605c41324037806e110a038c11700e203da031c3b7075101861c980038006018c030810480070e2c001805300d20e240d0838c80d3038c05d40638716018c0298389072207ec0a881a7064a0daa031c38300a60de403180690711018e0318053078a0de41c48385015e0b32034c06906e5012e12882b080070e2c1c1817300060dfc03b804b02be0dca03bc37f00c6014c1c48349030e03c40528390800705cc001804d009602b41ba400382e6014c1c480770722000c02482c906e5000e001808b06e5000e03a818700ae000a03bc06300a60dd40b9818708da01da0b9c38500a60dd41c481fb03460b6416240f186fe03c40afc2bf05fa0da41a483c081e30e1414983ca815b0dcc0478379005a10cc17f839b07e603fa052c36d076209bc213400386f20dd41ec8367059e0ba4001407f80fe0e42045c08f0772106a03fc283088e0dd203bc3e306e6023c21982ff060a0cdc1988389070a023c0fd820f038206540a183f30451000e06a80a5077a02e407f80f10005018e1c9838b00ee018c0824077870605cc1bc8385035e0e240a881fb034e0bdc1b7834906fe01a41b981b506ae0e42034c15103f6069c17b836f011e07ec0a881a706520b6419681c50116083c0af82cf055e0fdc158828b04ae0b4c0ac807f00d201dc07e80ad05790f1e0a88156818b031411243c180a60e221cec147015e08a21cbc39b0632104a197c307064d06d608b832e82e7014c0c381b481ef078c03d408d839a0114212408b811a05ca041c08301160062021c04301ed0cbe1e381b48627075414c836106360e5a164c1fb011e0a0c19742c581aa0bf409c4273811e011406a82c484e310c41c94211836611c20f8c12b0725026e04d801c83530a7c0d481f081f703ec1b88053042107960f2815c84df07040e881970337012c1b940fb84e209cc0cd80fb04fa0b241c9419b885e0e120b2c399049a059410e40fb833603ec1c58385008209bc1c183fb039607341c880e706e509be1c5819b070a09cc1a282f5080610220cdc39d0256066a108c2810711066e139819b078209bc1ea419b830e09cc1c8846b005a00ec1b9821103360a7c0a18239062511ae1c58383012609cc07c82f50806016a1e5c211032d03ee07d812b073b09f41c9434f823a0dca07dc0fb072209cc07a837507e603dc17983a3088a0dd2164c28104c30e24103846a81f70dd41e580f507e609cc1648385008203ec17983a304e20bd4165834f04c10b26139839d059203da1e5c37507060e2c04980f507e603541e542c985e608e4164443981b610e21a7c1c1069d053e0f0814e88e3079c0a7446f84760b4a204c0410811114e0f081f183e205720a7c14f03250b0622982c085e30bc407b43cb84e60f2c09e4211870a0dcc0f9839082bf083c0af82108583051c202403f806200fc1604199809a0662115c1430455010e02180fe87cb047c1f242a783de0a9a236c115020511ae0d681aa88d3036416943a5874a08921d9c0a9085a0e961d283a085a304e41d983d884a7094c11242b7856e0b421f7c04106e10dae141836a85c70b8c15043d787360ec41f780f88087010c17d426180820632129c25304c10f56161836107ad0cee05682fa8613091c1ea404980920cea0d4c1e1053d037e06f8308830306040d442cd850211a2117c17b02a2051c11782cd031d11a60a8817b028e08a419a804785b20692001c003008d02ce0a580b2854f045c15340e7823a039a0d0c2530341118e231836c82e705cc1084467828a) (ReplayFast.packedGroup 6 0x108a08ac0c507b500a6078802901d90436059810b81b20572084c0970545041e10f838a81f308741c540f184360e2a076c2190715038e110838a813b02741c540a181420e2a06fc2030715036e0ef838a81b307741c540d383b60e2a04fc09f071503460d6838a819706c41c540c7842e0e2a062c1790715030e102838a8183081c1c540b582ea0e2a059c1eb071502c60f4838a812b02541c5409981320e2a056c1ef0715028e10a838a813706cc1c5409783ce0e2a049c363082902460ea804a8117029c1994085887e04a404d408383aa011404180fd05ea0b0c14a408384ee09e41f8407f815e0e9a03bc0cf04b901ce08882a280e3043c0388097024d01c60a080ed024d008e011833280d703840a04067847208aa031c1d50611018614f8239044d016e183813880af0a3408583f900d601b415c404f88c60daa025c445048e0d92002c24101520012021c0fb068210b201bc00f06e1009e0ad824e80470f4c1e740158512111a007c023004e000c1c28037002a0e340078061071500562298014806f0dcc1c88003006e0e2c0e8813500860de41238296806f067c01b4043820204bc090403784c20e12013c003070a009c0f983ed02920de4057803700060f8c1c24037874a0dfa013c391004e00ce0108378804f000c01b83848043091c0578005844a0e9c1e483610881000e00083930006021c002813a802b0a8c14f83ff041206fc0868072801f04cc103825b0569001618082dd0451000e0018005025e003c17082f5080610241c5400f86f6024c00a400386e60014020800303b2003c1bf82e101de0bb417a82c304f60b2c180820d0526036c09b8081010a0244010838902f610940b080330212042c06180c103760b4a010c1ef041a0a4c1038421043a05dc0ae803300ce0c3a007c00303b2001401082ed05ea0b2c0ec820d008203ec149800f004e0df41c380ef02f601bc019c28f05220642013c1ef053e061c02b804f02ba081415a8267036e0862007c1ef053e081c09982b502ca07bc007829e804303d41708020802b10ac1bf4005800a0de2007c25904ce0e6410e400586e60524001c3910006010c001800f06f2009c02082ff07ae074c1cd83230566001400a838c804f04ec048808502720e3401980b101a60d9c1b082db009606d4167831b080a009c1a2400f80c60de400782fd05b2016c0fb81a280c70de40c38057001e067c0db835102760704040830d0841003e1c48207001e016e17f839b06e60b8402d837e801f0d440e381d3001d018621c830305aa01da01cc33f044d000e080839106e6044c1bf8289076a0e2c02b81330006067c02a400386e60e24103801d00720e3406d800280b704c41f4803987320ebc0ef815d03da10d2019c0390066037a027c24b03ea0a7a025c35103a6071c0208279068a0b0c02d8361010a11ba021c37908ba0e2a01cc1d3048900ce1438152804f03e4191402188a20dda00cc0450891003e09d8139010a024406880e300320d9c16780f080170d840538460800704e41aa82fe8003000c013837901f6003c1bf828d01de002c1c58093063e0bf4180830504f60da416e833102160fe40fe82ad055e09fc0218237019607e40b7821300020af40e781588017002c01c80330041003e01383790006002c01c80af001e01261f18372808700c402d4033804e0de4019804306fd00ce01383790006002c08b8373007600e401980af01fe0b0c1808049063e0e2a024c1ad08e100e60138379070a083c00140278202002c08f83730006009c1c58093057e0c0416e8105005a016a013c027001605cc1c68039070a008601981ad03ce064c010845a804f002c08f8373022a0dfc019800300ae04d420782fd06d201240f381ad08b6064c0b18169009e0e3422580a30432009c0fb804b04d5013e005811f06e604541bf8003081e0bf41b4835e8093000c20782ff06320a341c28147007a063c13c80c6808703bc14680af07420bb417982c304f60e8c1808109018a04e2019c023000500860b482a48017002c1c58391000600cc1c2802101160de41b98037809e0412019c283076a000a011c05700a9002e005807e80430f6405782d106ce034401083070875002e1c88023034e0e140d6824707b20d8400583c9068d008e05b839105060aa41c48271048e0f641ad836107560da41e48357055a07fc232845904aa088c0a2804880430f6406c836700320b3c22f400f810e00ec177813a8017076c0f240038016000c05783788017003c005800306f203ec154813506e20844030400f8006002c154813506e2003c1b9837901f601840f481b3089d003e1c8800306f20dc40298389050603ec0a8800f0392075c010828500660bb4161836906020d5c23281390276008c100402181f60d6c1b3836107560b3c1e4822d008602b4112400f884e0714178835b028a052c20c82fb047a06040ac400b86e2002c05b8003070a0de40a3805307120544031830b062e0cd40ab8021006e02cc15b800e80c703ec0af400b86e2000c1bc80fb055204d4030838506ea02a401c838d00160e441a683a101fe0dfc016804506e60254153807107fd012605a8158808f114c151400381ea011c154813506e20e140cc81af036609c4001404784fa0dc41bc804906fe041c03180530712062c05b8151051a020c02382fc8107))) (q (q (ReplayFast.packedGroup 6 0x141ba8003001e0e0a001c371002a10441b88383001200541c2805301aa0e240bd8003039a023c082802d0641002600480150046015c03082a100520072011c009002a097c02b806e802b0e0c004801500060de41398385035208e4001808f014e03542308301026d00561c180a700120de400a83710046017c0cd8049053e0dfc1df82f307460e3403383fe80470de40048023053e0a8c11c805900d5008e1c280090706005405381c100520074150805906fe01a41df401d87fe0e3200ac0a704861184180832680130dd41c880090706009c001400986ea0e4400483708017074400583e0801300cc1c180090006005406a8247004a00fc1884009800e0e0c1c280030722072c1f0832f06cd000e0f88003000b02dc003400386ea00241c1800306e2021c02e4003800a000c00bc39100260e32001c003000a005c0268391005e025c022816702b9005e1c18003000a0de40548391027208e42308301086d0016149800307060024002804d0206052c03a4005800a0de400b838c800b026c06e800506f20134053845505fe0b9c03e813c80070e0c1c2800306e200c41c2838300120e4406a8013071a090c053808b067e0cf41e482eb05960d2c0648023071200ec065804f04a2033c131801d02da041a011c14702f601e40114031870a00240ea804b0512052c1bf400980620dd41c1807f00da005c041805b070a026c0388143001204e4024823906fe03bc0394009814e0e3c00482430071016e02d806c8013035405382cf05d203fc05c802d00120192036c379072201b4030c0570545016e06a80a700b6020419f838f00da051c030408181ba016c19f835280ff0e0c1ba80d5088a016c19f407d8102102a027c03b009d01ee04f8055087d00de02a803680a301441e1407786f2046c023406783c2019c200407381520fd41fe4071833601dc0ca406f85c60934150406d815a0dca02fc1f306e5016608b837280af047c1b9405582320dca027c2b50725011604d819c808703bc229840c808302d4136403f82260dca01dc0c10725006e074801a805f026c0174037824e10fa014c1e306e5005e0448393002e00c401480cb0182057405a810701da00740b58259019a09aa014c0890726001c05b801702ba02d41c48013072208cc0148251025e01b4134402982a2091c021401781120e4c0618017070a034c018809b005100c60448393006e0e0a017c0d3032d005e0a38187002e0bb41858031005a04a40228373012a036c0178389007603e40b681548077036c06181bd072601ec044810f00dd00be06f802e80630c5c0098391079e0e24029804106e1005e0a380130722005c06d8373048e02bc15d8018802f083c1b8801706fe00c401d807106e500ee009805f072100c60448393007e00c41c4401783f603da009c04f01b2004c1ac803b002e0dc41bc8385015e01541bf834d05c1015602780d900e6004a00bc04f01b2004c1ee80170196013c06c801306b200ec02a4017809e036400983590076027c02c80f102b6038c06281bd002e01561b98379071201541c24017823a005c03e4055808a029400c403b809e00ec04d814e8077004c027810902220f7c1b98139047203641ac837106f20dfc01d80af00fe0faa009c01301120e4a00dc09f0281004e02b824b0262015400d81150025015602b824b0215006e02a80a100350156125801b8036057406180d90051006e00d80c307fe006c051829e8037006c06382b504ce0a7a00dc4210036015408680f9013204bc086825f053e0eb41c0405588420154001809d06e101562108055013b027408680f880ab0e140998054811300041c1407580ea048202fc0af00bd020e04a837280b3036402c407781620dca020c041028e02bc12383cd04f20b02037c0f706fd01b611c806b87660dfa034c2f307460bd41658189080d00d60bf8035031900be06580f0805703cc036802f030600ac19481a480bf091c041405981be03c202bc10d053d013e0ae80b3083d00fe060814480630a040a882d9075603ac0d1402780be0532012c1d1011e0d7200fc17d073d004e096813501f100460688192800f01a40088013000e0e141bc8129024a0dfc07781c2800f004c1ba806900220dc4012839106f2108c0958125003e0e4c1bf80e706e600ec07780af01fa001c02b82ec804b004c1ba8069017e00441bc818701f60dc41238025024a0dfc0778289004e0cd419f83c900de0b3c1b083bb053600c40dc803f0309009e20e8378804b0094095804f072500960958379015e067c123829301f60e4c16f838d00d6108c092813f018a048c05880f90276009c105401380d20dd405f8011017600241e880bd02560dc402a8013004a040408c837307220e4c141823100c60e14082802d00ee09ac127816b02d2064c068808900b102fe1ba80e100d30e0c0088371001f0004007839280230dd405f838d02920e0c00083930842004403440bf817e0dd20a5c12f072502fe0a4838300020e4c2108011017e097c1184015802a0dfa0a4c0e101760044211413381a204ca00ec09d00390516065802980521082033c067053d04ee135825102a20d04112409383aa091c0494139812e0a7a04cc09900390286059829e80d7108c050806a80af09ec02b413581420072099c0c1035504c6061815c82530fbc1c241278142) (ReplayFast.packedGroup 3 0x561c2809b0331003e0008013003601540498008801702240014009802e00061c6800b0002002400340018026000c000838300aa0402005c00b000600041c1801301ea0e4408d807700a2003a005c38d002600541c88247053a002a00ac00300020e0c009811b0109004e1bc802100260e441bc800300020e0c1c2801f02220dfc021800680270e441bc8015071a004c003801905ea0bcc16583a3011a0c54055823f07120924029801d06e100561bc80210029007e0238384802b000c0008383002a0e4200ec1cd007a00d400f4015869e0e34007c2a1054600a41ff400b88220e12001c1f100050026123800a8007)) (q (ReplayFast.packedGroup 2 0xe14000800b001e000c141827d000a0dd4119800d088a012c19a833d0382072409283ab05ae0dfc008838902a20f1c1a1802b04aa119a008c0d1002211340728040802b000c004828300c6004e000800b006e004a007c0010016004c1b880150002004c007807b00120dd400182830121003e0098001001e) (ReplayFast.packedGroup 0 0x6000406b800680030e340048013002a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2207824 : (runProg 5 (evenMask 217) (s2207824,get4 s2207824 0) p2207824).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h22 h27 h28 h30 h36 h44 h50 h52 h58 h60 h64 h66 h73 h92 h113 h124 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u91 := (R (R (R Z4047 u27 27) u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u81 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u97 97)
  have u17 := (R u81 Z811 81)
  have u82 := (R u113 (R u81 (R u65 Z847 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u95 := (R (R (R u91 (R (R Z1389 u83 83) u89 89) 91) u92 92) u123 123)
  have u75 := (R (R (R u91 (R (R Z1391 u83 83) u89 89) 91) u92 92) u123 123)
  have u31 := (R u95 Z1553 95)
  have u115 := (R u121 (R u113 (R u81 Z2529 81) 113) 121)
  have u117 := (R u121 (R u113 (R u81 Z2532 81) 113) 121)
  have u51 := (R (R (R Z4159 u60 60) u115 115) u124 124)
  have u11 := (R u75 Z493 75)
  have u79 := (R u95 (R u75 (R u71 Z748 71) 75) 95)
  have u99 := (R (R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103) u115 115)
  have good : Claims4 f s2207824 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33),Z2401,(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33)⟩,⟨Z758,(R u57 (R u51 Z3013 51) 57),Z758,Z758⟩,⟨(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122),Z3616,(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122),(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122)⟩,⟨(R u57 Z2076 57),Z4075,(R u57 Z2076 57),(R u57 Z2076 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z2487 u128 128),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z804,(R (R (R Z3206 u122 122) u125 125) u128 128),Z804,Z804⟩,⟨(R Z1550 u86 86),Z3715,(R Z1550 u86 86),(R Z1550 u86 86)⟩,(R Z2191 u44 44)⟩,⟨⟨Z456,(R u50 Z2764 50),Z456,Z456⟩,⟨(R u22 Z1025 22),Z3327,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R (R Z1658 u92 92) u128 128),Z3784,(R (R Z1658 u92 92) u128 128),(R (R Z1658 u92 92) u128 128)⟩,Z2329⟩,⟨⟨(R u75 Z574 75),(R (R Z2881 u52 52) u64 64),(R u75 Z574 75),(R u75 Z574 75)⟩,⟨Z1213,Z3445,Z1213,Z1213⟩,⟨(R u37 Z1910 37),Z3876,(R u37 Z1910 37),(R u37 Z1910 37)⟩,Z2361⟩⟩,⟨⟨⟨Z141,Z2420,Z141,Z141⟩,⟨Z771,(R u57 Z3112 57),Z771,Z771⟩,⟨(R (R Z1469 u30 30) u31 31),Z3620,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨Z2126,(R (R Z4144 u60 60) u124 124),Z2126,Z2126⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u50 Z879 50),Z3211,(R u50 Z879 50),(R u50 Z879 50)⟩,⟨(R u95 (R u91 Z1584 91) 95),Z3724,(R u95 (R u91 Z1584 91) 95),(R u95 (R u91 Z1584 91) 95)⟩,(R Z2196 u11 11)⟩,⟨⟨Z478,(R u50 (R u22 Z2772 22) 50),Z478,Z478⟩,⟨(R (R u22 Z1102 22) u30 30),Z3335,(R (R u22 Z1102 22) u30 30),(R (R u22 Z1102 22) u30 30)⟩,⟨(R u36 Z1727 36),Z3827,(R u36 Z1727 36),(R u36 Z1727 36)⟩,Z2339⟩,⟨⟨Z600,(R Z2906 u128 128),Z600,Z600⟩,⟨Z1226,Z3515,Z1226,Z1226⟩,⟨(R u101 Z1937 101),Z3880,(R u101 Z1937 101),(R u101 Z1937 101)⟩,Z2368⟩⟩,⟨⟨⟨Z184,(R (R Z2460 u44 44) u64 64),Z184,Z184⟩,⟨Z775,(R u57 Z3124 57),Z775,Z775⟩,⟨Z1530,Z3665,Z1530,Z1530⟩,⟨(R (R Z2143 u44 44) u58 58),(R (R Z4165 u60 60) u124 124),(R (R Z2143 u44 44) u58 58),(R (R Z2143 u44 44) u58 58)⟩⟩,⟨⟨Z443,(R (R (R (R Z2694 u100 100) u114 114) u115 115) u124 124),Z443,Z443⟩,⟨(R u50 (R u22 Z883 22) 50),(R (R Z3235 u31 31) u64 64),(R u50 (R u22 Z883 22) 50),(R u50 (R u22 Z883 22) 50)⟩,⟨(R u95 Z1594 95),Z3762,(R u95 Z1594 95),(R u95 Z1594 95)⟩,Z2256⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z2806,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,⟨(R u22 Z1184 22),Z3351,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨(R u51 (R u36 Z1773 36) 51),Z3833,(R u51 (R u36 Z1773 36) 51),(R u51 (R u36 Z1773 36) 51)⟩,Z2345⟩,⟨⟨Z635,(R u57 Z2921 57),Z635,Z635⟩,⟨(R u57 Z1245 57),Z3566,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u36 Z2028 36),(R (R Z3957 u60 60) u124 124),(R u36 Z2028 36),(R u36 Z2028 36)⟩,Z2372⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z2482 u128 128),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z799,(R (R (R Z3181 u30 30) u58 58) u64 64),Z799,Z799⟩,⟨Z1538,Z3708,Z1538,Z1538⟩,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨Z451,Z2753,Z451,Z451⟩,⟨(R (R Z996 u28 28) u52 52),Z3319,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z3778,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,(R u37 Z2281 37)⟩,⟨⟨(R (R Z568 u11 11) u44 44),Z2841,(R (R Z568 u11 11) u44 44),(R (R Z568 u11 11) u44 44)⟩,⟨(R u22 Z1196 22),Z3412,(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3868,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39)⟩,Z2353⟩,⟨⟨Z670,(R u57 Z2928 57),Z670,Z670⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z3589,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2057,(R (R Z4031 u60 60) u124 124),Z2057,Z2057⟩,Z2385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2409,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z761,(R u57 Z3106 57),Z761,Z761⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),Z3617,(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R (R Z1337 u89 89) u92 92) u122 122)⟩,⟨(R u57 Z2080 57),(R (R Z4076 u60 60) u124 124),(R u57 Z2080 57),(R u57 Z2080 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z805 u79 79),(R (R (R Z3207 u122 122) u125 125) u128 128),(R Z805 u79 79),(R Z805 u79 79)⟩,⟨(R Z1551 u86 86),Z3716,(R Z1551 u86 86),(R Z1551 u86 86)⟩,(R (R Z2193 u11 11) u44 44)⟩,⟨⟨Z457,(R u50 (R u22 Z2766 22) 50),Z457,Z457⟩,⟨(R u22 Z1032 22),Z3328,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1712,Z3787,Z1712,Z1712⟩,Z2330⟩,⟨⟨(R u75 Z576 75),(R Z2882 u52 52),(R u75 Z576 75),(R u75 Z576 75)⟩,⟨Z1215,Z3467,Z1215,Z1215⟩,⟨(R u101 Z1932 101),Z3877,(R u101 Z1932 101),(R u101 Z1932 101)⟩,Z2365⟩⟩,⟨⟨⟨(R u36 Z156 36),(R (R Z2434 u79 79) u103 103),(R u36 Z156 36),(R u36 Z156 36)⟩,⟨Z772,(R u57 Z3116 57),Z772,Z772⟩,⟨(R (R Z1470 u30 30) u31 31),Z3652,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R (R Z2138 u44 44) u58 58),(R (R Z4150 u60 60) u124 124),(R (R Z2138 u44 44) u58 58),(R (R Z2138 u44 44) u58 58)⟩⟩,⟨⟨(R Z410 u11 11),(R (R (R u50 Z2567 50) u52 52) u58 58),(R Z410 u11 11),(R Z410 u11 11)⟩,⟨(R u50 Z880 50),(R Z3232 u64 64),(R u50 Z880 50),(R u50 Z880 50)⟩,⟨(R u95 (R u91 Z1586 91) 95),Z3746,(R u95 (R u91 Z1586 91) 95),(R u95 (R u91 Z1586 91) 95)⟩,(R (R (R Z2217 u99 99) u105 105) u123 123)⟩,⟨⟨Z479,Z2793,Z479,Z479⟩,⟨(R u7 Z1145 7),Z3337,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u50 (R u36 Z1728 36) 50),Z3828,(R u50 (R u36 Z1728 36) 50),(R u50 (R u36 Z1728 36) 50)⟩,Z2341⟩,⟨⟨Z602,(R Z2909 u128 128),Z602,Z602⟩,⟨Z1227,Z3534,Z1227,Z1227⟩,⟨(R u101 Z1939 101),Z3881,(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2369⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),(R (R Z2461 u44 44) u64 64),(R (R (R Z189 u66 66) u67 67) u100 100),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,⟨Z777,Z3158,Z777,Z777⟩,⟨Z1532,Z3666,Z1532,Z1532⟩,⟨(R (R Z2164 u105 105) u122 122),(R (R Z4166 u60 60) u124 124),(R (R Z2164 u105 105) u122 122),(R (R Z2164 u105 105) u122 122)⟩⟩,⟨⟨Z446,(R (R (R (R Z2697 u100 100) u114 114) u115 115) u124 124),Z446,Z446⟩,⟨(R u50 Z884 50),(R (R Z3236 u31 31) u64 64),(R u50 Z884 50),(R u50 Z884 50)⟩,⟨(R u95 (R u91 Z1597 91) 95),Z3763,(R u95 (R u91 Z1597 91) 95),(R u95 (R u91 Z1597 91) 95)⟩,Z2262⟩,⟨⟨(R u91 (R u75 Z529 75) 91),(R u51 Z2811 51),(R u91 (R u75 Z529 75) 91),(R u91 (R u75 Z529 75) 91)⟩,⟨Z1191,Z3384,Z1191,Z1191⟩,⟨(R u36 Z1831 36),Z3854,(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2346⟩,⟨⟨(R (R (R Z646 u69 69) u73 73) u79 79),(R u57 Z2922 57),(R (R (R Z646 u69 69) u73 73) u79 79),(R (R (R Z646 u69 69) u73 73) u79 79)⟩,⟨(R u57 Z1254 57),Z3568,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u36 Z2029 36),(R (R Z3977 u60 60) u124 124),(R u36 Z2029 36),(R u36 Z2029 36)⟩,Z2374⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z2484 u128 128),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z801,(R (R Z3183 u30 30) u58 58),Z801,Z801⟩,⟨Z1539,Z3710,Z1539,Z1539⟩,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨Z452,Z2755,Z452,Z452⟩,⟨(R (R (R Z1017 u82 82) u83 83) u92 92),Z3321,(R (R (R Z1017 u82 82) u83 83) u92 92),(R (R (R Z1017 u82 82) u83 83) u92 92)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z3780,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,(R u37 Z2285 37)⟩,⟨⟨(R (R (R Z569 u11 11) u28 28) u44 44),(R (R (R Z2855 u103 103) u115 115) u117 117),(R (R (R Z569 u11 11) u28 28) u44 44),(R (R (R Z569 u11 11) u28 28) u44 44)⟩,⟨(R u22 Z1197 22),Z3433,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨(R u101 Z1891 101),Z3873,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2356⟩,⟨⟨Z701,(R (R u57 (R Z2929 u49 49) 57) u58 58),Z701,Z701⟩,⟨(R (R Z1312 u28 28) u58 58),Z3591,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u57 Z2067 57),Z4058,(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z2411,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z764,(R u57 Z3110 57),Z764,Z764⟩,⟨(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122),Z3618,(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122),(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122)⟩,⟨(R Z2086 u33 33),(R (R Z4137 u60 60) u124 124),(R Z2086 u33 33),(R Z2086 u33 33)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u22 Z875 22),(R (R Z3208 u125 125) u128 128),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨(R u95 (R u91 Z1580 91) 95),Z3719,(R u95 (R u91 Z1580 91) 95),(R u95 (R u91 Z1580 91) 95)⟩,(R (R Z2194 u11 11) u44 44)⟩,⟨⟨Z459,Z2767,Z459,Z459⟩,⟨(R u22 Z1080 22),Z3331,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R u50 (R u36 Z1724 36) 50),Z3789,(R u50 (R u36 Z1724 36) 50),(R u50 (R u36 Z1724 36) 50)⟩,Z2333⟩,⟨⟨(R Z598 u92 92),(R (R Z2885 u52 52) u64 64),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1217,Z3501,Z1217,Z1217⟩,⟨(R u101 Z1934 101),Z3878,(R u101 Z1934 101),(R u101 Z1934 101)⟩,Z2366⟩⟩,⟨⟨⟨(R u36 Z161 36),Z2435,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z773,(R u57 Z3118 57),Z773,Z773⟩,⟨(R u95 Z1476 95),Z3658,(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨(R (R Z2140 u44 44) u58 58),(R (R Z4162 u60 60) u124 124),(R (R Z2140 u44 44) u58 58),(R (R Z2140 u44 44) u58 58)⟩⟩,⟨⟨Z440,(R (R u51 (R Z2615 u49 49) 51) u52 52),Z440,Z440⟩,⟨(R u22 Z881 22),(R (R Z3233 u31 31) u64 64),(R u22 Z881 22),(R u22 Z881 22)⟩,⟨(R u95 Z1588 95),Z3758,(R u95 Z1588 95),(R u95 Z1588 95)⟩,Z2250⟩,⟨⟨Z482,(R (R (R Z2802 u86 86) u114 114) u117 117),Z482,Z482⟩,⟨(R u95 (R u71 Z1163 71) 95),Z3338,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R u50 Z1732 50),Z3829,(R u50 Z1732 50),(R u50 Z1732 50)⟩,Z2342⟩,⟨⟨Z605,(R Z2911 u128 128),Z605,Z605⟩,⟨Z1228,Z3563,Z1228,Z1228⟩,⟨Z2011,Z3882,Z2011,Z2011⟩,Z2370⟩⟩,⟨⟨⟨(R u22 Z264 22),Z2462,(R u22 Z264 22),(R u22 Z264 22)⟩,⟨Z797,(R (R Z3179 u58 58) u64 64),Z797,Z797⟩,⟨Z1533,Z3706,Z1533,Z1533⟩,(R Z2165 u105 105)⟩,⟨⟨Z447,(R u37 Z2703 37),Z447,Z447⟩,⟨(R (R (R Z938 u3 3) u17 17) u27 27),(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R (R Z938 u3 3) u17 17) u27 27),(R (R (R Z938 u3 3) u17 17) u27 27)⟩,⟨Z1606,Z3775,Z1606,Z1606⟩,(R (R Z2270 u100 100) u124 124)⟩,⟨⟨(R (R u75 (R (R Z541 u67 67) u73 73) 75) u79 79),(R u51 Z2817 51),(R (R u75 (R (R Z541 u67 67) u73 73) 75) u79 79),(R (R u75 (R (R Z541 u67 67) u73 73) 75) u79 79)⟩,⟨(R u22 Z1193 22),Z3385,(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),Z3861,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,Z2348⟩,⟨⟨Z652,(R u57 Z2924 57),Z652,Z652⟩,⟨Z1288,Z3569,Z1288,Z1288⟩,⟨Z2051,(R (R Z3996 u60 60) u124 124),Z2051,Z2051⟩,Z2375⟩⟩,⟨⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u103 103),(R Z2485 u128 128),(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u103 103),(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u103 103)⟩,⟨Z802,(R (R (R Z3184 u30 30) u58 58) u64 64),Z802,Z802⟩,⟨Z1542,Z3712,Z1542,Z1542⟩,(R Z2169 u122 122)⟩,⟨⟨Z453,(R u50 Z2758 50),Z453,Z453⟩,⟨(R (R (R Z1018 u82 82) u83 83) u92 92),Z3322,(R (R (R Z1018 u82 82) u83 83) u92 92),(R (R (R Z1018 u82 82) u83 83) u92 92)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z3782,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u101 Z2317 101)⟩,⟨⟨(R (R (R Z571 u11 11) u28 28) u44 44),(R (R (R Z2858 u103 103) u115 115) u117 117),(R (R (R Z571 u11 11) u28 28) u44 44),(R (R (R Z571 u11 11) u28 28) u44 44)⟩,⟨Z1200,Z3434,Z1200,Z1200⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),Z3874,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117)⟩,Z2358⟩,⟨⟨Z702,(R u57 (R u51 Z3010 51) 57),Z702,Z702⟩,⟨(R (R Z1313 u30 30) u58 58),Z3614,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u57 Z2070 57),Z4061,(R u57 Z2070 57),(R u57 Z2070 57)⟩,Z2392⟩⟩⟩,⟨⟨⟨⟨Z61,Z2414,Z61,Z61⟩,⟨Z770,(R u57 Z3111 57),Z770,Z770⟩,⟨(R (R (R Z1339 u82 82) u89 89) u122 122),Z3619,(R (R (R Z1339 u82 82) u89 89) u122 122),(R (R (R Z1339 u82 82) u89 89) u122 122)⟩,⟨Z2117,Z4143,Z2117,Z2117⟩⟩,⟨⟨(R u71 Z368 71),(R (R u50 (R Z2564 u49 49) 50) u52 52),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u50 (R u22 Z877 22) 50),(R (R Z3209 u122 122) u125 125),(R u50 (R u22 Z877 22) 50),(R u50 (R u22 Z877 22) 50)⟩,⟨(R u95 Z1581 95),Z3722,(R u95 Z1581 95),(R u95 Z1581 95)⟩,(R (R Z2195 u11 11) u44 44)⟩,⟨⟨Z462,(R u50 (R u22 Z2771 22) 50),Z462,Z462⟩,⟨(R u22 Z1083 22),Z3333,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u50 (R u36 Z1726 36) 50),Z3791,(R u50 (R u36 Z1726 36) 50),(R u50 (R u36 Z1726 36) 50)⟩,Z2335⟩,⟨⟨Z599,Z2888,Z599,Z599⟩,⟨Z1225,Z3509,Z1225,Z1225⟩,⟨(R u101 Z1936 101),Z3879,(R u101 Z1936 101),(R u101 Z1936 101)⟩,Z2367⟩⟩,⟨⟨⟨(R Z162 u3 3),(R (R Z2458 u44 44) u64 64),(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z774,(R u57 Z3123 57),Z774,Z774⟩,⟨Z1529,Z3663,Z1529,Z1529⟩,⟨(R (R Z2141 u44 44) u58 58),Z4163,(R (R Z2141 u44 44) u58 58),(R (R Z2141 u44 44) u58 58)⟩⟩,⟨⟨Z441,(R (R u51 (R Z2618 u49 49) 51) u52 52),Z441,Z441⟩,⟨(R u50 (R u22 Z882 22) 50),(R (R Z3234 u31 31) u64 64),(R u50 (R u22 Z882 22) 50),(R u50 (R u22 Z882 22) 50)⟩,⟨(R u95 (R u91 Z1592 91) 95),Z3759,(R u95 (R u91 Z1592 91) 95),(R u95 (R u91 Z1592 91) 95)⟩,Z2253⟩,⟨⟨Z485,(R (R (R Z2804 u86 86) u114 114) u117 117),Z485,Z485⟩,⟨(R u95 (R u71 Z1175 71) 95),Z3339,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R (R (R (R Z1761 u66 66) u97 97) u100 100) u114 114),Z3830,(R (R (R (R Z1761 u66 66) u97 97) u100 100) u114 114),(R (R (R (R Z1761 u66 66) u97 97) u100 100) u114 114)⟩,Z2344⟩,⟨⟨(R Z621 u5 5),(R u57 Z2919 57),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u57 Z1242 57),Z3564,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u36 Z2022 36),Z3883,(R u36 Z2022 36),(R u36 Z2022 36)⟩,Z2371⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),Z2472,(R (R (R Z296 u66 66) u69 69) u86 86),(R (R (R Z296 u66 66) u69 69) u86 86)⟩,⟨Z798,(R (R (R Z3180 u30 30) u58 58) u64 64),Z798,Z798⟩,⟨Z1536,Z3707,Z1536,Z1536⟩,(R (R Z2166 u105 105) u122 122)⟩,⟨⟨Z450,(R u37 Z2716 37),Z450,Z450⟩,⟨Z970,Z3317,Z970,Z970⟩,⟨(R (R (R Z1627 u28 28) u30 30) u31 31),Z3776,(R (R (R Z1627 u28 28) u30 30) u31 31),(R (R (R Z1627 u28 28) u30 30) u31 31)⟩,(R (R Z2273 u100 100) u124 124)⟩,⟨⟨Z546,(R u51 Z2824 51),Z546,Z546⟩,⟨(R u22 Z1195 22),Z3410,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),Z3866,(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,Z2349⟩,⟨⟨Z659,(R u57 Z2925 57),Z659,Z659⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z3570,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2052,Z4018,Z2052,Z2052⟩,Z2382⟩⟩,⟨⟨⟨Z334,(R Z2486 u128 128),Z334,Z334⟩,⟨Z803,(R (R (R Z3205 u122 122) u125 125) u128 128),Z803,Z803⟩,⟨Z1545,Z3713,Z1545,Z1545⟩,Z2170⟩,⟨⟨Z454,(R u50 (R u22 Z2760 22) 50),Z454,Z454⟩,⟨(R (R (R Z1020 u82 82) u83 83) u92 92),Z3324,(R (R (R Z1020 u82 82) u83 83) u92 92),(R (R (R Z1020 u82 82) u83 83) u92 92)⟩,⟨(R u95 Z1635 95),Z3783,(R u95 Z1635 95),(R u95 Z1635 95)⟩,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z2859,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1202,Z3437,Z1202,Z1202⟩,⟨(R u37 Z1907 37),Z3875,(R u37 Z1907 37),(R u37 Z1907 37)⟩,Z2359⟩,⟨⟨(R (R Z728 u11 11) u31 31),(R u57 Z3011 57),(R (R Z728 u11 11) u31 31),(R (R Z728 u11 11) u31 31)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z3615,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2074 57),(R (R Z4062 u60 60) u124 124),(R u57 Z2074 57),(R u57 Z2074 57)⟩,Z2394⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2207824 ok2207824)
